import Canon.Lemmas.Blob.CyclicNerve
import Canon.Lemmas.Blob.Merge

/-!
# Evaluation of a marking at cut points

Increasing cut points `w 0 ≤ ... ≤ w n ≤ w 0 + 1` cut the circle into intervals; composing the
arrows of a marking over each of them gives a loop. Forgetting cut points pulls the loop back, and
merging a window that contains no cut point does not change it.

## Main results

* `BlobComplex.Marking.toLoop_comp`: evaluation commutes with forgetting cut points.
* `BlobComplex.Marking.toLoop_merge`: evaluation ignores merges away from the cut points.
-/

namespace BlobComplex

open CategoryTheory Set

universe w v

variable {C : Type w} [Category.{v} C]

/-- Conjugating a morphism by equalities of objects gives the same arrow. -/
theorem arrowMk_conj {a a' b b' : C} (f : a ⟶ b) (h : a' = a) (h' : b = b') :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

/-- Equalities of objects on both sides of a morphism may be regrouped. -/
theorem conj_eqToHom {a a' b b' c c' : C} (f : a ⟶ b) (e₁ : a' = a) (e₂ : b = b') (e₃ : b' = c')
    (g₁ : a' = a) (e₄ : b = c) (g₂ : c = c') :
    (eqToHom e₁ ≫ f ≫ eqToHom e₂) ≫ eqToHom e₃ = eqToHom g₁ ≫ (f ≫ eqToHom e₄) ≫ eqToHom g₂ := by
  subst e₁ e₂ e₃ e₄
  simp

namespace Marking

variable (X : Marking C)

/-- The composite does not change when the interval is moved by the period. -/
theorem composite_add_one {u v : ℝ} (hv : v ≤ u + 1) :
    X.composite (u + 1) (v + 1) = X.composite u v := by
  have hv' : v + 1 ≤ u + 1 + 1 := by linarith
  have hs : (X.lifts (u + 1) (v + 1)).sort (· ≤ ·) =
      ((X.lifts u v).sort (· ≤ ·)).map fun w => w + 1 := by
    refine List.Perm.eq_of_pairwise' ((X.lifts (u + 1) (v + 1)).pairwise_sort _) ?_ ?_
    · exact List.Pairwise.map _ (fun a b h => by linarith) ((X.lifts u v).pairwise_sort (· ≤ ·))
    · refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
        ((Finset.sort_nodup _ _).map (add_left_injective 1)) ?_
      ext a
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, X.mem_lifts hv,
        X.mem_lifts hv', mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨a - 1, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
        rwa [← AddCircle.coe_add_period (1 : ℝ) (a - 1), sub_add_cancel]
      · rintro ⟨b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, by rwa [AddCircle.coe_add_period]⟩
  rw [composite, composite, hs, List.map_map, AddCircle.coe_add_period]
  congr 1
  exact List.map_congr_left fun w _ => congrArg X.arr (AddCircle.coe_add_period (1 : ℝ) w)

/-- The composite over an interval as a morphism. -/
noncomputable def compHom {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) :
    (X.arr u).right ⟶ (X.arr v).right :=
  eqToHom (X.composite_left huv hv).symm ≫ (X.composite u v).hom ≫
    eqToHom (X.composite_right huv hv)

/-- The morphism of an interval is the composite over it. -/
theorem mk_compHom {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) :
    Arrow.mk (X.compHom huv hv) = X.composite u v :=
  ((Arrow.mk_eq_mk_iff _ (X.composite u v).hom).2
    ⟨(X.composite_left huv hv).symm, (X.composite_right huv hv).symm, rfl⟩).trans
    (Arrow.mk_eq _)

/-- Intervals with the same composite have the same morphism. -/
theorem compHom_eq {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1)
    {f : (X.arr u).right ⟶ (X.arr v).right} (h : X.composite u v = Arrow.mk f) :
    X.compHom huv hv = f :=
  Arrow.mk_injective _ _ ((X.mk_compHom huv hv).trans h)

/-- The morphism of an interval of length zero is the identity. -/
theorem compHom_self (u : ℝ) : X.compHom (le_refl u) (by linarith) = 𝟙 _ :=
  X.compHom_eq _ _ (X.composite_of_no_pts (by linarith) fun w hw => absurd hw.1 hw.2.not_gt)

/-- The morphisms of intervals compose. -/
theorem compHom_comp {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ u + 1) :
    X.compHom huv (hvw.trans hw) ≫ X.compHom hvw (hw.trans (by linarith)) =
      X.compHom (huv.trans hvw) hw := by
  refine (X.compHom_eq _ _ ?_).symm
  rw [X.composite_add huv hvw hw, ← X.mk_compHom huv (hvw.trans hw),
    ← X.mk_compHom hvw (hw.trans (by linarith)), arrowComp_mk]

/-- The chain of composites between increasing cut points. -/
noncomputable def cutChain {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : Monotone w)
    (h1 : w (Fin.last n) ≤ w 0 + 1) : ComposableArrows C n where
  obj i := (X.arr (w i)).right
  map {i j} f := X.compHom (hw (leOfHom f))
    ((hw (Fin.le_last j)).trans (h1.trans (by linarith [hw (Fin.zero_le i)])))
  map_id i := X.compHom_self (w i)
  map_comp f g := (X.compHom_comp _ _ _).symm

/-- The loop of composites at increasing cut points. -/
noncomputable def toLoop {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : Monotone w)
    (h1 : w (Fin.last n) ≤ w 0 + 1) : Blob.Loop C n where
  chain := X.cutChain w hw h1
  back := X.compHom h1 (by linarith [hw (Fin.zero_le (Fin.last n))]) ≫
    eqToHom (congrArg (fun x => (X.arr x).right) (AddCircle.coe_add_period (1 : ℝ) (w 0)))

/-- Forgetting cut points pulls the loop back. -/
theorem toLoop_comp {n m : ℕ} (w : Fin (n + 1) → ℝ) (hw : Monotone w)
    (h1 : w (Fin.last n) ≤ w 0 + 1) (θ : Fin (m + 1) →o Fin (n + 1))
    (hw' : Monotone (w ∘ θ)) (h1' : (w ∘ θ) (Fin.last m) ≤ (w ∘ θ) 0 + 1) :
    X.toLoop (w ∘ θ) hw' h1' = Blob.Loop.pull θ (X.toLoop w hw h1) := by
  simp only [toLoop, Blob.Loop.pull, Blob.Loop.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  have hA : w (θ (Fin.last m)) ≤ w (Fin.last n) := hw (Fin.le_last _)
  have hB : w 0 ≤ w (θ 0) := hw (Fin.zero_le _)
  have hC : w (θ 0) ≤ w (θ (Fin.last m)) := hw' (Fin.zero_le _)
  have hD : w (θ (Fin.last m)) ≤ w (θ 0) + 1 := h1'
  have hshift : X.compHom (show w 0 + 1 ≤ w (θ 0) + 1 by linarith) (by linarith) ≫
      eqToHom (congrArg (fun x => (X.arr x).right) (AddCircle.coe_add_period (1 : ℝ) (w (θ 0)))) =
      eqToHom (congrArg (fun x => (X.arr x).right) (AddCircle.coe_add_period (1 : ℝ) (w 0))) ≫
        X.compHom hB (by linarith) := by
    have e := X.compHom_eq (show w 0 + 1 ≤ w (θ 0) + 1 by linarith) (by linarith)
      (f := eqToHom (congrArg (fun x => (X.arr x).right) (AddCircle.coe_add_period (1 : ℝ) (w 0))) ≫
        X.compHom hB (by linarith) ≫ eqToHom (congrArg (fun x => (X.arr x).right)
          (AddCircle.coe_add_period (1 : ℝ) (w (θ 0))).symm)) (by
        rw [X.composite_add_one (by linarith), ← X.mk_compHom hB (by linarith)]
        exact (arrowMk_conj _ _ _).symm)
    rw [e, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hsum : X.compHom (show w (θ (Fin.last m)) ≤ w (θ 0) + 1 from hD) (by linarith) =
      X.compHom hA (by linarith) ≫ X.compHom h1 (by linarith) ≫
        X.compHom (show w 0 + 1 ≤ w (θ 0) + 1 by linarith) (by linarith) := by
    rw [X.compHom_comp h1 (by linarith) (by linarith),
      X.compHom_comp hA (by linarith) (by linarith)]
  show X.compHom hD (by linarith) ≫ eqToHom _ = X.compHom hA (by linarith) ≫
    (X.compHom h1 (by linarith) ≫ eqToHom _) ≫ X.compHom hB (by linarith)
  rw [hsum, Category.assoc, Category.assoc, hshift]
  simp only [Category.assoc]

/-- Merging a window changes no composite between points outside it. -/
theorem composite_merge_of_ends {a b u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1)
    (hu : IsOutside a b (u : UnitAddCircle)) (hv' : IsOutside a b (v : UnitAddCircle)) :
    (X.merge a b).composite u v = X.composite u v := by
  by_cases h : X.IsWindow a b
  swap
  · rw [merge, dif_neg h]
  have hlt := h.lt
  have hb := h.lt_add_one
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc (by norm_num : (0 : ℝ) < 1) u a
  rw [zsmul_one] at hn
  have hper : ∀ (r : ℝ), ((r + n : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
    intro r
    have h0 : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
    rw [AddCircle.coe_add, h0, add_zero]
  have hmove : ∀ (Y : Marking C) (u v : ℝ) (m : ℤ), v ≤ u + 1 →
      Y.composite (u + m) (v + m) = Y.composite u v := by
    intro Y u v m huv'
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [← ih, Int.cast_add, Int.cast_one, ← add_assoc, ← add_assoc]
      exact Y.composite_add_one (by push_cast; linarith)
    | pred i ih =>
      rw [← ih, show u + ((-(i : ℤ) : ℤ) : ℝ) = u + (((-(i : ℤ) - 1 : ℤ)) : ℝ) + 1 by push_cast; ring,
        show v + ((-(i : ℤ) : ℤ) : ℝ) = v + (((-(i : ℤ) - 1 : ℤ)) : ℝ) + 1 by push_cast; ring]
      exact (Y.composite_add_one (by push_cast; linarith)).symm
  rw [← hmove _ u v n hv, ← hmove X u v n hv]
  set u' := u + (n : ℝ)
  set v' := v + (n : ℝ)
  have huv' : u' ≤ v' := by simp only [u', v']; linarith
  have hv1 : v' ≤ u' + 1 := by simp only [u', v']; linarith
  have hbu : b ≤ u' := by
    refine (isOutside_coe_iff hb.le hn).1 ?_
    rwa [hper]
  have hout : ∀ w, b ≤ w → w ≤ a + 1 → IsOutside a b (w : UnitAddCircle) := fun w h1 h2 =>
    (isOutside_coe_iff hb.le ⟨by linarith, h2⟩).2 h1
  rcases le_or_gt v' (a + 1) with hva | hva
  · exact X.composite_merge_of_isOutside huv' hv1 fun w hw =>
      hout w (hbu.trans hw.1) (hw.2.trans hva)
  · have hbv : b + 1 ≤ v' := by
      have : b ≤ v' - 1 := by
        refine (isOutside_coe_iff hb.le ⟨by linarith, by linarith [hn.2]⟩).1 ?_
        rw [← AddCircle.coe_add_period (1 : ℝ) (v' - 1), sub_add_cancel]
        rwa [hper]
      linarith
    rw [(X.merge a b).composite_add (v := a + 1) hn.2 hva.le hv1,
      (X.merge a b).composite_add (v := b + 1) (show a + 1 ≤ b + 1 by linarith) hbv (by linarith [hn.2]),
      X.composite_add (v := a + 1) hn.2 hva.le hv1,
      X.composite_add (v := b + 1) (show a + 1 ≤ b + 1 by linarith) hbv (by linarith [hn.2]),
      (X.merge a b).composite_add_one hb.le, X.composite_add_one hb.le, X.composite_merge h,
      X.composite_merge_of_isOutside hn.2 (by linarith) fun w hw => hout w (hbu.trans hw.1) hw.2,
      X.composite_merge_of_isOutside hbv (by linarith [hn.2]) fun w hw => ?_]
    rw [← sub_add_cancel w 1, AddCircle.coe_add_period]
    exact hout _ (by linarith [hw.1]) (by linarith [hw.2, hn.2])

/-- Evaluation ignores merges of windows without cut points. -/
theorem toLoop_merge {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : Monotone w)
    (h1 : w (Fin.last n) ≤ w 0 + 1) {a b : ℝ} (ho : ∀ i, IsOutside a b (w i : UnitAddCircle)) :
    (X.merge a b).toLoop w hw h1 = X.toLoop w hw h1 := by
  have hobj : ∀ i, ((X.merge a b).arr (w i)).right = (X.arr (w i)).right := fun i => by
    rw [X.merge_arr_of_isOutside (ho i)]
  have key : ∀ {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) (hu : IsOutside a b (u : UnitAddCircle))
      (hv' : IsOutside a b (v : UnitAddCircle)),
      (X.merge a b).compHom huv hv =
        eqToHom (by rw [X.merge_arr_of_isOutside hu]) ≫ X.compHom huv hv ≫
          eqToHom (by rw [X.merge_arr_of_isOutside hv']) := by
    intro u v huv hv hu hv'
    refine (X.merge a b).compHom_eq _ _ ?_
    rw [X.composite_merge_of_ends huv hv hu hv', ← X.mk_compHom huv hv]
    exact (arrowMk_conj _ _ _).symm
  have hc : (X.merge a b).cutChain w hw h1 = X.cutChain w hw h1 :=
    CategoryTheory.Functor.ext hobj fun i j f => key (hw (leOfHom f))
      ((hw (Fin.le_last j)).trans (h1.trans (by linarith [hw (Fin.zero_le i)]))) (ho i) (ho j)
  have hl : ∀ {x y : Blob.Loop C n} (h : x.chain = y.chain),
      x.back = eqToHom (by rw [h]) ≫ y.back ≫ eqToHom (by rw [h]) → x = y := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ h hb'
    obtain rfl : c = c' := h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hb'
    rw [hb']
  refine hl hc ?_
  simp only [toLoop]
  rw [key h1 _ (ho _) (by rw [AddCircle.coe_add_period]; exact ho 0)]
  exact conj_eqToHom _ _ _ _ _ _ _

end Marking

end BlobComplex
