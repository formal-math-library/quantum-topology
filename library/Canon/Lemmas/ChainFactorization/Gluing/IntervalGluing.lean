/-
Gluing cylinders along a common end.
-/
import Canon.Lemmas.ChainFactorization.Gluing.Cylinder
import Canon.Lemmas.ChainFactorization.Gluing.Joining

/-!
# Gluing cylinders along a common end

The cylinders `Y × [r, s]` and `Y × [s, t]` glue along `Y` to `Y × [r, t]`.  Product fields on
the sides glue to product fields, so fields with boundary values `(a, b)` and `(b, c)` on the two
cylinders glue to a field with boundary value `(a, c)`.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ} {r s t : ℝ}

namespace Manifold

/-- The inclusion of a shorter cylinder. -/
def cylinderInclusion (Y : Manifold k) {r' t' : ℝ} (h : r < t) (h' : r' < t') (hr : r' ≤ r)
    (ht : t ≤ t') : C(Y.cylinder h, Y.cylinder h') :=
  ⟨fun q => (q.1, ⟨q.2.1, hr.trans q.2.2.1, q.2.2.2.trans ht⟩),
    continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)⟩

/-- The gluing of two cylinders along their common end. -/
def cylinderGlue (Y : Manifold k) (h : r < s) (h' : s < t) :
    Gluing ((Y.cylinder h).sum (Y.cylinder h')) (Y.cylinder (h.trans h')) where
  seam := Y
  fst := ⟨fun y => ⟨Sum.inl (Y.endIncl h ⟨s, right_mem_Icc.2 h.le⟩ (Or.inr rfl) y).1,
      (inl_mem_boundarySet (X := Y.cylinder h) (Y := Y.cylinder h') _).2
        (Y.endIncl h _ (Or.inr rfl) y).2⟩,
    Continuous.subtype_mk
      (continuous_inl.comp (continuous_subtype_val.comp (ContinuousMap.continuous _))) _⟩
  snd := ⟨fun y => ⟨Sum.inr (Y.endIncl h' ⟨s, left_mem_Icc.2 h'.le⟩ (Or.inl rfl) y).1,
      (inr_mem_boundarySet (X := Y.cylinder h) (Y := Y.cylinder h') _).2
        (Y.endIncl h' _ (Or.inl rfl) y).2⟩,
    Continuous.subtype_mk
      (continuous_inr.comp (continuous_subtype_val.comp (ContinuousMap.continuous _))) _⟩
  fst_injective a b he := show a = b from
    congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val he) : ((a, _) : Y × Icc r s) = (b, _))
  snd_injective a b he := show a = b from
    congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val he) : ((a, _) : Y × Icc s t) = (b, _))
  disjoint_range := disjoint_left.2 fun _ hx hy => by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, hq⟩ := hy
    exact Sum.inr_ne_inl (congrArg Subtype.val hq)
  proj := ⟨Sum.elim (Y.cylinderInclusion h (h.trans h') le_rfl h'.le)
      (Y.cylinderInclusion h' (h.trans h') h.le le_rfl),
    continuous_sumElim.2 ⟨ContinuousMap.continuous _, ContinuousMap.continuous _⟩⟩
  proj_surjective := by
    rintro ⟨y, u⟩
    rcases le_total (u : ℝ) s with hu | hu
    · exact ⟨Sum.inl (y, ⟨u, u.2.1, hu⟩), rfl⟩
    · exact ⟨Sum.inr (y, ⟨u, hu, u.2.2⟩), rfl⟩
  proj_eq_iff x y := by
    constructor
    · intro he
      have h₁ : (Sum.elim Prod.fst Prod.fst x : Y) = Sum.elim Prod.fst Prod.fst y := by
        rcases x with x | x <;> rcases y with y | y <;>
          exact congrArg (fun q : Y × Icc r t => q.1) he
      rcases x with ⟨a, u⟩ | ⟨a, u⟩ <;> rcases y with ⟨b, v⟩ | ⟨b, v⟩ <;>
        obtain rfl : a = b := h₁ <;>
        have h₂ : (u : ℝ) = v := congrArg (fun q : Y × Icc r t => (q.2 : ℝ)) he
      · exact Or.inl (congrArg Sum.inl (Prod.ext rfl (Subtype.ext h₂)))
      · have hus : (u : ℝ) = s := le_antisymm u.2.2 (v.2.1.trans h₂.ge)
        exact Or.inr ⟨a, Or.inl ⟨congrArg Sum.inl (Prod.ext rfl (Subtype.ext hus)),
          congrArg Sum.inr (Prod.ext rfl (Subtype.ext (h₂.symm.trans hus)))⟩⟩
      · have hus : (u : ℝ) = s := le_antisymm (h₂.le.trans v.2.2) u.2.1
        exact Or.inr ⟨a, Or.inr ⟨congrArg Sum.inr (Prod.ext rfl (Subtype.ext hus)),
          congrArg Sum.inl (Prod.ext rfl (Subtype.ext (h₂.symm.trans hus)))⟩⟩
      · exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Subtype.ext h₂)))
    · rintro (rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> rfl

/-- The piecewise linear map `[0, 1] → [r, t]` that sends `1/2` to `s`. -/
def halvesHomeo (h : r < s) (h' : s < t) : unitInterval ≃ₜ Icc r t :=
      { toFun := fun v => ⟨r + (s - r) * min (2 * (v : ℝ)) 1 +
          (t - s) * max (2 * (v : ℝ) - 1) 0, by
            have := v.2.1; have := v.2.2
            rcases le_total (2 * (v : ℝ)) 1 with hv | hv
            · rw [min_eq_left hv, max_eq_right (by linarith)]; constructor <;> nlinarith
            · rw [min_eq_right hv, max_eq_left (by linarith)]; constructor <;> nlinarith⟩
        invFun := fun u => ⟨(min (u : ℝ) s - r) / (2 * (s - r)) +
          (max (u : ℝ) s - s) / (2 * (t - s)), by
            have := u.2.1; have := u.2.2
            have hd : 0 < 2 * (s - r) := by linarith
            have he : 0 < 2 * (t - s) := by linarith
            rcases le_total (u : ℝ) s with hu | hu
            · rw [min_eq_left hu, max_eq_right hu, sub_self, zero_div, add_zero]
              exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
            · rw [min_eq_right hu, max_eq_left hu,
                show (s - r) / (2 * (s - r)) = 1 / 2 by
                  rw [div_eq_div_iff hd.ne' two_ne_zero]; ring]
              refine ⟨add_nonneg (by norm_num) (div_nonneg (by linarith) he.le), ?_⟩
              have : ((u : ℝ) - s) / (2 * (t - s)) ≤ 1 / 2 :=
                (div_le_iff₀ he).2 (by linarith)
              linarith⟩
        left_inv := fun v => by
          have hd : s - r ≠ 0 := by linarith
          have he : t - s ≠ 0 := by linarith
          apply Subtype.ext
          dsimp only
          rcases le_total (2 * (v : ℝ)) 1 with hv | hv
          · simp only [min_eq_left hv, max_eq_right (show 2 * (v : ℝ) - 1 ≤ 0 by linarith)]
            rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
            field_simp; ring
          · simp only [min_eq_right hv, max_eq_left (show 0 ≤ 2 * (v : ℝ) - 1 by linarith)]
            rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
            field_simp; ring
        right_inv := fun u => by
          have hd : 0 < 2 * (s - r) := by linarith
          have he : 0 < 2 * (t - s) := by linarith
          apply Subtype.ext
          dsimp only
          rcases le_total (u : ℝ) s with hu | hu
          · simp only [min_eq_left hu, max_eq_right hu, sub_self, zero_div, add_zero]
            have h1 : 2 * (((u : ℝ) - r) / (2 * (s - r))) ≤ 1 := by
              rw [← mul_div_assoc, div_le_one hd]; linarith
            rw [min_eq_left h1, max_eq_right (by linarith), ← mul_div_assoc,
              ← mul_div_assoc, mul_zero, add_zero,
              show (s - r) * (2 * ((u : ℝ) - r)) = ((u : ℝ) - r) * (2 * (s - r)) by ring,
              mul_div_cancel_right₀ _ hd.ne']
            ring
          · simp only [min_eq_right hu, max_eq_left hu]
            have h1 : (s - r) / (2 * (s - r)) = 1 / 2 := by
              rw [div_eq_div_iff hd.ne' two_ne_zero]; ring
            have h2 : 0 ≤ ((u : ℝ) - s) / (2 * (t - s)) := div_nonneg (by linarith) he.le
            rw [h1, min_eq_right (by linarith), max_eq_left (by linarith)]
            have h3 : (t - s) * (((u : ℝ) - s) / (2 * (t - s))) = ((u : ℝ) - s) / 2 := by
              have : t - s ≠ 0 := by linarith
              field_simp
            linear_combination 2 * h3
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

theorem halvesHomeo_apply (h : r < s) (h' : s < t) (v : unitInterval) :
    (halvesHomeo h h' v : ℝ) =
      r + (s - r) * min (2 * (v : ℝ)) 1 + (t - s) * max (2 * (v : ℝ) - 1) 0 :=
  rfl

/-- The parametrisation of `Y × [r, t]` by `Y × [0, 1]` that sends `1/2` to `s`. -/
def halves (Y : Manifold k) (h : r < s) (h' : s < t) :
    Y.prodInterval ≃ₜ Y.cylinder (h.trans h') :=
  (Homeomorph.refl Y).prodCongr (halvesHomeo h h')

end Manifold

/-- The gluing `g` followed by a homeomorphism. -/
def Gluing.postcomp {X W W' : Manifold (k + 1)} (g : Gluing X W) (e : W ≃ₜ W') : Gluing X W' where
  seam := g.seam
  fst := g.fst
  snd := g.snd
  fst_injective := g.fst_injective
  snd_injective := g.snd_injective
  disjoint_range := g.disjoint_range
  proj := (⟨e, e.continuous⟩ : C(W, W')).comp g.proj
  proj_surjective := e.surjective.comp g.proj_surjective
  proj_eq_iff x y := e.injective.eq_iff.trans (g.proj_eq_iff x y)

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- A homeomorphism of a cylinder over the identity fixes the product field. -/
theorem map_cylinder_prod (B : Manifold k) (hk : k < n) (c : S.Field B) (h : r < t)
    (e : B.prodInterval ≃ₜ B.cylinder h) (he : ∀ q, (e q).1 = q.1) :
    S.map e (S.prod B hk c) = S.map (B.cylinderHomeo h) (S.prod B hk c) := by
  have h₁ := S.map_prod hk (Homeomorph.refl B) (e.trans (B.cylinderHomeo h).symm)
    (fun q => he q) c
  rw [S.map_refl, S.map_trans] at h₁
  have h₂ := congrArg (S.map (B.cylinderHomeo h)) h₁
  rwa [S.map_symm] at h₂

/-- Product fields glue to product fields. -/
theorem glue_cylinder_prod (B : Manifold k) (hk : k < n) (c : S.Field B) (h : r < s)
    (h' : s < t) :
    S.glue (B.cylinderGlue h h') (S.sumEquiv _ _
        (S.map (B.cylinderHomeo h) (S.prod B hk c), S.map (B.cylinderHomeo h') (S.prod B hk c))) =
      some (S.map (B.cylinderHomeo (h.trans h')) (S.prod B hk c)) := by
  let e : B.prodInterval.sum B.prodInterval ≃ₜ (B.cylinder h).sum (B.cylinder h') :=
    (B.cylinderHomeo h).sumCongr (B.cylinderHomeo h')
  let g := ((B.cylinderGlue h h').precomp e).postcomp (B.halves h h').symm
  have key : ∀ q, (B.cylinderGlue h h').proj (e q) = B.halves h h' (g.proj q) := fun q =>
    ((B.halves h h').apply_symm_apply _).symm
  have hg : ∀ (y : B) (v : unitInterval), (g.proj (Sum.inl (y, v))).1 = y ∧
      ((g.proj (Sum.inl (y, v))).2 : ℝ) = v / 2 ∧ (g.proj (Sum.inr (y, v))).1 = y ∧
      ((g.proj (Sum.inr (y, v))).2 : ℝ) = (1 + v) / 2 := by
    intro y v
    have := v.2.1; have := v.2.2
    have hl : g.proj (Sum.inl (y, v)) = (y, (⟨v / 2, by linarith, by linarith⟩ : unitInterval)) :=
      (B.halves h h').injective (((key _).symm).trans (Prod.ext rfl (Subtype.ext (by
        show ((iccHomeoI r s h).symm v : ℝ) = Manifold.halvesHomeo h h' _
        rw [iccHomeoI_symm_apply_coe, Manifold.halvesHomeo_apply,
          min_eq_left (by simp only; linarith), max_eq_right (by simp only; linarith)]
        ring))))
    have hr : g.proj (Sum.inr (y, v)) =
        (y, (⟨(1 + v) / 2, by linarith, by linarith⟩ : unitInterval)) :=
      (B.halves h h').injective (((key _).symm).trans (Prod.ext rfl (Subtype.ext (by
        show ((iccHomeoI s t h').symm v : ℝ) = Manifold.halvesHomeo h h' _
        rw [iccHomeoI_symm_apply_coe, Manifold.halvesHomeo_apply,
          min_eq_right (by simp only; linarith), max_eq_left (by simp only; linarith)]
        ring))))
    rw [hl, hr]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have := S.glue_map g (B.cylinderGlue h h') e (B.halves h h') key
    (S.sumEquiv _ _ (S.prod B hk c, S.prod B hk c))
  rw [S.glue_prod_interval B hk g hg c, Option.map_some,
    S.map_cylinder_prod B hk c (h.trans h') (B.halves h h') fun _ => rfl] at this
  exact (congrArg (S.glue _) (S.map_sumEquiv _ _ _ _).symm).trans this

/-- Product fields on adjacent sides assemble to the product field on the joint side. -/
theorem assembles_side : ∀ {k : ℕ} (Y : Manifold k) (hk : k ≤ n) (d : S.BoundaryValue Y)
    (h : r < s) (h' : s < t), S.Assembles
      (Sum.elim (fun p : Y.side h => ((p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.trans h'.le⟩) :
          Y.side (h.trans h')))
        (fun p : Y.side h' => (p.1, ⟨p.2.1, h.le.trans p.2.2.1, p.2.2.2⟩)))
      (S.sumEquiv _ _ (S.sideField Y hk d h, S.sideField Y hk d h'))
      (S.sideField Y hk d (h.trans h'))
  | 0, Y, hk, d, h, h' => by
    have hl : IsEmpty (Y.side h) := inferInstanceAs (IsEmpty (↥Y.rim × _))
    have hl' : IsEmpty (Y.side h') := inferInstanceAs (IsEmpty (↥Y.rim × _))
    have ht : IsEmpty (Y.side (h.trans h')) := inferInstanceAs (IsEmpty (↥Y.rim × _))
    have : IsEmpty ((Y.side h).sum (Y.side h')) := inferInstanceAs (IsEmpty (_ ⊕ _))
    let e : (Y.side h).sum (Y.side h') ≃ₜ Y.side (h.trans h') := Homeomorph.empty
    obtain ⟨u⟩ := S.nonempty_unique_field (Y.side (h.trans h')) hk ht
    refine ⟨.homeo e, fun p => isEmptyElim p, congrArg some ?_⟩
    exact (u.uniq _).trans (u.uniq _).symm
  | m + 1, Y, hk, d, h, h' => by
    refine ⟨.glue (Y.boundary.cylinderGlue h h') (.homeo (Homeomorph.refl _)), fun p => ?_,
      (congrArg (fun o => Option.bind o _) (S.glue_cylinder_prod Y.boundary hk d h h')).trans
        (congrArg some (S.map_refl _ _))⟩
    rcases p with p | p <;> rfl

end SystemOfFields

end BlobComplex

end
