/-
Equivalent decorated curves have the same type D structures.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Transfer
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Unwinding

/-!
# The type D structures of an equivalence class

Each step in the equivalence of collections (moving, reversing, unwinding a component or joining
two) keeps the type D structures.  As these determine the curves that are no proper powers, two such
curves are equivalent only if they are freely homotopic, possibly reversed, with conjugate local
systems.

## Main statements

* `BorderedFloer.CurveUniqueness.isTypeDOfCurves_iff_of_winding`: unwinding the components.
* `BorderedFloer.CurveUniqueness.isTypeDOfCurves_iff_of_sum`: adding local systems on one curve.
* `BorderedFloer.CurveUniqueness.exists_conj_of_isEquivalent`: equivalent curves.
* `BorderedFloer.CurveUniqueness.isTypeDOfCurves_of_isEquivalent`: equivalent collections.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

variable {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} {r r' : ℕ}

/-- A type D structure of curves is that of their words. -/
theorem exists_wordTypeD {C : Fin r → DecoratedCurve} (h : IsTypeDOfCurves N C H) :
    ∃ (k : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c)),
      (∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c))) ∧
        N.IsHomotopyEquivalent (wordTypeD w hw fun c => (C c).monodromy) := by
  obtain ⟨-, k, w, N', hw, hidem, hδ, heq⟩ := h
  exact ⟨k, w, fun c => (hw c).1, fun c => (hw c).2, CurveExistence.isHomotopyEquivalent_trans heq
    (isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun x => (hidem x).symm)
      fun x y => by rw [hδ]; rfl)⟩

/-- Curves with words have the type D structure of their words. -/
theorem isTypeDOfCurves_of_wordTypeD (hH : IsTorusChange H) {C : Fin r → DecoratedCurve}
    {k : Fin r → ℕ} {w : ∀ c, Fin (k c + 1) → ZMod 4} (hw : ∀ c, IsReducedWord (w c))
    (hcurve : ∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c)))
    (heq : N.IsHomotopyEquivalent (wordTypeD w hw fun c => (C c).monodromy)) :
    IsTypeDOfCurves N C H :=
  ⟨hH, k, w, _, fun c => ⟨hw c, hcurve c⟩, fun _ => rfl, rfl, heq⟩

/-- The curve of a word run round several times is that of the repetition. -/
theorem isFreelyHomotopic_repeatWord {l : ℕ} (v : Fin (l + 1) → ZMod 4) (s : ℕ) :
    IsFreelyHomotopic (fun t => wordCurve v ((s + 1 : ℕ) * t)) (wordCurve (repeatWord v s)) := by
  obtain ⟨σ, hσ⟩ := exists_isSheet_of_isClosedCurve (isClosedCurve_wordCurve v)
  refine (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_comp_mul (isClosedCurve_wordCurve v) _)
    (isClosedCurve_wordCurve _)).2 ?_
  have h := (holonomy_eq hσ (isClosedCurve_wordCurve v)).symm.trans (holonomy_wordCurve v)
  rw [ConjClasses.mk_eq_mk_iff_isConj] at h
  rw [holonomy_comp_mul hσ (isClosedCurve_wordCurve v), holonomy_repeatWord,
    ConjClasses.mk_eq_mk_iff_isConj]
  obtain ⟨a, ha⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨a, by rw [← conj_pow, ha]⟩

/-- The monodromy of the repetition of a word is the unwound one. -/
theorem windMatrix_apply {n : ℕ} (s : ℕ) (Φ : GL (Fin n) (ZMod 2))
    (y z : Fin (s + 1) × Fin n) :
    (windMatrix s Φ).1 (finProdFinEquiv y) (finProdFinEquiv z) =
      unwoundMonodromy (s + 1) Φ.1 y z := by
  show ((windProd s Φ).1.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
    (finProdFinEquiv y) (finProdFinEquiv z) = _
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, windProd, arcMatrix,
    Matrix.of_apply, unwoundMonodromy]
  obtain ⟨a, p⟩ := y
  obtain ⟨b, q⟩ := z
  have hb : b = Fin.last s ↔ (b : ℕ) + 1 = s + 1 := by simp [Fin.ext_iff]
  have hab : a = b + 1 ↔ if b = Fin.last s then (a : ℕ) = 0 else (a : ℕ) = b + 1 := by
    rw [Fin.ext_iff, Fin.val_add_one]
    split_ifs <;> rfl
  by_cases h : b = Fin.last s
  · rw [if_pos h] at hab
    have := hb.1 h
    simp only [hab, if_pos h]
    split_ifs <;> first | rfl | omega
  · rw [if_neg h] at hab
    simp only [hab, if_neg h]
    have := hb.not.1 h
    split_ifs <;> first | rfl | omega

/-- **Unwinding the components** keeps the type D structures. -/
theorem isTypeDOfCurves_iff_of_winding (hH : IsTorusChange H) {C C' : Fin r → DecoratedCurve}
    (h : ∀ c, ∃ (s : ℕ) (ε : (Fin (s + 1) × Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2]
        (Fin (C' c).rank → ZMod 2)),
      IsFreelyHomotopic (C c).curve (fun t => (C' c).curve ((s + 1 : ℕ) * t)) ∧
        ∀ v, ε ((unwoundMonodromy (s + 1) (C c).monodromy.val).mulVec v) =
          (C' c).monodromy.val.mulVec (ε v)) :
    IsTypeDOfCurves N C H ↔ IsTypeDOfCurves N C' H := by
  choose s ε hcur hε using h
  have hcurH : ∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
      (fun t => H.symm ((C' c).curve ((s c + 1 : ℕ) * t))) := fun c =>
    isFreelyHomotopic_torusChange (isTorusChange_symm hH) (hcur c)
  have key : ∀ (k l : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
      (v : ∀ c, Fin (l c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
      (hv : ∀ c, IsReducedWord (v c)),
      (∀ c, IsFreelyHomotopic (wordCurve (w c)) (wordCurve (repeatWord (v c) (s c)))) →
        (wordTypeD w hw fun c => (C c).monodromy).IsHomotopyEquivalent
          (wordTypeD v hv fun c => (C' c).monodromy) := by
    intro k l w v hw hv hhom
    choose pos hletter hpos using fun c =>
      exists_pos_of_parallel (hw c) (isReducedWord_repeatWord (hv c) (s c)) true (hhom c)
    let F : WordFold w (fun c => (C c).monodromy) (fun c => repeatWord (v c) (s c))
        (fun c => (C c).monodromy) :=
      { image := id
        dir := fun _ => true
        pos := pos
        letter := hletter
        pos_add_one := hpos
        mark := fun c => (pos c).symm (Fin.last _)
        pos_mark := fun c => (pos c).apply_symm_apply _
        sum := fun b =>
          { toFun := fun x => x ⟨b, rfl⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun u c i => u (Fin.cast (congrArg (fun d => (C d).rank) c.2) i)
            left_inv := fun x => funext fun ⟨c, hc⟩ => by cases hc; rfl
            right_inv := fun _ => rfl }
        sum_single := by rintro b ⟨c, rfl⟩ u; simp }
    let F' : WordFold v (fun c => windMatrix (s c) (C c).monodromy) v
        (fun c => (C' c).monodromy) :=
      { image := id
        dir := fun _ => true
        pos := fun _ => Equiv.refl _
        letter := fun _ _ => rfl
        pos_add_one := fun _ _ => rfl
        mark := fun _ => Fin.last _
        pos_mark := fun _ => rfl
        sum := fun b =>
          { toFun := fun x => ε b fun y => x ⟨b, rfl⟩ (finProdFinEquiv y)
            map_add' := fun x y => (ε b).map_add (fun z => x ⟨b, rfl⟩ (finProdFinEquiv z))
              fun z => y ⟨b, rfl⟩ (finProdFinEquiv z)
            map_smul' := fun a x => (ε b).map_smul a fun z => x ⟨b, rfl⟩ (finProdFinEquiv z)
            invFun := fun u c i => (ε b).symm u (finProdFinEquiv.symm
              (Fin.cast (congrArg (fun d => (s d + 1) * (C d).rank) c.2) i))
            left_inv := fun x => funext fun ⟨c, hc⟩ => funext fun i => by
              cases hc
              simp only [LinearEquiv.symm_apply_apply]
              exact congrArg _ (finProdFinEquiv.apply_symm_apply i)
            right_inv := fun u => by simp }
        sum_single := by
          rintro b ⟨c, rfl⟩ u
          simp only [if_true, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.single_eq_same, id_eq]
          rw [← hε]
          refine congrArg _ (funext fun y => ?_)
          simp only [Matrix.mulVec, dotProduct]
          rw [← finProdFinEquiv.sum_comp]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [windMatrix_apply] }
    exact CurveExistence.isHomotopyEquivalent_trans
      (F.isHomotopyEquivalent hw (fun c => isReducedWord_repeatWord (hv c) _) _ (fun _ => rfl) rfl
        (wordTypeD _ (fun c => isReducedWord_repeatWord (hv c) _) fun c => (C c).monodromy)
        (fun _ => rfl) rfl)
      (CurveExistence.isHomotopyEquivalent_trans
        (isHomotopyEquivalent_repeatWord s v hv fun c => (C c).monodromy)
        (F'.isHomotopyEquivalent hv hv _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl))
  refine ⟨fun hN => ?_, fun hN => ?_⟩
  · obtain ⟨k, w, hw, hwc, heq⟩ := exists_wordTypeD hN
    have hclosed : ∀ c, IsClosedCurve fun t => H.symm ((C' c).curve t) := fun c =>
      (isClosedCurve_of_isFreelyHomotopic (isFreelyHomotopic_torusChange (isTorusChange_symm hH)
        (isFreelyHomotopic_refl (C' c).isImmersed.1))).1
    choose l v hv hvc using fun c => exists_isReducedWord (hclosed c) fun x hx => by
      have h1 := isFreelyHomotopic_trans (isFreelyHomotopic_symm (hwc c))
        (isFreelyHomotopic_trans (hcurH c) (isFreelyHomotopic_comp_mul hx (s c + 1)))
      exact holonomy_wordCurve_ne_one (hw c)
        ((isNullHomotopic_iff (isClosedCurve_wordCurve (w c))).1 ⟨x, h1⟩)
    refine isTypeDOfCurves_of_wordTypeD hH hv hvc
      (CurveExistence.isHomotopyEquivalent_trans heq (key k l w v hw hv fun c => ?_))
    exact isFreelyHomotopic_trans (isFreelyHomotopic_symm (hwc c))
      (isFreelyHomotopic_trans (hcurH c) (isFreelyHomotopic_trans
        (isFreelyHomotopic_comp_mul (hvc c) _) (isFreelyHomotopic_repeatWord _ _)))
  · obtain ⟨l, v, hv, hvc, heq⟩ := exists_wordTypeD hN
    have hw : ∀ c, IsReducedWord (repeatWord (v c) (s c)) := fun c =>
      isReducedWord_repeatWord (hv c) _
    refine isTypeDOfCurves_of_wordTypeD (k := fun c => l c + s c * (l c + 1)) hH hw (fun c =>
      isFreelyHomotopic_trans (hcurH c) (isFreelyHomotopic_trans
        (isFreelyHomotopic_comp_mul (hvc c) _) (isFreelyHomotopic_repeatWord _ _))) ?_
    exact CurveExistence.isHomotopyEquivalent_trans heq (CurveExistence.isHomotopyEquivalent_symm
      (key _ l _ v hw hv fun c => isFreelyHomotopic_refl (isClosedCurve_wordCurve _)))

/-- **Adding the local systems of components on one curve** keeps the type D structures. -/
theorem isTypeDOfCurves_iff_of_sum (hH : IsTorusChange H) {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (f : Fin r → Fin r') (hf : Function.Surjective f)
    (hcur : ∀ c, IsFreelyHomotopic (C c).curve (C' (f c)).curve)
    (e : ∀ b, ((c : {c // f c = b}) → Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (C' b).rank → ZMod 2))
    (he : ∀ b (c : {c // f c = b}) u, e b (Pi.single c ((C c).monodromy.val.mulVec u)) =
      (C' b).monodromy.val.mulVec (e b (Pi.single c u))) :
    IsTypeDOfCurves N C H ↔ IsTypeDOfCurves N C' H := by
  have hcurH : ∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
      (fun t => H.symm ((C' (f c)).curve t)) := fun c =>
    isFreelyHomotopic_torusChange (isTorusChange_symm hH) (hcur c)
  have key : ∀ (k : Fin r → ℕ) (l : Fin r' → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
      (u : ∀ b, Fin (l b + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
      (hu : ∀ b, IsReducedWord (u b)),
      (∀ c, IsFreelyHomotopic (wordCurve (w c)) (wordCurve (u (f c)))) →
        (wordTypeD w hw fun c => (C c).monodromy).IsHomotopyEquivalent
          (wordTypeD u hu fun b => (C' b).monodromy) := by
    intro k l w u hw hu hhom
    choose pos hletter hpos using fun c =>
      exists_pos_of_parallel (hw c) (hu (f c)) true (hhom c)
    let F : WordFold w (fun c => (C c).monodromy) u (fun b => (C' b).monodromy) :=
      { image := f
        dir := fun _ => true
        pos := pos
        letter := hletter
        pos_add_one := hpos
        mark := fun c => (pos c).symm (Fin.last _)
        pos_mark := fun c => (pos c).apply_symm_apply _
        sum := e
        sum_single := fun b c v => by simpa using he b c v }
    exact F.isHomotopyEquivalent hw hu _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl
  refine ⟨fun hN => ?_, fun hN => ?_⟩
  · obtain ⟨k, w, hw, hwc, heq⟩ := exists_wordTypeD hN
    choose rep hrep using hf
    have hu : ∀ b, IsFreelyHomotopic (fun t => H.symm ((C' b).curve t))
        (wordCurve (w (rep b))) := fun b => by
      have h := hcurH (rep b)
      rw [hrep] at h
      exact isFreelyHomotopic_trans (isFreelyHomotopic_symm h) (hwc _)
    refine isTypeDOfCurves_of_wordTypeD hH (fun b => hw (rep b)) hu
      (CurveExistence.isHomotopyEquivalent_trans heq (key k _ w _ hw _ fun c => ?_))
    exact isFreelyHomotopic_trans (isFreelyHomotopic_symm (hwc c))
      (isFreelyHomotopic_trans (hcurH c) (hu (f c)))
  · obtain ⟨l, u, hu, huc, heq⟩ := exists_wordTypeD hN
    exact isTypeDOfCurves_of_wordTypeD hH (fun c => hu (f c))
      (fun c => isFreelyHomotopic_trans (hcurH c) (huc (f c)))
      (CurveExistence.isHomotopyEquivalent_trans heq (CurveExistence.isHomotopyEquivalent_symm
        (key _ l _ u _ hu fun c => isFreelyHomotopic_refl (isClosedCurve_wordCurve _))))

/-- The order of the components does not matter. -/
theorem isTypeDOfCurves_of_perm {C : Fin r → DecoratedCurve} {D : Fin r' → DecoratedCurve}
    (hperm : (List.ofFn C : Multiset DecoratedCurve) = List.ofFn D) (hN : IsTypeDOfCurves N C H) :
    IsTypeDOfCurves N D H := by
  classical
  have hfib : ∀ a, Nonempty ({i // C i = a} ≃ {j // D j = a}) := fun a =>
    ⟨Fintype.equivOfCardEq (by
      have hcount := congrArg (Multiset.count a) hperm
      rw [← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.count_map,
        Multiset.count_map] at hcount
      simpa [Fintype.card_subtype, Finset.card_def, eq_comm] using hcount)⟩
  refine isTypeDOfCurves_of_equiv hN hN.1 (Equiv.ofFiberEquiv fun a => (hfib a).some) fun c => ?_
  have hc : D (Equiv.ofFiberEquiv (fun a => (hfib a).some) c) = C c :=
    Equiv.ofFiberEquiv_map _ c
  rw [hc]
  exact ⟨LinearEquiv.refl _ _, Or.inl ⟨isFreelyHomotopic_torusChange (isTorusChange_symm hN.1)
    (isFreelyHomotopic_refl (C c).isImmersed.1), fun _ => rfl⟩⟩

/-- A step between collections keeps the type D structures. -/
theorem exists_isTypeDOfCurves_iff_of_collectionStep (hH : IsTorusChange H)
    {S T : Multiset DecoratedCurve} (h : CollectionStep S T) :
    (∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = S ∧
        IsTypeDOfCurves N C H) ↔
      ∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = T ∧
        IsTypeDOfCurves N C H := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨u, rfl⟩ := Quot.exists_rep U
  have reduce : ∀ {n : ℕ} (D : Fin n → DecoratedCurve) (S : Multiset DecoratedCurve),
      (List.ofFn D : Multiset DecoratedCurve) = S →
      ((∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = S ∧
        IsTypeDOfCurves N C H) ↔ IsTypeDOfCurves N D H) := fun D S hD =>
    ⟨fun ⟨_, C, hC, hN⟩ => isTypeDOfCurves_of_perm (hC.trans hD.symm) hN,
      fun hN => ⟨_, D, hD, hN⟩⟩
  have henum : ∀ a : DecoratedCurve,
      (List.ofFn (Fin.cons a u.get : Fin (u.length + 1) → DecoratedCurve) :
        Multiset DecoratedCurve) = a ::ₘ Quot.mk _ u := fun a => by
    simp [List.ofFn_succ]
  have hself : ∀ (a : DecoratedCurve),
      ∃ (s : ℕ) (ε : (Fin (s + 1) × Fin a.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin a.rank → ZMod 2)),
        IsFreelyHomotopic a.curve (fun t => a.curve ((s + 1 : ℕ) * t)) ∧
          ∀ v, ε ((unwoundMonodromy (s + 1) a.monodromy.val).mulVec v) =
            a.monodromy.val.mulVec (ε v) := fun a => by
    refine ⟨0,
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.uniqueProd (Fin a.rank) (Fin 1)).symm,
      by simpa using isFreelyHomotopic_refl a.isImmersed.1, fun v => funext fun i => ?_⟩
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct,
      unwoundMonodromy, Fintype.sum_prod_type]
  rcases hU with ⟨c, c', hstep, rfl, rfl⟩ | ⟨c₁, c₂, c, hjoin, rfl, rfl⟩
  · rw [reduce _ _ (henum c), reduce _ _ (henum c')]
    rcases hstep with ⟨e, he⟩ | ⟨m, e, hm, hcur, he⟩
    · have hrefl : ∀ i, IsFreelyHomotopic (fun t => H.symm ((u.get i).curve t))
          (fun t => H.symm ((u.get i).curve t)) := fun i =>
        isFreelyHomotopic_torusChange (isTorusChange_symm hH)
          (isFreelyHomotopic_refl (u.get i).isImmersed.1)
      refine ⟨fun hN => isTypeDOfCurves_of_equiv hN hH (Equiv.refl _) (Fin.cases ?_ fun i => ?_),
        fun hN => isTypeDOfCurves_of_equiv hN hH (Equiv.refl _) (Fin.cases ?_ fun i => ?_)⟩
      · refine ⟨e, he.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩⟩ <;>
          exact isFreelyHomotopic_torusChange (isTorusChange_symm hH)
            (isFreelyHomotopic_of_isRegularlyHomotopic h.1)
      · exact ⟨LinearEquiv.refl _ _, Or.inl ⟨hrefl i, fun _ => rfl⟩⟩
      · show ∃ Λ : (Fin c'.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c.rank → ZMod 2),
          (IsFreelyHomotopic (fun t => H.symm (c'.curve t)) (fun t => H.symm (c.curve t)) ∧
              ∀ v, Λ (c'.monodromy.val.mulVec v) = c.monodromy.val.mulVec (Λ v)) ∨
            (IsFreelyHomotopic (fun t => H.symm (c'.curve t)) (fun t => H.symm (c.curve (-t))) ∧
              ∀ v, Λ (c'.monodromy.val.mulVec v) = (c.monodromy⁻¹).val.mulVec (Λ v))
        refine ⟨e.symm, he.imp (fun h => ⟨?_, fun v => ?_⟩) fun h => ⟨?_, fun v => ?_⟩⟩
        · exact isFreelyHomotopic_torusChange (isTorusChange_symm hH)
            (isFreelyHomotopic_symm (isFreelyHomotopic_of_isRegularlyHomotopic h.1))
        · exact e.symm_apply_eq.2 (by simpa using (h.2 (e.symm v)).symm)
        · have h1 := isFreelyHomotopic_reverse
            (isFreelyHomotopic_symm (isFreelyHomotopic_of_isRegularlyHomotopic h.1))
          simp only [neg_neg] at h1
          exact isFreelyHomotopic_torusChange (isTorusChange_symm hH) h1
        · refine e.symm_apply_eq.2 ?_
          have h2 := h.2 ((c.monodromy⁻¹).val.mulVec (e.symm v))
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec, LinearEquiv.apply_symm_apply] at h2
          conv_lhs => rw [h2]
          simp [Matrix.mulVec_mulVec]
      · exact ⟨LinearEquiv.refl _ _, Or.inl ⟨hrefl i, fun _ => rfl⟩⟩
    · obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
      exact isTypeDOfCurves_iff_of_winding hH (Fin.cases
        ⟨s, e, isFreelyHomotopic_of_isRegularlyHomotopic hcur, he⟩ fun i => hself _)
  · have h₂ : (List.ofFn (Fin.cons c₁ (Fin.cons c₂ u.get) :
        Fin (u.length + 1 + 1) → DecoratedCurve) : Multiset DecoratedCurve) =
          c₁ ::ₘ c₂ ::ₘ Quot.mk _ u := by
      simp [List.ofFn_succ]
    rw [reduce _ _ h₂, reduce _ _ (henum c)]
    obtain ⟨hcur₁, hcur₂, E, hE⟩ := hjoin
    let C : Fin (u.length + 1 + 1) → DecoratedCurve := Fin.cons c₁ (Fin.cons c₂ u.get)
    let C' : Fin (u.length + 1) → DecoratedCurve := Fin.cons c u.get
    let f : Fin (u.length + 1 + 1) → Fin (u.length + 1) := Fin.cases 0 id
    have hf : Function.Surjective f := fun b => ⟨b.succ, rfl⟩
    have hzero : ∀ x : {x // f x = 0}, x = ⟨0, rfl⟩ ∨ x = ⟨Fin.succ 0, rfl⟩ := by
      rintro ⟨x, hx⟩
      induction x using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr (Subtype.ext (congrArg Fin.succ hx))
    have hsucc : ∀ j : Fin u.length, ∀ x : {x // f x = j.succ}, x = ⟨j.succ.succ, rfl⟩ := by
      rintro j ⟨x, hx⟩
      induction x using Fin.cases with
      | zero => exact absurd hx (Fin.succ_ne_zero j).symm
      | succ i => exact Subtype.ext (congrArg Fin.succ hx)
    have hsame : ∀ b (x : {x // f x = b}) (w : Fin (C x).rank → ZMod 2),
        (Pi.single x w : (y : {x // f x = b}) → Fin (C y).rank → ZMod 2) x = w := fun b x w =>
      Pi.single_eq_same (M := fun y : {x // f x = b} => Fin (C y).rank → ZMod 2) x w
    have hoff : ∀ b (x y : {x // f x = b}) (w : Fin (C x).rank → ZMod 2), y ≠ x →
        (Pi.single x w : (y : {x // f x = b}) → Fin (C y).rank → ZMod 2) y = 0 :=
      fun b x y w h =>
        Pi.single_eq_of_ne (M := fun y : {x // f x = b} => Fin (C y).rank → ZMod 2) h w
    have hsum : ∀ b, ∃ e : ((x : {x // f x = b}) → Fin (C x).rank → ZMod 2) ≃ₗ[ZMod 2]
        (Fin (C' b).rank → ZMod 2), ∀ (x : {x // f x = b}) v,
        e (Pi.single x ((C x).monodromy.val.mulVec v)) =
          (C' b).monodromy.val.mulVec (e (Pi.single x v)) := by
      refine Fin.cases ?_ fun j => ?_
      · let p : ((x : {x // f x = 0}) → Fin (C x).rank → ZMod 2) →ₗ[ZMod 2]
            ((Fin c₁.rank → ZMod 2) × (Fin c₂.rank → ZMod 2)) :=
          { toFun := fun g => (g ⟨0, rfl⟩, g ⟨Fin.succ 0, rfl⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hne : (⟨0, rfl⟩ : {x // f x = 0}) ≠ ⟨Fin.succ 0, rfl⟩ := fun h =>
          Fin.succ_ne_zero (0 : Fin (u.length + 1)) (congrArg Subtype.val h).symm
        have hp : Function.Bijective p := by
          refine ⟨fun g g' h => funext fun x => ?_, fun q => ?_⟩
          · rcases hzero x with rfl | rfl
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h
          · refine ⟨Pi.single (⟨0, rfl⟩ : {x // f x = 0}) q.1 +
              Pi.single (⟨Fin.succ 0, rfl⟩ : {x // f x = 0}) q.2, Prod.ext ?_ ?_⟩
            · exact (congrArg₂ (· + ·) (hsame 0 ⟨0, rfl⟩ q.1)
                (hoff 0 ⟨Fin.succ 0, rfl⟩ ⟨0, rfl⟩ q.2 hne)).trans
                (add_zero (q.1 : Fin c₁.rank → ZMod 2))
            · exact (congrArg₂ (· + ·) (hoff 0 ⟨0, rfl⟩ ⟨Fin.succ 0, rfl⟩ q.1 hne.symm)
                (hsame 0 ⟨Fin.succ 0, rfl⟩ q.2)).trans
                (zero_add (q.2 : Fin c₂.rank → ZMod 2))
        refine ⟨(LinearEquiv.ofBijective p hp).trans E, fun x v => ?_⟩
        show E (p _) = c.monodromy.val.mulVec (E (p _))
        rcases hzero x with rfl | rfl
        · have h1 : ∀ w, p (Pi.single (⟨0, rfl⟩ : {x // f x = 0}) w) = (w, 0) := fun w =>
            Prod.ext (hsame 0 _ w) (hoff 0 _ _ w hne.symm)
          rw [h1, h1]
          have h2 := hE v 0
          rw [Matrix.mulVec_zero] at h2
          exact h2
        · have h1 : ∀ w, p (Pi.single (⟨Fin.succ 0, rfl⟩ : {x // f x = 0}) w) = (0, w) :=
            fun w => Prod.ext (hoff 0 _ _ w hne) (hsame 0 _ w)
          rw [h1, h1]
          have h2 := hE 0 v
          rw [Matrix.mulVec_zero] at h2
          exact h2
      · let p : ((x : {x // f x = j.succ}) → Fin (C x).rank → ZMod 2) →ₗ[ZMod 2]
            (Fin (u.get j).rank → ZMod 2) :=
          LinearMap.proj (⟨j.succ.succ, rfl⟩ : {x // f x = j.succ})
        have hp : Function.Bijective p := by
          refine ⟨fun g g' h => funext fun x => ?_, fun q => ?_⟩
          · obtain rfl := hsucc j x
            exact h
          · exact ⟨Pi.single (⟨j.succ.succ, rfl⟩ : {x // f x = j.succ}) q,
              hsame j.succ ⟨j.succ.succ, rfl⟩ q⟩
        refine ⟨LinearEquiv.ofBijective p hp, fun x v => ?_⟩
        obtain rfl := hsucc j x
        exact (hsame j.succ _ _).trans (congrArg _ (hsame j.succ _ v).symm)
    choose e he using hsum
    refine isTypeDOfCurves_iff_of_sum hH f hf ?_ e he
    exact Fin.cases (isFreelyHomotopic_of_isRegularlyHomotopic hcur₁) (Fin.cases
      (isFreelyHomotopic_of_isRegularlyHomotopic hcur₂)
      fun j => isFreelyHomotopic_refl (u.get j).isImmersed.1)

/-- **Equivalent curves that are no proper powers** are freely homotopic, possibly reversed, and
have conjugate local systems, one inverted then. -/
theorem exists_conj_of_isEquivalent {c c' : DecoratedCurve} (hc : ¬ c.IsProperPower)
    (hc' : ¬ c'.IsProperPower) (h : DecoratedCurve.IsEquivalent {c} {c'}) :
    ∃ Λ : (Fin c.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c'.rank → ZMod 2),
      (IsFreelyHomotopic c.curve c'.curve ∧
          ∀ v, Λ (c.monodromy.val.mulVec v) = c'.monodromy.val.mulVec (Λ v)) ∨
        (IsFreelyHomotopic c.curve (fun t => c'.curve (-t)) ∧
          ∀ v, Λ (c.monodromy.val.mulVec v) = (c'.monodromy⁻¹).val.mulVec (Λ v)) := by
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  obtain ⟨k, w, hw, hcw⟩ := exists_isReducedWord c.isImmersed.1 (not_isFreelyHomotopic_const hc)
  let N := wordTypeD (fun _ : Fin 1 => w) (fun _ => hw) fun _ => c.monodromy
  suffices key : ∀ S T, Relation.EqvGen CollectionStep S T →
      ((∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = S ∧
          IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) ↔
        ∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = T ∧
          IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) by
    have h₁ : IsTypeDOfCurves N (fun _ : Fin 1 => c) (Homeomorph.refl (ℝ × ℝ)) :=
      isTypeDOfCurves_of_wordTypeD hrefl (fun _ => hw) (fun _ => hcw)
        (CurveExistence.isHomotopyEquivalent_refl _)
    obtain ⟨r, C, hC, hN⟩ := (key _ _ h).1 ⟨1, fun _ => c, by simp [List.ofFn_succ], h₁⟩
    have h₂ : IsTypeDOfCurves N (fun _ : Fin 1 => c') (Homeomorph.refl (ℝ × ℝ)) :=
      isTypeDOfCurves_of_perm (hC.trans (by simp [List.ofFn_succ])) hN
    obtain ⟨σ, hσ⟩ := exists_equiv_of_isTypeDOfCurves₂ (fun _ => hc)
      (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => hc')
      (fun a b hab => absurd (Subsingleton.elim a b) hab) h₁ h₂
    exact hσ 0
  intro S T hST
  induction hST with
  | rel a b hab => exact exists_isTypeDOfCurves_iff_of_collectionStep hrefl hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih ih' => exact ih.trans ih'

/-- Componentwise equivalent collections without proper powers have the same type D
structures. -/
theorem isTypeDOfCurves_of_isEquivalent {C C' : Fin r → DecoratedCurve}
    (hC : ∀ c, ¬ (C c).IsProperPower) (hC' : ∀ c, ¬ (C' c).IsProperPower)
    (he : ∀ c, DecoratedCurve.IsEquivalent {C c} {C' c}) (hN : IsTypeDOfCurves N C H) :
    IsTypeDOfCurves N C' H := by
  refine isTypeDOfCurves_of_equiv hN hN.1 (Equiv.refl _) fun c => ?_
  obtain ⟨Λ, hΛ⟩ := exists_conj_of_isEquivalent (hC c) (hC' c) (he c)
  exact ⟨Λ, hΛ.imp
    (fun h => ⟨isFreelyHomotopic_torusChange (isTorusChange_symm hN.1) h.1, h.2⟩)
    fun h => ⟨isFreelyHomotopic_torusChange (isTorusChange_symm hN.1) h.1, h.2⟩⟩

end BorderedFloer.CurveUniqueness
