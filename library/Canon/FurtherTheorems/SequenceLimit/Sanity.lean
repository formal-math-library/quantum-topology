/-
Tests for the homological order of a complex and for limits of sequences of complexes.
-/
import Canon.Lemmas.FurtherTheorems.SequenceLimit.Limit
import Canon.FurtherTheorems.SequenceLimit

/-!
# Tests: limits of sequences of complexes

The homological order is computed for complexes in one degree and is infinite exactly for
contractible complexes.  A sequence has a limit exactly when it is a Cauchy sequence, and then only
one.  A complex is the limit of any sequence that agrees with it in more and more degrees, a
sequence of identities has its terms as limits, and there are sequences without a limit.
-/

namespace FurtherTheorems.SequenceLimit

open CategoryTheory Limits

variable {V : Type*} [Category* V] [Preadditive V]

section Order

variable [HasZeroObject V]

/-- A nonzero object, as a complex in the degree `-k`, has order `k`. -/
theorem homologicalOrder_single {X : V} (hX : ¬ IsZero X) (k : ℤ) :
    homologicalOrder ((HomologicalComplex.single V (ComplexShape.up ℤ) (-k)).obj X) = k := by
  refine le_antisymm (iSup₂_le fun m hm => ?_) (le_homologicalOrder_iff.2 ⟨_, fun i hi =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega), ⟨HomotopyEquiv.refl _⟩⟩)
  by_contra hlt
  have hkm : k < m := by
    by_contra h
    exact hlt (by exact_mod_cast not_lt.1 h)
  obtain ⟨s, hs⟩ := isContractibleOn_of_le_homologicalOrder (le_homologicalOrder_iff.2 hm)
  have h := hs (-k) (by simpa using hkm)
  rw [HomologicalComplex.nullHomotopicMap_f_apply] at h
  simp only [HomologicalComplex.single_obj_d, zero_comp, comp_zero, add_zero] at h
  refine hX ((IsZero.iff_id_eq_zero _).2 ?_ : IsZero X)
  rw [← Iso.inv_hom_id (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-k) X),
    ← Category.id_comp (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-k) X).hom, ← h]
  simp

/-- The complexes of infinite order are the contractible ones. -/
theorem homologicalOrder_eq_top_iff {A : CochainComplex V ℤ} :
    homologicalOrder A = ⊤ ↔ Nonempty (Homotopy (𝟙 A) 0) := by
  constructor
  · intro h
    obtain ⟨B, hB, ⟨e⟩⟩ := le_homologicalOrder_iff.1 (h ▸ le_top : (0 : ℤ) ≤ homologicalOrder A)
    have hB' : B.IsContractibleOn Set.univ :=
      CochainComplex.isContractibleOn_univ_of_windows B hB fun m =>
        (isContractibleOn_of_le_homologicalOrder (m := 1 - m)
          (by rw [← homologicalOrder_eq_of_homotopyEquiv e, h]; exact le_top)).mono
            fun i (hi : m ≤ i) => by simp only [Set.mem_Ioi]; omega
    exact (hB'.of_homotopyEquiv e.symm).nonempty_homotopy
  · rintro ⟨h⟩
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := CochainComplex V ℤ)
    have hZ' : ∀ i, IsZero (Z.X i) := fun i =>
      (HomologicalComplex.eval V (ComplexShape.up ℤ) i).map_isZero hZ
    exact WithBot.eq_top_iff_forall_ge.2 fun m => le_homologicalOrder_iff.2 ⟨Z, fun i _ => hZ' i,
      ⟨0, 0, (Homotopy.ofEq comp_zero).trans h.symm, Homotopy.ofEq (hZ.eq_of_src _ _)⟩⟩

end Order

section Limit

variable [HasZeroObject V] [HasBinaryBiproducts V]

/-- The cone of a map has infinite order exactly when the map is a homotopy equivalence. -/
theorem homologicalOrder_mappingCone_eq_top_iff {A L : CochainComplex V ℤ} {g : A ⟶ L} :
    homologicalOrder (CochainComplex.mappingCone g) = ⊤ ↔
      HomologicalComplex.homotopyEquivalences V (ComplexShape.up ℤ) g := by
  rw [homologicalOrder_eq_top_iff, ← HomotopyCategory.isZero_quotient_obj_iff,
    ← HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences]
  exact Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished g)

/-- A complex that is homotopy equivalent to a limit is a limit. -/
theorem IsSequenceLimit.of_homotopyEquiv {A : ℕ → CochainComplex V ℤ} {f : ∀ i, A i ⟶ A (i + 1)}
    {L L' : CochainComplex V ℤ} (h : IsSequenceLimit A f L) (e : HomotopyEquiv L L') :
    IsSequenceLimit A f L' := by
  obtain ⟨g, hg, hg'⟩ := h
  refine ⟨fun i => g i ≫ e.hom, fun i => ?_, fun m => (hg' m).mono fun i hi => ?_⟩
  · obtain ⟨H⟩ := hg i
    exact ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans (H.compRight e.hom)⟩
  · rwa [homologicalOrder_mappingCone_eq (HomotopyEquiv.refl (A i)) e
      (Homotopy.ofEq (Category.id_comp (g i ≫ e.hom)).symm)] at hi

/-- The limits of a sequence of identities are the complexes equivalent to its terms. -/
theorem isSequenceLimit_id_iff {A L : CochainComplex V ℤ} :
    IsSequenceLimit (fun _ => A) (fun _ => 𝟙 A) L ↔ Nonempty (HomotopyEquiv A L) := by
  constructor
  · rintro ⟨g, hg, hg'⟩
    have h0 : ∀ i, Nonempty (Homotopy (g i) (g 0)) := fun i => by
      induction i with
      | zero => exact ⟨Homotopy.refl _⟩
      | succ i ih =>
        obtain ⟨H⟩ := hg i
        exact ih.map fun K => ((Homotopy.ofEq (Category.id_comp _).symm).trans H).trans K
    obtain ⟨e, -⟩ := homologicalOrder_mappingCone_eq_top_iff.1
      (WithBot.eq_top_iff_forall_ge.2 fun m => by
        obtain ⟨i, hi⟩ := (hg' m).exists
        obtain ⟨H⟩ := h0 i
        rwa [homologicalOrder_mappingCone_eq (HomotopyEquiv.refl A) (HomotopyEquiv.refl L)
          (g' := g 0) ((Homotopy.ofEq (Category.comp_id _)).trans
            (H.trans (Homotopy.ofEq (Category.id_comp _).symm)))] at hi)
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨fun _ => e.hom, fun i => ⟨Homotopy.ofEq (Category.id_comp _)⟩,
      fun m => Filter.Eventually.of_forall fun i =>
        (homologicalOrder_mappingCone_eq_top_iff.2 ⟨e, rfl⟩).symm ▸ le_top⟩

/-- **The limit is unique** up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_isSequenceLimit {A : ℕ → CochainComplex V ℤ}
    {f : ∀ i, A i ⟶ A (i + 1)} {L L' : CochainComplex V ℤ} (h : IsSequenceLimit A f L)
    (h' : IsSequenceLimit A f L') : Nonempty (HomotopyEquiv L L') :=
  h.nonempty_homotopyEquiv h'

/-- **A sequence has a limit if and only if it is a Cauchy sequence**: the orders of the cones of
its maps tend to infinity. -/
theorem exists_isSequenceLimit_iff_isCauchy {A : ℕ → CochainComplex V ℤ}
    (f : ∀ i, A i ⟶ A (i + 1)) : (∃ L, IsSequenceLimit A f L) ↔
      ∀ m : ℤ, ∀ᶠ i in Filter.atTop, m ≤ homologicalOrder (CochainComplex.mappingCone (f i)) :=
  exists_isSequenceLimit_iff

/-- A complex is the limit of a sequence that agrees with it in more and more degrees. -/
theorem isSequenceLimit_of_isIso {A : ℕ → CochainComplex V ℤ} {f : ∀ i, A i ⟶ A (i + 1)}
    {L : CochainComplex V ℤ} (g : ∀ i, A i ⟶ L) (hg : ∀ i, f i ≫ g (i + 1) = g i)
    (hiso : ∀ (i : ℕ) (j : ℤ), -i ≤ j → IsIso ((g i).f j)) : IsSequenceLimit A f L := by
  refine ⟨g, fun i => ⟨Homotopy.ofEq (hg i)⟩, fun m => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop m.toNat] with i hi
  refine isContractibleOn_Ioi_iff.1
    ((isContractibleOn_mappingCone (g i) (hiso i)).mono fun j (hj : -m < j) => ?_)
  simp only [Set.mem_Ici]
  omega

/-- The cone of a null-homotopic map out of a nonzero object in the degree `0` has order at most
`1`. -/
theorem not_two_le_homologicalOrder_mappingCone {X : V} (hX : ¬ IsZero X) {L : CochainComplex V ℤ}
    {g : (HomologicalComplex.single V (ComplexShape.up ℤ) 0).obj X ⟶ L} (hg : Homotopy g 0) :
    ¬ (2 : ℤ) ≤ homologicalOrder (CochainComplex.mappingCone g) := by
  rw [homologicalOrder_mappingCone_eq (g' := 0) (HomotopyEquiv.refl _) (HomotopyEquiv.refl L)
    ((Homotopy.ofEq (Category.comp_id g)).trans (hg.trans (Homotopy.ofEq comp_zero.symm)))]
  intro h
  obtain ⟨s, hs⟩ := isContractibleOn_of_le_homologicalOrder h
  have h1 := hs (-1) (by simp)
  rw [Homotopy.nullHomotopicMap_f (k₂ := -2) (k₀ := 0) (by simp) (by simp)] at h1
  have h2 := (CochainComplex.mappingCone.inl _).v 0 (-1) (by omega) ≫= (h1 =≫
    (CochainComplex.mappingCone.fst _).1.v (-1) 0 (by omega))
  simp [CochainComplex.mappingCone.inl_v_d_assoc _ 0 (-1) 1 (by omega) (by omega),
    CochainComplex.mappingCone.d_fst_v _ (-2) (-1) 0 (by omega) (by omega)] at h2
  exact hX (((IsZero.iff_id_eq_zero _).2 h2.symm).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm)

/-- Copies of a nonzero object, with zero maps, have no limit. -/
theorem not_isSequenceLimit_zero {X : V} (hX : ¬ IsZero X) (L : CochainComplex V ℤ) :
    ¬ IsSequenceLimit (fun _ => (HomologicalComplex.single V (ComplexShape.up ℤ) 0).obj X)
      (fun _ => 0) L := by
  rintro ⟨g, hg, hg'⟩
  obtain ⟨i, hi⟩ := (hg' 2).exists
  obtain ⟨H⟩ := hg i
  exact not_two_le_homologicalOrder_mappingCone hX (H.symm.trans (Homotopy.ofEq zero_comp)) hi

open ZeroObject in
/-- Alternating nonzero and zero complexes, with zero maps, have no limit. -/
theorem not_isSequenceLimit_alternating {X : V} (hX : ¬ IsZero X) (L : CochainComplex V ℤ) :
    ¬ IsSequenceLimit (fun i => (HomologicalComplex.single V (ComplexShape.up ℤ) 0).obj
      (if Even i then X else 0)) (fun _ => 0) L := by
  rintro ⟨g, hg, hg'⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hg' 2)
  obtain ⟨H⟩ := hg (2 * N)
  exact not_two_le_homologicalOrder_mappingCone (by rwa [if_pos (even_two_mul N)])
    (H.symm.trans (Homotopy.ofEq zero_comp)) (hN (2 * N) (by omega))

open ZeroObject in
/-- Copies of the object `X` in the degrees that satisfy `p`, with zero differentials. -/
noncomputable def copies (X : V) (p : ℤ → Prop) [DecidablePred p] : CochainComplex V ℤ where
  X i := if p i then X else 0
  d _ _ := 0

/-- The inclusion of the copies of `X` in fewer degrees. -/
noncomputable def copiesMap (X : V) {p q : ℤ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i → q i) : copies X p ⟶ copies X q where
  f i := if hi : p i then eqToHom (by simp [copies, hi, h i hi]) else 0
  comm' _ _ _ := comp_zero.trans zero_comp.symm

open ZeroObject in
/-- Copies of an object in all degrees `≤ 0` are the limit of its copies in the degrees from `-i` to
`0`. -/
theorem isSequenceLimit_copies (X : V) :
    IsSequenceLimit (fun i : ℕ => copies X fun j => -i ≤ j ∧ j ≤ 0)
      (fun i => copiesMap X fun j hj => ⟨by push_cast; omega, hj.2⟩) (copies X fun j => j ≤ 0) := by
  refine isSequenceLimit_of_isIso (fun i => copiesMap X fun j hj => hj.2) (fun i => ?_)
    fun i j hj => ?_
  · ext j
    by_cases hj : -i ≤ j ∧ j ≤ 0
    · have hj' : -((i + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ 0 := ⟨by push_cast; omega, hj.2⟩
      simp only [HomologicalComplex.comp_f, copiesMap, dif_pos hj, dif_pos hj', eqToHom_trans]
    · simp only [HomologicalComplex.comp_f, copiesMap, dif_neg hj, zero_comp]
  · by_cases h0 : j ≤ 0
    · simp only [copiesMap, hj, h0, and_self, dif_pos]
      infer_instance
    · have h1 : IsZero ((copies X fun j => -i ≤ j ∧ j ≤ 0).X j) := by
        simpa [copies, h0] using isZero_zero V
      have h2 : IsZero ((copies X fun j => j ≤ 0).X j) := by
        simpa [copies, h0] using isZero_zero V
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩

end Limit

end FurtherTheorems.SequenceLimit
