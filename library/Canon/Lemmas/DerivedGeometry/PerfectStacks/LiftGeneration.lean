import Canon.Lemmas.DerivedGeometry.PerfectStacks.LiftPowers
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalSections

/-!
# A power of a classical section lifts, and the twists see the open where it is invertible

Let idempotent objects `U i` of a symmetric monoidal triangulated category detect zero objects
together (the structure sheaves of the members of an affine open cover), let `P` be a commutative
monoid (the powers of a line bundle) and `f i` compatible sections of `P ⊗ U i` (a section on the
classical truncation), each of which localises at the member `U o` (the affine locus where the
section is invertible).  Adding the members to `U o` one at a time, a power of the family is the
restriction of a section of `P` itself, as on an overlap the difference of two lifts is killed by
powers of both.  Inverting it shows that if no map from the unit meets `P ⊗ N` then none meets
`U o ⊗ N`.  No obstruction theory and no finiteness of cohomology is used.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_lift_pow`: lifts of powers on unions.
* `DerivedGeometry.PerfectStacks.eq_zero_of_ample_section`: generation.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open scoped MonObj ZeroObject

universe v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] [SymmetricCategory C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [MonoidalPreadditive C] [SymmetricCategory C] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated] in
/-- Shifts of local objects are local. -/
lemma isIso_whiskerRight_shift {A N : C} {a : 𝟙_ C ⟶ A} (ha : IsIdempotentObject a)
    [IsIso (a ▷ N)] (n : ℤ) : IsIso (a ▷ (N⟦n⟧)) :=
  isIso_whiskerRight_of_retract
    (Retract.ofIso ((shiftFunctor C n).mapIso ((λ_ N).symm ≪≫ asIso (a ▷ N)) ≪≫
      (((tensorLeft A).commShiftIso n).app N).symm))
    (ha.isIso_whiskerRight_tensor _)

section Tensor

variable {A B : C} [MonObj A] [MonObj B]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [MonoidalPreadditive C] [∀ M : C, (tensorLeft M).CommShift ℤ]
  [∀ M : C, (tensorLeft M).IsTriangulated] [∀ M : C, (tensorRight M).CommShift ℤ]
  [∀ M : C, (tensorRight M).IsTriangulated] in
/-- The unit of a product of monoids through the first factor. -/
lemma one_comp_inl : η[A] ≫ (ρ_ A).inv ≫ A ◁ η[B] = η[A ⊗ B] := by
  simp only [MonObj.tensorObj.one_def]
  rw [tensorHom_def, rightUnitor_inv_naturality_assoc, unitors_inv_equal]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [MonoidalPreadditive C] [∀ M : C, (tensorLeft M).CommShift ℤ]
  [∀ M : C, (tensorLeft M).IsTriangulated] [∀ M : C, (tensorRight M).CommShift ℤ]
  [∀ M : C, (tensorRight M).IsTriangulated] in
/-- The unit of a product of monoids through the second factor. -/
lemma one_comp_inr : η[B] ≫ (λ_ B).inv ≫ η[A] ▷ B = η[A ⊗ B] := by
  simp only [MonObj.tensorObj.one_def]
  rw [tensorHom_def', leftUnitor_inv_naturality_assoc]

end Tensor

variable {ι : Type*} {U : ι → C} [∀ i, MonObj (U i)] [∀ i, IsCommMonObj (U i)]
  (hU : ∀ i, IsIdempotentObject η[U i]) {P : C} [MonObj P] [IsCommMonObj P]
  (f : ∀ i, Sections (P ⊗ U i))
  (hf : ∀ i j, (show 𝟙_ C ⟶ P ⊗ U i from f i) ≫ P ◁ ((ρ_ (U i)).inv ≫ U i ◁ η[U j]) =
    (show 𝟙_ C ⟶ P ⊗ U j from f j) ≫ P ◁ ((λ_ (U j)).inv ≫ η[U i] ▷ U j))
  (o : ι)
  (hloc : ∀ i, ∃ (g : Sections (U i)) (t : Sections (P ⊗ U i)),
    f i = Sections.map (degreeZero P (U i)) g * t ∧ ∀ N, LocalisesAt η[U o] g N)

include hU hf hloc

/-- **Powers lift to unions.**  For finitely many members, among them `o`, some idempotent object
`E`, built from them and having them as local objects, carries a section of `P ⊗ E` that restricts
to a common positive power of the `f i`. -/
theorem exists_lift_pow (s : Finset ι) (ho : o ∈ s) :
    ∃ (E : C) (_ : MonObj E) (_ : IsCommMonObj E) (r : ∀ i, i ∈ s → (E ⟶ U i)),
      IsIdempotentObject η[E] ∧ (∀ i hi, η[E] ≫ r i hi = η[U i] ∧ IsIso (η[E] ▷ U i)) ∧
      (∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms],
        (∀ i ∈ s, ∀ N, IsIso (η[U i] ▷ N) → Q N) → Q E) ∧
      ∃ (n : ℕ) (z : Sections (P ⊗ E)), 0 < n ∧
        ∀ i hi, (show 𝟙_ C ⟶ P ⊗ E from z) ≫ P ◁ r i hi =
          (show 𝟙_ C ⟶ P ⊗ U i from f i ^ n) := by
  classical
  suffices key : ∀ t : Finset ι, ∃ (E : C) (_ : MonObj E) (_ : IsCommMonObj E)
      (r : ∀ i, i ∈ insert o t → (E ⟶ U i)),
      IsIdempotentObject η[E] ∧ (∀ i hi, η[E] ≫ r i hi = η[U i] ∧ IsIso (η[E] ▷ U i)) ∧
      (∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms],
        (∀ i ∈ insert o t, ∀ N, IsIso (η[U i] ▷ N) → Q N) → Q E) ∧
      ∃ (n : ℕ) (z : Sections (P ⊗ E)), 0 < n ∧
        ∀ i hi, (show 𝟙_ C ⟶ P ⊗ E from z) ≫ P ◁ r i hi =
          (show 𝟙_ C ⟶ P ⊗ U i from f i ^ n) by
    have h := key s
    rwa [Finset.insert_eq_of_mem ho] at h
  intro t
  induction t using Finset.induction with
  | empty =>
    have hio : ∀ {i}, i ∈ insert o (∅ : Finset ι) → o = i := fun h => by simp at h; exact h.symm
    refine ⟨U o, inferInstance, inferInstance, fun i hi => eqToHom (congrArg U (hio hi)), hU o,
      fun i hi => ?_, fun Q _ _ h => h o (Finset.mem_insert_self _ _) _ (hU o).1, 1, f o,
      Nat.one_pos, fun i hi => ?_⟩
    · obtain rfl := hio hi
      exact ⟨Category.comp_id _, (hU o).1⟩
    · obtain rfl := hio hi
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, pow_one]
      exact Category.comp_id _
  | insert j t _ ih =>
    obtain ⟨E, _, _, r, hE, hr, hQE, n, z, hn, hz⟩ := ih
    have homEr : ∀ i hi, IsMonHom (r i hi) := fun i hi => hE.isMonHom _ (hr i hi).1
    have hj : IsIdempotentObject η[E ⊗ U j] := by
      rw [← one_comp_inl]
      exact hE.prod (hU j)
    let α : E ⟶ E ⊗ U j := (ρ_ E).inv ≫ E ◁ η[U j]
    let β : U j ⟶ E ⊗ U j := (λ_ (U j)).inv ≫ η[E] ▷ U j
    have : IsMonHom α := hE.isMonHom _ one_comp_inl
    have : IsMonHom β := (hU j).isMonHom _ one_comp_inr
    let y : Sections (P ⊗ (E ⊗ U j)) := Sections.map (P ◁ α) z
    let w : Sections (P ⊗ (E ⊗ U j)) := Sections.map (P ◁ β) (f j ^ n)
    -- the restrictions to the overlaps with the members already used agree with those of `f i`
    let ι' : ∀ i, U i ⟶ U i ⊗ U j := fun i => (ρ_ (U i)).inv ≫ U i ◁ η[U j]
    have hι' : ∀ i, IsMonHom (ι' i) := fun i => (hU i).isMonHom _ one_comp_inl
    have hy : ∀ i hi, Sections.map (P ◁ r i hi ▷ U j) y = Sections.map (P ◁ ι' i) (f i ^ n) := by
      intro i hi
      have := homEr i hi
      have := hι' i
      have e : α ≫ r i hi ▷ U j = r i hi ≫ ι' i := by
        simp only [α, ι', Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]
      change ((show 𝟙_ C ⟶ P ⊗ E from z) ≫ P ◁ α) ≫ P ◁ (r i hi ▷ U j) =
        (show 𝟙_ C ⟶ P ⊗ U i from f i ^ n) ≫ P ◁ ι' i
      rw [← hz i hi, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, e]
    have hw : ∀ i hi, Sections.map (P ◁ r i hi ▷ U j) w = Sections.map (P ◁ ι' i) (f i ^ n) := by
      intro i hi
      have := homEr i hi
      have := hι' i
      let κ : U j ⟶ U i ⊗ U j := (λ_ (U j)).inv ≫ η[U i] ▷ U j
      have : IsMonHom κ := (hU j).isMonHom _ one_comp_inr
      have e : β ≫ r i hi ▷ U j = κ := by
        simp only [β, κ, Category.assoc, ← comp_whiskerRight, (hr i hi).1]
      have e' : Sections.map (P ◁ κ) (f j) = Sections.map (P ◁ ι' i) (f i) := (hf i j).symm
      refine Eq.trans ?_ ((congrArg (· ^ n) e').trans (map_pow _ _ _).symm)
      rw [← map_pow]
      change ((show 𝟙_ C ⟶ P ⊗ U j from f j ^ n) ≫ P ◁ β) ≫ P ◁ (r i hi ▷ U j) =
        (show 𝟙_ C ⟶ P ⊗ U j from f j ^ n) ≫ P ◁ κ
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e]
    -- on the overlap both localise
    have loc : ∀ v : Sections (P ⊗ (E ⊗ U j)),
        (∀ i hi, Sections.map (P ◁ r i hi ▷ U j) v = Sections.map (P ◁ ι' i) (f i ^ n)) →
          LocalisesAt η[U o] v (E ⊗ U j) := by
      intro v hv
      let S := (localisedObjects (𝟙_ C) (onTensor (mulBy (show 𝟙_ C ⟶ P ⊗ (E ⊗ U j) from v)))
        (onTensorOpen (X₀ := U o) (mulBy (show 𝟙_ C ⟶ P ⊗ (E ⊗ U j) from v)))
        (restrictTo η[U o] (P ⊗ (E ⊗ U j))))
      have : S.IsTriangulated := isTriangulated_localisedObjects (onTensor_restrictTo _ _)
      suffices h : S (E ⊗ U j) from (h 0).of_iso ((shiftFunctorZero C ℤ).app _)
      refine hQE (S.inverseImage (tensorRight (U j))) fun i hi N hN m => ?_
      change LocalisesAt η[U o] v ((N ⊗ U j)⟦m⟧)
      have := homEr i hi
      have := hι' i
      have h₁ : IsIso (η[U i] ▷ (N ⊗ U j)) := isIso_whiskerRight_tensor_of_isIso hN _
      have h₂ : IsIso (η[U j] ▷ (N ⊗ U j)) :=
        isIso_whiskerRight_of_retract (Retract.ofIso (β_ N (U j)))
          ((hU j).isIso_whiskerRight_tensor _)
      have := isIso_whiskerRight_shift (hU i) (N := N ⊗ U j) m
      have := isIso_whiskerRight_shift (hU j) (N := N ⊗ U j) m
      have : IsIso (η[U i ⊗ U j] ▷ ((N ⊗ U j)⟦m⟧)) := by
        rw [← one_comp_inl]
        exact isIso_whiskerRight_prod ‹_› ‹_›
      have hEi : IsIso (η[E] ▷ ((N ⊗ U j)⟦m⟧)) :=
        isIso_whiskerRight_trans (hr i hi).2 ‹_›
      have : IsIso (η[E ⊗ U j] ▷ ((N ⊗ U j)⟦m⟧)) := by
        rw [← one_comp_inl]
        exact isIso_whiskerRight_prod hEi ‹_›
      have : IsIso ((r i hi ▷ U j) ▷ ((N ⊗ U j)⟦m⟧)) :=
        isIso_whiskerRight_of_comp_eq _ (IsMonHom.one_hom (r i hi ▷ U j))
      have : IsIso (ι' i ▷ ((N ⊗ U j)⟦m⟧)) :=
        isIso_whiskerRight_of_comp_eq _ (IsMonHom.one_hom (ι' i))
      have := isIso_whiskerLeft_whiskerRight' P (r i hi ▷ U j) (N := (N ⊗ U j)⟦m⟧)
      have := isIso_whiskerLeft_whiskerRight' P (ι' i) (N := (N ⊗ U j)⟦m⟧)
      rw [localisesAt_iff_of_isMonHom _ (P ◁ r i hi ▷ U j) v, hv i hi,
        ← localisesAt_iff_of_isMonHom]
      obtain ⟨g, t, hgt, hg⟩ := hloc i
      exact localisesAt_pow_of_factor _ hgt hg hn _
    -- the difference vanishes over `U o`
    have hd : (show 𝟙_ C ⟶ P ⊗ (E ⊗ U j) from y - w) ≫ (ρ_ (P ⊗ (E ⊗ U j))).inv ≫
        (P ⊗ (E ⊗ U j)) ◁ η[U o] = 0 := by
      have hoo : o ∈ insert o t := Finset.mem_insert_self _ _
      have := homEr o hoo
      let π := r o hoo ▷ U j
      have hπ : IsIso ((P ◁ π) ▷ U o) := by
        have : IsIso (η[U o] ▷ (U j ⊗ U o)) :=
          isIso_whiskerRight_of_retract (Retract.ofIso (β_ (U j) (U o)))
            ((hU o).isIso_whiskerRight_tensor _)
        have : IsIso (η[E] ▷ (U j ⊗ U o)) := isIso_whiskerRight_trans (hr o hoo).2 ‹_›
        have : IsIso (r o hoo ▷ (U j ⊗ U o)) := isIso_whiskerRight_of_comp_eq _ (hr o hoo).1
        have h : π ▷ U o = (α_ E _ _).hom ≫ r o hoo ▷ (U j ⊗ U o) ≫ (α_ (U o) _ _).inv := by
          simp [π]
        have : IsIso (π ▷ U o) := by rw [h]; infer_instance
        exact isIso_whiskerLeft_whiskerRight' P π
      have h0 : (show 𝟙_ C ⟶ P ⊗ (E ⊗ U j) from y - w) ≫ P ◁ π = 0 := by
        change Sections.map (P ◁ π) (y - w) = 0
        rw [map_sub, hy, hw, sub_self]
      rw [← cancel_mono ((P ◁ π) ▷ U o), zero_comp, Category.assoc, Category.assoc,
        whisker_exchange, ← rightUnitor_inv_naturality_assoc, ← Category.assoc, h0, zero_comp]
    have hact : IsIso ((P ⊗ (E ⊗ U j)) ◁ η[E ⊗ U j]) := by
      have := hj.2
      rw [tensor_whiskerLeft]
      infer_instance
    obtain ⟨a, ha⟩ := exists_pow_mul_eq_zero_of_localisesAt _ hact y (y - w) (loc y hy) hd
    obtain ⟨b, hb⟩ := exists_pow_mul_eq_zero_of_localisesAt _ hact w (y - w) (loc w hw) hd
    have heq : y ^ (2 * (a + b) + 1) = w ^ (2 * (a + b) + 1) :=
      exists_forall_pow_eq_pow (r := a + b) (by rw [pow_add, mul_assoc, mul_left_comm, ha, mul_zero])
        (by rw [pow_add, mul_assoc, hb, mul_zero]) (by omega)
    -- glue
    obtain ⟨E', e', r', s', δ, he', her, hes, hEl, hjl, hT⟩ :=
      CategoryTheory.Triangulated.exists_idempotentJoin hE (hU j)
    obtain ⟨hmon, hone, -⟩ := he'.existsUnique_monObj
    subst hone
    let := hmon
    have := he'.isCommMonObj (E := E') rfl
    have : IsMonHom r' := he'.isMonHom _ her
    have : IsMonHom s' := he'.isMonHom _ hes
    let N := 2 * (a + b) + 1
    obtain ⟨z', hz₁, hz₂⟩ := CategoryTheory.Triangulated.exists_glue_of_idempotentJoin hT P
      (show 𝟙_ C ⟶ P ⊗ E from z ^ N) (show 𝟙_ C ⟶ P ⊗ U j from f j ^ (n * N)) (by
        change Sections.map (P ◁ α) (z ^ N) = Sections.map (P ◁ β) (f j ^ (n * N))
        rw [map_pow, pow_mul, map_pow _ (f j ^ n)]
        exact heq)
    have hmem : ∀ {i}, i ∈ insert o (insert j t) → i ≠ j → i ∈ insert o t := fun h hne => by
      simp only [Finset.mem_insert] at h ⊢
      tauto
    refine ⟨E', hmon, ‹_›, fun i hi => if h : i = j then s' ≫ eqToHom (congrArg U h).symm
      else r' ≫ r i (hmem hi h), he', fun i hi => ?_, fun Q _ _ h => ?_, n * N, z',
      Nat.mul_pos hn (Nat.succ_pos _), fun i hi => ?_⟩
    · by_cases h : i = j
      · subst h
        simp [hes, hjl]
      · simp only [dif_neg h]
        rw [← Category.assoc, her, (hr i (hmem hi h)).1]
        exact ⟨rfl, isIso_whiskerRight_trans hEl (hr i (hmem hi h)).2⟩
    · have hQE' : Q E := hQE Q fun i hi => h i (by simp only [Finset.mem_insert] at hi ⊢; tauto)
      have hjmem : j ∈ insert o (insert j t) := by simp
      have hQj : Q (U j) := h j hjmem _ (hU j).1
      have hQ₂ : Q (E ⊞ U j) :=
        Q.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished _ _) hQE' hQj
      exact Q.ext_of_isTriangulatedClosed₁ _ hT hQ₂ (h j hjmem _
        (isIso_whiskerRight_of_retract (Retract.ofIso (β_ E (U j)))
          ((hU j).isIso_whiskerRight_tensor _)))
    · by_cases h : i = j
      · subst h
        simpa using hz₂
      · have := homEr i (hmem hi h)
        simp only [dif_neg h]
        rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hz₁]
        change Sections.map (P ◁ r i (hmem hi h)) (z ^ N) = (f i ^ (n * N) : Sections (P ⊗ U i))
        rw [map_pow, pow_mul]
        exact congrArg (· ^ N) (hz i (hmem hi h))

/-- **The twists see the locus of an ample section**: if the finitely many members detect zero
objects and no map from the unit meets `P ⊗ N`, then none meets `U o ⊗ N`, provided the powers of
`f o` multiply `U o` split injectively into `P ⊗ U o`. -/
theorem eq_zero_of_ample_section [Finite ι] (hcover : ∀ K : C, (∀ i, IsZero (K ⊗ U i)) → IsZero K)
    (hsplit : ∀ k : ℕ, IsSplitMono (degreeZero P (U o) ≫
      mulBy (show 𝟙_ C ⟶ P ⊗ U o from f o ^ k)))
    {N : C} (hN : ∀ x : 𝟙_ C ⟶ P ⊗ N, x = 0) (y : 𝟙_ C ⟶ U o ⊗ N) : y = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, r, hE, hr, hQE, n, z, hn, hz⟩ :=
    exists_lift_pow hU f hf o hloc Finset.univ (Finset.mem_univ o)
  have hri : ∀ i, IsMonHom (r i (Finset.mem_univ i)) := fun i => hE.isMonHom _ (hr i _).1
  -- the union of all the members is the whole space
  have : IsIso η[E] := by
    obtain ⟨K, p, q, hK⟩ := distinguished_cocone_triangle η[E]
    refine (Triangle.isZero₃_iff_isIso₁ _ hK).1 (hcover K fun i => ?_)
    exact (Triangle.isZero₃_iff_isIso₁ _ ((tensorRight (U i)).map_distinguished _ hK)).2
      (hr i (Finset.mem_univ i)).2
  let S := (localisedObjects (𝟙_ C) (onTensor (mulBy (show 𝟙_ C ⟶ P ⊗ E from z)))
    (onTensorOpen (X₀ := U o) (mulBy (show 𝟙_ C ⟶ P ⊗ E from z)))
    (restrictTo η[U o] (P ⊗ E)))
  have : S.IsTriangulated := isTriangulated_localisedObjects (onTensor_restrictTo _ _)
  have hzN : LocalisesAt η[U o] z N := by
    have h : S (E ⊗ N) := hQE (S.inverseImage (tensorRight N)) fun i hi M hM m => by
      change LocalisesAt η[U o] z ((M ⊗ N)⟦m⟧)
      have := hri i
      have h₁ : IsIso (η[U i] ▷ (M ⊗ N)) := isIso_whiskerRight_tensor_of_isIso hM _
      have := isIso_whiskerRight_shift (hU i) (N := M ⊗ N) m
      have : IsIso (η[E] ▷ ((M ⊗ N)⟦m⟧)) := isIso_whiskerRight_trans (hr i hi).2 ‹_›
      have : IsIso (r i hi ▷ ((M ⊗ N)⟦m⟧)) := isIso_whiskerRight_of_comp_eq _ (hr i hi).1
      have := isIso_whiskerLeft_whiskerRight' P (r i hi) (N := (M ⊗ N)⟦m⟧)
      rw [localisesAt_iff_of_isMonHom _ (P ◁ r i hi) z,
        show Sections.map (P ◁ r i hi) z = f i ^ n from hz i hi]
      obtain ⟨g, t, hgt, hg⟩ := hloc i
      exact localisesAt_pow_of_factor _ hgt hg hn _
    exact ((h 0).of_iso ((shiftFunctorZero C ℤ).app _)).of_iso
      ((asIso (η[E] ▷ N)).symm ≪≫ λ_ N)
  have hsrc : ∀ x : 𝟙_ C ⟶ (P ⊗ E) ⊗ N, x = 0 := fun x => by
    let k : (P ⊗ E) ⊗ N ≅ P ⊗ N :=
      whiskerRightIso ((whiskerLeftIso P (asIso η[E])).symm ≪≫ ρ_ P) N
    exact (cancel_mono k.hom).1 ((hN _).trans zero_comp.symm)
  let ro := r o (Finset.mem_univ o)
  have := hri o
  have : IsIso (η[U o] ▷ (N ⊗ U o)) :=
    isIso_whiskerRight_of_retract (Retract.ofIso (β_ N (U o)))
      ((hU o).isIso_whiskerRight_tensor _)
  have : IsIso (η[E] ▷ (N ⊗ U o)) :=
    isIso_whiskerRight_trans (hr o (Finset.mem_univ o)).2 ‹_›
  have : IsIso (ro ▷ (N ⊗ U o)) := isIso_whiskerRight_of_comp_eq _ (hr o _).1
  have := isIso_whiskerLeft_whiskerRight' P ro (N := N ⊗ U o)
  let y₁ : 𝟙_ C ⟶ U o ⊗ (N ⊗ U o) :=
    y ≫ (β_ (U o) N).hom ≫ (λ_ _).inv ≫ η[U o] ▷ (N ⊗ U o)
  let y₂ : 𝟙_ C ⟶ (P ⊗ U o) ⊗ (N ⊗ U o) := y₁ ≫ degreeZero P (U o) ▷ (N ⊗ U o)
  obtain ⟨k, hk⟩ := hzN.exists_iterate_eq_zero hsrc (y₂ ≫ inv ((P ◁ ro) ▷ (N ⊗ U o)))
  have hiter : ∀ (z : Sections (P ⊗ E)) (k : ℕ) (x : 𝟙_ C ⟶ (P ⊗ E) ⊗ (N ⊗ U o)),
      iterateHom (𝟙_ C) (onTensorOpen (X₀ := U o) (mulBy (show 𝟙_ C ⟶ P ⊗ E from z))) k
        (N := N) x = x ≫ mulBy (show 𝟙_ C ⟶ P ⊗ E from z ^ k) ▷ (N ⊗ U o) := fun z k x =>
    iterateHom_onTensor z k x
  rw [hiter] at hk
  have hzo : Sections.map (P ◁ ro) (z ^ k) = f o ^ (n * k) := by
    rw [map_pow, show Sections.map (P ◁ ro) z = f o ^ n from hz o _, ← pow_mul]
  have h₂ : y₁ ≫ (degreeZero P (U o) ≫
      mulBy (show 𝟙_ C ⟶ P ⊗ U o from f o ^ (n * k))) ▷ (N ⊗ U o) = 0 := by
    have hm : mulBy (show 𝟙_ C ⟶ P ⊗ E from z ^ k) ≫ P ◁ ro =
        P ◁ ro ≫ mulBy (show 𝟙_ C ⟶ P ⊗ U o from f o ^ (n * k)) := by
      rw [mulBy_comp, ← hzo]
      rfl
    have h' := congrArg (· ≫ (P ◁ ro) ▷ (N ⊗ U o)) hk
    simp only [Category.assoc, zero_comp] at h'
    rw [← comp_whiskerRight, hm, comp_whiskerRight, IsIso.inv_hom_id_assoc] at h'
    rw [comp_whiskerRight, ← Category.assoc]
    exact h'
  have : IsSplitMono ((degreeZero P (U o) ≫
      mulBy (show 𝟙_ C ⟶ P ⊗ U o from f o ^ (n * k))) ▷ (N ⊗ U o)) := by
    obtain ⟨⟨ret, hret⟩⟩ := (hsplit (n * k)).exists_splitMono
    exact IsSplitMono.mk' ⟨ret ▷ _, by rw [← comp_whiskerRight, hret, id_whiskerRight]⟩
  have h₁ : y₁ = 0 := (cancel_mono _).1 (h₂.trans zero_comp.symm)
  exact (cancel_mono ((β_ (U o) N).hom ≫ (λ_ _).inv ≫ η[U o] ▷ (N ⊗ U o))).1
    (h₁.trans zero_comp.symm)

end DerivedGeometry.PerfectStacks
