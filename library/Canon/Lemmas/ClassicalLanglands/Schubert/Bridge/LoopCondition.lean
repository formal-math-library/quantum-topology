/-
Closed subfunctors of `LG/L⁺G` from closed conditions on loops.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ClosedLocal

/-!
# Closed conditions on loops

A condition on loops is closed when at every loop an ideal decides it after every change of the
algebra.  A closed condition that is unchanged by right multiplication with arcs is membership of
a closed subfunctor of `LG/L⁺G`, although the latter is a sheafification.

## Main results

* `AlgebraicGeometry.IsClosedLoopCondition.exists_subfunctor`: the closed subfunctor.
* `AlgebraicGeometry.IsClosedLoopCondition.and`: closed conditions can be combined.
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- An element that vanishes on a covering vanishes. -/
theorem eq_zero_of_covering {R : CommAlgCat.{u} k} {S : Sieve (op R)}
    (hS : S ∈ affineFppfTopology (CommRingCat.of k) (op R)) {a : R}
    (h : ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → φ a = 0) : a = 0 := by
  obtain ⟨ι, hι, Y, φ, hφS, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  let : ∀ i, Algebra R (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : ∀ i, Module.Flat R (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  refine eq_zero_of_forall_tmul_eq_zero (R := R) (T := R) (fun i => (Y i : Type u)) hsurj a
    fun i => ?_
  apply (TensorProduct.lid (R : Type u) (Y i : Type u)).injective
  rw [TensorProduct.lid_tmul, map_zero, ← Algebra.algebraMap_eq_smul_one]
  exact h _ (φ i) (hφS i)

/-- The trivial change of the algebra. -/
theorem loopBaseChange_id {R : CommAlgCat.{u} k} (g : LoopGroup k H R) :
    loopBaseChange (𝟙 R) g = g := by
  simp [loopBaseChange]
  rfl

/-- A condition on loops is closed: an ideal decides it after every change of the algebra. -/
def IsClosedLoopCondition (Φ : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → Prop) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R), ∃ I : Ideal R,
    ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), Φ S (loopBaseChange φ g) ↔ ∀ a ∈ I, φ a = 0

namespace IsClosedLoopCondition

variable {Φ Ψ : ∀ R : CommAlgCat.{u} k, LoopGroup k H R → Prop}

/-- A closed condition is stable under changes of the algebra. -/
theorem map (hΦ : IsClosedLoopCondition Φ) {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    {g : LoopGroup k H R} (hg : Φ R g) : Φ S (loopBaseChange φ g) := by
  obtain ⟨I, hI⟩ := hΦ R g
  have h := (hI R (𝟙 R)).1 (by rwa [loopBaseChange_id])
  refine (hI S φ).2 fun a ha => ?_
  rw [show a = 0 from h a ha, map_zero]

/-- A closed condition holds as soon as it holds on a covering. -/
theorem of_covering (hΦ : IsClosedLoopCondition Φ) {R : CommAlgCat.{u} k} {S : Sieve (op R)}
    (hS : S ∈ affineFppfTopology (CommRingCat.of k) (op R)) {g : LoopGroup k H R}
    (h : ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → Φ T (loopBaseChange φ g)) : Φ R g := by
  obtain ⟨I, hI⟩ := hΦ R g
  have h0 : ∀ a ∈ I, a = 0 := fun a ha =>
    eq_zero_of_covering hS fun T φ hφ => (hI T φ).1 (h T φ hφ) a ha
  simpa [loopBaseChange_id] using (hI R (𝟙 R)).2 fun a ha => by simp [h0 a ha]

/-- Two closed conditions together are closed. -/
theorem and (hΦ : IsClosedLoopCondition Φ) (hΨ : IsClosedLoopCondition Ψ) :
    IsClosedLoopCondition fun R g => Φ R g ∧ Ψ R g := by
  intro R g
  obtain ⟨I, hI⟩ := hΦ R g
  obtain ⟨J, hJ⟩ := hΨ R g
  refine ⟨I ⊔ J, fun S φ => ⟨fun ⟨h₁, h₂⟩ a ha => ?_, fun h =>
    ⟨(hI S φ).2 fun a ha => h a (Ideal.mem_sup_left ha),
      (hJ S φ).2 fun a ha => h a (Ideal.mem_sup_right ha)⟩⟩⟩
  exact (sup_le (c := RingHom.ker φ.hom.toRingHom) ((hI S φ).1 h₁) ((hJ S φ).1 h₂)) ha

/-- A family of closed conditions together is closed. -/
theorem forall_index {ι : Type w} {Φ : ι → ∀ R : CommAlgCat.{u} k, LoopGroup k H R → Prop}
    (h : ∀ i, IsClosedLoopCondition (Φ i)) :
    IsClosedLoopCondition fun R g => ∀ i, Φ i R g := by
  intro R g
  choose I hI using fun i => h i R g
  refine ⟨⨆ i, I i, fun S φ => ⟨fun hg a ha => ?_, fun hφ i =>
    (hI i S φ).2 fun a ha => hφ a (Submodule.mem_iSup_of_mem i ha)⟩⟩
  exact (iSup_le fun i => (hI i S φ).1 (hg i) : ⨆ i, I i ≤ RingHom.ker φ.hom.toRingHom) ha

/-- A closed condition unchanged by arcs on the right is membership in a closed subfunctor. -/
theorem exists_subfunctor (hΦ : IsClosedLoopCondition Φ)
    (hmul : ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R) (a : ArcGroup k H R),
      Φ R g → Φ R (g * ArcGroup.toLoopGroup k H R a)) :
    ∃ Z : Subfunctor (loopQuotient k H), IsClosedSubfunctor Z ∧
      ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R),
        loopQuotientPoint k H R g ∈ Z.obj R ↔ Φ R g := by
  let Z : Subfunctor (loopQuotient k H) :=
    { obj := fun R => {x | ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T) (g : LoopGroup k H T),
        (loopQuotient k H).map φ x = loopQuotientPoint k H T g → Φ T g}
      map := fun {R S} ψ x hx T φ g hg => hx T (ψ ≫ φ) g (by
        rw [Functor.map_comp_apply]; exact hg) }
  have hmem : ∀ (R : CommAlgCat.{u} k) (g : LoopGroup k H R),
      loopQuotientPoint k H R g ∈ Z.obj R ↔ Φ R g := by
    refine fun R g => ⟨fun h => h R (𝟙 R) g (Functor.map_id_apply _ _ _), fun h T φ g' hg' => ?_⟩
    rw [loopQuotientPoint_baseChange] at hg'
    obtain ⟨S, hS, hS'⟩ := exists_cover_of_loopQuotientPoint_eq hg'
    refine hΦ.of_covering hS fun U ψ hψ => ?_
    obtain ⟨a, ha⟩ := hS' U ψ hψ
    rw [show loopBaseChange ψ g' = loopBaseChange ψ (loopBaseChange φ g) *
      ArcGroup.toLoopGroup k H U a from ha]
    exact hmul U _ a (hΦ.map ψ (hΦ.map φ h))
  refine ⟨Z, isClosedSubfunctor_of_locally (fun R x S hS h T φ g hg => ?_) (fun R x => ?_), hmem⟩
  · refine hΦ.of_covering ((affineFppfTopology (CommRingCat.of k)).pullback_stable φ.op hS)
      fun U ψ hψ => ?_
    refine h U (φ ≫ ψ) hψ U (𝟙 U) _ ?_
    rw [Functor.map_id_apply, Functor.map_comp_apply, hg, loopQuotientPoint_baseChange]
  · obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint x
    refine ⟨S, hS, fun T φ hφ => ?_⟩
    obtain ⟨g, hg⟩ := hS' T φ hφ
    obtain ⟨I, hI⟩ := hΦ T g
    refine ⟨I, fun U ψ => ?_⟩
    rw [hg, loopQuotientPoint_baseChange, hmem]
    exact hI U ψ

end IsClosedLoopCondition

end AlgebraicGeometry
