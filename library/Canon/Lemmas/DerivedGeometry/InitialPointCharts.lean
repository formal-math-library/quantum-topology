import Canon.Lemmas.DerivedGeometry.AffineOpenBaseChange

/-!
# Affine opens of a prestack over a space with an initial point

The base change of a map to the affine of an initial point of its target is a trivial fibration over
its source, so affine opens that cover this base change give affine opens that cover the source.
The target need not be the ∞-category of algebras: it may be an affine open of a prestack.

## Main results

* `AdditionalLemmas.trivialFibrations_fst_of_isStronglyInitial`
* `AdditionalLemmas.isAffineOpenPoint_of_isStronglyInitial`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry

noncomputable section

namespace AdditionalLemmas

/-- The base change of a map to the affine of an initial point of its target is its source. -/
theorem trivialFibrations_fst_of_isStronglyInitial {X Y : SSet.{u}} [SSet.Quasicategory Y]
    (f : X ⟶ Y) {y : Y _⦋0⦌} (hy : IsStronglyInitial y) :
    SSet.trivialFibrations ((pointFibreProduct f y).ι ≫ fst _ _) :=
  SSet.trivialFibrations_of_isPullback (isPullback_fibreProduct f _).flip
    (HomInitial.trivialFibrations_forget hy.isHomInitial)

variable {k : Type u} [CommRing k] {V : Prestack k} {X : SSet.{u + 1}} [SSet.Quasicategory X]
  {f : V.points ⟶ X} {a : X _⦋0⦌}

/-- Affine opens that cover the base change of a prestack to the affine of an initial point are
affine opens that cover the prestack. -/
theorem isAffineOpenPoint_of_isStronglyInitial (ha : IsStronglyInitial a) {ι : Sort*}
    {P : ι → Set ((pointFibreProduct f a : SSet.{u + 1}) _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k)
      ((pointFibreProduct f a).ι ≫ fst _ _ ≫ V.proj) (P i))
    (c : ∀ i, (fullSubcomplex (pointFibreProduct f a : SSet.{u + 1}) (P i) :
      SSet.{u + 1}) _⦋0⦌) (hc : ∀ i, IsStronglyInitial (c i))
    (hcov : ∀ v, IsField (pointRing (animatedAlgebras.piZero k)
      ((pointFibreProduct f a).ι ≫ fst _ _ ≫ V.proj) v) → ∃ i, v ∈ P i) :
    (∀ i, V.IsAffineOpenPoint (c i).1.1.1) ∧
      ∀ x, IsField (pointRing (animatedAlgebras.piZero k) V.proj x) →
        ∃ i, Nonempty (SSet.Edge (c i).1.1.1 x) := by
  let t := (pointFibreProduct f a).ι ≫ fst _ _
  have ht : SSet.trivialFibrations t := trivialFibrations_fst_of_isStronglyInitial f ha
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht
  have hts : ∀ x, t.app _ (s.app _ x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x
  have hsV : s ≫ (pointFibreProduct f a).ι ≫ fst _ _ ≫ V.proj = V.proj :=
    (congrArg (s ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.proj) hs).trans (Category.id_comp _)))
  have hPQ : ∀ i z, t.app _ z ∈ s.app (op ⦋0⦌) ⁻¹' P i ↔ z ∈ P i := fun i z => by
    obtain ⟨e₁⟩ := nonempty_edge_of_trivialFibration ht
      ((SSet.Edge.id (t.app _ z)).ofEq (hts (t.app _ z)).symm rfl)
    obtain ⟨e₂⟩ := nonempty_edge_of_trivialFibration ht
      ((SSet.Edge.id (t.app _ z)).ofEq rfl (hts (t.app _ z)).symm)
    exact ⟨(hP i).mem_of_edge e₁, (hP i).mem_of_edge e₂⟩
  have hcP : ∀ i, (c i).1 ∈ P i := fun i => (vertex_mem_fullSubcomplex_iff _).1 (c i).2
  refine ⟨fun i => ⟨s.app _ ⁻¹' P i, ?_, (vertex_mem_fullSubcomplex_iff _).2
    ((hPQ i _).2 (hcP i)), (LeftLocalization.isStronglyInitial_preimage_iff ht (hPQ i) (hcP i)).2
      (hc i)⟩, fun x hx => ?_⟩
  · have h := (hP i).preimage (animatedAlgebras.piZero k) s
    rwa [hsV] at h
  · obtain ⟨i, hi⟩ := hcov (s.app _ x) (by
      rw [← hsV] at hx
      exact hx)
    obtain ⟨e⟩ := (hc i).nonempty_edge ⟨s.app _ x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
    exact ⟨i, ⟨((e.map (fullSubcomplex _ (P i)).ι).map t).ofEq rfl (hts x)⟩⟩

end AdditionalLemmas

end
