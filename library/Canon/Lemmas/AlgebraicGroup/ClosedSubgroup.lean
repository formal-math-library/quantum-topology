/-
Closed subgroups of affine group schemes: isomorphisms, finite type, and the defining ideal.
-/
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding

/-!
# Closed subgroups of affine group schemes

An affine group scheme `H` over `k` is a group functor on `k`-algebras with a coordinate ring
`O(H)`; a point `g ∈ H(R)` is the same as its algebra map `O(H) → R`.

* `AlgebraicGeometry.AffineGroupScheme.isClosedEmbedding_of_isIso`,
  `AlgebraicGeometry.AffineGroupScheme.IsClosedEmbedding.isAlgebraicGroup`: an isomorphism is a
  closed embedding, and a closed subgroup of an algebraic group is an algebraic group.
* `AlgebraicGeometry.AffineGroupScheme.IsClosedEmbedding.mem_range_iff`: the points of a closed
  subgroup are the points whose algebra map kills an ideal, the kernel of the comorphism.
* `AlgebraicGeometry.AffineGroupScheme.map_mem_range`: a change of algebra carries the points of
  the image of a morphism to points of the image.
-/

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k] {D H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(D ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]

/-- An isomorphism of affine group schemes is a closed embedding: the comorphism of its inverse
is a section of its comorphism. -/
theorem isClosedEmbedding_of_isIso (ι : D ⟶ H) [IsIso ι] : IsClosedEmbedding ι := by
  have h : comorphism (Functor.whiskerRight (inv ι) (forget GrpCat)) ≫
      comorphism (Functor.whiskerRight ι (forget GrpCat)) = 𝟙 _ := by
    rw [← comorphism_comp, ← Functor.whiskerRight_comp, IsIso.hom_inv_id]
    exact comorphism_id
  intro b
  exact ⟨_, congrArg (fun φ => φ.hom b) h⟩

/-- A closed subgroup of an affine algebraic group is an affine algebraic group: its coordinate
ring is a quotient of a finitely generated algebra. -/
theorem IsClosedEmbedding.isAlgebraicGroup {K : Type u} [Field K]
    {D H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(D ⋙ forget GrpCat).IsCorepresentable]
    [(H ⋙ forget GrpCat).IsCorepresentable] {ι : D ⟶ H} (hι : IsClosedEmbedding ι)
    (hH : IsAlgebraicGroup H) : IsAlgebraicGroup D :=
  have : Algebra.FiniteType K (ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat)) := hH
  Algebra.FiniteType.of_surjective (comorphism (Functor.whiskerRight ι (forget GrpCat))).hom hι

/-- The points of a closed subgroup `ι : D → H` are the points of `H` whose algebra map kills
the kernel of the comorphism of `ι`. -/
theorem IsClosedEmbedding.mem_range_iff {ι : D ⟶ H} (hι : IsClosedEmbedding ι)
    {R : CommAlgCat.{u} k} (g : H.obj R) :
    g ∈ (ι.app R).hom.range ↔
      RingHom.ker (comorphism (Functor.whiskerRight ι (forget GrpCat))).hom ≤
        RingHom.ker ((H ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom := by
  constructor
  · rintro ⟨d, rfl⟩ a ha
    have h := congrArg (fun φ => φ.hom a)
      (homEquiv_symm_app (Functor.whiskerRight ι (forget GrpCat)) (S := R) d)
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at h
    rw [RingHom.mem_ker]
    refine h.trans ?_
    rw [show (comorphism (Functor.whiskerRight ι (forget GrpCat))).hom a = 0 from ha, map_zero]
  · intro hle
    let φ := AlgHom.liftOfSurjective (comorphism (Functor.whiskerRight ι (forget GrpCat))).hom hι
      ((H ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom hle
    refine ⟨(D ⋙ forget GrpCat).corepresentableBy.homEquiv (CommAlgCat.ofHom φ), ?_⟩
    apply (H ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective
    refine (homEquiv_symm_app (Functor.whiskerRight ι (forget GrpCat)) _).trans ?_
    refine (congrArg (fun ψ => comorphism (Functor.whiskerRight ι (forget GrpCat)) ≫ ψ)
      ((D ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply _)).trans ?_
    exact CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp _ hι _ hle)

omit [(D ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable] in
/-- A change of algebra carries the points of the image of a morphism of group functors to
points of the image. -/
theorem map_mem_range {ι : D ⟶ H} {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {g : H.obj R}
    (hg : g ∈ (ι.app R).hom.range) : (H.map φ).hom g ∈ (ι.app S).hom.range := by
  obtain ⟨d, rfl⟩ := hg
  exact ⟨(D.map φ).hom d, congrArg (fun f => f.hom d) (ι.naturality φ)⟩

end AlgebraicGeometry.AffineGroupScheme
