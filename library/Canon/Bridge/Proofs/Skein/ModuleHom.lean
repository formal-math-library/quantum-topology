/-
The skein module of the other part of the library maps onto ours, for manifolds without boundary.
-/
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Lemmas.Skein.ModuleLift
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Skein modules of manifolds without boundary

Thickening sends the links of the other part of the library to classes of annuli, respects isotopy and the
trivial circle relation, and reaches every class.  If it also turns Kauffman triples into skein
triples it descends to a surjective linear map of skein modules, which is the only linear map
that sends a link to its thickening.

## Main results

* `Skein.OtherBridge.exists_hom_of_triple`: the linear map, given that thickenings of Kauffman
  triples form skein triples.
* `Skein.OtherBridge.surjective_of_thickens`: every such map is onto.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Every link is interior when there is no boundary. -/
theorem isInterior_of_boundarylessManifold (L : Canon.FramedLink I M) : IsInterior L :=
  fun _ _ => BoundarylessManifold.isInteriorPoint

/-- A linear map that sends links to their thickenings is onto. -/
theorem surjective_of_thickens (F : Canon.SkeinModule o.toOther R A →ₗ[R] SkeinModule o R A)
    (hF : ∀ K U, linkClass K = Quotient.mk _ U →
      F (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk o R A U) : Surjective F := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← SkeinModule.span_range_mk o R A, Submodule.span_le]
  rintro _ ⟨U, rfl⟩
  obtain ⟨K, hK⟩ := exists_linkClass_eq (Quotient.mk (FramedLink.isotopySetoid I M) U)
  exact ⟨_, hF K U hK⟩

variable (o R A) in
/-- **The comparison of skein modules.**  If thickening turns Kauffman triples into skein triples,
a linear map of the skein module of the other part of the library onto ours sends every link to its
thickening. -/
theorem exists_hom_of_triple
    (htriple : ∀ L LA LB : Canon.FramedLink I M, IsInterior L →
      Canon.Skein.IsKauffmanTriple o.toOther L LA LB →
      ∃ K K₀ K₁ : FramedLink I M, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
        linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁ ∧
        IsSkeinTriple o K K₀ K₁) :
    ∃ F : Canon.SkeinModule o.toOther R A →ₗ[R] SkeinModule o R A, Surjective F ∧
      ∀ K U, linkClass K = Quotient.mk _ U →
        F (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk o R A U := by
  let q : LinkClass I M → SkeinModule o R A :=
    Quotient.lift (SkeinModule.mk o R A) fun _ _ h => SkeinModule.mk_eq_of_isotopic o R A h
  let F := Canon.SkeinModule.lift (o := o.toOther) (R := R) (A := A) (fun L => q (linkClass L))
    (fun L L' h => congrArg q (linkClass_eq_of_isIsotopic (Relation.EqvGen.rel _ _ h)))
    (fun L LA LB h => by
      obtain ⟨P, P₀, P₁, e, e₀, e₁, hP⟩ := htriple L LA LB (isInterior_of_boundarylessManifold L) h
      simp only [e, e₀, e₁]
      exact SkeinModule.mk_skeinTriple o R A hP)
    fun L L' h => by
      obtain ⟨P, P', e, e', hP⟩ := exists_isTrivialUnion (isInterior_of_boundarylessManifold L) h
      simp only [e, e']
      rw [neg_smul, sq, sq]
      exact SkeinModule.mk_trivialUnion o R A hP
  have hF : ∀ K U, linkClass K = Quotient.mk _ U →
      F (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk o R A U := fun K U h =>
    (Canon.SkeinModule.lift_mk ..).trans (congrArg q h)
  exact ⟨F, surjective_of_thickens F hF, hF⟩

end Skein.OtherBridge
