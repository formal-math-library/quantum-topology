/-
The skein modules of the two parts of the library, given the comparison of their relations.
-/
import Canon.Bridge.Proofs.Skein.ClassEquiv
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Skein.Module

/-!
# Skein modules in the two parts of the library

The bijection of isotopy classes induces a bijection of the free modules, and an isomorphism of
the skein modules as soon as each relation of one library goes to a relation of the other.

## Main definitions and results

* `Skein.OtherBridge.classFinsuppEquiv`
* `Skein.OtherBridge.exists_skeinModuleEquiv`: from the comparison of triples and unions.
* `Skein.OtherBridge.skeinModuleEquivOfRelations`, with
  `Skein.OtherBridge.skeinModuleEquivOfRelations_symm_mk`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
  (R : Type*) [CommRing R]

/-- The isomorphism of the free modules on isotopy classes. -/
def classFinsuppEquiv : (Canon.LinkClass I M →₀ R) ≃ₗ[R] (LinkClass I M →₀ R) :=
  Finsupp.domLCongr (classEquiv o.toOther hE)

/-- It thickens a generator. -/
theorem classFinsuppEquiv_single (L : Canon.FramedLink I M) (r : R) :
    classFinsuppEquiv o hE R (Finsupp.single (Canon.LinkClass.mk L) r) =
      Finsupp.single (linkClass L) r := by
  rw [classFinsuppEquiv, Finsupp.domLCongr_single, classEquiv_mk]

/-- **The skein modules are isomorphic**, given that the relations correspond. -/
def skeinModuleEquivOfRelations (A : Rˣ)
    (hle : (Canon.Skein.relations o.toOther R A).map (classFinsuppEquiv o hE R).toLinearMap ≤
      skeinSubmodule o R A)
    (hge : skeinSubmodule o R A ≤
      (Canon.Skein.relations o.toOther R A).map (classFinsuppEquiv o hE R).toLinearMap) :
    SkeinModule o R A ≃ₗ[R] Canon.SkeinModule o.toOther R A :=
  (Submodule.Quotient.equiv _ (skeinSubmodule o R A) (classFinsuppEquiv o hE R)
    (le_antisymm hle hge)).symm

/-- It sends the class of bands to that of their cores and widths. -/
theorem skeinModuleEquivOfRelations_symm_mk (A : Rˣ)
    (hle : (Canon.Skein.relations o.toOther R A).map (classFinsuppEquiv o hE R).toLinearMap ≤
      skeinSubmodule o R A)
    (hge : skeinSubmodule o R A ≤
      (Canon.Skein.relations o.toOther R A).map (classFinsuppEquiv o hE R).toLinearMap)
    (L : Canon.FramedLink I M) :
    (skeinModuleEquivOfRelations o hE R A hle hge).symm
        (Submodule.Quotient.mk (Finsupp.single (Canon.LinkClass.mk L) 1)) =
      Submodule.Quotient.mk (Finsupp.single (linkClass L) 1) :=
  congrArg Submodule.Quotient.mk (classFinsuppEquiv_single o hE R L 1)

include hE in
/-- The isomorphism, given that Kauffman triples thicken to skein triples and that skein triples
and trivial unions come from the relations of the other part of the library; it thickens links. -/
theorem exists_skeinModuleEquiv (A : Rˣ)
    (htriple : ∀ L LA LB : Canon.FramedLink I M, IsInterior L →
      Canon.Skein.IsKauffmanTriple o.toOther L LA LB →
      ∃ K K₀ K₁ : FramedLink I M, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
        linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁ ∧
        IsSkeinTriple o K K₀ K₁)
    (hinvTriple : ∀ K K₀ K₁ : FramedLink I M, IsSkeinTriple o K K₀ K₁ →
      ∃ L LA LB : Canon.FramedLink I M, Canon.Skein.IsKauffmanTriple o.toOther L LA LB ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
        linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁)
    (hinvUnion : ∀ K K' : FramedLink I M, IsTrivialUnion o K K' →
      ∃ L L' : Canon.FramedLink I M, Canon.Skein.IsTrivialCircleExtension o.toOther L L' ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) K') :
    ∃ Φ : Canon.SkeinModule o.toOther R A ≃ₗ[R] SkeinModule o R A,
      ∀ L U, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U →
        Φ (Canon.SkeinModule.mk o.toOther R A L) = SkeinModule.mk o R A U := by
  have key : ∀ (c : LinkClass I M) (r : R), r • Finsupp.single c (1 : R) = Finsupp.single c r :=
    fun c r => by rw [Finsupp.smul_single', mul_one]
  have hint : ∀ L : Canon.FramedLink I M, IsInterior L :=
    fun _ _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨(skeinModuleEquivOfRelations o hE R A ?_ ?_).symm, fun L U h =>
    (skeinModuleEquivOfRelations_symm_mk o hE R A _ _ L).trans
      (congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) h)⟩
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro x (⟨L, LA, LB, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · obtain ⟨K, K₀, K₁, e, e₀, e₁, hK⟩ := htriple L LA LB (hint L) h
      show classFinsuppEquiv o hE R _ ∈ skeinSubmodule o R A
      rw [map_sub, map_sub, classFinsuppEquiv_single, classFinsuppEquiv_single,
        classFinsuppEquiv_single]
      refine Submodule.subset_span (Or.inl ⟨K, K₀, K₁, hK, ?_⟩)
      rw [← e, ← e₀, ← e₁]
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (key _ _).symm) (key _ _).symm
    · obtain ⟨K, K', e, e', hK⟩ := exists_isTrivialUnion (hint L) h
      show classFinsuppEquiv o hE R _ ∈ skeinSubmodule o R A
      rw [map_add, classFinsuppEquiv_single, classFinsuppEquiv_single]
      refine Submodule.subset_span (Or.inr ⟨K, K', hK, ?_⟩)
      rw [← e, ← e']
      exact congrArg₂ (· + ·) rfl (((key _ _).trans (congrArg _ (by rw [sq, sq]))).symm)
  · refine Submodule.span_le.2 ?_
    rintro x (⟨K, K₀, K₁, h, rfl⟩ | ⟨K, K', h, rfl⟩)
    · obtain ⟨L, LA, LB, hL, e, e₀, e₁⟩ := hinvTriple K K₀ K₁ h
      refine ⟨_, Submodule.subset_span (Or.inl ⟨L, LA, LB, hL, rfl⟩), ?_⟩
      show classFinsuppEquiv o hE R _ = _
      rw [map_sub, map_sub, classFinsuppEquiv_single, classFinsuppEquiv_single,
        classFinsuppEquiv_single]
      rw [← e, ← e₀, ← e₁]
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (key _ _).symm) (key _ _).symm
    · obtain ⟨L, L', hL, e, e'⟩ := hinvUnion K K' h
      refine ⟨_, Submodule.subset_span (Or.inr ⟨L, L', hL, rfl⟩), ?_⟩
      show classFinsuppEquiv o hE R _ = _
      rw [map_add, classFinsuppEquiv_single, classFinsuppEquiv_single]
      rw [← e, ← e']
      exact congrArg₂ (· + ·) rfl (((key _ _).trans (congrArg _ (by rw [sq, sq]))).symm)

end Skein.OtherBridge
