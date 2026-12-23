import Canon.Algebra.Homology.SpectralSequence.Filtered
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Category.TopCat.EpiMono

open CategoryTheory Limits Set Topology AlgebraicTopology

universe u

noncomputable section

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

namespace TopCat

/-- The singular chain complex `C_*(X; M)` regraded over `ℤ` (zero in negative degrees), as a
functor of `X`: Mathlib's `singularChainComplexFunctor` extended along `ℕ ↪ ℤ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-skeletal-filtration-of-a-fibration-giving-the-exact-couple-f. -/
def singularChainsInt : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  (singularChainComplexFunctor (ModuleCat.{u} R)).obj M ⋙
    (ComplexShape.Embedding.mk' (ComplexShape.down ℕ) (ComplexShape.down ℤ) (fun n : ℕ => (n : ℤ))
      Nat.cast_injective
      (fun i j => by simp only [ComplexShape.down_Rel]; omega)).extendFunctor _

/-- The relative singular chain complex `C_*(X, A; M) = C_*(X; M)/C_*(A; M)`, the cokernel of the
chain map induced by the inclusion `A ↪ X`; its homology is `H_*(X, A; M)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, sketch proof of Theorem 5.1; Miller, Lectures on
Algebraic Topology, Definition 8.5; Sossinsky, Topology-2.
Catalogue: ht-con-transgression-2. -/
def relSingularChains (X : TopCat.{u}) (A : Set X) : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map
    (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X))

/-- The connecting homomorphism `H_{k+1}(X, A) ⟶ H_k(A)` of the long exact sequence of
the pair, from the short exact sequence `0 → C_*(A) → C_*(X) → C_*(X, A) → 0`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, sketch proof of Theorem 5.1; Miller, Lectures on
Algebraic Topology, Definition 8.5; Sossinsky, Topology-2.
Catalogue: ht-con-transgression-2. -/
def relSingularBoundary (X : TopCat.{u}) (A : Set X) (k : ℕ) :
    (relSingularChains M X A).homology (k + 1) ⟶
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).obj (of A)).homology k :=
  have : Mono (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  (show (ShortComplex.mk _ _ (cokernel.condition (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map
        (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X)))).ShortExact
    from { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }).δ (k + 1) k rfl

/-- A space `X` is *homologically of finite type* if every integral homology group `H_i(X; ℤ)`
is finitely generated. (Distinct from finite type: finitely many cells in each dimension.)
Original citation: May, Ponto, More Concise Algebraic Topology, §4.5.
See more: Rognes, Spectral Sequences, Definition 4.6.2.
Catalogue: ht-def-homologically-of-finite-type. -/
def IsHomologicallyOfFiniteType (X : TopCat.{u}) : Prop :=
  ∀ i : ℕ, Module.Finite ℤ
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X)

end TopCat

namespace ContinuousMap

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (f : C(E, B)) (b : B)

/-- The map of pairs `f_* : C_*(E, F) → C_*(B, b)`, `F = f⁻¹(b)`, induced by `f`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, sketch proof of Theorem 5.1; Miller, Lectures on
Algebraic Topology, Definition 8.5; Sossinsky, Topology-2.
Catalogue: ht-con-transgression-2. -/
def relSingularChainsMap :
    TopCat.relSingularChains M (TopCat.of E) (f ⁻¹' {b}) ⟶
      TopCat.relSingularChains M (TopCat.of B) {b} :=
  cokernel.map _ _ (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map
      (TopCat.ofHom ⟨fun x => ⟨f x.1, x.2⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map (TopCat.ofHom f))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)

/-- The suspension `σ^* : H_k(F; M) ⇢ H_{k+1}(B, b; M)` of May–Ponto (`p = k + 1 ≥ 1`), as an
additive relation: `x ↦ f_*(y)` for every `y ∈ H_{k+1}(E, F)` with `∂y = x`. It is defined on
the image of `∂` and takes values in `coker (f_* j_*)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, sketch proof of Theorem 5.1.
Catalogue: ht-con-transgression-2. -/
def suspensionRel (k : ℕ) :
    Submodule R ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).obj
        (TopCat.of (f ⁻¹' {b}))).homology k ×
      (TopCat.relSingularChains M (TopCat.of B) {b}).homology (k + 1)) :=
  LinearMap.range ((TopCat.relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).hom.prod
    (HomologicalComplex.homologyMap (f.relSingularChainsMap M b) (k + 1)).hom)

/-- The transgression `τ : H_{k+1}(B, b; M) ⇢ H_k(F; M)` of May–Ponto: the inverse additive
relation of the suspension `σ^*`, so `f_*(y) ↦ ∂y` for `y ∈ H_{k+1}(E, F)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, sketch proof of Theorem 5.1.
Catalogue: ht-con-transgression-2. -/
def transgressionRel (k : ℕ) :
    Submodule R ((TopCat.relSingularChains M (TopCat.of B) {b}).homology (k + 1) ×
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).obj
        (TopCat.of (f ⁻¹' {b}))).homology k) :=
  (f.suspensionRel M b k).map (LinearEquiv.prodComm R _ _).toLinearMap

/-- The transgression of Davis–Kirk (`k + 1 > 0`): the homomorphism from the subgroup
`im(f_* : H_{k+1}(E, F) → H_{k+1}(B, b))` to the quotient `H_k(F)/∂(ker f_*)`, `f_*y ↦ [∂y]`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, pp. 250-251.
See more: May, A primer on spectral sequences; Miller, Lectures on Algebraic Topology, Proposition
64.5.
Catalogue: ht-con-transgression. -/
def transgression (k : ℕ) :
    LinearMap.range (HomologicalComplex.homologyMap (f.relSingularChainsMap M b) (k + 1)).hom →ₗ[R]
      _ ⧸ (LinearMap.ker
          (HomologicalComplex.homologyMap (f.relSingularChainsMap M b) (k + 1)).hom).map
        (TopCat.relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).hom :=
  (LinearMap.ker _).mapQ _ _ (Submodule.le_comap_map _ _) ∘ₗ
    (HomologicalComplex.homologyMap (f.relSingularChainsMap M b) (k + 1)).hom.quotKerEquivRange.symm

end ContinuousMap

namespace Topology.CWSpace

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWSpace B]

/-- The skeletal filtration of the total space, `F_pE = f⁻¹(B^p)` (`B^p` the `p`-skeleton, empty
for `p < 0`).
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, before Theorem 5.1.
Catalogue: ht-con-skeletal-filtration-of-a-fibration-giving-the-exact-couple-f. -/
def skeletalPreimage (f : C(E, B)) (p : ℤ) : Set E :=
  f ⁻¹' (RelCWComplex.skeletonLT (univ : Set B) ((p + 1).toNat : ℕ∞) : Set B)

/-- The filtration of `C_*(E; M)` by the images `F_pC = im(C_*(F_pE) → C_*(E))`, `F_pE = f⁻¹(B^p)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, before Theorem 5.1.
Catalogue: ht-con-skeletal-filtration-of-a-fibration-giving-the-exact-couple-f. -/
def serreFiltration (f : C(E, B)) :
    ((TopCat.singularChainsInt M).obj (TopCat.of E)).Filtration where
  piece p n := LinearMap.range (((TopCat.singularChainsInt M).map (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (skeletalPreimage f p) ⟶ TopCat.of E)).f n).hom
  mono p q h n := by
    have hs : skeletalPreimage f p ⊆ skeletalPreimage f q :=
      preimage_mono (RelCWComplex.skeletonLT_mono (by norm_cast; omega))
    rintro _ ⟨x, rfl⟩
    refine ⟨(((TopCat.singularChainsInt M).map
      (TopCat.ofHom ⟨inclusion hs, continuous_inclusion hs⟩)).f n).hom x, ?_⟩
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
    rfl
  map_d p i j := by
    rintro _ ⟨y, rfl⟩
    refine ⟨(((TopCat.singularChainsInt M).obj (TopCat.of (skeletalPreimage f p))).d i j).hom y, ?_⟩
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]

/-- The exact couple of the Serre spectral sequence: `D¹_{p,q} = H_{p+q}(F_pE; M)`,
`E¹_{p,q} = H_{p+q}(F_pE, F_{p-1}E; M)`, with `i`, `j` induced by inclusions and `k` the
connecting map of the triple, from the filtration `F_pE = f⁻¹(B^p)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.5.
See more: May, A primer on spectral sequences, §5, before Theorem 5.1.
Catalogue: ht-con-skeletal-filtration-of-a-fibration-giving-the-exact-couple-f. -/
def serreExactCouple (f : C(E, B)) : ExactCouple.{u, u} R :=
  (serreFiltration M f).exactCouple

/-- The filtration `F_pH_n(E; M) = im(H_n(F_pE; M) → H_n(E; M))` of the abutment.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §9.3.
See more: Miller, Lectures on Algebraic Topology, Theorem 61.3; Lecture 64, Edge homomorphisms;
Rognes, Spectral Sequences, Proposition 3.3.8.
Catalogue: ht-con-edge-homomorphism-2. -/
def skeletalHomologyPiece (f : C(E, B)) (p : ℤ) (n : ℕ) :
    Submodule R (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (TopCat.of E)) :=
  LinearMap.range (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (skeletalPreimage f p) ⟶ TopCat.of E)).hom

/-- The edge homomorphism `H_n(E) → E^∞_{n,0}`: the quotient map of `H_n(E)` by the filtration
piece `skeletalHomologyPiece M f (n - 1) n`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §9.3.
See more: Miller, Lectures on Algebraic Topology, Theorem 61.3; Lecture 64, Edge homomorphisms;
Rognes, Spectral Sequences, Proposition 3.3.8.
Catalogue: ht-con-edge-homomorphism-2. -/
def edgeToEInfty (f : C(E, B)) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (TopCat.of E) →ₗ[R]
      _ ⧸ skeletalHomologyPiece M f ((n : ℤ) - 1) n :=
  (skeletalHomologyPiece M f ((n : ℤ) - 1) n).mkQ

/-- The base edge homomorphism `H_n(E) → E^∞_{n,0} ⊆ E²_{n,0} → H_n(B)`: the edge map to
`E^∞_{n,0}` followed by the map to `E^∞_{n,0}` of `id_B` (fibre a point, `E² = E^∞ = H_n(B)`)
induced by the map of fibrations `f → id_B`, which is `F → pt` on fibres.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 250.
See more: Miller, Lectures on Algebraic Topology, Lecture 64, Edge homomorphisms; Proposition 64.2;
May, A primer on spectral sequences.
Catalogue: ht-con-edge-homomorphism. -/
def baseEdge (f : C(E, B)) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (TopCat.of E) →ₗ[R]
      _ ⧸ skeletalHomologyPiece M (ContinuousMap.id B) ((n : ℤ) - 1) n :=
  (skeletalHomologyPiece M f ((n : ℤ) - 1) n).mapQ
    (skeletalHomologyPiece M (ContinuousMap.id B) ((n : ℤ) - 1) n)
    (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (TopCat.ofHom f)).hom (by
      rintro _ ⟨y, rfl⟩
      refine ⟨(((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (TopCat.ofHom
        ⟨fun x => ⟨f x.1, x.2⟩,
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩)).hom y, ?_⟩
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
      rfl) ∘ₗ edgeToEInfty M f n

/-- The fibre edge homomorphism `H_n(F) → H_n(F_0E) = E¹_{0,n} ↠ E^∞_{0,n} ≅ F_{0,n} ⊆ H_n(E)`,
`F = f⁻¹(b)` for a vertex `b`; through `E²_{0,n} ≅ H_0(B; H_nF)` on a one-vertex base.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §9.3.
See more: Miller, Lectures on Algebraic Topology, Lecture 64, Edge homomorphisms; Proposition 64.3.
Catalogue: ht-con-edge-homomorphism-3. -/
def fibreEdge (f : C(E, B)) (b : B) (hb : f ⁻¹' {b} ⊆ skeletalPreimage f 0) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (TopCat.of (f ⁻¹' {b})) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (TopCat.of E) :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (TopCat.ofHom
      ⟨inclusion hb, continuous_inclusion hb⟩) ≫
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (skeletalPreimage f 0) ⟶ _)

end Topology.CWSpace
