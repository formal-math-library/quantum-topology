import Canon.AlgebraicGeometry.Perverse.SingularSupport.Microlocal
import Canon.AlgebraicGeometry.Perverse.NearbyCycles
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.Data.Bundle
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

universe w v u

open ComplementaryLemmas CategoryTheory Limits
open scoped ContDiff Manifold

namespace Bundle

/-- A subset `V` of the total space of a family of real vector spaces `E x` (the cotangent bundle
`T*X`) is conical: invariant under the action of `ℝ_{>0}` by fibrewise dilations, `(x, ξ) ∈ V`
and `t > 0` give `(x, t ξ) ∈ V`.
See more: nadler-zaslow-constructible-fukaya, §5.2, unnumbered.
Catalogue: rt-def-conic-subset. -/
def IsConic {B F : Type*} {E : B → Type*} [∀ x, SMul ℝ (E x)] (V : Set (TotalSpace F E)) :
    Prop :=
  ∀ p ∈ V, ∀ t : ℝ, 0 < t → (⟨p.proj, t • p.snd⟩ : TotalSpace F E) ∈ V

end Bundle

namespace PrimeSpectrum

/-- `Y_a ⊆ Spec A` for a homogeneous element `a ∈ A_n` of a graded commutative ring `A`: the
conical (`𝔾_m`-invariant) Zariski-closed subset `V(a)` cut out by `a`, in the Zariski spectrum
of `A` as a plain commutative ring.
See more: arinkin-gaitsgory-singular-support, §3.1.2, unnumbered.
Catalogue: rt-not-conical-closed-subset-cut-out-homogeneous-element. -/
def conicalZeroLocus {ι A σ : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing A] [SetLike σ A]
    [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜] {n : ι} (a : 𝒜 n) :
    Set (PrimeSpectrum A) :=
  PrimeSpectrum.zeroLocus {(a : A)}

end PrimeSpectrum

/-- The canonical trivialization `T*H ≃ H × 𝔥*` of the cotangent bundle of a commutative Lie
group `H` (written additively, `𝔥 = T₀H`): `ξ ∈ T*_x H` goes to `(x, ξ ∘ d(x + ·)₀)` (left and
right translations agree); the second component is the canonical map `T*H → 𝔥*`.
See more: gaitsgory-seminar-notes-2009, §2.2, unnumbered.
Catalogue: rt-con-trivialization-cotangent-bundle-commutative-group. -/
noncomputable def LieAddGroup.cotangentTrivialization {𝕜 E M H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M]
    (I : ModelWithCorners 𝕜 E M) [AddCommGroup H] [TopologicalSpace H] [ChartedSpace M H]
    [LieAddGroup I ∞ H]
    (p : Bundle.TotalSpace (E →L[𝕜] 𝕜) fun x : H => TangentSpace I x →L[𝕜] 𝕜) :
    H × (TangentSpace I (0 : H) →L[𝕜] 𝕜) :=
  (p.proj, p.snd.comp (mfderiv I I (p.proj + ·) 0))

/-- The algebra map `Sym(𝔥) → Γ(T*H, 𝒪_{T*H})` of a commutative Lie group `H` (`𝔥 = T₀H`),
into the ring of `C^∞` functions on the total space of the smooth hom-bundle
`T*H = (x ↦ T_xH →L[𝕜] 𝕜)`: the extension to `Sym(𝔥)` of `v ↦ (ξ ↦ η(v))`, where `(x, η)` is
the image of `ξ` under `T*H ≃ H × 𝔥*`; `ξ ↦ η(v) = ξ(d(x + ·)₀ v)` is `C^∞` because the
invariant vector field `x ↦ d(x + ·)₀ v` is.
See more: gaitsgory-seminar-notes-2009, §2.2, unnumbered.
Catalogue: rt-con-trivialization-cotangent-bundle-commutative-group. -/
noncomputable def LieAddGroup.cotangentSymAlgHom {𝕜 E M H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M]
    (I : ModelWithCorners 𝕜 E M) [AddCommGroup H] [TopologicalSpace H] [ChartedSpace M H]
    [LieAddGroup I ∞ H] :
    SymmetricAlgebra 𝕜 (TangentSpace I (0 : H)) →ₐ[𝕜] C^∞⟮I.prod 𝓘(𝕜, E →L[𝕜] 𝕜),
      Bundle.TotalSpace (E →L[𝕜] 𝕜) (fun x : H => TangentSpace I x →L[𝕜] Bundle.Trivial H 𝕜 x);
      𝕜⟯ :=
  SymmetricAlgebra.lift
    { toFun := fun v => ⟨fun p => (LieAddGroup.cotangentTrivialization I p).2 v, by
        have hV : ContMDiff I I.tangent ∞
            (fun x : H => (⟨x, mfderiv I I (x + ·) 0 v⟩ : TangentBundle I H)) := by
          refine (((contMDiff_add I ∞).contMDiff_tangentMap le_rfl).comp
            contMDiff_equivTangentBundleProd_symm).comp
            ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I : H → Type _)).prodMk
              (contMDiff_const (c := (⟨0, v⟩ : TangentBundle I H)))) |>.congr fun x => ?_
          have h : mfderiv (I.prod I) I (fun p : H × H => p.1 + p.2) (x, 0)
              ((0 : TangentSpace I x), v) = mfderiv I I (x + ·) 0 v := by
            refine (mfderiv_prod_eq_add_apply
              ((contMDiff_add I ∞).mdifferentiableAt (by simp))).trans ?_
            change mfderiv I I (fun z : H => z + 0) x 0 + mfderiv I I (fun z : H => x + z) 0 v = _
            simp only [map_zero, zero_add]
          ext
          · exact (add_zero x).symm
          · exact heq_of_eq h.symm
        have h := ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := 𝕜) (E₁ := TangentSpace I)
          (E₂ := Bundle.Trivial H 𝕜) (n := ∞) (IM := I.prod 𝓘(𝕜, E →L[𝕜] 𝕜))
          (b := Bundle.TotalSpace.proj) contMDiff_id (hV.comp (Bundle.contMDiff_proj _))
        exact fun p => (Bundle.contMDiffAt_totalSpace.1 (h p)).2⟩
      map_add' := fun v w => ContMDiffMap.ext fun p =>
        map_add (LieAddGroup.cotangentTrivialization I p).2 v w
      map_smul' := fun c v => ContMDiffMap.ext fun p =>
        map_smul (LieAddGroup.cotangentTrivialization I p).2 c v }

namespace AlgebraicGeometry.MicrolocalSheafTheory

variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}

/-- `SingSupp(F) ⊆ T*Y` for a not necessarily constructible `F ∈ Shv(Y)`: the union, over `n`
and the constructible (compact) subobjects `G ↪ ᵖHⁿ(F) = (τ^{≥n} τ^{≤n} F)[n]` in the perverse
heart (monomorphisms of the heart), of the singular supports `SingSupp(G)` of constructible
objects.
See more: agkrrv-restricted-variation, §20.1.1, unnumbered.
Catalogue: rt-def-singular-support-2. -/
def singSuppGeneral (P : MicrolocalSheafTheory.{w, v, u} k) (F : P.Shv Y) :
    Set (CotangentVector Y) :=
  ⋃ (n : ℤ) (G : P.Shv Y)
    (i : G ⟶ (((P.tStructure Y).truncGE n).obj (((P.tStructure Y).truncLE n).obj F))⟦n⟧)
    (_ : IsHomCoproductCompact G ∧ (P.tStructure Y).heart G ∧
      ∀ ⦃T : P.Shv Y⦄, (P.tStructure Y).heart T →
        ∀ a b : T ⟶ G, a ≫ i = b ≫ i → a = b),
    P.singSupp G

/-- `g` is `N`-characteristic at `y` (`N ⊆ T*Y` Zariski-closed): `dg_y ∈ N`.
See more: agkrrv-restricted-variation, §H.2.1, unnumbered.
Catalogue: rt-def-non-characteristic-function. -/
def IsCharacteristicAt (N : Set (CotangentVector Y)) (g : Γ(Y.left, ⊤)) (y : RationalPoint Y) :
    Prop :=
  CotangentVector.differential g y ∈ N

/-- `g` is non-characteristic with respect to `N`: `N`-characteristic at no point of `Y`.
See more: agkrrv-restricted-variation, §H.2.1, unnumbered.
Catalogue: rt-def-non-characteristic-function. -/
def IsNonCharacteristic (N : Set (CotangentVector Y)) (g : Γ(Y.left, ⊤)) : Prop :=
  ∀ y, ¬ IsCharacteristicAt N g y

end AlgebraicGeometry.MicrolocalSheafTheory

namespace AlgebraicGeometry.Scheme.PullPushFormalism

variable (F : PullPushFormalism.{w, v, u})

/-- The colimit `C = colim_{U ∋ y} Shv(U)` over the Zariski neighbourhoods `U` of `y ∈ Y` (for
`Y = Y'_{2,0}`, `y = y'_2`), by its description as a filtered colimit: functors `Shv(U) ⥤ C`
compatible with restriction, every object and morphism of `C` coming from some `Shv(U)`, and two
morphisms of `Shv(U)` equal in `C` iff they agree on a smaller neighbourhood.
See more: agkrrv-restricted-variation, §H.4.2, unnumbered.
Catalogue: rt-con-target-category-c-construction. -/
structure GermCategory (Y : Scheme.{u}) (y : Y) where
  /-- The category `C`. -/
  C : Type w
  [category : Category.{v} C]
  /-- `Shv(U) ⥤ C`. -/
  loc (U : Y.Opens) (hU : y ∈ U) : F.D U ⥤ C
  /-- `loc_U ≅ loc_V ∘ res_{V ⊆ U}`. -/
  locRes {U V : Y.Opens} (hV : y ∈ V) (h : V ≤ U) :
    loc U (h hV) ≅ F.pull (Y.homOfLE h) ⋙ loc V hV
  /-- Every object of `C` comes from a neighbourhood. -/
  exists_iso (c : C) :
    ∃ (U : Y.Opens) (hU : y ∈ U) (K : F.D U), Nonempty ((loc U hU).obj K ≅ c)
  /-- Every morphism of `C` comes from a smaller neighbourhood. -/
  exists_map {U : Y.Opens} (hU : y ∈ U) {K L : F.D U}
      (φ : (loc U hU).obj K ⟶ (loc U hU).obj L) :
    ∃ (V : Y.Opens) (hV : y ∈ V) (h : V ≤ U)
      (ψ : (F.pull (Y.homOfLE h)).obj K ⟶ (F.pull (Y.homOfLE h)).obj L),
      φ = (locRes hV h).hom.app K ≫ (loc V hV).map ψ ≫ (locRes hV h).inv.app L
  /-- Morphisms agree in `C` iff they agree on a smaller neighbourhood. -/
  map_eq_map_iff {U : Y.Opens} (hU : y ∈ U) {K L : F.D U} (a b : K ⟶ L) :
    (loc U hU).map a = (loc U hU).map b ↔ ∃ (V : Y.Opens) (_ : y ∈ V) (h : V ≤ U),
      (F.pull (Y.homOfLE h)).map a = (F.pull (Y.homOfLE h)).map b

attribute [instance] GermCategory.category

end AlgebraicGeometry.Scheme.PullPushFormalism

namespace AlgebraicGeometry.SheafTheoreticContext.TestPairs

variable {k : Type u} [Field k] {𝒞 : SheafTheoreticContext.{w, v, u} k}
  (D : 𝒞.TestPairs) {Y : Over (Spec (.of k))}

/-- The canonical splitting `Φ_g(F) ≃ Φ_{g,y}(F) ⊕ Φ_{g,y-disj}(F)` (Lemma H.2.7) at a closed
point `y` isolated for `(N, g)`, `N ⊆ T*Y` conical, `F ∈ Shv_N(Y)` (`SingSupp(F) ⊆ N`), with
`Φ_g` the vanishing cycles of the test pairs: a summand `Φ_{g,y}(F)` supported at `y` (its
restriction to `Y ∖ {y}` is zero) and a summand `Φ_{g,y-disj}(F)` supported on a closed `Z ∌ y`
(its restriction to `Y ∖ Z` is zero).
See more: agkrrv-restricted-variation, §H.2.8, formula (H.1).
Catalogue: rt-con-canonical-splitting-vanishing-cycles-isolated-point. -/
structure VanishingCyclesSplitting {N : Set (CotangentVector Y)}
    (_hN : MicrolocalSheafTheory.IsConical N) {g : Γ(Y.left, ⊤)} {y : RationalPoint Y}
    (_hyN : MicrolocalSheafTheory.IsIsolatedPoint N g y) (hy : IsClosed ({y.image} : Set Y.left))
    {F : 𝒞.Shv Y} (_hF : 𝒞.singSupp F ⊆ N) where
  /-- `Φ_{g,y}(F)`. -/
  atPoint : 𝒞.Shv Y
  /-- `Φ_{g,y-disj}(F)`. -/
  disjoint : 𝒞.Shv Y
  /-- The closed support `Z` of `Φ_{g,y-disj}(F)`. -/
  support : Set Y.left
  isClosed_support : IsClosed support
  notMem_support : y.image ∉ support
  /-- `Φ_g(F) ≅ Φ_{g,y}(F) ⊕ Φ_{g,y-disj}(F)`. -/
  iso : (D.vanishingCycles g).obj F ≅ atPoint ⊞ disjoint
  /-- `Φ_{g,y}(F)` vanishes on `Y ∖ {y}`. -/
  isZero_atPoint : IsZero ((D.inverseImage (openInclusion ⟨_, hy.isOpen_compl⟩)).obj atPoint)
  /-- `Φ_{g,y-disj}(F)` vanishes on `Y ∖ Z`. -/
  isZero_disjoint :
    IsZero ((D.inverseImage (openInclusion ⟨_, isClosed_support.isOpen_compl⟩)).obj disjoint)

end AlgebraicGeometry.SheafTheoreticContext.TestPairs
