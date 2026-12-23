import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.Topology.Sheaves.Classical
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.KrullDimension
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

namespace Modules

/-- The support of an `𝒪_X`-module: the points at which its stalk is nonzero, i.e. the
`TopCat.Presheaf.stalkSupport` of its underlying presheaf of abelian groups.
See more: simpson-moduli-i, §1, unnumbered (p. 54).
Catalogue: rt-def-dimension-coherent-sheaf. -/
def support (M : X.Modules) : Set X := M.presheaf.stalkSupport

/-- The dimension `d(E)` of an `𝒪_X`-module: the Krull dimension of its support (`⊥` for `E = 0`).
See more: simpson-moduli-i, §1, unnumbered (p. 54).
Catalogue: rt-def-dimension-coherent-sheaf. -/
noncomputable def dimension (M : X.Modules) : WithBot ℕ∞ := topologicalKrullDim M.support

/-- `E` is of pure dimension if every nonzero subsheaf `E' ⊂ E` has `d(E') = d(E)`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-sheaf-pure-dimension. -/
def IsPure (M : X.Modules) : Prop :=
  ∀ ⦃F : X.Modules⦄ (i : F ⟶ M) [Mono i], ¬ IsZero F → F.dimension = M.dimension

open Classical in
/-- `F_<` for the fixed dimension `d`: the greatest subsheaf of `F` of dimension `< d` (that is,
supported in dimension `≤ d - 1`); `⊥` if no greatest such subsheaf exists.
See more: simpson-moduli-i, §3, unnumbered (p. 88).
Catalogue: rt-not-subsheaf-f-sections-supported-dimension-d-1. -/
noncomputable def lowerDimPart (d : WithBot ℕ∞) (F : X.Modules) : Subobject F :=
  if h : ∃ S : Subobject F, IsGreatest {T : Subobject F | dimension (T : X.Modules) < d} S
  then h.choose else ⊥

/-- The saturation `V^sat` of `V ⊂ E`: the preimage in `E` of `(E/V)_<`, for `d = d(E)`.
See more: simpson-moduli-i, §3, unnumbered (p. 88).
Catalogue: rt-def-saturation-subsheaf. -/
noncomputable def saturation {E : X.Modules} (V : Subobject E) : Subobject E :=
  (Subobject.pullback (cokernel.π V.arrow)).obj (lowerDimPart E.dimension (cokernel V.arrow))

/-- A subsheaf is saturated if it equals its saturation.
See more: simpson-moduli-i, §3, unnumbered (p. 88).
Catalogue: rt-def-saturation-subsheaf. -/
def IsSaturated {E : X.Modules} (V : Subobject E) : Prop := saturation V = V

/-- A family of sheaves on `Y / k` is bounded if its members are, up to isomorphism, fibres
`E|_{Y × {t}}` at `k`-points `t` of one coherent sheaf `E` on `Y ×_k T`, `T` of finite type over
`k`.
See more: simpson-moduli-i, §1, p. 56, prose.
Catalogue: rt-def-k-bounded-family-sheaves. -/
def IsBoundedFamily {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    (F : Set Y.Modules) : Prop :=
  ∃ (T : Scheme.{u}) (q : T ⟶ Spec (.of k)) (_ : LocallyOfFiniteType q) (_ : QuasiCompact q)
    (E : (Limits.pullback p q).Modules)
    (_ : SheafOfModules.IsFinitePresentation (R := (Limits.pullback p q).ringCatSheaf) E),
    ∀ S ∈ F, ∃ (t : Spec (.of k) ⟶ T) (ht : t ≫ q = 𝟙 _),
      Nonempty ((Modules.pullback (Limits.pullback.lift (𝟙 Y) (p ≫ t) (by
        simp only [Category.id_comp, Category.assoc, ht, Category.comp_id]))).obj E ≅ S)

end Modules

/-- A polarisation's Hilbert-polynomial data on `X` over a base field `k`: the structure morphism
`X ⟶ Spec k`, proper; the invertible sheaf `𝒪_X(1)` (`lineBundle`, locally free of rank one),
whose twist `E ↦ E(1) = E ⊗ 𝒪_X(1)` is `Modules.tensorRight lineBundle`
(`HilbertPolynomialData.twist`), so that `E(n)` is the `n`-fold twist `twist.obj^[n] E`; a
function `χ`, additive on short exact sequences of coherent (finitely presented) sheaves and equal
to `dim_k Γ(X, E(n))` for `n ≫ 0` (Serre vanishing, `eulerChar_eq_finrank_global`), which pins
`χ`; and `p(E, ·)` with `p(E, n) = χ(E(n))` and `deg p(E) = d(E)` for coherent `E`. The laws
constrain only coherent sheaves; on other modules `χ` and `p` are unconstrained junk. That the
twist is additive, preserves coherent sheaves and is exact on them, and that `χ` and `p` exist,
are theorems in the source's setting; here they are fields.

See more: simpson-moduli-i, §1, p. 54 (the setting: `X` projective over `Spec(ℂ)`, with a very
ample `𝒪_X(1)`).
See more: simpson-moduli-i, §1, Semistability, pp. 54–55 (the Hilbert polynomial
`p(ℰ, n) = χ(ℰ(n))` and its degree `d(ℰ)`).
See more: simpson-moduli-i, §1, p. 55.

Differences from the source:
* "projective" is carried as "proper" (`IsProper structureMorphism`: separated, universally
  closed and locally of finite type, hence of finite type): Mathlib has no class of projective
  morphisms. This is weaker than the source.
* "very ample" is not asked: Mathlib has no very ample sheaves. This is weaker than the source;
  what remains of it is the law `eulerChar_eq_finrank_global`.
* The source writes `ℰ(n)` without defining it. It is read as `ℰ ⊗ 𝒪_X(1)^{⊗ n}`, formed here by
  tensoring `n` times with `𝒪_X(1)` on the right: a convention of this library, not settled by
  the passages cited above.
* The base is any field `k`; the source's is `ℂ`.
Catalogue: rt-def-rank-coherent-sheaf. -/
structure HilbertPolynomialData (X : Scheme.{u}) where
  /-- The base field `k` of the projective scheme `X`. -/
  baseField : Type u
  [field : Field baseField]
  /-- The structure morphism `X ⟶ Spec k`. -/
  structureMorphism : X ⟶ Spec (.of baseField)
  /-- `X` is proper over `k`, in particular separated and of finite type; it stands for the
  source's projectivity assumption over `ℂ` (simpson-moduli-i, §1, p. 54), and is weaker. -/
  [isProper : IsProper structureMorphism]
  /-- The invertible sheaf `𝒪_X(1)` of the polarisation (simpson-moduli-i, §1, p. 54, where it is
  also assumed very ample); that it is very ample is not asked. -/
  lineBundle : X.Modules
  /-- `𝒪_X(1)` is invertible: locally free of rank one. -/
  isLocallyFreeOfRank_lineBundle : lineBundle.IsLocallyFreeOfRank 1
  /-- Tensoring with `𝒪_X(1)` is additive. -/
  [twist_additive : (Modules.tensorRight lineBundle).Additive]
  /-- Tensoring with the line bundle `𝒪_X(1)` preserves coherent sheaves. -/
  isFinitePresentation_twist : ∀ E : X.Modules,
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E →
      SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)
        ((Modules.tensorRight lineBundle).obj E)
  /-- Tensoring with the line bundle `𝒪_X(1)` is exact on coherent sheaves. -/
  shortExact_twist : ∀ S : ShortComplex X.Modules, S.ShortExact →
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) S.X₁ →
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) S.X₂ →
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) S.X₃ →
      (S.map (Modules.tensorRight lineBundle)).ShortExact
  /-- The Euler characteristic `χ(E)` of a coherent sheaf, as pinned by the laws below. -/
  eulerChar : X.Modules → ℤ
  eulerChar_additive : ∀ S : ShortComplex X.Modules, S.ShortExact →
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) S.X₁ →
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) S.X₂ →
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) S.X₃ →
      eulerChar S.X₂ = eulerChar S.X₁ + eulerChar S.X₃
  /-- Serre vanishing: `χ(E(n)) = dim_k Γ(X, E(n))` for `n ≫ 0`, with `Γ(X, E(n))` a `k`-module
  through `k → Γ(X, 𝒪_X)`. -/
  eulerChar_eq_finrank_global : ∀ E : X.Modules,
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E → ∃ N : ℕ, ∀ n ≥ N,
      letI : Module baseField
          (((Modules.tensorRight lineBundle).obj^[n] E).val.obj (Opposite.op ⊤)) :=
        Module.compHom (R := X.ringCatSheaf.obj.obj (Opposite.op ⊤)) _
          (show baseField →+* X.ringCatSheaf.obj.obj (Opposite.op ⊤) from
            ((Scheme.ΓSpecIso (.of baseField)).inv ≫ structureMorphism.appTop).hom)
      eulerChar ((Modules.tensorRight lineBundle).obj^[n] E) =
        Module.finrank baseField
          (((Modules.tensorRight lineBundle).obj^[n] E).val.obj (Opposite.op ⊤))
  /-- The Hilbert polynomial `p(E, n)` of a coherent sheaf. -/
  hilbertPoly : X.Modules → Polynomial ℚ
  hilbertPoly_eval : ∀ E : X.Modules,
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E → ∀ n : ℕ,
      (hilbertPoly E).eval (n : ℚ) = eulerChar ((Modules.tensorRight lineBundle).obj^[n] E)
  /-- Simpson's `d(E) = deg p(E)`; in particular `p(E) = 0` exactly when `E = 0`. -/
  degree_hilbertPoly : ∀ E : X.Modules,
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E →
      (hilbertPoly E).degree.map (fun n : ℕ => (n : ℕ∞)) = E.dimension

attribute [instance] HilbertPolynomialData.field HilbertPolynomialData.isProper
  HilbertPolynomialData.twist_additive

namespace HilbertPolynomialData

variable (H : X.HilbertPolynomialData) (E : X.Modules)

/-- The twist `E ↦ E(1) = E ⊗ 𝒪_X(1)` of the polarisation: the tensor product with its
invertible sheaf. It is defined as the functor tensoring on the right with `H.lineBundle`.
See more: simpson-moduli-i, §1, p. 55.
Catalogue: rt-def-rank-coherent-sheaf. -/
noncomputable abbrev twist : X.Modules ⥤ X.Modules := Modules.tensorRight H.lineBundle

/-- The rank `r(E)`: `p(E, n) = r n^d / d! + …` with `d = deg p(E) = d(E)`; `0` for `p(E) = 0`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-rank-coherent-sheaf. -/
noncomputable def rank : ℚ :=
  (H.hilbertPoly E).leadingCoeff * (H.hilbertPoly E).natDegree.factorial

/-- The coefficient `a(E)`: `p(E, n) = r n^d / d! + a n^(d-1) / (d-1)! + …`; `0` when `d = 0`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-rank-coherent-sheaf. -/
noncomputable def secondCoeff : ℚ :=
  if (H.hilbertPoly E).natDegree = 0 then 0 else
    (H.hilbertPoly E).coeff ((H.hilbertPoly E).natDegree - 1) *
      ((H.hilbertPoly E).natDegree - 1).factorial

/-- The normalized Hilbert polynomial `p(E, n) / r(E)`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-normalized-hilbert-polynomial. -/
noncomputable def normalizedHilbertPoly : Polynomial ℚ :=
  Polynomial.C (H.rank E)⁻¹ * H.hilbertPoly E

/-- The slope `μ(E) = a(E) / r(E)`.
See more: simpson-moduli-i, §1, unnumbered (p. 55).
Catalogue: rt-def-slope-coherent-sheaf. -/
noncomputable def slope : ℚ := H.secondCoeff E / H.rank E

/-- `deg(X)`: the degree of `X` under the embedding by `𝒪_X(1)`, i.e. the rank `r(𝒪_X)`.
See more: simpson-moduli-i, p. 105, prose, immediately before 4.8.1.
Catalogue: rt-def-deg-normalized-rank-n-r-deg-ordinary-rank-pure-sheaf-rank-r. -/
noncomputable def ambientDegree : ℚ := H.rank (SheafOfModules.unit X.ringCatSheaf)

/-- The normalized (generic) rank `n = r / deg(X)`, where `r` is the coefficient of
`n^D / D!` in `p(E)` for `D = dim X`; it is `0` when `d(E) < dim X`.
See more: simpson-moduli-i, p. 105, prose, immediately before 4.8.1.
Catalogue: rt-def-deg-normalized-rank-n-r-deg-ordinary-rank-pure-sheaf-rank-r. -/
noncomputable def genericRank : ℚ :=
  let D := (H.hilbertPoly (SheafOfModules.unit X.ringCatSheaf)).natDegree
  (H.hilbertPoly E).coeff D * D.factorial / H.ambientDegree

/-- The degree `c₁(E) · [ω]^(D-1)` for `ω = c₁(𝒪_X(1))`, `D = dim X`, computed by
Hirzebruch–Riemann–Roch as `α_{D-1}(E) - rk(E) α_{D-1}(𝒪_X)`, `p = Σ αᵢ nⁱ / i!`.
See more: simpson-1992-higgs-local-systems, p. 19, prose.
Catalogue: rt-def-slope-vector-bundle. -/
noncomputable def degree : ℚ :=
  let 𝒪 := H.hilbertPoly (SheafOfModules.unit X.ringCatSheaf)
  let D := 𝒪.natDegree
  ((H.hilbertPoly E).coeff (D - 1) - H.genericRank E * 𝒪.coeff (D - 1)) * (D - 1).factorial

/-- The slope of a bundle: its degree divided by its rank.
See more: simpson-1992-higgs-local-systems, p. 19, prose.
Catalogue: rt-def-slope-vector-bundle. -/
noncomputable def bundleSlope : ℚ := H.degree E / H.genericRank E

/-- The genus `g = 1 - χ(𝒪_X)` of the curve `X`.
See more: fgv-whittaker-patterns, §3.2, unnumbered (⸢Notational convention⸣).
Catalogue: rt-not-normalized-degree-convention. -/
noncomputable def genus : ℚ := 1 - H.eulerChar (SheafOfModules.unit X.ringCatSheaf)

/-- FGV's degree of a sheaf of generic rank `k` on a curve: `deg E - k (k - 1) (g - 1)`.
See more: fgv-whittaker-patterns, §3.2, unnumbered (⸢Notational convention⸣).
Catalogue: rt-not-normalized-degree-convention. -/
noncomputable def normalizedCurveDegree : ℚ :=
  H.degree E - H.genericRank E * (H.genericRank E - 1) * (H.genus - 1)

end HilbertPolynomialData

/-- A topologised family of planes `L ↪ P`: a topological space of planes, each embedded in `P` by
a closed immersion. Nothing ties the space or its topology to the Grassmannian: it is a generic
carrier. Simpson's planes `ℙ^{n-k} ⊂ ℙⁿ` with the Zariski topology of the Grassmannian are
`PlaneSections.linearSubspaces`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
structure LinearSections (P L : Scheme.{u}) where
  /-- The planes: an arbitrary topological space. -/
  Planes : Type u
  [topologicalSpace : TopologicalSpace Planes]
  /-- The embedding of each plane. -/
  embed : Planes → (L ⟶ P)
  isClosedImmersion_embed : ∀ p, IsClosedImmersion (embed p)

attribute [instance] LinearSections.topologicalSpace

/-- Boundedness relative to an arbitrary topologised family of planes `Λ`: some bounded family on
`L` contains the restrictions of each `S ∈ F` to every plane of some nonempty open set of `Λ`. It is
Simpson's `k`-boundedness only where `Λ` is the Grassmannian of planes of `ℙⁿ`
(`IsKBoundedOnProjective`).
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
def LinearSections.IsKBounded {P L : Scheme.{u}} (Λ : LinearSections P L) {k : Type u} [Field k]
    (q : L ⟶ Spec (.of k)) (F : Set P.Modules) : Prop :=
  ∃ F' : Set L.Modules, Modules.IsBoundedFamily q F' ∧ ∀ S ∈ F, ∃ U : Set Λ.Planes,
    IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, (Modules.pullback (Λ.embed p)).obj S ∈ F'

section PlaneSectionsOfProjectiveSpace

open HomogeneousIdeal

namespace PlaneSections

attribute [local instance] MvPolynomial.gradedAlgebra

section Space

variable (K : Type u) [Field K] (n : ℕ)

/-- The grading of `K[x₀, …, xₙ]` by total degree.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
abbrev grading : ℕ → Submodule K (MvPolynomial (Fin (n + 1)) K) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

/-- Projective space `ℙⁿ_K = Proj K[x₀, …, xₙ]`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable abbrev projectiveSpace : Scheme.{u} := Proj (grading K n)

/-- The structure morphism `ℙⁿ_K ⟶ Spec K`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def toBase : projectiveSpace K n ⟶ Spec (.of K) :=
  Proj.toSpecZero (grading K n) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (grading K n 0)))

end Space

namespace ProjMap

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)

/-- A surjective graded map carries the irrelevant ideal onto the irrelevant ideal.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem irrelevant_le_map_of_surjective (hf : Function.Surjective f) : ℬ₊ ≤ 𝒜₊.map f := by
  classical
  rw [← toIdeal_le_toIdeal_iff, toIdeal_map]
  refine (toIdeal_irrelevant_le _).mpr fun i hi b hb => ?_
  obtain ⟨a, rfl⟩ := hf b
  have h : f (DirectSum.decompose 𝒜 a i) = f a := by
    rw [GradedRingHom.map_directSumDecompose,
      DirectSum.decompose_of_mem_same ℬ (show f a ∈ ℬ i from hb)]
  rw [← h]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ hi (SetLike.coe_mem _))

/-- A surjective graded map induces surjections of the degree-zero localizations.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem away_map_surjective (hf : Function.Surjective f) {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) :
    Function.Surjective (HomogeneousLocalization.Away.map f s) := by
  classical
  intro y
  obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℬ (f.map_mem hs) y
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨HomogeneousLocalization.Away.mk 𝒜 hs n _ (SetLike.coe_mem
    (DirectSum.decompose 𝒜 a (n • d))), ?_⟩
  rw [HomogeneousLocalization.Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same _ hb]

/-- `Proj` of a surjective graded map is a closed immersion.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem isClosedImmersion_projMap (hf : Function.Surjective f) (h : ℬ₊ ≤ 𝒜₊.map f) :
    IsClosedImmersion (Proj.map f h) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun s : Σ i : PNat, 𝒜 i => Proj.basicOpen 𝒜 s.2.1) ?_ fun s => ?_
  · refine Proj.iSup_basicOpen_eq_top 𝒜 _ fun z hz => ?_
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 z]
    refine Ideal.sum_mem _ fun c _ => if hc0 : c = 0 then ?_ else
      Ideal.subset_span ⟨⟨⟨c, Nat.pos_iff_ne_zero.mpr hc0⟩, _⟩, rfl⟩
    subst hc0
    convert Ideal.zero_mem _
    exact (mem_irrelevant_iff _ _).mp hz
  · obtain ⟨i, s, hs⟩ := s
    have hi : 0 < (i : ℕ) := i.pos
    have h₂ : ((Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hi).hom ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s)) ≫
            (Proj.basicOpenIsoSpec 𝒜 s hs hi).inv) ≫ (Proj.basicOpen 𝒜 s).ι =
        (Proj.basicOpen ℬ (f s)).ι ≫ Proj.map f h := by
      rw [Category.assoc, Category.assoc, Proj.basicOpenIsoSpec_inv_ι,
        ← Proj.awayι_comp_map f h hi s hs, ← Proj.basicOpenIsoSpec_inv_ι]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have key : Proj.map f h ∣_ Proj.basicOpen 𝒜 s =
        (Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hi).hom ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s)) ≫
            (Proj.basicOpenIsoSpec 𝒜 s hs hi).inv :=
      (cancel_mono (Proj.basicOpen 𝒜 s).ι).mp ((morphismRestrict_ι _ _).trans h₂.symm)
    have h₁ : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s))) :=
      IsClosedImmersion.spec_of_surjective _ (away_map_surjective f hf hs)
    rw [key]
    change @IsClosedImmersion (Proj.basicOpen ℬ (f s)).toScheme _ _
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) _ _).mpr
      ((MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr h₁)

end ProjMap

variable (K : Type u) [Field K] (m n : ℕ)

/-- The `(m + 1)`-dimensional subspaces `W ⊆ Kⁿ⁺¹`, i.e. the `K`-points of the Grassmannian
`Gr(m + 1, n + 1)`: the `m`-planes `ℙ(W) ⊆ ℙⁿ_K`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
def Subspaces : Type u := {W : Submodule K (Fin (n + 1) → K) // Module.finrank K W = m + 1}

variable {K m n}

namespace Subspaces

/-- The chosen basis `b₀, …, bₘ` of `W`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def basis (W : Subspaces K m n) : Module.Basis (Fin (m + 1)) K W.1 :=
  Module.finBasisOfFinrankEq K W.1 W.2

/-- The coordinate `xᵢ` restricted to `W`, in the coordinates of the basis: `Σⱼ (bⱼ)ᵢ yⱼ`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def linearForm (W : Subspaces K m n) (i : Fin (n + 1)) :
    MvPolynomial (Fin (m + 1)) K :=
  ∑ j, MvPolynomial.C ((W.basis j : Fin (n + 1) → K) i) * MvPolynomial.X j

/-- Restriction of polynomials to `W`: `K[x₀, …, xₙ] → K[y₀, …, yₘ]`, `xᵢ ↦ Σⱼ (bⱼ)ᵢ yⱼ`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def restrict (W : Subspaces K m n) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.aeval W.linearForm

/-- Restriction to `W` is surjective: `yⱼ` is the image of any linear form extending the `j`-th
coordinate functional of the basis of `W`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem restrict_surjective (W : Subspaces K m n) : Function.Surjective W.restrict := by
  classical
  rw [← AlgHom.range_eq_top, _root_.eq_top_iff, ← MvPolynomial.adjoin_range_X,
    Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (W.basis.coord j)
  refine ⟨∑ i, MvPolynomial.C (φ fun l => if i = l then 1 else 0) * MvPolynomial.X i, ?_⟩
  have hb : ∀ j', φ (W.basis j' : Fin (n + 1) → K) = if j' = j then 1 else 0 := by
    intro j'
    have := LinearMap.congr_fun hφ (W.basis j')
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self] at this
    rw [this, Finsupp.single_apply]
  have hterm : ∀ j', ∑ i, MvPolynomial.C (φ fun l => if i = l then 1 else 0) *
      (MvPolynomial.C ((W.basis j' : Fin (n + 1) → K) i) * MvPolynomial.X j') =
        MvPolynomial.C (φ (W.basis j' : Fin (n + 1) → K)) * MvPolynomial.X j' := by
    intro j'
    rw [φ.pi_apply_eq_sum_univ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, MvPolynomial.C_mul, ← mul_assoc,
      mul_comm (MvPolynomial.C _) (MvPolynomial.C _)]
  show MvPolynomial.aeval W.linearForm
      (∑ i, MvPolynomial.C (φ fun l => if i = l then 1 else 0) * MvPolynomial.X i) =
    MvPolynomial.X j
  simp only [linearForm, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hterm, hb]
  simp

/-- Restriction to `W` preserves degrees.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def gradedRestrict (W : Subspaces K m n) : grading K n →+*ᵍ grading K m where
  toRingHom := W.restrict.toRingHom
  map_mem {d x} hx := by
    have := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).aeval W.linearForm (n := 1)
      fun i => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
        MvPolynomial.isHomogeneous_C_mul_X _ _
    rw [one_mul] at this
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr this

/-- The linear embedding `ℙ(W) = ℙᵐ_K ↪ ℙⁿ_K`: `Proj` of restriction to `W`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def embed (W : Subspaces K m n) : projectiveSpace K m ⟶ projectiveSpace K n :=
  Proj.map W.gradedRestrict (ProjMap.irrelevant_le_map_of_surjective _ W.restrict_surjective)

/-- The embedding of a plane is a closed immersion.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
theorem isClosedImmersion_embed (W : Subspaces K m n) : IsClosedImmersion W.embed :=
  ProjMap.isClosedImmersion_projMap _ W.restrict_surjective _

/-- The Plücker coordinates of `W`: the maximal minors of its basis matrix, indexed by the
`(m + 1)`-element subsets (as embeddings `Fin (m + 1) ↪ Fin (n + 1)`) of the coordinates. Another
basis multiplies them by one nonzero scalar, the determinant of the change of basis.
See more: simpson-moduli-i, §1, p. 56, prose
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def plucker (W : Subspaces K m n) : (Fin (m + 1) ↪ Fin (n + 1)) → K :=
  fun ι => (Matrix.of fun a c : Fin (m + 1) => (W.basis c : Fin (n + 1) → K) (ι a)).det

/-- The Zariski topology of `Gr(m + 1, n + 1)(K)` through the Plücker embedding: generated by the
loci `D₊(P) = {W | P(plücker W) ≠ 0}` of homogeneous polynomials `P` in the Plücker coordinates
(well defined, as `P` is homogeneous and the coordinates are fixed up to a nonzero scalar).
Over a finite field `K` this topology is discrete.
See more: simpson-moduli-i, §1, p. 56, prose
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable instance : TopologicalSpace (Subspaces K m n) :=
  .generateFrom {U | ∃ (P : MvPolynomial (Fin (m + 1) ↪ Fin (n + 1)) K) (d : ℕ),
    P.IsHomogeneous d ∧ U = {W | MvPolynomial.eval W.plucker P ≠ 0}}

end Subspaces

variable (K m n)

/-- Simpson's linear sections `ℙ^{n-k} ⊂ ℙⁿ` (here `m = n - k`): the planes are the
`(m + 1)`-dimensional subspaces `W ⊆ Kⁿ⁺¹` with the Zariski topology of the Grassmannian, and
`W` is embedded as `ℙ(W) ≅ ℙᵐ_K ↪ ℙⁿ_K`, the closed immersion `Proj` of restriction to `W`.
See more: simpson-moduli-i, §1, p. 56, prose (auxiliary; the printed notion is
`IsKBoundedOnProjective`).
Catalogue: rt-def-k-bounded-family-sheaves. -/
noncomputable def linearSubspaces :
    LinearSections (projectiveSpace K n) (projectiveSpace K m) where
  Planes := Subspaces K m n
  embed W := W.embed
  isClosedImmersion_embed W := W.isClosedImmersion_embed

end PlaneSections

end PlaneSectionsOfProjectiveSpace

/-- Simpson's `k`-bounded family on `ℙⁿ_K`, with `m = n - k`: some bounded family `F'` of sheaves
on `ℙᵐ_K = ℙ^{n-k}_K` contains the restriction of each `S ∈ F` to every plane of a nonempty open
set of `m`-planes `ℙᵐ ⊂ ℙⁿ`, open in the Zariski topology of the Grassmannian `Gr(m + 1, n + 1)(K)`
(`PlaneSections.linearSubspaces`, Plücker topology). The planes are not a parameter.
Regime: the source has `F` of pure dimension `d` on `ℙⁿ` and `0 ≤ k < d`; here neither is asked: any family on `ℙⁿ_K` and any `m` (for `m > n` there are no planes); the source's
base is `ℂ`, here any field `K`.
See more: simpson-moduli-i, §1, p. 56, prose.
Catalogue: rt-def-k-bounded-family-sheaves. -/
def IsKBoundedOnProjective (K : Type u) [Field K] (n m : ℕ)
    (F : Set (PlaneSections.projectiveSpace K n).Modules) : Prop :=
  (PlaneSections.linearSubspaces K m n).IsKBounded (PlaneSections.toBase K m) F

end AlgebraicGeometry.Scheme
