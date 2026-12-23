import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Canon.AlgebraicGeometry.Stack.BunG.LevelStructure
import Canon.AlgebraicGeometry.Stack.Artin

noncomputable section

universe u

open CategoryTheory Limits Pseudofunctor

attribute [-instance] CoGrothendieck.categoryStruct

namespace AlgebraicGeometry

namespace Scheme.Modules
variable {Y : Scheme.{u}}

/-- `M` has generic rank `n`: `M|_V ≅ O_V^n` on a dense open `V ↪ Y` (`n = 0`: torsion).
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
def IsGenericallyOfRank (n : ℕ) (M : Y.Modules) : Prop :=
  ∃ (V : Scheme.{u}) (ι : V ⟶ Y) (_ : IsOpenImmersion ι), Dense (Set.range ι) ∧
    Nonempty (M.restrict ι ≅ SheafOfModules.free (ULift.{u} (Fin n)))

/-- `M` is flat over `T` along `q`: `Γ(W, M)` is `Γ(V, O_T)`-flat for affine `W ⊆ q⁻¹ V`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
def IsFlatOver {T : Scheme.{u}} (q : Y ⟶ T) (M : Y.Modules) : Prop :=
  ∀ (V : T.Opens) (W : Y.Opens) (h : W ≤ q ⁻¹ᵁ V), IsAffineOpen V → IsAffineOpen W →
    letI : Module Γ(T, V) Γ(M, W) := Module.compHom _ (q.appLE V W h).hom
    Module.Flat Γ(T, V) Γ(M, W)

/-- `Γ(Y, Q)` is a finite `K`-module of rank `a`, `K` acting through `π : Y → Spec K`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
def HasGlobalRank {K : CommRingCat.{u}} (π : Y ⟶ Spec K) (a : ℕ) (Q : Y.Modules) : Prop :=
  letI : Module K Γ(Q, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
  Module.Finite K Γ(Q, ⊤) ∧ Module.finrank K Γ(Q, ⊤) = a

/-- `M` of generic rank `n` has degree `d = h⁰(M/N) - h⁰(O^n/N)`, `N ↪ M, O^n` torsion quotients.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
def HasDegree {K : CommRingCat.{u}} (π : Y ⟶ Spec K) (n : ℕ) (d : ℤ) (M : Y.Modules) : Prop :=
  ∃ (N : Y.Modules) (i : N ⟶ M) (j : N ⟶ SheafOfModules.free (ULift.{u} (Fin n))) (a b : ℕ),
    Mono i ∧ Mono j ∧ (cokernel i).IsGenericallyOfRank 0 ∧ (cokernel j).IsGenericallyOfRank 0 ∧
    HasGlobalRank π a (cokernel i) ∧ HasGlobalRank π b (cokernel j) ∧ d = a - b

/-- `O_V^n ↠ M|_V` near every point; for `M = ⊕_{i ≤ h} O/O(-D_i)` on a curve: `h ≤ n`.
See more: fgkv-geometric-whittaker, §3.3, prose, formula (3.1).
Catalogue: rt-con-open-substack-coh-n-degree-components-coh-n-m. -/
def IsLocallyGeneratedBy (n : ℕ) (M : Y.Modules) : Prop :=
  ∀ y : Y, ∃ (V : Scheme.{u}) (ι : V ⟶ Y) (_ : IsOpenImmersion ι), y ∈ Set.range ι ∧
    ∃ f : Quiver.Hom (V := V.Modules) (SheafOfModules.free (ULift.{u} (Fin n))) (M.restrict ι),
      Epi f

/-- The torsion of `M` has length `≤ ℓ`: every torsion subsheaf has `h⁰ ≤ ℓ` (none if `ℓ < 0`).
See more: fgv-whittaker-patterns, §5.2, unnumbered.
Catalogue: rt-con-stratification-c-k-e-k-length-torsion. -/
def HasTorsionLengthLE {K : CommRingCat.{u}} (π : Y ⟶ Spec K) (ℓ : ℤ) (M : Y.Modules) : Prop :=
  ∀ (N : Y.Modules) (i : N ⟶ M), Mono i → N.IsGenericallyOfRank 0 →
    ∃ a : ℕ, HasGlobalRank π a N ∧ (a : ℤ) ≤ ℓ

end Scheme.Modules

namespace relativeModules

variable {X S : Scheme.{u}} (p : X ⟶ S) {T : Over S}

/-- The point `Spec κ(t) → T` over `S`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
abbrev point (t : T.left) : Over S := Over.mk (T.left.fromSpecResidueField t ≫ T.hom)

/-- `M ↦ M_t`, pullback along the fibre `X_t = X ×_S Spec κ(t) → X_T`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
abbrev fibre (t : T.left) :
    ((Over.pullback p).obj T).left.Modules ⥤ ((Over.pullback p).obj (point t)).left.Modules :=
  Scheme.Modules.pullback ((Over.pullback p).map
    (Over.homMk (U := point t) (V := T) (T.left.fromSpecResidueField t) rfl)).left

@[inherit_doc fibre]
abbrev fibreProj (t : T.left) :
    ((Over.pullback p).obj (point t)).left ⟶ Spec (T.left.residueField t) := pullback.fst _ _

/-- `L_T`, the pullback of `L` on `X` to `X_T`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def constFamily (T : Over S) (L : X.Modules) : ((Over.pullback p).obj T).left.Modules :=
  (Scheme.Modules.pullback (pullback.snd T.hom p)).obj L

/-- `M ∈ Coh_n(T)`: finitely presented, flat over `T`, each `M_t` of generic rank `n` (`n = 0`:
torsion); `M ∈ Coh^d_n(T)` (`d = some d`): moreover each `M_t` has degree `d`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
def IsCoh (n : ℕ) (d : Option ℤ) (M : ((Over.pullback p).obj T).left.Modules) : Prop :=
  SheafOfModules.IsFinitePresentation M ∧ M.IsFlatOver (pullback.fst T.hom p) ∧
    ∀ t, ((fibre p t).obj M).IsGenericallyOfRank n ∧
      ∀ d' ∈ d, ((fibre p t).obj M).HasDegree (fibreProj p t) n d'

/-- FGKV's `Coh_n(T)` (`Coh_{n,m}(T)`): torsion, `≤ n` summands at each point of `M_t` (deg `m`).
See more: fgkv-geometric-whittaker, §3.3, prose, formula (3.1).
Catalogue: rt-con-open-substack-coh-n-degree-components-coh-n-m. -/
def IsTorsionBounded (n : ℕ) (m : Option ℕ) (M : ((Over.pullback p).obj T).left.Modules) : Prop :=
  IsCoh p 0 none M ∧ ∀ t, ((fibre p t).obj M).IsLocallyGeneratedBy n ∧
    ∀ m' ∈ m, ((fibre p t).obj M).HasDegree (fibreProj p t) 0 m'

/-- `M ∈ C_k(T) = ⋃_{d ≥ c} C^d_k(T)`: `M ∈ Coh_k(T)`, each `M_t` of some degree `d ≥ c = c_{g,n}`
with `Hom(M_t, L^est_t) = 0`; `M ∈ C^d_k(T)` for `d = some d` (empty if `d < c`). Degrees are FGV's
normalised ones for a curve of genus `g`: `M_t` has degree `d` when its usual degree (`HasDegree`)
is `d + k(k-1)(g-1)`, so that `O ⊕ Ω ⊕ … ⊕ Ω^{k-1}` has degree `0`.
See more: fgv-whittaker-patterns, §3.3, unnumbered (construction preceding §3.4).
Catalogue: rt-con-open-substacks-c-d-k-c-k. -/
def IsC (L : X.Modules) (g c : ℤ) (k : ℕ) (d : Option ℤ)
    (M : ((Over.pullback p).obj T).left.Modules) : Prop :=
  IsCoh p k none M ∧ ∀ t, ∃ d' ≥ c, (∀ d₀ ∈ d, d' = d₀) ∧
    ((fibre p t).obj M).HasDegree (fibreProj p t) k (d' + (k : ℤ) * ((k : ℤ) - 1) * (g - 1)) ∧
    ∀ f : (fibre p t).obj M ⟶ (fibre p t).obj (constFamily p T L), f = 0

/-- Torsion of length `≤ ℓ` on every fibre (`exact = false`), or exactly `ℓ` (`exact = true`).
See more: fgv-whittaker-patterns, §5.2, unnumbered.
Catalogue: rt-con-stratification-c-k-e-k-length-torsion. -/
def TorsionLength (exact : Bool) (ℓ : ℤ) (M : ((Over.pullback p).obj T).left.Modules) : Prop :=
  ∀ t, ((fibre p t).obj M).HasTorsionLengthLE (fibreProj p t) ℓ ∧
    (exact → ¬ ((fibre p t).obj M).HasTorsionLengthLE (fibreProj p t) (ℓ - 1))

/-- The substack of families `(T, M)` cut out by `P`, cartesian morphisms: `Coh_n`, `Coh^d_n` for
`P = IsCoh p n d`; FGKV's `Coh_n`, `Coh_{n,m}` for `IsTorsionBounded p n m`; `C_k`, `C^d_k` for
`IsC p L g c k d`; `C_{k,≤ℓ}` (`C_{k,<ℓ} = C_{k,≤ℓ-1}`), `C_{k,ℓ}` for `IsC ∧ TorsionLength`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
abbrev Substack (P : ∀ T : Over S, ((Over.pullback p).obj T).left.Modules → Prop) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun a : WideSubcategory (relativeModules.cartesian p) ↦
    P a.obj.base a.obj.fiber

/-- `(T, L_T)`, the constant family of `L` over `T`, as an object of the Grothendieck
construction of the relative module families.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev constObj (T : Over S) (L : X.Modules) : CoGrothendieck (relativeModules p) :=
  ⟨T, constFamily p T L⟩

/-- The tautological morphism `(T, L_T) → (S, L_S)` over `T → S`, with fibre the canonical
`L_T ≅ (X_T → X_S)^* L_S` (`X_T → X_S → X` is `X_T → X`); it pins the identification
`L_{T'} ≅ f^* L_T` along any `f : T' → T`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def constTaut (T : Over S) (L : X.Modules) : constObj p T L ⟶ constObj p (Over.mk (𝟙 S)) L where
  base := Over.homMk T.hom
  fiber := ((Scheme.Modules.pullbackCongr (pullback.lift_snd _ _ _).symm).app L ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app L).hom

/-- For `S = Spec R`: `Ω^{⊗j}_T`, the pullback to `X_T` of `Ω^{⊗j}_{X/R}` (`Scheme.canonicalPower`;
`Ω_{X_T/T}` is the pullback of `Ω_{X/S}`): `Ω^{k-1}_T` for `E_k`, `Ω^k_T` for `E_k^∨`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev canonicalFamily {R : CommRingCat.{u}} (q : X ⟶ Spec R) (T : Over (Spec R)) (j : ℕ) :
    ((Over.pullback q).obj T).left.Modules :=
  constFamily q T (Scheme.canonicalPower q j)

/-- The inclusion of a substack into the category of families `(T, M)`.
See more: fgv-whittaker-patterns, §2, unnumbered (opening paragraph).
Catalogue: rt-con-stack-coherent-sheaves-generic-rank-n. -/
abbrev Substack.ι (P : ∀ T : Over S, ((Over.pullback p).obj T).left.Modules → Prop) :
    Substack p P ⥤ CoGrothendieck (relativeModules p) :=
  ObjectProperty.ι _ ⋙ wideSubcategoryInclusion (relativeModules.cartesian p)

/-- Triples `(A, (T, M), s)`: `A → (S, Ω_S)` a family over `(S, Ω_S)`, `(T, M)` a point of `C_k`,
`s : A → (T, M)`; morphisms are pairs commuting with the maps to `(S, Ω_S)` and with `s`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev SectionData (L Ω : X.Modules) (g c : ℤ) (k : ℕ) :=
  Comma (Over.forget (constObj p (Over.mk (𝟙 S)) Ω)) (Substack.ι p fun _ M ↦ IsC p L g c k none M)

/-- `E_k` (`Ω = Ω^{k-1}`), a category over `Sch/S`: the full subcategory of `SectionData` where
`A → (S, Ω_S)` is cartesian (so `A ≅ (T', Ω_{T'})` canonically, e.g. `constTaut`) and `s` lies
over an isomorphism `T' ≅ T`, i.e. pairs `(M_k ∈ C_k(T), s_k : Ω_T → M_k)`. A morphism is a
cartesian morphism of `C_k` with the canonical identification of the `Ω`'s, carrying `s` to `s'`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def SectionPair (L Ω : X.Modules) (g c : ℤ) (k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun e : SectionData p L Ω g c k ↦
    relativeModules.cartesian p e.left.hom ∧ IsIso e.hom.base

namespace SectionPair

variable (L Ω : X.Modules) (g c : ℤ) (k : ℕ)

/-- `E_k` is a category (full subcategory of `SectionData`).
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
instance : Category (SectionPair p L Ω g c k) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- The point `((T, Ω_T) → (S, Ω_S), (T, M_k), s_k)` of `E_k` given by `s_k : Ω_T → M_k`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def mk (a : Substack p fun _ M ↦ IsC p L g c k none M)
    (s : constFamily p a.obj.obj.base Ω ⟶ a.obj.obj.fiber) : SectionPair p L Ω g c k :=
  ⟨⟨Over.mk (constTaut p a.obj.obj.base Ω), a,
    (Pseudofunctor.CoGrothendieck.ι (relativeModules p) a.obj.obj.base).map s⟩,
    Iso.isIso_hom _, inferInstanceAs (IsIso (𝟙 _))⟩

variable {p L Ω g c k}

/-- `M_k`, the sheaf of a point of `E_k`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev sheaf (e : SectionPair p L Ω g c k) :
    ((Over.pullback p).obj e.obj.right.obj.obj.base).left.Modules :=
  e.obj.right.obj.obj.fiber

variable (p L Ω g c k)

/-- `ρ_k : E_k → C_k`, forgetting `s_k`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def ρ : SectionPair p L Ω g c k ⥤ Substack p fun _ M ↦ IsC p L g c k none M :=
  ObjectProperty.ι _ ⋙ Comma.snd _ _

/-- `E^0_k ⊆ E_k`: the full subcategory where `s_k` is injective on every fibre `X_t`.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def injective : ObjectProperty (SectionPair p L Ω g c k) :=
  fun e ↦ ∀ t, Mono ((fibre p t).map e.obj.hom.fiber)

/-- `j_k : E^0_k ↪ E_k`, the inclusion of the full subcategory.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev j : (injective p L Ω g c k).FullSubcategory ⥤ SectionPair p L Ω g c k :=
  (injective p L Ω g c k).ι

/-- `E_{k,≤ℓ}`, `E_{k,ℓ}` (`ρ_k⁻¹ C_{k,…}`) as full subcategories; `E0_{k,…} = injective ⊓ ·` and
`Et_{k,…} = (injective)ᶜ ⊓ ·`, `Et_k = E_k - E0_k` (FGV §5.2).
See more: fgv-whittaker-patterns, §5.2, unnumbered.
Catalogue: rt-con-stratification-c-k-e-k-length-torsion. -/
def torsion (exact : Bool) (ℓ : ℤ) : ObjectProperty (SectionPair p L Ω g c k) :=
  fun e ↦ TorsionLength p exact ℓ e.sheaf

/-- `E_k` with `Ω = Ω^{⊗(k-1)}_{X/R}` (`S = Spec R`). FGV use `k ≥ 1` only; at `k = 0` the
subtraction `k - 1` is in `ℕ`, so this is the junk value `Ω^{⊗0} = O` (not the tangent sheaf).
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev canonical {R : CommRingCat.{u}} (q : X ⟶ Spec R) (L : X.Modules) (g c : ℤ) (k : ℕ) :=
  SectionPair q L (Scheme.canonicalPower q (k - 1)) g c k

end SectionPair

/-- Diagrams `A → M' → (T, M)`: `A → (S, Ω_S)` over `(S, Ω_S)`, `(T, M)` a point of `C_k`;
morphisms commute with the maps to `(S, Ω_S)` and with both arrows.
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev ExtensionData (L Ω : X.Modules) (g c : ℤ) (k : ℕ) :=
  Comma (Over.forget (constObj p (Over.mk (𝟙 S)) Ω))
    (Comma.fst (𝟭 (CoGrothendieck (relativeModules p)))
      (Substack.ι p fun _ M ↦ IsC p L g c k none M))

/-- `E_k^∨` (`Ω = Ω^k`), a category over `Sch/S`: `A → (S, Ω_S)` cartesian (`A ≅ (T, Ω_T)`), both
arrows over isomorphisms of bases, and `0 → Ω_T → M' → M → 0` short exact (read on `X_T`):
extensions of `M ∈ C_k(T)` by `Ω_T`, with cartesian morphisms commuting with `ι`, `π`. At
`T = S = Spec R` with `Ω = canonicalPower` this is `Scheme.CanonicalExtension` (`j = k - 1`).
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def Extension (L Ω : X.Modules) (g c : ℤ) (k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun e : ExtensionData p L Ω g c k ↦
    relativeModules.cartesian p e.left.hom ∧ IsIso e.hom.base ∧ IsIso e.right.hom.base ∧
      ∃ w, (ShortComplex.mk (C := ((Over.pullback p).obj e.left.left.base).left.Modules)
        e.hom.fiber (((relativeModules p).map e.hom.base.op.toLoc).toFunctor.map
          e.right.hom.fiber) w).ShortExact

namespace Extension

variable (L Ω : X.Modules) (g c : ℤ) (k : ℕ)

/-- `E_k^∨` is a category (full subcategory of `ExtensionData`).
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
instance : Category (Extension p L Ω g c k) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- `E_k^{∨0} ⊆ E_k^∨`: the full subcategory of extensions with `M_{k+1} ∈ C_{k+1}` (normalised
degree for `k + 1`).
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
def inC : ObjectProperty (Extension p L Ω g c k) :=
  fun e ↦ IsC p L g c (k + 1) none e.obj.right.left.fiber

/-- `E_k^∨` with `Ω = Ω^{⊗k}_{X/R}` (`S = Spec R`).
See more: fgv-whittaker-patterns, formulas (3.4), (3.5).
Catalogue: rt-con-open-substacks-e-0-k-e-k-0-embedding-j-k. -/
abbrev canonical {R : CommRingCat.{u}} (q : X ⟶ Spec R) (L : X.Modules) (g c : ℤ) (k : ℕ) :=
  Extension q L (Scheme.canonicalPower q k) g c k

end Extension

end relativeModules

end AlgebraicGeometry
