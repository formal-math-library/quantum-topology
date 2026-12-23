import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.RingTheory.Derivation.Lie

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

set_option hygiene false in
/-- Coherence (finite presentation) of an `𝒪_X`-module. -/
local notation "Coh" => SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)

/-- `M` is locally free near `Z ⊆ X`: its restriction to some open `W ⊇ Z` is locally free.
See more: simpson-moduli-i, p. 50, prose (Introduction).
Catalogue: rt-def-condition-lf. -/
def Modules.IsLocallyFreeNear (M : X.Modules) (Z : Set X) : Prop :=
  ∃ W : X.Opens, Z ⊆ W ∧ SheafOfModules.IsLocallyFree (M.restrict W.ι)

section LambdaModule

variable {Λ : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{u}} (ι : X.ringCatSheaf ⟶ Λ)

/-- The underlying `𝒪_X`-module of a `Λ`-module: restriction of scalars along `ι : 𝒪_X ⟶ Λ`.
See more: simpson-moduli-i, §3, unnumbered (opening paragraph).
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
noncomputable abbrev underlyingModule : SheafOfModules.{u} Λ ⥤ X.Modules :=
  SheafOfModules.restrictScalars ι

/-- The underlying subsheaf of a sub-`Λ`-module `E' ⊂ E`: the image of `E'` in the underlying
sheaf of `E`.
See more: simpson-moduli-i, §3, unnumbered (opening paragraph).
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
noncomputable def underlyingSubsheaf {E : SheafOfModules.{u} Λ} (F : Subobject E) :
    Subobject ((underlyingModule ι).obj E) :=
  imageSubobject ((underlyingModule ι).map F.arrow)

set_option hygiene false in
local notation "𝕌" => (underlyingModule ι).obj

set_option hygiene false in
local notation "𝕊" => underlyingSubsheaf ι

/-- A `Λ`-module is of pure dimension `d` if its underlying sheaf is pure of dimension `d`; its
Hilbert polynomial, rank and slope are `H.hilbertPoly`, `H.rank`, `H.slope` of that sheaf.
See more: simpson-moduli-i, §3, unnumbered (opening paragraph).
Catalogue: rt-def-pure-dimension-d-hilbert-polynomial-rank-slope-lambda-module. -/
def IsPureOfDimension (d : WithBot ℕ∞) (E : SheafOfModules.{u} Λ) : Prop :=
  (𝕌 E).IsPure ∧ (𝕌 E).dimension = d

/-- `E` satisfies condition LF(X): its underlying sheaf is a locally free `𝒪_X`-module.
See more: simpson-moduli-i, p. 65, prose.
Catalogue: rt-def-condition-lf-2. -/
def SatisfiesLFX (E : SheafOfModules.{u} Λ) : Prop := SheafOfModules.IsLocallyFree (𝕌 E)

namespace HilbertPolynomialData

variable (H : X.HilbertPolynomialData)

/-- `E` is μ-semistable if it is coherent and pure and `μ(E') ≤ μ(E)` for every coherent
sub-`Λ`-module `E'` with `0 < r(E') < r(E)`.
See more: simpson-moduli-i, §3, unnumbered.
Catalogue: rt-def-slope-semistability-lambda-module. -/
def IsLambdaSlopeSemistable (E : SheafOfModules.{u} Λ) : Prop :=
  Coh (𝕌 E) ∧ (𝕌 E).IsPure ∧ ∀ F : Subobject E, Coh (𝕊 F : X.Modules) → 0 < H.rank (𝕊 F) →
    H.rank (𝕊 F) < H.rank (𝕌 E) → H.slope (𝕊 F) ≤ H.slope (𝕌 E)

/-- `E` is μ-stable if it is nonzero, coherent and pure and `μ(E') < μ(E)` for every coherent
sub-`Λ`-module `E'` with `0 < r(E') < r(E)`.
See more: simpson-moduli-i, §3, unnumbered.
Catalogue: rt-def-slope-semistability-lambda-module. -/
def IsLambdaSlopeStable (E : SheafOfModules.{u} Λ) : Prop :=
  ¬ IsZero E ∧ Coh (𝕌 E) ∧ (𝕌 E).IsPure ∧ ∀ F : Subobject E, Coh (𝕊 F : X.Modules) →
    0 < H.rank (𝕊 F) → H.rank (𝕊 F) < H.rank (𝕌 E) → H.slope (𝕊 F) < H.slope (𝕌 E)

/-- `E` is p-semistable if it is coherent and pure and for every coherent sub-`Λ`-module `E'` with
`0 < r(E') < r(E)` there is `N` with `p(E', n) / r(E') ≤ p(E, n) / r(E)` for all `n ≥ N`.
See more: simpson-moduli-i, §3, unnumbered.
Catalogue: rt-def-gieseker-semistability-lambda-module. -/
def IsLambdaGiesekerSemistable (E : SheafOfModules.{u} Λ) : Prop :=
  Coh (𝕌 E) ∧ (𝕌 E).IsPure ∧ ∀ F : Subobject E, Coh (𝕊 F : X.Modules) → 0 < H.rank (𝕊 F) →
    H.rank (𝕊 F) < H.rank (𝕌 E) → ∃ N : ℕ, ∀ n ≥ N,
      (H.normalizedHilbertPoly (𝕊 F)).eval (n : ℚ) ≤ (H.normalizedHilbertPoly (𝕌 E)).eval (n : ℚ)

/-- `E` is p-stable if it is nonzero, coherent and pure and the inequality of normalized Hilbert
polynomials is eventually strict for every coherent sub-`Λ`-module `E'` with `0 < r(E') < r(E)`.
See more: simpson-moduli-i, §3, unnumbered.
Catalogue: rt-def-gieseker-semistability-lambda-module. -/
def IsLambdaGiesekerStable (E : SheafOfModules.{u} Λ) : Prop :=
  ¬ IsZero E ∧ Coh (𝕌 E) ∧ (𝕌 E).IsPure ∧ ∀ F : Subobject E, Coh (𝕊 F : X.Modules) →
    0 < H.rank (𝕊 F) → H.rank (𝕊 F) < H.rank (𝕌 E) → ∃ N : ℕ, ∀ n ≥ N,
      (H.normalizedHilbertPoly (𝕊 F)).eval (n : ℚ) < (H.normalizedHilbertPoly (𝕌 E)).eval (n : ℚ)

/-- A p-semistable `Λ`-module `E` is semisimple (polystable), `gr(E) ≅ E`, if it is a finite
direct sum of p-stable `Λ`-modules with the normalized Hilbert polynomial of `E` (its
Jordan–Hölder factors).
See more: simpson-moduli-i, Theorem 4.7(3), p. 104, prose within the theorem statement.
Catalogue: rt-def-semisimple-object. -/
def IsLambdaPolystable (E : SheafOfModules.{u} Λ) : Prop :=
  H.IsLambdaGiesekerSemistable ι E ∧ ∃ (k : ℕ) (F : Fin k → SheafOfModules.{u} Λ),
    (∀ i, H.IsLambdaGiesekerStable ι (F i) ∧
      H.normalizedHilbertPoly (𝕌 (F i)) = H.normalizedHilbertPoly (𝕌 E)) ∧
    Nonempty (E ≅ ∐ F)

/-- Condition LF near `Z ⊆ X` (LF(s) for `Z = s(S)`): `E` is p-semistable with a Jordan–Hölder
filtration `0 = E₀ ⊂ ⋯ ⊂ E_k = E` by sub-`Λ`-modules whose quotients (the summands of `gr E`) are
p-stable with the normalized Hilbert polynomial of `E` and locally free near `Z`.
See more: simpson-moduli-i, p. 50, prose (Introduction).
Catalogue: rt-def-condition-lf. -/
def IsGrLocallyFreeNear (E : SheafOfModules.{u} Λ) (Z : Set X) : Prop :=
  H.IsLambdaGiesekerSemistable ι E ∧ ∃ (k : ℕ) (F : Fin (k + 1) → Subobject E), Monotone F ∧
    IsZero (F 0 : SheafOfModules.{u} Λ) ∧ F (Fin.last k) = ⊤ ∧
      ∀ (i : Fin k) (h : F i.castSucc ≤ F i.succ),
      H.IsLambdaGiesekerStable ι (cokernel (Subobject.ofLE _ _ h)) ∧
      H.normalizedHilbertPoly (𝕌 (cokernel (Subobject.ofLE _ _ h))) =
        H.normalizedHilbertPoly (𝕌 E) ∧ (𝕌 (cokernel (Subobject.ofLE _ _ h))).IsLocallyFreeNear Z

/-- Condition LF(ξ) on the fibre: `gr(E)` is locally free at the point `x = ξ(s)`.
See more: simpson-moduli-i, p. 105, prose, immediately before 4.8.1.
Catalogue: rt-def-condition-lf-local-freeness-gr-along-section. -/
def IsGrLocallyFreeAt (E : SheafOfModules.{u} Λ) (x : X) : Prop := H.IsGrLocallyFreeNear ι E {x}

end HilbertPolynomialData

end LambdaModule

/-- A sheaf with `W`-valued operator `(E, ψ)`: an `𝒪_X`-module `E` with `ψ : E → E ⊗ W`
(`Modules.tensorRight W` of `Canon.AlgebraicGeometry.Modules.TensorTwist`; `W` a
vector bundle in the source, any `𝒪_X`-module here). Higgs sheaves are the case `W = Ω¹_X`.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
structure Modules.SheafWithOperator (W : X.Modules) where
  /-- The underlying sheaf `E`. -/
  sheaf : X.Modules
  /-- The operator `ψ : E → E ⊗ W`. -/
  operator : sheaf ⟶ (Modules.tensorRight W).obj sheaf

namespace Modules.SheafWithOperator

variable {W : X.Modules} (E : W.SheafWithOperator)

/-- A subsheaf `F ⊂ E` is `ψ`-invariant if `ψ` maps `F` into `F ⊗ W`.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
def IsInvariant (F : Subobject E.sheaf) : Prop :=
  ∃ ψF : (F : X.Modules) ⟶ (Modules.tensorRight W).obj F,
    ψF ≫ (Modules.tensorRight W).map F.arrow = F.arrow ≫ E.operator

/-- `(E, ψ)` is semistable (with respect to the polarisation `H` of `X`) if `E` is coherent and
torsion-free (pure of positive rank) and `μ(F) ≤ μ(E)` for every `ψ`-invariant coherent subsheaf
`F` of positive rank.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
def IsSemistable (H : X.HilbertPolynomialData) : Prop :=
  Coh E.sheaf ∧ E.sheaf.IsPure ∧ 0 < H.genericRank E.sheaf ∧ ∀ F : Subobject E.sheaf,
    E.IsInvariant F → Coh (F : X.Modules) → 0 < H.genericRank F →
      H.bundleSlope F ≤ H.bundleSlope E.sheaf

/-- `(E, ψ)` is stable if it is semistable and `μ(F) < μ(E)` for every `ψ`-invariant coherent
subsheaf `F` with `0 < rk F < rk E`.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
def IsStable (H : X.HilbertPolynomialData) : Prop :=
  E.IsSemistable H ∧ ∀ F : Subobject E.sheaf, E.IsInvariant F → Coh (F : X.Modules) →
    0 < H.genericRank F → H.genericRank F < H.genericRank E.sheaf →
      H.bundleSlope F < H.bundleSlope E.sheaf

end Modules.SheafWithOperator

/-- `e : Fin n → Γ(G, ⊤)` is a frame of `G`: on every open `U` the restrictions of the `eᵢ` form a
basis of `Γ(G, U)` over `Γ(T, U)`, that is `e` induces `𝒪_T^n ≅ G`.
See more: simpson-moduli-ii, p. 56, prose (§9, unnumbered).
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
def Modules.IsFrame {T : Scheme.{u}} (G : T.Modules) {n : ℕ} (e : Fin n → Γ(G, ⊤)) : Prop :=
  ∀ U : T.Opens,
    LinearIndependent Γ(T, U) (fun i ↦ G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e i)) ∧
    Submodule.span Γ(T, U)
      (Set.range fun i ↦ G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e i)) = ⊤

/-- The frame bundle `P → Y` of a rank-`n` sheaf `F`: it carries a universal frame of `F|_P`, and
every frame of `g^* F` over `g : T ⟶ Y` is the pullback of it along a unique `h : T ⟶ P` over `Y`.
The frame bundle of the underlying locally free sheaf only: no connection, no `GL(n)`-action.
See more: simpson-moduli-ii, p. 56, prose (§9, unnumbered).
Catalogue: rt-con-frame-bundle-flat-vector-bundle. -/
structure FrameBundle {Y : Scheme.{u}} (F : Y.Modules) (n : ℕ) where
  /-- The total space `P`. -/
  total : Scheme.{u}
  /-- The projection `P ⟶ Y`. -/
  proj : total ⟶ Y
  /-- The universal frame of `proj^* F`. -/
  frame : Fin n → Γ((Modules.pullback proj).obj F, ⊤)
  isFrame : Modules.IsFrame _ frame
  universal : ∀ (T : Scheme.{u}) (g : T ⟶ Y) (e : Fin n → Γ((Modules.pullback g).obj F, ⊤)),
    Modules.IsFrame _ e → ∃! h : T ⟶ total, ∃ w : h ≫ proj = g, ∀ i, e i =
      ((Modules.pullbackCongr w).hom.app F).app ⊤ (((Modules.pullbackComp h proj).hom.app F).app ⊤
        (((Modules.pullback h).obj _).presheaf.map (homOfLE (Scheme.Hom.preimage_top h).ge).op
          (((Modules.pullbackPushforwardAdjunction h).unit.app _).app ⊤ (frame i))))

variable {S : Scheme.{u}}

/-- A locally free subsheaf `V ⊂ T_X`: on every affine open `U` an injective `𝒪_X(U)`-linear anchor
`V(U) → Der(𝒪_X(U)) = T_X(U)`, compatible with restriction between affine opens, vertical for
`f : X ⟶ S` (`df|_V = 0`) and closed under the Lie bracket.
See more: simpson-moduli-i, p. 88, prose (⸢More generally⸣).
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
structure InvolutiveVerticalSubsheaf (f : X ⟶ S) where
  /-- The sheaf `V`. -/
  sheaf : X.Modules
  isLocallyFree : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) sheaf
  /-- The inclusion `V(U) ↪ Der(𝒪_X(U))` on an affine open `U`. -/
  anchor : ∀ U : X.affineOpens, Γ(sheaf, U) →ₗ[Γ(X, U)] Derivation ℤ Γ(X, U) Γ(X, U)
  anchor_injective : ∀ U, Function.Injective (anchor U)
  anchor_map : ∀ {U U' : X.affineOpens} (i : (U' : X.Opens) ⟶ U) (v : Γ(sheaf, U))
    (a : Γ(X, U)), anchor U' (sheaf.presheaf.map i.op v) (X.presheaf.map i.op a) =
      X.presheaf.map i.op (anchor U v a)
  vertical : ∀ (U : X.affineOpens) (W : S.Opens) (h : (U : X.Opens) ≤ f ⁻¹ᵁ W)
    (v : Γ(sheaf, U)) (t : Γ(S, W)), anchor U v (X.presheaf.map (homOfLE h).op (f.app W t)) = 0
  involutive : ∀ (U : X.affineOpens) (v w : Γ(sheaf, U)),
    ⁅anchor U v, anchor U w⁆ ∈ LinearMap.range (anchor U)

namespace InvolutiveVerticalSubsheaf

variable {f : X ⟶ S} (V : InvolutiveVerticalSubsheaf f)

/-- `u : 𝒪_X ⟶ R` and `g : V ⟶ R` satisfy the relations of `Λ(V)`: `g` is natural, and on
affine opens `[g v, u a] = u (v a)` and `[g v, g w] = g ⁅v, w⁆`; `g` is `𝒪_X`-linear,
`g (a • v) = u a * g v`.
See more: simpson-moduli-i, p. 88, prose (⸢More generally⸣).
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
def IsRepresentation {R : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{u}}
    (u : X.ringCatSheaf ⟶ R)
    (g : ∀ U : X.Opens, Γ(V.sheaf, U) →+ R.obj.obj (.op U)) : Prop :=
  (∀ {U U' : X.Opens} (i : U' ⟶ U) v,
    g U' (V.sheaf.presheaf.map i.op v) = R.obj.map i.op (g U v)) ∧
  (∀ (U : X.affineOpens) v (a : Γ(X, U)), g U v * u.hom.app _ a - u.hom.app _ a * g U v =
    u.hom.app _ (V.anchor U v a)) ∧
  (∀ (U : X.affineOpens) (v w z : Γ(V.sheaf, U)),
    V.anchor U z = ⁅V.anchor U v, V.anchor U w⁆ → g U v * g U w - g U w * g U v = g U z) ∧
  ∀ U (a : Γ(X, U)) (v : Γ(V.sheaf, U)), g U (a • v) = u.hom.app _ a * g U v

/-- The sheaf of rings of differential operators `Λ(V)` generated by `𝒪_X` and `V` subject to the
relations of `IsRepresentation`, with its universal property.
See more: simpson-moduli-i, p. 88, prose (⸢More generally⸣).
Catalogue: rt-con-sheaf-rings-differential-operators-locally-free-subsheaf-tan. -/
structure Envelope where
  /-- The sheaf of rings `Λ(V)`. -/
  ring : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{u}
  /-- `𝒪_X = Λ₀ ⟶ Λ(V)`. -/
  unit : X.ringCatSheaf ⟶ ring
  /-- `V ⟶ Λ(V)`. -/
  gen : ∀ U : X.Opens, Γ(V.sheaf, U) →+ ring.obj.obj (.op U)
  isRepresentation : V.IsRepresentation unit gen
  universal : ∀ (R : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{u})
    (u : X.ringCatSheaf ⟶ R)
    (g : ∀ U : X.Opens, Γ(V.sheaf, U) →+ R.obj.obj (.op U)), V.IsRepresentation u g →
      ∃! φ : ring ⟶ R, unit ≫ φ = u ∧ ∀ U v, φ.hom.app (.op U) (gen U v) = g U v

/-- `V = T(X/S)`: for affine opens `U ⊆ X` and `W ⊆ S` with `U ⊆ f⁻¹ W` (these `U` form a basis),
every derivation of `𝒪_X(U)` killing `𝒪_S(W)` lies in `V`, i.e. `V(U) = Der_{𝒪_S(W)}(𝒪_X(U))`;
then `H = V^*` and `Λ^{D,sing}` is `V.Envelope` for a degeneration `f` with normal-crossing special
fibre. No hypothesis is imposed on `f`, `X` or `S` (no smooth curve base, smooth total space,
projective `f` or normal-crossings fibre): this widens the degeneration setting. Such a `V`
exists only when the relative derivations form a locally free sheaf; otherwise none exists.
See more: Simpson, *Moduli of representations of the fundamental group of a smooth projective
variety I*, pp. 87–88.
Catalogue: rt-con-sheaf-h-degenerating-family-lambda-d-sing. -/
def IsRelativeTangent : Prop :=
  ∀ (U : X.affineOpens) (W : S.affineOpens) (h : (U : X.Opens) ≤ f ⁻¹ᵁ W)
    (D : Derivation ℤ Γ(X, U) Γ(X, U)),
    (∀ t : Γ(S, W), D (X.presheaf.map (homOfLE h).op (f.app W t)) = 0) →
      D ∈ LinearMap.range (V.anchor U)

/-- A `Λ^{D,sing}`-module: an `𝒪_X`-coherent sheaf of modules over `Λ(T(X/S))`, for `V` with
`hV : V.IsRelativeTangent` (`V = T(X/S)`) and an envelope `P` of `V`. No hypothesis is imposed on
`f`, `X` or `S` (no smooth curve base, smooth total space, projective `f` or normal-crossings
fibre), which widens the degeneration setting: for general `f` this is a module over the relative
`Λ(T(X/S))`, and when no `V` satisfies `IsRelativeTangent` there is no such module.
See more: Simpson, *Moduli of representations of the fundamental group of a smooth projective
variety I*, p. 88.
Catalogue: rt-def-lambda-d-sing-module. -/
structure DSingModule (_hV : V.IsRelativeTangent) (P : V.Envelope) where
  /-- The sheaf of `Λ^{D,sing}`-modules. -/
  module : SheafOfModules.{u} P.ring
  coherent : Coh ((underlyingModule P.unit).obj module)

variable {V} in
/-- The relative connection `∇_v : E → E` of a `Λ^{D,sing}`-module along `v ∈ T(X/S)`, given by
the action of the generator `P.gen U v` of the envelope on sections of `E`.
See more: Simpson, *Moduli of representations of the fundamental group of a smooth projective
variety I*, p. 88.
Catalogue: rt-def-lambda-d-sing-module. -/
noncomputable def DSingModule.connection {hV : V.IsRelativeTangent} {P : V.Envelope}
    (E : V.DSingModule hV P) (U : X.Opens)
    (v : Γ(V.sheaf, U)) (e : E.module.val.obj (.op U)) : E.module.val.obj (.op U) :=
  P.gen U v • e

end InvolutiveVerticalSubsheaf

end AlgebraicGeometry.Scheme
