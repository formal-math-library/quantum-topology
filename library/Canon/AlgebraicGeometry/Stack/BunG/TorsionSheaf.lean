import Canon.AlgebraicGeometry.Stack.BunG.Coherent
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Modification

noncomputable section

universe u

open CategoryTheory Limits Pseudofunctor

attribute [-instance] CoGrothendieck.categoryStruct

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Y : Scheme.{u}} {K : CommRingCat.{u}}

/-- Multiplication by `c ∈ K` on `M`, `K` acting on `Y` through `π : Y → Spec K`.
See more: fgv-whittaker-patterns, §2.6, unnumbered.
Catalogue: rt-def-regular-torsion-sheaf. -/
def endSmul (π : Y ⟶ Spec K) (c : K) (M : Y.Modules) : M ⟶ M :=
  Laumon.smulTop (((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom c) M

/-- `dim_K End(M) = a`: `End(M)` has a `K`-basis `b_1, …, b_a` (`c • f = c ∘ f`); for `a = 0`,
every endomorphism of `M` vanishes.
See more: fgv-whittaker-patterns, §2.6, unnumbered.
Catalogue: rt-def-regular-torsion-sheaf. -/
def HasEndRank (π : Y ⟶ Spec K) (a : ℕ) (M : Y.Modules) : Prop :=
  ∃ b : Fin a → (M ⟶ M),
    (∀ c : Fin a → K, ∑ i, endSmul π (c i) M ≫ b i = 0 → c = 0) ∧
      ∀ f : M ⟶ M, ∃ c : Fin a → K, f = ∑ i, endSmul π (c i) M ≫ b i

/-- A (torsion) sheaf `M` is regular: `dim_K End(M) = length(M)`, the length being
`h⁰(M) = dim_K Γ(Y, M)`. Torsion is imposed by the ambient stack (`Coh^d_0`); on `Spec K` itself
`O` is regular and `O ⊕ O` is not (`dim End = 4`, `h⁰ = 2`). The zero sheaf is regular.
See more: fgv-whittaker-patterns, §2.6, unnumbered.
Catalogue: rt-def-regular-torsion-sheaf. -/
def IsRegular (π : Y ⟶ Spec K) (M : Y.Modules) : Prop :=
  ∃ a : ℕ, M.HasGlobalRank π a ∧ M.HasEndRank π a

/-- `M` is regular semisimple over the field `K`: `M ≅ i_* N` with `N` a line bundle on a closed
`i : D ↪ Y`, `D` finite étale over `K` (over `K̄`: `⊕ O/O(-x_i)`, distinct points `x_i`, one
per geometric point of `D`). The zero sheaf is regular semisimple (`D = ∅`).
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
def IsRegularSemisimple (π : Y ⟶ Spec K) (M : Y.Modules) : Prop :=
  ∃ D : Y.IdealSheafData, IsFinite (D.subschemeι ≫ π) ∧ Etale (D.subschemeι ≫ π) ∧
    ∃ N : D.subscheme.Modules, Laumon.IsLocallyFreeWithRank (fun _ ↦ 1) N ∧
      Nonempty ((pushforward D.subschemeι).obj N ≅ M)

end Scheme.Modules

/-- `O_Y / I^j`, `I = ker(σ^#)` the ideal of `σ : Z → Y`: the structure sheaf of the `j`-th
infinitesimal neighbourhood of `σ` pushed to `Y`. For a rational point `x` of a curve this is
`O/O(-jx)`; for `j = 0` it is `0` (`I^0 = O`).
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
def Scheme.Hom.thickeningSheaf {Y Z : Scheme.{u}} (σ : Z ⟶ Y) (j : ℕ) : Y.Modules :=
  (Scheme.Modules.pushforward (σ.ker ^ j).subschemeι).obj (SheafOfModules.unit _)

namespace Laumon

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- Every fibre `M_t` on `X_t` (`Spec κ(t)`-scheme) is regular.
See more: fgv-whittaker-patterns, §2.6, unnumbered.
Catalogue: rt-def-regular-torsion-sheaf. -/
def IsRegularFamily (M : (family p T).Modules) : Prop :=
  ∀ t : T.left, ((Scheme.Modules.pullback (family.fibreι p T t)).obj M).IsRegular
    (pullback.snd p (relativeModules.point t).hom : _ ⟶ Spec (T.left.residueField t))

/-- `Coh^{r,d}_0(T) ⊂ Coh^d_0(T)`: length-`d` torsion families with regular fibres.
See more: fgv-whittaker-patterns, §2.6, unnumbered.
Catalogue: rt-def-regular-torsion-sheaf. -/
abbrev TorsionSheaves.Regular (d : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun M : TorsionSheaves.OfLength p T d ↦
    IsRegularFamily p T M.obj.obj

end Laumon

namespace relativeModules

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- `M ∈ Coh^rss_{n,m}(T)`: `M ∈ Coh_{n,m}(T)` with every fibre `M_t` regular semisimple.
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
def IsRegularSemisimple {T : Over S} (n m : ℕ) (M : ((Over.pullback p).obj T).left.Modules) :
    Prop :=
  IsTorsionBounded p n (some m) M ∧ ∀ t, ((fibre p t).obj M).IsRegularSemisimple (fibreProj p t)

/-- The open substack `Coh^rss_{n,m} ⊂ Coh_{n,m}`.
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
abbrev RegularSemisimple (n m : ℕ) : Type (u + 1) :=
  Substack p fun _ M ↦ IsRegularSemisimple p n m M

variable (x : X)

/-- `X_x = X ×_S Spec k_x → Spec k_x`, the curve over the residue field `k_x` of `x`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
abbrev atPoint : pullback p (X.fromSpecResidueField x ≫ p) ⟶ Spec (X.residueField x) :=
  pullback.snd _ _

/-- `x̃ : Spec k_x → X_x`, the canonical `k_x`-point over `x`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
def pointSection : Spec (X.residueField x) ⟶ pullback p (X.fromSpecResidueField x ≫ p) :=
  pullback.lift (X.fromSpecResidueField x) (𝟙 _) (by simp only [Category.id_comp])

/-- `x̃_T : T → X_x ×_{k_x} T`, the section `(x̃ ∘ (T → Spec k_x), 𝟙)`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
def pointSectionAt (T : Over (Spec (X.residueField x))) :
    T.left ⟶ ((Over.pullback (atPoint p x)).obj T).left :=
  pullback.lift (𝟙 _) (T.hom ≫ pointSection p x) (by
    rw [Category.id_comp, Category.assoc,
      show pointSection p x ≫ atPoint p x = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id])

/-- `M ∈ Coh_{n,m}(x)(T)`: `M ∈ Coh_{n,m}(T)` (of `X_x/k_x`) and `M ≅ i_* N` for the `m`-th
infinitesimal neighbourhood `i` of `x̃_T` (`I^m M = 0`, `I` the ideal of `x̃_T`).
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
def IsLocal {T : Over (Spec (X.residueField x))} (n m : ℕ)
    (M : ((Over.pullback (atPoint p x)).obj T).left.Modules) : Prop :=
  IsTorsionBounded (atPoint p x) n (some m) M ∧
    ∃ N : ((pointSectionAt p x T).ker ^ m).subscheme.Modules,
      Nonempty ((Scheme.Modules.pushforward (_ : Scheme.IdealSheafData _).subschemeι).obj N ≅ M)

/-- `Coh_{n,m}(x)`, a category of families over `Sch/k_x`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
abbrev LocalStack (n m : ℕ) : Type (u + 1) :=
  Substack (atPoint p x) fun _ M ↦ IsLocal p x n m M

/-- `I_{m,x} : Coh_{n,m}(x) ↪ Coh_{n,m} ×_S Spec k_x`, a fully faithful inclusion.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
def LocalStack.embedding (n m : ℕ) :
    LocalStack p x n m ⥤ Substack (atPoint p x) fun _ M ↦ IsTorsionBounded _ n (some m) M :=
  ObjectProperty.ιOfLE fun _ h ↦ h.1

/-- `P^{++}_{n,m}`: `λ_1 ≥ ⋯ ≥ λ_n ≥ 0` with `∑ λ_i = m`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
def partitionTypes (n m : ℕ) : Set (Fin n → ℕ) :=
  {μ | Antitone μ ∧ ∑ i, μ i = m}

/-- `⊕_i O/O(-μ_i x̃_T)` on `X_x ×_{k_x} T`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
def partitionModel {n : ℕ} (T : Over (Spec (X.residueField x))) (μ : Fin n → ℕ) :
    ((Over.pullback (atPoint p x)).obj T).left.Modules :=
  ∐ fun i ↦ (pointSectionAt p x T).thickeningSheaf (μ i)

/-- The stratum `Coh^λ_{n,m}(x)`, `λ ∈ P^{++}_{n,m}`: `(T, M)` is locally isomorphic to the model,
i.e. every `t ∈ T` has an open `V ∋ t` with `M|_{X_x ×_{k_x} V} ≅ ⊕_i O/O(-λ_i x̃_V)`. Zariski-local
suffices: `Aut` of the model is the unit group of the finite-dimensional algebra `End`, a special
group. (Asking only `M_t ≅` model on fibres would admit thickenings transverse to the stratum.)
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
def LocalStack.stratum {n m : ℕ} (μ : partitionTypes n m) : ObjectProperty (LocalStack p x n m) :=
  fun a ↦ ∀ t, ∃ V : a.obj.obj.base.left.Opens, t ∈ V ∧
    Nonempty ((Scheme.Modules.pullback ((Over.pullback (atPoint p x)).map
      (Over.homMk (U := Over.mk (V.ι ≫ a.obj.obj.base.hom)) (V := a.obj.obj.base) V.ι
        rfl)).left).obj a.obj.obj.fiber ≅
      partitionModel p x (Over.mk (V.ι ≫ a.obj.obj.base.hom)) μ.1)

end relativeModules

end AlgebraicGeometry
