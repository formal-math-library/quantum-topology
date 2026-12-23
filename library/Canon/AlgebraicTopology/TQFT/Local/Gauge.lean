import Canon.AlgebraicTopology.TQFT.Local
import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure.Isotopy
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Homology.Single
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open CategoryTheory Limits Opposite StructuredManifoldSite
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace LieGroup

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- `U ↦ C^∞(U, G)`, the presheaf of monoids underlying the groups `C^∞(U, G)` of smooth
`G`-valued maps on `Cart` (pointwise product, restriction by precomposition): the group structure
is forgotten to a monoid. It is only the ingredient `U ↦ C^∞(U, G)` of the source; the
printed `BG` is `LieGroup.classifyingStack` (`smoothMaps I G ⋙ MonCat.toCat ⋙ nerveFunctor`).
`G` may be modelled on any `ModelWithCorners` (finite-dimensional Lie groups are a special
case): `E` need not be finite-dimensional, and `G` need not be
Hausdorff or boundaryless; `classifyingStack` and statements about `BG` inherit this wider regime.
Catalogue: qt-def-classifying-stack-of-a-lie-group. -/
def smoothMaps : CartesianSpaceᵒᵖ ⥤ MonCat.{0} where
  obj U := MonCat.of C^∞⟮𝓡 U.unop.dim, U.unop.carrier; I, G⟯
  map f := MonCat.ofHom
    { toFun := fun g => g.comp f.unop, map_one' := rfl, map_mul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `BG : U ↦ B C^∞(U, G)`, the delooping of the group of smooth maps `C^∞(U, G)`: the nerve of
the one-object category whose automorphisms are `C^∞(U, G)`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.1, p. 61.
Catalogue: qt-def-classifying-stack-of-a-lie-group. -/
def classifyingStack : SmoothSSet.{0} := smoothMaps I G ⋙ MonCat.toCat ⋙ nerveFunctor

variable {G}

/-- The left Maurer–Cartan form `θ_g = d(L_{g⁻¹})_g : T_g G → 𝔤` (`𝔤 = T_1 G = E`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def mcForm (g : G) : E →L[ℝ] E := mfderiv I I (fun k : G => g⁻¹ * k) g

/-- The adjoint action `Ad_g = d(k ↦ g k g⁻¹)_1 : 𝔤 → 𝔤`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def gaugeAdjoint (g : G) : E →L[ℝ] E := mfderiv I I (fun k : G => g * k * g⁻¹) 1

end LieGroup

namespace StructuredManifoldSite.FEmb

variable {S : StructuredManifoldSite} {d : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- A smooth `E`-valued 1-form on the total space `T` of `T → U` (smooth on `TT`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
structure SmoothForm (X : S.FEmb d) where
  toFun : ∀ x : S.reduction.obj X.obj.obj.left,
    TangentSpace (𝓡 (S.reduction.obj X.obj.obj.left).dim) x →L[ℝ] E
  contMDiff : ContMDiff (𝓡 (S.reduction.obj X.obj.obj.left).dim).tangent 𝓘(ℝ, E) ∞
    fun v : TangentBundle (𝓡 _) (S.reduction.obj X.obj.obj.left) => toFun v.proj v.2

variable (E) in
/-- `Ω¹_U(T, 𝔤)`: smooth forms modulo agreement on vertical vectors (fiberwise 1-forms).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def FiberwiseForm (X : S.FEmb d) : Type :=
  Quotient (⟨fun α β : SmoothForm E X => ∀ x v, X.IsVertical v → α.toFun x v = β.toFun x v,
    ⟨fun _ _ _ _ => rfl, fun h x v hv => (h x v hv).symm,
      fun h₁ h₂ x v hv => (h₁ x v hv).trans (h₂ x v hv)⟩⟩ : Setoid (SmoothForm E X))

/-- The fiberwise form `[α]` of a smooth form `α`: its class modulo vertical agreement.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def FiberwiseForm.mk {X : S.FEmb d} (α : SmoothForm E X) : FiberwiseForm E X := Quotient.mk _ α

/-- The map of total spaces `T → T'` of a morphism `(T → U) → (T' → U')` of `FEmb_d`: the
total-space functor `FEmb.total` followed by the reduction `ℜ`, applied to the morphism.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def totalMap {X Y : S.FEmb d} (φ : X ⟶ Y) :
    S.reduction.obj X.obj.obj.left ⟶ S.reduction.obj Y.obj.obj.left :=
  (FEmb.total S d ⋙ S.reduction).map φ

/-- The pullback `φ*α`, `(φ*α)_x(v) = α_{φ x}(dφ_x v)`, along the map of total spaces of `φ`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def SmoothForm.pullback {X Y : S.FEmb d} (φ : X ⟶ Y) (α : SmoothForm E Y) : SmoothForm E X where
  toFun x := (α.toFun (totalMap φ x)).comp (mfderiv (𝓡 _) (𝓡 _) (totalMap φ) x)
  contMDiff := α.contMDiff.comp
    (ContMDiff.contMDiff_tangentMap (ContMDiffMap.contMDiff (totalMap φ)) (m := ∞)
      (by simp only [ENat.coe_top_add_one, Std.le_refl]))

end StructuredManifoldSite.FEmb

namespace LieGroup

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : StructuredManifoldSite} {d : ℕ}

/-- `h : α → β`: the gauge map `(x, g) ↦ (x, h(x)g)` of `T × G` pulls `ω_α` back to `ω_β` on
vertical vectors, where `ω_α(x, g)(v, w) = Ad_{g⁻¹} α(v) + θ_g(w)`; equivalently
`β = h*θ + Ad_{h⁻¹} α`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def gaugeRel {X : S.FEmb d} (α β : FEmb.SmoothForm E X)
    (h : C^∞⟮𝓡 (S.reduction.obj X.obj.obj.left).dim, S.reduction.obj X.obj.obj.left; I, G⟯) :
    Prop :=
  ∀ (x : S.reduction.obj X.obj.obj.left) (g : G) (v : TangentSpace (𝓡 _) x) (w : E),
    X.IsVertical v →
      gaugeAdjoint I (h x * g)⁻¹ (α.toFun x v) + mcForm I (h x * g)
        (mfderiv ((𝓡 _).prod I) I (fun q : S.reduction.obj X.obj.obj.left × G => h q.1 * q.2)
          (x, g) ((v, w) : EuclideanSpace ℝ (Fin _) × E)) =
      gaugeAdjoint I g⁻¹ (β.toFun x v) + mcForm I g w

end LieGroup

namespace StructuredManifoldSite.FEmb

variable {S : StructuredManifoldSite} {d : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A morphism of `Man` is differentiable.
Obligation of `FEmb.FiberwiseForm.pullback` and `LieGroup.connectionGroupoidFunctor` (chain rule
for maps of total spaces).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem mdifferentiable_hom {M N : SmallSmoothManifoldCat} (f : M ⟶ N) :
    MDifferentiable (𝓡 M.dim) (𝓡 N.dim) f :=
  (ContMDiffMap.contMDiff f).mdifferentiable
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])

/-- A morphism of `FEmb_d` maps vertical vectors to vertical vectors (it covers a map of bases).
Obligation of `FEmb.FiberwiseForm.pullback` (well defined on classes) and
`LieGroup.connectionGroupoidPullback` (gauge transformations restrict).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem isVertical_totalMap {X Y : S.FEmb d} (φ : X ⟶ Y)
    {x : S.reduction.obj X.obj.obj.left}
    {v : TangentSpace (𝓡 (S.reduction.obj X.obj.obj.left).dim) x} (hv : X.IsVertical v) :
    Y.IsVertical (mfderiv (𝓡 _) (𝓡 _) (totalMap φ) x v) := by
  have w : (S.reduction.map Y.obj.obj.hom : _ → _) ∘ totalMap φ =
      S.reduction.map φ.hom.hom.right ∘ S.reduction.map X.obj.obj.hom := by
    have := congrArg S.reduction.map (Arrow.w φ.hom.hom)
    rw [Functor.map_comp, Functor.map_comp] at this
    funext y
    exact congrArg (fun k : S.reduction.obj X.obj.obj.left ⟶ S.reduction.obj Y.obj.obj.right => k y)
      this
  unfold IsVertical at hv ⊢
  rw [← mfderiv_comp_apply x (mdifferentiable_hom _ _) (mdifferentiable_hom _ _), w,
    mfderiv_comp_apply x (mdifferentiable_hom _ _) (mdifferentiable_hom _ _), hv, map_zero]
  rfl

/-- `(φ*α)_x(v) = α_{φ x}(dφ_x v)`.
Obligation of `FEmb.FiberwiseForm.pullback` and `LieGroup.connectionGroupoidFunctor`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem SmoothForm.pullback_toFun_apply {X Y : S.FEmb d} (φ : X ⟶ Y)
    (α : SmoothForm E Y) (x : S.reduction.obj X.obj.obj.left)
    (v : TangentSpace (𝓡 (S.reduction.obj X.obj.obj.left).dim) x) :
    (α.pullback φ).toFun x v = α.toFun (totalMap φ x)
      (mfderiv (𝓡 _) (𝓡 (S.reduction.obj Y.obj.obj.left).dim) (totalMap φ) x v) :=
  rfl

/-- Pullback along the identity is the identity (on representatives, so that pullback of
fiberwise forms along the identity is the identity).
Obligation of `LieGroup.connectionGroupoidFunctor` (its `map_id`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem SmoothForm.pullback_id_apply {X : S.FEmb d} (a : SmoothForm E X)
    (x : S.reduction.obj X.obj.obj.left)
    (v : TangentSpace (𝓡 (S.reduction.obj X.obj.obj.left).dim) x) :
    (a.pullback (𝟙 X)).toFun x v = a.toFun x v := by
  rw [SmoothForm.pullback_toFun_apply, totalMap, CategoryTheory.Functor.map_id]
  change a.toFun x (mfderiv (𝓡 _) (𝓡 _) id x v) = _
  rw [mfderiv_id]
  rfl

/-- Pullback along a composite is the composite of pullbacks (on representatives, so that the
same holds for fiberwise forms).
Obligation of `LieGroup.connectionGroupoidFunctor` (its `map_comp`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem SmoothForm.pullback_comp_apply {X Y Z : S.FEmb d} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (a : SmoothForm E Z) (x : S.reduction.obj X.obj.obj.left)
    (v : TangentSpace (𝓡 (S.reduction.obj X.obj.obj.left).dim) x) :
    (a.pullback (φ ≫ ψ)).toFun x v = ((a.pullback ψ).pullback φ).toFun x v := by
  rw [SmoothForm.pullback_toFun_apply, SmoothForm.pullback_toFun_apply,
    SmoothForm.pullback_toFun_apply]
  unfold totalMap
  rw [CategoryTheory.Functor.map_comp]
  change a.toFun _ (mfderiv (𝓡 _) (𝓡 _) (totalMap ψ ∘ totalMap φ) x v) = _
  rw [mfderiv_comp_apply x (mdifferentiable_hom _ _) (mdifferentiable_hom _ _)]
  rfl

end StructuredManifoldSite.FEmb

namespace LieGroup

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : StructuredManifoldSite} {d : ℕ}

section Obligations

variable {X : S.FEmb d}

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒯" => S.reduction.obj X.obj.obj.left
set_option quotPrecheck false in
set_option hygiene false in
local notation "𝓣" => 𝓡 (S.reduction.obj X.obj.obj.left).dim

omit [LieGroup I ∞ G] in
/-- The identity gauge transformation `h ≡ 1` is a morphism `α → α`.
Obligation of the `Groupoid` instance on `LieGroup.ConnectionGroupoid` (its identities).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem gaugeRel.one (α : FEmb.SmoothForm E X) :
    gaugeRel I α α (1 : C^∞⟮𝓣, 𝒯; I, G⟯) := by
  intro x g v w _
  have e : (fun q : 𝒯 × G => (1 : C^∞⟮𝓣, 𝒯; I, G⟯) q.1 * q.2) = Prod.snd :=
    funext fun q => one_mul q.2
  have h1 : (1 : C^∞⟮𝓣, 𝒯; I, G⟯) x * g = g := one_mul g
  rw [e, mfderiv_snd, h1]
  rfl

/-- The gauge map `Ψ_h(x, g) = h(x)g` is smooth.
Obligation of the `Groupoid` instance on `LieGroup.ConnectionGroupoid` (through
`mfderiv_gaugeMap_mul`) and of `LieGroup.connectionGroupoidPullback`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem contMDiff_gaugeMap (h : C^∞⟮𝓣, 𝒯; I, G⟯) :
    ContMDiff ((𝓣).prod I) I ∞ fun q : 𝒯 × G => h q.1 * q.2 :=
  (h.contMDiff.comp contMDiff_fst).mul contMDiff_snd

/-- Chain rule for gauge maps, `Ψ_{hk} = Ψ_h ∘ ((x, g) ↦ (x, k(x)g))`, `Ψ_h(x, g) = h(x)g`.
Obligation of the `Groupoid` instance on `LieGroup.ConnectionGroupoid` (composition, inverses).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem mfderiv_gaugeMap_mul (h k : C^∞⟮𝓣, 𝒯; I, G⟯) (x : 𝒯) (g : G)
    (v : TangentSpace 𝓣 x) (w : E) :
    mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => (h * k) q.1 * q.2) (x, g)
        ((v, w) : EuclideanSpace ℝ (Fin _) × E) =
      mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => h q.1 * q.2) (x, k x * g)
        ((v, mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => k q.1 * q.2) (x, g)
          ((v, w) : EuclideanSpace ℝ (Fin _) × E)) : EuclideanSpace ℝ (Fin _) × E) := by
  have hΦ : ContMDiff ((𝓣).prod I) ((𝓣).prod I) ∞ fun q : 𝒯 × G => (q.1, k q.1 * q.2) :=
    contMDiff_fst.prodMk (contMDiff_gaugeMap I k)
  have e : (fun q : 𝒯 × G => (h * k) q.1 * q.2) =
      (fun q : 𝒯 × G => h q.1 * q.2) ∘ fun q : 𝒯 × G => (q.1, k q.1 * q.2) :=
    funext fun q => mul_assoc (h q.1) (k q.1) q.2
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  rw [e]
  refine (mfderiv_comp_apply_of_eq
    (hg := (contMDiff_gaugeMap I h).mdifferentiableAt h0)
    (hf := hΦ.mdifferentiableAt h0) (hy := rfl)
    (v := ((v, w) : EuclideanSpace ℝ (Fin _) × E))).trans ?_
  erw [mfderiv_prodMk mdifferentiableAt_fst ((contMDiff_gaugeMap I k).mdifferentiableAt h0),
    mfderiv_fst]
  rfl

/-- Gauge transformations compose: `α → β` by `h` and `β → γ` by `k` give `α → γ` by `hk`.
Obligation of the `Groupoid` instance on `LieGroup.ConnectionGroupoid` (its composition).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem gaugeRel.mul {α β γ : FEmb.SmoothForm E X} {h k : C^∞⟮𝓣, 𝒯; I, G⟯}
    (hh : gaugeRel I α β h) (hk : gaugeRel I β γ k) : gaugeRel I α γ (h * k) := by
  intro x g v w hv
  have e1 := hh x (k x * g) v (mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => k q.1 * q.2) (x, g)
    ((v, w) : EuclideanSpace ℝ (Fin _) × E)) hv
  rw [hk x g v w hv] at e1
  have pt : (h * k) x * g = h x * (k x * g) := mul_assoc (h x) (k x) g
  refine Eq.trans ?_ e1
  exact congrArg₂ (fun (a : G) (u : E) => gaugeAdjoint I a⁻¹ (α.toFun x v) + mcForm I a u) pt
    (mfderiv_gaugeMap_mul I h k x g v w)

/-- Gauge transformations are invertible: `α → β` by `h` gives `β → α` by `h⁻¹`.
Obligation of the `Groupoid` instance on `LieGroup.ConnectionGroupoid` (its inverses).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem gaugeRel.inv {α β : FEmb.SmoothForm E X} {h : C^∞⟮𝓣, 𝒯; I, G⟯}
    (hh : gaugeRel I α β h) : gaugeRel I β α h⁻¹ := by
  intro x g v w hv
  have e1 := hh x (h⁻¹ x * g) v (mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => h⁻¹ q.1 * q.2) (x, g)
    ((v, w) : EuclideanSpace ℝ (Fin _) × E)) hv
  have e : (fun q : 𝒯 × G => (1 : C^∞⟮𝓣, 𝒯; I, G⟯) q.1 * q.2) = Prod.snd :=
    funext fun q => one_mul q.2
  have pt : h x * (h⁻¹ x * g) = g := mul_inv_cancel_left (h x) g
  have hw : mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => (h * h⁻¹) q.1 * q.2) (x, g)
      ((v, w) : EuclideanSpace ℝ (Fin _) × E) = w := by
    rw [mul_inv_cancel h, e, mfderiv_snd]
    rfl
  refine e1.symm.trans ?_
  exact congrArg₂ (fun (a : G) (u : E) => gaugeAdjoint I a⁻¹ (α.toFun x v) + mcForm I a u) pt
    ((mfderiv_gaugeMap_mul I h h⁻¹ x g v w).symm.trans hw)

/-- Gauge transformations restrict along morphisms of `FEmb_d`: pull back `α`, `β` and `h`.
Obligation of `LieGroup.connectionGroupoidPullback` (its action on morphisms).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem gaugeRel.pullback {Y : S.FEmb d} (φ : X ⟶ Y) {α β : FEmb.SmoothForm E Y}
    {h : C^∞⟮𝓡 (S.reduction.obj Y.obj.obj.left).dim, S.reduction.obj Y.obj.obj.left; I, G⟯}
    (hh : gaugeRel I α β h) :
    gaugeRel I (α.pullback φ) (β.pullback φ) (h.comp (FEmb.totalMap φ)) := by
  intro x g v w hv
  have e1 := hh (FEmb.totalMap φ x) g (mfderiv (𝓡 _) (𝓡 _) (FEmb.totalMap φ) x v) w
    (FEmb.isVertical_totalMap φ hv)
  have hf := FEmb.mdifferentiable_hom (FEmb.totalMap φ) x
  have e : (fun q : 𝒯 × G => h.comp (FEmb.totalMap φ) q.1 * q.2) =
      (fun q : S.reduction.obj Y.obj.obj.left × G => h q.1 * q.2) ∘
        Prod.map (FEmb.totalMap φ) id := rfl
  have hd : mfderiv ((𝓣).prod I) I (fun q : 𝒯 × G => h.comp (FEmb.totalMap φ) q.1 * q.2) (x, g)
        ((v, w) : EuclideanSpace ℝ (Fin _) × E) =
      mfderiv ((𝓡 (S.reduction.obj Y.obj.obj.left).dim).prod I) I
        (fun q : S.reduction.obj Y.obj.obj.left × G => h q.1 * q.2) (FEmb.totalMap φ x, g)
        ((mfderiv (𝓡 _) (𝓡 (S.reduction.obj Y.obj.obj.left).dim) (FEmb.totalMap φ) x v, w) :
          EuclideanSpace ℝ (Fin _) × E) := by
    rw [e]
    refine (mfderiv_comp_apply_of_eq
      (hg := (contMDiff_gaugeMap I h).mdifferentiableAt
        (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]))
      (hf := hf.prodMap mdifferentiableAt_id) (hy := rfl)
      (v := ((v, w) : EuclideanSpace ℝ (Fin _) × E))).trans ?_
    erw [mfderiv_prodMap hf mdifferentiableAt_id, mfderiv_id]
    rfl
  refine Eq.trans ?_ e1
  exact congrArg (fun u : E => gaugeAdjoint I (h (FEmb.totalMap φ x) * g)⁻¹
    (α.toFun (FEmb.totalMap φ x) (mfderiv (𝓡 _) (𝓡 _) (FEmb.totalMap φ) x v)) +
      mcForm I (h (FEmb.totalMap φ x) * g) u) hd

omit [LieGroup I ∞ G] in
/-- `gaugeRel` reads the forms only on vertical vectors.
Obligation of `LieGroup.fiberwiseGaugeRel` (well defined on fiberwise forms).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem gaugeRel_congr {α α' β β' : FEmb.SmoothForm E X} {h : C^∞⟮𝓣, 𝒯; I, G⟯}
    (hα : ∀ x v, X.IsVertical v → α.toFun x v = α'.toFun x v)
    (hβ : ∀ x v, X.IsVertical v → β.toFun x v = β'.toFun x v)
    (H : gaugeRel I α β h) : gaugeRel I α' β' h := by
  intro x g v w hv
  rw [← hα x v hv, ← hβ x v hv]
  exact H x g v w hv

end Obligations

/-- Transport along equalities of objects does not change a morphism: for any function `v` of
morphisms, `v (eqToHom p ≫ g ≫ eqToHom q) = v g` (used with `v f = f.1`, the gauge
transformation underlying a morphism of the gauge groupoid).
Obligation of `LieGroup.connectionGroupoidFunctor` (its functor laws, through `Functor.ext`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
private theorem ConnectionGroupoid.eqToHom_comp_comp_eqToHom_val {C : Type*} [Category C]
    {T : Type*} (v : ∀ a b : C, (a ⟶ b) → T) {a a' b b' : C} (p : a = a') (g : a' ⟶ b')
    (q : b' = b) : v a b (eqToHom p ≫ g ≫ eqToHom q) = v a' b' g := by
  subst p q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end LieGroup

namespace StructuredManifoldSite.FEmb

variable {S : StructuredManifoldSite} {d : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pullback of fiberwise forms (well defined: `φ` preserves vertical vectors).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def FiberwiseForm.pullback {X Y : S.FEmb d} (φ : X ⟶ Y) : FiberwiseForm E Y → FiberwiseForm E X :=
  Quotient.map (SmoothForm.pullback φ) fun a b hab x v hv => by
    rw [SmoothForm.pullback_toFun_apply, SmoothForm.pullback_toFun_apply]
    exact hab _ _ (isVertical_totalMap φ hv)

end StructuredManifoldSite.FEmb

namespace LieGroup

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : StructuredManifoldSite} {d : ℕ}

omit [LieGroup I ∞ G] in
/-- `gaugeRel` on fiberwise forms: it reads the forms only on vertical vectors.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def fiberwiseGaugeRel {X : S.FEmb d} (α β : FEmb.FiberwiseForm E X)
    (h : C^∞⟮𝓡 (S.reduction.obj X.obj.obj.left).dim, S.reduction.obj X.obj.obj.left; I, G⟯) :
    Prop :=
  Quotient.liftOn₂ α β (fun a b => gaugeRel I a b h) fun _ _ _ _ h₁ h₂ =>
    propext ⟨gaugeRel_congr I h₁ h₂, gaugeRel_congr I (fun x v hv => (h₁ x v hv).symm)
      (fun x v hv => (h₂ x v hv).symm)⟩

/-- The gauge groupoid of `X = (T → U)` (its objects; see the `Groupoid` instance): the
fiberwise forms `Ω¹_U(T, 𝔤)`, with gauge transformations `h ∈ C^∞(T, G)` as morphisms.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def ConnectionGroupoid (_I : ModelWithCorners ℝ E H) (_G : Type) (X : S.FEmb d) : Type :=
  FEmb.FiberwiseForm E X

/-- A fiberwise form `α` on `X = (T → U)` as an object of the gauge groupoid of `X` (the
identity map), so that morphisms `of I G α ⟶ of I G β` between given forms can be stated.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def ConnectionGroupoid.of (I : ModelWithCorners ℝ E H) (G : Type) {X : S.FEmb d}
    (α : FEmb.FiberwiseForm E X) : ConnectionGroupoid I G X :=
  α

/-- The gauge groupoid: `Hom(α, β) = {h ∈ C^∞(T, G) | β = α·h}`, identity `1`, the composite of
`α → α·h → α·hk` is `hk`, inverse `h⁻¹`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
instance (X : S.FEmb d) : Groupoid (ConnectionGroupoid I G X) where
  Hom α β :=
    {h : C^∞⟮𝓡 (S.reduction.obj X.obj.obj.left).dim, S.reduction.obj X.obj.obj.left; I, G⟯ //
      fiberwiseGaugeRel I α β h}
  id α := ⟨1, by induction α using Quotient.inductionOn with | h a => exact gaugeRel.one I a⟩
  comp {α β γ} f g := ⟨f.1 * g.1, by
    obtain ⟨h, hh⟩ := f
    obtain ⟨k, hk⟩ := g
    induction α using Quotient.inductionOn
    induction β using Quotient.inductionOn
    induction γ using Quotient.inductionOn
    exact gaugeRel.mul I hh hk⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g k := Subtype.ext (mul_assoc f.1 g.1 k.1)
  inv {α β} f := ⟨f.1⁻¹, by
    obtain ⟨h, hh⟩ := f
    induction α using Quotient.inductionOn
    induction β using Quotient.inductionOn
    exact gaugeRel.inv I hh⟩
  inv_comp f := Subtype.ext (inv_mul_cancel f.1)
  comp_inv f := Subtype.ext (mul_inv_cancel f.1)

/-- Restriction of gauge groupoids along `φ : X → Y` in `FEmb_d`, by pullback of forms and of
gauge transformations along the map of total spaces.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def connectionGroupoidPullback {X Y : S.FEmb d} (φ : X ⟶ Y) :
    ConnectionGroupoid I G Y ⥤ ConnectionGroupoid I G X where
  obj α := FEmb.FiberwiseForm.pullback φ α
  map {α β} f := ⟨f.1.comp (FEmb.totalMap φ), by
    obtain ⟨h, hh⟩ := f
    induction α using Quotient.inductionOn
    induction β using Quotient.inductionOn
    exact gaugeRel.pullback I φ hh⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (G S d) in
/-- `(T → U) ↦` the gauge groupoid of `T → U`, a presheaf of groupoids on `FEmb_d`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def connectionGroupoidFunctor : (S.FEmb d)ᵒᵖ ⥤ Cat.{0, 0} where
  obj X := Cat.of (ConnectionGroupoid I G X.unop)
  map φ := (connectionGroupoidPullback I φ.unop).toCatHom
  map_id X := Cat.Hom.ext (CategoryTheory.Functor.ext
    (fun α => by
      induction α using Quotient.inductionOn with
      | h a => exact Quotient.sound fun x v _ => FEmb.SmoothForm.pullback_id_apply a x v)
    fun α β f => Subtype.ext (by
      refine Eq.trans ?_ (ConnectionGroupoid.eqToHom_comp_comp_eqToHom_val
        (C := ConnectionGroupoid I G X.unop) (fun _ _ f => Subtype.val f) _ _ _).symm
      change f.1.comp (FEmb.totalMap (𝟙 X.unop)) = f.1
      rw [FEmb.totalMap, CategoryTheory.Functor.map_id]
      rfl))
  map_comp {X Y Z} φ ψ := Cat.Hom.ext (CategoryTheory.Functor.ext
    (fun α => by
      induction α using Quotient.inductionOn with
      | h a => exact Quotient.sound fun x v _ =>
          FEmb.SmoothForm.pullback_comp_apply ψ.unop φ.unop a x v)
    fun α β f => Subtype.ext (by
      refine Eq.trans ?_ (ConnectionGroupoid.eqToHom_comp_comp_eqToHom_val
        (C := ConnectionGroupoid I G Z.unop) (fun _ _ f => Subtype.val f) _ _ _).symm
      change f.1.comp (FEmb.totalMap (ψ.unop ≫ φ.unop)) =
        (f.1.comp (FEmb.totalMap φ.unop)).comp (FEmb.totalMap ψ.unop)
      unfold FEmb.totalMap
      rw [CategoryTheory.Functor.map_comp]
      rfl))

variable (G S d) in
/-- `B∇G : (T → U) ↦ N(gauge groupoid of T → U)`, the simplicial presheaf on `FEmb_d` of
principal `G`-bundles with connection (restriction by pullback).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Definition 6.2.2, p. 61.
Catalogue: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug. -/
def connectionStack : (S.FEmb d)ᵒᵖ ⥤ SSet.{0} := connectionGroupoidFunctor I G S d ⋙ nerveFunctor

end LieGroup

namespace AddCommGrpCat

/-- The Γ-object `⟨ℓ⟩ ↦ X^ℓ` of an abelian group, `f_*` summing over fibres; `X^ℓ` is realised as
the functions `⟨ℓ⟩ → X` of total sum zero (the basepoint coordinate is minus the others' sum).
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 4.1.7, prose, p. 24.
Catalogue: qt-def-the-infinity-d-category-b-d-a-associated-to-an-abelian-lie-g. -/
def gammaPower : AddCommGrpCat.{0} ⥤ FinPointed ⥤ AddCommGrpCat.{0} where
  obj X :=
    { obj n := AddCommGrpCat.of (Finsupp.liftAddHom fun _ : Option (Fin n) => AddMonoidHom.id X).ker
      map f := AddCommGrpCat.ofHom (((Finsupp.mapDomain.addMonoidHom f.hom.toFun).comp
        (AddSubgroup.subtype _)).codRestrict _ fun x => by
          have e : (Finsupp.liftAddHom fun _ : Option (Fin _) => AddMonoidHom.id X).comp
              (Finsupp.mapDomain.addMonoidHom f.hom.toFun) =
                Finsupp.liftAddHom fun _ => AddMonoidHom.id X :=
            Finsupp.addHom_ext fun _ _ => by
              simp only [AddMonoidHom.coe_comp, Function.comp_apply,
                Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
                Finsupp.liftAddHom_apply, AddMonoidHom.coe_id, id_eq, Finsupp.sum_single_index]
          rw [AddMonoidHom.mem_ker]
          exact (DFunLike.congr_fun e x.1).trans (AddMonoidHom.mem_ker.1 x.2))
      map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext (by
        change Finsupp.mapDomain _ x.1 = x.1; exact Finsupp.mapDomain_id))
      map_comp _ _ := AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun x => Subtype.ext (by
          change Finsupp.mapDomain _ x.1 = Finsupp.mapDomain _ (Finsupp.mapDomain _ x.1)
          rw [← Finsupp.mapDomain_comp]; rfl)) }
  map {X Y} φ :=
    { app n := AddCommGrpCat.ofHom (((Finsupp.mapRange.addMonoidHom φ.hom).comp
        (AddSubgroup.subtype _)).codRestrict _ fun x => by
          have e : (Finsupp.liftAddHom fun _ : Option (Fin n) => AddMonoidHom.id Y).comp
              (Finsupp.mapRange.addMonoidHom φ.hom) =
                φ.hom.comp (Finsupp.liftAddHom fun _ => AddMonoidHom.id X) :=
            Finsupp.addHom_ext fun _ _ => by
              simp only [AddMonoidHom.coe_comp, Function.comp_apply,
                Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
                Finsupp.liftAddHom_apply, AddMonoidHom.coe_id, id_eq, Finsupp.sum_single_index]
          rw [AddMonoidHom.mem_ker]
          exact (DFunLike.congr_fun e x.1).trans
            ((congrArg φ.hom (AddMonoidHom.mem_ker.1 x.2)).trans (map_zero _)))
      naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext
        (Finsupp.mapDomain_mapRange _ _ _ (map_zero _) fun _ _ => map_add _ _ _).symm) }
  map_id _ := NatTrans.ext (funext fun _ => AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun x => Subtype.ext (Finsupp.mapRange_id _)))
  map_comp _ _ := NatTrans.ext (funext fun _ => AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun x => Subtype.ext (by
      change Finsupp.mapRange _ (map_zero _) x.1 =
        Finsupp.mapRange _ (map_zero _) (Finsupp.mapRange _ (map_zero _) x.1)
      ext; rfl)))

/-- `B^d : Ab → Ab^{(Δ^{×d})ᵒᵖ}`, the `d`-fold delooping, `Γ₀(−[1])` in each simplicial direction.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 4.1.7, prose, p. 24.
Catalogue: qt-def-the-infinity-d-category-b-d-a-associated-to-an-abelian-lie-g. -/
def deloopingPow : (d : ℕ) → AddCommGrpCat.{0} ⥤ (Multisimplex d)ᵒᵖ ⥤ AddCommGrpCat.{0}
  | 0 => Functor.const _
  | d + 1 => deloopingPow d ⋙ (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex.single _ (ComplexShape.down ℕ) 1 ⋙ AlgebraicTopology.DoldKan.Γ₀) ⋙
      Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
        ((Pi.comap (fun _ => SimplexCategory) Fin.succ).op.prod'
          (Pi.eval (fun _ => SimplexCategory) 0).op)

end AddCommGrpCat

namespace LieGroup

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (A : Type) [TopologicalSpace A] [ChartedSpace H A] [CommGroup A]
  [LieGroup I ∞ A]

/-- `V ↦ C^∞(V, A)` as a presheaf of abelian groups on `Cart`, for an abelian Lie group `A`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 4.1.7, prose, p. 24.
Catalogue: qt-def-the-infinity-d-category-b-d-a-associated-to-an-abelian-lie-g. -/
def smoothMapsAdd : CartesianSpaceᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (Additive C^∞⟮𝓡 U.unop.dim, U.unop.carrier; I, A⟯)
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun := fun g => g.comp f.unop, map_one' := rfl, map_mul' := fun _ _ => rfl })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `B^d A : (V, ⟨ℓ⟩, m) ↦ (B^d C^∞(V, A))^ℓ_m`, levelwise discrete, for `d ≥ 0`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Remark 4.1.7, prose, p. 24.
Catalogue: qt-def-the-infinity-d-category-b-d-a-associated-to-an-abelian-lie-g. -/
def higherDelooping (d : ℕ) : SmoothMultisimplicialPresheaf (Fin d) :=
  Functor.uncurry.obj (Functor.uncurry.obj (smoothMapsAdd I A ⋙ AddCommGrpCat.gammaPower) ⋙
    AddCommGrpCat.deloopingPow d) ⋙ forget AddCommGrpCat ⋙ Functor.const SimplexCategoryᵒᵖ

end LieGroup
