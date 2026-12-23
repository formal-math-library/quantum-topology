/-
Functors on the components of log pairs.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Product
import Canon.Lemmas.DeligneWeight.Forms.Chart
import Canon.Lemmas.DeligneWeight.Total.PairFunctor
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.Components

/-!
# Functors on the components of log pairs

The components of a smooth projective variety are complex manifolds, of several dimensions.
Complexes with local conditions on the components of log pairs that are functorial in holomorphic
maps give, by products over the components, a functor on log pairs.

## Main definitions

* `FurtherNotions.DeligneWeight.IsPairMap P Q f`: the map `f` of components is holomorphic, and the
  preimage of the divisor is the divisor.
* `FurtherNotions.DeligneWeight.ComponentPairFunctor`: the functors on the components of log pairs, with
  their natural transformations `ComponentPairFunctor.Hom`.
* `FurtherNotions.DeligneWeight.ComponentPairFunctor.product`: the product over the components.

## Main results

* `FurtherNotions.DeligneWeight.ComponentPairFunctor.Hom.isLocalQuasiIso_product`
-/

open Module Module.Grassmannian FurtherNotions.WeightFiltration Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

attribute [local instance] Grassmannian.classicalTopology

/-- A **map of components of log pairs**: a holomorphic map for which the preimage of the divisor is
the divisor. -/
structure IsPairMap (P Q : LogPair) {c : ConnectedComponents P.variety.points}
    {c' : ConnectedComponents Q.variety.points}
    (f : Component P.variety c → Component Q.variety c') : Prop
    extends IsHolomorphicMap (componentDim P.variety c) (componentDim Q.variety c') f where
  mem_divisor_iff : ∀ x, (f x).toPoint ∈ Q.divisor ↔ x.toPoint ∈ P.divisor

section

variable {P Q R : LogPair} {c : ConnectedComponents P.variety.points}
  {c' : ConnectedComponents Q.variety.points} {c'' : ConnectedComponents R.variety.points}
  {f : Component P.variety c → Component Q.variety c'}
  {g : Component Q.variety c' → Component R.variety c''}

/-- The composite of two maps of components of log pairs. -/
theorem IsPairMap.comp (hg : IsPairMap Q R g) (hf : IsPairMap P Q f) :
    IsPairMap P R fun x => g (f x) where
  contMDiff := hg.contMDiff.comp hf.contMDiff
  mfderiv_complexStructure x v := by
    have h := mfderiv_comp x (hg.contMDiff.mdifferentiable (by simp) (f x))
      (hf.contMDiff.mdifferentiable (by simp) x)
    refine (congrArg (fun L => L (complexStructure _ v)) h).trans ((congrArg
      (mfderiv _ _ g (f x)) (hf.mfderiv_complexStructure x v)).trans
        ((hg.mfderiv_complexStructure (f x) _).trans ?_))
    exact congrArg (complexStructure _) (congrArg (fun L => L v) h).symm
  mem_divisor_iff x := (hg.mem_divisor_iff (f x)).trans (hf.mem_divisor_iff x)

/-- A map of log pairs is one on each component. -/
theorem LogPair.Hom.isPairMap (g : P.Hom Q) (c : ConnectedComponents P.variety.points) :
    IsPairMap P Q (componentMap g.isRegular c) where
  contMDiff := contMDiff_componentMap g.isRegular c
  mfderiv_complexStructure := WeightFiltration.mfderiv_complexStructure g.isRegular fun _ => rfl
  mem_divisor_iff x := Set.ext_iff.1 g.preimage_divisor x.toPoint

end

/-- A **functor from the components of log pairs** to complexes with local conditions, without the
law for identities, as in `PairFunctor`. -/
structure ComponentPairFunctor where
  /-- The complexes. -/
  obj : ∀ (P : LogPair) (c : ConnectedComponents P.variety.points),
    LocalComplex.{0, u} (Component P.variety c)
  /-- The pull-backs. -/
  map : ∀ {P Q : LogPair} {c : ConnectedComponents P.variety.points}
    {c' : ConnectedComponents Q.variety.points}
    {f : Component P.variety c → Component Q.variety c'}, IsPairMap P Q f →
      LocalComplex.PullBack f (obj Q c') (obj P c)
  map_comp : ∀ {P Q R : LogPair} {c : ConnectedComponents P.variety.points}
    {c' : ConnectedComponents Q.variety.points} {c'' : ConnectedComponents R.variety.points}
    {f : Component P.variety c → Component Q.variety c'}
    {g : Component Q.variety c' → Component R.variety c''} (hg : IsPairMap Q R g)
    (hf : IsPairMap P Q f) (a), (map (hg.comp hf)).f a = (map hf).f ((map hg).f a)

namespace ComponentPairFunctor

variable (F : ComponentPairFunctor.{u})

/-- The pull-back along a map of components depends only on its values. -/
theorem map_congr {P Q : LogPair} {c : ConnectedComponents P.variety.points}
    {c₁ c₂ : ConnectedComponents Q.variety.points} {f₁ : Component P.variety c → Component _ c₁}
    {f₂ : Component P.variety c → Component _ c₂} (h₁ : IsPairMap P Q f₁) (h₂ : IsPairMap P Q f₂)
    (h : ∀ x, (f₁ x).toPoint = (f₂ x).toPoint) (a : ∀ c, (F.obj Q c).A) :
    (F.map h₁).f (a c₁) = (F.map h₂).f (a c₂) := by
  obtain ⟨rfl, rfl⟩ := component_ext h
  rfl

/-- The **product over the components**. -/
def product : PairFunctor.{u} where
  obj P := .product (fun _ => Component.toPoint) (F.obj P)
  map g :=
    { f := AddMonoidHom.mk' (fun a c => (F.map (g.isPairMap c)).f (a _)) fun _ _ =>
        funext fun _ => map_add _ _ _
      f_d a := funext fun c => (F.map (g.isPairMap c)).f_d (a _)
      f_mem ha c := (F.map (g.isPairMap c)).f_mem (ha _) }
  map_comp h g a := funext fun c =>
    (F.map_congr ((h.comp g).isPairMap c) ((h.isPairMap _).comp (g.isPairMap c))
      (fun _ => rfl) a).trans (F.map_comp _ _ _)

variable {F} {G : ComponentPairFunctor.{v}}

variable (F G) in
/-- A **natural transformation** of functors from the components of log pairs. -/
structure Hom where
  /-- The maps of the complexes. -/
  app : ∀ P c, (F.obj P c).Hom (G.obj P c)
  app_map : ∀ {P Q : LogPair} {c : ConnectedComponents P.variety.points}
    {c' : ConnectedComponents Q.variety.points}
    {f : Component P.variety c → Component Q.variety c'} (hf : IsPairMap P Q f) (a),
      (app P c).f ((F.map hf).f a) = (G.map hf).f ((app Q c').f a)

/-- The product of a natural transformation over the components. -/
def Hom.product (φ : F.Hom G) : F.product.Hom G.product where
  app P := .product _ (φ.app P)
  app_map g _ := funext fun c => φ.app_map (g.isPairMap c) _

end ComponentPairFunctor

/-- A smooth projective variety is the disjoint union of its components. -/
theorem isOpenEmbedding_sigma_toPoint (S : SmoothProjectiveVariety) :
    IsOpenEmbedding fun y : Σ c : ConnectedComponents S.points, Component S c => y.2.toPoint := by
  refine .of_continuous_injective_isOpenMap
    (continuous_sigma fun c => Component.isOpenEmbedding_toPoint.continuous) ?_
    (isOpenMap_sigma.2 fun c => Component.isOpenEmbedding_toPoint.isOpenMap)
  rintro ⟨c, x⟩ ⟨c', x'⟩ (h : x.1 = x'.1)
  obtain ⟨x, rfl⟩ := x
  obtain ⟨x', rfl⟩ := x'
  obtain rfl : x = x' := h
  rfl

/-- A natural transformation that is a local quasi-isomorphism on the components is one on the log
pairs. -/
theorem ComponentPairFunctor.Hom.isLocalQuasiIso_product {F : ComponentPairFunctor.{u}}
    {G : ComponentPairFunctor.{v}} {φ : F.Hom G} {P : LogPair} {m : ℤ}
    (h : ∀ c, (φ.app P c).IsLocalQuasiIso m) : (φ.product.app P).IsLocalQuasiIso m :=
  LocalComplex.Hom.isLocalQuasiIso_product (isOpenEmbedding_sigma_toPoint P.variety)
    (fun x => ⟨_, ⟨x, rfl⟩, rfl⟩) h

end FurtherNotions.DeligneWeight

end
