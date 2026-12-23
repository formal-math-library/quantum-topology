import Canon.Geometry.Manifold.WithInclusions
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Flat bundles on manifolds

For a discrete group `G` the flat principal `G`-bundles on a manifold `M` are given by their
parallel transport, a functor from the fundamental groupoid of `M` to `G`. They are pulled back
along inclusions of manifolds. A map of two bundles is an element of `G` at every point of `M`
that is compatible with the transports.

* `AdditionalLemmas.FlatBundle.bundles`: flat `G`-bundles as a structure on `d`-manifolds.
* `AdditionalLemmas.FlatBundle.trivial`: the trivial bundle, and `AdditionalLemmas.FlatBundle.const`: its
  automorphism by an element of `G`.
* `AdditionalLemmas.FlatBundle.value`: the element of `G` by which a map of bundles acts at a point.
* `AdditionalLemmas.FlatBundle.void`: the empty manifold, on which there is one bundle, with one
  automorphism.
-/

open CategoryTheory Opposite

noncomputable section

namespace AdditionalLemmas.FlatBundle

/-- The groupoids of flat `G`-bundles on `d`-manifolds, with their pullbacks along inclusions. -/
def presheaf (G : Type) [Group G] (d : ℕ) : (ManifoldWithInclusions.{0} d)ᵒᵖ ⥤ Cat.{0, 0} where
  obj M := Cat.of (FundamentalGroupoid M.unop ⥤ SingleObj G)
  map f := ((Functor.whiskeringLeft _ _ (SingleObj G)).obj (FundamentalGroupoid.map
    ⟨ManifoldWithInclusions.Hom.toFun f.unop, f.unop.isOpenEmbedding.continuous⟩)).toCatHom
  map_id M := congrArg (fun T => ((Functor.whiskeringLeft _ _ (SingleObj G)).obj T).toCatHom)
    (FundamentalGroupoid.map_id (X := M.unop))
  map_comp f g := congrArg (fun T => ((Functor.whiskeringLeft _ _ (SingleObj G)).obj T).toCatHom)
    (FundamentalGroupoid.map_comp
      ⟨ManifoldWithInclusions.Hom.toFun f.unop, f.unop.isOpenEmbedding.continuous⟩
      ⟨ManifoldWithInclusions.Hom.toFun g.unop, g.unop.isOpenEmbedding.continuous⟩)

/-- Flat `G`-bundles as a structure on `d`-manifolds: the structures on `M` are the flat
`G`-bundles on `M`. -/
def bundles (G : Type) [Group G] (d : ℕ) :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  (presheaf G d).toPseudofunctor'

variable {G : Type} [Group G] {d : ℕ} {M N P : ManifoldWithInclusions.{0} d}

/-- The trivial flat `G`-bundle on `M`. -/
def trivial (G : Type) [Group G] (M : ManifoldWithInclusions.{0} d) :
    (bundles G d).obj ⟨op M⟩ :=
  ((Functor.const _).obj (SingleObj.star G) : FundamentalGroupoid M ⥤ SingleObj G)

/-- The automorphism of the trivial flat `G`-bundle on `M` by an element of `G`. -/
def const (M : ManifoldWithInclusions.{0} d) (g : G) : trivial G M ≅ trivial G M :=
  (Functor.const (FundamentalGroupoid M)).mapIso
    ⟨SingleObj.toEnd G g, SingleObj.toEnd G g⁻¹, inv_mul_cancel g, mul_inv_cancel g⟩

/-- The element of `G` by which a map of flat bundles acts at the point `x`. -/
def value {s t : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) (x : M) : G :=
  NatTrans.app (C := FundamentalGroupoid M) (D := SingleObj G) f ⟨x⟩

/-- The identity acts by `1`. -/
theorem value_id (s : (bundles G d).obj ⟨op M⟩) (x : M) : value (𝟙 s) x = 1 :=
  rfl

/-- A composite acts by the product. -/
theorem value_comp {s t u : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) (g : t ⟶ u) (x : M) :
    value (f ≫ g) x = value g x * value f x :=
  rfl

/-- An identification of equal bundles acts by `1`. -/
theorem value_eqToHom {s t : (bundles G d).obj ⟨op M⟩} (h : s = t) (x : M) :
    value (eqToHom h) x = 1 := by
  subst h
  rfl

/-- The pullback of a map of bundles acts at a point as the map does at its image. -/
theorem value_map (i : N ⟶ M) {s t : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) (x : N) :
    value (((bundles G d).map i.op.toLoc).toFunctor.map f) x =
      value f (ManifoldWithInclusions.Hom.toFun i x) :=
  rfl

/-- A coherence between equal ways of pulling back is trivial at every point. -/
theorem value_eqToHom_app {a : LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ}
    {S T : (bundles G d).obj a ⟶ (bundles G d).obj ⟨op M⟩} (h : S = T) (s : (bundles G d).obj a)
    (x : M) : value ((eqToHom h).toNatTrans.app s) x = 1 := by
  subst h
  rfl

/-- The comparison of a pullback along a composite with the iterated pullback is trivial. -/
theorem value_mapComp'_hom (i : N ⟶ M) (k : P ⟶ N) {f : (⟨op M⟩ : LocallyDiscrete _) ⟶ ⟨op P⟩}
    (h : i.op.toLoc ≫ k.op.toLoc = f) (s : (bundles G d).obj ⟨op M⟩) (x : P) :
    value (((bundles G d).mapComp' i.op.toLoc k.op.toLoc f h).hom.toNatTrans.app s) x = 1 := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact value_eqToHom_app ((presheaf G d).map_comp i.op k.op) s x

/-- The comparison of an iterated pullback with the pullback along the composite is trivial. -/
theorem value_mapComp'_inv (i : N ⟶ M) (k : P ⟶ N) {f : (⟨op M⟩ : LocallyDiscrete _) ⟶ ⟨op P⟩}
    (h : i.op.toLoc ≫ k.op.toLoc = f) (s : (bundles G d).obj ⟨op M⟩) (x : P) :
    value (((bundles G d).mapComp' i.op.toLoc k.op.toLoc f h).inv.toNatTrans.app s) x = 1 := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact value_eqToHom_app ((presheaf G d).map_comp i.op k.op).symm s x

/-- A map of bundles intertwines the parallel transports along a path. -/
theorem value_transport {s t : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) {x y : M} (p : Path x y) :
    value f y * CategoryTheory.Functor.map (C := FundamentalGroupoid M) (D := SingleObj G) s
        (FundamentalGroupoid.fromPath (.mk p)) =
      CategoryTheory.Functor.map (C := FundamentalGroupoid M) (D := SingleObj G) t
        (FundamentalGroupoid.fromPath (.mk p)) * value f x :=
  NatTrans.naturality (C := FundamentalGroupoid M) (D := SingleObj G) f
    (FundamentalGroupoid.fromPath (.mk p))

/-- Isomorphisms of flat bundles are equal when they act by the same elements of `G`. -/
theorem iso_ext {s t : (bundles G d).obj ⟨op M⟩} {f f' : s ≅ t}
    (h : ∀ x : M, value f.hom x = value f'.hom x) : f = f' :=
  Iso.ext (NatTrans.ext (funext fun x => h x.as))

/-- An identification of equal bundles, afterwards, changes no element. -/
theorem value_trans_eqToIso {s t u : (bundles G d).obj ⟨op M⟩} (f : s ≅ t) (h : t = u) (x : M) :
    value (f ≪≫ eqToIso h).hom x = value f.hom x := by
  subst h
  exact one_mul _

/-- An identification of equal bundles, before, changes no element. -/
theorem value_eqToIso_trans {s t u : (bundles G d).obj ⟨op M⟩} (h : s = t) (f : t ≅ u) (x : M) :
    value (eqToIso h ≪≫ f).hom x = value f.hom x := by
  subst h
  exact mul_one _

/-- The empty manifold. -/
def void (d : ℕ) : ManifoldWithInclusions.{0} d :=
  @ManifoldWithInclusions.mk d Empty _ (ChartedSpace.empty _ _) inferInstance _ _

/-- The empty manifold has no points. -/
instance (d : ℕ) : IsEmpty (void d) := inferInstanceAs (IsEmpty Empty)

/-- The inclusion of the empty manifold. -/
def fromVoid (M : ManifoldWithInclusions.{0} d) : void d ⟶ M where
  toFun := isEmptyElim
  isOpenEmbedding := .of_isEmpty _
  isLocalDiffeomorph x := isEmptyElim x

/-- There is only one map out of the empty manifold. -/
theorem hom_void_ext (f g : void d ⟶ M) : f = g :=
  ManifoldWithInclusions.Hom.ext (funext fun x => isEmptyElim x)

/-- Any two bundles on the empty manifold are isomorphic. -/
def voidIso (s t : (bundles G d).obj ⟨op (void d)⟩) : s ≅ t :=
  NatIso.ofComponents (C := FundamentalGroupoid (void d)) (D := SingleObj G)
    (fun x => isEmptyElim x.as) fun {x} => isEmptyElim x.as

end AdditionalLemmas.FlatBundle
