import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.MarkedFinSet

/-!
# Modules over a symmetric monoidal infinity-category

A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` is a commutative algebra in
infinity-categories, and a module over it is an infinity-category tensored over it, with the
coherence of an action of a commutative algebra.  It is given by a coCartesian fibration
`s : M ⟶ N(finite sets with a base and a marked point)` together with a map `r : M ⟶ V`: an
object over `{1, …, n}` is a family of `n` objects of `V`, its image under `r`, and an object of
the underlying infinity-category, the fibre over the empty set.  A point sent to the marked one
acts on that object.

Restricted along the cut functor this is an infinity-category left tensored over the monoidal
infinity-category underlying `q`.

## Main definitions

* `InfinityCat.IsCommutativeModule q s r`.
* `InfinityCat.commutativeModuleRestriction s`: the restriction along the cut functor, with
  `commutativeModuleRestrictionToMonoidal` to the monoidal infinity-category underlying `q`.
* `InfinityCat.IsPresentableCommutativeModule q s r`: a module in presentable
  infinity-categories.
* `InfinityCat.selfModule q`: `q` as a module over itself.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}}

/-- A map `F` over a map `g` of bases sends the fibre over `x` into the fibre over `g x`. -/
theorem range_fibreOver_le {X Y S T : SSet.{u}} {π : X ⟶ S} {π' : Y ⟶ T} (g : S ⟶ T)
    (F : X ⟶ Y)
    (h : F ≫ π' = π ≫ g) (x : S _⦋0⦌) :
    Subcomplex.range ((fibre π x).ι ≫ F) ≤ fibre π' (g.app _ x) := by
  rintro Δ _ ⟨z, rfl⟩
  obtain ⟨f, hf⟩ := z.2
  refine ⟨f, ?_⟩
  refine Eq.trans ?_ (congrArg (fun φ : X ⟶ T => φ.app Δ z.1) h).symm
  exact (NatTrans.naturality_apply g f x).symm.trans (congrArg (g.app Δ) hf)

/-- The map of fibres given by a map `F` over a map `g` of bases. -/
noncomputable def fibreMapOver {X Y S T : SSet.{u}} {π : X ⟶ S} {π' : Y ⟶ T} (g : S ⟶ T)
    (F : X ⟶ Y) (h : F ≫ π' = π ≫ g) (x : S _⦋0⦌) :
    (fibre π x : SSet.{u}) ⟶ fibre π' (g.app _ x) :=
  Subcomplex.lift ((fibre π x).ι ≫ F) (range_fibreOver_le g F h x)

/-- The edge from `{1, …, n}` to the empty set, with a base and a marked point, that sends
every point to the base point. -/
def NMarked.forgetEdge (ι : Type) (n : ℕ) : Edge (NMarked.pt.{u} (ι := ι) n) (NMarked.pt 0) :=
  nerve.edgeMk (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := ι) n ⟶ MarkedFin.of 0)

/-- Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal infinity-category.  A pair of maps
`s : M ⟶ N(finite sets with a base and a marked point)` and `r : M ⟶ V`, compatible over pointed
finite sets, is a *module over the commutative algebra `V`*, that is an infinity-category
tensored over it, if the map to the fibre product of the bases is an isofibration, `s` is a
coCartesian fibration whose coCartesian edges `r` carries to coCartesian edges, and for every
`n` the pair of `r` and of a functor associated to the map that forgets all points is an
equivalence from the fibre over `{1, …, n}` to the product of the fibre of `q` over
`{*, 1, …, n}` and the underlying infinity-category, the fibre over the empty set.  Modules are the
same as infinity-categories left tensored over the monoidal infinity-category underlying `q`: by
`InfinityCat.existsUnique_isCommutativeModule` every one of these is, along the cut functor, the
restriction of a module, which is unique up to equivalence, and the functors of modules that
preserve colimits are the linear functors of the restrictions
(`FurtherNotions.exists_isEquivalence_moduleFunctorsToLinear`).

See more: lurie-ha p.594 ; lurie-ha p.593
Convention: a module over a commutative algebra is taken with its commutative coherence, indexed by the semi-inert maps out of `{*, 1}` that do not hit the base point, those that hit it being recorded by `r`; by the source's Proposition 4.5.1.4 this is the same as a left module. -/
structure IsCommutativeModule (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V) :
    Prop where
  /-- The base is a symmetric monoidal infinity-category. -/
  isSymmetricMonoidal : IsSymmetricMonoidal q
  /-- The two maps lie over the same pointed sets. -/
  comp_eq : r ≫ q = s ≫ NMarked.collapse
  /-- The map to the fibre product of the bases is an isofibration. -/
  isIsofibration : IsIsofibration (pullback.lift r s comp_eq :
    M ⟶ pullback q NMarked.collapse)
  /-- The map to the marked sets is a coCartesian fibration. -/
  isCoCartesianFibration : IsCoCartesianFibration s
  /-- The map to the algebra preserves coCartesian edges. -/
  isCoCartesianEdge_map :
    ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (r.app _ e)
  /-- The Segal condition: over `{1, …, n}`, a family and an object of the module. -/
  segal : ∀ n : ℕ, ∃ F : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
    IsAssociatedFunctor s (NMarked.forgetEdge Unit n) F ∧
      IsEquivalence (lift (fibreMapOver NMarked.collapse r comp_eq (NMarked.pt n)) F)

/-- The restriction of `s : M ⟶ N(finite sets with a base and a marked point)` along the cut
functor from `N(Δᵒᵖ)`. -/
noncomputable abbrev commutativeModuleRestriction (s : M ⟶ NMarked.{u} Unit) : SSet.{u} :=
  pullback s NMarked.cut.{u}

/-- The map from the restriction along the cut functor to the monoidal infinity-category
underlying `q`. -/
noncomputable def commutativeModuleRestrictionToMonoidal (q : V ⟶ NFin.{u})
    (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V) (h : r ≫ q = s ≫ NMarked.collapse) :
    commutativeModuleRestriction s ⟶ pullback q (NDelta.cut.{u} 1) :=
  pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by
    rw [Category.assoc, h, pullback.condition_assoc, NMarked.cut_collapse])

/-- A module `(s, r)` over a symmetric monoidal infinity-category `q` is a *module in presentable
infinity-categories* if, restricted along the cut functor to a left action of the monoidal
infinity-category underlying `q`, its underlying infinity-category is presentable and the
action preserves small colimits separately in each variable.

See more: lurie-ha p.707 ; lurie-ha p.594
Convention: small means `w`-small; a module in presentable infinity-categories over a commutative algebra of them is read through the multimorphisms of their tensor product, the functors that preserve small colimits in each variable; `q` being presentable is assumed where used; without it this generalises. -/
def IsPresentableCommutativeModule (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V) :
    Prop :=
  ∃ h : IsCommutativeModule q s r,
    IsPresentablyLeftTensored.{w} (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)

/-- A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` as a module over itself: an
object over `{1, …, n}` is a coCartesian edge from a family of `n + 1` objects, the last one
being the marked entry, to the family of the first `n`. For a coCartesian fibration `q` it is, up to
a trivial fibration, the fibre product of `q` with the sets with a marked point
(`InfinityCat.CommutativeModuleSanity.rlp_selfModule_toFibreProduct`).

See more: lurie-ha p.538 ; lurie-ha p.507
Convention: defined for every map `q`; the action is that of the multiplication, and no transport functors are chosen; sets with a marked point replace `LM`, the base being commutative, and an object is the coCartesian edge forgetting that point. -/
noncomputable abbrev selfModule (q : V ⟶ NFin.{u}) : SSet.{u} :=
  pullback ((coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q) NMarked.forgetMarkedArrow

namespace selfModule

variable (q : V ⟶ NFin.{u})

/-- The map of `q`, as a module over itself, to the marked sets.

See more: lurie-ha p.538 ; lurie-ha p.507 -/
noncomputable def toBase : selfModule q ⟶ NMarked.{u} Unit :=
  pullback.snd _ _

/-- The coCartesian edge that an object of `q`, as a module over itself, is given by: it goes
from the family with the marked entry last to the family without it.

See more: lurie-ha p.538 ; lurie-ha p.507
Convention: as for the module, the pair of a family and an object is recorded by this edge. -/
noncomputable def arrow : selfModule q ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  pullback.fst _ _ ≫ (coCartesianArrows q).ι

/-- The map of `q`, as a module over itself, to the algebra `q` that takes the end `i` of the edge.
For `i = 0` it is the projection of the source's fibre product: an object goes to its family with
the marked entry.  For `i = 1`, the default, it goes to the family of its acting objects, and the
marked entry is forgotten: this is the structure map that every module has.  The projection of the
fibre product is this map at `i = 0`, up to a trivial fibration
(`InfinityCat.CommutativeModuleSanity.rlp_selfModule_toAlgebra_zero`).

See more: lurie-ha p.538 ; lurie-ha p.507
Convention: the target of the edge, the acting objects without the marked one, as the structure map of a module to its algebra is here; the projection of the source's fibre product, which keeps the marked one, is the edge's source. The target is the default (`M^⊛ → C^⊛` in 4.2.2.19), the projection the value at `i = 0`. -/
noncomputable def toAlgebra (i : Fin 2 := 1) : selfModule q ⟶ V :=
  arrow q ≫ arrowEnd V i

end selfModule

end InfinityCat
