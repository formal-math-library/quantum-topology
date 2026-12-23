import Canon.InfinityCat.RelativeTensor
import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.InfinityCat.TypeFamiliesAlgebra
import Canon.Lemmas.InfinityCat.TypeFamiliesRelativeTensor
import Canon.Lemmas.InfinityCat.ActiveArrows
import Canon.Lemmas.InfinityCat.BarPushforward
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.FlagFamiliesRelativeTensor
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.PluralFamilies
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.TrivialTensor
import Canon.Lemmas.InfinityCat.TruthValuesBar
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape

/-!
# Tests for underlying monoidal infinity-categories and good relative tensor products

A map `r : D ⟶ N(Δᵒᵖ)` is the `k`-th underlying monoidal infinity-category of an
infinity-category with `n` compatible tensor products `p : C ⟶ N((Δⁿ)ᵒᵖ)` if it is a pullback
of `p` along the inclusion of the `k`-th axis.  We check that such a map exists, is unique up
to isomorphism over the base and is stable under isomorphism, that it is a monoidal
infinity-category, that its fibres are the fibres of `p` over the objects with `[1]` outside
the place `k`, that its tensor product is the `k`-th tensor product of `p`, and that for
`n = 1` it is `p` itself; a map `p` without the `n` compatible tensor products has no
underlying monoidal infinity-category, even if its pullback along an axis is monoidal.  The edge
whose functor is the tensor product lies over an active morphism that is not inert.

For the truth values with `n` compatible tensor products, all equal to disjunction, each
underlying monoidal infinity-category is a monoidal infinity-category whose underlying
infinity-category is the poset of truth values and whose tensor product is disjunction, and it
has good relative tensor products: every pair of maps has a tensor product, every truth value
is a pair of bimodules over itself, and the colimit of its bar construction is the truth value
itself.  Two truth values `P` and `Q` are a pair of bimodules over the unit algebra, and every
colimit of the bar construction of this pair has the truth value `P ∨ Q`: both bimodules
enter the bar construction.  The active morphisms into the cellular objects over `[2]`, with
the functor keeping the source, do not have good relative tensor products: there the bar
construction of the universal pair of bimodules has no colimit.  Nor does the inclusion of the
empty simplicial set, which is not a monoidal infinity-category.

The types with `n` compatible tensor products, all equal to the disjoint union, are a model
that is not thin: the underlying infinity-category of each of their underlying monoidal
infinity-categories is the nerve of the category of types, and each of them has good relative
tensor products, because the category of types has the colimits of all simplicial objects and
the disjoint union with a type preserves the colimits of connected shapes.  There a type `W` is
a pair of bimodules over itself, and the colimit of its bar construction, the tensor product of
`W` with itself over `W`, is `W`, while the plain tensor product is the disjoint union of two
copies of `W`.  The functors of tensoring with an object, which exist in every map with good
relative tensor products and carry the colimit of a bar construction to a colimit, are there
the disjoint unions with a type.

The existence of the colimits is needed: in the plural types, the types with no element or at
least two, with the disjoint union as tensor product, tensoring preserves the colimits of
simplicial objects that exist, but a bar construction can lack a colimit. And it is not enough.
The flagged sets, types with reversed maps and with a flag that squashes them, have the
colimits of all simplicial objects, and do not have good relative tensor products: tensoring
with the flagged point does not preserve the colimit of the bar construction of the two points
of `Bool`.

An isomorphism onto the base, the trivial monoidal infinity-category, has good relative tensor
products, and so has each underlying monoidal infinity-category of an isomorphism onto the
base with `n` axes.

The modules over a commutative differential graded algebra with the derived tensor product are
a symmetric monoidal infinity-category.  The monoidal infinity-category that comes from it has
good relative tensor products, and it is the underlying one, for every axis, of the `n`
compatible tensor products that come from it.
-/

namespace InfinityCat

namespace RelativeTensorSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open PropFam

/-! ### The inclusion of an axis -/

section Incl

variable {n : ℕ}

/-- The inclusion of the `k`-th axis sends `[m]` to the object with `[m]` in the place `k` and
`[1]` in the other places. -/
theorem incl_obj_of (k : Fin n) (m : SimplexCategory) :
    (DeltaN.incl.{u} k).obj (DeltaN.of fun _ => m) =
      DeltaN.of (Function.update (fun _ => ⦋1⦌) k m) := by
  change DeltaN.of (fun j => (DeltaN.inclFactor k j).obj m) = _
  congr 1
  funext j
  by_cases h : j = k
  · subst h
    rw [DeltaN.inclFactor_self, Function.update_self]
    rfl
  · rw [DeltaN.inclFactor_of_ne k h, Function.update_of_ne h]
    rfl

/-- The inclusion of the `k`-th axis sends `[1]` to the corolla. -/
theorem incl_obj_corolla (k : Fin n) :
    (DeltaN.incl.{u} k).obj (DeltaN.corolla 1) = DeltaN.corolla n := by
  refine (incl_obj_of k ⦋1⦌).trans (congrArg DeltaN.of ?_)
  funext j
  by_cases h : j = k
  · subst h
    rw [Function.update_self]
  · rw [Function.update_of_ne h]

/-- On vertices, the inclusion of the `k`-th axis sends `[m]` to the vertex with `[m]` in the
place `k` and `[1]` in the other places. -/
theorem incl_app_pt (k : Fin n) (m : SimplexCategory) :
    (NDelta.incl.{u} k).app _ (NDelta.pt fun _ => m) =
      NDelta.pt (Function.update (fun _ => ⦋1⦌) k m) := by
  unfold NDelta.incl NDelta.pt
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) (incl_obj_of k m)

/-- On vertices, the inclusion of the `k`-th axis sends `[1]` to the corolla. -/
theorem incl_app_corolla (k : Fin n) :
    (NDelta.incl.{u} k).app _ (NDelta.corolla 1) = NDelta.corolla n := by
  unfold NDelta.incl NDelta.corolla
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) (incl_obj_corolla k)

/-- For `n = 1` the inclusion of the only axis is the identity functor. -/
theorem incl_zero_eq_id : DeltaN.incl.{u} (0 : Fin 1) = 𝟭 (DeltaN.{u} 1) := by
  have hF : ∀ F : SimplexCategory ⥤ SimplexCategory, F = 𝟭 SimplexCategory →
      ∀ {a b : SimplexCategory} (g : a ⟶ b), HEq (F.map g) g := by
    rintro _ rfl a b g
    rfl
  have hobj : ∀ X : DeltaN.{u} 1, (DeltaN.incl.{u} (0 : Fin 1)).obj X = X := by
    intro X
    change DeltaN.of (fun j => (DeltaN.inclFactor (0 : Fin 1) j).obj (X.shape 0)) = X
    have : (fun j => (DeltaN.inclFactor (0 : Fin 1) j).obj (X.shape 0)) = X.shape := by
      funext j
      rw [Subsingleton.elim j 0, DeltaN.inclFactor_self]
      rfl
    rw [this]
    rfl
  refine Functor.hext hobj fun X Y f => ?_
  refine Function.hfunext rfl fun j j' h => ?_
  obtain rfl : j = j' := eq_of_heq h
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact hF _ (DeltaN.inclFactor_self (0 : Fin 1)) (f (0 : Fin 1))

/-- For `n = 1` the inclusion of the only axis is the identity of the base. -/
theorem incl_zero_eq_id_nerve : NDelta.incl.{u} (0 : Fin 1) = 𝟙 (NDelta.{u} 1) := by
  unfold NDelta.incl
  rw [incl_zero_eq_id]
  rfl

/-- The inclusion of an axis is a monomorphism: the projection to the coordinate of the axis is
a left inverse. -/
theorem mono_incl (k : Fin n) : Mono (NDelta.incl.{u} k) := by
  let P : DeltaN.{u} n ⥤ DeltaN.{u} 1 :=
    { obj X := DeltaN.of fun _ => X.shape k
      map f := fun _ => f k }
  have hF : ∀ F : SimplexCategory ⥤ SimplexCategory, F = 𝟭 SimplexCategory →
      ∀ {a b : SimplexCategory} (g : a ⟶ b), HEq (F.map g) g := by
    rintro _ rfl a b g
    rfl
  have h : DeltaN.incl.{u} k ⋙ P = 𝟭 _ := by
    refine Functor.hext (fun X => congrArg DeltaN.of (funext fun j => ?_)) fun X Y f =>
      Function.hfunext rfl fun j j' h => ?_
    · obtain rfl := Subsingleton.elim j 0
      exact congrArg (fun F : SimplexCategory ⥤ SimplexCategory => F.obj (X.shape 0))
        (DeltaN.inclFactor_self k)
    · obtain rfl := eq_of_heq h
      obtain rfl := Subsingleton.elim j 0
      exact hF _ (DeltaN.inclFactor_self k) (f 0)
  have hP : NDelta.incl.{u} k ≫ nerveMap P.op = 𝟙 _ :=
    (congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 => nerveMap F.op) h :)
  exact (SplitMono.mk _ hP).mono

end Incl

/-! ### The edge of the tensor product -/

/-- The edge of the tensor product lies over an active morphism: the map `[1] ⟶ [2]` onto
`{0, 2}` preserves the least and the greatest element. -/
theorem isActiveEdge_mulEdge : NDelta.IsActiveEdge NDelta.mulEdge.{u}.edge :=
  fun _ => ⟨rfl, rfl⟩

/-- The edge of the tensor product does not lie over an inert morphism: the map `[1] ⟶ [2]`
onto `{0, 2}` is not the inclusion of a cell. -/
theorem not_isInertEdge_mulEdge : ¬ NDelta.IsInertEdge NDelta.mulEdge.{u}.edge := fun h =>
  absurd (h 0 1) (by decide)

/-! ### Underlying monoidal infinity-categories -/

section Underlying

variable {n : ℕ} {C D D' : SSet.{u}} {p : C ⟶ NDelta.{u} n} {k : Fin n}
  {r : D ⟶ NDelta.{u} 1} {r' : D' ⟶ NDelta.{u} 1}

/-- Every infinity-category `p` with `n` compatible tensor products has a `k`-th underlying
monoidal infinity-category: the projection from a pullback of `p` along the inclusion of the
`k`-th axis. -/
theorem isUnderlyingMonoidal_pullback_snd (p : C ⟶ NDelta.{u} n) (hp : IsDeltaMonoidal n p)
    (k : Fin n) : IsUnderlyingMonoidal p k (pullback.snd p (NDelta.incl.{u} k)) :=
  ⟨hp, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩

/-- A map to the base with `n` axes has a `k`-th underlying monoidal infinity-category exactly
when it is an infinity-category with `n` compatible tensor products. -/
theorem exists_isUnderlyingMonoidal_iff (p : C ⟶ NDelta.{u} n) (k : Fin n) :
    (∃ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1), IsUnderlyingMonoidal p k r) ↔
      IsDeltaMonoidal n p :=
  ⟨fun ⟨_, _, h⟩ => h.1, fun hp => ⟨_, _, isUnderlyingMonoidal_pullback_snd p hp k⟩⟩

/-- For the inclusion of the first of two axes into the base, the pullback along this axis is a
monoidal infinity-category, the identity of `N(Δᵒᵖ)`; it is not an underlying monoidal
infinity-category, as the inclusion does not have two compatible tensor products: nothing lies
over the object `([0], [0])`. -/
theorem not_isUnderlyingMonoidal_incl :
    IsPullback (𝟙 (NDelta.{u} 1)) (𝟙 _) (NDelta.incl.{u} (0 : Fin 2)) (NDelta.incl 0) ∧
      IsDeltaMonoidal 1 (𝟙 (NDelta.{u} 1)) ∧
        ¬ IsUnderlyingMonoidal (NDelta.incl.{u} (0 : Fin 2)) 0 (𝟙 (NDelta.{u} 1)) := by
  have := mono_incl.{u} (0 : Fin 2)
  refine ⟨IsKernelPair.id_of_mono _, DeltaMonoidalSanity.isDeltaMonoidal_id, fun h => ?_⟩
  have := h.1
  obtain ⟨x, hx⟩ := DeltaMonoidalSanity.exists_vertex_over_pt Nat.two_pos
    (NDelta.incl.{u} (0 : Fin 2)) fun _ => ⦋0⦌
  have h1 := congrArg (fun y => (nerveEquiv y).unop.shape 1) hx
  exact absurd (show (1 : ℕ) = 0 from congrArg SimplexCategory.len h1) one_ne_zero

/-- Two `k`-th underlying monoidal infinity-categories of `p` are isomorphic over the base. -/
theorem exists_iso_of_isUnderlyingMonoidal (h : IsUnderlyingMonoidal p k r)
    (h' : IsUnderlyingMonoidal p k r') : ∃ e : D ≅ D', e.hom ≫ r' = r := by
  obtain ⟨-, t, sq⟩ := h
  obtain ⟨-, t', sq'⟩ := h'
  exact ⟨sq.isoIsPullback _ _ sq', sq.isoIsPullback_hom_snd _ _ sq'⟩

/-- A map isomorphic over the base to a `k`-th underlying monoidal infinity-category of `p` is
one. -/
theorem isUnderlyingMonoidal_of_iso (h : IsUnderlyingMonoidal p k r) (e : D' ≅ D)
    (he : e.hom ≫ r = r') : IsUnderlyingMonoidal p k r' := by
  obtain ⟨hp, t, sq⟩ := h
  exact ⟨hp, e.hom ≫ t, IsPullback.of_iso sq e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp [← he]) (by simp) (by simp)⟩

/-- The fibre of a `k`-th underlying monoidal infinity-category of `p` over `[m]` is the fibre
of `p` over the object with `[m]` in the place `k` and `[1]` in the other places: the top map
of a pullback square along the inclusion of the axis restricts to an isomorphism between
them. -/
theorem exists_fibre_iso_of_isUnderlyingMonoidal (h : IsUnderlyingMonoidal p k r)
    (m : SimplexCategory) :
    ∃ (t : D ⟶ C) (e : (fibre r (NDelta.pt fun _ => m) : SSet.{u}) ≅
        (fibre p (NDelta.pt (Function.update (fun _ => ⦋1⦌) k m)) : SSet.{u})),
      IsPullback t r p (NDelta.incl.{u} k) ∧ e.hom ≫ (fibre p _).ι = (fibre r _).ι ≫ t := by
  obtain ⟨-, t, sq⟩ := h
  have key : ∀ v, (NDelta.incl.{u} k).app _ (NDelta.pt fun _ => m) = v →
      ∃ e : (fibre r (NDelta.pt fun _ => m) : SSet.{u}) ≅ (fibre p v : SSet.{u}),
        e.hom ≫ (fibre p v).ι = (fibre r _).ι ≫ t := by
    rintro _ rfl
    exact ⟨fibreIsoOfIsPullback sq _, fibreIsoOfIsPullback_hom_ι sq _⟩
  obtain ⟨e, he⟩ := key _ (incl_app_pt k m)
  exact ⟨t, e, sq, he⟩

/-- The underlying infinity-category of a `k`-th underlying monoidal infinity-category of `p`
is the underlying infinity-category of `p`: the top map of a pullback square along the
inclusion of the axis restricts to an isomorphism between them. -/
theorem exists_deltaUnderlying_iso_of_isUnderlyingMonoidal (h : IsUnderlyingMonoidal p k r) :
    ∃ (t : D ⟶ C) (e : (deltaUnderlying 1 r : SSet.{u}) ≅ (deltaUnderlying n p : SSet.{u})),
      IsPullback t r p (NDelta.incl.{u} k) ∧
        e.hom ≫ (deltaUnderlying n p).ι = (deltaUnderlying 1 r).ι ≫ t := by
  obtain ⟨-, t, sq⟩ := h
  have key : ∀ v, (NDelta.incl.{u} k).app _ (NDelta.corolla 1) = v →
      ∃ e : (deltaUnderlying 1 r : SSet.{u}) ≅ (fibre p v : SSet.{u}),
        e.hom ≫ (fibre p v).ι = (deltaUnderlying 1 r).ι ≫ t := by
    rintro _ rfl
    exact ⟨fibreIsoOfIsPullback sq _, fibreIsoOfIsPullback_hom_ι sq _⟩
  obtain ⟨e, he⟩ := key _ (incl_app_corolla k)
  exact ⟨t, e, sq, he⟩

/-- The tensor product of a `k`-th underlying monoidal infinity-category `r` of `p` is the
`k`-th tensor product of `p`: an edge of `r` whose image under the top map of a pullback square
along the inclusion of the axis is `p`-coCartesian is `r`-coCartesian.  So the functors of `r`
associated to the edges of its base, among them its tensor product, are computed by the
coCartesian edges of `p` over the images of these edges in the `k`-th axis. -/
theorem exists_isCoCartesianEdge_of_isUnderlyingMonoidal (h : IsUnderlyingMonoidal p k r) :
    ∃ t : D ⟶ C, IsPullback t r p (NDelta.incl.{u} k) ∧
      ∀ e : D _⦋1⦌, IsCoCartesianEdge p (t.app _ e) → IsCoCartesianEdge r e := by
  obtain ⟨-, t, sq⟩ := h
  exact ⟨t, sq, fun e he => IsCoCartesianEdge.of_isPullback sq he⟩

/-- The underlying monoidal infinity-category of the trivial structure, the identity of the
base, is the identity of the base. -/
theorem isUnderlyingMonoidal_id (n : ℕ) (k : Fin n) :
    IsUnderlyingMonoidal (𝟙 (NDelta.{u} n)) k (𝟙 (NDelta.{u} 1)) :=
  ⟨DeltaMonoidalSanity.isDeltaMonoidal_id, NDelta.incl k, IsPullback.of_vert_isIso ⟨by simp⟩⟩

/-- For `n = 1` a monoidal infinity-category `p` is its own underlying monoidal
infinity-category. -/
theorem isUnderlyingMonoidal_self (p : C ⟶ NDelta.{u} 1) (hp : IsDeltaMonoidal 1 p) :
    IsUnderlyingMonoidal p 0 p :=
  ⟨hp, 𝟙 C, by rw [incl_zero_eq_id_nerve]; exact IsPullback.of_horiz_isIso ⟨by simp⟩⟩

/-- Every underlying monoidal infinity-category of an infinity-category with `n` compatible
tensor products is a monoidal infinity-category: each of the `n` axes gives a tensor
product. -/
theorem isDeltaMonoidal_of_isUnderlyingMonoidal (h : IsUnderlyingMonoidal p k r) :
    IsDeltaMonoidal 1 r :=
  DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal h

/-- The projection of the truth values with one tensor product is not an underlying monoidal
infinity-category of the trivial structure, the identity of the base: its underlying
infinity-category has two objects, that of the trivial structure has one. -/
theorem not_isUnderlyingMonoidal_id_deltaProj (n : ℕ) (k : Fin n) :
    ¬ IsUnderlyingMonoidal (𝟙 (NDelta.{u} n)) k (deltaProj.{u} 1) := by
  rintro ⟨-, t, sq⟩
  have hiso : IsIso (deltaProj.{u} 1) := sq.isIso_snd_of_isIso
  have hinj : Function.Injective ((deltaProj.{u} 1).app (op ⦋0⦌)) := by
    intro x y h
    have := congrArg ((inv (deltaProj.{u} 1)).app (op ⦋0⦌)) h
    simpa using this
  have h := pullVertex_injective (isPullback_deltaProj.{u} 1) (op (DeltaN.corolla 1))
    (hinj (((snd_pullVertex (isPullback_deltaProj.{u} 1) (op (DeltaN.corolla 1))
      fun _ => True)).trans ((snd_pullVertex (isPullback_deltaProj.{u} 1)
        (op (DeltaN.corolla 1)) fun _ => False)).symm))
  have h0 : 0 < (((DeltaN.cut 1).obj (op (DeltaN.corolla.{u} 1)))).card := by
    change 0 < DeltaN.numCells (DeltaN.corolla.{u} 1).shape
    rw [DeltaN.numCells_corolla.{u} 1]
    exact Nat.one_pos
  exact (iff_of_eq (congrFun h ⟨0, h0⟩)).1 trivial

/-- Every underlying monoidal infinity-category of the truth values with `n` compatible tensor
products is a monoidal infinity-category. -/
theorem isDeltaMonoidal_of_isUnderlyingMonoidal_deltaProj
    (h : IsUnderlyingMonoidal (deltaProj.{u} n) k r) : IsDeltaMonoidal 1 r := by
  obtain ⟨-, t', sq'⟩ := h
  exact PropFam.isDeltaMonoidal_of_isPullback_incl (isPullback_deltaProj n) sq'

/-- The underlying infinity-category of every underlying monoidal infinity-category of the
truth values with `n` compatible tensor products is the poset of truth values, and its tensor
product is disjunction: there is a valuation of its objects in truth values that presents it
as the nerve of the poset of all truth values, and for which a tensor product of two maps
takes the disjunction of their values. -/
theorem exists_isThin_of_isUnderlyingMonoidal_deltaProj
    (h : IsUnderlyingMonoidal (deltaProj.{u} n) k r) :
    ∃ val : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌ → Prop,
      IsThin (deltaUnderlying 1 r : SSet.{u}) val (fun _ => True) ∧
        ∀ A B G : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r,
          IsBinaryTensor r A B G → ∀ z, val (G.app _ z) ↔ val (A.app _ z) ∨ val (B.app _ z) := by
  obtain ⟨-, t', sq'⟩ := h
  exact ⟨_, PropFam.isThin_of_isPullback_incl (isPullback_deltaProj n) sq', fun A B G hG z =>
    PropFam.fibreVal_of_isBinaryTensor_of_isPullback_incl (isPullback_deltaProj n) sq' hG z⟩

/-- In every underlying monoidal infinity-category of the truth values with `n` compatible
tensor products, every pair of maps of the underlying infinity-category to itself has a tensor
product. -/
theorem exists_isBinaryTensor_of_isUnderlyingMonoidal_deltaProj
    (h : IsUnderlyingMonoidal (deltaProj.{u} n) k r)
    (A B : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r) :
    ∃ G, IsBinaryTensor r A B G := by
  obtain ⟨-, t', sq'⟩ := h
  exact PropFam.exists_isBinaryTensor_of_isPullback_incl (isPullback_deltaProj n) sq' A B

end Underlying

/-! ### Good relative tensor products -/

/-- For a map `p : C ⟶ N(Δᵒᵖ)`, the vertex `x` of the underlying infinity-category *is a colimit
of the bar construction* of `A` through `d`: the map `A` is an algebra over the cellular objects
over `[2]`, a pair of bimodules over a common algebra, the simplicial object `d` of the
underlying infinity-category is an active pushforward of the two-sided bar construction of `A`,
and `x` is the vertex of a colimit cocone under `d`.  So `x` is the tensor product of the two
bimodules over their common algebra, and the value of `d` at `[0]` is their plain tensor
product. -/
def IsBarColimit {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1) (A : NDelta.cellOver.{u} DeltaN.two ⟶ C)
    (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u}))
    (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) : Prop :=
  IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p A ∧
    ∃ (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C) (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ A ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x

/-- For a map `p : C ⟶ N(Δᵒᵖ)`, the map `T` of the underlying infinity-category to itself *is a
functor of tensoring with the object `y`*, on the right or on the left: it is a tensor product
of the identity and the constant map at `y`, in one of the two orders.  These are the functors
that good relative tensor products require to preserve the colimits of the bar
constructions. -/
def IsTensorWith {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)
    (y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) : Prop :=
  IsBinaryTensor p (𝟙 _) (const y) T ∨ IsBinaryTensor p (const y) (𝟙 _) T

/-- In a map with good relative tensor products every pair of maps of the underlying
infinity-category to itself has a tensor product: the Segal condition at `[2]` gives the map
to the fibre over `[2]` with the two given coordinates, and the edge of the active morphism
`[1] ⟶ [2]` has an associated functor because the map is a coCartesian fibration.  So the
functors of tensoring with an object on the right or on the left, which are required to
preserve the colimits of the bar constructions, exist for every object. -/
theorem exists_isBinaryTensor_of_hasGoodRelativeTensorProducts {C : SSet.{u}}
    {p : C ⟶ NDelta.{u} 1} (hp : HasGoodRelativeTensorProducts p)
    (A B : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) :
    ∃ G, IsBinaryTensor p A B G := by
  obtain ⟨F, hF, -, -, Ginv, -, h2⟩ := hp.1.segal DeltaN.two
  obtain ⟨T, hT⟩ := hp.1.isCoCartesianFibration.exists_isAssociatedFunctor NDelta.mulEdge
  let AB : DeltaN.Cell DeltaN.two → ((deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p) :=
    fun c => if c 0 = 0 then A else B
  have key : ∀ c, AreNaturallyEquivalent ((Pi.lift AB ≫ Ginv) ≫ F c) (AB c) := by
    intro c
    have h3 := (h2.comp_left (Pi.lift AB)).comp_right (Pi.π _ c)
    simpa using h3
  exact ⟨_, fun i => F fun _ => i, T, Pi.lift AB ≫ Ginv, fun i => hF _, hT, rfl,
    key fun _ => 0, key fun _ => 1⟩

/-- In a map with good relative tensor products, the bar construction of every pair of bimodules
over a common algebra has a colimit. -/
theorem exists_isBarColimit_of_hasGoodRelativeTensorProducts {C : SSet.{u}}
    {p : C ⟶ NDelta.{u} 1} (hp : HasGoodRelativeTensorProducts p)
    {A : NDelta.cellOver.{u} DeltaN.two ⟶ C}
    (hA : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p A) : ∃ d x, IsBarColimit p A d x := by
  obtain ⟨d, G, hG, h₀, h₁⟩ := hp.1.isCoCartesianFibration.exists_isActivePushforward_bar A hA.1
  obtain ⟨h, x, hh, hx⟩ := (hp.2 A d G hA hG h₀ h₁).1
  exact ⟨d, x, hA, G, h, hG, h₀, h₁, hh, hx⟩

/-- In a map with good relative tensor products, tensoring with an object `y` carries the
tensor product of two bimodules over their common algebra to the colimit of the bar
construction tensored with `y`: if `x` is a colimit of the bar construction of `A` through
`d`, and `T` is a functor of tensoring with `y`, then `T x` is the vertex of a colimit cocone
under `d ≫ T`. -/
theorem exists_isColimitCocone_comp_of_isBarColimit {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    (hp : HasGoodRelativeTensorProducts p) {A : NDelta.cellOver.{u} DeltaN.two ⟶ C}
    {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 p}
    (hA : IsBarColimit p A d x) (hT : IsTensorWith p y T) :
    ∃ h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}),
      ι₀ ≫ h = d ≫ T ∧ IsColimitCocone h (T.app _ x) := by
  obtain ⟨hA, G, h, hG, h₀, h₁, hh, hcol⟩ := hA
  exact ⟨h ≫ T, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) hh)),
    (hp.2 A d G hA hG h₀ h₁).2 h x y T hh hcol hT⟩

section Good

variable {n : ℕ} {D : SSet.{u}} {k : Fin n} {r : D ⟶ NDelta.{u} 1}

/-- Every underlying monoidal infinity-category of the truth values with `n` compatible tensor
products has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_deltaProj
    (h : IsUnderlyingMonoidal (deltaProj.{u} n) k r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t', sq'⟩ := h
  exact PropFam.hasGoodRelativeTensorProducts_of_isPullback_incl (isPullback_deltaProj n) sq'

/-- The truth values with one tensor product, disjunction, have good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_deltaProj :
    HasGoodRelativeTensorProducts (deltaProj.{u} 1) :=
  hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_deltaProj (n := 1) (k := 0)
    (isUnderlyingMonoidal_self _ (isDeltaMonoidal_deltaProj 1))

/-- The truth values with one tensor product have good relative tensor products, and in them
every truth value `P` is a pair of bimodules over itself: there is an algebra over the cellular
objects over `[2]` whose two-sided bar construction has an active pushforward to the underlying
infinity-category, a simplicial object all of whose values are `P`, with a colimit whose value
is `P`.  So the tensor product of `P` with itself over itself is `P`. -/
theorem exists_isBarColimit_deltaProj (P : Prop) :
    HasGoodRelativeTensorProducts (deltaProj.{u} 1) ∧
      ∃ (val : (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌ → Prop)
        (A : NDelta.cellOver.{u} DeltaN.two ⟶ pullback proj.{u} (NDelta.cut.{u} 1))
        (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}))
        (x : (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌),
        IsThin (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) val (fun _ => True) ∧
          IsBarColimit (deltaProj.{u} 1) A d x ∧ (∀ k, val (d.app _ k) ↔ P) ∧ (val x ↔ P) := by
  obtain ⟨d, G, hA, hG, hG₀, hG₁, hd⟩ := PropFam.exists_bar_constAlg (isPullback_deltaProj.{u} 1) P
  obtain ⟨h, x, hh, hcol⟩ := (hasGoodRelativeTensorProducts_deltaProj.2 _ d G hA hG hG₀ hG₁).1
  exact ⟨hasGoodRelativeTensorProducts_deltaProj, _, _, d, x,
    isThin_fibre (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1)
      (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1),
    ⟨hA, G, h, hG, hG₀, hG₁, hh, hcol⟩, hd,
    PropFam.fibreVal_iff_of_isColimitCocone (isPullback_deltaProj.{u} 1) hd hh hcol⟩

/-- The pair of bimodules given by two truth values `P` and `Q`, in the truth values with one
tensor product: the algebra over the cellular objects over `[2]` of the predicate on the boxes
of `[2]` that holds at the boxes containing `{0, 1}` if `P` holds, and at the boxes containing
`{1, 2}` if `Q` holds.  Its value at the cell `{0, 1}` is the bimodule `P`, its value at the
cell `{1, 2}` is the bimodule `Q`, and its values at the degenerate boxes, the three algebras,
are `False`, the unit of the disjunction. -/
noncomputable def bimodules (P Q : Prop) :
    NDelta.cellOver.{u} DeltaN.two ⟶ pullback proj.{u} (NDelta.cut.{u} 1) :=
  nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫
    boxAlg (isPullback_deltaProj.{u} 1) DeltaN.two
      (fun ξ => P ∧ ((ξ 0).toOrderHom 0 : ℕ) = 0 ∧ 1 ≤ ((ξ 0).toOrderHom 1 : ℕ) ∨
        Q ∧ ((ξ 0).toOrderHom 0 : ℕ) ≤ 1 ∧ 2 ≤ ((ξ 0).toOrderHom 1 : ℕ))
      fun _ _ h => Or.imp
        (fun a => ⟨a.1, Nat.le_zero.1 ((Fin.le_def.1 (h 0).1).trans a.2.1.le),
          a.2.2.trans (Fin.le_def.1 (h 0).2)⟩)
        (fun b => ⟨b.1, (Fin.le_def.1 (h 0).1).trans b.2.1, b.2.2.trans (Fin.le_def.1 (h 0).2)⟩)

/-- In the truth values with one tensor product, which have good relative tensor products, two
truth values `P` and `Q` are a pair of bimodules over the unit algebra whose two-sided bar
construction has a colimit: their tensor product over the unit algebra exists. -/
theorem exists_isBarColimit_bimodules (P Q : Prop) :
    HasGoodRelativeTensorProducts (deltaProj.{u} 1) ∧
      ∃ d x, IsBarColimit (deltaProj.{u} 1) (bimodules P Q) d x := by
  obtain ⟨d, G, hA, hG, hG₀, hG₁⟩ := PropFam.exists_bar_boxAlg (isPullback_deltaProj.{u} 1)
    (Pval := fun ξ => P ∧ ((ξ 0).toOrderHom 0 : ℕ) = 0 ∧ 1 ≤ ((ξ 0).toOrderHom 1 : ℕ) ∨
      Q ∧ ((ξ 0).toOrderHom 0 : ℕ) ≤ 1 ∧ 2 ≤ ((ξ 0).toOrderHom 1 : ℕ)) _
  obtain ⟨h, x, hh, hcol⟩ := (hasGoodRelativeTensorProducts_deltaProj.2 _ d G hA hG hG₀ hG₁).1
  exact ⟨hasGoodRelativeTensorProducts_deltaProj, d, x, hA, G, h, hG, hG₀, hG₁, hh, hcol⟩

/-- In the truth values with one tensor product, disjunction, which have good relative tensor
products, the tensor product of two truth values `P` and `Q` over the unit algebra is their
disjunction: every colimit of the two-sided bar construction of the pair of bimodules given by
`P` and `Q` has the truth value `P ∨ Q`.  Both bimodules enter, since the first cell of each
`[a + 2]` lies over the cell `{0, 1}` of `[2]` and the last over the cell `{1, 2}`. -/
theorem iff_or_of_isBarColimit_bimodules (P Q : Prop) :
    HasGoodRelativeTensorProducts (deltaProj.{u} 1) ∧
      ∃ val : (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌ → Prop,
        IsThin (deltaUnderlying 1 (deltaProj.{u} 1) : SSet.{u}) val (fun _ => True) ∧
          ∀ d x, IsBarColimit (deltaProj.{u} 1) (bimodules P Q) d x → (val x ↔ P ∨ Q) := by
  have h0 : ∀ i : Fin 2, (((DeltaN.cellHom.{u} DeltaN.two fun _ => i) 0).toOrderHom 0 : ℕ) = i :=
    fun i => congrArg Fin.val (SimplexCategory.mkOfSucc_homToOrderHom_zero i)
  have h1 : ∀ i : Fin 2,
      (((DeltaN.cellHom.{u} DeltaN.two fun _ => i) 0).toOrderHom 1 : ℕ) = i + 1 :=
    fun i => congrArg Fin.val (SimplexCategory.mkOfSucc_homToOrderHom_one i)
  refine ⟨hasGoodRelativeTensorProducts_deltaProj, _,
    isThin_fibre (Φ := DeltaN.cut 1) (isPullback_deltaProj.{u} 1)
      (op (DeltaN.corolla 1)) (DeltaN.numCells_corolla.{u} 1), ?_⟩
  rintro d x ⟨-, G, h, hG, hG₀, hG₁, hh, hcol⟩
  refine (PropFam.fibreVal_iff_of_isColimitCocone (isPullback_deltaProj.{u} 1)
    (fun k => PropFam.fibreVal_iff_of_bar_boxAlg (isPullback_deltaProj.{u} 1) _ hG hG₀ hG₁ k)
    hh hcol).trans (or_congr ?_ ?_)
  · rw [h0 0, h1 0]
    simp
  · rw [h0 1, h1 1]
    simp

/-- Not every map to the base has good relative tensor products, and what fails here is the
existence of the colimit of a bar construction.  For the category of active morphisms into the
cellular objects over `[2]`, with the functor that keeps the source, the identities of the
cellular objects form an algebra `A`, the universal pair of bimodules over a common algebra;
its bar construction has an active pushforward `d` to the fibre over `[1]`, the simplicial
object of the active morphisms from `[1]` to the objects `[a + 2]`, and `d` has no cocone in
that fibre, so no vertex is a colimit of the bar construction of `A` through `d`. -/
theorem not_hasGoodRelativeTensorProducts_actArrow :
    ¬ HasGoodRelativeTensorProducts (nerveMap ActArrow.proj.{u}) ∧
      ∃ A d G, IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (nerveMap ActArrow.proj.{u}) A ∧
        IsActivePushforward (nerveMap ActArrow.proj.{u}) G ∧ ι₀ ≫ G = NDelta.bar ≫ A ∧
          ι₁ ≫ G = d ≫ (deltaUnderlying 1 (nerveMap ActArrow.proj.{u})).ι ∧
            ∀ x, ¬ IsBarColimit (nerveMap ActArrow.proj.{u}) A d x :=
  ⟨ActArrow.not_hasGoodRelativeTensorProducts_nerveMap_proj, nerveMap ActArrow.taut,
    ActArrow.pushedFibre, nerveHomotopy ActArrow.push, ActArrow.isDeltaAlg_nerveMap_taut,
    ActArrow.isActivePushforward_nerveHomotopy_push, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _,
    fun x ⟨_, _, h, _, _, _, hh, hx, _⟩ => ActArrow.not_exists_cocone_pushedFibre h x hh hx⟩

end Good

/-! ### The types with disjoint union -/

section Types

variable {n : ℕ} {D : SSet.{1}} {k : Fin n} {r : D ⟶ NDelta.{1} 1}

/-- The types with `n` compatible tensor products have a `k`-th underlying monoidal
infinity-category for each axis `k`. -/
theorem isUnderlyingMonoidal_typeFam (n : ℕ) (k : Fin n) :
    IsUnderlyingMonoidal (TypeFam.deltaProj n) k
      (pullback.snd (TypeFam.deltaProj n) (NDelta.incl.{1} k)) :=
  isUnderlyingMonoidal_pullback_snd _ (TypeFam.isDeltaMonoidal_deltaProj n) k

/-- The underlying infinity-category of every underlying monoidal infinity-category of the
types with `n` compatible tensor products is the nerve of the category of types, which is not
a poset: this model is not thin. -/
theorem nonempty_iso_nerve_type_of_isUnderlyingMonoidal_typeFam
    (h : IsUnderlyingMonoidal (TypeFam.deltaProj n) k r) :
    Nonempty (nerve Type ≅ (deltaUnderlying 1 r : SSet.{1})) := by
  obtain ⟨-, t', sq'⟩ := h
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback
    (sq'.paste_horiz (TypeFam.isPullback_deltaProj n))
    (TypeFam.nerveMap_app_corolla (Φ := (DeltaN.incl.{1} k).op ⋙ DeltaN.cut n)
      (PropFam.card_cut_incl_corolla.{1} k))
  exact ⟨TypeFam.underlyingIso ≪≫ e.symm⟩

/-- Every underlying monoidal infinity-category of the types with `n` compatible tensor
products, all of them the disjoint union, has good relative tensor products: the colimits of
simplicial objects of types exist, and the disjoint union with a type preserves them. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_typeFam
    (h : IsUnderlyingMonoidal (TypeFam.deltaProj n) k r) : HasGoodRelativeTensorProducts r := by
  have hr := isDeltaMonoidal_of_isUnderlyingMonoidal h
  obtain ⟨-, t', sq'⟩ := h
  exact TypeFam.hasGoodRelativeTensorProducts_of_isPullback_incl
    (TypeFam.isPullback_deltaProj n) sq' hr

/-- The types with one tensor product, the disjoint union, have good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_typeFam :
    HasGoodRelativeTensorProducts (TypeFam.deltaProj 1) :=
  hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_typeFam (n := 1) (k := 0)
    (isUnderlyingMonoidal_self _ (TypeFam.isDeltaMonoidal_deltaProj 1))

/-- The types with one tensor product, the disjoint union, have good relative tensor products,
and in them every type `W` is a pair of bimodules over itself, by the constant algebra at `W`
over the cellular objects over `[2]`.  Its two-sided bar construction has an active pushforward
`d` whose value at `[0]`, the plain tensor product of `W` with itself, is the disjoint union of
two copies of `W`, and the colimit of `d`, the tensor product of `W` with itself over `W`, is
`W`: the pushout of two identities. -/
theorem exists_isBarColimit_typeFam (W : Type) :
    HasGoodRelativeTensorProducts (TypeFam.deltaProj 1) ∧
      ∃ (d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}))
        (x : (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}) _⦋0⦌),
        IsBarColimit (TypeFam.deltaProj 1) (TypeFam.barAlg W) d x ∧
          TypeFam.deltaVal (d.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)).1 =
            TypeFam.single.obj (Fin 2 × W) ∧
          TypeFam.deltaVal x.1 = TypeFam.single.obj W := by
  obtain ⟨d, G, h, x, hG, hG₀, hG₁, hh, hcol, hd, hx⟩ := TypeFam.exists_bar_barAlg W
  exact ⟨hasGoodRelativeTensorProducts_typeFam, d, x,
    ⟨TypeFam.isDeltaAlg_barAlg W, G, h, hG, hG₀, hG₁, hh, hcol⟩, hd, hx⟩

/-- In the types with one tensor product, the disjoint union, every functor `T` of tensoring
with an object `y`, on the right or on the left, is the disjoint union with the type of `y`:
the objects `x` and `y` are types `X` and `Y`, and `T x` is a type in bijection with
`X ⊕ Y`. -/
theorem exists_equiv_sum_of_isTensorWith_typeFam
    (x y : (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}) _⦋0⦌)
    (T : (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}) ⟶
      deltaUnderlying 1 (TypeFam.deltaProj 1)) :
    HasGoodRelativeTensorProducts (TypeFam.deltaProj 1) ∧
      (IsTensorWith (TypeFam.deltaProj 1) y T →
        ∃ X Y Z : Type, TypeFam.deltaVal x.1 = TypeFam.single.obj X ∧
          TypeFam.deltaVal y.1 = TypeFam.single.obj Y ∧
            TypeFam.deltaVal (T.app _ x).1 = TypeFam.single.obj Z ∧ Nonempty (Z ≃ X ⊕ Y)) := by
  refine ⟨hasGoodRelativeTensorProducts_typeFam, fun hT => ?_⟩
  have sq' : IsPullback (𝟙 _) (TypeFam.deltaProj 1) (TypeFam.deltaProj 1)
      (NDelta.incl.{1} (0 : Fin 1)) := by
    rw [incl_zero_eq_id_nerve]
    exact IsPullback.id_horiz _
  exact TypeFam.exists_equiv_sum_of_isBinaryTensor
    (Φ := (DeltaN.incl.{1} (0 : Fin 1)).op ⋙ DeltaN.cut 1)
    (sq'.paste_horiz (TypeFam.isPullback_deltaProj 1))
    (PropFam.card_cut_incl_corolla.{1} 0) (PropFam.exists_cellEquiv_cut_incl 0 DeltaN.two)
    (PropFam.cut_incl_mul_isSome 0) hT x

end Types

/-! ### Colimits that tensoring does not preserve -/

/-- The flagged sets with one tensor product are a monoidal infinity-category whose underlying
infinity-category has the colimits of all simplicial objects, so that every bar construction
has a colimit; they do not have good relative tensor products, as tensoring does not preserve
these colimits. -/
theorem not_hasGoodRelativeTensorProducts_flagFam :
    ¬ HasGoodRelativeTensorProducts FlagFam.deltaProj :=
  FlagFam.not_hasGoodRelativeTensorProducts_deltaProj

/-! ### Colimits that do not exist -/

/-- The plural types, the types with no element or at least two, are a monoidal
infinity-category with the disjoint union as tensor product, in which tensoring preserves the
colimits of simplicial objects that exist.  They do not have good relative tensor products, as
some bar construction has no colimit: among all types the colimit would be a single point. -/
theorem not_hasGoodRelativeTensorProducts_pluralFam :
    ¬ HasGoodRelativeTensorProducts (PluralFam.deltaProj 1) :=
  PluralFam.not_hasGoodRelativeTensorProducts_deltaProj

/-! ### The trivial monoidal infinity-category -/

section Trivial

variable {n : ℕ} {D : SSet.{u}}

/-- A map with good relative tensor products is a monoidal infinity-category. -/
theorem isDeltaMonoidal_of_hasGoodRelativeTensorProducts {r : D ⟶ NDelta.{u} 1}
    (h : HasGoodRelativeTensorProducts r) : IsDeltaMonoidal 1 r :=
  h.1

/-- An isomorphism onto the base, the trivial monoidal infinity-category, has good relative
tensor products: its underlying infinity-category is a point, in which every cocone is a
colimit cocone. -/
theorem hasGoodRelativeTensorProducts_trivial (r : D ⟶ NDelta.{u} 1) [IsIso r] :
    HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_isIso r

/-- The identity of the nerve of the opposite of `Δ` has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_id : HasGoodRelativeTensorProducts (𝟙 (NDelta.{u} 1)) :=
  hasGoodRelativeTensorProducts_of_isIso _

/-- Each underlying monoidal infinity-category of an isomorphism onto the base with `n` axes,
the trivial infinity-category with `n` compatible tensor products, has good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_trivial {S : SSet.{u}}
    (q : S ⟶ NDelta.{u} n) [IsIso q] (k : Fin n) (r : D ⟶ NDelta.{u} 1)
    (h : IsUnderlyingMonoidal q k r) : HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso q k D r h

end Trivial

/-! ### The empty simplicial set -/

/-- The inclusion of the empty simplicial subset of the base is not an underlying monoidal
infinity-category of the trivial structure, the identity of the base: a pullback of an
identity is an isomorphism, and the base has a vertex. -/
theorem not_isUnderlyingMonoidal_id_bot (n : ℕ) (k : Fin n) :
    ¬ IsUnderlyingMonoidal (𝟙 (NDelta.{u} n)) k (⊥ : (NDelta.{u} 1).Subcomplex).ι := by
  rintro ⟨-, t, sq⟩
  have hiso : IsIso (⊥ : (NDelta.{u} 1).Subcomplex).ι := sq.isIso_snd_of_isIso
  exact ((inv (⊥ : (NDelta.{u} 1).Subcomplex).ι).app (op ⦋0⦌) (NDelta.corolla 1)).2.elim

/-- The inclusion of the empty simplicial subset of the base has no underlying monoidal
infinity-category, not even the empty one: it is not an infinity-category with `n` compatible
tensor products, its fibre over the object with `[0]` in each place being empty. -/
theorem not_isUnderlyingMonoidal_bot {n : ℕ} {D : SSet.{u}} (k : Fin n) (r : D ⟶ NDelta.{u} 1) :
    ¬ IsUnderlyingMonoidal (⊥ : (NDelta.{u} n).Subcomplex).ι k r := fun h =>
  DeltaMonoidalSanity.not_isDeltaMonoidal_bot k.pos h.1

/-- The inclusion of the empty simplicial subset of the base does not have good relative
tensor products: it is not a monoidal infinity-category, its fibre over `[0]` being empty. -/
theorem not_hasGoodRelativeTensorProducts_bot :
    ¬ HasGoodRelativeTensorProducts (⊥ : (NDelta.{u} 1).Subcomplex).ι := fun h =>
  DeltaMonoidalSanity.not_isDeltaMonoidal_bot Nat.one_pos h.1

/-! ### Compatibility with geometric realizations -/

/-- The stronger condition of Higher Algebra gives back the notion: if a symmetric monoidal
infinity-category, the nerve of a functor, has colimits of simplicial objects and its tensor
product preserves them in each variable, then its underlying monoidal infinity-category has
good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_compatible_realizations {E : Type u} [Category.{0} E]
    {P : E ⥤ FinPtd.{u}} {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1}
    (hr : IsDeltaOfSymmetric (nerveMap P) r) (hq : IsSymmetricMonoidal (nerveMap P))
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (nerveMap P)) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := hr
  exact hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq hq h

/-! ### Modules with the derived tensor product -/

/-- The underlying monoidal infinity-categories, for every axis, of the `n` compatible tensor
products that come from a symmetric monoidal infinity-category `q` are the monoidal
infinity-categories that come from `q`. -/
theorem isUnderlyingMonoidal_iff_isDeltaOfSymmetric {n : ℕ} {V C D : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} (hq : IsSymmetricMonoidal q) (hp : IsDeltaOfSymmetric q p) (k : Fin n)
    (r : D ⟶ NDelta.{u} 1) : IsUnderlyingMonoidal p k r ↔ IsDeltaOfSymmetric q r := by
  refine ⟨hp.of_isUnderlyingMonoidal, fun ⟨t', sq'⟩ => ?_⟩
  obtain ⟨t, sq⟩ := hp
  rw [← NDelta.incl_comp_cut k] at sq'
  exact ⟨isDeltaMonoidal_of_isPullback_cut sq hq, _, IsPullback.of_right' sq' sq⟩

section Modules

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The modules over a commutative differential graded algebra with the derived tensor product
give an infinity-category with `n` compatible tensor products, and each underlying monoidal
infinity-category of it is that of the modules. -/
theorem isUnderlyingMonoidal_modules (n : ℕ) (i : Fin n) :
    IsUnderlyingMonoidal (pullback.snd (modProj (algebraVertex R)) (NDelta.cut.{u + 1} n)) i
      (associativeMonoidal (modProj (algebraVertex R))) :=
  (isUnderlyingMonoidal_iff_isDeltaOfSymmetric (isSymmetricMonoidal_modProj R)
    ⟨_, IsPullback.of_hasPullback _ _⟩ i _).2 ⟨_, IsPullback.of_hasPullback _ _⟩

/-- The modules over a commutative differential graded algebra with the derived tensor product
have good relative tensor products: they have all colimits, and the derived tensor product
preserves them in each variable. -/
theorem hasGoodRelativeTensorProducts_modules :
    HasGoodRelativeTensorProducts (associativeMonoidal (modProj (algebraVertex R))) := by
  have hq := isSymmetricMonoidal_modProj R
  have : Quasicategory (NDelta.{u + 1} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have sq : IsPullback (pullback.fst (modProj (algebraVertex R)) (NDelta.cut.{u + 1} 1))
      (associativeMonoidal (modProj (algebraVertex R))) _ _ := IsPullback.of_hasPullback _ _
  exact hasGoodRelativeTensorProducts_of_isCompatible sq hq
    (fun _ he => hq.isCoCartesianFibration.isCoCartesianEdge_app_of_isPullback sq he)
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R _
      small_nDelta_one)

end Modules

end RelativeTensorSanity

end InfinityCat
