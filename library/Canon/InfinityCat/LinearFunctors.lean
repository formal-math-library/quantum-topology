import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.DeltaMonoidal
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Linear functors between tensored infinity-categories

An infinity-category tensored over a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` is given by a
map `r : M ⟶ A`; its underlying infinity-category is the fibre of `r ≫ p` over `[0]`.  A linear
functor is a map over `A` that preserves the edges that are coCartesian over `N(Δᵒᵖ)`.

## Main definitions

* `InfinityCat.IsLinearFunctor p r r' F`: `F` is linear over `A`.
* `InfinityCat.linearFunctors p r r'`: the infinity-category of linear functors.
* `InfinityCat.cocontinuousLinearFunctors p r r'`: the full subcategory of those whose
  underlying functor preserves small colimits.
* `FurtherTheory.linearFunctorsForget p r r'`: the forgetful functor to the functors of
  underlying infinity-categories.
* `FurtherTheory.linearFunctorsPreserving p r r' K`: the full subcategory of the linear functors
  whose underlying functor preserves the colimits of the shapes in `K`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {A M N : SSet.{u}}

/-- A map over a base sends the fibre over a vertex into the fibre over that vertex. -/
theorem range_fibre_le {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : X ⟶ Y) (h : F ≫ q = p)
    (s : S _⦋0⦌) : Subcomplex.range ((fibre p s).ι ≫ F) ≤ fibre q s := by
  rintro Δ _ ⟨x, rfl⟩
  have := x.2
  subst h
  exact this

/-- The map of fibres over a vertex of the base given by a map over that base. -/
noncomputable def fibreMap {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : X ⟶ Y)
    (h : F ≫ q = p) (s : S _⦋0⦌) : (fibre p s : SSet.{u}) ⟶ fibre q s :=
  Subcomplex.lift ((fibre p s).ι ≫ F) (range_fibre_le F h s)

variable (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (r' : N ⟶ A)

/-- The underlying infinity-category of `r : M ⟶ A`, tensored over `p : A ⟶ N(Δᵒᵖ)`: the
fibre over `[0]`.

See more: lurie-ha p.518 ; lurie-ha p.519
Convention: tensored infinity-categories are taken in the model of maps to the monoidal infinity-category over `N(Δᵒᵖ)`, where the fibre over `[n]` is the underlying one times `n` copies of the acting one, so that the fibre over `[0]` is the underlying one; `p` and `r` may be any maps. -/
noncomputable abbrev tensoredUnderlying : M.Subcomplex :=
  fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌)

/-- A map `F : M ⟶ N` between infinity-categories tensored over the monoidal infinity-category
`p : A ⟶ N(Δᵒᵖ)`, given by maps `r : M ⟶ A` and `r' : N ⟶ A`, is an *`A`-linear functor* if it
is a map over `A` and carries every edge of `M` that is coCartesian over `N(Δᵒᵖ)` to such an
edge of `N`.

In the source the infinity-categories are tensored by coCartesian fibrations of infinity-operads
over the operad `LM^⊗` of left modules, and a linear functor is a map of these over `LM^⊗`.  They
give tensored infinity-categories `M^⊛` and `N^⊛` over `N(Δᵒᵖ)`, up to equivalence all that there
are (`isLeftTensored_iff_exists_operadicTensored`), and a functor `M^⊛ ⟶ N^⊛` is linear exactly when
it is equivalent to one that a linear functor over `LM^⊗` gives
(`isLinearFunctor_iff_exists_isOperadicLinearFunctor`).

See more: lurie-ha p.623
Convention: tensored infinity-categories are taken in the model over `N(Δᵒᵖ)` of lurie-ha p.518, and being the identity on `A` is an equality of maps; `r` and `r'` may be any maps. -/
def IsLinearFunctor (F : M ⟶ N) : Prop :=
  F ≫ r' = r ∧ ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e →
    IsCoCartesianEdge (r' ≫ p) (F.app _ e)

variable {p r r'} in
/-- The functor of underlying infinity-categories of a linear functor: its map of the fibres
over `[0]`.  For the linear functor that one over the operad `LM^⊗` gives, it is the functor of the
latter on the modules, up to equivalences of the fibres
(`IsOperadicLinearFunctor.exists_underlying_comp`).

See more: lurie-ha p.623 -/
noncomputable def IsLinearFunctor.underlying {F : M ⟶ N} (h : IsLinearFunctor p r r' F) :
    (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p r' :=
  fibreMap F (by rw [← Category.assoc, h.1]) _

/-- The infinity-category `LinFun_A(M, N)` of linear functors: in the simplicial set of maps
from `M` to `N`, the simplices that lie over the vertex `r` of the maps to `A` and all of
whose vertices are linear functors.

For infinity-categories tensored over the operad `LM^⊗` of left modules it is equivalent to the
infinity-category of linear functors over `LM^⊗`, which the source takes
(`exists_isEquivalence_linearFunctors`).

See more: lurie-ha p.623 -/
noncomputable def linearFunctors : ((ihom M).obj N).Subcomplex :=
  fibre ((ihom M).map r') (homVertexEquiv M A r) ⊓
    fullSubcomplex ((ihom M).obj N)
      {x | IsLinearFunctor p r r' ((homVertexEquiv M N).symm x)}

/-- The infinity-category of colimit-preserving `A`-linear functors from `M` to `N`: the full
subcategory of the linear functors on those whose functor of underlying infinity-categories,
the fibres over `[0]`, preserves small colimits.

See more: lurie-ha p.623
Convention: small means `w`-small; the source allows any collection of shapes of colimits, and all small shapes are taken. -/
noncomputable def cocontinuousLinearFunctors : ((ihom M).obj N).Subcomplex :=
  linearFunctors p r r' ⊓
    fullSubcomplex ((ihom M).obj N)
      {x | ∃ h : IsLinearFunctor p r r' ((homVertexEquiv M N).symm x),
        SSet.PreservesSmallColimits.{w} h.underlying}

end InfinityCat

namespace FurtherTheory

open InfinityCat CartesianMonoidalCategory MonoidalClosed

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (r' : N ⟶ A)

/-- The simplices of the linear functors, evaluated on the underlying infinity-category of the
source, take values in that of the target. -/
theorem range_evalUnderlying_le :
    Subcomplex.range ((tensoredUnderlying p r).ι ▷ (linearFunctors p r r' : SSet.{u}) ≫
        uncurry (linearFunctors p r r').ι) ≤ tensoredUnderlying p r' := by
  have hc : curry (fst M (linearFunctors p r r' : SSet.{u}) ≫ r) =
      SSet.const (homVertexEquiv M A r) := by
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    rfl
  have hL : (linearFunctors p r r').ι ≫ (ihom M).map r' = SSet.const (homVertexEquiv M A r) := by
    rw [← Subcomplex.homOfLE_ι (show linearFunctors p r r' ≤ fibre ((ihom M).map r')
      (homVertexEquiv M A r) from inf_le_left), Category.assoc, InfinityCat.fibre_ι_comp, comp_const]
  rw [← hc] at hL
  have hr : uncurry (linearFunctors p r r').ι ≫ r' =
      fst M (linearFunctors p r r' : SSet.{u}) ≫ r := by
    rw [← uncurry_natural_right, hL, uncurry_curry]
  refine range_le_fibre _ _ _ ?_
  rw [Category.assoc, reassoc_of% hr, whiskerRight_fst_assoc, InfinityCat.fibre_ι_comp, comp_const]

/-- The infinity-category of functors between the underlying infinity-categories of two tensored
infinity-categories: the target of the forgetful functor. -/
noncomputable abbrev underlyingFunctors : SSet.{u} :=
  (ihom (tensoredUnderlying p r : SSet.{u})).obj (tensoredUnderlying p r')

/-- The forgetful functor `θ` from the infinity-category of linear functors to that of functors
between the underlying infinity-categories: a family of linear functors is restricted to the
fibres over `[0]`.

See more: lurie-ha p.623 -/
noncomputable def linearFunctorsForget : (linearFunctors p r r' : SSet.{u}) ⟶
    underlyingFunctors p r r' :=
  curry (Subcomplex.lift _ (range_evalUnderlying_le p r r'))

/-- The infinity-category `LinFun^K_A(M, N)`: the full subcategory of the linear functors on
those whose functor of underlying infinity-categories carries the colimit cocones of the
diagrams with shape in `K` to colimit cocones.

For infinity-categories tensored over the operad `LM^⊗` of left modules it is equivalent to the
source's infinity-category of linear functors over `LM^⊗` that preserve these colimits
(`InfinityCat.exists_isEquivalence_linearFunctorsPreserving`).

See more: lurie-ha p.623
Convention: the shapes lie in the universe of M and N; that M and N have these colimits, assumed in the source, is not required: only colimits that exist are asked to be preserved. -/
noncomputable def linearFunctorsPreserving (K : Set SSet.{u}) : ((ihom M).obj N).Subcomplex :=
  linearFunctors p r r' ⊓
    fullSubcomplex ((ihom M).obj N)
      {x | ∃ h : IsLinearFunctor p r r' ((homVertexEquiv M N).symm x),
        ∀ S ∈ K, ∀ (d : S ⟶ tensoredUnderlying p r) (c : (SSet.coconeSpace d) _⦋0⦌),
          SSet.IsColimitCocone c → SSet.MapsToColimit h.underlying c}

end FurtherTheory
