import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.InfinityFoundations.LeftFibrationNerve
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# The ∞-category of left fibrations over a simplicial set

For a small simplicial set `S` the left fibrations over `S` with small fibres form a simplicial
category, the mapping complex from `X` to `Y` being the complex of maps over `S`.  Its homotopy
coherent nerve is the ∞-category `LFib(S)`.  Pullback along `f : T ⟶ S` is a simplicial functor,
so it gives a functor `LFib(S) ⟶ LFib(T)`.  A left fibration over a point is a Kan complex; this
identifies `LFib(Δ[0])` with the ∞-category of spaces, and composing with pullback along a
vertex gives the functor that takes a left fibration to its fibre.

## Main definitions

* `InfinityFoundations.leftFibrationPullback`: pullback of left fibrations along a map.
* `InfinityFoundations.pointLeftFibrationsToSpaces`: from `LFib(Δ[0])` to spaces.
* `InfinityFoundations.leftFibrationFibre`: the fibre at a vertex, as a functor to spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite Limits HomotopicalAlgebra SSet SSet.modelCategoryQuillen

namespace InfinityFoundations

section Pullback

variable {S T : SSet.{u}} (f : T ⟶ S)

/-- The simplices of `X × T` whose two images in `S` agree: the fibre product `X ×_S T`. -/
def fibreProduct (X : Over S) : (X.left ⊗ T).Subcomplex where
  obj n := {p | X.hom.app n p.1 = f.app n p.2}
  map {n m} θ p hp := by
    change X.hom.app m (X.left.map θ p.1) = f.app m (T.map θ p.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hp]

/-- The fibre product `X ×_S T`, over `T` by the second projection. -/
def pullbackOver (X : Over S) : Over T :=
  Over.mk ((fibreProduct f X).ι ≫ snd X.left T)

/-- A pullback of a left fibration is a left fibration. -/
theorem leftFibrations_pullbackOver {X : Over S} (hX : SSet.leftFibrations X.hom) :
    SSet.leftFibrations (pullbackOver f X).hom := by
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := hX i hi
  have hw : ∀ (n : SimplexCategoryᵒᵖ) (x : A.obj n), (a.app n x).1.2 = b.app n (i.app n x) :=
    fun n x ↦ show (a ≫ (fibreProduct f X).ι ≫ snd X.left T).app n x = (i ≫ b).app n x from
      ConcreteCategory.congr_hom (congr_app sq.w n) x
  have sq' : CommSq (a ≫ (fibreProduct f X).ι ≫ fst X.left T) i X.hom (b ≫ f) := ⟨by
    ext n x
    change X.hom.app n (a.app n x).1.1 = f.app n (b.app n (i.app n x))
    rw [← hw]
    exact (a.app n x).2⟩
  have hl : ∀ (n : SimplexCategoryᵒᵖ) (x : B.obj n),
      X.hom.app n (sq'.lift.app n x) = f.app n (b.app n x) :=
    fun n x ↦ ConcreteCategory.congr_hom (congr_app sq'.fac_right n) x
  have hr : ∀ (n : SimplexCategoryᵒᵖ) (x : A.obj n),
      sq'.lift.app n (i.app n x) = (a.app n x).1.1 :=
    fun n x ↦ ConcreteCategory.congr_hom (congr_app sq'.fac_left n) x
  refine ⟨⟨⟨Subfunctor.lift (lift sq'.lift b) ?_, ?_, ?_⟩⟩⟩
  · rintro n _ ⟨x, rfl⟩
    exact hl n x
  · ext n x
    exact Subtype.ext (Prod.ext (hr n x) (hw n x).symm)
  · ext n x
    rfl

/-- A simplex of maps over `S` from `X` to `Y`, pulled back to a simplex of maps over `T`. -/
def pullbackSHom (X Y : Over S) :
    SSet.overSHom X Y ⟶ SSet.overSHom (pullbackOver f X) (pullbackOver f Y) where
  app n := ↾fun σ ↦ ⟨{
      app := fun m θ ↦ ↾fun p ↦ ⟨((σ.1.app m θ) p.1.1, p.1.2),
        show Y.hom.app m (σ.1.app m θ p.1.1) = f.app m p.1.2 by
          have h : X.hom.app m p.1.1 = f.app m p.1.2 := p.2
          rw [← h]
          exact ConcreteCategory.congr_hom (σ.2 m θ) p.1.1⟩
      naturality := fun {m k} g θ ↦ by
        ext p
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact ConcreteCategory.congr_hom (σ.1.naturality g θ) p.1.1 },
    fun _ _ ↦ rfl⟩
  naturality _ _ _ := rfl

/-- Pullback along `f` as a simplicial functor between the categories of left fibrations. -/
def pullbackEnrichedFunctor : EnrichedFunctor SSet.{u} (SSet.LFib S) (SSet.LFib T) where
  obj X := ⟨pullbackOver f X.obj, leftFibrations_pullbackOver f X.property⟩
  map X Y := pullbackSHom f X.obj Y.obj
  map_id X := by
    ext n x
    rfl
  map_comp X Y Z := by
    ext n x
    rfl

/-- Pullback of left fibrations along `f : T ⟶ S`, as a functor of ∞-categories
`LFib(S) ⟶ LFib(T)`: a left fibration `X ⟶ S` goes to `X ×_S T ⟶ T`, and a simplex of maps over
`S` to its pullback.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.177.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 2.1.4.10 ; lurie-htt p.89;
Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815
Convention: on the left fibrations alone, the fibrant objects of the covariant model structures, where the sources take all simplicial sets over `S` and derive; the fibre product is the subcomplex of pairs of simplices with equal images in `S`. -/
noncomputable def leftFibrationPullback :
    leftFibrationCategory S ⟶ leftFibrationCategory T where
  app _ := ↾fun σ ↦ EnrichedFunctor.comp SSet σ (pullbackEnrichedFunctor f)
  naturality _ _ _ := rfl

end Pullback

/-- A left fibration over a point is a Kan complex. -/
theorem kanComplex_of_leftFibrations {X : Over (Δ[0] : SSet.{u})}
    (hX : SSet.leftFibrations X.hom) : SSet.KanComplex X.left := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) :=
    KanComplex.iff.2 fun n i φ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _,
      fun _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (isFibrant_iff_of_isTerminal X.hom stdSimplex.isTerminalObj₀).2
    hX.fibration_of_kanComplex

/-- The forgetful simplicial functor from left fibrations over a point to Kan complexes. -/
def pointEnrichedFunctor :
    EnrichedFunctor SSet.{u} (SSet.LFib (Δ[0] : SSet.{u}))
      (ObjectProperty.FullSubcategory (SSet.KanComplex : ObjectProperty SSet.{u})) where
  obj X := ⟨X.obj.left, kanComplex_of_leftFibrations X.property⟩
  map X Y := (SSet.overSHomFibre X.obj Y.obj).ι
  map_id X := by
    ext n x
    rfl
  map_comp X Y Z := by
    ext n x
    rfl

/-- The identification of the ∞-category of left fibrations over a point with the ∞-category of
spaces: a left fibration over `Δ[0]` is sent to its total space, a Kan complex.

See more: standard textbooks -/
noncomputable def pointLeftFibrationsToSpaces :
    leftFibrationCategory (Δ[0] : SSet.{u}) ⟶ SSet.infinityCategoryOfSpaces.{u} where
  app _ := ↾fun σ ↦ EnrichedFunctor.comp SSet σ pointEnrichedFunctor
  naturality _ _ _ := rfl

/-- The functor `LFib(S) ⟶ Spaces` that takes a left fibration to its fibre `X_s` at a vertex
`s`: pullback along `s : Δ[0] ⟶ S`, read as a space.

See more: lurie-htt p.86 -/
noncomputable def leftFibrationFibre {S : SSet.{u}} (s : S _⦋0⦌) :
    leftFibrationCategory S ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  leftFibrationPullback (SSet.const s : Δ[0] ⟶ S) ≫ pointLeftFibrationsToSpaces

end InfinityFoundations
