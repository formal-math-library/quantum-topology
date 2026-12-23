import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Lemmas.CategoryTheory.Triangulated.SimplexTransportOfArrows
import Canon.Lemmas.InfinityCat.FiniteColimit
import Canon.Lemmas.InfinityCat.FreeSections.FreeObject
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors

/-!
# Free resolutions of coCartesian sections over the semisimplices

Let `p` be a coCartesian fibration over the nerve of a category `C` whose fibres have finite
colimits and whose associated functors are right exact, and let `Δ` be a fully faithful functor
from the semisimplices to `C` with finite sets of arrows out of its values.  Then every coCartesian
section `x` has, at every semisimplex, a section free on its value there, and these are free for the
transport of the maps out of the values of `x`.

## Main results

* `InfinityCat.FreeSections.exists_free_of_isRightExact`: free sections.
* `InfinityCat.FreeSections.exists_simplexTransport_isFree`: free objects for the transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat.FreeSections

open SectionKan

variable {C : Type u} [Category.{0} C] (c : C)

/-- An object of the part at time `0` is determined by its arrow. -/
theorem injective_under₀Arrow (b : PointStage c) : Function.Injective
    fun k : Under₀ c b => eqToHom (k.left.obj.mem k.left.property).symm ≫ k.hom.1 := by
  rintro ⟨a, ⟨⟨⟩⟩, h⟩ ⟨a', ⟨⟨⟩⟩, h'⟩ hk
  obtain rfl := eq_bottomPoint c a
  obtain rfl := eq_bottomPoint c a'
  obtain rfl : h = h' := Stage.hom_ext
    ((Category.id_comp _).symm.trans (hk.trans (Category.id_comp _)))
  rfl

/-- With finitely many arrows out of `c` into an object, the part at time `0` over it is
finite. -/
theorem finite_nerve_under₀ [∀ d, Finite (c ⟶ d)] (b : PointStage c) :
    (nerve (Under₀ c b)).Finite := by
  have : Finite (Under₀ c b) := Finite.of_injective _ (injective_under₀Arrow c b)
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Under₀ c b)
  exact finite_nerve_of_rank (N := N) (fun k => (e k).castSucc)
    ((Fin.castSucc_injective _).comp e.injective) fun f => (eq_of_under₀Hom c f ▸ le_rfl)

variable {X : SSet.{u}} {p : X ⟶ nerve C} [InnerFibration p]

/-- **Free sections exist** when the fibres have finite colimits and the associated functors are
right exact. -/
theorem exists_free_of_isRightExact [∀ d, Finite (c ⟶ d)]
    (hp : IsCoCartesianFibration p)
    (hfib : ∀ d, SSet.HasFiniteColimits (fibre p (nerveEquiv.symm d) : SSet.{u}))
    (hex : ∀ {d e : C} (φ : d ⟶ e)
      {G : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm e)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G → SSet.IsRightExact G)
    (x : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌) :
    ∃ (L : ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory)
      (η : (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x) ⟶
        (mapHo (value p Set.univ c)).obj L),
      (∀ M, Function.Bijective fun g : L ⟶ M => η ≫ (mapHo (value p Set.univ c)).map g) ∧
      ∀ (d : C) (Y : ((truncation 2).obj
          (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory)
        (k : (c ⟶ d) → ((fibreι p c).obj
          ((mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x)) ⟶ (fibreι p d).obj Y)),
        (∀ θ, (indexFunctor p).IsHomLift θ (k θ)) →
          ∃! b : (mapHo (value p Set.univ d)).obj L ⟶ Y, ∀ θ,
            (fibreι p c).map η ≫ ((valueArrows p Set.univ).arrow θ).app L ≫
              (fibreι p d).map b = k θ :=
  exists_free c hp (fun b _ d₁ hd₁ => by
    have := finite_nerve_under₀ c b
    have : Quasicategory (fibre p (nerveEquiv.symm b.obj) : SSet.{u}) := quasicategory_fibre p _
    refine NerveCone.exists_isColimitOver_fibre hp (fun {t} φ G hG => ?_)
      (hasColimitsOfShape_of_hasFiniteColimits (hfib _) _) d₁ hd₁
    have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
    exact fun h y hy => (isRightExact_iff_isColimitCocone G).1 (hex φ hG) _ h y hy) x

omit c in
/-- **Free objects for the transport of a coCartesian section over the semisimplices.** -/
theorem exists_simplexTransport_isFree (Δ : SemiSimplexCategory ⥤ C) [Δ.Full] [Δ.Faithful]
    (hfin : ∀ (n : ℕ) d, Finite (Δ.obj ⦋n⦌ₛ ⟶ d))
    (hp : IsCoCartesianFibration p)
    (hfib : ∀ d, SSet.HasFiniteColimits (fibre p (nerveEquiv.symm d) : SSet.{u}))
    (hex : ∀ {d e : C} (φ : d ⟶ e)
      {G : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm e)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G → SSet.IsRightExact G)
    [∀ d, Preadditive ((truncation 2).obj
      (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory]
    [Preadditive ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory]
    [∀ d, (mapHo (value p Set.univ d)).Additive]
    {x : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌}
    (hx : ∀ {d e : C} (θ : d ⟶ e),
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm x.1).app _ (nerve.edgeMk θ).edge)) :
    ∃ (L : ℕ → ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory)
      (η : ∀ n, (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk x) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (L n))
      (hη : ∀ n M, Function.Bijective
        fun g : L n ⟶ M => η n ≫ (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).map g),
      ((valueArrows p Set.univ).simplexTransport (isFibreModel_fibreι p)
        (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) Δ hη).IsFree L η := by
  have h : ∀ n : ℕ, _ := fun n =>
    haveI := hfin n
    exists_free_of_isRightExact (Δ.obj ⦋n⦌ₛ) hp hfib hex x
  choose L η hη hsum using h
  exact ⟨L, η, hη, (valueArrows p Set.univ).simplexTransport_isFree (isFibreModel_fibreι p) _ Δ hη
    fun n m Y k hk => hsum n _ Y k hk⟩

end InfinityCat.FreeSections
