import Canon.Bridge.Proofs.InfinityCat.FreeSections.SimplexFree
import Canon.Lemmas.CategoryTheory.Triangulated.ResolutionTower
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Resolution towers of coCartesian sections over the semisimplices

For a coCartesian fibration over a category that the semisimplices fill up, with finitely cocomplete
fibres and right exact associated functors, let the homotopy category of all sections be
triangulated with exact values.  Then every coCartesian section has a tower resolving it by free
sections, and the values at the semisimplices are jointly conservative.

## Main results

* `InfinityCat.FreeSections.isIso_of_isIso_values`: the values are jointly conservative.
* `InfinityCat.FreeSections.exists_resolutionTower`: the tower.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat.FreeSections

variable {C : Type u} [Category.{0} C] {X : SSet.{u}} {p : X ⟶ nerve C} [InnerFibration p]

/-- **The values at objects that exhaust `C` are jointly conservative.** -/
theorem isIso_of_isIso_values {J : Type*} (c : J → C) (hc : Function.Surjective c)
    {A B : ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory} (f : A ⟶ B)
    (h : ∀ j, IsIso ((mapHo (value p Set.univ (c j))).map f)) : IsIso f := by
  obtain ⟨A, rfl⟩ := HomotopyCategory.mk_surjective A
  obtain ⟨B, rfl⟩ := HomotopyCategory.mk_surjective B
  have := quasicategory_fullSections_of_quasicategory (q := p) (u := 𝟙 (nerve C))
    (P := (Set.univ : Set (((ihom (nerve C)).obj X) _⦋0⦌)))
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  refine (isInvertibleEdge_iff_isIso_homMk e).1
    ((isInvertibleEdge_iff_edge e).1 (isInvertibleEdge_fullSections e fun k => ?_))
  obtain ⟨d, rfl⟩ : ∃ d, nerveEquiv.symm d = k := ⟨_, nerveEquiv.symm_apply_apply k⟩
  obtain ⟨j, rfl⟩ := hc d
  have := quasicategory_fibre p (nerveEquiv.symm (c j))
  exact (isInvertibleEdge_iff_edge _).2 <| (isInvertibleEdge_iff_isIso_homMk _).2
    ((congrArg IsIso (Truncated.mapHomotopyCategory_homMk _ e.toTruncated)).mp (h j))

variable (Δ : SemiSimplexCategory ⥤ C) [Δ.Full] [Δ.Faithful]
  [∀ d, Preadditive ((truncation 2).obj
    (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory]
  [∀ d, HasZeroObject ((truncation 2).obj
    (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory]
  [∀ d, HasShift ((truncation 2).obj
    (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory ℤ]
  [∀ d (n : ℤ), (shiftFunctor ((truncation 2).obj
    (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory n).Additive]
  [∀ d, Pretriangulated ((truncation 2).obj
    (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory]
  [Preadditive ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory]
  [HasZeroObject ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory]
  [HasShift ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory ℤ]
  [∀ n : ℤ, (shiftFunctor
    ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory n).Additive]
  [Pretriangulated ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory]
  [IsTriangulated ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory]
  [∀ d, (mapHo (value p Set.univ d)).CommShift ℤ]
  [∀ d, (mapHo (value p Set.univ d)).IsTriangulated]

/-- **Resolution towers of coCartesian sections** by free sections at the semisimplices. -/
theorem exists_resolutionTower
    (hfin : ∀ (n : ℕ) d, Finite (Δ.obj ⦋n⦌ₛ ⟶ d))
    (hp : IsCoCartesianFibration p)
    (hfib : ∀ d, SSet.HasFiniteColimits (fibre p (nerveEquiv.symm d) : SSet.{u}))
    (hex : ∀ {d e : C} (φ : d ⟶ e)
      {G : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm e)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G → SSet.IsRightExact G)
    {x : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌}
    (hx : ∀ {d e : C} (θ : d ⟶ e),
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm x.1).app _ (nerve.edgeMk θ).edge)) :
    ∃ (L : ℕ → ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory)
      (η : ∀ n, (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk x) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (L n))
      (hη : ∀ n M, Function.Bijective
        fun g : L n ⟶ M => η n ≫ (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).map g)
      (h : ((valueArrows p Set.univ).simplexTransport (isFibreModel_fibreι p)
        (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) Δ hη).IsFree L η),
      (∀ n, h.d (n + 1) ≫ h.d n = 0) ∧
        Nonempty (ResolutionTower (fun n : ℕ => mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ)))
          L (HomotopyCategory.mk x) h.d h.e) := by
  obtain ⟨L, η, hη, h⟩ := exists_simplexTransport_isFree Δ hfin hp hfib hex hx
  exact ⟨L, η, hη, h, h.d_comp_d, h.isLevelwiseResolution.nonempty_resolutionTower⟩

end InfinityCat.FreeSections
