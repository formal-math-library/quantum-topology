import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits at the entries of a presentably left-tensored infinity-category

In the fibre over `[m]` of a presentably left-tensored infinity-category, a cone over one object
of the monoidal part whose marked last entry is a colimit cocone is a colimit cocone at every
entry `j`: the functor to `[0]` at `j` factors through the action along the map `[1] → [m]` with
values `j` and `m` (Lurie, *Higher algebra*, Corollary 4.2.3.5).

## Main results

* `InfinityCat.IsLeftTensored.exists_isActionFunctor`: actions exist.
* `InfinityCat.IsLeftTensored.exists_entry_action`
* `InfinityCat.IsPresentablyLeftTensored.isColimitCocone_entry`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Functors associated to the two sides of a triangle of the simplex category compose to one
associated to the third side. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_comp_edgeOf {q : M ⟶ NDelta.{u} 1}
    (hq : IsCoCartesianFibration q) {a b c : SimplexCategory} {φ : a ⟶ b} {ψ : b ⟶ c}
    {χ : a ⟶ c} (hχ : φ ≫ ψ = χ)
    {F : (fibre q (NDelta.pt fun _ => c) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => b)}
    {G : (fibre q (NDelta.pt fun _ => b) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => a)}
    {H : (fibre q (NDelta.pt fun _ => c) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => a)}
    (hF : IsAssociatedFunctor q (NDelta.edgeOf ψ) F)
    (hG : IsAssociatedFunctor q (NDelta.edgeOf φ) G)
    (hH : IsAssociatedFunctor q (NDelta.edgeOf χ) H) : AreNaturallyEquivalent (F ≫ G) H := by
  subst hχ
  have := hq.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  exact areNaturallyEquivalent_of_areEquivalentMaps
    (IsAssociatedFunctor.areEquivalentMaps_comp (D := (DeltaN.{u} 1)ᵒᵖ) hq hF hG hH)

/-- A left-tensored infinity-category has an action functor. -/
theorem IsLeftTensored.exists_isActionFunctor (h : IsLeftTensored p r) :
    ∃ T, IsActionFunctor p r T := by
  obtain ⟨F, hF, hE⟩ := h.segal 1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨D, hD⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨-, -, g, ⟨u', hu'⟩, -⟩ := hE
  refine ⟨g ≫ D, F, D, ?_, hD, ?_⟩
  · convert hF using 2
    exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => NDelta.edgeOf.{u} f)
      (SimplexCategory.Hom.ext (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
  · have e := AreNaturallyEquivalent.comp_right ⟨u', hu'⟩ D
    rw [Category.id_comp, Category.assoc] at e
    exact e

/-- The functor to the marked entry `0` of the fibre over `[1]` in terms of the action. -/
theorem IsActionFunctor.exists_entry
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      (tensoredUnderlying p r : SSet.{u})} (hT : IsActionFunctor p r T) :
    ∃ F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r,
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) F ∧
        IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) D ∧
          AreNaturallyEquivalent D
            (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T) := by
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  refine ⟨F, D, ?_, ?_, hDT⟩
  · convert hF using 2
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i; rfl))
  · convert hD using 2
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i; rfl))

/-- **The functor to the entry `j` factors through the action**: at a cone over one object of
the monoidal part it takes the underlying cone through the action with that object fixed. -/
theorem IsLeftTensored.exists_entry_action (hlt : IsLeftTensored p r) {L : SSet.{u}} {m : ℕ}
    (j : Fin (m + 1))
    {t : (fibre p (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌}
    {h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u})}
    {x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hr : h ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌) = SSet.const t)
    (hxt : (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌)).app _ x = t)
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F)
    {G : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hG : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) G) :
    ∃ T, IsActionFunctor p r T ∧
      ∃ a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌,
        ∀ (Y : SSet.{u}) [Quasicategory Y] (Φ : (tensoredUnderlying p r : SSet.{u}) ⟶ Y),
          IsColimitCocone ((h ≫ F) ≫
              (lift (SSet.const a) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T) ≫ Φ)
            (((lift (SSet.const a) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T) ≫ Φ).app _
              (F.app _ x)) →
          IsColimitCocone (h ≫ G ≫ Φ) ((G ≫ Φ).app _ x) := by
  have hq := hlt.isCoCartesianFibration
  have hp := hlt.isDeltaMonoidal.isCoCartesianFibration
  have := hq.1
  have := hp.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨T, hTa⟩ := hlt.exists_isActionFunctor
  obtain ⟨F₁, D, hF₁, hD, hDT⟩ := hTa.exists_entry
  let ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
    SimplexCategory.mkHom ⟨fun i => if i = 0 then j else Fin.last m, fun a b hab => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.le_last _
      · exact absurd (le_antisymm (hab.trans hb.le) (Fin.zero_le _)) ha
      · exact le_rfl⟩
  obtain ⟨P, hP⟩ := hq.exists_isAssociatedFunctor (NDelta.edgeOf.{u} ψ)
  obtain ⟨Q, hQ⟩ := hp.exists_isAssociatedFunctor (NDelta.edgeOf.{u} ψ)
  have hz : AreNaturallyEquivalent (P ≫ D) G :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp_edgeOf hq
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
      hP hD hG
  have ho : AreNaturallyEquivalent (P ≫ F₁) F :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp_edgeOf hq
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
      hP hF₁ hF
  have hr' : AreNaturallyEquivalent
      (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌) ≫ Q)
      (P ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) :=
    IsAssociatedFunctor.areNaturallyEquivalent_fibreMap (D := (DeltaN.{u} 1)ᵒᵖ) hp r rfl
      hlt.isCoCartesianEdge_map hP hQ
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) := inferInstance
  -- through the action
  have hPD : AreNaturallyEquivalent (P ≫ D)
      (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌) ≫ Q) F ≫ T) := by
    have e₁ := hDT.comp_left P
    have e₂ : P ≫ lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F₁ ≫ T =
        lift (P ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (P ≫ F₁) ≫ T :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) (comp_lift P _ _))
    exact (e₂ ▸ e₁).trans_of_quasicategory
      ((Operators.areNaturallyEquivalent_lift hr'.symm_of_quasicategory ho).comp_right T)
  refine ⟨T, hTa, Q.app _ t, fun Y _ Φ hΦ => ?_⟩
  refine (isColimitCocone_comp_iff_of_areNaturallyEquivalent (hz.comp_right Φ) hx).1 ?_
  refine (isColimitCocone_comp_iff_of_areNaturallyEquivalent (hPD.comp_right Φ) hx).2 ?_
  have e : h ≫ lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌) ≫ Q) F =
      (h ≫ F) ≫ lift (SSet.const (Q.app _ t)) (𝟙 (tensoredUnderlying p r : SSet.{u})) := by
    rw [comp_lift, comp_lift, Category.comp_id, reassoc_of% hr, SSet.const_comp, SSet.comp_const]
  refine Eq.mpr (congrArg₂ IsColimitCocone ?_ ?_) hΦ
  · exact ((congrArg (h ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ T ≫ Φ) e).trans
        ((Category.assoc _ _ _).trans (congrArg ((h ≫ F) ≫ ·) (Category.assoc _ _ _).symm)))
  · refine congrArg (fun z => Φ.app _ (T.app _ z)) (Prod.ext ?_ rfl)
    exact (congrArg (Q.app _) hxt).trans
      (const_app_vertex (X := (tensoredUnderlying p r : SSet.{u})) (Q.app _ t) (F.app _ x)).symm

/-- **A colimit at the marked last entry is one at every entry**, the action preserving colimits
in the marked variable. -/
theorem IsPresentablyLeftTensored.isColimitCocone_entry (hM : IsPresentablyLeftTensored.{w} p r)
    {L : SSet.{u}} (hKs : ∀ n, Small.{w} (L.obj n)) {m : ℕ} (j : Fin (m + 1))
    {t : (fibre p (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌}
    {h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u})}
    {x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hr : h ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌) = SSet.const t)
    (hxt : (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋m⦌)).app _ x = t)
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F)
    (hh : IsColimitCocone (h ≫ F) (F.app _ x))
    {G : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hG : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) G) :
    IsColimitCocone (h ≫ G) (G.app _ x) := by
  obtain ⟨hlt, ⟨_, -⟩, hT⟩ := hM
  obtain ⟨T, hTa, a, he⟩ := hlt.exists_entry_action j hx hr hxt hF hG
  simpa using he _ (𝟙 _) (by
    simpa using (preservesSmallColimits_iff _).1 ((hT T hTa).2 a) L hKs _ _ hh)

end InfinityCat
