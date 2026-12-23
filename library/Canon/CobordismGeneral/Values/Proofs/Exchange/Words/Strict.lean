import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents
import Canon.CobordismGeneral.Values.Proofs.Exchange.Words.Windows

/-!
# Points over edges with the objects as vertices

The ends of the edges of the line form a Kan fibration, so a point of the fibre over two objects,
an edge with paths from its ends to them, moves along these paths to an edge between the two
objects themselves. Two points back and forth therefore give word points, up to components.

## Main results

* `CobordismGeneral.Exchange.exists_strict_hoPullback`: moving along the paths.
* `CobordismGeneral.Exchange.exists_strictPoint_edge`: edges between given objects.
* `CobordismGeneral.Exchange.exists_wordPoints`: **word points of two 1-morphisms.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

noncomputable section

namespace CobordismGeneral.Exchange

/-- The larger of two points of the interval, the companion of `HigherCat.intervalMin`. -/
def intervalMax : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app l := ↾fun st : (Δ[1] : SSet.{0}).obj l × (Δ[1] : SSet.{0}).obj l =>
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => max ((SSet.stdSimplex.objEquiv st.1).toOrderHom i)
          ((SSet.stdSimplex.objEquiv st.2).toOrderHom i),
        fun _ _ h => max_le_max ((SSet.stdSimplex.objEquiv st.1).toOrderHom.monotone h)
          ((SSet.stdSimplex.objEquiv st.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- From the start of the interval the larger is the other point. -/
theorem incl_zero_intervalMax : pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ intervalMax = 𝟙 _ := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact max_eq_right (Fin.zero_le _)

/-- At the end of the interval the larger is the end. -/
theorem incl_one_intervalMax :
    pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ intervalMax =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex 1 := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact max_eq_left (Fin.le_last _)

/-- With the other point at the start the larger is the point. -/
theorem whiskerLeft_zero_intervalMax :
    ((Δ[1] : SSet.{0}) ◁ intervalVertex 0) ≫ intervalMax = fst _ _ := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact max_eq_left (Fin.zero_le _)

/-- With the other point at the end the larger is the end. -/
theorem whiskerLeft_one_intervalMax :
    ((Δ[1] : SSet.{0}) ◁ intervalVertex 1) ≫ intervalMax = snd _ _ ≫ intervalVertex 1 := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact max_eq_right (Fin.le_last _)

/-- **Moving along the paths.** When paths lift along a map, every point of its homotopy fibre is
in the component of a point with a constant path. -/
theorem exists_strict_hoPullback {X Z : SSet.{0}} (f : X ⟶ Z) (g : (Δ[0] : SSet.{0}) ⟶ Z)
    (hlift : ∀ (x : Δ[0] ⟶ X) (γ : Δ[1] ⟶ Z), intervalVertex 0 ≫ γ = x ≫ f →
      ∃ G : Δ[1] ⟶ X, intervalVertex 0 ≫ G = x ∧ G ≫ f = γ)
    (u : Δ[0] ⟶ hoPullback f g) :
    ∃ (x : Δ[0] ⟶ X) (h : x ≫ f = 𝟙 Δ[0] ≫ g),
      SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift h)) = SSet.π₀.mk (SSet.yonedaEquiv u) := by
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (u ≫ hoPullback.path f g)
  have h₀ : intervalVertex 0 ≫ γ = (u ≫ hoPullback.fst f g) ≫ f := by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc, Category.assoc, hoPullback.condition₀]
  have h₁ : intervalVertex 1 ≫ γ = g := by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (u ≫ hoPullback.snd f g) (𝟙 _), Category.id_comp]
  obtain ⟨G, hG₀, hG⟩ := hlift _ γ h₀
  have hx : (intervalVertex 1 ≫ G) ≫ f = 𝟙 Δ[0] ≫ g := by
    rw [Category.assoc, hG, h₁, Category.id_comp]
  refine ⟨intervalVertex 1 ≫ G, hx, ?_⟩
  let E : Δ[1] ⟶ hoPullback f g := hoPullback.mk G (SSet.stdSimplex.isTerminalObj₀.from _)
    (curry (intervalMax ≫ γ))
    (by rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc, incl_zero_intervalMax,
      Category.id_comp, hG])
    (by rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc, incl_one_intervalMax,
      Category.assoc, h₁])
  have e₀ : intervalVertex 0 ≫ E = u := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, hG₀]
    · rw [Category.assoc, hoPullback.mk_path, ← hγ, pathSpace.ofHom, ← curry_natural_left,
        ← Category.assoc, whiskerLeft_zero_intervalMax]
  have e₁ : intervalVertex 1 ≫ E = hoPullback.lift hx := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, hoPullback.lift_fst]
    · rw [Category.assoc, hoPullback.mk_path, hoPullback.lift_path, ← curry_natural_left,
        ← Category.assoc, whiskerLeft_one_intervalMax, Category.assoc, h₁, pathSpace.const,
        ← Category.assoc (intervalVertex 1 ≫ G) f, hx, ← curry_natural_left, Category.id_comp,
        whiskerLeft_snd]
  exact (SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv E)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]; exact
      congrArg SSet.yonedaEquiv e₀)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]; exact
      congrArg SSet.yonedaEquiv e₁))).symm

variable {X : NUpleSimplicialSpace.{0} 3}

/-- **Paths of ends lift.** Paths from the two ends of an edge of the line move the edge. -/
theorem exists_lift_ends (hF : Canon.IsInjectivelyFibrant X)
    (z : Δ[0] ⟶ (line X).obj (op ⦋1⦌)) (γ : Fin 2 → (Δ[1] ⟶ (line X).obj (op ⦋0⦌)))
    (hγ : ∀ v : Fin 2, intervalVertex 0 ≫ γ v =
      z ≫ (line X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op) :
    ∃ G : Δ[1] ⟶ (line X).obj (op ⦋1⦌), intervalVertex 0 ≫ G = z ∧
      ∀ v : Fin 2, G ≫ (line X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op = γ v := by
  have hfib := Canon.SimplicialSpace.fibration_ends (isInjectivelyFibrant_line hF)
  have d₀ : SimplicialObject.δ (line X) (1 : Fin 2) =
      (line X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    rw [SimplicialObject.δ, SimplexCategory.δ_one_eq_const]
  have d₁ : SimplicialObject.δ (line X) (0 : Fin 2) =
      (line X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
  rw [d₀, d₁] at hfib
  obtain ⟨G, hG₀, hG⟩ := Canon.exists_lift_edgeHom _ z (1 : Fin 2) (lift (γ 0) (γ 1)) (by
    rw [SSet.stdSimplex.δ_one_eq_const, comp_lift, comp_lift]
    exact congrArg₂ lift (hγ 0) (hγ 1))
  refine ⟨G, by rw [← hG₀, SSet.stdSimplex.δ_one_eq_const], Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have e := congrArg (· ≫ fst _ _) hG
    simp only [Category.assoc, lift_fst] at e
    exact e
  · have e := congrArg (· ≫ snd _ _) hG
    simp only [Category.assoc, lift_snd] at e
    exact e

/-- **Edges between given objects.** A point of the fibre over two objects is in the component of
an edge between them. -/
theorem exists_strictPoint_edge (hF : Canon.IsInjectivelyFibrant X)
    {x y : Objects (tripleCells X)}
    (u : levelPoint ((chainFibre (tripleCells X)).obj (edgeShape x y)) 0) :
    ∃ (z : linePoint X 1)
      (h : HasVertices (W := tripleCells X) (p := op ⦋0⦌) (q := op ⦋0⦌) (edgeShape x y) z),
      SSet.π₀.mk (strictPoint (W := tripleCells X) (c := edgeShape x y) (p := op ⦋0⦌)
        (q := op ⦋0⦌) z h) =
        SSet.π₀.mk u := by
  let f := ((objectLeg (tripleCells X) (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
  let g := ((pointRows (chainPoint (edgeShape x y))).app (op ⦋0⦌)).app (op ⦋0⦌)
  obtain ⟨z, hz, hπ⟩ := exists_strict_hoPullback f g (fun z γ hγ => by
    obtain ⟨G, hG₀, hG⟩ := exists_lift_ends hF z (fun v => γ ≫ vertexPower.π (op ⦋1⦌) _ v)
      fun v => ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hγ)).trans
        ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v)))
    exact ⟨G, hG₀, vertexPower.hom_ext fun v => ((Category.assoc _ _ _).trans
      (congrArg (G ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).trans (hG v)⟩)
    (SSet.yonedaEquiv.symm u)
  have hz' := congrArg SSet.yonedaEquiv hz
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hz'
  refine ⟨SSet.yonedaEquiv z, hz', ?_⟩
  refine (congrArg SSet.π₀.mk ?_).trans (hπ.trans (congrArg _ (Equiv.apply_symm_apply _ u)))
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (Equiv.symm_apply_apply _ z) rfl)

/-- **Word points of two 1-morphisms.** Points of the fibres over two objects back and forth
give points over all chains of words, those over single letters in the components of these. -/
theorem exists_wordPoints (hF : Canon.IsInjectivelyFibrant X)
    (hS : IsNUpleSegal X)
    (mark : Bool → Objects (tripleCells X))
    (a : ∀ s, levelPoint ((chainFibre (tripleCells X)).obj (edgeShape (mark s) (mark (!s)))) 0) :
    ∃ T : WordPoints (tripleCells X) mark, ∀ (s : Bool) (h : IsAlternating s (!s) 1),
      SSet.π₀.mk (mapPoint ((chainFibre (tripleCells X)).map (WordPoints.oneShape 1 h))
        (T.point (oneWord 1 h))) = SSet.π₀.mk (a s) := by
  choose e he hπ using fun s => exists_strictPoint_edge hF (a s)
  obtain ⟨T, hT⟩ := exists_wordPoints_of_edges hF hS mark e he
  exact ⟨T, fun s h => (congrArg SSet.π₀.mk (hT s h)).trans (hπ s)⟩

end CobordismGeneral.Exchange
