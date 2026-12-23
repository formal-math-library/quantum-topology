import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairModel
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# Marks of pinned points and triangles over degenerate edges

Points of a pinned space in one path component have the same marks.  An edge of a pinned space
whose underlying edge is degenerate up to paths and whose two marks agree is the short side of a
triangle with degenerate long side: over a degenerate simplex only the marks and the paths to
them vary, and these may be repeated.

## Main results

* `HigherCat.Bridge.marksOf_eq_of_π₀_eq`, `marksOf_markedPoint`
* `HigherCat.Bridge.exists_triangle_of_isFreeDegenerate`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

/-- A point built from the components of another followed by maps goes to the image of that
point when the maps agree. -/
theorem hoPullback.mk_comp_map {K A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : SSet.{u}} {f : A₁ ⟶ C₁}
    {g : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂} {f₃ : A₃ ⟶ C₃} {g₃ : B₃ ⟶ C₃}
    {φ : K ⟶ hoPullback f g} {a : K ⟶ A₂} {Rb : B₁ ⟶ B₂} {Rc : C₁ ⟶ C₂}
    {h₀ : a ≫ f₂ = (φ ≫ hoPullback.path f g ≫ (ihom Δ[1]).map Rc) ≫ pathSpace.ev C₂ 0}
    {h₁ : (φ ≫ hoPullback.snd f g ≫ Rb) ≫ g₂ =
      (φ ≫ hoPullback.path f g ≫ (ihom Δ[1]).map Rc) ≫ pathSpace.ev C₂ 1}
    {α₁ : A₁ ⟶ A₃} {β₁ : B₁ ⟶ B₃} {γ₁ : C₁ ⟶ C₃} {p₁ : f ≫ γ₁ = α₁ ≫ f₃}
    {q₁ : g ≫ γ₁ = β₁ ≫ g₃} {α₂ : A₂ ⟶ A₃} {β₂ : B₂ ⟶ B₃} {γ₂ : C₂ ⟶ C₃}
    {p₂ : f₂ ≫ γ₂ = α₂ ≫ f₃} {q₂ : g₂ ≫ γ₂ = β₂ ≫ g₃}
    (ha : a ≫ α₂ = φ ≫ hoPullback.fst f g ≫ α₁) (hb : Rb ≫ β₂ = β₁) (hc : Rc ≫ γ₂ = γ₁) :
    hoPullback.mk a (φ ≫ hoPullback.snd f g ≫ Rb)
        (φ ≫ hoPullback.path f g ≫ (ihom Δ[1]).map Rc) h₀ h₁ ≫
      hoPullback.map α₂ β₂ γ₂ p₂ q₂ = φ ≫ hoPullback.map α₁ β₁ γ₁ p₁ q₁ := by
  subst hb hc
  refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [ha]

/-- Points in one path component have the same marks. -/
theorem marksOf_eq_of_π₀_eq {a : ℕ} {x x' : levelPoint (pinned W) a}
    (e : SSet.π₀.mk x = SSet.π₀.mk x') : marksOf x = marksOf x' := by
  funext v
  have : SSet.KanComplex (discrete.obj (levelPoint W 0)) := discrete_kanComplex _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (discrete.obj (levelPoint W 0))
    (x := marksOf x v) (y := marksOf x' v)
    (π₀_mk_app_eq ((((marksLeg W).app (op ⦋a⦌)).app (op ⦋0⦌)) ≫
      vertexPower.π (op ⦋a⦌) (discrete.obj (levelPoint W 0)) v) e)
  exact γ.src_eq.symm.trans γ.tgt_eq

/-- The marked point is marked by its point. -/
theorem marksOf_markedPoint (y : levelPoint W 0) : marksOf (markedPoint y) = fun _ => y :=
  (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.lift_snd _)).trans (SSet.yonedaEquiv_const _))

/-- A point of level `(0, 0)` of a pinned space has the path component of the marked point on its
mark. -/
theorem π₀_eq_markedPoint (hW : ∀ a, IsSegalSpace (W.obj a))
    (hW' : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)) (x : levelPoint (pinned W) 0) :
    SSet.π₀.mk x = SSet.π₀.mk (markedPoint (marksOf x 0)) :=
  (isMarked_pinned hW hW').π₀_eq_of_mark_eq
    (congrFun (marksOf_markedPoint (marksOf x 0)) (0 : Fin 1)).symm

/-- An edge of a pinned space with one repeated mark and degenerate underlying edge has a
triangle with degenerate long side. -/
theorem exists_triangle_of_isFreeDegenerate (hW : ∀ a, IsSegalSpace (W.obj a))
    (hW' : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)) (e : levelPoint (pinned W) 1)
    (y : levelPoint W 0) (hm : ∀ v, marksOf e v = y)
    (hd : IsFreeDegenerate (mapPoint (pinnedι W) e)) :
    ∃ t : levelPoint (pinned W) 2, SSet.π₀.mk (edgeOf (pinned W) t 0 1) = SSet.π₀.mk e ∧
      SSet.π₀.mk (edgeOf (pinned W) t 0 2) = SSet.π₀.mk (pointSimplex 1 (markedPoint y)) := by
  obtain ⟨z, hz⟩ := hd
  let a₁ : SimplexCategoryᵒᵖ := op ⦋1⦌
  let a₂ : SimplexCategoryᵒᵖ := op ⦋2⦌
  let b₀ : SimplexCategoryᵒᵖ := op ⦋0⦌
  have := (hW a₁).kanComplex_obj b₀
  have := (hW (op ⦋0⦌)).kanComplex_obj b₀
  have := discrete_kanComplex.{u} (levelPoint W 0)
  have : SSet.KanComplex (((vertexRows (W _⦋0⦌)).obj a₁).obj b₀) :=
    kanComplex_vertexPower a₁ ((W _⦋0⦌).obj b₀)
  let f := ((vertexLeg W).app a₁).app b₀
  let g := ((markLeg W).app a₁).app b₀
  have : SSet.KanComplex (((vertexRows (discreteSpace (levelPoint W 0))).obj a₁).obj b₀) :=
    kanComplex_vertexPower a₁ (discrete.obj (levelPoint W 0))
  have : Fibration (hoPullback.fst f g) := fibration_hoPullback_fst f g
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq ((W.obj a₁).obj b₀) hz
  -- an edge in the path component with degenerate underlying edge
  obtain ⟨Γ, hΓ₁, hΓ⟩ := InfinityCat.exists_edge_of_fibration (hoPullback.fst f g) e γ.edge
    γ.src_eq
  let e' : levelPoint (pinned W) 1 := ((hoPullback f g).δ 0 Γ)
  have he : SSet.π₀.mk e' = SSet.π₀.mk e :=
    (SSet.π₀.sound (SSet.Edge.mk (X := hoPullback f g) Γ hΓ₁ rfl)).symm
  have hι : (hoPullback.fst f g).app _ e' = pointSimplex 1 z := by
    refine (ConcreteCategory.congr_hom ((hoPullback.fst f g).naturality
      (SimplexCategory.δ (0 : Fin 2)).op) Γ).trans ?_
    exact (congrArg (((W.obj a₁).obj b₀).δ 0) hΓ).trans γ.tgt_eq
  -- the triangle
  let f₂ := ((vertexLeg W).app a₂).app b₀
  let g₂ := ((markLeg W).app a₂).app b₀
  let φ : Δ[0] ⟶ hoPullback f g := SSet.yonedaEquiv.symm e'
  let r : Fin 3 → Fin 2 := ![0, 1, 0]
  let R := fun K : SSet.{u} => vertexPower.lift a₂ fun v => vertexPower.π a₁ K (r v)
  have hf : ∀ v : Fin 2, φ ≫ hoPullback.fst f g ≫ f ≫ vertexPower.π a₁ _ v = SSet.const z := by
    intro v
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, hι]
    exact (levelMap_pointSimplex (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) z).trans
      (IsBasedFibre.pointSimplex_zero z)
  let T : Δ[0] ⟶ hoPullback f₂ g₂ := hoPullback.mk (SSet.const (pointSimplex 2 z))
    (φ ≫ hoPullback.snd f g ≫ R (discrete.obj (levelPoint W 0)))
    (φ ≫ hoPullback.path f g ≫ (ihom Δ[1]).map (R ((W _⦋0⦌).obj b₀)))
    (by
      rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← hoPullback.condition₀_assoc]
      refine vertexPower.hom_ext fun v => ?_
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, vertexPower.lift_π, hf,
        SSet.const_comp]
      exact congrArg SSet.const ((levelMap_pointSimplex (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) z).trans
        (IsBasedFibre.pointSimplex_zero z)))
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, pathSpace.map_ev,
        ← hoPullback.condition₁_assoc]
      rfl)
  let t : levelPoint (pinned W) 2 := SSet.yonedaEquiv T
  -- its sides
  have side : ∀ θ : ⦋1⦌ ⟶ ⦋2⦌, levelMap θ t = SSet.yonedaEquiv
      (T ≫ ((pinned W).map θ.op).app b₀) :=
    fun θ => (SSet.yonedaEquiv_comp _ _).symm
  have key : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (ψ : ⦋1⦌ ⟶ ⦋1⦌), (∀ v, r (θ.toOrderHom v) = ψ.toOrderHom v) →
      levelMap θ t = levelMap ψ e' := by
    intro θ ψ h
    have hR : ∀ K : SSet.{u}, R K ≫ (vertexPower.map θ.op).app K = (vertexPower.map ψ.op).app K :=
      fun K => vertexPower.hom_ext fun v => congrArg (vertexPower.π a₁ K) (h v)
    refine (side θ).trans (Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (levelMap ψ) (Equiv.apply_symm_apply SSet.yonedaEquiv e'))))
    have ha : SSet.const (pointSimplex 2 z) ≫ (W.map θ.op).app b₀ =
        φ ≫ hoPullback.fst f g ≫ (W.map ψ.op).app b₀ := by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact ((levelMap_pointSimplex θ z).trans (levelMap_pointSimplex ψ z).symm).trans
        (congrArg (levelMap ψ) hι).symm
    exact congrArg SSet.yonedaEquiv (hoPullback.mk_comp_map
      (p₁ := (congrArg (fun t => t.app b₀) ((vertexLeg W).naturality ψ.op)).symm)
      (q₁ := (congrArg (fun t => t.app b₀) ((markLeg W).naturality ψ.op)).symm)
      (p₂ := (congrArg (fun t => t.app b₀) ((vertexLeg W).naturality θ.op)).symm)
      (q₂ := (congrArg (fun t => t.app b₀) ((markLeg W).naturality θ.op)).symm)
      ha (hR _) (hR _))
  refine ⟨t, ?_, ?_⟩
  · exact (congrArg SSet.π₀.mk ((key _ (𝟙 _) (by decide)).trans (by simp [levelMap]))).trans he
  · refine (congrArg SSet.π₀.mk ((key _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (by decide)).trans
        (IsPinned.levelMap_levelMap rfl e').symm)).trans ?_
    refine IsMarked.π₀_levelMap_eq _ ((π₀_eq_markedPoint hW hW' _).trans ?_)
    rw [marksOf_levelMap, marksOf_eq_of_π₀_eq he, hm]

end HigherCat.Bridge
