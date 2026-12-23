/-
Rows moved along a path of simplices over a given path of pinned edges.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowMoves

/-!
# Rows moved over a path of pinned edges

Let a path of simplices join two pinned simplices with the same marks, and let a path of pinned
edges lie over its restriction to an edge and join the restrictions of the pins.  When at every
other vertex the moved pins have the arrows of the pins at the end, the two rows are joined by
invertible cells whose cell on that edge is the cell of the given path, and on every edge the
cells lie over the path of simplices.

## Main results

* `HigherCat.Bridge.exists_eq_pinFamily`: paths of pinned simplices are families of pins.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily.exists_ofPinnedSide`: **the cells.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {N a : SimplexCategoryᵒᵖ}

/-- **A path of pinned simplices is the family of its pins**, with the marks of its start. -/
theorem exists_eq_pinFamily (Γ : Δ[1] ⟶ ((pinned Y).obj N).obj a) {z : ((Y.obj N).obj a) _⦋0⦌}
    (Q : VertexPaths z) (h₀ : intervalVertex 0 ≫ Γ = SSet.const (pinPoint Q)) :
    ∃ P : VertexPathFamily (Γ ≫ ((pinnedι Y).app N).app a),
      P.mark = Q.mark ∧ pinFamily P = Γ := by
  let s : Δ[1] ⟶ (vertexPower.obj N).obj (discrete.obj (levelPoint Y 0)) :=
    Γ ≫ hoPullback.snd _ _
  let p : Fin (N.unop.len + 1) → (Δ[1] ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj a) := fun v =>
    MonoidalClosed.uncurry (Γ ≫ hoPullback.path _ _) ≫ vertexPower.π N _ v
  have hs : ∀ v, s ≫ vertexPower.π N _ v =
      (SSet.const (Q.mark v) : _ ⟶ discrete.obj (levelPoint Y 0)) := fun v => by
    have e : intervalVertex 0 ≫ s ≫ vertexPower.π N _ v =
        (SSet.const (Q.mark v) : _ ⟶ discrete.obj (levelPoint Y 0)) := by
      have h := congrArg (fun t => t ≫ hoPullback.snd _ _ ≫ vertexPower.π N _ v)
        (h₀.trans (eq_const_yonedaEquiv (pinHom Q)).symm)
      refine Eq.trans (by simp only [s]; rfl) (h.trans ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans rfl
    exact discrete_hom_ext fun x => by
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
      refine (discrete_app_edge (s ≫ vertexPower.π N _ v)
        ((stdSimplex_nonempty_edge_iff (0 : Fin 2) i).2 (Fin.zero_le _)).some).symm.trans ?_
      exact congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) e
  have hvert : ∀ (i : Fin 2) v, pathSpace.incl Δ[1] i ≫ p v =
      Γ ≫ (hoPullback.path _ _ ≫ pathSpace.ev _ i) ≫ vertexPower.π N _ v := fun i v =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ vertexPower.π N _ v)
      ((pathSpace.comp_ev _ i).symm.trans (Category.assoc _ _ _)))).trans (Category.assoc _ _ _)
  refine ⟨⟨Q.mark, p, fun v => (hvert 0 v).trans ?_, fun v => (hvert 1 v).trans ?_⟩, rfl, ?_⟩
  · exact (congrArg (fun t => Γ ≫ t ≫ _) (hoPullback.condition₀ _ _).symm).trans rfl
  · refine (congrArg (fun t => Γ ≫ t ≫ _) (hoPullback.condition₁ _ _).symm).trans ?_
    change s ≫ ((markLeg Y).app N).app a ≫ vertexPower.π N _ v = _
    rw [show ((markLeg Y).app N).app a ≫ vertexPower.π N _ v =
        vertexPower.π N _ v ≫ (pointsMap (Y _⦋0⦌)).app a from rfl]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hs v)).trans
      ((SSet.const_comp _ _).trans ?_))
    exact congrArg SSet.const (congrArg (((Y _⦋0⦌).map _).app (op ⦋0⦌))
      (discreteVertexMap_app_zero id (Q.mark v)))
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp only [pinFamily, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
    · rfl
    · refine vertexPower.hom_ext fun v => ?_
      exact (hs v).symm
    · refine MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_curry _).trans ?_)
      exact vertexPower.hom_ext fun v => vertexPower.lift_π p v

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  [SSet.KanComplex ((Y _⦋0⦌).obj (op ⦋0⦌))] {h : IsMarked (pinnedMark Y)} {N : ℕ}
  {z z' : levelPoint Y N}

/-- **Rows over a path of pinned edges.** See the module's doc. -/
theorem exists_ofPinnedSide (hY : IsSegalSpace (Y _⦋1⦌))
    (γ : Δ[1] ⟶ (Y _⦋N⦌).obj (op ⦋0⦌)) (h₀ : intervalVertex 0 ≫ γ = SSet.const z)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const z')
    (Q : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z)
    (Q' : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z') (hm : Q.mark = Q'.mark)
    {p q : Fin (N + 1)} (hpq : p < q) (Γ : Δ[1] ⟶ ((pinned Y).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (hΓ : Γ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
      γ ≫ (Y.map (SimplexCategory.mkHom (twoChain hpq.le)).op).app (op ⦋0⦌))
    (g₀ : intervalVertex 0 ≫ Γ = SSet.const ((ofPoint (W := pinned Y) (N := N)
      (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) Q)).edge hpq.le))
    (g₁ : intervalVertex 1 ≫ Γ = SSet.const ((ofPoint (W := pinned Y) (N := N)
      (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) Q')).edge hpq.le))
    (hp : ∀ v, v ≠ p → v ≠ q →
      pathArrow ((movePins γ h₀ h₁ Q).path v) = pathArrow (Q'.path v)) :
    ∃ m : CellFamily h (ofPoint (N := N) (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) Q))
        (ofPoint (N := N) (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) Q')),
      (∀ {v w : Fin (N + 1)} (hvw : v ≤ w), IsIso (m.at_ hvw)) ∧
      HoPoint.arrow (hZ := h.isPinned.segal 1) (m.at_ hpq.le) =
        (pathArrow Γ).map (constMap _) ∧
      ∀ {v w : Fin (N + 1)} (hvw : v ≤ w),
        pinnedImage (Y := Y) (hZ := h.isPinned.segal 1) (m.at_ hvw) =
          (pathArrow (γ ≫ (Y.map (SimplexCategory.mkHom (twoChain hvw)).op).app (op ⦋0⦌))).map
            (constMap _) := by
  classical
  let θ : ⦋1⦌ ⟶ ⦋N⦌ := SimplexCategory.mkHom (twoChain hpq.le)
  let face : ∀ {x : levelPoint Y N} (P : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) x),
      VertexPaths (N := op ⦋1⦌) (a := op ⦋0⦌) (levelMap θ x) := fun {x} P =>
    { mark := fun v => P.mark (θ.toOrderHom v)
      path := fun v => P.path (θ.toOrderHom v)
      path_start := fun v => (P.path_start _).trans (congrArg SSet.const
        (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) x) (Y.map_comp θ.op
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)))
      path_end := fun v => P.path_end _ }
  have hface : ∀ {x : levelPoint Y N} (P : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) x),
      (ofPoint (W := pinned Y) (N := N) (pinPoint (N := op ⦋N⦌) (a := op ⦋0⦌) P)).edge hpq.le =
        pinPoint (face P) := fun P =>
    levelMap_pinPoint θ.op P (face P) rfl (fun _ => rfl) fun _ => rfl
  obtain ⟨PΓ, hPm, hPΓ⟩ := exists_eq_pinFamily Γ (face Q) (g₀.trans (congrArg SSet.const (hface Q)))
  have hk₀ := whiskerLeft_comp_path_of_pinFamily PΓ (intervalVertex 0) (face Q)
    ((congrArg (intervalVertex 0 ≫ ·) hPΓ).trans (g₀.trans (congrArg SSet.const (hface Q))))
  have hk₁ := whiskerLeft_comp_path_of_pinFamily PΓ (intervalVertex 1) (face Q')
    ((congrArg (intervalVertex 1 ≫ ·) hPΓ).trans (g₁.trans (congrArg SSet.const (hface Q'))))
  -- the squares at the vertices
  let F : Fin (N + 1) → (Δ[1] ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)) := fun v =>
    if v = p then PΓ.path 0 else if v = q then PΓ.path 1 else (moveFamily γ h₀ Q).path v
  have hF₀ : F p = PΓ.path 0 := if_pos rfl
  have hF₁ : F q = PΓ.path 1 := (if_neg hpq.ne').trans (if_pos rfl)
  let R : VertexPathFamily (N := op ⦋N⦌) (a := op ⦋0⦌) γ :=
    { mark := Q.mark
      path := F
      path_start := fun v => by
        dsimp only [F]
        split_ifs with hv hv'
        · subst hv
          exact (PΓ.path_start 0).trans ((congrArg (· ≫ _) hΓ).trans
            (comp_levelMap_vertexPath γ θ 0))
        · subst hv'
          exact (PΓ.path_start 1).trans ((congrArg (· ≫ _) hΓ).trans
            (comp_levelMap_vertexPath γ θ 1))
        · exact (moveFamily γ h₀ Q).path_start v
      path_end := fun v => by
        dsimp only [F]
        split_ifs with hv hv'
        · subst hv
          exact (PΓ.path_end 0).trans (congrArg (fun t => SSet.const (degeneratePoint _ (t 0))) hPm)
        · subst hv'
          exact (PΓ.path_end 1).trans (congrArg (fun t => SSet.const (degeneratePoint _ (t 1))) hPm)
        · exact (moveFamily γ h₀ Q).path_end v }
  -- the pins at the end
  let Qm : VertexPaths (N := op ⦋N⦌) (a := op ⦋0⦌) z' :=
    { mark := Q.mark
      path := fun v => if v = p ∨ v = q then Q'.path v else (movePins γ h₀ h₁ Q).path v
      path_start := fun v => by
        split_ifs
        exacts [Q'.path_start v, (movePins γ h₀ h₁ Q).path_start v]
      path_end := fun v => by
        split_ifs
        exacts [(Q'.path_end v).trans (congrArg (fun t => SSet.const (degeneratePoint _ (t v)))
          hm.symm), (movePins γ h₀ h₁ Q).path_end v] }
  have r₀ : intervalVertex 0 ≫ pinFamily R = SSet.const (pinPoint Q) := by
    refine const_comp_pinFamily R _ Q h₀ rfl fun v => ?_
    change _ ≫ F v = _
    dsimp only [F]
    split_ifs with hv hv'
    · subst hv
      exact hk₀ 0
    · subst hv'
      exact hk₀ 1
    · exact (vertexFiller_spec _ _ (path_start_eq_vertexPath γ h₀ Q v) (Q.path_end v)).2.2
  have r₁ : intervalVertex 1 ≫ pinFamily R = SSet.const (pinPoint Qm) := by
    refine const_comp_pinFamily R _ Qm h₁ rfl fun v => ?_
    change _ ≫ F v = fst _ _ ≫ ite _ _ _
    by_cases hv : v = p
    · subst hv
      rw [if_pos (Or.inl rfl), hF₀]
      exact hk₁ 0
    by_cases hv' : v = q
    · subst hv'
      rw [if_pos (Or.inr rfl), hF₁]
      exact hk₁ 1
    rw [if_neg (by simp [hv, hv']), show F v = (moveFamily γ h₀ Q).path v from
      (if_neg hv).trans (if_neg hv')]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (moveFamily γ h₀ Q).path v) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [intervalVertex, SSet.comp_const]
  have hR : pinFamily R ≫ ((pinned Y).map θ.op).app (op ⦋0⦌) = Γ := by
    refine Eq.trans ?_ hPΓ
    refine pinFamily_levelMap θ.op R PΓ hΓ.symm (fun v => (congrFun hPm v).symm) fun v => ?_
    fin_cases v
    exacts [hF₀, hF₁]
  -- the pins at the end have the arrows of the moved ones
  obtain ⟨g, hgι, k₀, k₁, hgθ⟩ := exists_pinsPath Qm Q' hm fun v => by
    change pathArrow (ite _ _ _) = _
    split_ifs with hv
    · rfl
    · exact hp v (fun e => hv (Or.inl e)) fun e => hv (Or.inr e)
  refine ⟨(ofPath (pinFamily R) r₀ r₁).comp (ofPath g k₀ k₁), fun hvw => ?_, ?_, fun {v w} hvw => ?_⟩
  · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_at_ofPath _ r₀ r₁ hvw)
      (isIso_at_ofPath g k₀ k₁ hvw)
  · have hg : g ≫ ((pinned Y).map θ.op).app (op ⦋0⦌) = SSet.const _ :=
      hgθ θ.op fun v => by
        change ite _ _ _ = _
        fin_cases v
        exacts [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    have key : ∀ {x y w : HoPoint (h.isPinned.segal 1)} (α : Δ[1] ⟶ _) (β : Δ[1] ⟶ _)
        (c : ((pinned Y).obj (op ⦋1⦌)).obj (op ⦋0⦌) _⦋0⦌) (a₀ : pathEnd α 0 = x.point)
        (a₁ : pathEnd α 1 = y.point) (b₀ : pathEnd β 0 = y.point) (b₁ : pathEnd β 1 = w.point),
        β = SSet.const c →
        HoPoint.arrow (HoPoint.pathCell α a₀ a₁ ≫ HoPoint.pathCell β b₀ b₁) =
          (pathArrow α).map (constMap _) := by
      intro x y w α β c a₀ a₁ b₀ b₁ hβ
      subst hβ
      obtain rfl : y = w := by
        have e₀ := b₀
        rw [show pathEnd (SSet.const c : Δ[1] ⟶ _) 0 = c from
          pathEnd_eq_of_comp_eq (SSet.comp_const _ _)] at e₀
        have e₁ := b₁
        rw [show pathEnd (SSet.const c : Δ[1] ⟶ _) 1 = c from
          pathEnd_eq_of_comp_eq (SSet.comp_const _ _)] at e₁
        exact congrArg HoPoint.mk (e₀.symm.trans e₁)
      rw [HoPoint.pathCell_eq_eqToHom rfl rfl, eqToHom_refl, Category.comp_id,
        HoPoint.arrow_pathCell]
    refine Eq.trans ?_ (congrArg (fun t => (pathArrow t).map (constMap _)) hR)
    exact key (y := ⟨(ofPoint (W := pinned Y) (N := N) (pinPoint Qm)).edge hpq.le⟩) _ _ _
      (pathEnd_comp_of_eq _ r₀) (pathEnd_comp_of_eq _ r₁) (pathEnd_comp_of_eq _ k₀)
      (pathEnd_comp_of_eq _ k₁) hg
  · have e : ∀ (k : Δ[1] ⟶ ((pinned Y).obj (op ⦋N⦌)).obj (op ⦋0⦌))
        {x y : levelPoint (pinned Y) N} (u₀ : intervalVertex 0 ≫ k = SSet.const x)
        (u₁ : intervalVertex 1 ≫ k = SSet.const y),
        pinnedImage (Y := Y) ((ofPath (h := h) k u₀ u₁).at_ hvw) =
          (pathArrow ((k ≫ ((pinnedι Y).app (op ⦋N⦌)).app (op ⦋0⦌)) ≫
            (Y.map (SimplexCategory.mkHom (twoChain hvw)).op).app (op ⦋0⦌))).map (constMap _) := by
      intro k x y u₀ u₁
      dsimp only [pinnedImage]
      refine (congrArg (HoArrow.map _) (HoPoint.arrow_pathCell _ (pathEnd_comp_of_eq _ u₀)
        (pathEnd_comp_of_eq _ u₁))).trans ?_
      rw [HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
      refine congrArg (fun t => (pathArrow t).map (constMap _)) ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (k ≫ ·) (congrArg (fun t => t.app (op ⦋0⦌))
        ((pinnedι Y).naturality (SimplexCategory.mkHom (twoChain hvw)).op))
    refine pinnedImage_comp_eq hY ((ofPath (h := h) (pinFamily R) r₀ r₁).at_ hvw)
      ((ofPath (h := h) g k₀ k₁).at_ hvw) (e _ r₀ r₁) (e g k₀ k₁) ?_
    rw [hgι, SSet.const_comp, pathArrow_const, show pinFamily R ≫ ((pinnedι Y).app (op ⦋N⦌)).app
      (op ⦋0⦌) = γ from hoPullback.mk_fst _ _ _ _ _]
    refine Eq.subst (motive := fun t => HoArrow.IsComposite _ t _) ?_ (hY.composite_id _)
    rw [HoArrow.map_id_arrow, HoArrow.tgt_map]
    refine congrArg (fun t => HoArrow.id ((((constMap (Y _⦋1⦌)).app (op ⦋0⦌))).app (op ⦋0⦌) t)) ?_
    exact pathEnd_comp_of_eq _ h₁

end FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily
