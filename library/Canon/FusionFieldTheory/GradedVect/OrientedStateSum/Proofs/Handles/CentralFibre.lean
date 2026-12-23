/-
Invertible cells of pinned edges over one cell differ by central cells at the two marks.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CentralSlide
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ExactPaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PinnedPaths
import Canon.FusionFieldTheory.Proofs.Boundary.EdgeLoops

/-!
# The cells over one cell

A pinned edge is an edge with paths from its two vertices to marks.  In a space with complete rows
an invertible cell of pinned edges which lies over the identity is, up to homotopy, a loop of
pins over the still edge, and such a loop is a loop at the first vertex followed by one at the
second.  Read in a degenerate triangle these are the actions of endomorphisms of the identities
of the two marks, so two invertible cells over one cell differ by such actions.

## Main results

* `FusionFieldTheory.Handles.exists_slide_of_pinnedImage_eq`: **cells over one cell.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen CategoryTheory.Bicategory

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {z : levelPoint Y 1}
  (Q : VertexPaths (N := op ⦋1⦌) (a := op ⦋0⦌) z)

/-- The edge with given pins. -/
abbrev pinEdge : levelPoint (pinned Y) 1 := pinPoint (Y := Y) (N := op ⦋1⦌) (a := op ⦋0⦌) Q

/-- A square is a loop of the pin of a vertex: it stands still at the vertex and at the mark and
starts and ends at the pin. -/
structure IsPinLoop (u : Fin 2) (r : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)) :
    Prop where
  start : pathSpace.incl Δ[1] 0 ≫ r = SSet.const (vertexOf z u)
  finish : pathSpace.incl Δ[1] 1 ≫ r = SSet.const (degeneratePoint _ (Q.mark u))
  ends : ∀ i, Δ[1] ◁ intervalVertex i ≫ r = fst _ _ ≫ Q.path u

/-- The loop which stands still. -/
theorem IsPinLoop.still (u : Fin 2) : IsPinLoop Q u (fst _ _ ≫ Q.path u) where
  start := incl_fst_comp 0 _ (Q.path_start u)
  finish := incl_fst_comp 1 _ (Q.path_end u)
  ends i := by rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

variable {Q} {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋1⦌)
  {r : Fin (m + 1) → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}

variable (Q) in
/-- The pins of the vertices of a face. -/
def facePins : VertexPaths (N := op ⦋m⦌) (a := op ⦋0⦌) (levelMap θ z) where
  mark v := Q.mark (θ.toOrderHom v)
  path v := Q.path (θ.toOrderHom v)
  path_start v := (Q.path_start _).trans (congrArg SSet.const
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) (Y.map_comp θ.op
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op)))
  path_end _ := Q.path_end _

/-- The face of the pinned edge is the face with these pins. -/
theorem levelMap_pinPoint_facePins :
    levelMap θ (pinEdge Q) = pinPoint (facePins Q θ) :=
  levelMap_pinPoint θ.op Q (facePins Q θ) rfl (fun _ => rfl) fun _ => rfl

/-- The loop of pinned simplices over the still face, from loops of the pins of its vertices. -/
def pinLoop (hr : ∀ v, IsPinLoop Q (θ.toOrderHom v) (r v)) :
    Δ[1] ⟶ ((pinned Y).obj (op ⦋m⦌)).obj (op ⦋0⦌) :=
  pinFamily (y := SSet.const (levelMap θ z))
    { mark := (facePins Q θ).mark
      path := r
      path_start := fun v => (hr v).start.trans (((SSet.const_comp _ _).trans (congrArg SSet.const
        (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) (Y.map_comp θ.op
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op)).symm)).symm)
      path_end := fun v => (hr v).finish }

variable {θ} (hr : ∀ v, IsPinLoop Q (θ.toOrderHom v) (r v))

/-- It starts and ends at the face. -/
theorem intervalVertex_comp_pinLoop (i : Fin 2) :
    intervalVertex i ≫ pinLoop θ hr = SSet.const (levelMap θ (pinEdge Q)) :=
  (const_comp_pinFamily _ _ (facePins Q θ) (SSet.comp_const _ _) rfl
    fun v => (hr v).ends i).trans (congrArg SSet.const (levelMap_pinPoint_facePins θ).symm)

/-- The ends of the loop. -/
theorem pathEnd_pinLoop (i : Fin 2) : pathEnd (pinLoop θ hr) i = levelMap θ (pinEdge Q) :=
  (congrArg SSet.yonedaEquiv (intervalVertex_comp_pinLoop hr i)).trans (SSet.yonedaEquiv_const _)

/-- Its faces are the loops of their vertices. -/
theorem pinLoop_face {l : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {ψ : ⦋l⦌ ⟶ ⦋1⦌} (e : φ ≫ θ = ψ)
    {r' : Fin (l + 1) → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}
    (hr' : ∀ v, IsPinLoop Q (ψ.toOrderHom v) (r' v)) (he : ∀ v, r (φ.toOrderHom v) = r' v) :
    pinLoop θ hr ≫ ((pinned Y).map φ.op).app (op ⦋0⦌) = pinLoop ψ hr' := by
  subst e
  refine pinFamily_levelMap φ.op _ _ ?_ (fun _ => rfl) he
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact IsPinned.levelMap_levelMap rfl z

/-- Loops which stand still give the constant loop. -/
theorem pinLoop_eq_const (he : ∀ v, r v = fst _ _ ≫ Q.path (θ.toOrderHom v)) :
    pinLoop θ hr = SSet.const (levelMap θ (pinEdge Q)) :=
  (pinFamily_eq_const _ (facePins Q θ) rfl rfl he).trans
    (congrArg SSet.const (levelMap_pinPoint_facePins θ).symm)

/-- A pinned point is given by its point, marks and paths. -/
theorem exists_eq_pinPoint {N a : SimplexCategoryᵒᵖ} (e : (((pinned Y).obj N).obj a) _⦋0⦌) :
    ∃ P : VertexPaths ((((pinnedι Y).app N).app a).app (op ⦋0⦌) e), pinPoint P = e := by
  let f : Δ[0] ⟶ ((pinned Y).obj N).obj a := SSet.const e
  let s : Δ[0] ⟶ (vertexPower.obj N).obj (discrete.obj (levelPoint Y 0)) :=
    f ≫ hoPullback.snd _ _
  let M : Fin (N.unop.len + 1) → levelPoint Y 0 := fun v =>
    (SSet.yonedaEquiv (s ≫ vertexPower.π N (discrete.obj (levelPoint Y 0)) v) :
      (discrete.obj (levelPoint Y 0)) _⦋0⦌)
  have hM : ∀ v, s ≫ vertexPower.π N (discrete.obj (levelPoint Y 0)) v =
      (SSet.const (M v) : _ ⟶ discrete.obj (levelPoint Y 0)) := fun v => eq_const_yonedaEquiv _
  let p : Fin (N.unop.len + 1) → (Δ[1] ⟶ (Y _⦋0⦌).obj a) := fun v =>
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry (f ≫ hoPullback.path _ _) ≫ vertexPower.π N _ v
  have hp : ∀ i v, intervalVertex i ≫ p v =
      f ≫ (hoPullback.path _ _ ≫ pathSpace.ev _ i) ≫ vertexPower.π N _ v := fun i v => by
    have hi : intervalVertex i ≫ lift (𝟙 (Δ[1] : SSet.{0}))
        (SSet.stdSimplex.isTerminalObj₀.from _) = pathSpace.incl Δ[0] i := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [pathSpace.incl, intervalVertex]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pathSpace.comp_ev _ _).symm).trans ?_)
    exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
  refine ⟨⟨M, p, fun v => (hp 0 v).trans ?_, fun v => (hp 1 v).trans ?_⟩, ?_⟩
  · refine (congrArg (fun t => f ≫ t ≫ _) (hoPullback.condition₀ _ _).symm).trans ?_
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    rfl
  · refine (congrArg (fun t => f ≫ t ≫ _) (hoPullback.condition₁ _ _).symm).trans ?_
    change s ≫ ((markLeg Y).app N).app a ≫ vertexPower.π N _ v = _
    rw [show ((markLeg Y).app N).app a ≫ vertexPower.π N _ v =
        vertexPower.π N _ v ≫ (pointsMap (Y _⦋0⦌)).app a from rfl]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hM v)).trans
      ((SSet.const_comp _ _).trans ?_))
    exact congrArg SSet.const (congrArg (((Y _⦋0⦌).map _).app (op ⦋0⦌))
      (discreteVertexMap_app_zero id (M v)))
  · refine Eq.trans (congrArg SSet.yonedaEquiv (?_ : pinHom _ = f)) (SSet.yonedaEquiv_const _)
    refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp only [pinHom, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
    · exact (SSet.const_comp _ _).symm
    · refine vertexPower.hom_ext fun v => ?_
      exact (hM v).symm
    · refine MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_curry _).trans ?_)
      refine vertexPower.hom_ext fun v => ?_
      have hid : fst (Δ[1] : SSet.{0}) Δ[0] ≫
          lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) = 𝟙 _ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, vertexPower.lift_π]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hid).trans (Category.id_comp _))

end HigherCat.Bridge

namespace FusionFieldTheory.Handles

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {h : IsMarked (pinnedMark Y)}
  {z : levelPoint Y 1} {Q : VertexPaths (N := op ⦋1⦌) (a := op ⦋0⦌) z}

/-- The cell of a loop of pins of the face. -/
abbrev loopCell (h : IsMarked (pinnedMark Y)) {m : ℕ} {θ : ⦋m⦌ ⟶ ⦋1⦌}
    {r : Fin (m + 1) → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}
    (hr : ∀ v, IsPinLoop Q (θ.toOrderHom v) (r v)) :
    h.isPinned.Cell (levelMap θ (pinEdge Q)) (levelMap θ (pinEdge Q)) :=
  HoPoint.pathCell (Z := (pinned Y).obj (op ⦋m⦌)) (hZ := h.isPinned.segal m)
    (p := ⟨levelMap θ (pinEdge Q)⟩)
    (q := ⟨levelMap θ (pinEdge Q)⟩) (pinLoop θ hr) (pathEnd_pinLoop hr 0) (pathEnd_pinLoop hr 1)

/-- The cell of a face of a loop. -/
theorem face_loopCell {m l : ℕ} {θ : ⦋m⦌ ⟶ ⦋1⦌}
    {r : Fin (m + 1) → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}
    (hr : ∀ v, IsPinLoop Q (θ.toOrderHom v) (r v)) (φ : ⦋l⦌ ⟶ ⦋m⦌) {ψ : ⦋l⦌ ⟶ ⦋1⦌}
    (e : φ ≫ θ = ψ) {r' : Fin (l + 1) → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}
    (hr' : ∀ v, IsPinLoop Q (ψ.toOrderHom v) (r' v)) (he : ∀ v, r (φ.toOrderHom v) = r' v)
    (hx : levelMap φ (levelMap θ (pinEdge Q)) = levelMap ψ (pinEdge Q)) :
    h.isPinned.face φ hx hx (loopCell h hr) = loopCell h hr' :=
  face_pathCell h.isPinned φ hx hx (pinLoop_face hr φ e hr' he) _ _ _ _

/-- The cell of loops which stand still. -/
theorem loopCell_eq_id {m : ℕ} {θ : ⦋m⦌ ⟶ ⦋1⦌}
    {r : Fin (m + 1) → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}
    (hr : ∀ v, IsPinLoop Q (θ.toOrderHom v) (r v))
    (he : ∀ v, r v = fst _ _ ≫ Q.path (θ.toOrderHom v)) : loopCell h hr = 𝟙 _ :=
  (HoPoint.pathCell_eq_eqToHom (pinLoop_eq_const hr he) rfl _ _).trans (eqToHom_refl _ _)

/-- The operator of the first side of an edge. -/
abbrev sideMap (i j : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left

/-- Loops at the two vertices of an edge. -/
theorem isPinLoop_edge {i j : Fin 2} (hij : i ≤ j) {r₀ r₁ : _} (h₀ : IsPinLoop Q i r₀)
    (h₁ : IsPinLoop Q j r₁) :
    ∀ v, IsPinLoop Q ((sideMap i j).toOrderHom v) (![r₀, r₁] v) :=
  Fin.forall_fin_two.2 ⟨h₀, (show IsPinLoop Q (i ⊔ j) r₁ by rwa [sup_of_le_right hij])⟩

/-- **A loop at one vertex in a degenerate triangle.** -/
theorem paste_loopCell {r : Fin 3 → ((Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))}
    {i j k : Fin 2} (hij : i ≤ j) (hjk : j ≤ k) (h₀ : IsPinLoop Q i (r 0))
    (h₁ : IsPinLoop Q j (r 1)) (h₂ : IsPinLoop Q k (r 2)) :
    paste (W := pinned Y) h.isPinned (ω := pinEdge Q) (ω' := pinEdge Q) hij hjk hij hjk
        (loopCell h (isPinLoop_edge hij h₀ h₁)) (loopCell h (isPinLoop_edge hjk h₁ h₂)) =
      loopCell h (isPinLoop_edge (hij.trans hjk) h₀ h₂) := by
  let θ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left
  have h1 : i ⊔ j = j := sup_of_le_right hij
  have h2 : i ⊔ j ⊔ k = k := by rw [h1, sup_of_le_right hjk]
  have hr : ∀ v, IsPinLoop Q (θ.toOrderHom v) (r v) := by
    intro v
    fin_cases v
    · exact h₀
    · exact (show θ.toOrderHom 1 = j from h1) ▸ h₁
    · exact (show θ.toOrderHom 2 = k from h2) ▸ h₂
  have e : ∀ (d : Fin 3) {a b : Fin 2} (hab : a ≤ b),
      θ.toOrderHom ((SimplexCategory.δ d).toOrderHom 0) = a →
      θ.toOrderHom ((SimplexCategory.δ d).toOrderHom 1) = b →
      SimplexCategory.δ d ≫ θ = sideMap a b := fun d a b hab ha hb => by
    ext q
    fin_cases q
    exacts [congrArg Fin.val ha, congrArg Fin.val (hb.trans (sup_of_le_right hab).symm)]
  have c₂ := face_loopCell (h := h) hr (SimplexCategory.δ (2 : Fin 3)) (e 2 hij rfl h1)
    (isPinLoop_edge hij h₀ h₁) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (IsPinned.levelMap_δ_two (W := pinned Y) (pinEdge Q) i j k)
  have c₀ := face_loopCell (h := h) hr (SimplexCategory.δ (0 : Fin 3)) (e 0 hjk h1 h2)
    (isPinLoop_edge hjk h₁ h₂) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (IsPinned.levelMap_δ_zero (W := pinned Y) (pinEdge Q) hij hjk)
  have c₁ := face_loopCell (h := h) hr (SimplexCategory.δ (1 : Fin 3))
    (e 1 (hij.trans hjk) rfl h2) (isPinLoop_edge (hij.trans hjk) h₀ h₂)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (IsPinned.levelMap_δ_one (W := pinned Y) (pinEdge Q) hij hjk)
  exact (paste_eq_face h.isPinned (loopCell h hr) c₂ c₀).trans c₁

variable {r₀ r₁ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)}

/-- **Loops at both vertices are those at one followed by those at the other.** -/
theorem loopCell_split (h₀ : IsPinLoop Q 0 r₀) (h₁ : IsPinLoop Q 1 r₁) :
    loopCell h (isPinLoop_edge (by decide : (0 : Fin 2) ≤ 1) h₀ (IsPinLoop.still Q 1)) ≫
        loopCell h (isPinLoop_edge (by decide) (IsPinLoop.still Q 0) h₁) =
      loopCell h (isPinLoop_edge (by decide) h₀ h₁) := by
  let θ := sideMap 0 1
  let r : Fin 2 → ((Δ[1] : SSet.{0}) ⊗ Δ[2] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)) :=
    ![Δ[1] ◁ SSet.stdSimplex.σ (1 : Fin 2) ≫ r₀, Δ[1] ◁ SSet.stdSimplex.σ (0 : Fin 2) ≫ r₁]
  let T : VertexPathFamily (N := op ⦋1⦌) (a := op ⦋0⦌)
      (SSet.const (levelMap θ z) : Δ[2] ⟶ (Y.obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    { mark := (facePins Q θ).mark
      path := r
      path_start := fun v => by
        have hv : ∀ (s : (Δ[2] : SSet.{0}) ⟶ Δ[1]) (p : Δ[1] ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌))
            (x : ((Y _⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌), pathSpace.incl Δ[1] 0 ≫ p = SSet.const x →
            pathSpace.incl Δ[2] 0 ≫ Δ[1] ◁ s ≫ p = SSet.const x := fun s p x hp => by
          rw [reassoc_of% (NUpleSimplicialSpace.incl_comp_whiskerLeft s 0), hp, SSet.comp_const]
        refine Eq.trans ?_ ((SSet.const_comp _ _).trans (congrArg SSet.const
          (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) (Y.map_comp θ.op
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm)).symm
        fin_cases v
        exacts [hv _ _ _ h₀.start, hv _ _ _ h₁.start]
      path_end := fun v => by
        fin_cases v <;>
          (change pathSpace.incl Δ[2] 1 ≫ Δ[1] ◁ _ ≫ _ = _
           rw [reassoc_of% NUpleSimplicialSpace.incl_comp_whiskerLeft])
        exacts [(congrArg (_ ≫ ·) h₀.finish).trans (SSet.comp_const _ _),
          (congrArg (_ ≫ ·) h₁.finish).trans (SSet.comp_const _ _)] }
  have hside : ∀ (d : Fin 3) {a b : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)}
      (hab : ∀ v, IsPinLoop Q (θ.toOrderHom v) (![a, b] v)),
      Δ[1] ◁ (SSet.stdSimplex.δ d ≫ SSet.stdSimplex.σ (1 : Fin 2)) ≫ r₀ = a →
      Δ[1] ◁ (SSet.stdSimplex.δ d ≫ SSet.stdSimplex.σ (0 : Fin 2)) ≫ r₁ = b →
      HoPoint.arrow (hZ := h.isPinned.segal 1) (loopCell h hab) =
        (pathArrow (SSet.stdSimplex.δ d ≫ pinFamily T)).map (constMap _) :=
      fun d a b hab ha hb => by
    refine (HoPoint.arrow_pathCell _ _ _).trans (congrArg (fun t => (pathArrow t).map _) ?_)
    refine (comp_pinFamily T (SSet.stdSimplex.δ d) _ (SSet.comp_const _ _) rfl fun v => ?_).symm
    fin_cases v <;>
      (change Δ[1] ◁ SSet.stdSimplex.δ d ≫ Δ[1] ◁ _ ≫ _ = _
       rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp])
    exacts [ha, hb]
  have hσ : ∀ (d : Fin 3) (s : Fin 2) (f : ⦋1⦌ ⟶ ⦋1⦌),
      SimplexCategory.δ d ≫ SimplexCategory.σ s = f →
      SSet.stdSimplex.δ d ≫ SSet.stdSimplex.σ s = (SSet.stdSimplex.{0}.map f : _ ⟶ Δ[1]) :=
    fun d s f hf => by rw [← hf]; exact (SSet.stdSimplex.{0}.map_comp _ _).symm
  have hid : ∀ {p : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)} (d : Fin 3) (s : Fin 2),
      SimplexCategory.δ d ≫ SimplexCategory.σ s = 𝟙 _ →
      Δ[1] ◁ (SSet.stdSimplex.δ d ≫ SSet.stdSimplex.σ s) ≫ p = p := fun d s hf => by
    rw [hσ d s _ hf, show (SSet.stdSimplex.{0}.map (𝟙 ⦋1⦌) : Δ[1] ⟶ Δ[1]) = 𝟙 _ from
      SSet.stdSimplex.{0}.map_id _, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hconst : ∀ {u : Fin 2} {p : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (Y _⦋0⦌).obj (op ⦋0⦌)}
      (hp : IsPinLoop Q u p) (d : Fin 3) (s i : Fin 2),
      SimplexCategory.δ d ≫ SimplexCategory.σ s = SimplexCategory.const _ _ i →
      Δ[1] ◁ (SSet.stdSimplex.δ d ≫ SSet.stdSimplex.σ s) ≫ p = fst _ _ ≫ Q.path u :=
    fun {u p} hp d s i hf => by
    have e : (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i) : Δ[1] ⟶ Δ[1]) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex i := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext q
      fin_cases q <;> rfl
    rw [hσ d s _ hf, e, MonoidalCategory.whiskerLeft_comp, Category.assoc, hp.ends,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  exact HoPoint.comp_eq_of_pathTriangle (pinFamily T) _ _ _
    (hside 2 _ (hid 2 1 (by decide)) (hconst h₁ 2 0 0 (by decide)))
    (hside 0 _ (hconst h₀ 0 1 1 (by decide)) (hid 0 0 (by decide)))
    (hside 1 _ (hid 1 1 (by decide)) (hid 1 0 (by decide)))

variable {a b : MarkedBicat h}

/-- The bracket of a cell of degenerate edges before a cell at an edge is whiskering. -/
theorem paste_eq_slideLeft (f : a ⟶ b) (κ : h.isPinned.Cell (edgeOf _ f.edge 0 0)
    (edgeOf _ f.edge 0 0)) :
    ∃ la : 𝟙 a ⟶ 𝟙 a,
      paste h.isPinned (ω := f.edge) (ω' := f.edge) le_rfl (by decide : (0 : Fin 2) ≤ 1) le_rfl
          (by decide) κ (𝟙 _) ≫ selfCell f = selfCell f ≫ slideLeft la f := by
  let u := unitCell (h := h) f.edge 0 (markAt_self f).1
  let la : (idArr a).point ⟶ (idArr a).point := inv u ≫ κ ≫ u
  refine ⟨la, ?_⟩
  have hw : slideLeft (la : 𝟙 a ⟶ 𝟙 a) f =
      (leftUnitorIso f).inv ≫ horCell la (𝟙 f.point) ≫ (leftUnitorIso f).hom := rfl
  have hl : selfCell f ≫ (leftUnitorIso f).inv = leftUnitBracket f := by
    rw [leftUnitorIso, Iso.trans_inv, Iso.symm_inv, asIso_inv, asIso_hom, IsIso.hom_inv_id_assoc]
  rw [hw]
  refine Eq.trans ?_ (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _ _ _)
  rw [hl]
  refine Eq.trans ?_ (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _ _ _)
  rw [leftUnitBracket, bracket_horCell, Category.comp_id, IsIso.hom_inv_id_assoc]
  conv_lhs => rw [← bracket_leftUnitor (by decide : (0 : Fin 2) ≤ 1) (markAt_self f).1 (selfCell f)]
  rw [← Category.assoc, paste_bracket, Category.id_comp]

/-- The bracket of a cell of degenerate edges after a cell at an edge is whiskering. -/
theorem paste_eq_slideRight (f : a ⟶ b) (κ : h.isPinned.Cell (edgeOf _ f.edge 1 1)
    (edgeOf _ f.edge 1 1)) :
    ∃ om : 𝟙 b ⟶ 𝟙 b,
      paste h.isPinned (ω := f.edge) (ω' := f.edge) (by decide : (0 : Fin 2) ≤ 1) le_rfl (by decide)
          le_rfl (𝟙 _) κ ≫ selfCell f = selfCell f ≫ slideRight f om := by
  let u := unitCell (h := h) f.edge 1 (markAt_self f).2
  let om : (idArr b).point ⟶ (idArr b).point := inv u ≫ κ ≫ u
  refine ⟨om, ?_⟩
  have hw : slideRight f (om : 𝟙 b ⟶ 𝟙 b) =
      (rightUnitorIso f).inv ≫ horCell (𝟙 f.point) om ≫ (rightUnitorIso f).hom := rfl
  have hl : selfCell f ≫ (rightUnitorIso f).inv = rightUnitBracket f := by
    rw [rightUnitorIso, Iso.trans_inv, Iso.symm_inv, asIso_inv, asIso_hom, IsIso.hom_inv_id_assoc]
  rw [hw]
  refine Eq.trans ?_ (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _ _ _)
  rw [hl]
  refine Eq.trans ?_ (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _ _ _)
  rw [rightUnitBracket, bracket_horCell, Category.comp_id, IsIso.hom_inv_id_assoc]
  conv_lhs =>
    rw [← bracket_rightUnitor (by decide : (0 : Fin 2) ≤ 1) (markAt_self f).2 (selfCell f)]
  rw [← Category.assoc, paste_bracket, Category.id_comp]

variable (hrows : ∀ m, IsCompleteSegalSpace (Y.obj m))

include hrows in
/-- **An invertible cell over an identity is a pair of central cells.** -/
theorem exists_slide_of_pinnedImage_eq_id (f : a ⟶ b) (w : f ⟶ f) [IsIso w]
    (e : pinnedImage (Y := Y) (hZ := h.isPinned.segal 1) w =
      HoArrow.id (mapPoint (pinnedι Y) f.edge)) :
    ∃ la om, w = slideLeft la f ≫ slideRight f om := by
  have hP : IsCompleteSegalSpace ((pinned Y) _⦋1⦌) :=
    isCompleteSegalSpace_pinned_row hrows (op ⦋1⦌)
  have := hP.1.1 0
  have := (hrows (op ⦋1⦌)).1.1 0
  have := (hrows (op ⦋0⦌)).1.1 0
  let v : MarkedArr.point f ⟶ MarkedArr.point f := w
  have : IsIso v := by
    obtain ⟨w', h₁, h₂⟩ := (inferInstance : IsIso w).out
    exact ⟨w', h₁, h₂⟩
  obtain ⟨g, hs, ht, hg⟩ := isPath_of_isIso hP v
  obtain ⟨Γ, hΓ₀, hΓ₁, hΓ⟩ := exists_pathArrow_eq g
  rw [hs] at hΓ₀
  rw [ht] at hΓ₁
  let q : ((pinned Y) _⦋1⦌).obj (op ⦋0⦌) ⟶ (Y _⦋1⦌).obj (op ⦋0⦌) :=
    ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)
  have : Fibration q := by
    have := kanComplex_vertexPower (op ⦋1⦌) ((Y _⦋0⦌) _⦋0⦌)
    exact @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
      (((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
      (@kanComplex_vertexPower _ _ (discrete_kanComplex (levelPoint Y 0))) this
  have hb : ∀ i, intervalVertex i ≫ Γ ≫ q = SSet.const (mapPoint (pinnedι Y) f.edge) :=
    Fin.forall_fin_two.2 ⟨by rw [reassoc_of% hΓ₀, SSet.const_comp],
      by rw [reassoc_of% hΓ₁, SSet.const_comp]⟩
  have hq : pathArrow (Γ ≫ q) =
      pathArrow (SSet.const (mapPoint (pinnedι Y) f.edge) :
        Δ[1] ⟶ (Y _⦋1⦌).obj (op ⦋0⦌)) := by
    refine pathArrow_eq_of_map_constMap (hrows (op ⦋1⦌)) ((hb 0).trans (SSet.comp_const _ _).symm)
      ((hb 1).trans (SSet.comp_const _ _).symm) ?_
    rw [← pathArrow_map, hΓ, HoArrow.map_map, constMap_naturality, ← HoArrow.map_map, hg,
      pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    exact e
  obtain ⟨S, hS₀, hS₁, hSΓ, hSK⟩ := exists_square_of_pathArrow_eq (Γ ≫ q)
    (SSet.const (mapPoint (pinnedι Y) f.edge)) (hb 0) (hb 1) (SSet.comp_const _ _)
    (SSet.comp_const _ _) hq
  obtain ⟨Γ', g₀, g₁, gq, gΓ⟩ := exists_path_lift_of_square q Γ
    (SSet.const (mapPoint (pinnedι Y) f.edge)) hΓ₀ hΓ₁ S hS₀ hS₁ hSΓ hSK
  obtain ⟨Q, hQ⟩ := exists_eq_pinPoint (Y := Y) (N := op ⦋1⦌) (a := op ⦋0⦌) f.edge
  -- the squares of the loop
  obtain ⟨P, hPm, hP', hP''⟩ : ∃ P : VertexPathFamily (N := op ⦋1⦌) (a := op ⦋0⦌)
      (SSet.const (mapPoint (pinnedι Y) f.edge) : Δ[1] ⟶ (Y _⦋1⦌).obj (op ⦋0⦌)),
      P.mark = Q.mark ∧ pinFamily P = Γ' ∧
        ∀ v i, Δ[1] ◁ intervalVertex i ≫ P.path v = fst _ _ ≫ Q.path v := by
    obtain ⟨P, hm, hP⟩ := exists_eq_pinFamily Γ' Q (g₀.trans (congrArg SSet.const hQ.symm))
    have hg' : ∀ i, intervalVertex i ≫ pinFamily P = SSet.const (pinEdge Q) :=
      Fin.forall_fin_two.2 ⟨by rw [hP, g₀]; exact congrArg SSet.const hQ.symm,
        by rw [hP, g₁]; exact congrArg SSet.const hQ.symm⟩
    have hk : ∀ v i, Δ[1] ◁ intervalVertex i ≫ P.path v = fst _ _ ≫ Q.path v := fun v i =>
      whiskerLeft_comp_path_of_pinFamily P (intervalVertex i) Q (hg' i) v
    obtain ⟨m, p, p₀, p₁⟩ := P
    refine ⟨⟨m, p, fun v => (p₀ v).trans (congrArg (· ≫ _) gq), p₁⟩, hm, ?_, hk⟩
    exact (pinFamily_congr gq.symm rfl rfl).trans hP
  have hloop : ∀ v, IsPinLoop Q v (P.path v) := fun v =>
    ⟨(P.path_start v).trans (SSet.const_comp _ _), (P.path_end v).trans
      (congrArg (fun t => SSet.const (degeneratePoint _ (t v))) hPm), hP'' v⟩
  have key : ∀ (f' : levelPoint (pinned Y) 1) (ef : pinEdge Q = f')
      (v₁ : (⟨f'⟩ : HoPoint (h.isPinned.segal 1)) ⟶ ⟨f'⟩),
      HoPoint.arrow v₁ = (pathArrow (pinFamily P)).map (constMap _) →
      ∃ (κ₀ : h.isPinned.Cell (edgeOf _ f' 0 0) (edgeOf _ f' 0 0))
        (κ₁ : h.isPinned.Cell (edgeOf _ f' 1 1) (edgeOf _ f' 1 1)),
        eqToHom (congrArg HoPoint.mk (edgeOf_self f')) ≫ v₁ =
          (paste h.isPinned (ω := f') (ω' := f') le_rfl (by decide : (0 : Fin 2) ≤ 1) le_rfl
              (by decide) κ₀ (𝟙 _) ≫
            paste h.isPinned (ω := f') (ω' := f') (by decide : (0 : Fin 2) ≤ 1) le_rfl (by decide)
              le_rfl (𝟙 _) κ₁) ≫ eqToHom (congrArg HoPoint.mk (edgeOf_self f')) := by
    rintro _ rfl v₁ hv₁
    refine ⟨loopCell h (isPinLoop_edge le_rfl (hloop 0) (IsPinLoop.still Q 0)),
      loopCell h (isPinLoop_edge le_rfl (IsPinLoop.still Q 1) (hloop 1)), ?_⟩
    have h1 := loopCell_eq_id (h := h) (isPinLoop_edge (by decide : (0 : Fin 2) ≤ 1)
      (IsPinLoop.still Q 0) (IsPinLoop.still Q 1)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have e₀ := (congrArg (paste (W := pinned Y) h.isPinned (ω := pinEdge Q) (ω' := pinEdge Q) le_rfl
      (by decide : (0 : Fin 2) ≤ 1) le_rfl (by decide)
      (loopCell h (isPinLoop_edge le_rfl (hloop 0) (IsPinLoop.still Q 0)))) h1.symm).trans
      (paste_loopCell (r := ![P.path 0, fst _ _ ≫ Q.path 0, fst _ _ ≫ Q.path 1]) le_rfl
        (by decide) (hloop 0) (IsPinLoop.still Q 0) (IsPinLoop.still Q 1))
    have e₁ := (congrArg (fun β => paste (W := pinned Y) h.isPinned (ω := pinEdge Q)
      (ω' := pinEdge Q) (by decide : (0 : Fin 2) ≤ 1) le_rfl (by decide) le_rfl β
      (loopCell h (isPinLoop_edge le_rfl (IsPinLoop.still Q 1) (hloop 1)))) h1.symm).trans
      (paste_loopCell (r := ![fst _ _ ≫ Q.path 0, fst _ _ ≫ Q.path 1, P.path 1]) (by decide)
        le_rfl (IsPinLoop.still Q 0) (IsPinLoop.still Q 1) (hloop 1))
    refine Eq.trans ?_ (congrArg (fun t => CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
      t (eqToHom (congrArg HoPoint.mk (edgeOf_self (pinEdge Q))))) ((congrArg₂
        (CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))) e₀ e₁).trans
      (loopCell_split (hloop 0) (hloop 1)))).symm
    have hΓ₂ : ∀ i, pathEnd (pinFamily P) i = pinPoint Q := fun i =>
      (congrArg SSet.yonedaEquiv (const_comp_pinFamily P _ Q (SSet.comp_const _ _) hPm
        fun v => hP'' v i)).trans (SSet.yonedaEquiv_const _)
    rw [show v₁ = HoPoint.pathCell (pinFamily P) (hΓ₂ 0) (hΓ₂ 1) from
      HoPoint.arrow_injective (hv₁.trans (HoPoint.arrow_pathCell _ _ _).symm)]
    refine HoPoint.eqToHom_comp_pathCell ?_ _ _ _ _ _ _
    have hs : sideMap 0 1 = 𝟙 ⦋1⦌ := by decide
    refine Eq.trans (b := pinFamily P ≫ ((pinned Y).map (sideMap 0 1).op).app (op ⦋0⦌)) ?_ ?_
    · refine (pinFamily_levelMap (sideMap 0 1).op P _
        (SSet.const_comp _ _) (fun v => ?_) (fun v => ?_)).symm
      · fin_cases v <;> exact congrFun hPm _
      · fin_cases v <;> rfl
    · rw [hs, op_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
  obtain ⟨κ₀, κ₁, hκ⟩ := key f.edge hQ v (by rw [hP', gΓ, hΓ, hg])
  obtain ⟨la, hla⟩ := paste_eq_slideLeft f κ₀
  obtain ⟨om, hom⟩ := paste_eq_slideRight f κ₁
  refine ⟨la, om, (cancel_epi (C := HoPoint (h.isPinned.segal 1)) (selfCell f)).1 ?_⟩
  refine hκ.trans ((Category.assoc _ _ _).trans ?_)
  rw [show eqToHom (congrArg HoPoint.mk (edgeOf_self f.edge)) = selfCell f from rfl, hom,
    ← Category.assoc, hla]
  exact Category.assoc _ _ _

include hrows in
/-- **Two invertible cells over one cell differ by central cells at the two marks.** -/
theorem exists_slide_of_pinnedImage_eq {f g : a ⟶ b} (η θ : f ⟶ g) [IsIso η] [IsIso θ]
    (e : pinnedImage (Y := Y) (hZ := h.isPinned.segal 1) θ =
      pinnedImage (Y := Y) (hZ := h.isPinned.segal 1) η) :
    ∃ la om, θ = η ≫ slideLeft la g ≫ slideRight g om := by
  obtain ⟨la, om, hw⟩ := exists_slide_of_pinnedImage_eq_id hrows g (inv η ≫ θ) (by
    let i : g.point ⟶ f.point := (inv η : g ⟶ f)
    have hi : CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) i η = 𝟙 g.point :=
      IsIso.inv_hom_id η
    have h₂ := isComposite_pinnedImage (Y := Y) (hZ := h.isPinned.segal 1) i η
    rw [hi, pinnedImage_id] at h₂
    exact pinnedImage_comp_eq (hrows _).1 i θ rfl e h₂)
  exact ⟨la, om, by rw [← hw, IsIso.hom_inv_id_assoc]⟩

end FusionFieldTheory.Handles
