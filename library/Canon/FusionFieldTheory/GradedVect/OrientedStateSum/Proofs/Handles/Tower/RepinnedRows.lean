/-
The pins of a row at its middle vertices chosen freely.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ChainRows

/-!
# Rows of a step with other middle pins

The rows of a step only ask for the pins of the outer vertices: the long sides see these alone,
and an edge of rows is invertible as soon as the cell under it is.  So the middle vertices may be
pinned at any marks by any paths, and a path at the start of a band to a mark extends to such a
path over the band, uniquely up to its class at the start.

## Main results

* `HigherCat.exists_path_comp_eq`: **paths lifted along a retraction.**
* `FusionFieldTheory.Handles.Tower.StepRows.exists_repin`: **the pins of the middle vertices are
  free.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells objMark placeInv)

noncomputable section

namespace HigherCat

variable {K : SSet.{0}} [SSet.KanComplex K]

/-- A filler of a path and a pin composes: the path followed by the moved pin has the cell of the
pin. -/
theorem pathCell_eq_of_filler {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {π κ : Δ[1] ⟶ Z _⦋0⦌} {m : (Z _⦋0⦌) _⦋0⦌} (F : Δ[1] ⊗ Δ[1] ⟶ Z _⦋0⦌)
    (f₀ : pathSpace.incl Δ[1] 0 ≫ F = π) (f₁ : pathSpace.incl Δ[1] 1 ≫ F = SSet.const m)
    (f : Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ κ) {p p' q : HoPoint hZ}
    (π₀ : pathEnd π 0 = p.point) (π₁ : pathEnd π 1 = p'.point)
    (κ₀ : pathEnd κ 0 = p.point) (κ₁ : pathEnd κ 1 = q.point)
    (t₀ : pathEnd (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ F) 0 = p'.point)
    (t₁ : pathEnd (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ F) 1 = q.point)
    (hm : m = q.point) :
    HoPoint.pathCell κ κ₀ κ₁ =
      HoPoint.pathCell π π₀ π₁ ≫ HoPoint.pathCell _ t₀ t₁ := by
  have hb : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ F = κ := by
    have e : lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ Δ[1] ◁ intervalVertex 0 := by
      simp [intervalVertex, SSet.comp_const]
    rw [e, Category.assoc, f, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F = π := f₀
  have hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ F = SSet.const m := f₁
  have r₀ : ∀ i, pathEnd (SSet.const m : Δ[1] ⟶ Z _⦋0⦌) i = q.point := fun i =>
    (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
      ((SSet.yonedaEquiv_const _).trans hm)
  have key := HoPoint.pathCell_comp_pathCell_of_square F hb hr hl rfl κ₀ κ₁ (r₀ 0) (r₀ 1) π₀ π₁
    t₀ t₁
  rw [HoPoint.pathCell_eq_eqToHom rfl rfl (r₀ 0) (r₀ 1), eqToHom_refl, Category.comp_id] at key
  exact key

omit [SSet.KanComplex K] in
/-- A filler after a map is a filler of the images. -/
theorem whiskerLeft_comp_filler {L : SSet.{0}} (d : K ⟶ L) {κ : Δ[1] ⟶ K}
    {F : Δ[1] ⊗ Δ[1] ⟶ K} (f : Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ κ) :
    Δ[1] ◁ intervalVertex 0 ≫ F ≫ d = fst _ _ ≫ κ ≫ d := by
  rw [← Category.assoc, f, Category.assoc]

/-- **Paths lifted along a retraction.** When the start of a path to the image of a point under a
section is joined, after the retraction, to another point, it is joined to the image of that point
by a path of the given class after the retraction. -/
theorem exists_path_comp_eq {L : SSet.{0}} [SSet.KanComplex L] (d : K ⟶ L) (s : L ⟶ K)
    (hs : s ≫ d = 𝟙 L) {v : K _⦋0⦌} {m m' : L _⦋0⦌} (ε : Δ[1] ⟶ K)
    (ε₀ : intervalVertex 0 ≫ ε = SSet.const v)
    (ε₁ : intervalVertex 1 ≫ ε = SSet.const (s.app (op ⦋0⦌) m')) (π₀ : Δ[1] ⟶ L)
    (h₀ : intervalVertex 0 ≫ π₀ = SSet.const (d.app (op ⦋0⦌) v))
    (h₁ : intervalVertex 1 ≫ π₀ = SSet.const m) :
    ∃ π : Δ[1] ⟶ K, intervalVertex 0 ≫ π = SSet.const v ∧
      intervalVertex 1 ≫ π = SSet.const (s.app (op ⦋0⦌) m) ∧
      pathArrow (π ≫ d) = pathArrow π₀ := by
  let top : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
  have htop : ∀ i : Fin 2, intervalVertex i ≫ top = intervalVertex 1 ≫ pathSpace.incl Δ[1] i :=
    intervalVertex_comp_lift_one
  have top₀ : ∀ {M : SSet.{0}} {F : Δ[1] ⊗ Δ[1] ⟶ M} {π : Δ[1] ⟶ M},
      pathSpace.incl Δ[1] 0 ≫ F = π → intervalVertex 0 ≫ top ≫ F = intervalVertex 1 ≫ π :=
    fun hF => by rw [← Category.assoc, htop, Category.assoc, hF]
  have top₁ : ∀ {M : SSet.{0}} {F : Δ[1] ⊗ Δ[1] ⟶ M} {x : M _⦋0⦌},
      pathSpace.incl Δ[1] 1 ≫ F = SSet.const x → intervalVertex 1 ≫ top ≫ F = SSet.const x :=
    fun hF => by rw [← Category.assoc, htop, Category.assoc, hF, SSet.comp_const]
  have hds : ∀ x : L _⦋0⦌, d.app (op ⦋0⦌) (s.app (op ⦋0⦌) x) = x := fun x =>
    congrArg (fun t : L ⟶ L => t.app (op ⦋0⦌) x) hs
  have hd : ∀ {i : Fin 2} {π : Δ[1] ⟶ K} {x : K _⦋0⦌}, intervalVertex i ≫ π = SSet.const x →
      intervalVertex i ≫ π ≫ d = SSet.const (d.app (op ⦋0⦌) x) := fun h => by
    rw [← Category.assoc, h, SSet.const_comp]
  obtain ⟨F₁, a₀, a₁, a⟩ := exists_vertexFiller (ε ≫ d) π₀ (h₀.trans (hd ε₀).symm) h₁
  obtain ⟨F₂, b₀, b₁, b⟩ := exists_vertexFiller ε (SSet.const v)
    ((SSet.comp_const _ _).trans ε₀.symm) (SSet.comp_const _ _)
  have β₀ : intervalVertex 0 ≫ top ≫ F₁ = SSet.const m' :=
    ((top₀ a₀).trans (hd ε₁)).trans (congrArg SSet.const (hds m'))
  obtain ⟨F₃, c₀, c₁, c⟩ := exists_vertexFiller (top ≫ F₂) (top ≫ F₁ ≫ s)
    (m := s.app (op ⦋0⦌) m)
    (by rw [top₀ b₀, ε₁, ← Category.assoc top, ← Category.assoc, β₀, SSet.const_comp])
    (by rw [← Category.assoc top, ← Category.assoc, top₁ a₁, SSet.const_comp])
  refine ⟨top ≫ F₃, (top₀ c₀).trans (top₁ b₁), top₁ c₁, ?_⟩
  let hL : IsSegalSpace (constSimplicialSpace L) := isSegalSpace_const _
  have harr : ∀ (P : Δ[1] ⟶ L) {p q : HoPoint hL} (p₀ : pathEnd P 0 = p.point)
      (p₁ : pathEnd P 1 = q.point), HoPoint.arrow (HoPoint.pathCell P p₀ p₁) = pathArrow P :=
    fun P _ _ p₀ p₁ => by
      rw [HoPoint.arrow_pathCell, show constMap (constSimplicialSpace L) = 𝟙 _ from
        NatTrans.ext (funext fun _ ↦ rfl), HoPoint.map_id_arrow_eq]
  let pv : HoPoint hL := ⟨d.app (op ⦋0⦌) v⟩
  let pm : HoPoint hL := ⟨m⟩
  let pm' : HoPoint hL := ⟨m'⟩
  have e₀ : intervalVertex 0 ≫ (top ≫ F₂) ≫ d = SSet.const m' :=
    (hd ((top₀ b₀).trans ε₁)).trans (congrArg SSet.const (hds m'))
  have e₁ : intervalVertex 1 ≫ (top ≫ F₂) ≫ d = SSet.const (d.app (op ⦋0⦌) v) := hd (top₁ b₁)
  have u₀ : intervalVertex 0 ≫ ε ≫ d = SSet.const (d.app (op ⦋0⦌) v) := hd ε₀
  have u₁ : intervalVertex 1 ≫ ε ≫ d = SSet.const m' :=
    (hd ε₁).trans (congrArg SSet.const (hds m'))
  have p₀ : intervalVertex 0 ≫ (top ≫ F₃) ≫ d = SSet.const (d.app (op ⦋0⦌) v) :=
    hd ((top₀ c₀).trans (top₁ b₁))
  have p₁ : intervalVertex 1 ≫ (top ≫ F₃) ≫ d = SSet.const m :=
    (hd (top₁ c₁)).trans (congrArg SSet.const (hds m))
  have E : ∀ {i : Fin 2} {P : Δ[1] ⟶ L} {x : L _⦋0⦌}, intervalVertex i ≫ P = SSet.const x →
      pathEnd P i = x := fun h => pathEnd_eq_of_comp_eq h
  have k₁ := pathCell_eq_of_filler (hZ := hL) F₁ a₀ a₁ a (p := pv) (p' := pm') (q := pm)
    (E u₀) (E u₁) (E h₀) (E h₁) (E β₀) (E (top₁ a₁)) rfl
  have k₂ := pathCell_eq_of_filler (hZ := hL) (F₂ ≫ d)
    (by rw [← Category.assoc, b₀]) (by rw [← Category.assoc, b₁, SSet.const_comp])
    (whiskerLeft_comp_filler d b) (p := pv) (p' := pm') (q := pv) (E u₀) (E u₁)
    (E (hd (SSet.comp_const _ v))) (E (hd (SSet.comp_const _ v)))
    (E (by rw [← Category.assoc]; exact e₀)) (E (by rw [← Category.assoc]; exact e₁)) rfl
  have k₃ := pathCell_eq_of_filler (hZ := hL) (F₃ ≫ d) (m := m)
    (by rw [← Category.assoc, c₀]) (by rw [← Category.assoc, c₁, SSet.const_comp, hds])
    (whiskerLeft_comp_filler d c) (p := pm') (p' := pv) (q := pm) (E e₀) (E e₁)
    (E (by rw [Category.assoc, Category.assoc, hs, Category.comp_id]; exact β₀))
    (E (by rw [Category.assoc, Category.assoc, hs, Category.comp_id]; exact top₁ a₁))
    (E (by rw [← Category.assoc]; exact p₀)) (E (by rw [← Category.assoc]; exact p₁)) rfl
  rw [HoPoint.pathCell_eq_eqToHom (SSet.const_comp v d) rfl, eqToHom_refl] at k₂
  rw [← harr ((top ≫ F₃) ≫ d) (p := pv) (q := pm) (E p₀) (E p₁),
    ← harr π₀ (p := pv) (q := pm) (E h₀) (E h₁)]
  refine congrArg HoPoint.arrow ?_
  simp only [Category.assoc, hs, Category.comp_id] at k₁ k₂ k₃ ⊢
  rw [k₁, k₃, reassoc_of% k₂.symm]

end HigherCat

namespace FusionFieldTheory.Handles

open CosliceTwo SimplexFamily

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {N : ℕ}
  {x y x' y' : levelPoint (pinned Y) N}

/-- **Invertibility of the cell of an edge of rows only sees the cell under it.** -/
theorem isIso_at_ofEdge_congr (P P' : ((pinned Y _⦋N⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : edgeSource (pinned Y _⦋N⦌) P = x) (h₁ : edgeTarget (pinned Y _⦋N⦌) P = y)
    (h₀' : edgeSource (pinned Y _⦋N⦌) P' = x') (h₁' : edgeTarget (pinned Y _⦋N⦌) P' = y')
    (h : (((pinnedι Y).app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) P =
      (((pinnedι Y).app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) P') {p q : Fin (N + 1)} (hpq : p ≤ q)
    (hi : IsIso ((CellFamily.ofEdge (h := isMarked_pinned hrows hcols) P h₀ h₁).at_ hpq)) :
    IsIso ((CellFamily.ofEdge (h := isMarked_pinned hrows hcols) P' h₀' h₁').at_ hpq) := by
  have := hi
  have hf := isComposite_pinnedImage_inv
    ((CellFamily.ofEdge (h := isMarked_pinned hrows hcols) P h₀ h₁).at_ hpq)
  refine isIso_of_isIso_image hrows hcols _ ?_
  have e : ∀ (T : ((pinned Y _⦋N⦌) _⦋1⦌) _⦋0⦌),
      (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((pinned Y).map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋1⦌)).app (op ⦋0⦌) T) =
      ((Y.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) T) := fun T =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((pinnedι Y).naturality (SimplexCategory.mkHom (twoChain hpq)).op) (op ⦋1⦌)) (op ⦋0⦌)) T
  have hI : (pinnedImage
      ((CellFamily.ofEdge (h := isMarked_pinned hrows hcols) P h₀ h₁).at_ hpq)).IsIso :=
    ⟨⟨_, hf.1⟩, ⟨_, hf.2⟩⟩
  dsimp only [CellFamily.ofEdge, CellFamily.at_, pinnedImage] at hI ⊢
  rw [HoPoint.arrow_edgeHom, HoArrow.map_ofEdge] at hI ⊢
  exact (congrArg HoArrow.ofEdge ((e P).trans ((congrArg _ h).trans (e P').symm))) ▸ hI

namespace Tower

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a b : hoCat (legsHom l l)} {f : a ⟶ b}

/-- **The pins of the middle vertices are free.** Rows with other pins at the middle vertices
have the same long sides, read as the same morphism. -/
theorem StepRows.exists_repin (r : StepRows hX hu R f)
    (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌)
      (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R))
    (h₀ : Q.mark (0 : Fin 4) = r.Q.mark (0 : Fin 4) ∧ Q.path (0 : Fin 4) = r.Q.path (0 : Fin 4))
    (h₃ : Q.mark (3 : Fin 4) = r.Q.mark (3 : Fin 4) ∧ Q.path (3 : Fin 4) = r.Q.path (3 : Fin 4)) :
    ∃ r' : StepRows hX hu R f, r'.Q = Q := by
  let θ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkHom (twoChain (by decide : (0 : Fin 4) ≤ 3))
  have hT : (((pinned (X.cells 1)).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)
        (HigherCat.Bridge.pinPoint Q) =
      (((pinned (X.cells 1)).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)
        (HigherCat.Bridge.pinPoint r.Q) := by
    let P : VertexPaths (Y := X.cells 1) (N := op ⦋1⦌) (a := op ⦋1⦌)
        ((((X.cells 1).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R)) :=
      { mark := fun v => r.Q.mark (θ.toOrderHom v)
        path := fun v => r.Q.path (θ.toOrderHom v)
        path_start := fun v => (r.Q.path_start _).trans (congrArg SSet.const
          (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)
            (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R))
            ((X.cells 1).map_comp θ.op (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)))
        path_end := fun v => r.Q.path_end _ }
    exact (levelMap_pinPoint θ.op Q P rfl (Fin.forall_fin_two.2 ⟨h₀.1, h₃.1⟩)
      (Fin.forall_fin_two.2 ⟨h₀.2, h₃.2⟩)).trans
        (levelMap_pinPoint θ.op r.Q P rfl (fun _ => rfl) fun _ => rfl).symm
  have hend : ∀ i : Fin 2, (ofPoint ((((pinned (X.cells 1)) _⦋3⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (HigherCat.Bridge.pinPoint Q))).edge
          (by decide : (0 : Fin 4) ≤ 3) =
      (ofPoint ((((pinned (X.cells 1)) _⦋3⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (HigherCat.Bridge.pinPoint r.Q))).edge
          (by decide : (0 : Fin 4) ≤ 3) := fun i => by
    have hn := fun T => ConcreteCategory.congr_hom (NatTrans.congr_app
      (((pinned (X.cells 1)).map θ.op).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      (op ⦋0⦌)) T
    exact (hn _).trans ((congrArg (fun T => (((pinned (X.cells 1)) _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) T) hT).trans (hn _).symm)
  have hι : ∀ P : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌)
      (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R),
      (((pinnedι (X.cells 1)).app (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          (HigherCat.Bridge.pinPoint P) = ((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R :=
    fun P => pinnedι_pinPoint P
  obtain ⟨ρ₀, ρ₃, w₀, e₀, e₃, k₁, k₂⟩ := r.straight
  have he : ∀ {p q z : HoPoint ((isMarked_cells hX).isPinned.segal 1)} (e : p = q) {θ : q ≅ z},
      (∃ d, θ = eqToIso d) → ∃ d, eqToIso e ≪≫ θ = eqToIso d := fun e θ ⟨d, hd⟩ =>
    ⟨e.trans d, by rw [hd, eqToIso_trans]⟩
  refine ⟨⟨Q, r.t₁, r.t₂, eqToIso (congrArg HoPoint.mk (hend 0)) ≪≫ r.θ₁,
    eqToIso (congrArg HoPoint.mk (hend 1)) ≪≫ r.θ₂, r.σt, r.κ₁, r.κ₂, h₀.1.trans r.mark_zero,
    h₃.1.trans r.mark_three,
    isIso_at_ofEdge_congr (hrows := fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (hcols := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      _ _ rfl rfl rfl rfl ((hι _).trans (hι _).symm) _ r.isIso_first,
    isIso_at_ofEdge_congr (hrows := fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (hcols := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      _ _ rfl rfl rfl rfl ((hι _).trans (hι _).symm) _ r.isIso_last, ?_,
    r.reading, ⟨he (congrArg HoPoint.mk (hend 0)) r.edges.1,
      he (congrArg HoPoint.mk (hend 1)) r.edges.2⟩,
    ρ₀, ρ₃, w₀, h₀.2.trans e₀, h₃.2.trans e₃, k₁, k₂⟩, rfl⟩
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [r.square, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ r.θ₂.hom) ?_
  refine HoPoint.arrow_injective ?_
  have key : ∀ {p q p' q' : HoPoint ((isMarked_cells hX).isPinned.segal 1)} (ep : p = p')
      (eq : q = q') (f : p' ⟶ q') (g : p ⟶ q), HoPoint.arrow g = HoPoint.arrow f →
      HoPoint.arrow (eqToHom ep ≫ f) = HoPoint.arrow (g ≫ eqToHom eq) := by
    intro p q p' q' ep eq f g hg
    subst ep eq
    simpa using hg.symm
  refine key _ _ _ _ ?_
  exact (HoPoint.arrow_edgeHom _ _ _).trans ((congrArg HoArrow.ofEdge hT).trans
    (HoPoint.arrow_edgeHom _ _ _).symm)

end Tower

end FusionFieldTheory.Handles
