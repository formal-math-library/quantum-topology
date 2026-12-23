import Canon.HigherFusion.Ribbon.Proofs.TurnPathChanges
import Canon.HigherFusion.Ribbon.Proofs.TwistTransfer
import Canon.HigherFusion.Ribbon.Proofs.SectionTurns
import Canon.HigherFusion.Ribbon.Proofs.TransportHom
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps

/-!
# The turn of a section commutes with the steps

The turn of a gap is an automorphism of the value of a section at every picture on a cell with one
gap.  It is the same through every vertex of the parameters and natural in the operators that
keep the gap.  On the cell of one step whose two ends move to the cell of one point it is
therefore an automorphism of the step.

## Main definitions

* `HigherFusion.GapTurning.turnHom`: the turn at a picture.
* `HigherFusion.slantBox`, `HigherFusion.slantEnd v`: the cell of one step and its two ends.
* `HigherFusion.stepBetween`: the morphism between the values at the two ends.

## Main results

* `HigherFusion.squareValue_map_turnHom`: at the cell of one point it is the second end of the
  full turn after the inverse of the first.
* `HigherFusion.turnHom_comp_stepBetween`: it commutes with the step.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace GapTurning

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : PictureCell} {e e' : BoxCell}
  (φ : PseudoSection (pictureSet X) (indexed M))

/-- **The turn at a picture**, through a vertex of the parameters. -/
def turnHom (he : HasOneGap e) (h : (pictureSet X).obj (op e)) (k : Fin (e.cell.dim + 1)) :
    φ.val h ⟶ φ.val h :=
  (φ.vertexLift h k).hom ≫ ((pictureTurning X).path φ he k (vertexOf h k)).hom ≫
    (φ.vertexLift h k).inv

/-- Conjugates of two morphisms that a square relates agree. -/
theorem conj_eq_conj {C : Type*} [Category C] {x a a₀ a₁ b₀ b₁ : C} {s : x ⟶ a} [IsIso s]
    {r₀ : a ⟶ a₀} [IsIso r₀] {r₁ : a ⟶ a₁} [IsIso r₁] {L₀ : x ≅ b₀} {L₁ : x ≅ b₁} (p₀ : a₀ = b₀)
    (p₁ : a₁ = b₁) (h₀ : (s ≫ r₀) ≫ eqToHom p₀ = L₀.hom) (h₁ : (s ≫ r₁) ≫ eqToHom p₁ = L₁.hom)
    {P₀ : b₀ ⟶ b₀} {P₁ : b₁ ⟶ b₁} {Q₀ : a₀ ⟶ a₀} {Q₁ : a₁ ⟶ a₁} (c₀ : Conjugate Q₀ P₀)
    (c₁ : Conjugate Q₁ P₁) (h : (inv r₀ ≫ r₁) ≫ Q₁ = Q₀ ≫ inv r₀ ≫ r₁) :
    L₀.hom ≫ P₀ ≫ L₀.inv = L₁.hom ≫ P₁ ≫ L₁.inv := by
  subst p₀ p₁
  obtain ⟨_, _, rfl⟩ := c₀
  obtain ⟨_, _, rfl⟩ := c₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc,
    IsIso.inv_comp_eq] at h h₀ h₁
  have hr : L₀.inv ≫ L₁.hom = inv r₀ ≫ r₁ := by
    rw [Iso.inv_comp_eq, ← h₀, ← h₁]
    simp
  rw [← cancel_mono L₁.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hr]
  rw [← h₀, ← h₁, Category.assoc, Category.assoc, h]

/-- **It is the same through every vertex.** -/
theorem turnHom_eq (he : HasOneGap e) (h : (pictureSet X).obj (op e))
    (i j : Fin (e.cell.dim + 1)) : turnHom φ he h i = turnHom φ he h j := by
  let a := ParamElement.full h
  have hx : ∀ k, (a.vertex k).element = vertexOf h k := fun k =>
    eq_of_heq (congr_arg_heq ParamElement.element (ParamElement.full_vertex h k))
  have := φ.isIso_read_map (a.vertexHom i)
  have := φ.isIso_read_map (a.vertexHom j)
  have hc : ∀ k, Conjugate ((pictureTurning X).path φ he k (a.vertex k).element).hom
      ((pictureTurning X).path φ he k (vertexOf h k)).hom := fun k => by
    rw [hx k]
    exact Conjugate.refl _
  refine conj_eq_conj (s := φ.fullLift h) _ _ (φ.fullLift_comp_vertex h i)
    (φ.fullLift_comp_vertex h j) (hc i) (hc j) ?_
  exact ((pictureTurning X).edge_comp_path φ he a i j).trans
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))

/-- A conjugate carried by a functor. -/
theorem map_conj {C D : Type*} [Category C] [Category D] (U : C ⥤ D) {x b : C} (L : x ≅ b)
    {P : b ⟶ b} {c d z : D} {T : U.obj b ≅ c} {G : U.obj x ≅ z} {L' : z ≅ d} (p : d = c)
    {P' : d ⟶ d} (hP : U.map P ≫ T.hom = T.hom ≫ eqToHom p.symm ≫ P' ≫ eqToHom p)
    (hL : U.map L.hom ≫ T.hom = G.hom ≫ L'.hom ≫ eqToHom p) :
    U.map (L.hom ≫ P ≫ L.inv) ≫ G.hom = G.hom ≫ L'.hom ≫ P' ≫ L'.inv := by
  subst p
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hP hL
  rw [← cancel_mono L'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rw [← hL, ← Functor.map_comp_assoc U L.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, hP, ← reassoc_of% hL]

/-- **It is natural in operators that keep the gap at the vertex.** -/
theorem map_turnHom (u : e' ⟶ e) (he : HasOneGap e) (he' : HasOneGap e')
    (h : (pictureSet X).obj (op e)) (k : Fin (e'.cell.dim + 1))
    (hu : KeepsGap (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
      OrderHom.id rfl)) :
    ((indexed M).map u.op).toFunctor.map (turnHom φ he h (u.1.1 k)) ≫ (φ.lift u h).hom =
      (φ.lift u h).hom ≫ turnHom φ he' ((pictureSet X).map u.op h) k := by
  refine map_conj _ _ (congrArg _ (PseudoSection.vertexOf_map u h k).symm) ?_
    (PseudoSection.vertexLift_map_eq φ u h k)
  refine ((pictureTurning X).map_path φ u he he' k hu (vertexOf h (u.1.1 k))).trans
    (congrArg (_ ≫ ·) ((Category.comp_id _).trans ?_))
  exact Conjugate.eq (((pictureTurning X).path_congr φ he' rfl
    (heq_of_eq (PseudoSection.vertexOf_map u h k))).trans (Conjugate.sandwich _ _).symm)

end GapTurning

section Square

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (cellGroupoids E))

/-- A conjugate by an identity, a path and the inverse of the identity. -/
theorem conjugate_conj {C : Type*} [Category C] {x b z : C} (L : x ≅ b) (P : b ⟶ b)
    (h : Conjugate L.hom (𝟙 z)) : Conjugate (L.hom ≫ P ≫ L.inv) P := by
  obtain ⟨h₀, h₁, h⟩ := h
  subst h₁
  obtain rfl : x = z := h₀
  simp only [eqToHom_refl, Category.comp_id] at h
  have hi : L.inv = 𝟙 x := by rw [← cancel_epi L.hom, Iso.hom_inv_id, h, Category.id_comp]
  simp [h, hi, Conjugate.refl]

/-- **At the cell of one point the turn is the second end of the full turn after the inverse of
the first.** -/
theorem squareValue_map_turnHom (g : PictureCell.mk (squareCell 0) ⟶ X) :
    (squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox
        (ULift.up g.op) (0 : Fin 1)) =
      (squareValue E).map (inv (φ.step (turnEnd 0) (map_turnEnd g 0)) ≫
        φ.step (turnEnd 1) (map_turnEnd g 1)) := by
  refine congrArg (squareValue E).map ?_
  let z : (pictureSet X).obj (op (squareBox 0)) := ULift.up g.op
  let T := pictureTurning X
  let u : (squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1)) ⟶ squareBox 0 :=
    restrictOperator (squareBox 0).cell (OrderHom.const (Fin 1) (0 : Fin 1))
  have hu : u.op = 𝟙 (op (squareBox 0)) := congrArg Quiver.Hom.op (Subtype.ext (Prod.ext
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)) rfl))
  have hx : (pictureSet X).map u.op z = z :=
    (congrArg (fun r => (pictureSet X).map r z) hu).trans ((pictureSet X).map_id_apply _ z)
  have hid : ∀ {x y : (cellGroupoids E).obj (op (squareBox 0))} (p : x = y),
      Conjugate (eqToHom p) (𝟙 y) := by
    rintro x _ rfl
    exact Conjugate.refl _
  have hiso : ∀ (r : (op (squareBox 0) : BoxCellᵒᵖ) ⟶ op (squareBox 0)), r = 𝟙 _ →
      Conjugate (φ.iso r z).hom (𝟙 (φ.obj z)) := by
    rintro _ rfl
    rw [φ.iso_id]
    exact (hid _).trans (Conjugate.id (congrArg φ.obj ((pictureSet X).map_id_apply _ z)))
  have hL : Conjugate (PseudoSection.vertexLift (M := gridDiagram E) φ z (0 : Fin 1)).hom
      (𝟙 (φ.obj z)) :=
    (Conjugate.id_comp _ (hid
      (PseudoSection.paramMap_obj (M := gridDiagram E) (φ.obj z)).symm)).trans (hiso u.op hu)
  let c : ParamPicture (squareBox 0) X :=
    T.turn hasOneGap_squareBox (0 : Fin 1) (vertexOf z (0 : Fin 1))
  have hc : c.element = ULift.up (fullTurnPicture ≫ g).op :=
    (congrArg (fun q => ULift.up (q ≫ (vertexOf z (0 : Fin 1)).down.unop).op)
      gapTurn_squareBox).trans (congrArg (fun q : (pictureSet X).obj (op (squareBox 0)) =>
        ULift.up (fullTurnPicture ≫ q.down.unop).op) hx)
  have hs : ∀ v : Fin 2, Conjugate
      ((PseudoSection.read (M := gridDiagram E) φ).map (c.vertexHom v))
      (φ.step (turnEnd v) (map_turnEnd g v)) := fun v =>
    (Conjugate.comp_eqToHom _ _).trans (φ.paramHom_conjugate_step v hc (map_turnEnd g v))
  have := PseudoSection.isIso_read_map (M := gridDiagram E) φ (c.vertexHom (0 : Fin 2))
  have hp : φ.step (turnEnd 0) (map_turnEnd g 0) ≫
      GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox z (0 : Fin 1) =
        φ.step (turnEnd 1) (map_turnEnd g 1) :=
    Conjugate.eq (((hs 0).symm.comp ((conjugate_conj _ _ hL).trans
      (T.path_conjugate_edge (M := gridDiagram E) φ hasOneGap_squareBox (0 : Fin 1) _))).trans
        ((Conjugate.of_eq (IsIso.hom_inv_id_assoc _ _)).trans (hs 1)))
  exact (@IsIso.eq_inv_comp _ _ _ _ _ _ (IsGroupoid.all_isIso _) _ _).2 hp

end Square

/-- A commutation carried along an isomorphism at the first end and a morphism at the second. -/
theorem comm_through {C : Type*} [Category C] {a b a' b' : C} (L : a ≅ a') {L' : b ⟶ b'}
    {f : a ⟶ b} {s : a ⟶ a} {t : b ⟶ b} {s' : a' ⟶ a'} {t' : b' ⟶ b'}
    (hs : s ≫ L.hom = L.hom ≫ s') (ht : t ≫ L' = L' ≫ t') (h : f ≫ t = s ≫ f) :
    s' ≫ L.inv ≫ f ≫ L' = (L.inv ≫ f ≫ L') ≫ t' := by
  have e : s' ≫ L.inv = L.inv ≫ s := by rw [Iso.eq_inv_comp, ← Category.assoc, ← hs]; simp
  rw [reassoc_of% e, Category.assoc, Category.assoc, ← reassoc_of% h, ht]

/-! ### A step whose two ends are at the cell of one point -/

/-- The standard intervals over the interval of parameters, moved down by a multiple of the last
coordinate. -/
def slantIntervals (k : ℕ) (c : ℝ) : IntSimplex k 1 where
  a j s := 4 * ((j : ℕ) : ℝ) - 3 - c * s.1 1
  b j s := 4 * ((j : ℕ) : ℝ) - 1 - c * s.1 1
  smooth_a j := ⟨fun v => 4 * ((j : ℕ) : ℝ) - 3 - c * v 1,
    contDiff_const.sub (contDiff_const.mul (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
  smooth_b j := ⟨fun v => 4 * ((j : ℕ) : ℝ) - 1 - c * v 1,
    contDiff_const.sub (contDiff_const.mul (contDiff_apply ℝ ℝ 1)), fun _ => rfl⟩
  lt _ _ := by linarith
  a_mono _ _ h _ := by gcongr; exact h
  b_mono _ _ h _ := by gcongr; exact h

/-- The slope of the intervals of the last direction. -/
def slantSlope : Fin 3 → ℝ :=
  ![0, 0, 4]

/-- A cell of one step over the interval of parameters, whose `v`th end is over the vertex `v`
at the cell of one point. -/
def slantBox : BoxCell :=
  (⟨1, fun _ => 1, fun i => slantIntervals 1 (slantSlope i), fun i j j' h s => by
    have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
    simp only [slantIntervals]
    linarith⟩ : Cell)

/-- The indices of an end of the step. -/
def slantIndices (v : Fin 2) : ∀ i : Fin 3, Fin ((![1, 1, 0] : Fin 3 → ℕ) i + 1) →o Fin (1 + 1) :=
  Fin.cons OrderHom.id (Fin.cons OrderHom.id (Fin.cons (OrderHom.const (Fin 1) v) finZeroElim))

/-- The cell of one point at an end. -/
def slantEnd (v : Fin 2) : squareBox 0 ⟶ slantBox :=
  ⟨(OrderHom.const (Fin 1) v, slantIndices v), fun i j s => by
    have hs : (ExtSimplex.map (OrderHom.const (Fin 1) v) s).1 1 = ((v : ℕ) : ℝ) := by
      rw [extSimplex_zero_subsingleton s (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
      fin_cases v <;> simp [ExtSimplex.vertex]
    change (4 * ((slantIndices v i j : ℕ) : ℝ) - 3 - slantSlope i *
        (ExtSimplex.map (OrderHom.const (Fin 1) v) s).1 1 ≤ 4 * ((j : ℕ) : ℝ) - 3) ∧
      4 * ((j : ℕ) : ℝ) - 1 ≤ 4 * ((slantIndices v i j : ℕ) : ℝ) - 1 - slantSlope i *
        (ExtSimplex.map (OrderHom.const (Fin 1) v) s).1 1
    rw [hs]
    fin_cases i
    · change 4 * ((j : ℕ) : ℝ) - 3 - 0 * _ ≤ _ ∧ _ ≤ 4 * ((j : ℕ) : ℝ) - 1 - 0 * _
      constructor <;> linarith
    · change 4 * ((j : ℕ) : ℝ) - 3 - 0 * _ ≤ _ ∧ _ ≤ 4 * ((j : ℕ) : ℝ) - 1 - 0 * _
      constructor <;> linarith
    · have hj : ((j : ℕ) : ℝ) = 0 := by
        simp [Subsingleton.elim (α := Fin 1) j 0]
      change 4 * ((v : ℕ) : ℝ) - 3 - 4 * _ ≤ _ ∧ _ ≤ 4 * ((v : ℕ) : ℝ) - 1 - 4 * _
      rw [hj]
      constructor <;> linarith⟩

/-- The step has one gap. -/
theorem hasOneGap_slantBox : HasOneGap slantBox := fun _ _ => rfl

/-- The ends keep the gap. -/
theorem keepsGap_slantEnd (v : Fin 2) :
    KeepsGap (restrictMap (slantEnd v) (OrderHom.const (Fin 1) v)
      (OrderHom.const (Fin 1) (0 : Fin 1)) OrderHom.id rfl) where
  len_source := hasOneGap_squareBox
  len_target := hasOneGap_slantBox
  left_eq i hi s := by
    fin_cases i
    · change 4 * ((0 : ℕ) : ℝ) - 1 = 4 * ((0 : ℕ) : ℝ) - 1 - 0 * _
      ring
    · change 4 * ((0 : ℕ) : ℝ) - 1 = 4 * ((0 : ℕ) : ℝ) - 1 - 0 * _
      ring
    · exact absurd rfl hi
  right_eq i hi s := by
    fin_cases i
    · change 4 * ((1 : ℕ) : ℝ) - 3 = 4 * ((1 : ℕ) : ℝ) - 3 - 0 * _
      ring
    · change 4 * ((1 : ℕ) : ℝ) - 3 = 4 * ((1 : ℕ) : ℝ) - 3 - 0 * _
      ring
    · exact absurd rfl hi

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (cellGroupoids E))

/-- The morphism between the values at the ends of an element on the step. -/
def stepBetween (h : (pictureSet X).obj (op slantBox)) :
    (squareValue E).obj (φ.obj ((pictureSet X).map (slantEnd 0).op h)) ⟶
      (squareValue E).obj (φ.obj ((pictureSet X).map (slantEnd 1).op h)) :=
  (squareValue E).map (φ.iso (slantEnd 0).op h).inv ≫
    gridDiagram.step (φ.obj h) (0 : Fin 1) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) ≫
      (squareValue E).map (φ.iso (slantEnd 1).op h).hom

/-- The value at the cell of one point after an end is that at the position of the end. -/
theorem squareValue_map_slantEnd (v : Fin 2) {x y : (cellGroupoids E).obj (op slantBox)}
    (m : x ⟶ y) :
    (squareValue E).map (((cellGroupoids E).map (slantEnd v).op).toFunctor.map m) =
      (gridDiagram.value (k := BoxCell.toIndex.op.obj (op slantBox)) v
        (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map m :=
  rfl

/-- The morphisms of the step commute with the morphisms of its level. -/
theorem step_comp_slantEnd {x y : (cellGroupoids E).obj (op slantBox)} (m : x ⟶ y) :
    gridDiagram.step x (0 : Fin 1) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) ≫
        (squareValue E).map (((cellGroupoids E).map (slantEnd 1).op).toFunctor.map m) =
      (squareValue E).map (((cellGroupoids E).map (slantEnd 0).op).toFunctor.map m) ≫
        gridDiagram.step y (0 : Fin 1) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) :=
  (congrArg (fun q => gridDiagram.step x (0 : Fin 1) (Fin.zero_le (1 : Fin 2))
      (Fin.zero_le (1 : Fin 2)) ≫ q) (squareValue_map_slantEnd 1 m)).trans
    ((gridDiagram.step_naturality m (0 : Fin 1) _ _).trans
      (congrArg (fun q => q ≫ gridDiagram.step y (0 : Fin 1) (Fin.zero_le (1 : Fin 2))
        (Fin.zero_le (1 : Fin 2))) (squareValue_map_slantEnd 0 m).symm))

/-- At an end the turn of the step is that of the cell of one point. -/
theorem squareValue_turnHom_slantEnd (h : (pictureSet X).obj (op slantBox)) (v : Fin 2) :
    (squareValue E).map (((cellGroupoids E).map (slantEnd v).op).toFunctor.map
        (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_slantBox h (0 : Fin 2))) ≫
      (squareValue E).map (φ.iso (slantEnd v).op h).hom =
    (squareValue E).map (φ.iso (slantEnd v).op h).hom ≫
      (squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox
        ((pictureSet X).map (slantEnd v).op h) (0 : Fin 1)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, GapTurning.turnHom_eq (M := gridDiagram E) φ
    hasOneGap_slantBox h (0 : Fin 2) ((slantEnd v).1.1 (0 : Fin 1))]
  exact congrArg (squareValue E).map (GapTurning.map_turnHom (M := gridDiagram E) φ (slantEnd v)
    hasOneGap_slantBox hasOneGap_squareBox h (0 : Fin 1) (keepsGap_slantEnd v))

/-- **The turn commutes with the step.** -/
theorem turnHom_comp_stepBetween (h : (pictureSet X).obj (op slantBox)) :
    (squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ hasOneGap_squareBox
        ((pictureSet X).map (slantEnd 0).op h) (0 : Fin 1)) ≫ stepBetween φ h =
      stepBetween φ h ≫ (squareValue E).map (GapTurning.turnHom (M := gridDiagram E) φ
        hasOneGap_squareBox ((pictureSet X).map (slantEnd 1).op h) (0 : Fin 1)) := by
  exact comm_through ((squareValue E).mapIso (φ.iso (slantEnd 0).op h))
    (squareValue_turnHom_slantEnd φ h 0) (squareValue_turnHom_slantEnd φ h 1)
    (step_comp_slantEnd _)

end HigherFusion

end
