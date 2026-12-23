/-
Lax triangles over paths of their second sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.FusionFieldTheory.Proofs.Extension.TriangleValue
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Values of lax triangles along paths of their second sides

In a path of triangles with a path of squares on their long sides the arrows of the paths of the
short sides and of the tops of the squares are invertible cells, and they carry the value of the lax
triangle at the start to that at the end. So along such a path the first value is the cell of the
path of the second sides beside the first side, followed by the second value.

## Main results

* `FusionFieldTheory.Extension.exists_pinned_column_family_of_part`: pins of part of a family of
  columns extend, with given pins over a part of the family.
* `FusionFieldTheory.Extension.exists_cells_of_trianglePath`: the cells of the paths of edges.
* `FusionFieldTheory.Extension.triangleValue_eq_whiskerLeft_of_path`: naturality along paths.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Pins

open MonoidalCategory CartesianMonoidalCategory

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {T : SSet.{0}}

/-- **Pins of part of a family of columns extend to the columns**, with given pins `y₀` over a
part `j` of the family. -/
theorem exists_pinned_column_family_of_part {c b : ℕ} (θ : ⦋c⦌ ⟶ ⦋b⦌)
    (hθ : (MorphismProperty.monomorphisms SSet.{0}).rlp ((Y _⦋0⦌).map θ.op))
    (v : T ⟶ (Y _⦋0⦌) _⦋b⦌) (x : T ⟶ (pinned Y _⦋0⦌) _⦋c⦌)
    (hx : x ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋c⦌) = v ≫ (Y _⦋0⦌).map θ.op)
    {T₀ : SSet.{0}} (j : T₀ ⟶ T) (hj : ∀ m, Function.Injective (j.app m))
    (y₀ : T₀ ⟶ (pinned Y _⦋0⦌) _⦋b⦌)
    (hy₀ : y₀ ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌) = j ≫ v)
    (hy₀' : y₀ ≫ (pinned Y _⦋0⦌).map θ.op = j ≫ x) :
    ∃ y : T ⟶ (pinned Y _⦋0⦌) _⦋b⦌,
      y ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌) = v ∧ y ≫ (pinned Y _⦋0⦌).map θ.op = x ∧
        j ≫ y = y₀ := by
  let πb := vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋b⦌) (0 : Fin 1)
  let πc := vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋c⦌) (0 : Fin 1)
  let sb : ((Y _⦋0⦌) _⦋b⦌) ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((Y _⦋0⦌) _⦋b⦌) :=
    vertexPower.lift _ fun _ => 𝟙 _
  have hleg : ∀ n, ((vertexLeg Y).app (op ⦋0⦌)).app n ≫
      vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌).obj n) (0 : Fin 1) = 𝟙 _ := fun n => by
    change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app n = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  let m : T ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((discreteSpace (levelPoint Y 0)).obj (op ⦋b⦌)) :=
    x ≫ marksApp (op ⦋0⦌) (op ⦋c⦌)
  have hmark : ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) ≫ πb ≫ (Y _⦋0⦌).map θ.op =
      ((markLeg Y).app (op ⦋0⦌)).app (op ⦋c⦌) ≫ πc := by
    have := congrArg (fun k => (vertexPower.obj (op ⦋0⦌)).map k ≫ πc)
      ((pointsMap (Y _⦋0⦌)).naturality θ.op)
    simp only [Functor.map_comp, Category.assoc] at this
    exact this.symm
  -- the paths of the pins of the parts, and their lifts between the columns and the marks
  let P : T ⟶ pathSpace ((Y _⦋0⦌) _⦋c⦌) :=
    x ≫ pinsApp (op ⦋0⦌) (op ⦋c⦌) ≫ (ihom Δ[1]).map πc
  let ends : Fin 2 → (T ⟶ (Y _⦋0⦌) _⦋b⦌) :=
    ![v, m ≫ ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) ≫ πb]
  have hP : ∀ i, P ≫ pathSpace.ev _ i = ends i ≫ (Y _⦋0⦌).map θ.op := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [P, Category.assoc, pathSpace.map_ev]
      rw [pinsApp_ev_zero_assoc, hleg, Category.comp_id]
      exact hx
    · simp only [P, Category.assoc, pathSpace.map_ev]
      rw [pinsApp_ev_one_assoc]
      change _ = (m ≫ _ ≫ πb) ≫ _
      simp only [m, Category.assoc, hmark]
  let P₀ : T₀ ⟶ pathSpace ((Y _⦋0⦌) _⦋b⦌) :=
    y₀ ≫ pinsApp (op ⦋0⦌) (op ⦋b⦌) ≫ (ihom Δ[1]).map πb
  have hP₀θ : P₀ ≫ (ihom Δ[1]).map ((Y _⦋0⦌).map θ.op) = j ≫ P := by
    refine Eq.trans ?_ ((congrArg (· ≫ pinsApp (op ⦋0⦌) (op ⦋c⦌) ≫ (ihom Δ[1]).map πc) hy₀').trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (y₀ ≫ ·) ?_)
    refine Eq.trans ?_ (hoPullback.map_path_assoc _ _ _
      (((vertexLeg Y).app (op ⦋0⦌)).naturality θ.op).symm
      (((markLeg Y).app (op ⦋0⦌)).naturality θ.op).symm _).symm
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg (ihom Δ[1]).map ?_)
    exact (vertexPower.map_π _ _).symm
  have hm₀ : j ≫ m = y₀ ≫ marksApp (op ⦋0⦌) (op ⦋b⦌) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy₀'.symm).trans
      ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (y₀ ≫ ·) (hoPullback.map_snd _ _ _
      (((vertexLeg Y).app (op ⦋0⦌)).naturality θ.op).symm
      (((markLeg Y).app (op ⦋0⦌)).naturality θ.op).symm)).trans ?_
    exact rfl
  have hP₀ : ∀ i, P₀ ≫ pathSpace.ev _ i = j ≫ ends i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [P₀, Category.assoc, pathSpace.map_ev]
      rw [pinsApp_ev_zero_assoc, hleg, Category.comp_id]
      exact hy₀
    · simp only [P₀, Category.assoc, pathSpace.map_ev]
      rw [pinsApp_ev_one_assoc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _ ≫ πb) hm₀.symm).trans
        (Category.assoc _ _ _))
  let Z : Fin 2 ⊕ Unit → SSet.{0} := Sum.elim (fun _ => T) (fun _ => Δ[1] ⊗ T₀)
  obtain ⟨L, hL, hLθ⟩ := SSet.exists_lift_of_family hθ (Z := Z)
    (fun i => match i with
      | .inl i => pathSpace.incl T i
      | .inr _ => Δ[1] ◁ j)
    (fun i => match i with
      | .inl i => ends i
      | .inr _ => MonoidalClosed.uncurry P₀)
    (MonoidalClosed.uncurry P)
    (fun i => match i with
      | .inl i => (hP i).symm.trans (pathSpace.comp_ev P i)
      | .inr _ => (MonoidalClosed.uncurry_natural_right _ _).symm.trans
          ((congrArg MonoidalClosed.uncurry hP₀θ).trans (MonoidalClosed.uncurry_natural_left _ _)))
    (by
      have hev : ∀ (k : Fin 2) {n} (z : T.obj n) (z' : (Δ[1] ⊗ T₀).obj n),
          (pathSpace.incl T k).app n z = (Δ[1] ◁ j).app n z' →
            (ends k).app n z = (MonoidalClosed.uncurry P₀).app n z' := by
        intro k n z z' h
        obtain rfl : z = j.app n z'.2 := congrArg Prod.snd h
        obtain ⟨a, w⟩ := z'
        obtain rfl : ((pathSpace.incl T₀ k).app n w).1 = a := congrArg Prod.fst h
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          ((hP₀ k).symm.trans (pathSpace.comp_ev P₀ k)) n) w
      rintro (i | _) (i' | _) n z z' h
      · obtain rfl : i = i' := congrArg (fun r : (Δ[1] : SSet.{0}).obj n =>
          SSet.stdSimplex.asOrderHom r 0) (congrArg Prod.fst h)
        obtain rfl : z = z' := congrArg Prod.snd h
        rfl
      · exact hev i z z' h
      · exact (hev i' z' z h.symm).symm
      · obtain rfl : z = z' := Prod.ext (congrArg Prod.fst h :) (hj n (congrArg Prod.snd h :))
        rfl)
  have hQ : ∀ i, MonoidalClosed.curry L ≫ pathSpace.ev _ i = ends i := fun i => by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    exact hL (.inl i)
  have hQ₀ : j ≫ MonoidalClosed.curry L = P₀ :=
    (MonoidalClosed.curry_natural_left j L).symm.trans
      ((congrArg MonoidalClosed.curry (hL (.inr ()))).trans (MonoidalClosed.curry_uncurry P₀))
  let p : T ⟶ pathSpace ((vertexPower.obj (op ⦋0⦌)).obj ((Y _⦋0⦌) _⦋b⦌)) :=
    MonoidalClosed.curry L ≫ (ihom Δ[1]).map sb
  have hs : ∀ (φ : T ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((Y _⦋0⦌) _⦋b⦌)),
      (φ ≫ πb) ≫ sb = φ := fun φ => vertexPower.hom_ext fun w => by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact rfl
  have h₀ : v ≫ ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) = p ≫ pathSpace.ev _ 0 := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (MonoidalClosed.curry L ≫ ·) (pathSpace.map_ev sb 0))).symm
    refine Eq.trans ?_ ((congrArg (· ≫ sb) (hQ 0)).symm.trans (Category.assoc _ _ _))
    rw [← hs (v ≫ _), Category.assoc v, hleg, Category.comp_id]
    rfl
  have h₁ : m ≫ ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) = p ≫ pathSpace.ev _ 1 := by
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (MonoidalClosed.curry L ≫ ·) (pathSpace.map_ev sb 1))).symm
    refine Eq.trans ?_ ((congrArg (· ≫ sb) (hQ 1)).symm.trans (Category.assoc _ _ _))
    rw [← hs (m ≫ _), Category.assoc m]
    rfl
  let φ : T ⟶ (pinned Y _⦋0⦌) _⦋b⦌ := hoPullback.mk v m p h₀ h₁
  refine ⟨φ, hoPullback.mk_fst _ _ _ _ _, pinned_hom_ext_components ?_ ?_ ?_,
    pinned_hom_ext_components ?_ ?_ ?_⟩
  rotate_left 3
  · exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (hoPullback.mk_fst v m p h₀ h₁)).trans
      hy₀.symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) (hoPullback.mk_snd v m p h₀ h₁)).trans hm₀)
  · refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·)
      (hoPullback.mk_path v m p h₀ h₁)).trans (pathSpace_power_hom_ext fun w => ?_))
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ hQ₀
    simp only [p, Category.assoc, ← Functor.map_comp]
    rw [vertexPower.lift_π]
    simp
  · rw [Category.assoc, ((pinnedι Y).app (op ⦋0⦌)).naturality θ.op, ← Category.assoc]
    exact (congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _)).trans hx.symm
  · rw [Category.assoc]
    refine (congrArg (φ ≫ ·) (hoPullback.map_snd _ _ _
      (((vertexLeg Y).app (op ⦋0⦌)).naturality θ.op).symm
      (((markLeg Y).app (op ⦋0⦌)).naturality θ.op).symm)).trans ?_
    exact (hoPullback.mk_snd_assoc _ _ _ _ _ _).trans rfl
  · rw [Category.assoc]
    refine (congrArg (φ ≫ ·) (hoPullback.map_path _ _ _
      (((vertexLeg Y).app (op ⦋0⦌)).naturality θ.op).symm
      (((markLeg Y).app (op ⦋0⦌)).naturality θ.op).symm)).trans
      ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans ?_)
    refine pathSpace_power_hom_ext fun w => ?_
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp only [p, Category.assoc, ← Functor.map_comp]
    have e : sb ≫ (vertexPower.obj (op ⦋0⦌)).map ((Y _⦋0⦌).map θ.op) ≫ πc =
        (Y _⦋0⦌).map θ.op := by
      rw [vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, Category.id_comp]
    refine (congrArg (MonoidalClosed.curry L ≫ ·) ?_).trans
      ((MonoidalClosed.curry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.curry hLθ).trans (MonoidalClosed.curry_uncurry P)))
    exact congrArg _ e

end Pins

section Cells

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {ω ω' : levelPoint W 2}
  {r r' : levelPoint W 1} {q q' : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
  {Γ : (Δ[1] : SSet.{0}) ⟶ (W _⦋2⦌) _⦋0⦌} {Q : (Δ[1] : SSet.{0}) ⟶ (W _⦋1⦌) _⦋1⦌}
  (hΓ₀ : intervalVertex 0 ≫ Γ = SSet.const ω) (hΓ₁ : intervalVertex 1 ≫ Γ = SSet.const ω')
  (hQ₀ : intervalVertex 0 ≫ Q = SSet.const q) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const q')
  (hQ : Q ≫ (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
    Γ ≫ (W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
  {v : h.isPinned.Cell (edgeOf W ω 0 2) r} (hv : HoPoint.arrow v = HoArrow.ofEdge q)
  {v' : h.isPinned.Cell (edgeOf W ω' 0 2) r'} (hv' : HoPoint.arrow v' = HoArrow.ofEdge q')

include hΓ₀ hΓ₁ hQ₀ hQ₁ hQ hv hv'

/-- **The cells of a path of lax triangles.** The arrows of the paths of the short sides and of
the tops are invertible cells, and the first two pasted carry the square at the end to the square
at the start followed by the last. -/
theorem exists_cells_of_trianglePath :
    ∃ (w₀ : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1))
      (w₁ : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω' 1 2)) (e : h.isPinned.Cell r r'),
      IsIso w₀ ∧ IsIso w₁ ∧ IsIso e ∧
      HoPoint.arrow w₀ = (pathArrow (Γ ≫ (W.map (SimplexCategory.δ (2 : Fin 3)).op).app
        (op ⦋0⦌))).map (constMap (W _⦋1⦌)) ∧
      HoPoint.arrow w₁ = (pathArrow (Γ ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app
        (op ⦋0⦌))).map (constMap (W _⦋1⦌)) ∧
      HoPoint.arrow e = (pathArrow (Q ≫ (W _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap (W _⦋1⦌)) ∧
      paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) w₀ w₁ ≫ v' = v ≫ e := by
  have hend : ∀ {i : Fin 2} {c}, intervalVertex i ≫ Q = SSet.const c →
      pathEnd (Q ≫ (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) i =
        edgeTarget (W _⦋1⦌) c := fun {i c} hc => by
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const _)
    rw [← Category.assoc, hc, SSet.const_comp]
  obtain ⟨e, he⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1)
    ((pathArrow (Q ≫ (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map
      (constMap (W _⦋1⦌))) (p := ⟨r⟩) (q := ⟨r'⟩)
    ((constMap_app_zero_apply _ _).trans
      ((hend hQ₀).trans (congrArg (fun a : HoArrow _ => a.tgt) hv).symm))
    ((constMap_app_zero_apply _ _).trans
      ((hend hQ₁).trans (congrArg (fun a : HoArrow _ => a.tgt) hv').symm))
  obtain ⟨T, hface⟩ := exists_cell_of_trianglePath h.isPinned hΓ₀ hΓ₁
  have hlong := hface _ (IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 3) ≤ 1) (by decide))
    (IsPinned.levelMap_δ_one ω' (by decide : (0 : Fin 3) ≤ 1) (by decide))
  rw [← paste_eq_face h.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
    (hjk' := (by decide : (1 : Fin 3) ≤ 2)) T rfl rfl] at hlong
  exact ⟨_, _, e, isIso_of_arrow_pathArrow _ _ (hface _ _ _),
    isIso_of_arrow_pathArrow _ _ (hface _ _ _), isIso_of_arrow_pathArrow _ _ he,
    hface _ _ _, hface _ _ _, he,
    (HoPoint.comp_eq_comp_of_edgePath Q hQ₀ hQ₁ _ _ hQ.symm rfl v hv v' hv' _ hlong e he).symm⟩

/-- **Naturality along paths.** With the cells of the paths of the first sides and of the tops in
the first value and `η` the cell of the path of the second sides, the first value is `η` beside
the first side followed by the second value. -/
theorem triangleValue_eq_whiskerLeft_of_path {a b c : MarkedBicat h} {F : a ⟶ b} {g g' : b ⟶ c}
    {F' : a ⟶ c} {w₀ : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1)} [IsIso w₀]
    (hw₀ : HoPoint.arrow w₀ = (pathArrow (Γ ≫ (W.map (SimplexCategory.δ (2 : Fin 3)).op).app
      (op ⦋0⦌))).map (constMap (W _⦋1⦌)))
    {w₁ : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω' 1 2)}
    (hw₁ : HoPoint.arrow w₁ = (pathArrow (Γ ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app
      (op ⦋0⦌))).map (constMap (W _⦋1⦌)))
    {e : h.isPinned.Cell r r'} (he : HoPoint.arrow e = (pathArrow (Q ≫ (W _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap (W _⦋1⦌)))
    (c₀' : h.isPinned.Cell (edgeOf W ω' 0 1) F.edge) [IsIso c₀']
    (c₁ : h.isPinned.Cell (edgeOf W ω 1 2) g.edge) [IsIso c₁]
    (c₁' : h.isPinned.Cell (edgeOf W ω' 1 2) g'.edge) [IsIso c₁']
    (η : g ⟶ g') (hη : w₁ ≫ c₁' = c₁ ≫ η) (c' : h.isPinned.Cell r' F'.edge) :
    triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) (w₀ ≫ c₀') c₁
        (v ≫ e ≫ c') =
      F ◁ η ≫ triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀' c₁'
        (v' ≫ c') := by
  obtain ⟨w₀', w₁', e', -, -, -, h₀, h₁, h₂, hp⟩ :=
    exists_cells_of_trianglePath (h := h) hΓ₀ hΓ₁ hQ₀ hQ₁ hQ hv hv'
  rw [show w₀' = w₀ from HoPoint.arrow_injective (h₀.trans hw₀.symm),
    show w₁' = w₁ from HoPoint.arrow_injective (h₁.trans hw₁.symm),
    show e' = e from HoPoint.arrow_injective (h₂.trans he.symm)] at hp
  refine triangleValue_eq_whiskerLeft (h := h) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
    (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (w₀ ≫ c₀') c₁ (v ≫ e ≫ c') c₀' c₁' (v' ≫ c')
    w₀ w₁ η rfl hη
    ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c') hp).trans (Category.assoc v e c'))

end Cells

end FusionFieldTheory.Extension
