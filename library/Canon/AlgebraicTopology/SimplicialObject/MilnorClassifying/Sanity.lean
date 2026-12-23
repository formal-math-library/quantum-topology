import Canon.AlgebraicTopology.SimplicialObject.MilnorClassifying
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for Milnor's simplicial classifying space

Faces, degeneracies and vertices of `BG•`, its description as a quotient, and values for the
symmetric group on three letters.
-/

namespace CategoryTheory.GrpObj.MilnorClassifyingSanity

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonObj

universe u v

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  (G : C) [GrpObj G]

/-- There is a single vertex. -/
theorem classifyingSimplicial_vertex :
    Nonempty (IsTerminal ((classifyingSimplicial G) _⦋0⦌)) :=
  ⟨IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => i.elim0)
    fun _ _ => Pi.hom_ext _ _ fun i => i.elim0⟩

/-- Deleting the entry `i` of a representative gives the face `i` of its orbit. -/
theorem classifyingSimplicial_face (n : ℕ) (i : Fin (n + 2)) :
    (Pi.lift fun j : Fin (n + 1) => Pi.π (fun _ : Fin (n + 2) => G) (i.succAbove j)) ≫
        (classifyingProjection G).app (op ⦋n⦌) =
      (classifyingProjection G).app (op ⦋n + 1⦌) ≫ (classifyingSimplicial G).δ i :=
  (classifyingProjection G).naturality (SimplexCategory.δ i).op

/-- The zeroth face of a 2-simplex `(g₁, g₂)` is `g₁⁻¹ g₂`. -/
theorem classifyingSimplicial_δ_zero :
    ((classifyingSimplicial G).δ (n := 1) 0 ≫ Pi.π (fun _ : Fin 1 => G) 0 :
      (∏ᶜ fun _ : Fin 2 => G) ⟶ G) =
      (Pi.π (fun _ : Fin 2 => G) 0)⁻¹ * Pi.π (fun _ : Fin 2 => G) 1 := by
  change orbitCoord G (fun k => homogeneousEntry G 2
    ((SimplexCategory.δ (0 : Fin 3)).toOrderHom k)) ≫ Pi.π (fun _ : Fin 1 => G) 0 = _
  rw [orbitCoord, Pi.lift_π]
  rfl

/-- The first face of a 2-simplex `(g₁, g₂)` is `g₂`. -/
theorem classifyingSimplicial_δ_one :
    ((classifyingSimplicial G).δ (n := 1) 1 ≫ Pi.π (fun _ : Fin 1 => G) 0 :
      (∏ᶜ fun _ : Fin 2 => G) ⟶ G) = Pi.π (fun _ : Fin 2 => G) 1 := by
  change orbitCoord G (fun k => homogeneousEntry G 2
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom k)) ≫ Pi.π (fun _ : Fin 1 => G) 0 = _
  rw [orbitCoord, Pi.lift_π]
  change (homogeneousEntry G 2 0)⁻¹ * homogeneousEntry G 2 (Fin.succ 1) = _
  rw [homogeneousEntry_zero, homogeneousEntry_succ, inv_one, _root_.one_mul]

/-- The degenerate edge at the vertex has coordinate `1`. -/
theorem classifyingSimplicial_σ_zero :
    ((classifyingSimplicial G).σ (n := 0) 0 ≫ Pi.π (fun _ : Fin 1 => G) 0 :
      (∏ᶜ fun _ : Fin 0 => G) ⟶ G) = 1 := by
  change orbitCoord G (fun k => homogeneousEntry G 0
    ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k)) ≫ Pi.π (fun _ : Fin 1 => G) 0 = _
  rw [orbitCoord, Pi.lift_π]
  exact inv_mul_cancel _

/-- The set of `n`-simplices is the quotient of `G^{n+1}` by simultaneous left multiplication. -/
theorem classifyingSimplicial_quotient (n : ℕ) : Nonempty (IsColimit (classifyingCofork G n)) :=
  ⟨isColimitClassifyingCofork G n⟩

end General

section Groups

variable (H : Type u) [Group H]

/-- A group as a group object of types. -/
noncomputable abbrev groupObj : Grp (Type u) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of H)

/-- The `j`-th coordinate of the orbit of a point of `H^{n+1}`. -/
noncomputable def coord {n : ℕ} (x : Fin (n + 1) → H) (j : Fin n) : H :=
  Pi.π (fun _ : Fin n => (groupObj H).X) j
    ((classifyingProjection (groupObj H).X).app (op ⦋n⦌)
      ((Types.productIso fun _ : Fin (n + 1) => H).inv x))

theorem coord_eq {n : ℕ} (x : Fin (n + 1) → H) (j : Fin n) :
    coord H x j = (x 0)⁻¹ * x j.succ := by
  refine (Types.pi_lift_π_apply (fun _ : Fin n => (groupObj H).X)
    (fun j : Fin n => (Pi.π (fun _ : Fin (n + 1) => (groupObj H).X) 0)⁻¹ * Pi.π _ j.succ) j
    ((Types.productIso fun _ : Fin (n + 1) => H).inv x)).trans ?_
  exact congrArg₂ (fun a b : H => a⁻¹ * b)
    (Types.productIso_inv_comp_π_apply (fun _ : Fin (n + 1) => H) 0 x)
    (Types.productIso_inv_comp_π_apply (fun _ : Fin (n + 1) => H) j.succ x)

/-- Two representatives have one orbit exactly when a left multiplication carries one to the
other. -/
theorem coord_eq_iff {n : ℕ} (x y : Fin (n + 1) → H) :
    coord H x = coord H y ↔ ∃ g : H, ∀ j, y j = g * x j := by
  constructor
  · intro h
    refine ⟨y 0 * (x 0)⁻¹, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => rw [inv_mul_cancel_right]
    | succ j =>
      have hj := congrFun h j
      rw [coord_eq, coord_eq] at hj
      rw [_root_.mul_assoc, hj, mul_inv_cancel_left]
  · rintro ⟨g, hg⟩
    funext j
    rw [coord_eq, coord_eq, hg 0, hg j.succ, _root_.mul_inv_rev, _root_.mul_assoc,
      inv_mul_cancel_left]

/-- In `S₃` the orbit of (rotation, transposition of `0`, `1`) is the transposition of `1`, `2`. -/
theorem coord_perm :
    coord (Equiv.Perm (Fin 3)) ![finRotate 3, Equiv.swap 0 1] 0 = Equiv.swap 1 2 := by
  rw [coord_eq]
  decide

/-- In `S₃` simultaneous right multiplication can change the orbit. -/
theorem coord_perm_right :
    coord (Equiv.Perm (Fin 3)) ![finRotate 3, Equiv.swap 0 1] 0 ≠
      coord (Equiv.Perm (Fin 3))
        ![finRotate 3 * finRotate 3, Equiv.swap 0 1 * finRotate 3] 0 := by
  rw [coord_eq, coord_eq]
  decide

end Groups

end CategoryTheory.GrpObj.MilnorClassifyingSanity
