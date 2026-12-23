/-
Systems of tetrahedra from a gluing that explains all equal points.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex

/-!
# Systems from gluings

When the faces are glued in pairs and two tetrahedra have a common point only through a chain of
glued faces, points of open tetrahedra and open faces are identified by single gluings only.  So
this condition alone makes a system, and the system is glued.

## Main definitions

* `FieldTheoryResults.Orbifold.FaceStep`: a step across a glued face.
* `FieldTheoryResults.Orbifold.systemOfGluing`: the system.

## Main results

* `FieldTheoryResults.Orbifold.eq_or_mate_of_eqvGen`: chains of steps from open tetrahedra and open faces.
* `FieldTheoryResults.Orbifold.isGlued_systemOfGluing`: the system is glued.
-/

open Set Function DefectTQFT
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- A step across a glued face. -/
def FaceStep (mate : Fin n × Fin 4 → Option (Fin n × Fin 4))
    (x x' : Fin n × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ j j' q, mate (x.1, j) = some (x'.1, j') ∧ x.2 = stdSimplex.map (Fin.succAbove j) q ∧
    x'.2 = stdSimplex.map (Fin.succAbove j') q

variable {mate : Fin n × Fin 4 → Option (Fin n × Fin 4)}

/-- Steps back are steps. -/
theorem FaceStep.symm (hsymm : ∀ a b, mate a = some b → mate b = some a)
    {x x' : Fin n × stdSimplex ℝ (Fin 4)} (h : FaceStep mate x x') : FaceStep mate x' x := by
  obtain ⟨j, j', q, hm, hx, hx'⟩ := h
  exact ⟨j', j, q, hsymm _ _ hm, hx', hx⟩

/-- **Open tetrahedra and open faces** are left by single steps only. -/
theorem eq_or_mate_of_eqvGen (hsymm : ∀ a b, mate a = some b → mate b = some a)
    {t t' : Fin n} {y y' : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1)
    (h : EqvGen (FaceStep mate) (t, y) (t', y')) :
    (t = t' ∧ y = y') ∨ ∃ j j', mate (t, j) = some (t', j') ∧ y j = 0 ∧ y' j' = 0 ∧
      ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
  let C : Fin n × stdSimplex ℝ (Fin 4) → Prop := fun z => (t = z.1 ∧ y = z.2) ∨
    ∃ j j', mate (t, j) = some (z.1, j') ∧ y j = 0 ∧ z.2 j' = 0 ∧
      ∀ i, y (j.succAbove i) = z.2 (j'.succAbove i)
  have one : ∀ {j l}, y j = 0 → y l = 0 → j = l := fun {j l} hj hl =>
    Finset.card_le_one.1 hy j (by simp [hj]) l (by simp [hl])
  have closed : ∀ z z', FaceStep mate z z' → C z → C z' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨j, j', q, hm, hv, hv'⟩ hC
    obtain rfl : v = stdSimplex.map j.succAbove q := hv
    obtain rfl : v' = stdSimplex.map j'.succAbove q := hv'
    rcases hC with ⟨rfl, rfl⟩ | ⟨k, k', hk, hyk, hvk, hi⟩
    · exact Or.inr ⟨j, j', hm, stdSimplex.map_succAbove_apply_self j q,
        stdSimplex.map_succAbove_apply_self j' q, fun i =>
          (stdSimplex.map_succAbove_apply j q i).trans
            (stdSimplex.map_succAbove_apply j' q i).symm⟩
    · obtain rfl : j = k' := by
        by_contra hne
        obtain ⟨i, hi'⟩ := Fin.exists_succAbove_eq hne
        have hz := hi i
        rw [hi'] at hz
        exact Fin.succAbove_ne k i
          (one (hz.trans (stdSimplex.map_succAbove_apply_self j q)) hyk)
      obtain ⟨rfl, rfl⟩ : u' = t ∧ j' = k :=
        Prod.mk.inj (Option.some.inj (hm.symm.trans (hsymm _ _ hk)))
      refine Or.inl ⟨rfl, Subtype.ext (funext fun l => ?_)⟩
      rcases Fin.eq_self_or_eq_succAbove j' l with rfl | ⟨i, rfl⟩
      · exact hyk.trans (stdSimplex.map_succAbove_apply_self _ q).symm
      · exact (hi i).trans ((stdSimplex.map_succAbove_apply j q i).trans
          (stdSimplex.map_succAbove_apply j' q i).symm)
  suffices H : ∀ z z', EqvGen (FaceStep mate) z z' → (C z ↔ C z') from
    (H _ _ h).1 (Or.inl ⟨rfl, rfl⟩)
  intro z z' hz
  induction hz with
  | rel a b hab => exact ⟨closed a b hab, closed b a (hab.symm hsymm)⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {W : Type} [TopologicalSpace W] {B : Set W}
  (cell : Fin n → C(stdSimplex ℝ (Fin 4), W)) (positive : Fin n → Bool)
  (mate : Fin n × Fin 4 → Option (Fin n × Fin 4))
  (mate_symm : ∀ a b, mate a = some b → mate b = some a) (mate_ne : ∀ a, mate a ≠ some a)
  (cell_face : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 3),
    cell a.1 (stdSimplex.map a.2.succAbove q) = cell b.1 (stdSimplex.map b.2.succAbove q))
  (direction : ∀ a b, mate a = some b →
    (positive a.1 == DualModel.isUpper a.2) = !(positive b.1 == DualModel.isUpper b.2))
  (glued : ∀ x x' : Fin n × stdSimplex ℝ (Fin 4), cell x.1 x.2 = cell x'.1 x'.2 →
    EqvGen (FaceStep mate) x x')
  (cell_surjective : ∀ x, ∃ t y, cell t y = x)
  (mem_boundary : ∀ (t : Fin n) (y : stdSimplex ℝ (Fin 4)),
    (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (cell t y ∈ B ↔ ∃ j, y j = 0 ∧ mate (t, j) = none))

/-- The system of a gluing that explains all equal points. -/
def systemOfGluing : TetraSystem W B where
  card := n
  cell := cell
  positive := positive
  mate := mate
  mate_symm := mate_symm
  mate_ne := mate_ne
  cell_face := cell_face
  direction := direction
  cell_injective t t' y y' hy h := eq_or_mate_of_eqvGen mate_symm hy (glued (t, y) (t', y') h)
  cell_surjective := cell_surjective
  mem_boundary := mem_boundary

/-- The system of such a gluing is glued. -/
theorem isGlued_systemOfGluing : (systemOfGluing cell positive mate mate_symm mate_ne cell_face
    direction glued cell_surjective mem_boundary).IsGlued :=
  glued

end FieldTheoryResults.Orbifold
