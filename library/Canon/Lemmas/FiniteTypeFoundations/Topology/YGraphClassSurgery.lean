/-
In a Y-equivalence class surgery along disjoint Y-graphs has one result, again in the class.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.Topology.YSurgeryLagrangian

/-!
# Surgery inside a Y-equivalence class

The Lagrangian cobordisms Y-equivalent to a Lagrangian cobordism contain,
with each member, exactly one result of surgery along every finite family of disjoint Y-graphs
in it.

## Main results

* `FiniteTypeFoundations.exists_isLagrangian_of_reflTransGen`: what is reached is Lagrangian.
* `FiniteTypeFoundations.eqvGen_of_reflTransGen`: what is reached is Y-equivalent.
* `FiniteTypeFoundations.existsUnique_yGraphClass_isSurgeryAlong`.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- What surgeries along Y-graphs reach from a Lagrangian cobordism is Lagrangian. -/
theorem exists_isLagrangian_of_reflTransGen {a b : CobordismClass g f}
    (h : Relation.ReflTransGen (fun a b : CobordismClass g f => ∃ A B : Cobordism g f,
      Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYGraphSurgery B) a b)
    (ha : ∃ A : Cobordism g f, Quot.mk _ A = a ∧ A.IsLagrangian) :
    ∃ B : Cobordism g f, Quot.mk _ B = b ∧ B.IsLagrangian := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih =>
    obtain ⟨A, B, hA, hB, hAB⟩ := hstep
    obtain ⟨A', hA', hL⟩ := ih
    exact ⟨B, hB, hAB.isLagrangian
      (hL.of_equivalent (Cobordism.equivalent_of_mk_eq (hA'.trans hA.symm)))⟩

/-- What surgeries along Y-graphs reach is Y-equivalent. -/
theorem eqvGen_of_reflTransGen {a b : CobordismClass g f}
    (h : Relation.ReflTransGen (fun a b : CobordismClass g f => ∃ A B : Cobordism g f,
      Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYGraphSurgery B) a b) :
    Relation.EqvGen (fun a b : CobordismClass g f => ∃ A B : Cobordism g f,
      Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYGraphSurgery B) a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

/-- **Surgery along disjoint Y-graphs inside a Y-equivalence class has exactly one result.** -/
theorem existsUnique_yGraphClass_isSurgeryAlong {M₀ : LagrangianClass g f}
    (c : yGraphClass M₀) {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1)
    (P : Cobordism.InteriorPiece M) {k : ℕ}
    {G : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin k → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃! d : yGraphClass M₀, ∃ R : Cobordism g f, Quot.mk _ R = d.1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2) R := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hκ := isFramedTubes_sigma (fun i => (hG i).2) hd
  obtain ⟨R, hR⟩ := M.exists_isSurgeryAlong P hκ
  have hreach : Relation.ReflTransGen (fun a b : CobordismClass g f => ∃ A B : Cobordism g f,
      Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYGraphSurgery B) c.1.1 (Quot.mk _ R) :=
    hM ▸ hR.reflTransGen hG hd
  refine ⟨⟨⟨Quot.mk _ R, exists_isLagrangian_of_reflTransGen hreach c.1.2⟩,
    Relation.EqvGen.trans _ _ _ c.2 (eqvGen_of_reflTransGen hreach)⟩,
    ⟨R, rfl, hR⟩, ?_⟩
  rintro d ⟨R', hR', hR''⟩
  exact Subtype.ext (Subtype.ext (hR'.symm.trans
    (Quot.sound (hR''.equivalent_of_isFramedTubes hκ hR))))

end FiniteTypeFoundations
