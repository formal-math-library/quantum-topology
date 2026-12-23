import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine
import Canon.CobordismProgram.Strata.Proofs.Excision.WallRegions
import Canon.CobordismProgram.Wall.Proofs.Halves.PlaceExcision

/-!
# The two halves cover the sliced bordisms with walls

Positivity at the last vector makes sliced bordisms with walls cross the wall, so two open
conditions on the first coordinate and the last times covering a third give excision.  At each
point the last times lie in one of the two open halves, on the wall since the last vector leaves
it.  So the bordisms inside one half
include locally in all sliced bordisms with walls.

## Main results

* `CobordismProgram.Walls.isLocal_union_slicedWallSubOn`: excision for two open conditions.
* `CobordismProgram.Walls.isLocal_union_halves`: the cover.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism Matrix
open CobordismLow (Local.Sub Local.IsLocal Local.Sub.union Local.Sub.homOfLE Local.Sub.inter
  Opens.fieldBord Opens.value)
open CobordismGeneral.Slices (slicedType)

noncomputable section

namespace CobordismProgram.Walls

variable {n k : ℕ} {K L M : ℝ → (Fin (n + 1) → ℝ) → Prop}

/-- An open condition on the first coordinate and the last times gives open conditions on sliced
values. -/
theorem isOpen_slicePlace (hK : IsOpen (Set.ofPred fun z : ℝ × (Fin (n + 1) → ℝ) ↦ K z.1 z.2)) :
    IsOpen (Set.ofPred (slicePlace (n := n) K)) := by
  have hx : Continuous fun z : Ambient n × (slicedType n).Value ↦ wallCoord z.1 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
  have hd : Continuous fun z : Ambient n × (slicedType n).Value ↦
      wallDiff z.2.1 (Fin.last n) :=
    (continuous_apply 0).comp (continuous_fst.comp ((continuous_apply (Fin.last n)).comp
      (continuous_fst.comp continuous_snd)))
  have hb : Continuous fun z : Ambient n × (slicedType n).Value ↦ z.2.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have e : Set.ofPred (slicePlace (n := n) K) =
      (Set.ofPred (fun z : Ambient n × (slicedType n).Value ↦ wallCoord z.1 ≠ 0) ∪
        Set.ofPred fun z ↦ 0 < wallDiff z.2.1 (Fin.last n)) ∩
        (fun z ↦ (wallCoord z.1, z.2.2.1)) ⁻¹' Set.ofPred fun w ↦ K w.1 w.2 :=
    Set.ext fun z ↦ and_congr imp_iff_not_or Iff.rfl
  rw [e]
  exact ((isOpen_ne_fun hx continuous_const).union (isOpen_lt continuous_const hd)).inter
    (hK.preimage (hx.prodMk hb))

/-- The condition of a half is open. -/
theorem isOpen_inWallHalf (ε : ℝ) :
    IsOpen (Set.ofPred fun z : ℝ × (Fin (k + 1 + 1) → ℝ) ↦ InWallHalf ε z.1 z.2) := by
  refine isOpen_lt continuous_const ?_
  unfold halfWeight
  fun_prop

/-- Positivity at the last vector makes sliced values cross the wall. -/
theorem crossesWall_slicePlace (K : ℝ → (Fin (n + 1) → ℝ) → Prop) :
    CrossesWall (D := slicedType n) (slicePlace K) := fun _ z hW hz h0 ↦
  ⟨z.2.1 (Fin.last n), hW.1 ▸ Submodule.subset_span ⟨_, rfl⟩, (hz.1 h0).ne'⟩

/-- **Excision for two open conditions on sliced bordisms with walls.** When two open conditions
on the first coordinate and the last times cover a third one at the points of sliced bordisms with
walls, the bordisms inside one of the two include locally in those inside the third. -/
theorem isLocal_union_slicedWallSubOn
    (hK : IsOpen (Set.ofPred fun z : ℝ × (Fin (n + 1) → ℝ) ↦ K z.1 z.2))
    (hL : IsOpen (Set.ofPred fun z : ℝ × (Fin (n + 1) → ℝ) ↦ L z.1 z.2))
    (hM : IsOpen (Set.ofPred fun z : ℝ × (Fin (n + 1) → ℝ) ↦ M z.1 z.2))
    (hle : Local.Sub.union (slicedWallSubOn K) (slicedWallSubOn L) ≤ slicedWallSubOn M)
    (hcov : ∀ {m : ℕ} {d : Fin n → ℕ} (σ : StructuredFamily (fieldStructure (slicedType n)) m d ⦋0⦌)
      (p : σ.family.total), slicePlace M (atPlace σ p) →
        K (wallCoord p.1.1) (Opens.value σ p).2.1 ∨ L (wallCoord p.1.1) (Opens.value σ p).2.1) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have key : ∀ A B S : Local.Sub (Opens.fieldBord (slicedType n)), A = slicedWallSubOn K →
      B = slicedWallSubOn L → S = slicedWallSubOn M →
      (∀ hle : Local.Sub.union A B ≤ S, Local.IsLocal (Local.Sub.homOfLE hle)) →
        Local.IsLocal (Local.Sub.homOfLE hle) := by
    rintro A B S rfl rfl rfl hl
    exact hl _
  exact key _ _ _ (slicePlaceSub_eq K) (slicePlaceSub_eq L) (slicePlaceSub_eq M) fun hle ↦
    isLocal_union_placeSub (isOpen_slicePlace hK) (isOpen_slicePlace hL) (isOpen_slicePlace hM)
      (crossesWall_slicePlace M) hle fun σ p hp ↦
        (hcov σ p hp).imp (fun h ↦ ⟨hp.1, h⟩) fun h ↦ ⟨hp.1, h⟩

/-- **At each point of a sliced bordism with walls the last times lie in one of the two
halves.** -/
theorem inWallHalf_or {m : ℕ} {d : Fin (k + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (slicedType (k + 1))) m d a) (p : σ.family.total)
    (h : slicePlace (fun _ _ ↦ True) (atPlace σ p)) :
    InWallHalf (-1) (wallCoord p.1.1) (Opens.value σ p).2.1 ∨
      InWallHalf 1 (wallCoord p.1.1) (Opens.value σ p).2.1 := by
  obtain ⟨-, hsum, -⟩ := (σ.str : TangentField _ σ.family.total).isAdmissible p
  rcases hx : Opens.value σ p with ⟨v, b⟩
  simp only [inWallHalf_iff]
  by_contra hn
  push Not at hn
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, -, -⟩⟩ := hn
  have hh : b.1 (heightIndex k) = 0 := by linarith
  have hz : ∀ i : Fin (k + 1), b.1 i.castSucc = 0 := Fin.lastCases hh h₂
  refine b.2 (funext (Fin.lastCases ?_ hz))
  by_contra hl
  have h0 : wallCoord p.1.1 = 0 := by_contra fun h0 ↦ hl (h₃ h0)
  have hd : 0 < wallDiff v (Fin.last (k + 1)) := by
    have := h.1 h0
    rwa [show (atPlace σ p).2 = (v, b) from hx] at this
  rw [show (σ.str : TangentField _ σ.family.total).value p = (v, b) from hx] at hsum
  have he := congrArg wallCoord hsum
  rw [wallCoord_sum, dotProduct, Fin.sum_univ_castSucc] at he
  simp [hz, wallCoord, hd.ne'] at he
  exact hl he

/-- The halves are among all sliced bordisms with walls. -/
theorem slicedWallSubOn_le {n : ℕ} {K : ℝ → (Fin (n + 1) → ℝ) → Prop} :
    slicedWallSubOn (n := n) K ≤ slicedWallSub n :=
  fun _ _ _ h ↦ ⟨h.1, h.2.1, fun _ ↦ trivial⟩

/-- The bordisms inside one half are among all sliced bordisms with walls. -/
theorem union_halves_le :
    Local.Sub.union (slicedWallSubOn (n := k + 1) (InWallHalf (-1)))
      (slicedWallSubOn (InWallHalf 1)) ≤ slicedWallSub (k + 1) :=
  fun _ _ _ h ↦ h.elim (fun h ↦ slicedWallSubOn_le _ h) fun h ↦ slicedWallSubOn_le _ h

/-- **The two halves cover locally.** -/
theorem isLocal_union_halves : Local.IsLocal (Local.Sub.homOfLE (union_halves_le (k := k))) :=
  isLocal_union_slicedWallSubOn (isOpen_inWallHalf (-1)) (isOpen_inWallHalf 1)
    (M := fun _ _ ↦ True) isOpen_univ _ inWallHalf_or

end CobordismProgram.Walls
