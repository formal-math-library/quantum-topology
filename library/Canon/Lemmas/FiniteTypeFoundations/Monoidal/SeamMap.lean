/-
The seam of two cubes, moved to the seam of two summands.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.InterchangeSide

/-!
# The seam of juxtaposed cubes

Two cubes side by side meet over the middle of the first axis.  A homeomorphism of the boundary of
the cube, horizontal along the first axis, carries the seam of the sum of `F_g`, `F_h` on the top
and of `F_f`, `F_k` on the bottom, straight on the side, to that middle seam.

## Main results

* `FiniteTypeFoundations.exists_cubeSeamMap`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- **The seam of the summands goes to the middle seam.** -/
theorem exists_cubeSeamMap (g f h k : ℕ) :
    ∃ e : modelSurface 0 0 ≃ₜ modelSurface 0 0,
      (∀ p : modelSurface 0 0, (e p : Space) 1 = (p : Space) 1 ∧
        (e p : Space) 2 = (p : Space) 2) ∧
      (∀ (p : modelSurface 0 0) x, x ∈ Icc (-1 : ℝ) 1 →
        (p : Space) 0 = sideLeftCoord g f h k x ((p : Space) 2) →
        (e p : Space) 0 = leftCoord 0 0 x) ∧
      ∀ (p : modelSurface 0 0) x, x ∈ Icc (-1 : ℝ) 1 →
        (p : Space) 0 = sideRightCoord g f h k x ((p : Space) 2) →
        (e p : Space) 0 = rightCoord 0 0 x := by
  let cL : Icc (-1 : ℝ) 1 × (Icc (-1 : ℝ) 1 × I) → ℝ := fun p =>
    (p.2.2 : ℝ) * sideLeftCoord g f h k p.1 p.2.1 + (1 - (p.2.2 : ℝ)) * leftCoord 0 0 p.1
  let cR : Icc (-1 : ℝ) 1 × (Icc (-1 : ℝ) 1 × I) → ℝ := fun p =>
    (p.2.2 : ℝ) * sideRightCoord g f h k p.1 p.2.1 + (1 - (p.2.2 : ℝ)) * rightCoord 0 0 p.1
  have hmL : ∀ b : Icc (-1 : ℝ) 1 × I, StrictMono fun x : ℝ =>
      (b.2 : ℝ) * sideLeftCoord g f h k x b.1 + (1 - (b.2 : ℝ)) * leftCoord 0 0 x := fun b =>
    strictMono_mean (strictMono_sideLeftCoord (abs_le.2 b.1.2)) (strictMono_leftCoord 0 0)
      b.2.2.1 b.2.2.2
  have hmR : ∀ b : Icc (-1 : ℝ) 1 × I, StrictMono fun x : ℝ =>
      (b.2 : ℝ) * sideRightCoord g f h k x b.1 + (1 - (b.2 : ℝ)) * rightCoord 0 0 x := fun b =>
    strictMono_mean (strictMono_sideRightCoord (abs_le.2 b.1.2)) (strictMono_rightCoord 0 0)
      b.2.2.1 b.2.2.2
  have hL0 : ∀ b : Icc (-1 : ℝ) 1 × I, cL (⟨-1, by simp⟩, b) = -1 := fun b => by
    simp only [cL, sideLeftCoord_neg_one, leftCoord_neg_one]
    ring
  have hR1 : ∀ b : Icc (-1 : ℝ) 1 × I, cR (⟨1, by simp⟩, b) = 1 := fun b => by
    simp only [cR, sideRightCoord_one, rightCoord_one]
    ring
  have hLR : ∀ b : Icc (-1 : ℝ) 1 × I, cL (⟨1, by simp⟩, b) = cR (⟨-1, by simp⟩, b) := fun b => by
    simp only [cL, cR, sideLeftCoord_one_eq, leftCoord_one_eq]
  have hIL : ∀ p, cL p ∈ Icc (-1 : ℝ) 1 := fun ⟨x, b⟩ => by
    refine ⟨(hL0 b).symm.le.trans ((hmL b).monotone x.2.1), ((hmL b).monotone x.2.2).trans ?_⟩
    show cL (⟨1, by simp⟩, b) ≤ 1
    rw [hLR]
    exact ((hmR b).monotone (by norm_num : (-1 : ℝ) ≤ 1)).trans (hR1 b).le
  have hIR : ∀ p, cR p ∈ Icc (-1 : ℝ) 1 := fun ⟨x, b⟩ => by
    refine ⟨le_trans ?_ ((hmR b).monotone x.2.1), ((hmR b).monotone x.2.2).trans (hR1 b).le⟩
    show -1 ≤ cR (⟨-1, by simp⟩, b)
    rw [← hLR]
    exact (hL0 b).symm.le.trans ((hmL b).monotone (by norm_num : (-1 : ℝ) ≤ 1))
  let L : C(Icc (-1 : ℝ) 1 × (Icc (-1 : ℝ) 1 × I), Icc (-1 : ℝ) 1) :=
    ⟨fun p => ⟨cL p, hIL p⟩, Continuous.subtype_mk (by simp only [cL, sideLeftCoord]; fun_prop) _⟩
  let R : C(Icc (-1 : ℝ) 1 × (Icc (-1 : ℝ) 1 × I), Icc (-1 : ℝ) 1) :=
    ⟨fun p => ⟨cR p, hIR p⟩, Continuous.subtype_mk (by simp only [cR, sideRightCoord]; fun_prop) _⟩
  let r : C(Icc (-1 : ℝ) 1 × I, Icc (-1 : ℝ) 1 × I) := ⟨fun b => (b.1, 1), by fun_prop⟩
  obtain ⟨Φ, hΦL, hΦR, hΦ, -⟩ := exists_juxtaposedFamily r L R
    (fun b x y hxy => hmL b (Subtype.coe_lt_coe.2 hxy))
    (fun b x y hxy => hmR b (Subtype.coe_lt_coe.2 hxy)) (fun b => Subtype.ext (hL0 b))
    (fun b => Subtype.ext (hR1 b)) (fun b => Subtype.ext (hLR b))
  have hend0 : ∀ b, Φ (⟨-1, by simp⟩, b) = ⟨-1, by simp⟩ := fun b => by
    have e := hΦL ⟨-1, by simp⟩ b
    rwa [show L (⟨-1, by simp⟩, r b) = ⟨-1, by simp⟩ from Subtype.ext (hL0 _),
      show L (⟨-1, by simp⟩, b) = ⟨-1, by simp⟩ from Subtype.ext (hL0 _)] at e
  have hend1 : ∀ b, Φ (⟨1, by simp⟩, b) = ⟨1, by simp⟩ := fun b => by
    have e := hΦR ⟨1, by simp⟩ b
    rwa [show R (⟨1, by simp⟩, r b) = ⟨1, by simp⟩ from Subtype.ext (hR1 _),
      show R (⟨1, by simp⟩, b) = ⟨1, by simp⟩ from Subtype.ext (hR1 _)] at e
  let x₀ : modelSurface 0 0 → Icc (-1 : ℝ) 1 := fun p =>
    ⟨(p : Space) 0, abs_le.1 (mem_modelSurface_zero.1 p.2).1.1⟩
  let z₀ : modelSurface 0 0 → Icc (-1 : ℝ) 1 := fun p =>
    ⟨(p : Space) 2, abs_le.1 (mem_modelSurface_zero.1 p.2).1.2.2⟩
  -- a horizontal point keeps its place on the boundary of the cube
  have hmove : ∀ (p : modelSurface 0 0) (x : Icc (-1 : ℝ) 1),
      (|(p : Space) 0| = 1 → |(x : ℝ)| = 1) →
      (!₂[(x : ℝ), (p : Space) 1, (p : Space) 2] : Space) ∈ modelSurface 0 0 := fun p x hx =>
    mem_modelSurface_zero.2 ⟨⟨abs_le.2 x.2, (mem_modelSurface_zero.1 p.2).1.2.1,
      (mem_modelSurface_zero.1 p.2).1.2.2⟩, fun ⟨a, b, c⟩ =>
      (mem_modelSurface_zero.1 p.2).2 ⟨lt_of_le_of_ne (mem_modelSurface_zero.1 p.2).1.1
        fun e => a.ne (hx e), b, c⟩⟩
  have habs : ∀ (p : modelSurface 0 0) b, |(p : Space) 0| = 1 →
      |((Φ (x₀ p, b) : Icc (-1 : ℝ) 1) : ℝ)| = 1 := fun p b e => by
    rcases (abs_eq zero_le_one).1 e with e | e
    · rw [show x₀ p = ⟨1, by simp⟩ from Subtype.ext e, hend1]
      simp
    · rw [show x₀ p = ⟨-1, by simp⟩ from Subtype.ext e, hend0]
      simp
  let E : C(modelSurface 0 0, modelSurface 0 0) :=
    ⟨fun p => ⟨_, hmove p (Φ (x₀ p, (z₀ p, 0))) (habs p _)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have hbij : Function.Bijective E := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · have e' : (!₂[(Φ (x₀ p, (z₀ p, 0)) : ℝ), (p : Space) 1, (p : Space) 2] : Space) =
          !₂[(Φ (x₀ q, (z₀ q, 0)) : ℝ), (q : Space) 1, (q : Space) 2] := congrArg Subtype.val e
      have ez : z₀ p = z₀ q := Subtype.ext (congrArg (fun s : Space => s 2) e' :)
      have ex : Φ (x₀ p, (z₀ p, 0)) = Φ (x₀ q, (z₀ p, 0)) := by
        conv_rhs => rw [ez]
        exact Subtype.ext (congrArg (fun s : Space => s 0) e' :)
      exact Subtype.ext (space_ext (congrArg Subtype.val ((hΦ _).1 ex))
        (congrArg (fun s : Space => s 1) e' :) (congrArg Subtype.val ez))
    · obtain ⟨x, hx⟩ := (hΦ (z₀ q, 0)).2 (x₀ q)
      have habs' : |(q : Space) 0| = 1 → |(x : ℝ)| = 1 := fun e => by
        rcases (abs_eq zero_le_one).1 e with e | e
        · rw [(hΦ (z₀ q, 0)).1 (hx.trans ((Subtype.ext e).trans (hend1 _).symm))]
          simp
        · rw [(hΦ (z₀ q, 0)).1 (hx.trans ((Subtype.ext e).trans (hend0 _).symm))]
          simp
      exact ⟨⟨_, hmove q x habs'⟩,
        Subtype.ext (space_ext (congrArg Subtype.val hx :) rfl rfl)⟩
  refine ⟨E.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E hbij),
    fun p => ⟨rfl, rfl⟩, fun p x hx h0 => ?_, fun p x hx h0 => ?_⟩
  · show (Φ (x₀ p, (z₀ p, 0)) : ℝ) = _
    rw [show x₀ p = L (⟨x, hx⟩, r (z₀ p, 0)) from
      Subtype.ext (h0.trans (by simp [L, cL, r, z₀])), hΦL]
    simp [L, cL]
  · show (Φ (x₀ p, (z₀ p, 0)) : ℝ) = _
    rw [show x₀ p = R (⟨x, hx⟩, r (z₀ p, 0)) from
      Subtype.ext (h0.trans (by simp [R, cR, r, z₀])), hΦR]
    simp [R, cR]

end FiniteTypeFoundations

end
