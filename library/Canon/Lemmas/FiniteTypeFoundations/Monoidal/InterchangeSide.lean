/-
The seam of a stack of two sums, straightened.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.SideIsotopy

/-!
# The side of a stack of two sums

In the stack of `M ⊗ N` on `M' ⊗ N'` the seam of the side runs straight from the top to the middle
and from there to the bottom; in the sum of the two stacks it runs straight from the top to the
bottom.  A horizontal isotopy of the side, which fixes both rims, carries one to the other.

## Main results

* `FiniteTypeFoundations.exists_seamIsotopy`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g h m n f k : ℕ}

/-- The first coordinate at height `z` in the side of the stack of two sums of a point of a left
piece. -/
def stackedLeftCoord (g h m n f k : ℕ) (x z : ℝ) : ℝ :=
  sideLeftCoord g m h n x (2 * max z 0 - 1) + sideLeftCoord m f n k x (2 * min z 0 + 1) -
    leftCoord m n x

/-- The first coordinate at height `z` in the side of the stack of two sums of a point of a right
piece. -/
def stackedRightCoord (g h m n f k : ℕ) (x z : ℝ) : ℝ :=
  sideRightCoord g m h n x (2 * max z 0 - 1) + sideRightCoord m f n k x (2 * min z 0 + 1) -
    rightCoord m n x

theorem stackedLeftCoord_of_nonneg {z : ℝ} (hz : 0 ≤ z) (x : ℝ) :
    stackedLeftCoord g h m n f k x z = sideLeftCoord g m h n x (2 * z - 1) := by
  rw [stackedLeftCoord, max_eq_left hz, min_eq_right hz]
  simp [sideLeftCoord]

theorem stackedLeftCoord_of_nonpos {z : ℝ} (hz : z ≤ 0) (x : ℝ) :
    stackedLeftCoord g h m n f k x z = sideLeftCoord m f n k x (2 * z + 1) := by
  rw [stackedLeftCoord, max_eq_right hz, min_eq_left hz]
  simp [sideLeftCoord]

theorem stackedRightCoord_of_nonneg {z : ℝ} (hz : 0 ≤ z) (x : ℝ) :
    stackedRightCoord g h m n f k x z = sideRightCoord g m h n x (2 * z - 1) := by
  rw [stackedRightCoord, max_eq_left hz, min_eq_right hz]
  simp [sideRightCoord]

theorem stackedRightCoord_of_nonpos {z : ℝ} (hz : z ≤ 0) (x : ℝ) :
    stackedRightCoord g h m n f k x z = sideRightCoord m f n k x (2 * z + 1) := by
  rw [stackedRightCoord, max_eq_right hz, min_eq_left hz]
  simp [sideRightCoord]

/-- A weighted mean of two increasing functions increases. -/
theorem strictMono_mean {a b : ℝ → ℝ} (ha : StrictMono a) (hb : StrictMono b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StrictMono fun x => t * a x + (1 - t) * b x := fun x y hxy => by
  have := ha hxy
  have := hb hxy
  rcases ht0.eq_or_lt with rfl | ht
  · simpa using hb hxy
  · simp only
    nlinarith

/-- The interval `[-1, 1]`. -/
private abbrev Seg : Type := Icc (-1 : ℝ) 1

/-- **The seam is straightened by an isotopy of the side**: at the parameter `0` it carries a
point of a piece of the straight side to the corresponding point of the stacked one. -/
theorem exists_seamIsotopy (g h m n f k : ℕ) :
    ∃ Ψ : C(sideFaces × I, sideFaces), (∀ t, Function.Bijective fun p => Ψ (p, t)) ∧
      (∀ (p : sideFaces) t, (Ψ (p, t) : Space) 1 = (p : Space) 1 ∧
        (Ψ (p, t) : Space) 2 = (p : Space) 2) ∧
      (∀ (p : sideFaces) t, |(p : Space) 2| = 1 → Ψ (p, t) = p) ∧ (∀ p, Ψ (p, 1) = p) ∧
      (∀ p q : sideFaces, (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
        (p : Space) 2 = (q : Space) 2 → (Ψ (p, 0) : Space) 0 =
          stackedLeftCoord g h m n f k ((q : Space) 0) ((q : Space) 2)) ∧
      ∀ p q : sideFaces, (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
        (p : Space) 2 = (q : Space) 2 → (Ψ (p, 0) : Space) 0 =
          stackedRightCoord g h m n f k ((q : Space) 0) ((q : Space) 2) := by
  -- the straight and the stacked seam and those between them
  let cL : Seg × (Seg × I) → ℝ := fun p => (p.2.2 : ℝ) * sideLeftCoord g f h k p.1 p.2.1 +
    (1 - (p.2.2 : ℝ)) * stackedLeftCoord g h m n f k p.1 p.2.1
  let cR : Seg × (Seg × I) → ℝ := fun p => (p.2.2 : ℝ) * sideRightCoord g f h k p.1 p.2.1 +
    (1 - (p.2.2 : ℝ)) * stackedRightCoord g h m n f k p.1 p.2.1
  have hsL : ∀ z : Seg, StrictMono fun x => stackedLeftCoord g h m n f k x z := fun z => by
    rcases le_total 0 (z : ℝ) with hz | hz
    · simp only [stackedLeftCoord_of_nonneg hz]
      exact strictMono_sideLeftCoord (abs_le.2 ⟨by linarith, by linarith [z.2.2]⟩)
    · simp only [stackedLeftCoord_of_nonpos hz]
      exact strictMono_sideLeftCoord (abs_le.2 ⟨by linarith [z.2.1], by linarith⟩)
  have hsR : ∀ z : Seg, StrictMono fun x => stackedRightCoord g h m n f k x z := fun z => by
    rcases le_total 0 (z : ℝ) with hz | hz
    · simp only [stackedRightCoord_of_nonneg hz]
      exact strictMono_sideRightCoord (abs_le.2 ⟨by linarith, by linarith [z.2.2]⟩)
    · simp only [stackedRightCoord_of_nonpos hz]
      exact strictMono_sideRightCoord (abs_le.2 ⟨by linarith [z.2.1], by linarith⟩)
  have hmL : ∀ b : Seg × I, StrictMono fun x : ℝ => (b.2 : ℝ) * sideLeftCoord g f h k x b.1 +
      (1 - (b.2 : ℝ)) * stackedLeftCoord g h m n f k x b.1 := fun b =>
    strictMono_mean (strictMono_sideLeftCoord (abs_le.2 b.1.2)) (hsL b.1) b.2.2.1 b.2.2.2
  have hmR : ∀ b : Seg × I, StrictMono fun x : ℝ => (b.2 : ℝ) * sideRightCoord g f h k x b.1 +
      (1 - (b.2 : ℝ)) * stackedRightCoord g h m n f k x b.1 := fun b =>
    strictMono_mean (strictMono_sideRightCoord (abs_le.2 b.1.2)) (hsR b.1) b.2.2.1 b.2.2.2
  have hL0 : ∀ b : Seg × I, cL (⟨-1, by simp⟩, b) = -1 := fun b => by
    simp only [cL, stackedLeftCoord, sideLeftCoord_neg_one, leftCoord_neg_one]
    ring
  have hR1 : ∀ b : Seg × I, cR (⟨1, by simp⟩, b) = 1 := fun b => by
    simp only [cR, stackedRightCoord, sideRightCoord_one, rightCoord_one]
    ring
  have hLR : ∀ b : Seg × I, cL (⟨1, by simp⟩, b) = cR (⟨-1, by simp⟩, b) := fun b => by
    simp only [cL, cR, stackedLeftCoord, stackedRightCoord, sideLeftCoord_one_eq, leftCoord_one_eq]
  have hIL : ∀ p, cL p ∈ Icc (-1 : ℝ) 1 := fun ⟨x, b⟩ => by
    refine ⟨(hL0 b).symm.le.trans ((hmL b).monotone x.2.1), ?_⟩
    refine ((hmL b).monotone x.2.2).trans ?_
    show cL (⟨1, by simp⟩, b) ≤ 1
    rw [hLR]
    exact ((hmR b).monotone (by norm_num : (-1 : ℝ) ≤ 1)).trans (hR1 b).le
  have hIR : ∀ p, cR p ∈ Icc (-1 : ℝ) 1 := fun ⟨x, b⟩ => by
    refine ⟨?_, ((hmR b).monotone x.2.2).trans (hR1 b).le⟩
    refine le_trans ?_ ((hmR b).monotone x.2.1)
    show -1 ≤ cR (⟨-1, by simp⟩, b)
    rw [← hLR]
    exact (hL0 b).symm.le.trans ((hmL b).monotone (by norm_num : (-1 : ℝ) ≤ 1))
  let L : C(Seg × (Seg × I), Seg) := ⟨fun p => ⟨cL p, hIL p⟩, Continuous.subtype_mk (by
    simp only [cL, stackedLeftCoord, sideLeftCoord]; fun_prop) _⟩
  let R : C(Seg × (Seg × I), Seg) := ⟨fun p => ⟨cR p, hIR p⟩, Continuous.subtype_mk (by
    simp only [cR, stackedRightCoord, sideRightCoord]; fun_prop) _⟩
  let r : C(Seg × I, Seg × I) := ⟨fun b => (b.1, 1), by fun_prop⟩
  obtain ⟨Φ, hΦL, hΦR, hΦ, hsurj⟩ := exists_juxtaposedFamily r L R
    (fun b x y hxy => hmL b (Subtype.coe_lt_coe.2 hxy))
    (fun b x y hxy => hmR b (Subtype.coe_lt_coe.2 hxy)) (fun b => Subtype.ext (hL0 b))
    (fun b => Subtype.ext (hR1 b)) (fun b => Subtype.ext (hLR b))
  -- the ends stay
  have hend0 : ∀ b, Φ (⟨-1, by simp⟩, b) = ⟨-1, by simp⟩ := fun b => by
    have e := hΦL ⟨-1, by simp⟩ b
    rwa [show L (⟨-1, by simp⟩, r b) = ⟨-1, by simp⟩ from Subtype.ext (hL0 _),
      show L (⟨-1, by simp⟩, b) = ⟨-1, by simp⟩ from Subtype.ext (hL0 _)] at e
  have hend1 : ∀ b, Φ (⟨1, by simp⟩, b) = ⟨1, by simp⟩ := fun b => by
    have e := hΦR ⟨1, by simp⟩ b
    rwa [show R (⟨1, by simp⟩, r b) = ⟨1, by simp⟩ from Subtype.ext (hR1 _),
      show R (⟨1, by simp⟩, b) = ⟨1, by simp⟩ from Subtype.ext (hR1 _)] at e
  -- where the parameter does not matter
  have hfix : ∀ z s, (∀ x, L (x, (z, s)) = L (x, r (z, s))) →
      (∀ x, R (x, (z, s)) = R (x, r (z, s))) → ∀ x, Φ (x, (z, s)) = x := fun z s e e' x => by
    obtain ⟨y, ey⟩ := hsurj (r (z, s)) x
    rcases ey with rfl | rfl
    · rw [hΦL, e]
    · rw [hΦR, e']
  let x₀ : sideFaces → Seg := fun p =>
    ⟨(p : Space) 0, abs_le.1 ((le_max_left _ _).trans p.2.1.le)⟩
  let z₀ : sideFaces → Seg := fun p => ⟨(p : Space) 2, abs_le.1 p.2.2⟩
  have hmem : ∀ (p : sideFaces) t,
      (!₂[(Φ (x₀ p, (z₀ p, t)) : ℝ), (p : Space) 1, (p : Space) 2] : Space) ∈ sideFaces :=
    fun p t => by
      refine ⟨le_antisymm (max_le (abs_le.2 (Φ (x₀ p, (z₀ p, t))).2)
        ((le_max_right _ _).trans p.2.1.le)) ?_, p.2.2⟩
      rcases max_choice |(p : Space) 0| |(p : Space) 1| with e | e <;> rw [p.2.1] at e
      · rcases (abs_eq zero_le_one).1 e.symm with e | e
        · rw [show x₀ p = ⟨1, by simp⟩ from Subtype.ext e, hend1]
          simp
        · rw [show x₀ p = ⟨-1, by simp⟩ from Subtype.ext e, hend0]
          simp
      · exact e.le.trans (le_max_right _ _)
  let Ψ : C(sideFaces × I, sideFaces) :=
    ⟨fun q => ⟨_, hmem q.1 q.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have h12 : ∀ (p : sideFaces) t, (Ψ (p, t) : Space) 1 = (p : Space) 1 ∧
      (Ψ (p, t) : Space) 2 = (p : Space) 2 := fun p t => ⟨rfl, rfl⟩
  have hid : ∀ p t, Φ (x₀ p, (z₀ p, t)) = x₀ p → Ψ (p, t) = p := fun p t e =>
    Subtype.ext (space_ext (congrArg Subtype.val e) rfl rfl)
  refine ⟨Ψ, fun t => ⟨fun p q e => ?_, fun q => ?_⟩, h12, fun p t hp => ?_, fun p => ?_,
    fun p q h0 h2 => ?_, fun p q h0 h2 => ?_⟩
  · have e' : (Ψ (p, t) : Space) = Ψ (q, t) := congrArg Subtype.val e
    have ez : z₀ p = z₀ q := Subtype.ext ((h12 p t).2.symm.trans
      ((congrArg (fun s : Space => s 2) e').trans (h12 q t).2))
    have ex : Φ (x₀ p, (z₀ p, t)) = Φ (x₀ q, (z₀ p, t)) := by
      conv_rhs => rw [ez]
      exact Subtype.ext (congrArg (fun s : Space => s 0) e')
    exact Subtype.ext (space_ext (congrArg Subtype.val ((hΦ _).1 ex))
      ((h12 p t).1.symm.trans ((congrArg (fun s : Space => s 1) e').trans (h12 q t).1))
      (congrArg Subtype.val ez))
  · obtain ⟨x, hx⟩ := (hΦ (z₀ q, t)).2 (x₀ q)
    have hside : max |(x : ℝ)| |(q : Space) 1| = 1 := by
      refine le_antisymm (max_le (abs_le.2 x.2) ((le_max_right _ _).trans q.2.1.le)) ?_
      rcases max_choice |(q : Space) 0| |(q : Space) 1| with e | e <;> rw [q.2.1] at e
      · rcases (abs_eq zero_le_one).1 e.symm with e | e
        · rw [(hΦ (z₀ q, t)).1 (hx.trans ((Subtype.ext e).trans (hend1 _).symm))]
          simp
        · rw [(hΦ (z₀ q, t)).1 (hx.trans ((Subtype.ext e).trans (hend0 _).symm))]
          simp
      · exact e.le.trans (le_max_right _ _)
    refine ⟨⟨!₂[(x : ℝ), (q : Space) 1, (q : Space) 2], hside, q.2.2⟩,
      Subtype.ext (space_ext ?_ rfl rfl)⟩
    exact congrArg Subtype.val hx
  · refine hid p t (hfix _ _ (fun x => Subtype.ext ?_) (fun x => Subtype.ext ?_) _) <;>
      rcases (abs_eq zero_le_one).1 hp with e | e
    all_goals
      show _ * _ + _ * _ = _ * _ + _ * _
      norm_num [z₀, r, e, stackedLeftCoord, stackedRightCoord, sideLeftCoord, sideRightCoord]
      ring
  · exact hid p 1 (hfix _ _ (fun x => rfl) (fun x => rfl) _)
  · have hx : x₀ p = L (x₀ q, r (z₀ p, 0)) := Subtype.ext (h0.trans (by
      simp [L, cL, r, x₀, z₀, h2]))
    show (Φ (x₀ p, (z₀ p, 0)) : ℝ) = _
    rw [hx, hΦL]
    simp [L, cL, x₀, z₀, h2]
  · have hx : x₀ p = R (x₀ q, r (z₀ p, 0)) := Subtype.ext (h0.trans (by
      simp [R, cR, r, x₀, z₀, h2]))
    show (Φ (x₀ p, (z₀ p, 0)) : ℝ) = _
    rw [hx, hΦR]
    simp [R, cR, x₀, z₀, h2]

end FiniteTypeFoundations

end
