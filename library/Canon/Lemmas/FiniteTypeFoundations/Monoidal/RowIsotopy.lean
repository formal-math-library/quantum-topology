/-
Three pieces in a row, moved horizontally.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.InterchangeSide

/-!
# Moving three pieces in a row

Two ways of laying three pieces in a row along the first axis of the boundary model differ by a
horizontal isotopy, as soon as on the top and on the bottom they differ only away from the
handles.  A collar absorbs it, so cobordisms made of the same pieces in the two ways are
equivalent.

## Main definitions and results

* `FiniteTypeFoundations.RowCoords`: the first coordinates of three pieces in a row, at each
  height.
* `FiniteTypeFoundations.RowCoords.exists_move`: the horizontal family between two rows.
* `FiniteTypeFoundations.Cobordism.mk_eq_of_rowMove`: the equality of the classes.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The interval `[-1, 1]`. -/
private abbrev Seg : Type := Icc (-1 : ℝ) 1

/-- The first coordinates, at each height, of three intervals laid in a row along the first
axis. -/
structure RowCoords where
  /-- The coordinate of a point of a piece at a height. -/
  coord : Fin 3 → C(ℝ × ℝ, ℝ)
  strictMono : ∀ i z, |z| ≤ 1 → StrictMono fun x => coord i (x, z)
  left_end : ∀ z, coord 0 (-1, z) = -1
  right_end : ∀ z, coord 2 (1, z) = 1
  meet₀ : ∀ z, coord 0 (1, z) = coord 1 (-1, z)
  meet₁ : ∀ z, coord 1 (1, z) = coord 2 (-1, z)

namespace RowCoords

variable (c : RowCoords)

/-- The last two pieces of a row, as one interval. -/
def rest : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => c.coord 1 (2 * min p.1 0 + 1, p.2) + c.coord 2 (2 * max p.1 0 - 1, p.2) -
    c.coord 2 (-1, p.2), by fun_prop⟩

theorem rest_half_left {x : ℝ} (hx : x ≤ 1) (z : ℝ) :
    c.rest ((x - 1) / 2, z) = c.coord 1 (x, z) := by
  show c.coord 1 _ + c.coord 2 _ - _ = _
  rw [max_eq_right (by linarith), min_eq_left (by linarith),
    show 2 * ((x - 1) / 2) + 1 = x by ring]
  simp

theorem rest_half_right {x : ℝ} (hx : -1 ≤ x) (z : ℝ) :
    c.rest ((x + 1) / 2, z) = c.coord 2 (x, z) := by
  show c.coord 1 _ + c.coord 2 _ - _ = _
  rw [max_eq_left (by linarith), min_eq_right (by linarith),
    show 2 * ((x + 1) / 2) - 1 = x by ring, mul_zero, zero_add, c.meet₁]
  ring

theorem rest_left (z : ℝ) : c.rest (-1, z) = c.coord 0 (1, z) := by
  have e := c.rest_half_left (by norm_num : (-1 : ℝ) ≤ 1) z
  rw [c.meet₀, ← e]
  norm_num

theorem rest_right (z : ℝ) : c.rest (1, z) = 1 := by
  have e := c.rest_half_right (by norm_num : (-1 : ℝ) ≤ 1) z
  rw [c.right_end] at e
  norm_num at e
  exact e

theorem strictMono_rest {z : ℝ} (hz : |z| ≤ 1) : StrictMono fun x => c.rest (x, z) :=
  fun a b hab => by
    have h1 := (c.strictMono 1 z hz).monotone
      (show 2 * min a 0 + 1 ≤ 2 * min b 0 + 1 by linarith [min_le_min_right 0 hab.le])
    have h2 := (c.strictMono 2 z hz).monotone
      (show 2 * max a 0 - 1 ≤ 2 * max b 0 - 1 by linarith [max_le_max_right 0 hab.le])
    show c.coord 1 _ + c.coord 2 _ - _ < c.coord 1 _ + c.coord 2 _ - _
    rcases le_or_gt 0 a with ha | ha
    · have := c.strictMono 2 z hz (show 2 * max a 0 - 1 < 2 * max b 0 - 1 by
        rw [max_eq_left ha, max_eq_left (ha.trans hab.le)]; linarith)
      simp only at *
      linarith
    · have := c.strictMono 1 z hz (show 2 * min a 0 + 1 < 2 * min b 0 + 1 by
        rw [min_eq_left ha.le]; linarith [lt_min hab ha])
      simp only at *
      linarith

/-- **The horizontal move between two rows**: it ends at the identity, starts by carrying each
piece of the second row to that of the first, and on the way moves only points where the two rows
differ. -/
theorem exists_move (c c' : RowCoords) :
    ∃ Φ : C(Seg × (Seg × I), Seg), (∀ b, Function.Bijective fun x => Φ (x, b)) ∧
      (∀ x z, Φ (x, (z, 1)) = x) ∧
      (∀ (y : Seg) b, |(y : ℝ)| = 1 → Φ (y, b) = y) ∧
      (∀ i (x y z : Seg), (y : ℝ) = c'.coord i (x, z) →
        (Φ (y, (z, 0)) : ℝ) = c.coord i (x, z)) ∧
      ∀ (y z : Seg) t, Φ (y, (z, t)) = y ∨ ∃ i, ∃ x : Seg,
        c.coord i (x, z) ≠ c'.coord i (x, z) ∧ (y : ℝ) = c'.coord i (x, z) ∧
        (Φ (y, (z, t)) : ℝ) =
          (t : ℝ) * c'.coord i (x, z) + (1 - (t : ℝ)) * c.coord i (x, z) := by
  let cL : Seg × (Seg × I) → ℝ := fun p => (p.2.2 : ℝ) * c'.coord 0 (p.1, p.2.1) +
    (1 - (p.2.2 : ℝ)) * c.coord 0 (p.1, p.2.1)
  let cR : Seg × (Seg × I) → ℝ := fun p => (p.2.2 : ℝ) * c'.rest (p.1, p.2.1) +
    (1 - (p.2.2 : ℝ)) * c.rest (p.1, p.2.1)
  have hmL : ∀ b : Seg × I, StrictMono fun x : ℝ => (b.2 : ℝ) * c'.coord 0 (x, b.1) +
      (1 - (b.2 : ℝ)) * c.coord 0 (x, b.1) := fun b =>
    strictMono_mean (c'.strictMono 0 _ (abs_le.2 b.1.2)) (c.strictMono 0 _ (abs_le.2 b.1.2))
      b.2.2.1 b.2.2.2
  have hmR : ∀ b : Seg × I, StrictMono fun x : ℝ => (b.2 : ℝ) * c'.rest (x, b.1) +
      (1 - (b.2 : ℝ)) * c.rest (x, b.1) := fun b =>
    strictMono_mean (c'.strictMono_rest (abs_le.2 b.1.2)) (c.strictMono_rest (abs_le.2 b.1.2))
      b.2.2.1 b.2.2.2
  have hL0 : ∀ b : Seg × I, cL (⟨-1, by simp⟩, b) = -1 := fun b => by
    simp only [cL, left_end]; ring
  have hR1 : ∀ b : Seg × I, cR (⟨1, by simp⟩, b) = 1 := fun b => by
    simp only [cR, rest_right]; ring
  have hLR : ∀ b : Seg × I, cL (⟨1, by simp⟩, b) = cR (⟨-1, by simp⟩, b) := fun b => by
    simp only [cL, cR, rest_left]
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
  let L : C(Seg × (Seg × I), Seg) :=
    ⟨fun p => ⟨cL p, hIL p⟩, Continuous.subtype_mk (by simp only [cL]; fun_prop) _⟩
  let R : C(Seg × (Seg × I), Seg) :=
    ⟨fun p => ⟨cR p, hIR p⟩, Continuous.subtype_mk (by simp only [cR]; fun_prop) _⟩
  let r : C(Seg × I, Seg × I) := ⟨fun b => (b.1, 1), by fun_prop⟩
  obtain ⟨Φ, hΦL, hΦR, hΦ, hsurj⟩ := exists_juxtaposedFamily r L R
    (fun b x y hxy => hmL b (Subtype.coe_lt_coe.2 hxy))
    (fun b x y hxy => hmR b (Subtype.coe_lt_coe.2 hxy)) (fun b => Subtype.ext (hL0 b))
    (fun b => Subtype.ext (hR1 b)) (fun b => Subtype.ext (hLR b))
  have hmix : ∀ i (x y z : Seg) t, (y : ℝ) = c'.coord i (x, z) → (Φ (y, (z, t)) : ℝ) =
      (t : ℝ) * c'.coord i (x, z) + (1 - (t : ℝ)) * c.coord i (x, z) := fun i x y z t e => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at e ⊢
    · rw [show y = L (x, r (z, t)) from Subtype.ext (e.trans (by simp [L, cL, r])), hΦL]
      rfl
    · have hx' : ((x : ℝ) - 1) / 2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      rw [show y = R (⟨_, hx'⟩, r (z, t)) from
        Subtype.ext (e.trans (by simp [R, cR, r, rest_half_left, x.2.2])), hΦR]
      simp [R, cR, rest_half_left, x.2.2]
    · have hx' : ((x : ℝ) + 1) / 2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      rw [show y = R (⟨_, hx'⟩, r (z, t)) from
        Subtype.ext (e.trans (by simp [R, cR, r, rest_half_right, x.2.1])), hΦR]
      simp [R, cR, rest_half_right, x.2.1]
  have hcover : ∀ y z : Seg, ∃ i, ∃ x : Seg, (y : ℝ) = c'.coord i (x, z) := fun y z => by
    obtain ⟨w, e | e⟩ := hsurj (z, 1) y
    · exact ⟨0, w, by rw [← e]; simp [L, cL]⟩
    · have e' : (y : ℝ) = c'.rest (w, z) := by rw [← e]; simp [R, cR]
      rcases le_total (w : ℝ) 0 with hw | hw
      · exact ⟨1, ⟨2 * w + 1, by linarith [w.2.1], by linarith⟩, e'.trans (by
          rw [← c'.rest_half_left (show 2 * (w : ℝ) + 1 ≤ 1 by linarith) z]
          congr 2; ring)⟩
      · exact ⟨2, ⟨2 * w - 1, by linarith, by linarith [w.2.2]⟩, e'.trans (by
          rw [← c'.rest_half_right (show -1 ≤ 2 * (w : ℝ) - 1 by linarith) z]
          congr 2; ring)⟩
  refine ⟨Φ, hΦ, fun y z => ?_, fun y b hy => ?_, fun i x y z e => ?_, fun y z t => ?_⟩
  · obtain ⟨i, x, e⟩ := hcover y z
    refine Subtype.ext ((hmix i x y z 1 e).trans ?_)
    simp [e]
  · obtain ⟨z, t⟩ := b
    refine Subtype.ext ?_
    rcases (abs_eq zero_le_one).1 hy with e | e
    · rw [hmix 2 ⟨1, by simp⟩ y z t (e.trans (c'.right_end _).symm), right_end, right_end, e]
      ring
    · rw [hmix 0 ⟨-1, by simp⟩ y z t (e.trans (c'.left_end _).symm), left_end, left_end, e]
      ring
  · rw [hmix i x y z 0 e]
    simp
  · obtain ⟨i, x, e⟩ := hcover y z
    by_cases hc : c.coord i (x, z) = c'.coord i (x, z)
    · refine Or.inl (Subtype.ext ((hmix i x y z t e).trans ?_))
      rw [hc, e]; ring
    · exact Or.inr ⟨i, x, hc, e, hmix i x y z t e⟩

end RowCoords

/-- The coordinate `y` on the first axis of `F_T` is further than `1/3` from every handle, in the
stretched coordinate. -/
def OffHandles (T : ℕ) (y : ℝ) : Prop :=
  ∀ j : Fin T, 1 / 3 < |((T : ℝ) + 1) / 2 * (y + 1) - ((j : ℕ) + 1)|

/-- Off the handles the surface is flat, so its points may be moved along the first axis. -/
theorem moved_mem_standardSurface {T : ℕ} {q : Space} (hq : q ∈ standardSurface T) {y : ℝ}
    (hy : |y| ≤ 1) (hoff : y = q 0 ∨ OffHandles T (q 0) ∧ OffHandles T y) :
    (!₂[y, q 1, q 2] : Space) ∈ standardSurface T := by
  rcases hoff with rfl | ⟨hq0, hy0⟩
  · rwa [space_eta]
  obtain ⟨-, h1, h2, hf | ⟨i, hi⟩⟩ := hq
  · refine ⟨hy, h1, h2, Or.inl ⟨hf.1, fun j => ?_⟩⟩
    by_contra hc
    exact (hy0 j).not_ge (abs_handleCoord_le (not_le.1 hc).le)
  · exact absurd (abs_handleCoord_le hi.le) (hq0 i).not_ge

/-- A horizontal move which only moves points off the handles acts on the surface. -/
theorem exists_surfaceMove {T : ℕ} (Φ : C(Seg × I, Seg))
    (hΦ : ∀ t, Function.Bijective fun x => Φ (x, t))
    (hoff : ∀ y t, Φ (y, t) = y ∨ OffHandles T y ∧ OffHandles T (Φ (y, t))) :
    ∃ τ : C(standardSurface T × I, standardSurface T),
      (∀ t, Function.Bijective fun x => τ (x, t)) ∧
      ∀ (x : standardSurface T) t,
        (τ (x, t) : Space) 0 = Φ (⟨(x : Space) 0, abs_le.1 x.2.1⟩, t) ∧
        (τ (x, t) : Space) 1 = (x : Space) 1 ∧ (τ (x, t) : Space) 2 = (x : Space) 2 := by
  let x₀ : standardSurface T → Seg := fun x => ⟨(x : Space) 0, abs_le.1 x.2.1⟩
  have hmem : ∀ (x : standardSurface T) t,
      (!₂[(Φ (x₀ x, t) : ℝ), (x : Space) 1, (x : Space) 2] : Space) ∈ standardSurface T :=
    fun x t => moved_mem_standardSurface x.2 (abs_le.2 (Φ _).2)
      ((hoff (x₀ x) t).imp (fun e => congrArg Subtype.val e) id)
  refine ⟨⟨fun p => ⟨_, hmem p.1 p.2⟩, Continuous.subtype_mk (by fun_prop) _⟩,
    fun t => ⟨fun x x' e => ?_, fun q => ?_⟩, fun x t => ⟨rfl, rfl, rfl⟩⟩
  · have e' : (!₂[(Φ (x₀ x, t) : ℝ), (x : Space) 1, (x : Space) 2] : Space) =
        !₂[(Φ (x₀ x', t) : ℝ), (x' : Space) 1, (x' : Space) 2] := congrArg Subtype.val e
    exact Subtype.ext (space_ext (congrArg Subtype.val ((hΦ t).1
      (Subtype.ext (congrArg (fun s : Space => s 0) e' :)) : x₀ x = x₀ x'))
      (congrArg (fun s : Space => s 1) e' :) (congrArg (fun s : Space => s 2) e' :))
  · obtain ⟨y, hy⟩ := (hΦ t).2 (x₀ q)
    refine ⟨⟨_, moved_mem_standardSurface q.2 (abs_le.2 y.2) ?_⟩,
      Subtype.ext (space_ext (congrArg Subtype.val hy :) rfl rfl)⟩
    rcases hoff y t with e | ⟨a, b⟩
    · exact Or.inl (congrArg Subtype.val (e.symm.trans hy))
    · exact Or.inr ⟨by simpa only [show Φ (y, t) = x₀ q from hy] using b, a⟩

namespace Cobordism

variable {T B T' B' : ℕ}

/-- **Rows of the same pieces give equal classes.**  Suppose that two rows differ on the top and
on the bottom only off the handles, and that a homeomorphism carries the point of `P` at a
position in the first row to the point of `Q` at the same position in the second.  Then the
classes agree, the genera renamed. -/
theorem mk_eq_of_rowMove (eT : T = T') (eB : B = B') {P : Cobordism T B} {Q : Cobordism T' B'}
    (c c' : RowCoords)
    (htop : ∀ i x, |x| ≤ 1 → c.coord i (x, 1) = c'.coord i (x, 1) ∨
      ∀ t : I, OffHandles T ((t : ℝ) * c'.coord i (x, 1) + (1 - (t : ℝ)) * c.coord i (x, 1)))
    (hbot : ∀ i x, |x| ≤ 1 → c.coord i (x, -1) = c'.coord i (x, -1) ∨
      ∀ t : I,
        OffHandles B ((t : ℝ) * c'.coord i (x, -1) + (1 - (t : ℝ)) * c.coord i (x, -1)))
    (F : P.carrier ≃ₜ Q.carrier)
    (ht : ∀ q' : standardSurface T', ∃ i x, |x| ≤ 1 ∧ (q' : Space) 0 = c'.coord i (x, 1) ∧
      ∀ q : standardSurface T, (q : Space) 0 = c.coord i (x, 1) →
        (q : Space) 1 = (q' : Space) 1 → (q : Space) 2 = (q' : Space) 2 →
        F (P.top q) = Q.top q')
    (hs : ∀ p' : sideFaces, ∃ i x, |x| ≤ 1 ∧
      (p' : Space) 0 = c'.coord i (x, (p' : Space) 2) ∧
      ∀ p : sideFaces, (p : Space) 0 = c.coord i (x, (p' : Space) 2) →
        (p : Space) 1 = (p' : Space) 1 → (p : Space) 2 = (p' : Space) 2 →
        F (P.side p) = Q.side p')
    (hb : ∀ q' : standardSurface B', ∃ i x, |x| ≤ 1 ∧
      (q' : Space) 0 = c'.coord i (x, -1) ∧
      ∀ q : standardSurface B, (q : Space) 0 = c.coord i (x, -1) →
        (q : Space) 1 = (q' : Space) 1 → (q : Space) 2 = (q' : Space) 2 →
        F (P.bottom q) = Q.bottom q') :
    cast (congrArg₂ CobordismClass eT eB) (Quot.mk _ P) = Quot.mk _ Q := by
  subst eT eB
  obtain ⟨Φ, hΦ, hΦ1, hend, hΦ0, hmoved⟩ := RowCoords.exists_move c c'
  let z₁ : Seg := ⟨1, by simp⟩
  let z₂ : Seg := ⟨-1, by simp⟩
  have hoff : ∀ (z : Seg) (T : ℕ), (∀ i x, |x| ≤ 1 →
      c.coord i (x, z) = c'.coord i (x, z) ∨ ∀ t : I,
        OffHandles T ((t : ℝ) * c'.coord i (x, z) + (1 - (t : ℝ)) * c.coord i (x, z))) →
      ∀ y t, Φ (y, (z, t)) = y ∨ OffHandles T y ∧ OffHandles T (Φ (y, (z, t))) :=
    fun z T h y t => by
      rcases hmoved y z t with e | ⟨i, x, hne, ey, em⟩
      · exact Or.inl e
      rcases h i x (abs_le.2 x.2) with e | e
      · exact absurd e hne
      · exact Or.inr ⟨by simpa [ey] using e 1, em ▸ e t⟩
  obtain ⟨τ, hτ, hτc⟩ := exists_surfaceMove ⟨fun p => Φ (p.1, (z₁, p.2)), by fun_prop⟩
    (fun t => hΦ (z₁, t)) (hoff z₁ T htop)
  obtain ⟨υ, hυ, hυc⟩ := exists_surfaceMove ⟨fun p => Φ (p.1, (z₂, p.2)), by fun_prop⟩
    (fun t => hΦ (z₂, t)) (hoff z₂ B hbot)
  let x₀ : sideFaces → Seg := fun p =>
    ⟨(p : Space) 0, abs_le.1 ((le_max_left _ _).trans p.2.1.le)⟩
  let z₀ : sideFaces → Seg := fun p => ⟨(p : Space) 2, abs_le.1 p.2.2⟩
  -- a point of the side moved along the first axis stays on the side
  have hside : ∀ (p : sideFaces) (x : Seg), (|(p : Space) 0| = 1 → |(x : ℝ)| = 1) →
      (!₂[(x : ℝ), (p : Space) 1, (p : Space) 2] : Space) ∈ sideFaces := fun p x hx => by
    refine ⟨le_antisymm (max_le (abs_le.2 x.2) ((le_max_right _ _).trans p.2.1.le)) ?_, p.2.2⟩
    rcases max_choice |(p : Space) 0| |(p : Space) 1| with e | e <;> rw [p.2.1] at e
    · exact (hx e.symm).ge.trans (le_max_left _ _)
    · exact e.le.trans (le_max_right _ _)
  let μ : C(sideFaces × I, sideFaces) :=
    ⟨fun q => ⟨_, hside q.1 (Φ (x₀ q.1, (z₀ q.1, q.2))) fun e => by
      rw [hend (x₀ q.1) _ e]; exact e⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hμ : ∀ t, Function.Bijective fun p => μ (p, t) := fun t => by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · have e' : (μ (p, t) : Space) = μ (q, t) := congrArg Subtype.val e
      have ez : z₀ p = z₀ q := Subtype.ext (congrArg (fun s : Space => s 2) e' :)
      have ex : Φ (x₀ p, (z₀ p, t)) = Φ (x₀ q, (z₀ p, t)) := by
        conv_rhs => rw [ez]
        exact Subtype.ext (congrArg (fun s : Space => s 0) e' :)
      exact Subtype.ext (space_ext (congrArg Subtype.val ((hΦ _).1 ex))
        (congrArg (fun s : Space => s 1) e' :) (congrArg Subtype.val ez))
    · obtain ⟨x, hx⟩ := (hΦ (z₀ q, t)).2 (x₀ q)
      refine ⟨⟨_, hside q x fun e => ?_⟩,
        Subtype.ext (space_ext (congrArg Subtype.val hx :) rfl rfl)⟩
      rw [(hΦ (z₀ q, t)).1 (hx.trans (hend (x₀ q) (z₀ q, t) e).symm)]
      exact e
  have hμτ : ∀ (x : standardSurface T) (y : sideFaces), (x : Space) 0 = (y : Space) 0 →
      (x : Space) 1 = (y : Space) 1 → (y : Space) 2 = 1 → ∀ t,
      modelTop T B (τ (x, t)) = modelSide T B (μ (y, t)) := fun x y e0 e1 e2 t => by
    obtain ⟨c0, c1, -⟩ := hτc x t
    refine modelTop_eq_modelSide_iff.2 ⟨c0.trans ?_, c1.trans e1, e2⟩
    show (Φ (_, (z₁, t)) : ℝ) = Φ (x₀ y, (z₀ y, t))
    rw [show z₁ = z₀ y from Subtype.ext e2.symm]
    exact congrArg (fun s => (Φ (s, (z₀ y, t)) : ℝ)) (Subtype.ext e0)
  have hμυ : ∀ (x : standardSurface B) (y : sideFaces), (x : Space) 0 = (y : Space) 0 →
      (x : Space) 1 = (y : Space) 1 → (y : Space) 2 = -1 → ∀ t,
      modelBottom T B (υ (x, t)) = modelSide T B (μ (y, t)) := fun x y e0 e1 e2 t => by
    obtain ⟨c0, c1, -⟩ := hυc x t
    refine modelBottom_eq_modelSide_iff.2 ⟨c0.trans ?_, c1.trans e1, e2⟩
    show (Φ (_, (z₂, t)) : ℝ) = Φ (x₀ y, (z₀ y, t))
    rw [show z₂ = z₀ y from Subtype.ext e2.symm]
    exact congrArg (fun s => (Φ (s, (z₀ y, t)) : ℝ)) (Subtype.ext e0)
  obtain ⟨Θ, hΘt, hΘs, hΘb⟩ := exists_map_modelSurface
    (ContinuousMap.curry ((modelTop T B).comp τ)) (ContinuousMap.curry ((modelSide T B).comp μ))
    (ContinuousMap.curry ((modelBottom T B).comp υ))
    (fun x y e0 e1 e2 => ContinuousMap.ext (hμτ x y e0 e1 e2))
    (fun x y e0 e1 e2 => ContinuousMap.ext (hμυ x y e0 e1 e2))
  let Ψ : C(modelSurface T B × I, modelSurface T B) := Θ.uncurry
  have pt : ∀ x t, Ψ (modelTop T B x, t) = modelTop T B (τ (x, t)) := fun x t =>
    DFunLike.congr_fun (hΘt x) t
  have ps : ∀ y t, Ψ (modelSide T B y, t) = modelSide T B (μ (y, t)) := fun y t =>
    DFunLike.congr_fun (hΘs y) t
  have pb : ∀ x t, Ψ (modelBottom T B x, t) = modelBottom T B (υ (x, t)) := fun x t =>
    DFunLike.congr_fun (hΘb x) t
  have hts : ∀ x y t, modelTop T B (τ (x, t)) = modelSide T B (μ (y, t)) →
      modelTop T B x = modelSide T B y := fun x y t e => by
    obtain ⟨e0, e1, e2⟩ := modelTop_eq_modelSide_iff.1 e
    refine modelTop_eq_modelSide_iff.2
      ⟨congrArg Subtype.val ((hΦ (z₁, t)).1 (Subtype.ext ?_) :
        (⟨(x : Space) 0, abs_le.1 x.2.1⟩ : Seg) = x₀ y),
        (hτc x t).2.1.symm.trans e1, e2⟩
    rw [(hτc x t).1] at e0
    exact e0.trans
      (congrArg (fun z => (Φ (x₀ y, (z, t)) : ℝ)) (Subtype.ext e2 : z₀ y = z₁))
  have hbs : ∀ x y t, modelBottom T B (υ (x, t)) = modelSide T B (μ (y, t)) →
      modelBottom T B x = modelSide T B y := fun x y t e => by
    obtain ⟨e0, e1, e2⟩ := modelBottom_eq_modelSide_iff.1 e
    refine modelBottom_eq_modelSide_iff.2
      ⟨congrArg Subtype.val ((hΦ (z₂, t)).1 (Subtype.ext ?_) :
        (⟨(x : Space) 0, abs_le.1 x.2.1⟩ : Seg) = x₀ y),
        (hυc x t).2.1.symm.trans e1, e2⟩
    rw [(hυc x t).1] at e0
    exact e0.trans
      (congrArg (fun z => (Φ (x₀ y, (z, t)) : ℝ)) (Subtype.ext e2 : z₀ y = z₂))
  have hb' : ∀ t, Function.Bijective fun p => Ψ (p, t) := fun t => by
    refine ⟨fun p q e => ?_, fun p => ?_⟩
    · replace e : Ψ (p, t) = Ψ (q, t) := e
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases modelSurface_cases' q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [pt, ps, pb] at e
      · exact congrArg _ ((hτ t).1 (modelTop_injective e))
      · exact hts x y t e
      · exact absurd e (modelTop_ne_modelBottom _ _)
      · exact (hts y x t e.symm).symm
      · exact congrArg _ ((hμ t).1 (modelSide_injective e))
      · exact (hbs y x t e.symm).symm
      · exact absurd e.symm (modelTop_ne_modelBottom _ _)
      · exact hbs x y t e
      · exact congrArg _ ((hυ t).1 (modelBottom_injective e))
    · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain ⟨y, hy⟩ := (hτ t).2 x
        exact ⟨_, (pt y t).trans (congrArg _ hy)⟩
      · obtain ⟨y, hy⟩ := (hμ t).2 x
        exact ⟨_, (ps y t).trans (congrArg _ hy)⟩
      · obtain ⟨y, hy⟩ := (hυ t).2 x
        exact ⟨_, (pb y t).trans (congrArg _ hy)⟩
  obtain ⟨H, hH⟩ := P.exists_homeomorph_of_isotopy Ψ hb' fun p => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨c0, c1, c2⟩ := hτc x 1
      rw [pt]
      exact congrArg _ (Subtype.ext (space_ext
        (c0.trans (congrArg Subtype.val (hΦ1 _ z₁))) c1 c2))
    · rw [ps]
      exact congrArg _ (Subtype.ext (space_ext (congrArg Subtype.val (hΦ1 _ _) :) rfl rfl))
    · obtain ⟨c0, c1, c2⟩ := hυc x 1
      rw [pb]
      exact congrArg _ (Subtype.ext (space_ext
        (c0.trans (congrArg Subtype.val (hΦ1 _ z₂))) c1 c2))
  refine Quot.sound (equivalent_of_homeomorph (H.trans F) fun p => ?_)
  show F (H (P.param p)) = _
  rw [hH]
  rcases modelSurface_cases' p with ⟨q', rfl⟩ | ⟨p', rfl⟩ | ⟨q', rfl⟩
  · obtain ⟨i, x, hx, e', key⟩ := ht q'
    obtain ⟨c0, c1, c2⟩ := hτc q' 0
    rw [pt]
    exact key _ (c0.trans (hΦ0 i ⟨x, abs_le.1 hx⟩ _ z₁ e')) c1 c2
  · obtain ⟨i, x, hx, e', key⟩ := hs p'
    rw [ps]
    exact key _ (hΦ0 i ⟨x, abs_le.1 hx⟩ (x₀ p') (z₀ p') e') rfl rfl
  · obtain ⟨i, x, hx, e', key⟩ := hb q'
    obtain ⟨c0, c1, c2⟩ := hυc q' 0
    rw [pb]
    exact key _ (c0.trans (hΦ0 i ⟨x, abs_le.1 hx⟩ _ z₂ e')) c1 c2

end Cobordism

end FiniteTypeFoundations

end
