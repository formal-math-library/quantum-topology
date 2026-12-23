import Canon.Bordism.Higher.Structured
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushCoord

/-!
# Pushing one coordinate of the graph of a structure

A graph with an exact band along the hyperplane `x_p = 0` is pulled back along the push of the
coordinate `p` by a depth depending on the parameters: a product with `[0, d]` is put in at the
hyperplane.  A vector has its component `p` multiplied by the rate of the push.

## Main definitions

* `CobordismSingularities.Extend.IsExactBand p ε G`: exact bands of radius `ε`.
* `CobordismSingularities.Extend.IsPushDepth W d`: depths below twice the width, smooth.
* `CobordismSingularities.Extend.pushBand p W d G`: the graph pulled back.

## Main results

* `CobordismSingularities.Extend.mem_pushBand_iff_of_lt`: the band grows by the depth.
* `CobordismSingularities.Extend.pushBand_preimage_map`: the push commutes with the maps of
  extended simplices.
-/

open Bundle HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n l l' p q : ℕ} {F B : Type} {E : B → Type}

/-- A point with its coordinate `p` replaced. -/
def setPt (p : ℕ) (a : ℝ) (y : TotalInf n l) : TotalInf n l :=
  (Function.update y.1 p a, y.2)

/-- The replaced coordinate. -/
@[simp]
theorem setPt_apply (p : ℕ) (a : ℝ) (y : TotalInf n l) : (setPt p a y).1 p = a :=
  Function.update_self ..

/-- The other coordinates are kept. -/
theorem setPt_of_ne (h : q ≠ p) (a : ℝ) (y : TotalInf n l) : (setPt p a y).1 q = y.1 q :=
  Function.update_of_ne h ..

/-- The times and parameters are kept. -/
@[simp]
theorem setPt_snd (p : ℕ) (a : ℝ) (y : TotalInf n l) : (setPt p a y).2 = y.2 :=
  rfl

/-- Replacing twice. -/
@[simp]
theorem setPt_setPt (p : ℕ) (a b : ℝ) (y : TotalInf n l) :
    setPt p a (setPt p b y) = setPt p a y :=
  Prod.ext (Function.update_idem ..) rfl

/-- Replacing a coordinate by itself. -/
@[simp]
theorem setPt_self (p : ℕ) (y : TotalInf n l) : setPt p (y.1 p) y = y :=
  Prod.ext (Function.update_eq_self ..) rfl

/-- Where the coordinate `p` is less than `ε` the triples are those of the hyperplane, moved
along that coordinate: the vectors and their values stay. -/
def IsExactBand (p : ℕ) (ε : (Fin n → ℝ) × ExtSimplex l → ℝ) (G : Set (GraphInf F E n l)) :
    Prop :=
  ∀ z : GraphInf F E n l, z.1.1.1 p < ε z.1.1.2 →
    (z ∈ G ↔ 0 ≤ z.1.1.1 p ∧ ((setPt p 0 z.1.1, z.1.2), z.2) ∈ G)

/-- The width is positive and the depth is a smooth function of the parameters with values
between zero and twice the width. -/
structure IsPushDepth (W : ℝ) (d : ExtSimplex l → ℝ) : Prop where
  pos : 0 < W
  mem : ∀ s, d s ∈ Icc 0 (2 * W)
  exists_smooth : ∃ τ : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ τ ∧ ∀ s, d s = τ s.1

variable {W : ℝ} {d : ExtSimplex l → ℝ}

/-- The depth is at most three widths. -/
theorem IsPushDepth.le_three (hd : IsPushDepth W d) (s : ExtSimplex l) : d s ≤ 3 * W := by
  linarith [(hd.mem s).2, hd.pos]

/-- The point and vector over which a point and vector of the pushed graph lie. -/
def movePush (p : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ)
    (u : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))) : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) :=
  (setPt p (push W (d u.1.2.2) (u.1.1 p)) u.1,
    (Function.update u.2.1 p (pushRate W (d u.1.2.2) (u.1.1 p) * u.2.1 p), u.2.2))

/-- The graph pulled back along the push of the coordinate `p`, on the side `0 ≤ x_p`. -/
def pushBand (p : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ) (G : Set (GraphInf F E n l)) :
    Set (GraphInf F E n l) :=
  {z | 0 ≤ z.1.1.1 p ∧ (movePush p W d z.1, z.2) ∈ G}

/-! ### Naturality -/

/-- The push commutes with the maps of simplices. -/
theorem pushBand_preimage_map (p : ℕ) (W : ℝ) (d : ExtSimplex l → ℝ)
    (G : Set (GraphInf F E n l)) (f : Fin (l' + 1) → Fin (l + 1)) :
    pushBand p W (fun s => d (ExtSimplex.map f s)) (GraphInf.map f ⁻¹' G) =
      GraphInf.map f ⁻¹' pushBand p W d G :=
  rfl

/-! ### The pushed graph -/

variable {G : Set (GraphInf F E n l)}

/-- Where the rate is one only the point moves. -/
theorem movePush_of_rate {u : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))}
    (h : pushRate W (d u.1.2.2) (u.1.1 p) = 1) :
    movePush p W d u = (setPt p (push W (d u.1.2.2) (u.1.1 p)) u.1, u.2) := by
  simp [movePush, h]

/-- At depth zero the graph is kept. -/
theorem pushBand_of_depth_eq_zero (h : ∀ s, d s = 0) (hG : ∀ z ∈ G, 0 ≤ z.1.1.1 p) :
    pushBand p W d G = G := by
  ext z
  have hmove : 0 ≤ z.1.1.1 p → (movePush p W d z.1, z.2) = z := fun h0 => by
    rw [movePush_of_rate (by simp [pushRate, h])]
    simp [push, pushLine, h, max_eq_right h0]
  exact ⟨fun hz => hmove hz.1 ▸ hz.2, fun hz => ⟨hG z hz, (hmove (hG z hz)).symm ▸ hz⟩⟩

/-- Up to the depth and the band the pushed graph is the product with the hyperplane. -/
theorem mem_pushBand_iff_of_lt (hd : IsPushDepth W d) {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hG : IsExactBand p ε G) {z : GraphInf F E n l} (hε : 0 < ε z.1.1.2)
    (h3 : z.1.1.1 p ≤ 3 * W) (hlt : z.1.1.1 p < d z.1.1.2.2 + ε z.1.1.2) :
    z ∈ pushBand p W d G ↔ 0 ≤ z.1.1.1 p ∧ ((setPt p 0 z.1.1, z.1.2), z.2) ∈ G := by
  refine and_congr_right fun _ => ?_
  have hval : push W (d z.1.1.2.2) (z.1.1.1 p) < ε z.1.1.2 := by
    rw [push, pushLine_of_le hd.pos h3]
    exact max_lt hε (by linarith)
  rw [movePush_of_rate (pushRate_of_le hd.pos h3 _), hG _ (by simpa using hval)]
  simp [push_nonneg]

end CobordismSingularities.Extend
