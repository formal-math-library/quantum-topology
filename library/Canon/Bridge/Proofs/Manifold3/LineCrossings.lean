/-
A line that crosses a collared surface and returns to it up to homotopy.
-/
import Canon.Bridge.Proofs.Manifold3.CutHNN

/-!
# Crossings of a line with a collared surface

A line in a manifold crosses a collared surface at the integers and is elsewhere off it.  If a
stretch of the line between two crossings is homotopic, with fixed ends, into the surface, then so
is the stretch between some two successive crossings, and it leaves and meets the surface on the
same side.  In the tree of the surface the line is a sequence of successive edges, and a sequence
that returns to an edge repeats one, as every edge separates the tree.

## Main definitions

* `Canon.TwoSidedCut.stretch`: the class of a stretch of a line.

## Main results

* `Canon.TwoSidedCut.exists_eq_succ`: the statement in the tree.
* `Canon.TwoSidedCut.exists_homotopic_stretch`
* `Canon.TwoSidedCut.mk_push_eq_stretch`: a path of the surface that is homotopic to a stretch,
  pushed along the collar.
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

section Stretch

variable {X : Type*} [TopologicalSpace X] (ℓ : C(ℝ, X))

/-- The class of the stretch of a line between two parameters. -/
def stretch (x y : ℝ) : Quotient (ℓ x) (ℓ y) := qmk ((Path.segment x y).map ℓ.continuous)

theorem mk_map_eq_stretch {x y : ℝ} (Γ : Path x y) : qmk (Γ.map ℓ.continuous) = stretch ℓ x y :=
  Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic Γ (Path.segment x y)).map ℓ)

theorem stretch_trans (x y z : ℝ) : (stretch ℓ x y).trans (stretch ℓ y z) = stretch ℓ x z := by
  rw [stretch, stretch, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans, mk_map_eq_stretch]

/-- Classes of paths cancel on the left. -/
private theorem trans_cancel {x y z : X} (p : Quotient x y) {q q' : Quotient y z}
    (h : p.trans q = p.trans q') : q = q' := by
  have h' := congrArg p.symm.trans h
  rwa [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.refl_trans] at h'

private theorem cast_square {x y p q p' q' : X} {a : Quotient x p} {b : Quotient p q}
    {m : Quotient x y} {c : Quotient y q} (h : a.trans b = m.trans c) (hp : p' = p) (hq : q' = q) :
    (a.cast rfl hp).trans (b.cast hp hq) = m.trans (c.cast rfl hq) := by
  subst hp hq
  simpa using h

end Stretch

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {ℓ : C(ℝ, M)}

/-- The path out along the collar from a crossing, when the line follows the collar. -/
theorem out_cast_eq_stretch {x : ℝ} (hx : ℓ x ∈ C.surface) {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : g 0 = x) (h : ∀ t : I, C.collar (⟨ℓ x, hx⟩, t * a) = ℓ (g (t * a)))
    (e : ℓ (g a) = C.collar (⟨ℓ x, hx⟩, a)) :
    (C.out ⟨ℓ x, hx⟩ a).cast rfl e = stretch ℓ x (g a) := by
  subst hg0
  let Γ : Path (g 0) (g a) := (Path.segment 0 a).map hg
  rw [C.out_eq, ← Path.Homotopic.Quotient.mk_cast, ← mk_map_eq_stretch ℓ Γ]
  refine congrArg qmk (Path.ext (funext fun t => ?_))
  have ht : AffineMap.lineMap (0 : ℝ) a (t : ℝ) = t * a := by
    rw [AffineMap.lineMap_apply_ring', sub_zero, add_zero]
  show C.collar (_, Path.segment 0 a t) = ℓ (g (Path.segment 0 a t))
  rw [Path.segment_apply, ht]
  exact h t

/-- **A path of the surface that is homotopic to a stretch of a line,** pushed along the collar, is
homotopic to a stretch, when the line follows the collar. -/
theorem mk_push_eq_stretch {x y x' y' a : ℝ} {hx : ℓ x ∈ C.surface} {hy : ℓ y ∈ C.surface}
    (η : Path (⟨ℓ x, hx⟩ : C.surface) ⟨ℓ y, hy⟩)
    (h : qmk (η.map continuous_subtype_val) = stretch ℓ x y)
    {ex : ℓ x' = C.collar (⟨ℓ x, hx⟩, a)} {ey : ℓ y' = C.collar (⟨ℓ y, hy⟩, a)}
    (hx' : (C.out ⟨ℓ x, hx⟩ a).cast rfl ex = stretch ℓ x x')
    (hy' : (C.out ⟨ℓ y, hy⟩ a).cast rfl ey = stretch ℓ y y') :
    (qmk ((η.prod (Path.refl a)).map C.isOpenEmbedding.continuous)).cast ex ey =
      stretch ℓ x' y' := by
  have h1 := cast_square (C.out_trans_collar (η.prod (Path.refl a))) ex ey
  change _ = (qmk (η.map continuous_subtype_val)).trans _ at h1
  rw [hx', hy', h, stretch_trans, ← stretch_trans ℓ x x' y'] at h1
  exact trans_cancel _ h1

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- **A line of successive edges that returns to an edge repeats an edge.**  The line goes from the
vertex `v k` through the edge `e k` to the vertex `v (k + 1)`. -/
theorem exists_eq_succ {x₀ : M} {e : ℤ → Piece x₀ C.surface} {v : ℤ → Piece x₀ C.surfaceᶜ}
    (h : ∀ k, (v k = C.minus (e k) ∧ v (k + 1) = C.plus (e k)) ∨
      (v k = C.plus (e k) ∧ v (k + 1) = C.minus (e k))) (n : ℕ) :
    ∀ i, e i = e (i + (n + 1)) → ∃ k, e k = e (k + 1) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro i hi
  by_cases h1 : e i = e (i + 1)
  · exact ⟨i, h1⟩
  by_cases h2 : ∃ m : ℕ, m < n ∧ e (i + 1) = e (i + 1 + (m + 1))
  · obtain ⟨m, hm, h3⟩ := h2
    exact ih m hm _ h3
  push Not at h2
  -- the second edge separates the ends of the line
  obtain ⟨f, hm, hp, hrest⟩ := C.exists_sideFunction hloc (e (i + 1))
  have hends : ∀ k, e k ≠ e (i + 1) → (f (v k) ↔ f (C.plus (e k))) ∧
      (f (v (k + 1)) ↔ f (C.plus (e k))) := fun k hk => by
    rcases h k with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [⟨hrest _ hk, Iff.rfl⟩, ⟨Iff.rfl, hrest _ hk⟩]
  have hline : ∀ m : ℕ, m ≤ n → (f (v (i + 1 + 1)) ↔ f (v (i + 1 + m + 1))) := fun m => by
    induction m with
    | zero => simp
    | succ m im =>
      intro hmn
      have h3 := hends (i + 1 + (m + 1)) (h2 m hmn).symm
      rw [im (by omega), Nat.cast_add_one, add_assoc (i + 1), h3.1, h3.2]
  have h3 := hends i h1
  have h4 := hends (i + (n + 1)) (hi ▸ h1)
  have h5 : f (v (i + 1)) ↔ f (v (i + 1 + 1)) := by
    rw [hline n le_rfl, h3.2, show i + 1 + (n : ℤ) + 1 = i + (n + 1) + 1 by ring, h4.2, ← hi]
  rcases h (i + 1) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h5
  exacts [(hm (h5.2 hp)).elim, (hm (h5.1 hp)).elim]

/-- **A stretch of a line that is homotopic into the surface** contains one between successive
crossings that is, and that one leaves and meets the surface on the same side: `ε k` is the side on
which the line leaves its crossing `k`, and it follows the collar there as `r` says. -/
theorem exists_homotopic_stretch (hℓ : ∀ x, ℓ x ∈ C.surface ↔ ∃ k : ℤ, x = k)
    {ε : ℤ → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) {r : ℝ → ℝ} (hr : Continuous r) (hr0 : r 0 = 0)
    (hrp : 0 < r 1 ∧ r 1 < 1) (hrn : -1 < r (-1) ∧ r (-1) < 0)
    (hcol : ∀ (k : ℤ) (hk : ℓ k ∈ C.surface) (t : ℝ), |t| ≤ 1 →
      C.collar (⟨ℓ k, hk⟩, t) = ℓ (k + ε k * r t))
    {i j : ℤ} (hij : i < j) {α : Path (ℓ i) (ℓ j)} (hα : ∀ t, α t ∈ C.surface)
    (h : qmk α = stretch ℓ i j) :
    ∃ (k : ℤ) (η : Path (ℓ k) (ℓ (k + 1 : ℤ))), (∀ t, η t ∈ C.surface) ∧
      qmk η = stretch ℓ k (k + 1 : ℤ) ∧ ε k = -ε (k + 1) := by
  have hk : ∀ k : ℤ, ℓ k ∈ C.surface := fun k => (hℓ _).2 ⟨k, rfl⟩
  let e : ℤ → Piece (ℓ 0) C.surface := fun k => Piece.of (hk k) (stretch ℓ 0 k)
  have he : ∀ {i j : ℤ}, e i = e j ↔ ∃ η : Path (ℓ i) (ℓ j), (∀ t, η t ∈ C.surface) ∧
      qmk η = stretch ℓ i j := fun {i j} => by
    refine Piece.of_eq_of_iff.trans (exists_congr fun η => and_congr_right fun _ => ?_)
    rw [← stretch_trans ℓ 0 i j]
    exact ⟨fun h => (trans_cancel _ h).symm, fun h => by rw [h]⟩
  -- the ends of the edges
  have hside : ∀ (k : ℤ) {a : ℝ} (ha : a ≠ 0), |a| ≤ 1 → ∀ {x : ℝ} (hx : ℓ x ∈ C.surfaceᶜ),
      (∀ y ∈ segment ℝ (k + ε k * r a) x, ℓ y ∈ C.surfaceᶜ) →
      C.side ha (e k) = Piece.of hx (stretch ℓ 0 x) := fun k {a} ha ha1 {x} hx hseg => by
    have hx₁ := hcol k (hk k) a ha1
    have hmem := hseg _ (left_mem_segment ℝ _ _)
    rw [C.side_of, ← Piece.of_cast hx₁.symm hmem, quotient_trans_cast_right,
      C.out_cast_eq_stretch (hk k) (g := fun t => k + ε k * r t) (by fun_prop) (by simp [hr0])
        (fun t => hcol k (hk k) _ (by
          rw [abs_mul, abs_of_nonneg t.2.1]
          exact mul_le_one₀ t.2.2 (abs_nonneg _) ha1)), stretch_trans,
      ← Piece.of_trans hmem hx _ ((Path.segment (k + ε k * r a) x).map ℓ.continuous)]
    · rw [mk_map_eq_stretch, stretch_trans]
    · exact fun t => hseg _ (by
        rw [segment_eq_image_lineMap]
        exact mem_image_of_mem _ t.2)
  have hopen : ∀ k : ℤ, ∀ y ∈ Ioo (k : ℝ) (k + 1), ℓ y ∈ C.surfaceᶜ := fun k y hy hyS => by
    obtain ⟨m, rfl⟩ := (hℓ y).1 hyS
    have h1 : k < m := by exact_mod_cast hy.1
    have h2 : m < k + 1 := by exact_mod_cast hy.2
    omega
  let v : ℤ → Piece (ℓ 0) C.surfaceᶜ := fun k => Piece.of
    (x := ℓ ((k - 1 : ℤ) + 1 / 2)) (hopen (k - 1) _ (by constructor <;> linarith)) (stretch ℓ 0 _)
  have hbelow : ∀ (k : ℤ) {a : ℝ} (ha : a ≠ 0), |a| ≤ 1 → ε k * r a ∈ Ioo (-1 : ℝ) 0 →
      v k = C.side ha (e k) := fun k {a} ha ha1 h => by
    refine (hside k ha ha1 _ fun y hy => hopen (k - 1) y ?_).symm
    refine (convex_Ioo _ _).segment_subset ?_ ?_ hy <;> constructor <;> push_cast <;>
      linarith [h.1, h.2]
  have habove : ∀ (k : ℤ) {a : ℝ} (ha : a ≠ 0), |a| ≤ 1 → ε k * r a ∈ Ioo (0 : ℝ) 1 →
      v (k + 1) = C.side ha (e k) := fun k {a} ha ha1 h => by
    refine (hside k ha ha1 _ fun y hy => hopen k y ?_).symm
    refine (convex_Ioo _ _).segment_subset ?_ ?_ hy <;> constructor <;> push_cast <;>
      linarith [h.1, h.2]
  have hends : ∀ k, (v k = C.minus (e k) ∧ v (k + 1) = C.plus (e k) ∧ ε k = 1) ∨
      (v k = C.plus (e k) ∧ v (k + 1) = C.minus (e k) ∧ ε k = -1) := fun k => by
    have h1 : |(-1 : ℝ)| ≤ 1 := by simp
    rcases hε k with h | h
    · refine Or.inl ⟨hbelow k _ h1 ?_, habove k _ (by simp) ?_, h⟩ <;> rw [h, one_mul]
      exacts [hrn, hrp]
    · refine Or.inr ⟨hbelow k _ (by simp) ?_, habove k _ h1 ?_, h⟩ <;> rw [h, neg_one_mul] <;>
        constructor <;> linarith [hrn.1, hrn.2, hrp.1, hrp.2]
  obtain ⟨n, hn⟩ := Int.le.dest (Int.add_one_le_iff.2 hij)
  obtain ⟨k, hk'⟩ := C.exists_eq_succ hloc (fun k => (hends k).imp (fun h => ⟨h.1, h.2.1⟩)
    fun h => ⟨h.1, h.2.1⟩) n i (by
      rw [show i + ((n : ℤ) + 1) = j by rw [← hn]; ring]
      exact he.2 ⟨α, hα, h⟩)
  obtain ⟨η, hη, hη'⟩ := he.1 hk'
  refine ⟨k, η, hη, hη', ?_⟩
  have h3 := C.minus_ne_plus_self hloc (e (k + 1))
  rcases hends k with ⟨-, h1, e1⟩ | ⟨-, h1, e1⟩ <;>
    rcases hends (k + 1) with ⟨h2, -, e2⟩ | ⟨h2, -, e2⟩ <;> rw [hk', h2] at h1 <;> rw [e1, e2]
  · exact absurd h1 h3
  · rw [neg_neg]
  · exact absurd h1.symm h3

end Canon.TwoSidedCut
