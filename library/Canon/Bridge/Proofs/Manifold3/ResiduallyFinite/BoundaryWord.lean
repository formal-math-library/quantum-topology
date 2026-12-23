import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.BoundaryTorus
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Outer
import Canon.Lemmas.GroupTheory.CyclicFreeProduct.Words

/-!
# The word of a curve along the edge

A curve that runs once along the edge of the half plane past all the half discs and comes back
over the outer region reads, modulo the fibre, as a word in which each rotation occurs at most
once.

## Main results

* `Manifold3.exists_angle`: an arc of a circle and the way to close it.
* `Manifold3.BasePresentation.isLetterWord_of_curve`: the word.
-/

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval Real

noncomputable section

namespace Manifold3

/-- A line injected into the circle has an angle; from any later angle the circle closes up in
one of the two directions without passing an earlier one again. -/
theorem exists_angle {ι : C(ℝ, Circle)} (hι : Function.Injective ι) {u₀ : ℝ} (h₀ : ι u₀ = 1) :
    ∃ (τ : C(ℝ, ℝ)) (T : ℝ), (∀ u, Circle.exp (τ u) = ι u) ∧ τ u₀ = 0 ∧
      (T = 2 * π ∨ T = -(2 * π)) ∧
      ∀ u₁, u₀ ≤ u₁ → ∀ w ∈ uIcc (τ u₁) T, ∀ u ∈ Ioo u₀ u₁, Circle.exp w ≠ ι u := by
  obtain ⟨τ, ⟨hτ₀, hτ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ι u₀ 0
    (Circle.exp_zero.trans h₀.symm)
  have hlift : ∀ u, Circle.exp (τ u) = ι u := fun u => congrFun hτ u
  have hinj : Function.Injective τ := fun u v h => hι (by rw [← hlift u, ← hlift v, h])
  have hgap : ∀ u v, τ v - τ u < 2 * π := fun u v => by
    by_contra h
    obtain ⟨w, hw⟩ : τ u + 2 * π ∈ range τ :=
      (isPreconnected_range τ.continuous).ordConnected.out (mem_range_self u) (mem_range_self v)
        ⟨by linarith [Real.pi_pos], by linarith [not_lt.1 h]⟩
    have : w = u := hι (by rw [← hlift w, hw, Circle.exp_add, Circle.exp_two_pi, mul_one, hlift])
    rw [this] at hw
    linarith [Real.pi_pos]
  have hclose : ∀ {w u : ℝ}, Circle.exp w = ι u → w - τ u ∈ Ioo (0 : ℝ) (2 * π) → False :=
    fun {w u} h ⟨h1, h2⟩ => by
      rw [← hlift] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have h3 : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith) Real.two_pi_pos.le
      have h4 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
      norm_cast at h3 h4
      omega
  rcases τ.continuous.strictMono_of_inj hinj with hm | hm
  · refine ⟨τ, 2 * π, hlift, hτ₀, Or.inl rfl, fun u₁ hu₁ w hw u hu h => hclose h ?_⟩
    have h1 := hgap u₀ u₁
    have h2 := hm hu.1
    have h3 := hm hu.2
    rw [hτ₀] at h1 h2
    rw [uIcc_of_le (by linarith)] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · refine ⟨τ, -(2 * π), hlift, hτ₀, Or.inr rfl, fun u₁ hu₁ w hw u hu h => ?_⟩
    have h1 := hgap u₁ u₀
    have h2 := hm hu.1
    have h3 := hm hu.2
    rw [hτ₀] at h1 h2
    rw [uIcc_of_ge (by linarith)] at hw
    refine hclose (w := w + 2 * π) ?_ ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, h]

namespace BasePresentation

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X} {x : X}
  (P : BasePresentation S x)

/-- The point of the edge over a real number. -/
def edge (u : ℝ) : Quotient S.fibres := P.j ⟨(u : ℂ), by simp⟩

/-- The edge misses the half discs off the segments round their centres. -/
theorem edge_mem_outer_iff (u : ℝ) :
    P.edge u ∈ P.outer ↔ ∀ k : Fin P.r, 3 / 8 < |u - ((k : ℕ) : ℝ)| := by
  rw [edge, outer, mem_outerRegion_iff P.isOpenEmbedding]
  simp only [SeifertBase.outer, mem_ofPred_eq, radius]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The points half way between the centres are over the outer region. -/
theorem edge_half_mem_outer (n : ℕ) : P.edge ((n : ℝ) - 1 / 2) ∈ P.outer := by
  refine (P.edge_mem_outer_iff _).2 fun k => ?_
  rcases le_or_gt n (k : ℕ) with h | h
  · have : (n : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith
  · have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

variable (hX : NormalSurfaces.TorusUniqueness.IsToralPiece X)
include hX

/-- A curve along the edge past the first `n` half discs reads as a word in their rotations,
between any connecting paths over the outer region. -/
theorem isLetterWord_of_edge [(Subgroup.zpowers P.fibre).Normal] {G : C(ℝ, X)} {a : C(ℝ, ℝ)}
    (ha : ∀ u, S.fibreMk (G (a u)) = P.edge u) {s₀ : ℝ}
    (h₀ : a (-1 / 2) = s₀) (p₀ : Path x (G s₀)) (hp₀ : ∀ t, S.fibreMk (p₀ t) ∈ P.outer) :
    ∀ n : ℕ, n ≤ P.r → ∀ q : Path x (G (a ((n : ℝ) - 1 / 2))),
      (∀ t, S.fibreMk (q t) ∈ P.outer) → ∀ l : Path s₀ (a ((n : ℝ) - 1 / 2)),
      Group.IsLetterWord P.free P.rotation P.order (fun k : Fin P.r => (k : ℕ) < n)
        (QuotientGroup.mk' (Subgroup.zpowers P.fibre)
          (fromPath (qmk ((p₀.trans (l.map G.continuous)).trans q.symm)))) := by
  intro n
  induction n with
  | zero =>
    intro _ q hq l
    have e0 : s₀ = a ((0 : ℕ) - 1 / 2) := by rw [← h₀]; norm_num
    have hh : l.Homotopic ((Path.refl s₀).cast rfl e0.symm) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have e1 : qmk ((p₀.trans (l.map G.continuous)).trans q.symm) =
        qmk ((p₀.trans (((Path.refl s₀).cast rfl e0.symm).map G.continuous)).trans q.symm) := by
      simp only [Path.Homotopic.Quotient.mk_trans]
      rw [show qmk (l.map G.continuous) = qmk (((Path.refl s₀).cast rfl e0.symm).map G.continuous)
        from Quotient.sound (hh.map G)]
    rw [e1]
    have hmem : QuotientGroup.mk' (Subgroup.zpowers P.fibre) (fromPath (qmk
        ((p₀.trans (((Path.refl s₀).cast rfl e0.symm).map G.continuous)).trans q.symm))) ∈
          P.free.range := by
      refine P.mk_trans_symm_mem_range_free _ _ (fun t => ?_) hq
      have : (p₀.trans (((Path.refl s₀).cast rfl e0.symm).map G.continuous)) t ∈ range p₀ := by
        have h := mem_range_self (f := p₀.trans
          (((Path.refl s₀).cast rfl e0.symm).map G.continuous)) t
        rw [Path.trans_range] at h
        rcases h with h | ⟨s, hs⟩
        · exact h
        · exact ⟨1, hs ▸ p₀.target⟩
      obtain ⟨s, hs⟩ := this
      rw [← hs]
      exact hp₀ s
    obtain ⟨b, hb⟩ := hmem
    exact hb ▸ Group.isLetterWord_map _ _ _ _ b
  | succ n ih =>
    intro hn q hq l
    let k : Fin P.r := ⟨n, by omega⟩
    obtain ⟨q₀, hq₀⟩ := P.exists_path_outer hX (y := G (a ((n : ℝ) - 1 / 2)))
      (by rw [ha]; exact P.edge_half_mem_outer n)
    let s : Path (a ((n : ℝ) - 1 / 2)) (a (((n + 1 : ℕ) : ℝ) - 1 / 2)) :=
      { toFun := fun t => a ((n : ℝ) - 1 / 2 + t)
        continuous_toFun := a.continuous.comp (continuous_const.add continuous_subtype_val)
        source' := by simp
        target' := congrArg a (by push_cast [Set.Icc.coe_one]; ring) }
    let l₀ : Path s₀ (a ((n : ℝ) - 1 / 2)) := PathConnectedSpace.somePath _ _
    obtain ⟨b₁, b₂, e, he⟩ := P.exists_eq_of_edge k _ _ q₀ (s.map G.continuous) q hq₀ hq
      fun t z hz => by
        show S.fibreMk (G (a _)) = _
        rw [ha, edge]
        exact congrArg P.j (Subtype.ext (by rw [hz]))
    have hsplit : fromPath (qmk ((p₀.trans (l.map G.continuous)).trans q.symm)) =
        fromPath (qmk ((q₀.trans (s.map G.continuous)).trans q.symm)) *
          fromPath (qmk ((p₀.trans (l₀.map G.continuous)).trans q₀.symm)) := by
      have hm : qmk (l.map G.continuous) =
          (qmk (l₀.map G.continuous)).trans (qmk (s.map G.continuous)) := by
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
        exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map G)
      show qmk _ = Path.Homotopic.Quotient.trans (qmk _) (qmk _)
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (qmk q₀).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rw [hsplit, map_mul, he]
    refine ((ih (by omega) q₀ hq₀ l₀).segment_mul (k := k) (lt_irrefl n) (P.order_pos k)
      (P.rotation_pow k) b₁ b₂ e).mono ?_
    rintro j (hj | rfl)
    exacts [Nat.lt_succ_of_lt hj, Nat.lt_succ_self n]

/-- **The word.** A curve along the edge closed up over the outer region. -/
theorem isLetterWord_of_curve [(Subgroup.zpowers P.fibre).Normal] {G : C(ℝ, X)} {a : C(ℝ, ℝ)}
    (ha : ∀ u, S.fibreMk (G (a u)) = P.edge u) {s₀ T : ℝ}
    (h₀ : a (-1 / 2) = s₀)
    (hout : ∀ w ∈ uIcc (a ((P.r : ℝ) - 1 / 2)) T, S.fibreMk (G w) ∈ P.outer)
    (p₀ : Path x (G s₀)) (p₁ : Path x (G T)) (hp₀ : ∀ t, S.fibreMk (p₀ t) ∈ P.outer)
    (hp₁ : ∀ t, S.fibreMk (p₁ t) ∈ P.outer) (l : Path s₀ T) :
    Group.IsLetterWord P.free P.rotation P.order (fun _ : Fin P.r => True)
      (QuotientGroup.mk' (Subgroup.zpowers P.fibre)
        (fromPath (qmk ((p₀.trans (l.map G.continuous)).trans p₁.symm)))) := by
  set u := a ((P.r : ℝ) - 1 / 2)
  let c : Path u T :=
    { toFun := fun t => u + (t : ℝ) * (T - u)
      continuous_toFun := continuous_const.add (continuous_subtype_val.mul continuous_const)
      source' := by simp
      target' := by simp }
  have hc : ∀ t, S.fibreMk (G (c t)) ∈ P.outer := fun t => hout _ (by
    show u + (t : ℝ) * (T - u) ∈ uIcc u T
    rw [← segment_eq_uIcc]
    exact ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, by simp only [smul_eq_mul]; ring⟩)
  let q : Path x (G u) := p₁.trans (c.map G.continuous).symm
  have hq : ∀ t, S.fibreMk (q t) ∈ P.outer := fun t => by
    have h := mem_range_self (f := q) t
    rw [Path.trans_range, Path.symm_range] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    exacts [hp₁ s, hc s]
  let l₁ : Path s₀ u := PathConnectedSpace.somePath _ _
  have hm : qmk (l.map G.continuous) =
      (qmk (l₁.map G.continuous)).trans (qmk (c.map G.continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
    exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map G)
  have e : qmk ((p₀.trans (l.map G.continuous)).trans p₁.symm) =
      qmk ((p₀.trans (l₁.map G.continuous)).trans q.symm) := by
    simp only [q, Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans, hm,
      Path.Homotopic.Quotient.trans_assoc]
  rw [e]
  exact (P.isLetterWord_of_edge hX ha h₀ p₀ hp₀ P.r le_rfl q hq l₁).mono fun _ _ => trivial

end BasePresentation

end Manifold3
