/-
Flattenings of an oriented gluing, read on its closed normal paths.
-/
import Canon.Lemmas.Checks.Triangulation.EdgeLoops
import Canon.Lemmas.Checks.Triangulation.NormalLoops
import Canon.FurtherNotions.GluingFlattening

/-!
# Flattenings, read on closed normal paths

Neumann asks of a flattening that the parity along every closed normal path be zero and that the
log-parameter around every edge be zero, so along every closed normal path that just encircles an
edge.  In a strong flattening the log-parameter along every closed normal path in the star of a
vertex is zero.  The paths are those in the glued space.

## Main results

* `Checks.isFlattening_iff`
* `Checks.isStrongFlattening_iff`
-/

namespace Checks

open FlattenedBloch FurtherNotions Checks.OrderedGluing

variable {K : _root_.OrderedGluing} {ε : Fin K.numTet → ℤ}

/-- Opposite edges have the same parity parameter. -/
theorem edgeParity_eq (F : Flattening) {i j a b : Fin 4} (h : Function.Injective ![i, j, a, b]) :
    F.edgeParity i j = F.edgeParity a b := by
  have key : ∀ i j a b : Fin 4, Function.Injective ![i, j, a, b] → edgePair i j = edgePair a b := by
    decide
  rw [Flattening.edgeParity, key i j a b h]
  rfl

/-- **The log-parameter around an edge** is, up to sign, the one along the walk around it. -/
theorem exists_linkLogParam_around (hε : K.IsOrientation ε) (F : Fin K.numTet → Flattening) {m : ℕ}
    {y : Fin (m + 1) → Flag K} (hy : ∀ k, y (k + 1) = around (y k)) :
    ∃ s : ℤˣ, linkLogParam K ε F (fun k => ((y k).1, (y k).2 2, (y k).2 3)) (fun k => (y k).2 0) =
      s • ∑ k, ε (y k).1 • (F (y k).1).edgeParam ((y k).2 0) ((y k).2 1) := by
  have h₁ : ∀ σ : Equiv.Perm (Fin 4), OrderedGluing.cornerSign 1 (σ 0) (σ 2) (σ 3) =
      Equiv.Perm.sign σ ∧ OrderedGluing.fourth (σ 0) (σ 2) (σ 3) = σ 1 := by decide
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (u : ℤ) = ε (y 0).1 := by
    rcases hε.1 (y 0).1 with h | h
    · exact ⟨1, h.symm⟩
    · exact ⟨-1, h.symm⟩
  refine ⟨u * Equiv.Perm.sign (y 0).2, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := sign_eq_of_around hε hy k
  rw [← hu, ← Units.val_mul] at hs
  have hc : OrderedGluing.cornerSign (ε (y k).1) ((y k).2 0) ((y k).2 2) ((y k).2 3) =
      (u * Equiv.Perm.sign (y 0).2 : ℤˣ) := by
    rw [← hs, ← (h₁ (y k).2).1, OrderedGluing.cornerSign, OrderedGluing.cornerSign, one_mul]
  rw [hc, (h₁ (y k).2).2]
  rfl

/-- The parity is zero along all closed normal paths in the glued space that leave no tetrahedron by
their entry triangle exactly when it is so for their passages. -/
theorem forall_sum_edgeParity_iff (F : Fin K.numTet → Flattening) :
    (∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
      (∀ k, (γ k).2.1 ≠ (γ k).2.2) → ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0) ↔
    ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4)
      (p : C(AddCircle ((m + 1 : ℕ) : ℝ), K.Space)), IsNormalLoop γ p →
        ∀ a b : Fin (m + 1) → Fin 4, (∀ k, Function.Injective ![(γ k).2.1, (γ k).2.2, a k, b k]) →
          ∑ k, (F (γ k).1).edgeParity (a k) (b k) = 0 := by
  refine forall₂_congr fun m γ => ⟨fun hp p hγ a b h => ?_, fun hp hγ hne => ?_⟩
  · rw [← hp ((isNormalPath_iff_exists_loop γ).2 ⟨p, hγ⟩)
      fun k => (h k).ne (show (0 : Fin 4) ≠ 1 by decide)]
    exact Finset.sum_congr rfl fun k _ => (edgeParity_eq _ (h k)).symm
  · have hab : ∀ i j : Fin 4, i ≠ j → ∃ a b : Fin 4, Function.Injective ![i, j, a, b] := by decide
    obtain ⟨p, h⟩ := (isNormalPath_iff_exists_loop γ).1 hγ
    choose a b h' using fun k => hab _ _ (hne k)
    rw [← hp p h a b h']
    exact Finset.sum_congr rfl fun k _ => edgeParity_eq _ (h' k)

/-- An edge and a triangle at it, with the ends of the edge exchanged. -/
def swapEnds (x : Flag K) : Flag K := (x.1, x.2 * Equiv.swap 0 1)

/-- The ends of the edge play the same part in the walk around it. -/
theorem around_swapEnds (x : Flag K) : around (swapEnds x) = swapEnds (around x) := by
  have h : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
      Equiv.swap 2 3 * Equiv.swap 0 1 := by decide
  have h₃ : (x.2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 3 = x.2 3 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  simp only [around, swapEnds, Equiv.coe_fn_mk, Flag.cross, Flag.turn, h₃, mul_assoc, h]

/-- A closed normal path that can be drawn to both ends of an edge walks around this edge. -/
theorem eq_around {m : ℕ} {y : Fin (m + 1) → Flag K}
    (h₀ : K.IsLinkCurve (fun k => ((y k).1, (y k).2 2, (y k).2 3)) fun k => (y k).2 0)
    (h₁ : K.IsLinkCurve (fun k => ((y k).1, (y k).2 2, (y k).2 3)) fun k => (y k).2 1)
    (k : Fin (m + 1)) : y (k + 1) = around (y k) := by
  have key : ∀ σ τ : Equiv.Perm (Fin 4), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ := by decide
  have h := h₀.1 k
  rw [finRotate_apply, partner_eq_around, Prod.mk.injEq] at h
  obtain ⟨-, l, hl, hl'⟩ := h₀.2 k
  obtain ⟨-, n, hn, hn'⟩ := h₁.2 k
  refine Prod.ext h.1.symm (key _ _ ?_ ?_ h.2.symm)
  · rw [around_succAbove _ (by decide) (by decide) hl, h.2]
    exact hl'
  · rw [around_succAbove _ (by decide) (by decide) hn, h.2]
    exact hn'

/-- **Flattenings.** For signs that orient the gluing, flattenings of the tetrahedra with the given
shapes form a flattening of the gluing exactly when

* the parity is zero along every closed normal path in the glued space that leaves no tetrahedron by
  its entry triangle: the sum of the parity parameters of the edges passed, `a k` and `b k` being
  the ends of the `k`-th one;
* the log-parameter is zero along every closed normal path that just encircles an edge: it can be
  drawn to both ends `a k` and `b k` of the edge, and it makes no passage twice. -/
theorem isFlattening_iff (hε : K.IsOrientation ε) {z : Fin K.numTet → PreBloch.Shape}
    {F : Fin K.numTet → Flattening} (hF : ∀ t, (F t).z = z t) :
    IsFlattening K ε z F ↔
      (∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4)
        (p : C(AddCircle ((m + 1 : ℕ) : ℝ), K.Space)), IsNormalLoop γ p →
          ∀ a b : Fin (m + 1) → Fin 4,
            (∀ k, Function.Injective ![(γ k).2.1, (γ k).2.2, a k, b k]) →
              ∑ k, (F (γ k).1).edgeParity (a k) (b k) = 0) ∧
      ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a b : Fin (m + 1) → Fin 4)
        (H H' : C(AddCircle ((m + 1 : ℕ) : ℝ), C(unitInterval, K.Space))),
          (∀ k, Function.Injective ![a k, b k, (γ k).2.1, (γ k).2.2]) → Function.Injective γ →
            IsConeLoop γ a H → IsConeLoop γ b H' → linkLogParam K ε F γ a = 0 := by
  classical
  have key : ∀ {m : ℕ} {y : Fin (m + 1) → Flag K}, (∀ k, y (k + 1) = around (y k)) →
      Function.Injective y → ∑ e with K.EdgeGlued (y 0).edge e, ε e.1 •
        (F e.1).edgeParam e.2.1 e.2.2 =
      ∑ k, ε (y k).1 • (F (y k).1).edgeParam ((y k).2 0) ((y k).2 1) :=
    fun hy hi => sum_edgeGlued hε hy hi _
  rw [← forall_sum_edgeParity_iff]
  constructor
  · rintro ⟨-, -, he, hp⟩
    refine ⟨fun m => hp _, fun m γ a b H H' hi hγ hH hH' => ?_⟩
    let y : Fin (m + 1) → Flag K := fun k =>
      ((γ k).1, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hi k)))
    have hyi : Function.Injective y := fun k l h =>
      hγ (congrArg (fun x : Flag K => (x.1, x.2 2, x.2 3)) h :)
    have hy : ∀ k, y (k + 1) = around (y k) :=
      eq_around ((isLinkCurve_iff_exists_coneLoop γ a).2 ⟨H, hH⟩)
        ((isLinkCurve_iff_exists_coneLoop γ b).2 ⟨H', hH'⟩)
    obtain ⟨s, hs⟩ := exists_linkLogParam_around hε F hy
    refine hs.trans ((smul_eq_zero_iff_eq s).2 ?_)
    rcases lt_or_gt_of_ne ((y 0).2.injective.ne (show (0 : Fin 4) ≠ 1 by decide)) with h | h
    · rw [← key hy hyi, he _ h]
    · have hc : ∀ (F : Flattening) (a b : Fin 4), F.edgeParam a b = F.edgeParam b a := by
        have h : ∀ a b : Fin 4, edgePair a b = edgePair b a := by decide
        exact fun F a b => congrArg F.logParam (h a b)
      have hs' : Function.Injective (swapEnds (K := K)) := fun x x' h =>
        Prod.ext (Prod.ext_iff.1 h).1 (mul_right_cancel (Prod.ext_iff.1 h).2)
      have h' := (key (y := fun k => swapEnds (y k)) (fun k => by rw [hy, around_swapEnds])
        (hs'.comp hyi)).symm.trans (he _ h)
      exact (Finset.sum_congr rfl fun k _ => congrArg _ (hc _ _ _)).trans h'
  · rintro ⟨hp, he⟩
    refine ⟨hε, hF, fun e hlt => ?_, fun m => ?_⟩
    · have h₀ : ∀ a b : Fin 4, a ≠ b → ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by decide
      have h₁ : ∀ σ : Equiv.Perm (Fin 4), Function.Injective ![σ 0, σ 1, σ 2, σ 3] := by decide
      have h₂ : ∀ σ τ : Equiv.Perm (Fin 4), σ 2 = τ 2 → σ 3 = τ 3 →
          Equiv.Perm.sign σ = Equiv.Perm.sign τ → σ = τ := by decide
      obtain ⟨t, a, b⟩ := e
      obtain ⟨σ, rfl, rfl⟩ := h₀ a b hlt.ne
      obtain ⟨m, y, hy₀, hy, hi⟩ := exists_around (K := K) (t, σ)
      obtain ⟨s, hs⟩ := exists_linkLogParam_around hε F hy
      obtain ⟨H, hH⟩ := (isLinkCurve_iff_exists_coneLoop _ _).1 (isLinkCurve_around hy)
      obtain ⟨H', hH'⟩ := (isLinkCurve_iff_exists_coneLoop _ _).1
        (isLinkCurve_around (y := fun k => swapEnds (y k)) fun k => by rw [hy, around_swapEnds])
      have h₃ : Function.Injective fun k => ((y k).1, (y k).2 2, (y k).2 3) := fun k l h => by
        simp only [Prod.mk.injEq] at h
        have hs := (sign_eq_of_around hε hy k).trans (sign_eq_of_around hε hy l).symm
        have h' : ε (y l).1 ≠ 0 := by rcases hε.1 (y l).1 with e | e <;> simp [e]
        rw [h.1] at hs
        exact hi (Prod.ext h.1 (h₂ _ _ h.2.1 h.2.2 (Units.ext (mul_left_cancel₀ h' hs))))
      have hz := he m _ _ (fun k => (y k).2 1) H H' (fun k => h₁ (y k).2) h₃ hH hH'
      rw [show (t, σ 0, σ 1) = (y 0).edge by rw [hy₀]; rfl, key hy hi]
      exact (smul_eq_zero_iff_eq s).1 (hs.symm.trans hz)
    · cases m
      · exact fun _ _ _ => rfl
      · exact hp _

/-- **Strong flattenings.** For signs that orient the gluing, flattenings of the tetrahedra form a
strong flattening exactly when

* the parity is zero along every closed normal path in the glued space that leaves no tetrahedron by
  its entry triangle: the sum of the parity parameters of the edges passed, `a k` and `b k` being
  the ends of the `k`-th one;
* the log-parameter is zero along every closed normal path that can be drawn to a vertex. -/
theorem isStrongFlattening_iff (hε : K.IsOrientation ε) (F : Fin K.numTet → Flattening) :
    IsStrongFlattening K ε F ↔
      (∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4)
        (p : C(AddCircle ((m + 1 : ℕ) : ℝ), K.Space)), IsNormalLoop γ p →
          ∀ a b : Fin (m + 1) → Fin 4,
            (∀ k, Function.Injective ![(γ k).2.1, (γ k).2.2, a k, b k]) →
              ∑ k, (F (γ k).1).edgeParity (a k) (b k) = 0) ∧
      ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4)
        (H : C(AddCircle ((m + 1 : ℕ) : ℝ), C(unitInterval, K.Space))), IsConeLoop γ a H →
          linkLogParam K ε F γ a = 0 := by
  constructor
  · rintro ⟨-, -, hl, hp⟩
    exact ⟨(forall_sum_edgeParity_iff F).1 hp, fun m γ a H hγ =>
      hl m γ a ((isLinkCurve_iff_exists_coneLoop γ a).2 ⟨H, hγ⟩)⟩
  · rintro ⟨hp, hl⟩
    obtain ⟨-, -, he, -⟩ := (isFlattening_iff hε fun _ => rfl).2
      ⟨hp, fun m γ a _ H _ _ _ hH _ => hl m γ a H hH⟩
    exact ⟨hε, he, fun m γ a hγ => ((isLinkCurve_iff_exists_coneLoop γ a).1 hγ).elim
      fun H => hl m γ a H, (forall_sum_edgeParity_iff F).2 hp⟩

end Checks
