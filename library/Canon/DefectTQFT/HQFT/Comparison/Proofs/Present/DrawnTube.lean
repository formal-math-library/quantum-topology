/-
The blackboard tube of some components of a drawn closed braid.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# The blackboard tube of a drawn link

Some components of a drawn closed braid have thin tubes whose discs lie in the half-planes of the
axis, and the framing of these tubes is the blackboard framing of the word.

## Main results

* `FieldTheoryResults.SurgeryHQFT.linkingNumber_of_drawn`: the linking number of two drawn components.
* `FieldTheoryResults.SurgeryHQFT.exists_linkingIntegral_drawn_pushoff`: a drawn component and its push-off.
* `FieldTheoryResults.SurgeryHQFT.exists_drawnTube`: the tube.
-/

open Set Braid Braid.ClosedBraid ReshetikhinTuraev
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- A link along drawn strands is braided. -/
theorem isBraided_drawn (hL : ∀ c t, L c t = drawnLoop w (f c) t) : IsBraided L :=
  isBraided_of_confLoop (isConfLoop_drawnPoint w) f L hL

/-- **Some components of a drawn closed braid belong to a drawing of all of them**, which with its
vertical framing is isotopic to the closed braid of the word. -/
theorem exists_wholeDrawing (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c') :
    ∃ (N : ℕ) (g : Fin N → Fin n) (hg : ∀ k, ∃! i, (strandPerm w).SameCycle (g i) k)
      (D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N) (hD : ∀ i t, D i t = drawnLoop w (g i) t)
      (hC : IsBraided (closedBraid w g hg)) (j : Fin m → Fin N), Function.Injective j ∧
      (∀ c, g (j c) = f c) ∧
      (upright D (isBraided_drawn hD)).IsotopicB (upright (closedBraid w g hg) hC) := by
  classical
  have hinj : Function.Injective fun c => Component.mk w (f c) := fun c c' h =>
    hf c c' (Quotient.exact h)
  -- all cycles, those of the given components at their base slots
  let e := Fintype.equivFin (Component w)
  let rep : Component w → Fin n :=
    Function.extend (fun c => Component.mk w (f c)) f fun q => Quotient.out q
  have hrep : ∀ q, Component.mk w (rep q) = q := fun q => by
    by_cases h : ∃ c, Component.mk w (f c) = q
    · obtain ⟨c, rfl⟩ := h
      exact congrArg (Component.mk w) (hinj.extend_apply _ _ c)
    · exact (congrArg (Component.mk w) (Function.extend_apply' _ _ _ h)).trans (Quotient.out_eq q)
  have hg : ∀ k : Fin n, ∃! i, (strandPerm w).SameCycle (rep (e.symm i)) k := fun k =>
    ⟨e (Component.mk w k), Quotient.exact ((hrep _).trans (e.symm_apply_apply _)), fun i hi =>
      e.symm_apply_eq.1 ((hrep _).symm.trans (Quotient.sound hi))⟩
  have hc := isConfLoop_drawnPoint w
  refine ⟨_, fun i => rep (e.symm i), hg,
    strandLink (strandPerm w) (fun k θ => pagePos n (drawnPoint w k θ)) _ hg
      (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
      (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
      (fun θ k l h => hc.inj θ k l (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun k θ => hc.pos k θ), fun _ _ => rfl,
    IsClosedBraid.isBraided ⟨_, isClosedBraidFrom_closedBraid w _ hg⟩,
    fun c => e (Component.mk w (f c)), e.injective.comp hinj, fun c =>
      (congrArg rep (e.symm_apply_apply _)).trans (hinj.extend_apply _ _ c),
    upright_isotopic_of_confHomotopic
      (restHomotopic_drawnPoint w (S := ∅) fun _ => notMem_empty _).confHomotopic _ hg _ _ _ _
      (fun _ _ => rfl) fun _ _ => rfl⟩

/-- **The linking number of two drawn components** is the entry of the linking matrix of the word;
the other components of the drawing need not be there. -/
theorem linkingNumber_of_drawn (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c')
    (hL : ∀ c t, L c t = drawnLoop w (f c) t) {a b : Fin m} (hab : a ≠ b) :
    L.linkingNumber a b = linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) := by
  obtain ⟨N, g, hg, D, hD, hC, j, hj, hgj, hiso⟩ := exists_wholeDrawing hf
  have hLD : ∀ c, (⇑L) c = D (j c) := fun c => funext fun t => by rw [hL, hD, hgj]
  rw [Knot.Link.linkingNumber_of_ne _ hab, hLD, hLD, ← hgj, ← hgj,
    ← linkingNumber_eq_linkingMatrix (isClosedBraidFrom_closedBraid w g hg) (hj.ne hab),
    ← Knot.Link.linkingNumber_of_ne _ (hj.ne hab)]
  exact hiso.toLink.linkingNumber_eq _ _

/-- **The linking of a drawn component with its vertical push-off** is its diagonal entry of the
linking matrix; the other components of the drawing need not be there. -/
theorem exists_linkingIntegral_drawn_pushoff
    (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c')
    (hL : ∀ c t, L c t = drawnLoop w (f c) t) (c : Fin m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (L c) (fun t => L c t + ε • EuclideanSpace.single 2 1) =
        4 * Real.pi * linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
  obtain ⟨N, g, hg, D, hD, hC, j, -, hgj, hiso⟩ := exists_wholeDrawing hf
  obtain ⟨ε₁, hε₁, e₁⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, e₂⟩ := IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq
    (K := upright (closedBraid w g hg) hC) (isClosedBraidFrom_closedBraid w g hg)
    (isBlackboard_upright _ _) (j c)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
  have key := (e₁ ε hε (hle.trans (min_le_left _ _)) (j c)).trans
    (e₂ ε hε (hle.trans (min_le_right _ _)))
  rw [hgj] at key
  have hLD : ∀ t, L c t = D (j c) t := fun t => by rw [hL, hD, hgj]
  rw [← key]
  congr 1
  · exact funext hLD
  · exact funext fun t => congrArg (· + ε • EuclideanSpace.single 2 (1 : ℝ)) (hLD t)

/-- **The blackboard tube** of some components of a drawn closed braid, of any small radius. -/
theorem exists_drawnTube (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c')
    (hL : ∀ c t, L c t = drawnLoop w (f c) t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : Knot.Tube L) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ c, (T.toSphere.corePair c).sphereLinkingNumber 0 1 =
        linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c))) ∧
      ∀ c (x : ℝ × ℂ), T c x = pageDisc (L c)
        (Function.minimalPeriod (strandPerm w) (f c)) (x.1,
          OpenPartialHomeomorph.univBall (0 : ℂ) ε x.2) := by
  set N : Fin m → ℕ := fun c => Function.minimalPeriod (strandPerm w) (f c)
  set Φ : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun c => pageDisc (L c) (N c) with hΦdef
  have hΦ : ∀ c, ContDiff ℝ ∞ (Φ c) := fun c => contDiff_pageDisc (L.contDiff c) _
  have hper : ∀ c t z, Φ c (t + 2 * Real.pi, z) = Φ c (t, z) := fun c =>
    pageDisc_add_two_pi (L.periodic c) (N c)
  have hcore : ∀ c t, Φ c (t, 0) = L c t := fun c t => pageDisc_zero (L c) _ t
  have hang : ∀ c t, 0 < Real.cos (N c * t) * deriv (L c) t 1 -
      Real.sin (N c * t) * deriv (L c) t 0 := fun c t => by
    have h := isBraided_drawn hL c t
    have hr : 0 < (pagePos n (drawnPoint w (f c) (N c * t))).1 := by
      have := (Exact.drawnPoint_re_mem w (f c) (N c * t)).2
      simp only [pagePos]
      linarith
    rw [show L c t 0 = (pagePos n (drawnPoint w (f c) (N c * t))).1 * Real.cos (N c * t) by
        rw [hL]; simp [drawnLoop, spacePoint, cyl, N],
      show L c t 1 = (pagePos n (drawnPoint w (f c) (N c * t))).1 * Real.sin (N c * t) by
        rw [hL]; simp [drawnLoop, spacePoint, cyl, N]] at h
    nlinarith
  have hinv0 : ∀ c t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ c) (t, 0) := fun c t =>
    exists_equiv_fderiv_pageDisc (L.contDiff c) (hang c t)
  choose ε₀ hε₀ hlk using exists_linkingIntegral_drawn_pushoff hf hL
  obtain ⟨δ', hδ', hδδ, hδε⟩ : ∃ δ' > 0, δ' ≤ δ ∧ ∀ c, δ' ≤ ε₀ c := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin m) => o.elim δ ε₀
    refine ⟨o.elim δ ε₀, ?_, ho none, fun c => ho (some c)⟩
    cases o with
    | none => exact hδ
    | some c => exact hε₀ c
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall L Φ hΦ hper hcore hinv0 hδ'
  refine ⟨T, ε, hε, hεδ.trans hδδ, ?_, fun c => ?_, hT⟩
  · refine Knot.Tube.preservesOrientation_toSphere T fun c => ⟨(0, 0), ?_⟩
    rw [show (T c : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) =
      fun p => Φ c (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) from funext (hT c)]
    refine Knot.Tube.preservesAt_comp_univBall
      (((hΦ c).differentiable (by simp)).differentiableAt) hε ?_
    rw [det_fderiv_pageDisc (L.contDiff c)]
    exact hang c 0
  rw [show T.toSphere.corePair c = (T.corePair c).toSphere from Knot.Link.ext fun _ _ => rfl,
    Knot.Link.sphereLinkingNumber_toSphere]
  refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  set ρ := ε * (√(1 + ‖(1 : ℂ)‖ ^ 2))⁻¹ with hρ
  have hρε : ρ ≤ ε₀ c := by
    refine le_trans (le_trans ?_ hεδ) (hδε c)
    exact mul_le_of_le_one_right hε.le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by simp)))
  rw [← hlk c ρ (by positivity) hρε]
  congr 1
  · funext t
    exact Knot.Tube.corePair_zero T c t
  · funext t
    show T c (t, ((1 : ℕ) : ℂ)) = L c t + ρ • EuclideanSpace.single 2 (1 : ℝ)
    rw [hT, Nat.cast_one, Kirby.univBall_zero_apply hε, ← hρ, mul_one]
    ext i
    fin_cases i <;> simp [Φ, pageDisc, cyl]

end FieldTheoryResults.SurgeryHQFT

end
