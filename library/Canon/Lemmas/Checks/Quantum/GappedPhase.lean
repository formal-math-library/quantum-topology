/-
Gapped phases: being joined by a gapped path is an equivalence relation.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.PathConcat

/-!
# Gapped phases

On the uniformly bounded interactions of finite range with a unique gapped ground state, being
joined by a gapped path is an equivalence relation; its classes are the phases.  Every interaction
of a gapped path is of this kind, and the short-range entangled interactions are the class of any
trivial one.

* `Checks.Quantum.IsUniqueGapped`: the interactions with a unique gapped ground state.
* `Checks.Quantum.isUniqueGapped_of_path`: the interactions of a path.
* `Checks.Quantum.equivalence_gappedPath`: the equivalence relation.
* `Checks.Quantum.isShortRangeEntangled_iff_joined`: the class of a trivial interaction.
-/

open Set Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra

namespace Checks.Quantum

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- A uniformly bounded interaction of finite range with a unique gapped ground state. -/
structure IsUniqueGapped (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) : Prop where
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ X, IsSelfAdjoint (Φ X)
  /-- They are uniformly bounded. -/
  bounded : ∃ M : ℝ, ∀ X, ‖Φ X‖ ≤ M
  /-- The terms of large diameter vanish. -/
  range : ∃ R : ℝ, ∀ X : Finset (Fin 2 → ℤ),
    (∃ x ∈ X, ∃ y ∈ X, R ≤ Real.sqrt (((x 0 - y 0 : ℤ) : ℝ) ^ 2 + ((x 1 - y 1 : ℤ) : ℝ) ^ 2)) →
      Φ X = 0
  /-- The ground state is unique and gapped. -/
  gapped : ∃ ω γ, IsGappedGroundState ι Φ ω γ

/-- **The interactions of a gapped path** have unique gapped ground states. -/
theorem isUniqueGapped_of_path {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
    {Φ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} (hΦ : hι.IsGappedPath Φ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsUniqueGapped ι (Φ s) := by
  obtain ⟨C, hC⟩ := hΦ.bounded
  obtain ⟨R, hR⟩ := hΦ.range
  obtain ⟨ω, γ, hω, -⟩ := hΦ.groundState
  exact ⟨hΦ.isSelfAdjoint s hs, ⟨C, fun X => (le_add_of_nonneg_right (by positivity)).trans
    (hC s hs X)⟩, ⟨R, hR s hs⟩, ω s, γ, (hω s hs).1⟩

/-- The constant path at such an interaction is gapped. -/
theorem isGappedPath_const (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} (hΦ : IsUniqueGapped ι Φ) :
    hι.IsGappedPath fun _ => Φ := by
  obtain ⟨M, hM⟩ := hΦ.bounded
  obtain ⟨R, hR⟩ := hΦ.range
  obtain ⟨ω, γ, hω⟩ := hΦ.gapped
  refine ⟨fun _ _ => hΦ.isSelfAdjoint, ⟨R, fun _ _ => hR⟩, fun X => contDiffOn_const,
    ⟨M, fun s _ X => ?_⟩, fun δ hδ => ⟨1, one_pos, fun X s _ t _ _ _ => ?_⟩, fun _ => ω, γ,
    fun s _ => ⟨hω, hω.unique⟩, 1 / 2, by norm_num, 0, fun a _ s _ =>
      ⟨0, hasDerivWithinAt_const _ _ _, by simp⟩⟩
  · simpa using hM X
  · simpa using hδ.le

/-- **A gapped path may be run backwards.** -/
theorem isGappedPath_reverse {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
    {Φ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} (hΦ : hι.IsGappedPath Φ) :
    hι.IsGappedPath fun s => Φ (1 - s) := by
  have hI : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  obtain ⟨d, hd, hdc, ⟨C, hC⟩, hde⟩ := hΦ.exists_deriv_comp (contDiff_const.sub contDiff_id) hI
  obtain ⟨h1, h2, h3⟩ := analytic_clauses_of_deriv hd hdc hC hde
  obtain ⟨R, hR⟩ := hΦ.range
  obtain ⟨ω, γ, hω, η, hη, E, hE⟩ := hΦ.groundState
  refine ⟨fun s hs => hΦ.isSelfAdjoint _ (hI hs), ⟨R, fun s hs => hR _ (hI hs)⟩, h1, h2, h3,
    fun s => ω (1 - s), γ, fun s hs => hω _ (hI hs), η, hη, E, fun a ha s hs => ?_⟩
  obtain ⟨D, hD, hle⟩ := hE a ha _ (hI hs)
  refine ⟨-D, ?_, by rwa [norm_neg]⟩
  have h := hD.scomp s (((hasDerivAt_id s).const_sub 1).hasDerivWithinAt (s := Icc (0 : ℝ) 1)) hI
  rwa [neg_one_smul] at h

/-- **Being joined by a gapped path is an equivalence relation** on the uniformly bounded
interactions of finite range with a unique gapped ground state. -/
theorem equivalence_gappedPath (hι : IsQuasiLocalAlgebra (fun _ => n) ι) :
    Equivalence fun Φ₀ Φ₁ : {Φ // IsUniqueGapped ι Φ} =>
      ∃ Φ, hι.IsGappedPath Φ ∧ Φ 0 = Φ₀.1 ∧ Φ 1 = Φ₁.1 where
  refl Φ := ⟨fun _ => Φ.1, isGappedPath_const hι Φ.2, rfl, rfl⟩
  symm := fun ⟨Φ, h, h0, h1⟩ => ⟨fun s => Φ (1 - s), isGappedPath_reverse h, by simpa using h1,
    by simpa using h0⟩
  trans := fun ⟨Φ, h, h0, h1⟩ ⟨Φ', h', h0', h1'⟩ => by
    obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := h.exists_trans h' fun X => by rw [h1, h0']
    exact ⟨Ψ, hΨ, (funext hΨ0).trans h0, (funext hΨ1).trans h1'⟩

/-- **Short-range entangled interactions** are the interactions with a unique gapped ground state
that a gapped path joins to a trivial one, whichever trivial interaction is taken. -/
theorem isShortRangeEntangled_iff_joined [NeZero n] {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
    {h : Matrix (Fin n) (Fin n) ℂ} {e : ℝ} (hh : h.IsHermitian)
    (he : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h) (μ : ℂ)} e)
    (h1 : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h) (e : ℂ)) = 1)
    {Φ₀ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    (hΦ₀ : ∀ x, Φ₀ {x} = productOp fun _ => h)
    (h0 : ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Φ₀ X = 0)
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} :
    hι.IsShortRangeEntangled Φ ↔ ∃ Ψ, hι.IsGappedPath Ψ ∧ Ψ 0 = Φ₀ ∧ Ψ 1 = Φ := by
  rw [IsQuasiLocalAlgebra.isShortRangeEntangled_iff hh he h1]
  refine exists_congr fun Ψ => and_congr_right fun _ => ⟨fun ⟨h2, h3, h4⟩ => ⟨funext fun X => ?_,
    funext h2⟩, ?_⟩
  · by_cases hX : X.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hX
      rw [h3, hΦ₀]
    · rw [h4 X hX, h0 X hX]
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => rfl, hΦ₀, h0⟩

end Checks.Quantum
