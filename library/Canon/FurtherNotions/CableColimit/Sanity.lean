/-
Tests for the colimit of the cables of a framed link.
-/
import Canon.Lasagna.CabledKhR.Sanity
import Canon.Lemmas.FurtherNotions.CableColimit.HalfDisc
import Canon.Models.FurtherNotions.ParallelBraids
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Canon.FurtherNotions.CableColimit

/-!
# Tests for the colimit of the cables

* The half twist of two equally directed parallels keeps them on their side of the disc, a full turn
  of two opposite ones does not; what the paths do before their time starts is of no account.  A
  braid of the parallels directed like their component and one of those directed against it lie
  side by side.
* The permutations of equally directed parallels act in at most one way.  Where each component has
  parallels of one direction only, and wherever all braids act through the permutations, the action
  is that of all braids.  In the theory of colourings it moves colours and is not trivial.
* The colimit has the universal property of its relations, and it is the direct sum of its parts.
  Without a link in the boundary, and where the braids act through the permutations, it is the
  cabled homology, class by class; without handles it is the homology of the link in the boundary,
  in the theory of colourings one dimension for each colouring of the components.
* For a link without components the colimit is one line, in the rank-one theory it is one line for
  every class.  For `N = 3` the annuli without dots kill a pair of parallels of the great circle;
  where quantum degrees are nonpositive all classes of negative degree vanish.  Two parallels lower
  the quantum degree by `2` for `N = 2`.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FurtherTheory

namespace FurtherNotions

open IsParallelAction (KeepsSides)

universe v w

/-! ### Braids of equally directed parallels -/

/-- **Example.**  The half twist of two parallels directed like the component: they turn about the
point between them, on their side of the disc, and change places. -/
theorem exists_keepsSides_halfTwist :
    ∃ b : CableBraid ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)),
      (∀ a ρ, b.path a ρ =
        7 / 12 + (a.point - 7 / 12) * Complex.exp ((Real.pi * (2 * ρ - 1) : ℝ) * Complex.I)) ∧
      b.perm = (fun _ => (Equiv.swap 0 1, 1)) ∧ KeepsSides b := by
  let k : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 2, fun _ => 0)
  let σ : CablePerm k := fun _ => (Equiv.swap 0 1, 1)
  let u : ℝ → ℂ := fun ρ => Complex.exp ((Real.pi * (2 * ρ - 1) : ℝ) * Complex.I)
  have hu : ∀ ρ, ‖u ρ‖ = 1 := fun ρ => Complex.norm_exp_ofReal_mul_I _
  have hu1 : u 1 = -1 := by
    simp only [u]
    norm_num
  have h0 : Strand.point (k := k) ⟨0, .inl 0⟩ - 7 / 12 = -(1 / 12) := by
    simp [Strand.point, copyRadius]; norm_num
  have h1 : Strand.point (k := k) ⟨0, .inl 1⟩ - 7 / 12 = 1 / 12 := by
    simp [Strand.point, copyRadius]; norm_num
  have hs : ∀ a : Strand k, a = ⟨0, .inl 0⟩ ∨ a = ⟨0, .inl 1⟩ := by
    rintro ⟨i, j | j⟩
    · obtain rfl := Subsingleton.elim i 0
      change Fin 2 at j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact (j : Fin 0).elim0
  have hr : ∀ (a : Strand k) ρ, ‖(a.point - 7 / 12) * u ρ‖ = 1 / 12 := fun a ρ => by
    rw [norm_mul, hu, mul_one]
    rcases hs a with rfl | rfl
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  refine ⟨⟨σ, fun a ρ => 7 / 12 + (a.point - 7 / 12) * u ρ, fun a => ?_, fun a => ⟨?_, ?_⟩,
    fun a ρ _ => ?_, fun a b ρ _ _ he => ?_⟩, fun _ _ => rfl, rfl, fun a ρ _ => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul contDiff_const)))
  · simp [u]
  · show 7 / 12 + (a.point - 7 / 12) * u 1 = (σ.onStrands a).point
    rw [hu1, mul_neg_one, ← eq_sub_iff_add_eq']
    rcases hs a with rfl | rfl
    · rw [h0, show σ.onStrands ⟨0, .inl 0⟩ = ⟨0, .inl 1⟩ by simp [σ, CablePerm.onStrands], h1,
        neg_neg]
    · rw [h1, show σ.onStrands ⟨0, .inl 1⟩ = ⟨0, .inl 0⟩ by simp [σ, CablePerm.onStrands], h0]
  · refine (norm_add_le _ _).trans_lt ?_
    rw [hr]
    norm_num
  · have he' := mul_right_cancel₀ (fun h => by simpa [h] using hu ρ) (add_left_cancel he)
    exact Strand.point_injective (Subsingleton.elim _ _) (sub_left_inj.1 he')
  · have hd : a.direction = 1 := by rcases hs a with rfl | rfl <;> rfl
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (hr a ρ))).1
    have h4 : ((7 / 12 : ℂ)).re = 7 / 12 := by norm_num
    rw [hd, one_mul]
    show 0 < (7 / 12 + (a.point - 7 / 12) * u ρ).re
    rw [Complex.add_re, h4]
    linarith

/-- **Non-example.**  A full turn of two opposite parallels about the core of the tube brings them
back to their places, but it is no braid of equally directed parallels. -/
theorem exists_not_keepsSides_fullTurn :
    ∃ b : CableBraid ((fun _ => 1, fun _ => 1) : (Fin 1 → ℕ) × (Fin 1 → ℕ)),
      (∀ a ρ, b.path a ρ =
        a.point * Complex.exp ((2 * Real.pi * (2 * ρ - 1) : ℝ) * Complex.I)) ∧
      b.perm = 1 ∧ ¬ KeepsSides b := by
  let k : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 1, fun _ => 1)
  let u : ℝ → ℂ := fun ρ => Complex.exp ((2 * Real.pi * (2 * ρ - 1) : ℝ) * Complex.I)
  have hu : ∀ ρ, ‖u ρ‖ = 1 := fun ρ => Complex.norm_exp_ofReal_mul_I _
  have hu1 : u 1 = 1 := by
    simp only [u]
    norm_num
  have hu2 : u (3 / 4) = -1 := by
    simp only [u]
    rw [show 2 * Real.pi * (2 * (3 / 4) - 1) = Real.pi by ring, Complex.exp_pi_mul_I]
  refine ⟨⟨1, fun a ρ => a.point * u ρ, fun a => ?_, fun a => ⟨?_, ?_⟩,
    fun a ρ _ => ?_, fun a b ρ _ _ he => ?_⟩, fun _ _ => rfl, rfl, fun h => ?_⟩
  · exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul contDiff_const))
  · simp [u]
  · show a.point * u 1 = _
    rw [hu1, mul_one, CablePerm.onStrands_one]
  · rw [norm_mul, hu, mul_one]
    exact norm_point_lt_one a
  · exact Strand.point_injective (Subsingleton.elim _ _)
      (mul_right_cancel₀ (fun h => by simpa [h] using hu ρ) he)
  · have h' : 0 < Strand.direction (k := k) ⟨0, .inl 0⟩ *
        (Strand.point (k := k) ⟨0, .inl 0⟩ * u (3 / 4)).re :=
      h ⟨0, .inl 0⟩ (3 / 4) ⟨by norm_num, by norm_num⟩
    rw [hu2] at h'
    simp [Strand.direction, Strand.point, copyRadius] at h'
    norm_num at h'

/-- **Opposite parallels do not wind about each other**: at every time those directed like their
component are to the right of those directed against it. -/
theorem re_lt_re_of_keepsSides : ∀ {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k),
    KeepsSides b → ∀ a a' : Strand k, a.direction = 1 → a'.direction = -1 →
      ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, (b.path a' ρ).re < (b.path a ρ).re := by
  intro m k b h a a' ha ha' ρ hρ
  have h₁ := h a ρ hρ
  have h₂ := h a' ρ hρ
  rw [ha, one_mul] at h₁
  rw [ha', neg_one_mul, Left.neg_pos_iff] at h₂
  exact h₂.trans h₁

/-- **The time runs from `1/2` to `1`.**  A parallel that is on the other side before may belong to
a braid of equally directed parallels. -/
theorem exists_keepsSides_before :
    ∃ b : CableBraid ((fun _ => 1, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)),
      KeepsSides b ∧ (b.path ⟨0, .inl 0⟩ (1 / 3)).re < 0 := by
  let k : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 1, fun _ => 0)
  let x : ℝ → ℝ := fun ρ => 1 / 2 + 6 * (ρ - 1 / 2) * (1 - ρ)
  have hs : ∀ a : Strand k, a = ⟨0, .inl 0⟩ := by
    rintro ⟨i, j | j⟩
    · obtain rfl := Subsingleton.elim i 0
      exact congrArg (fun l : Fin 1 => (⟨0, .inl l⟩ : Strand k)) (Subsingleton.elim _ _)
    · exact (j : Fin 0).elim0
  have hp : ∀ a : Strand k, a.point = (1 / 2 : ℝ) := fun a => by
    rw [hs a]
    simp [Strand.point, copyRadius]
  have hx : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < x ρ ∧ x ρ < 1 := fun ρ hρ => by
    have h1 := mul_nonneg (sub_nonneg.2 hρ.1) (sub_nonneg.2 hρ.2)
    constructor
    · simp only [x]; nlinarith
    · simp only [x]; nlinarith [sq_nonneg (ρ - 3 / 4)]
  refine ⟨⟨1, fun _ ρ => x ρ, fun _ => ?_, fun a => ⟨?_, ?_⟩, fun _ ρ hρ => ?_,
    fun a b _ _ _ _ => (hs a).trans (hs b).symm⟩, fun a ρ hρ => ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ x)
  · norm_num [hp, x]
  · rw [CablePerm.onStrands_one]
    norm_num [hp, x]
  · rw [Complex.norm_real, Real.norm_of_nonneg (hx ρ hρ).1.le]
    exact (hx ρ hρ).2
  · rw [hs a]
    simpa [Strand.direction] using (hx ρ hρ).1
  · norm_num [x]

/-- **Two braids side by side.**  A braid of the parallels directed like their component and one of
those directed against it, each on its side, are together a braid of equally directed parallels,
with the permutations of both. -/
theorem exists_keepsSides_beside : ∀ {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (b : CableBraid (k.1, 0)) (b' : CableBraid (0, k.2)), KeepsSides b → KeepsSides b' →
      ∃ c : CableBraid k, KeepsSides c ∧ (∀ i, c.perm i = ((b.perm i).1, (b'.perm i).2)) ∧
        (∀ i j, c.path ⟨i, .inl j⟩ = b.path ⟨i, .inl j⟩) ∧
        ∀ i j, c.path ⟨i, .inr j⟩ = b'.path ⟨i, .inr j⟩ := by
  intro m k b b' h h'
  let γ : Strand k → ℝ → ℂ := fun a => match a with
    | ⟨i, .inl j⟩ => b.path ⟨i, .inl j⟩
    | ⟨i, .inr j⟩ => b'.path ⟨i, .inr j⟩
  have hp : ∀ i (j : Fin (k.1 i)), ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < (γ ⟨i, .inl j⟩ ρ).re :=
    fun i j ρ hρ => by simpa [Strand.direction] using h ⟨i, .inl j⟩ ρ hρ
  have hn : ∀ i (j : Fin (k.2 i)), ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, (γ ⟨i, .inr j⟩ ρ).re < 0 :=
    fun i j ρ hρ => by simpa [Strand.direction] using h' ⟨i, .inr j⟩ ρ hρ
  refine ⟨⟨fun i => ((b.perm i).1, (b'.perm i).2), γ, ?_, ?_, ?_, ?_⟩, ?_, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨i, j | j⟩
    · exact b.isBraidPath.1 ⟨i, .inl j⟩
    · exact b'.isBraidPath.1 ⟨i, .inr j⟩
  · rintro ⟨i, j | j⟩
    · exact b.isBraidPath.2.1 ⟨i, .inl j⟩
    · exact b'.isBraidPath.2.1 ⟨i, .inr j⟩
  · rintro ⟨i, j | j⟩
    · exact b.isBraidPath.2.2.1 ⟨i, .inl j⟩
    · exact b'.isBraidPath.2.2.1 ⟨i, .inr j⟩
  · rintro ⟨i, j | j⟩ ⟨i', j' | j'⟩ ρ hρ (rfl : i = i') e
    · have := b.isBraidPath.2.2.2 ⟨i, .inl j⟩ ⟨i, .inl j'⟩ ρ hρ rfl e
      simpa using this
    · exact absurd (congrArg Complex.re e) (by linarith [hp i j ρ hρ, hn i j' ρ hρ])
    · exact absurd (congrArg Complex.re e) (by linarith [hp i j' ρ hρ, hn i j ρ hρ])
    · have := b'.isBraidPath.2.2.2 ⟨i, .inr j⟩ ⟨i, .inr j'⟩ ρ hρ rfl e
      simpa using this
  · rintro ⟨i, j | j⟩ ρ hρ
    · exact h ⟨i, .inl j⟩ ρ hρ
    · exact h' ⟨i, .inr j⟩ ρ hρ

/-! ### The action -/

section Action

variable {R : Type w} [CommRing R] {N m : ℕ} {A : Theory.{v} R N}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The choice of the action is harmless**: the permutations of equally directed parallels act in
at most one way. -/
theorem inTheory_unique
    {ρ ρ' : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d}
    (h : IsParallelAction.InTheory A T k ρ) (h' : IsParallelAction.InTheory A T k ρ') : ρ = ρ' := by
  ext σ d v
  obtain ⟨b, hb, hσ⟩ := (h σ).1
  obtain ⟨E, hE⟩ := ((h σ).2 b hb hσ).1
  exact DirectSum.of_injective d
    ((((h σ).2 b hb hσ).2 E hE d v).symm.trans (((h' σ).2 b hb hσ).2 E hE d v))

/-- Where all braids of the parallels act through the permutations, this is the action. -/
theorem inTheory_iff_eq
    {ρ ρ' : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d}
    (h : BraidsActBy A T k ρ) : IsParallelAction.InTheory A T k ρ' ↔ ρ' = ρ := by
  have h' : IsParallelAction.InTheory A T k ρ := fun σ => ⟨exists_keepsSides_perm σ, fun b _ hb =>
    ⟨exists_diagram_isBraid T b, hb ▸ h b⟩⟩
  exact ⟨fun h₁ => inTheory_unique h₁ h', fun e => e ▸ h'⟩

end Action

section Functorial

variable {R : Type} [CommRing R] {N m : ℕ} {K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}
  {ρ ρ' : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
    ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}

/-- **Agreement.**  If the braids in which opposite parallels may wind about each other act through
the permutations too, then they do so by the action of the braids of equally directed parallels and
no other homomorphism is this action. -/
theorem isParallelAction_iff_eq (h : IsStrandAction K T k ρ) :
    IsParallelAction K T k ρ' ↔ ρ' = ρ :=
  inTheory_iff_eq h

/-- **The half disc is as good as the disc.**  Where each component has parallels of one direction
only, the action is that of all braids of the parallels in the disc. -/
theorem isParallelAction_iff_isStrandAction (hk : ∀ i, k.1 i = 0 ∨ k.2 i = 0) :
    IsParallelAction K T k ρ ↔ IsStrandAction K T k ρ :=
  inTheory_iff_braidsActBy hk

/-- **Products.**  A braid of equally directed parallels that runs through `b` and then through `b'`
acts by the map of `b` followed by that of `b'`. -/
theorem isParallelAction_run (h : IsParallelAction K T k ρ) {b b' c : CableBraid k}
    (hs : KeepsSides c) (hc : ∀ a a' : Strand k, b.path a 1 = a'.point → a'.1 = a.1 →
      c.path a 1 = b'.path a' 1)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T c) (d : ℤ × ℤ)
    (v : K.1.space (cable T k) d) :
    DirectSum.of (fun p => K.1.space (cable T k) p) (E.surface.degree N fun _ => d)
        (K.1.evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => K.1.space (cable T k) p) d (ρ b'.perm d (ρ b.perm d v)) := by
  have hp : c.perm = b'.perm * b.perm := StatementNotions.BraidClasses.onStrands_injective fun a => by
    rw [← (c.isBraidPath.2.1 a).2, hc a (b.perm.onStrands a) (b.isBraidPath.2.1 a).2
      (StatementNotions.BraidClasses.fst_onStrands _ a), (b'.isBraidPath.2.1 _).2,
      CablePerm.onStrands_mul]
  rw [((h c.perm).2 c hs rfl).2 E hE d v, hp, map_mul]
  rfl

end Functorial

/-- **Example.**  In the theory of colourings of the components of links, the two-dimensional field
theory of a product of copies of `ℚ`, the permutations act by moving colours and in no other way. -/
theorem inTheory_colouringTheory_iff : ∀ {C : Type} [Finite C] {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ))
    (ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →* ∀ d : ℤ × ℤ,
      (FloerLinks.ColouringTheory.colouringTheory C ℚ).space (cable T k) d ≃ₗ[ℚ]
        (FloerLinks.ColouringTheory.colouringTheory C ℚ).space (cable T k) d),
    IsParallelAction.InTheory (FloerLinks.ColouringTheory.colouringTheory C ℚ) T k ρ ↔
      ρ = FloerLinks.ColouringTheory.permute C ℚ T k := fun T k _ =>
  inTheory_iff_eq (braidsActBy_colouringTheory T k)

/-- **Non-example.**  There the exchange of two equally directed parallels moves a class, so the
trivial homomorphism is not the action. -/
theorem not_inTheory_one :
    ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L),
      ¬ IsParallelAction.InTheory (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ) T
        (fun _ => 2, 0) 1 := by
  intro L T h
  obtain ⟨b, E, v, hE, hne⟩ := exists_braid_moves_colouringTheory T
  refine hne ((braidsActBy_colouringTheory T _ b E hE 0 v).trans ?_)
  rw [← (inTheory_colouringTheory_iff T _ _).1 h]
  rfl

/-! ### The colimit -/

section Colimit

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **Coinvariants of the action.**  A linear map `f` on the sum of the homologies of the cables
comes from the colimit exactly when it is invariant under the permutations of equally directed
parallels and under the annuli with `N - 1` dots and kills the annuli with fewer dots: the colimit
has the universal property of its diagram. -/
theorem exists_colimit_map_iff (A : Theory.{v} R N) (T : Knot.Tube L) (J : Finset (Fin m))
    (α : Fin m → ℤ)
    {ρ : ∀ k : (Fin m → ℕ) × (Fin m → ℕ),
      (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
        ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d}
    (hρ : ∀ k, IsParallelAction.InTheory A T k (ρ k)) {M : Type*} [AddCommGroup M] [Module R M]
    (f : cableColimit.Sum A T J α →ₗ[R] M) :
    (∃ φ : (cableColimit.Sum A T J α ⧸ Submodule.span R (cableColimit.relators A T J α)) →ₗ[R] M,
      φ.comp (Submodule.mkQ _) = f) ↔
      (∀ k σ d v, f (cableColimit.of A T k d (ρ k.1 σ d v)) = f (cableColimit.of A T k d v)) ∧
      ∀ k i (hi : i ∉ J) E, E.IsDottedAnnulus T i → ∀ d (v : A.space (cable T k.1) d),
        (∀ x, A.IsDot x → f (cableColimit.annulus A k hi E x v) = f (cableColimit.of A T k d v)) ∧
        ∀ j (x : A.space roundUnknot (0, j)), j < (N : ℤ) - 1 →
          f (cableColimit.annulus A k hi E x v) = 0 := by
  have hof : ∀ (k : cableColimit.Index J α) (b : CableBraid k.1), KeepsSides b →
      ∀ E, E.IsBraid T b → ∀ d (v : A.space (cable T k.1) d),
        cableColimit.of A T k (E.surface.degree N fun _ => d)
          (A.evaluate E (fun _ => d) fun _ => v) = cableColimit.of A T k d (ρ k.1 b.perm d v) :=
    fun k b hb E hE d v => by
      have h := congrArg (DirectSum.toAddMonoid fun p => DirectSum.of (fun q :
        cableColimit.Index J α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, p))
          (((hρ k.1 b.perm).2 b hb rfl).2 E hE d v)
      simp only [DirectSum.toAddMonoid_of] at h
      exact h
  trans (∀ r ∈ cableColimit.relators A T J α, f r = 0)
  · refine ⟨?_, fun h => ⟨Submodule.liftQ _ f (Submodule.span_le.2 h), Submodule.liftQ_mkQ _ _ _⟩⟩
    rintro ⟨φ, rfl⟩ r hr
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr))).trans
      (map_zero φ)
  constructor
  · refine fun h => ⟨fun k σ d v => ?_, fun k i hi E hE d v => ⟨fun x hx => ?_, fun j x hj =>
      h _ (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inr ⟨j, x, hj, rfl⟩⟩)⟩⟩
    · obtain ⟨b, hb, rfl⟩ := (hρ k.1 σ).1
      obtain ⟨E, hE⟩ := ((hρ k.1 b.perm).2 b hb rfl).1
      have := h _ (Or.inl ⟨k, b, E, d, v, hb, hE, rfl⟩)
      rw [hof k b hb E hE, map_sub, sub_eq_zero] at this
      exact this.symm
    · have := h _ (Or.inr ⟨k, i, hi, E, d, v, hE, Or.inl ⟨x, hx, rfl⟩⟩)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
  · rintro ⟨h₁, h₂⟩ r (⟨k, b, E, d, v, hb, hE, rfl⟩ |
      ⟨k, i, hi, E, d, v, hE, ⟨x, hx, rfl⟩ | ⟨j, x, hj, rfl⟩⟩)
    · rw [hof k b hb E hE, map_sub, h₁, sub_self]
    · rw [map_sub, (h₂ k i hi E hE d v).1 x hx, sub_self]
    · exact (h₂ k i hi E hE d v).2 j x hj

end Colimit

/-- **The bigrading.**  The colimit is the direct sum of its parts: every class is uniquely a sum of
classes of different bidegrees, as braids and annuli keep the shifted bidegree. -/
theorem isInternal_cableColimit : ∀ {R : Type} [CommRing R] {N m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (A : Theory.{0} R N)
    (T : Knot.Tube L) (J : Finset (Fin m)) (α : Fin m → ℤ),
    DirectSum.IsInternal (cableColimit.part A T J α) :=
  isInternal_part

/-- **Agreement.**  Without a link in the boundary, and where all braids of the parallels act
through the permutations, the colimit is the cabled homology, class by class. -/
theorem exists_equiv_cabledHomology {R : Type} [CommRing R] {N m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) (α : Fin m → ℤ)
    (hK : ∀ k : Multiplicity α, ∃ ρ, IsStrandAction K T k.1 ρ) :
    ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[R] CabledHomology K.1 T α,
      ∀ k hk d v p (y : cableColimit.part K.1 T ∅ α p),
        y.1 = Submodule.Quotient.mk (cableColimit.of K.1 T k d v) →
        e (DirectSum.of (fun p => cableColimit K T ∅ α p) p y) = CabledHomology.mk k.1 hk d v := by
  obtain ⟨f, hf, -⟩ := exists_colimit_equiv K.1 T hK
  let S := cableColimit.part K.1 T ∅ α
  refine ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap S)
    (isInternal_part K.1 T ∅ α)).trans f, fun k hk d v p y hy => ?_⟩
  exact (congrArg f ((DirectSum.coeLinearMap_of S p y).trans hy)).trans (hf k hk d v)

/-- **No handles.**  If all components make up the link in the boundary, the colimit is the homology
of this link, in every bidegree. -/
theorem exists_part_univ_equiv : ∀ {R : Type} [CommRing R] {N m : ℕ} (A : Theory.{0} R N)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (α : Fin m → ℤ), ∃ k : cableColimit.Index Finset.univ α, k.1 = (1, 0) ∧
      ∀ p, ∃ e : A.space (cable T k.1) p ≃ₗ[R] cableColimit.part A T Finset.univ α p,
        ∀ v, (e v).1 = Submodule.Quotient.mk (cableColimit.of A T k p v) := by
  intro R _ N m A L T α
  let S := Submodule.span R (cableColimit.relators A T Finset.univ α)
  have hu : ∀ k : cableColimit.Index Finset.univ α, k.1 = (1, 0) := fun k =>
    Prod.ext (funext fun i => (k.2.1 i (Finset.mem_univ i)).1)
      (funext fun i => (k.2.1 i (Finset.mem_univ i)).2)
  let k₀ : cableColimit.Index Finset.univ α :=
    ⟨(1, 0), fun _ _ => ⟨rfl, rfl⟩, fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hk : ∀ k, k = k₀ := fun k => Subtype.ext (hu k)
  have hS : S = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro r (⟨k, b, E, d, v, -, hE, rfl⟩ | ⟨k, i, hi, -⟩)
    · obtain rfl := hk k
      have h := evaluate_isBraid_of_single A (T := T) (fun a c hac => ?_) hE d v
      · have h' := congrArg (DirectSum.toAddMonoid fun p => DirectSum.of (fun q :
          cableColimit.Index Finset.univ α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k₀, p)) h.symm
        simp only [DirectSum.toAddMonoid_of] at h'
        exact sub_eq_zero.2 h'
      · obtain ⟨i, j | j⟩ := a <;> obtain ⟨i', j' | j'⟩ := c <;> obtain rfl : i = i' := hac
        · exact congrArg (fun l : Fin 1 => (⟨i, .inl l⟩ : Strand k₀.1))
            (Subsingleton.elim (α := Fin 1) j j')
        all_goals exact Fin.elim0 (by assumption)
    · exact absurd (Finset.mem_univ i) hi
  refine ⟨k₀, rfl, fun p => ?_⟩
  let ι : A.space (cable T k₀.1) p →ₗ[R] cableColimit.Sum A T Finset.univ α ⧸ S := S.mkQ.comp
    (DirectSum.lof R (cableColimit.Index Finset.univ α × (ℤ × ℤ))
      (fun q => A.space (cable T q.1.1) q.2) (k₀, p))
  have hι : LinearMap.range ι = cableColimit.part A T Finset.univ α p := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨k₀, p, v, by simp, rfl⟩
    · rintro _ ⟨k, d, v, hd, rfl⟩
      obtain rfl := hk k
      obtain rfl : d = p := by simpa [← Prod.zero_eq_mk] using hd
      exact ⟨v, rfl⟩
  have hi : Function.Injective ι := fun v w h => DirectSum.of_injective
    (β := fun q : cableColimit.Index Finset.univ α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k₀, p)
    (sub_eq_zero.1 ((Submodule.mem_bot R).1 (hS ▸ (Submodule.Quotient.eq S).1 h)))
  exact ⟨(LinearEquiv.ofInjective ι hi).trans (LinearEquiv.ofEq _ _ hι), fun v => rfl⟩

/-- **The 4-ball.**  For a link without components the colimit is one line in bidegree `(0, 0)`,
that of the empty link. -/
theorem finrank_cableColimit_noComponent {F : Type} [Field F] {N : ℕ}
    (K : {A : Theory.{0} F N // FoamCat.IsFoamKhRAlgebra A})
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T : Knot.Tube L)
    (α : Fin 0 → ℤ) (p : ℤ × ℤ) :
    Module.finrank F (cableColimit K T ∅ α p) = if p = (0, 0) then 1 else 0 := by
  obtain ⟨f, -, hf⟩ := exists_colimit_equiv K.1 T (α := α) fun c => ⟨1, fun b E hE d v =>
    evaluate_isBraid_of_single K.1 (fun a => a.1.elim0) hE d v⟩
  obtain ⟨g⟩ := CabledHomology.nonempty_gradedPiece_noComponent_equiv K.1 T α p
  rw [← KhovanovStudies.EmptyLink.finrank_space K.2 p, g.finrank_eq, ← hf]
  exact (f.submoduleMap (cableColimit.part K.1 T ∅ α p)).finrank_eq

/-! ### The relations in product theories -/

/-- **A computed value.**  In the rank-one theory, at `N = 1`, the colimit at every class of every
framed link, with any link in the boundary, is one line in bidegree `0`. -/
theorem finrank_part_constantTheory : ∀ {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (J : Finset (Fin m)) (α : Fin m → ℤ) (p : ℤ × ℤ),
    Module.finrank ℚ (cableColimit.part (ConstantTheory.constantTheory ℚ) T J α p) =
      if p = 0 then 1 else 0 := by
  intro m L T J α p
  let A := ConstantTheory.constantTheory ℚ
  let Q := cableColimit.Sum A T J α ⧸ Submodule.span ℚ (cableColimit.relators A T J α)
  let c : cableColimit.Index J α → ∀ d, ConstantTheory.Line ℚ d →ₗ[ℚ] Q := fun k d =>
    (Submodule.mkQ _).comp (DirectSum.lof ℚ (cableColimit.Index J α × (ℤ × ℤ))
      (fun q => A.space (cable T q.1.1) q.2) (k, d))
  have hv : ∀ {d : ℤ × ℤ}, d ≠ 0 → ∀ v : ConstantTheory.Line ℚ d, v = 0 := fun hd v =>
    (ConstantTheory.scalar_coefficient ℚ _ v).symm.trans
      ((congrArg _ (ConstantTheory.coefficient_of_ne ℚ hd v)).trans (map_zero _))
  split_ifs with hp
  · subst hp
    -- all classes of coefficient `1` agree
    have hstep : ∀ (k : cableColimit.Index J α) i (hi : i ∉ J),
        c (k.addPair hi) 0 (ConstantTheory.scalar ℚ 0 1) =
          c k 0 (ConstantTheory.scalar ℚ 0 1) := fun k i hi => by
      obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 i
      let x : A.space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) := ConstantTheory.scalar ℚ _ 1
      have hx : A.IsDot x :=
        (isDot_constantTheory_iff _).2 (ConstantTheory.coefficient_scalar ℚ 1)
      have hr := (Submodule.Quotient.eq (Submodule.span ℚ (cableColimit.relators A T J α))).2
        (Submodule.subset_span (Or.inr ⟨k, i, hi, E, 0, ConstantTheory.scalar ℚ 0 1, hE,
          Or.inl ⟨x, hx, rfl⟩⟩))
      refine Eq.trans ?_ hr.symm
      refine congrArg Submodule.Quotient.mk ?_
      have key : ∀ (q : ℤ × ℤ) (r : ℚ), q = 0 → r = 1 →
          cableColimit.of A T (k.addPair hi) 0 (ConstantTheory.scalar ℚ 0 1) =
            cableColimit.of A T (k.addPair hi) q (ConstantTheory.scalar ℚ q r) := by
        rintro q r rfl rfl
        rfl
      let w : ∀ b : Option Unit, ConstantTheory.Line ℚ
          (b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => 0) := fun b => match b with
        | none => ConstantTheory.scalar ℚ _ 1
        | some () => ConstantTheory.scalar ℚ 0 1
      refine key _ (∏ b, ConstantTheory.coefficient ℚ _ (w b))
        ((ConstantTheory.degree_one E.surface _).trans (by simp [Fintype.sum_option])) ?_
      rw [Fintype.prod_option, Fintype.prod_unique]
      exact (congrArg₂ (· * ·) (ConstantTheory.coefficient_scalar ℚ 1)
        (ConstantTheory.coefficient_scalar ℚ 1)).trans (one_mul _)
    let k₀ : cableColimit.Index J α := ⟨(fun i => if i ∈ J then 1 else (α i).toNat,
      fun i => if i ∈ J then 0 else (-α i).toNat), fun i hi => by simp [hi],
      fun i hi => by simp [hi]⟩
    have hall : ∀ (n : ℕ) (k : cableColimit.Index J α), ∑ i, k.1.1 i = n →
        c k 0 (ConstantTheory.scalar ℚ 0 1) = c k₀ 0 (ConstantTheory.scalar ℚ 0 1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro k hk
        by_cases h : ∀ i ∉ J, k.1.1 i = 0 ∨ k.1.2 i = 0
        · have : ∀ i, k.1.1 i = k₀.1.1 i ∧ k.1.2 i = k₀.1.2 i := fun i => by
            by_cases hi : i ∈ J
            · simpa [k₀, hi] using k.2.1 i hi
            · have := k.2.2 i hi
              have := h i hi
              simp only [k₀, if_neg hi]
              omega
          rw [show k = k₀ from Subtype.ext (Prod.ext (funext fun i => (this i).1)
            (funext fun i => (this i).2))]
        · push Not at h
          obtain ⟨i, hi, h₁, h₂⟩ := h
          let k' : cableColimit.Index J α := ⟨(k.1.1 - Pi.single i 1, k.1.2 - Pi.single i 1),
            fun j hj => by
              have hji : j ≠ i := fun e => hi (e ▸ hj)
              simpa [Pi.single_eq_of_ne hji] using k.2.1 j hj, fun j hj => by
              have := k.2.2 j hj
              rcases eq_or_ne j i with rfl | hj
              · simp only [Pi.sub_apply, Pi.single_eq_same]; omega
              · simpa [Pi.single_eq_of_ne hj] using this⟩
          have hk' : k'.addPair hi = k := Subtype.ext (Prod.ext (funext fun j => by
              rcases eq_or_ne j i with rfl | hj
              · simp [k', cableColimit.Index.addPair, Lasagna.addPair]; omega
              · simp [k', cableColimit.Index.addPair, Lasagna.addPair, Pi.single_eq_of_ne hj])
            (funext fun j => by
              rcases eq_or_ne j i with rfl | hj
              · simp [k', cableColimit.Index.addPair, Lasagna.addPair]; omega
              · simp [k', cableColimit.Index.addPair, Lasagna.addPair, Pi.single_eq_of_ne hj]))
          have hlt : ∑ j, k'.1.1 j < n := hk ▸ Finset.sum_lt_sum (fun j _ => Nat.sub_le _ _)
            ⟨i, Finset.mem_univ i, by simp [k']; omega⟩
          rw [← hk', hstep]
          exact ih _ hlt k' rfl
    have hspan : cableColimit.part A T J α 0 =
        Submodule.span ℚ {c k₀ 0 (ConstantTheory.scalar ℚ 0 1)} := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨k, d, v, hd, rfl⟩
        obtain rfl : d = 0 := by simpa [← Prod.zero_eq_mk] using hd
        refine Submodule.mem_span_singleton.2 ⟨ConstantTheory.coefficient ℚ 0 v, ?_⟩
        rw [← hall _ k rfl, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
        exact congrArg (c k 0) (ConstantTheory.scalar_coefficient ℚ 0 v)
      · refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span
          ⟨k₀, 0, ConstantTheory.scalar ℚ 0 1, by simp, rfl⟩)
    rw [hspan]
    refine finrank_span_singleton fun h => ?_
    -- the coefficient of a class of the cabled homology shows that it is not zero
    obtain ⟨g, hg⟩ := exists_colimit_map A T (J := J) (α := α)
      (β := fun i => if i ∈ J then 1 else α i) fun k i => by
        by_cases hi : i ∈ J
        · simp [hi, k.2.1 i hi]
        · simpa [hi] using k.2.2 i hi
    obtain ⟨φ, hφ⟩ := CabledHomology.exists_coefficient T fun i => if i ∈ J then 1 else α i
    exact one_ne_zero ((ConstantTheory.coefficient_scalar ℚ (1 : ℚ)).symm.trans
      ((hφ _ _ _ _).symm.trans ((congrArg φ (hg k₀ 0 _)).symm.trans
        ((congrArg φ ((congrArg g h).trans (map_zero g))).trans (map_zero φ)))))
  · have : cableColimit.part A T J α p = ⊥ := by
      refine le_bot_iff.1 (Submodule.span_le.2 ?_)
      rintro _ ⟨k, d, v, hd, rfl⟩
      have hd' : d ≠ 0 := fun h => hp (by rw [← hd, h]; simp)
      rw [hv hd' v]
      exact (congrArg Submodule.Quotient.mk (map_zero _)).trans (Submodule.Quotient.mk_zero _)
    exact (congrArg (fun S : Submodule ℚ Q => Module.finrank ℚ S) this).trans (finrank_bot ℚ Q)

/-- **The link in the boundary counts.**  In the theory of colourings with two colours, and without
handles, the colimit has one dimension for every colouring of the components. -/
theorem finrank_part_univ_colouringTheory : ∀ {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (α : Fin m → ℤ), Module.finrank ℚ (cableColimit.part
      (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ) T Finset.univ α 0) = 2 ^ m := by
  intro m L T α
  obtain ⟨k, hk, h⟩ := exists_part_univ_equiv
    (FloerLinks.ColouringTheory.colouringTheory (Fin 2) ℚ) T α
  obtain ⟨e, -⟩ := h 0
  rw [← e.finrank_eq]
  refine (LinearEquiv.funCongrLeft ℚ (ConstantTheory.Line ℚ 0)
    (FloerLinks.ColouringTheory.colours (C := Fin 2) (k := k.1) T).symm).finrank_eq.trans ?_
  refine (Module.finrank_pi_fintype ℚ (M := fun _ : Strand k.1 → Fin 2 =>
    ConstantTheory.Line ℚ 0)).trans ?_
  rw [hk]
  simp [Fintype.card_sigma]

/-- **Two dots fewer.**  In the product theory in even bidegrees, at `N = 3`, every class of the
great circle with one pair of parallels vanishes in the colimit: it comes from the annulus without
dots. -/
theorem evenTheory_pair_mem_span :
    ∃ k : cableColimit.Index ∅ (0 : Fin 1 → ℤ), k.1 = DottedAnnulus.onePair ∧
      ∀ (d : ℤ × ℤ)
        (v : (KhovanovStudies.EvenTheory.evenTheory ℚ).space (cable DottedAnnulus.T k.1) d),
        cableColimit.of (KhovanovStudies.EvenTheory.evenTheory ℚ) DottedAnnulus.T k d v ∈
          Submodule.span ℚ
            (cableColimit.relators (KhovanovStudies.EvenTheory.evenTheory ℚ) DottedAnnulus.T ∅ 0) := by
  refine ⟨⟨DottedAnnulus.onePair, by simp, fun i _ => KhovanovStudies.EvenTheory.pairCopy.2 i⟩, rfl,
    fun d v => ?_⟩
  obtain ⟨f, hf, -⟩ := exists_colimit_equiv (KhovanovStudies.EvenTheory.evenTheory ℚ) DottedAnnulus.T
    (α := 0) fun c => ⟨1, fun b E hE d v => KhovanovStudies.EvenTheory.of_eq_of_coe_eq
      ((KhovanovStudies.EvenTheory.coe_product ℚ E.surface _).trans (Fintype.prod_unique _))
        fun _ => by simp [Surface.degree, hE.eulerCharacteristic_eq]⟩
  refine (Submodule.Quotient.mk_eq_zero _).1 (f.injective ((hf _
    KhovanovStudies.EvenTheory.pairCopy.2 d v).trans
      ((KhovanovStudies.EvenTheory.mk_pair_eq_zero ℚ d v).trans (map_zero f).symm)))

/-- **Fewer dots, not more.**  In the product theory of nonpositive quantum degrees, at `N = 1`,
every class of negative degree of the great circle without parallels vanishes in the colimit: the
dotted annulus takes it where the annulus with too few dots takes a class one degree higher. -/
theorem nonposTheory_negative_mem_span :
    ∃ k : cableColimit.Index ∅ (0 : Fin 1 → ℤ), k.1 = DottedAnnulus.noCopy ∧
      ∀ d : ℤ × ℤ, d.2 < 0 →
        ∀ v : (NonposTheory.nonposTheory ℚ).space (cable DottedAnnulus.T k.1) d,
          cableColimit.of (NonposTheory.nonposTheory ℚ) DottedAnnulus.T k d v ∈
            Submodule.span ℚ
              (cableColimit.relators (NonposTheory.nonposTheory ℚ) DottedAnnulus.T ∅ 0) := by
  have hk : ∀ i : Fin 1, ((DottedAnnulus.noCopy.1 i : ℕ) : ℤ) - DottedAnnulus.noCopy.2 i =
      (0 : Fin 1 → ℤ) i := fun i => by simp
  refine ⟨⟨DottedAnnulus.noCopy, by simp, fun i _ => hk i⟩, rfl, fun d hd v => ?_⟩
  obtain ⟨f, hf, -⟩ := exists_colimit_equiv (NonposTheory.nonposTheory ℚ) DottedAnnulus.T
    (α := 0) fun c => ⟨1, fun b E hE d v => NonposTheory.of_eq_of_coe_eq
      ((NonposTheory.coe_product ℚ (NonposTheory.degree_one E.surface _) _).trans
        (Fintype.prod_unique _))
        fun _ => (NonposTheory.degree_one E.surface _).trans (Fintype.sum_unique _)⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 (f.injective ((hf _ hk d v).trans
    ((CabledHomology.nonposTheory_mk_negative d hd v).trans (map_zero f).symm)))

/-- **The shift lowers.**  For `N = 2` two parallels of the great circle, directed alike, have in a
theory without dots a class in every bidegree `d` that is not zero in the colimit, and its one
bidegree there is `(d.1, d.2 - 2)`. -/
theorem exists_parallels_part :
    ∃ k : cableColimit.Index ∅ (fun _ : Fin 1 => (2 : ℤ)), k.1 = (fun _ => 2, fun _ => 0) ∧
      ∀ d : ℤ × ℤ, ∃ v : (KhovanovStudies.SurvivingClass.theory ℚ 2).space
        (cable DottedAnnulus.T k.1) d, ∀ p : ℤ × ℤ, Submodule.Quotient.mk
            (cableColimit.of (KhovanovStudies.SurvivingClass.theory ℚ 2) DottedAnnulus.T k d v) ∈
          cableColimit.part (KhovanovStudies.SurvivingClass.theory ℚ 2) DottedAnnulus.T ∅
            (fun _ => 2) p ↔ p = (d.1, d.2 - 2) := by
  have hk : cableColimit.HasClass ∅ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => 2, fun _ => 0) :=
    ⟨by simp, by simp⟩
  refine ⟨⟨(fun _ => 2, fun _ => 0), hk⟩, rfl, fun d => ?_⟩
  let A := KhovanovStudies.SurvivingClass.theory ℚ 2
  obtain ⟨v, hv, -⟩ := CabledHomology.exists_parallels_gradedPiece d
  have hp : d + (0, (1 - ((2 : ℕ) : ℤ)) * ∑ _i ∈ (∅ : Finset (Fin 1))ᶜ,
      (((2 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) = (d.1, d.2 - 2) := Prod.ext (by simp) (by simp; ring)
  have hmem : Submodule.Quotient.mk (cableColimit.of A DottedAnnulus.T ⟨_, hk⟩ d v) ∈
      cableColimit.part A DottedAnnulus.T ∅ (fun _ => 2) (d.1, d.2 - 2) :=
    Submodule.subset_span ⟨⟨_, hk⟩, d, v, hp, rfl⟩
  refine ⟨v, fun p => ⟨fun h => ?_, fun h => h ▸ hmem⟩⟩
  by_contra hne
  obtain ⟨g, hg⟩ := exists_colimit_map A DottedAnnulus.T (J := ∅) (α := fun _ : Fin 1 => (2 : ℤ))
    fun k i => k.2.2 i (Finset.notMem_empty i)
  refine hv ((hg ⟨_, hk⟩ d v).symm.trans ((congrArg g ?_).trans (map_zero g)))
  exact Submodule.disjoint_def.1 ((isInternal_part A DottedAnnulus.T ∅
    _).submodule_iSupIndep.pairwiseDisjoint hne) _ h hmem

end FurtherNotions

end
