import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.Knot.CobordismCylinder
import Canon.Knot.LinkingNumber
import Canon.Knot.Tube.Sanity
import Canon.Lemmas.FoamCategories.Kirby.HandledUnknot
import Canon.Lemmas.FoamCategories.Kirby.PairPictures
import Canon.Lemmas.FoamCategories.Kirby.StripPicture
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests for alternating cables and their annular cobordisms

* The parallels of the exponential tube of the unknot are circles, with directions alternating
  from that of the unknot, and form an unlink; they stay in the open tube and off the core.
* The alternating cable has the strands of the cable `L(⌈m/2⌉, ⌊m/2⌋)`, component by component and
  with the same directions.
* Annuli born and dying exist at every place, and at no other; the place matters: the places count
  from the core outwards, as the new places of the old parallels show.
* The standard handle is a punctured torus whose rim is the equator of the model ball; a cylinder
  with a handle exists over a parallel of the unknot; the straight cylinder is none, and a handle
  on one parallel leaves the others straight.
-/

noncomputable section

namespace FoamCat.KirbyColour.AnnularCobordismSanity

open scoped Manifold ContDiff
open Lasagna (copyRadius)
open Metric Set

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

section Cable

/-- Value.  Even parallels run along their component and odd ones against it. -/
theorem parallelSign_even_odd (j : ℕ) :
    parallelSign (2 * j) = 1 ∧ parallelSign (2 * j + 1) = -1 := by
  simp [parallelSign, pow_add, pow_mul]

/-- Link.  The tube of these tests is the exponential tube of the unknot. -/
theorem unknotTube_eq_expTube : HandledUnknot.unknotTube = Knot.TubeSanity.expTube := rfl

/-- Value.  The first parallel of the exponential tube of the unknot is the anticlockwise circle
of radius `e^(1/2)`, the second the clockwise circle of radius `e^(2/3)`. -/
theorem parallelCurve_expTube_values (t : ℝ) :
    parallelCurve HandledUnknot.unknotTube (⟨0, 0⟩ : Parallel (fun _ : Fin 1 => 2)) t =
        !₂[Real.exp (1 / 2) * Real.cos t, Real.exp (1 / 2) * Real.sin t, 0] ∧
      parallelCurve HandledUnknot.unknotTube (⟨0, 1⟩ : Parallel (fun _ : Fin 1 => 2)) t =
        !₂[Real.exp (2 / 3) * Real.cos t, -(Real.exp (2 / 3) * Real.sin t), 0] := by
  constructor
  · simp [parallelCurve, parallelSign, copyRadius, HandledUnknot.unknotTube_apply]
  · simp [parallelCurve, parallelSign, copyRadius, HandledUnknot.unknotTube_apply]
    norm_num

/-- Value.  The components of the cable are the parallels. -/
theorem alternatingCable_apply (T : Knot.Tube L) (m : Fin n → ℕ) (a : Parallel m) (t : ℝ) :
    alternatingCable T m (Fintype.equivFin _ a) t = parallelCurve T a t := by
  show parallelCurve T ((Fintype.equivFin (Parallel m)).symm (Fintype.equivFin _ a)) t = _
  rw [Equiv.symm_apply_apply]

/-- Value.  The cable has `∑ m i` components. -/
theorem card_parallel (m : Fin n → ℕ) : Fintype.card (Parallel m) = ∑ i, m i := by simp

/-- Value.  A pair adds two parallels to its component and none to the others. -/
theorem addPair_apply (m : Fin n → ℕ) (i l : Fin n) :
    addPair m i l = if l = i then m l + 2 else m l := by
  by_cases h : l = i
  · subst h; simp [addPair]
  · simp [addPair, h]

/-- Property.  A cable of the unknot along its exponential tube is an unlink: concentric circles
of increasing radii in one plane, and so of linking numbers zero, whatever their directions. -/
theorem alternatingCable_unknot (m : Fin 1 → ℕ) :
    (∀ (j : Fin (m 0)) (t : ℝ),
        alternatingCable HandledUnknot.unknotTube m (Fintype.equivFin _ ⟨0, j⟩) t =
          !₂[Real.exp (copyRadius j) * Real.cos t,
            parallelSign j * (Real.exp (copyRadius j) * Real.sin t), 0]) ∧
      StrictMono (fun j : Fin (m 0) => Real.exp (copyRadius j)) ∧
      ∀ a b, (alternatingCable HandledUnknot.unknotTube m).linkingNumber a b = 0 := by
  refine ⟨fun j t => ?_, fun j j' h => ?_, fun a b => ?_⟩
  · rw [alternatingCable_apply]
    rcases neg_one_pow_eq_or ℝ (j : ℕ) with hd | hd <;>
      simp [parallelCurve, parallelSign, hd, HandledUnknot.unknotTube_apply]
  · exact Real.exp_lt_exp.2 (copyRadius_strictMono h)
  · refine Knot.Link.linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ ?_
    have h : ∀ (x : Parallel m) (u : ℝ), parallelCurve HandledUnknot.unknotTube x u 2 = 0 := by
      rintro ⟨i, j⟩ u
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [parallelCurve, HandledUnknot.unknotTube_apply]
    exact GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0)
      (fun u => by simp [Knot.coords3_apply]; exact h _ u)
      (fun u => by simp [Knot.coords3_apply]; exact h _ u)

/-- Property.  Different parallels are disjoint. -/
theorem parallelCurve_ne (T : Knot.Tube L) {m : Fin n → ℕ} {a b : Parallel m} (h : a ≠ b)
    (s t : ℝ) : parallelCurve T a s ≠ parallelCurve T b t := by
  intro e
  obtain ⟨h1, h2, -⟩ := T.injective e
  exact h (Sigma.ext h1 ((Fin.heq_ext_iff (congrArg m h1)).2
    (Lasagna.Strand.copyRadius_injective (Complex.ofReal_injective h2))))

/-- Property.  The parallels lie in the tube and off the link. -/
theorem parallelCurve_mem_tube (T : Knot.Tube L) {m : Fin n → ℕ} (a : Parallel m) (t : ℝ) :
    parallelCurve T a t ∈ T.closedTube ∧ parallelCurve T a t ∉ L.carrier := by
  refine ⟨mem_iUnion.2 ⟨a.1, (_, (copyRadius a.2 : ℂ)), ⟨trivial, ?_⟩, rfl⟩, fun hL => ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (Lasagna.Strand.copyRadius_pos _).le]
    exact (copyRadius_lt_one _).le
  · obtain ⟨i, s, e⟩ := mem_iUnion.1 hL
    rw [← T.core i s] at e
    have := (T.injective e).2.1
    exact (Lasagna.Strand.copyRadius_pos a.2).ne (Complex.ofReal_injective (by simpa using this))

/-- A point of a tube half a turn away from another one differs from it. -/
theorem tube_half_turn_ne (T : Knot.Tube L) (i : Fin n) (w : ℂ) :
    T i (-(Real.pi / 2), w) ≠ T i (Real.pi / 2, w) := by
  intro e
  obtain ⟨-, -, k, hk⟩ := T.injective e
  have h : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    nlinarith [Real.pi_pos]
  exact absurd (Int.cast_eq_zero.1 h) (by omega)

/-- Value.  Seen on the cable, `⌈m i / 2⌉` parallels run along their component and `⌊m i / 2⌋`
against it: for odd `m i` there is one more along. -/
theorem alternatingCable_along_against : ∀ (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n),
    Nat.card {j : Fin (m i) // ∀ t, alternatingCable T m (Fintype.equivFin _ ⟨i, j⟩) t =
        T i (t, (copyRadius j : ℂ))} = (m i + 1) / 2 ∧
      Nat.card {j : Fin (m i) // ∀ t, alternatingCable T m (Fintype.equivFin _ ⟨i, j⟩) t =
        T i (-t, (copyRadius j : ℂ))} = m i / 2 := fun T m i => by
  have key : ∀ j : Fin (m i),
      ((∀ t, alternatingCable T m (Fintype.equivFin _ ⟨i, j⟩) t = T i (t, (copyRadius j : ℂ))) ↔
        (j : ℕ) % 2 = 0) ∧
      ((∀ t, alternatingCable T m (Fintype.equivFin _ ⟨i, j⟩) t = T i (-t, (copyRadius j : ℂ))) ↔
        (j : ℕ) % 2 = 1) := fun j => by
    simp only [alternatingCable_apply, parallelCurve]
    rcases Nat.even_or_odd (j : ℕ) with h | h
    · simp only [parallelSign, h.neg_one_pow, one_mul, implies_true, Nat.even_iff.1 h,
        zero_ne_one, iff_false, true_and]
      exact fun e => tube_half_turn_ne T i _ (e (Real.pi / 2)).symm
    · simp only [parallelSign, h.neg_one_pow, neg_one_mul, implies_true, Nat.odd_iff.1 h,
        one_ne_zero, iff_false, and_true]
      exact fun e => tube_half_turn_ne T i _ (e (Real.pi / 2))
  have e₀ : {j : Fin (m i) // (j : ℕ) % 2 = 0} ≃ Fin ((m i + 1) / 2) :=
    { toFun := fun j => ⟨(j.1 : ℕ) / 2, by have := j.2; omega⟩
      invFun := fun j => ⟨⟨2 * (j : ℕ), by omega⟩, by simp⟩
      left_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by dsimp only; omega))
      right_inv := fun j => Fin.ext (by dsimp only; omega) }
  have e₁ : {j : Fin (m i) // (j : ℕ) % 2 = 1} ≃ Fin (m i / 2) :=
    { toFun := fun j => ⟨(j.1 : ℕ) / 2, by have := j.2; omega⟩
      invFun := fun j => ⟨⟨2 * (j : ℕ) + 1, by omega⟩, by simp⟩
      left_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by dsimp only; omega))
      right_inv := fun j => Fin.ext (by dsimp only; omega) }
  constructor
  · rw [Nat.card_congr ((Equiv.subtypeEquivRight fun j => (key j).1).trans e₀), Nat.card_fin]
  · rw [Nat.card_congr ((Equiv.subtypeEquivRight fun j => (key j).2).trans e₁), Nat.card_fin]

/-- Property.  An old parallel keeps its direction when a pair is put in beside it. -/
theorem parallelSign_skip (j l : ℕ) : parallelSign (skipPair j l) = parallelSign l :=
  parallelSign_skipPair j l

/-- The number of parallels along a component and the number against it. -/
def alongAgainst (m : Fin n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => (m i + 1) / 2, fun i => m i / 2)

/-- Even numbers below `k` to the left, odd ones to the right, halved. -/
def parityEquiv (k : ℕ) : Fin k ≃ Fin ((k + 1) / 2) ⊕ Fin (k / 2) where
  toFun j :=
    if h : (j : ℕ) % 2 = 0 then Sum.inl ⟨(j : ℕ) / 2, by omega⟩
    else Sum.inr ⟨(j : ℕ) / 2, by omega⟩
  invFun x := Sum.elim (fun j : Fin ((k + 1) / 2) => (⟨2 * (j : ℕ), by omega⟩ : Fin k))
    (fun j : Fin (k / 2) => ⟨2 * (j : ℕ) + 1, by omega⟩) x
  left_inv j := by
    by_cases h : (j : ℕ) % 2 = 0
    · simp only [dif_pos h, Sum.elim_inl]; exact Fin.ext (by simp; omega)
    · simp only [dif_neg h, Sum.elim_inr]; exact Fin.ext (by simp; omega)
  right_inv x := by
    rcases x with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp
    · simp [show (2 * j + 1) / 2 = j by omega]

/-- The parallel `2 j` is the `j`-th strand along, the parallel `2 j + 1` the `j`-th against. -/
def strandEquiv (m : Fin n → ℕ) : Parallel m ≃ Lasagna.Strand (alongAgainst m) :=
  Equiv.sigmaCongrRight fun i => parityEquiv (m i)

/-- Link to `Lasagna.cable`.  The parallels are the strands of the cable with `⌈m i / 2⌉` copies
along and `⌊m i / 2⌋` against, of the same component and with the same direction. -/
theorem strandEquiv_spec (m : Fin n → ℕ) (a : Parallel m) :
    (strandEquiv m a).1 = a.1 ∧ (strandEquiv m a).direction = parallelSign a.2 := by
  refine ⟨rfl, ?_⟩
  obtain ⟨i, j⟩ := a
  rcases Nat.even_or_odd (j : ℕ) with h | h
  · simp only [parallelSign, h.neg_one_pow, Lasagna.Strand.direction]
    show Sum.elim _ _ (parityEquiv (m i) j) = 1
    simp [parityEquiv, Nat.even_iff.1 h]
    rfl
  · simp only [parallelSign, h.neg_one_pow, Lasagna.Strand.direction]
    show Sum.elim _ _ (parityEquiv (m i) j) = -1
    simp [parityEquiv, Nat.odd_iff.1 h]
    rfl

end Cable

section Pairs

/-- Example.  An annulus is born and one dies at each of the `m i + 1` places. -/
theorem exists_birth_death (T : Knot.Tube L) {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    (hj : j ≤ m i) :
    (∃ S, IsPairBirth T m i j S) ∧ ∃ S, IsPairDeath T m i j S :=
  ⟨exists_isPairBirth T hj, exists_isPairDeath T hj⟩

/-- Example.  A pair is born from nothing and dies again along the unknot. -/
theorem exists_birth_death_unknot :
    (∃ S, IsPairBirth HandledUnknot.unknotTube (fun _ => 0) 0 0 S) ∧
      ∃ S, IsPairDeath HandledUnknot.unknotTube (fun _ => 0) 0 0 S :=
  exists_birth_death _ le_rfl

/-- Non-example.  There is no place `2` among the parallels of a one-strand cable. -/
theorem not_birth_death_out_of_range
    (S : Knot.LinkCobordism (alternatingCable HandledUnknot.unknotTube fun _ => 1)
      (alternatingCable HandledUnknot.unknotTube (addPair (fun _ => 1) 0)))
    (S' : Knot.LinkCobordism (alternatingCable HandledUnknot.unknotTube (addPair (fun _ => 1) 0))
      (alternatingCable HandledUnknot.unknotTube fun _ => 1)) :
    ¬ IsPairBirth HandledUnknot.unknotTube (fun _ => 1) 0 2 S ∧
      ¬ IsPairDeath HandledUnknot.unknotTube (fun _ => 1) 0 2 S' :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩

/-- The points of the strip over which a picture turned around the unknot lies. -/
theorem mem_picture_iff {γ : Parallel (fun _ : Fin 1 => 1) → ℝ → ℝ} {c : ℝ → ℝ × ℝ}
    (ρ τ : ℝ) :
    (HandledUnknot.unknotTube 0 (0, (ρ : ℂ)), τ) ∈
        strandPart HandledUnknot.unknotTube γ ∪ arcPart HandledUnknot.unknotTube 0 c ↔
      γ ⟨0, 0⟩ τ = ρ ∨ (ρ, τ) ∈ Set.range c := by
  constructor
  · rintro (⟨a, t, h⟩ | ⟨u, t, h2, h1⟩)
    · obtain rfl : a = ⟨0, 0⟩ := by
        obtain ⟨i, j⟩ := a
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl
      have h' : HandledUnknot.unknotTube 0 (0, (ρ : ℂ)) =
        HandledUnknot.unknotTube 0 (t, (γ ⟨0, 0⟩ τ : ℂ)) := h
      exact Or.inl (Complex.ofReal_injective (HandledUnknot.unknotTube.injective h').2.1).symm
    · have h' : HandledUnknot.unknotTube 0 (0, (ρ : ℂ)) =
        HandledUnknot.unknotTube 0 (t, ((c u).1 : ℂ)) := h1
      exact Or.inr ⟨u, Prod.ext
        (Complex.ofReal_injective (HandledUnknot.unknotTube.injective h').2.1).symm h2.symm⟩
  · rintro (h | ⟨u, h⟩)
    · exact Or.inl ⟨⟨0, 0⟩, 0, by simp [h]⟩
    · exact Or.inr ⟨u, 0, (congrArg Prod.snd h).symm, by rw [congrArg Prod.fst h]⟩

/-- Non-example.  The place matters: no surface is an annulus born on the left and also on the
right of the one strand of the unknot. -/
theorem not_birth_left_and_right
    (S : Knot.LinkCobordism (alternatingCable HandledUnknot.unknotTube fun _ => 1)
      (alternatingCable HandledUnknot.unknotTube (addPair (fun _ => 1) 0))) :
    ¬ (IsPairBirth HandledUnknot.unknotTube (fun _ => 1) 0 0 S ∧
      IsPairBirth HandledUnknot.unknotTube (fun _ => 1) 0 1 S) := by
  rintro ⟨⟨-, γ, c, h, hS⟩, ⟨-, γ', c', h', hS'⟩⟩
  obtain ⟨hγ, h0, h1, -, hc, -, -, -, ⟨R, -, hlo, hhi⟩, hmiss⟩ := h
  obtain ⟨hγ', h0', h1', -, -, -, -, -, -, -⟩ := h'
  set o : Parallel (fun _ : Fin 1 => 1) := ⟨0, 0⟩
  have key : ∀ τ, γ o τ = γ' o τ ∨ (γ' o τ, τ) ∈ Set.range c := fun τ =>
    (mem_picture_iff _ _).1 (by rw [← hS, hS']; exact (mem_picture_iff _ _).2 (Or.inl rfl))
  have hA : IsClosed {τ | γ o τ = γ' o τ} :=
    isClosed_eq (hγ o).1.continuous (hγ' o).1.continuous
  have hB : IsClosed {τ | (γ' o τ, τ) ∈ Set.range c} :=
    (isClosed_range_arc hc.continuous hlo hhi).preimage
      ((hγ' o).1.continuous.prodMk continuous_id)
  obtain ⟨τ, -, hτA, hτB⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ hA hB
    (fun τ _ => key τ) ⟨0, trivial, show γ o 0 = γ' o 0 by rw [h0 o 0 le_rfl, h0' o 0 le_rfl]⟩
    ⟨1, trivial, (key 1).resolve_left (by
      rw [h1 o 1 le_rfl, h1' o 1 le_rfl]
      exact fun e => absurd (Lasagna.Strand.copyRadius_injective e) (by decide))⟩
  obtain ⟨u, hu⟩ := hτB
  exact hmiss o rfl u (by rw [hu]; exact hτA.symm)

/-- In the surface that the picture of a birth sweeps out, an old parallel is joined at the later
end to the parallel at its own new place, and to no other. -/
theorem joinedIn_picture_iff (T : Knot.Tube L) {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    {γ : Parallel m → ℝ → ℝ} {c : ℝ → ℝ × ℝ} (h : IsBirthPicture m i j γ c) (l : Fin (m i))
    (k : ℕ) :
    JoinedIn (strandPart T γ ∪ arcPart T i c) (T i (0, (copyRadius l : ℂ)), 0)
        (T i (0, (copyRadius k : ℂ)), 1) ↔ k = if (l : ℕ) < j then (l : ℕ) else l + 2 := by
  obtain ⟨hγ, h0, h1, hlt, hc, -, -, hmem, ⟨R, -, hlo, hhi⟩, hmiss⟩ := h
  have := joinedIn_swept_iff T (k := Sigma.fst) (fun a => (hγ a).1.continuous)
    (fun a τ => Ioo_subset_Icc_self ((hγ a).2 τ)) (fun a b hab e τ h => ?_)
    (isClosed_range_arc hc.continuous hlo hhi) (fun u => Ioo_subset_Icc_self (hmem u).1) hmiss
    ⟨i, l⟩ i (copyRadius k)
  · rw [h0 _ 0 le_rfl, h1 _ 1 le_rfl] at this
    refine this.trans ?_
    simp only [skipPair, if_true, true_and]
    exact ⟨Lasagna.Strand.copyRadius_injective, congrArg _⟩
  · rcases lt_trichotomy (a.2 : ℕ) b.2 with hl | hl | hl
    · exact (hlt a b e hl τ).ne h
    · exact hab (Sigma.ext e ((Fin.heq_ext_iff (congrArg m e)).2 hl))
    · exact (hlt b a e.symm hl τ).ne h.symm

/-- Property.  In an annulus born at the place `j` beside the old parallels, the old parallel
number `l` of that component is joined to the new parallel `l` for `l < j` and `l + 2` otherwise,
and to no other. -/
theorem joinedIn_birth_iff {T : Knot.Tube L} {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    (h : IsPairBirth T m i j S) (l : Fin (m i)) (k : ℕ) :
    JoinedIn S.carrier (T i (0, (copyRadius l : ℂ)), 0) (T i (0, (copyRadius k : ℂ)), 1) ↔
      k = if (l : ℕ) < j then (l : ℕ) else l + 2 := by
  obtain ⟨-, γ, c, hp, hS⟩ := h
  rw [hS]
  exact joinedIn_picture_iff T hp l k

/-- Property.  In an annulus dying at the place `j` beside the remaining parallels, the remaining
parallel number `l` of that component comes from the parallel `l` for `l < j` and `l + 2`
otherwise, and from no other. -/
theorem joinedIn_death_iff {T : Knot.Tube L} {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    (h : IsPairDeath T m i j S) (l : Fin (m i)) (k : ℕ) :
    JoinedIn S.carrier (T i (0, (copyRadius k : ℂ)), 0) (T i (0, (copyRadius l : ℂ)), 1) ↔
      k = if (l : ℕ) < j then (l : ℕ) else l + 2 := by
  obtain ⟨-, γ, c, hp, hS⟩ := h
  have rev {U V : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hUV : ∀ q ∈ U, (q.1, 1 - q.2) ∈ V)
      {x y : EuclideanSpace ℝ (Fin 3)} (h : JoinedIn U (x, 0) (y, 1)) :
      JoinedIn V (y, 0) (x, 1) := by
    have := (h.map (f := fun q => (q.1, 1 - q.2)) (by fun_prop)).symm
    simp only [sub_zero, sub_self] at this
    exact this.mono (by rintro _ ⟨q, hq, rfl⟩; exact hUV q hq)
  rw [hS]
  refine Iff.trans ⟨rev fun q hq => hq, rev fun q hq => ?_⟩
    (joinedIn_picture_iff T hp l k)
  show (q.1, 1 - (1 - q.2)) ∈ strandPart T γ ∪ arcPart T i c
  rwa [sub_sub_cancel]

/-- Value.  The places count from the core outwards: over the unknot with one old parallel, the
circle of radius `e^(1/2)`, it is joined to the outermost of the three new ones, of radius
`e^(3/4)`, in an annulus born at the place `0` and to the innermost in one born at the place `1`. -/
theorem joinedIn_birth_unknot :
    (∃ S, IsPairBirth HandledUnknot.unknotTube (fun _ => 1) 0 0 S ∧
      JoinedIn S.carrier (!₂[Real.exp (1 / 2), 0, 0], 0) (!₂[Real.exp (3 / 4), 0, 0], 1)) ∧
    ∃ S, IsPairBirth HandledUnknot.unknotTube (fun _ => 1) 0 1 S ∧
      JoinedIn S.carrier (!₂[Real.exp (1 / 2), 0, 0], 0) (!₂[Real.exp (1 / 2), 0, 0], 1) := by
  obtain ⟨S, hS⟩ := exists_isPairBirth HandledUnknot.unknotTube (m := fun _ => 1) (i := 0)
    (j := 0) (Nat.zero_le _)
  obtain ⟨S', hS'⟩ := exists_isPairBirth HandledUnknot.unknotTube (m := fun _ => 1) (i := 0)
    (j := 1) le_rfl
  refine ⟨⟨S, hS, ?_⟩, S', hS', ?_⟩
  · have := (joinedIn_birth_iff hS 0 2).2 rfl
    simp only [HandledUnknot.unknotTube_apply] at this
    norm_num [copyRadius] at this ⊢
    exact this
  · have := (joinedIn_birth_iff hS' 0 0).2 rfl
    simp only [HandledUnknot.unknotTube_apply] at this
    norm_num [copyRadius] at this ⊢
    exact this

/-- Value.  Of three parallels of the unknot the outermost, of radius `e^(3/4)`, survives an
annulus dying at the place `0`, and the innermost, of radius `e^(1/2)`, one at the place `1`. -/
theorem joinedIn_death_unknot :
    (∃ S, IsPairDeath HandledUnknot.unknotTube (fun _ => 1) 0 0 S ∧
      JoinedIn S.carrier (!₂[Real.exp (3 / 4), 0, 0], 0) (!₂[Real.exp (1 / 2), 0, 0], 1)) ∧
    ∃ S, IsPairDeath HandledUnknot.unknotTube (fun _ => 1) 0 1 S ∧
      JoinedIn S.carrier (!₂[Real.exp (1 / 2), 0, 0], 0) (!₂[Real.exp (1 / 2), 0, 0], 1) := by
  obtain ⟨S, hS⟩ := exists_isPairDeath HandledUnknot.unknotTube (m := fun _ => 1) (i := 0)
    (j := 0) (Nat.zero_le _)
  obtain ⟨S', hS'⟩ := exists_isPairDeath HandledUnknot.unknotTube (m := fun _ => 1) (i := 0)
    (j := 1) le_rfl
  refine ⟨⟨S, hS, ?_⟩, S', hS', ?_⟩
  · have := (joinedIn_death_iff hS 0 2).2 rfl
    simp only [HandledUnknot.unknotTube_apply] at this
    norm_num [copyRadius] at this ⊢
    exact this
  · have := (joinedIn_death_iff hS' 0 0).2 rfl
    simp only [HandledUnknot.unknotTube_apply] at this
    norm_num [copyRadius] at this ⊢
    exact this

end Pairs

section Handle

/-- Example.  A cylinder with a handle over the parallel of the unknot. -/
theorem exists_isHandledCylinder_unknot :
    ∃ S, IsHandledCylinder HandledUnknot.unknotTube (fun _ => 1) ⟨0, 0⟩ S :=
  HandledUnknot.exists_isHandledCylinder

/-- Property.  A handle on the parallel `a` leaves every other parallel straight. -/
theorem isHandledCylinder_straight_elsewhere {T : Knot.Tube L} {m : Fin n → ℕ}
    {a b : Parallel m} {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    (h : IsHandledCylinder T m a S) (hb : b ≠ a) (t τ : ℝ) :
    (parallelCurve T b t, τ) ∈ S.carrier := by
  obtain ⟨φ, -, hmeet, hdisc, hout, -⟩ := h
  have hflat : parallelCurve T b t ∈ (alternatingCable T m).carrier :=
    mem_iUnion.2 ⟨Fintype.equivFin _ b, t, alternatingCable_apply T m b t⟩
  refine ((Set.ext_iff.1 hout _).2 ⟨hflat, fun hcyl => ?_⟩).1
  obtain ⟨p, hp, e⟩ := (Set.ext_iff.1 hmeet _).1 ⟨hcyl, hflat⟩
  obtain ⟨s, hs⟩ := hdisc p hp
  rw [e] at hs
  exact parallelCurve_ne T hb t s hs.symm

/-- Value.  The flat torus is hollow and round: it meets the plane `y 2 = 0` in the two circles
`(y₀² + y₁² - 4)² = 1 + 1 / log 2`. -/
theorem flatTorus_equator (y : EuclideanSpace ℝ (Fin 3)) (hy : y 2 = 0) :
    y ∈ flatTorus ↔ (y 0 ^ 2 + y 1 ^ 2 - 4) ^ 2 = 1 + 1 / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  show _ = _ ↔ _
  rw [hy, ← sub_eq_iff_eq_add']
  generalize (y 0 ^ 2 + y 1 ^ 2 - 4) ^ 2 - 1 = w
  rcases le_or_gt w 0 with hw | hw
  · rw [expNegInvGlue.zero_of_nonpos hw]
    exact iff_of_false (by norm_num) fun e => (by positivity : 0 < 1 / Real.log 2).not_ge (e ▸ hw)
  · rw [expNegInvGlue, if_neg hw.not_ge, one_div]
    constructor
    · intro h
      have h' : Real.exp (-w⁻¹) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos]
        linarith
      rw [← inv_inv w, neg_injective (Real.exp_injective h')]
    · rintro rfl
      rw [inv_inv, Real.exp_neg, Real.exp_log two_pos]
      norm_num

/-- Property.  The standard handle is a connected surface of Euler characteristic `-1` in the
slice of the ball whose boundary circle is the equator. -/
theorem standardHandle_spec :
    standardHandle ⊆ {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} ∩ {p | p.2 = 0} ∧
      standardHandle ∩ frontier {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} =
        {p | ‖p.1‖ = 1 ∧ p.1 2 = 0 ∧ p.2 = 0} ∧
      IsConnected standardHandle ∧
      AlgebraicTopology.eulerCharacteristic standardHandle = -1 :=
  ⟨HandledUnknot.standardHandle_subset, HandledUnknot.standardHandle_inter_frontier,
    HandledUnknot.isConnected_standardHandle, HandledUnknot.eulerCharacteristic_standardHandle⟩

/-- Property.  In the ball of a handled cylinder the surface is connected, of genus one, lies in a
slice and meets the boundary sphere in the boundary of the disc it replaces. -/
theorem isHandledCylinder_genus_one {T : Knot.Tube L} {m : Fin n → ℕ} {a : Parallel m}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    (h : IsHandledCylinder T m a S) :
    ∃ φ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      φ '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} ∩ {q | q.1 ∈ (alternatingCable T m).carrier} =
        φ '' {p | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0} ∧
      S.carrier ∩ φ '' frontier {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} =
        φ '' {p | ‖p.1‖ = 1 ∧ p.1 2 = 0 ∧ p.2 = 0} ∧
      S.carrier ∩ φ '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} ⊆ φ '' {p | p.2 = 0} ∧
      IsConnected (S.carrier ∩ φ '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1}) ∧
      AlgebraicTopology.eulerCharacteristic
        ↥(S.carrier ∩ φ '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1}) = -1 := by
  obtain ⟨φ, -, hmeet, -, -, hpiece⟩ := h
  obtain ⟨hsub, hrim, hconn, hχ⟩ := standardHandle_spec
  refine ⟨φ, hmeet, ?_, ?_, ?_, ?_⟩
  · have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 3) × ℝ | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} :=
      (isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)
    rw [← hrim, Set.image_inter (f := ⇑φ) φ.injective, ← hpiece, Set.inter_assoc,
      Set.inter_eq_right.2 (Set.image_mono hcl.frontier_subset)]
  · rw [hpiece]
    exact Set.image_mono fun p hp => (hsub hp).2
  · rw [hpiece]
    exact hconn.image _ φ.continuous.continuousOn
  · rw [hpiece]
    exact ((AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (φ.toHomeomorph.image standardHandle)).symm).trans hχ

/-- Non-example.  The straight cylinder has no handle: its piece in the ball is a disc, of Euler
characteristic `1`. -/
theorem not_isHandledCylinder_cylinder (T : Knot.Tube L) (m : Fin n → ℕ) (a : Parallel m) :
    ¬ IsHandledCylinder T m a (Knot.LinkCobordism.cylinder (alternatingCable T m)) := by
  intro h
  obtain ⟨φ, hmeet, -, -, -, hχ⟩ := isHandledCylinder_genus_one h
  rw [show (Knot.LinkCobordism.cylinder (alternatingCable T m)).carrier ∩ _ = _ from
    (Set.inter_comm _ _).trans hmeet] at hχ
  set D : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0}
  have hD : Convex ℝ D := by
    intro x hx y hy s r hs hr hsr
    refine ⟨?_, by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
    calc ‖s • x.1 + r • y.1‖ ≤ s * ‖x.1‖ + r * ‖y.1‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hr]
      _ ≤ 1 := by nlinarith [hx.1, hy.1]
  have : ContractibleSpace D := hD.contractibleSpace ⟨0, by simp [D]⟩
  change AlgebraicTopology.eulerCharacteristic ↥(φ.toHomeomorph '' D) = -1 at hχ
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (φ.toHomeomorph.image D),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace] at hχ
  norm_num at hχ

end Handle

end FoamCat.KirbyColour.AnnularCobordismSanity

end
