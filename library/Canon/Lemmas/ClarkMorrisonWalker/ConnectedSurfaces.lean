/-
Which connected surfaces vanish modulo the local relations at `ω = i`.
-/
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.ClarkMorrisonWalker.Handle

/-!
# Connected surfaces modulo the relations

With two dots set to zero a connected surface without seams of genus `g` with `d` dots vanishes if
`g + d` is at least two.  Over the Gaussian integers at `ω = i` it is otherwise free as soon as it
has a boundary circle, and so is every closed connected surface of degree zero, however it is
disoriented, as long as it can be coloured by two signs opposite across every seam.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_connected_eq_zero`;
* `ClarkMorrisonWalker.DisCob.smul_ofSurface_connected_eq_zero_iff`;
* `ClarkMorrisonWalker.DisorientedSurface.gradedTwist_of_connected`;
* `ClarkMorrisonWalker.DisCob.smul_ofSurface_closed_eq_zero_iff`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace DisorientedSurface

open Twist

/-- The colourings of a connected surface are one colouring and its reverse, so in degree zero the
twisted sum is twice the weight of either. -/
theorem gradedTwist_of_connected {K : Type} [CommRing K] {μ I : Kˣ} (hI : I * I = -1)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (hdeg : Y.degree = 0) (col : Y.Colouring) :
    Y.gradedTwist μ I =
      2 * ((Y.regionsWeight μ I col.1 * Y.seamsWeight col.1 : Kˣ) : K) := by
  classical
  let k : Y.Component := Classical.arbitrary _
  let _ : Unique Y.Component := uniqueOfSubsingleton k
  let col' := Y.reverseAt k col
  have hrev : ∀ r, col'.1 r = !col.1 r := fun r => if_pos (Subsingleton.elim _ _)
  have hne : col ≠ col' := fun h => by
    obtain ⟨r, -⟩ := Quot.exists_rep k
    have := congrFun (congrArg Subtype.val h) r
    rw [hrev] at this
    cases hc : col.1 r <;> rw [hc] at this <;> cases this
  have hall : ∀ p : Y.Colouring, p = col ∨ p = col' := fun p => by
    let F : Y.Component → Bool := Quot.lift (fun r => p.1 r == col.1 r) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      show (p.1 _ == col.1 _) = (p.1 _ == col.1 _)
      rw [p.2 z, col.2 z]
      cases p.1 (Y.regionOf (inr (inr (z, true)))) <;>
        cases col.1 (Y.regionOf (inr (inr (z, true)))) <;> rfl)
    have hF : ∀ r, (p.1 r == col.1 r) = F k :=
      fun r => congrArg F (Subsingleton.elim (Y.compOf r) k)
    cases hk : F k
    · refine .inr (Subtype.ext (funext fun r => ?_))
      have := (hF r).trans hk
      rw [hrev]
      revert this
      cases p.1 r <;> cases col.1 r <;> simp
    · exact .inl (Subtype.ext (funext fun r => beq_iff_eq.1 ((hF r).trans hk)))
  have hχ : fiberSum Y.euler Y.compOf k = 2 * ((fiberSum Y.dots Y.compOf k : ℕ) : ℤ) := by
    have h1 := finsum_fiberSum Y.euler Y.compOf
    have h2 := finsum_fiberSum (fun r => (Y.dots r : ℤ)) Y.compOf
    rw [finsum_unique] at h1 h2
    have h3 : fiberSum (fun r => (Y.dots r : ℤ)) Y.compOf k =
        ((fiberSum Y.dots Y.compOf k : ℕ) : ℤ) := by
      have := Fintype.ofFinite Y.Region
      simp [fiberSum, finsum_eq_sum_of_fintype, Nat.cast_sum, Nat.cast_ite]
    rw [degree, eulerChar, natCard_entry,
      show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
      ← h1, ← h2] at hdeg
    simp only [Nat.cast_zero, add_zero, sub_zero] at hdeg
    rw [← h3]
    exact sub_eq_zero.1 hdeg
  let _ : Fintype Y.Colouring := Fintype.ofFinite _
  rw [gradedTwist, if_pos hdeg, twistSum, finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset Y.Colouring) = {col, col'} from
      Finset.eq_univ_iff_forall.2 (fun p => by simpa using hall p) |>.symm,
    Finset.sum_pair hne, Y.weight_reverseAt hI k col, hχ, zpow_mul,
    show I ^ (2 : ℤ) = -1 by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, hI],
    zpow_natCast, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one, two_mul]

end DisorientedSurface

namespace DisCob

open LocalPicture Handle

/-- A connected surface without seams with at least two handles or dots vanishes. -/
theorem ofSurface_connected_eq_zero {R : Type} [CommRing R] {ω : Rˣ} (S T : DisorientedSmoothing)
    [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink]
    [IsEmpty (EndMark S T)] (g d : ℕ) (h : 2 ≤ g + d) :
    (ofSurface (connected S T g d) : (of S : DisCob R ω) ⟶ of T) = 0 := by
  induction g generalizing d with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    exact ofSurface_twoDots S T 0 e
  | succ g ih =>
    rw [ofSurface_handle S T g d, ih (d + 1) (by omega), add_zero]

local instance (C : Type) [Finite C] (d : C → ℕ) : IsEmpty ((discs C).withDots d).Seam :=
  inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] :
    IsEmpty (EndMark DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C))) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty))))

/-- A closed connected seamless surface with one handle or dot is not a torsion element. -/
theorem smul_ofSurface_connected_closed_eq_zero {g d : ℕ} (h : g + d = 1) {c : GaussianInt}
    (hc : c • (ofSurface (connected DisorientedSmoothing.empty DisorientedSmoothing.empty g d) :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0) : c = 0 := by
  rcases g with _ | g
  · obtain rfl : d = 1 := by omega
    rw [ofSurface_dottedSphere] at hc
    exact (smul_id_empty_eq_zero_iff c).1 hc
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ d = 0 := by omega
    rw [ofSurface_torus, smul_smul] at hc
    exact (mul_eq_zero.1 ((smul_id_empty_eq_zero_iff _).1 hc)).resolve_right (by decide)

/-- **A connected surface without seams with a boundary circle and at most one handle or dot is
free** over the Gaussian integers at `ω = i`. -/
theorem smul_ofSurface_connected_eq_zero_iff (C : Type) [Finite C] [Nonempty C] (g d : ℕ)
    (h : g + d ≤ 1) (c : GaussianInt) :
    c • (ofSurface (connected DisorientedSmoothing.empty
        (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C)) g d) :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔ c = 0 := by
  classical
  refine ⟨fun hc => ?_, fun hc => by rw [hc, zero_smul]⟩
  let t : C → ℕ := fun k => if k = Classical.arbitrary C then 1 - (g + d) else 0
  let P := (discs C).withDots t
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype P.Region := (inferInstance : Fintype C)
  have hglue := Handle.glue_isHomeomorphic (S := DisorientedSmoothing.empty)
    (T := DisorientedSmoothing.empty) P (fun r => ⟨r, rfl⟩) g g d (d + (1 - (g + d)))
    (by show 2 * (g : ℤ) + Nat.card C = 2 * g + ∑ _k : C, (1 : ℤ)
        simp)
    (by show d + (1 - (g + d)) = d + ∑ k : C, t k
        simp [t])
  have key := congrArg (fun x => x ≫ ofSurface (R := GaussianInt) (ω := gaussianI)
    (P.insertPicture DisorientedSmoothing.empty)) hc
  rw [Linear.smul_comp, Limits.zero_comp, SplitSlide.ofSurface_comp hglue] at key
  exact smul_ofSurface_connected_closed_eq_zero (by omega) key

/-- **A closed connected surface of degree zero is free** over the Gaussian integers at `ω = i`,
whatever its seams, if it has a colouring with opposite colours across them. -/
theorem smul_ofSurface_closed_eq_zero_iff
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (hdeg : Y.degree = 0) (col : Y.Colouring)
    (c : GaussianInt) :
    c • (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔
      c = 0 := by
  refine ⟨fun h => (gradedTwist_of_smul Y h).resolve_right ?_, fun h => by rw [h, zero_smul]⟩
  rw [Y.gradedTwist_of_connected (μ := Twist.rootHalf) Twist.imaginaryUnit_mul_self hdeg col]
  exact mul_ne_zero two_ne_zero (Units.ne_zero _)

end DisCob

end ClarkMorrisonWalker

end
