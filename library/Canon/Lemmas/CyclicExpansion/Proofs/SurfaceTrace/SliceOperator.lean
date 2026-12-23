/-
The normalised trace of a graph knot of the standard surface as the trace of an operator.
-/
import Canon.Lemmas.CyclicExpansion.Proofs.SurfaceTrace.LetterWord
import Canon.Surface.MasbaumReid.Proofs.Dimension

/-!
# The operator of a loop on the space of a coloured point

The standard surface with a coloured point acts on the slice of this colour in the state space of
the next genus.  For every element of the fundamental group there is an operator on the slice that
follows the push of the point, with a root of unity as determinant, whose trace is the normalised
trace of the banded graph knot times the dimension of the state space.

## Main results

* `Canon.QuantumRep.exists_diagonalBasis`
* `Canon.QuantumRep.exists_sliceOperator`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile RegularFunction StrandShift BHMVPlanar
open TL (petalMultiplicity truncatedCG)

/-- An even colour of the level occurs on a row of petals. -/
theorem one_le_petalMultiplicity_of_even {k j g : ℕ} (hj : Even j) (hjk : j ≤ k) :
    1 ≤ petalMultiplicity k (fun i : Fin (g + 1) => if i = Fin.last g then j / 2 else 0) j := by
  obtain ⟨c, rfl⟩ := hj
  rw [petalMultiplicity]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨c, by omega⟩ : Fin (k + 1))))
  have h : truncatedCG k c c (c + c) = 1 := by
    simp only [truncatedCG]
    rw [if_pos]
    omega
  rw [if_pos rfl, show (c + c) / 2 = c by omega, h, mul_one]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (0 : Fin (k + 1))))
  rw [Fin.val_zero, (TL.truncatedCG_self (k := k) (a := c) (by omega)).1, mul_one]
  exact TL.one_le_petalMultiplicity _ fun i => by
    rw [if_neg i.castSucc_lt_last.ne]
    exact Nat.zero_le k

variable {g r : ℕ} {A : ℂˣ}

/-- The slice of an even colour is not zero. -/
theorem nontrivial_petalSlice {j : ℕ} (hg : 0 < g) (hj : Even j) (hjr : j + 2 ≤ r) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot A (4 * r)) : Nontrivial (petalSlice A g j) := by
  have h0 : -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) ≠ 0 := by
    rw [neg_qInt_sq_two, neg_ne_zero]
    exact_mod_cast qInt_sq_ne_zero hA (by omega) two_pos (by omega : 2 < r)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one.2 hg
  refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
  rw [finrank_petalSlice hr hA hj (Nat.le_sub_of_add_le hjr) _
    (linearIndependent_petalPathVector hr hA rfl h0)
    (apply_chordCurve_petalPathVector hr hA rfl h0 (g + 1).succ_pos)
    (apply_arcCurve_petalPathVector hr hA rfl h0 (g + 1).succ_pos)]
  have hpos := one_le_petalMultiplicity_of_even (g := g) hj (Nat.le_sub_of_add_le hjr)
  refine hpos.trans ((le_of_eq ?_).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ fun i => if i = Fin.last g then ⟨j / 2, by omega⟩ else ⟨0, by omega⟩)))
  exact congrArg (petalMultiplicity _ · j) (funext fun i => by split_ifs <;> rfl)

/-- The only marked point is the base point. -/
theorem isPeripheralAt_base {γ : SimpleClosedCurve (𝓡 2) (puncturedOpens {base g})}
    {p : (({base g} : Finset (Surface g)) : Set (Surface g))}
    (h : γ.IsPeripheralAt (p : Surface g)) : γ.IsPeripheralAt (base g) := by
  rwa [Finset.mem_singleton.1 (Finset.mem_coe.1 p.2)] at h

/-- The operators of the standard surface with a point of the colour `n` act on the slice of this
colour in the state space of the next genus. -/
def sliceAction (hg : 0 < g) (n : suTwoColours (orderOf (A ^ 4))) :
    ColouredOperatorAlgebra (StandardCollar.orientation g) ℂ A (P := {base g}) (fun _ => n) →ₐ[ℂ]
      Module.End ℂ (petalSlice A g n) :=
  colouredSideAction (fun y _ => sideRepresentation_mem_petalSlice hg y) fun _ _ h _ =>
    sideRepresentation_flatLift_of_isPeripheralAt hg (isPeripheralAt_base h)

/-- The diffeomorphisms that fix the base point act on these operators. -/
def markedAut (n : suTwoColours (orderOf (A ^ 4))) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
        (({base g} : Finset (Surface g)) : Set _) →*
      (ColouredOperatorAlgebra (StandardCollar.orientation g) ℂ A (P := {base g}) (fun _ => n) ≃ₐ[ℂ]
        ColouredOperatorAlgebra (StandardCollar.orientation g) ℂ A (P := {base g}) (fun _ => n)) :=
  (colouredQuantumRepresentation (StandardCollar.orientation g) ℂ A fun _ => n).comp
    ((MappingClassGroup.mk _ _).codRestrict _ fun _ _ => rfl)

/-- An operator of the state space that follows a diffeomorphism on the slice, and is a product of
twists, follows it as an operator of the slice. -/
theorem restrict_mem_followers (hg : 0 < g) (hr : 2 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
    {n : suTwoColours (orderOf (A ^ 4))}
    {f : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set _)} {T : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])}
    (h : Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar _)
      (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
      (isOrientationPreserving_sideEmbedding hg) (petalSlice A g n) f T)
    (hT : T ∈ Submonoid.closure (besideTwists A g r)) :
    (f, T.restrict h.mapsTo) ∈ followers (markedAut n) (sliceAction hg n) := by
  refine ⟨?_, h.colouredSideAction_mul _ _ fun _ => rfl⟩
  obtain ⟨_, hm⟩ := exists_restrict_mem_closure (c := fun _ => n) hg hA hr
    (fun y _ => sideRepresentation_mem_petalSlice hg y) (fun _ _ h _ =>
      sideRepresentation_flatLift_of_isPeripheralAt hg (isPeripheralAt_base h)) hT
  exact Submonoid.closure_le (S := (CommMonoid.torsion ℂ).comap LinearMap.det).2
    (fun U hU => LinearMap.det.isOfFinOrder hU.1) hm

/-- A colour of the level. -/
theorem colour_add_two_le (hr : 0 < r) (hA : IsPrimitiveRoot A (4 * r))
    (n : suTwoColours (orderOf (A ^ 4))) : (n : ℕ) + 2 ≤ r := by
  have := Finset.mem_range.1 n.2
  have := (hA.pow (a := 4) (by omega) rfl).eq_orderOf
  omega

/-- The slice of an even colour has a finite basis that is diagonal for all operators which commute
with the action. -/
theorem exists_diagonalBasis (hg : 2 ≤ g) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
    {n : suTwoColours (orderOf (A ^ 4))} (hn : Even (n : ℕ)) :
    ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℂ (petalSlice A g n)), ∀ Z,
      (∀ x, Commute Z (sliceAction (two_pos.trans_le hg) n x)) →
        ∀ i, ∃ z : ℂ, Z (b i) = z • b i := by
  have h0 : -qInt (A ^ 2) 2 ≠ 0 := by
    rw [neg_ne_zero]
    exact_mod_cast qInt_sq_ne_zero hA (by omega) two_pos (by omega : 2 < r)
  have hframe := slicePetalModel_frame hg hn (colour_add_two_le (by omega) hA n) hr hA rfl h0
    (by rw [← neg_qInt_sq_two]; ring)
  obtain ⟨-, -, -, ⟨ι, hι, b, hb⟩, -⟩ := hframe
  refine ⟨ι, hι, b, fun Z hZ => hb Z fun κ hκ _ => ?_⟩
  have hg0 : 0 < g := two_pos.trans_le hg
  simpa using commute_restrict_aeval hg0 (fun y _ => sideRepresentation_mem_petalSlice hg0 y)
    (fun _ _ h _ => sideRepresentation_flatLift_of_isPeripheralAt hg0 (isPeripheralAt_base h)) hκ hZ
    Polynomial.X

/-- **The operator of a loop.**  Every element `γ` of the fundamental group of the standard surface
has an operator on the slice of an even colour that follows the diffeomorphisms pushing the base
point along `γ`, whose determinant is a root of unity, and whose trace is the dimension of the state
space times the normalised trace of the banded graph knot of `γ` in this colour. -/
theorem exists_sliceOperator (hg : 2 ≤ g) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
    {n : suTwoColours (orderOf (A ^ 4))} (hn : Even (n : ℕ))
    {γ : FundamentalGroup (Surface g) (base g)}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (Surface g × Circle)} (hL : IsGraphKnot (base g) γ L)
    {N : ClosedOrientedManifold 3} (e : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    {himm : ∀ x, Function.Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) e x)} {D : LinkDiagram}
    {S : Finset D.Component}
    (hD : N.IsLinkPresentedBy (L.map e.contMDiff e.injective himm) D S)
    (he : IsOrientationPreserving ((StandardCollar.orientation g).prod TQFT.circleOrientation)
      N.orientation e) {t : ℂ} (ht : D.IsNormalisedTrace S (n + 1) (2 * r) A t) :
    ∃ T : Module.End ℂ (petalSlice A g n), IsOfFinOrder (LinearMap.det T) ∧
      t = LinearMap.trace ℂ _ T / Module.finrank ℂ (bhmvStateSpace ℂ A [g]) ∧
      ∀ (f : markedDiffeomorphismGroup (StandardCollar.orientation g)
          (({base g} : Finset (Surface g)) : Set _)) (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g),
        IsPointPush (base g) γ φ → (∀ x, (f : Surface g ≃ₜ Surface g) x = φ x) →
          (f, T) ∈ followers (markedAut n) (sliceAction (two_pos.trans_le hg) n) := by
  have hg0 : 0 < g := two_pos.trans_le hg
  have hnr := colour_add_two_le (by omega) hA n
  have htwists := exists_petalTwists hg hn hr hA
  obtain ⟨D₀, hD₀, hDc, hDs, -⟩ := htwists
  have hletters := exists_upperLetters hg hn hnr hA
  obtain ⟨U₀, hUb, hU₀, hUc, -⟩ := hletters
  -- the element is the class of a word of letters
  let d : Fin g → markedDiffeomorphismGroup (StandardCollar.orientation g)
    (({base g} : Finset (Surface g)) : Set _) := fun m => arcTwistMarked g true m.isLt 1
  have hgen : Subgroup.closure (conjugateClass upperLetterClass d '' Set.univ) = ⊤ := by
    rw [Set.image_univ]
    exact closure_range_conjugateClass (fun _ _ => rfl) (.inl fun _ => rfl) (.inl rfl)
  have hword := exists_word_of_mem_closure (conjugateClass upperLetterClass d) Set.univ (γ := γ)
    (fun p _ => ⟨_, trivial, exists_conjugateClass_eq_inv (fun i => by simp [upperLetterClass]) p⟩)
    (hgen ▸ Subgroup.mem_top γ)
  obtain ⟨ps, -, rfl⟩ := hword
  have hband := fun p => isLetterBand_conjugateLetter hUb (fD := d) hDs p
  -- its operator, and the trace of this operator
  let U : Fin g → Bool → Module.End ℂ (petalSlice A g n) := fun i b =>
    (U₀ i b).restrict (hU₀ i b).mapsTo
  let T : Fin g → (Module.End ℂ (petalSlice A g n))ˣ := fun m =>
    ⟨(D₀ m).1.restrict (hD₀ m).1.mapsTo, (D₀ m)⁻¹.1.restrict (hD₀ m).2.mapsTo,
      LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun (D₀ m).mul_inv v.1),
      LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun (D₀ m).inv_mul v.1)⟩
  have hmem := prod_letterOperator_mem (S := followers (markedAut n) (sliceAction hg0 n))
    (u := upperLetterDiffeo hg) (d := d) (U := U) (D := T)
    (fun i b => restrict_mem_followers hg0 (by omega) hA (hU₀ i b) (hUc i b))
    (fun m => zpow_pair_mem (restrict_mem_followers hg0 (by omega) hA (hD₀ m).1 (hDc m).1)
      (restrict_mem_followers hg0 (by omega) hA (hD₀ m).2 (hDc m).2)) ps
  have htrace := exists_eq_mul_trace_letterOperator (j := n) hg0 e he hn _ ps
    (conjugateBand upperLetterBand d) (fun p _ => by
      obtain ⟨h, h', h'', h₃, -⟩ := hband p
      exact ⟨h, h', h'', h₃⟩) hL hD
  obtain ⟨k, hk⟩ := htrace
  have ht' := hk r hnr hr A hA U₀ D₀ (fun p _ => by
    obtain ⟨-, -, -, -, -, h⟩ := hband p
    exact h) U T (fun _ _ _ => rfl) (fun _ _ => rfl) t ht
  have hpush := exists_isPointPush_prod (conjugateLetter (upperLetterDiffeo hg) d) _ ps
    fun p _ => by
      obtain ⟨-, -, -, -, h, -⟩ := hband p
      exact h
  obtain ⟨ψ, hψ, hψ'⟩ := hpush
  have hfin : IsOfFinOrder ((A ^ k : ℂˣ) : ℂ) := Units.isOfFinOrder_val.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * r, by omega, hA.pow_eq_one⟩).zpow
  refine ⟨((A ^ k : ℂˣ) : ℂ) • (ps.map (letterOperator U T)).prod,
    (smul_mem_followers hmem rfl hfin).1, ?_, fun f φ hφ hf => smul_mem_followers hmem
      (congrArg (colouredQuantumRepresentation _ ℂ A _)
        (Subtype.ext (mk_eq_mk_of_isPointPush hψ hφ hψ' hf))) hfin⟩
  rw [ht', map_smul, smul_eq_mul,
    finrank_bhmvStateSpace_eq_sum_petalMultiplicity hr (IsPrimitiveRoot.coe_units_iff.2 hA)]

end Canon.QuantumRep
