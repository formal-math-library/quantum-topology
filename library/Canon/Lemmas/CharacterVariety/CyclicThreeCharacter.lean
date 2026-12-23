/-
The curve of characters of the diagonal representations `t ↦ diag(u, u⁻¹, 1)` of the infinite
cyclic group in `SL₃(ℂ)`.
-/
import Canon.Lemmas.CharacterVariety.CyclicThree

/-!
# A curve of characters of the infinite cyclic group in `SL₃(ℂ)`

The characters of the representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic group
`Multiplicative ℤ`, with generator `t = Multiplicative.ofAdd 1`, form an irreducible curve in
the set of characters of its representations in `SL₃(ℂ)`.  A character `χ` of this curve is
determined by the complex number `χ t = u + u⁻¹ + 1`, which is arbitrary, and the regular
functions restrict to the polynomials in the coordinate `χ ↦ χ t` on it.

## Main statements

* `CharacterVariety.CyclicThree.characterSL_diag`: the character of `diag u`.
* `CharacterVariety.CyclicThree.exists_polynomial_characterSL_diag`: every value of the
  character of `diag u` is a polynomial in `u + u⁻¹ + 1`.
* `CharacterVariety.CyclicThree.exists_polynomial`: regular functions are polynomials in the
  coordinate on the set of these characters.
* `CharacterVariety.CyclicThree.isClosed_charSet`: the set of these characters is Zariski
  closed.
* `CharacterVariety.CyclicThree.curve`: these characters as an irreducible curve.
* `CharacterVariety.CyclicThree.closure_characterMapSL_image_diagCurve`: the character map
  sends the curve of representations onto the curve of characters.
-/

namespace CharacterVariety.CyclicThree

open Polynomial AlgebraicSet Topology Matrix

/-- The character of `t ↦ diag(u, u⁻¹, 1)` takes the value `u ^ n + u ^ (-n) + 1` at the
`n`-th power of the generator. -/
theorem characterSL_diag (u : ℂˣ) (g : Multiplicative ℤ) :
    characterSL (diag u) g = ((u ^ Multiplicative.toAdd g : ℂˣ) : ℂ) +
      (((u ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ) + 1 := by
  rw [characterSL, coe_diag, Matrix.trace_diagonal, Fin.sum_univ_three]
  rfl

/-- The character of `t ↦ diag(u, u⁻¹, 1)` takes the value `u + u⁻¹ + 1` at the generator. -/
theorem characterSL_diag_ofAdd_one (u : ℂˣ) :
    characterSL (diag u) (Multiplicative.ofAdd 1) = (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) + 1 := by
  rw [characterSL_diag, toAdd_ofAdd, zpow_one]

/-- The character of `t ↦ diag(u, u⁻¹, 1)` in `SL₃(ℂ)` is the character of `t ↦ diag(u, u⁻¹)`
in `SL₂(ℂ)` plus one. -/
theorem characterSL_diag_eq_character_add_one (u : ℂˣ) (g : Multiplicative ℤ) :
    characterSL (diag u) g = character (Cyclic.diag u) g + 1 := by
  rw [characterSL_diag, character, Cyclic.coe_diag, Matrix.trace_fin_two]
  rfl

/-- Every value of the character of `t ↦ diag(u, u⁻¹, 1)` is a polynomial in its value
`u + u⁻¹ + 1` at the generator. -/
theorem exists_polynomial_characterSL_diag (g : Multiplicative ℤ) :
    ∃ p : ℂ[X], ∀ u : ℂˣ,
      characterSL (diag u) g = p.eval ((u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) + 1) := by
  obtain ⟨p, hp⟩ := Cyclic.exists_polynomial_traceFunction g
  refine ⟨p.comp (X - C 1) + C 1, fun u => ?_⟩
  have h := hp (characterMapB (Cyclic.diag u))
  have h1 : traceFunction g (characterMapB (Cyclic.diag u)) = character (Cyclic.diag u) g := rfl
  have h2 : (characterMapB (Cyclic.diag u)).1 (Multiplicative.ofAdd 1) =
      (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) := Cyclic.character_diag u
  rw [h1, h2] at h
  rw [characterSL_diag_eq_character_add_one, h]
  simp

/-- The set of the characters of the representations `t ↦ diag(u, u⁻¹, 1)`. -/
def charSet : Set (characterSetSL 3 (Multiplicative ℤ)) :=
  characterMapSL '' diagSet

/-- A character lies in `charSet` exactly when it is the character of some
`t ↦ diag(u, u⁻¹, 1)`. -/
theorem mem_charSet_iff (χ : characterSetSL 3 (Multiplicative ℤ)) :
    χ ∈ charSet ↔ ∃ u : ℂˣ, characterMapSL (diag u) = χ := by
  rw [charSet, diagSet, ← Set.range_comp, Set.mem_range]
  rfl

/-- A character lies in `charSet` exactly when, for some nonzero `u`, it takes the value
`u ^ n + u ^ (-n) + 1` at the `n`-th power of the generator, for every integer `n`. -/
theorem mem_charSet_iff_forall (χ : characterSetSL 3 (Multiplicative ℤ)) :
    χ ∈ charSet ↔ ∃ u : ℂˣ, ∀ g : Multiplicative ℤ,
      χ.1 g = ((u ^ Multiplicative.toAdd g : ℂˣ) : ℂ) +
        (((u ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ) + 1 := by
  rw [mem_charSet_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, characterSL_diag u⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Subtype.ext (funext fun g => (characterSL_diag u g).trans (hu g).symm)⟩

/-- The coordinate function: the trace function of the generator, as a regular function on the
set of characters of the representations of the infinite cyclic group in `SL₃(ℂ)`. -/
def coordinate : characterCoordinateRingSL 3 (Multiplicative ℤ) :=
  traceRegularSL (Multiplicative.ofAdd 1)

/-- The regular function attached to a polynomial `p` in the coordinate sends a character `χ`
to the value of `p` at `χ t`, where `t` is the generator. -/
theorem aeval_coordinate_apply (p : ℂ[X]) (χ : characterSetSL 3 (Multiplicative ℤ)) :
    (aeval coordinate p : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ =
      p.eval (χ.1 (Multiplicative.ofAdd 1)) := by
  have h := aeval_algHom_apply
    ((Pi.evalAlgHom ℂ (fun _ : characterSetSL 3 (Multiplicative ℤ) => ℂ) χ).comp
      (characterCoordinateRingSL 3 (Multiplicative ℤ)).val) coordinate p
  rw [coe_aeval_eq_eval] at h
  exact h.symm

/-- Every complex number is the value at the generator of the character of some
`t ↦ diag(u, u⁻¹, 1)`. -/
theorem exists_characterSL_diag_eq (c : ℂ) :
    ∃ u : ℂˣ, characterSL (diag u) (Multiplicative.ofAdd 1) = c := by
  obtain ⟨u, hu⟩ := Cyclic.exists_units_add_inv (c - 1)
  exact ⟨u, by rw [characterSL_diag_ofAdd_one, hu]; ring⟩

/-- Every value of a character in `charSet` is a polynomial in its value at the generator. -/
theorem exists_polynomial_apply (g : Multiplicative ℤ) :
    ∃ p : ℂ[X], ∀ χ ∈ charSet, χ.1 g = p.eval (χ.1 (Multiplicative.ofAdd 1)) := by
  obtain ⟨p, hp⟩ := exists_polynomial_characterSL_diag g
  refine ⟨p, fun χ hχ => ?_⟩
  obtain ⟨u, rfl⟩ := (mem_charSet_iff χ).1 hχ
  exact (hp u).trans (by rw [← characterSL_diag_ofAdd_one]; rfl)

/-- A character in `charSet` is determined by its value at the generator. -/
theorem eq_of_apply_ofAdd_one_eq {χ ψ : characterSetSL 3 (Multiplicative ℤ)}
    (hχ : χ ∈ charSet) (hψ : ψ ∈ charSet)
    (h : χ.1 (Multiplicative.ofAdd 1) = ψ.1 (Multiplicative.ofAdd 1)) : χ = ψ := by
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨p, hp⟩ := exists_polynomial_apply g
  rw [hp χ hχ, hp ψ hψ, h]

/-- Every regular function on the set of characters of the representations of the infinite
cyclic group in `SL₃(ℂ)` is, on `charSet`, a polynomial in the coordinate function. -/
theorem exists_polynomial (f : characterCoordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ p : ℂ[X], ∀ χ ∈ charSet, (f : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ =
      p.eval (χ.1 (Multiplicative.ofAdd 1)) := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    exact exists_polynomial_apply g
  | algebraMap r => exact ⟨C r, fun χ _ => by simp⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p + q, fun χ hχ => by
      rw [eval_add, ← hp χ hχ, ← hq χ hχ]
      rfl⟩
  | mul f g hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p * q, fun χ hχ => by
      rw [eval_mul, ← hp χ hχ, ← hq χ hχ]
      rfl⟩

/-- Every regular function agrees on `charSet` with a polynomial in the coordinate function. -/
theorem exists_sub_aeval_coordinate_mem (f : characterCoordinateRingSL 3 (Multiplicative ℤ)) :
    ∃ p : ℂ[X], f - aeval coordinate p ∈
      vanishingIdeal (characterCoordinateRingSL 3 (Multiplicative ℤ)) charSet := by
  obtain ⟨p, hp⟩ := exists_polynomial f
  refine ⟨p, fun χ hχ => ?_⟩
  rw [AddSubgroupClass.coe_sub, Pi.sub_apply, aeval_coordinate_apply, hp χ hχ, sub_self]

/-- The set of the characters of the representations `t ↦ diag(u, u⁻¹, 1)` is Zariski closed:
it is cut out by the relations expressing the trace functions as polynomials in the trace
function of the generator. -/
theorem isClosed_charSet :
    IsClosed[zariskiTopology (characterCoordinateRingSL 3 (Multiplicative ℤ))] charSet := by
  rw [isClosed_iff]
  refine ⟨vanishingIdeal (characterCoordinateRingSL 3 (Multiplicative ℤ)) charSet,
    Set.Subset.antisymm (subset_zeroLocus_vanishingIdeal _ _) fun χ hχ => ?_⟩
  obtain ⟨u, hu⟩ := exists_characterSL_diag_eq (χ.1 (Multiplicative.ofAdd 1))
  rw [mem_charSet_iff]
  refine ⟨u, Subtype.ext (funext fun g => ?_)⟩
  obtain ⟨p, hp⟩ := exists_sub_aeval_coordinate_mem (traceRegularSL g)
  have h1 := hχ _ hp
  have h2 := hp (characterMapSL (diag u)) ((mem_charSet_iff _).2 ⟨u, rfl⟩)
  rw [AddSubgroupClass.coe_sub, Pi.sub_apply, aeval_coordinate_apply, sub_eq_zero] at h1 h2
  have h3 : (characterMapSL (diag u)).1 (Multiplicative.ofAdd 1) =
      χ.1 (Multiplicative.ofAdd 1) := hu
  rw [h3, ← h1] at h2
  exact h2

/-- A regular function that does not vanish on all of `charSet` has finitely many zeros
in it. -/
theorem finite_charSet_inter_zeroLocus (f : characterCoordinateRingSL 3 (Multiplicative ℤ))
    (hf : f ∉ vanishingIdeal (characterCoordinateRingSL 3 (Multiplicative ℤ)) charSet) :
    (charSet ∩ zeroLocus (characterCoordinateRingSL 3 (Multiplicative ℤ)) {f}).Finite := by
  obtain ⟨p, hp⟩ := exists_polynomial f
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hf fun χ hχ => by rw [hp χ hχ, eval_zero]
  have hroots : {c : ℂ | p.IsRoot c}.Finite := by
    have : {c : ℂ | p.IsRoot c} = (p.roots.toFinset : Set ℂ) := by
      ext c
      simp [hp0]
    rw [this]
    exact Finset.finite_toSet _
  refine Set.Finite.of_injOn (f := fun χ : characterSetSL 3 (Multiplicative ℤ) =>
    χ.1 (Multiplicative.ofAdd 1)) ?_ ?_ hroots
  · rintro χ ⟨hχ, hz⟩
    have h0 : (f : _ → ℂ) χ = 0 := hz f (Set.mem_singleton _)
    rw [hp χ hχ] at h0
    exact h0
  · rintro χ ⟨hχ, -⟩ ψ ⟨hψ, -⟩ h
    exact eq_of_apply_ofAdd_one_eq hχ hψ h

/-- There are infinitely many characters of representations `t ↦ diag(u, u⁻¹, 1)`. -/
theorem infinite_charSet : charSet.Infinite := by
  have h : ∀ c : ℂ, ∃ χ ∈ charSet, χ.1 (Multiplicative.ofAdd 1) = c := fun c => by
    obtain ⟨u, hu⟩ := exists_characterSL_diag_eq c
    exact ⟨characterMapSL (diag u), (mem_charSet_iff _).2 ⟨u, rfl⟩, hu⟩
  choose F hF hF' using h
  refine Set.infinite_of_injective_forall_mem (f := F) (fun c d hcd => ?_) hF
  rw [← hF' c, ← hF' d, hcd]

/-- The coordinate ring of `charSet` is generated by the coordinate function, so it is a
finitely generated algebra. -/
theorem finiteType_charSet :
    Algebra.FiniteType ℂ (characterCoordinateRingSL 3 (Multiplicative ℤ) ⧸
      vanishingIdeal (characterCoordinateRingSL 3 (Multiplicative ℤ)) charSet) := by
  refine Algebra.FiniteType.of_surjective
    ((Ideal.Quotient.mkₐ ℂ _).comp (aeval coordinate : ℂ[X] →ₐ[ℂ] _)) fun z => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p, hp⟩ := exists_sub_aeval_coordinate_mem f
  exact ⟨p, ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hp).symm⟩

/-- The points of `charSet` are the `ℂ`-points of its coordinate ring. -/
theorem existsUnique_eval_charSet (φ : characterCoordinateRingSL 3 (Multiplicative ℤ) →ₐ[ℂ] ℂ)
    (hφ : ∀ f ∈ vanishingIdeal (characterCoordinateRingSL 3 (Multiplicative ℤ)) charSet,
      φ f = 0) :
    ∃! χ, χ ∈ charSet ∧ ∀ f : characterCoordinateRingSL 3 (Multiplicative ℤ),
      φ f = (f : characterSetSL 3 (Multiplicative ℤ) → ℂ) χ := by
  obtain ⟨u, hu⟩ := exists_characterSL_diag_eq (φ coordinate)
  have hmem : characterMapSL (diag u) ∈ charSet := (mem_charSet_iff _).2 ⟨u, rfl⟩
  have key : ∀ f : characterCoordinateRingSL 3 (Multiplicative ℤ),
      φ f = (f : characterSetSL 3 (Multiplicative ℤ) → ℂ) (characterMapSL (diag u)) := by
    intro f
    obtain ⟨p, hp⟩ := exists_sub_aeval_coordinate_mem f
    have h1 := hφ _ hp
    have h2 := hp _ hmem
    rw [map_sub, sub_eq_zero] at h1
    rw [AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero, aeval_coordinate_apply] at h2
    rw [h1, h2, ← aeval_algHom_apply, coe_aeval_eq_eval, ← hu]
    rfl
  refine ⟨_, ⟨hmem, key⟩, fun ψ hψ => ?_⟩
  exact characterCoordinateRingSL.eq_of_forall_apply_eq _ _ fun f => by rw [← hψ.2 f, key f]

/-- The characters of the representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic group,
as an irreducible curve in the set of characters of its representations in `SL₃(ℂ)`. -/
noncomputable def curve : Curve (characterCoordinateRingSL 3 (Multiplicative ℤ)) where
  carrier := charSet
  isClosed := isClosed_charSet
  isIrreducible := isIrreducible_of_infinite _ infinite_charSet finite_charSet_inter_zeroLocus
  dim_eq_one := dim_eq_one_of_infinite _ infinite_charSet finite_charSet_inter_zeroLocus
    fun χ _ => characterCoordinateRingSL.isClosed_singleton χ
  finiteType := finiteType_charSet
  existsUnique_eval := existsUnique_eval_charSet

/-- The image of the curve of representations `t ↦ diag(u, u⁻¹, 1)` under the character map
is Zariski dense in the curve of their characters (it is all of it). -/
theorem closure_characterMapSL_image_diagCurve :
    @closure _ (zariskiTopology (characterCoordinateRingSL 3 (Multiplicative ℤ)))
      (characterMapSL '' diagCurve.carrier) = curve.carrier :=
  @IsClosed.closure_eq _ (zariskiTopology _) _ isClosed_charSet

end CharacterVariety.CyclicThree
