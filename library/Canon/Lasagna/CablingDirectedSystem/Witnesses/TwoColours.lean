/-
The cabling directed systems of knots in the theory of two colours.
-/
import Canon.Lasagna.CablingDirectedSystem.Witnesses.Halves
import Canon.Lasagna.CablingDirectedSystem.Witnesses.ParallelBasis
import Canon.Lemmas.Lasagna.GradedColouringCables
import Canon.Models.StatementNotions.Shapes.DottedAnnuli

/-!
# Cabling directed systems in the theory of two colours

In the lasagna algebra of colourings by two colours a class of a cable is a function of the sets of
parallels with the second colour.  The permutations of the parallels that keep the directions
permute these sets, so this algebra has the bases of `Lasagna.ParallelBasis`.

## Main definitions and results

* `Lasagna.twoColourBasis`: the bases.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric StatementNotions FloerLinks FloerLinks.ColouringTheory

namespace Lasagna

section Copies

variable {ι F U V : Type*} [DecidableEq ι] [Field F] [AddCommGroup V] [Module F V]

/-- The elements of the basis of a direct sum. -/
theorem dfinsuppBasis_apply {η M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (b : ∀ i, Module.Basis (η i) F (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  classical
  show (DFinsupp.mapRange.linearEquiv fun i => (b i).repr).symm
    (sigmaFinsuppLequivDFinsupp F (Finsupp.single ⟨i, j⟩ 1)) = _
  have h : sigmaFinsuppLequivDFinsupp F (Finsupp.single (⟨i, j⟩ : Σ i, η i) (1 : F)) =
      DFinsupp.single i (Finsupp.single j 1) := sigmaFinsuppEquivDFinsupp_single _ _
  rw [h, LinearEquiv.symm_apply_eq]
  simp

/-- A basis of a direct sum of copies of one space, with the places shifted by `s`. -/
def copiesBasis [AddGroup ι] (b : Module.Basis U F V) (s : ι) :
    Module.Basis (U × ι) F (⨁ _ : ι, V) :=
  (DFinsupp.basis fun _ : ι => b).reindex ((Equiv.sigmaEquivProd ι U).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight s))))

theorem copiesBasis_apply [AddGroup ι] (b : Module.Basis U F V) (s : ι) (u : U × ι) :
    copiesBasis b s u = DirectSum.of (fun _ : ι => V) (u.2 + s) (b u.1) :=
  (Module.Basis.reindex_apply _ _ _).trans (dfinsuppBasis_apply (fun _ => b) (u.2 + s) u.1)

end Copies

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {N : ℕ}

/-- A colouring of the parallels by two colours, as the set of the parallels with the colour `-1`.
-/
def minusSet : (Strand k → ℤˣ) ≃ Finset (Strand k) where
  toFun χ := {a | χ a = -1}
  invFun u a := if a ∈ u then -1 else 1
  left_inv χ := funext fun a => by
    rcases Int.units_eq_one_or (χ a) with h | h <;> simp [h]
  right_inv u := by
    ext a
    by_cases h : a ∈ u <;> simp [h]

theorem mem_minusSet {χ : Strand k → ℤˣ} {a : Strand k} : a ∈ minusSet χ ↔ χ a = -1 := by
  simp [minusSet]

/-- All weights with the sum `1` occur in the maps of dotted annuli. -/
theorem exists_pairInsertion_gradedColourings {C R : Type} [Fintype C] [DecidableEq C] [CommRing R]
    (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) {x : C → R} (hx : ∑ y, x y = 1) :
    ∃ ψ, IsPairInsertion.InTheory (gradedColourings C R N) T (c := k) i ψ ∧ ∀ d v e, ψ d v e =
      if colours T e (Strand.born k i true) = colours T e (Strand.born k i false) then
        x (colours T e (Strand.born k i true)) *
          v ((colours T).symm fun a => colours T e (Strand.old i a)) else 0 := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
  obtain ⟨p₀, hp₀⟩ := isPreconnected_roundUnknot.2
  let y : (gradedColourings C R N).space roundUnknot (0, (N : ℤ) - 1) := fun c => x (c ⟨p₀, hp₀⟩)
  obtain ⟨ψ, hψ, h⟩ := IsPairInsertion.exists_inTheory (T := T) (c := k) (i := i)
    (A := gradedColourings C R N) (x := y) ⟨isDot_gradedColourings_iff.2 hx, hE⟩
  refine ⟨ψ, hψ, fun d v e => ?_⟩
  have hone : ShiftedTheory.AtMostOneOdd fun b : Option Unit =>
      b.elim ((0 : ℤ), (N : ℤ) - 1) fun _ => d := by
    rintro (_ | _) (_ | _) ha hb
    exacts [rfl, absurd ha (by simp), absurd hb (by simp), rfl]
  refine (congrFun (eq_of_of_copies_eq (h d v)).1 e).symm.trans ?_
  refine (congrFun ((colourSum_apply E _ _).trans (if_pos hone)) e).trans ?_
  exact stateSum_dottedAnnulus hE _ e

variable (T k) in
/-- The functions of colours that are `1` at one colouring and `0` elsewhere. -/
def colouringBasis :
    Module.Basis (Finset (Strand k)) ℚ (LocallyConstant (cable T k).carrier ℤˣ → ℚ) :=
  (Pi.basisFun ℚ (Finset (Strand k))).map
    (LinearEquiv.funCongrLeft ℚ ℚ ((colours T).trans minusSet))

theorem colouringBasis_apply (u : Finset (Strand k)) (e : LocallyConstant (cable T k).carrier ℤˣ) :
    colouringBasis T k u e = if minusSet (colours T e) = u then 1 else 0 := by
  classical
  simp [colouringBasis, LinearEquiv.funCongrLeft, Pi.single_apply]

/-- Permutations of parallels that keep the directions permute these functions. -/
theorem moveColours_colouringBasis (τ : CablePerm k) (u : Finset (Strand k)) :
    moveColours ℚ T (fun i => Equiv.sumCongr (τ i).1 (τ i).2) (colouringBasis T k u) =
      colouringBasis T k (u.map (Equiv.sigmaCongrRight fun i =>
        Equiv.sumCongr (τ i).1 (τ i).2).toEmbedding) := by
  funext e
  show ((TwoColours.backSign (colours T e) * TwoColours.backSign (TwoColours.move _ (colours T e)) :
    ℤˣ) : ℤ) • colouringBasis T k u ((colours T).symm (TwoColours.move _ (colours T e))) = _
  rw [TwoColours.move_keep, TwoColours.backSign_keep, Int.units_mul_self, Units.val_one, one_smul,
    colouringBasis_apply, colouringBasis_apply, Equiv.apply_symm_apply]
  refine if_congr ?_ rfl rfl
  rw [Finset.ext_iff, Finset.ext_iff, ← (Equiv.sigmaCongrRight fun i => Equiv.sumCongr (τ i).1
    (τ i).2).forall_congr_right (q := fun a => a ∈ minusSet (colours T e) ↔ _)]
  refine forall_congr' fun a => ?_
  rw [mem_minusSet, mem_minusSet, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rfl

/-- A dotted annulus that gives the new parallels the colour `1`. -/
theorem pairInsertion_colouringBasis {i : Fin m}
    {ψ : (LocallyConstant (cable T k).carrier ℤˣ → ℚ) →ₗ[ℚ]
      (LocallyConstant (cable T (addPair k i)).carrier ℤˣ → ℚ)}
    (h : ∀ v e, ψ v e =
      if colours T e (Strand.born k i true) = colours T e (Strand.born k i false) then
        (if colours T e (Strand.born k i true) = 1 then 1 else 0) *
          v ((colours T).symm fun a => colours T e (Strand.old i a)) else 0)
    (u : Finset (Strand k)) : ψ (colouringBasis T k u) =
      colouringBasis T (addPair k i) (u.map ⟨Strand.old i, Strand.old_injective⟩) := by
  funext e
  have key : minusSet (colours T e) = u.map ⟨Strand.old i, Strand.old_injective⟩ ↔
      (∀ b, colours T e (Strand.born k i b) = 1) ∧
        minusSet (fun a => colours T e (Strand.old i a)) = u := by
    constructor
    · intro h
      refine ⟨fun b => (Int.units_eq_one_or _).resolve_right fun hb => ?_, Finset.ext fun a => ?_⟩
      · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (h ▸ mem_minusSet.2 hb)
        exact Strand.old_ne_born a b ha
      · rw [mem_minusSet, ← mem_minusSet (χ := colours T e), h]
        exact Finset.mem_map' ⟨Strand.old i, Strand.old_injective⟩
    · rintro ⟨hb, rfl⟩
      ext a
      rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [mem_minusSet, ← mem_minusSet (χ := fun a => colours T e (Strand.old i a))]
        exact (Finset.mem_map' ⟨Strand.old i, Strand.old_injective⟩).symm
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · rw [mem_minusSet, hb] at h
          exact absurd h (by decide)
        · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
          exact Strand.old_ne_born a b ha
  rw [h, colouringBasis_apply, colouringBasis_apply, Equiv.apply_symm_apply]
  simp only [key, Bool.forall_bool]
  split_ifs <;> simp_all

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

variable (T) in
/-- **The bases of the theory of two colours** for the permutations that keep the directions. -/
def twoColourBasis : ParallelBasis (gradedColourings ℤˣ ℚ 2) T parabolicSubgroup (ℤ × ℤ)
    ((ℕ × ℕ) × (ℤ × ℤ)) where
  basis k := copiesBasis (colouringBasis T k) (0, ∑ i, ((k.1 i : ℤ) + k.2 i))
  degree k u := u.2 + (0, ∑ i, ((k.1 i : ℤ) + k.2 i))
  exists_of k u := ⟨colouringBasis T k u.1, copiesBasis_apply _ _ u⟩
  lmap_basis k σ hσ f hf u := by
    choose τ hτ using fun i => hσ i (Set.mem_univ i)
    obtain rfl : σ = fun i => Equiv.sumCongr (τ i).1 (τ i).2 := funext fun i => (hτ i).symm
    refine (congrArg (DirectSum.lmap f) (copiesBasis_apply _ _ u)).trans ?_
    refine (DirectSum.lmap_lof f _ _).trans (Eq.trans ?_ (copiesBasis_apply _ _ _).symm)
    refine congrArg (DirectSum.of
      (fun _ : ℤ × ℤ => LocallyConstant (cable T k).carrier ℤˣ → ℚ) _) ?_
    rw [gradedColourings_permutation hf]
    exact moveColours_colouringBasis τ u.1
  orbit k u := (((halves u.1).1.card, (halves u.1).2.card), u.2)
  orbit_eq_iff k u u' := by
    obtain ⟨u, p⟩ := u
    obtain ⟨u', p'⟩ := u'
    rw [Prod.mk.injEq, exists_mem_parabolicSubgroup_iff]
    exact ⟨fun ⟨⟨σ, hσ, h⟩, hp⟩ => ⟨σ, hσ, Prod.ext h hp⟩, fun ⟨σ, hσ, h⟩ =>
      ⟨⟨σ, hσ, congrArg Prod.fst h⟩, show p = p' from congrArg Prod.snd h⟩⟩
  orbit_map k i u := congrArg (·, u.2) (card_halves_map_old i u.1)

variable (T) in
/-- There are dotted annuli that extend the sets. -/
theorem exists_isExtension_twoColourBasis (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (i : Fin 1) :
    ∃ ψ, IsPairInsertion.InTheory (gradedColourings ℤˣ ℚ 2) T (c := k) i ψ ∧
      (twoColourBasis T).IsExtension i ψ := by
  obtain ⟨ψ, hψ, h⟩ := exists_pairInsertion_gradedColourings (N := 2) T k i
    (x := fun y : ℤˣ => if y = 1 then (1 : ℚ) else 0) (by simp)
  refine ⟨ψ, hψ, fun u d v hv => ?_⟩
  obtain ⟨rfl, hd⟩ := eq_of_of_copies_eq ((copiesBasis_apply _ _ u).symm.trans hv)
  obtain rfl := hd ((colouringBasis T k).ne_zero u.1)
  refine Eq.trans ?_ (copiesBasis_apply _ _ _).symm
  exact congrArg₂ (fun d v => DirectSum.of (fun _ : ℤ × ℤ =>
      LocallyConstant (cable T (addPair k i)).carrier ℤˣ → ℚ) d v)
    (degree_addPair u.2 (⟨k, fun _ => rfl⟩ : Multiplicity fun i => (k.1 i : ℤ) - k.2 i) i)
    (pairInsertion_colouringBasis (h _) u.1)

/-- The sum of the values of a class is the sum of its coordinates. -/
theorem colourTotal_eq {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (d : ℤ × ℤ)
    (v : (gradedColourings ℤˣ ℚ 2).space (cable T k) d) :
    colourTotal ℚ T k ℤˣ v =
      Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) ((twoColourBasis T).total k
        (DirectSum.of (fun d => (gradedColourings ℤˣ ℚ 2).space (cable T k) d) d v)) := by
  refine LinearMap.congr_fun (f := colourTotal ℚ T k ℤˣ)
    (g := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) ∘ₗ (twoColourBasis T).total k ∘ₗ
      DirectSum.lof ℚ (ℤ × ℤ) (fun d => (gradedColourings ℤˣ ℚ 2).space (cable T k) d) d)
    ((colouringBasis T k).ext fun u => ?_) v
  have h : DirectSum.lof ℚ (ℤ × ℤ) (fun d => (gradedColourings ℤˣ ℚ 2).space (cable T k) d) d
      (colouringBasis T k u) =
        (twoColourBasis T).basis k (u, d - (0, ∑ i, ((k.1 i : ℤ) + k.2 i))) := by
    refine Eq.trans ?_ (copiesBasis_apply _ _ _).symm
    rw [sub_add_cancel]
    rfl
  refine Eq.trans ?_ (congrArg (Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)))
    ((congrArg ((twoColourBasis T).total k) h).trans ((twoColourBasis T).total_basis _))).symm
  rw [colourTotal_apply, Finsupp.linearCombination_single, one_smul]
  simp [colouringBasis_apply, ← Equiv.eq_symm_apply]

end Lasagna

end
