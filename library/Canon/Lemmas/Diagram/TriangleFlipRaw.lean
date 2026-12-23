/-
The third Reidemeister move on the arcs alone: faces, connected pieces, Euler's count, flows.
-/
import Canon.Lemmas.Goeritz.Triangle
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Perm.CycleCount

/-!
# The third Reidemeister move, on the arcs alone

Moving a strand across a triangular face of a planar code `D` changes only the pairing of the
darts into arcs: the new pairing is `d ↦ τ (D.edge (τ⁻¹ d))`, where `τ = D.trianglePerm a b c`
exchanges the passages at the triangle.  This file shows that the new pairing is again the
pairing of a planar code, in forms in which the moved code occurs only through that pairing:

* `Diagram.PD.numCycles_eq_of_flip`: the new pairing cuts out as many faces as the old one;
* `Diagram.PD.sameCycle_sup_eq_of_flip`: the two pairings have the same connected pieces;
* `Diagram.PD.IsPlanar.euler_of_flip`: the count of Euler, for the orbits of the quarter turn,
  of the new pairing, of their product and of the two together;
* `Diagram.PD.IsPlanar.flows_coboundaries_of_flip`: every integer flow on the new pairing is the
  coboundary of a rational function on its faces.

No statement mentions a code built from the new pairing, so all of them can be used to build it.

The faces are counted through the dimension of the space of functions that are constant around
them: the substitution of darts `Goeritz.triPull` embeds the functions constant around the faces
of the given code into those of the flipped code, and the flip is an involution.
-/

open Module

namespace Goeritz

open Diagram CombinatorialMapB

/-- The dimension of the space of functions invariant under a permutation is the number of its
cycles. -/
theorem finrank_invSpace_eq_numCycles {H : Type*} [Fintype H] [DecidableEq H]
    (g : Equiv.Perm H) : finrank ℝ (invSpace ⇑g) = numCycles g := by
  have h : invSpace ⇑g = fixedFunctions ℝ ({g} : Set (Equiv.Perm H)) := by
    ext x
    constructor
    · intro hx g' hg' d
      rw [Set.mem_singleton_iff.1 hg']
      exact hx d
    · intro hx d
      exact hx g rfl d
  rw [h, finrank_fixedFunctions, ← numCycles_eq_numOrbits]

section Tri

variable {D : PD} {a b c : D.Dart}

/-- A function that is constant around the faces and vanishes after the substitution of darts at
a triangle is zero. -/
theorem eq_zero_of_comp_triPull_eq_zero (hτ : Function.Injective (triDart D a b c))
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) {x : D.Dart → ℝ}
    (hx : x ∈ invSpace fun d => D.rot (e d)) (h0 : x ∘ triPull D a b c = 0) : x = 0 := by
  have hval : ∀ v, x (triPull D a b c v) = 0 := fun v => congrFun h0 v
  have z0 : ∀ j : Fin 3, x (triDart D a b c (j, 0)) = 0 := by
    intro j
    have h := hval (triDart D a b c (j + 1, 1))
    rw [triPull_triDart hτ] at h
    have hk : ∀ j : Fin 3, triKappa (j + 1, 1) = (j, 0) := by decide
    rwa [hk] at h
  have z3 : ∀ j : Fin 3, x (triDart D a b c (j, 3)) = 0 := by
    intro j
    have h := hval (triDart D a b c (j + 1, 0))
    rw [triPull_triDart hτ] at h
    have hk : ∀ j : Fin 3, triKappa (j + 1, 0) = (j, 3) := by decide
    rwa [hk] at h
  have z01 : x (triDart D a b c (0, 1)) = 0 := by
    have h := hval (triDart D a b c (0, 3))
    rw [triPull_triDart hτ] at h
    exact h
  have step : ∀ j : Fin 3, x (triDart D a b c (j + 1, 1)) = x (triDart D a b c (j, 1)) :=
    fun j => apply_triDart_of_mem he h1 h2 h3 hx (j, 1) (Or.inr rfl)
  have z1 : ∀ j : Fin 3, x (triDart D a b c (j, 1)) = 0 := by
    have z11 : x (triDart D a b c (1, 1)) = 0 := (step 0).trans z01
    have z21 : x (triDart D a b c (2, 1)) = 0 := (step 1).trans z11
    intro j
    fin_cases j
    · exact z01
    · exact z11
    · exact z21
  have z2 : ∀ j : Fin 3, x (triDart D a b c (j, 2)) = 0 := by
    intro j
    have h := apply_triDart_of_mem he h1 h2 h3 hx (j + 1, 0) (Or.inl rfl)
    have hk : ∀ j : Fin 3, ((triEdge (j + 1, 0)).1, (triEdge (j + 1, 0)).2 + 1) = (j, 2) := by
      decide
    rw [hk] at h
    rw [h]
    exact z0 (j + 1)
  funext v
  by_cases hv : v ∈ Set.range (triDart D a b c)
  · obtain ⟨⟨j, m⟩, rfl⟩ := hv
    have h4 : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
    rcases h4 m with rfl | rfl | rfl | rfl
    · exact z0 j
    · exact z1 j
    · exact z2 j
    · exact z3 j
  · have h := hval v
    rwa [triPull_of_notMem hv] at h

/-- Flipping a triangle does not decrease the dimension of the space of functions that are
constant around the faces.  The faces are those cut out by an arbitrary pairing `e` of the
darts. -/
theorem finrank_invSpace_le_flip (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) :
    finrank ℝ (invSpace fun d => D.rot (e d)) ≤
      finrank ℝ (invSpace fun d =>
        D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))) := by
  have hτ := triDart_injective hab hbc hac
  let κ : (D.Dart → ℝ) →ₗ[ℝ] (D.Dart → ℝ) := LinearMap.funLeft ℝ ℝ (triPull D a b c)
  let f : (invSpace fun d => D.rot (e d)) →ₗ[ℝ] (invSpace fun d =>
      D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))) :=
    (κ.domRestrict _).codRestrict _ fun x => comp_triPull_mem_invSpace hτ he h1 h2 h3 x.2
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : (x : D.Dart → ℝ) ∘ triPull D a b c = 0 := congrArg Subtype.val hx
  exact Subtype.ext (eq_zero_of_comp_triPull_eq_zero hτ he h1 h2 h3 x.2 h0)

/-- Flipping a triangle does not change the dimension of the space of functions that are constant
around the faces.  The faces are those cut out by an arbitrary pairing `e` of the darts. -/
theorem finrank_invSpace_flip (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) :
    finrank ℝ (invSpace fun d =>
        D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))) =
      finrank ℝ (invSpace fun d => D.rot (e d)) := by
  have hτ := triDart_injective hab hbc hac
  have hle := finrank_invSpace_le_flip hab hbc hac he h1 h2 h3
  -- the flipped pairing and the triangle seen from the other side
  have he' : ∀ d, D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
      (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))))) = d := by
    intro d
    rw [Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
  have hr : ∀ j : Fin 3, D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
      (triDart D a b c (j, 3)))) = triDart D a b c (j + 1, 2) := by
    intro j
    have hin : (triSwap (j, 3)).2 = 0 ∨ (triSwap (j, 3)).2 = 1 := by
      revert j; decide
    rw [trianglePerm_symm_apply hτ, trianglePerm_triDart hτ, pair_triDart he h1 h2 h3 _ hin,
      trianglePerm_triDart hτ, triSwap_triEdge_triSwap]
  have e3 : ∀ d : D.Dart, D.rot (D.opp d) = (d.1, d.2 + 3) := by
    intro d
    have h : ∀ i : ZMod 4, i + 2 + 1 = i + 3 := by decide
    exact Prod.ext rfl (h d.2)
  have h1' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp a)))) =
      D.opp b := by
    rw [e3]
    exact hr 0
  have h2' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp b)))) =
      D.opp c := by
    rw [e3]
    exact hr 1
  have h3' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp c)))) =
      D.opp a := by
    rw [e3]
    exact hr 2
  have hle' := finrank_invSpace_le_flip (D := D) (a := D.opp a) (b := D.opp b) (c := D.opp c)
    (e := fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))
    hab hbc hac he' h1' h2' h3'
  have hfun : (fun d => D.rot (D.trianglePerm (D.opp a) (D.opp b) (D.opp c)
      (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
        ((D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d)))))) = fun d => D.rot (e d) := by
    funext d
    have hsymm : (D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d =
        D.trianglePerm a b c d := by
      rw [Equiv.symm_apply_eq, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
    rw [hsymm, Equiv.symm_apply_apply, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
  rw [hfun] at hle'
  exact le_antisymm hle' hle

/-- The darts at the three crossings of a triangle lie in one class of every equivalence relation
that contains the quarter turns and links the first crossing to the second and the second to the
third. -/
theorem rel_triDart {R : Setoid D.Dart} (hrot : ∀ v, R v (D.rot v))
    (h01 : ∃ m m', R (triDart D a b c (0, m)) (triDart D a b c (1, m')))
    (h12 : ∃ m m', R (triDart D a b c (1, m)) (triDart D a b c (2, m')))
    (p q : Fin 3 × ZMod 4) : R (triDart D a b c p) (triDart D a b c q) := by
  have same : ∀ (j : Fin 3) (m : ZMod 4), R (triDart D a b c (j, 0)) (triDart D a b c (j, m)) := by
    intro j m
    have s1 : R (triDart D a b c (j, 0)) (triDart D a b c (j, 1)) := by
      have h := hrot (triDart D a b c (j, 0))
      rwa [rot_triDart] at h
    have s2 : R (triDart D a b c (j, 1)) (triDart D a b c (j, 2)) := by
      have h := hrot (triDart D a b c (j, 1))
      rwa [rot_triDart] at h
    have s3 : R (triDart D a b c (j, 2)) (triDart D a b c (j, 3)) := by
      have h := hrot (triDart D a b c (j, 2))
      rwa [rot_triDart] at h
    have h4 : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
    rcases h4 m with rfl | rfl | rfl | rfl
    · exact R.refl _
    · exact s1
    · exact R.trans s1 s2
    · exact R.trans s1 (R.trans s2 s3)
  obtain ⟨m, m', hm⟩ := h01
  obtain ⟨n, n', hn⟩ := h12
  have l01 : R (triDart D a b c (0, 0)) (triDart D a b c (1, 0)) :=
    R.trans (same 0 m) (R.trans hm (R.symm (same 1 m')))
  have l12 : R (triDart D a b c (1, 0)) (triDart D a b c (2, 0)) :=
    R.trans (same 1 n) (R.trans hn (R.symm (same 2 n')))
  have base : ∀ p : Fin 3 × ZMod 4, R (triDart D a b c (0, 0)) (triDart D a b c p) := by
    rintro ⟨j, m⟩
    fin_cases j
    · exact same 0 m
    · exact R.trans l01 (same 1 m)
    · exact R.trans l01 (R.trans l12 (same 2 m))
  exact R.trans (R.symm (base p)) (base q)

/-- Under the hypotheses of `rel_triDart` every dart is equivalent to its image under the
exchange of passages at the triangle. -/
theorem rel_trianglePerm (hτ : Function.Injective (triDart D a b c)) {R : Setoid D.Dart}
    (hrot : ∀ v, R v (D.rot v))
    (h01 : ∃ m m', R (triDart D a b c (0, m)) (triDart D a b c (1, m')))
    (h12 : ∃ m m', R (triDart D a b c (1, m)) (triDart D a b c (2, m')))
    (v : D.Dart) : R v (D.trianglePerm a b c v) := by
  by_cases hv : v ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hv
    rw [trianglePerm_triDart hτ]
    exact rel_triDart hrot h01 h12 p (triSwap p)
  · rw [trianglePerm_of_notMem hv]

end Tri

end Goeritz

namespace Diagram

namespace PD

open CombinatorialMapB Goeritz

variable {D : PD} {a b c : D.Dart}

/-- Two permutations that act as the face permutations of a code and of the code with a strand
moved across a triangle have the same number of cycles. -/
theorem numCycles_eq_of_flip (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c) (h3 : D.edge (D.rot c) = a)
    (g g' : Equiv.Perm D.Dart) (hg : ∀ d, g d = D.rot (D.edge d))
    (hg' : ∀ d, g' d = D.rot (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))) :
    numCycles g' = numCycles g := by
  rw [← finrank_invSpace_eq_numCycles, ← finrank_invSpace_eq_numCycles]
  have e1 : (⇑g : D.Dart → D.Dart) = fun d => D.rot (D.edge d) := funext hg
  have e2 : (⇑g' : D.Dart → D.Dart) = fun d =>
      D.rot (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) := funext hg'
  rw [e1, e2]
  exact finrank_invSpace_flip hab hbc hac D.edge_edge h1 h2 h3

/-- Two pairs of permutations that act as the quarter turn and the arcs of a code and of the code
with a strand moved across a triangle have the same orbits. -/
theorem sameCycle_sup_eq_of_flip (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c) (h3 : D.edge (D.rot c) = a)
    (r g r' g' : Equiv.Perm D.Dart) (hr : ∀ d, r d = D.rot d) (hg : ∀ d, g d = D.edge d)
    (hr' : ∀ d, r' d = D.rot d)
    (hg' : ∀ d, g' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) :
    Equiv.Perm.SameCycle.setoid r' ⊔ Equiv.Perm.SameCycle.setoid g' =
      Equiv.Perm.SameCycle.setoid r ⊔ Equiv.Perm.SameCycle.setoid g := by
  have hτ := triDart_injective hab hbc hac
  set R : Setoid D.Dart := Equiv.Perm.SameCycle.setoid r ⊔ Equiv.Perm.SameCycle.setoid g
  set R' : Setoid D.Dart := Equiv.Perm.SameCycle.setoid r' ⊔ Equiv.Perm.SameCycle.setoid g'
  have step : ∀ (f : Equiv.Perm D.Dart) (v : D.Dart), Equiv.Perm.SameCycle.setoid f v (f v) :=
    fun f v => ⟨1, by rw [zpow_one]⟩
  have hrotR : ∀ v, R v (D.rot v) := fun v => by
    have h := (le_sup_left : Equiv.Perm.SameCycle.setoid r ≤ R) (step r v)
    rwa [hr] at h
  have hedgeR : ∀ v, R v (D.edge v) := fun v => by
    have h := (le_sup_right : Equiv.Perm.SameCycle.setoid g ≤ R) (step g v)
    rwa [hg] at h
  have hrotR' : ∀ v, R' v (D.rot v) := fun v => by
    have h := (le_sup_left : Equiv.Perm.SameCycle.setoid r' ≤ R') (step r' v)
    rwa [hr'] at h
  have hedgeR' : ∀ v, R' v (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm v))) :=
    fun v => by
      have h := (le_sup_right : Equiv.Perm.SameCycle.setoid g' ≤ R') (step g' v)
      rwa [hg'] at h
  -- the crossings of the triangle are linked in both codes
  have k01 : ∃ m m', R (triDart D a b c (0, m)) (triDart D a b c (1, m')) := by
    refine ⟨1, 0, ?_⟩
    have h := hedgeR (D.rot a)
    rw [h1] at h
    rw [triDart_one]
    exact h
  have k12 : ∃ m m', R (triDart D a b c (1, m)) (triDart D a b c (2, m')) := by
    refine ⟨1, 0, ?_⟩
    have h := hedgeR (D.rot b)
    rw [h2] at h
    rw [triDart_two]
    exact h
  have hflip : ∀ j : Fin 3, D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm
      (triDart D a b c (j, 3)))) = triDart D a b c (j + 1, 2) := by
    intro j
    have hin : ∀ j : Fin 3, (triSwap (j, 3)).2 = 0 ∨ (triSwap (j, 3)).2 = 1 := by decide
    rw [trianglePerm_symm_apply hτ, trianglePerm_triDart hτ,
      pair_triDart D.edge_edge h1 h2 h3 _ (hin j), trianglePerm_triDart hτ,
      triSwap_triEdge_triSwap]
  have k01' : ∃ m m', R' (triDart D a b c (0, m)) (triDart D a b c (1, m')) := by
    refine ⟨3, 2, ?_⟩
    have h := hedgeR' (triDart D a b c (0, 3))
    rwa [hflip 0] at h
  have k12' : ∃ m m', R' (triDart D a b c (1, m)) (triDart D a b c (2, m')) := by
    refine ⟨3, 2, ?_⟩
    have h := hedgeR' (triDart D a b c (1, 3))
    rwa [hflip 1] at h
  have hρ : ∀ v, R v (D.trianglePerm a b c v) := rel_trianglePerm hτ hrotR k01 k12
  have hρ' : ∀ v, R' v (D.trianglePerm a b c v) := rel_trianglePerm hτ hrotR' k01' k12'
  have hle : R' ≤ R := by
    refine sup_le ?_ ?_
    · refine Equiv.Perm.sameCycle_setoid_le_of_step _ R fun u => ?_
      rw [hr']
      exact hrotR u
    · refine Equiv.Perm.sameCycle_setoid_le_of_step _ R fun u => ?_
      rw [hg', trianglePerm_symm_apply hτ]
      exact R.trans (hρ u) (R.trans (hedgeR _) (hρ _))
  have hge : R ≤ R' := by
    refine sup_le ?_ ?_
    · refine Equiv.Perm.sameCycle_setoid_le_of_step _ R' fun u => ?_
      rw [hr]
      exact hrotR' u
    · refine Equiv.Perm.sameCycle_setoid_le_of_step _ R' fun u => ?_
      rw [hg]
      have h := hedgeR' (D.trianglePerm a b c u)
      rw [Equiv.symm_apply_apply] at h
      have h2 := hρ' (D.trianglePerm a b c (D.edge u))
      rw [trianglePerm_trianglePerm hτ] at h2
      exact R'.trans (hρ' u) (R'.trans h h2)
  exact le_antisymm hle hge

/-- **Euler's count after a triangle move.**  Let `a`, `b`, `c` be the corners of a triangular
face of a planar code `D`, at three different crossings, and let `e'` be a permutation of the darts
that acts as the pairing of the code with a strand moved across the triangle.  Then the orbits of
the quarter turn, of `e'`, of their product and of the two together satisfy
`V + F = E + 2 c`. -/
theorem IsPlanar.euler_of_flip (hD : D.IsPlanar) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c)
    (h3 : D.edge (D.rot c) = a) (e' : Equiv.Perm D.Dart)
    (he' : ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) :
    numOrbits ({D.rotPerm} : Set (Equiv.Perm D.Dart)) +
        numOrbits ({D.rotPerm * e'} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({e'} : Set (Equiv.Perm D.Dart)) +
        2 * numOrbits ({D.rotPerm, e'} : Set (Equiv.Perm D.Dart)) := by
  have inv : ∀ d, e' (e' d) = d := fun d => by
    rw [he', he', Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
  have ne : ∀ d, e' d ≠ d := fun d h => by
    rw [he'] at h
    exact D.edge_ne _ ((D.trianglePerm a b c).eq_symm_apply.mpr h)
  -- the same number of arcs
  have arcs : numOrbits ({e'} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
    have k1 := card_eq_two_mul_numOrbits inv ne
    have k2 := card_eq_two_mul_numOrbits (α := D.edgePerm) D.edge_edge D.edge_ne
    omega
  -- the same number of faces
  have faces : numOrbits ({D.rotPerm * e'} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.rotPerm * D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
    rw [← numCycles_eq_numOrbits, ← numCycles_eq_numOrbits]
    refine numCycles_eq_of_flip hab hbc hac h1 h2 h3 (D.rotPerm * D.edgePerm) (D.rotPerm * e')
      (fun d => rfl) fun d => ?_
    rw [Equiv.Perm.mul_apply, he']
    rfl
  -- the same connected pieces
  have pieces : numOrbits ({D.rotPerm, e'} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
    rw [numOrbits_pair, numOrbits_pair]
    exact congrArg (fun S : Setoid D.Dart => Nat.card (Quotient S))
      (sameCycle_sup_eq_of_flip hab hbc hac h1 h2 h3 D.rotPerm D.edgePerm D.rotPerm e'
        (fun d => rfl) (fun d => rfl) (fun d => rfl) he')
  rw [arcs, faces, pieces, numOrbits_rotPerm, numOrbits_edgePerm, numOrbits_rotPerm_edgePerm,
    ← numCycles_eq_numOrbits]
  have h' : D.numFaces = D.numCrossings + 2 * D.numPieces := hD
  unfold numFaces at h'
  omega

/-- **Flows after a triangle move.**  Let `a`, `b`, `c` be the corners of a triangular face of a
planar code `D`, at three different crossings.  Every integer function on the darts that changes
sign along the arcs of the code with a strand moved across the triangle, and whose four values at
each crossing add up to zero, is the difference across those arcs of a rational function that is
constant around the faces they cut out. -/
theorem IsPlanar.flows_coboundaries_of_flip (hD : D.IsPlanar) (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c)
    (h3 : D.edge (D.rot c) = a) (z : D.Dart → ℤ)
    (hz : ∀ d, z (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) = -z d)
    (hc : ∀ x, ∑ i : ZMod 4, z (x, i) = 0) :
    ∃ g : D.Dart → ℚ,
      (∀ d, g (D.rot (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))) = g d) ∧
        ∀ d, (z d : ℚ) =
          g d - g (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) := by
  have inv : Function.Involutive fun d : D.Dart =>
      D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) := fun d => by
    change D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm
      (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))))) = d
    rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
  obtain ⟨e', he'⟩ : ∃ e' : Equiv.Perm D.Dart,
      ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) :=
    ⟨inv.toPerm, fun d => congrFun (Function.Involutive.coe_toPerm inv) d⟩
  have inv' : ∀ d, e' (e' d) = d := fun d => by
    rw [he', he']
    exact inv d
  have ne : ∀ d, e' d ≠ d := fun d h => by
    rw [he'] at h
    exact D.edge_ne _ ((D.trianglePerm a b c).eq_symm_apply.mpr h)
  have hzz : ∀ d, ((z (e' d) : ℤ) : ℚ) = -(z d : ℚ) := fun d => by
    rw [he', hz d, Int.cast_neg]
  have hcyc : ∀ u : D.Dart → ℚ, (∀ d, u (D.rotPerm d) = u d) →
      ∑ d, u d * (z d : ℚ) = 0 := by
    intro u hu
    have hu' : ∀ (x : D.Crossing) (i : ZMod 4), u (x, i) = u (x, 0) := fun x i =>
      (eq_of_sameCycle (θ := D.rotPerm) (o := u) hu (D.sameCycle_rotPerm x i)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h2 : ∑ i : ZMod 4, u (x, i) * (z (x, i) : ℚ) =
        u (x, 0) * ∑ i : ZMod 4, (z (x, i) : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hu' x i]
    rw [h2, ← Int.cast_sum, hc x, Int.cast_zero, mul_zero]
  obtain ⟨g, hg1, hg2⟩ := exists_face_potential D.rotPerm e' inv' ne
    (hD.euler_of_flip hab hbc hac h1 h2 h3 e' he') (fun d => (z d : ℚ)) hzz hcyc
  refine ⟨g, fun d => ?_, fun d => ?_⟩
  · rw [← he']
    exact hg1 d
  · rw [← he']
    exact hg2 d

end PD

end Diagram
