/-
Tests of mixed crossing changes and of the splitting number.
-/
import Canon.Knot.SplittingNumber
import Canon.Diagram.FoxColouring.Sanity
import Canon.Diagram.Linking.Sanity
import Canon.Diagram.MixedCrossing.Sanity
import Canon.Diagram.NumberedDiagram.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Knot.SplitUnionOfKnots.Sanity
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.LayeredCrossingChange
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Knot.EquivalentColourings
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SplitBallsDiagram

/-!
# Tests of the splitting number

A change of a crossing between two components is symmetric, changes the total linking number by
one and does not exist for knots; the splitting number is finite, depends only on the isotopy
class, is zero exactly for split unions of the components, lies between the sum of the linking
numbers of all pairs and what any numbered diagram needs to become layered, is one for the Hopf
link and two for the Whitehead link, whose linking number is zero.
-/

namespace Knot

namespace SplittingNumberSanity

open scoped Manifold
open Metric Diagram

variable {n : ℕ}

/-! ### Crossing changes between two components -/

/-- A change of a crossing between two components can be undone by another one. -/
theorem isMixedCrossingChange_symm
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.IsMixedCrossingChange K') : K'.IsMixedCrossingChange K := by
  obtain ⟨D, o, c, hc, hD, hD'⟩ := h
  have key := congrArg (fun x : Σ D : PD, D.Orientation => x.1.IsDiagramOfSphere x.2 K)
    (PD.crossingChange_crossingChange D o c)
  refine ⟨D.crossingChange c, o.crossingChange c, c, ?_, hD', key.mpr hD⟩
  exact (PD.MixedCrossingSanity.isMixedCrossing_iff (D.crossingChange c) c).2
    ((PD.MixedCrossingSanity.isMixedCrossing_iff D c).1 hc)

/-- Changes of crossings pass to isotopic links. -/
theorem isMixedCrossingChange_congr
    {K K' L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hK : K.IsotopicB L)
    (hK' : K'.IsotopicB L') : K.IsMixedCrossingChange K' ↔ L.IsMixedCrossingChange L' :=
  ⟨fun ⟨D, o, c, hc, hD, hD'⟩ => ⟨D, o, c, hc, hD.of_isotopic hK, hD'.of_isotopic hK'⟩,
    fun ⟨D, o, c, hc, hD, hD'⟩ =>
      ⟨D, o, c, hc, hD.of_isotopic hK.symm, hD'.of_isotopic hK'.symm⟩⟩

/-- A knot has no crossing between different components to change. -/
theorem not_isMixedCrossingChange_knot
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ K.IsMixedCrossingChange K' := by
  rintro ⟨D, o, c, hc, ⟨L, -, P, ⟨comp, par, hm⟩, -⟩, -⟩
  obtain ⟨e, -⟩ := hm.exists_componentEquiv
  exact hc (e.injective (Subsingleton.elim _ _))

/-- A change of a crossing between two components changes the total linking number by one. -/
theorem totalLinkingNumber_of_isMixedCrossingChange
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.toSphere.IsMixedCrossingChange L'.toSphere) :
    L'.totalLinkingNumber = L.totalLinkingNumber + 1 ∨
      L'.totalLinkingNumber = L.totalLinkingNumber - 1 := by
  classical
  obtain ⟨D, o, c, hc, hD, hD'⟩ := h
  have h₁ := (PD.isDiagramOfSphere_toSphere_iff.1 hD).sum_sign_mixed_eq
  have h₂ := (PD.isDiagramOfSphere_toSphere_iff.1 hD').sum_sign_mixed_eq
  have hne : ¬ StateCircles.circleSetoid D.edge D.opp (c, 0) (c, 1) := fun hr =>
    (PD.MixedCrossingSanity.isMixedCrossing_iff D c).1 hc
      (congrArg Sum.inl (Quotient.sound hr))
  have hsign : ∀ v : D.Crossing, (D.crossingChange c).sign (o.crossingChange c) v =
      if v = c then -D.sign o v else D.sign o v := by
    intro v
    have key : ∀ p q : Bool, (if (p != !q) = true then (1 : ℤ) else -1)
        = -(if (p != q) = true then (1 : ℤ) else -1) := by decide
    have ho : (D.crossingChange c).oddOver v = if v = c then !D.oddOver v else D.oddOver v := rfl
    unfold PD.sign
    rw [ho]
    by_cases hv : v = c
    · rw [if_pos hv, if_pos hv]
      exact key _ _
    · rw [if_neg hv, if_neg hv]
      rfl
  have hsub : 2 * L'.totalLinkingNumber = 2 * L.totalLinkingNumber - 2 * D.sign o c := by
    rw [← h₁, ← h₂, eq_sub_iff_add_eq]
    have h3 : ∀ v : D.Crossing,
        (if StateCircles.circleSetoid D.edge D.opp (v, 0) (v, 1) then (0 : ℤ)
          else D.sign o v) =
        (if StateCircles.circleSetoid D.edge D.opp (v, 0) (v, 1) then (0 : ℤ)
          else (D.crossingChange c).sign (o.crossingChange c) v) +
          if v = c then 2 * D.sign o c else 0 := by
      intro v
      rw [hsign]
      by_cases hv : v = c
      · subst hv
        rw [if_neg hne, if_neg hne, if_pos rfl, if_pos rfl]
        ring
      · simp [hv]
    rw [Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ c fun _ => 2 * D.sign o c, if_pos (Finset.mem_univ c)]
    rfl
  have hs : D.sign o c = 1 ∨ D.sign o c = -1 := by
    unfold PD.sign
    split <;> simp
  omega

/-- The unchanged link is never the result of such a change. -/
theorem not_isMixedCrossingChange_self
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ¬ K.IsMixedCrossingChange K := by
  intro h
  obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
  have h' := totalLinkingNumber_of_isMixedCrossingChange
    ((isMixedCrossingChange_congr hL hL).1 h)
  omega

/-! ### The splitting number -/

/-- A sequence of `b` changes that ends at a split union of the components bounds the splitting
number by `b`. -/
theorem splittingNumber_le {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {b : ℕ}
    (f : Fin (b + 1) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (h₀ : f 0 = K)
    (hf : ∀ i : Fin b, (f i.castSucc).IsMixedCrossingChange (f i.succ))
    (σ : Equiv.Perm (Fin n))
    (hs : (f (Fin.last b)).IsSplitUnionOfKnots fun i => K.component (σ i)) :
    K.splittingNumber ≤ (b : ℕ∞) :=
  iInf₂_le (f := fun (b : ℕ) _ => (b : ℕ∞)) b ⟨f, h₀, hf, σ, hs⟩

/-- The splitting number vanishes exactly for split unions of the components. -/
theorem splittingNumber_eq_zero_iff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.splittingNumber = 0 ↔
      ∃ σ : Equiv.Perm (Fin n), K.IsSplitUnionOfKnots fun i => K.component (σ i) := by
  constructor
  · intro h
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ K.splittingNumber := by
      refine le_iInf₂ fun b hb => ?_
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · obtain ⟨f, h₀, -, σ, hs⟩ := hb
        exact absurd ⟨σ, h₀ ▸ hs⟩ hne
      · exact_mod_cast hb0
    rw [h] at h1
    exact absurd h1 (by simp)
  · rintro ⟨σ, hs⟩
    exact nonpos_iff_eq_zero.1
      (splittingNumber_le (b := 0) (fun _ => K) rfl (fun i => i.elim0) σ hs)

/-- Every link has a finite splitting number. -/
theorem splittingNumber_ne_top (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.splittingNumber ≠ ⊤ := by
  obtain ⟨P, o, e, hP⟩ := PD.exists_numbered_marking K
  obtain ⟨b, f, h₀, hf, L, p, r, hlast, hd, hL⟩ :=
    PD.exists_mixed_crossingChange_sequence hP
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top b)
    (splittingNumber_le f h₀ hf 1 ⟨L, p, r, hlast, hd, hL⟩)

/-- Isotopic links have the same splitting number. -/
theorem splittingNumber_eq_of_isotopic
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsotopicB K') :
    K.splittingNumber = K'.splittingNumber := by
  suffices key : ∀ {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n},
      K.IsotopicB K' → K'.splittingNumber ≤ K.splittingNumber from
    le_antisymm (key h.symm) (key h)
  intro K K' h
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨f, h₀, hf, σ, hs⟩ := hb
  have hg : ∀ i, (f i).IsotopicB (Function.update f 0 K' i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rwa [Function.update_self, h₀]
    · rw [Function.update_of_ne hi]
      exact Link.IsotopicB.refl _
  exact splittingNumber_le (Function.update f 0 K') (Function.update_self ..)
    (fun i => (isMixedCrossingChange_congr (hg _) (hg _)).1 (hf i)) σ
    ((SplitUnionOfKnotsSanity.isSplitUnionOfKnots_congr (fun i => h.component (σ i)) (hg _)).1
      hs)

/-- A split union of knots has splitting number zero. -/
theorem splittingNumber_of_isSplitUnionOfKnots
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsSplitUnionOfKnots k) :
    K.splittingNumber = 0 :=
  (splittingNumber_eq_zero_iff K).2
    ⟨1, SplitUnionOfKnotsSanity.isSplitUnionOfKnots_components h⟩

/-- A knot has splitting number zero. -/
theorem splittingNumber_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.splittingNumber = 0 :=
  splittingNumber_of_isSplitUnionOfKnots (k := fun _ => K)
    ((SplitUnionOfKnotsSanity.isSplitUnionOfKnots_one_iff _ K).2 (Link.IsotopicB.refl K))

/-- The unlink has splitting number zero. -/
theorem splittingNumber_unlink (n : ℕ) : (unlink n).toSphere.splittingNumber = 0 :=
  splittingNumber_of_isSplitUnionOfKnots
    (SplitUnionOfKnotsSanity.isSplitUnionOfKnots_unlink n)

/-- Each change moves the total linking number by one and a split union has none: the total
linking number bounds the splitting number from below. -/
theorem abs_totalLinkingNumber_le_splittingNumber
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (L.totalLinkingNumber.natAbs : ℕ∞) ≤ L.toSphere.splittingNumber := by
  classical
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨f, h₀, hf, σ, hs⟩ := hb
  choose a ha using fun i => Link.exists_isotopic_toSphere (f i)
  have hlast : (a (Fin.last b)).totalLinkingNumber = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i < j
    · rw [if_pos hij, ← Link.sphereLinkingNumber_toSphere,
        ← (ha _).sphereLinkingNumber_eq]
      exact SplitUnionOfKnotsSanity.sphereLinkingNumber_eq_zero_of_isSplitUnionOfKnots hs hij.ne
    · rw [if_neg hij]
  have hfirst : (a 0).totalLinkingNumber = L.totalLinkingNumber :=
    ((Link.isotopic_toSphere_iff.1 (h₀ ▸ ha 0)).totalLinkingNumber_eq).symm
  have hdown : ∀ i : Fin (b + 1),
      ((a i).totalLinkingNumber - (a 0).totalLinkingNumber).natAbs ≤ (i : ℕ) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hstep := totalLinkingNumber_of_isMixedCrossingChange
        ((isMixedCrossingChange_congr (ha _) (ha _)).1 (hf i))
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      omega
  have h := hdown (Fin.last b)
  rw [hlast, hfirst, zero_sub, Int.natAbs_neg, Fin.val_last] at h
  exact_mod_cast h

/-- A non-split link with total linking number zero needs at least two changes, as one change
moves the total linking number by one. -/
theorem two_le_splittingNumber
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hlk : L.totalLinkingNumber = 0)
    (hns : ¬ ∃ σ : Equiv.Perm (Fin n),
      L.toSphere.IsSplitUnionOfKnots fun i => L.toSphere.component (σ i)) :
    (2 : ℕ∞) ≤ L.toSphere.splittingNumber := by
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨f, h₀, hf, σ, hs⟩ := hb
  match b, f, h₀, hf, hs with
  | 0, f, h₀, _, hs => exact absurd ⟨σ, h₀ ▸ hs⟩ hns
  | 1, f, h₀, hf, hs =>
    exfalso
    obtain ⟨a, ha⟩ := Link.exists_isotopic_toSphere (f 1)
    have hstep := totalLinkingNumber_of_isMixedCrossingChange
      ((isMixedCrossingChange_congr (Link.IsotopicB.refl _) ha).1 (h₀ ▸ hf 0))
    have h1 : a.totalLinkingNumber = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i < j
      · rw [if_pos hij, ← Link.sphereLinkingNumber_toSphere, ← ha.sphereLinkingNumber_eq]
        exact SplitUnionOfKnotsSanity.sphereLinkingNumber_eq_zero_of_isSplitUnionOfKnots hs hij.ne
      · rw [if_neg hij]
    omega
  | b + 2, _, _, _, _ => exact_mod_cast Nat.le_add_left 2 b

/-- In the standard code of the Hopf link, whatever the numbers of the two components, some
crossing has the larger number on top, and after its change none has. -/
theorem exists_crossing_hopf (e : Example.hopf.Component ≃ Fin 2) :
    ∃ c : Example.hopf.Crossing, ∀ x : (Example.hopf.crossingChange c).Crossing,
      (e : (Example.hopf.crossingChange c).Component ≃ Fin 2)
          ((Example.hopf.crossingChange c).overComponent x) ≤
        (e : (Example.hopf.crossingChange c).Component ≃ Fin 2)
          ((Example.hopf.crossingChange c).underComponent x) := by
  obtain ⟨a, b, hab, h2, hs₁, hs₂⟩ : ∃ a b : Example.hopf.Crossing, a ≠ b ∧
      (∀ x, x = a ∨ x = b) ∧
      Example.hopf.overComponent b = Example.hopf.underComponent a ∧
      Example.hopf.underComponent b = Example.hopf.overComponent a :=
    ⟨(0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1),
      (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1), by decide, by decide⟩
  rcases le_total (e (Example.hopf.overComponent a)) (e (Example.hopf.underComponent a))
    with h | h
  · refine ⟨b, fun x => ?_⟩
    rw [(PD.numbers_crossingChange e b x).1, (PD.numbers_crossingChange e b x).2]
    rcases h2 x with hx | hx
    · rw [hx, if_neg hab, if_neg hab]
      exact h
    · rw [hx, if_pos rfl, if_pos rfl, hs₁, hs₂]
      exact h
  · refine ⟨a, fun x => ?_⟩
    rw [(PD.numbers_crossingChange e a x).1, (PD.numbers_crossingChange e a x).2]
    rcases h2 x with hx | hx
    · rw [hx, if_pos rfl, if_pos rfl]
      exact h
    · rw [hx, if_neg hab.symm, if_neg hab.symm, hs₁, hs₂]
      exact h

/-- One change of a crossing splits the Hopf link. -/
theorem exists_isMixedCrossingChange_hopfLink :
    ∃ K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      hopfLink.toSphere.IsMixedCrossingChange K' ∧
        K'.IsSplitUnionOfKnots fun i => hopfLink.toSphere.component i := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩ := PD.PresentsSanity.isDiagramOfSphere_hopfLink.1
  obtain ⟨L', hLL', hp⟩ := hD
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨c, hc⟩ := exists_crossing_hopf e
  obtain ⟨D', hcurve, -, hm'⟩ := hm.exists_crossingChange c
  obtain ⟨L₁, hL₁⟩ := D'.exists_isProjectionOf
  have hmix := PD.MixedCrossingSanity.isMixedCrossing_hopf
  have hlay : ∀ i j s t, i ≠ j → D' i s = D' j t → (D'.IsOver i s ↔ i < j) := by
    intro i j s t hij hst
    have hne : ¬ SameParam i j s t := fun h => hij h.1
    constructor
    · intro hi
      obtain ⟨x, h1, h2⟩ := hm'.exists_numbers_of_isOver
        (e := (e : (Example.hopf.crossingChange c).Component ≃ Fin 2)) (fun d => he d) hst hne hi
      exact lt_of_le_of_ne (h1 ▸ h2 ▸ hc x) hij
    · intro hlt
      by_contra hi
      have hj : D'.IsOver j t := by
        by_contra hj
        exact hi ((D'.isOver_xor hst hne).2 hj)
      obtain ⟨x, h1, h2⟩ := hm'.exists_numbers_of_isOver
        (e := (e : (Example.hopf.crossingChange c).Component ≃ Fin 2)) (fun d => he d) hst.symm
        (fun h => hne h.symm) hj
      exact absurd hlt (not_lt.2 (h1 ▸ h2 ▸ hc x))
  obtain ⟨M, p, r, hM, hd, hMi⟩ := hL₁.exists_layered hlay
  have hcomp : ∀ i, (L₁.component i).IsotopicB (L'.component i) := fun i =>
    hp.component_isotopic hL₁ hcurve i fun s t hst hne => by
      exfalso
      by_cases hi : D.IsOver i s
      · obtain ⟨x, h1, h2⟩ := hm.exists_numbers_of_isOver he hst hne hi
        exact hmix x (e.injective (h1.trans h2.symm))
      · have ht : D.IsOver i t := by
          by_contra ht
          exact hi ((D.isOver_xor hst hne).2 ht)
        obtain ⟨x, h1, h2⟩ := hm.exists_numbers_of_isOver he hst.symm (fun h => hne h.symm) ht
        exact hmix x (e.injective (h1.trans h2.symm))
  refine ⟨L₁.toSphere, ⟨Example.hopf, Example.hopfOrientationNeg, c, hmix c,
    PD.PresentsSanity.isDiagramOfSphere_hopfLink.1,
    ⟨L₁, Link.IsotopicB.refl _, D', ⟨comp, par, hm'⟩, hL₁.isDiagramOf⟩⟩,
    M, p, r, (hL₁.isotopic hM).toSphere, hd, fun i => ⟨?_, (hMi i).2⟩⟩
  exact ((hMi i).1.trans (hcomp i)).toSphere.trans
    ((hK.trans hLL'.toSphere).component i).symm

/-- The Hopf link has splitting number one. -/
theorem splittingNumber_hopfLink : hopfLink.toSphere.splittingNumber = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨K', hK', hs⟩ := exists_isMixedCrossingChange_hopfLink
    exact_mod_cast splittingNumber_le (b := 1) ![hopfLink.toSphere, K'] rfl
      (fun i => by fin_cases i; exact hK') 1 hs
  · refine Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h => ?_)
    obtain ⟨σ, hs⟩ := (splittingNumber_eq_zero_iff _).1 h
    exact SplitUnionOfKnotsSanity.not_isSplitUnionOfKnots_hopfLink _ hs

/-- **A diagram bounds the splitting number from above.**  As many changes as there are crossings
at which the component with the larger number passes over make the link layered, hence split. -/
theorem splittingNumber_le_card_inverted
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {D : PD} {o : D.Orientation}
    {e : D.Component ≃ Fin n} (h : D.IsNumberedDiagramOfSphere o K e) :
    K.splittingNumber ≤ ((Finset.univ.filter fun x : D.Crossing =>
      e (D.underComponent x) < e (D.overComponent x)).card : ℕ∞) := by
  obtain ⟨b, f, hb, h₀, hf, L, p, r, hlast, hd, hL⟩ :=
    PD.exists_mixed_crossingChange_sequence_le h
  exact (splittingNumber_le f h₀ hf 1 ⟨L, p, r, hlast, hd, hL⟩).trans (by exact_mod_cast hb)

/-! ### The linking numbers of all pairs -/

/-- A change of a crossing between two components moves the linking number of that pair by one and
keeps those of all other pairs: the sum over ordered pairs of the absolute linking numbers drops
by at most two. -/
theorem sum_abs_linkingNumber_of_isMixedCrossingChange
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.IsMixedCrossingChange K') :
    (∑ i, ∑ j, if i ≠ j then |K.sphereLinkingNumber i j| else 0) ≤
      (∑ i, ∑ j, if i ≠ j then |K'.sphereLinkingNumber i j| else 0) + 2 := by
  classical
  obtain ⟨D, o, c, -, hD, hD'⟩ := h
  obtain ⟨e, he⟩ := PD.LinkingSanity.exists_equiv_linking_eq_sphereLinkingNumber hD
  obtain ⟨e', he'⟩ := PD.LinkingSanity.exists_equiv_linking_eq_sphereLinkingNumber hD'
  set f : D.Component ≃ Fin n := e'
  have hK : (∑ i, ∑ j, if i ≠ j then |K.sphereLinkingNumber i j| else 0) =
      ∑ a, ∑ b, if a ≠ b then |D.linking o a b| else 0 := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · rw [if_pos (e.injective.ne hab), if_pos hab, he a b hab]
  obtain ⟨g, hg, hg'⟩ : ∃ g : D.Component → D.Component → ℤ,
      (∀ a b, a ≠ b → g a b = K'.sphereLinkingNumber (f a) (f b)) ∧
      ∀ a b, g a b = D.linking o a b -
        (if D.overComponent c = a ∧ D.underComponent c = b then D.sign o c else 0) -
        (if D.overComponent c = b ∧ D.underComponent c = a then D.sign o c else 0) :=
    ⟨fun a b => (D.crossingChange c).linking (o.crossingChange c) a b, fun a b hab => he' a b hab,
      PD.LinkingSanity.linking_crossingChange D o c⟩
  have hK' : (∑ i, ∑ j, if i ≠ j then |K'.sphereLinkingNumber i j| else 0) =
      ∑ a : D.Component, ∑ b : D.Component, if a ≠ b then |g a b| else 0 := by
    rw [← f.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← f.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · rw [if_pos (f.injective.ne hab), if_pos hab, hg a b hab]
  have hs : |D.sign o c| = 1 := by unfold PD.sign; split <;> simp
  have hone : ∀ x y : D.Component,
      (∑ a, ∑ b, if x = a ∧ y = b then |D.sign o c| else 0) = 1 := fun x y => by
    simp only [hs, ite_and]
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha.symm]) (by simp)]
    simp
  rw [hK, hK']
  calc (∑ a, ∑ b, if a ≠ b then |D.linking o a b| else 0)
      ≤ ∑ a, ∑ b, ((if a ≠ b then |g a b| else 0) +
          (if D.overComponent c = a ∧ D.underComponent c = b then |D.sign o c| else 0) +
          (if D.overComponent c = b ∧ D.underComponent c = a then |D.sign o c| else 0)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [hg']
        by_cases hab : a = b
        · subst hab
          rw [if_neg (not_not.2 rfl), if_neg (not_not.2 rfl)]
          split_ifs <;> linarith [abs_nonneg (D.sign o c)]
        · rw [if_pos hab, if_pos hab]
          split_ifs <;> (try simp only [sub_zero, add_zero]) <;>
            rcases abs_cases (D.linking o a b) with hu | hu <;>
            rcases abs_cases (D.sign o c) with hv | hv <;>
            rcases abs_cases (D.linking o a b - D.sign o c) with hw | hw <;>
            rcases abs_cases (D.linking o a b - D.sign o c - D.sign o c) with hz | hz <;> omega
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [hone, (Finset.sum_comm.trans (hone _ _) : (∑ a, ∑ b,
          if D.overComponent c = b ∧ D.underComponent c = a then |D.sign o c| else 0) = 1)]
        ring

/-- The sum over the pairs of components of the absolute values of their linking numbers bounds
the splitting number from below, as each change moves the linking number of one pair by one. -/
theorem sum_natAbs_linkingNumber_le_splittingNumber
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ((∑ i, ∑ j, if i < j then (K.sphereLinkingNumber i j).natAbs else 0 : ℕ) : ℕ∞) ≤
      K.splittingNumber := by
  classical
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨f, h₀, hf, σ, hs⟩ := hb
  let T : Fin (b + 1) → ℤ := fun s =>
    ∑ i, ∑ j, if i ≠ j then |(f s).sphereLinkingNumber i j| else 0
  have hdown : ∀ s : Fin (b + 1), T 0 ≤ T s + 2 * (s : ℕ) := by
    intro s
    induction s using Fin.induction with
    | zero => simp
    | succ s ih =>
      have hstep : T s.castSucc ≤ T s.succ + 2 :=
        sum_abs_linkingNumber_of_isMixedCrossingChange (hf s)
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      push_cast
      linarith
  have hlast : T (Fin.last b) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i = j
      · exact if_neg (not_not.2 hij)
      · rw [if_pos hij,
          SplitUnionOfKnotsSanity.sphereLinkingNumber_eq_zero_of_isSplitUnionOfKnots hs hij,
          abs_zero]
  have hfirst : T 0 = 2 * ((∑ i, ∑ j,
      if i < j then (K.sphereLinkingNumber i j).natAbs else 0 : ℕ) : ℤ) := by
    simp only [T, h₀]
    push_cast
    rw [two_mul]
    nth_rewrite 3 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h.ne, h, lt_asymm h]
    · simp [h]
    · simp [h.ne', h, lt_asymm h, Link.sphereLinkingNumber_symm K i j]
  have h := hdown (Fin.last b)
  rw [hlast, hfirst, Fin.val_last] at h
  exact_mod_cast (by omega : (∑ i, ∑ j,
    if i < j then (K.sphereLinkingNumber i j).natAbs else 0 : ℕ) ≤ b)

/-! ### The Whitehead link -/

/-- A split union of knots has, for every modulus, at least as many Fox colourings as there are
colourings of its components by one colour each. -/
theorem pow_le_numFoxColourings_of_isSplitUnionOfKnots
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsSplitUnionOfKnots k)
    {D : PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) (p : ℕ) [NeZero p] :
    p ^ n ≤ D.numFoxColourings p := by
  classical
  obtain ⟨P, oP, e, L, Dp, comp, par, hK, hproj, hm, he, -, hu, -⟩ :=
    PD.exists_unmixed_code_of_balls h
  have hP : P.IsDiagramOf oP L := ⟨Dp, ⟨comp, par, hm⟩, L, Link.IsotopicB.refl L, hproj⟩
  obtain ⟨L₂, hK₂, hD₂⟩ := hD
  rw [(Link.isotopic_toSphere_iff.1 (hK₂.symm.trans hK)).equivalent.numFoxColourings_eq hD₂ hP]
  have := PD.FoxColouring.finite P p
  have hsame : ∀ d : P.Dart, P.componentOf (P.rot d) = P.componentOf d := by
    rintro ⟨c, i⟩
    have h01 : P.componentOf (c, 0) = P.componentOf (c, 1) := by
      have := hu c
      unfold PD.overComponent PD.underComponent at this
      cases hodd : P.oddOver c <;> simp [hodd] at this
      · exact this
      · exact this.symm
    have h02 : P.componentOf (c, 2) = P.componentOf (c, 0) := P.componentOf_opp (c, 0)
    have h13 : P.componentOf (c, 3) = P.componentOf (c, 1) := P.componentOf_opp (c, 1)
    have h : ∀ j : ZMod 4, P.componentOf (c, j) = P.componentOf (c, 0) := by
      intro j
      obtain rfl | rfl | rfl | rfl :=
        (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
      · rfl
      · exact h01.symm
      · exact h02
      · exact h13.trans h01.symm
    exact (h (i + 1)).trans (h i).symm
  have hcard : Nat.card (P.Component → ZMod p) = p ^ n := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_congr e, Nat.card_fin]
  rw [← hcard]
  refine Nat.card_le_card_of_injective (fun g : P.Component → ZMod p =>
    ({ dart := fun d => g (P.componentOf d)
       loop := fun i => g (P.loopComponent i)
       dart_edge := fun d => congrArg g (P.componentOf_edge d)
       dart_opp := fun d _ => congrArg g (P.componentOf_opp d)
       dart_add := fun d _ => by
         rw [P.componentOf_opp, hsame, two_mul] } : P.FoxColouring p)) fun g g' hg => ?_
  funext x
  rcases x with q | i
  · induction q using Quotient.inductionOn with
    | _ d => exact congrFun (congrArg PD.FoxColouring.dart hg) d
  · exact congrFun (congrArg PD.FoxColouring.loop hg) i

/-- Colours modulo `3` on the twenty darts of the diagram of the Whitehead link that obey the
rules of a Fox colouring are all equal. -/
theorem eq_of_whitehead_rules (v : Fin 5 × ZMod 4 → ZMod 3)
    (hE : ∀ d, v (Example.whiteheadEdge d) = v d) (hO : ∀ i, v (i, 3) = v (i, 1))
    (hA : ∀ i, v (i, 0) + v (i, 2) = 2 * v (i, 1)) (d : Fin 5 × ZMod 4) : v d = v (0, 0) := by
  have e00 : v (2, 3) = v (0, 0) := hE (0, 0)
  have e01 : v (2, 2) = v (0, 1) := hE (0, 1)
  have e02 : v (1, 1) = v (0, 2) := hE (0, 2)
  have e03 : v (3, 0) = v (0, 3) := hE (0, 3)
  have e10 : v (3, 1) = v (1, 0) := hE (1, 0)
  have e12 : v (2, 1) = v (1, 2) := hE (1, 2)
  have e13 : v (4, 0) = v (1, 3) := hE (1, 3)
  have e20 : v (4, 1) = v (2, 0) := hE (2, 0)
  have e32 : v (4, 3) = v (3, 2) := hE (3, 2)
  have e33 : v (4, 2) = v (3, 3) := hE (3, 3)
  have o0 := hO 0
  have o1 := hO 1
  have o2 := hO 2
  have o3 := hO 3
  have o4 := hO 4
  rw [e00, e12] at o2
  rw [e32, e20] at o4
  have a0 := hA 0
  have a1 := hA 1
  have a2 := hA 2
  have a3 := hA 3
  have a4 := hA 4
  rw [e02, ← o2] at a1
  rw [e01, e12, ← o2] at a2
  rw [e03, o0, e10, o4] at a3
  rw [e13, o1, e02, e33, o3, e10, e20] at a4
  have key : ∀ a b c p q : ZMod 3, a + c = 2 * b → p + a = 2 * c → q + b = 2 * a →
      b + q = 2 * p → c + p = 2 * q → b = a ∧ c = a ∧ p = a ∧ q = a := by decide
  obtain ⟨h1, h2, h3, h4⟩ := key _ _ _ _ _ a0 a1 a2 a3 a4
  have h12 : v (1, 2) = v (0, 0) := o2.symm
  have h32 : v (3, 2) = v (0, 0) := o4.trans h4
  obtain ⟨c, i⟩ := d
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  · fin_cases c
    exacts [rfl, h3, h4, e03.trans (o0.trans h1), e13.trans (o1.trans (e02.trans h2))]
  · fin_cases c
    exacts [h1, e02.trans h2, e12.trans h12, e10.trans h3, e20.trans h4]
  · fin_cases c
    exacts [h2, h12, e01.trans h1, h32, e33.trans (o3.trans (e10.trans h3))]
  · fin_cases c
    exacts [o0.trans h1, o1.trans (e02.trans h2), e00, o3.trans (e10.trans h3), e32.trans h32]

/-- Modulo `3` the diagram of the Whitehead link has at most three Fox colourings: they use a
single colour. -/
theorem numFoxColourings_whitehead_le : Example.whitehead.numFoxColourings 3 ≤ 3 := by
  have hconst : ∀ (f : Example.whitehead.FoxColouring 3) (d : Fin 5 × ZMod 4),
      f.dart d = f.dart ((0 : Fin 5), (0 : ZMod 4)) := fun f =>
    eq_of_whitehead_rules f.dart (fun d => f.dart_edge d)
      (fun i => f.dart_opp (i, (1 : ZMod 4)) rfl) fun i => f.dart_add (i, (0 : ZMod 4)) rfl
  refine le_of_le_of_eq (Nat.card_le_card_of_injective
    (fun f : Example.whitehead.FoxColouring 3 => f.dart ((0 : Fin 5), (0 : ZMod 4)))
    fun f g hfg => ?_) (Nat.card_zmod 3)
  exact PD.FoxColouring.ext (funext fun d => ((hconst f d).trans hfg).trans (hconst g d).symm)
    (funext fun i => i.elim0)

/-- The code of the Whitehead link is a diagram of a link of two components in the 3-sphere. -/
theorem exists_isDiagramOfSphere_whitehead :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      Example.whitehead.IsDiagramOfSphere PD.LinkingSanity.whiteheadOrientation K := by
  obtain ⟨k, L, hL⟩ := Example.whitehead.exists_isDiagramOf PD.LinkingSanity.whiteheadOrientation
  obtain rfl : (2 : ℕ) = k := by
    rw [← hL.numComponents_eq]
    decide
  exact ⟨L.toSphere, L, Link.IsotopicB.refl _, hL⟩

/-- **The Whitehead link has linking number zero and splitting number two.** -/
theorem splittingNumber_whitehead {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hK : Example.whitehead.IsDiagramOfSphere PD.LinkingSanity.whiteheadOrientation K) :
    K.sphereLinkingNumber 0 1 = 0 ∧ K.splittingNumber = 2 := by
  classical
  obtain ⟨e, he⟩ := PD.NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 hK
  have hlk : K.sphereLinkingNumber 0 1 = 0 := by
    have h0 : ∀ a b : Example.whitehead.Component, a ≠ b →
        Example.whitehead.linking PD.LinkingSanity.whiteheadOrientation a b = 0 := by
      decide +kernel
    have hne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
    have h := PD.NumberedDiagramSanity.linking_eq_of_isNumberedDiagramOfSphere he hne
    rw [h0 _ _ hne, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h.symm
  refine ⟨hlk, le_antisymm ?_ ?_⟩
  · have h2 : ∀ a b : Example.whitehead.Component, a ≠ b →
        (Finset.univ.filter fun x : Example.whitehead.Crossing =>
          Example.whitehead.overComponent x = a ∧
            Example.whitehead.underComponent x = b).card ≤ 2 := by
      decide +kernel
    refine (splittingNumber_le_card_inverted he).trans ?_
    refine (Nat.cast_le.2 ((Finset.card_le_card fun x hx => ?_).trans
      (h2 (e.symm 1) (e.symm 0) (e.symm.injective.ne (by decide))))).trans (le_of_eq rfl)
    have h := (Finset.mem_filter.1 hx).2
    have two : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
    obtain ⟨hu, hv⟩ := two _ _ h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e.eq_symm_apply.2 hv, e.eq_symm_apply.2 hu⟩
  · obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
    rw [splittingNumber_eq_of_isotopic hL]
    refine two_le_splittingNumber L ?_ fun ⟨σ, hs⟩ => ?_
    · rw [hL.sphereLinkingNumber_eq, Link.sphereLinkingNumber_toSphere] at hlk
      simp [Link.totalLinkingNumber, Fin.sum_univ_two, hlk]
    · obtain ⟨M, hM, hdiag⟩ := hK
      have h9 := pow_le_numFoxColourings_of_isSplitUnionOfKnots hs
        (D := Example.whitehead) (o := PD.LinkingSanity.whiteheadOrientation)
        ⟨M, hL.symm.trans hM, hdiag⟩ 3
      have := numFoxColourings_whitehead_le
      omega

/-- Some link of linking number zero has splitting number two: the Whitehead link.  So the
vanishing of the linking numbers does not split a link. -/
theorem exists_splittingNumber_eq_two :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      K.sphereLinkingNumber 0 1 = 0 ∧ K.splittingNumber = 2 := by
  obtain ⟨K, hK⟩ := exists_isDiagramOfSphere_whitehead
  exact ⟨K, splittingNumber_whitehead hK⟩

end SplittingNumberSanity

end Knot
