/-
The identification of a cube of graded spaces with the reduced Khovanov cube.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Standard
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Weights

/-!
# Rigidity of a cube of graded spaces

Let the degrees of a graded cube be normal.  On a set of states that is closed under merges, and in
which the merges out of a state and the splits into it connect its circles, the cube is the reduced
Khovanov cube modulo two, once the composites of interlacing splits and merges at two circles
vanish.  The identification is built by the number of circles: the merges out of a state determine
it off the top degree, which is a line over the field of two elements.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Propositions 6.1
and 6.2.

## Main results

* `FloerAnalysis.Rigidity.isSelfMeet_toggle_toggle`: three splits that pairwise do not interlace.
* `FloerAnalysis.Rigidity.IsGradedCube.exists_natural`: the identification.
-/

open Finset Function Diagram Diagram.PD Module

namespace FloerAnalysis.Rigidity

variable {E : PD} {p : E.Edge}

/-- The count of circles beside a change. -/
theorem circles_toggle_cases (s : E.State) (c : E.Crossing) :
    (E.IsSelfMeet s c ∧ circles (toggle s c) = circles s + 1) ∨
      (¬ E.IsSelfMeet s c ∧ circles (toggle s c) + 1 = circles s) :=
  card_circle_toggle s c

/-- Below the top there are fewer labels `x`. -/
theorem degree_lt_circles {s : E.State} {ℓ : Exterior.ReducedLabel E p s} (h : ℓ ≠ topLabel s) :
    degree ℓ.1 + 1 < circles s :=
  degree_lt_of_ne_topLabel ℓ h

/-- The top has one label `x` fewer than circles. -/
theorem degree_top_circles (s : E.State) : degree (topLabel (p := p) s).1 + 1 = circles s :=
  degree_topLabel s

/-- Three splits that pairwise do not interlace do not interlace after one of them. -/
theorem isSelfMeet_toggle_toggle {x : E.State} {a d b : E.Crossing} (sa : E.IsSelfMeet x a)
    (sd : E.IsSelfMeet x d) (sad : E.IsSelfMeet (toggle x a) d)
    (sab : E.IsSelfMeet (toggle x a) b) (sdb : E.IsSelfMeet (toggle x d) b) :
    E.IsSelfMeet (toggle (toggle x a) d) b := by
  by_contra hb
  set w := toggle (toggle x a) d with hw
  have ey : toggle w d = toggle x a := toggle_toggle _ _
  have ez : toggle w a = toggle x d := by rw [hw, toggle_comm, toggle_toggle]
  have hd : ¬ E.IsSelfMeet w d := fun h => (isSelfMeet_toggle_self _ d).1 h sad
  have ha : ¬ E.IsSelfMeet w a := fun h => by
    have e1 := circles_toggle_cases w a
    have e2 := circles_toggle_cases x a
    have e3 := circles_toggle_cases (toggle x a) d
    have e4 := circles_toggle_cases x d
    rw [ez] at e1
    rw [← hw] at e3
    rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · omega
          · exact e4.1 sd
        · exact e3.1 sad
      · exact e2.1 sa
    · exact e1.1 h
  have e1 := (dartCircle_toggle_eq_iff hd (b, 0) (b, 2)).1
    (show E.IsSelfMeet (toggle w d) b by rw [ey]; exact sab)
  have e2 := (dartCircle_toggle_eq_iff ha (b, 0) (b, 2)).1
    (show E.IsSelfMeet (toggle w a) b by rw [ez]; exact sdb)
  obtain ⟨d0, d2⟩ := e1.resolve_left hb
  obtain ⟨a0, a2⟩ := e2.resolve_left hb
  have h : E.IsSelfMeet (toggle w d) a := by
    refine (dartCircle_toggle_eq_iff hd (a, 0) (a, 2)).2 (Or.inr ?_)
    rcases a0 with a0 | a0 <;> rcases a2 with a2 | a2
    · exact absurd (a0.trans a2.symm) hb
    · exact ⟨a0 ▸ d0, a2 ▸ d2⟩
    · exact ⟨a2 ▸ d2, a0 ▸ d0⟩
    · exact absurd (a0.trans a2.symm) hb
  rw [ey] at h
  exact (isSelfMeet_toggle_self x a).1 h sa

/-! ### Lines of the standard cube -/

/-- A function of one degree that has one labelling. -/
theorem eq_single_of_degree {s : E.State} {j : ℤ} {ℓ₀ : Exterior.ReducedLabel E p s}
    (hu : ∀ ℓ : Exterior.ReducedLabel E p s, (degree ℓ.1 : ℤ) = j → ℓ = ℓ₀) {f : Std p s}
    (hf : degreeProj s j f = f) (h0 : f ≠ 0) : f = Pi.single ℓ₀ 1 := by
  have h1 : ∀ ℓ, ℓ ≠ ℓ₀ → f ℓ = 0 := fun ℓ hℓ => by
    rw [← hf, degreeProj_apply, if_neg fun e => hℓ (hu ℓ e)]
  have h2 : f ℓ₀ = 1 := by
    have e : f ℓ₀ ≠ 0 := fun e => h0 <| funext fun ℓ => by
      rcases eq_or_ne ℓ ℓ₀ with rfl | hℓ
      exacts [e, h1 ℓ hℓ]
    revert e
    generalize f ℓ₀ = z
    revert z
    decide
  funext ℓ
  rcases eq_or_ne ℓ ℓ₀ with rfl | hℓ
  · rw [h2, Pi.single_eq_same]
  · rw [h1 ℓ hℓ, Pi.single_eq_of_ne hℓ]

/-- Degree zero is the line of the unit. -/
theorem eq_unitLabel_of_degree {s : E.State} (ℓ : Exterior.ReducedLabel E p s)
    (h : (degree ℓ.1 : ℤ) = 0) : ℓ = unitLabel s := by
  have h' : Exterior.marks ℓ.1 = ∅ := Finset.card_eq_zero.1 (Int.ofNat_eq_zero.1 h)
  refine Subtype.ext (funext fun A => Bool.eq_false_of_not_eq_true fun hA => ?_)
  exact Finset.notMem_empty A (h' ▸ by simp [Exterior.marks, hA])

/-- The highest degree is the line of the top. -/
theorem eq_topLabel_of_degree {s : E.State} (ℓ : Exterior.ReducedLabel E p s) {j : ℤ}
    (hj : (circles s : ℤ) ≤ j + 1) (h : (degree ℓ.1 : ℤ) = j) : ℓ = topLabel s := by
  by_contra hne
  have := degree_lt_circles hne
  omega

/-- There is nothing above the top. -/
theorem degreeProj_eq_zero {s : E.State} {j : ℤ} (hj : (circles s : ℤ) ≤ j) (f : Std p s) :
    degreeProj s j f = 0 := by
  funext ℓ
  rw [degreeProj_apply, Pi.zero_apply, if_neg fun e => ?_]
  rcases eq_or_ne ℓ (topLabel s) with rfl | hne
  · have := degree_top_circles (p := p) s
    omega
  · have := degree_lt_circles hne
    omega

/-- The top labelling is in the top degree. -/
theorem degreeProj_topLabel (s : E.State) {j : ℤ} (hj : (circles s : ℤ) = j + 1) :
    degreeProj s j (Pi.single (topLabel (p := p) s) 1) = Pi.single (topLabel s) 1 := by
  funext ℓ
  rw [degreeProj_apply]
  rcases eq_or_ne ℓ (topLabel s) with rfl | hne
  · rw [if_pos]
    have := degree_top_circles (p := p) s
    omega
  · rw [Pi.single_eq_of_ne hne, ite_self]

/-- The function of one labelling is not zero. -/
theorem single_ne_zero {s : E.State} (ℓ : Exterior.ReducedLabel E p s) :
    (Pi.single ℓ 1 : Std p s) ≠ 0 := fun e => by
  have h := congrFun e ℓ
  rw [Pi.single_eq_same, Pi.zero_apply] at h
  exact one_ne_zero h

/-- A merge kills the top. -/
theorem stdMap_merge_top {s : E.State} {c : E.Crossing} (hc : s c = false)
    (hm : ¬ E.IsSelfMeet s c) :
    stdMap p s (toggle s c) (Pi.single (topLabel s) 1) = 0 := by
  have hn := IsGradedCube.circles_merge hm
  have h := stdMap_degreeProj (p := p) hc (toggle_of_false hc) (Or.inl ⟨hm, rfl⟩)
    ((circles s : ℤ) - 1) (Pi.single (topLabel s) 1)
  rw [degreeProj_topLabel s (by omega)] at h
  rw [h]
  exact degreeProj_eq_zero (by omega) _

/-! ### The induction -/

section

variable {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]
  (part : ∀ s, ℤ → Submodule (ZMod 2) (V s)) (F : ∀ s t, V s →ₗ[ZMod 2] V t)
  (G : Set E.State)

/-- The maps commute with the edge from `s` to `t`. -/
def IsNatural (ψ : ∀ s, V s →ₗ[ZMod 2] Std p s) (s t : E.State) : Prop :=
  ∀ x, ψ t (F s t x) = stdMap p s t (ψ s x)

/-- The maps identify the states of `G` with at most `k` circles with the standard cube. -/
structure IsIdentified (ψ : ∀ s, V s →ₗ[ZMod 2] Std p s) (k : ℕ) : Prop where
  /-- They are one to one and onto. -/
  bijective : ∀ s ∈ G, circles s ≤ k → Bijective (ψ s)
  /-- They keep degrees. -/
  degree_eq : ∀ s ∈ G, circles s ≤ k → ∀ j, ∀ x ∈ part s j, degreeProj s j (ψ s x) = ψ s x
  /-- They commute with the edges. -/
  natural : ∀ s c, s ∈ G → toggle s c ∈ G → s c = false → circles s ≤ k →
    circles (toggle s c) ≤ k → IsNatural F ψ s (toggle s c)

/-- The hypotheses on the set of states. -/
structure IsMergeClosed : Prop where
  /-- Merges stay in the set. -/
  down : ∀ s ∈ G, ∀ c, ¬ E.IsSelfMeet s c → toggle s c ∈ G
  /-- The changes to the `1`-smoothing connect the circles. -/
  out : ∀ s ∈ G, ∃ T : Finset E.Crossing, (∀ k ∈ T, s k = false) ∧
    ∀ A B, Relation.EqvGen (E.MeetAlong s T) A B
  /-- The changes to the `0`-smoothing connect the circles. -/
  into : ∀ s ∈ G, ∃ T : Finset E.Crossing, (∀ k ∈ T, s k = true) ∧
    ∀ A B, Relation.EqvGen (E.MeetAlong s T) A B
  /-- An interlacing split and merge at two circles compose to zero. -/
  base : ∀ r a b, r ∈ G → toggle r a ∈ G → circles r = 2 → r a = false → r b = false →
    E.IsSelfMeet r a → E.IsSelfMeet r b → Interlace r a b →
      F (toggle r a) (toggle (toggle r a) b) ∘ₗ F r (toggle r a) = 0

end

variable {V : E.State → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module (ZMod 2) (V s)]
  {part : ∀ s, ℤ → Submodule (ZMod 2) (V s)} {F : ∀ s t, V s →ₗ[ZMod 2] V t}
  {G : Set E.State} {ψ : ∀ s, V s →ₗ[ZMod 2] Std p s} {k : ℕ}

/-- The edge between two named states. -/
theorem IsIdentified.isNatural (Q : IsIdentified part F G ψ k) {s t : E.State} {c : E.Crossing}
    (ht : t = toggle s c) (hs : s ∈ G) (htG : t ∈ G) (hc : s c = false) (hks : circles s ≤ k)
    (hkt : circles t ≤ k) (x : V s) : ψ t (F s t x) = stdMap p s t (ψ s x) := by
  subst ht
  exact Q.natural s c hs htG hc hks hkt x

/-- A square of the standard cube. -/
theorem stdMap_square {s t t' u : E.State} {a b : E.Crossing} (ha : s a = false) (hb : s b = false)
    (hne : a ≠ b) (ht : t = toggle s a) (ht' : t' = toggle s b) (hu : u = toggle t b)
    (f : Std p s) : stdMap p t u (stdMap p s t f) = stdMap p t' u (stdMap p s t' f) := by
  subst ht ht' hu
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, stdMap_comm ha hb hne]

namespace IsGradedCube

variable (h : IsGradedCube part F) (hn : IsNormal part F) (hG : IsMergeClosed F G)
include h

/-- A square of the cube. -/
theorem square {s t t' u : E.State} {a b : E.Crossing} (ha : s a = false) (hb : s b = false)
    (hne : a ≠ b) (ht : t = toggle s a) (ht' : t' = toggle s b) (hu : u = toggle t b)
    (x : V s) : F t u (F s t x) = F t' u (F s t' x) := by
  subst ht ht' hu
  exact LinearMap.congr_fun (h.comm s a b ha hb hne) x

include hn hG

/-- **Interlacing split and merge**: at a state of `G` the composite vanishes. -/
theorem comp_eq_zero (Q : IsIdentified part F G ψ k) {r : E.State} {a b : E.Crossing} (hr : r ∈ G)
    (hs : toggle r a ∈ G) (hk : circles r = k) (ha : r a = false) (hb : r b = false)
    (sa : E.IsSelfMeet r a) (sb : E.IsSelfMeet r b) (hab : Interlace r a b) (x : V r) :
    F (toggle r a) (toggle (toggle r a) b) (F r (toggle r a) x) = 0 := by
  rcases (show k ≤ 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h1 | h2 | h3
  · refine LinearMap.congr_fun (h.zero_comp r a b ha hb ?_ hab) x
    have := IsGradedCube.one_le_circles r a
    omega
  · exact LinearMap.congr_fun (hG.base r a b hr hs (hk.trans h2) ha hb sa sb hab) x
  have hu : toggle (toggle r a) b ∈ G := hG.down _ hs b hab.2
  have cs := IsGradedCube.circles_split sa
  have cu := IsGradedCube.circles_merge hab.2
  have cb := IsGradedCube.circles_split sb
  obtain ⟨s, hs_eq⟩ : ∃ s, s = toggle r a := ⟨_, rfl⟩
  rw [← hs_eq] at hs hu cs cu ⊢
  obtain ⟨u, hu_eq⟩ : ∃ u, u = toggle s b := ⟨_, rfl⟩
  rw [← hu_eq] at hu cu ⊢
  have nab : ¬ E.IsSelfMeet s b := hs_eq ▸ hab.2
  have bu : Bijective (ψ u) := Q.bijective u hu (by omega)
  have br : Bijective (ψ r) := Q.bijective r hr hk.le
  suffices hW : ∀ f, f ∈ (LinearMap.ker (F s u ∘ₗ F r s)).map (ψ r) by
    obtain ⟨y, hy, e⟩ := hW (ψ r x)
    rw [← br.1 e]
    exact hy
  obtain ⟨T, hT, hconn⟩ := hG.into r hr
  refine mem_of_splits T hT hconn _ ?_ fun d hd hdm => ?_
  · -- the unit
    obtain ⟨θ, hθ, hθ0⟩ := h.exists_ne_zero r 0 le_rfl (by omega)
    refine ⟨θ, ?_, eq_single_of_degree eq_unitLabel_of_degree
      (Q.degree_eq r hr hk.le 0 θ hθ) fun e => hθ0 (br.1 (by rw [e, map_zero]))⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    have hL : F s u (F r s θ) ∈ part u 1 := by
      have := (hn.merge s b ((congrFun hs_eq b).trans ((toggle_of_ne r hab.1.symm).trans hb))
        nab).mem (hs_eq ▸ (hn.split r a ha sa).mem hθ : F r s θ ∈ part s (0 + 1))
      rw [← hu_eq] at this
      simpa using this
    refine bu.1 ?_
    rw [map_zero]
    funext ℓ
    rw [Pi.zero_apply]
    by_cases hd1 : (degree ℓ.1 : ℤ) = 1
    swap
    · rw [← Q.degree_eq u hu (by omega) 1 _ hL, degreeProj_apply, if_neg hd1]
    obtain ⟨T', hT', hconn'⟩ := hG.out u hu
    refine apply_eq_zero_of_stdMap_eq_zero T' hT' hconn' (fun e he hem => ?_) fun e => ?_
    swap
    · have := degree_top_circles (p := p) u
      subst e
      omega
    have hue := hT' e he
    have neb : e ≠ b := fun q => by
      subst q
      rw [hu_eq, hs_eq, toggle_self, toggle_of_ne r hab.1.symm, hb] at hue
      simp at hue
    have nea : e ≠ a := fun q => by
      subst q
      rw [hu_eq, hs_eq, toggle_of_ne _ hab.1, toggle_self, ha] at hue
      simp at hue
    have hse : s e = false := by
      rwa [hu_eq, toggle_of_ne _ neb] at hue
    have hre : r e = false := by
      rwa [hs_eq, toggle_of_ne _ nea] at hse
    have hsb : s b = false := by rw [hs_eq, toggle_of_ne _ hab.1.symm, hb]
    have cu' := IsGradedCube.circles_merge hem
    have es : toggle (toggle u e) b = toggle s e := by
      rw [hu_eq, toggle_comm s b e, toggle_toggle]
    have k1 := circles_toggle_cases s e
    have k2 := circles_toggle_cases (toggle u e) b
    rw [es] at k2
    have cse : circles (toggle s e) = k ∧ E.IsSelfMeet (toggle u e) b := by
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;>
        first | omega | exact ⟨by omega, k2.1⟩
    have mse : ¬ E.IsSelfMeet s e := by
      rcases k1 with k1 | k1
      · omega
      · exact k1.1
    have hse' : toggle s e ∈ G := hG.down s hs e mse
    have mre : ¬ E.IsSelfMeet r e := fun hre' => by
      -- otherwise the three changes back from the last state would interlace
      have c1 := IsGradedCube.circles_split hre'
      have k3 := circles_toggle_cases (toggle r b) e
      have k4 := circles_toggle_cases (toggle u e) a
      have k5 := circles_toggle_cases u a
      have k6 := circles_toggle_cases (toggle s e) a
      have eb : toggle u a = toggle r b := by
        rw [hu_eq, hs_eq, toggle_comm (toggle r a) b a, toggle_toggle]
      have ee : toggle (toggle u e) a = toggle (toggle r b) e := by
        rw [toggle_comm, eb]
      have ea : toggle (toggle s e) a = toggle r e := by
        rw [hs_eq, toggle_comm (toggle r a) e a, toggle_toggle]
      rw [ee] at k4
      rw [eb] at k5
      rw [ea] at k6
      have s5 : E.IsSelfMeet u a := by rcases k5 with k5 | k5 <;> first | omega | exact k5.1
      have s6 : E.IsSelfMeet (toggle s e) a := by
        rcases k6 with k6 | k6 <;> first | omega | exact k6.1
      have := isSelfMeet_toggle_toggle (a := e) (d := b) (b := a)
        ((isSelfMeet_toggle_self u e).2 hem) cse.2
        (by
          rw [toggle_toggle]
          have k7 := circles_toggle_cases u b
          rw [show toggle u b = s by rw [hu_eq, toggle_toggle]] at k7
          rcases k7 with k7 | k7 <;> first | omega | exact k7.1)
        (by rw [toggle_toggle]; exact s5) (by rw [es]; exact s6)
      rw [toggle_toggle, hu_eq, toggle_toggle] at this
      have := IsGradedCube.circles_split this
      rw [show toggle s a = r by rw [hs_eq, toggle_toggle]] at this
      omega
    have cre := IsGradedCube.circles_merge mre
    rw [← Q.isNatural rfl hu (hG.down u hu e hem) hue (by omega) (by omega),
      h.square hsb hse neb.symm hu_eq rfl rfl,
      h.square ha hre nea.symm hs_eq rfl rfl]
    have e3 : toggle s e = toggle (toggle r e) a := by rw [hs_eq, toggle_comm]
    have e4 : toggle u e = toggle (toggle s e) b := by rw [hu_eq, toggle_comm]
    rw [Q.isNatural e4 hse' (hG.down u hu e hem) (by rw [toggle_of_ne _ neb.symm, hsb])
        (by omega) (by omega),
      Q.isNatural e3 (hG.down r hr e mre) hse' (by rw [toggle_of_ne _ nea.symm, ha])
        (by omega) (by omega),
      Q.isNatural rfl hr (hG.down r hr e mre) hre hk.le (by omega),
      ← stdMap_square ha hre nea.symm hs_eq rfl rfl,
      ← stdMap_square hsb hse neb.symm hu_eq rfl rfl]
    rw [show stdMap p s u (stdMap p r s (ψ r θ)) = 0 from ?_, map_zero]
    rw [hu_eq, hs_eq]
    exact stdMap_split_merge ha hb hab.1 sa sb hab.2 _
  · -- the images of splits
    have hda : d ≠ a := fun q => by subst q; simpa [ha] using hT _ hd
    have hdb : d ≠ b := fun q => by subst q; simpa [hb] using hT _ hd
    have hq : toggle r d ∈ G := hG.down r hr d hdm
    have cq := IsGradedCube.circles_merge hdm
    obtain ⟨q, hq_eq⟩ : ∃ q, q = toggle r d := ⟨_, rfl⟩
    rw [← hq_eq] at hq cq ⊢
    intro g
    have hr_eq : r = toggle q d := by rw [hq_eq, toggle_toggle]
    have hqd : q d = false := by rw [hq_eq, toggle_self, hT d hd]; rfl
    have hqa : q a = false := by rw [hq_eq, toggle_of_ne r hda.symm, ha]
    have hqb : q b = false := by rw [hq_eq, toggle_of_ne r hdb.symm, hb]
    have sqd : E.IsSelfMeet q d := by
      rw [hq_eq]
      exact (isSelfMeet_toggle_self r d).2 hdm
    obtain ⟨y, rfl⟩ := (Q.bijective q hq (by omega)).2 g
    refine ⟨F q r y, ?_, Q.isNatural hr_eq hq hr hqd (by omega) hk.le y⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    have es : s = toggle (toggle q a) d := by rw [hs_eq, hr_eq, toggle_comm]
    have k1 := circles_toggle_cases q a
    have k2 := circles_toggle_cases (toggle q a) d
    have k3 := circles_toggle_cases q b
    have k4 := circles_toggle_cases (toggle q b) d
    rw [← es] at k2
    rw [toggle_comm q b d, ← hr_eq] at k4
    have sqa : E.IsSelfMeet q a ∧ E.IsSelfMeet (toggle q a) d ∧ circles (toggle q a) = k := by
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;>
        first | omega | exact ⟨k1.1, k2.1, by omega⟩
    have sqb : E.IsSelfMeet q b := by
      rcases k3 with k3 | k3
      · exact k3.1
      · rcases k4 with k4 | k4 <;> omega
    have mq' : ¬ E.IsSelfMeet (toggle q a) b := fun hsm => by
      have := isSelfMeet_toggle_toggle sqa.1 sqd sqa.2.1 hsm (by rwa [← hr_eq])
      rw [← es] at this
      exact nab this
    have hq' : toggle q a ∈ G := by
      have e : toggle q a = toggle s d := by rw [es, toggle_toggle]
      rw [e]
      refine hG.down s hs d ?_
      rw [es]
      exact fun hsm => (isSelfMeet_toggle_self _ d).1 hsm sqa.2.1
    have hq'' : toggle (toggle q a) b ∈ G := hG.down _ hq' b mq'
    have cq'' := IsGradedCube.circles_merge mq'
    have hsb : (toggle q a) b = false := by rw [toggle_of_ne q hab.1.symm, hqb]
    have hsd : (toggle q a) d = false := by rw [toggle_of_ne q hda, hqd]
    have hu' : u = toggle (toggle (toggle q a) b) d := by rw [hu_eq, es, toggle_comm]
    refine bu.1 ?_
    rw [map_zero, h.square hqd hqa hda hr_eq rfl (hs_eq.trans (by rw [hr_eq])),
      h.square hsd hsb hdb es rfl hu_eq,
      Q.isNatural hu' hq'' hu (by rw [toggle_of_ne _ hdb, hsd]) (by omega) (by omega),
      Q.isNatural rfl hq' hq'' hsb (by omega) (by omega),
      Q.isNatural rfl hq hq' hqa (by omega) (by omega),
      ← stdMap_square hsd hsb hdb es rfl hu_eq,
      ← stdMap_square hqd hqa hda hr_eq rfl (hs_eq.trans (by rw [hr_eq]))]
    rw [hu_eq, hs_eq]
    exact stdMap_split_merge ha hb hab.1 sa sb hab.2 _

/-- A split into a state followed by a merge out of it. -/
theorem natural_split_merge (Q : IsIdentified part F G ψ k) {r s : E.State} {d c : E.Crossing}
    (hs_eq : s = toggle r d) (hr : r ∈ G) (hs : s ∈ G) (hk : circles r = k) (hd : r d = false)
    (sd : E.IsSelfMeet r d) (hc : s c = false) (mc : ¬ E.IsSelfMeet s c) (y : V r) :
    ψ (toggle s c) (F s (toggle s c) (F r s y)) =
      stdMap p s (toggle s c) (stdMap p r s (ψ r y)) := by
  subst hs_eq
  have hcd : c ≠ d := fun e => by
    subst e
    rw [toggle_self, hd] at hc
    simp at hc
  have hrc : r c = false := by rwa [toggle_of_ne r hcd] at hc
  have cs := IsGradedCube.circles_split sd
  have cu := IsGradedCube.circles_merge mc
  by_cases src : E.IsSelfMeet r c
  · rw [h.comp_eq_zero hn hG Q hr hs hk hd hrc sd src ⟨hcd.symm, mc⟩, map_zero,
      stdMap_split_merge hd hrc hcd.symm sd src mc]
  · have cr' := IsGradedCube.circles_merge src
    have hr' : toggle r c ∈ G := hG.down r hr c src
    have hu : toggle (toggle r d) c ∈ G := hG.down _ hs c mc
    rw [h.square hd hrc hcd.symm rfl rfl rfl,
      Q.isNatural (c := d) (toggle_comm r d c) hr' hu (by rw [toggle_of_ne r hcd.symm, hd])
        (by omega) (by omega),
      Q.isNatural rfl hr hr' hrc hk.le (by omega),
      ← stdMap_square hd hrc hcd.symm rfl rfl rfl]

/-- Every function at a state has the same images under its merges as a vector. -/
theorem exists_merges_eq (Q : IsIdentified part F G ψ k) {s : E.State} (hs : s ∈ G)
    (hk : circles s = k + 1) (f : Std p s) :
    ∃ x, ∀ c, s c = false → ¬ E.IsSelfMeet s c →
      ψ (toggle s c) (F s (toggle s c) x) = stdMap p s (toggle s c) f := by
  let W : Submodule (ZMod 2) (Std p s) :=
    { carrier := {f | ∃ x, ∀ c, s c = false → ¬ E.IsSelfMeet s c →
        ψ (toggle s c) (F s (toggle s c) x) = stdMap p s (toggle s c) f}
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, fun c hc hm => by rw [map_add, map_add, map_add, hx c hc hm, hy c hc hm]⟩
      zero_mem' := ⟨0, fun c _ _ => by rw [map_zero, map_zero, map_zero]⟩
      smul_mem' := by
        rintro a f ⟨x, hx⟩
        exact ⟨a • x, fun c hc hm => by rw [map_smul, map_smul, map_smul, hx c hc hm]⟩ }
  obtain ⟨T, hT, hconn⟩ := hG.into s hs
  refine mem_of_splits T hT hconn W ?_ (fun d hd hdm g => ?_) f
  · obtain ⟨θ, hθ, hθ0⟩ := h.exists_ne_zero s 0 le_rfl (by omega)
    refine ⟨θ, fun c hc hm => ?_⟩
    have hu := hG.down s hs c hm
    have cu : circles (toggle s c) ≤ k := by
      have := IsGradedCube.circles_merge hm
      omega
    have hσ := hn.merge s c hc hm
    have dis := hσ.disjoint_ker (h.iSup_part s) (h.iSupIndep_part _)
      (h.surjective _ _ hc hm) (h.finrank_extreme s 0 (Or.inl rfl))
      (h.part_ne_bot _ _ (by omega) (by omega))
    have hy0 : F s (toggle s c) θ ≠ 0 := fun e =>
      hθ0 (Submodule.disjoint_def.1 dis θ hθ (LinearMap.mem_ker.2 e))
    have hy : F s (toggle s c) θ ∈ part (toggle s c) 0 := by simpa using hσ.mem hθ
    have d0 : degreeProj s 0 (Pi.single (unitLabel (p := p) s) 1) =
        Pi.single (unitLabel s) 1 := by
      funext ℓ
      rw [degreeProj_apply]
      rcases eq_or_ne ℓ (unitLabel s) with rfl | hℓ
      · rw [if_pos (by rw [degree_unitLabel]; rfl)]
      · rw [Pi.single_eq_of_ne hℓ, ite_self]
    have d1 : degreeProj (toggle s c) 0 (stdMap p s (toggle s c) (Pi.single (unitLabel s) 1)) =
        stdMap p s (toggle s c) (Pi.single (unitLabel s) 1) := by
      have e := stdMap_degreeProj (p := p) hc (toggle_of_false hc) (Or.inl ⟨hm, rfl⟩) 0
        (Pi.single (unitLabel s) 1)
      rw [d0, add_zero] at e
      exact e.symm
    rw [eq_single_of_degree eq_unitLabel_of_degree d1 fun e => one_ne_zero
        ((stdMap_unit hc (toggle_of_false hc) hm).symm.trans (congrFun e _)),
      eq_single_of_degree eq_unitLabel_of_degree (Q.degree_eq _ hu cu 0 _ hy)
        fun e => hy0 ((Q.bijective _ hu cu).1 (by rw [e, map_zero]))]
  · have cr := IsGradedCube.circles_merge hdm
    have hr : toggle s d ∈ G := hG.down s hs d hdm
    obtain ⟨y, rfl⟩ := (Q.bijective _ hr (by omega)).2 g
    exact ⟨F (toggle s d) s y, fun c hc hm =>
      h.natural_split_merge hn hG Q (toggle_toggle s d).symm hr hs (by omega)
        (by rw [toggle_self, hT d hd]; rfl) ((isSelfMeet_toggle_self s d).2 hdm) hc hm y⟩

/-- The maps at a state with one circle more. -/
theorem exists_level (Q : IsIdentified part F G ψ k) {s : E.State} (hs : s ∈ G)
    (hk : circles s = k + 1) :
    ∃ φ : V s →ₗ[ZMod 2] Std p s, Bijective φ ∧
      (∀ j, ∀ x ∈ part s j, degreeProj s j (φ x) = φ x) ∧
      ∀ c, s c = false → ¬ E.IsSelfMeet s c → ∀ x,
        ψ (toggle s c) (F s (toggle s c) x) = stdMap p s (toggle s c) (φ x) := by
  classical
  have := h.finite s
  obtain ⟨S, hS⟩ : ∃ S : Std p s →ₗ[ZMod 2] (c : {c // s c = false ∧ ¬ E.IsSelfMeet s c}) →
      Std p (toggle s c.1), ∀ f c, S f c = stdMap p s (toggle s c.1) f :=
    ⟨LinearMap.pi fun c => stdMap p s (toggle s c.1), fun _ _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : V s →ₗ[ZMod 2] (c : {c // s c = false ∧ ¬ E.IsSelfMeet s c}) →
      Std p (toggle s c.1), ∀ x c, J x c = ψ (toggle s c.1) (F s (toggle s c.1) x) :=
    ⟨LinearMap.pi fun c => ψ (toggle s c.1) ∘ₗ F s (toggle s c.1), fun _ _ => rfl⟩
  have hcm : ∀ c : {c // s c = false ∧ ¬ E.IsSelfMeet s c},
      toggle s c.1 ∈ G ∧ circles (toggle s c.1) = k := fun c => by
    have := IsGradedCube.circles_merge c.2.2
    exact ⟨hG.down s hs _ c.2.2, by omega⟩
  -- the top degree is killed on both sides
  have hJtop : part s k ≤ LinearMap.ker J := fun x hx => by
    refine LinearMap.mem_ker.2 (funext fun c => ?_)
    have hy := (hn.merge s c.1 c.2.1 c.2.2).mem hx
    rw [h.part_eq_bot (toggle s c.1) ((k : ℤ) + 0) (Or.inr (by
        have := (hcm c).2
        have := IsGradedCube.one_le_circles (toggle s c.1) c.1
        omega)), Submodule.mem_bot] at hy
    rw [hJ, hy, map_zero, Pi.zero_apply]
  have hkerS : LinearMap.ker S ≤ Submodule.span (ZMod 2) {Pi.single (topLabel s) 1} := by
    intro f hf
    obtain ⟨T, hT, hconn⟩ := hG.out s hs
    refine Submodule.mem_span_singleton.2 ⟨f (topLabel s), funext fun ℓ => ?_⟩
    rcases eq_or_ne ℓ (topLabel s) with rfl | hℓ
    · simp
    rw [Pi.smul_apply, Pi.single_eq_of_ne hℓ, smul_zero]
    exact (apply_eq_zero_of_stdMap_eq_zero T hT hconn (fun c hc hm =>
      (hS f ⟨c, hT c hc, hm⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hf) _)) hℓ).symm
  -- the images of the standard cube are reached
  have hle : LinearMap.range S ≤ LinearMap.range J := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨x, hx⟩ := h.exists_merges_eq hn hG Q hs hk f
    exact ⟨x, funext fun c => by rw [hS, hJ]; exact hx c.1 c.2.1 c.2.2⟩
  -- so the joint images agree and only the top is killed
  have top1 : finrank (ZMod 2) (part s k) = 1 := h.finrank_extreme s k (Or.inr (by omega))
  have rS := LinearMap.finrank_range_add_finrank_ker S
  have rJ := LinearMap.finrank_range_add_finrank_ker J
  have dS : finrank (ZMod 2) (LinearMap.ker S) ≤ 1 :=
    (Submodule.finrank_mono hkerS).trans
      (finrank_span_singleton (single_ne_zero (p := p) (topLabel s))).le
  have dJ : 1 ≤ finrank (ZMod 2) (LinearMap.ker J) := top1 ▸ Submodule.finrank_mono hJtop
  rw [finrank_std] at rS
  change _ = 2 ^ (circles s - 1) at rS
  rw [h.finrank_space] at rJ
  have heq : LinearMap.range S = LinearMap.range J :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have rSJ := congrArg (fun W : Submodule (ZMod 2) _ => finrank (ZMod 2) W) heq
  have hker : part s k = LinearMap.ker J :=
    Submodule.eq_of_le_of_finrank_le hJtop (by omega)
  -- the map
  let b := Module.Free.chooseBasis (ZMod 2) (V s)
  have hlift : ∀ i, ∃ f, S f = J (b i) := fun i => by
    rw [← LinearMap.mem_range, heq]
    exact LinearMap.mem_range_self _ _
  choose g hg using hlift
  let φ₀ : V s →ₗ[ZMod 2] Std p s := b.constr (ZMod 2) g
  have hφ₀ : ∀ x, S (φ₀ x) = J x := fun x => by
    have : S ∘ₗ φ₀ = J := b.ext fun i => by
      rw [LinearMap.comp_apply, show φ₀ (b i) = g i from b.constr_basis (ZMod 2) g i, hg i]
    exact LinearMap.congr_fun this x
  let τ : part s k ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (top1.trans (finrank_self (ZMod 2)).symm)
  let f : ∀ j, part s j →ₗ[ZMod 2] Std p s := fun j =>
    if e : j = k then
      ((LinearMap.toSpanSingleton (ZMod 2) _ (Pi.single (topLabel s) 1)) ∘ₗ τ.toLinearMap) ∘ₗ
        (LinearEquiv.ofEq _ _ (by rw [e])).toLinearMap
    else degreeProj s j ∘ₗ φ₀ ∘ₗ (part s j).subtype
  let dec := LinearEquiv.ofBijective (DirectSum.coeLinearMap (part s)) (h.internal s)
  let φ : V s →ₗ[ZMod 2] Std p s :=
    DirectSum.toModule (ZMod 2) ℤ _ f ∘ₗ dec.symm.toLinearMap
  have hφ : ∀ j (x : part s j), φ x = f j x := fun j x => by
    have e : dec.symm (x : V s) = DirectSum.lof (ZMod 2) ℤ _ j x := by
      rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
      exact (DirectSum.coeLinearMap_of (part s) j x).symm
    simp [φ, e, DirectSum.toModule_lof]
  have hdeg : ∀ j, ∀ x ∈ part s j, degreeProj s j (φ x) = φ x := fun j x hx => by
    rw [show φ x = f j ⟨x, hx⟩ from hφ j ⟨x, hx⟩]
    by_cases e : j = k
    · subst e
      simp only [f, dite_true, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
        degreeProj_topLabel s (show (circles s : ℤ) = (k : ℤ) + 1 by omega)]
    · simp only [f, dif_neg e, LinearMap.comp_apply]
      funext ℓ
      simp only [degreeProj_apply]
      split_ifs <;> rfl
  have hnat : ∀ c : {c // s c = false ∧ ¬ E.IsSelfMeet s c}, ∀ x,
      ψ (toggle s c.1) (F s (toggle s c.1) x) = stdMap p s (toggle s c.1) (φ x) := fun c x => by
    have hx : x ∈ iSup (part s) := by rw [h.iSup_part]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      rw [show φ x = f j ⟨x, hx⟩ from hφ j ⟨x, hx⟩]
      by_cases e : j = k
      · subst e
        simp only [f, dite_true, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
          stdMap_merge_top c.2.1 c.2.2, smul_zero]
        rw [← hJ, LinearMap.mem_ker.1 (hJtop hx), Pi.zero_apply]
      · simp only [f, dif_neg e, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [stdMap_degreeProj c.2.1 (toggle_of_false c.2.1) (Or.inl ⟨c.2.2, rfl⟩),
          show stdMap p s (toggle s c.1) (φ₀ x) = ψ _ (F s (toggle s c.1) x) by
            rw [← hS, hφ₀, hJ],
          Q.degree_eq _ (hcm c).1 (hcm c).2.le _ _ ((hn.merge s c.1 c.2.1 c.2.2).mem hx)]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
  refine ⟨φ, ?_, hdeg, fun c hc hm => hnat ⟨c, hc, hm⟩⟩
  have inj : Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hJx : x ∈ part s k := by
      rw [hker, LinearMap.mem_ker]
      funext c
      rw [hJ, hnat c x, hx, map_zero, Pi.zero_apply]
    have e := congrFun ((hφ k ⟨x, hJx⟩).symm.trans hx) (topLabel s)
    simp [f] at e
    exact e
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h.finrank_space, finrank_std])).1 inj⟩

/-- A split into a state with one circle more. -/
theorem natural_split (Q : IsIdentified part F G ψ k) {r s : E.State} {d : E.Crossing}
    (hs_eq : s = toggle r d) (hr : r ∈ G) (hs : s ∈ G) (hk : circles r = k) (hd : r d = false)
    (sd : E.IsSelfMeet r d) {φ : V s →ₗ[ZMod 2] Std p s} (hφ : Injective φ)
    (hdeg : ∀ j, ∀ x ∈ part s j, degreeProj s j (φ x) = φ x)
    (hnat : ∀ c, s c = false → ¬ E.IsSelfMeet s c → ∀ x,
      ψ (toggle s c) (F s (toggle s c) x) = stdMap p s (toggle s c) (φ x)) (y : V r) :
    φ (F r s y) = stdMap p r s (ψ r y) := by
  obtain ⟨T, hT, hconn⟩ := hG.out s hs
  have cs : circles s = k + 1 := by rw [hs_eq, IsGradedCube.circles_split sd, hk]
  have hshift : IsShift (F r s) (part r) (part s) 1 := hs_eq ▸ hn.split r d hd sd
  have hoff : ∀ z, ∀ ℓ, ℓ ≠ topLabel s →
      (φ (F r s z) - stdMap p r s (ψ r z)) ℓ = 0 := fun z ℓ hℓ => by
    refine apply_eq_zero_of_stdMap_eq_zero T hT hconn (fun c hc hm => ?_) hℓ
    rw [map_sub, ← hnat c (hT c hc) hm,
      h.natural_split_merge hn hG Q hs_eq hr hs hk hd sd (hT c hc) hm, sub_self]
  have hy : y ∈ iSup (part r) := by rw [h.iSup_part]; trivial
  induction hy using Submodule.iSup_induction' with
  | mem j x hx =>
    have d1 := hdeg _ _ (hshift.mem hx)
    have d2 : degreeProj s (j + 1) (stdMap p r s (ψ r x)) = stdMap p r s (ψ r x) := by
      rw [← stdMap_degreeProj hd (by rw [hs_eq, toggle_of_false hd]) (Or.inr ⟨sd, rfl⟩),
        Q.degree_eq r hr hk.le j x hx]
    have key : ∀ ℓ, ℓ ≠ topLabel s ∨ j + 1 ≠ k → φ (F r s x) ℓ = stdMap p r s (ψ r x) ℓ := by
      intro ℓ hℓ
      rcases eq_or_ne ℓ (topLabel s) with rfl | hne
      · have hj : (degree (topLabel (p := p) s).1 : ℤ) ≠ j + 1 := by
          have := degree_top_circles (p := p) s
          have := hℓ.resolve_left (fun q => q rfl)
          omega
        rw [← d1, ← d2, degreeProj_apply, degreeProj_apply, if_neg hj, if_neg hj]
      · exact sub_eq_zero.1 (hoff x ℓ hne)
    by_cases hj : j + 1 = k
    swap
    · exact funext fun ℓ => key ℓ (Or.inr hj)
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hrd : toggle r d d = true := by rw [toggle_self, hd]; rfl
    have ex : ψ r x = Pi.single (topLabel r) 1 :=
      eq_single_of_degree (fun ℓ e => eq_topLabel_of_degree ℓ (by omega) e)
        (Q.degree_eq r hr hk.le j x hx)
        fun e => hx0 ((Q.bijective r hr hk.le).1 (by rw [e, map_zero]))
    rw [eq_single_of_degree (fun ℓ e => eq_topLabel_of_degree ℓ (by omega) e) d1
        fun e => hx0 (by
          have := h.injective r d hd sd
          rw [← hs_eq] at this
          exact this ((hφ (e.trans (map_zero φ).symm)).trans (map_zero _).symm)),
      eq_single_of_degree (fun ℓ e => eq_topLabel_of_degree ℓ (by omega) e) d2 fun e =>
        one_ne_zero ((stdMap_top hd (by rw [hs_eq, toggle_of_false hd]) sd).symm.trans
          (congrFun (ex ▸ e) (topLabel s)))]
  | zero => simp
  | add x z _ _ hx hz => simp [hx, hz]

/-- The identification up to each number of circles. -/
theorem exists_isIdentified (k : ℕ) :
    ∃ ψ : ∀ s, V s →ₗ[ZMod 2] Std p s, IsIdentified part F G ψ k := by
  classical
  induction k with
  | zero =>
    have hpos : ∀ s : E.State, 0 < circles s := fun s =>
      Fintype.card_pos_iff.2 ⟨E.circleOf s p⟩
    exact ⟨fun _ => 0, fun s _ hk => absurd hk (not_le.2 (hpos s)),
      fun s _ hk => absurd hk (not_le.2 (hpos s)), fun s _ _ _ _ hk => absurd hk (not_le.2 (hpos s))⟩
  | succ k ih =>
    obtain ⟨ψ, Q⟩ := ih
    let ψ' : ∀ s, V s →ₗ[ZMod 2] Std p s := fun s =>
      if hs : s ∈ G ∧ circles s = k + 1 then (h.exists_level hn hG Q hs.1 hs.2).choose else ψ s
    have hold : ∀ s, circles s ≤ k → ψ' s = ψ s := fun s hs => dif_neg fun e => by omega
    have hnew : ∀ s ∈ G, circles s = k + 1 → Bijective (ψ' s) ∧
        (∀ j, ∀ x ∈ part s j, degreeProj s j (ψ' s x) = ψ' s x) ∧
        ∀ c, s c = false → ¬ E.IsSelfMeet s c → ∀ x,
          ψ (toggle s c) (F s (toggle s c) x) = stdMap p s (toggle s c) (ψ' s x) :=
      fun s hs hk => by
        rw [show ψ' s = (h.exists_level hn hG Q hs hk).choose from dif_pos ⟨hs, hk⟩]
        exact (h.exists_level hn hG Q hs hk).choose_spec
    refine ⟨ψ', fun s hs hk => ?_, fun s hs hk => ?_, fun s c hs ht hc hks hkt x => ?_⟩
    · rcases hk.lt_or_eq with hk | hk
      · rw [hold s (by omega)]
        exact Q.bijective s hs (by omega)
      · exact (hnew s hs hk).1
    · rcases hk.lt_or_eq with hk | hk
      · rw [hold s (by omega)]
        exact Q.degree_eq s hs (by omega)
      · exact (hnew s hs hk).2.1
    rcases circles_toggle_cases s c with ⟨sc, e⟩ | ⟨mc, e⟩
    · rw [hold s (by omega)]
      rcases hkt.lt_or_eq with hk | hk
      · rw [hold _ (by omega)]
        exact Q.natural s c hs ht hc (by omega) (by omega) x
      · obtain ⟨hb, hd, hm⟩ := hnew _ ht hk
        exact h.natural_split hn hG Q rfl hs ht (by omega) hc sc hb.1 hd hm x
    · rw [hold (toggle s c) (by omega)]
      rcases hks.lt_or_eq with hk | hk
      · rw [hold s (by omega)]
        exact Q.natural s c hs ht hc (by omega) (by omega) x
      · exact (hnew s hs hk).2.2 c hc mc x

/-- **Rigidity**: on the set of states the cube is the reduced Khovanov cube modulo two. -/
theorem exists_natural :
    ∃ ψ : ∀ s, V s →ₗ[ZMod 2] Std p s, (∀ s ∈ G, Bijective (ψ s)) ∧
      ∀ s c, s ∈ G → toggle s c ∈ G → s c = false → ∀ x,
        ψ (toggle s c) (F s (toggle s c) x) = stdMap p s (toggle s c) (ψ s x) := by
  have hle : ∀ s : E.State, circles s ≤ Fintype.card E.Edge := fun s =>
    Fintype.card_le_of_surjective _ (E.circleOf_surjective s)
  obtain ⟨ψ, Q⟩ := h.exists_isIdentified hn hG (Fintype.card E.Edge)
  exact ⟨ψ, fun s hs => Q.bijective s hs (hle s),
    fun s c hs ht hc => Q.natural s c hs ht hc (hle _) (hle _)⟩

end IsGradedCube

end FloerAnalysis.Rigidity
