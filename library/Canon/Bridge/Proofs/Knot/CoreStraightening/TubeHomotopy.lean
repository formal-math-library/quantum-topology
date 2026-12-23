/-
Maps supported in tubes are homotopic to the identity.
-/
import Canon.Lemmas.Topology.DisjointlySupportedHomeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Homeomorphisms supported in tubes

A map of the open solid torus which rests outside the unit disc bundle is homotopic to the
identity through such maps: the turn of a point about the axis lifts to the line, as it is nought
outside, and the normal coordinate moves straight.  Hence a homeomorphism supported in finitely
many disjoint closed tubes is homotopic to the identity.

## Main results

* `Canon.CoreStraightening.exists_homotopy_of_eq_id_off_ball`
* `Canon.CoreStraightening.homotopic_id_of_tube`
* `Homeomorph.homotopic_id_of_disjoint_supports`
-/

open Set Function Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon.CoreStraightening

/-- The part of the solid torus at distance at least one from the axis is connected. -/
theorem isPreconnected_norm_snd_ge : IsPreconnected {p : Circle × ℂ | 1 ≤ ‖p.2‖} := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h := ((isPreconnected_univ (α := Circle)).prod
    ((isPreconnected_Ici (a := (1 : ℝ))).prod (isPreconnected_univ (α := Circle)))).image
    (fun q : Circle × ℝ × Circle => (q.1, (q.2.1 : ℂ) * q.2.2)) (by fun_prop)
  convert h using 1
  ext ⟨z, w⟩
  refine ⟨fun hw => ?_, ?_⟩
  · have hw0 : w ≠ 0 := fun h => by norm_num [h] at hw
    refine ⟨(z, ‖w‖, ⟨w / ‖w‖, by simp [Submonoid.unitSphere, hw0]⟩),
      ⟨mem_univ _, hw, mem_univ _⟩, Prod.ext rfl ?_⟩
    show (‖w‖ : ℂ) * (w / ‖w‖) = w
    rw [mul_div_cancel₀ w (by simpa using hw0)]
  · rintro ⟨⟨z, r, u⟩, ⟨-, hr, -⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    exact (show (1 : ℝ) ≤ r from hr).trans (le_abs_self r)

/-- A map of the solid torus which rests outside the unit disc bundle is homotopic to the identity
through maps which rest there. -/
theorem exists_homotopy_of_eq_id_off_ball {φ : Circle × ℂ → Circle × ℂ} (hφc : Continuous φ)
    (hφ : ∀ p, 1 ≤ ‖p.2‖ → φ p = p) :
    ∃ H : I × (Circle × ℂ) → Circle × ℂ, Continuous H ∧ (∀ p, H (0, p) = φ p) ∧
      (∀ p, H (1, p) = p) ∧ ∀ t p, 1 ≤ ‖p.2‖ → H (t, p) = p := by
  -- the turn about the axis, reached along a segment from outside
  let u : Circle × ℂ → Circle := fun p => (φ p).1 * p.1⁻¹
  have hu : Continuous u := hφc.fst.mul (continuous_fst.inv)
  let K : C(I × (Circle × ℂ), Circle) :=
    ⟨fun x => u (x.2.1, ((1 - x.1 : ℝ) : ℂ) * 2 + ((x.1 : ℝ) : ℂ) * x.2.2),
      hu.comp (by fun_prop)⟩
  have hu2 : ∀ z : Circle, u (z, 2) = 1 := fun z => by
    simp only [u, hφ (z, 2) (by norm_num), mul_inv_cancel]
  have hK0 : ∀ p, K (0, p) = Circle.exp ((ContinuousMap.const _ (0 : ℝ)) p) := fun p => by
    simp [K, hu2]
  set Θ := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const _ (0 : ℝ)) hK0
  let θ : Circle × ℂ → ℝ := fun p => Θ (1, p)
  have hθ : Continuous θ := Θ.continuous.comp (by fun_prop)
  have hexp : ∀ p, Circle.exp (θ p) = u p := fun p => by
    have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ hK0) (1, p)
    simpa [K, θ, Θ] using this
  -- outside the turn is nought
  have hθ0 : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → θ p = 0 := by
    intro p hp
    have h2 : θ (1, 2) = 0 := by
      have hconst : ∀ t, K (t, ((1 : Circle), (2 : ℂ))) = 1 := fun t => by
        show u (1, ((1 - t : ℝ) : ℂ) * 2 + ((t : ℝ) : ℂ) * 2) = 1
        rw [show ((1 - t : ℝ) : ℂ) * 2 + ((t : ℝ) : ℂ) * 2 = 2 by push_cast; ring]
        exact hu2 1
      have h := Circle.isCoveringMap_exp.const_of_comp
        (g := fun t : I => Θ (t, ((1 : Circle), (2 : ℂ)))) (Θ.continuous.comp (by fun_prop))
        (fun t t' => by
          have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ hK0)
          rw [show Circle.exp (Θ (t, (1, 2))) = K (t, (1, 2)) from this _,
            show Circle.exp (Θ (t', (1, 2))) = K (t', (1, 2)) from this _, hconst, hconst]) 1 0
      exact h.trans (Circle.isCoveringMap_exp.liftHomotopy_zero K _ hK0 _)
    rw [← h2]
    have hu1 : ∀ q : Circle × ℂ, 1 ≤ ‖q.2‖ → Circle.exp (θ q) = 1 := fun q hq => by
      rw [hexp]
      simp only [u, hφ q hq, mul_inv_cancel]
    exact Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_norm_snd_ge hθ.continuousOn
      (fun q hq q' hq' => (hu1 q hq).trans (hu1 q' hq').symm) hp
      (show (1 : ℝ) ≤ ‖((2 : ℂ))‖ by norm_num)
  refine ⟨fun x => (x.2.1 * Circle.exp ((1 - x.1) * θ x.2),
    (1 - x.1 : ℝ) • (φ x.2).2 + (x.1 : ℝ) • x.2.2), ?_, fun p => ?_, fun p => ?_,
    fun t p hp => ?_⟩
  · exact ((continuous_fst.comp continuous_snd).mul (Circle.exp.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hθ.comp continuous_snd)))).prodMk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hφc.snd.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp continuous_snd)))
  · refine Prod.ext ?_ (by simp)
    show p.1 * Circle.exp ((1 - ((0 : I) : ℝ)) * θ p) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, hexp]
    show p.1 * ((φ p).1 * p.1⁻¹) = (φ p).1
    rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  · refine Prod.ext ?_ (by simp)
    show p.1 * Circle.exp ((1 - ((1 : I) : ℝ)) * θ p) = _
    rw [Set.Icc.coe_one, sub_self, zero_mul, Circle.exp_zero, mul_one]
  · refine Prod.ext (by simp [hθ0 p hp]) ?_
    show (1 - (t : ℝ)) • (φ p).2 + (t : ℝ) • p.2 = p.2
    rw [hφ p hp, ← add_smul, sub_add_cancel, one_smul]

/-- A map which in a tube is one resting outside the unit disc bundle and rests outside the closed
tube is homotopic to the identity. -/
theorem homotopic_id_of_tube {X : Type*} [TopologicalSpace X] [T2Space X] {j : Circle × ℂ → X}
    (hj : IsOpenEmbedding j) {φ : Circle × ℂ → Circle × ℂ} (hφc : Continuous φ)
    (hφ : ∀ p, 1 ≤ ‖p.2‖ → φ p = p) (E : C(X, X)) (hE : ∀ p, E (j p) = j (φ p))
    (hEC : ∀ y ∉ j '' (univ ×ˢ closedBall 0 1), E y = y) :
    E.Homotopic (ContinuousMap.id X) := by
  classical
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_homotopy_of_eq_id_off_ball hφc hφ
  set C := j '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hC : IsClosed C :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hj.continuous).isClosed
  have hCr : C ⊆ range j := image_subset_range _ _
  let G : I × X → X := fun x => if x.2 ∈ C then j (H (x.1, invFun j x.2)) else x.2
  have hinv : ContinuousOn (invFun j) (range j) := by
    refine continuousOn_iff_continuous_domRestrict.2 ((hj.isEmbedding.toHomeomorph.symm.continuous
      ).congr fun y => hj.injective ?_)
    rw [domRestrict_apply, invFun_eq y.2]
    exact congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply y)
  have hD : IsClosed (j '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ :=
    (hj.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have hG : Continuous G := by
    have h₁ : ContinuousOn G (univ ×ˢ C) :=
      (hj.continuous.comp_continuousOn ((hH.comp_continuousOn (continuousOn_fst.prodMk
        ((hinv.mono hCr).comp continuousOn_snd fun x hx => hx.2))))).congr fun x hx => if_pos hx.2
    have h₂ : ContinuousOn G (univ ×ˢ (j '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ) := by
      refine continuousOn_snd.congr fun x hx => ?_
      by_cases hxC : x.2 ∈ C
      · obtain ⟨p, -, hp⟩ := id hxC
        show (if x.2 ∈ C then _ else _) = x.2
        rw [if_pos hxC, ← hp, leftInverse_invFun hj.injective,
          hHfix _ _ (not_lt.1 fun h =>
              hx.2 (hp ▸ mem_image_of_mem j ⟨mem_univ _, by simpa using h⟩))]
      · exact if_neg hxC
    refine continuousOn_univ.1 ((h₁.union_of_isClosed h₂ (isClosed_univ.prod hC)
      (isClosed_univ.prod hD)).mono ?_)
    rintro ⟨t, y⟩ -
    by_cases hy : y ∈ C
    · exact Or.inl ⟨mem_univ _, hy⟩
    · exact Or.inr ⟨mem_univ _, fun h => hy (image_mono
        (prod_mono subset_rfl ball_subset_closedBall) h)⟩
  refine ⟨⟨⟨G, hG⟩, fun y => ?_, fun y => ?_⟩⟩ <;> show (if y ∈ C then _ else _) = _
  · split_ifs with hy
    · obtain ⟨p, -, rfl⟩ := hy
      rw [leftInverse_invFun hj.injective, hH0, hE]
    · exact (hEC y hy).symm
  · split_ifs with hy
    · obtain ⟨p, -, rfl⟩ := hy
      rw [leftInverse_invFun hj.injective, hH1]
      rfl
    · rfl

end Canon.CoreStraightening

/-- A map which on each of finitely many disjoint supports is a homeomorphism resting outside it
and homotopic to the identity, and rests outside all of them, is homotopic to the identity. -/
theorem Homeomorph.homotopic_id_of_disjoint_supports {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (E : ι → X ≃ₜ X) {C : ι → Set X} (hd : Pairwise (Disjoint on C))
    (hE : ∀ i, ∀ x ∉ C i, E i x = x) (hhom : ∀ i, (E i : C(X, X)).Homotopic (ContinuousMap.id X))
    (H : C(X, X)) (hH : ∀ i x, (∀ j, j ≠ i → x ∉ C j) → H x = E i x)
    (hH' : ∀ x, (∀ i, x ∉ C i) → H x = x) : H.Homotopic (ContinuousMap.id X) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ P : C(X, X), P.Homotopic (ContinuousMap.id X) ∧
      (∀ i ∈ s, ∀ x ∈ C i, P x = E i x) ∧ ∀ x, (∀ i ∈ s, x ∉ C i) → P x = x by
    obtain ⟨P, hP, hPC, hP'⟩ := key Finset.univ
    convert hP
    ext x
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      rw [hPC i (Finset.mem_univ i) x hi,
        hH i x fun j hj hxj => disjoint_left.1 (hd hj) hxj hi]
    · rw [hH' x (not_exists.1 h), hP' x fun i _ => not_exists.1 h i]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨ContinuousMap.id X, .refl _, by simp, fun _ _ => rfl⟩
  | @insert a s has ih =>
    obtain ⟨P, hP, hPC, hP'⟩ := ih
    refine ⟨(E a : C(X, X)).comp P, by simpa using (hhom a).comp hP, fun i hi x hx => ?_,
      fun x hx => ?_⟩
    · show E a (P x) = E i x
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hP' x fun j hj hxj =>
          disjoint_left.1 (hd fun e : i = j => has (e ▸ hj)) hx hxj]
      · have hia : i ≠ a := fun e => has (e ▸ hi)
        rw [hPC i hi x hx, hE a _ (disjoint_left.1 (hd hia)
          (Homeomorph.apply_mem_of_eq_id_off (hE i) hx))]
    · show E a (P x) = x
      rw [hP' x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        hE a x (hx a (Finset.mem_insert_self a s))]

end
