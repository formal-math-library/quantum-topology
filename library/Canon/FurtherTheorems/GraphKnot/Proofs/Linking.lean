/-
Solid tori of the 3-sphere about linked circles.
-/
import Canon.Bridge.Proofs.Manifold.SurgeryCircleMaps
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.CurveSystem
import Canon.FurtherTheorems.GraphKnot.Proofs.SeifertModel

/-!
# Linked circles

A circle in the 3-sphere is linked with another one if some map to the circle, defined off the
other one, has degree different from zero on it.  If two circles are linked with each other, no
essential curve on a torus about one of them is null-homotopic off both.

## Main definitions

* `FurtherTheorems.GraphKnot.IsLinked C D`

## Main results

* `FurtherTheorems.GraphKnot.nullhomotopic_of_isLinked`
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree
open Circle (degree)

namespace FurtherTheorems.GraphKnot

/-- Some map to the circle defined off `C` has degree different from zero on a closed curve
in `D`. -/
def IsLinked (C D : Set SphereThree) : Prop :=
  ∃ (f : SphereThree → Circle) (l : C(Circle, SphereThree)) (d : C(Circle, Circle)),
    ContinuousOn f Cᶜ ∧ (∀ z, l z ∈ D) ∧ (∀ z, d z = f (l z)) ∧ degree d ≠ 0

/-- A curve on the torus is null-homotopic if both of its coordinates have degree zero. -/
theorem nullhomotopic_of_degree_eq_zero {γ : C(Circle, Torus)}
    (h1 : degree (ContinuousMap.fst.comp γ) = 0) (h2 : degree (ContinuousMap.snd.comp γ) = 0) :
    γ.Nullhomotopic := by
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h1
  obtain ⟨ψ, hψ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h2
  refine ⟨(1, 1), ⟨⟨⟨fun q => (Circle.exp ((1 - (q.1 : ℝ)) * φ q.2),
    Circle.exp ((1 - (q.1 : ℝ)) * ψ q.2)), by fun_prop⟩, fun z => ?_, fun z => by simp⟩⟩⟩
  simp only [Icc.coe_zero, sub_zero, one_mul, ← hφ, ← hψ]
  rfl

/-- **Tori about linked circles.**  Let `s` be an open solid torus about the circle `C`, and let
`D` miss the closed unit solid torus.  If `C` and `D` are linked with each other, a curve on the
torus about `C` that is null-homotopic off `C` and `D` is null-homotopic on the torus. -/
theorem nullhomotopic_of_isLinked {s : Circle × ℂ → SphereThree} (hs : IsOpenEmbedding s)
    {C D : Set SphereThree} (hC : C = range fun z => s (z, 0)) (hD : ∀ p, ‖p.2‖ ≤ 1 → s p ∉ D)
    (hCD : IsLinked C D) (hDC : IsLinked D C) (γ : C(Circle, Torus)) (c : C(Circle, ↥(C ∪ D)ᶜ))
    (hc : ∀ z, (c z : SphereThree) = s ((γ z).1, ((γ z).2 : ℂ))) (hn : c.Nullhomotopic) :
    γ.Nullhomotopic := by
  have : SimplyConnectedSpace SphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hcore : ∀ p, s p ∈ C ↔ p.2 = 0 := fun ⟨z, w⟩ => by
    rw [hC]
    exact ⟨fun ⟨z', hz'⟩ => (congrArg Prod.snd (hs.injective hz')).symm,
      fun h0 => ⟨z, congrArg (fun w => s (z, w)) (Eq.symm h0)⟩⟩
  let γ₁ : C(Circle, Circle) := ContinuousMap.fst.comp γ
  let γ₂ : C(Circle, Circle) := ContinuousMap.snd.comp γ
  -- the curve does not run along `C`
  have h1 : degree γ₁ = 0 := by
    obtain ⟨g, l, d, hg, hl, hd, hd0⟩ := hDC
    have hg' : ∀ {A : Type} [TopologicalSpace A] {q : A → Circle × ℂ}, Continuous q →
        (∀ a, ‖(q a).2‖ ≤ 1) → Continuous fun a => g (s (q a)) := fun hq h =>
      hg.comp_continuous (hs.continuous.comp hq) fun a => hD _ (h a)
    let g₀ : C(Circle, Circle) := ⟨fun z => g (s (z, 0)), hg' (by fun_prop) (by simp)⟩
    have hg₀ : degree g₀ ≠ 0 := by
      have hlC : ∀ z, l z ∈ range s := fun z => by
        obtain ⟨z', hz'⟩ := hC ▸ hl z
        exact ⟨_, hz'⟩
      let r : C(Circle, Circle) := ⟨fun z => (hs.isEmbedding.toHomeomorph.symm ⟨l z, hlC z⟩).1,
        by fun_prop⟩
      have hr : ∀ z, s (r z, 0) = l z := fun z => by
        have h2 : s (hs.isEmbedding.toHomeomorph.symm ⟨l z, hlC z⟩) = l z :=
          congrArg Subtype.val (hs.isEmbedding.toHomeomorph.apply_symm_apply ⟨l z, hlC z⟩)
        have h3 := (hcore (hs.isEmbedding.toHomeomorph.symm ⟨l z, hlC z⟩)).1 (h2.symm ▸ hl z)
        have h4 : (r z, (0 : ℂ)) = hs.isEmbedding.toHomeomorph.symm ⟨l z, hlC z⟩ :=
          Prod.ext rfl h3.symm
        exact (congrArg s h4).trans h2
      have h3 : d = g₀.comp r := ContinuousMap.ext fun z => by
        rw [hd, ← hr]
        rfl
      rw [h3, Circle.degree_comp] at hd0
      exact left_ne_zero_of_mul hd0
    let G : C(↥(C ∪ D)ᶜ, Circle) := ⟨fun x => g x, hg.comp_continuous continuous_subtype_val
      fun x hx => x.2 (Or.inr hx)⟩
    have h4 : degree (G.comp c) = degree (g₀.comp γ₁) := by
      refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => g (s ((γ q.2).1,
        ((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((γ q.2).2 : ℂ))), hg' (by fun_prop) fun q => ?_⟩,
          fun z => ?_, fun z => ?_⟩⟩
      · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
          (sub_nonneg.2 q.1.2.2)]
        linarith [q.1.2.1]
      · simp [G, hc]
      · simp [g₀, γ₁]
    rw [Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right G), Circle.degree_comp] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hg₀
  -- and it does not turn around `C`
  have h2 : degree γ₂ = 0 := by
    obtain ⟨f, l, d, hf, hl, hd, hd0⟩ := hCD
    have hf' : ∀ {A : Type} [TopologicalSpace A] {q : A → Circle × ℂ}, Continuous q →
        (∀ a, (q a).2 ≠ 0) → Continuous fun a => f (s (q a)) := fun hq h =>
      hf.comp_continuous (hs.continuous.comp hq) fun a hh => h a ((hcore _).1 hh)
    let m : C(Circle, Circle) := ⟨fun u => f (s (1, (u : ℂ))), hf' (by fun_prop)
      fun u => Circle.coe_ne_zero u⟩
    have hm : degree m ≠ 0 := by
      intro hm
      obtain ⟨F, hF, -⟩ := Circle.exists_extend_solidTorus (h := fun p => f (s p))
        (hf.comp hs.continuous.continuousOn fun p hp hh => hp ((hcore _).1 hh))
        (fun f' hf' => by rw [← hm]; exact congrArg degree (ContinuousMap.ext hf'))
      let E : SphereThree → Circle := Function.extend s F f
      have hEs : ∀ p, E (s p) = F p := fun p => hs.injective.extend_apply F f p
      have hEf : ∀ x ∉ s '' (univ ×ˢ closedBall 0 1), E x = f x := fun x hx => by
        by_cases hxs : x ∈ range s
        · obtain ⟨p, rfl⟩ := hxs
          rw [hEs, hF p (not_lt.1 fun hp =>
            hx ⟨p, ⟨trivial, mem_closedBall_zero_iff.2 hp.le⟩, rfl⟩)]
        · exact Function.extend_apply' _ _ _ hxs
      have hcl : IsClosed (s '' (univ ×ˢ closedBall 0 1)) :=
        ((isCompact_univ.prod (isCompact_closedBall 0 1)).image hs.continuous).isClosed
      have hCs : C ⊆ s '' (univ ×ˢ closedBall 0 1) := fun x hx => by
        obtain ⟨z, rfl⟩ := hC ▸ hx
        exact ⟨(z, 0), ⟨trivial, by simp⟩, rfl⟩
      have hE : Continuous E := continuous_iff_continuousAt.2 fun x => by
        by_cases hx : x ∈ range s
        · obtain ⟨p, rfl⟩ := hx
          rw [← hs.continuousAt_iff, show E ∘ s = F from funext hEs]
          exact F.continuous.continuousAt
        · have hx' : x ∈ (s '' (univ ×ˢ closedBall 0 1))ᶜ := fun h => hx (image_subset_range _ _ h)
          have hfx : ContinuousAt f x := hf.continuousAt (Filter.mem_of_superset
            (hcl.isOpen_compl.mem_nhds hx') (compl_subset_compl.2 hCs))
          exact hfx.congr (Filter.eventuallyEq_of_mem (hcl.isOpen_compl.mem_nhds hx')
            fun y hy => (hEf y hy).symm)
      have hdE : d = (⟨E, hE⟩ : C(SphereThree, Circle)).comp l := ContinuousMap.ext fun z => by
        rw [hd]
        refine (hEf _ ?_).symm
        rintro ⟨p, ⟨-, hp⟩, hpl⟩
        exact hD p (mem_closedBall_zero_iff.1 hp) (hpl ▸ hl z)
      exact hd0 (hdE ▸ Circle.degree_eq_zero_iff_nullhomotopic.2
        ((Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace l).comp_right _))
    let G : C(↥(C ∪ D)ᶜ, Circle) := ⟨fun x => f x, hf.comp_continuous continuous_subtype_val
      fun x hx => x.2 (Or.inl hx)⟩
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h1
    have h4 : degree (G.comp c) = degree (m.comp γ₂) := by
      refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => f (s (Circle.exp ((1 - (q.1 : ℝ)) * φ q.2),
        ((γ q.2).2 : ℂ))), hf' (by fun_prop) fun q => Circle.coe_ne_zero _⟩,
          fun z => ?_, fun z => ?_⟩⟩
      · simp [G, hc, ← hφ, γ₁]
      · simp [m, γ₂]
    rw [Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right G), Circle.degree_comp] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hm
  exact nullhomotopic_of_degree_eq_zero h1 h2

/-- A complex function that vanishes only on `C`, and is a multiple of a power of the parameter on
a closed curve in `D`, shows that `D` is linked with `C`. -/
theorem isLinked_of_coord {C D : Set SphereThree} (F : C(SphereThree, ℂ))
    (hF : ∀ x, F x = 0 → x ∈ C) (l : C(Circle, SphereThree)) (hl : ∀ z, l z ∈ D) {w : ℂ}
    (hw : w ≠ 0) {n : ℤ} (hn : n ≠ 0) (h : ∀ z : Circle, F (l z) = w * ((z ^ n : Circle) : ℂ)) :
    IsLinked C D := by
  have hdir : ∀ v : ℂ, v ≠ 0 → ((Circle.exp v.arg : Circle) : ℂ) = v / ‖v‖ := fun v hv => by
    rw [Circle.coe_exp, eq_div_iff (by simpa using hv), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I v
  have hang : Continuous Real.Angle.toCircle := continuous_coinduced_dom.2 Circle.exp.continuous
  let d : C(Circle, Circle) := ⟨fun z => Circle.exp w.arg ^ (1 : ℤ) * z ^ n, by fun_prop⟩
  refine ⟨fun x => Circle.exp (F x).arg, l, d, fun x hx => ?_, hl, fun z => ?_, ?_⟩
  · exact (ContinuousAt.comp (g := Real.Angle.toCircle) (f := fun x => ((F x).arg : Real.Angle))
      hang.continuousAt ((Complex.continuousAt_arg_coe_angle fun h0 => hx (hF x h0)).comp
        F.continuous.continuousAt)).continuousWithinAt
  · refine Circle.ext ?_
    show ((Circle.exp w.arg ^ (1 : ℤ) * z ^ n : Circle) : ℂ) = (Circle.exp (F (l z)).arg : ℂ)
    rw [h, hdir _ (mul_ne_zero hw (Circle.coe_ne_zero _)), norm_mul, Circle.norm_coe, mul_one,
      zpow_one, Circle.coe_mul, hdir _ hw, div_mul_eq_mul_div]
  · have := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle (Circle.exp w.arg))
      (ContinuousMap.id Circle) 1 n
    rw [Circle.degree_const, Circle.degree_id, mul_zero, zero_add, mul_one] at this
    exact this.trans_ne hn

/-- A rotation comes out of a power with conjugates. -/
theorem conjPow_circle_mul (u : Circle) (w : ℂ) (n : ℤ) :
    Knot.conjPow (u * w) n = ((u ^ n : Circle) : ℂ) * Knot.conjPow w n := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [← Circle.coe_exp] at h
  rw [← h, mul_left_comm, ← Circle.coe_mul, Knot.conjPow_ofReal_mul, Knot.conjPow_ofReal_mul,
    mul_zpow, Circle.coe_mul, mul_left_comm]

/-- Two orbits of a linear circle action on the 3-sphere are linked. -/
theorem isLinked_linearOrbit {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    {p q : SphereThree} (hd : Disjoint (linearOrbit a b p) (linearOrbit a b q)) :
    IsLinked (linearOrbit a b p) (linearOrbit a b q) := by
  have hconj : ∀ n : ℤ, Continuous fun z : ℂ => Knot.conjPow z n := fun n => by
    unfold Knot.conjPow
    split_ifs <;> fun_prop
  let F : C(SphereThree, ℂ) := ⟨fun x =>
    Knot.conjPow (firstCoord x) b * Knot.conjPow (secondCoord p) a -
      Knot.conjPow (secondCoord x) a * Knot.conjPow (firstCoord p) b,
    (((hconj b).comp continuous_firstCoord).mul continuous_const).sub
      (((hconj a).comp continuous_secondCoord).mul continuous_const)⟩
  have hF : ∀ x, F x = 0 → x ∈ linearOrbit a b p := by
    intro x hx
    obtain ⟨⟨r, u, v⟩, rfl⟩ := Knot.surjective_joinPoint x
    obtain ⟨⟨s, u', v'⟩, rfl⟩ := Knot.surjective_joinPoint p
    have hx' : Knot.conjPow ((r : ℝ) * u) b * Knot.conjPow ((√(1 - (s : ℝ) ^ 2) : ℝ) * v') a =
        Knot.conjPow ((√(1 - (r : ℝ) ^ 2) : ℝ) * v) a * Knot.conjPow ((s : ℝ) * u') b := by
      rw [← Knot.coord_one_joinPoint (r, u, v), ← Knot.coord_two_joinPoint (r, u, v),
        ← Knot.coord_one_joinPoint (s, u', v'), ← Knot.coord_two_joinPoint (s, u', v')]
      exact sub_eq_zero.1 hx
    simp only [Knot.conjPow_ofReal_mul] at hx'
    have hn : (r : ℝ) ^ b.natAbs * √(1 - (s : ℝ) ^ 2) ^ a.natAbs =
        √(1 - (r : ℝ) ^ 2) ^ a.natAbs * (s : ℝ) ^ b.natAbs := by
      have h := congrArg norm hx'
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
      rwa [abs_of_nonneg (pow_nonneg r.2.1 _), abs_of_nonneg (pow_nonneg s.2.1 _),
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
    have hlt : ∀ r s : unitInterval, r < s → (r : ℝ) ^ b.natAbs * √(1 - (s : ℝ) ^ 2) ^ a.natAbs <
        (s : ℝ) ^ b.natAbs * √(1 - (r : ℝ) ^ 2) ^ a.natAbs := by
      intro r s hrs
      have hrs' : (r : ℝ) < s := hrs
      have h1 : √(1 - (s : ℝ) ^ 2) < √(1 - (r : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith [s.2.1, s.2.2]) (by nlinarith [r.2.1])
      exact mul_lt_mul'' (pow_lt_pow_left₀ hrs' r.2.1 (by simpa using hb))
        (pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by simpa using ha)) (pow_nonneg r.2.1 _)
        (by positivity)
    have hrs : r = s := by
      rcases lt_trichotomy r s with h | h | h
      · exact absurd (hn.trans (mul_comm _ _)) (hlt r s h).ne
      · exact h
      · exact absurd ((mul_comm _ _).trans hn.symm) (hlt s r h).ne
    refine (Knot.exists_zpow_joinPoint_iff hab ha hb _ _).2 ⟨hrs, ?_⟩
    subst hrs
    by_cases h0 : r = 0
    · exact Or.inl h0
    by_cases h1 : r = 1
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr (Prod.ext rfl ?_))
    have hr0 : 0 < (r : ℝ) := r.2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm)
    have hr1 : (r : ℝ) < 1 := r.2.2.lt_of_ne fun h => h1 (Subtype.ext h)
    have hs0 : 0 < √(1 - (r : ℝ) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hk : (((r : ℝ) ^ b.natAbs * √(1 - (r : ℝ) ^ 2) ^ a.natAbs : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by positivity)
    have huv : u ^ b * v' ^ a = u' ^ b * v ^ a := Circle.ext (mul_left_cancel₀ hk (by
      push_cast at hx' ⊢
      linear_combination hx'))
    exact div_eq_div_iff_mul_eq_mul.2 huv
  have hq : q ∈ linearOrbit a b q := ⟨1, by simp, by simp⟩
  have hpow : ∀ n : ℤ, Continuous fun z : Circle => ((z ^ n : Circle) : ℂ) := fun n =>
    Continuous.comp (g := fun z : Circle => (z : ℂ)) (by fun_prop) (continuous_zpow n)
  have hl : ∀ z : Circle, ‖(z ^ a : Circle) * firstCoord q‖ ^ 2 +
      ‖(z ^ b : Circle) * secondCoord q‖ ^ 2 = 1 := fun z => by
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
      norm_sq_firstCoord_add]
  let l : C(Circle, SphereThree) := ⟨fun z => spherePoint _ _ (hl z),
    continuous_spherePoint ((hpow a).mul continuous_const) ((hpow b).mul continuous_const) hl⟩
  refine isLinked_of_coord F hF l (fun z => ⟨z, by simp [l], by simp [l]⟩) (w := F q)
    (fun h => disjoint_left.1 hd (hF q h) hq) (mul_ne_zero ha hb) fun z => ?_
  simp only [F, l, ContinuousMap.coe_mk, firstCoord_spherePoint, secondCoord_spherePoint,
    conjPow_circle_mul, ← zpow_mul, mul_comm b a]
  ring

/-- A key is linked with the ring. -/
theorem isLinked_ring_key {c : ℂ} (hc : ‖c‖ < 1) :
    IsLinked {x | firstCoord x = 0} {x | secondCoord x = c} := by
  have hc' : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  let r : ℝ := √(1 - ‖c‖ ^ 2)
  have hr : r ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hc'.le
  have h : ∀ z : Circle, ‖(r : ℂ) * z‖ ^ 2 + ‖c‖ ^ 2 = 1 := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  let l : C(Circle, SphereThree) := ⟨fun z => spherePoint (r * z) c (h z),
    continuous_spherePoint (by fun_prop) continuous_const h⟩
  exact isLinked_of_coord ⟨firstCoord, continuous_firstCoord⟩ (fun x hx => hx) l
    (fun z => by simp [l]) (w := r) (by simpa using (Real.sqrt_pos.2 hc').ne') one_ne_zero
    fun z => by simp [l]

/-- The ring is linked with a key. -/
theorem isLinked_key_ring {c : ℂ} (hc : ‖c‖ < 1) :
    IsLinked {x | secondCoord x = c} {x | firstCoord x = 0} := by
  have hc' : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  let F : C(SphereThree, ℂ) := ⟨fun x => secondCoord x -
    ((1 - ‖secondCoord x‖ ^ 2) / (1 - ‖c‖ ^ 2) : ℝ) * c, by
      have := continuous_secondCoord
      fun_prop⟩
  have hl : ∀ z : Circle, ‖(0 : ℂ)‖ ^ 2 + ‖(z : ℂ)‖ ^ 2 = 1 := fun z => by simp [Circle.norm_coe]
  let l : C(Circle, SphereThree) := ⟨fun z => spherePoint 0 z (hl z),
    continuous_spherePoint continuous_const (by fun_prop) hl⟩
  refine isLinked_of_coord F (fun x hx => ?_) l (fun z => by simp [l]) (w := 1) one_ne_zero
    one_ne_zero fun z => ?_
  · set t : ℝ := (1 - ‖secondCoord x‖ ^ 2) / (1 - ‖c‖ ^ 2) with ht
    have hx' : secondCoord x = t * c := sub_eq_zero.1 hx
    have hn : ‖secondCoord x‖ ^ 2 = t ^ 2 * ‖c‖ ^ 2 := by
      rw [hx', norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 := norm_sq_firstCoord_add x
    have ht0 : 0 ≤ t := div_nonneg (by nlinarith [sq_nonneg ‖firstCoord x‖]) hc'.le
    have h3 : (t - 1) * (1 + t * ‖c‖ ^ 2) = 0 := by
      have h4 : t * (1 - ‖c‖ ^ 2) = 1 - ‖secondCoord x‖ ^ 2 := div_mul_cancel₀ _ hc'.ne'
      rw [hn] at h4
      linear_combination h4
    have h5 : t = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by positivity))
    rw [mem_ofPred_eq, hx', h5, Complex.ofReal_one, one_mul]
  · simp only [F, l, ContinuousMap.coe_mk, secondCoord_spherePoint]
    rw [Circle.norm_coe]
    simp

end FurtherTheorems.GraphKnot
