/-
Isomorphisms of `Spin^c` structures, extended over smooth curves of a four-manifold.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.SmoothCurves
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Transporter
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Isomorphism

/-!
# Extension over curves

Two `Spin^c` structures of a compact four-manifold that are isomorphic off a closed set of smooth
curves are equivalent: the complement of the curves in a small ball is connected and simply
connected, so the isomorphism extends after multiplication by complex numbers.

## Main results

* `FloerAnalysis.SpinCLift.IsIsoOn.isEquivalent`: the structures are equivalent.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module Filter

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T T' : SpinCLift g oX} {C : Set X}
  {P : T'.Index → T.Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Near every point an isomorphism off the curves is one that is defined there, turned by an
angle. -/
private theorem IsIsoOn.exists_angle (h : IsIsoOn T T' Cᶜ P) (hC : IsClosed C)
    (hCc : LiesOnSmoothCurves (𝓡∂ 4) C) (y : X) :
    ∃ V R, IsOpen V ∧ y ∈ V ∧ IsIsoOn T T' V R ∧ ∃ θ : X → ℝ, ContinuousOn θ (V \ C) ∧
      ∀ k i, ∀ x ∈ T'.baseSet k ∩ T.baseSet i ∩ (V \ C), ∀ q,
        P k i x q = (Complex.exp (θ x * Complex.I) : ℂ) * R k i x q := by
  obtain ⟨U, R, hU, hyU, hR⟩ := exists_isIsoOn_nhds T T' y
  obtain ⟨V, hVU, hV, hyV, -, hlog⟩ := hCc.exists_nhds hC (by simp) (hU.mem_nhds hyU)
  obtain ⟨z, hz, hz1, hP⟩ := (h.mono fun x hx => hx.2 : IsIsoOn T T' (V \ C) P).exists_smul
    (hR.mono fun x hx => hVU hx.1)
  obtain ⟨l, hl, hlz⟩ := hlog z hz fun x hx h0 => by simpa [h0] using hz1 x hx
  refine ⟨V, R, hV, hyV, hR.mono hVU, fun x => (l x).im, Complex.continuous_im.comp_continuousOn hl,
    fun k i x hx q => ?_⟩
  have h0 : (l x).re = 0 := by
    have := hz1 x hx.2
    rwa [← hlz x hx.2, Complex.norm_exp, Real.exp_eq_one_iff] at this
  rw [hP k i x hx, ← hlz x hx.2, show l x = (l x).im * Complex.I from Complex.ext (by simp [h0])
    (by simp)]

variable [CompactSpace X] [T2Space X]

/-- **Extension over curves.** -/
theorem IsIsoOn.isEquivalent (h : IsIsoOn T T' Cᶜ P) (hC : IsClosed C)
    (hCc : LiesOnSmoothCurves (𝓡∂ 4) C) : T.IsEquivalent T' := by
  have hn := fun (y : X) (U : Set X) (hU : U ∈ 𝓝 y) => hCc.exists_nhds hC (by simp) hU
  have hd : Dense Cᶜ := fun y => mem_closure_iff_nhds.2 fun U hU => by
    obtain ⟨V, hVU, -, -, hVC, -⟩ := hn y U hU
    exact hVC.nonempty.mono (inter_subset_inter_left _ hVU)
  choose V R hV hyV hR θ hθ hP using h.exists_angle hC hCc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV
    fun y _ => mem_iUnion.2 ⟨y, hyV y⟩
  set b : X → ℝ := fun x => ∑ᶠ i, ρ i x • θ i x
  have hlim : ∀ y, ∃ a, Tendsto (fun x => θ y x - b x) (𝓝[Cᶜ] y) (𝓝 a) := fun y => by
    refine exists_tendsto_sub_finsum ρ nhdsWithin_le_nhds fun i hi => ?_
    have hyi : y ∈ V i := hρ i ((ρ.mem_fintsupport_iff y i).1 hi)
    obtain ⟨t, ht, ht1, hRt⟩ := ((hR i).mono inter_subset_left).exists_smul
      ((hR y).mono (inter_subset_right (s := V i)))
    have hm : V i ∩ V y ∈ 𝓝 y := inter_mem ((hV i).mem_nhds hyi) ((hV y).mem_nhds (hyV y))
    have hw : Tendsto (fun x => Complex.exp ((θ y x - θ i x : ℝ) * Complex.I)) (𝓝[Cᶜ] y)
        (𝓝 (t y)) := by
      refine ((ht.continuousAt hm).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with x hx hxm
      obtain ⟨k, hk⟩ := T'.exists_mem_baseSet x
      obtain ⟨j, hj⟩ := T.exists_mem_baseSet x
      have h0 : R y k j x 1 ≠ 0 := fun h0 => by
        have := ((hR y).isSpinCMap k j x ⟨⟨hk, hj⟩, hxm.2⟩).norm_apply 1
        simp [h0] at this
      have h1 := hP y k j x ⟨⟨hk, hj⟩, hxm.2, hx⟩ 1
      rw [hP i k j x ⟨⟨hk, hj⟩, hxm.1, hx⟩, hRt k j x ⟨⟨hk, hj⟩, hxm⟩, ← mul_assoc,
        ← Quaternion.coeComplex_mul] at h1
      have h2 := Quaternion.ofComplex.toRingHom.injective (mul_right_cancel₀ h0 h1)
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← h2, mul_div_cancel_left₀ _
        (Complex.exp_ne_zero _)]
    obtain ⟨a, ha⟩ := exists_tendsto_log (A := Cᶜ) (fun U hU => by
        obtain ⟨W, hWU, hWo, hyW, hW, -⟩ := hn y U hU
        exact ⟨W, hWo.mem_nhds hyW, hWU, hW.isPreconnected⟩) hm
      ((Complex.continuous_ofReal.comp_continuousOn (((hθ y).mono fun x hx => ⟨hx.1.2, hx.2⟩).sub
        ((hθ i).mono fun x hx => ⟨hx.1.1, hx.2⟩))).mul continuousOn_const)
      (fun h0 => by simpa [h0] using ht1 y ⟨hyi, hyV y⟩) hw
    exact ⟨a.im, ((Complex.continuous_im.tendsto a).comp ha).congr fun x => by simp⟩
  choose a ha using hlim
  let L : ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun z => ContinuousLinearMap.mul ℝ ℍ[ℝ] z
  have hL : Continuous L := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  let Q : T'.Index → T.Index → X → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun k i x =>
    (L (Complex.exp ((-b x : ℝ) * Complex.I))).comp (P k i x)
  have hQ : ∀ k i, ∀ y ∈ T'.baseSet k ∩ T.baseSet i, Tendsto (Q k i) (𝓝[Cᶜ] y)
      (𝓝 ((L (Complex.exp (a y * Complex.I))).comp (R y k i y))) := fun k i y hy => by
    have hm : T'.baseSet k ∩ T.baseSet i ∩ V y ∈ 𝓝 y :=
      (((T'.isOpen_baseSet k).inter (T.isOpen_baseSet i)).inter (hV y)).mem_nhds ⟨hy, hyV y⟩
    have h1 := (((hR y).continuousOn k i).continuousAt hm).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Cᶜ))
    have h2 := (hL.comp (by fun_prop : Continuous fun r : ℝ =>
      Complex.exp (r * Complex.I))).continuousAt.tendsto.comp (ha y)
    refine (((isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.tendsto _).comp
      (h2.prodMk_nhds h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with x hx hxm
    ext1 q
    have h3 := hP y k i x ⟨hxm.1, hxm.2, hx⟩ q
    have h4 : Complex.exp ((θ y x - b x : ℝ) * Complex.I) =
        Complex.exp ((-b x : ℝ) * Complex.I) * Complex.exp (θ y x * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_eq_sub]
    change ((Complex.exp ((θ y x - b x : ℝ) * Complex.I) : ℂ) : ℍ[ℝ]) * R y k i x q =
      (Complex.exp ((-b x : ℝ) * Complex.I) : ℂ) * P k i x q
    rw [h3, h4, Quaternion.coeComplex_mul, mul_assoc]
  have hQe : ∀ k i, ∀ y ∈ T'.baseSet k ∩ T.baseSet i, ∀ q, extendFrom Cᶜ (Q k i) y q =
      (Complex.exp (a y * Complex.I) : ℂ) * R y k i y q := fun k i y hy q => by
    rw [extendFrom_eq (hd y) (hQ k i y hy)]
    rfl
  refine ⟨fun k i => extendFrom Cᶜ (Q k i), fun k i => continuousOn_extendFrom (fun x _ => hd x)
    fun x hx => ⟨_, hQ k i x hx.1⟩, fun k i x hx => ?_, fun k i j x hx hj q => ?_,
      fun k l i x hx hk q => ?_⟩
  · exact ((hR x).isSpinCMap k i x ⟨hx.1, hyV x⟩).mul_left (Complex.norm_exp_ofReal_mul_I _)
      (hQe k i x hx.1)
  · rw [hQe k i x hx.1, hQe k j x ⟨hx.1.1, hj⟩, (hR x).apply_plus k i j x ⟨hx.1, hyV x⟩ hj]
  · rw [hQe l i x hx.1, hQe k i x ⟨hk, hx.1.2⟩, (T'.isSpinCMap k l x ⟨hk, hx.1.1⟩).map_mul,
      (hR x).plus_apply k l i x ⟨hx.1, hyV x⟩ hk]

end FloerAnalysis.SpinCLift
