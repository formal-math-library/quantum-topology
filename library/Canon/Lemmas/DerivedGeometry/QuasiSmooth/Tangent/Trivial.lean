import Canon.DerivedGeometry.DG.SingularSupport
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.SmoothClassical
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.NearPrimes
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Kaehler
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.ClassFunctional

/-!
# Quasi-smooth algebras without classes of degree two

For a quasi-smooth semifree algebra with `H₀` of finite type over a Noetherian ring, the classes
of degree two vanish exactly when every functional on the linear complex in degree one that kills
boundaries comes from degree zero. This is exactness of the linear complex in degree one with
coefficients in every module, and so smoothness of `H₀` with vanishing higher homology.

* `DerivedGeometry.subsingleton_degreeTwoClass_of_projective`;
* `DerivedGeometry.exists_linearDWith_eq_of_subsingleton`;
* `DerivedGeometry.subsingleton_degreeTwoClass_iff_smooth`: the equivalence.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule FreeGenerators DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
  (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)

/-- With projective differentials and an exact linear complex in degree one, a functional on
degree one with values in any module that kills boundaries comes from degree zero. -/
theorem exists_extension_of_projective [Module.Projective A.zeroHomology Ω[A.zeroHomology⁄k]]
    (h₁ : ∀ z : GA.LinearModule, (∀ i, GA.degree i ≠ 1 → z i = 0) → GA.linearD z = 0 →
      ∃ w : GA.LinearModule, (∀ i, GA.degree i ≠ 2 → w i = 0) ∧ GA.linearD w = z)
    {N : Type*} [AddCommGroup N] [Module A.zeroHomology N] (φ : GA.Index → N)
    (hφ : ∀ i, GA.degree i = 2 →
      Finsupp.linearCombination A.zeroHomology φ (GA.linearPart (A.obj.d (GA.gen i))) = 0) :
    ∃ ψ : GA.Index → N, ∀ i, GA.degree i = 1 →
      φ i = Finsupp.linearCombination A.zeroHomology ψ (GA.linearPart (A.obj.d (GA.gen i))) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_lifting_property GA.kaehlerMap LinearMap.id
    GA.surjective_kaehlerMap
  let res : GA.LinearModule →ₗ[A.zeroHomology] GA.LinearModule :=
    (GA.linearPiece 0).subtype.comp
      (Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | GA.degree i = 0})
  let r : GA.LinearModule →ₗ[A.zeroHomology] GA.LinearModule :=
    res ∘ₗ (LinearMap.id - s ∘ₗ GA.kaehlerMap)
  have hres : ∀ z, GA.kaehlerMap (res z) = GA.kaehlerMap z := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single i c =>
      by_cases hi : GA.degree i = 0
      · have e : res (Finsupp.single i c) = Finsupp.single i c :=
          (Finsupp.filter_single_of_pos (fun i => GA.degree i = 0) hi)
        rw [e]
      · have e : res (Finsupp.single i c) = 0 :=
          (Finsupp.filter_single_of_neg (fun i => GA.degree i = 0) hi)
        rw [e, map_zero, kaehlerMap, Finsupp.linearCombination_single,
          GA.classZero_of_ne (by exact_mod_cast hi) (GA.gen_mem i), Derivation.map_zero, smul_zero]
  have hr : ∀ z, GA.kaehlerMap (r z) = 0 := fun z => by
    rw [LinearMap.comp_apply, hres, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply _ s, hs, LinearMap.id_apply, sub_self]
  have hr0 : ∀ z i, GA.degree i ≠ 0 → r z i = 0 := fun z i hi => Finsupp.filter_apply_neg _ _ hi
  have hlift : ∀ j, ∃ w : GA.LinearModule,
      (∀ i, GA.degree i ≠ 1 → w i = 0) ∧ GA.linearD w = r (Finsupp.single j 1) := fun j => by
    rw [← GA.linearDWith_self]
    refine GA.exists_linearDWith_eq_of_kaehler A.zeroHomology _ (hr0 _) ?_
    set v := r (Finsupp.single j 1) with hv
    have h := congrArg (fun e => (1 : A.zeroHomology) ⊗ₜ[A.zeroHomology] e)
      (hv ▸ hr (Finsupp.single j 1))
    rw [TensorProduct.tmul_zero, kaehlerMap, Finsupp.linearCombination_apply, Finsupp.sum,
      TensorProduct.tmul_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  choose w hw hwr using hlift
  let Φ := Finsupp.linearCombination A.zeroHomology φ
  refine ⟨fun j => Φ (w j), fun i hi => ?_⟩
  let W := Finsupp.linearCombination A.zeroHomology w
  set p := GA.linearPart (A.obj.d (GA.gen i)) with hp
  have hp0 : ∀ j, GA.degree j ≠ 0 → p j = 0 := fun j hj =>
    GA.linearPart_apply_eq_zero (A.obj.d_mem (GA.gen_mem i)) (by omega)
  have hk : GA.kaehlerMap p = 0 := by
    rw [GA.kaehlerMap_linearPart, GA.classZero_d, Derivation.map_zero]
  have hrp : r p = p := Finsupp.ext fun j => by
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, hk, map_zero,
      LinearMap.id_apply, sub_zero]
    by_cases hj : GA.degree j = 0
    · exact Finsupp.filter_apply_pos (fun i => GA.degree i = 0) _ hj
    · rw [hp0 j hj]
      exact Finsupp.filter_apply_neg (fun i => GA.degree i = 0) _ hj
  have hdW : GA.linearD (W p) = p := by
    have e : GA.linearD ∘ₗ W = r := Finsupp.lhom_ext fun j c => by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, hwr, ← map_smul,
        Finsupp.smul_single_one]
    exact (LinearMap.congr_fun e p).trans hrp
  have hW1 : ∀ j, GA.degree j ≠ 1 → W p j = 0 := fun j hj => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [Finsupp.smul_apply, hw l j hj, smul_zero]
  obtain ⟨η, hη, hdη⟩ := h₁ (W p - Finsupp.single i 1)
    (fun j hj => by
      rw [Finsupp.sub_apply, hW1 j hj, Finsupp.single_eq_of_ne (by rintro rfl; exact hj hi),
        sub_zero])
    (by rw [map_sub, hdW, GA.linearD_single, one_smul, sub_self])
  have h0 : Φ (GA.linearD η) = 0 := by
    rw [← η.sum_single, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    show Φ (GA.linearD (Finsupp.single l (η l))) = 0
    rw [GA.linearD_single, map_smul, hφ l (not_not.1 fun h => Finsupp.mem_support_iff.1 hl
      (hη l h)), smul_zero]
  rw [hdη, map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul] at h0
  rw [← h0]
  have e : Φ ∘ₗ W = Finsupp.linearCombination A.zeroHomology fun j => Φ (w j) :=
    Finsupp.lhom_ext fun j c => by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
        Finsupp.linearCombination_single]
  exact LinearMap.congr_fun e p

variable [Fact (IsSemifree A)]

include hexact hcontract in
/-- With projective differentials and an exact linear complex in degree one there are no classes
of degree two. -/
theorem subsingleton_degreeTwoClass_of_projective
    [Module.Projective A.zeroHomology Ω[A.zeroHomology⁄k]]
    (h₁ : ∀ z : GA.LinearModule, (∀ i, GA.degree i ≠ 1 → z i = 0) → GA.linearD z = 0 →
      ∃ w : GA.LinearModule, (∀ i, GA.degree i ≠ 2 → w i = 0) ∧ GA.linearD w = z) :
    Subsingleton (DG.DegreeTwoClass A) := by
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  induction ξ using QuotientAddGroup.induction_on with
  | H g =>
    obtain ⟨ψ, hψ⟩ := exists_extension_of_projective GA h₁ (classValue GA GA g.1) fun i _ => by
      rw [← evalValues_id]
      exact evalValues_classValue_linearPart_d GA GA (𝟙 A) g (GA.gen i)
    exact (homClass_eq_zero_iff g).2 (mem_homBoundaries_of_classValue GA GA (𝟙 A) hexact hcontract
      g ψ fun i hi => (hψ i hi).trans (evalValues_id GA ψ _).symm)

include hexact hcontract in
/-- Without classes of degree two the linear complex is exact in positive degrees with
coefficients in every module. -/
theorem exists_linearDWith_eq_of_subsingleton [Subsingleton (DG.DegreeTwoClass A)]
    (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ) (hd : 1 ≤ d)
    (z : GA.Index →₀ N) (hz : ∀ i, GA.degree i ≠ d → z i = 0) (hzd : GA.linearDWith N z = 0) :
    ∃ w : GA.Index →₀ N, (∀ i, GA.degree i ≠ d + 1 → w i = 0) ∧ GA.linearDWith N w = z := by
  classical
  rcases hd.eq_or_lt with rfl | hd2
  swap
  · exact hexact.exists_linearDWith N (by omega) z hz hzd
  obtain ⟨h, hh⟩ := hcontract 0
  let res : GA.LinearModule →ₗ[A.zeroHomology] GA.linearPiece 1 :=
    Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | GA.degree i = 1}
  -- the projection killing the boundaries
  let π : GA.LinearModule →ₗ[A.zeroHomology] GA.LinearModule :=
    ((GA.linearPiece 1).subtype - GA.linearD ∘ₗ (GA.linearPiece 2).subtype ∘ₗ h) ∘ₗ res
  have hresid : ∀ v, (∀ i, GA.degree i ≠ 1 → v i = 0) → (res v).1 = v := fun v hv =>
    Finsupp.ext fun j => by
      by_cases hj : GA.degree j = 1
      · exact Finsupp.filter_apply_pos (fun i => GA.degree i = 1) _ hj
      · rw [hv j hj]
        exact Finsupp.filter_apply_neg (fun i => GA.degree i = 1) _ hj
  have hπd : ∀ i, GA.degree i = 2 → π (GA.linearPart (A.obj.d (GA.gen i))) = 0 := fun i hi => by
    set p := GA.linearPart (A.obj.d (GA.gen i)) with hp
    let δ : GA.linearPiece 2 := ⟨Finsupp.single i 1, (GA.mem_linearPiece).2 fun j hj =>
      Finsupp.single_eq_of_ne (by rintro rfl; exact hj hi)⟩
    have hδ : GA.linearD δ.1 = p := by rw [GA.linearD_single, one_smul]
    have e : res p = GA.linearDiff 1 δ := Subtype.ext ((hresid p fun j hj =>
      GA.linearPart_apply_eq_zero (A.obj.d_mem (GA.gen_mem i)) (by omega)).trans hδ.symm)
    rw [LinearMap.comp_apply, e, LinearMap.sub_apply, sub_eq_zero]
    exact (congrArg Subtype.val (hh δ)).symm
  have hπ0 : ∀ l, GA.degree l ≠ 1 → π (Finsupp.single l 1) = 0 := fun l hl => by
    have e : res (Finsupp.single l 1) = 0 := Subtype.ext
      (Finsupp.filter_single_of_neg (fun i => GA.degree i = 1) hl)
    rw [LinearMap.comp_apply, e, map_zero]
  -- each coordinate of the projection comes from degree zero
  have hψ : ∀ i, ∃ ψ : GA.Index → A.zeroHomology, ∀ l, GA.degree l = 1 →
      π (Finsupp.single l 1) i =
        Finsupp.linearCombination A.zeroHomology ψ (GA.linearPart (A.obj.d (GA.gen l))) := fun i => by
    obtain ⟨g, hg⟩ := exists_homCycles_classValue GA GA (𝟙 A) hexact hcontract
      (fun l => π (Finsupp.single l 1) i) (fun l hl => by rw [hπ0 l hl, Finsupp.zero_apply])
      fun l hl => by
        rw [evalValues_id]
        have e : Finsupp.linearCombination A.zeroHomology (fun j => π (Finsupp.single j 1) i) =
            Finsupp.lapply i ∘ₗ π := Finsupp.lhom_ext fun j c => by
          rw [Finsupp.linearCombination_single, LinearMap.comp_apply, ← Finsupp.smul_single_one j c,
            map_smul]
          rfl
        rw [e, LinearMap.comp_apply, hπd l hl]
        rfl
    obtain ⟨s, hs, hsd⟩ := (homClass_eq_zero_iff g).1
      (Subsingleton.elim (α := DG.DegreeTwoClass A) _ _)
    refine ⟨-classValue GA GA (s : (differentials A).carrier →+ A.obj.carrier), fun l _ => ?_⟩
    have h' := classValue_homD GA GA (𝟙 A) (n := 0) (by simpa using hs) l
    rw [Int.negOnePow_zero, Units.val_one, one_smul, evalValues_id] at h'
    rw [← congrFun hg l, show g.1 = homD (differentials A) (valueModule (𝟙 A)) 0 s from
      hsd.symm, h', ← evalValues_id, ← evalValues_id, ← evalValues_neg]
  choose ψ hψ using hψ
  -- the primitive
  let T : N → GA.LinearModule →ₗ[A.zeroHomology] (GA.Index →₀ N) := fun y =>
    Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton A.zeroHomology N y)
  have hT : ∀ y v, GA.linearDWith N (T y v) = T y (GA.linearD v) := fun y v =>
    LinearMap.congr_fun (show GA.linearDWith N ∘ₗ T y = T y ∘ₗ GA.linearD from
      Finsupp.lhom_ext fun j c => Finsupp.ext fun l => by
        simp [T, GA.linearDWith_single, GA.linearD_single, smul_smul, mul_comm c]) v
  let δ : GA.Index → GA.LinearModule := fun l => Finsupp.single l 1
  let w : GA.Index →₀ N := z.sum fun l y => T y (h (res (δ l))).1
  refine ⟨w, fun j hj => ?_, ?_⟩
  · simp only [w, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun l _ => by
      simp [T, (GA.mem_linearPiece).1 (h (res (δ l))).2 j hj]
  · refine (sub_eq_zero.1 (Finsupp.ext fun i => ?_)).symm
    have hzl : ∀ l ∈ z.support, GA.degree l = 1 := fun l hl =>
      not_not.1 fun h' => Finsupp.mem_support_iff.1 hl (hz l h')
    have hdiff : z - GA.linearDWith N w = ∑ l ∈ z.support, T (z l) (π (δ l)) := by
      conv_lhs => rw [← z.sum_single]
      rw [Finsupp.sum, map_finsuppSum, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      show Finsupp.single l (z l) - GA.linearDWith N (T (z l) (h (res (δ l))).1) = _
      rw [hT, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      refine congrArg (· - _) ?_
      rw [Submodule.subtype_apply, hresid (δ l) fun j hj => Finsupp.single_eq_of_ne
        fun e => hj (e ▸ hzl l hl)]
      simp [T, δ]
    let Ψ : (GA.Index →₀ N) →ₗ[A.zeroHomology] N :=
      Finsupp.lsum A.zeroHomology fun j => ψ i j • LinearMap.id
    have hΨ : ∀ y v, Ψ (T y v) = Finsupp.linearCombination A.zeroHomology (ψ i) v • y := fun y v =>
      LinearMap.congr_fun (show Ψ ∘ₗ T y = (LinearMap.toSpanSingleton A.zeroHomology N y) ∘ₗ
          Finsupp.linearCombination A.zeroHomology (ψ i) from
        Finsupp.lhom_ext fun j c => by simp [Ψ, T, smul_smul, mul_comm c]) v
    have hdz : GA.linearDWith N z =
        ∑ l ∈ z.support, T (z l) (GA.linearPart (A.obj.d (GA.gen l))) := by
      conv_lhs => rw [← z.sum_single]
      rw [Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => Finsupp.ext fun j => by
        simp [T, GA.linearDWith_single]
    rw [hdiff, Finsupp.finsetSum_apply, Finsupp.zero_apply,
      ← map_zero Ψ, ← hzd, hdz, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hΨ, ← hψ i l (hzl l hl)]
    simp [T, δ]

/-- **No classes of degree two means smooth and classical.** For a quasi-smooth semifree algebra
with `H₀` of finite type over a Noetherian ring. -/
theorem subsingleton_degreeTwoClass_iff_smooth [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology] (G : FreeGenerators A)
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) :
    Subsingleton (DG.DegreeTwoClass A) ↔ Algebra.Smooth k A.zeroHomology ∧
      ∀ q : ℤ, q ≠ 0 → (DGModule.self A.obj).HomologyVanishes q := by
  classical
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k A.zeroHomology)
  choose x hx using fun l =>
    (Ideal.Quotient.mk_surjective : Function.Surjective A.toZeroHomology) (π (MvPolynomial.X l))
  have hclass : Function.Surjective (Presentation.classMap x) := by
    rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun l => by
      show A.toZeroHomology (MvPolynomial.aeval x (MvPolynomial.X l)) = _
      rw [MvPolynomial.aeval_X]
      exact hx l]
    exact hπ
  have hexact := Amplitude.isExactAfterTensor_of_isPerfectOfTorAmplitude G hA
  have hfin := Amplitude.isFiniteDegreeOne_of_isPerfectOfTorAmplitude G hA
  have hcontract := Amplitude.exists_contraction G x hclass hexact hfin
  constructor
  · intro hsub
    obtain ⟨hsm, hac⟩ := Koszul.smooth_and_exact_of_linearDWith G
      (exists_linearDWith_eq_of_subsingleton G hexact hcontract)
    refine ⟨hsm, fun q hq z hz => ?_⟩
    rcases lt_or_ge q 0 with hq0 | hq0
    · rw [G.eq_zero_of_neg hq0 hz.1]
      exact zero_mem _
    · obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
      obtain ⟨w, hw, hdw⟩ := hac e (by omega) z hz.1 hz.2
      exact ⟨w, hw, hdw⟩
  · rintro ⟨hsm, hv⟩
    have := hsm.formallySmooth
    refine subsingleton_degreeTwoClass_of_projective G hexact hcontract fun z hz hzd => ?_
    rw [← G.linearDWith_self] at hzd ⊢
    exact Koszul.exists_linearDWith_eq_of_smooth G
      (fun q hq y hy hdy => hv q (by omega) ⟨hy, hdy⟩) A.zeroHomology le_rfl z hz hzd

end DerivedGeometry
