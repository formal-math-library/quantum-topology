import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Presentation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Locality of the conditions on the linear complex

Above degree one the linear complex of the localisation at `a` is the old one localised, and its
cycles in degree one have no coordinate along the new generator. So exactness after tensor
products and finite generation of the homology in degree one pass to localisations, and back from
localisations at classes that generate the unit ideal.

* `DerivedGeometry.Localisation.isExactAfterTensor_generators`, `isExactAfterTensor_of_span`;
* `DerivedGeometry.Localisation.isFiniteDegreeOne_generators`, `isFiniteDegreeOne_of_span`.
-/

universe u

open CategoryTheory CommDGAlgCat TensorProduct

namespace DerivedGeometry

namespace Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} {G : FreeGenerators A}

/-- Exactness after tensor products gives exactness with coefficients in every module. -/
theorem IsExactAfterTensor.exists_linearDWith (h : IsExactAfterTensor G) (N : Type u)
    [AddCommGroup N] [Module A.zeroHomology N] {d : ℕ} (hd : 2 ≤ d) (z : G.Index →₀ N)
    (hz : ∀ i, G.degree i ≠ d → z i = 0) (hzd : G.linearDWith N z = 0) :
    ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z := by
  classical
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hD : ∀ e (q : N ⊗[A.zeroHomology] G.linearPiece (e + 1)),
      coefficientsEquiv G N ((G.linearPiece e).subtype.lTensor N ((G.linearDiff e).lTensor N q)) =
        G.linearDWith N (coefficientsEquiv G N ((G.linearPiece (e + 1)).subtype.lTensor N q)) :=
    fun e q => by
      rw [← coefficientsEquiv_lTensor, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        linearDiff_subtype, LinearMap.lTensor_comp, LinearMap.comp_apply]
  obtain ⟨c, hc⟩ : ∃ c : N ⊗[A.zeroHomology] G.linearPiece (d + 2),
      coefficientsEquiv G N ((G.linearPiece (d + 2)).subtype.lTensor N c) = z := by
    refine ⟨∑ i ∈ z.support.attach, z i.1 ⊗ₜ[A.zeroHomology]
      (⟨Finsupp.single i.1 1, (G.mem_linearPiece).2 fun j hj => Finsupp.single_eq_of_ne fun e =>
        Finsupp.mem_support_iff.1 i.2 (hz i.1 (e ▸ hj))⟩ : G.linearPiece (d + 2)), ?_⟩
    refine (coefficientsEquiv G N).symm.injective ?_
    rw [LinearEquiv.symm_apply_apply, map_sum]
    conv_rhs => rw [← z.sum_single, Finsupp.sum, map_sum]
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    rw [Finset.sum_attach z.support fun i => z i ⊗ₜ[A.zeroHomology] Finsupp.single i
      (1 : A.zeroHomology)]
    exact Finset.sum_congr rfl fun i _ =>
      (TensorProduct.finsuppScalarRight_symm_apply_single i (z i)).symm
  have h0 : (G.linearDiff (d + 1)).lTensor N c = 0 := by
    refine injective_lTensor_subtype G N (d + 1) ((coefficientsEquiv G N).injective ?_)
    rw [hD, hc, hzd, map_zero, map_zero]
  obtain ⟨η, hη⟩ := (h N d c).1 h0
  exact ⟨_, coefficientsEquiv_subtype_apply G N (d + 3) η, by rw [← hD, hη, hc]⟩

omit [Algebra ℚ k] in
/-- The complex with coefficients is natural in the module. -/
theorem linearDWith_mapRange {N N' : Type u} [AddCommGroup N] [Module A.zeroHomology N]
    [AddCommGroup N'] [Module A.zeroHomology N'] (f : N →ₗ[A.zeroHomology] N')
    (z : G.Index →₀ N) :
    G.linearDWith N' (Finsupp.mapRange.linearMap f z) =
      Finsupp.mapRange.linearMap f (G.linearDWith N z) := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext (φ := (G.linearDWith N').comp
    (Finsupp.mapRange.linearMap f)) (ψ := (Finsupp.mapRange.linearMap f).comp (G.linearDWith N))
    fun i y => Finsupp.ext fun j => ?_) z
  simp [FreeGenerators.linearDWith_single]

end Amplitude

namespace Localisation

open Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)
  (G : FreeGenerators A)

/-- A chain with coefficients of a degree above one only involves old generators. -/
theorem exists_eq_mapDomain {N : Type u} [AddCommGroup N] {d : ℕ} (hd : 2 ≤ d)
    {z : (generators a G).Index →₀ N} (hz : ∀ i, (generators a G).degree i ≠ d → z i = 0) :
    ∃ z₀ : G.Index →₀ N, (∀ i, G.degree i ≠ d → z₀ i = 0) ∧
      z = z₀.mapDomain (baseIndex a G) := by
  refine ⟨Finsupp.comapDomain (baseIndex a G) z (baseIndex_injective a G).injOn,
    fun i hi => hz (baseIndex a G i) hi, Finsupp.ext fun i => ?_⟩
  rcases index_cases a G i with ⟨j, rfl⟩ | rfl | rfl
  · rw [Finsupp.mapDomain_apply (baseIndex_injective a G), Finsupp.comapDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _
      (by rintro ⟨j, hj⟩; exact baseIndex_ne_inverseIndex a G j hj),
      hz _ (by rw [degree_inverseIndex]; omega)]
  · rw [Finsupp.mapDomain_of_notMem_range _ _
      (by rintro ⟨j, hj⟩; exact baseIndex_ne_inverterIndex a G j hj),
      hz _ (by rw [degree_inverterIndex]; omega)]

/-- Old chains keep their degree. -/
theorem mapDomain_degree {N : Type u} [AddCommGroup N] {d : ℕ} {z : G.Index →₀ N}
    (hz : ∀ i, G.degree i ≠ d → z i = 0) (i : (generators a G).Index)
    (hi : (generators a G).degree i ≠ d) : z.mapDomain (baseIndex a G) i = 0 := by
  by_cases h : i ∈ Set.range (baseIndex a G)
  · obtain ⟨j, rfl⟩ := h
    rw [Finsupp.mapDomain_apply (baseIndex_injective a G)]
    exact hz j hi
  · exact Finsupp.mapDomain_of_notMem_range _ _ h

/-- The differential with coefficients on old chains. -/
theorem linearDWith_mapDomain (N : Type u) [AddCommGroup N]
    [Module (algebra a).zeroHomology N] [Module A.zeroHomology N]
    (hN : ∀ (x : A.zeroHomology) (y : N), x • y = zeroMap a x • y) (z : G.Index →₀ N) :
    (generators a G).linearDWith N (z.mapDomain (baseIndex a G)) =
      (G.linearDWith N z).mapDomain (baseIndex a G) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [Finsupp.mapDomain_add, hp, hq]
  | single i y =>
    refine Finsupp.ext fun j => ?_
    rw [Finsupp.mapDomain_single, FreeGenerators.linearDWith_single, gen_baseIndex,
      ← (incl a).hom.map_d, linearPart_incl]
    by_cases h : j ∈ Set.range (baseIndex a G)
    · obtain ⟨l, rfl⟩ := h
      rw [baseMap_apply, Finsupp.mapDomain_apply (baseIndex_injective a G),
        FreeGenerators.linearDWith_single, hN]
      rfl
    · rw [baseMap_apply_of_forall_ne a G (fun l hl => h ⟨l, hl⟩),
        Finsupp.mapDomain_of_notMem_range _ _ h, zero_smul]

/-- A cycle with coefficients of positive degree only involves old generators. -/
theorem exists_eq_mapDomain_of_linearDWith_eq_zero {N : Type u} [AddCommGroup N]
    [Module (algebra a).zeroHomology N] {d : ℕ} (hd : 1 ≤ d) {z : (generators a G).Index →₀ N}
    (hz : ∀ i, (generators a G).degree i ≠ d → z i = 0)
    (hdz : (generators a G).linearDWith N z = 0) :
    ∃ z₀ : G.Index →₀ N, (∀ i, G.degree i ≠ d → z₀ i = 0) ∧
      z = z₀.mapDomain (baseIndex a G) := by
  classical
  rcases Nat.lt_or_ge d 2 with h2 | h2
  swap
  · exact exists_eq_mapDomain a G h2 hz
  obtain rfl : d = 1 := by omega
  -- the coefficient of the new generator of degree one is killed by the class of `a`
  have hentry : ∀ i, (generators a G).linearPart
      ((algebra a).obj.d ((generators a G).gen i)) (inverseIndex a G) =
        if i = inverterIndex a G then zeroMap a (A.toZeroHomology a) else 0 := by
    intro i
    have h := DFunLike.congr_fun ((generators a G).linearD_single i 1) (inverseIndex a G)
    rw [one_smul] at h
    rw [← h]
    rcases index_cases a G i with ⟨l, rfl⟩ | rfl | rfl
    · rw [if_neg (baseIndex_ne_inverterIndex a G l),
        show Finsupp.single (baseIndex a G l) (1 : (algebra a).zeroHomology) =
          baseMap a G (Finsupp.single l 1) from Finsupp.mapDomain_single.symm, linearD_baseMap,
        baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G)]
    · rw [if_neg (inverseIndex_ne_inverterIndex a G), h, gen_inverseIndex, (inverse a).2.2,
        map_zero, Finsupp.zero_apply]
    · rw [if_pos rfl, linearD_inverterIndex, Finsupp.add_apply, Finsupp.smul_apply,
        baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G), smul_zero, add_zero,
        Finsupp.single_eq_same, one_mul]
  have hc : zeroMap a (A.toZeroHomology a) • z (inverterIndex a G) = 0 := by
    have h := DFunLike.congr_fun hdz (inverseIndex a G)
    rw [← z.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at h
    simp only [FreeGenerators.linearDWith_single, hentry, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finsupp.zero_apply] at h
    split_ifs at h with hmem
    · exact h
    · rw [Finsupp.notMem_support_iff.1 hmem, smul_zero]
  refine ⟨Finsupp.comapDomain (baseIndex a G) z (baseIndex_injective a G).injOn,
    fun i hi => hz (baseIndex a G i) hi, Finsupp.ext fun i => ?_⟩
  rcases index_cases a G i with ⟨j, rfl⟩ | rfl | rfl
  · rw [Finsupp.mapDomain_apply (baseIndex_injective a G), Finsupp.comapDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _
      (by rintro ⟨j, hj⟩; exact baseIndex_ne_inverseIndex a G j hj),
      hz _ (by rw [degree_inverseIndex]; omega)]
  · rw [Finsupp.mapDomain_of_notMem_range _ _
      (by rintro ⟨j, hj⟩; exact baseIndex_ne_inverterIndex a G j hj),
      ← (isUnit_mapZeroHomology a G).smul_eq_zero.1 hc]

/-- **Exactness with coefficients in a positive degree passes to localisations.** -/
theorem exists_linearDWith_eq_generators {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ (N : Type u) [AddCommGroup N] [Module A.zeroHomology N],
      ∀ z : G.Index →₀ N, (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
        ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z)
    (N : Type u) [AddCommGroup N] [Module (algebra a).zeroHomology N]
    (z : (generators a G).Index →₀ N) (hz : ∀ i, (generators a G).degree i ≠ d → z i = 0)
    (hzd : (generators a G).linearDWith N z = 0) :
    ∃ w : (generators a G).Index →₀ N, (∀ i, (generators a G).degree i ≠ d + 1 → w i = 0) ∧
      (generators a G).linearDWith N w = z := by
  obtain ⟨z₀, hz₀, rfl⟩ := exists_eq_mapDomain_of_linearDWith_eq_zero a G hd hz hzd
  let : Module A.zeroHomology N := Module.compHom N (zeroMap a).toRingHom
  rw [linearDWith_mapDomain a G N (fun _ _ => rfl)] at hzd
  obtain ⟨w, hw, hwz⟩ := h N z₀ hz₀
    (Finsupp.mapDomain_injective (baseIndex_injective a G) (by
      rw [hzd, Finsupp.mapDomain_zero]))
  exact ⟨w.mapDomain (baseIndex a G), mapDomain_degree a G hw, by
    rw [linearDWith_mapDomain a G N (fun _ _ => rfl), hwz]⟩

/-- **Exactness after tensor products passes to localisations.** -/
theorem isExactAfterTensor_generators (h : IsExactAfterTensor G) :
    IsExactAfterTensor (generators a G) :=
  Amplitude.isExactAfterTensor _ fun N _ _ d hd =>
    exists_linearDWith_eq_generators a G (d := d) (by omega)
      (fun M _ _ => h.exists_linearDWith M hd) N

/-- **Exactness with coefficients in a positive degree is local.** It holds if it holds after
inverting cycles whose classes generate the unit ideal. -/
theorem exists_linearDWith_eq_of_span {ι : Type*} (b : ι → A.zeroCycles)
    (hb : Ideal.span (Set.range fun j => A.toZeroHomology (b j)) = ⊤) {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ (j : ι) (N : Type u) [AddCommGroup N] [Module (algebra (b j)).zeroHomology N],
      ∀ z : (generators (b j) G).Index →₀ N, (∀ i, (generators (b j) G).degree i ≠ d → z i = 0) →
        (generators (b j) G).linearDWith N z = 0 →
          ∃ w : (generators (b j) G).Index →₀ N,
            (∀ i, (generators (b j) G).degree i ≠ d + 1 → w i = 0) ∧
              (generators (b j) G).linearDWith N w = z)
    (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (z : G.Index →₀ N)
    (hz : ∀ i, G.degree i ≠ d → z i = 0) (hzd : G.linearDWith N z = 0) :
    ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z := by
  classical
  let J : Ideal A.zeroHomology :=
    ((Finsupp.supported N A.zeroHomology {i | G.degree i = d + 1}).map (G.linearDWith N)).comap
      (LinearMap.toSpanSingleton A.zeroHomology _ z)
  suffices hJ : J = ⊤ by
    obtain ⟨w, hw, hwz⟩ := hJ ▸ Submodule.mem_top (x := (1 : A.zeroHomology))
    exact ⟨w, (Finsupp.mem_supported' _ _).1 hw, by simpa using hwz⟩
  refine Ideal.radical_eq_top.1 (top_le_iff.1 (hb.ge.trans (Ideal.span_le.2 ?_)))
  rintro _ ⟨j, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, A.toZeroHomology (b j) = g := ⟨_, rfl⟩
  show A.toZeroHomology (b j) ∈ J.radical
  -- the localised cycle is a boundary
  obtain ⟨θ, hθ, -⟩ := exists_zeroHomology_hom (b j) G
    (IsScalarTower.toAlgHom k A.zeroHomology (Localization.Away g))
    (IsLocalization.Away.invSelf g) (by rw [hg]; exact IsLocalization.Away.mul_invSelf g)
  let f := LocalizedModule.mkLinearMap (Submonoid.powers g) N
  let : Module (algebra (b j)).zeroHomology (LocalizedModule (Submonoid.powers g) N) :=
    Module.compHom _ θ.toRingHom
  have hθsmul : ∀ (x : A.zeroHomology) (y : LocalizedModule (Submonoid.powers g) N),
      x • y = zeroMap (b j) x • y := fun x y => by
    rw [← algebraMap_smul (Localization.Away g) x y]
    exact congrArg (· • y) (DFunLike.congr_fun hθ x).symm
  obtain ⟨W, hW, hWz⟩ := h j (LocalizedModule (Submonoid.powers g) N)
    ((Finsupp.mapRange.linearMap f z).mapDomain (baseIndex (b j) G))
    (mapDomain_degree (b j) G fun i hi => by simp [hz i hi])
    (by rw [linearDWith_mapDomain (b j) G _ hθsmul, linearDWith_mapRange, hzd, map_zero,
      Finsupp.mapDomain_zero])
  obtain ⟨W, hW', rfl⟩ := exists_eq_mapDomain (b j) G (by omega) hW
  rw [linearDWith_mapDomain (b j) G _ hθsmul] at hWz
  replace hWz := Finsupp.mapDomain_injective (baseIndex_injective (b j) G) hWz
  -- clear the denominators
  obtain ⟨⟨w, -, m, rfl⟩, hw⟩ :=
    IsLocalizedModule.surj (Submonoid.powers g) (Finsupp.mapRange.linearMap f) W
  replace hw : g ^ m • W = Finsupp.mapRange.linearMap f w := hw
  have hker : Finsupp.mapRange.linearMap f
      (G.linearDWith N (w.filter fun i => G.degree i = d + 1) - g ^ m • z) = 0 := by
    have hfil : Finsupp.mapRange.linearMap f (w.filter fun i => G.degree i = d + 1) =
        g ^ m • W := Finsupp.ext fun i => by
      by_cases hi : G.degree i = d + 1
      · rw [hw]
        simp [hi]
      · simp [hi, hW' i hi]
    rw [map_sub, ← linearDWith_mapRange, hfil, map_smul, map_smul, hWz, sub_self]
  obtain ⟨⟨-, m', rfl⟩, hm⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) (Finsupp.mapRange.linearMap f)).1 hker
  replace hm : g ^ m' • (G.linearDWith N (w.filter fun i => G.degree i = d + 1) - g ^ m • z) = 0 :=
    hm
  rw [hg]
  refine ⟨m' + m, ⟨g ^ m' • w.filter fun i => G.degree i = d + 1,
    (Finsupp.mem_supported' _ _).2 fun i hi => by simp [show G.degree i ≠ d + 1 from hi], ?_⟩⟩
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm
  rw [map_smul, hm]
  rfl

/-- **Exactness after tensor products is local.** It holds if it holds after inverting cycles
whose classes generate the unit ideal. -/
theorem isExactAfterTensor_of_span {ι : Type*} (b : ι → A.zeroCycles)
    (hb : Ideal.span (Set.range fun j => A.toZeroHomology (b j)) = ⊤)
    (h : ∀ j, IsExactAfterTensor (generators (b j) G)) : IsExactAfterTensor G :=
  Amplitude.isExactAfterTensor G fun N _ _ d hd =>
    exists_linearDWith_eq_of_span G b hb (d := d) (by omega)
      (fun j M _ _ => (h j).exists_linearDWith M hd) N

include G in
/-- A chain over the localisation comes, up to a power of the class of `a`, from an old one. -/
theorem exists_pow_smul_eq_push {d : ℕ} (z : G.Index →₀ (algebra a).zeroHomology)
    (hz : ∀ i, G.degree i ≠ d → z i = 0) :
    ∃ (m : ℕ) (w : G.LinearModule), w ∈ G.linearPiece d ∧
      zeroMap a (A.toZeroHomology a) ^ m • z = push (zeroMap a).toRingHom w := by
  classical
  let := (zeroMap a).toRingHom.toAlgebra
  have := isLocalization_zeroMap a G
  obtain ⟨⟨w, -, m, rfl⟩, hw⟩ := IsLocalizedModule.surj (Submonoid.powers (A.toZeroHomology a))
    (Finsupp.mapRange.linearMap (α := G.Index)
      (Algebra.linearMap A.zeroHomology (algebra a).zeroHomology)) z
  refine ⟨m, w.filter fun i => G.degree i = d,
    (G.mem_linearPiece).2 fun i hi => Finsupp.filter_apply_neg _ w hi, Finsupp.ext fun i => ?_⟩
  rw [push_apply, Finsupp.smul_apply, smul_eq_mul, ← map_pow]
  by_cases hi : G.degree i = d
  · rw [Finsupp.filter_apply_pos _ w hi]
    exact (Algebra.smul_def _ _).symm.trans (DFunLike.congr_fun hw i)
  · rw [Finsupp.filter_apply_neg _ w hi, hz i hi, mul_zero, map_zero]

include G in
/-- An old chain that dies over the localisation is killed by a power of the class of `a`. -/
theorem exists_pow_smul_eq_zero_of_push {w : G.LinearModule}
    (hw : push (zeroMap a).toRingHom w = 0) :
    ∃ m : ℕ, A.toZeroHomology a ^ m • w = 0 := by
  let := (zeroMap a).toRingHom.toAlgebra
  have := isLocalization_zeroMap a G
  obtain ⟨⟨-, m, rfl⟩, hm⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (A.toZeroHomology a))
      (Finsupp.mapRange.linearMap (α := G.Index)
        (Algebra.linearMap A.zeroHomology (algebra a).zeroHomology))).1
      (Finsupp.ext fun i => DFunLike.congr_fun hw i)
  exact ⟨m, hm⟩

/-- A cycle of degree one of the localisation is an old cycle times a power of the inverse. -/
theorem exists_cycle_of_cycle {z : (generators a G).LinearModule}
    (hz : z ∈ (generators a G).linearPiece 1) (hdz : (generators a G).linearD z = 0) :
    ∃ (m : ℕ) (w : G.LinearModule), w ∈ G.linearPiece 1 ∧ G.linearD w = 0 ∧
      z = (algebra a).toZeroHomology (inverse a) ^ m •
        baseMap a G (push (zeroMap a).toRingHom w) := by
  have hz' := ((generators a G).mem_linearPiece).1 hz
  have hsplit := eq_baseMap_add a G z
  rw [hz' (inverseIndex a G) (by rw [degree_inverseIndex]; decide), Finsupp.single_zero,
    add_zero] at hsplit
  have hc : z (inverterIndex a G) = 0 := by
    have h := DFunLike.congr_fun hdz (inverseIndex a G)
    rw [hsplit, map_add, linearD_baseMap, linearD_inverterIndex, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.smul_apply,
      baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G),
      baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G), Finsupp.single_eq_same,
      smul_zero, add_zero, zero_add, Finsupp.zero_apply] at h
    exact (isUnit_mapZeroHomology a G).mul_left_eq_zero.1 h
  rw [hc, Finsupp.single_zero, add_zero] at hsplit
  obtain ⟨z₀, rfl, hz₀⟩ : ∃ z₀, z = baseMap a G z₀ ∧ ∀ i, G.degree i ≠ 1 → z₀ i = 0 :=
    ⟨_, hsplit, fun i hi => hz' (baseIndex a G i) hi⟩
  obtain ⟨m, w, hw, hzw⟩ := exists_pow_smul_eq_push a G z₀ hz₀
  have h0 : push (zeroMap a).toRingHom (G.linearD w) = 0 := by
    rw [linearD_baseMap] at hdz
    rw [← extendMap_push, ← hzw, map_smul,
      Finsupp.mapDomain_injective (baseIndex_injective a G)
        (hdz.trans Finsupp.mapDomain_zero.symm), smul_zero]
  obtain ⟨m', hm'⟩ := exists_pow_smul_eq_zero_of_push a G h0
  refine ⟨m + m', A.toZeroHomology a ^ m' • w, Submodule.smul_mem _ _ hw,
    by rw [map_smul, hm'], ?_⟩
  have hone : (algebra a).toZeroHomology (inverse a) ^ (m + m') *
      zeroMap a (A.toZeroHomology a) ^ (m + m') = 1 := by
    rw [← mul_pow, mul_comm, mapZeroHomology_mul_inverse a G, one_pow]
  rw [map_smulₛₗ, ← hzw, show (zeroMap a).toRingHom (A.toZeroHomology a ^ m') =
      zeroMap a (A.toZeroHomology a) ^ m' from map_pow _ _ _, ← map_smul, smul_smul, smul_smul,
    mul_assoc, ← pow_add, add_comm m' m, hone, one_smul]

/-- An old chain spanned by an old submodule over the localisation is in it up to a power. -/
theorem exists_pow_smul_mem {S : Submodule A.zeroHomology G.LinearModule} {w : G.LinearModule}
    (hw : push (zeroMap a).toRingHom w ∈
      Submodule.span (algebra a).zeroHomology (push (zeroMap a).toRingHom '' S)) :
    ∃ m : ℕ, A.toZeroHomology a ^ m • w ∈ S := by
  have hpush : ∀ (l : ℕ) (s : G.LinearModule),
      push (zeroMap a).toRingHom (A.toZeroHomology a ^ l • s) =
        zeroMap a (A.toZeroHomology a) ^ l • push (zeroMap a).toRingHom s := fun l s => by
    rw [map_smulₛₗ]
    exact congrArg (· • _) (map_pow _ _ _)
  suffices key : ∀ q, q ∈ Submodule.span (algebra a).zeroHomology
      (push (zeroMap a).toRingHom '' S) → ∃ m : ℕ, ∃ s ∈ S,
        zeroMap a (A.toZeroHomology a) ^ m • q = push (zeroMap a).toRingHom s by
    obtain ⟨m, s, hs, e⟩ := key _ hw
    obtain ⟨m', hm'⟩ := exists_pow_smul_eq_zero_of_push a G
      (w := A.toZeroHomology a ^ m • w - s) (by rw [map_sub, hpush, e, sub_self])
    refine ⟨m' + m, ?_⟩
    rw [pow_add, ← smul_smul, ← sub_add_cancel (A.toZeroHomology a ^ m • w) s, smul_add, hm',
      zero_add]
    exact Submodule.smul_mem _ _ hs
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨s, hs, rfl⟩ := hq
    exact ⟨0, s, hs, by rw [pow_zero, one_smul]⟩
  | zero => exact ⟨0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  | add q q' _ _ ih ih' =>
    obtain ⟨m, s, hs, e⟩ := ih
    obtain ⟨m', s', hs', e'⟩ := ih'
    refine ⟨m + m', A.toZeroHomology a ^ m' • s + A.toZeroHomology a ^ m • s',
      add_mem (Submodule.smul_mem _ _ hs) (Submodule.smul_mem _ _ hs'), ?_⟩
    rw [map_add, hpush, hpush, ← e, ← e', smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add,
      add_comm m' m]
  | smul c q _ ih =>
    obtain ⟨m, s, hs, e⟩ := ih
    obtain ⟨x, l, rfl⟩ := exists_eq_mul_inverse_pow a G c
    refine ⟨l + m, x • s, Submodule.smul_mem _ _ hs, ?_⟩
    rw [map_smulₛₗ, ← e, smul_smul, smul_smul]
    refine congrArg (· • q) ?_
    have hone := congrArg (· ^ l) (mapZeroHomology_mul_inverse a G)
    simp only [mul_pow, one_pow] at hone
    show _ = zeroMap a x * _
    rw [← mul_one (zeroMap a x * zeroMap a (A.toZeroHomology a) ^ m), ← hone]
    ring

/-- **Finiteness of the homology in degree one passes to localisations.** -/
theorem isFiniteDegreeOne_generators (h : IsFiniteDegreeOne G) :
    IsFiniteDegreeOne (generators a G) := by
  obtain ⟨n, z, hz, hspan⟩ := h
  refine ⟨n, fun j => baseMap a G (push (zeroMap a).toRingHom (z j)),
    fun j => ⟨((generators a G).mem_linearPiece).2 fun i hi => baseMap_degree a G
      (fun l hl => by rw [push_apply, (G.mem_linearPiece).1 (hz j).1 l hl, map_zero]) i hi,
      by rw [linearD_baseMap, extendMap_push, (hz j).2, map_zero, map_zero]⟩,
    fun w hw hdw => ?_⟩
  obtain ⟨m, w₀, hw₀, hdw₀, rfl⟩ := exists_cycle_of_cycle a G hw hdw
  obtain ⟨c, η, hη, rfl⟩ := hspan w₀ hw₀ hdw₀
  refine ⟨fun j => (algebra a).toZeroHomology (inverse a) ^ m * zeroMap a (c j),
    (algebra a).toZeroHomology (inverse a) ^ m • baseMap a G (push (zeroMap a).toRingHom η),
    Submodule.smul_mem _ _ (((generators a G).mem_linearPiece).2 fun i hi => baseMap_degree a G
      (fun l hl => by rw [push_apply, (G.mem_linearPiece).1 hη l hl, map_zero]) i hi), ?_⟩
  rw [map_smul (generators a G).linearD, linearD_baseMap, extendMap_push, map_add, map_add,
    smul_add, map_sum, map_sum, Finset.smul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smulₛₗ, map_smul, smul_smul]
  rfl

/-- **Finiteness of the homology in degree one is local.** It holds if it holds after inverting
finitely many cycles whose classes generate the unit ideal. -/
theorem isFiniteDegreeOne_of_span {ι : Type*} [Finite ι] (b : ι → A.zeroCycles)
    (hb : Ideal.span (Set.range fun j => A.toZeroHomology (b j)) = ⊤)
    (h : ∀ j, IsFiniteDegreeOne (generators (b j) G)) : IsFiniteDegreeOne G := by
  classical
  have := Fintype.ofFinite ι
  choose n z hz hspan using h
  choose m v hv hdv hzv using fun p : Σ j, Fin (n j) =>
    exists_cycle_of_cycle (b p.1) G (hz p.1 p.2).1 (hz p.1 p.2).2
  let e := (Fintype.equivFin (Σ j, Fin (n j))).symm
  refine ⟨_, fun l => v (e l), fun l => ⟨hv _, hdv _⟩, fun w hw hdw => ?_⟩
  let S : Submodule A.zeroHomology G.LinearModule :=
    Submodule.span A.zeroHomology (Set.range fun l => v (e l)) ⊔
      (G.linearPiece 2).map G.linearD
  let J : Ideal A.zeroHomology := S.comap (LinearMap.toSpanSingleton A.zeroHomology _ w)
  suffices hJ : J = ⊤ by
    have h1 : (1 : A.zeroHomology) • w ∈ S :=
      show (1 : A.zeroHomology) ∈ J from hJ ▸ Submodule.mem_top
    rw [one_smul, Submodule.mem_sup] at h1
    obtain ⟨p, hp, _, ⟨η, hη, rfl⟩, rfl⟩ := h1
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hp
    exact ⟨c, η, hη, rfl⟩
  refine Ideal.radical_eq_top.1 (top_le_iff.1 (hb.ge.trans (Ideal.span_le.2 ?_)))
  rintro _ ⟨j, rfl⟩
  have hcyc : (generators (b j) G).linearD
      (baseMap (b j) G (push (zeroMap (b j)).toRingHom w)) = 0 := by
    rw [linearD_baseMap, extendMap_push, hdw, map_zero, map_zero]
  obtain ⟨c, η, hη, hwη⟩ := hspan j _ (((generators (b j) G).mem_linearPiece).2 fun i hi =>
    baseMap_degree (b j) G (fun l hl => by
      rw [push_apply, (G.mem_linearPiece).1 hw l hl, map_zero]) i hi) hcyc
  obtain ⟨η₀, hη₀, rfl⟩ := exists_eq_baseMap (b j) G le_rfl
    (((generators (b j) G).mem_linearPiece).1 hη)
  obtain ⟨l, η₁, hη₁, hl⟩ := exists_pow_smul_eq_push (b j) G η₀ hη₀
  suffices hmem : push (zeroMap (b j)).toRingHom w ∈ Submodule.span (algebra (b j)).zeroHomology
      (push (zeroMap (b j)).toRingHom '' (S : Set G.LinearModule)) from
    (exists_pow_smul_mem (b j) G hmem).imp fun _ h => h
  have key : push (zeroMap (b j)).toRingHom w =
      ∑ i, (c i * (algebra (b j)).toZeroHomology (inverse (b j)) ^ m ⟨j, i⟩) •
          push (zeroMap (b j)).toRingHom (v ⟨j, i⟩) +
        (algebra (b j)).toZeroHomology (inverse (b j)) ^ l •
          push (zeroMap (b j)).toRingHom (G.linearD η₁) := by
    refine Finsupp.mapDomain_injective (baseIndex_injective (b j) G) (hwη.trans ?_)
    show _ = baseMap (b j) G _
    rw [map_add, map_sum, map_smul, linearD_baseMap, ← extendMap_push, ← hl, map_smul,
      map_smul, smul_smul, ← mul_pow, mul_comm ((algebra (b j)).toZeroHomology _),
      mapZeroHomology_mul_inverse (b j) G, one_pow, one_smul]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, ← smul_smul]
    exact congrArg (c i • ·) (hzv ⟨j, i⟩)
  rw [key]
  refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  · refine ⟨_, Submodule.mem_sup_left (Submodule.subset_span ⟨e.symm ⟨j, i⟩, ?_⟩), rfl⟩
    show v (e (e.symm _)) = _
    rw [Equiv.apply_symm_apply]
  · exact ⟨_, Submodule.mem_sup_right ⟨η₁, hη₁, rfl⟩, rfl⟩

end Localisation

end DerivedGeometry
