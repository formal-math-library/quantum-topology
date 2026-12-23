import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.Coefficients
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The linear complex in degree zero computes the differentials of `H₀`

Sending a generator to the differential of its class identifies the cokernel of the linear complex
out of degree one with the Kähler differentials of `H₀`, with coefficients in any module.

* `DerivedGeometry.FreeGenerators.kaehlerMap`: the map;
* `DerivedGeometry.FreeGenerators.kaehlerMap_linearPart`: its value on a linear part;
* `DerivedGeometry.FreeGenerators.exists_linearDWith_eq_of_kaehler`: the kernel, with coefficients.
-/

universe u

open CategoryTheory CommDGAlgCat DirectSum
open scoped TensorProduct

namespace DerivedGeometry.FreeGenerators

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- A generator goes to the differential of its class. -/
noncomputable def kaehlerMap : G.LinearModule →ₗ[A.zeroHomology] Ω[A.zeroHomology⁄k] :=
  Finsupp.linearCombination A.zeroHomology fun i =>
    KaehlerDifferential.D k A.zeroHomology (G.classZero (G.gen i))

variable [Algebra ℚ k]

/-- A linear part goes to the differential of the class. -/
theorem kaehlerMap_linearPart (r : A.obj.carrier) :
    G.kaehlerMap (G.linearPart r) = KaehlerDifferential.D k A.zeroHomology (G.classZero r) := by
  induction r using G.induction_on with
  | hone => rw [G.linearPart_one, map_zero, map_one, Derivation.map_one_eq_zero]
  | hzero => rw [map_zero, map_zero, map_zero, Derivation.map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb, Derivation.map_add]
  | hsmul c a ha => rw [map_smul, LinearMap.map_smul_of_tower, ha, map_smul, Derivation.map_smul]
  | hgen i a ha =>
    rw [G.linearPart_mul, G.linearPart_gen, map_add, map_smul, map_smul, ha, map_mul,
      Derivation.leibniz, kaehlerMap, Finsupp.linearCombination_single, one_smul]

/-- Boundaries die in the differentials. -/
theorem kaehlerMap_linearD (z : G.LinearModule) : G.kaehlerMap (G.linearD z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i c =>
    rw [G.linearD_single, map_smul, G.kaehlerMap_linearPart, G.classZero_d, Derivation.map_zero,
      smul_zero]

/-- The chains without component in degree zero. -/
noncomputable abbrev positivePart : Submodule A.zeroHomology G.LinearModule :=
  Finsupp.supported A.zeroHomology A.zeroHomology {i | G.degree i ≠ 0}

noncomputable instance positivePartAddCommGroup : AddCommGroup G.positivePart :=
  Submodule.addCommGroup _

/-- The relations of the differentials among the chains. -/
noncomputable abbrev kaehlerRelations :
    G.LinearModule × G.positivePart →ₗ[A.zeroHomology] G.LinearModule :=
  G.linearD.coprod G.positivePart.subtype

/-- An element with vanishing class has linear part among the relations. -/
theorem linearPart_mem_range_of_classZero_eq_zero {r : A.obj.carrier} (h : G.classZero r = 0) :
    G.linearPart r ∈ LinearMap.range G.kaehlerRelations := by
  have hcomp : ∀ x : A.obj.carrier, G.classZero (decompose A.obj.deg x 0 : A.obj.carrier) =
      G.classZero x ∧ ∀ i, G.degree i = 0 →
        G.linearPart (decompose A.obj.deg x 0 : A.obj.carrier) i = G.linearPart x i := fun x => by
    induction x using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | add p q hp hq =>
      rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact ⟨by rw [map_add, map_add, hp.1, hq.1], fun i hi => by
        simp [hp.2 i hi, hq.2 i hi]⟩
    | @homogeneous n x =>
      obtain ⟨x, hx⟩ := x
      rcases eq_or_ne n 0 with rfl | hn
      · rw [decompose_of_mem_same _ hx]
        exact ⟨rfl, fun _ _ => rfl⟩
      · rw [decompose_of_mem_ne _ hx hn]
        exact ⟨by rw [map_zero, G.classZero_of_ne hn hx], fun i hi => by
          rw [map_zero, G.linearPart_apply_eq_zero hx (by omega), Finsupp.zero_apply]⟩
  obtain ⟨c, -, hc⟩ := (G.classZero_eq_zero_iff (SetLike.coe_mem _)).1 ((hcomp r).1.trans h)
  refine ⟨(G.linearPart c, ⟨G.linearPart r - G.linearD (G.linearPart c),
    (Finsupp.mem_supported' _ _).2 fun i hi => ?_⟩), ?_⟩
  · have hi : G.degree i = 0 := not_not.1 hi
    rw [Finsupp.sub_apply, ← G.linearPart_d, hc, (hcomp r).2 i hi, sub_self]
  · simp [kaehlerRelations]

/-- The class of a chain with differential zero is a relation. -/
theorem exact_kaehlerRelations : Function.Exact G.kaehlerRelations G.kaehlerMap := by
  intro z
  refine ⟨fun hz => ?_, ?_⟩
  · let K := LinearMap.range G.kaehlerRelations
    have hwell : ∀ r r', G.classZero r = G.classZero r' →
        K.mkQ (G.linearPart r) = K.mkQ (G.linearPart r') := fun r r' h => by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact G.linearPart_mem_range_of_classZero_eq_zero (by rw [map_sub, h, sub_self])
    choose rep hrep using fun h => G.exists_classZero_eq h
    let δ₀ : A.zeroHomology → G.LinearModule ⧸ K := fun h => K.mkQ (G.linearPart (rep h))
    have hδ : ∀ r, δ₀ (G.classZero r) = K.mkQ (G.linearPart r) := fun r =>
      hwell _ _ (hrep _).2
    let δ : Derivation k A.zeroHomology (G.LinearModule ⧸ K) :=
      Derivation.mk'
        { toFun := δ₀
          map_add' := fun h h' => by
            rw [← (hrep h).2, ← (hrep h').2, ← map_add, hδ, hδ, hδ, map_add, map_add]
          map_smul' := fun c h => by
            rw [← (hrep h).2, ← map_smul, hδ, hδ, map_smul, RingHom.id_apply,
              LinearMap.map_smul_of_tower] }
        fun h h' => by
          show δ₀ (h * h') = h • δ₀ h' + h' • δ₀ h
          rw [← (hrep h).2, ← (hrep h').2, ← map_mul, hδ, hδ, hδ, G.linearPart_mul, map_add,
            map_smul, map_smul]
    have key : δ.liftKaehlerDifferential ∘ₗ G.kaehlerMap = K.mkQ := by
      refine Finsupp.lhom_ext fun i c => ?_
      rw [LinearMap.comp_apply, kaehlerMap, Finsupp.linearCombination_single, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, ← Finsupp.smul_single_one i c, map_smul,
        ← G.linearPart_gen i]
      exact congrArg (c • ·) (hδ (G.gen i))
    have h := LinearMap.congr_fun key z
    rw [LinearMap.comp_apply, hz, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero K).1 h.symm
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [kaehlerRelations, LinearMap.coprod_apply, map_add, G.kaehlerMap_linearD, zero_add,
      kaehlerMap, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : G.degree i ≠ 0 := fun h => Finsupp.mem_support_iff.1 hi
      ((Finsupp.mem_supported' _ _).1 b.2 i fun h' => h' h)
    rw [G.classZero_of_ne (by exact_mod_cast hne) (G.gen_mem i), Derivation.map_zero, smul_zero]

/-- The differentials of classes span. -/
theorem surjective_kaehlerMap : Function.Surjective G.kaehlerMap := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← KaehlerDifferential.span_range_derivation,
    Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  obtain ⟨r, -, rfl⟩ := G.exists_classZero_eq h
  exact ⟨G.linearPart r, G.kaehlerMap_linearPart r⟩

/-- Boundaries with coefficients die in `N ⊗ Ω`. -/
theorem sum_tmul_linearDWith (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]
    (x : G.Index →₀ N) :
    (G.linearDWith N x).sum (fun i y => y ⊗ₜ[A.zeroHomology]
      KaehlerDifferential.D k A.zeroHomology (G.classZero (G.gen i))) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, Finsupp.sum_add_index' (h := fun i y => y ⊗ₜ[A.zeroHomology]
        KaehlerDifferential.D k A.zeroHomology (G.classZero (G.gen i)))
      (fun _ => TensorProduct.zero_tmul _ _) (fun _ _ _ => TensorProduct.add_tmul _ _ _), hp, hq,
      add_zero]
  | single i y =>
    have h : G.linearDWith N (Finsupp.single i y) =
        (G.linearPart (A.obj.d (G.gen i))).mapRange (· • y) (zero_smul _ y) :=
      Finsupp.ext fun l => by rw [G.linearDWith_single]; rfl
    rw [h, Finsupp.sum_mapRange_index (h := fun i y => y ⊗ₜ[A.zeroHomology]
      KaehlerDifferential.D k A.zeroHomology (G.classZero (G.gen i)))
      fun i => TensorProduct.zero_tmul _ _]
    have h' := congrArg (fun e => y ⊗ₜ[A.zeroHomology] e)
      (G.kaehlerMap_linearPart (A.obj.d (G.gen i)))
    rw [G.classZero_d, Derivation.map_zero, TensorProduct.tmul_zero, FreeGenerators.kaehlerMap,
      Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum] at h'
    exact (Finset.sum_congr rfl fun l _ => TensorProduct.smul_tmul _ _ _).trans h'

/-- **The cokernel with coefficients.** A chain of degree zero with coefficients in `N` that
vanishes in `N ⊗ Ω` is the differential of a chain of degree one. -/
theorem exists_linearDWith_eq_of_kaehler (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]
    (z : G.Index →₀ N) (hz : ∀ i, G.degree i ≠ 0 → z i = 0)
    (h : ∑ i ∈ z.support, z i ⊗ₜ[A.zeroHomology]
      KaehlerDifferential.D k A.zeroHomology (G.classZero (G.gen i)) = 0) :
    ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ 1 → w i = 0) ∧ G.linearDWith N w = z := by
  classical
  let e := Amplitude.coefficientsEquiv G N
  have he : e.symm z = ∑ i ∈ z.support, z i ⊗ₜ[A.zeroHomology] Finsupp.single i 1 := by
    conv_lhs => rw [← z.sum_single, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      TensorProduct.finsuppScalarRight_symm_apply_single i (z i)
  have hex := lTensor_exact N G.exact_kaehlerRelations G.surjective_kaehlerMap
  obtain ⟨t, ht⟩ := (hex (e.symm z)).1 (by
    rw [he, map_sum, ← h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.lTensor_tmul, kaehlerMap, Finsupp.linearCombination_single, one_smul])
  obtain ⟨a, b, rfl⟩ : ∃ a b, t =
      (LinearMap.inl A.zeroHomology G.LinearModule G.positivePart).lTensor N a +
        (LinearMap.inr A.zeroHomology G.LinearModule G.positivePart).lTensor N b :=
    ⟨(LinearMap.fst A.zeroHomology G.LinearModule G.positivePart).lTensor N t,
      (LinearMap.snd A.zeroHomology G.LinearModule G.positivePart).lTensor N t, by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.add_apply,
        ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_add,
        show (LinearMap.inl A.zeroHomology G.LinearModule G.positivePart).comp
            (LinearMap.fst _ _ _) + (LinearMap.inr _ _ _).comp (LinearMap.snd _ _ _) =
          LinearMap.id from LinearMap.ext fun p => by simp,
        LinearMap.lTensor_id, LinearMap.id_apply]⟩
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.coprod_inl,
    ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.coprod_inr] at ht
  have hpos : ∀ i, G.degree i = 0 → e (G.positivePart.subtype.lTensor N b) i = 0 := fun i hi => by
    clear ht
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | tmul y p =>
      simp [e, Amplitude.coefficientsEquiv,
        (Finsupp.mem_supported' _ _).1 p.2 i fun h' => h' hi]
  have hz' := congrArg e ht
  rw [map_add, Amplitude.coefficientsEquiv_lTensor, LinearEquiv.apply_symm_apply] at hz'
  refine ⟨(e a).filter fun i => G.degree i = 1, fun i hi => Finsupp.filter_apply_neg _ _ hi, ?_⟩
  have hD : ∀ (x : G.Index →₀ N) (j : G.Index),
      (∀ i, x i = 0 ∨ G.degree j + 1 ≠ G.degree i) → G.linearDWith N x j = 0 := fun x j hx => by
    refine coefficientMap_apply_eq_zero N (fun i => G.linearPart (A.obj.d (G.gen i))) x j
      fun i => (hx i).imp id fun hne =>
        G.linearPart_apply_eq_zero (A.obj.d_mem (G.gen_mem i)) (by omega)
  ext j
  by_cases hj : G.degree j = 0
  · rw [← hz', Finsupp.add_apply, hpos j hj, add_zero]
    conv_rhs => rw [← Finsupp.filter_add_filter_not (e a) fun i => G.degree i = 1, map_add,
      Finsupp.add_apply]
    rw [hD ((e a).filter fun i => ¬ G.degree i = 1) j fun i => ?_, add_zero]
    by_cases hi : G.degree i = 1
    · exact Or.inl (Finsupp.filter_apply_neg _ _ (not_not.2 hi))
    · exact Or.inr (by omega)
  · rw [hz j hj, hD _ j fun i => ?_]
    by_cases hi : G.degree i = 1
    · exact Or.inr (by omega)
    · exact Or.inl (Finsupp.filter_apply_neg _ _ hi)

end DerivedGeometry.FreeGenerators
