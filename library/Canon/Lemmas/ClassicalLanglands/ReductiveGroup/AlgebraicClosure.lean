/-
Reductive groups over a field and over larger algebraically closed fields.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FieldExtension
import Canon.Lemmas.LanglandsSatake.ReductiveIso
import Canon.Lemmas.SatakeTheory.Unique.Values.ConnectedPowers

/-!
# Reductive groups over larger algebraically closed fields

Whether a group over a field `k` is reductive is read on its base change to the algebraic closure of
`k`. Over an algebraically closed field a further closure changes nothing, and so the base change is
reductive itself. A connected group stays connected, since it has a point over `k`. In
characteristic zero a connected reductive group over any field `k` is therefore one over every
algebraically closed field that contains `k`.

## Main definitions

* `HopfAlgebra.extensionTower`: the extension of the field in two steps.

## Main results

* `HopfAlgebra.isReductive_of_forall_ker_counit_le`: reductive groups over an algebraically closed
  field.
* `HopfAlgebra.connectedSpace_extension`: a connected group stays connected.
* `HopfAlgebra.IsReductive.extension_of_charZero`: a connected reductive group stays reductive.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Bijective

variable {K : Type u} [Field K] [Algebra k K] (hK : Function.Bijective (algebraMap k K))

/-- An extension of the field of degree one does not change the functions on a group. -/
def includeEquiv : H ≃ₐ[k] K ⊗[k] H :=
  (Algebra.TensorProduct.lid k H).symm.trans
    (Algebra.TensorProduct.congr (.ofBijective (Algebra.ofId k K) hK) .refl)

/-- The function `a` after an extension of the field of degree one. -/
theorem includeEquiv_apply (a : H) : includeEquiv hK a = (1 : K) ⊗ₜ[k] a := by
  simp [includeEquiv]

/-- An extension of the field of degree one does not change the closed subgroups. -/
theorem isHopfIdeal_comap_includeEquiv {J : Ideal (K ⊗[k] H)} (hJ : J.IsHopfIdeal K) :
    (J.comap (includeEquiv (H := H) hK)).IsHopfIdeal k where
  counit_eq_zero a ha := by
    have h := hJ.counit_eq_zero ha
    rw [includeEquiv_apply, TensorProduct.counit_tmul] at h
    simpa [Algebra.smul_def] using h
  antipode_mem a ha := by
    have h := hJ.antipode_mem ha
    rw [includeEquiv_apply] at h
    change includeEquiv hK (antipode k a) ∈ J
    rw [includeEquiv_apply]
    simpa [TensorProduct.antipode_def] using h
  map_mkQ_comul_eq_zero a ha := by
    have h := hJ.map_mkQ_comul_eq_zero ha
    rw [includeEquiv_apply, TensorProduct.comul_tmul] at h
    let J' := J.comap (includeEquiv (H := H) hK)
    let φ : (H ⧸ J'.restrictScalars k) →ₗ[k] (K ⊗[k] H ⧸ J.restrictScalars K) :=
      (J'.restrictScalars k).mapQ ((J.restrictScalars K).restrictScalars k)
        (includeEquiv hK).toLinearMap fun a ha => ha
    have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((Submodule.Quotient.mk_eq_zero (J.restrictScalars K) (x := includeEquiv hK x)).1 hx)
    have : TensorProduct.CompatibleSMul k K (K ⊗[k] H ⧸ J.restrictScalars K)
      (K ⊗[k] H ⧸ J.restrictScalars K) := .of_algebraMap_surjective _ _ hK.2
    refine (map_eq_zero_iff _ (TensorProduct.map_injective_of_flat_flat φ φ hφ hφ)).1 ?_
    refine (map_eq_zero_iff _ (TensorProduct.equivOfCompatibleSMul k K k _ _).symm.injective).1 ?_
    rw [← h, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, ← includeEquiv_apply hK,
        ← includeEquiv_apply hK]
      rfl
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]

end Bijective

/-- A point is unipotent if it is over a larger field. -/
theorem isUnipotentPoint_of_extension {L : Type u} [Field L] [Algebra k L] {g : H →ₐ[k] k}
    (hg : IsUnipotentPoint L ((extensionHom H L L).symm ((Algebra.ofId k L).comp g))) :
    IsUnipotentPoint k g := by
  let f := (extensionHom H L L).symm ((Algebra.ofId k L).comp g)
  have htr (x : H) : rightTranslation L f (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] rightTranslation k g x := by
    simp only [rightTranslation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [f, extensionHom, TensorProduct.smul_tmul']
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  have hpow (n : ℕ) (x : H) : (((rightTranslation L f).toLinearMap - 1) ^ n) (1 ⊗ₜ[k] x) =
      1 ⊗ₜ[k] (((rightTranslation k g).toLinearMap - 1) ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [LinearMap.sub_apply, htr, TensorProduct.tmul_sub]
  intro a
  obtain ⟨n, hn⟩ := hg (1 ⊗ₜ[k] a)
  exact ⟨n, Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    ((hpow n a).symm.trans (hn.trans (map_zero _).symm))⟩

/-- **Reductive groups over an algebraically closed field** are those without smooth connected
normal unipotent subgroups: no further algebraic closure has to be taken. -/
theorem isReductive_of_forall_ker_counit_le [IsAlgClosed k] [Algebra.Smooth k H]
    (h : ∀ J : Ideal H, IsSmoothConnectedNormal k J →
      (∀ f : H →ₐ[k] k, (∀ b ∈ J, f b = 0) → IsUnipotentPoint k f) →
        RingHom.ker (Bialgebra.counitAlgHom k H) ≤ J) : IsReductive k H := by
  let K := AlgebraicClosure k
  have hK : Function.Bijective (algebraMap k K) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] K := .ofBijective (Algebra.ofId k K) hK
  let i : H ≃ₐ[k] K ⊗[k] H := includeEquiv hK
  refine ⟨inferInstance, ⟨⟨?_, fun f hf b => ⟨1, ?_⟩⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit K _
        smooth := HopfPoint.smooth_quotient_ker_counit K _
        connected := HopfPoint.connectedSpace_quotient_ker_counit K _
        normal := fun R _ _ g f hf => by
          rw [(HopfPoint.forall_mem_ker_counit_iff f).1 hf, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hf, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J ⟨hJ, hu⟩ x hx
  have := hJ.smooth
  have := hJ.connected
  let J' := J.comap i
  let q : (H ⧸ J') ≃ₐ[k] (K ⊗[k] H) ⧸ J := Ideal.quotientEquivAlg J' J i
    (Ideal.map_comap_of_surjective _ i.surjective J).symm
  have hJ' : IsSmoothConnectedNormal k J' :=
    { isHopfIdeal := isHopfIdeal_comap_includeEquiv hK hJ.isHopfIdeal
      smooth := by
        have : Algebra.Smooth k K := .of_equiv e
        have : Algebra.Smooth k ((K ⊗[k] H) ⧸ J) := .comp k K _
        exact .of_equiv q.symm
      connected := (PrimeSpectrum.homeomorphOfRingEquiv q.toRingEquiv).connectedSpace_iff.2
        inferInstance
      normal := fun R _ _ g f hf b hb => by
        let _ : Algebra K R := ((algebraMap k R).comp e.symm.toRingEquiv.toRingHom).toAlgebra
        have : IsScalarTower k K R := .of_algebraMap_eq fun c =>
          congrArg (algebraMap k R) (e.symm_apply_apply c).symm
        let E := extensionPoints (k := k) H K R
        have hE (p : Points k H R) (a : H) : (E.symm p).val.ofConv (i a) = p.val.ofConv a :=
          (congrArg (E.symm p).val.ofConv (includeEquiv_apply hK a)).trans
            (congrArg (fun p : Points k H R => p.val.ofConv a) (E.apply_symm_apply p))
        have h₁ := hJ.normal R (E.symm g) (E.symm f) (fun c hc => by
          obtain ⟨a, rfl⟩ := i.surjective c
          exact (hE f a).trans (hf a hc)) (i b) hb
        rwa [← map_inv, ← map_mul, ← map_mul, hE] at h₁ }
  obtain ⟨a, rfl⟩ := i.surjective x
  refine h J' hJ' (fun f hf => isUnipotentPoint_of_extension (hu _ fun b hb => ?_)) ?_
  · obtain ⟨b, rfl⟩ := i.surjective b
    rw [includeEquiv_apply]
    simp [extensionHom, hf b hb]
  · rw [RingHom.mem_ker, includeEquiv_apply, Bialgebra.counitAlgHom_apply,
      TensorProduct.counit_tmul] at hx
    simpa [Algebra.smul_def] using hx

/-- A connected affine scheme with a point over the field stays connected over an algebraic
extension of the field. -/
theorem connectedSpace_tensorProduct_of_isAlgebraic {A : Type u} [CommRing A] [Algebra k A]
    (ε : A →ₐ[k] k) [ConnectedSpace (PrimeSpectrum A)] (L : Type u) [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] : ConnectedSpace (PrimeSpectrum (A ⊗[k] L)) := by
  let p : PrimeSpectrum (A ⊗[k] L) → PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A _)
  have ho : IsOpenMap p := PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field
  have hc : IsClosedMap p :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (algebraMap_isIntegral_iff.2 inferInstance)
  let π : A ⊗[k] L →ₐ[k] L :=
    Algebra.TensorProduct.lift ((Algebra.ofId k L).comp ε) (.id k L) fun _ _ => .all _ _
  have hm : (RingHom.ker π).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective π fun c => ⟨1 ⊗ₜ c, by simp [π]⟩
  let x₀ : PrimeSpectrum (A ⊗[k] L) := ⟨RingHom.ker π, hm.isPrime⟩
  have hx (x : PrimeSpectrum (A ⊗[k] L)) (h : p x = p x₀) : x = x₀ := by
    refine PrimeSpectrum.ext (hm.eq_of_le x.isPrime.ne_top fun a ha => ?_).symm
    suffices h' : a - 1 ⊗ₜ π a ∈ x.asIdeal by
      rwa [(RingHom.mem_ker).1 ha, TensorProduct.tmul_zero, sub_zero] at h'
    clear ha
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      have hb : b - algebraMap k A (ε b) ∈ (p x).asIdeal := by
        rw [h]
        change π ((b - algebraMap k A (ε b)) ⊗ₜ 1) = 0
        simp [π]
      have e : b ⊗ₜ[k] c - 1 ⊗ₜ π (b ⊗ₜ c) =
          algebraMap A (A ⊗[k] L) (b - algebraMap k A (ε b)) * 1 ⊗ₜ c := by
        simp [π, TensorProduct.sub_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
      exact e ▸ Ideal.mul_mem_right _ _ hb
    | add a b ha hb =>
      rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
      exact add_mem ha hb
  have hs (s : Set (PrimeSpectrum (A ⊗[k] L))) (h : IsClopen s) (hne : s.Nonempty) : x₀ ∈ s := by
    obtain ⟨x, hxs, h⟩ := (IsClopen.eq_univ ⟨hc _ h.1, ho _ h.2⟩ (hne.image p)).ge
      (Set.mem_univ (p x₀))
    exact hx x h ▸ hxs
  have : PreconnectedSpace (PrimeSpectrum (A ⊗[k] L)) := preconnectedSpace_iff_clopen.2 fun s h =>
    s.eq_empty_or_nonempty.imp_right fun hne => by
      by_contra h'
      exact hs _ h.compl (Set.nonempty_compl.2 h') (hs s h hne)
  exact ⟨⟨x₀⟩⟩

variable (K : Type u) [Field K] [Algebra k K]

/-- **The extension of the field in two steps**, by a field `L` between `k` and `K`. -/
def extensionTower (L : Type u) [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K] :
    K ⊗[L] (L ⊗[k] H) ≃ₐc[K] K ⊗[k] H :=
  .ofAlgEquiv (Algebra.TensorProduct.cancelBaseChange k L K K H) (by
    ext x
    simp [Algebra.smul_def]) (by
    ext x
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeRight_apply, Bialgebra.comulAlgHom_apply,
      Algebra.TensorProduct.cancelBaseChange_tmul, one_smul, TensorProduct.comul_tmul,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul a b => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb])

variable [IsAlgClosed K] [ConnectedSpace (PrimeSpectrum H)]

variable (k H) in
/-- **A connected group stays connected** over every larger algebraically closed field. -/
theorem connectedSpace_extension : ConnectedSpace (PrimeSpectrum (K ⊗[k] H)) := by
  let L := AlgebraicClosure k
  let _ : Algebra L K := (IsAlgClosed.lift (M := K) (R := k) (S := L)).toAlgebra
  have : IsScalarTower k L K := .of_algHom _
  have := connectedSpace_tensorProduct_of_isAlgebraic (Bialgebra.counitAlgHom k H) L
  have : ConnectedSpace (PrimeSpectrum (L ⊗[k] H)) := (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k H L).toRingEquiv).connectedSpace_iff.1 this
  have := SatakeTheory.connectedSpace_tensorProduct (k := L) K (L ⊗[k] H)
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.cancelBaseChange k L K K H).toRingEquiv).connectedSpace_iff.1 this

/-- **A connected reductive group stays reductive** over every larger algebraically closed field, in
characteristic zero. -/
theorem IsReductive.extension_of_charZero [CharZero k] [Algebra.FiniteType k H]
    (hH : IsReductive k H) : IsReductive K (K ⊗[k] H) := by
  let L := AlgebraicClosure k
  let _ : Algebra L K := (IsAlgClosed.lift (M := K) (R := k) (S := L)).toAlgebra
  have : IsScalarTower k L K := .of_algHom _
  have := connectedSpace_extension k H L
  have := hH.1
  have h : IsReductive L (L ⊗[k] H) :=
    isReductive_of_forall_ker_counit_le fun J hJ hu => hH.2.2 ⟨hJ, hu⟩
  exact LanglandsSatake.isReductive_of_bialgEquiv (extensionTower K L) (h.extension K)

end HopfAlgebra

end
