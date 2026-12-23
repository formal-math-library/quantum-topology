import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.IntegralFields

/-!
# Sections of étale algebras over finite algebras over a strictly local ring

Let `D` be finite over a strictly local ring `C`, and `K` a field with a local homomorphism from
`C`. A section of an étale `D`-algebra over `D ⊗ K` is the base change of one over `D`.

## Main results

* `StatementNotions.HasEtaleSections.exists_algHom_tmul_eq`
-/

universe u w

open IsLocalRing TensorProduct

namespace StatementNotions.HasEtaleSections

variable (C : Type u) {D : Type u} [CommRing C] [IsLocalRing C] [HasEtaleSections C] [CommRing D]
  [Algebra C D] [Module.Finite C D] (E : Type u) [CommRing E] [Algebra D E] [Algebra.Etale D E]

include C

/-- Over a finite algebra over a local ring with étale sections, an étale algebra has a section
through given primes over the maximal ideals. -/
theorem exists_algHom_forall_comap_eq (P : MaximalSpectrum D → PrimeSpectrum E)
    [hP : ∀ m, (P m).asIdeal.LiesOver m.asIdeal] :
    ∃ s : E →ₐ[D] D, ∀ m, m.asIdeal.comap s = (P m).asIdeal := by
  classical
  obtain ⟨n, e, he, h⟩ := exists_completeOrthogonalIdempotents C D
  have (m : MaximalSpectrum D) : m.asIdeal.IsPrime := m.isMaximal.isPrime
  choose r hr hr' using fun m : MaximalSpectrum D ↦
    Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver m.asIdeal (P m).asIdeal
  let t (i : Fin n) : E := if h : ∃ m : MaximalSpectrum D, e i ∉ m.asIdeal then r h.choose else 0
  let x : E := ∑ i, algebraMap D E (e i) * t i
  have hx (m : MaximalSpectrum D) (Q : Ideal E) [Q.IsPrime] [Q.LiesOver m.asIdeal] :
      x ∈ Q ↔ r m ∈ Q := by
    obtain ⟨i, hi⟩ : ∃ i, e i ∉ m.asIdeal := by
      by_contra! hm
      exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2
        (he.complete ▸ Ideal.sum_mem _ fun i _ ↦ hm i))
    have hQ (d : D) : algebraMap D E d ∈ Q ↔ d ∈ m.asIdeal := (Ideal.mem_of_liesOver Q _ d).symm
    have ht : t i = r m := by
      have hi' : ∃ m : MaximalSpectrum D, e i ∉ m.asIdeal := ⟨m, hi⟩
      simp only [t, dif_pos hi']
      exact congrArg r (MaximalSpectrum.ext (h i _ _ hi'.choose.isMaximal m.isMaximal
        hi'.choose_spec hi))
    have hsum : ∑ j ∈ Finset.univ.erase i, algebraMap D E (e j) * t j ∈ Q :=
      Ideal.sum_mem _ fun j hj ↦ Ideal.mul_mem_right _ _ ((hQ _).2
        ((this m).mem_or_mem (he.ortho (Finset.ne_of_mem_erase hj) ▸ m.asIdeal.zero_mem)
          |>.resolve_right hi))
    rw [show x = algebraMap D E (e i) * t i + _ from
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm, Ideal.add_mem_iff_left _ hsum, ht,
      ‹Q.IsPrime›.mul_mem_iff_mem_or_mem, hQ, or_iff_right hi]
  let F := Localization.Away x
  have : Algebra.Etale D F := .comp D E F
  have : Module.FaithfullyFlat D F := by
    refine ⟨fun I hI h ↦ ?_⟩
    let m : MaximalSpectrum D := ⟨I, hI⟩
    have hd : Disjoint (Submonoid.powers x : Set E) (P m).asIdeal := by
      rw [Ideal.disjoint_powers_iff_notMem_of_isPrime, hx m]
      exact hr m
    let Q := (P m).asIdeal.map (algebraMap E F)
    have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers x) _ _ inferInstance hd
    have : Q.LiesOver (P m).asIdeal :=
      IsLocalization.liesOver_map_of_isPrime_disjoint (.powers x) _ hd
    have : Q.LiesOver m.asIdeal := .trans _ (P m).asIdeal _
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at h
    exact ‹Q.IsPrime›.ne_top (top_le_iff.1 (h ▸ Ideal.map_le_iff_le_comap.2
      (Ideal.over_def Q m.asIdeal).le))
  have := of_finite C D
  obtain ⟨s⟩ := nonempty_algHom (C := D) F
  refine ⟨s.comp (IsScalarTower.toAlgHom D E F), fun m ↦ ?_⟩
  have hover : (m.asIdeal.comap (s.comp (IsScalarTower.toAlgHom D E F))).LiesOver m.asIdeal :=
    ⟨by
      ext x
      simp [Ideal.mem_comap]⟩
  by_contra hne
  have hmem := (hx m _).2 (hr' m _ inferInstance hne hover)
  rw [Ideal.mem_comap] at hmem
  exact m.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    ((IsLocalization.Away.algebraMap_isUnit x).map s))

omit [HasEtaleSections C] [Algebra.Etale D E] [Module.Finite C D] in
/-- Let `D` be integral over `C`. The prime ideals of `D ⊗ K` contract to maximal ideals of `D`. -/
theorem isMaximal_comap_includeLeft [Algebra.IsIntegral C D] (K : Type w) [Field K] [Algebra C K]
    (hK : RingHom.ker (algebraMap C K) = maximalIdeal C) (M : Ideal (D ⊗[C] K)) [M.IsPrime] :
    (M.comap (algebraMap D (D ⊗[C] K))).IsMaximal := by
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := C) _ ?_
  have : (M.comap (algebraMap D (D ⊗[C] K))).comap (algebraMap C D) = maximalIdeal C := by
    ext c
    rw [← hK, RingHom.mem_ker]
    refine (iff_of_eq (congrArg (· ∈ M) (Algebra.TensorProduct.tmul_one_eq_one_tmul c))).trans
      ⟨fun h ↦ by_contra fun hc ↦ ‹M.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ h ?_), ?_⟩
    · exact (IsUnit.mk0 _ hc).map (Algebra.TensorProduct.includeRight : K →ₐ[C] D ⊗[C] K)
    · exact fun h ↦ by simp [h]
  exact this ▸ maximalIdeal.isMaximal C

omit [Algebra.Etale D E] [Module.Finite C D] in
/-- Let `D` be integral over `C`. A prime ideal of `D ⊗ K` is determined by its contraction to
`D`. -/
theorem eq_of_comap_includeLeft_eq [Algebra.IsIntegral C D] (K : Type w) [Field K] [Algebra C K]
    (hK : RingHom.ker (algebraMap C K) = maximalIdeal C) {M M' : Ideal (D ⊗[C] K)} [M.IsPrime]
    [M'.IsPrime] (h : M.comap (algebraMap D (D ⊗[C] K)) = M'.comap (algebraMap D (D ⊗[C] K))) :
    M = M' := by
  let Ω := AlgebraicClosure K
  have key (M : Ideal (D ⊗[C] K)) [M.IsPrime] : ∃ f : D ⊗[C] K →+* Ω, RingHom.ker f = M ∧
      ∀ x, f (1 ⊗ₜ x) = algebraMap K Ω x := by
    let _ : Algebra K (D ⊗[C] K) := Algebra.TensorProduct.rightAlgebra
    have : Algebra.IsIntegral K (D ⊗[C] K) := .of_surjective
      (Algebra.TensorProduct.commRight C K D).toAlgHom
      (Algebra.TensorProduct.commRight C K D).surjective
    have : Algebra.IsIntegral K (D ⊗[C] K ⧸ M) := .of_surjective
      (Ideal.Quotient.mkₐ K M) Ideal.Quotient.mk_surjective
    let _ : Field (D ⊗[C] K ⧸ M) := (isField_of_isIntegral_of_isField' (Field.toIsField K)).toField
    let g : D ⊗[C] K ⧸ M →ₐ[K] Ω := IsAlgClosed.lift
    refine ⟨g.toRingHom.comp (Ideal.Quotient.mk M), ?_, fun x ↦ g.commutes x⟩
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 g.toRingHom.injective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  obtain ⟨f, rfl, hf⟩ := key M
  obtain ⟨f', rfl, hf'⟩ := key M'
  let m : Ideal D := (RingHom.ker f).comap (algebraMap D (D ⊗[C] K))
  have hm (d : D) : d ∈ m ↔ f (d ⊗ₜ 1) = 0 := Iff.rfl
  have hm' (d : D) : d ∈ m ↔ f' (d ⊗ₜ 1) = 0 := (Ideal.ext_iff.1 h d).trans Iff.rfl
  have hC (f : D ⊗[C] K →+* Ω) (hf : ∀ x, f (1 ⊗ₜ x) = algebraMap K Ω x) (c : C) :
      f (algebraMap C D c ⊗ₜ 1) = algebraMap K Ω (algebraMap C K c) := by
    rw [← hf, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have : m.IsMaximal := isMaximal_comap_includeLeft C K hK _
  let _ : Field (D ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsIntegral C (D ⧸ m) := .of_surjective (Ideal.Quotient.mkₐ C m)
    Ideal.Quotient.mk_surjective
  obtain ⟨_, _⟩ := exists_algebra_residueField C (D ⧸ m)
  have : Algebra.IsIntegral (ResidueField C) (D ⧸ m) := .tower_top C
  have := strictlyHenselianLocalRing C
  let g : D ⧸ m →+* Ω := Ideal.Quotient.lift m (f.comp (algebraMap D (D ⊗[C] K))) fun d ↦ (hm d).1
  let g' : D ⧸ m →+* Ω :=
    Ideal.Quotient.lift m (f'.comp (algebraMap D (D ⊗[C] K))) fun d ↦ (hm' d).1
  have hg : g = g' := by
    refine IsPurelyInseparable.injective_comp_algebraMap (ResidueField C) _ _ ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun c ↦ ?_)
    have h₁ : algebraMap (ResidueField C) (D ⧸ m) (residue C c) =
        Ideal.Quotient.mk m (algebraMap C D c) := (IsScalarTower.algebraMap_apply C (ResidueField C)
          (D ⧸ m) c).symm
    refine (congrArg g h₁).trans (Eq.trans ?_ (congrArg g' h₁).symm)
    exact (hC f hf c).trans (hC f' hf' c).symm
  have hff' : f = f' := by
    refine RingHom.ext fun x ↦ ?_
    induction x with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul d x =>
      have hd : f (d ⊗ₜ 1) = f' (d ⊗ₜ 1) := DFunLike.congr_fun hg (Ideal.Quotient.mk m d)
      rw [← mul_one d, ← one_mul x, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul, hd, hf,
        hf']
  rw [hff']

omit [Algebra.Etale D E] [HasEtaleSections C] [Module.Finite C D] in
/-- Let `D` be integral over `C`. Every maximal ideal of `D` is the contraction of a prime ideal of
`D ⊗ K`. -/
theorem exists_comap_includeLeft_eq [Algebra.IsIntegral C D] (K : Type w) [Field K] [Algebra C K]
    (hK : RingHom.ker (algebraMap C K) = maximalIdeal C) (m : Ideal D) [m.IsMaximal] :
    ∃ M : PrimeSpectrum (D ⊗[C] K), M.asIdeal.comap (algebraMap D (D ⊗[C] K)) = m := by
  let _ : Field (D ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsIntegral C (D ⧸ m) := .of_surjective (Ideal.Quotient.mkₐ C m)
    Ideal.Quotient.mk_surjective
  obtain ⟨_, _⟩ := exists_algebra_residueField C (D ⧸ m)
  have : Algebra.IsIntegral (ResidueField C) (D ⧸ m) := .tower_top C
  have : IsLocalHom (algebraMap C K) := ⟨fun a ha ↦ by
    by_contra h
    exact ha.ne_zero (hK.ge h : a ∈ RingHom.ker (algebraMap C K))⟩
  let _ : Algebra (ResidueField C) K := (ResidueField.lift (algebraMap C K)).toAlgebra
  have : IsScalarTower C (ResidueField C) K := .of_algebraMap_eq fun _ ↦ rfl
  let g : D ⧸ m →ₐ[ResidueField C] AlgebraicClosure K := IsAlgClosed.lift
  let φ : D ⊗[C] K →ₐ[C] AlgebraicClosure K := Algebra.TensorProduct.lift
    ((g.restrictScalars C).comp (Ideal.Quotient.mkₐ C m)) (IsScalarTower.toAlgHom C K _)
    fun _ _ ↦ .all _ _
  refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime _⟩, ?_⟩
  ext d
  rw [Ideal.mem_comap, RingHom.mem_ker]
  simp [φ, Ideal.Quotient.eq_zero_iff_mem]

/-- Let `D` be finite over `C`. A section of an étale `D`-algebra over `D ⊗ K` comes from one over
`D`. -/
theorem exists_algHom_tmul_eq (K : Type w) [Field K] [Algebra C K]
    (hK : RingHom.ker (algebraMap C K) = maximalIdeal C) (τ : E →ₐ[D] D ⊗[C] K) :
    ∃ s : E →ₐ[D] D, ∀ x, s x ⊗ₜ 1 = τ x := by
  let _ : Algebra K (D ⊗[C] K) := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite K (D ⊗[C] K) :=
    .equiv (Algebra.TensorProduct.commRight C K D).toLinearEquiv
  have : IsArtinianRing (D ⊗[C] K) := .of_finite K _
  choose M hM using fun m : MaximalSpectrum D ↦
    have := m.isMaximal
    exists_comap_includeLeft_eq C K hK m.asIdeal
  have (m : MaximalSpectrum D) : ((M m).comap τ.toRingHom).asIdeal.LiesOver m.asIdeal := ⟨by
    rw [← hM m]
    ext d
    exact (iff_of_eq (congrArg (· ∈ (M m).asIdeal) (τ.commutes d).symm))⟩
  obtain ⟨s, hs⟩ := exists_algHom_forall_comap_eq C E fun m ↦ (M m).comap τ.toRingHom
  refine ⟨s, DFunLike.congr_fun (f := (IsScalarTower.toAlgHom D D (D ⊗[C] K)).comp s) ?_⟩
  refine Algebra.FormallyUnramified.ext (Ideal.jacobson ⊥) IsArtinianRing.isNilpotent_jacobson_bot
    fun x ↦ Ideal.Quotient.eq.2 ?_
  refine Ideal.mem_sInf.2 fun N hN ↦ ?_
  have := hN.2.isPrime
  let m : MaximalSpectrum D := ⟨_, isMaximal_comap_includeLeft C K hK N⟩
  have hm : (M m).asIdeal = N := eq_of_comap_includeLeft_eq C K hK (hM m)
  have h : x - algebraMap D E (s x) ∈ m.asIdeal.comap s := by
    rw [Ideal.mem_comap, map_sub, AlgHom.commutes]
    simp
  rw [hs m] at h
  have h' : τ (x - algebraMap D E (s x)) ∈ N := hm.le h
  rw [map_sub, AlgHom.commutes] at h'
  exact (Submodule.neg_mem_iff _).1 (by simpa using h')

end StatementNotions.HasEtaleSections
