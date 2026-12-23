import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Cells
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Coefficients
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothClasses
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover

/-!
# The amplitude conditions along smooth maps

Exactness of the linear complex above degree one after every tensor product and finiteness of
its homology in degree one pass to the target of a flat map smooth on `H₀`, and back from the
targets of a family of such maps whose spectra cover that of the source.  So, for algebras of
finite type over a Noetherian ring, does quasi-smoothness.

## Main results

* `DerivedGeometry.exists_smooth_nullTests_factorization`: the factorisation, smooth on `H₀`.
* `DerivedGeometry.conditions_of_smooth`: the conditions ascend.
* `DerivedGeometry.conditions_of_smooth_cover`: the conditions descend.
* `DerivedGeometry.isQuasiSmoothAlgebra_of_smooth`,
  `DerivedGeometry.isQuasiSmoothAlgebra_of_smooth_cover`: so does quasi-smoothness.
-/

universe u v

open CategoryTheory CommDGAlgCat TensorProduct

noncomputable section

namespace DerivedGeometry

open Amplitude

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A flat map smooth on `H₀` is an extension with null tests, smooth on `H₀`, followed by a map
along which the linear complexes have the same homology. -/
theorem exists_smooth_nullTests_factorization {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
    (GB : FreeGenerators B) {f : A ⟶ B} (hflat : IsFlatMap f)
    (hs : (mapZeroHomology f).toRingHom.Smooth) :
    ∃ E : CellExtension A, (∀ j : ℕ, 1 ≤ j → NullTests E.incl (E.generators GA).classZero j) ∧
      (mapZeroHomology E.incl).toRingHom.Smooth ∧
      Set.range (PrimeSpectrum.comap (mapZeroHomology f).toRingHom) ⊆
        Set.range (PrimeSpectrum.comap (mapZeroHomology E.incl).toRingHom) ∧
      (IsExactAfterTensor GB ↔ IsExactAfterTensor (E.generators GA)) ∧
      (IsFiniteDegreeOne GB ↔ IsFiniteDegreeOne (E.generators GA)) := by
  obtain ⟨E, q, rfl, hnull, hinj, hsurj⟩ := exists_nullTests_factorization GA GB hflat hs
  let e := RingEquiv.ofBijective (mapZeroHomology q).toRingHom
    ⟨injective_mapZeroHomology_of_injective (by simpa using hinj 0),
      surjective_mapZeroHomology_of_surjective (by simpa using hsurj 0)⟩
  have hincl : (mapZeroHomology E.incl).toRingHom =
      e.symm.toRingHom.comp (mapZeroHomology (E.incl ≫ q)).toRingHom := RingHom.ext fun c =>
    (e.symm_apply_eq.2 (mapZeroHomology_comp_apply E.incl q c)).symm
  refine ⟨E, hnull, ?_, ?_, ?_, (isFiniteDegreeOne_iff GB (E.generators GA) hinj hsurj).symm⟩
  · rw [hincl]
    exact hs.comp (RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
  · rintro _ ⟨p, rfl⟩
    refine ⟨PrimeSpectrum.comap (mapZeroHomology q).toRingHom p, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun φ => PrimeSpectrum.comap φ p)
      (RingHom.ext fun c => (mapZeroHomology_comp_apply E.incl q c).symm)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · exact isExactAfterTensor _ ((linearDWith_exact_iff GB (E.generators GA) hinj hsurj).2
        fun N _ _ _ hd z hz hzd => h.exists_linearDWith N hd z hz hzd)
    · exact isExactAfterTensor _ ((linearDWith_exact_iff GB (E.generators GA) hinj hsurj).1
        fun N _ _ _ hd z hz hzd => h.exists_linearDWith N hd z hz hzd)

namespace CellExtension

variable {A : CommDGAlgCat.{u} k} (E : CellExtension A) (G : FreeGenerators A)
  (hnull : ∀ j : ℕ, 1 ≤ j → NullTests E.incl (E.generators G).classZero j)
include hnull

/-- Exactness after tensor products passes to an extension with null tests. -/
theorem isExactAfterTensor_generators_of_nullTests (h : IsExactAfterTensor G) :
    IsExactAfterTensor (E.generators G) := by
  refine Amplitude.isExactAfterTensor _ fun N _ _ d hd w hw hdw => ?_
  let := Module.compHom N (mapZeroHomology E.incl).toRingHom
  have hN : ∀ (c : A.zeroHomology) (y : N), c • y = mapZeroHomology E.incl c • y := fun _ _ => rfl
  obtain ⟨z, η, hz, hdz, hη, rfl⟩ :=
    exists_eq_mapDomain_add_linearDWith G N hN hnull (by omega) w hw hdw
  obtain ⟨ζ, hζ, rfl⟩ := h.exists_linearDWith N hd z hz hdz
  exact ⟨ζ.mapDomain (E.baseIndex G) + η,
    fun i hi => by rw [Finsupp.add_apply, hη i hi, E.mapDomain_apply_of_degree G hζ hi, add_zero],
    by rw [map_add, E.linearDWith_mapDomain G N hN]⟩

/-- Finiteness in degree one passes to an extension with null tests, flat on `H₀`. -/
theorem isFiniteDegreeOne_generators_of_nullTests
    (hflat : (mapZeroHomology E.incl).toRingHom.Flat) (h : IsFiniteDegreeOne G) :
    IsFiniteDegreeOne (E.generators G) := by
  classical
  algebraize [(mapZeroHomology E.incl).toRingHom]
  let T := E.total.zeroHomology
  let GE := E.generators G
  have hε := IsBaseChange.linearMap A.zeroHomology T
  have hN : ∀ (c : A.zeroHomology) (y : T), c • y = mapZeroHomology E.incl c • y :=
    fun c y => Algebra.smul_def c y
  obtain ⟨m, z, hz, hspan⟩ := h
  let ι := Finsupp.mapRange.linearMap (α := G.Index) (Algebra.linearMap A.zeroHomology T)
  let Z := fun j => (ι (z j)).mapDomain (E.baseIndex G)
  refine ⟨m, Z, fun j => ⟨(GE.mem_linearPiece).2
    fun _ hl => E.mapDomain_apply_of_degree G (fun i hi => ?_) hl, ?_⟩, fun w hw hdw => ?_⟩
  · show Algebra.linearMap A.zeroHomology T (z j i) = 0
    rw [(G.mem_linearPiece).1 (hz j).1 i hi, map_zero]
  · rw [← GE.linearDWith_self, E.linearDWith_mapDomain G T hN, linearDWith_mapRange,
      G.linearDWith_self, (hz j).2, map_zero, Finsupp.mapDomain_zero]
  rw [← GE.linearDWith_self] at hdw ⊢
  obtain ⟨x, η, hx, hdx, hη, rfl⟩ := exists_eq_mapDomain_add_linearDWith G T hN hnull le_rfl w
    ((GE.mem_linearPiece).1 hw) hdw
  let M : Submodule T (GE.Index →₀ T) := Submodule.span T (Set.range Z) ⊔
    (Finsupp.supported T T {i | GE.degree i = 2}).map (GE.linearDWith T)
  suffices hmem : x.mapDomain (E.baseIndex G) + GE.linearDWith T η ∈ M by
    obtain ⟨s, hs, _, ⟨θ, hθ, rfl⟩, e⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun T).1 hs
    exact ⟨c, θ, (GE.mem_linearPiece).2 ((Finsupp.mem_supported' _ _).1 hθ), e.symm⟩
  refine add_mem ?_ (Submodule.mem_sup_right ⟨η, (Finsupp.mem_supported' _ _).2 hη, rfl⟩)
  obtain ⟨c, ⟨c₀, rfl⟩, rfl⟩ := exists_cycles_equiv G hε hx hdx
  clear hx hdx hw hdw
  induction c₀ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, Finsupp.mapDomain_add]
    exact add_mem ha hb
  | tmul t v =>
    obtain ⟨c, θ, hθ, hv⟩ := hspan v.1 ((G.mem_linearPiece).2 ((Finsupp.mem_supported' _ _).1
      (v.2 : _ ∧ _).1)) ((LinearMap.congr_fun G.linearDWith_self _).symm.trans
        (LinearMap.mem_ker.1 (v.2 : _ ∧ _).2))
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, IsBaseChange.equiv_tmul, hv,
      Finsupp.mapDomain_smul]
    refine M.smul_mem t ?_
    rw [map_add, map_sum, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum]
    refine add_mem (sum_mem fun j _ => Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [map_smul, ← algebraMap_smul T (c j) (ι (z j)), Finsupp.mapDomain_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · refine ⟨(ι θ).mapDomain (E.baseIndex G), (Finsupp.mem_supported' _ _).2
        fun _ hl => E.mapDomain_apply_of_degree G (fun i hi => ?_) hl, ?_⟩
      · show Algebra.linearMap A.zeroHomology T (θ i) = 0
        rw [(G.mem_linearPiece).1 hθ i hi, map_zero]
      · rw [E.linearDWith_mapDomain G T hN, linearDWith_mapRange, G.linearDWith_self]

end CellExtension

section Ascent

variable {A B : CommDGAlgCat.{u} k} {f : A ⟶ B} (GA : FreeGenerators A) (GB : FreeGenerators B)
  (hflat : IsFlatMap f) (hs : (mapZeroHomology f).toRingHom.Smooth)
include hflat hs

/-- **The amplitude conditions ascend along smooth maps.** -/
theorem conditions_of_smooth (h : IsExactAfterTensor GA ∧ IsFiniteDegreeOne GA) :
    IsExactAfterTensor GB ∧ IsFiniteDegreeOne GB := by
  obtain ⟨E, hnull, hsE, -, hex, hfin⟩ := exists_smooth_nullTests_factorization GA GB hflat hs
  exact ⟨hex.2 (E.isExactAfterTensor_generators_of_nullTests GA hnull h.1),
    hfin.2 (E.isFiniteDegreeOne_generators_of_nullTests GA hnull hsE.flat h.2)⟩

/-- **Quasi-smoothness ascends along smooth maps.** -/
theorem isQuasiSmoothAlgebra_of_smooth [IsNoetherianRing k] (hA : IsSemifree A)
    (hB : IsSemifree B) [Algebra.FiniteType k A.zeroHomology]
    [Algebra.FiniteType k B.zeroHomology] (h : DG.IsQuasiSmoothAlgebra ⟨A, hA⟩) :
    DG.IsQuasiSmoothAlgebra ⟨B, hB⟩ := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hB
  exact (isQuasiSmoothAlgebra_iff GB).2
    (conditions_of_smooth GA GB hflat hs ((isQuasiSmoothAlgebra_iff GA).1 h))

end Ascent

section Descent

variable {A : CommDGAlgCat.{u} k} {ι : Type v} {B : ι → CommDGAlgCat.{u} k} {f : ∀ i, A ⟶ B i}
  (hflat : ∀ i, IsFlatMap (f i)) (hs : ∀ i, (mapZeroHomology (f i)).toRingHom.Smooth)
  (hcover : ∀ p, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (mapZeroHomology (f i)).toRingHom))
include hflat hs hcover

/-- **The amplitude conditions descend along smooth covers.** -/
theorem conditions_of_smooth_cover (GA : FreeGenerators A) (GB : ∀ i, FreeGenerators (B i))
    (h : ∀ i, IsExactAfterTensor (GB i) ∧ IsFiniteDegreeOne (GB i)) :
    IsExactAfterTensor GA ∧ IsFiniteDegreeOne GA := by
  classical
  choose E hnull hsE hrange hex hfin using fun i =>
    exists_smooth_nullTests_factorization GA (GB i) (hflat i) (hs i)
  let R := A.zeroHomology
  let T := fun i => (E i).total.zeroHomology
  let (i : ι) : Algebra R (T i) := (mapZeroHomology (E i).incl).toRingHom.toAlgebra
  have (i : ι) : Algebra.Smooth R (T i) := hsE i
  obtain ⟨s, -, hff⟩ := Algebra.exists_finset_smooth_faithfullyFlat_pi (R := R) (S := T) fun p =>
    (hcover p).imp fun i hi => hrange i hi
  refine ⟨Amplitude.isExactAfterTensor _ fun N _ _ d hd z hz hdz => ?_, ?_⟩
  · suffices hmem : z ∈ (Finsupp.supported N R {i | GA.degree i = d + 1}).map
        (GA.linearDWith N) by
      obtain ⟨w, hw, rfl⟩ := hmem
      exact ⟨w, (Finsupp.mem_supported' _ _).1 hw, rfl⟩
    refine Submodule.mem_of_forall_one_tmul_mem_baseChange (T := fun i : s => T i) _ fun i => ?_
    let N' := T i ⊗[R] N
    have hN : ∀ (c : R) (y : N'), c • y = mapZeroHomology (E i).incl c • y :=
      fun c y => (algebraMap_smul (T i) c y).symm
    have hε : IsBaseChange (T i) (TensorProduct.mk R (T i) N 1) :=
      TensorProduct.isBaseChange R N (T i)
    let z' := Finsupp.mapRange.linearMap (α := GA.Index) (TensorProduct.mk R (T i) N 1) z
    have hdz' : GA.linearDWith N' z' = 0 := by rw [linearDWith_mapRange, hdz, map_zero]
    obtain ⟨η, hη, hηz⟩ := ((hex i).1 (h i).1).exists_linearDWith N' hd
      (z'.mapDomain ((E i).baseIndex GA)) (fun _ hl => (E i).mapDomain_apply_of_degree GA
        (fun j hj => show (1 : T i) ⊗ₜ z j = 0 by rw [hz j hj, tmul_zero]) hl)
      (by rw [(E i).linearDWith_mapDomain GA N' hN, hdz', Finsupp.mapDomain_zero])
    obtain ⟨η₀, hη₀, hη₀z⟩ :=
      CellExtension.exists_linearDWith_eq_of_mapDomain GA N' hN (hnull i) hη hηz
    obtain ⟨c, hc, hc'⟩ := exists_boundary_equiv GA hε hη₀
    convert hc using 1
    refine ((hε.finsuppPow GA.Index).equiv.injective ?_)
    rw [hc', hη₀z, IsBaseChange.equiv_tmul, one_smul]
  · let Z₁ := Finsupp.supported R R {i | GA.degree i = 1} ⊓ LinearMap.ker (GA.linearDWith R)
    -- finitely many cycles generate over the members of the finite cover
    have hfg : ∀ i : s, ∃ P : Submodule R (GA.Index →₀ R), P.FG ∧ P ≤ Z₁ ∧
        ∀ x : GA.Index →₀ T i, (∀ j, GA.degree j ≠ 1 → x j = 0) →
          GA.linearDWith (T i) x = 0 →
          ((IsBaseChange.linearMap R (T i)).finsuppPow GA.Index).equiv.symm x ∈
            (P ⊔ (Finsupp.supported R R {i | GA.degree i = 2}).map
              (GA.linearDWith R)).baseChange (T i) := by
      intro i
      let GE := (E i).generators GA
      let Φ := ((IsBaseChange.linearMap R (T i)).finsuppPow GA.Index).equiv
      have hN : ∀ (c : R) (y : T i), c • y = mapZeroHomology (E i).incl c • y :=
        fun c y => Algebra.smul_def c y
      obtain ⟨m, Z, hZ, hspan⟩ := (hfin i).1 (h i).2
      choose y η hy hdy hη hZy using fun j => CellExtension.exists_eq_mapDomain_add_linearDWith GA
        (T i) hN (hnull i) le_rfl (Z j) ((GE.mem_linearPiece).1 (hZ j).1)
        (by rw [GE.linearDWith_self]; exact (hZ j).2)
      choose c hc hcy using fun j =>
        exists_cycles_equiv GA (IsBaseChange.linearMap R (T i)) (hy j) (hdy j)
      choose P hP hPle hcP using fun j => Submodule.exists_fg_le_mem_baseChange (hc j)
      refine ⟨⨆ j, P j, Submodule.fg_iSup _ hP, iSup_le hPle, fun x hx hdx => ?_⟩
      obtain ⟨a, θ, hθ, hxθ⟩ := hspan (x.mapDomain ((E i).baseIndex GA))
        ((GE.mem_linearPiece).2 fun _ hl => (E i).mapDomain_apply_of_degree GA hx hl)
        (by rw [← GE.linearDWith_self, (E i).linearDWith_mapDomain GA (T i) hN, hdx,
          Finsupp.mapDomain_zero])
      obtain ⟨η₀, hη₀, hη₀x⟩ := CellExtension.exists_linearDWith_eq_of_mapDomain GA (T i) hN
        (hnull i) (d := 1) (z := x - ∑ j, a j • y j) (η := θ + ∑ j, a j • η j)
        (fun l hl => by
          rw [Finsupp.add_apply, (GE.mem_linearPiece).1 hθ l hl, zero_add,
            Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun j _ => by rw [Finsupp.smul_apply, hη j l hl, smul_zero])
        (by
          rw [← GE.linearDWith_self] at hxθ
          simp only [map_add, map_sum, map_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_finsetSum,
            Finsupp.mapDomain_smul]
          rw [hxθ]
          simp only [hZy, smul_add, Finset.sum_add_distrib]
          abel)
      obtain ⟨b, hb, hbη⟩ := exists_boundary_equiv GA (IsBaseChange.linearMap R (T i)) hη₀
      have hx' : x = ∑ j, a j • y j + Φ b := by rw [hbη, hη₀x, add_sub_cancel]
      rw [show Φ.symm x = ∑ j, a j • c j + b by
        refine Φ.injective ?_
        rw [Φ.apply_symm_apply, hx', map_add, map_sum]
        simp only [map_smul, hcy, Φ]]
      exact add_mem (sum_mem fun j _ => Submodule.smul_mem _ _
          (Submodule.baseChange_mono _ ((le_iSup P j).trans le_sup_left) (hcP j)))
        (Submodule.baseChange_mono _ le_sup_right hb)
    choose P hP hPle hmem using hfg
    obtain ⟨m, z, hz⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.fg_iSup P hP)
    have hzmem : ∀ j, z j ∈ Z₁ := fun j =>
      iSup_le hPle (hz.le (Submodule.subset_span ⟨j, rfl⟩))
    refine ⟨m, z, fun j => ⟨(GA.mem_linearPiece).2 ((Finsupp.mem_supported' _ _).1 (hzmem j).1),
      (LinearMap.congr_fun GA.linearDWith_self _).symm.trans (LinearMap.mem_ker.1 (hzmem j).2)⟩,
      fun w hw hdw => ?_⟩
    suffices hw' : w ∈ (⨆ i, P i) ⊔
        (Finsupp.supported R R {i | GA.degree i = 2}).map (GA.linearDWith R) by
      obtain ⟨p, hp, _, ⟨θ, hθ, rfl⟩, e⟩ := Submodule.mem_sup.1 hw'
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hz.ge hp)
      refine ⟨c, θ, (GA.mem_linearPiece).2 ((Finsupp.mem_supported' _ _).1 hθ), ?_⟩
      rw [← e, GA.linearDWith_self]
    refine Submodule.mem_of_forall_one_tmul_mem_baseChange (T := fun i : s => T i) _ fun i => ?_
    refine Submodule.baseChange_mono _ (sup_le_sup_right (le_iSup P i) _) ?_
    convert hmem i (Finsupp.mapRange.linearMap (Algebra.linearMap R (T i)) w) (fun j hj => by
        show Algebra.linearMap R (T i) (w j) = 0
        rw [(GA.mem_linearPiece).1 hw j hj, map_zero])
      (by rw [linearDWith_mapRange, GA.linearDWith_self, hdw, map_zero]) using 1
    exact (IsBaseChange.equiv_symm_apply _ w).symm

/-- **Quasi-smoothness descends along smooth covers.** -/
theorem isQuasiSmoothAlgebra_of_smooth_cover [IsNoetherianRing k] (hA : IsSemifree A)
    (hB : ∀ i, IsSemifree (B i)) [Algebra.FiniteType k A.zeroHomology]
    [∀ i, Algebra.FiniteType k (B i).zeroHomology] (h : ∀ i, DG.IsQuasiSmoothAlgebra ⟨B i, hB i⟩) :
    DG.IsQuasiSmoothAlgebra ⟨A, hA⟩ := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  have GB := fun i => (FreeGenerators.nonempty_of_isSemifree (hB i)).some
  exact (isQuasiSmoothAlgebra_iff GA).2 (conditions_of_smooth_cover hflat hs hcover GA GB
    fun i => (isQuasiSmoothAlgebra_iff (GB i)).1 (h i))

end Descent

end DerivedGeometry

end
