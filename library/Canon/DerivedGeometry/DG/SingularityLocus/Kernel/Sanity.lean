import Canon.DerivedGeometry.DG.DifferentialsMap.Sanity
import Canon.DerivedGeometry.DG.SingularityLocus.Kernel
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusCodifferential

/-!
# Tests of the kernel of the singular codifferential

* A point is in the kernel exactly if its functional on `H¹(f*T(Z))` vanishes on the image of
  `H¹(T(Z'))`; the zero section always is.
* The kernel is the zero section exactly if `H¹(T(Z')) → H¹(f*T(Z))` is onto, which says that the
  singular codifferential is a closed embedding; so it is for an identity.
* Between derived zero loci in affine spaces, for a map with `εⱼ ↦ ∑ cⱼₗ ε'ₗ` on the generators that
  bound the equations, the kernel consists of the points `(q, t)` with `t c(q) = 0`.
* On `k[x, ε]`, `|ε| = 1`, `d ε = 0`, where the singularities are a plane with coordinates `x` and
  `t`, the kernel of the map `ε ↦ c ε` is the curve `c(x) t = 0`: everything for `c = 0`, the zero
  section for `c = 1`, and for `c = x` the two axes.
-/

noncomputable section

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

namespace DerivedGeometry.DG.KernelSanity

section General

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] (φ : R ⟶ R')

/-- The zero section of `Sing(Z)_{Z'}`. -/
def zeroSection : Set (PrimeSpectrum (SingularityRingAlong φ)) :=
  PrimeSpectrum.zeroLocus (Set.range (SymmetricAlgebra.ι (zeroHomology R') (DegreeTwoClassAlong φ)))

/-- A point with values in a field is in the kernel exactly if its functional vanishes on the
classes that come from `T(Z')`. -/
theorem annihilatesImage_ker_iff {K : Type*} [Field K] (ev : SingularityRingAlong φ →+* K) :
    AnnihilatesImage φ ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩ ↔
      ∀ ξ, ev (SymmetricAlgebra.ι _ _ (tangentClassMap φ ξ)) = 0 := by
  refine (PrimeSpectrum.mem_zeroLocus _ _).trans (Set.range_subset_iff.trans
    (forall_congr' fun ξ => ?_))
  rw [← singularCodifferential_ι]
  rfl

/-- The zero section is in the kernel. -/
theorem zeroSection_subset : zeroSection φ ⊆ {x | AnnihilatesImage φ x} := fun x hx => by
  refine (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.range_subset_iff.2 fun ξ => ?_)
  change singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ) ∈ x.asIdeal
  rw [singularCodifferential_ι]
  exact hx ⟨_, rfl⟩

/-- The kernel is the zero section exactly if `H¹(T(Z')) → H¹(f*T(Z))` is onto, that is, if the
singular codifferential is a closed embedding. -/
theorem kernel_eq_zeroSection_iff [Module.Finite (zeroHomology R') (DegreeTwoClassAlong φ)] :
    {x | AnnihilatesImage φ x} = zeroSection φ ↔ Function.Surjective (tangentClassMap φ) := by
  refine ⟨fun h => LinearMap.range_eq_top.1 ?_, fun h => ?_⟩
  · refine (eq_top_or_exists_le_coatom _).resolve_right ?_
    rintro ⟨P, hP, hle⟩
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hP)
    let _ : Field (zeroHomology R' ⧸ m) := Ideal.Quotient.field m
    let l := e.toLinearMap.comp P.mkQ
    have hl : Function.Surjective l := e.surjective.comp P.mkQ_surjective
    let ev : SingularityRingAlong φ →ₐ[zeroHomology R'] zeroHomology R' ⧸ m :=
      SymmetricAlgebra.lift l
    have hev : ∀ ζ, ev (SymmetricAlgebra.ι _ _ ζ) = l ζ := SymmetricAlgebra.lift_ι_apply _
    have hx := (annihilatesImage_ker_iff φ ev.toRingHom).2 fun ξ => (hev _).trans (by
      change e (P.mkQ _) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).2 (hle ⟨ξ, rfl⟩), map_zero])
    obtain ⟨ζ, hζ⟩ := hl 1
    have h0 : ev (SymmetricAlgebra.ι _ _ ζ) = 0 := (h.subset hx) ⟨ζ, rfl⟩
    exact one_ne_zero (hζ.symm.trans ((hev ζ).symm.trans h0))
  · refine (Set.Subset.antisymm (fun x hx => ?_) (zeroSection_subset φ))
    refine (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.range_subset_iff.2 fun ζ => ?_)
    obtain ⟨ξ, rfl⟩ := h ζ
    rw [← singularCodifferential_ι]
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hx ⟨ξ, rfl⟩

omit [Fact (IsSemifree R')] in
/-- When `Z` is quasi-smooth the zero section is the preimage of that of `Sing(Z)`. -/
theorem mem_zeroSection_iff [Algebra ℚ k] [IsNoetherianRing k]
    [Algebra.FiniteType k (zeroHomology R)] (hR : IsSemifree R) (hR' : IsSemifree R')
    (hq : IsQuasiSmoothAlgebra ⟨R, hR⟩) (x : PrimeSpectrum (SingularityRingAlong φ)) :
    x ∈ zeroSection φ ↔ PrimeSpectrum.comap (singularityProjection φ) x ∈ zeroSectionLocus R := by
  have h : ∀ ξ, singularityProjection φ (SymmetricAlgebra.ι _ _ ξ) ∈ x.asIdeal ↔
      SymmetricAlgebra.ι _ _ (pullbackClass φ ξ) ∈ x.asIdeal := fun ξ => by
    rw [singularityProjection_ι]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    exact (h ξ).2 (hx ⟨_, rfl⟩)
  · rintro _ ⟨ζ, rfl⟩
    induction (span_range_pullbackClass hR hR' hq φ ▸ Submodule.mem_top :
        ζ ∈ Submodule.span _ _) using Submodule.span_induction with
    | mem _ hζ =>
      obtain ⟨ξ, rfl⟩ := hζ
      exact (h ξ).1 (hx ⟨ξ, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul b _ _ h => rw [map_smul, Algebra.smul_def]; exact x.asIdeal.mul_mem_left _ h

/-- So the kernel then lies over the zero section of `Sing(Z)` exactly if `H¹(T(Z')) → H¹(f*T(Z))`
is onto. -/
theorem forall_annihilatesImage_iff [Algebra ℚ k] [IsNoetherianRing k]
    [Algebra.FiniteType k (zeroHomology R)] (hR : IsSemifree R) (hR' : IsSemifree R')
    (hq : IsQuasiSmoothAlgebra ⟨R, hR⟩) :
    (∀ x, AnnihilatesImage φ x →
      PrimeSpectrum.comap (singularityProjection φ) x ∈ zeroSectionLocus R) ↔
        Function.Surjective (tangentClassMap φ) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨s, hs⟩ := (finite_degreeTwoClass G hq).fg_top
  have : Module.Finite (zeroHomology R') (DegreeTwoClassAlong φ) := by
    refine ⟨Submodule.fg_def.2 ⟨_, s.finite_toSet.image (pullbackClass φ), eq_top_iff.2 ?_⟩⟩
    rw [← span_range_pullbackClass hR hR' hq φ, Submodule.span_le]
    rintro _ ⟨ξ, rfl⟩
    induction (hs ▸ Submodule.mem_top : ξ ∈ Submodule.span _ _) using Submodule.span_induction with
    | mem _ hξ => exact Submodule.subset_span ⟨_, hξ, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul a _ _ h => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ h
  rw [← kernel_eq_zeroSection_iff]
  simp only [← mem_zeroSection_iff φ hR hR' hq]
  exact ⟨fun h => Set.Subset.antisymm h (zeroSection_subset φ), fun h x hx => h.subset hx⟩

/-- The kernel of an identity is the zero section. -/
theorem kernel_id {k : Type} [CommRing k] (R : CommDGAlgCat.{0} k) [Fact (IsSemifree R)] :
    {x | AnnihilatesImage (𝟙 R) x} = zeroSection (𝟙 R) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (zeroSection_subset _)
  refine (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.range_subset_iff.2 fun ζ => ?_)
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective ζ
  have h : tangentClassMap (𝟙 R) (DGModule.homClass ⟨c.1, c.2⟩) =
      (show DegreeTwoClassAlong (𝟙 R) from DGModule.homClass c) :=
    congrArg DGModule.homClass (Subtype.ext (AddMonoidHom.ext fun w =>
      congrArg c.1 (DFunLike.congr_fun (DifferentialsMapSanity.differentialsMap_id (A := R)) w)))
  have hx' := (PrimeSpectrum.mem_zeroLocus _ _).1 hx ⟨DGModule.homClass ⟨c.1, c.2⟩, rfl⟩
  change singularCodifferential (𝟙 R) _ ∈ x.asIdeal at hx'
  rwa [singularCodifferential_ι, h] at hx'

end General

section ZeroLoci

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {n m n' m' : ℕ}

/-- Between derived zero loci in affine spaces, for a map with `εⱼ ↦ ∑ cⱼₗ ε'ₗ` on the generators
that bound the equations, the kernel consists of the points `(q, t)` with `t c(q) = 0`. -/
theorem annihilatesImage_zeroLocus_iff {f : Fin m → MvPolynomial (Fin n) k}
    {f' : Fin m' → MvPolynomial (Fin n') k} (φ : Koszul.algebra f ⟶ Koszul.algebra f')
    (c : Fin m → Fin m' → (Koszul.algebra f').zeroCycles)
    (hφ : ∀ j, φ.hom.toAlgHom ((Koszul.generators f).gen (Koszul.eqIndex f j)) =
      ∑ l, (c j l).1 * (Koszul.generators f').gen (Koszul.eqIndex f' l))
    (x : PrimeSpectrum (SingularityRingAlong φ)) :
    AnnihilatesImage φ x ↔ ∀ l, ∑ j, (Koszul.algebra f').toZeroHomology (c j l) •
      SymmetricAlgebra.ι _ _ (pullbackClass φ (equationClass f j)) ∈ x.asIdeal := by
  have h : ∀ l, singularCodifferential φ (SymmetricAlgebra.ι _ _ (equationClass f' l)) =
      ∑ j, (Koszul.algebra f').toZeroHomology (c j l) •
        SymmetricAlgebra.ι _ _ (pullbackClass φ (equationClass f j)) := fun l => by
    rw [singularCodifferential_ι, tangentClassMap_equationClass f f' φ c hφ, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  refine (PrimeSpectrum.mem_zeroLocus _ _).trans (Set.range_subset_iff.trans
    ⟨fun hx l => h l ▸ hx _, fun hx ξ => ?_⟩)
  change singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ) ∈ x.asIdeal
  induction (span_range_equationClass f' ▸ Submodule.mem_top : ξ ∈ Submodule.span _ _) using
    Submodule.span_induction with
  | mem _ hξ =>
    obtain ⟨l, rfl⟩ := hξ
    exact (h l).symm ▸ hx l
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  | smul b _ _ h => rw [map_smul, map_smul, Algebra.smul_def]; exact x.asIdeal.mul_mem_left _ h

/-- The symmetric algebra of a free module as polynomials over an isomorphic ring. -/
def polynomialEquiv {S T M ι : Type*} [CommRing S] [CommRing T] [AddCommGroup M] [Module T M]
    (E : S ≃+* T) (b : Module.Basis ι T M) : MvPolynomial ι S ≃+* SymmetricAlgebra T M :=
  (mapEquiv ι E).trans (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv

theorem polynomialEquiv_apply {S T M ι : Type*} [CommRing S] [CommRing T] [AddCommGroup M]
    [Module T M] (E : S ≃+* T) (b : Module.Basis ι T M) (c : S) (i : ι) :
    polynomialEquiv E b (C c * X i) = E c • SymmetricAlgebra.ι T M (b i) := by
  have h : (SymmetricAlgebra.equivMvPolynomial b).symm (C (E c)) = algebraMap _ _ (E c) :=
    (SymmetricAlgebra.equivMvPolynomial b).symm.commutes (E c)
  simp [polynomialEquiv, Algebra.smul_def, h]

variable (k : Type u) [Field k] [Algebra ℚ k]

/-- The algebra `k[x, ε]`, `|ε| = 1`, `d ε = 0`. -/
abbrev oddLine : CommDGAlgCat.{u} k := Koszul.algebra (0 : Fin 1 → MvPolynomial (Fin 1) k)

/-- The element `ε`. -/
abbrev odd : (oddLine k).obj.carrier := (Koszul.generators _).gen (Koszul.eqIndex 0 0)

variable {k} (c : MvPolynomial (Fin 1) k)

/-- The polynomial `c` in `k[x, ε]`. -/
def poly : (oddLine k).zeroCycles := aeval (Koszul.coordinate 0) c

theorem exists_scale :
    ∃ φ : oddLine k ⟶ oddLine k, φ.hom.toAlgHom (odd k) = (poly c).1 * odd k := by
  have h : odd k ∈ (oddLine k).obj.deg 1 := (Koszul.generators _).gen_mem (Koszul.eqIndex 0 0)
  obtain ⟨φ, -, hφ⟩ := Koszul.exists_hom (0 : Fin 1 → MvPolynomial (Fin 1) k)
    (Koszul.coordinate 0) (fun _ => (poly c).1 * odd k)
    (fun _ => zero_add (1 : ℤ) ▸ SetLike.mul_mem_graded (poly c).2.1 h) fun _ => by
      rw [(oddLine k).obj.d_mul _ (poly c).2.1, Koszul.d_gen_eq, (poly c).2.2]
      simp
  exact ⟨φ, hφ 0⟩

/-- The map `ε ↦ c ε` of `k[x, ε]` to itself. -/
def scale : oddLine k ⟶ oddLine k := (exists_scale c).choose

/-- The coordinate `t` of the singularities over it, the value at `ε`. -/
def coordinate : SingularityRingAlong (scale c) :=
  SymmetricAlgebra.ι _ _ (pullbackClass (scale c) (equationClass 0 0))

/-- The functions on the singularities over it are the polynomials `k[x][t]`. -/
def plane : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) k) ≃+* SingularityRingAlong (scale c) :=
  polynomialEquiv (AlgEquiv.ofBijective (Presentation.classMap (Koszul.coordinate 0))
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 ((Koszul.ker_classMap 0).trans (by
      rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; rfl)), Koszul.classMap_surjective _⟩).toRingEquiv
    (equationBasis (Koszul.generators 0) (scale c))

theorem plane_apply (a : MvPolynomial (Fin 1) k) :
    plane c (C a * X 0) = (oddLine k).toZeroHomology (poly a) • coordinate c :=
  (polynomialEquiv_apply _ _ _ _).trans (by rw [equationBasis_apply]; rfl)

/-- On `k[x, ε]` the kernel of the map `ε ↦ c ε` is the curve `c(x) t = 0` in the plane of
singularities. -/
theorem annihilatesImage_scale_iff (x : PrimeSpectrum (SingularityRingAlong (scale c))) :
    AnnihilatesImage (scale c) x ↔ plane c (C c * X 0) ∈ x.asIdeal := by
  rw [plane_apply, annihilatesImage_zeroLocus_iff (scale c) (fun _ _ => poly c) fun j => by
    rw [Fin.sum_univ_one, Subsingleton.elim j 0]
    exact (exists_scale c).choose_spec]
  simp only [Fin.sum_univ_one, forall_const]
  rfl

/-- The generic point of the plane. -/
def generic : PrimeSpectrum (SingularityRingAlong (scale c)) :=
  PrimeSpectrum.comap (plane c).symm.toRingHom ⟨⊥, Ideal.isPrime_bot⟩

theorem plane_mem_generic_iff (p : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) k)) :
    plane c p ∈ (generic c).asIdeal ↔ p = 0 :=
  Eq.congr_left ((plane c).symm_apply_apply p)

/-- For `c = 0` the generic point is in the kernel, and it lies over a point of `Sing(Z)` off the
zero section. -/
theorem comap_generic_notMem :
    PrimeSpectrum.comap (singularityProjection (scale (0 : MvPolynomial (Fin 1) k))) (generic 0) ∉
      zeroSectionLocus (oddLine k) := fun h => by
  have h1 : singularityProjection (scale 0) (SymmetricAlgebra.ι _ _ (equationClass 0 0)) ∈
      (generic (0 : MvPolynomial (Fin 1) k)).asIdeal :=
    (PrimeSpectrum.mem_zeroLocus _ _).1 h ⟨_, rfl⟩
  have h2 : plane (0 : MvPolynomial (Fin 1) k) (C 1 * X 0) = singularityProjection (scale 0)
      (SymmetricAlgebra.ι _ _ (equationClass 0 0)) := by
    rw [plane_apply, poly, map_one, map_one, one_smul, singularityProjection_ι]
    rfl
  rw [← h2, plane_mem_generic_iff] at h1
  simp at h1

/-- So a point in the kernel may lie over one off the zero section. -/
theorem exists_annihilatesImage_off_zeroSection :
    ∃ (R R' : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (φ : R.1 ⟶ R'.1)
      (x : PrimeSpectrum (SingularityRingAlong φ)), AnnihilatesImage φ x ∧
        PrimeSpectrum.comap (singularityProjection φ) x ∉ zeroSectionLocus R.1 :=
  ⟨⟨oddLine ℚ, isSemifree_koszul 0⟩, ⟨oddLine ℚ, isSemifree_koszul 0⟩, scale 0, generic 0,
    (annihilatesImage_scale_iff 0 _).2 (by simp), comap_generic_notMem⟩

/-- For `c = 1` the generic point is not in the kernel. -/
theorem exists_not_annihilatesImage :
    ∃ (R R' : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (φ : R.1 ⟶ R'.1)
      (x : PrimeSpectrum (SingularityRingAlong φ)), ¬ AnnihilatesImage φ x :=
  ⟨⟨oddLine ℚ, isSemifree_koszul 0⟩, ⟨oddLine ℚ, isSemifree_koszul 0⟩, scale 1, generic 1,
    fun h => by
      rw [annihilatesImage_scale_iff, plane_mem_generic_iff] at h
      simp at h⟩

end ZeroLoci

end DerivedGeometry.DG.KernelSanity

end
