/-
The Thom class of a complex vector bundle of any rank.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ThomVanishing
import Canon.Lemmas.OpenCochains.Glue
import Canon.Lemmas.OpenCochains.ThomClass
import Canon.Lemmas.SingularCohomology.Chains
import Canon.FurtherNotions.IntegralChernClass
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The Thom class of a complex vector bundle

Let `V` be a complex vector bundle of rank `n` over a space that is covered by countably many of
its trivialisations, for instance over a compact space.  The cohomology of the total space
relative to the nonzero vectors vanishes below degree `2n`, and in degree `2n` there is exactly
one class that restricts on every fibre to the class of the complex orientation.

## Main definitions

* `ComparisonTheorems.FramingNumber.HasCountableCover F V`: countably many trivialisations cover the base.

## Main results

* `ComparisonTheorems.FramingNumber.subsingleton_nonzeroVectors`: the vanishing.
* `ComparisonTheorems.FramingNumber.bijective_map_nonzeroProjection`: the nonzero vectors have the
  cohomology of the base in low degrees.
* `ComparisonTheorems.FramingNumber.existsUnique_isThomClass`: the Thom class.
* `ComparisonTheorems.FramingNumber.exists_isTopChernClass`: the Euler class.
-/

open AlgebraicTopology Bundle Module OpenCochains Set Topology
open AlgebraicTopology.relativeCohomology

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- Exactness of the cochains of a pair over the whole base is the vanishing of the cohomology of
the pair. -/
theorem isExactAt_univ_iff {R : Type} [CommRing R] {W B : Type} [TopologicalSpace W]
    [TopologicalSpace B] (q : C(W, B)) (D : Set W) (m : ℕ) :
    (pair R q D).IsExactAt univ m ↔ Subsingleton (relativeCohomology R W R D m) := by
  cases m with
  | zero =>
    refine ⟨fun h => subsingleton_of_forall fun φ hφ => ?_, fun h x hx => ?_⟩
    · exact mem_relativeCoboundaries_zero_iff.2 (mem_pairVanish_univ_iff.1
        (h ⟨φ, hφ.1⟩ (mem_pairVanish_univ_iff.2 hφ.2)))
    · exact mem_pairVanish_univ_iff.2 (mem_relativeCoboundaries_zero_iff.1
        (mem_relativeCoboundaries_of_subsingleton ⟨x.2, mem_pairVanish_univ_iff.1 hx⟩))
  | succ m =>
    refine ⟨fun h => subsingleton_of_forall fun φ hφ => ?_, fun h x hx => ?_⟩
    · obtain ⟨y, hy⟩ := h ⟨φ, hφ.1⟩ (mem_pairVanish_univ_iff.2 hφ.2)
      exact mem_relativeCoboundaries_succ_iff.2
        ⟨y.1, y.2, (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hy)).symm⟩
    · obtain ⟨y, hy, hyx⟩ := mem_relativeCoboundaries_succ_iff.1
        (mem_relativeCoboundaries_of_subsingleton ⟨x.2, mem_pairVanish_univ_iff.1 hx⟩)
      exact ⟨⟨y, hy⟩, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hyx.symm)⟩

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : B → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- Countably many trivialisations of the bundle cover the base. -/
def HasCountableCover : Prop :=
  ∃ e : ℕ → Trivialization F (π F V), (∀ i, MemTrivializationAtlas (e i)) ∧
    ⋃ i, (e i).baseSet = univ

/-- The projection of a bundle, as a continuous map. -/
abbrev projection : C(TotalSpace F V, B) := ⟨π F V, FiberBundle.continuous_proj F V⟩

variable {F V}

section Chart

variable (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {U : Set B} (hU : U ⊆ e.baseSet)

/-- The chart of a trivialisation over a subset of its base set. -/
def chartOver : ↥U × F ≃ₜ ↥(projection F V ⁻¹' U) := (e.preimageHomeomorph hU).symm

/-- A vector over the base set is zero exactly when its coordinate is. -/
theorem mem_nonzeroVectors_iff {x : TotalSpace F V} (hx : x.proj ∈ e.baseSet) :
    x ∈ nonzeroVectors F V ↔ (e x).2 ≠ 0 :=
  not_congr (e.continuousLinearEquivAt ℂ x.proj hx).map_eq_zero_iff.symm

/-- The chart sends the pairs with a vector other than zero to the nonzero vectors. -/
theorem preimage_chartOver :
    offZero ↥U F = chartOver e hU ⁻¹' (Subtype.val ⁻¹' nonzeroVectors F V) := by
  ext p
  obtain ⟨x, rfl⟩ := (e.preimageHomeomorph hU).surjective p
  rw [mem_preimage, chartOver, Homeomorph.symm_apply_apply, mem_preimage,
    mem_nonzeroVectors_iff e (hU x.2), mem_offZero_iff, e.preimageHomeomorph_apply]

/-- Restriction of cochains to a chart. -/
def chartRestriction (R : Type) [CommRing R] :
    CochainSystem.Restriction (pair R (projection F V) (nonzeroVectors F V))
      (pair R (⟨Prod.fst, continuous_fst⟩ : C(↥U × F, ↥U)) (offZero ↥U F)) U :=
  (pairRestriction (projection F V) (nonzeroVectors F V) U).trans
    (homeomorphRestriction (f := overMap (projection F V) U) (h := chartOver e hU)
      (preimage_chartOver e hU))

end Chart

variable [FiniteDimensional ℂ F]

/-- The cochains of a bundle are exact below twice the rank over a subset of the base set of a
trivialisation. -/
theorem isExactAt_of_subset_baseSet {R : Type} [CommRing R] (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {U : Set B} (hU : U ⊆ e.baseSet) {m : ℕ}
    (hm : m < 2 * finrank ℂ F) :
    (pair R (projection F V) (nonzeroVectors F V)).IsExactAt U m :=
  CochainSystem.IsExactAt.of_restriction (chartRestriction e hU R)
    ((isExactAt_univ_iff _ _ m).2 (subsingleton_offZero R ↥U F
      (finrank_real_of_complex F) hm))

/-- **Vanishing below twice the rank.** -/
theorem subsingleton_nonzeroVectors (R : Type) [CommRing R] (h : HasCountableCover F V) {m : ℕ}
    (hm : m < 2 * finrank ℂ F) :
    Subsingleton (relativeCohomology R (TotalSpace F V) R (nonzeroVectors F V) m) := by
  obtain ⟨e, he, hcov⟩ := h
  refine (isExactAt_univ_iff (projection F V) _ m).1 ?_
  exact CochainSystem.isExactAt_univ (fun i => (e i).open_baseSet) hcov
    (fun i U _ hU k hk => isExactAt_of_subset_baseSet (e i) hU (hk.trans_lt hm)) m le_rfl

/-- If the cohomology of a pair vanishes in degrees `m` and `m + 1`, the restriction to the
subspace is bijective in degree `m`. -/
theorem bijective_map_restrict_of_subsingleton {R : Type} [CommRing R] {W : Type}
    [TopologicalSpace W] (D : Set W) (m : ℕ) (h₀ : Subsingleton (relativeCohomology R W R D m))
    (h₁ : Subsingleton (relativeCohomology R W R D (m + 1))) :
    Function.Bijective (singularCohomologyB.map R R m ((ContinuousMap.id W).restrict D)) := by
  have hE : ∀ {n : ℕ} (ψ : singularCochain ↥D R n),
      singularCochainMap R R n ((ContinuousMap.id W).restrict D)
        (singularCochainExtend R R n ((ContinuousMap.id W).restrict D) ψ) = ψ := fun ψ =>
    singularCochainMap_singularCochainExtend _ _ (restrict_id_injective D) ψ
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      coe_singularCocycleMap] at hc
    rw [singularCohomologyB.mk_eq_zero_iff]
    cases m with
    | zero =>
      rw [mem_singularCoboundaries_zero_iff] at hc ⊢
      exact mem_relativeCoboundaries_zero_iff.1 (mem_relativeCoboundaries_of_subsingleton
        ⟨mem_relativeCochains_iff_restrict_eq_zero.2 hc, LinearMap.mem_ker.1 φ.2⟩)
    | succ k =>
      obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ_iff.1 hc
      have hmem : φ.1 - singularCoboundary R W R k
          (singularCochainExtend R R k ((ContinuousMap.id W).restrict D) χ) ∈
            relativeCocycles R W R D (k + 1) := by
        refine ⟨mem_relativeCochains_iff_restrict_eq_zero.2 ?_, ?_⟩
        · rw [map_sub, singularCochainMap_singularCoboundary, hE, hχ, sub_self]
        · change singularCoboundary R W R (k + 1) _ = 0
          rw [map_sub, LinearMap.mem_ker.1 φ.2, singularCoboundary_sq_apply, sub_zero]
      obtain ⟨b, -, hb⟩ := mem_relativeCoboundaries_succ_iff.1
        (mem_relativeCoboundaries_of_subsingleton hmem)
      refine mem_singularCoboundaries_succ_iff.2
        ⟨b + singularCochainExtend R R k ((ContinuousMap.id W).restrict D) χ, ?_⟩
      rw [map_add, hb, sub_add_cancel]
  · intro c
    obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    set Ψ := singularCochainExtend R R m ((ContinuousMap.id W).restrict D) ψ.1 with hΨ
    have hmem : singularCoboundary R W R m Ψ ∈ relativeCocycles R W R D (m + 1) := by
      refine ⟨mem_relativeCochains_iff_restrict_eq_zero.2 ?_, singularCoboundary_sq_apply _ _ _ _ _⟩
      rw [singularCochainMap_singularCoboundary, hE, LinearMap.mem_ker.1 ψ.2]
    obtain ⟨b, hbD, hb⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_relativeCoboundaries_of_subsingleton hmem)
    refine ⟨Submodule.Quotient.mk ⟨Ψ - b, LinearMap.mem_ker.2 ?_⟩, ?_⟩
    · rw [map_sub, hb, sub_self]
    · rw [singularCohomologyB.map_mk]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      rw [coe_singularCocycleMap, map_sub, hE, mem_relativeCochains_iff_restrict_eq_zero.1 hbD,
        sub_zero]

omit [FiniteDimensional ℂ F] in
/-- The fibrewise multiplication by a complex number is continuous on the total space. -/
theorem continuous_smul_totalSpace :
    Continuous fun p : ℂ × TotalSpace F V => (⟨p.2.proj, p.1 • p.2.snd⟩ : TotalSpace F V) := by
  refine continuous_iff_continuousAt.2 fun p₀ => (FiberBundle.continuousAt_totalSpace F _).2
    ⟨((FiberBundle.continuous_proj F V).comp continuous_snd).continuousAt, ?_⟩
  let e := trivializationAt F V p₀.2.proj
  have h : ContinuousAt (fun p : ℂ × TotalSpace F V => p.1 • (e p.2).2) p₀ :=
    continuousAt_fst.smul (((FiberBundle.continuousAt_totalSpace F _).1
      (continuousAt_id (x := p₀.2))).2.comp continuousAt_snd)
  refine h.congr ?_
  filter_upwards [(e.open_baseSet.preimage ((FiberBundle.continuous_proj F V).comp
    continuous_snd)).mem_nhds (mem_baseSet_trivializationAt F V p₀.2.proj)] with p hp
  exact ((e.linear ℂ hp).map_smul p.1 p.2.snd).symm

omit [FiniteDimensional ℂ F] in
/-- The projection of a complex vector bundle induces isomorphisms in cohomology. -/
theorem bijective_map_projection (R : Type) [CommRing R] (m : ℕ) :
    Function.Bijective (singularCohomologyB.map R R m (projection F V)) := by
  let z : C(B, TotalSpace F V) := ⟨zeroSection F V, Trivialization.continuous_zeroSection ℂ⟩
  let H : ContinuousMap.Homotopy (z.comp (projection F V)) (ContinuousMap.id (TotalSpace F V)) :=
    { toFun := fun p => ⟨p.2.proj, ((p.1 : ℝ) : ℂ) • p.2.snd⟩
      continuous_toFun := continuous_smul_totalSpace.comp
        (((Complex.continuous_ofReal.comp continuous_subtype_val).comp continuous_fst).prodMk
          continuous_snd)
      map_zero_left := fun x => by simp [z, zeroSection]
      map_one_left := fun x => by simp }
  exact (singularCohomologyB.equivOfHomotopyEquiv R R m
    { toFun := projection F V, invFun := z, left_inv := ⟨H⟩,
      right_inv := ContinuousMap.Homotopic.refl _ }).bijective

/-- **The nonzero vectors in low degrees.**  The projection of the nonzero vectors induces
isomorphisms in cohomology in the degrees up to `2n - 2`, for a bundle of rank `n`. -/
theorem bijective_map_nonzeroProjection (h : HasCountableCover F V) {m : ℕ}
    (hm : m + 1 < 2 * finrank ℂ F) :
    Function.Bijective (singularCohomologyB.map ℤ ℤ m (nonzeroProjection F V)) := by
  have e : singularCohomologyB.map ℤ ℤ m (nonzeroProjection F V) =
      (singularCohomologyB.map ℤ ℤ m ((ContinuousMap.id _).restrict (nonzeroVectors F V))).comp
        (singularCohomologyB.map ℤ ℤ m (projection F V)) := by
    rw [← singularCohomologyB.map_comp]
    rfl
  rw [e]
  exact (bijective_map_restrict_of_subsingleton _ m (subsingleton_nonzeroVectors ℤ h (by omega))
    (subsingleton_nonzeroVectors ℤ h hm)).comp (bijective_map_projection ℤ m)

/-! ### The class of the complex orientation -/

/-- The scalars at which the segment from the identity to a linear map is not injective are
finite. -/
theorem finite_not_injective_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L : E →L[ℂ] E) :
    {s | ∃ v : E, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}.Finite := by
  refine (((Module.End.finite_hasEigenvalue L.toLinearMap).image
    fun μ : ℂ => (1 - μ)⁻¹).insert 0).subset ?_
  rintro s ⟨v, hv, hsv⟩
  rcases eq_or_ne s 0 with rfl | hs
  · exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨(s - 1) / s, ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
    have h : s • L v = (s - 1) • v := by
      rw [← sub_eq_zero, ← hsv, sub_smul, sub_smul, one_smul]
      abel
    change L v = ((s - 1) / s) • v
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · field_simp
    ring

/-- **A complex linear automorphism induces the identity** on the cohomology of a complex vector
space relative to the vectors other than zero. -/
theorem map_automorphism {R : Type} [CommRing R] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E ≃L[ℂ] E) {m : ℕ}
    (h : MapsTo (L : C(E, E)) ({0}ᶜ : Set E) ({0}ᶜ : Set E))
    (c : relativeCohomology R E R ({0}ᶜ : Set E) m) :
    relativeCohomology.map R R m (L : C(E, E)) h c = c := by
  set bad := {s | ∃ v : E, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • (L : E →L[ℂ] E) v = 0}
  have hpc : IsPathConnected badᶜ :=
    (finite_not_injective_segment (L : E →L[ℂ] E)).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 (fun ⟨v, hv, hsv⟩ => hv (L.injective (by simpa using hsv)))
    0 (fun ⟨v, hv, hsv⟩ => hv (by simpa using hsv))
  refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R R m
    (g := ContinuousMap.id E) h (mapsTo_id _)
    ⟨fun q => (1 - γ q.1) • q.2 + γ q.1 • L q.2, by fun_prop⟩
    (fun z => by simp) (fun z => by simp)
    (fun t v hv hq => hγ t ⟨v, hv, hq⟩)) _).trans ?_
  exact LinearMap.congr_fun (relativeCohomology.map_id R R _ m (mapsTo_id _)) _

/-! ### The Thom class -/

section Thom

variable (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {U : Set B} (hU : U ⊆ e.baseSet)
  {n : ℕ}

/-- A frame of a fibre over the base set, read in the trivialisation. -/
def frameCoord {b : B} (hb : b ∈ e.baseSet) (φ : (Fin n → ℂ) ≃L[ℂ] V b) : (Fin n → ℂ) ≃L[ℂ] F :=
  φ.trans (e.continuousLinearEquivAt ℂ b hb)

omit [FiniteDimensional ℂ F] in
/-- The pull-back of a cochain along a frame, through the chart of a trivialisation. -/
theorem singularCochainMap_fibreFrame {R : Type} [CommRing R] {b : B} (hb : b ∈ U)
    (φ : (Fin n → ℂ) ≃L[ℂ] V b) {m : ℕ}
    (x : relativeCochains R (TotalSpace F V) R (nonzeroVectors F V) m) :
    singularCochainMap R R m (fibreFrame F V b φ) x.1 =
      singularCochainMap R R m (frameCoord e (hU hb) φ : C(Fin n → ℂ, F))
        (singularCochainMap R R m (fibreMap F (⟨b, hb⟩ : ↥U))
          ((chartRestriction e hU R).res m x).1) := by
  have h1 : ((chartRestriction e hU R).res m x).1 = singularCochainMap R R m
      ((subsetInclusion (projection F V ⁻¹' U)).comp
        (chartOver e hU : C(↥U × F, ↥(projection F V ⁻¹' U)))) x.1 := by
    rw [singularCochainMap_comp]
    rfl
  rw [h1, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
    ← singularCochainMap_comp]
  refine congrArg (fun f => singularCochainMap R R m f x.1) (ContinuousMap.ext fun z => ?_)
  change (⟨b, φ z⟩ : TotalSpace F V) =
    (chartOver e hU (⟨b, hb⟩, e.continuousLinearEquivAt ℂ b (hU hb) (φ z))).1
  have h2 : chartOver e hU (⟨b, hb⟩, e.continuousLinearEquivAt ℂ b (hU hb) (φ z)) =
      ⟨⟨b, φ z⟩, hb⟩ := by
    rw [chartOver, Homeomorph.symm_apply_eq, e.preimageHomeomorph_apply]
    rfl
  rw [h2]

variable (F V) in
/-- The values of the cochains of degree `2n` on the fibres, along all frames, as tests. -/
def frameTests (k : ℕ) : CochainSystem.PointTests.{0, 0, 0, 0}
    (pair ℤ (projection F V) (nonzeroVectors F V)) (2 * k + 1) where
  Index := Σ b, (Fin (k + 1) → ℂ) ≃L[ℂ] V b
  point j := j.1
  Value := singularCochain (Fin (k + 1) → ℂ) ℤ (2 * k + 1 + 1) ⧸
    relativeCoboundaries ℤ (Fin (k + 1) → ℂ) ℤ ({0}ᶜ : Set (Fin (k + 1) → ℂ)) (2 * k + 1 + 1)
  test j := (Submodule.mkQ _).comp ((singularCochainMap ℤ ℤ (2 * k + 1 + 1)
    (fibreFrame F V j.1 j.2)).comp
      (relativeCochains ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * k + 1 + 1)).subtype)
  test_d j y := (Submodule.Quotient.mk_eq_zero _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo ℤ ℤ (2 * k + 1) _
      (mapsTo_fibreFrame F V j.1 j.2) y.2,
      (singularCochainMap_singularCoboundary ℤ ℤ (2 * k + 1) (fibreFrame F V j.1 j.2) y.1).symm⟩)
  test_vanish j U hj x hx := by
    have e : singularCochainMap ℤ ℤ (2 * k + 1 + 1) (fibreFrame F V j.1 j.2) x.1 = 0 :=
      funext fun s => mem_pairVanish_iff.1 hx _ fun t => hj
    exact (Submodule.Quotient.mk_eq_zero _).2 (e.symm ▸ Submodule.zero_mem _)

include e hU in
/-- The class of the complex orientation, and no other cocycle up to coboundaries, is found over the
open subsets of the base set of a trivialisation. -/
theorem good_of_subset_baseSet {k : ℕ} (hF : finrank ℂ F = k + 1)
    (w : relativeCocycles ℤ (Fin (k + 1) → ℂ) ℤ ({0}ᶜ : Set (Fin (k + 1) → ℂ)) (2 * k + 1 + 1)) :
    (frameTests F V k).Good (Submodule.Quotient.mk w.1) U := by
  have A : (Fin (k + 1) → ℂ) ≃L[ℂ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  have hA : ∀ L : (Fin (k + 1) → ℂ) ≃L[ℂ] F, MapsTo (L : C(Fin (k + 1) → ℂ, F))
      ({0}ᶜ : Set (Fin (k + 1) → ℂ)) ({0}ᶜ : Set F) := fun L _ hz h => hz (L.map_eq_zero_iff.1 h)
  have hA' : MapsTo (A.symm : C(F, Fin (k + 1) → ℂ)) ({0}ᶜ : Set F)
      ({0}ᶜ : Set (Fin (k + 1) → ℂ)) := fun _ hz h => hz (A.symm.map_eq_zero_iff.1 h)
  let r := chartRestriction e hU ℤ
  refine ⟨fun m hm => isExactAt_of_subset_baseSet e hU (by omega), fun x hx hx0 => ?_, ?_⟩
  · have hcyc :
        singularCoboundary ℤ (↥U × F) ℤ (2 * k + 1 + 1) (r.res (2 * k + 1 + 1) x).1 = 0 := by
      have h := (r.mem_iff (2 * k + 1 + 2) _).2 hx
      rw [r.res_d] at h
      exact mem_pairVanish_univ_iff.1 h
    let χ : relativeCocycles ℤ (↥U × F) ℤ (offZero ↥U F) (2 * k + 1 + 1) :=
      ⟨_, (r.res (2 * k + 1 + 1) x).2, hcyc⟩
    have hχ : (Submodule.Quotient.mk χ :
        relativeCohomology ℤ (↥U × F) ℤ (offZero ↥U F) (2 * k + 1 + 1)) = 0 := by
      refine eq_zero_of_forall_fibreMap ℤ ↥U F
        (by rw [finrank_real_of_complex, hF]; ring) _ fun b => ?_
      let φ : (Fin (k + 1) → ℂ) ≃L[ℂ] V b.1 :=
        A.trans (e.continuousLinearEquivAt ℂ b.1 (hU b.2)).symm
      have hφ : frameCoord e (hU b.2) φ = A := ContinuousLinearEquiv.ext (funext fun z =>
        (e.continuousLinearEquivAt ℂ b.1 (hU b.2)).apply_symm_apply (A z))
      have h0 := (Submodule.Quotient.mk_eq_zero _).1 (hx0 ⟨b.1, φ⟩ b.2)
      change singularCochainMap ℤ ℤ _ (fibreFrame F V b.1 φ) x.1 ∈ _ at h0
      rw [singularCochainMap_fibreFrame e hU b.2 φ x, hφ] at h0
      have h1 : relativeCohomology.map ℤ ℤ (2 * k + 1 + 1) (A : C(Fin (k + 1) → ℂ, F)) (hA A)
          (relativeCohomology.map ℤ ℤ (2 * k + 1 + 1) (fibreMap F b) (mapsTo_fibreMap F b)
            (Submodule.Quotient.mk χ)) = 0 := by
        rw [relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
        exact h0
      have h2 := relativeCohomology.map_map_of_comp_eq_id ℤ ℤ (2 * k + 1 + 1)
        (A : C(Fin (k + 1) → ℂ, F)) (A.symm : C(F, Fin (k + 1) → ℂ)) (hA A) hA'
        (ContinuousMap.ext A.apply_symm_apply)
        (relativeCohomology.map ℤ ℤ (2 * k + 1 + 1) (fibreMap F b) (mapsTo_fibreMap F b)
            (Submodule.Quotient.mk χ))
      rw [← h2, h1, map_zero]
    obtain ⟨y', hy', hyd⟩ := mem_relativeCoboundaries_succ_iff.1
      ((relativeCohomology.mk_eq_zero_iff χ).1 hχ)
    obtain ⟨y, hy⟩ := r.surjective (2 * k + 1) ⟨y', hy'⟩
    refine ⟨y, (r.mem_iff (2 * k + 1 + 1) _).1 (mem_pairVanish_univ_iff.2 ?_)⟩
    rw [map_sub, r.res_d, hy]
    exact sub_eq_zero.2 hyd.symm
  · let q : C(↥U × F, Fin (k + 1) → ℂ) :=
      (A.symm : C(F, Fin (k + 1) → ℂ)).comp ⟨Prod.snd, continuous_snd⟩
    have hq : MapsTo q (offZero ↥U F) ({0}ᶜ : Set (Fin (k + 1) → ℂ)) := fun p hp =>
      hA' (show p.2 ∈ ({0}ᶜ : Set F) from hp)
    obtain ⟨a, ha⟩ := r.surjective (2 * k + 1 + 1) ⟨_,
      singularCochainMap_mem_relativeCochains_of_mapsTo ℤ ℤ (2 * k + 1 + 1) q hq w.2.1⟩
    refine ⟨a, (r.mem_iff (2 * k + 1 + 2) _).1 (mem_pairVanish_univ_iff.2 ?_), fun ⟨b, φ⟩ hb =>
      (Submodule.Quotient.eq _).2 ?_⟩
    · rw [r.res_d, ha]
      change singularCoboundary ℤ (↥U × F) ℤ (2 * k + 1 + 1) (singularCochainMap ℤ ℤ _ q w.1) = 0
      rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 w.2.2, map_zero]
    · replace hb : b ∈ U := hb
      change singularCochainMap ℤ ℤ (2 * k + 1 + 1) (fibreFrame F V b φ) a.1 - w.1 ∈ _
      rw [singularCochainMap_fibreFrame e hU hb φ a, ha]
      let L : (Fin (k + 1) → ℂ) ≃L[ℂ] (Fin (k + 1) → ℂ) := (frameCoord e (hU hb) φ).trans A.symm
      have hL : MapsTo (L : C(Fin (k + 1) → ℂ, Fin (k + 1) → ℂ)) ({0}ᶜ : Set (Fin (k + 1) → ℂ))
        ({0}ᶜ : Set (Fin (k + 1) → ℂ)) := fun _ hz h => hz (L.map_eq_zero_iff.1 h)
      have h := map_automorphism L hL (Submodule.Quotient.mk w :
        relativeCohomology ℤ (Fin (k + 1) → ℂ) ℤ ({0}ᶜ : Set (Fin (k + 1) → ℂ)) (2 * k + 1 + 1))
      rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h
      have e1 : singularCochainMap ℤ ℤ (2 * k + 1 + 1)
            (frameCoord e (hU hb) φ : C(Fin (k + 1) → ℂ, F))
          (singularCochainMap ℤ ℤ (2 * k + 1 + 1) (fibreMap F (⟨b, hb⟩ : ↥U))
            (singularCochainMap ℤ ℤ (2 * k + 1 + 1) q w.1)) =
          singularCochainMap ℤ ℤ (2 * k + 1 + 1) (L : C(Fin (k + 1) → ℂ, Fin (k + 1) → ℂ)) w.1 := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
          ← singularCochainMap_comp]
        rfl
      exact e1.symm ▸ h

/-- **The Thom class.**  The total space of a complex vector bundle of positive rank has exactly one
class relative to the nonzero vectors that restricts on every fibre to the class of the complex
orientation. -/
theorem existsUnique_isThomClass_succ (h : HasCountableCover F V) {k : ℕ}
    (hF : finrank ℂ F = k + 1) : ∃! u, IsThomClass F V (k + 1) u := by
  obtain ⟨e, he, hcov⟩ := h
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (complexGenerator (k + 1))
  have hgood := CochainSystem.PointTests.good_univ (frameTests F V k)
    (v := Submodule.Quotient.mk w.1) (fun i => (e i).open_baseSet) hcov
    fun i U _ hU => good_of_subset_baseSet (e i) hU hF w
  obtain ⟨-, huniq, a, ha, haw⟩ := hgood
  let χ : relativeCocycles ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * k + 1 + 1) :=
    ⟨a.1, a.2, mem_pairVanish_univ_iff.1 ha⟩
  have hu : IsThomClass F V (k + 1) (Submodule.Quotient.mk χ) := fun b φ => by
    rw [← hw]
    exact (relativeCohomology.mk_eq_mk_iff _ _).2
      ((Submodule.Quotient.eq _).1 (haw ⟨b, φ⟩ trivial))
  refine ⟨Submodule.Quotient.mk χ, hu, fun u h => ?_⟩
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, hy⟩ := huniq (⟨ψ.1, ψ.2.1⟩ - a) (mem_pairVanish_univ_iff.2 (by
      change singularCoboundary ℤ (TotalSpace F V) ℤ (2 * k + 1 + 1) (ψ.1 - a.1) = 0
      rw [map_sub, show singularCoboundary ℤ (TotalSpace F V) ℤ (2 * k + 1 + 1) ψ.1 = 0 from ψ.2.2,
        show singularCoboundary ℤ (TotalSpace F V) ℤ (2 * k + 1 + 1) a.1 = 0 from
          mem_pairVanish_univ_iff.1 ha, sub_zero]))
    (fun j hj => by
      have h' := h j.1 j.2
      rw [← hw] at h'
      rw [map_sub, haw j hj]
      exact sub_eq_zero.2
        ((Submodule.Quotient.eq _).2 ((relativeCohomology.mk_eq_mk_iff _ _).1 h')))
  exact (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨y.1, y.2, (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hy)).symm⟩)

/-- The unit class is the only Thom class of a bundle of rank zero. -/
theorem existsUnique_isThomClass_zero (hF : finrank ℂ F = 0) : ∃! u, IsThomClass F V 0 u := by
  have hV : ∀ (b : B) (v : V b), v = 0 := fun b v => by
    have := finrank_zero_iff.1 hF
    exact (trivializationAt F V b).continuousLinearEquivAt ℂ b
      (mem_baseSet_trivializationAt F V b) |>.injective (Subsingleton.elim _ _)
  have h0 : nonzeroVectors F V = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hx (hV x.proj x.snd)
  have hu : IsThomClass F V 0 (unitClass ℤ h0) := fun b φ =>
    map_unitClass ℤ (fibreFrame F V b φ) (mapsTo_fibreFrame F V b φ) complexCompl_zero_eq_empty h0
  refine ⟨_, hu, fun v hv => sub_eq_zero.1 (eq_zero_of_forall_map_const_eq_zero ℤ _ fun x => ?_)⟩
  have A : (Fin 0 → ℂ) ≃L[ℂ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  let φ : (Fin 0 → ℂ) ≃L[ℂ] V x.proj :=
    A.trans ((trivializationAt F V x.proj).continuousLinearEquivAt ℂ x.proj
      (mem_baseSet_trivializationAt F V x.proj)).symm
  have key : ∀ c : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) 0,
      relativeCohomology.map ℤ ℤ 0 (ContinuousMap.const Unit x) (mapsTo_empty _ _) c =
        relativeCohomology.map ℤ ℤ 0 (ContinuousMap.const Unit 0)
          (mapsTo_empty _ _ : MapsTo _ (∅ : Set Unit) ({0}ᶜ : Set (Fin 0 → ℂ)))
          (relativeCohomology.map ℤ ℤ 0 (fibreFrame F V x.proj φ) (mapsTo_fibreFrame F V x.proj φ)
            c) := fun c => by
    rw [relativeCohomology.map_map ℤ ℤ 0 _ _ _ _ c (mapsTo_empty _ _)]
    refine LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 0 _ _
      (ContinuousMap.ext fun _ => ?_)) c
    exact congrArg (TotalSpace.mk x.proj) ((hV _ _).trans (hV _ _).symm)
  rw [key, map_sub]
  exact (congrArg _ (sub_eq_zero.2 ((hv x.proj φ).trans (hu x.proj φ).symm))).trans (map_zero _)

/-- **The Thom class.**  The total space of a complex vector bundle has exactly one class relative
to the nonzero vectors that restricts on every fibre to the class of the complex orientation. -/
theorem existsUnique_isThomClass (h : HasCountableCover F V) {n : ℕ} (hF : finrank ℂ F = n) :
    ∃! u, IsThomClass F V n u := by
  cases n with
  | zero => exact existsUnique_isThomClass_zero hF
  | succ k => exact existsUnique_isThomClass_succ h hF

end Thom

/-- **The Euler class.**  A complex vector bundle has a top Chern class. -/
theorem exists_isTopChernClass (h : HasCountableCover F V) {n : ℕ} (hF : finrank ℂ F = n) :
    ∃ c, IsTopChernClass F V n c := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isThomClass h hF
  obtain ⟨c, hc⟩ := (bijective_map_projection (F := F) (V := V) ℤ (2 * n)).2
    (relativeCohomology.forget ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n) u)
  refine ⟨c, hF, u, fun v => ⟨huniq v, fun h => h ▸ hu⟩, fun x => ?_⟩
  rw [← hc]
  exact (bijective_map_projection (F := F) (V := V) ℤ (2 * n)).1.eq_iff

end ComparisonTheorems.FramingNumber
