import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Family
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Topology.Sober

/-!
# Dévissage of coherent modules

On a Noetherian scheme a property of modules that passes between the terms of short exact
sequences and to retracts holds for all coherent modules once, for every point, it holds for one
coherent module supported on the closure of the point, nonzero there and killed by its prime.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsExactClass.of_coherent`: dévissage.
* `AlgebraicGeometry.Scheme.Modules.IsExactClass.of_coherent_of_induction`: the test module at a
  point may use the property for the modules with smaller support.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A module that tests the property at the point `η`: coherent, with the property, supported on
the closure of `η`, nonzero at `η`, and killed near `η` by the prime of `η`. -/
structure IsTestModule (P : ObjectProperty X.Modules) (G : X.Modules) (η : X) : Prop where
  coherent : coherent G
  prop : P G
  supported : SupportedIn G (closure {η})
  not_isZeroAt : ¬ IsZeroAt G η
  exists_killed : ∃ (V : X.Opens) (hV : IsAffineOpen V) (hη : η ∈ V),
    ∀ g ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal, ∀ n : Γ(G, V), g • n = 0

/-- A nonempty closed set of a scheme has a point with no other generisation in it. -/
theorem exists_generic_mem (W : Closeds X) {x : X} (hx : x ∈ (W : Set X)) :
    ∃ η ∈ (W : Set X), ∀ y ∈ (W : Set X), y ⤳ η → y = η := by
  obtain ⟨T, hT, hxT, hmax⟩ := exists_preirreducible (X := W) ({⟨x, hx⟩} : Set W)
    isPreirreducible_singleton
  have hTi : IsIrreducible (Subtype.val '' closure T) :=
    (show IsIrreducible (closure T) from
      ⟨⟨⟨x, hx⟩, subset_closure (hxT rfl)⟩, hT.closure⟩).image _ continuous_subtype_val.continuousOn
  have hTc : IsClosed (Subtype.val '' closure T) :=
    W.isClosed.isClosedMap_subtype_val _ isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober hTi hTc
  have hηT : η ∈ Subtype.val '' closure T := hη.mem
  obtain ⟨η', hη'T, rfl⟩ := hηT
  refine ⟨η'.1, η'.2, fun y hy hyη => ?_⟩
  have h1 : closure T ⊆ closure {(⟨y, hy⟩ : W)} := fun z hz => by
    rw [← specializes_iff_mem_closure, ← Topology.IsInducing.subtypeVal.specializes_iff]
    exact hyη.trans (hη.specializes ⟨z, hz, rfl⟩)
  have h2 : closure {(⟨y, hy⟩ : W)} = T :=
    hmax _ isPreirreducible_singleton.closure (subset_closure.trans h1)
  have hy' : (y : X) ∈ Subtype.val '' closure T :=
    ⟨⟨y, hy⟩, subset_closure (h2 ▸ subset_closure rfl), rfl⟩
  exact ((hη.specializes hy').antisymm hyη).eq.symm

variable [IsNoetherian X] {P : ObjectProperty X.Modules} (hP : IsExactClass P)
  {W : Closeds X}
  (IH : ∀ M : X.Modules, Modules.coherent M → ∀ W' < W, SupportedIn M (W' : Set X) → P M)
include hP IH

/-- A module supported in `W` and nonzero at a generic point of `W` has a subobject with the
property that is nonzero there. -/
theorem exists_subobject_of_not_isZeroAt {η : X} (hη : η ∈ W)
    (hgen : ∀ y ∈ (W : Set X), y ⤳ η → y = η) {G : X.Modules} (hG : IsTestModule P G η)
    {Q : X.Modules} (hQ : Modules.coherent Q) (hQW : SupportedIn Q (W : Set X))
    (hQη : ¬ IsZeroAt Q η) :
    ∃ (I : X.Modules) (ι : I ⟶ Q), Mono ι ∧ Modules.coherent I ∧ P I ∧ ¬ IsZeroAt I η := by
  obtain ⟨V, hV, hηV, hkill⟩ := hG.exists_killed
  have := hQ.1
  have := hG.coherent.1
  have := hQ.2 V hV
  have := hG.coherent.2 V hV
  have := isNoetherianRing_sections hV
  set p := hV.primeIdealOf ⟨η, hηV⟩ with hp
  have hpmem : p ∈ Module.support Γ(X, V) Γ(Q, V) :=
    Classical.not_not.mp fun h => hQη ((isZeroAt_iff_notMem_support hV hηV).mpr h)
  have hmin : p.asIdeal ∈ (Module.annihilator Γ(X, V) Γ(Q, V)).minimalPrimes := by
    rw [Module.support_eq_zeroLocus] at hpmem
    refine ⟨⟨p.isPrime, hpmem⟩, fun q hq hqp => ?_⟩
    let q' : PrimeSpectrum Γ(X, V) := ⟨q, hq.1⟩
    have hq'mem : q' ∈ Module.support Γ(X, V) Γ(Q, V) := by
      rw [Module.support_eq_zeroLocus]; exact hq.2
    let y : X := hV.fromSpec q'
    have hyV : y ∈ V := by
      change y ∈ (V : Set X)
      rw [← hV.range_fromSpec]; exact ⟨q', rfl⟩
    have hyq : hV.primeIdealOf ⟨y, hyV⟩ = q' :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf _)
    have hyη : y ⤳ η := by
      have := ((PrimeSpectrum.le_iff_specializes q' p).mp hqp).map hV.fromSpec.continuous
      rwa [hp, hV.fromSpec_primeIdealOf] at this
    have hyW : y ∈ (W : Set X) := by
      by_contra hy
      have := (isZeroAt_iff_notMem_support hV hyV).mp (hQW y hy)
      rw [hyq] at this
      exact this hq'mem
    have he := hgen y hyW hyη
    have : q' = p := by
      rw [← hyq, hp]; congr 1; exact Subtype.ext he
    exact (congrArg PrimeSpectrum.asIdeal this).ge
  obtain ⟨-, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ hmin)
  let m : Γ(Q, V) := f 1
  have hm (c : Γ(X, V)) : c • m = 0 ↔ c ∈ p.asIdeal := by
    rw [← _root_.map_smul, map_eq_zero_iff _ hf, ← Ideal.Quotient.eq_zero_iff_mem]
    simp [Algebra.smul_def]
  obtain ⟨I, ι, hι, hI, hIS⟩ := exists_coherent_subobject hQ hV (Γ(X, V) ∙ m)
  have := hI.1
  obtain ⟨m', hm'⟩ := (hIS m).mp (Submodule.mem_span_singleton_self m)
  have hm'' (c : Γ(X, V)) : c • m' = 0 ↔ c ∈ p.asIdeal := by
    rw [← hm, ← map_eq_zero_iff _ (app_injective_of_mono ι V), Hom.app_smul, hm']
  let u := LinearMap.toSpanSingleton Γ(X, V) Γ(I, V) m'
  have hu : Function.Surjective u := fun z => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hIS (ι.app V z)).mpr ⟨z, rfl⟩)
    exact ⟨c, app_injective_of_mono ι V (by simp [u, Hom.app_smul, hm', hc])⟩
  have hIη : ¬ IsZeroAt I η := by
    rw [isZeroAt_iff_notMem_support hV hηV, Classical.not_not, Module.mem_support_iff']
    exact ⟨m', fun c hc h => hc ((hm'' c).mp h)⟩
  refine ⟨I, ι, hι, hI, ?_, hIη⟩
  obtain ⟨r, n, hn, hgen'⟩ := exists_family_indep_mod_prime p.asIdeal p.isPrime.ne_top hkill
  have hr : 0 < r := by
    refine Nat.pos_of_ne_zero fun h0 => hG.not_isZeroAt ?_
    rw [isZeroAt_iff_notMem_support hV hηV, Module.notMem_support_iff']
    intro x
    obtain ⟨s, hs, c, hc⟩ := hgen' x
    subst h0
    exact ⟨s, hs, by rw [← hc]; simp⟩
  have hker (i : Fin r) : LinearMap.ker u ≤
      LinearMap.ker (LinearMap.toSpanSingleton Γ(X, V) Γ(G, V) (n i)) := fun c hc =>
    hkill c ((hm'' c).mp hc) _
  let g (i : Fin r) : Γ(I, V) →ₗ[Γ(X, V)] Γ(G, V) :=
    (LinearMap.ker u).liftQ _ (hker i) ∘ₗ (u.quotKerEquivOfSurjective hu).symm.toLinearMap
  have hg (i : Fin r) (c : Γ(X, V)) : g i (c • m') = c • n i := by
    have : (u.quotKerEquivOfSurjective hu).symm (u c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change g i (u c) = _
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  let Ir : ULift.{u} (Fin r) → X.Modules := fun _ => I
  have hIr := coherent_pi Ir fun _ => hI
  have := hIr.1
  have : ∀ i, (Ir i).IsQuasicoherent := fun _ => hI.1
  let φ : Γ(∏ᶜ Ir, V) →ₗ[Γ(X, V)] Γ(G, V) :=
    ∑ i : Fin r, g i ∘ₗ (Pi.π Ir ⟨i⟩).appLinearMap V
  have hIW : SupportedIn (∏ᶜ Ir) (W : Set X) := fun x hx =>
    isZeroAt_pi Ir fun _ => (hQW.of_mono ι) x hx
  have hGW : SupportedIn G (W : Set X) := fun x hx =>
    hG.supported x fun h => hx (closure_minimal (Set.singleton_subset_iff.mpr hη) W.isClosed h)
  have hφ (x : Γ(∏ᶜ Ir, V)) (c : Fin r → Γ(X, V))
      (hc : ∀ i, (Pi.π Ir ⟨i⟩).app V x = c i • m') : φ x = ∑ i, c i • n i := by
    simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, Hom.appLinearMap_apply, hc, hg]
  have key : P (∏ᶜ Ir) ↔ P G := by
    refine IsExactClass.iff_of_linearMap hP IH hη hIr hG.coherent hIW hGW hV hηV φ
      (fun x hx => ?_) (fun y => ?_)
    · choose c hc using fun i : Fin r => hu ((Pi.π Ir ⟨i⟩).app V x)
      simp only [u, LinearMap.toSpanSingleton_apply] at hc
      refine ⟨1, fun h => p.isPrime.one_notMem h, ?_⟩
      rw [one_smul]
      refine pi_ext Ir V fun ⟨i⟩ => ?_
      rw [map_zero, ← hc i]
      exact (hm'' _).mpr (hn c ((hφ x c fun i => (hc i).symm).symm.trans hx) i)
    · obtain ⟨s, hs, c, hc⟩ := hgen' y
      let inj (i : Fin r) : I ⟶ ∏ᶜ Ir := Pi.lift fun j => if j.down = i then 𝟙 I else 0
      refine ⟨s, hs, ∑ i, (inj i).app V (c i • m'), ?_⟩
      rw [← hc]
      refine hφ _ c fun j => ?_
      rw [map_sum, Finset.sum_eq_single j]
      · rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
        simp [inj]
      · intro i _ hij
        rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
        simp [inj, Ne.symm hij]
      · simp
  refine hP.of_retract (Pi.lift fun _ => 𝟙 I) (Pi.π Ir ⟨⟨0, hr⟩⟩) (Pi.lift_π _ _) hIr hI (key.mpr hG.prop)

omit IH in
/-- **Dévissage.** A property of modules on a Noetherian scheme that passes between the terms of
short exact sequences of coherent modules and to retracts holds for every coherent module if, for
every point, it holds for a test module as soon as it holds for all coherent modules supported in a
proper closed subset of the closure of the point. -/
theorem IsExactClass.of_coherent_of_induction
    (hgen : ∀ η : X, (∀ M : X.Modules, Modules.coherent M → ∀ W' < Closeds.closure {η},
      SupportedIn M (W' : Set X) → P M) → ∃ G, IsTestModule P G η) {M : X.Modules}
    (hM : Modules.coherent M) : P M := by
  suffices h : ∀ (W : Closeds X) (M : X.Modules), Modules.coherent M →
      SupportedIn M (W : Set X) → P M from
    h ⊤ M hM fun x hx => (hx (Set.mem_univ x)).elim
  intro W
  refine WellFoundedLT.induction
    (motive := fun W : Closeds X => ∀ M : X.Modules, Modules.coherent M →
      SupportedIn M (W : Set X) → P M) W ?_
  intro W IH M hM hMW
  have IH' : ∀ M : X.Modules, Modules.coherent M → ∀ W' < W, SupportedIn M (W' : Set X) → P M :=
    fun M hM W' h => IH W' h M hM
  rcases (W : Set X).eq_empty_or_nonempty with hW | ⟨x, hx⟩
  · exact hP.of_isZero M (isZero_of_supportedIn_empty (hW ▸ hMW))
  obtain ⟨η, hη, hηgen⟩ := exists_generic_mem W hx
  have hle : Closeds.closure {η} ≤ W :=
    closure_minimal (Set.singleton_subset_iff.mpr hη) W.isClosed
  obtain ⟨G, hG⟩ := hgen η fun M hM W' h => IH' M hM W' (h.trans_le hle)
  have := hM.1
  obtain ⟨S, hS, hScov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  have : Finite S := hS.to_subtype
  have (U : S) : Module.Finite Γ(X, (U.1 : X.Opens)) Γ(M, (U.1 : X.Opens)) := hM.2 _ U.1.2
  have (U : S) := isNoetherianRing_sections (X := X) U.1.2
  let range {F : X.Modules} (i : F ⟶ M) (U : S) :=
    LinearMap.range (i.appLinearMap (U.1 : X.Opens))
  let T : Set (∀ U : S, Submodule Γ(X, (U.1 : X.Opens)) Γ(M, (U.1 : X.Opens))) :=
    {t | ∃ (F : X.Modules) (i : F ⟶ M), Mono i ∧ Modules.coherent F ∧ P F ∧ t = range i}
  have hT : T.Nonempty := by
    refine ⟨_, kernel (𝟙 M), kernel.ι (𝟙 M), inferInstance, coherent_kernel _ hM, ?_, rfl⟩
    exact hP.of_isZero _ (isZero_kernel_of_mono _)
  have : WellFoundedGT (∀ U : S, Submodule Γ(X, (U.1 : X.Opens)) Γ(M, (U.1 : X.Opens))) :=
    ⟨(Pi.wellFoundedLT
      (α := fun U : S => (Submodule Γ(X, (U.1 : X.Opens)) Γ(M, (U.1 : X.Opens)))ᵒᵈ)).wf⟩
  obtain ⟨-, ⟨F, i, hi, hF, hPF, rfl⟩, hmax⟩ :=
    wellFounded_gt.has_min T hT
  have := hF.1
  have hQ := coherent_cokernel i hM
  have := hQ.1
  have hQW : SupportedIn (cokernel i) (W : Set X) := hMW.of_epi (cokernel.π i)
  refine hP.middle (S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
    ⟨{ exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }, hF, hM, hQ⟩ hPF ?_
  by_cases hQη : IsZeroAt (cokernel i) η
  · exact of_isZeroAt IH' hη hQ hQW hQη
  exfalso
  obtain ⟨I, ι, hι, hI, hPI, hIη⟩ :=
    exists_subobject_of_not_isZeroAt hP IH' hη hηgen hG hQ hQW hQη
  have := hI.1
  have := isQuasicoherent_cokernel ι
  let ψ := cokernel.π i ≫ cokernel.π ι
  let F' := kernel ψ
  have hF' : Modules.coherent F' := coherent_kernel ψ hM
  have := hF'.1
  let k : F ⟶ F' := kernel.lift ψ i (by simp [ψ])
  let q : F' ⟶ I := Abelian.monoLift ι (kernel.ι ψ ≫ cokernel.π i) (by simp [ψ])
  have hq : q ≫ ι = kernel.ι ψ ≫ cokernel.π i := Abelian.monoLift_comp _ _ _
  have hk : k ≫ kernel.ι ψ = i := kernel.lift_ι ..
  have hkq : k ≫ q = 0 := by
    rw [← cancel_mono ι, Category.assoc, hq, ← Category.assoc, hk, cokernel.condition, zero_comp]
  have : Mono k := mono_of_mono_fac hk
  have : Epi q := by
    let π := cokernel.π i
    let e : Limits.pullback π ι ⟶ F' := kernel.lift ψ (pullback.fst π ι) (by
      rw [show pullback.fst π ι ≫ ψ = pullback.fst π ι ≫ π ≫ cokernel.π ι from rfl,
        ← Category.assoc, pullback.condition, Category.assoc, cokernel.condition, comp_zero])
    have he : e ≫ q = pullback.snd π ι := by
      rw [← cancel_mono ι, Category.assoc, hq, ← Category.assoc, kernel.lift_ι,
        pullback.condition]
    exact epi_of_epi_fac he
  have hsc : (ShortComplex.mk k q hkq).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {T'} g hg =>
        ⟨Abelian.monoLift i (g ≫ kernel.ι ψ) (by
            rw [Category.assoc, ← hq, ← Category.assoc, hg, zero_comp]),
          by rw [← cancel_mono (kernel.ι ψ), Category.assoc, hk, Abelian.monoLift_comp]⟩) }
  have hPF' : P F' := hP.middle ⟨hsc, hF, hF', hI⟩ hPF hPI
  have hle : range i ≤ range (kernel.ι ψ) := fun U => by
    rintro _ ⟨z, rfl⟩
    refine ⟨k.app _ z, ?_⟩
    simp only [Hom.appLinearMap_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hk]
  have heq : range i = range (kernel.ι ψ) := by
    by_contra hne
    exact hmax _ ⟨F', kernel.ι ψ, inferInstance, hF', hPF', rfl⟩ (lt_of_le_of_ne hle hne)
  have hηU : η ∈ ((⊤ : X.Opens) : Set X) := Set.mem_univ η
  rw [SetLike.mem_coe, hScov, Opens.mem_iSup] at hηU
  obtain ⟨U, hU⟩ := hηU
  rw [Opens.mem_iSup] at hU
  obtain ⟨hUS, hηU⟩ := hU
  refine hIη ((isZeroAt_iff_notMem_support U.2 hηU).mpr
    (Module.notMem_support_iff'.mpr fun z => ⟨1, ?_, ?_⟩))
  · exact fun h => (U.2.primeIdealOf ⟨η, hηU⟩).isPrime.one_notMem h
  · obtain ⟨w, rfl⟩ := app_surjective_of_epi U.2 q z
    obtain ⟨v, hv⟩ : (kernel.ι ψ).app U.1 w ∈ LinearMap.range (i.appLinearMap U.1) :=
      (congrFun heq ⟨U, hUS⟩).ge ⟨w, rfl⟩
    have : k.app U.1 v = w := app_injective_of_mono (kernel.ι ψ) U.1 (by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, hk]; exact hv)
    rw [one_smul, ← this, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hkq]
    rfl

omit IH in
/-- **Dévissage**, for a test module at every point. -/
theorem IsExactClass.of_coherent (hgen : ∀ η : X, ∃ G, IsTestModule P G η) {M : X.Modules}
    (hM : Modules.coherent M) : P M :=
  hP.of_coherent_of_induction (fun η _ => hgen η) hM

end AlgebraicGeometry.Scheme.Modules
