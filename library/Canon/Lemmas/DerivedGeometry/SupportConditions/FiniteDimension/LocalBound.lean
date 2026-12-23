/-
Vanishing of cohomology over a Noetherian base from exactness over the image of a flat algebra.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Amitsur
import Canon.Lemmas.Homology.LocallyExactBound
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Module.SpanRank
import Mathlib.RingTheory.Ideal.Height

/-!
# Local bounds along a flat algebra

Let `G` be a flat algebra over a Noetherian ring `A` and `K` a complex of `A`-modules whose terms
carry an action of `G`, and suppose that `K` is exact in positive degrees at every prime in the
image of `Spec G`. Off the image a prime `q` is minimal over at most `height q` elements, which
generate the unit ideal of `G` near `q`, so exactness spreads from the smaller primes at a cost
that depends on the height alone. Cochains which become those of an added point after tensoring
with `G` are exact over the image, so their cohomology vanishes beyond a bound that depends only
on the dimension of `A`.

## Main results

* `CochainComplex.exists_notMem_smul_homology_eq_zero`
* `FintypeCat.exists_notMem_smul_homology_cochains_eq_zero`
* `FintypeCat.exists_notMem_smul_mem_range_augmentation`
* `FintypeCat.isZero_homology_cochains_of_height_le`
-/

open CategoryTheory Limits TensorProduct MonoidalCategory

universe u

/-- After a flat base change, membership in a range can be cleared by an element outside any
prime of the image. -/
theorem Module.Flat.exists_notMem_smul_mem_range {A G M M' : Type u} [CommRing A] [CommRing G]
    [Algebra A G] [Module.Flat A G] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    (P : Ideal G) [P.IsPrime] (φ : M →ₗ[A] M') {x : M'}
    (hx : (1 : G) ⊗ₜ[A] x ∈ LinearMap.range (φ.lTensor G)) :
    ∃ a ∉ P.comap (algebraMap A G), a • x ∈ LinearMap.range φ := by
  by_contra! h
  let ψ : A →ₗ[A] M' ⧸ LinearMap.range φ :=
    (LinearMap.range φ).mkQ ∘ₗ LinearMap.toSpanSingleton A M' x
  have hψ : ∀ a ∈ LinearMap.ker ψ, algebraMap A G a ∈ P := fun a ha => by
    by_contra hP
    exact h a hP ((Submodule.Quotient.mk_eq_zero _).1 (by simpa [ψ] using ha))
  have hzero : ψ.lTensor G ((1 : G) ⊗ₜ 1) = 0 := by
    obtain ⟨z, hz⟩ := hx
    have h0 : (LinearMap.range φ).mkQ ∘ₗ φ = 0 := LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
    calc ψ.lTensor G ((1 : G) ⊗ₜ 1) = (LinearMap.range φ).mkQ.lTensor G ((1 : G) ⊗ₜ x) := by
          simp [ψ]
      _ = ((LinearMap.range φ).mkQ ∘ₗ φ).lTensor G z := by
          rw [← hz, LinearMap.lTensor_comp_apply]
      _ = 0 := by simp [h0]
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact G (LinearMap.exact_subtype_ker_map ψ) _).1 hzero
  suffices ∀ w, TensorProduct.rid A G ((LinearMap.ker ψ).subtype.lTensor G w) ∈ P by
    have h1 := this w
    rw [hw, TensorProduct.rid_tmul, one_smul] at h1
    exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one P).2 h1)
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul g a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def]
    exact P.mul_mem_right _ (hψ _ a.2)
  | add _ _ ha hb => simpa only [map_add] using P.add_mem ha hb

namespace CochainComplex

variable {A G : Type u} [CommRing A] [CommRing G] [Algebra A G]
  {K : CochainComplex (ModuleCat.{u} A) ℕ}

/-- A class is killed outside an ideal if each cocycle becomes a boundary after multiplication by
an element outside it. -/
private lemma exists_notMem_smul_eq_zero {n : ℕ} {q : Ideal A}
    (h : ∀ z, (K.d (n + 1) (n + 2)).hom z = 0 →
      ∃ a ∉ q, a • z ∈ LinearMap.range (K.d n (n + 1)).hom) (x : K.homology (n + 1)) :
    ∃ a ∉ q, a • x = 0 := by
  let S := K.sc' n (n + 1) (n + 2)
  let e : K.homology (n + 1) ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e.hom.hom x)
  obtain ⟨a, ha, y, hy⟩ := h w.1 w.2
  refine ⟨a, ha, e.toLinearEquiv.injective ?_⟩
  rw [map_smul, map_zero]
  exact (congrArg (a • ·) hw.symm).trans
    ((Submodule.Quotient.mk_eq_zero (LinearMap.range S.moduleCatToCycles) (x := a • w)).2
      ⟨y, Subtype.ext hy⟩)

open ModuleCat in
/-- A combination equal to a unit of a localisation gives one equal to the identity there. -/
private lemma exists_localized_combination {T : Submonoid A} {M : ModuleCat.{u} A} {ι : Type*}
    [Fintype ι] (φ : ι → Module.End A M) (c : ι → A) (a : T)
    (h : ∑ l, c l • φ l = (a : A) • 1) :
    ∃ b : ι → (M.localizedModule T →ₗ[Localization T] M.localizedModule T),
      ∑ l, algebraMap A (Localization T) (c l) • b l = LinearMap.id := by
  refine ⟨fun l => IsLocalization.mk' (Localization T) 1 a •
    (localizedModuleMap T (ModuleCat.ofHom (φ l))).hom, LinearMap.ext fun z => ?_⟩
  let f := M.localizedModuleMkLinearMap T
  obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective T f z
  have hy : ∑ l, c l • φ l y = (a : A) • y := by
    simpa using LinearMap.congr_fun h y
  have hL : ∀ l, (localizedModuleMap T (ModuleCat.ofHom (φ l))).hom
      (IsLocalizedModule.mk' f y t) = IsLocalizedModule.mk' f (φ l y) t := fun l =>
    IsLocalizedModule.map_mk' T f f (φ l) y t
  calc (∑ l, algebraMap A (Localization T) (c l) • IsLocalization.mk' (Localization T) 1 a •
        (localizedModuleMap T (ModuleCat.ofHom (φ l))).hom) (IsLocalizedModule.mk' f y t)
      = ∑ l, IsLocalization.mk' (Localization T) 1 a • c l • IsLocalizedModule.mk' f (φ l y) t := by
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hL,
          smul_comm (algebraMap A (Localization T) _), algebraMap_smul]
    _ = IsLocalization.mk' (Localization T) 1 a •
          IsLocalizedModule.mk' f (∑ l, c l • φ l y) t := by
        rw [← Finset.smul_sum]
        congr 1
        simp only [← IsLocalizedModule.mk'_smul]
        exact (map_sum (AddMonoidHom.mk' (fun v => IsLocalizedModule.mk' f v t)
          fun v w => IsLocalizedModule.mk'_add f v w t) _ _).symm
    _ = IsLocalizedModule.mk' f y t := by
        rw [hy, IsLocalizedModule.mk'_smul, ← algebraMap_smul (Localization T) (a : A),
          smul_smul, IsLocalization.mk'_spec, map_one, one_smul]

variable [IsNoetherianRing A]

/-- Exactness in positive degrees over the image of an algebra which acts on the terms spreads to
a prime of height at most `n` from degree `n ^ 2 + 1` on. -/
theorem exists_notMem_smul_homology_eq_zero
    (hact : ∀ j, ∃ ρ : G →ₗ[A] Module.End A (K.X j), ρ 1 = 1)
    (hG : ∀ (P : Ideal G), P.IsPrime → ∀ j, 1 ≤ j → ∀ x : K.homology j,
      ∃ a ∉ P.comap (algebraMap A G), a • x = 0)
    {n : ℕ} (q : Ideal A) [q.IsPrime] (hq : q.height ≤ n) {j : ℕ} (hj : n ^ 2 + 1 ≤ j)
    (x : K.homology j) : ∃ a ∉ q, a • x = 0 := by
  induction n using Nat.strong_induction_on generalizing q j with
  | _ n ih =>
    by_cases himage : ∃ P : Ideal G, P.IsPrime ∧ P.comap (algebraMap A G) = q
    · obtain ⟨P, hP, rfl⟩ := himage
      exact hG P hP j (by omega) x
    -- the prime is minimal over at most `height q` elements
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hq)
    have hmn : m ≤ n := by rw [← hm] at hq; exact_mod_cast hq
    obtain ⟨J, hJq, hJm, hJ⟩ := exists_spanRank_le_and_le_height_of_le_height q m hm.le
    obtain ⟨s, hs, hsJ⟩ := Submodule.exists_span_set_card_eq_spanRank J
    have hsm : Cardinal.mk s ≤ m := hs.trans_le hJm
    have : Finite s := Cardinal.lt_aleph0_iff_finite.1 (hsm.trans_lt Cardinal.natCast_lt_aleph0)
    let _ := Fintype.ofFinite s
    have hcard : Fintype.card s ≤ m := by rwa [Cardinal.mk_fintype, Nat.cast_le] at hsm
    have hsmall : ∀ p : Ideal A, p.IsPrime → p ≤ q → ¬ J ≤ p →
        ∀ i, (n - 1) ^ 2 + 1 ≤ i → ∀ y : K.homology i, ∃ a ∉ p, a • y = 0 := by
      intro p hp hpq hJp i hi y
      have hlt : p < q := lt_of_le_of_ne hpq fun h => hJp (h ▸ hJq)
      have hfin : q.FiniteHeight := ⟨Or.inr (by simp [← hm])⟩
      have := Ideal.finiteHeight_of_le hlt.le (Ideal.IsPrime.ne_top ‹_›)
      have hh : p.height < n := lt_of_lt_of_le (Ideal.height_strict_mono_of_isPrime hlt) hq
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hh.ne_top
      have hkn : k < n := by rw [← hk] at hh; exact_mod_cast hh
      exact ih k hkn p hk.ge
        ((Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 1).trans hi) y
    have hmin : ∀ p : Ideal A, p.IsPrime → p ≤ q → J ≤ p → p = q := by
      intro p hp hpq hJp
      have hfin : q.FiniteHeight := ⟨Or.inr (by simp [← hm])⟩
      have := Ideal.finiteHeight_of_le hpq (Ideal.IsPrime.ne_top ‹_›)
      exact Ideal.eq_of_le_of_height_le (I := p) hpq
        ((hm.symm.trans_le hJ).trans (Ideal.height_mono hJp))
    -- hence they generate the unit ideal of the algebra near `q`
    obtain ⟨a, haq, ha⟩ : ∃ a ∉ q, algebraMap A G a ∈ J.map (algebraMap A G) := by
      by_contra! hne
      obtain ⟨P, hP, hJP, hdisj⟩ := Ideal.exists_le_prime_disjoint (J.map (algebraMap A G))
        (q.primeCompl.map (algebraMap A G)) (Set.disjoint_left.2 fun g hg => by
          rintro ⟨b, hb, rfl⟩
          exact hne b hb hg)
      refine himage ⟨P, hP, hmin _ inferInstance ?_ (Ideal.map_le_iff_le_comap.1 hJP)⟩
      intro b hb
      by_contra hbq
      exact Set.disjoint_left.1 hdisj hb ⟨b, hbq, rfl⟩
    have hg : ∃ g : s → G, ∑ i, g i * algebraMap A G i = algebraMap A G a := by
      rw [← hsJ, Ideal.submodule_span_eq, Ideal.map_span, Set.image_eq_range] at ha
      exact (Ideal.mem_span_range_iff_exists_fun (R := G)).1 ha
    obtain ⟨g, hg⟩ := hg
    -- localise at `q`
    let L := ModuleCat.localizedModuleFunctor.{u} q.primeCompl
    let K' := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
    let eH : ∀ i, K'.homology i ≅ L.obj (K.homology i) := fun i => (K.sc i).mapHomologyIso L
    let h : s → Localization q.primeCompl := fun i => algebraMap A _ (i : A)
    have hb : ∀ i, ∃ b : s → (K'.X i →ₗ[Localization q.primeCompl] K'.X i),
        ∑ l, h l • b l = LinearMap.id := fun i => by
      obtain ⟨ρ, hρ⟩ := hact i
      refine exists_localized_combination (fun l => ρ (g l)) (fun l : s => (l : A))
        (⟨a, haq⟩ : q.primeCompl) ?_
      have := congrArg ρ hg
      simp only [mul_comm (g _), ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one a,
        map_sum, map_smul, hρ] at this
      exact this
    have hloc : ∀ l : s, ∀ i, (n - 1) ^ 2 + 1 ≤ i → ∀ z : K'.homology i,
        ∃ N : ℕ, h l ^ N • z = 0 := by
      intro l i hi z
      let f := (K.homology i).localizedModuleMkLinearMap q.primeCompl
      obtain ⟨⟨y, t⟩, hy⟩ := IsLocalizedModule.mk'_surjective q.primeCompl f ((eH i).hom.hom z)
      suffices h l ∈ Ideal.radical (LinearMap.ker
          (LinearMap.toSpanSingleton (Localization q.primeCompl) _ ((eH i).hom.hom z))) by
        obtain ⟨N, hN⟩ := this
        refine ⟨N, (eH i).toLinearEquiv.injective ?_⟩
        rw [map_smul, map_zero]
        exact hN
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {Q} hQ => ?_
      obtain ⟨hle, hQ⟩ := hQ
      by_contra hlQ
      obtain ⟨b, hb, hby⟩ := hsmall (Q.comap (algebraMap A _)) inferInstance
        (Set.disjoint_compl_left_iff_subset.1
          ((IsLocalization.isPrime_iff_isPrime_disjoint q.primeCompl _ Q).1 hQ).2)
        (fun hle' => hlQ (hle' (hsJ ▸ Submodule.subset_span l.2))) i hi y
      refine hb (hle ?_)
      change algebraMap A (Localization q.primeCompl) b • (eH i).hom.hom z = 0
      have hby' : algebraMap A (Localization q.primeCompl) b • IsLocalizedModule.mk' f y t = 0 := by
        rw [algebraMap_smul, ← IsLocalizedModule.mk'_smul, hby, IsLocalizedModule.mk'_zero]
      exact (congrArg (algebraMap A (Localization q.primeCompl) b • ·) hy.symm).trans hby'
    have hK' : IsZero (L.obj (K.homology j)) :=
      (CochainComplex.isZero_homology_of_locally_exact K' h hb hloc (q₀ := (n - 1) ^ 2 + 1)
        (j := j) (by
        obtain _ | n := n
        · omega
        · simp only [Nat.add_sub_cancel]
          nlinarith)).of_iso (eH j).symm
    let f := (K.homology j).localizedModuleMkLinearMap q.primeCompl
    have : Subsingleton ((K.homology j).localizedModule q.primeCompl) :=
      ModuleCat.subsingleton_of_isZero hK'
    obtain ⟨b, hb⟩ := (IsLocalizedModule.eq_zero_iff q.primeCompl f).1
      (Subsingleton.elim (f x) 0)
    exact ⟨b, b.2, hb⟩

/-- A complex exact in positive degrees over the image of an algebra which acts on its terms has
no cohomology from degree `n ^ 2 + 1` on if all primes have height at most `n`. -/
theorem isZero_homology_of_exact_on_image
    (hact : ∀ j, ∃ ρ : G →ₗ[A] Module.End A (K.X j), ρ 1 = 1)
    (hG : ∀ (P : Ideal G), P.IsPrime → ∀ j, 1 ≤ j → ∀ x : K.homology j,
      ∃ a ∉ P.comap (algebraMap A G), a • x = 0)
    {n : ℕ} (hn : ∀ q : Ideal A, q.IsPrime → q.height ≤ n) {j : ℕ} (hj : n ^ 2 + 1 ≤ j) :
    IsZero (K.homology j) := by
  suffices ∀ x : K.homology j, x = 0 by
    have : Subsingleton (K.homology j) := ⟨fun x y => (this x).trans (this y).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  intro x
  by_contra hx
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton A _ x))
    ((Ideal.ne_top_iff_one _).2 (by simpa using hx))
  have := hq.isPrime
  obtain ⟨a, ha, hax⟩ := exists_notMem_smul_homology_eq_zero hact hG q (hn q this) hj x
  exact ha (hle hax)

end CochainComplex

namespace FintypeCat

variable {A G : Type u} [CommRing A] [CommRing G] [Algebra A G] [Module.Flat A G]
  {F : FintypeCat.{0} ⥤ ModuleCat.{u} A}
  (e : ofSimplex ⋙ appendRight (of PUnit) ⋙ F ≅ ofSimplex ⋙ F ⋙ tensorLeft (ModuleCat.of A G))
include e

/-- Cochains which become those of an added point after a flat base change are exact in positive
degrees at the primes of the image. -/
theorem exists_notMem_smul_homology_cochains_eq_zero (P : Ideal G) [P.IsPrime] {j : ℕ}
    (hj : 1 ≤ j) (x : (cochains.obj F).homology j) :
    ∃ a ∉ P.comap (algebraMap A G), a • x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  refine CochainComplex.exists_notMem_smul_eq_zero (fun z hz => ?_) x
  refine Module.Flat.exists_notMem_smul_mem_range P _ ((lTensor_exact_cochains e n _).1 ?_)
  rw [LinearMap.lTensor_tmul, hz, tmul_zero]

/-- An augmentation which becomes the value at the added point after a flat base change is the
zeroth cohomology at the primes of the image. -/
theorem exists_notMem_smul_mem_range_augmentation (P : Ideal G) [P.IsPrime] {N : ModuleCat.{u} A}
    (ε : N ⟶ F.obj (of (Fin 1))) (hd : ε ≫ (cochains.obj F).d 0 1 = 0)
    (j : (tensorLeft (ModuleCat.of A G)).obj N ≅ F.obj (of PUnit))
    (hj : ModuleCat.of A G ◁ ε ≫ e.inv.app (SimplexCategory.mk 0) =
      j.hom ≫ F.map (inrHom (of (Fin 1)) (of PUnit))) :
    (∀ x, ε.hom x = 0 → ∃ a ∉ P.comap (algebraMap A G), a • x = 0) ∧
      ∀ z, ((cochains.obj F).d 0 1).hom z = 0 →
        ∃ a ∉ P.comap (algebraMap A G), a • z ∈ LinearMap.range ε.hom := by
  obtain ⟨h₁, h₂⟩ := lTensor_exact_augmentation e ε hd j hj
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨a, ha, y, hy⟩ := Module.Flat.exists_notMem_smul_mem_range P (0 : N →ₗ[A] N)
      (x := x) ⟨0, h₁ (by simp [hx])⟩
    exact ⟨a, ha, hy.symm⟩
  · exact Module.Flat.exists_notMem_smul_mem_range P _ ((h₂ ((1 : G) ⊗ₜ[A] z)).1
      ((congrArg (TensorProduct.tmul A (1 : G)) hz).trans (tmul_zero _ _)))

variable [IsNoetherianRing A]

/-- Cochains which become those of an added point after a flat base change, and whose terms carry
an action of the algebra, have no cohomology from degree `n ^ 2 + 1` on if all primes of the base
have height at most `n`. -/
theorem isZero_homology_cochains_of_height_le
    (hact : ∀ m, ∃ ρ : G →ₗ[A] Module.End A (F.obj (of (Fin (m + 1)))), ρ 1 = 1)
    {n : ℕ} (hn : ∀ q : Ideal A, q.IsPrime → q.height ≤ n) {j : ℕ} (hj : n ^ 2 + 1 ≤ j) :
    IsZero ((cochains.obj F).homology j) :=
  CochainComplex.isZero_homology_of_exact_on_image hact
    (fun P _ _ hi x => exists_notMem_smul_homology_cochains_eq_zero e P hi x) hn hj

end FintypeCat
