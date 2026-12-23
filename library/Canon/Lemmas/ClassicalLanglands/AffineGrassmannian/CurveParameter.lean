/-
A uniformiser at a rational point is a parameter on an affine neighbourhood.
-/
import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Parameter
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover

/-!
# Uniformisers as parameters of affine neighbourhoods

Let `x` be a rational point of a scheme of locally finite type over a field and `t` a uniformiser
at `x`.  On some affine open around `x` the germ `t` comes from a parameter over the field, whose
only zero is `x`.

## Main results

* `AlgebraicGeometry.IsUniformizerAt.exists_parameterChart`: the neighbourhood.
-/

noncomputable section

universe u

open CategoryTheory BeilinsonDrinfeldGrassmannian
open scoped PowerSeries

/-- Finitely many multipliers outside a prime combine into one. -/
theorem Ideal.exists_notMem_forall_mul_mem {A : Type*} [CommRing A] {P : Ideal A} [P.IsPrime]
    {I Q : Ideal A} (hI : I.FG) (h : ∀ a ∈ I, ∃ c ∉ P, c * a ∈ Q) :
    ∃ c ∉ P, ∀ a ∈ I, c * a ∈ Q := by
  classical
  obtain ⟨s, rfl⟩ := hI
  choose c hcP hc using fun a : s ↦ h a (Ideal.subset_span a.2)
  refine ⟨∏ a, c a, fun hmem ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, -, ha⟩ := (Ideal.IsPrime.prod_mem_iff).1 hmem
    exact hcP a ha
  · refine (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft A (∏ a, c a)) Q)).2 (fun b hb ↦ ?_) ha
    show (∏ a, c a) * b ∈ Q
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ (⟨b, hb⟩ : s))
    rw [hd, mul_comm (c _) d, mul_assoc]
    exact Q.mul_mem_left d (hc ⟨b, hb⟩)

namespace AlgebraicGeometry

open BeilinsonDrinfeld (affineInclusion)

attribute [local instance] BeilinsonDrinfeldGrassmannian.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- The constants in the germs of functions on an open around a point. -/
theorem germ_sectionsHom {U : X.left.Opens} {p : X.left} (hp : p ∈ U) (c : k) :
    X.left.presheaf.germ U p hp (sectionsHom (k := k) U c) = constantsToStalk X p c := by
  have h : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (toBase k X.left).appLE ⊤ U (le_preimage_top U)) ≫ X.left.presheaf.germ U p hp =
      constantsToStalk X p := by
    rw [constantsToStalk, Category.assoc, Scheme.Hom.appLE, Category.assoc,
      TopCat.Presheaf.germ_res]
    rfl
  exact congrArg (fun φ : CommRingCat.of k ⟶ X.left.presheaf.stalk p ↦ φ.hom c) h

/-- **A uniformiser is a parameter near its point**: an affine open `Spec A` around the point with
a parameter `t₀` of `A` over `k` vanishing only at the point, and an expansion of `A` in powers
of `t₀` that gives the disc at the point. -/
theorem IsUniformizerAt.exists_parameterChart [LocallyOfFiniteType X.hom]
    (ht : IsUniformizerAt x t) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
      (w : (Spec (.of A)).asOver (Spec (CommRingCat.of k)) ⟶ X) (e : A →ₐ[k] k⟦X⟧) (t₀ : A),
      IsOpenImmersion w.left ∧ Algebra.IsParameter k t₀ ∧ e t₀ = PowerSeries.X ∧
        discMap ht = algHomEquivSpec e ≫ w ∧ ratPointImage x ∈ Set.range w.left ∧
        ∀ p : PrimeSpectrum A, w.left p = ratPointImage x ↔ t₀ ∈ p.asIdeal := by
  classical
  obtain ⟨U₀, hxU₀, s₀, hs₀⟩ := X.left.presheaf.exists_germ_eq t
  obtain ⟨U, hU, hxU, hle⟩ := exists_isAffineOpen_mem_and_subset hxU₀
  let s : Γ(X.left, U) := X.left.presheaf.map (homOfLE hle).op s₀
  have hs : X.left.presheaf.germ U _ hxU s = t :=
    (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE hle) _ hxU s₀).trans hs₀
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let _ := X.left.presheaf.algebra_section_stalk ⟨ratPointImage x, hxU⟩
  have := hU.isLocalization_stalk ⟨ratPointImage x, hxU⟩
  set P : Ideal Γ(X.left, U) := (hU.primeIdealOf ⟨ratPointImage x, hxU⟩).asIdeal with hP
  let L := X.left.presheaf.stalk (ratPointImage x)
  have hat : (algebraMap Γ(X.left, U) L) s = t := hs
  -- multipliers outside `P` that make `s` generate `P` and act injectively
  obtain ⟨c₁, hc₁, hgen⟩ : ∃ c ∉ P, ∀ a ∈ P, c * a ∈ Ideal.span {s} := by
    refine Ideal.exists_notMem_forall_mul_mem (IsNoetherian.noetherian P) fun a ha ↦ ?_
    have hmem : algebraMap Γ(X.left, U) L a ∈ Ideal.map (algebraMap _ L) (Ideal.span {s}) := by
      rw [Ideal.map_span, Set.image_singleton, hat, ht.span_eq]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P a).2 ha
    obtain ⟨m, hm, hma⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L _ a).1 hmem
    exact ⟨m, hm, hma⟩
  obtain ⟨c₂, hc₂, hreg⟩ : ∃ c ∉ P, ∀ a ∈ LinearMap.ker (LinearMap.mulLeft Γ(X.left, U) s),
      c * a ∈ (⊥ : Ideal Γ(X.left, U)) := by
    refine Ideal.exists_notMem_forall_mul_mem (IsNoetherian.noetherian _) fun a ha ↦ ?_
    have h0 : algebraMap Γ(X.left, U) L a = algebraMap Γ(X.left, U) L 0 := by
      rw [map_zero]
      refine (mem_nonZeroDivisors_iff.1 ht.regular).1 _ ?_
      rw [← hat, ← map_mul, show s * a = 0 from ha, map_zero]
    obtain ⟨⟨m, hm⟩, hma⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).1 h0
    exact ⟨m, hm, by simpa using hma⟩
  set g := c₁ * c₂ with hg
  have hgP : g ∉ P := fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance h).elim hc₁ hc₂
  -- shrink to the basic open of `g`
  set V : X.left.Opens := X.left.basicOpen g with hV
  have hVU : V ≤ U := X.left.basicOpen_le g
  have hVaff : IsAffineOpen V := hU.basicOpen g
  have hxV : ratPointImage x ∈ V := by
    rw [hV, Scheme.mem_basicOpen X.left g _ hxU]
    exact IsLocalization.map_units L (⟨g, hgP⟩ : P.primeCompl)
  let _ : Algebra Γ(X.left, U) Γ(X.left, V) := (X.left.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  have : IsLocalization.Away g Γ(X.left, V) := hU.isLocalization_basicOpen g
  let G : Γ(X.left, V) →+* L := (X.left.presheaf.germ V _ hxV).hom
  have hG : ∀ a, G (algebraMap Γ(X.left, U) Γ(X.left, V) a) = algebraMap Γ(X.left, U) L a :=
    fun a ↦ TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hGc : ∀ c, G (algebraMap k Γ(X.left, V) c) = constantsToStalk X _ c :=
    germ_sectionsHom hxV
  let e : Γ(X.left, V) →ₐ[k] k⟦X⟧ :=
    { ht.expansion.comp G with
      commutes' := fun c ↦ (congrArg ht.expansion (hGc c)).trans
        (congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of k⟦X⟧ ↦ φ.hom c)
          ht.constantsToStalk_comp_expansion) }
  let ev : Γ(X.left, V) →ₐ[k] k :=
    { (Scheme.stalkClosedPointTo x.left).hom.comp G with
      commutes' := fun c ↦ (congrArg (Scheme.stalkClosedPointTo x.left).hom (hGc c)).trans
        (congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of k ↦ φ.hom c)
          (constantsToStalk_stalkClosedPointTo x)) }
  have : IsLocalHom (Scheme.stalkClosedPointTo x.left).hom :=
    Scheme.isLocalHom_stalkClosedPointTo' (R := k) x.left
  set t₀ := algebraMap Γ(X.left, U) Γ(X.left, V) s
  have hgu : ∀ n, IsUnit (algebraMap Γ(X.left, U) Γ(X.left, V) (g ^ n)) := fun n ↦
    IsLocalization.map_units _ (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
  have hevt : ev t₀ = 0 := by
    by_contra h
    refine (IsLocalRing.mem_maximalIdeal t).1 (ht.span_eq ▸ Ideal.mem_span_singleton_self t) ?_
    refine isUnit_of_map_unit (Scheme.stalkClosedPointTo x.left).hom t ?_
    rw [← hat, ← hG]
    exact isUnit_iff_ne_zero.2 h
  have hker : RingHom.ker ev = Ideal.span {t₀} := by
    refine le_antisymm (fun z hz ↦ ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hevt))
    obtain ⟨⟨a, m⟩, hza⟩ := IsLocalization.surj (Submonoid.powers g) z
    have haP : a ∈ P := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff L P a, IsLocalRing.mem_maximalIdeal]
      intro hu
      rw [← hG, ← hza] at hu
      have := hu.map (Scheme.stalkClosedPointTo x.left).hom
      rw [show (Scheme.stalkClosedPointTo x.left).hom (G (z * algebraMap _ _ (m : Γ(X.left, U)))) = 0 by
        show ev (z * _) = 0
        rw [map_mul, RingHom.mem_ker.1 hz, zero_mul]] at this
      exact not_isUnit_zero this
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (hgen a haP)
    have h1 : z * algebraMap _ Γ(X.left, V) (m : Γ(X.left, U)) * algebraMap _ Γ(X.left, V) c₁ ∈
        Ideal.span {t₀} := by
      rw [hza, ← map_mul, mul_comm, ← hq, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [mul_assoc] at h1
    refine (Ideal.mul_unit_mem_iff_mem _ (IsUnit.mul (IsLocalization.map_units _ m) ?_)).1 h1
    have := hgu 1
    rw [pow_one, hg, map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hpar : Algebra.IsParameter k t₀ := by
    refine ⟨fun z hz ↦ ?_, fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨⟨a, m⟩, hza⟩ := IsLocalization.surj (Submonoid.powers g) z
      have h0 : algebraMap _ Γ(X.left, V) (s * a) = algebraMap Γ(X.left, U) Γ(X.left, V) 0 := by
        rw [map_mul, ← hza, ← mul_assoc, hz, zero_mul, map_zero]
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g) _).1 h0
      have hga : g * (g ^ n * a) = 0 := by
        have := hreg (g ^ n * a) (show s * (g ^ n * a) = 0 by
          rw [mul_left_comm]; simpa using hn)
        rw [Ideal.mem_bot] at this
        rw [hg, mul_assoc, this, mul_zero]
      refine ((IsLocalization.map_units _ m).mul (hgu (n + 1))).mul_left_eq_zero.1 ?_
      rw [← mul_assoc, hza, ← map_mul, mul_comm, pow_succ', mul_assoc, hga, map_zero]
    · have h : algebraMap k Γ(X.left, V) (a - b) ∈ RingHom.ker ev := by
        rw [hker, map_sub]
        exact Ideal.Quotient.eq.1 hab
      rw [RingHom.mem_ker, AlgHom.commutes] at h
      exact sub_eq_zero.1 h
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨ev z, (Ideal.Quotient.eq.2 ?_)⟩
      rw [← hker, RingHom.mem_ker, map_sub, AlgHom.commutes]
      exact sub_self _
  let q : PrimeSpectrum Γ(X.left, V) := hVaff.primeIdealOf ⟨ratPointImage x, hxV⟩
  have hqx : (affineInclusion hVaff).left q = ratPointImage x := hVaff.fromSpec_primeIdealOf _
  have hqker : q.asIdeal = RingHom.ker ev := by
    let _ := X.left.presheaf.algebra_section_stalk ⟨ratPointImage x, hxV⟩
    have := hVaff.isLocalization_stalk ⟨ratPointImage x, hxV⟩
    refine Ideal.ext fun z ↦ ?_
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff L q.asIdeal z, RingHom.mem_ker,
      IsLocalRing.mem_maximalIdeal]
    refine ⟨fun h ↦ by_contra fun h0 ↦ h ?_, fun h hu ↦ ?_⟩
    · exact isUnit_of_map_unit (Scheme.stalkClosedPointTo x.left).hom _ (isUnit_iff_ne_zero.2 h0)
    · exact not_isUnit_zero (h ▸ hu.map (Scheme.stalkClosedPointTo x.left).hom)
  have hmax : (RingHom.ker ev).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev fun c ↦ ⟨_, ev.commutes c⟩
  refine ⟨Γ(X.left, V), inferInstance, inferInstance, affineInclusion hVaff, e, t₀,
    inferInstance, hpar, ?_, ?_, ⟨q, hqx⟩, fun p ↦ ?_⟩
  · show ht.expansion (G t₀) = _
    rw [hG, hat, ht.expansion_self]
  · refine Over.OverMorphism.ext ?_
    show Spec.map (CommRingCat.ofHom ht.expansion) ≫ X.left.fromSpecStalk _ =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hVaff.fromSpec
    rw [← hVaff.fromSpecStalk_eq_fromSpecStalk hxV, IsAffineOpen.fromSpecStalk, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := (affineInclusion hVaff).left.isOpenEmbedding.injective (h.trans hqx.symm)
      rw [this, hqker, hker]
      exact Ideal.mem_span_singleton_self _
    · have hpq : p = q := PrimeSpectrum.ext ((hqker.trans (hmax.eq_of_le p.isPrime.ne_top
        (hker.trans_le ((Ideal.span_singleton_le_iff_mem _).2 h)))).symm)
      rw [hpq, hqx]

end AlgebraicGeometry

end
