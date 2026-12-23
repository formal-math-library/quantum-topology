/-
The currents of index one between generators of bounded action.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Components
import Canon.Lemmas.EmbeddedContact.Index.Unique
import Canon.Lemmas.EmbeddedContact.Nearby.Generators
import Canon.Lemmas.EmbeddedContact.Regular.FiniteCounts
import Canon.Lemmas.EmbeddedContact.Regular.Signs
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes
import Canon.Lemmas.FloerApplications.Taubes.Signs.Translation

/-!
# The currents of a differential

For a regular structure the currents of index one between generators of bounded action are finitely
many, up to translation. Each consists of an immersed curve of index one and of cylinders over
closed orbits, and their signs give the coefficients of the differential.

## Main result

* `EmbeddedContact.IsRegularStructure.exists_curves`
-/

universe u

open FarFloer.Taubes Function Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Currents of index one** consist of an immersed curve of index one, with multiplicity one, and
of cylinders over closed orbits. -/
theorem HasECHIndex.exists_hasCurveIndex (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hJ : IsRegularStructure α J)
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} (h : HasECHIndex α J p m 𝒞 1) :
    ∃ (u : Parametrisation M) (q : Set M →₀ ℕ), u.IsCurve α J ∧ ¬ IsOrbitCylinder α u ∧
      (∀ z ∈ u.interior, Injective (curveDeriv u z)) ∧ HasCurveIndex α J u 1 ∧
      𝒞 = .single u.image 1 + cylinderCurrent q := by
  obtain ⟨u, hu, hu0, hu1, hI, -, hi, -⟩ := (h.nonneg_and_eq_one hα hn he hJ.one_le).2.2 rfl
  obtain ⟨q, rfl⟩ := h.exists_eq_single_add hα hn he hJ.one_le hu0 (by simp [hu1])
  exact ⟨u, q, hu, hu0, fun z hz => injective_curveDeriv (J := ⟨J, hJ.isCompatibleStructure⟩) hα
    (hu.2.2.2.2.2.1 z hz) (hi z hz), hI, rfl⟩

end

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

open Classical in
/-- **The currents of index one** between generators of action less than `L` are finitely many, up
to translation, and their signs give the coefficients of the differential. -/
theorem IsRegularStructure.exists_curves (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hJ : IsRegularStructure α J)
    (d : OrientationData α J)
    (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (L : ℝ) :
    ∃ (n : ℕ) (p m : Fin n → GeneratorBelow α Γ L) (u : Fin n → Parametrisation M)
      (q : Fin n → Set M →₀ ℕ) (ε : Fin n → ℤ),
      (∀ k, (u k).IsCurve α J ∧ ¬ IsOrbitCylinder α (u k) ∧
        (∀ z ∈ (u k).interior, Injective (curveDeriv (u k) z)) ∧ HasCurveIndex α J (u k) 1 ∧
        HasECHIndex α J (p k).1.1 (m k).1.1 (.single (u k).image 1 + cylinderCurrent (q k)) 1 ∧
        HasCurrentSign d (p k).1.1 (m k).1.1
          (.single (u k).image 1 + cylinderCurrent (q k)) (ε k)) ∧
      (∀ p' m', ∑ k with p k = p' ∧ m k = m', ε k = integralCount d Γ p'.1 m'.1) ∧
      (∀ (p' m' : GeneratorBelow α Γ L) (𝒟 : Set (ℝ × M) →₀ ℕ),
        HasECHIndex α J p'.1.1 m'.1.1 𝒟 1 → ∃ k c, p k = p' ∧ m k = m' ∧
          𝒟 = translate c (.single (u k).image 1 + cylinderCurrent (q k))) ∧
      ∀ k l c, p k = p l → m k = m l → .single (u k).image 1 + cylinderCurrent (q k) =
        translate c (.single (u l).image 1 + cylinderCurrent (q l)) → k = l := by
  have hF := hJ.hasFiniteCounts hα hn he Γ
  have hS := hJ.hasSigns hα hn he d Γ
  have hfin := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  have h0 (𝒟 : Set (ℝ × M) →₀ ℕ) : translate 0 𝒟 = 𝒟 := by
    simp only [translate, add_zero, Prod.mk.eta, image_id']
    exact Finsupp.mapDomain_id
  let I := Σ x : GeneratorBelow α Γ L × GeneratorBelow α Γ L,
    unparametrisedModuli α J x.1.1.1 x.2.1.1
  have hI (x : GeneratorBelow α Γ L × GeneratorBelow α Γ L) :
      Finite (unparametrisedModuli α J x.1.1.1 x.2.1.1) := (hF x.1.1).2 x.2.1
  have key (x : I) : ∃ (u : Parametrisation M) (q : Set M →₀ ℕ) (ε : ℤ), (u.IsCurve α J ∧
      ¬ IsOrbitCylinder α u ∧ (∀ z ∈ u.interior, Injective (curveDeriv u z)) ∧
      HasCurveIndex α J u 1 ∧
      HasECHIndex α J x.1.1.1.1 x.1.2.1.1 (.single u.image 1 + cylinderCurrent q) 1 ∧
      HasCurrentSign d x.1.1.1.1 x.1.2.1.1 (.single u.image 1 + cylinderCurrent q) ε) ∧
      (x.2 : Set (Set (ℝ × M) →₀ ℕ)) =
        range (fun c => translate c (.single u.image 1 + cylinderCurrent q)) ∧
      IsClassSign d x.1.1.1.1 x.1.2.1.1 x.2 ε := by
    obtain ⟨⟨p, m⟩, _, 𝒞, ⟨h1, h2⟩, rfl⟩ := x
    obtain ⟨u, q, hu, hu0, hi, hI, rfl⟩ := ((h2 1).2 rfl).exists_hasCurveIndex hα hn he hJ
    obtain ⟨ε, hε, -⟩ := hS p.1 m.1 _ ⟨_, ⟨h1, h2⟩, rfl⟩
    obtain ⟨_, ⟨c, rfl⟩, h3⟩ := id hε
    have h4 := (hasCurrentSign_translate_iff c).1 h3
    exact ⟨u, q, ε, ⟨hu, hu0, hi, hI, (h2 1).2 rfl, h4⟩, rfl, hε⟩
  choose u q ε h1 h2 h3 using key
  have hinj (x y : I) (h : x.1.1 = y.1.1) (h' : x.1.2 = y.1.2)
      (h'' : (x.2 : Set (Set (ℝ × M) →₀ ℕ)) = y.2) : x = y := by
    obtain ⟨⟨p, m⟩, P⟩ := x
    obtain ⟨⟨p', m'⟩, P'⟩ := y
    obtain rfl : p = p' := h
    obtain rfl : m = m' := h'
    exact congrArg (Sigma.mk _) (Subtype.ext h'')
  obtain ⟨n, ⟨e'⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨n, fun k => (e'.symm k).1.1, fun k => (e'.symm k).1.2, fun k => u (e'.symm k),
    fun k => q (e'.symm k), fun k => ε (e'.symm k), fun k => h1 _, fun p' m' => ?_,
    fun p' m' 𝒟 h𝒟 => ?_, fun k l c hp hm h => ?_⟩
  · have hfin : (unparametrisedModuli α J p'.1.1 m'.1.1).Finite := (hF p'.1).2 m'.1
    rw [integralCount, MonopoleFloer.signedCount, if_pos hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_bij (fun k _ => ((e'.symm k).2 : Set (Set (ℝ × M) →₀ ℕ))) (fun k hk => ?_)
      (fun k hk l hl h => ?_) (fun P hP => ?_) fun k hk => ?_
    · obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hk).2
      exact hfin.mem_toFinset.2 (e'.symm k).2.2
    · obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.1 hk).2
      obtain ⟨hl1, hl2⟩ := (Finset.mem_filter.1 hl).2
      exact e'.symm.injective (hinj _ _ (hk1.trans hl1.symm) (hk2.trans hl2.symm) h)
    · rw [hfin.mem_toFinset] at hP
      exact ⟨e' ⟨(p', m'), P, hP⟩, by simp, by rw [e'.symm_apply_apply]⟩
    · obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hk).2
      have h4 := hS _ _ _ (e'.symm k).2.2
      rw [dif_pos h4]
      exact h4.unique (h3 _) h4.choose_spec.1
  · have h4 : IsCurrent α J p'.1.1 m'.1.1 𝒟 := by
      obtain ⟨-, -, -, -, v, hv, -⟩ := id h𝒟
      exact ⟨v, hv⟩
    let x : I := ⟨(p', m'), range fun c => translate c 𝒟, 𝒟, ⟨h4, fun i => ⟨fun hi =>
      (existsUnique_hasECHIndex hα hn hJ.isCompatibleStructure he h4).unique hi h𝒟,
        fun hi => hi ▸ h𝒟⟩⟩, rfl⟩
    obtain ⟨c, hc⟩ :
        𝒟 ∈ range fun c => translate c (.single (u x).image 1 + cylinderCurrent (q x)) :=
      h2 x ▸ ⟨0, h0 𝒟⟩
    exact ⟨e' x, c, by simp [x], by simp [x], by simpa only [e'.symm_apply_apply] using hc.symm⟩
  · refine e'.symm.injective (hinj _ _ hp hm ?_)
    rw [h2, h2, h, range_translate_translate]

end EmbeddedContact
