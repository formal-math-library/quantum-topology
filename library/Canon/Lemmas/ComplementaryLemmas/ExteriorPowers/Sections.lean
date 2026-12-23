import Canon.Lemmas.KTheory.BundleCharts

/-!
# Maps of complex vector bundles and continuous sections

A family of linear maps between the fibres of two complex vector bundles is continuous if, at each
point, vectors that span the fibre extend to continuous sections with continuous images. It is an
isomorphism of bundles if it is bijective on each fibre as well.

## Main definitions

* `ComplementaryLemmas.ExteriorPowers.sectionsAt`: the sections that are continuous at a point.

## Main results

* `ComplementaryLemmas.ExteriorPowers.continuous_of_sections`: the criterion for continuity.
* `ComplementaryLemmas.ExteriorPowers.isomorphic_of_sections`: the criterion for isomorphisms.
-/

open Bundle Topology Supplements.AlgebraClasses

namespace ComplementaryLemmas.ExteriorPowers

variable {X : Type} [TopologicalSpace X] {ξ η : ComplexVectorBundle X} {x₀ : X}

/-- A section is continuous at a point if its coordinates are. -/
theorem continuousAt_section_iff (c : LocalChart ξ) (h : x₀ ∈ c.dom) (s : ∀ x, ξ.E x) :
    ContinuousAt (fun x => (⟨x, s x⟩ : TotalSpace ℂ ξ.E)) x₀ ↔
      ContinuousAt (fun x => c.coord x (s x)) x₀ :=
  (c.continuousAt_iff (b := id) h).trans (and_iff_right continuousAt_id)

/-- The sections of a vector bundle that are continuous at a point. -/
def sectionsAt (ξ : ComplexVectorBundle X) (x₀ : X) : Submodule ℂ (∀ x, ξ.E x) where
  carrier := {s | ContinuousAt (fun x => (⟨x, s x⟩ : TotalSpace ℂ ξ.E)) x₀}
  add_mem' {s t} hs ht := by
    obtain ⟨c, h⟩ := exists_localChart ξ x₀
    refine (continuousAt_section_iff c h _).2 ?_
    refine (((continuousAt_section_iff c h s).1 hs).add
      ((continuousAt_section_iff c h t).1 ht)).congr (.of_forall fun x => ?_)
    exact (map_add (c.coord x) (s x) (t x)).symm
  zero_mem' := by
    obtain ⟨c, h⟩ := exists_localChart ξ x₀
    refine (continuousAt_section_iff c h _).2 ?_
    simpa using continuousAt_const
  smul_mem' a s hs := by
    obtain ⟨c, h⟩ := exists_localChart ξ x₀
    refine (continuousAt_section_iff c h _).2 ?_
    refine (((continuousAt_section_iff c h s).1 hs).const_smul a).congr (.of_forall fun x => ?_)
    exact (map_smul (c.coord x) a (s x)).symm

/-- Continuity of a section at a point in coordinates. -/
theorem mem_sectionsAt_iff (c : LocalChart ξ) (h : x₀ ∈ c.dom) {s : ∀ x, ξ.E x} :
    s ∈ sectionsAt ξ x₀ ↔ ContinuousAt (fun x => c.coord x (s x)) x₀ :=
  continuousAt_section_iff c h s

/-- Sections with the same values as a continuous section are continuous. -/
theorem mem_sectionsAt_of_eq {s t : ∀ x, ξ.E x} (hs : s ∈ sectionsAt ξ x₀) (h : ∀ x, t x = s x) :
    t ∈ sectionsAt ξ x₀ :=
  funext h ▸ hs

/-- Every vector is the value of a continuous section. -/
theorem exists_section (v : ξ.E x₀) : ∃ s ∈ sectionsAt ξ x₀, s x₀ = v := by
  obtain ⟨c, h⟩ := exists_localChart ξ x₀
  exact ⟨fun x => c.vec x (c.coord x₀ v), c.continuousAt_vec (b := id) h continuousAt_id
    continuousAt_const, c.vec_coord x₀ h v⟩

/-- Continuous maps of bundles take continuous sections to continuous sections. -/
theorem apply_mem_sectionsAt {g : ∀ x, ξ.E x →ₗ[ℂ] η.E x}
    (hg : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, g p.proj p.snd⟩ : TotalSpace ℂ η.E))
    {s : ∀ x, ξ.E x} (hs : s ∈ sectionsAt ξ x₀) : (fun x => g x (s x)) ∈ sectionsAt η x₀ :=
  hg.continuousAt.comp (f := fun x => (⟨x, s x⟩ : TotalSpace ℂ ξ.E)) hs

/-- **Continuity on sections.** A family of linear maps between the fibres of two bundles is
continuous if vectors that span the fibres extend to continuous sections with continuous images. -/
theorem continuous_of_sections (g : ∀ x, ξ.E x →ₗ[ℂ] η.E x) (S : ∀ x, Set (ξ.E x))
    (hS : ∀ x, Submodule.span ℂ (S x) = ⊤)
    (hg : ∀ x, ∀ v ∈ S x, ∃ s ∈ sectionsAt ξ x, s x = v ∧
      (fun y => g y (s y)) ∈ sectionsAt η x) :
    Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, g p.proj p.snd⟩ : TotalSpace ℂ η.E) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨c, hc⟩ := exists_localChart ξ p₀.proj
  obtain ⟨d, hd⟩ := exists_localChart η p₀.proj
  let G : (∀ x, ξ.E x) →ₗ[ℂ] ∀ x, η.E x := LinearMap.pi fun x => g x ∘ₗ LinearMap.proj x
  let P := sectionsAt ξ p₀.proj ⊓ (sectionsAt η p₀.proj).comap G
  have hP : Submodule.span ℂ (S p₀.proj) ≤ P.map (LinearMap.proj p₀.proj) :=
    Submodule.span_le.2 fun v hv => by
      obtain ⟨s, hs, hv, hs'⟩ := hg _ v hv
      exact ⟨s, ⟨hs, hs'⟩, hv⟩
  choose s hs hs₀ using fun j : Fin c.rank =>
    hP (x := c.vec p₀.proj (Pi.single j 1)) (by rw [hS]; trivial)
  let T (x : X) : (Fin c.rank → ℂ) →ₗ[ℂ] ξ.E x := Fintype.linearCombination ℂ fun j => s j x
  have hT (a : Fin c.rank → ℂ) : (fun x => T x a) ∈ P := by
    have h := Submodule.sum_mem P (t := Finset.univ) fun j _ => Submodule.smul_mem _ (a j) (hs j)
    simpa [T, Fintype.linearCombination_apply, Finset.sum_fn] using h
  have hT₀ (a : Fin c.rank → ℂ) : c.coord p₀.proj (T p₀.proj a) = a := by
    have hs₀ (j : Fin c.rank) : s j p₀.proj = c.vec p₀.proj (Pi.single j 1) := hs₀ j
    simp [T, Fintype.linearCombination_apply, hs₀, c.coord_vec _ hc, ← Pi.single_smul,
      Finset.univ_sum_single]
  have hp : ContinuousAt (fun p : TotalSpace ℂ ξ.E => p.proj) p₀ := ξ.continuous_proj.continuousAt
  obtain ⟨R, hR, hl⟩ := exists_leftInverse_family (T := fun x => c.coord x ∘ₗ T x)
    (fun a => (mem_sectionsAt_iff c hc).1 (hT a).1) (Function.LeftInverse.injective (g := id) hT₀)
  refine (d.continuousAt_iff hd).2 ⟨hp, ?_⟩
  refine (continuousAt_family_apply (T := fun p : TotalSpace ℂ ξ.E =>
    d.coord p.proj ∘ₗ g p.proj ∘ₗ T p.proj) (σ := fun p => R p.proj (c.coord p.proj p.snd))
    (fun a => ContinuousAt.comp (g := fun x => d.coord x (g x (T x a)))
      ((mem_sectionsAt_iff d hd).1 (hT a).2) hp) ((ContinuousAt.comp (g := R) hR hp).clm_apply
      ((c.continuousAt_iff (b := fun p : TotalSpace ℂ ξ.E => p.proj) (s := fun p => p.snd) hc).1
        continuousAt_id).2)).congr ?_
  filter_upwards [hp.eventually hl, hp (c.isOpen_dom.mem_nhds hc)] with p hp hx
  have h₁ : Function.Surjective (c.coord p.proj ∘ₗ T p.proj) :=
    LinearMap.injective_iff_surjective.1 (Function.LeftInverse.injective hp)
  obtain ⟨a, ha⟩ := h₁ (c.coord p.proj p.snd)
  show d.coord p.proj (g p.proj (T p.proj (R p.proj (c.coord p.proj p.snd)))) = _
  rw [← ha, hp]
  exact congrArg (fun v => d.coord p.proj (g p.proj v)) (c.coord_injective hx ha)

/-- A continuous family of linear isomorphisms between the fibres of two bundles is an isomorphism
of bundles. -/
theorem isomorphic_of_continuous (e : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x)
    (he : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, e p.proj p.snd⟩ : TotalSpace ℂ η.E)) :
    ξ.Isomorphic η := by
  refine ⟨e, he, continuous_iff_continuousAt.2 fun p₀ => ?_⟩
  obtain ⟨c, hc⟩ := exists_localChart ξ p₀.proj
  obtain ⟨d, hd⟩ := exists_localChart η p₀.proj
  have hp : ContinuousAt (fun p : TotalSpace ℂ η.E => p.proj) p₀ := η.continuous_proj.continuousAt
  refine (c.continuousAt_iff hc).2 ⟨hp, ?_⟩
  refine continuousAt_of_family_apply (T := fun p : TotalSpace ℂ η.E =>
    d.coord p.proj ∘ₗ (e p.proj).toLinearMap ∘ₗ c.vec p.proj) (fun a => ?_) ?_ ?_
  · exact ((d.continuousAt_iff (s := fun p : TotalSpace ℂ η.E => e p.proj (c.vec p.proj a)) hd).1
      (he.continuousAt.comp (f := fun p : TotalSpace ℂ η.E =>
        (⟨p.proj, c.vec p.proj a⟩ : TotalSpace ℂ ξ.E))
        (c.continuousAt_vec hc hp continuousAt_const))).2
  · exact (d.coord_injective hd).comp ((e _).injective.comp (c.vec_injective hc))
  · refine (((d.continuousAt_iff (b := fun p : TotalSpace ℂ η.E => p.proj) (s := fun p => p.snd)
      hd).1 continuousAt_id).2).congr ?_
    filter_upwards [hp (c.isOpen_dom.mem_nhds hc)] with p hx
    simp [c.vec_coord _ hx]

/-- **Isomorphisms on sections.** Linear isomorphisms between the fibres of two bundles form an
isomorphism of bundles if vectors that span the fibres extend to continuous sections with continuous
images. -/
theorem isomorphic_of_sections (e : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x) (S : ∀ x, Set (ξ.E x))
    (hS : ∀ x, Submodule.span ℂ (S x) = ⊤)
    (he : ∀ x, ∀ v ∈ S x, ∃ s ∈ sectionsAt ξ x, s x = v ∧
      (fun y => e y (s y)) ∈ sectionsAt η x) : ξ.Isomorphic η :=
  isomorphic_of_continuous e (continuous_of_sections (fun x => (e x).toLinearMap) S hS he)

end ComplementaryLemmas.ExteriorPowers
