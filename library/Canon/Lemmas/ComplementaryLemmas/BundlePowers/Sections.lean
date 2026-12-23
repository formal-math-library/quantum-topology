import Canon.Lemmas.KTheory.BundleTensor

/-!
# Sections of complex vector bundles

A fibrewise linear map of complex vector bundles is continuous if it carries enough continuous
sections to continuous sections, and a continuous fibrewise isomorphism is an isomorphism of
bundles.

## Main results

* `ComplementaryLemmas.BundlePowers.continuous_of_sections`: continuity is tested on sections.
* `ComplementaryLemmas.BundlePowers.isomorphic_of_continuous`: the inverse is continuous too.
-/

noncomputable section

open Bundle Topology Supplements.AlgebraClasses

namespace ComplementaryLemmas.BundlePowers

variable {X : Type} [TopologicalSpace X] {ξ η : ComplexVectorBundle X}

/-- The section `s` of the bundle `ξ` is continuous at the point `x`. -/
def IsSectionAt (ξ : ComplexVectorBundle X) (x : X) (s : ∀ y, ξ.E y) : Prop :=
  ContinuousAt (fun y => (⟨y, s y⟩ : TotalSpace ℂ ξ.E)) x

namespace IsSectionAt

variable {x : X} {s t : ∀ y, ξ.E y}

/-- In a chart, a section is continuous if its coordinates are. -/
theorem iff_coord (c : LocalChart ξ) (hx : x ∈ c.dom) :
    IsSectionAt ξ x s ↔ ContinuousAt (fun y => c.coord y (s y)) x := by
  rw [IsSectionAt, c.continuousAt_iff (b := fun y => y) hx]
  exact and_iff_right continuousAt_id

/-- Equal sections are continuous together. -/
theorem congr (hs : IsSectionAt ξ x s) (h : ∀ y, t y = s y) : IsSectionAt ξ x t :=
  (funext h : t = s) ▸ hs

/-- The sum of two continuous sections. -/
theorem add (hs : IsSectionAt ξ x s) (ht : IsSectionAt ξ x t) :
    IsSectionAt ξ x fun y => s y + t y := by
  obtain ⟨c, hc⟩ := exists_localChart ξ x
  rw [iff_coord c hc] at hs ht ⊢
  exact (hs.add ht).congr (.of_forall fun y => (map_add (c.coord y) _ _).symm)

/-- A multiple of a continuous section. -/
theorem smul (a : ℂ) (hs : IsSectionAt ξ x s) : IsSectionAt ξ x fun y => a • s y := by
  obtain ⟨c, hc⟩ := exists_localChart ξ x
  rw [iff_coord c hc] at hs ⊢
  exact (hs.const_smul a).congr (.of_forall fun y => (map_smul (c.coord y) a _).symm)

/-- The section zero. -/
theorem zero (ξ : ComplexVectorBundle X) (x : X) : IsSectionAt ξ x fun _ => 0 := by
  obtain ⟨c, hc⟩ := exists_localChart ξ x
  rw [iff_coord c hc]
  simpa only [map_zero] using continuousAt_const

end IsSectionAt

/-- Through every vector goes a section that is continuous there. -/
theorem exists_isSectionAt {x : X} (v : ξ.E x) : ∃ s, IsSectionAt ξ x s ∧ s x = v := by
  obtain ⟨c, hc⟩ := exists_localChart ξ x
  exact ⟨fun y => c.vec y (c.coord x v), c.continuousAt_vec hc continuousAt_id continuousAt_const,
    c.vec_coord x hc v⟩

/-- The fibrewise linear map `g` carries some section through `v` that is continuous there to a
continuous section. -/
def IsContinuousOnSection (g : ∀ x, ξ.E x →ₗ[ℂ] η.E x) (x : X) (v : ξ.E x) : Prop :=
  ∃ s, IsSectionAt ξ x s ∧ s x = v ∧ IsSectionAt η x fun y => g y (s y)

namespace IsContinuousOnSection

variable {g : ∀ x, ξ.E x →ₗ[ℂ] η.E x} {x : X} {v w : ξ.E x}

/-- The section zero is carried to the section zero. -/
theorem zero (g : ∀ x, ξ.E x →ₗ[ℂ] η.E x) (x : X) : IsContinuousOnSection g x 0 :=
  ⟨fun _ => 0, .zero ξ x, rfl, by simpa using IsSectionAt.zero η x⟩

/-- Sums of good sections are good. -/
theorem add (hv : IsContinuousOnSection g x v) (hw : IsContinuousOnSection g x w) :
    IsContinuousOnSection g x (v + w) := by
  obtain ⟨s, hs, rfl, hs'⟩ := hv
  obtain ⟨t, ht, rfl, ht'⟩ := hw
  exact ⟨_, hs.add ht, rfl, by simpa using hs'.add ht'⟩

/-- Multiples of good sections are good. -/
theorem smul (a : ℂ) (hv : IsContinuousOnSection g x v) : IsContinuousOnSection g x (a • v) := by
  obtain ⟨s, hs, rfl, hs'⟩ := hv
  exact ⟨_, hs.smul a, rfl, by simpa using hs'.smul a⟩

end IsContinuousOnSection

/-- **Continuity is tested on sections.** -/
theorem continuous_of_sections (g : ∀ x, ξ.E x →ₗ[ℂ] η.E x)
    (h : ∀ x v, IsContinuousOnSection g x v) :
    Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, g p.proj p.snd⟩ : TotalSpace ℂ η.E) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨c, hc⟩ := exists_localChart ξ p₀.proj
  obtain ⟨d, hd⟩ := exists_localChart η p₀.proj
  have hp : ContinuousAt (fun p : TotalSpace ℂ ξ.E => p.proj) p₀ := ξ.continuous_proj.continuousAt
  choose σ hσ hσx hσg using fun i : Fin c.rank => h p₀.proj (c.vec p₀.proj (Pi.single i 1))
  let M : X → (Fin c.rank → ℂ) →ₗ[ℂ] (Fin c.rank → ℂ) := fun y =>
    c.coord y ∘ₗ Fintype.linearCombination ℂ fun i => σ i y
  have hM : ∀ w, ContinuousAt (fun y => M y w) p₀.proj := fun w => by
    have : ContinuousAt (fun y => ∑ i, w i • c.coord y (σ i y)) p₀.proj :=
      tendsto_finsetSum _ fun i _ => ((IsSectionAt.iff_coord c hc).1 (hσ i)).const_smul (w i)
    simpa [M, Fintype.linearCombination_apply] using this
  have h₁ : M p₀.proj = .id := by
    refine (Pi.basisFun ℂ (Fin c.rank)).ext fun i => ?_
    simp [M, hσx, c.coord_vec _ hc]
  obtain ⟨R, hR, hl⟩ := exists_leftInverse_family hM (by rw [h₁]; exact Function.injective_id)
  have hτ : ContinuousAt (fun p : TotalSpace ℂ ξ.E => R p.proj (c.coord p.proj p.snd)) p₀ :=
    (ContinuousAt.comp (f := fun p : TotalSpace ℂ ξ.E => p.proj) hR hp).clm_apply
      ((c.continuousAt_iff (b := fun p : TotalSpace ℂ ξ.E => p.proj) (s := fun p => p.snd) hc).1
        continuousAt_id).2
  refine (d.continuousAt_iff hd).2 ⟨hp, ?_⟩
  have key : ContinuousAt (fun p : TotalSpace ℂ ξ.E =>
      ∑ i, R p.proj (c.coord p.proj p.snd) i • d.coord p.proj (g p.proj (σ i p.proj))) p₀ :=
    tendsto_finsetSum _ fun i _ => ((continuousAt_pi.1 hτ i).smul (ContinuousAt.comp
      (f := fun p : TotalSpace ℂ ξ.E => p.proj) ((IsSectionAt.iff_coord d hd).1 (hσg i)) hp))
  refine key.congr ?_
  filter_upwards [hp (c.isOpen_dom.mem_nhds hc), hp.eventually hl] with p hpc hpl
  have hr : M p.proj (R p.proj (c.coord p.proj p.snd)) = c.coord p.proj p.snd := by
    have e : (R p.proj : (Fin c.rank → ℂ) →ₗ[ℂ] (Fin c.rank → ℂ)) * M p.proj = 1 :=
      LinearMap.ext hpl
    exact LinearMap.congr_fun (mul_eq_one_comm.1 e) _
  have hv : ∑ i, R p.proj (c.coord p.proj p.snd) i • σ i p.proj = p.snd :=
    c.coord_injective hpc (by rw [← Fintype.linearCombination_apply]; exact hr)
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul]

/-- **A continuous fibrewise isomorphism is an isomorphism of bundles.** -/
theorem isomorphic_of_continuous (h : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x)
    (hh : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ η.E)) :
    ξ.Isomorphic η := by
  refine ⟨h, hh, continuous_iff_continuousAt.2 fun p₀ => ?_⟩
  obtain ⟨c, hc⟩ := exists_localChart ξ p₀.proj
  obtain ⟨d, hd⟩ := exists_localChart η p₀.proj
  have hp : ContinuousAt (fun p : TotalSpace ℂ η.E => p.proj) p₀ := η.continuous_proj.continuousAt
  refine (c.continuousAt_iff hc).2 ⟨hp, ?_⟩
  refine continuousAt_of_family_apply (T := fun p : TotalSpace ℂ η.E =>
    d.coord p.proj ∘ₗ (h p.proj).toLinearMap ∘ₗ c.vec p.proj) (fun v => ?_) ?_ ?_
  · exact ((d.continuousAt_iff (b := fun p : TotalSpace ℂ η.E => p.proj)
      (s := fun p => h p.proj (c.vec p.proj v)) hd).1 (hh.continuousAt.comp
        (f := fun p : TotalSpace ℂ η.E => (⟨p.proj, c.vec p.proj v⟩ : TotalSpace ℂ ξ.E))
        (c.continuousAt_vec hc hp continuousAt_const))).2
  · exact (d.coord_injective hd).comp ((h _).injective.comp (c.vec_injective hc))
  · refine ((d.continuousAt_iff (b := fun p : TotalSpace ℂ η.E => p.proj) (s := fun p => p.snd)
      hd).1 continuousAt_id).2.congr ?_
    filter_upwards [hp (c.isOpen_dom.mem_nhds hc)] with p hpc
    simp [c.vec_coord _ hpc]

end ComplementaryLemmas.BundlePowers
