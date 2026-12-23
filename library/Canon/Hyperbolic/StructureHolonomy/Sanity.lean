/-
Tests for the holonomy representation of a complete hyperbolic structure.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Hyperbolic.StructureLift

/-!
# Tests for `Hyperbolic.CompleteStructure.IsHolonomy`

An oriented structure has a holonomy representation at every point; it is injective with image
the covering group, and the representations at one point are the conjugates of one of them by
elements of that group.  A glide reflection quotient has none.  Restricted to a fibre of a mapping
torus it is the holonomy along the fibre.  For the rank two cusp over the punctured plane the unit
circle goes to the translation by `-1`, so neither the trivial homomorphism nor the inverse of a
holonomy is one.
-/

noncomputable section

namespace Hyperbolic

namespace StructureHolonomySanity

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {x : X}
  {r r' : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- Property: an oriented structure has a holonomy representation at every point. -/
theorem exists_isHolonomy (S : CompleteStructure X) (hS : S.Γ ≤ orientationPreserving) (x : X) :
    ∃ r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      S.IsHolonomy r := by
  obtain ⟨q₀, hq⟩ := S.proj_isQuotientCoveringMap.surjective x
  obtain ⟨r, hr⟩ := S.exists_loopHom hS hq
  exact ⟨r, q₀, hq, hr⟩

/-- Property: a holonomy representation is faithful. -/
theorem injective_of_isHolonomy (h : S.IsHolonomy r) : Function.Injective r := by
  obtain ⟨q₀, hq, hr⟩ := h
  exact S.injective_of_loop_lift hq hr

/-- Property: its image is the covering group. -/
theorem mem_iff_exists_of_isHolonomy (h : S.IsHolonomy r)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : g ∈ S.Γ ↔ ∃ c, pslIsometry (r c) = g := by
  obtain ⟨q₀, hq, hr⟩ := h
  refine ⟨fun hg => ?_, ?_⟩
  · obtain ⟨γ, L, h0, hL, h1⟩ := S.exists_loop_of_mem hq hg
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
    set a := pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    have e : a⁻¹ q₀ = g⁻¹ q₀ := ((hr γ).2 L h0 hL).symm.trans h1
    have hfix : (g * a⁻¹) q₀ = q₀ := by
      rw [IsometryEquiv.mul_apply, e, IsometryEquiv.apply_inv_self]
    exact (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem hg (S.Γ.inv_mem (hr γ).1)) q₀ hfix)).symm
  · rintro ⟨c, rfl⟩
    induction c using Quotient.inductionOn with
    | h γ => exact (hr γ).1

/-- Property: only oriented structures have holonomy representations. -/
theorem le_orientationPreserving_of_isHolonomy (h : S.IsHolonomy r) :
    S.Γ ≤ orientationPreserving := fun g hg => by
  obtain ⟨c, rfl⟩ := (mem_iff_exists_of_isHolonomy h g).1 hg
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r c)
  exact ⟨A, by rw [← hA]; rfl⟩

/-- Property: conjugates by elements of the covering group are holonomy representations. -/
theorem isHolonomy_conj (h : S.IsHolonomy r) {A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hA : pslIsometry A ∈ S.Γ) : S.IsHolonomy ((MulAut.conj A).toMonoidHom.comp r) := by
  obtain ⟨q₀, hq, hr⟩ := h
  exact ⟨_, (S.proj_apply_of_mem hA q₀).trans hq, S.conj_loop_lift hr hA⟩

/-- Property: two holonomy representations at one point are conjugate by an element of the
covering group. -/
theorem exists_conj_of_isHolonomy (h : S.IsHolonomy r) (h' : S.IsHolonomy r') :
    ∃ A, pslIsometry A ∈ S.Γ ∧ r' = (MulAut.conj A).toMonoidHom.comp r := by
  have hS := le_orientationPreserving_of_isHolonomy h
  obtain ⟨q₀, hq, hr⟩ := h
  obtain ⟨q₁, hq', hr'⟩ := h'
  obtain ⟨g, hg, rfl⟩ := S.proj_eq_iff_exists_mem.1 (hq.trans hq'.symm)
  obtain ⟨A, rfl⟩ := exists_pslIsometry_eq (hS hg)
  exact ⟨A, hg, S.eq_of_loop_lift hq' hr' (S.conj_loop_lift hr hg)⟩

/-- Property: the structure of `H³` itself, or of any space with a trivial fundamental group, has
the trivial representation only. -/
theorem eq_one_of_subsingleton [Subsingleton (FundamentalGroup X x)] (h : S.IsHolonomy r) :
    r = 1 ∧ S.Γ = ⊥ := by
  refine ⟨MonoidHom.ext fun c => by rw [Subsingleton.elim c 1, map_one, MonoidHom.one_apply],
    eq_bot_iff.2 fun g hg => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_iff_exists_of_isHolonomy h g).1 hg
  rw [Subsingleton.elim c 1, map_one, map_one]
  exact Subgroup.mem_bot.2 rfl

/-- Link: on a fibre of a mapping torus it gives a holonomy along the fibre. -/
theorem exists_isHolonomyAlong {T : Type*} [TopologicalSpace T] {φ : T ≃ₜ T}
    {K : CompleteStructure (MappingTorusB φ)} {x₀ : T}
    {r : FundamentalGroup (MappingTorusB φ) (fibreInclusion φ x₀) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : K.IsHolonomy r) :
    ∃ q₀, IsHolonomyAlong K q₀ (r.comp (FundamentalGroup.map (fibreInclusion φ) x₀)) := by
  obtain ⟨q₀, hq, hr⟩ := h
  refine ⟨q₀, hq, fun γ => ⟨(hr (γ.map (fibreInclusion φ).continuous)).1, fun L h0 hL => ?_⟩⟩
  exact (hr (γ.map (fibreInclusion φ).continuous)).2 L h0 hL

/-! ### The cusp over the punctured plane -/

/-- The class of the unit circle in the fibre. -/
def loopClass : FundamentalGroup (MappingTorusB (Homeomorph.refl punctured))
    (fibreInclusion (Homeomorph.refl punctured) puncturedBase) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk fibreLoop)

variable {s : FundamentalGroup (MappingTorusB (Homeomorph.refl punctured))
    (fibreInclusion (Homeomorph.refl punctured) puncturedBase) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- Example: the cusp has a holonomy representation. -/
theorem exists_isHolonomy_puncturedTorusStructure :
    ∃ s : FundamentalGroup (MappingTorusB (Homeomorph.refl punctured))
        (fibreInclusion (Homeomorph.refl punctured) puncturedBase) →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      puncturedTorusStructure.IsHolonomy s :=
  exists_isHolonomy _ (closure_pair_translation_le_orientationPreserving 1 Complex.I) _

/-- Value: the unit circle goes to the translation by `-1`, as its lift from `(0, 1)` ends at
`(1, 1)`. -/
theorem pslIsometry_loopClass (h : puncturedTorusStructure.IsHolonomy s) :
    pslIsometry (s loopClass) = translation (-1) := by
  obtain ⟨q₀, hq, hr⟩ := h
  obtain ⟨g, hg, rfl⟩ := puncturedTorusStructure.proj_eq_iff_exists_mem.1
    (proj_puncturedLiftBase.trans hq.symm)
  obtain ⟨hmem, hlift⟩ := hr fibreLoop
  have h1 := hlift ((⟨⇑g, g.continuous⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp
      puncturedLoopLift)
    (congrArg g (UpperHalfSpace.ext (by simp [puncturedLoopLift, puncturedLiftBase]) rfl))
    fun t => (puncturedTorusStructure.proj_apply_of_mem hg _).trans (proj_puncturedLoopLift t)
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hg
  obtain ⟨k, l, hkl⟩ := mem_closure_pair_translation.1 hmem
  show pslIsometry (s (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk fibreLoop))) = _
  rw [hkl] at h1 ⊢
  have h2 := (congrArg (translation (k * 1 + l * Complex.I)) h1).trans
    (IsometryEquiv.apply_inv_self _ _)
  have h3 := congrArg UpperHalfSpace.z h2
  congr 1
  simp [puncturedLoopLift, puncturedLiftBase] at h3 ⊢
  linear_combination h3

/-- Non-example: the trivial homomorphism is not a holonomy representation of the cusp. -/
theorem not_isHolonomy_one :
    ¬ puncturedTorusStructure.IsHolonomy
      (1 : FundamentalGroup (MappingTorusB (Homeomorph.refl punctured))
        (fibreInclusion (Homeomorph.refl punctured) puncturedBase) →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun h => by
  have h1 := congrArg (fun g => (g puncturedLiftBase).z) (pslIsometry_loopClass h)
  simp [puncturedLiftBase] at h1

/-- Non-example: the inverse of a holonomy representation of the cusp is not one. -/
theorem not_isHolonomy_inv {r₁ : FundamentalGroup (MappingTorusB (Homeomorph.refl punctured))
    (fibreInclusion (Homeomorph.refl punctured) puncturedBase) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (h : puncturedTorusStructure.IsHolonomy s)
    (hinv : ∀ c, r₁ c = (s c)⁻¹) : ¬ puncturedTorusStructure.IsHolonomy r₁ := fun h' => by
  have h1 := pslIsometry_loopClass h'
  rw [hinv, map_inv, pslIsometry_loopClass h] at h1
  have h2 := congrArg (fun g => g (translation (-1) puncturedLiftBase)) h1
  simp only [IsometryEquiv.inv_apply_self] at h2
  have h3 := congrArg (fun q => q.z.re) h2
  norm_num [puncturedLiftBase] at h3

/-- Non-example: the quotient by a glide reflection has no holonomy representation. -/
theorem not_isHolonomy_glideStructure
    {y : MulAction.orbitRel.Quotient (Subgroup.zpowers glide) UpperHalfSpace}
    (r : FundamentalGroup _ y →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ¬ glideStructure.IsHolonomy r := fun h =>
  not_zpowers_glide_le_orientationPreserving (le_orientationPreserving_of_isHolonomy h)

end StructureHolonomySanity

end Hyperbolic

end
