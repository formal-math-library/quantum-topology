import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Gerbe
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

noncomputable section

universe w v u

open CategoryTheory Limits CategoryTheory.GroupStackExtension

namespace GerbeSanity

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {Z P A : Sheaf J AddCommGrpCat.{w}} (E : GroupStackExtension J Z P)

/-- The natural map `H → β_*H` is a morphism of extensions over `β` and `𝟙_P`: in degree `-1` a
map `φ : K₋₁ → K'₋₁` with `band ≫ φ = β ≫ band'` and `φ ≫ d' = d`.
Catalogue: rt-con-u-gerbe-higgs-connected-component-higgs-stack. -/
theorem changeBand_exists_hom (β : Z ⟶ A) :
    ∃ φ : E.obj₁ ⟶ (E.changeBand β).obj₁,
      E.band ≫ φ = β ≫ (E.changeBand β).band ∧ φ ≫ (E.changeBand β).d = E.d := by
  dsimp only [changeBand]
  exact ⟨pushout.inl _ _, pushout.condition, pushout.inl_desc _ _ _⟩

/-- Inducing along `𝟙_Z` gives back `H`: `K₋₁ ⊔_Z Z ≅ K₋₁`, compatibly with bands and
differentials.
Catalogue: rt-con-u-gerbe-higgs-connected-component-higgs-stack. -/
theorem changeBand_id :
    ∃ e : (E.changeBand (𝟙 Z)).obj₁ ≅ E.obj₁,
      (E.changeBand (𝟙 Z)).band ≫ e.hom = E.band ∧ e.hom ≫ E.d = (E.changeBand (𝟙 Z)).d := by
  dsimp only [changeBand]
  refine ⟨{ hom := pushout.desc (𝟙 _) E.band (by rw [Category.comp_id, Category.id_comp])
            inv := pushout.inl _ _
            hom_inv_id := pushout.hom_ext
              (by rw [pushout.inl_desc_assoc, Category.id_comp, Category.comp_id])
              (by rw [pushout.inr_desc_assoc, Category.comp_id, pushout.condition,
                Category.id_comp])
            inv_hom_id := pushout.inl_desc _ _ _ }, pushout.inr_desc _ _ _, ?_⟩
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, Category.id_comp, pushout.inl_desc]
  · rw [pushout.inr_desc_assoc, E.band_d, pushout.inr_desc]

omit [HasSheafify J AddCommGrpCat.{w}] in
/-- A component with no sections over `U` has an empty fibre over `U`: objects of
`ComponentFibre` lie over `P_α`.
Catalogue: rt-con-u-gerbe-higgs-connected-component-higgs-stack. -/
theorem isEmpty_componentFibre (Pα : Subfunctor (P.obj ⋙ forget AddCommGrpCat.{w})) (U : Cᵒᵖ)
    (h : Pα.obj U = ∅) : IsEmpty (E.ComponentFibre Pα U) :=
  ⟨fun k => by
    simpa only [Functor.comp_obj, h, Set.mem_empty_iff_false] using k.property⟩

omit [HasSheafify J AddCommGrpCat.{w}] in
/-- The unit object `0 ∈ K₀(U)` lies in every component containing `0 ∈ P(U)` (the neutral
component `Higgs_0`).
Catalogue: rt-con-u-gerbe-higgs-connected-component-higgs-stack. -/
theorem nonempty_componentFibre (Pα : Subfunctor (P.obj ⋙ forget AddCommGrpCat.{w})) (U : Cᵒᵖ)
    (h : (0 : P.obj.obj U) ∈ Pα.obj U) : Nonempty (E.ComponentFibre Pα U) :=
  ⟨⟨⟨1⟩, by simpa only [Functor.comp_obj, toAdd_one, map_zero] using h⟩⟩

variable {E} {T : Sheaf J AddCommGrpCat.{w}} {ι : Z ⟶ T}

/-- `L''` pulls back to `L₀` over `pr : K₀ → P`: the square `L₀ → L''`, `K₀ → P` commutes.
Catalogue: rt-con-induced-t-z-torsor-l-x-p-c. -/
theorem π_descent_g (L : E.MultiplicativeTorsor ι) :
    cokernel.π L.lift ≫ L.descent.g = L.proj ≫ E.pr :=
  cokernel.π_desc _ _ _

/-- `0 → T/Z → L'' → P → 0` is exact: `L''` is an extension of `P` by `T/Z`.
Catalogue: rt-con-induced-t-z-torsor-l-x-p-c. -/
theorem descent_shortExact (L : E.MultiplicativeTorsor ι) : L.descent.ShortExact := by
  dsimp only [MultiplicativeTorsor.descent]
  have : Mono L.incl := mono_of_isLimit_fork L.isKernel
  have : Epi E.pr := epi_of_isColimit_cofork E.isCokernel
  have : Epi L.proj := L.epi_proj
  have hpe : Epi (L.proj ≫ E.pr) := epi_comp _ _
  have hexK : (ShortComplex.mk E.d E.pr E.d_pr).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ E.isCokernel
  have hexL : (ShortComplex.mk L.lift (cokernel.π L.lift) (cokernel.condition _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  have hf : cokernel.π ι ≫ cokernel.map ι L.lift E.band L.incl L.band_lift.symm =
      L.incl ≫ cokernel.π L.lift := cokernel.π_desc _ _ _
  have hg : cokernel.π L.lift ≫ cokernel.desc L.lift (L.proj ≫ E.pr)
      (by rw [← Category.assoc, L.lift_proj, E.d_pr]) = L.proj ≫ E.pr := cokernel.π_desc _ _ _
  refine ShortComplex.ShortExact.mk' ?_ ?_ (epi_of_epi_fac hg)
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro W x hx
    dsimp only at x hx ⊢
    obtain ⟨W₁, π₁, _, l, hl⟩ := surjective_up_to_refinements_of_epi (cokernel.π L.lift) x
    have h1 : (l ≫ L.proj) ≫ E.pr = 0 := by
      rw [Category.assoc, ← hg, ← Category.assoc, ← hl, Category.assoc, hx, comp_zero]
    obtain ⟨W₂, π₂, _, k, hk⟩ := hexK.exact_up_to_refinements (l ≫ L.proj) h1
    have hk' : π₂ ≫ l ≫ L.proj = k ≫ E.d := hk
    have h2 : (π₂ ≫ l - k ≫ L.lift) ≫ L.proj = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, L.lift_proj, hk', sub_self]
    obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' L.isKernel _ h2
    have ht' : t ≫ L.incl = π₂ ≫ l - k ≫ L.lift := ht
    refine ⟨W₂, π₂ ≫ π₁, epi_comp _ _, t ≫ cokernel.π ι, ?_⟩
    rw [Category.assoc, hl, Category.assoc, hf, ← Category.assoc t, ht', Preadditive.sub_comp]
    simp only [Category.assoc, cokernel.condition, comp_zero, sub_zero]
  · rw [Preadditive.mono_iff_cancel_zero]
    intro W x hx
    dsimp only at x hx
    obtain ⟨W₁, π₁, _, t, ht⟩ := surjective_up_to_refinements_of_epi (cokernel.π ι) x
    have h1 : (t ≫ L.incl) ≫ cokernel.π L.lift = 0 := by
      rw [Category.assoc, ← hf, ← Category.assoc, ← ht, Category.assoc, hx, comp_zero]
    obtain ⟨W₂, π₂, _, k, hk⟩ := hexL.exact_up_to_refinements (t ≫ L.incl) h1
    have hk' : π₂ ≫ t ≫ L.incl = k ≫ L.lift := hk
    have h2 : k ≫ E.d = 0 := by
      rw [← L.lift_proj, ← Category.assoc, ← hk']
      simp only [Category.assoc, L.incl_proj, comp_zero]
    obtain ⟨z, hz⟩ := KernelFork.IsLimit.lift' E.isKernel k h2
    have hz' : z ≫ E.band = k := hz
    have h3 : π₂ ≫ t = z ≫ ι := by
      rw [← cancel_mono L.incl]
      simp only [Category.assoc]
      rw [hk', ← L.band_lift, ← Category.assoc, hz']
    rw [← cancel_epi π₁, ← cancel_epi π₂, comp_zero, comp_zero, ht, ← Category.assoc, h3,
      Category.assoc, cokernel.condition, comp_zero]

omit [HasSheafify J AddCommGrpCat.{w}] in
/-- For `ι` injective (`Z(G) ↪ T`), `d_L` is injective: the pullback `[K₋₁ → L₀]` of
`H → H ×_{BZ} BT` along `σ_x̃` has no automorphisms, so it is the sheaf `L''`, a torsor and not a
gerbe.
Catalogue: rt-con-induced-t-z-torsor-l-x-p-c. -/
theorem mono_lift (L : E.MultiplicativeTorsor ι) [Mono ι] : Mono L.lift := by
  have : Mono L.incl := mono_of_isLimit_fork L.isKernel
  refine Preadditive.mono_of_cancel_zero _ fun {W} g hg => ?_
  have h1 : g ≫ E.d = 0 := by rw [← L.lift_proj, ← Category.assoc, hg, zero_comp]
  obtain ⟨z, hz⟩ := KernelFork.IsLimit.lift' E.isKernel g h1
  have hz' : z ≫ E.band = g := hz
  have h2 : z = 0 := by
    rw [← cancel_mono (ι ≫ L.incl), zero_comp, ← L.band_lift, ← Category.assoc, hz', hg]
  rw [← hz', h2, zero_comp]

/-- The degenerate case `T/Z = 0`: for `ι` an epimorphism (e.g. `ι = 𝟙_Z`), `L'' → P` is an
isomorphism, so the descended `T/Z`-torsor is trivial.
Catalogue: rt-con-induced-t-z-torsor-l-x-p-c. -/
theorem isIso_descent_g_of_epi (L : E.MultiplicativeTorsor ι) [Epi ι] : IsIso L.descent.g := by
  have h := descent_shortExact L
  have : Epi L.descent.g := h.epi_g
  have hz : IsZero L.descent.X₁ := by
    dsimp only [MultiplicativeTorsor.descent]
    exact isZero_cokernel_of_epi ι
  have : Mono L.descent.g := h.exact.mono_g (hz.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

end GerbeSanity
