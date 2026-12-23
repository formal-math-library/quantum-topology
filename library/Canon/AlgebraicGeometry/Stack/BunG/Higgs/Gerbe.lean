import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral
import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Algebra.Category.Grp.Abelian

noncomputable section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.GroupStackExtension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {Z P A : Sheaf J AddCommGrpCat.{w}}

/-- The gerbe `β_*H` induced from a `Z`-gerbe `0 → BZ → H → P → 0` along `β : Z → A`, in
Deligne's model: `[K₋₁ ⊔_Z A → K₀]`, the differential `d` on `K₋₁` and `0` on `A`, band
`A → K₋₁ ⊔_Z A`, the same coarse space `P`. For `H = Higgs` and a character `β : Z(G) → U(1)` it
is `^βHiggs`; for `β = ι : Z(G) ↪ T` it is `Higgs_{0,C̃} ×_{BZ(G)} BT`, and `(pushout.inl, 𝟙)` is
the natural map `H → β_*H`.
See more: donagi-pantev-langlands-hitchin, §1.2.3, unnumbered.
See more: donagi-pantev-langlands-hitchin, proof of Lemma 4.10, p. 39.
Catalogue: rt-con-u-gerbe-higgs-connected-component-higgs-stack. -/
def changeBand (E : GroupStackExtension J Z P) (β : Z ⟶ A) : GroupStackExtension J A P where
  obj₁ := pushout E.band β
  obj₀ := E.obj₀
  d := pushout.desc E.d 0 (by rw [E.band_d, comp_zero])
  band := pushout.inr E.band β
  pr := E.pr
  band_d := pushout.inr_desc _ _ _
  d_pr := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, E.d_pr, comp_zero]
    · rw [pushout.inr_desc_assoc, zero_comp, comp_zero]
  isKernel := by
    have : Mono E.band := mono_of_isLimit_fork E.isKernel
    refine ShortComplex.Exact.fIsKernel (S := ShortComplex.mk (pushout.inr E.band β)
      (pushout.desc E.d 0 (by rw [E.band_d, comp_zero])) (pushout.inr_desc _ _ _)) ?_
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro W x hx
    have hx' : x ≫ pushout.desc E.d (0 : A ⟶ E.obj₀) (by rw [E.band_d, comp_zero]) = 0 := hx
    obtain ⟨W', π, hπ, x₂, x₃, hfac⟩ :=
      (IsPushout.of_hasPushout E.band β).hom_eq_add_up_to_refinements x
    have hx₂ : x₂ ≫ E.d = 0 := by
      have h := hfac =≫ pushout.desc E.d (0 : A ⟶ E.obj₀) (by rw [E.band_d, comp_zero])
      simp only [Category.assoc, Preadditive.add_comp, pushout.inl_desc, pushout.inr_desc,
        comp_zero, add_zero, hx'] at h
      exact h.symm
    obtain ⟨z, hz⟩ := KernelFork.IsLimit.lift' E.isKernel x₂ hx₂
    have hz' : z ≫ E.band = x₂ := hz
    refine ⟨W', π, hπ, z ≫ β + x₃, ?_⟩
    change π ≫ x = (z ≫ β + x₃) ≫ pushout.inr E.band β
    rw [hfac, ← hz', Category.assoc, pushout.condition, Preadditive.add_comp, Category.assoc]
  isCokernel := by
    have : Epi E.pr := epi_of_isColimit_cofork E.isCokernel
    exact CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
      CokernelCofork.IsColimit.desc' E.isCokernel k (by
        rw [← pushout.inl_desc (f := E.band) (g := β) E.d (0 : A ⟶ E.obj₀)
          (by rw [E.band_d, comp_zero]), Category.assoc, hk, comp_zero])

/-- The fibre over `U` of the restriction of a gerbe `0 → BZ → H → P → 0` to the component over
`P_α ⊆ P`: the objects `k ∈ K₀(U)` of Deligne's Picard groupoid `P(K•(U))` with `pr(k) ∈ P_α(U)`,
a morphism `k → k'` being `κ ∈ K₋₁(U)` with `d(κ) + k = k'`. For `H = Higgs`, `P_α` the component
`α ∈ π₀(Higgs) = π₁(G)` and `β ∈ Z(G)^∧`, the fibres of `^βHiggs_α` are
`(E.changeBand β).ComponentFibre P_α`: the `U(1)`-gerbe induced from the `Z(G)`-gerbe `Higgs`
restricted to `Higgs_α`, the stack being the stackification of `U ↦` this fibre.
See more: donagi-pantev-langlands-hitchin, §1.2.3, unnumbered.
Catalogue: rt-con-u-gerbe-higgs-connected-component-higgs-stack. -/
abbrev ComponentFibre (E : GroupStackExtension J Z P)
    (Pα : Subfunctor (P.obj ⋙ forget AddCommGrpCat.{w})) (U : Cᵒᵖ) : Type w :=
  ObjectProperty.FullSubcategory fun k : DelignePicardCategory
      (AddMonoidHom.toMultiplicative (E.d.hom.app U).hom) =>
    (E.pr.hom.app U).hom k.as.toAdd ∈ Pα.obj U

/-- A `T`-torsor `L` with square structure on a `Z`-gerbe `0 → BZ → H → P → 0` on whose fibres
the stabilizers `Z` act through `ι : Z → T` (the source's `L_x̃` on `Higgs_{0,C̃}`, with
`ι : Z(G) ↪ T`): in Deligne's model `[K₋₁ →d_L L₀]`, with `0 → T → L₀ → K₀ → 0` exact
(`incl` a kernel of the epimorphism `proj`), `d_L` lifting `d` and `band ≫ d_L = ι ≫ incl`.
See more: donagi-pantev-langlands-hitchin, proof of Lemma 4.10, p. 39.
Catalogue: rt-con-induced-t-z-torsor-l-x-p-c. -/
structure MultiplicativeTorsor (E : GroupStackExtension J Z P) {T : Sheaf J AddCommGrpCat.{w}}
    (ι : Z ⟶ T) where
  /-- `L₀`, the degree-`0` term of `L`. -/
  tot : Sheaf J AddCommGrpCat.{w}
  /-- `T → L₀`. -/
  incl : T ⟶ tot
  /-- `L₀ → K₀`, the projection `L → H` in degree `0`. -/
  proj : tot ⟶ E.obj₀
  incl_proj : incl ≫ proj = 0
  /-- `incl` is a kernel of `proj`: `T = ker(L₀ → K₀)`. -/
  isKernel : IsLimit (KernelFork.ofι incl incl_proj)
  epi_proj : Epi proj
  /-- The differential `d_L : K₋₁ → L₀`. -/
  lift : E.obj₁ ⟶ tot
  lift_proj : lift ≫ proj = E.d
  band_lift : E.band ≫ lift = ι ≫ incl

variable {E : GroupStackExtension J Z P} {T : Sheaf J AddCommGrpCat.{w}} {ι : Z ⟶ T}

/-- The `T/Z`-torsor `L''_x̃` on `P_C̃`, the pullback of the `T/Z`-torsor
`Higgs_{0,C̃} → Higgs_{0,C̃} ×_{BZ(G)} BT` along the section `σ_x̃` given by `L_x̃`, as the
extension `0 → T/Z → L'' → P → 0` with `L'' = coker d_L`: `T/Z → L''` is induced by `incl` and
`L'' → P` by `pr ∘ proj`. It descends `0 → T/Z → L/Z → H → 0` along `pr : H → P`.
See more: donagi-pantev-langlands-hitchin, proof of Lemma 4.10, p. 39.
Catalogue: rt-con-induced-t-z-torsor-l-x-p-c. -/
def MultiplicativeTorsor.descent (L : E.MultiplicativeTorsor ι) :
    ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
  ShortComplex.mk (cokernel.map ι L.lift E.band L.incl L.band_lift.symm)
    (cokernel.desc L.lift (L.proj ≫ E.pr) (by rw [← Category.assoc, L.lift_proj, E.d_pr]))
    (by
      rw [← cancel_epi (cokernel.π ι)]
      simp only [cokernel.map, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, comp_zero]
      rw [← Category.assoc, L.incl_proj, zero_comp])

end CategoryTheory.GroupStackExtension
