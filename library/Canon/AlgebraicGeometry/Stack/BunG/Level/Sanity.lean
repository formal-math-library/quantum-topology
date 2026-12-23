import Canon.AlgebraicGeometry.Stack.BunG.Level
import Mathlib.AlgebraicGeometry.Limits

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The geometric generic fibre `G_{F̄}` of a parahoric model is split reductive: the generic point
lies in the nonempty open `U`.
Catalogue: nt-con-parahoric-group-scheme-bruhat-tits. -/
theorem ParahoricModel.nonempty_splitReductiveModel_genericPoint [IrreducibleSpace X]
    {G : Over (Spec (X.residueField (genericPoint X)))} [GrpObj G]
    {IsParahoric : ∀ (x : X) (H : Over (Spec (X.presheaf.stalk x))) [GrpObj H], Prop}
    (M : ParahoricModel X G IsParahoric) :
    Nonempty (SplitReductiveModel (geometricFibre M.grp.X (genericPoint X))) := by
  apply M.reductive
  obtain ⟨x, hx⟩ := M.reductiveLocus_nonempty
  exact ((genericPoint_spec (α := X)).mem_open_set_iff M.reductiveLocus.isOpen).mpr
    ⟨x, trivial, hx⟩

/-- The group scheme of a parahoric model over `X` is flat and locally of finite presentation
(so fppf torsors apply).
Catalogue: nt-con-parahoric-group-scheme-bruhat-tits. -/
theorem ParahoricModel.flat_and_locallyOfFinitePresentation [IrreducibleSpace X]
    {G : Over (Spec (X.residueField (genericPoint X)))} [GrpObj G]
    {IsParahoric : ∀ (x : X) (H : Over (Spec (X.presheaf.stalk x))) [GrpObj H], Prop}
    (M : ParahoricModel X G IsParahoric) :
    Flat M.grp.X.hom ∧ LocallyOfFinitePresentation M.grp.X.hom := by
  have := M.smooth
  exact ⟨inferInstance, inferInstance⟩

/-- Degenerate case: when no local model is parahoric (`IsParahoric ≡ False`), the parahoric law
forces `X ∖ U = ∅`: the model is reductive everywhere, `U = X`.
Catalogue: nt-con-parahoric-group-scheme-bruhat-tits. -/
theorem ParahoricModel.reductiveLocus_eq_top_of_isParahoric_false [IrreducibleSpace X]
    {G : Over (Spec (X.residueField (genericPoint X)))} [GrpObj G]
    (M : ParahoricModel X G (fun _ _ _ => False)) : M.reductiveLocus = ⊤ :=
  eq_top_iff.2 fun x _ => by_contra fun h => M.parahoric x h

/-- `N ×_S T` is empty for the empty level `N = V(𝒪_X)`. -/
theorem isEmpty_top_tensor (Y : Over X) :
    IsEmpty (Over.mk (⊤ : X.IdealSheafData).subschemeι ⊗ Y).left :=
  ⟨fun x => isEmptyElim (α := (⊤ : X.IdealSheafData).subscheme)
    ((fst (Over.mk (⊤ : X.IdealSheafData).subschemeι) Y).left x)⟩

/-- With the empty level, `Bun_{𝒢,∅} = Bun_𝒢`: every bundle has exactly one level structure.
Catalogue: nt-def-moduli-stack-of-g-bundles-bun-g-with-level-structure. -/
theorem Bun.WithLevel.toBun_bijective_top (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] :
    Function.Bijective (Bun.WithLevel.toBun : Bun.WithLevel p 𝒢 ⊤ → Bun p 𝒢) := by
  constructor
  · rintro ⟨a, ta, ha⟩ ⟨b, tb, hb⟩ h
    obtain rfl : a = b := h
    have := isEmpty_top_tensor ((Over.pullback p).obj a.base)
    have e : ta = tb := Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
    subst e
    rfl
  · intro a
    have := isEmpty_top_tensor ((Over.pullback p).obj a.base)
    exact ⟨⟨a, Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _),
      Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩, rfl⟩

/-- With the level `N = X`, a level structure trivialises the torsor: it gives a section of
`P → X ×_S T`.
Catalogue: nt-def-moduli-stack-of-g-bundles-bun-g-with-level-structure. -/
theorem Bun.WithLevel.exists_section_bot (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]
    (a : Bun.WithLevel p 𝒢 ⊥) :
    ∃ s : (Over.pullback p).obj a.toBun.base ⟶ a.toBun.torsor.tot,
      s ≫ a.toBun.torsor.proj = 𝟙 _ := by
  let Y := (Over.pullback p).obj a.toBun.base
  let σ : Y ⟶ Over.mk (⊥ : X.IdealSheafData).subschemeι :=
    Over.homMk (Y.hom ≫ inv (⊥ : X.IdealSheafData).subschemeι) (by simp)
  refine ⟨lift σ (𝟙 Y) ≫ a.triv, ?_⟩
  rw [Category.assoc, a.triv_proj, lift_snd]

/-- Functoriality: `(χ_*)⁻¹ (χ'_*)⁻¹ Z ⊆ ((χ' ∘ χ)_*)⁻¹ Z`.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
theorem Bun.comapPush_comp (p : X ⟶ S) {𝒢 𝒢' 𝒢'' : Over X} [GrpObj 𝒢] [GrpObj 𝒢']
    [GrpObj 𝒢''] (χ : 𝒢 ⟶ 𝒢') (χ' : 𝒢' ⟶ 𝒢'') (Z : Set (Bun p 𝒢'')) :
    Bun.comapPush p χ (Bun.comapPush p χ' Z) ⊆ Bun.comapPush p (χ ≫ χ') Z := by
  rintro a ⟨b, ⟨c, hc, e', f', hp', hs'⟩, e, f, hp, hs⟩
  refine ⟨c, hc, e ≪≫ e', f ≫ f', ?_, ?_⟩
  · rw [Category.assoc, hp', reassoc_of% hp, Iso.trans_hom, Functor.map_comp]
  · rw [reassoc_of% hs, hs', ← Category.assoc, tensorHom_comp_tensorHom]

/-- Every bundle is its own pushforward along the identity: `Z ⊆ (id_*)⁻¹ Z`.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
theorem Bun.subset_comapPush_id (p : X ⟶ S) {𝒢 : Over X} [GrpObj 𝒢] (Z : Set (Bun p 𝒢)) :
    Z ⊆ Bun.comapPush p (𝟙 𝒢) Z := by
  intro a ha
  refine ⟨a, ha, Iso.refl _, 𝟙 _, ?_, ?_⟩
  · simp only [Category.id_comp, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  · simp only [selfLeftAction_actionObj, Category.comp_id, tensorHom_id, id_whiskerRight,
      Category.id_comp]

/-- Along the trivial homomorphism `𝒢 → 1 → 𝒢'`, the map `P → Q` is constant on `𝒢`-orbits.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
theorem Bun.comapPush_trivial (p : X ⟶ S) {𝒢 𝒢' : Over X} [GrpObj 𝒢] [GrpObj 𝒢']
    (Z : Set (Bun p 𝒢')) (a : Bun p 𝒢)
    (ha : a ∈ Bun.comapPush p (toUnit 𝒢 ≫ (MonObj.one : 𝟙_ (Over X) ⟶ 𝒢')) Z) :
    ∃ b ∈ Z, ∃ f : a.torsor.tot ⟶ b.torsor.tot,
      ModObj.smul (M := 𝒢) (X := a.torsor.tot) ≫ f = snd 𝒢 a.torsor.tot ≫ f := by
  obtain ⟨b, hb, -, f, -, hs⟩ := ha
  refine ⟨b, hb, f, hs.trans ?_⟩
  have h1 : (MonObj.one : 𝟙_ (Over X) ⟶ 𝒢') ▷ b.torsor.tot ≫
      ModObj.smul (M := 𝒢') (X := b.torsor.tot) = (λ_ b.torsor.tot).hom :=
    ModObj.one_smul (M := 𝒢') b.torsor.tot
  have h2 : (toUnit 𝒢 ≫ (MonObj.one : 𝟙_ (Over X) ⟶ 𝒢')) ⊗ₘ f =
      (toUnit 𝒢 ⊗ₘ f) ≫ ((MonObj.one : 𝟙_ (Over X) ⟶ 𝒢') ▷ b.torsor.tot) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h2, Category.assoc, h1, leftUnitor_hom, tensorHom_snd]

/-- `Bun_𝒢^{≤µ}` lies in the preimage of the bound under `(ρ ∘ ad)_*`.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
theorem Bun.adjointTruncation_subset (p : X ⟶ S) {𝒢 𝒢ad ℋ : Over X} [GrpObj 𝒢] [GrpObj 𝒢ad]
    [GrpObj ℋ] (ad : 𝒢 ⟶ 𝒢ad) (ρ : 𝒢ad ⟶ ℋ) (Z : Set (Bun p ℋ)) :
    Bun.adjointTruncation p ad ρ Z ⊆ Bun.comapPush p (ad ≫ ρ) Z :=
  Bun.comapPush_comp p ad ρ Z

/-- The empty bound gives the empty truncation.
Catalogue: nt-con-finite-type-truncations-bun-g-via-the-adjoint-group. -/
theorem Bun.adjointTruncation_empty (p : X ⟶ S) {𝒢 𝒢ad ℋ : Over X} [GrpObj 𝒢] [GrpObj 𝒢ad]
    [GrpObj ℋ] (ad : 𝒢 ⟶ 𝒢ad) (ρ : 𝒢ad ⟶ ℋ) :
    Bun.adjointTruncation p ad ρ ∅ = ∅ := by
  ext a
  constructor
  · rintro ⟨b, ⟨c, hc, -⟩, -⟩
    simp only [Set.mem_empty_iff_false] at hc
  · intro h
    simp only [Set.mem_empty_iff_false] at h

/-- The fixed place is removed: `v ∉ X̌`.
Catalogue: nt-not-notation-x-for-x-minus-the-level-and-the-fixed-place. -/
theorem Scheme.IdealSheafData.not_mem_levelPlaceCompl_self (N : X.IdealSheafData) (v : X) :
    v ∉ N.levelPlaceCompl v := by
  intro h
  have h' : v ∉ (N.support ⊔ TopologicalSpace.Closeds.closure {v} :
      TopologicalSpace.Closeds X) := h
  exact h' (by
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
    exact Or.inr (subset_closure rfl))

/-- The level is removed: a point of `N` is not in `X̌`.
Catalogue: nt-not-notation-x-for-x-minus-the-level-and-the-fixed-place. -/
theorem Scheme.IdealSheafData.not_mem_levelPlaceCompl_of_mem_support (N : X.IdealSheafData)
    (v : X) {x : X} (hx : x ∈ N.support) : x ∉ N.levelPlaceCompl v := by
  intro h
  have h' : x ∉ (N.support ⊔ TopologicalSpace.Closeds.closure {v} :
      TopologicalSpace.Closeds X) := h
  exact h' (by
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
    exact Or.inl hx)

/-- With the empty level and a closed point `v`, `X̌ = X ∖ {v}`.
Catalogue: nt-not-notation-x-for-x-minus-the-level-and-the-fixed-place. -/
theorem Scheme.IdealSheafData.mem_levelPlaceCompl_top_iff {v : X} (hv : IsClosed ({v} : Set X))
    (x : X) : x ∈ (⊤ : X.IdealSheafData).levelPlaceCompl v ↔ x ≠ v := by
  change x ∉ ((⊤ : X.IdealSheafData).support ⊔ TopologicalSpace.Closeds.closure {v} :
    TopologicalSpace.Closeds X) ↔ x ≠ v
  rw [Scheme.IdealSheafData.support_top, bot_sup_eq]
  change x ∉ closure ({v} : Set X) ↔ x ≠ v
  rw [hv.closure_eq, Set.mem_singleton_iff]

end AlgebraicGeometry
