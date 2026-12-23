import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal

/-!
# Maps induced on relative tensor products over a central commutative algebra

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category `D`, and let the
category of `A`-modules in `D` carry a monoidal structure presented as the relative tensor product
over `A` (`CentralCommAlgebra.TargetData`: projections `μ : M ⊗ N ⟶ M ⊗_A N` that are
coequalizers of the two actions of `A`). A pair of maps `φ : M' ⟶ M`, `ψ : N' ⟶ N` of underlying
objects whose tensor product respects the two actions induces a map `M' ⊗_A N' ⟶ M ⊗_A N`. This
file develops these induced maps: they compose, they are the tensor product of morphisms of
modules when `φ` and `ψ` are linear, and they are compatible with the associator and the unitors.

## Main definitions

* `CentralCommAlgebra.TargetData.tensorDesc`: the induced map.
-/

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory.CentralCommAlgebra.TargetData

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {𝔸 : CentralCommAlgebra D}
  {m : MonoidalCategory (Mod D 𝔸.obj.1)} (t : 𝔸.TargetData m)

section Desc

variable {M M' M'' N N' N'' : Mod D 𝔸.obj.1}

/-- The map `M' ⊗_A N' ⟶ M ⊗_A N` induced by maps `φ : M' ⟶ M` and `ψ : N' ⟶ N` of underlying
objects such that `φ ⊗ ψ` followed by the projection coequalizes the two actions of `A`. -/
def tensorDesc (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X)
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N) :
    (M' ⊗ N').X ⟶ (M ⊗ N).X :=
  Cofork.IsColimit.desc (t.isColimit M' N') ((φ ⊗ₘ ψ) ≫ t.mu M N) h

@[reassoc (attr := simp)]
theorem mu_tensorDesc (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X)
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N) :
    t.mu M' N' ≫ t.tensorDesc φ ψ h = (φ ⊗ₘ ψ) ≫ t.mu M N :=
  Cofork.IsColimit.π_desc' (t.isColimit M' N') _ h

/-- The induced map is the only map under the projection. -/
theorem eq_tensorDesc (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X)
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N)
    (k : (M' ⊗ N').X ⟶ (M ⊗ N).X) (hk : t.mu M' N' ≫ k = (φ ⊗ₘ ψ) ≫ t.mu M N) :
    k = t.tensorDesc φ ψ h :=
  Cofork.IsColimit.hom_ext (t.isColimit M' N') (hk.trans (t.mu_tensorDesc φ ψ h).symm)

/-- The projections are natural for the tensor product of two morphisms of modules. -/
theorem mu_tensorHom (f : M' ⟶ M) (g : N' ⟶ N) :
    t.mu M' N' ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ t.mu M N := by
  rw [MonoidalCategory.tensorHom_def f g, MonoidalCategory.tensorHom_def f.hom g.hom,
    Mod.comp_hom', ← Category.assoc, ← t.μ_natural_left f N', Category.assoc,
    ← t.μ_natural_right M g, Category.assoc]

/-- Whiskering on the right by a morphism of modules, then an induced map. -/
theorem whiskerRight_tensorDesc (k : M'' ⟶ M') (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X)
    (φ₁ : M''.X ⟶ M.X) (hφ₁ : k.hom ≫ φ = φ₁)
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N)
    (h₁ : 𝔸.pairL M'' N' ≫ (φ₁ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M'' N' ≫ (φ₁ ⊗ₘ ψ) ≫ t.mu M N) :
    (k ▷ N').hom ≫ t.tensorDesc φ ψ h = t.tensorDesc φ₁ ψ h₁ := by
  subst hφ₁
  refine t.eq_tensorDesc _ _ h₁ _ ?_
  rw [← Category.assoc, ← t.μ_natural_left k N', Category.assoc, mu_tensorDesc,
    ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- Whiskering on the left by a morphism of modules, then an induced map. -/
theorem whiskerLeft_tensorDesc (k : N'' ⟶ N') (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X)
    (ψ₁ : N''.X ⟶ N.X) (hψ₁ : k.hom ≫ ψ = ψ₁)
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N)
    (h₁ : 𝔸.pairL M' N'' ≫ (φ ⊗ₘ ψ₁) ≫ t.mu M N = 𝔸.pairR M' N'' ≫ (φ ⊗ₘ ψ₁) ≫ t.mu M N) :
    (M' ◁ k).hom ≫ t.tensorDesc φ ψ h = t.tensorDesc φ ψ₁ h₁ := by
  subst hψ₁
  refine t.eq_tensorDesc _ _ h₁ _ ?_
  rw [← Category.assoc, ← t.μ_natural_right M' k, Category.assoc, mu_tensorDesc,
    ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- Induced maps are natural in the first variable for morphisms of modules. -/
theorem whiskerRight_tensorDesc_comm {M₁ M₂ M₁' M₂' P P' : Mod D 𝔸.obj.1} (k' : M₁' ⟶ M₂')
    (k : M₁ ⟶ M₂) (φ₁ : M₁'.X ⟶ M₁.X) (φ₂ : M₂'.X ⟶ M₂.X) (ψ : P'.X ⟶ P.X)
    (hk : φ₁ ≫ k.hom = k'.hom ≫ φ₂)
    (h₁ : 𝔸.pairL M₁' P' ≫ (φ₁ ⊗ₘ ψ) ≫ t.mu M₁ P = 𝔸.pairR M₁' P' ≫ (φ₁ ⊗ₘ ψ) ≫ t.mu M₁ P)
    (h₂ : 𝔸.pairL M₂' P' ≫ (φ₂ ⊗ₘ ψ) ≫ t.mu M₂ P = 𝔸.pairR M₂' P' ≫ (φ₂ ⊗ₘ ψ) ≫ t.mu M₂ P) :
    (k' ▷ P').hom ≫ t.tensorDesc φ₂ ψ h₂ = t.tensorDesc φ₁ ψ h₁ ≫ (k ▷ P).hom := by
  refine Cofork.IsColimit.hom_ext (t.isColimit M₁' P') ?_
  change t.mu M₁' P' ≫ (k' ▷ P').hom ≫ t.tensorDesc φ₂ ψ h₂ =
    t.mu M₁' P' ≫ t.tensorDesc φ₁ ψ h₁ ≫ (k ▷ P).hom
  rw [← Category.assoc, ← t.μ_natural_left k' P', Category.assoc, mu_tensorDesc,
    mu_tensorDesc_assoc, ← t.μ_natural_left k P, ← Category.assoc, ← Category.assoc,
    ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hk,
    Category.id_comp, Category.comp_id]

/-- Induced maps are natural in the second variable for morphisms of modules. -/
theorem whiskerLeft_tensorDesc_comm {M M' P₁ P₂ P₁' P₂' : Mod D 𝔸.obj.1} (k' : P₁' ⟶ P₂')
    (k : P₁ ⟶ P₂) (φ : M'.X ⟶ M.X) (ψ₁ : P₁'.X ⟶ P₁.X) (ψ₂ : P₂'.X ⟶ P₂.X)
    (hk : ψ₁ ≫ k.hom = k'.hom ≫ ψ₂)
    (h₁ : 𝔸.pairL M' P₁' ≫ (φ ⊗ₘ ψ₁) ≫ t.mu M P₁ = 𝔸.pairR M' P₁' ≫ (φ ⊗ₘ ψ₁) ≫ t.mu M P₁)
    (h₂ : 𝔸.pairL M' P₂' ≫ (φ ⊗ₘ ψ₂) ≫ t.mu M P₂ = 𝔸.pairR M' P₂' ≫ (φ ⊗ₘ ψ₂) ≫ t.mu M P₂) :
    (M' ◁ k').hom ≫ t.tensorDesc φ ψ₂ h₂ = t.tensorDesc φ ψ₁ h₁ ≫ (M ◁ k).hom := by
  refine Cofork.IsColimit.hom_ext (t.isColimit M' P₁') ?_
  change t.mu M' P₁' ≫ (M' ◁ k').hom ≫ t.tensorDesc φ ψ₂ h₂ =
    t.mu M' P₁' ≫ t.tensorDesc φ ψ₁ h₁ ≫ (M ◁ k).hom
  rw [← Category.assoc, ← t.μ_natural_right M' k', Category.assoc, mu_tensorDesc,
    mu_tensorDesc_assoc, ← t.μ_natural_right M k, ← Category.assoc, ← Category.assoc,
    ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hk,
    Category.id_comp, Category.comp_id]

/-- A composite of two induced maps, compared with a tensor product of morphisms of modules
followed by an induced map: they agree when the underlying maps do. -/
theorem tensorDesc_comp_eq_tensorHom_comp {M₃ N₃ : Mod D 𝔸.obj.1} (φ' : M''.X ⟶ M'.X)
    (ψ' : N''.X ⟶ N'.X) (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X) (k : M'' ⟶ M₃) (l : N'' ⟶ N₃)
    (χ : M₃.X ⟶ M.X) (ω : N₃.X ⟶ N.X) (hφ : φ' ≫ φ = k.hom ≫ χ) (hψ : ψ' ≫ ψ = l.hom ≫ ω)
    (h' : 𝔸.pairL M'' N'' ≫ (φ' ⊗ₘ ψ') ≫ t.mu M' N' = 𝔸.pairR M'' N'' ≫ (φ' ⊗ₘ ψ') ≫ t.mu M' N')
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N)
    (h₃ : 𝔸.pairL M₃ N₃ ≫ (χ ⊗ₘ ω) ≫ t.mu M N = 𝔸.pairR M₃ N₃ ≫ (χ ⊗ₘ ω) ≫ t.mu M N) :
    t.tensorDesc φ' ψ' h' ≫ t.tensorDesc φ ψ h = (k ⊗ₘ l).hom ≫ t.tensorDesc χ ω h₃ := by
  refine Cofork.IsColimit.hom_ext (t.isColimit M'' N'') ?_
  change t.mu M'' N'' ≫ t.tensorDesc φ' ψ' h' ≫ t.tensorDesc φ ψ h =
    t.mu M'' N'' ≫ (k ⊗ₘ l).hom ≫ t.tensorDesc χ ω h₃
  rw [mu_tensorDesc_assoc, mu_tensorDesc, ← Category.assoc, tensorHom_comp_tensorHom,
    ← Category.assoc (t.mu M'' N''), mu_tensorHom, Category.assoc, mu_tensorDesc,
    ← Category.assoc, tensorHom_comp_tensorHom, hφ, hψ]

/-- Two induced maps whose underlying maps are inverse to each other compose to the identity. -/
theorem tensorDesc_comp_eq_id (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X) (φ' : M.X ⟶ M'.X)
    (ψ' : N.X ⟶ N'.X) (hφ : φ ≫ φ' = 𝟙 _) (hψ : ψ ≫ ψ' = 𝟙 _)
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N)
    (h' : 𝔸.pairL M N ≫ (φ' ⊗ₘ ψ') ≫ t.mu M' N' = 𝔸.pairR M N ≫ (φ' ⊗ₘ ψ') ≫ t.mu M' N') :
    t.tensorDesc φ ψ h ≫ t.tensorDesc φ' ψ' h' = 𝟙 _ := by
  refine Cofork.IsColimit.hom_ext (t.isColimit M' N') ?_
  change t.mu M' N' ≫ t.tensorDesc φ ψ h ≫ t.tensorDesc φ' ψ' h' = t.mu M' N' ≫ 𝟙 _
  rw [mu_tensorDesc_assoc, mu_tensorDesc, ← Category.assoc, tensorHom_comp_tensorHom, hφ, hψ,
    tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]

end Desc

section Coherence

variable (hs : ∀ M N : Mod D 𝔸.obj.1, IsSplitEpi (t.mu M N))

include hs in
/-- Induced maps are compatible with the associators. -/
theorem tensorDesc_associator {M₁ M₂ M₃ M₁' M₂' M₃' : Mod D 𝔸.obj.1} (φ₁ : M₁'.X ⟶ M₁.X)
    (φ₂ : M₂'.X ⟶ M₂.X) (φ₃ : M₃'.X ⟶ M₃.X)
    (h₁₂ : 𝔸.pairL M₁' M₂' ≫ (φ₁ ⊗ₘ φ₂) ≫ t.mu M₁ M₂ = 𝔸.pairR M₁' M₂' ≫ (φ₁ ⊗ₘ φ₂) ≫ t.mu M₁ M₂)
    (h₂₃ : 𝔸.pairL M₂' M₃' ≫ (φ₂ ⊗ₘ φ₃) ≫ t.mu M₂ M₃ = 𝔸.pairR M₂' M₃' ≫ (φ₂ ⊗ₘ φ₃) ≫ t.mu M₂ M₃)
    (hl : 𝔸.pairL (M₁' ⊗ M₂') M₃' ≫ (t.tensorDesc φ₁ φ₂ h₁₂ ⊗ₘ φ₃) ≫ t.mu (M₁ ⊗ M₂) M₃ =
      𝔸.pairR (M₁' ⊗ M₂') M₃' ≫ (t.tensorDesc φ₁ φ₂ h₁₂ ⊗ₘ φ₃) ≫ t.mu (M₁ ⊗ M₂) M₃)
    (hr : 𝔸.pairL M₁' (M₂' ⊗ M₃') ≫ (φ₁ ⊗ₘ t.tensorDesc φ₂ φ₃ h₂₃) ≫ t.mu M₁ (M₂ ⊗ M₃) =
      𝔸.pairR M₁' (M₂' ⊗ M₃') ≫ (φ₁ ⊗ₘ t.tensorDesc φ₂ φ₃ h₂₃) ≫ t.mu M₁ (M₂ ⊗ M₃)) :
    t.tensorDesc (t.tensorDesc φ₁ φ₂ h₁₂) φ₃ hl ≫ (α_ M₁ M₂ M₃).hom.hom =
      (α_ M₁' M₂' M₃').hom.hom ≫ t.tensorDesc φ₁ (t.tensorDesc φ₂ φ₃ h₂₃) hr := by
  have := hs M₁' M₂'
  have := isSplitEpi_whiskerRight (t.mu M₁' M₂') M₃'.X
  have := hs (M₁' ⊗ M₂') M₃'
  have ha' := t.associativity M₁' M₂' M₃'
  have e₁ : t.mu M₁' M₂' ▷ M₃'.X ≫ (t.tensorDesc φ₁ φ₂ h₁₂ ⊗ₘ φ₃) =
      ((φ₁ ⊗ₘ φ₂) ⊗ₘ φ₃) ≫ t.mu M₁ M₂ ▷ M₃.X := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, mu_tensorDesc,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e₂ : M₁'.X ◁ t.mu M₂' M₃' ≫ (φ₁ ⊗ₘ t.tensorDesc φ₂ φ₃ h₂₃) =
      (φ₁ ⊗ₘ (φ₂ ⊗ₘ φ₃)) ≫ M₁.X ◁ t.mu M₂ M₃ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, mu_tensorDesc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [← cancel_epi (t.mu M₁' M₂' ▷ M₃'.X ≫ t.mu (M₁' ⊗ M₂') M₃')]
  simp only [Category.assoc]
  rw [mu_tensorDesc_assoc, reassoc_of% e₁, t.associativity M₁ M₂ M₃, reassoc_of% ha',
    mu_tensorDesc, reassoc_of% e₂, associator_naturality_assoc]

/-- Induced maps are compatible with the left unitors: the first map is an endomorphism of the
unit object that fixes the unit of the lax structure. -/
theorem tensorDesc_leftUnitor {M M' : Mod D 𝔸.obj.1}
    (υ : (𝟙_ (Mod D 𝔸.obj.1)).X ⟶ (𝟙_ (Mod D 𝔸.obj.1)).X) (hυ : t.eps ≫ υ = t.eps)
    (φ : M'.X ⟶ M.X)
    (h : 𝔸.pairL (𝟙_ _) M' ≫ (υ ⊗ₘ φ) ≫ t.mu (𝟙_ _) M =
      𝔸.pairR (𝟙_ _) M' ≫ (υ ⊗ₘ φ) ≫ t.mu (𝟙_ _) M) :
    t.tensorDesc υ φ h ≫ (λ_ M).hom.hom = (λ_ M').hom.hom ≫ φ := by
  have hi : (λ_ M').hom.hom ≫ (λ_ M').inv.hom = 𝟙 _ := congrArg Mod.Hom.hom (λ_ M').hom_inv_id
  have hi' : (λ_ M').inv.hom ≫ (λ_ M').hom.hom = 𝟙 _ := congrArg Mod.Hom.hom (λ_ M').inv_hom_id
  have he : t.eps ▷ M'.X ≫ t.mu (𝟙_ _) M' = (λ_ M'.X).hom ≫ (λ_ M').inv.hom := by
    rw [t.left_unitality M', Category.assoc, Category.assoc, hi, Category.comp_id]
  have : IsIso (λ_ M').inv.hom := ⟨⟨(λ_ M').hom.hom, hi', hi⟩⟩
  have : Epi (t.eps ▷ M'.X ≫ t.mu (𝟙_ _) M') := by
    rw [he]
    infer_instance
  have e₁ : t.eps ▷ M'.X ≫ (υ ⊗ₘ φ) = 𝟙_ D ◁ φ ≫ t.eps ▷ M.X := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, hυ, Category.id_comp, ← id_tensorHom,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← cancel_epi (t.eps ▷ M'.X ≫ t.mu (𝟙_ _) M')]
  simp only [Category.assoc]
  rw [mu_tensorDesc_assoc, reassoc_of% e₁, ← t.left_unitality M, leftUnitor_naturality,
    t.left_unitality M']
  simp only [Category.assoc]

/-- Induced maps are compatible with the right unitors. -/
theorem tensorDesc_rightUnitor {M M' : Mod D 𝔸.obj.1}
    (υ : (𝟙_ (Mod D 𝔸.obj.1)).X ⟶ (𝟙_ (Mod D 𝔸.obj.1)).X) (hυ : t.eps ≫ υ = t.eps)
    (φ : M'.X ⟶ M.X)
    (h : 𝔸.pairL M' (𝟙_ _) ≫ (φ ⊗ₘ υ) ≫ t.mu M (𝟙_ _) =
      𝔸.pairR M' (𝟙_ _) ≫ (φ ⊗ₘ υ) ≫ t.mu M (𝟙_ _)) :
    t.tensorDesc φ υ h ≫ (ρ_ M).hom.hom = (ρ_ M').hom.hom ≫ φ := by
  have hi : (ρ_ M').hom.hom ≫ (ρ_ M').inv.hom = 𝟙 _ := congrArg Mod.Hom.hom (ρ_ M').hom_inv_id
  have hi' : (ρ_ M').inv.hom ≫ (ρ_ M').hom.hom = 𝟙 _ := congrArg Mod.Hom.hom (ρ_ M').inv_hom_id
  have he : M'.X ◁ t.eps ≫ t.mu M' (𝟙_ _) = (ρ_ M'.X).hom ≫ (ρ_ M').inv.hom := by
    rw [t.right_unitality M', Category.assoc, Category.assoc, hi, Category.comp_id]
  have : IsIso (ρ_ M').inv.hom := ⟨⟨(ρ_ M').hom.hom, hi', hi⟩⟩
  have : Epi (M'.X ◁ t.eps ≫ t.mu M' (𝟙_ _)) := by
    rw [he]
    infer_instance
  have e₁ : M'.X ◁ t.eps ≫ (φ ⊗ₘ υ) = φ ▷ 𝟙_ D ≫ M.X ◁ t.eps := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, hυ, Category.id_comp, ← id_tensorHom,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← cancel_epi (M'.X ◁ t.eps ≫ t.mu M' (𝟙_ _))]
  simp only [Category.assoc]
  rw [mu_tensorDesc_assoc, reassoc_of% e₁, ← t.right_unitality M, rightUnitor_naturality,
    t.right_unitality M']
  simp only [Category.assoc]

end Coherence

section Semilinear

variable (f : 𝔸.obj.1 ⟶ 𝔸.obj.1) {M M' N N' : Mod D 𝔸.obj.1} (φ : M'.X ⟶ M.X) (ψ : N'.X ⟶ N.X)

/-- Two maps that are semilinear for an endomorphism `f` of `A` commuting with the half-braiding
induce a map of relative tensor products: their tensor product respects the two actions. -/
theorem condition_of_semilinear
    (hf : ∀ X : D, f ▷ X ≫ (𝔸.obj.2.β X).hom = (𝔸.obj.2.β X).hom ≫ X ◁ f)
    (hφ : ModObj.smul (M := 𝔸.obj.1) (X := M'.X) ≫ φ =
      𝔸.obj.1 ◁ φ ≫ f ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X))
    (hψ : ModObj.smul (M := 𝔸.obj.1) (X := N'.X) ≫ ψ =
      𝔸.obj.1 ◁ ψ ≫ f ▷ N.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := N.X)) :
    𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N := by
  have hn : (𝔸.obj.2.β M'.X).inv ≫ 𝔸.obj.1 ◁ φ = φ ▷ 𝔸.obj.1 ≫ (𝔸.obj.2.β M.X).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HalfBraiding.naturality _ φ
  have hc : (𝔸.obj.2.β M.X).inv ≫ f ▷ M.X = M.X ◁ f ≫ (𝔸.obj.2.β M.X).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hf M.X
  have hR : 𝔸.rightAct M' ≫ φ = (φ ⊗ₘ f) ≫ 𝔸.rightAct M := by
    rw [rightAct, rightAct, Category.assoc, hφ, reassoc_of% hn, reassoc_of% hc,
      MonoidalCategory.tensorHom_def, Category.assoc]
  have hL : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) = ((φ ⊗ₘ f) ⊗ₘ ψ) ≫ 𝔸.pairL M N := by
    change 𝔸.rightAct M' ▷ N'.X ≫ (φ ⊗ₘ ψ) = ((φ ⊗ₘ f) ⊗ₘ ψ) ≫ 𝔸.rightAct M ▷ N.X
    rw [← tensorHom_id, tensorHom_comp_tensorHom, hR, Category.id_comp, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.comp_id]
  have hψ' : ModObj.smul (M := 𝔸.obj.1) (X := N'.X) ≫ ψ =
      (f ⊗ₘ ψ) ≫ ModObj.smul (M := 𝔸.obj.1) (X := N.X) := by
    rw [hψ, tensorHom_def', Category.assoc]
  have hRr : 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) = ((φ ⊗ₘ f) ⊗ₘ ψ) ≫ 𝔸.pairR M N := by
    change ((α_ M'.X 𝔸.obj.1 N'.X).hom ≫ M'.X ◁ ModObj.smul (M := 𝔸.obj.1) (X := N'.X)) ≫
        (φ ⊗ₘ ψ) =
      ((φ ⊗ₘ f) ⊗ₘ ψ) ≫ (α_ M.X 𝔸.obj.1 N.X).hom ≫
        M.X ◁ ModObj.smul (M := 𝔸.obj.1) (X := N.X)
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hψ',
      associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [← Category.assoc, hL, ← Category.assoc (𝔸.pairR M' N'), hRr, Category.assoc,
    Category.assoc, t.condition]

variable (hs : ∀ M N : Mod D 𝔸.obj.1, IsSplitEpi (t.mu M N))

include hs in
/-- The map induced by `φ` and `ψ` is semilinear for `f` as soon as `φ` is: `A` acts on a
relative tensor product through its first factor. -/
theorem smul_tensorDesc
    (hφ : ModObj.smul (M := 𝔸.obj.1) (X := M'.X) ≫ φ =
      𝔸.obj.1 ◁ φ ≫ f ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X))
    (h : 𝔸.pairL M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N = 𝔸.pairR M' N' ≫ (φ ⊗ₘ ψ) ≫ t.mu M N) :
    ModObj.smul (M := 𝔸.obj.1) (X := (M' ⊗ N').X) ≫ t.tensorDesc φ ψ h =
      𝔸.obj.1 ◁ t.tensorDesc φ ψ h ≫ f ▷ (M ⊗ N).X ≫
        ModObj.smul (M := 𝔸.obj.1) (X := (M ⊗ N).X) := by
  have := hs M' N'
  have := isSplitEpi_whiskerLeft (t.mu M' N') 𝔸.obj.1
  have h1 := t.smul_μ M' N'
  have h2 := t.smul_μ M N
  have e₁ : ModObj.smul (M := 𝔸.obj.1) (X := M'.X) ▷ N'.X ≫ (φ ⊗ₘ ψ) =
      ((𝔸.obj.1 ◁ φ) ⊗ₘ ψ) ≫ (f ▷ M.X) ▷ N.X ≫
        ModObj.smul (M := 𝔸.obj.1) (X := M.X) ▷ N.X := by
    rw [← comp_whiskerRight, ← tensorHom_id (ModObj.smul (M := 𝔸.obj.1) (X := M'.X)) N'.X,
      ← tensorHom_id (f ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)) N.X,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hφ]
  have e₂ : (α_ 𝔸.obj.1 M'.X N'.X).inv ≫ ((𝔸.obj.1 ◁ φ) ⊗ₘ ψ) =
      𝔸.obj.1 ◁ (φ ⊗ₘ ψ) ≫ (α_ 𝔸.obj.1 M.X N.X).inv := by
    rw [← id_tensorHom, ← id_tensorHom, associator_inv_naturality]
  rw [← cancel_epi (𝔸.obj.1 ◁ t.mu M' N'), reassoc_of% h1, mu_tensorDesc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, mu_tensorDesc,
    MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, h2, reassoc_of% e₁,
    reassoc_of% e₂, associator_inv_naturality_left_assoc]

end Semilinear

end CategoryTheory.CentralCommAlgebra.TargetData
