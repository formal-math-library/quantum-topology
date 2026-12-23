import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeRelativeTensor

noncomputable section

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory CategoryTheory.Limits

namespace CategoryTheory

section Retract

variable {C : Type u₁} [Category.{v₁} C]

/-- A retract of a split coequalizer diagram is a split coequalizer. -/
def isSplitCoequalizerOfRetract {X Y Z X' Y' Z' : C} {f g : X ⟶ Y} {π : Y ⟶ Z}
    {f' g' : X' ⟶ Y'} {π' : Y' ⟶ Z'} (h : IsSplitCoequalizer f' g' π') (iX : X ⟶ X')
    (rX : X' ⟶ X) (iY : Y ⟶ Y') (rY : Y' ⟶ Y) (iZ : Z ⟶ Z') (rZ : Z' ⟶ Z)
    (hY : iY ≫ rY = 𝟙 Y) (hZ : iZ ≫ rZ = 𝟙 Z) (hf : f ≫ iY = iX ≫ f') (hg : g ≫ iY = iX ≫ g')
    (hf' : rX ≫ f = f' ≫ rY) (hg' : rX ≫ g = g' ≫ rY) (hπ : π ≫ iZ = iY ≫ π')
    (hπ' : rY ≫ π = π' ≫ rZ) : IsSplitCoequalizer f g π where
  rightSection := iZ ≫ h.rightSection ≫ rY
  leftSection := iY ≫ h.leftSection ≫ rX
  condition := by
    rw [← Category.id_comp π, ← hY, Category.assoc, hπ', reassoc_of% hf, reassoc_of% hg,
      reassoc_of% h.condition]
  rightSection_π := by
    rw [Category.assoc, Category.assoc, hπ', reassoc_of% h.rightSection_π, hZ]
  leftSection_bottom := by
    rw [Category.assoc, Category.assoc, hg', reassoc_of% h.leftSection_bottom, hY]
  leftSection_top := by
    rw [Category.assoc, Category.assoc, hf', reassoc_of% h.leftSection_top, reassoc_of% hπ]

end Retract

namespace FiberComparison

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {A : D} [MonObj A]
  {F : Type u₂} [Category.{v₂} F] [MonoidalCategory F] [MonoidalCategory (Mod D A)]
  (Φ : F ⥤ Mod D A)

/-- A module `M` as a retract `M ⟶ Φ X ⟶ M` of the image of an object of `F`. -/
structure Retraction (M : Mod D A) where
  /-- The object of `F`. -/
  X : F
  /-- The section `M ⟶ Φ X`. -/
  j : M ⟶ Φ.obj X
  /-- The retraction `Φ X ⟶ M`. -/
  s : Φ.obj X ⟶ M
  /-- `M` is a retract of `Φ X`. -/
  js : j ≫ s = 𝟙 M

omit [MonoidalCategory F] [MonoidalCategory (Mod D A)] in
variable {Φ} in
/-- The retraction on underlying objects. -/
theorem Retraction.js_hom {M : Mod D A} (r : Retraction Φ M) : r.j.hom ≫ r.s.hom = 𝟙 M.X :=
  congrArg Mod.Hom.hom r.js

/-- `s ⊗ s'` is a split epimorphism when `s`, `s'` are. -/
theorem isSplitEpi_tensorHom {X Y X' Y' : D} (s : X ⟶ Y) (j : Y ⟶ X) (h : j ≫ s = 𝟙 Y)
    (s' : X' ⟶ Y') (j' : Y' ⟶ X') (h' : j' ≫ s' = 𝟙 Y') : IsSplitEpi (s ⊗ₘ s') :=
  ⟨⟨j ⊗ₘ j', by rw [tensorHom_comp_tensorHom, h, h', id_tensorHom_id]⟩⟩

variable [Φ.Monoidal] (R : ∀ M : Mod D A, Retraction Φ M)
  (ν : ∀ X Y : F, (Φ.obj X).X ⊗ (Φ.obj Y).X ⟶ (Φ.obj (X ⊗ Y)).X)

/-- The comparison map `M ⊗ N ⟶ Φ X ⊗ Φ Y ⟶ Φ (X ⊗ Y) ≅ Φ X ⊗ Φ Y ⟶ M ⊗ N`. -/
def mu (M N : Mod D A) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  ((R M).j.hom ⊗ₘ (R N).j.hom) ≫ ν (R M).X (R N).X ≫
    (Functor.OplaxMonoidal.δ Φ (R M).X (R N).X ≫ ((R M).s ⊗ₘ (R N).s)).hom

variable {Φ R ν} [Φ.Full]
  (hν : ∀ {X X' Y Y' : F} (g : X ⟶ X') (h : Y ⟶ Y'),
    ((Φ.map g).hom ⊗ₘ (Φ.map h).hom) ≫ ν X' Y' = ν X Y ≫ (Φ.map (g ⊗ₘ h)).hom)
include hν

/-- KEY: for maps of modules `a : Φ X ⟶ M`, `b : Φ Y ⟶ N`,
`(a ⊗ b) ≫ mu M N = ν X Y ≫ (δ ≫ (a ⊗ b))`. -/
theorem key {X Y : F} {M N : Mod D A} (a : Φ.obj X ⟶ M) (b : Φ.obj Y ⟶ N) :
    (a.hom ⊗ₘ b.hom) ≫ mu Φ R ν M N =
      ν X Y ≫ (Functor.OplaxMonoidal.δ Φ X Y ≫ (a ⊗ₘ b)).hom := by
  obtain ⟨g, hg⟩ := Φ.map_surjective (a ≫ (R M).j)
  obtain ⟨h, hh⟩ := Φ.map_surjective (b ≫ (R N).j)
  have e1 : (a.hom ⊗ₘ b.hom) ≫ ((R M).j.hom ⊗ₘ (R N).j.hom) =
      (Φ.map g).hom ⊗ₘ (Φ.map h).hom := by
    rw [tensorHom_comp_tensorHom, hg, hh]
    rfl
  have e2 : Φ.map (g ⊗ₘ h) ≫ Functor.OplaxMonoidal.δ Φ _ _ ≫ ((R M).s ⊗ₘ (R N).s) =
      Functor.OplaxMonoidal.δ Φ X Y ≫ (a ⊗ₘ b) := by
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, hg, hh,
      Category.assoc, Category.assoc, (R M).js, (R N).js, Category.comp_id, Category.comp_id]
  rw [mu, reassoc_of% e1, reassoc_of% (hν g h), ← e2]
  rfl

/-- The comparison map is natural in both modules. -/
theorem mu_natural {M M' N N' : Mod D A} (f : M ⟶ M') (g : N ⟶ N') :
    (f.hom ⊗ₘ g.hom) ≫ mu Φ R ν M' N' = mu Φ R ν M N ≫ (f ⊗ₘ g).hom := by
  have := isSplitEpi_tensorHom (R M).s.hom (R M).j.hom (R M).js_hom (R N).s.hom (R N).j.hom
    (R N).js_hom
  rw [← cancel_epi ((R M).s.hom ⊗ₘ (R N).s.hom)]
  calc ((R M).s.hom ⊗ₘ (R N).s.hom) ≫ (f.hom ⊗ₘ g.hom) ≫ mu Φ R ν M' N' =
        (((R M).s ≫ f).hom ⊗ₘ ((R N).s ≫ g).hom) ≫ mu Φ R ν M' N' := by
          rw [← Category.assoc, tensorHom_comp_tensorHom]
          rfl
    _ = ν _ _ ≫ (Functor.OplaxMonoidal.δ Φ _ _ ≫ (((R M).s ≫ f) ⊗ₘ ((R N).s ≫ g))).hom :=
          key hν _ _
    _ = ν _ _ ≫ (Functor.OplaxMonoidal.δ Φ _ _ ≫ ((R M).s ⊗ₘ (R N).s)).hom ≫ (f ⊗ₘ g).hom := by
          rw [← tensorHom_comp_tensorHom, ← Category.assoc (Functor.OplaxMonoidal.δ Φ _ _)]
          rfl
    _ = ((R M).s.hom ⊗ₘ (R N).s.hom) ≫ mu Φ R ν M N ≫ (f ⊗ₘ g).hom := by
          rw [reassoc_of% (key hν (R M).s (R N).s)]

/-- On the image of `Φ` with the identity maps, the comparison map is `ν ≫ δ`. -/
theorem mu_obj (X Y : F) :
    mu Φ R ν (Φ.obj X) (Φ.obj Y) = ν X Y ≫ (Functor.OplaxMonoidal.δ Φ X Y).hom := by
  have h := key (R := R) hν (𝟙 (Φ.obj X)) (𝟙 (Φ.obj Y))
  rw [id_tensorHom_id, Category.comp_id, Mod.id_hom', Mod.id_hom', id_tensorHom_id,
    Category.id_comp] at h
  exact h

/-- Lax associativity of the comparison map, from that of `ν`. -/
theorem mu_assoc
    (hα : ∀ X₁ X₂ X₃ : F, ν X₁ X₂ ▷ (Φ.obj X₃).X ≫ ν (X₁ ⊗ X₂) X₃ ≫
      (Φ.map (α_ X₁ X₂ X₃).hom).hom =
        (α_ _ _ _).hom ≫ (Φ.obj X₁).X ◁ ν X₂ X₃ ≫ ν X₁ (X₂ ⊗ X₃))
    (M₁ M₂ M₃ : Mod D A) :
    mu Φ R ν M₁ M₂ ▷ M₃.X ≫ mu Φ R ν (M₁ ⊗ M₂) M₃ ≫ (α_ M₁ M₂ M₃).hom.hom =
      (α_ M₁.X M₂.X M₃.X).hom ≫ M₁.X ◁ mu Φ R ν M₂ M₃ ≫ mu Φ R ν M₁ (M₂ ⊗ M₃) := by
  let s₁ := (R M₁).s
  let s₂ := (R M₂).s
  let s₃ := (R M₃).s
  let c₁₂ := Functor.OplaxMonoidal.δ Φ (R M₁).X (R M₂).X ≫ (s₁ ⊗ₘ s₂)
  let c₂₃ := Functor.OplaxMonoidal.δ Φ (R M₂).X (R M₃).X ≫ (s₂ ⊗ₘ s₃)
  have k₁₂ : (s₁.hom ⊗ₘ s₂.hom) ≫ mu Φ R ν M₁ M₂ = ν _ _ ≫ c₁₂.hom := key hν s₁ s₂
  have k₂₃ : (s₂.hom ⊗ₘ s₃.hom) ≫ mu Φ R ν M₂ M₃ = ν _ _ ≫ c₂₃.hom := key hν s₂ s₃
  have kL := key (R := R) hν c₁₂ s₃
  have kR := key (R := R) hν s₁ c₂₃
  have t1 : c₁₂ ⊗ₘ s₃ = Functor.OplaxMonoidal.δ Φ (R M₁).X (R M₂).X ▷ Φ.obj (R M₃).X ≫
      ((s₁ ⊗ₘ s₂) ⊗ₘ s₃) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have t2 : s₁ ⊗ₘ c₂₃ = Φ.obj (R M₁).X ◁ Functor.OplaxMonoidal.δ Φ (R M₂).X (R M₃).X ≫
      (s₁ ⊗ₘ (s₂ ⊗ₘ s₃)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hE : (Functor.OplaxMonoidal.δ Φ _ _ ≫ (c₁₂ ⊗ₘ s₃)) ≫ (α_ M₁ M₂ M₃).hom =
      Φ.map (α_ (R M₁).X (R M₂).X (R M₃).X).hom ≫ Functor.OplaxMonoidal.δ Φ _ _ ≫
        (s₁ ⊗ₘ c₂₃) := by
    rw [t1, t2]
    simp only [Category.assoc]
    rw [associator_naturality, Functor.OplaxMonoidal.associativity_assoc]
  have hE' := congrArg Mod.Hom.hom hE
  have := isSplitEpi_tensorHom (s₁.hom ⊗ₘ s₂.hom) ((R M₁).j.hom ⊗ₘ (R M₂).j.hom)
    (by rw [tensorHom_comp_tensorHom, (R M₁).js_hom, (R M₂).js_hom, id_tensorHom_id])
    s₃.hom (R M₃).j.hom (R M₃).js_hom
  rw [← cancel_epi ((s₁.hom ⊗ₘ s₂.hom) ⊗ₘ s₃.hom)]
  calc ((s₁.hom ⊗ₘ s₂.hom) ⊗ₘ s₃.hom) ≫ mu Φ R ν M₁ M₂ ▷ M₃.X ≫ mu Φ R ν (M₁ ⊗ M₂) M₃ ≫
        (α_ M₁ M₂ M₃).hom.hom =
        (((s₁.hom ⊗ₘ s₂.hom) ≫ mu Φ R ν M₁ M₂) ⊗ₘ s₃.hom) ≫ mu Φ R ν (M₁ ⊗ M₂) M₃ ≫
          (α_ M₁ M₂ M₃).hom.hom := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ν _ _ ▷ _ ≫ (c₁₂.hom ⊗ₘ s₃.hom) ≫ mu Φ R ν (M₁ ⊗ M₂) M₃ ≫ (α_ M₁ M₂ M₃).hom.hom := by
          rw [k₁₂, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = ν _ _ ▷ _ ≫ ν _ _ ≫ ((Functor.OplaxMonoidal.δ Φ _ _ ≫ (c₁₂ ⊗ₘ s₃)) ≫
          (α_ M₁ M₂ M₃).hom).hom := by
          rw [reassoc_of% kL]
          rfl
    _ = (ν _ _ ▷ _ ≫ ν _ _ ≫ (Φ.map (α_ (R M₁).X (R M₂).X (R M₃).X).hom).hom) ≫
          (Functor.OplaxMonoidal.δ Φ _ _ ≫ (s₁ ⊗ₘ c₂₃)).hom := by
          rw [hE']
          simp only [Category.assoc]
          rfl
    _ = (α_ _ _ _).hom ≫ _ ◁ ν _ _ ≫ (s₁.hom ⊗ₘ c₂₃.hom) ≫ mu Φ R ν M₁ (M₂ ⊗ M₃) := by
          rw [hα, kR]
          simp only [Category.assoc]
    _ = (α_ _ _ _).hom ≫ (s₁.hom ⊗ₘ ((s₂.hom ⊗ₘ s₃.hom) ≫ mu Φ R ν M₂ M₃)) ≫
          mu Φ R ν M₁ (M₂ ⊗ M₃) := by
          rw [k₂₃, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = ((s₁.hom ⊗ₘ s₂.hom) ⊗ₘ s₃.hom) ≫ (α_ M₁.X M₂.X M₃.X).hom ≫ M₁.X ◁ mu Φ R ν M₂ M₃ ≫
          mu Φ R ν M₁ (M₂ ⊗ M₃) := by
          rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.comp_id]

variable (u : 𝟙_ D ⟶ (Φ.obj (𝟙_ F)).X)

/-- Left unitality of the comparison map, with `ε = u ≫ η`. -/
theorem mu_left_unitality
    (hl : ∀ X : F, u ▷ (Φ.obj X).X ≫ ν (𝟙_ F) X ≫ (Φ.map (λ_ X).hom).hom = (λ_ _).hom)
    (M : Mod D A) :
    (λ_ M.X).hom = (u ≫ (Functor.OplaxMonoidal.η Φ).hom) ▷ M.X ≫ mu Φ R ν (𝟙_ _) M ≫
      (λ_ M).hom.hom := by
  have hE : Functor.OplaxMonoidal.δ Φ (𝟙_ F) (R M).X ≫ (Functor.OplaxMonoidal.η Φ ⊗ₘ (R M).s) ≫
      (λ_ M).hom = Φ.map (λ_ (R M).X).hom ≫ (R M).s := by
    rw [MonoidalCategory.tensorHom_def (Functor.OplaxMonoidal.η Φ) (R M).s, Category.assoc,
      leftUnitor_naturality,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]
  have hE' := congrArg Mod.Hom.hom hE
  have k := key (R := R) hν (Functor.OplaxMonoidal.η Φ) (R M).s
  have : Epi (𝟙_ D ◁ (R M).s.hom) :=
    ⟨fun _ _ h => by
      have h' := congrArg (fun t => 𝟙_ D ◁ (R M).j.hom ≫ t) h
      simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, (R M).js_hom,
        MonoidalCategory.whiskerLeft_id, Category.id_comp] at h'
      exact h'⟩
  rw [← cancel_epi (𝟙_ D ◁ (R M).s.hom)]
  calc 𝟙_ D ◁ (R M).s.hom ≫ (λ_ M.X).hom = (λ_ _).hom ≫ (R M).s.hom :=
        leftUnitor_naturality _
    _ = u ▷ _ ≫ ν _ _ ≫ (Φ.map (λ_ (R M).X).hom ≫ (R M).s).hom := by
          rw [← hl (R M).X]
          simp only [Category.assoc, Mod.comp_hom']
    _ = u ▷ _ ≫ ν _ _ ≫ (Functor.OplaxMonoidal.δ Φ (𝟙_ F) (R M).X ≫
          (Functor.OplaxMonoidal.η Φ ⊗ₘ (R M).s) ≫ (λ_ M).hom).hom := by rw [hE]
    _ = u ▷ _ ≫ ((Functor.OplaxMonoidal.η Φ).hom ⊗ₘ (R M).s.hom) ≫ mu Φ R ν (𝟙_ _) M ≫
          (λ_ M).hom.hom := by
          rw [reassoc_of% k]
          simp only [Category.assoc, Mod.comp_hom']
    _ = 𝟙_ D ◁ (R M).s.hom ≫ (u ≫ (Functor.OplaxMonoidal.η Φ).hom) ▷ M.X ≫
          mu Φ R ν (𝟙_ _) M ≫ (λ_ M).hom.hom := by
          simp only [tensorHom_def', comp_whiskerRight, Category.assoc]
          rw [whisker_exchange_assoc u (R M).s.hom]

/-- Right unitality of the comparison map, with `ε = u ≫ η`. -/
theorem mu_right_unitality
    (hr : ∀ X : F, (Φ.obj X).X ◁ u ≫ ν X (𝟙_ F) ≫ (Φ.map (ρ_ X).hom).hom = (ρ_ _).hom)
    (M : Mod D A) :
    (ρ_ M.X).hom = M.X ◁ (u ≫ (Functor.OplaxMonoidal.η Φ).hom) ≫ mu Φ R ν M (𝟙_ _) ≫
      (ρ_ M).hom.hom := by
  have hE : Functor.OplaxMonoidal.δ Φ (R M).X (𝟙_ F) ≫ ((R M).s ⊗ₘ Functor.OplaxMonoidal.η Φ) ≫
      (ρ_ M).hom = Φ.map (ρ_ (R M).X).hom ≫ (R M).s := by
    rw [tensorHom_def' (R M).s (Functor.OplaxMonoidal.η Φ), Category.assoc, rightUnitor_naturality,
      Functor.OplaxMonoidal.right_unitality_hom_assoc]
  have hE' := congrArg Mod.Hom.hom hE
  have k := key (R := R) hν (R M).s (Functor.OplaxMonoidal.η Φ)
  have : Epi ((R M).s.hom ▷ 𝟙_ D) :=
    ⟨fun _ _ h => by
      have h' := congrArg (fun t => (R M).j.hom ▷ 𝟙_ D ≫ t) h
      simp only [← Category.assoc, ← comp_whiskerRight, (R M).js_hom,
        MonoidalCategory.id_whiskerRight, Category.id_comp] at h'
      exact h'⟩
  rw [← cancel_epi ((R M).s.hom ▷ 𝟙_ D)]
  calc (R M).s.hom ▷ 𝟙_ D ≫ (ρ_ M.X).hom = (ρ_ _).hom ≫ (R M).s.hom :=
        rightUnitor_naturality _
    _ = _ ◁ u ≫ ν _ _ ≫ (Φ.map (ρ_ (R M).X).hom ≫ (R M).s).hom := by
          rw [← hr (R M).X]
          simp only [Category.assoc, Mod.comp_hom']
    _ = _ ◁ u ≫ ν _ _ ≫ (Functor.OplaxMonoidal.δ Φ (R M).X (𝟙_ F) ≫
          ((R M).s ⊗ₘ Functor.OplaxMonoidal.η Φ) ≫ (ρ_ M).hom).hom := by rw [hE]
    _ = _ ◁ u ≫ ((R M).s.hom ⊗ₘ (Functor.OplaxMonoidal.η Φ).hom) ≫ mu Φ R ν M (𝟙_ _) ≫
          (ρ_ M).hom.hom := by
          rw [reassoc_of% k]
          simp only [Category.assoc, Mod.comp_hom']
    _ = (R M).s.hom ▷ 𝟙_ D ≫ M.X ◁ (u ≫ (Functor.OplaxMonoidal.η Φ).hom) ≫
          mu Φ R ν M (𝟙_ _) ≫ (ρ_ M).hom.hom := by
          simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          rw [← whisker_exchange_assoc (R M).s.hom u]

omit [Φ.Full] in
variable (Φ) in
/-- The underlying isomorphism `Φ (X ⊗ Y) ≅ Φ X ⊗ Φ Y` of the strong monoidal `Φ`. -/
def deltaIso (X Y : F) : (Φ.obj (X ⊗ Y)).X ≅ (Φ.obj X ⊗ Φ.obj Y).X :=
  (Mod.forget A).mapIso (Functor.Monoidal.μIso Φ X Y).symm

/-- If `ν X Y` split-coequalizes a pair natural in maps of modules, then so does `mu M N`: the
diagram of `M`, `N` is a retract of that of `Φ X`, `Φ Y`. -/
def mu_isSplitCoequalizer (pL pR : ∀ M N : Mod D A, (M.X ⊗ A) ⊗ N.X ⟶ M.X ⊗ N.X)
    (hpL : ∀ {M M' N N' : Mod D A} (f : M ⟶ M') (g : N ⟶ N'),
      pL M N ≫ (f.hom ⊗ₘ g.hom) = ((f.hom ▷ A) ⊗ₘ g.hom) ≫ pL M' N')
    (hpR : ∀ {M M' N N' : Mod D A} (f : M ⟶ M') (g : N ⟶ N'),
      pR M N ≫ (f.hom ⊗ₘ g.hom) = ((f.hom ▷ A) ⊗ₘ g.hom) ≫ pR M' N')
    (hs : ∀ X Y : F, IsSplitCoequalizer (pL (Φ.obj X) (Φ.obj Y)) (pR (Φ.obj X) (Φ.obj Y)) (ν X Y))
    (M N : Mod D A) : IsSplitCoequalizer (pL M N) (pR M N) (mu Φ R ν M N) :=
  isSplitCoequalizerOfRetract ((hs (R M).X (R N).X).compIso (deltaIso Φ (R M).X (R N).X))
    (((R M).j.hom ▷ A) ⊗ₘ (R N).j.hom) (((R M).s.hom ▷ A) ⊗ₘ (R N).s.hom)
    ((R M).j.hom ⊗ₘ (R N).j.hom) ((R M).s.hom ⊗ₘ (R N).s.hom)
    ((R M).j ⊗ₘ (R N).j).hom ((R M).s ⊗ₘ (R N).s).hom
    (by rw [tensorHom_comp_tensorHom, (R M).js_hom, (R N).js_hom, id_tensorHom_id])
    (by rw [← Mod.comp_hom', tensorHom_comp_tensorHom, (R M).js, (R N).js, id_tensorHom_id]; rfl)
    (hpL _ _) (hpR _ _) (hpL _ _).symm (hpR _ _).symm
    (by rw [← mu_natural hν, mu_obj hν]; rfl)
    (by rw [key hν, Mod.comp_hom', Category.assoc]; rfl)

/-- `A` acts on `M ⊗ N` through `M`, given the same for `ν`. -/
theorem mu_smul
    (hsm : ∀ X Y : F, A ◁ ν X Y ≫ ModObj.smul (M := A) (X := (Φ.obj (X ⊗ Y)).X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := A) (X := (Φ.obj X).X) ▷ _ ≫ ν X Y)
    (M N : Mod D A) :
    A ◁ mu Φ R ν M N ≫ ModObj.smul (M := A) (X := (M ⊗ N).X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := A) (X := M.X) ▷ N.X ≫ mu Φ R ν M N := by
  let c := Functor.OplaxMonoidal.δ Φ (R M).X (R N).X ≫ ((R M).s ⊗ₘ (R N).s)
  have k : ((R M).s.hom ⊗ₘ (R N).s.hom) ≫ mu Φ R ν M N = ν _ _ ≫ c.hom := key hν _ _
  have hc : A ◁ c.hom ≫ ModObj.smul (M := A) (X := (M ⊗ N).X) =
      ModObj.smul (M := A) (X := (Φ.obj ((R M).X ⊗ (R N).X)).X) ≫ c.hom :=
    (IsModHom.smul_hom (A := A) (f := c.hom)).symm
  have hs : A ◁ (R M).s.hom ≫ ModObj.smul (M := A) (X := M.X) =
      ModObj.smul (M := A) (X := (Φ.obj (R M).X).X) ≫ (R M).s.hom :=
    (IsModHom.smul_hom (A := A) (f := (R M).s.hom)).symm
  have : IsSplitEpi (A ◁ ((R M).s.hom ⊗ₘ (R N).s.hom)) :=
    ⟨⟨A ◁ ((R M).j.hom ⊗ₘ (R N).j.hom), by
      rw [← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_tensorHom, (R M).js_hom,
        (R N).js_hom, id_tensorHom_id, MonoidalCategory.whiskerLeft_id]⟩⟩
  rw [← cancel_epi (A ◁ ((R M).s.hom ⊗ₘ (R N).s.hom))]
  calc A ◁ ((R M).s.hom ⊗ₘ (R N).s.hom) ≫ A ◁ mu Φ R ν M N ≫
        ModObj.smul (M := A) (X := (M ⊗ N).X) =
        A ◁ ν _ _ ≫ A ◁ c.hom ≫ ModObj.smul (M := A) (X := (M ⊗ N).X) := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, k, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (A ◁ ν _ _ ≫ ModObj.smul (M := A) (X := (Φ.obj ((R M).X ⊗ (R N).X)).X)) ≫ c.hom := by
          rw [hc, Category.assoc]
    _ = (α_ _ _ _).inv ≫ ModObj.smul (M := A) (X := (Φ.obj (R M).X).X) ▷ _ ≫
          ((R M).s.hom ⊗ₘ (R N).s.hom) ≫ mu Φ R ν M N := by
          rw [hsm, k]
          simp only [Category.assoc]
    _ = (α_ _ _ _).inv ≫ ((A ◁ (R M).s.hom ≫ ModObj.smul (M := A) (X := M.X)) ⊗ₘ (R N).s.hom) ≫
          mu Φ R ν M N := by
          rw [hs, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = A ◁ ((R M).s.hom ⊗ₘ (R N).s.hom) ≫ (α_ _ _ _).inv ≫
          ModObj.smul (M := A) (X := M.X) ▷ N.X ≫ mu Φ R ν M N := by
          rw [← id_tensorHom A ((R M).s.hom ⊗ₘ (R N).s.hom), associator_inv_naturality_assoc,
            ← tensorHom_id (ModObj.smul (M := A) (X := M.X)) N.X, tensorHom_comp_tensorHom_assoc,
            id_tensorHom A (R M).s.hom, Category.comp_id]

end FiberComparison

end CategoryTheory
