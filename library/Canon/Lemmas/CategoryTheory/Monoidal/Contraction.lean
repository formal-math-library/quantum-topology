import Canon.Lemmas.CategoryTheory.Monoidal.UniversalCounit

/-!
# Contractions of maps along monoidal functors

Let `F` be a monoidal functor. A map `M ⟶ N ⊗ X` and a map from `F X` to the unit give a map
`F M ⟶ F N`.

## Main definitions and results

* `CategoryTheory.MonoidalCategory.contract`: this map, with
  `CategoryTheory.MonoidalCategory.contract_comp` for composites of functors.
* `CategoryTheory.Adjunction.bijective_contract`: the projection formula.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* E] [MonoidalCategory E] (F : C ⥤ D) [F.Monoidal] {M N X X' : C}

namespace MonoidalCategory

/-- The map `F M ⟶ F N` given by a map `M ⟶ N ⊗ X` and a map from `F X` to the unit. -/
def contract (κ : F.obj X ⟶ 𝟙_ D) (e : M ⟶ N ⊗ X) : F.obj M ⟶ F.obj N :=
  F.map e ≫ δ F N X ≫ F.obj N ◁ κ ≫ (ρ_ _).hom

/-- Maps of the second factor. -/
theorem contract_comp_whiskerLeft (κ : F.obj X' ⟶ 𝟙_ D) (e : M ⟶ N ⊗ X) (φ : X ⟶ X') :
    contract F κ (e ≫ N ◁ φ) = contract F (F.map φ ≫ κ) e := by
  simp [contract]

/-- **Contractions along composites** of monoidal functors. -/
theorem contract_comp {G : D ⥤ E} [G.Monoidal] {H : C ⥤ E} [H.Monoidal] (β : F ⋙ G ≅ H)
    [NatTrans.IsMonoidal β.hom] (κ : F.obj X ⟶ 𝟙_ D) (e : M ⟶ N ⊗ X) :
    contract H (β.inv.app X ≫ G.map κ ≫ η G) e =
      β.inv.app M ≫ G.map (contract F κ e) ≫ β.hom.app N := by
  have h : δ H N X ≫ (β.inv.app N ⊗ₘ β.inv.app X) =
      β.inv.app (N ⊗ X) ≫ G.map (δ F N X) ≫ δ G (F.obj N) (F.obj X) := by
    rw [← cancel_epi (μ H N X), Functor.Monoidal.μ_δ_assoc, NatTrans.IsMonoidal.tensor_assoc]
    simp
  have h' := β.inv.naturality e
  dsimp only [Functor.comp_map] at h'
  have h₁ : H.obj N ◁ (β.inv.app X ≫ G.map κ ≫ η G) ≫ (ρ_ _).hom ≫ β.inv.app N =
      (β.inv.app N ⊗ₘ β.inv.app X) ≫ G.obj (F.obj N) ◁ (G.map κ ≫ η G) ≫ (ρ_ _).hom := by
    rw [← rightUnitor_naturality, tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, whisker_exchange_assoc]
    rfl
  have h₂ : δ G (F.obj N) (F.obj X) ≫ G.obj (F.obj N) ◁ (G.map κ ≫ η G) ≫ (ρ_ _).hom =
      G.map (F.obj N ◁ κ ≫ (ρ_ _).hom) := by
    rw [G.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor]
    simp
  rw [← cancel_mono (β.inv.app N), contract, Category.assoc, Category.assoc, Category.assoc, h₁,
    reassoc_of% h, reassoc_of% h', h₂, contract]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj,
    Category.comp_id]

end MonoidalCategory

variable {F} in
/-- **The projection formula for contractions.** -/
theorem Adjunction.bijective_contract {Γ : D ⥤ C} (adj : F ⊣ Γ) (N : C)
    [IsIso (adj.projectionMap N (𝟙_ D))] (κ : F.obj X ⟶ 𝟙_ D) [IsIso (adj.homEquiv _ _ κ)] :
    Function.Bijective (contract F κ : (M ⟶ N ⊗ X) → (F.obj M ⟶ F.obj N)) := by
  have key : (contract F κ : (M ⟶ N ⊗ X) → (F.obj M ⟶ F.obj N)) = fun e =>
      (adj.homEquiv _ _).symm (e ≫ N ◁ adj.homEquiv _ _ κ ≫ adj.projectionMap N (𝟙_ D)) ≫
        (ρ_ _).hom := by
    funext e
    have h' : F.map (adj.homEquiv _ _ κ) ≫ adj.counit.app (𝟙_ D) = κ :=
      (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply κ)
    rw [← Category.assoc e, adj.homEquiv_symm_comp_projectionMap, F.map_comp, Category.assoc,
      Category.assoc, Category.assoc, ← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h']
    rfl
  rw [key]
  exact (ρ_ (F.obj N)).homToEquiv.bijective.comp ((adj.homEquiv _ _).symm.bijective.comp
    (asIso (N ◁ adj.homEquiv _ _ κ ≫ adj.projectionMap N (𝟙_ D))).homToEquiv.bijective)

section Comparison

variable {A B : Type*} [Category* A] [Category* B] {s : A ⥤ C} {t : B ⥤ D} [t.Full] {g : A ⥤ B}
  {F : C ⥤ D} [F.Monoidal] (ψ : g ⋙ t ≅ s ⋙ F) {O : B} (u : t.obj O ≅ 𝟙_ D) {M N X X' : A}

/-- Contractions of maps of the images under a functor to a monoidal category. -/
def contractAlong (κ : g.obj X ⟶ O) (e : s.obj M ⟶ s.obj N ⊗ s.obj X) : g.obj M ⟶ g.obj N :=
  t.preimage (ψ.hom.app M ≫ contract F (ψ.inv.app X ≫ t.map κ ≫ u.hom) e ≫ ψ.inv.app N)

theorem map_contractAlong (κ : g.obj X ⟶ O) (e : s.obj M ⟶ s.obj N ⊗ s.obj X) :
    t.map (contractAlong ψ u κ e) =
      ψ.hom.app M ≫ contract F (ψ.inv.app X ≫ t.map κ ≫ u.hom) e ≫ ψ.inv.app N :=
  t.map_preimage _

/-- Maps of the second factor. -/
theorem contractAlong_comp_whiskerLeft [t.Faithful] (κ : g.obj X' ⟶ O)
    (e : s.obj M ⟶ s.obj N ⊗ s.obj X) (φ : X ⟶ X') :
    contractAlong ψ u κ (e ≫ s.obj N ◁ s.map φ) = contractAlong ψ u (g.map φ ≫ κ) e := by
  have h := ψ.inv.naturality φ
  dsimp only [Functor.comp_map] at h
  refine t.map_injective ?_
  rw [map_contractAlong, map_contractAlong, contract_comp_whiskerLeft, reassoc_of% h, t.map_comp,
    Category.assoc]

/-- Contractions as a linear map. -/
def contractLinear (R : Type*) [Semiring R] [Preadditive B] [Linear R B] [Preadditive C] [Linear R C]
    [Preadditive D] [Linear R D] [t.Faithful] [t.Additive] [t.Linear R] [F.Additive] [F.Linear R]
    (κ : g.obj X ⟶ O) : (s.obj M ⟶ s.obj N ⊗ s.obj X) →ₗ[R] (g.obj M ⟶ g.obj N) where
  toFun := contractAlong ψ u κ
  map_add' e e' := t.map_injective (by simp [map_contractAlong, contract])
  map_smul' r e := t.map_injective (by simp [map_contractAlong, contract])

/-- **Contractions** are a bijection if the map from the pullback is couniversal. -/
theorem bijective_contractAlong [s.IsEquivalence] [t.IsEquivalence] {Γ : D ⥤ C} (adj : F ⊣ Γ)
    [IsIso (adj.projectionMap (s.obj N) (𝟙_ D))] {κ : g.obj X ⟶ O}
    (h : ∀ M, Function.Bijective fun f : M ⟶ X => g.map f ≫ κ) :
    Function.Bijective (contractAlong ψ u κ : (s.obj M ⟶ s.obj N ⊗ s.obj X) → _) := by
  have := adj.isLeftAdjoint
  have : (g ⋙ t).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso ψ.symm
  have : g.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso (F := (g ⋙ t) ⋙ t.inv)
    (Functor.associator g t t.inv ≪≫
      Functor.isoWhiskerLeft g t.asEquivalence.unitIso.symm ≪≫ g.rightUnitor)
  have h₁ := Adjunction.isIso_homEquiv_transport (Adjunction.ofIsLeftAdjoint g) adj s t ψ κ
    ((Adjunction.isIso_homEquiv_iff_bijective _ κ).2 h)
  have : IsIso (adj.homEquiv _ _ (ψ.inv.app X ≫ t.map κ ≫ u.hom)) := by
    rw [← Category.assoc, adj.homEquiv_naturality_right]
    infer_instance
  exact (Functor.FullyFaithful.ofFullyFaithful t).homEquiv.symm.bijective.comp
    (((ψ.app N).symm.homToEquiv.trans (ψ.app M).symm.homFromEquiv).bijective.comp
      (adj.bijective_contract (s.obj N) _))

variable {B' : Type*} [Category* B'] {t' : B' ⥤ E} [t'.Full] [t'.Faithful] {h : B ⥤ B'} {G : D ⥤ E}
  [G.Monoidal] {θ : h ⋙ t' ≅ t ⋙ G} {g' : A ⥤ B'} {F' : C ⥤ E} [F'.Monoidal]
  {ψ' : g' ⋙ t' ≅ s ⋙ F'} {α : g ⋙ h ≅ g'} {β : F ⋙ G ≅ F'} [NatTrans.IsMonoidal β.hom] {O' : B'}
  {v : h.obj O ≅ O'} {u' : t'.obj O' ≅ 𝟙_ E}

/-- **Contractions along composites.** -/
theorem contractAlong_comp (hψ : ∀ K, t'.map (α.hom.app K) ≫ ψ'.hom.app K =
      θ.hom.app (g.obj K) ≫ G.map (ψ.hom.app K) ≫ β.hom.app (s.obj K))
    (hu : t'.map v.hom ≫ u'.hom = θ.hom.app O ≫ G.map u.hom ≫ η G) (κ : g.obj X ⟶ O)
    (e : s.obj M ⟶ s.obj N ⊗ s.obj X) :
    contractAlong ψ' u' (α.inv.app X ≫ h.map κ ≫ v.hom) e =
      α.inv.app M ≫ h.map (contractAlong ψ u κ e) ≫ α.hom.app N := by
  have h₁ (K) : ψ'.hom.app K ≫ β.inv.app (s.obj K) =
      t'.map (α.inv.app K) ≫ θ.hom.app (g.obj K) ≫ G.map (ψ.hom.app K) := by
    rw [← cancel_epi (t'.map (α.hom.app K)), reassoc_of% hψ K, ← t'.map_comp_assoc]
    simp
  have h₂ (K) : β.hom.app (s.obj K) ≫ ψ'.inv.app K =
      G.map (ψ.inv.app K) ≫ θ.inv.app (g.obj K) ≫ t'.map (α.hom.app K) := by
    rw [← cancel_epi (θ.hom.app (g.obj K) ≫ G.map (ψ.hom.app K)), Category.assoc,
      ← reassoc_of% hψ K, Category.assoc, ← G.map_comp_assoc]
    simp
  have h₃ : ψ'.inv.app X ≫ t'.map (α.inv.app X ≫ h.map κ ≫ v.hom) ≫ u'.hom =
      β.inv.app (s.obj X) ≫ G.map (ψ.inv.app X ≫ t.map κ ≫ u.hom) ≫ η G := by
    have h₅ := θ.hom.naturality κ
    dsimp only [Functor.comp_map] at h₅
    rw [← cancel_epi (ψ'.hom.app X), reassoc_of% h₁, ← G.map_comp_assoc]
    simp [reassoc_of% h₅, hu]
  have h₄ := θ.hom.naturality (contractAlong ψ u κ e)
  rw [Functor.comp_map, Functor.comp_map, map_contractAlong, G.map_comp, G.map_comp] at h₄
  refine t'.map_injective ?_
  rw [map_contractAlong, h₃, contract_comp]
  simp only [Category.assoc, h₂, reassoc_of% h₁, Functor.map_comp]
  rw [← reassoc_of% h₄, Iso.hom_inv_id_app_assoc]

end Comparison

end CategoryTheory
