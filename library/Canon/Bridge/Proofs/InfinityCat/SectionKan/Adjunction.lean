import Canon.Bridge.Proofs.InfinityCat.KanExtensions.SectionAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Adjunction

/-!
# Adjunctions from enough relatively initial vertices

If every vertex of `A` has a preimage under `ρ : M ⟶ A` that is initial over `ρ`, then these
preimages extend to a section of `ρ` with a counit.  If also `j : M ⟶ B` has a section `r` with a
transformation from the identity to `j ≫ r` that is constant under `j` and at `r`, the section
followed by `j` is left adjoint to `r ≫ ρ`.  For simplicial sets of sections this turns relative
Kan extensions into left adjoints of restriction maps (Lurie, *Higher topos theory*, Proposition
4.3.2.17).

## Main results

* `InfinityCat.SectionKan.exists_section_of_initial`, `InfinityCat.SectionKan.exists_initial_section`, `InfinityCat.SectionKan.exists_counit_of_section`
* `InfinityCat.SectionKan.nonempty_adjunction_of_initial_section`
* `InfinityCat.SectionKan.exists_adjunction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HomologyTheories InfinityCat.KanExtensions

namespace InfinityCat.SectionKan

/-- A section by relatively initial vertices has a counit. -/
theorem exists_counit_of_section {A M : SSet.{u}} [Quasicategory A] [Quasicategory M] (ρ : M ⟶ A)
    (L : A ⟶ M) (hL : L ≫ ρ = 𝟙 A) (hLi : ∀ a : A _⦋0⦌, IsInitialOver ρ (L.app _ a)) :
    ∃ (ε : M ⊗ Δ[1] ⟶ M) (_ : ι₀ ≫ ε = ρ ≫ L) (_ : ι₁ ≫ ε = 𝟙 M)
      (Lε₀ : ι₀ ≫ L ▷ Δ[1] ≫ ε = L) (Lε₁ : ι₁ ≫ L ▷ Δ[1] ≫ ε = L),
      ε ≫ ρ = fst _ _ ≫ ρ ∧ cylinderHom (L ▷ Δ[1] ≫ ε) Lε₀ Lε₁ = 𝟙 _ := by
  obtain ⟨Φ, hΦ, hΦρ⟩ := exists_cylinder_of_isInitialOver (π := ρ) ![ρ ≫ L, 𝟙 M]
    (snd _ _ ≫ ρ) (fun ε ↦ by
      fin_cases ε
      · exact (lift_snd_assoc _ _ _).trans ((Category.id_comp ρ).trans
          (((Category.assoc ρ L ρ).trans (by rw [hL, Category.comp_id])).symm))
      · exact lift_snd_assoc _ _ _)
    (fun k ↦ hLi _)
  have hΦ₀ : endIncl 0 M ≫ Φ = ρ ≫ L := hΦ 0
  have hΦ₁ : endIncl 1 M ≫ Φ = 𝟙 M := hΦ 1
  let ε : M ⊗ Δ[1] ⟶ M := intervalSwap M ≫ Φ
  have ε₀ : ι₀ ≫ ε = ρ ≫ L := hΦ₀
  have ε₁ : ι₁ ≫ ε = 𝟙 M := hΦ₁
  have hερ : ε ≫ ρ = fst _ _ ≫ ρ := by rw [Category.assoc, hΦρ, lift_snd_assoc]
  have Lε₀ : ι₀ ≫ L ▷ Δ[1] ≫ ε = L := by rw [ι₀_comp_assoc, ε₀, reassoc_of% hL]
  have Lε₁ : ι₁ ≫ L ▷ Δ[1] ≫ ε = L := by rw [ι₁_comp_assoc, ε₁, Category.comp_id]
  refine ⟨ε, ε₀, ε₁, Lε₀, Lε₁, hερ, ?_⟩
  let K : Δ[1] ⊗ A ⟶ M := (Δ[1] : SSet.{u}) ◁ L ≫ Φ
  have hK : ∀ b, endIncl b A ≫ K = L := fun b ↦ by
    change endIncl b A ≫ _ ≫ Φ = L
    rw [← endIncl_naturality_assoc]
    fin_cases b
    · exact (congrArg (L ≫ ·) hΦ₀).trans (by rw [reassoc_of% hL])
    · exact (congrArg (L ≫ ·) hΦ₁).trans (Category.comp_id L)
  obtain ⟨R, hRf, hRg, -⟩ := exists_square_of_isInitialOver (π := ρ)
    ![snd _ _ ≫ L, K] (fun _ ↦ snd _ _ ≫ L) (snd _ _ ≫ snd _ _)
    (fun a b ↦ by
      fin_cases a
      · exact (lift_snd_assoc _ _ _).trans ((Category.id_comp L).trans
          ((lift_snd_assoc _ _ _).trans (Category.id_comp L)).symm)
      · exact (hK b).trans ((lift_snd_assoc _ _ _).trans (Category.id_comp L)).symm)
    (fun a ↦ by
      fin_cases a
      · change (snd _ _ ≫ L) ≫ ρ = endIncl 0 _ ≫ snd _ _ ≫ snd _ _
        rw [lift_snd_assoc, Category.id_comp, Category.assoc, hL, Category.comp_id]
      · change ((Δ[1] : SSet.{u}) ◁ L ≫ Φ) ≫ ρ = endIncl 1 _ ≫ snd _ _ ≫ snd _ _
        rw [lift_snd_assoc, Category.id_comp, Category.assoc, hΦρ, whiskerLeft_snd_assoc, hL,
          Category.comp_id])
    (fun b ↦ by
      rw [Category.assoc, hL, Category.comp_id, whiskerLeft_snd_assoc, lift_snd,
        Category.comp_id])
    (fun k ↦ by
      have e : endIncl 0 A ≫ (snd Δ[1] A ≫ L) = L :=
        (lift_snd_assoc _ _ _).trans (Category.id_comp L)
      exact (congrArg (fun φ : A ⟶ M ↦ IsInitialOver ρ (φ.app _ k)) e).mpr (hLi k))
  have hA : Quasicategory A := inferInstance
  have hM : Quasicategory M := inferInstance
  obtain ⟨σ, h₂, h₀, h₁⟩ := exists_triangle_of_square (C := ⟨A, hA⟩) (D := ⟨M, hM⟩)
    (ObjectProperty.homMk L) R (hRf 0) (hRg 1)
  have key := (cylinderHom_comp_iff (ι₀_fst_assoc _ L) (ι₁_fst_assoc _ L) Lε₀ Lε₁
    (ι₀_fst_assoc _ L) (ι₁_fst_assoc _ L)).2 ⟨σ, h₂.trans (by rw [hRg 0, lift_snd_assoc]),
      h₀.trans (by rw [show endIncl 1 _ ≫ R = K from hRf 1]; rfl), h₁⟩
  rwa [cylinderHom_fst, Category.id_comp] at key

/-- A choice of relatively initial preimages of all vertices extends to a section. -/
theorem exists_section_of_initial {A M : SSet.{u}} [Quasicategory A] [Quasicategory M] (ρ : M ⟶ A)
    (m : A _⦋0⦌ → M _⦋0⦌) (hm : ∀ a, ρ.app _ (m a) = a) (hinit : ∀ a, IsInitialOver ρ (m a)) :
    ∃ L : A ⟶ M, L ≫ ρ = 𝟙 A ∧ ∀ a : A _⦋0⦌, L.app _ a = m a := by
  obtain ⟨m₀, hm₀⟩ := exists_hom_vertexSubcomplex m
  obtain ⟨L, hLm, hL⟩ := IsInitialOver.exists_extension (π := ρ) (vertexSubcomplex A)
    mem_vertexSubcomplex m₀ (𝟙 A) (NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _
      fun y ↦ by
        obtain ⟨v, rfl⟩ := exists_eq_map_const y
        change ρ.app d (m₀.app d _) = A.map _ v
        refine (congrArg (ρ.app d) (NatTrans.naturality_apply m₀
          (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (⟨v, mem_vertexSubcomplex v⟩ : (vertexSubcomplex A : SSet.{u}) _⦋0⦌))).trans ?_
        rw [hm₀, NatTrans.naturality_apply, hm]))
    (fun n b _ _ ↦ by rw [hm₀]; exact hinit _)
  exact ⟨L, hL, fun a ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app hLm _)
    ⟨a, mem_vertexSubcomplex a⟩).trans (hm₀ a)⟩

/-- Relatively initial preimages of all vertices extend to a section by such vertices. -/
theorem exists_initial_section {A M : SSet.{u}} [Quasicategory A] [Quasicategory M] (ρ : M ⟶ A)
    (h : ∀ a : A _⦋0⦌, ∃ m : M _⦋0⦌, ρ.app _ m = a ∧ IsInitialOver ρ m) :
    ∃ L : A ⟶ M, L ≫ ρ = 𝟙 A ∧ ∀ a : A _⦋0⦌, IsInitialOver ρ (L.app _ a) := by
  choose m hm hinit using h
  obtain ⟨L, hL, hLm⟩ := exists_section_of_initial ρ m hm hinit
  exact ⟨L, hL, fun a ↦ (hLm a).symm ▸ hinit a⟩

/-- A section by relatively initial vertices and a coreflection give an adjunction whose left
adjoint is the section followed by the coreflection. -/
theorem nonempty_adjunction_of_initial_section {A B : SSet.QCat.{u}} {M : SSet.{u}}
    [Quasicategory M] (ρ : M ⟶ A.obj) (j : M ⟶ B.obj) (r : B.obj ⟶ M) (T : M ⊗ Δ[1] ⟶ M)
    (L : A.obj ⟶ M) (hL : L ≫ ρ = 𝟙 _) (hLi : ∀ a : A.obj _⦋0⦌, IsInitialOver ρ (L.app _ a))
    (hr : r ≫ j = 𝟙 _) (T₀ : ι₀ ≫ T = 𝟙 M) (T₁ : ι₁ ≫ T = j ≫ r)
    (hTj : T ≫ j = fst _ _ ≫ j) (hrT : r ▷ Δ[1] ≫ T = fst _ _ ≫ r) :
    Nonempty (InfinityCat.Adjunction (C := A) (D := B) (ObjectProperty.homMk (L ≫ j))
      (ObjectProperty.homMk (r ≫ ρ))) := by
  have := A.property
  obtain ⟨ε, ε₀, ε₁, Lε₀, Lε₁, hερ, hLε⟩ := exists_counit_of_section ρ L hL hLi
  have ερ₀ : ι₀ ≫ ε ≫ ρ = ρ := by rw [hερ, ι₀_fst_assoc]
  have ερ₁ : ι₁ ≫ ε ≫ ρ = ρ := by rw [hερ, ι₁_fst_assoc]
  obtain ⟨adj, -⟩ := exists_adjunction_of_section ρ L j r ε T hL hr ε₀ ε₁ T₀ T₁ ερ₀ ερ₁ Lε₀ Lε₁
    (cylinderHom_eq_id_of_eq hερ _ _) hLε hTj hrT (ObjectProperty.homMk (L ≫ j))
    (ObjectProperty.homMk (r ≫ ρ)) rfl rfl
  exact ⟨adj⟩

/-- Relatively initial preimages and a coreflection give an adjunction. -/
theorem exists_adjunction {A B : SSet.QCat.{u}} {M : SSet.{u}} [Quasicategory M]
    (ρ : M ⟶ A.obj) (j : M ⟶ B.obj) (r : B.obj ⟶ M) (T : M ⊗ Δ[1] ⟶ M)
    (hρ : ∀ a : A.obj _⦋0⦌, ∃ m : M _⦋0⦌, ρ.app _ m = a ∧ IsInitialOver ρ m)
    (hr : r ≫ j = 𝟙 _) (T₀ : ι₀ ≫ T = 𝟙 M) (T₁ : ι₁ ≫ T = j ≫ r)
    (hTj : T ≫ j = fst _ _ ≫ j) (hrT : r ▷ Δ[1] ≫ T = fst _ _ ≫ r) :
    ∃ (F : A ⟶ B), Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (r ≫ ρ))) := by
  have := A.property
  obtain ⟨L, hL, hLi⟩ := exists_initial_section ρ hρ
  exact ⟨_, nonempty_adjunction_of_initial_section ρ j r T L hL hLi hr T₀ T₁ hTj hrT⟩

end InfinityCat.SectionKan
