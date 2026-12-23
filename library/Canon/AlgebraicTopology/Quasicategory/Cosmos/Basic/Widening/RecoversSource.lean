import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic.Sanity


universe v u
open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
open scoped SSet.modelCategoryQuillen
namespace CosmosBasicSanity
open SimplicialCategory.QuasiPseudofunctor SimplicialCategory.QuasiCategoricallyEnrichedCat


theorem isGroupoidCore_id_point_qcat : IsGroupoidCore (𝟙 SSet.QCat.point.{u}) := by
  refine ⟨fun X ↦ kanComplex_sHom_pt X.obj, fun G _ ↦ ?_⟩
  have hle : SSet.Subcomplex.range (𝟙 (sHom G SSet.QCat.point.{u})) ≤
      SSet.coherentCore (sHom G SSet.QCat.point.{u}) := by
    rintro n _ ⟨x, rfl⟩ e
    exact ⟨(isTerminal_sHom_pt G.obj).from _,
      @Subsingleton.elim _ (subsingleton_sHom_pt G.obj _) _ _⟩
  have hext {S : SSet.{u}}
      (f g : S ⟶ (SSet.coherentCore (sHom G SSet.QCat.point.{u})).toSSet) : f = g := by
    ext n x
    exact Subtype.ext (@Subsingleton.elim _ (subsingleton_sHom_pt G.obj _) _ _)
  exact ⟨SSet.Subcomplex.lift _ hle, sHom_pt_ext (X := G.obj) _ _,
    isHoEquivalence_of_comp_eq _ (SSet.Subcomplex.ι _) (sHom_pt_ext (X := G.obj) _ _) (hext _ _)⟩

theorem not_isGroupoidCore_toPoint_emptyQCat :
    ¬ IsGroupoidCore (SSet.QCat.toPoint emptyQCat.{u}) := by
  rintro ⟨-, h⟩
  obtain ⟨_, -, g, -, -⟩ := h SSet.QCat.point (fun X ↦ kanComplex_sHom_pt X.obj)
  exact ((((homEquiv' _ _).symm (g.app _ ⟨homEquiv' _ _ (𝟙 SSet.QCat.point.{u}),
    mem_core_vertex (C := SSet.QCat.{u}) _ _ _⟩)).hom.app _ pt).obj 0).as.elim

theorem isFiberwiseEquivalence_id_interval_cocartesian :
    SSet.Quasicategory (Δ[1] : SSet.{u}) ∧ SSet.IsCocartesianFibration (𝟙 (Δ[1] : SSet.{u})) ∧
      IsFiberwiseEquivalence ptTerminal.{u} (p := 𝟙 (Δ[1] : SSet.{u}))
        (q := 𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (Category.id_comp _) :=
  ⟨inferInstance, ⟨MorphismProperty.id_mem _ _, fun _ g hg ↦ ⟨g, hg, rfl, fun _ _ τ _ sq ↦
    ⟨⟨{ l := τ, fac_left := by rw [← sq.w, Category.comp_id],
        fac_right := Category.comp_id τ }⟩⟩⟩⟩, isFiberwiseEquivalence_id ptTerminal _⟩

theorem not_isFiberwiseEquivalence_empty_cocartesian :
    SSet.Quasicategory emptySSet.{u} ∧ SSet.Quasicategory (Δ[0] : SSet.{u}) ∧
      SSet.IsCocartesianFibration (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ∧
      SSet.IsCocartesianFibration (𝟙 (Δ[0] : SSet.{u})) ∧
      (∀ e, SSet.IsCocartesianEdge (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι e →
        SSet.IsCocartesianEdge (𝟙 (Δ[0] : SSet.{u}))
          ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι.app _ e)) ∧
      ¬ IsFiberwiseEquivalence ptTerminal.{u} (p := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
        (q := 𝟙 (Δ[0] : SSet.{u})) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
        (Category.comp_id _) := by
  have hq : SSet.Quasicategory (Δ[0] : SSet.{u}) :=
    { hornFilling' := fun _ _ σ₀ h0 hn ↦ by
        obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling'
          (σ₀ ≫ (SSet.stdSimplex.isoNerve.{u} 0).hom) h0 hn
        exact ⟨σ ≫ (SSet.stdSimplex.isoNerve.{u} 0).inv, by
          rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩ }
  have he : SSet.Quasicategory emptySSet.{u} :=
    { hornFilling' := fun n i σ₀ _ _ ↦
        (emptySSet_false (σ₀.app _ (SSet.horn.const n i 0 (op ⦋0⦌)))).elim }
  have hp : SSet.IsCocartesianFibration (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
    refine ⟨?_, fun x _ _ ↦ (emptySSet_false x).elim⟩
    rintro _ _ _ ⟨i, _, _⟩
    exact ⟨fun {f _} _ ↦ (emptySSet_false (f.app _ (SSet.horn.const _ i 0 (op ⦋0⦌)))).elim⟩
  have hid : SSet.IsCocartesianFibration (𝟙 (Δ[0] : SSet.{u})) :=
    ⟨MorphismProperty.id_mem _ _, fun _ g hg ↦ ⟨g, hg, rfl, fun _ _ τ _ sq ↦
      ⟨⟨{ l := τ, fac_left := by rw [← sq.w, Category.comp_id],
          fac_right := Category.comp_id τ }⟩⟩⟩⟩
  exact ⟨he, hq, hp, hid, fun e _ ↦ (emptySSet_false e).elim, not_isFiberwiseEquivalence_empty⟩

end CosmosBasicSanity
