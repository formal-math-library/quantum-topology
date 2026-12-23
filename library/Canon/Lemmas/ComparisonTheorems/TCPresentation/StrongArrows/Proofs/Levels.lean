/-
The composite algebras of strong arrows as chains of maps between composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Chains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Composites

/-!
# Composite algebras of strong arrows

Let `π` be the rows of a symmetric monoidal `(∞, 1 + m)`-category that are compatible with colimits.
The composite algebras of the strong arrows of shape `(K, l)` are the maps from `K` to the algebras
of the row `l` whose values at the vertices of `K`, with the maps between them, are composite
algebras of the row at `(0, …, 0)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {l : Fin m → SimplexCategory}

/-- The degeneracy from the row at `(0, …, 0)` is a monomorphism. -/
instance mono_map_toZero : Mono (𝒱.map (toZero l).op) :=
  have h : 𝒱.map (toZero l).op ≫
      𝒱.map (Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0 : zeroIndex m ⟶ l)) = 𝟙 _ := by
    rw [← 𝒱.map_comp, ← op_comp, hom_zeroIndex_ext (_ ≫ toZero l) (𝟙 _), op_id, 𝒱.map_id]
  have : Mono (𝒱.map (toZero l).op ≫ 𝒱.map (Quiver.Hom.op
      (fun _ => SimplexCategory.const _ _ 0 : zeroIndex m ⟶ l))) := h ▸ inferInstance
  mono_of_mono _ (𝒱.map (Quiver.Hom.op
    (fun _ => SimplexCategory.const _ _ 0 : zeroIndex m ⟶ l)))

/-- The degeneracy from the row at `(0, …, 0)` lies over the pointed finite sets. -/
theorem map_toZero_comp (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (l : Fin m → SimplexCategory) :
    𝒱.map (toZero l).op ≫ π.app (op l) = π.app (op (zeroIndex m)) :=
  (π.naturality _).trans (Category.comp_id _)

/-- The map between the underlying infinity-categories preserves the colimits with which the rows
are compatible. -/
theorem preservesColimitsOfShape_fibreMap {J : SSet.{u}} (h : IsCompatibleRows J π) :
    PreservesColimitsOfShape J
      (fibreMap (𝒱.map (toZero l).op) (map_toZero_comp π l) (NFin.pt 1)) := by
  obtain ⟨G, hG, hc⟩ := h.2 l
  refine (congrArg (PreservesColimitsOfShape J) ?_).mp hc
  rw [← cancel_mono (underlying (π.app (op l))).ι, hG]
  rfl

variable {k : SegalGamma} {I : Fin n → SimplexCategory} {K : SSet.{u}} {v₀ : K _⦋0⦌}
  (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ e, IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
    IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hr : IsCompatibleRows (NDelta.{u} 1) π) (hn : 1 ≤ n)
  (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
    IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
include hπ hdeg hr hn hI

/-- An algebra of strong arrows is composite if and only if its values at the vertices are. -/
theorem isComposite_strongArrows_iff {M : NDelta.over.{u} I ⟶ (deltaPower
      (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k : SSet.{u})}
    (hM : M ≫ deltaPower.proj _ n k = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (deltaPower.proj
        (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I M ↔
      ∀ v, ∃ c, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c ∧
        c ≫ (deltaPower (π.app (op (zeroIndex m))) n k).ι = M ≫ (deltaPower _ n k).ι ≫
          (ihom (gammaUnder.{u}.obj (op k))).map
            (strongMaps.eval (𝒱.map (toZero l).op) (π.app (op l)) v) ▷ NDelta.{u} n :=
  strongMaps.isComposite_deltaPower_iff_exists v₀ (map_toZero_comp π l) (hπ _) (hπ _) hdeg hr.1
    (preservesColimitsOfShape_fibreMap hr) hn
    (fun ξ => ⟨(hI ξ).1.1 _ rfl, preservesColimitsOfShape_fibreMap (hI ξ)⟩) hM

/-- **Composite algebras of strong arrows are chains of maps between the algebras of a row.** -/
theorem exists_comp_rowMaps_eq_toChains
    (hD : ∀ c, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c →
      ∃ b : (rowAlg π n k I l : SSet.{u}) _⦋0⦌, rowValue b = degenerate l c) :
    ∃ χ, χ ≫ (ihom K).map (rowMaps π n k I l) = toChains (compositeAlg (deltaPower.proj
      (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I) := by
  let X := compositeAlg (deltaPower.proj
    (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I
  have hX : X ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj _ n k) := inf_le_left
  obtain ⟨G, hG⟩ : ∃ G, G ≫ rowMaps π n k I l = MonoidalClosed.uncurry (toChains X) := by
    have e : MonoidalClosed.uncurry (toChains X) = _ := MonoidalClosed.uncurry_curry _
    refine exists_comp_powerMaps_eq (e ▸ uncurry_ofFamily_snd _ _)
      (e ▸ uncurry_ofFamily_fst_map _ _ (curry_family_map hX)) fun ⟨v, x⟩ => ?_
    let M := (homVertexEquiv _ _).symm x.1
    have hM : DeltaAlg.IsComposite _ I M := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
    obtain ⟨c, hc, hcM⟩ := (isComposite_strongArrows_iff hπ hdeg hr hn hI hM.2.2.1.1).1 hM v
    obtain ⟨b, hb⟩ := hD c hc
    refine ⟨b, ?_⟩
    have hx : (MonoidalClosed.uncurry (toChains X)).app _ (v, x) =
        (toChains X ≫ evalVertex _ v).app _ x := by
      rw [comp_evalVertex]
      exact congrArg (fun w => (MonoidalClosed.uncurry (toChains X)).app _ (w, x))
        (InfinityCat.const_app_vertex v x).symm
    refine Eq.trans ?_ hx.symm
    rw [toChains_evalVertex hX]
    have hx' : (homVertexEquiv _ _).symm ((powerMaps X).app _ x) = M ≫ (deltaPower _ n k).ι :=
      homVertexEquiv_symm_map_app _ _
    refine (homVertexEquiv _ _).symm.injective (hb.trans (Eq.trans ?_
      ((homVertexEquiv_symm_map_app _ _).trans (congrArg (· ≫ _) hx')).symm))
    rw [Category.assoc, degenerate, reassoc_of% hcM, CategoryTheory.Functor.map_comp,
      comp_whiskerRight]
  refine ⟨MonoidalClosed.curry G, ?_⟩
  rw [← MonoidalClosed.curry_natural_right, hG, MonoidalClosed.curry_uncurry]

/-- **Chains of maps between the algebras of a row are composite algebras of strong arrows**, if
their values at the vertices belong to the composite algebras of the row at `(0, …, 0)`. -/
theorem exists_comp_toChains_eq {T : SSet.{u}} (G : K ⊗ T ⟶ (rowAlg π n k I l : SSet.{u}))
    (c : K _⦋0⦌ → (T ⟶
      (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I : SSet.{u})))
    (hc : ∀ v, lift (SSet.const v) (𝟙 T) ≫ G ≫ rowMaps π n k I l = c v ≫ powerMaps _ ≫
      (ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map
        (𝒱.map (toZero l).op) ▷ NDelta.{u} n)) :
    ∃ f, f ≫ toChains (compositeAlg (deltaPower.proj
      (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I) =
        MonoidalClosed.curry (G ≫ rowMaps π n k I l) := by
  have hR : compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I ≤
    DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj _ n k) := inf_le_left
  obtain ⟨h, hF, ht, ha⟩ := exists_strongFamily v₀ (family_comp_powerMaps_map rowAlg_le G)
    (c := fun v => c v ≫ powerMaps _) fun v => (hc v).trans (Category.assoc _ _ _).symm
  obtain ⟨f, hf⟩ : ∃ f, f ≫ powerMaps (compositeAlg (deltaPower.proj
      (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I) =
        ofFamily (MonoidalClosed.curry h) (NDelta.overProj.{u} I) := by
    refine exists_comp_powerMaps_eq (uncurry_ofFamily_snd _ _) (uncurry_ofFamily_fst_map _
      (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k) ?_) fun x => ?_
    · rw [← MonoidalClosed.curry_natural_right, ht, ← MonoidalClosed.curry_natural_left,
        CartesianMonoidalCategory.whiskerLeft_snd]
    · have hcx (v : K _⦋0⦌) : (homVertexEquiv _ _).symm ((c v).app _ x).1 ≫ (deltaPower _ n k).ι =
          lift (MonoidalClosed.curry ((lift (SSet.const x) (𝟙 _) ≫ h) ≫
            strongMaps.eval (𝒱.map (toZero l).op) (π.app (op l)) v)) (NDelta.overProj.{u} I) := by
        rw [Category.assoc, ha, value_eq_lift hR]
      obtain ⟨M, hM⟩ := exists_strongPower (map_toZero_comp π l) (hπ _).1 hdeg v₀
        (F := lift (SSet.const x) (𝟙 _) ≫ h) (t := NDelta.overProj.{u} I)
        (by rw [Category.assoc, ht, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp])
        fun v => ⟨_, hcx v⟩
      have hMc : DeltaAlg.IsComposite (deltaPower.proj
          (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I M := by
        refine (isComposite_strongArrows_iff hπ hdeg hr hn hI ?_).2 fun v => ⟨_,
          (vertex_mem_fullSubcomplex_iff _).1 ((c v).app _ x).2.2, (hcx v).trans ?_⟩
        · rw [deltaPower.proj, reassoc_of% hM, CartesianMonoidalCategory.lift_snd]
        · rw [reassoc_of% hM, CartesianMonoidalCategory.lift_whiskerRight,
            MonoidalClosed.curry_natural_right]
      refine ⟨⟨_, (homVertexEquiv_mem_compositeAlg_iff _ _ _).2 hMc⟩,
        (homVertexEquiv _ _).symm.injective ?_⟩
      rw [homVertexEquiv_symm_ofFamily, comp_evalVertex, MonoidalClosed.uncurry_curry, ← hM]
      refine (homVertexEquiv_symm_map_app _ _).trans (congrArg (· ≫ _) ?_)
      exact Equiv.symm_apply_apply _ _
  refine ⟨f, ?_⟩
  rw [comp_toChains, hf, family_ofFamily, MonoidalClosed.uncurry_curry, hF, Iso.hom_inv_id_assoc,
    MonoidalClosed.curry_uncurry, ofFamily_family _ _ (uncurry_comp_powerMaps rowAlg_le G)]

end ComparisonTheorems.TCPresentation.StrongArrows
