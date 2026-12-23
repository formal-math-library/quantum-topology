import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.PrTensor.Central
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors of two variables with isomorphic sections

A monoidal functor of two variables that carries pairs of braidings to the braiding is determined
up to monoidal isomorphism by its two sections at the unit objects.

* `BraidedDualizability.exists_monoidal_natIso_of_sections`
* `BraidedDualizability.isProdBraided_comp`, `isProdBraided_prod_comp`
* `BraidedDualizability.sectLProdIso`, `sectRProdIso`: sections after a pair of functors.
-/

universe v u

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {C C' D D' E E' : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [Category.{v} D'] [MonoidalCategory D'] [BraidedCategory D']
  [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [Category.{v} E'] [MonoidalCategory E'] [BraidedCategory E']

/-- Two braided functors of two variables with monoidally isomorphic sections are monoidally
isomorphic. -/
theorem exists_monoidal_natIso_of_sections {H H' : C × D ⥤ E} [H.Monoidal] [H'.Monoidal]
    (hH : TensorCat.IsProdBraided H) (hH' : TensorCat.IsProdBraided H')
    (a : Prod.sectL C (𝟙_ D) ⋙ H ≅ Prod.sectL C (𝟙_ D) ⋙ H') [NatTrans.IsMonoidal a.hom]
    (b : Prod.sectR (𝟙_ C) D ⋙ H ≅ Prod.sectR (𝟙_ C) D ⋙ H') [NatTrans.IsMonoidal b.hom] :
    ∃ ψ : H ≅ H', NatTrans.IsMonoidal ψ.hom := by
  have := PrTensorLemmas.isMonoidal_prodSectIso H rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hH
  have := PrTensorLemmas.isMonoidal_prodSectIso H' rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hH'
  have : NatTrans.IsMonoidal (NatTrans.prod a.hom b.hom) :=
    { unit := Prod.hom_ext (NatTrans.IsMonoidal.unit (τ := a.hom))
        (NatTrans.IsMonoidal.unit (τ := b.hom))
      tensor := fun x y => Prod.hom_ext (NatTrans.IsMonoidal.tensor (τ := a.hom) x.1 y.1)
        (NatTrans.IsMonoidal.tensor (τ := b.hom) x.2 y.2) }
  refine ⟨(PrTensorLemmas.prodSectIso H).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prod a b) (tensor E) ≪≫ PrTensorLemmas.prodSectIso H', ?_⟩
  have : NatTrans.IsMonoidal (Functor.isoWhiskerRight (NatIso.prod a b) (tensor E)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerRight (NatTrans.prod a.hom b.hom) (tensor E)))
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- A braided functor after a braided functor of two variables is one. -/
theorem isProdBraided_comp {T : C × D ⥤ E} [T.Monoidal] (hT : TensorCat.IsProdBraided T)
    (G : E ⥤ E') [G.Braided] : TensorCat.IsProdBraided (T ⋙ G) := by
  intro x x' y y'
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← G.map_comp,
    hT x x' y y']
  rw [G.map_comp, Functor.LaxBraided.braided_assoc]
  rfl

/-- A pair of braided functors before a braided functor of two variables is one. -/
theorem isProdBraided_prod_comp {T : C' × D' ⥤ E} [T.Monoidal] (hT : TensorCat.IsProdBraided T)
    (F : C ⥤ C') [F.Braided] (G : D ⥤ D') [G.Braided] :
    TensorCat.IsProdBraided (F.prod G ⋙ T) := by
  intro x x' y y'
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← T.map_comp]
  have hF := Functor.LaxBraided.braided (F := F) x x'
  have hG := Functor.LaxBraided.braided (F := G) y y'
  have hp : Prod.mkHom (μ F x x' ≫ F.map (β_ x x').hom) (μ G y y' ≫ G.map (β_ y y').hom) =
      Prod.mkHom (β_ (F.obj x) (F.obj x')).hom (β_ (G.obj y) (G.obj y')).hom ≫
        Prod.mkHom (μ F x' x) (μ G y' y) := Prod.hom_ext hF hG
  refine Eq.trans (congrArg (fun m => μ T _ _ ≫ T.map m) hp) ?_
  rw [T.map_comp, ← Category.assoc]
  exact (congrArg (· ≫ T.map _) (hT (F.obj x) (F.obj x') (G.obj y) (G.obj y'))).trans
    (Category.assoc _ _ _)

omit [BraidedCategory C] [BraidedCategory C'] [BraidedCategory D] [BraidedCategory D']

/-- The first section after a pair of monoidal functors. -/
noncomputable def sectLProdIso (F : C ⥤ C') (G : D ⥤ D') [G.Monoidal] :
    Prod.sectL C (𝟙_ D) ⋙ F.prod G ≅ F ⋙ Prod.sectL C' (𝟙_ D') :=
  NatIso.ofComponents (fun c => Iso.prod (Iso.refl (F.obj c)) (Functor.Monoidal.εIso G).symm)
    fun _ => Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (by simp [Functor.prod, Prod.sectL])

/-- The comparison of first sections is monoidal. -/
instance isMonoidal_sectLProdIso (F : C ⥤ C') [F.Monoidal] (G : D ⥤ D') [G.Monoidal] :
    NatTrans.IsMonoidal (sectLProdIso F G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε]
    refine Prod.hom_ext ?_ ?_
    · change (ε F ≫ F.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε F
      simp
    · change (ε G ≫ G.map (𝟙 _)) ≫ η G = 𝟙 _ ≫ 𝟙 _
      simp
  tensor x y := by
    simp only [Functor.LaxMonoidal.comp_μ]
    refine Prod.hom_ext ?_ ?_
    · change (μ F x y ≫ F.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ F x y
      simp
    · change (μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom) ≫ η G =
        (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ D')).hom ≫ 𝟙 _
      rw [Category.comp_id]
      exact (Category.assoc _ _ _).trans (PrTensorLemmas.μ_map_leftUnitor_η G)

/-- The second section after a pair of monoidal functors. -/
noncomputable def sectRProdIso (F : C ⥤ C') [F.Monoidal] (G : D ⥤ D') :
    Prod.sectR (𝟙_ C) D ⋙ F.prod G ≅ G ⋙ Prod.sectR (𝟙_ C') D' :=
  NatIso.ofComponents (fun d => Iso.prod (Functor.Monoidal.εIso F).symm (Iso.refl (G.obj d)))
    fun _ => Prod.hom_ext (by simp [Functor.prod, Prod.sectR])
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison of second sections is monoidal. -/
instance isMonoidal_sectRProdIso (F : C ⥤ C') [F.Monoidal] (G : D ⥤ D') [G.Monoidal] :
    NatTrans.IsMonoidal (sectRProdIso F G).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε]
    refine Prod.hom_ext ?_ ?_
    · change (ε F ≫ F.map (𝟙 _)) ≫ η F = 𝟙 _ ≫ 𝟙 _
      simp
    · change (ε G ≫ G.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε G
      simp
  tensor x y := by
    simp only [Functor.LaxMonoidal.comp_μ]
    refine Prod.hom_ext ?_ ?_
    · change (μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) ≫ η F =
        (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ C')).hom ≫ 𝟙 _
      rw [Category.comp_id]
      exact (Category.assoc _ _ _).trans (PrTensorLemmas.μ_map_leftUnitor_η F)
    · change (μ G x y ≫ G.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ G x y
      simp

end BraidedDualizability
