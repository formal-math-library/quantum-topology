/-
The central functors of a product of central algebras on each of its two sides.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.PairPresentation

/-!
# The two sides of a product of central algebras

A product of central algebras `C` and `C'` presents the restriction of its central functor to
either of its two braided tensor categories as the pair of those of `C` and `C'`:

* `BraidedDualizability.BrDual.PairIso.rightSection`: on the side of the targets;
* `BraidedDualizability.BrDual.PairIso.leftSection`: on the side of the sources.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y}
  {C' : CentralAlg X' Y'} {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY}
  {E : CentralAlg XX YY} {Z : Type*} [Category Z] [MonoidalCategory Z]

/-- A product of central algebras presents the restriction to the targets of its central
functor, along a monoidal functor isomorphic to a pair, as the pair of the restrictions. -/
noncomputable def PairIso.rightSection (PC : CentralAlg.Product C C' PX PY E)
    (K : Z ⥤ Y.carrier) [K.Monoidal] (K' : Z ⥤ Y'.carrier) [K'.Monoidal] (L : Z ⥤ YY.carrier)
    [L.Monoidal] (ψ : K.prod' K' ⋙ PY.functor ≅ L) (hψ : NatTrans.IsMonoidal ψ.hom) :
    PairIso PC.toProduct.functor ((K : Z ⥤ Y.bop.carrier) ⋙ C.right)
      ((K' : Z ⥤ Y'.bop.carrier) ⋙ C'.right) ((L : Z ⥤ YY.bop.carrier) ⋙ E.right) :=
  PairIso.congr
    (PairIso.ofProduct PC
      ((K : Z ⥤ Y.bop.carrier) ⋙ Prod.sectR (𝟙_ X.carrier) Y.bop.carrier)
      ((K' : Z ⥤ Y'.bop.carrier) ⋙ Prod.sectR (𝟙_ X'.carrier) Y'.bop.carrier)
      ((L : Z ⥤ YY.bop.carrier) ⋙ Prod.sectR (𝟙_ XX.carrier) YY.bop.carrier)
      (fun z => Iso.prod (Functor.Monoidal.εIso PX.functor).symm (ψ.app z))
      (fun {z w} f => by
        refine Prod.ext ?_ (ψ.hom.naturality f)
        change PX.functor.map (𝟙 _) ≫ η PX.functor = η PX.functor ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
      (fun z w => by
        refine Prod.ext ?_ ?_
        · change (μ PX.functor _ _ ≫ PX.functor.map
              (Prod.mkHom ((λ_ _).hom ≫ 𝟙 _) ((λ_ _).hom ≫ 𝟙 _))) ≫ η PX.functor =
            (η PX.functor ⊗ₘ η PX.functor) ≫ (λ_ _).hom ≫ 𝟙 _
          simp only [Category.comp_id, Category.assoc]
          exact PrTensorLemmas.μ_map_leftUnitor_η PX.functor
        · have h := hψ.tensor z w
          simp only [Functor.LaxMonoidal.comp_μ] at h
          change (μ PY.functor _ _ ≫ PY.functor.map
              (Prod.mkHom (𝟙 _ ≫ μ K z w) (𝟙 _ ≫ μ K' z w))) ≫ ψ.hom.app (z ⊗ w) =
            (ψ.hom.app z ⊗ₘ ψ.hom.app w) ≫ 𝟙 _ ≫ μ L z w
          simp only [Category.id_comp]
          refine Eq.trans ?_ h
          refine congrArg (fun m => (μ PY.functor _ _ ≫ PY.functor.map m) ≫ _) (Prod.ext ?_ ?_)
          · exact (Functor.prod'_μ_fst K K' z w).symm
          · exact (Functor.prod'_μ_snd K K' z w).symm)
      (by
        refine Prod.ext ?_ ?_
        · change (ε PX.functor ≫ PX.functor.map (Prod.mkHom (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _))) ≫
              η PX.functor = 𝟙 _ ≫ 𝟙 _
          simp only [Category.comp_id]
          refine (congrArg (fun m => (ε PX.functor ≫ m) ≫ η PX.functor)
            (PX.functor.map_id _)).trans ?_
          rw [Category.comp_id, Functor.Monoidal.ε_η]
        · have h := hψ.unit
          simp only [Functor.LaxMonoidal.comp_ε] at h
          change (ε PY.functor ≫ PY.functor.map (Prod.mkHom (𝟙 _ ≫ ε K) (𝟙 _ ≫ ε K'))) ≫
              ψ.hom.app (𝟙_ Z) = 𝟙 _ ≫ ε L
          simp only [Category.id_comp]
          refine Eq.trans ?_ h
          refine congrArg (fun m => (ε PY.functor ≫ PY.functor.map m) ≫ _) (Prod.ext ?_ ?_)
          · exact (Functor.prod'_ε_fst K K').symm
          · exact (Functor.prod'_ε_snd K K').symm))
    (Functor.associator _ _ _).symm (Functor.associator _ _ _).symm (Functor.associator _ _ _)
    (by dsimp only [Iso.symm_hom]; infer_instance) (by dsimp only [Iso.symm_hom]; infer_instance)
    inferInstance

/-- A product of central algebras presents the restriction to the sources of its central
functor, along a monoidal functor isomorphic to a pair, as the pair of the restrictions. -/
noncomputable def PairIso.leftSection (PC : CentralAlg.Product C C' PX PY E)
    (K : Z ⥤ X.carrier) [K.Monoidal] (K' : Z ⥤ X'.carrier) [K'.Monoidal] (L : Z ⥤ XX.carrier)
    [L.Monoidal] (ψ : K.prod' K' ⋙ PX.functor ≅ L) (hψ : NatTrans.IsMonoidal ψ.hom) :
    PairIso PC.toProduct.functor (K ⋙ C.left) (K' ⋙ C'.left) (L ⋙ E.left) :=
  PairIso.congr
    (PairIso.ofProduct PC (K ⋙ Prod.sectL X.carrier (𝟙_ Y.bop.carrier))
      (K' ⋙ Prod.sectL X'.carrier (𝟙_ Y'.bop.carrier))
      (L ⋙ Prod.sectL XX.carrier (𝟙_ YY.bop.carrier))
      (fun z => Iso.prod (ψ.app z) (Functor.Monoidal.εIso PY.functor).symm)
      (fun {z w} f => by
        refine Prod.ext (ψ.hom.naturality f) ?_
        change PY.functor.map (𝟙 _) ≫ η PY.functor = η PY.functor ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
      (fun z w => by
        refine Prod.ext ?_ ?_
        · have h := hψ.tensor z w
          simp only [Functor.LaxMonoidal.comp_μ] at h
          change (μ PX.functor _ _ ≫ PX.functor.map
              (Prod.mkHom (𝟙 _ ≫ μ K z w) (𝟙 _ ≫ μ K' z w))) ≫ ψ.hom.app (z ⊗ w) =
            (ψ.hom.app z ⊗ₘ ψ.hom.app w) ≫ 𝟙 _ ≫ μ L z w
          simp only [Category.id_comp]
          refine Eq.trans ?_ h
          refine congrArg (fun m => (μ PX.functor _ _ ≫ PX.functor.map m) ≫ _) (Prod.ext ?_ ?_)
          · exact (Functor.prod'_μ_fst K K' z w).symm
          · exact (Functor.prod'_μ_snd K K' z w).symm
        · change (μ PY.functor _ _ ≫ PY.functor.map
              (Prod.mkHom ((λ_ _).hom ≫ 𝟙 _) ((λ_ _).hom ≫ 𝟙 _))) ≫ η PY.functor =
            (η PY.functor ⊗ₘ η PY.functor) ≫ (λ_ _).hom ≫ 𝟙 _
          simp only [Category.comp_id, Category.assoc]
          exact PrTensorLemmas.μ_map_leftUnitor_η PY.functor)
      (by
        refine Prod.ext ?_ ?_
        · have h := hψ.unit
          simp only [Functor.LaxMonoidal.comp_ε] at h
          change (ε PX.functor ≫ PX.functor.map (Prod.mkHom (𝟙 _ ≫ ε K) (𝟙 _ ≫ ε K'))) ≫
              ψ.hom.app (𝟙_ Z) = 𝟙 _ ≫ ε L
          simp only [Category.id_comp]
          refine Eq.trans ?_ h
          refine congrArg (fun m => (ε PX.functor ≫ PX.functor.map m) ≫ _) (Prod.ext ?_ ?_)
          · exact (Functor.prod'_ε_fst K K').symm
          · exact (Functor.prod'_ε_snd K K').symm
        · change (ε PY.functor ≫ PY.functor.map (Prod.mkHom (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _))) ≫
              η PY.functor = 𝟙 _ ≫ 𝟙 _
          simp only [Category.comp_id]
          refine (congrArg (fun m => (ε PY.functor ≫ m) ≫ η PY.functor)
            (PY.functor.map_id _)).trans ?_
          rw [Category.comp_id, Functor.Monoidal.ε_η]))
    (Functor.associator _ _ _).symm (Functor.associator _ _ _).symm (Functor.associator _ _ _)
    (by dsimp only [Iso.symm_hom]; infer_instance) (by dsimp only [Iso.symm_hom]; infer_instance)
    inferInstance

end BraidedDualizability.BrDual
