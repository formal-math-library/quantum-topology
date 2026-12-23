import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ConstantFunctions
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPairs
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence

/-!
# Functions on the restriction of a product to the algebras over an algebra

Let `K` be an algebra over `k`.  The restriction to `K`-algebras of a product of prestacks in
groupoids is the product of the restrictions, so it has the same functions.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasConstantFunctions.restrictField_prod`
-/

universe u

open CategoryTheory
open LanglandsTheory.BunPicard (ReachesPoints exists_prod_point exists_prod_hom prod_iso_hom_eq)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V W : ClassicalPrestack k}

/-- Functions on a product are constants if they are so on a product that reaches both factors. -/
theorem HasConstantFunctions.prod_of_reachesPoints {A B : ClassicalPrestack k}
    (h : (A.prod B).HasConstantFunctions) {F : A.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {G : B.toBasedCategory ⥤ᵇ W.toBasedCategory} (hF : ReachesPoints F) (hG : ReachesPoints G) :
    (V.prod W).HasConstantFunctions := by
  let H := prodLift ((fiberProductFst A.toFinal B.toFinal).comp F)
    ((fiberProductSnd A.toFinal B.toFinal).comp G)
  refine h.of_reach H fun w => ?_
  obtain ⟨a, φ, hφ⟩ := hF w.fst
  obtain ⟨b, ψ, hψ⟩ := hG w.snd
  have ha : A.p.obj a = V.p.obj w.fst :=
    (F.w_obj a).symm.trans (IsHomLift.domain_eq V.p (𝟙 (V.p.obj w.fst)) φ)
  have hb : B.p.obj b = W.p.obj w.snd :=
    (G.w_obj b).symm.trans (IsHomLift.domain_eq W.p (𝟙 (W.p.obj w.snd)) ψ)
  obtain ⟨v, rfl, rfl⟩ := exists_prod_point a b (hb.trans (w.base_eq.trans ha.symm))
  rw [FiberProductPoint.base_eq w] at hψ
  obtain ⟨μ, -⟩ := exists_prod_hom (P := H.obj v) (Q := w) φ ψ (hφ := hφ) (hψ := hψ)
  refine ⟨w, 𝟙 w, v, ⟨μ⟩, ?_⟩
  rw [(V.prod W).p.map_id]
  exact Function.injective_id

/-- **Functions on a restricted product** are constants if they are so on the product of the
restrictions. -/
theorem HasConstantFunctions.restrictField_prod {K : Type u} [CommRing K] [Algebra k K]
    (h : ((V.restrictField K).prod (W.restrictField K)).HasConstantFunctions) :
    ((V.prod W).restrictField K).HasConstantFunctions :=
  h.of_comp (F := restrictPair (fiberProductFst _ _) (fiberProductSnd _ _))
    (G := prodLift (restrictFieldMap K (fiberProductFst V.toFinal W.toFinal))
      (restrictFieldMap K (fiberProductSnd V.toFinal W.toFinal)))
    ⟨homToRestrictField (V := V.prod W)
      { app (P : ScalarPoint K (V.prod W)) := FiberProductPoint.Hom.mk (𝟙 _) (𝟙 _)
          (((congrArg (· ≫ P.point.iso.hom) (V.p.map_id _)).trans (Category.id_comp _)).trans
            ((prod_iso_hom_eq P.point).trans
              ((congrArg (eqToHom P.point.base_eq.symm ≫ ·) (W.p.map_id P.point.snd)).trans
                (Category.comp_id _)).symm))
        naturality _ _ _ := FiberProductPoint.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
      fun _ => ⟨rfl, V.p.map_id _⟩⟩

end DerivedGeometry.ClassicalPrestack

end
