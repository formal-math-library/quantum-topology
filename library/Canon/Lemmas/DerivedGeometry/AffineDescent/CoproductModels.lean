import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerModels
import Canon.Lemmas.DerivedGeometry.AffineDescent.TupleCopowers

/-!
# Models of coproducts over a corepresented left fibration

Over a left fibration corepresented at an algebra with model `R`, let a vertex `b` be modelled by a
cell extension `E` of `R`.  Any coproduct of `b` and another vertex in the homotopy category is
modelled by the cobase change of `E` along a model of the other vertex.

## Main results

* `DerivedGeometry.AffineDescent.exists_coproduct_models`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry.AffineDescent

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open CellExtension in
/-- **Any coproduct with a modelled vertex is modelled by the cobase change.** -/
theorem exists_coproduct_models (hT : InfinityCat.IsEquivalence (toAnimated k)) {L : SSet.{u + 1}}
    {p : L ⟶ animatedAlgebras k} (hp : leftFibrations p) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    {R : (semifreeAlgebras k).Obj} (ix : hoObj (p.app _ x) ≅ modelled R) (E : CellExtension R.1)
    {b : L _⦋0⦌} (ib : hoObj (p.app _ b) ≅ modelled (semifreeTotal E))
    {β : hoObj x ⟶ hoObj b}
    (hβ : imageClass p β ≫ ib.hom = ix.hom ≫ modelledMap (Y := semifreeTotal E) E.incl)
    {a v : L _⦋0⦌} {i₁ : hoObj a ⟶ hoObj v} {i₂ : hoObj b ⟶ hoObj v}
    (huniv : ∀ z : L _⦋0⦌, Function.Bijective fun t : hoObj v ⟶ hoObj z => (i₁ ≫ t, i₂ ≫ t)) :
    ∃ (F : CellExtension R.1) (ia : hoObj (p.app _ a) ≅ modelled (semifreeTotal F))
      (iv : hoObj (p.app _ v) ≅ modelled (semifreePushout F E)),
      (∀ α : hoObj x ⟶ hoObj a,
        imageClass p α ≫ ia.hom = ix.hom ≫ modelledMap (Y := semifreeTotal F) F.incl) ∧
      imageClass p i₁ ≫ iv.hom =
        ia.hom ≫ modelledMap (Y := semifreePushout F E) (E.push F.incl).incl ∧
      imageClass p i₂ ≫ iv.hom =
        ib.hom ≫ modelledMap (Y := semifreePushout F E) (E.pushHom F.incl) := by
  have := animatedAlgebras.quasicategory k
  have := hp.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration p
  obtain ⟨ιa, hιa, ha⟩ := exists_slice_vertex a
  obtain ⟨ιb, hιb, hb⟩ := exists_slice_vertex b
  suffices key : ∀ {Y P : SSet.{u + 1}} {g : Y ⟶ L} {h : P ⟶ L}, leftFibrations g →
      leftFibrations h → ∀ {y : Y _⦋0⦌}, IsStronglyInitial y → ∀ {q : P _⦋0⦌},
      IsStronglyInitial q → g.app _ y = a → h.app _ q = b →
      ∃ (F : CellExtension R.1) (ia : hoObj (p.app _ a) ≅ modelled (semifreeTotal F))
        (iv : hoObj (p.app _ v) ≅ modelled (semifreePushout F E)),
        (∀ α : hoObj x ⟶ hoObj a,
          imageClass p α ≫ ia.hom = ix.hom ≫ modelledMap (Y := semifreeTotal F) F.incl) ∧
        imageClass p i₁ ≫ iv.hom =
          ia.hom ≫ modelledMap (Y := semifreePushout F E) (E.push F.incl).incl ∧
        imageClass p i₂ ≫ iv.hom =
          ib.hom ≫ modelledMap (Y := semifreePushout F E) (E.pushHom F.incl) from
    key (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hιa hιb ha hb
  rintro Y P g h hg hh y hy q hq rfl rfl
  obtain ⟨F, ia, v', j₁, j₂, iv', hF, hbij, -, h₁, h₂⟩ := exists_coproduct_push hT hp hx
    hg hh hy hq ix E ib hβ
  obtain ⟨f, hf⟩ := (huniv v').2 (j₁, j₂)
  obtain ⟨g, hg⟩ := (hbij v).2 (i₁, i₂)
  simp only [Prod.mk.injEq] at hf hg
  let θ : hoObj v ≅ hoObj v' :=
    { hom := f
      inv := g
      hom_inv_id := (huniv v).1 (Prod.ext
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hf.1).trans hg.1)).trans
          (Category.comp_id _).symm)
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hf.2).trans hg.2)).trans
          (Category.comp_id _).symm))
      inv_hom_id := (hbij v').1 (Prod.ext
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hg.1).trans hf.1)).trans
          (Category.comp_id _).symm)
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hg.2).trans hf.2)).trans
          (Category.comp_id _).symm)) }
  refine ⟨F, ia, (hoFunctor.map p).toFunctor.mapIso θ ≪≫ iv', hF, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ h₁)
    exact congrArg (· ≫ iv'.hom) ((imageClass_comp p i₁ f).symm.trans (congrArg _ hf.1))
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ h₂)
    exact congrArg (· ≫ iv'.hom) ((imageClass_comp p i₂ f).symm.trans (congrArg _ hf.2))

end DerivedGeometry.AffineDescent

end
