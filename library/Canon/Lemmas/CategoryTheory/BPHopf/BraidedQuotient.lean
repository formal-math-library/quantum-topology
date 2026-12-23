/-
The universal property of the braided quotient functor to the free category on a factorizable
anomaly-free BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory

/-!
# Braided functors on the quotient by `(f)` and `(n)`

The quotient functor from the free category on a BP Hopf algebra to the free category on a
factorizable anomaly-free one is universal among the braided monoidal functors that give both sides
of `(f)`, and both sides of `(n)`, one image.

## Main results

* `CategoryTheory.FreeFactorizableBPHopfCat.exists_iso_quotientFunctor_comp_iff`: the braided
  functors that factor through the quotient functor.
* `CategoryTheory.FreeFactorizableBPHopfCat.existsUnique_iso_of_quotientFunctor_comp`: the factor is
  unique.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.FreeFactorizableBPHopfCat

open FreeBPHopfCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided monoidal functor factors through the quotient functor, as a braided functor, exactly
when it gives both sides of `(f)`, and both sides of `(n)`, one image. -/
theorem exists_iso_quotientFunctor_comp_iff (F : FreeBPHopfCat ⥤ C) [F.Braided] :
    (∃ (G : FreeFactorizableBPHopfCat ⥤ C) (_ : G.Braided),
        Nonempty (LaxBraidedFunctor.of F ≅ LaxBraidedFunctor.of (quotientFunctor ⋙ G))) ↔
      ∀ {X Y : FreeBPHopfCat} {f g : X ⟶ Y}, FactorizableRelation f g → F.map f = F.map g := by
  constructor
  · rintro ⟨G, hG, ⟨e⟩⟩ X Y f g h
    have e' : F ≅ quotientFunctor ⋙ G := ⟨e.hom.hom.hom, e.inv.hom.hom,
      congrArg (fun a => a.hom.hom) e.hom_inv_id, congrArg (fun a => a.hom.hom) e.inv_hom_id⟩
    refine (cancel_mono (e'.hom.app Y)).1 ((e'.hom.naturality f).trans (Eq.trans ?_
      (e'.hom.naturality g).symm))
    exact congrArg (fun a => e'.hom.app X ≫ G.map a) (Quotient.sound _ (.of h))
  · intro hF
    have h {X Y : FreeBPHopfCat} {f g : X ⟶ Y}
        (h : HomRel.WhiskerClosure FactorizableRelation f g) : F.map f = F.map g := by
      induction h with
      | of h => exact hF h
      | whiskerLeft Z _ h => rw [Functor.Monoidal.map_whiskerLeft, h,
          ← Functor.Monoidal.map_whiskerLeft]
      | whiskerRight Z _ h => rw [Functor.Monoidal.map_whiskerRight, h,
          ← Functor.Monoidal.map_whiskerRight]
    let G : FreeFactorizableBPHopfCat ⥤ C := Quotient.lift _ F fun _ _ _ _ => h
    let hM : G.Monoidal := Functor.CoreMonoidal.toMonoidal
      { εIso := Functor.Monoidal.εIso F
        μIso := fun X Y => Functor.Monoidal.μIso F X.as Y.as
        μIso_hom_natural_left := fun {X Y} f Z =>
          Quot.inductionOn f fun f => Functor.LaxMonoidal.μ_natural_left F f Z.as
        μIso_hom_natural_right := fun Z f =>
          Quot.inductionOn f fun f => Functor.LaxMonoidal.μ_natural_right F Z.as f
        associativity := fun X Y Z => Functor.LaxMonoidal.associativity F X.as Y.as Z.as
        left_unitality := fun X => Functor.LaxMonoidal.left_unitality F X.as
        right_unitality := fun X => Functor.LaxMonoidal.right_unitality F X.as }
    let hB : G.Braided :=
      { braided := fun X Y => Functor.LaxBraided.braided (F := F) X.as Y.as }
    let e : F ≅ quotientFunctor ⋙ G := Iso.refl F
    have hε : Functor.LaxMonoidal.ε (quotientFunctor ⋙ G) = Functor.LaxMonoidal.ε F :=
      (congrArg (Functor.LaxMonoidal.ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
    have hμ (X Y : FreeBPHopfCat) : Functor.LaxMonoidal.μ (quotientFunctor ⋙ G) X Y =
        Functor.LaxMonoidal.μ F X Y :=
      (congrArg (Functor.LaxMonoidal.μ F X Y ≫ ·) (F.map_id _)).trans (Category.comp_id _)
    have he : NatTrans.IsMonoidal e.hom :=
      ⟨(Category.comp_id _).trans hε.symm, fun X Y =>
        (Category.comp_id _).trans ((hμ X Y).symm.trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _).symm)))⟩
    exact ⟨G, hB, ⟨@LaxBraidedFunctor.isoMk _ _ _ _ _ _ _ _ (.of F)
      (.of (quotientFunctor ⋙ G)) e he⟩⟩

/-- A braided functor on the quotient is determined by its composite with the quotient functor: an
isomorphism between two such composites comes from exactly one isomorphism of the functors. -/
theorem existsUnique_iso_of_quotientFunctor_comp (G G' : FreeFactorizableBPHopfCat ⥤ C)
    [G.Braided] [G'.Braided]
    (e : LaxBraidedFunctor.of (quotientFunctor ⋙ G) ≅
      LaxBraidedFunctor.of (quotientFunctor ⋙ G')) :
    ∃! e' : LaxBraidedFunctor.of G ≅ LaxBraidedFunctor.of G',
      ∀ X, e'.hom.hom.hom.app (quotientFunctor.obj X) = e.hom.hom.hom.app X := by
  have hε (F : FreeFactorizableBPHopfCat ⥤ C) [F.Braided] :
      Functor.LaxMonoidal.ε (quotientFunctor ⋙ F) = Functor.LaxMonoidal.ε F :=
    (congrArg (Functor.LaxMonoidal.ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hμ (F : FreeFactorizableBPHopfCat ⥤ C) [F.Braided] (X Y : FreeBPHopfCat) :
      Functor.LaxMonoidal.μ (quotientFunctor ⋙ F) X Y =
        Functor.LaxMonoidal.μ F (quotientFunctor.obj X) (quotientFunctor.obj Y) :=
    (congrArg (Functor.LaxMonoidal.μ F _ _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  let φ : G ≅ G' := Quotient.natIsoLift _
    ⟨e.hom.hom.hom, e.inv.hom.hom, congrArg (fun a => a.hom.hom) e.hom_inv_id,
      congrArg (fun a => a.hom.hom) e.inv_hom_id⟩
  have hφ : NatTrans.IsMonoidal φ.hom := by
    have h : NatTrans.IsMonoidal e.hom.hom.hom := e.hom.hom.isMonoidal
    refine ⟨?_, fun X Y => ?_⟩
    · rw [← hε G, ← hε G']
      exact h.unit
    · exact (congrArg (· ≫ _) (hμ G X.as Y.as).symm).trans ((h.tensor X.as Y.as).trans
        (congrArg (_ ≫ ·) (hμ G' X.as Y.as)))
  refine ⟨@LaxBraidedFunctor.isoMk _ _ _ _ _ _ _ _ (.of G) (.of G') φ hφ, fun X => rfl,
    fun e' h => Iso.ext (LaxBraidedFunctor.hom_ext (NatTrans.ext (funext fun X => h X.as)))⟩

end CategoryTheory.FreeFactorizableBPHopfCat
