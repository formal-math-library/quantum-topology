import Canon.Lemmas.Checks.Witnesses.DeligneProduct.Tensor
import Canon.Lemmas.DeligneMonoidal.PureCells
import Canon.Lemmas.DeligneProduct.Equivalences

/-!
# The tensor homomorphisms with a Deligne product

Over an algebraically closed field the finite formal direct sums of pairs `(x, y)`, with the
morphism spaces `Hom(x, x') ⊗ Hom(y, y')`, form a tensor homomorphism on the bicategory of finite
semisimple linear categories.  A tensor homomorphism has a Deligne product exactly when it is
equivalent to this one.

## Main definitions and results

* `CategoryTheory.FinSemisimpleLinCat.DeligneBox.transport`: a Deligne product is carried along a
  transformation that consists of equivalences.
* `CategoryTheory.FinSemisimpleLinCat.DeligneBox.nonempty_iff`: the tensor homomorphisms with a
  Deligne product.
-/

universe w v u

open CategoryTheory Bicategory TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.FinSemisimpleLinCat.DeligneBox

variable {k : Type w} [Field k] {S S' : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}

/-- A transformation of tensor homomorphisms at the tensor product of two 1-cells: the isomorphism
`(F ⊗' G) (e z) ≅ e ((F ⊗ G) z)`. -/
private def square (e : S.tensor ⟶ S'.tensor) {C C' D D' : FinSemisimpleLinCat.{w, v, u} k}
    (F : C ⟶ C') (G : D ⟶ D') (z : S.tensorObj C D) :
    (S'.tensorHom F G).functor.obj ((e.app (C, D)).functor.obj z) ≅
      (e.app (C', D')).functor.obj ((S.tensorHom F G).functor.obj z) :=
  (appIso (e.naturality (F ×ₘ G)) z).symm

private theorem square_naturality (e : S.tensor ⟶ S'.tensor)
    {C C' D D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (G : D ⟶ D')
    {z z' : S.tensorObj C D} (t : z ⟶ z') :
    (S'.tensorHom F G).functor.map ((e.app (C, D)).functor.map t) ≫ (square e F G z').hom =
      (square e F G z).hom ≫ (e.app (C', D')).functor.map ((S.tensorHom F G).functor.map t) :=
  NatTrans.naturality (e.naturality (F ×ₘ G)).inv t

private theorem square_map₂ (e : S.tensor ⟶ S'.tensor)
    {C C' D D' : FinSemisimpleLinCat.{w, v, u} k} {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F')
    (θ : G ⟶ G') (z : S.tensorObj C D) :
    NatTrans.app (S'.tensor.map₂ (η ×ₘ θ)) ((e.app (C, D)).functor.obj z) ≫
        (square e F' G' z).hom =
      (square e F G z).hom ≫
        (e.app (C', D')).functor.map (NatTrans.app (S.tensor.map₂ (η ×ₘ θ)) z) := by
  have h : (e.app (C', D')).functor.map (NatTrans.app (S.tensor.map₂ (η ×ₘ θ)) z) ≫
      (square e F' G' z).inv = (square e F G z).inv ≫
        NatTrans.app (S'.tensor.map₂ (η ×ₘ θ)) ((e.app (C, D)).functor.obj z) :=
    congrArg (fun t => NatTrans.app t z)
      (e.naturality_naturality (η ×ₘ θ : (F ×ₘ G : (C, D) ⟶ (C', D')) ⟶ (F' ×ₘ G')))
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem square_id (e : S.tensor ⟶ S'.tensor) (C D : FinSemisimpleLinCat.{w, v, u} k)
    (z : S.tensorObj C D) :
    NatTrans.app (S'.tensorIdIso C D).hom ((e.app (C, D)).functor.obj z) =
      (square e (𝟙 C) (𝟙 D) z).hom ≫
        (e.app (C, D)).functor.map (NatTrans.app (S.tensorIdIso C D).hom z) := by
  have h : (square e (𝟙 C) (𝟙 D) z).inv ≫
      NatTrans.app (S'.tensorIdIso C D).hom ((e.app (C, D)).functor.obj z) =
        (e.app (C, D)).functor.map (NatTrans.app (S.tensorIdIso C D).hom z) ≫ 𝟙 _ ≫ 𝟙 _ :=
    congrArg (fun t => NatTrans.app t z) (e.naturality_id (C, D))
  exact (Iso.inv_comp_eq _).1 (h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (Category.comp_id _)))

private theorem square_comp (e : S.tensor ⟶ S'.tensor)
    {C C' C'' D D' D'' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D')
    (G' : D' ⟶ D'') (z : S.tensorObj C D) :
    NatTrans.app (tensorator S'.tensor F F' G G').hom ((e.app (C, D)).functor.obj z) ≫
        (square e (F ≫ F') (G ≫ G') z).hom =
      (S'.tensorHom F' G').functor.map (square e F G z).hom ≫
        (square e F' G' ((S.tensorHom F G).functor.obj z)).hom ≫
          (e.app (C'', D'')).functor.map (NatTrans.app (tensorator S.tensor F F' G G').hom z) := by
  have h : (square e (F ≫ F') (G ≫ G') z).inv ≫
      NatTrans.app (tensorator S'.tensor F F' G G').inv ((e.app (C, D)).functor.obj z) =
      (e.app (C'', D'')).functor.map (NatTrans.app (tensorator S.tensor F F' G G').inv z) ≫ 𝟙 _ ≫
        (square e F' G' ((S.tensorHom F G).functor.obj z)).inv ≫ 𝟙 _ ≫
          (S'.tensorHom F' G').functor.map (square e F G z).inv ≫ 𝟙 _ :=
    congrArg (fun t => NatTrans.app t z) (e.naturality_comp (F ×ₘ G) (F' ×ₘ G'))
  simp only [Category.id_comp, Category.comp_id] at h
  have h' := congrArg Iso.inv (Iso.ext h :
    (square e (F ≫ F') (G ≫ G') z).symm ≪≫
        (appIso (tensorator S'.tensor F F' G G') ((e.app (C, D)).functor.obj z)).symm =
      (e.app (C'', D'')).functor.mapIso (appIso (tensorator S.tensor F F' G G') z).symm ≪≫
        (square e F' G' ((S.tensorHom F G).functor.obj z)).symm ≪≫
          (S'.tensorHom F' G').functor.mapIso (square e F G z).symm)
  exact h'.trans (Category.assoc _ _ _)

private theorem paste {E : Type*} [Category* E] {a b c d d' f : E} {s : a ⟶ b} {t : b ⟶ c}
    {t' : a ⟶ d} {s' : d ⟶ c} {m : c ⟶ f} {m' : d ⟶ d'} {n : d' ⟶ f} (h : s ≫ t = t' ≫ s')
    (h' : s' ≫ m = m' ≫ n) : s ≫ t ≫ m = (t' ≫ m') ≫ n := by
  rw [reassoc_of% h, h', Category.assoc]

/-- A Deligne product is carried along a transformation of tensor homomorphisms that consists of
equivalences. -/
def transport (B : DeligneBox S) (e : S.tensor ⟶ S'.tensor)
    (he : ∀ C D : FinSemisimpleLinCat.{w, v, u} k, (e.app (C, D)).functor.IsEquivalence) :
    DeligneBox S' where
  box C D := B.box C D ⋙ (e.app (C, D)).functor
  isDeligneProduct C D := by
    have := he C D
    have := (S'.tensorObj C D).finiteSemisimple
    exact (B.isDeligneProduct C D).of_equivalences (𝟭 C) (𝟭 D) (e.app (C, D)).functor
      (NatIso.ofComponents fun _ => Iso.refl _)
  boxMap {C C' D D'} F G :=
    NatIso.ofComponents
      (fun p => square e F G (B.pure p.1 p.2) ≪≫
        (e.app (C', D')).functor.mapIso (B.mapPure F G p.1 p.2)) fun {p q} f =>
      paste (square_naturality e F G ((B.box C D).map f))
        ((Functor.map_comp _ _ _).symm.trans ((congrArg (e.app (C', D')).functor.map
          ((B.boxMap F G).hom.naturality f)).trans (Functor.map_comp _ _ _)))
  boxMap_map₂ {C C' D D' F F' G G'} η θ x y :=
    paste (square_map₂ e η θ (B.pure x y))
      ((Functor.map_comp _ _ _).symm.trans ((congrArg (e.app (C', D')).functor.map
        (B.boxMap_map₂ η θ x y)).trans (Functor.map_comp _ _ _)))
  boxMap_id C D x y := (square_id e C D (B.pure x y)).trans
    (congrArg (fun t => _ ≫ (e.app (C, D)).functor.map t) (B.boxMap_id C D x y))
  boxMap_comp {C C' C'' D D' D''} F F' G G' x y := by
    refine (paste ((square_comp e F F' G G' (B.pure x y)).trans (Category.assoc _ _ _).symm)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg (e.app (C'', D'')).functor.map
        (B.boxMap_comp F F' G G' x y)).trans (Functor.map_comp _ _ _)))).trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (square_naturality e F' G' (B.mapPure F G x y).hom).symm))).trans ?_
    refine ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)).trans ?_
    exact congrArg (· ≫ _) (Functor.map_comp _ _ _).symm

/-- **The tensor homomorphisms with a Deligne product.**  Over an algebraically closed field a
tensor homomorphism has a Deligne product exactly when it is equivalent to the one whose values are
the finite formal direct sums of pairs `(x, y)`, with the morphism spaces
`Hom(x, x') ⊗ Hom(y, y')`. -/
theorem nonempty_iff [IsAlgClosed k] (S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)) :
    Nonempty (DeligneBox S) ↔ ∃ e : (Deligne.assocData.{w, v, u} k).tensor ⟶ S.tensor,
      ∀ C D : FinSemisimpleLinCat.{w, v, u} k, (e.app (C, D)).functor.IsEquivalence := by
  constructor
  · rintro ⟨B⟩
    obtain ⟨e, he⟩ := Checks.DeligneProduct.exists_transformation (Deligne.tensorBox k) B
    exact ⟨e, fun C D => (he C D).1⟩
  · rintro ⟨e, he⟩
    exact ⟨(Deligne.tensorBox k).transport e he⟩

end CategoryTheory.FinSemisimpleLinCat.DeligneBox

end
