/-
The 2-category of locally presentable linear categories inside its ∞-operad.
-/
import Canon.Lemmas.PrOperad.Simplices

/-!
# The one-member families of the ∞-operad of locally presentable linear categories

The simplicial set `PrTensor.PrOp k` is the coherent nerve of the (2,1)-category of finite families
of categories, and `CategoryTheory.PrPith k` is the bicategory of the categories themselves.  The
families with one member, with the morphisms that use it, are this bicategory.

## Main results

* `Checks.PrOperadPith.toFamily`: the functors between the groupoids of morphisms, which are full,
  faithful and compatible with composition.
* `Checks.PrOperadPith.range_toFamily`: their values.
* `Checks.PrOperadPith.exists_two_simplex_iff`: the triangles of one-member families.
-/

open CategoryTheory Bicategory PrTensor PrOp.Fam Simplicial

namespace Checks.PrOperadPith

universe w

variable {k : Type w} [CommRing k]

/-- A cocontinuous linear functor as a morphism of families with one member, and a natural
isomorphism as one of morphisms of families. -/
def toFamily (C D : (PrPith.{w, w, w + 1} k).1) : (C ⟶ D) ⥤ (single C.as ⟶ single D.as) where
  obj F := Hom.ofFunctor F.of.functor ⟨F.of.additive, F.of.linear, F.of.preservesColimits⟩
  map η := Hom.homMk rfl (NatIso.pi' fun _ =>
    Functor.isoWhiskerLeft (Pi.eval (fun i => (single C.as).cat i) 0)
      ⟨η.iso.hom, η.iso.inv, η.iso.hom_inv_id, η.iso.inv_hom_id⟩)

/-- The functor is faithful. -/
instance faithful (C D : (PrPith.{w, w, w + 1} k).1) : (toFamily C D).Faithful where
  map_injective {_ _} _ _ h := Pith.hom₂_ext _ (NatTrans.ext (funext fun c => congrFun
    (NatTrans.congr_app (congrArg Iso.hom (congrArg Subtype.val h)) fun _ => c) 0))

/-- The functor is full. -/
instance full (C D : (PrPith.{w, w, w + 1} k).1) : (toFamily C D).Full where
  map_surjective {F G} α := by
    let e : F.of.functor ≅ G.of.functor := Functor.isoWhiskerLeft
      (Functor.pi' fun _ : Fin 1 => 𝟭 C.as.carrier : C.as.carrier ⥤ (single C.as).total)
        (Functor.isoWhiskerRight α.1 (Pi.eval _ 0))
    refine ⟨⟨Pr.Hom.mkIso e⟩, hom₂_ext (NatTrans.ext (funext fun x => funext fun i => ?_))⟩
    obtain ⟨c, rfl⟩ : ∃ c, x = fun _ => c :=
      ⟨x 0, funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The morphisms of families that come from functors are those that use their member. -/
theorem range_toFamily (C D : (PrPith.{w, w, w + 1} k).1) :
    Set.range (toFamily C D).obj = {f | Hom.index f 0 = some 0} := by
  ext f
  constructor
  · rintro ⟨F, rfl⟩
    rfl
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := Hom.additive_linear_preservesColimits_toFunctor f h
    exact ⟨⟨⟨Hom.toFunctor f⟩⟩, Hom.ofFunctor_toFunctor f h⟩

/-- Different functors give different morphisms. -/
theorem toFamily_injective (C D : (PrPith.{w, w, w + 1} k).1) :
    Function.Injective (toFamily C D).obj := by
  rintro ⟨⟨F⟩⟩ ⟨⟨G⟩⟩ h
  obtain rfl : F = G := congrArg Hom.toFunctor h
  rfl

/-- The identity functor is the identity of the family. -/
theorem toFamily_id (C : (PrPith.{w, w, w + 1} k).1) : (toFamily C C).obj (𝟙 C) = 𝟙 _ :=
  Hom.ofFunctor_id C.as

/-- An equality of morphisms of families gives an equality of functors. -/
theorem eqToHom_hom {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).1.hom = eqToHom (congrArg Hom.functor h) := by
  subst h
  rfl

/-- Composition of functors and of natural isomorphisms is that of families. -/
theorem toFamily_comp (C D E : (PrPith.{w, w, w + 1} k).1) :
    (toFamily C D).prod (toFamily D E) ⋙ compFunctor _ _ _ =
      Functor.uncurry.obj (precomposing C D E) ⋙ toFamily C E := by
  refine CategoryTheory.Functor.ext (fun _ => Hom.ext' rfl rfl) fun p q η => hom₂_ext ?_
  rw [hom₂_comp_val, hom₂_comp_val, Iso.trans_hom, Iso.trans_hom, eqToHom_hom, eqToHom_hom]
  refine NatTrans.ext (funext fun x => funext fun i => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (NatTrans.naturality η.2.iso.hom (NatTrans.app η.1.iso.hom (x 0))).symm

/-- **The triangles of one-member families are the 2-cells.** There is a triangle with the edges of
`F`, `G` and `H` exactly when `H` is isomorphic to the composite of `F` and `G`. -/
theorem exists_two_simplex_iff {C D E : (PrPith.{w, w, w + 1} k).1} (F : C ⟶ D) (G : D ⟶ E)
    (H : C ⟶ E) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = PrOp.edge ((toFamily C D).obj F) ∧
      (PrOp.{w} k).δ 0 σ = PrOp.edge ((toFamily D E).obj G) ∧
        (PrOp.{w} k).δ 1 σ = PrOp.edge ((toFamily C E).obj H)) ↔ Nonempty (F ≫ G ⟶ H) := by
  refine (PrOp.exists_two_simplex_iff_comp _ _ _).trans ((nonempty_hom_iff _ _).symm.trans ?_)
  have h : (toFamily C D).obj F ≫ (toFamily D E).obj G = (toFamily C E).obj (F ≫ G) :=
    CategoryTheory.Functor.congr_obj (toFamily_comp C D E) (F, G)
  rw [h]
  exact ⟨fun ⟨α⟩ => ⟨(toFamily C E).preimage (Groupoid.inv α)⟩,
    fun ⟨η⟩ => ⟨Groupoid.inv ((toFamily C E).map η)⟩⟩

end Checks.PrOperadPith
