/-
The product of two finite semisimple linear categories and the calculus of cells on pure
tensors.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.DeligneProduct.SumDense
import Canon.Lemmas.DeligneProduct.SumSemisimple

/-!
# Pure tensors and the cells that are identities on them

* `Deligne.prodObj C D`: the Deligne product of two objects of `FinSemisimpleLinCat k`.
* `Deligne.tens P Q`: the family `i ↦ P i ⊠ Q i` of pure tensors.
* `Deligne.MapsTo F P Q`: the 1-cell `F` carries the family `P` to the family `Q`, as an equality
  of functors; instance search computes `Q` from `F` and `P`.
* `Deligne.EqAlong P η`: the components of the 2-cell `η` along `P` are identities up to
  equalities of objects.  Two such cells agree when `P` is dense (`EqAlong.ext`).
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k] {C D E C' D' : FinSemisimpleLinCat.{w, v, u} k}

/-- The Deligne product `C ⊠ D`. -/
noncomputable abbrev prodObj (C D : FinSemisimpleLinCat.{w, v, u} k) : FinSemisimpleLinCat.{w, v, u} k where
  carrier := DeligneSum k C D
  homFinite := ⟨DeligneSum.finiteDimensional_hom k C D
    (Linear.HomFinite.finiteDimensional_hom (k := k))
    (Linear.HomFinite.finiteDimensional_hom (k := k))⟩
  finiteSemisimple := DeligneSum.isFiniteSemisimpleCategory k C D

/-- The 1-cell `C ⊠ D ⟶ E` of a bilinear functor. -/
noncomputable abbrev extendHom (B : C.carrier ⥤ D.carrier ⥤ E.carrier) [IsBilinearCurried k B] :
    prodObj C D ⟶ E where
  functor := DeligneSum.extend (k := k) B

variable {I : Type u} [Category.{v} I]

/-- The pure tensors `P i ⊠ Q i`. -/
noncomputable def tens (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    I ⥤ (prodObj C D).carrier :=
  P.prod' Q ⋙ DeligneSum.box k C D

theorem tens_comp_extend (B : C.carrier ⥤ D.carrier ⥤ E.carrier) [IsBilinearCurried k B]
    (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    tens P Q ⋙ (extendHom B).functor = P.prod' Q ⋙ Functor.uncurry.obj B :=
  congrArg (P.prod' Q ⋙ ·) (DeligneSum.box_comp_extend (k := k) B)

omit [IsAlgClosed k] in
/-- The functor `F` carries the family `P` to the family `Q`. -/
class MapsTo (F : C ⟶ D) (P : I ⥤ C.carrier) (Q : outParam (I ⥤ D.carrier)) : Prop where
  /-- The equality of functors. -/
  eq : P ⋙ F.functor = Q

omit [IsAlgClosed k] in
theorem MapsTo.obj_eq {F : C ⟶ D} {P : I ⥤ C.carrier} {Q : I ⥤ D.carrier} [h : MapsTo F P Q]
    (i : I) : F.functor.obj (P.obj i) = Q.obj i :=
  Functor.congr_obj h.eq i

omit [IsAlgClosed k] in
/-- Where nothing else is known a 1-cell carries a family to its composite with it. -/
instance (priority := 10) mapsToComposite (F : C ⟶ D) (P : I ⥤ C.carrier) :
    MapsTo F P (P ⋙ F.functor) :=
  ⟨rfl⟩

omit [IsAlgClosed k] in
instance mapsToId (P : I ⥤ C.carrier) : MapsTo (𝟙 C) P P := ⟨rfl⟩

omit [IsAlgClosed k] in
instance mapsToComp (F : C ⟶ D) (G : D ⟶ E) (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier)
    (R : I ⥤ E.carrier) [h : MapsTo F P Q] [h' : MapsTo G Q R] : MapsTo (F ≫ G) P R :=
  ⟨(congrArg (· ⋙ G.functor) h.eq).trans h'.eq⟩

/-- The components of `η` along the family `P` are identities, up to equalities of objects. -/
def EqAlong (P : I ⥤ C.carrier) {F G : C ⟶ D} (η : F ⟶ G) : Prop :=
  ∀ i, ∃ h : F.functor.obj (P.obj i) = G.functor.obj (P.obj i),
    NatTrans.app η (P.obj i) = eqToHom h

section EqAlong

omit [IsAlgClosed k]

variable {P : I ⥤ C.carrier} {F G H : C ⟶ D}

/-- Two cells with equal components along a dense family are equal. -/
theorem cell_ext (hP : IsLinearDense k P) {η θ : F ⟶ G}
    (h : ∀ i, NatTrans.app η (P.obj i) = NatTrans.app θ (P.obj i)) : η = θ :=
  hP.ext (F := F.functor) (G := G.functor) h

/-- Two cells that are identities along a dense family are equal. -/
theorem EqAlong.ext (hP : IsLinearDense k P) {η θ : F ⟶ G} (hη : EqAlong P η)
    (hθ : EqAlong P θ) : η = θ :=
  hP.ext (F := F.functor) (G := G.functor) fun i => by
    obtain ⟨h, e⟩ := hη i
    obtain ⟨h', e'⟩ := hθ i
    rw [e, e']

theorem eqAlong_id (P : I ⥤ C.carrier) (F : C ⟶ D) : EqAlong P (𝟙 F) := fun _ => ⟨rfl, rfl⟩

theorem EqAlong.comp {η : F ⟶ G} {θ : G ⟶ H} (hη : EqAlong P η) (hθ : EqAlong P θ) :
    EqAlong P (η ≫ θ) := fun i => by
  obtain ⟨h, e⟩ := hη i
  obtain ⟨h', e'⟩ := hθ i
  refine ⟨h.trans h', ?_⟩
  change NatTrans.app η (P.obj i) ≫ NatTrans.app θ (P.obj i) = _
  rw [e, e', eqToHom_trans]

theorem EqAlong.inv {e : F ≅ G} (h : EqAlong P e.hom) : EqAlong P e.inv := fun i => by
  obtain ⟨h', hh⟩ := h i
  refine ⟨h'.symm, ?_⟩
  have h1 : NatTrans.app e.hom (P.obj i) ≫ NatTrans.app e.inv (P.obj i) = 𝟙 _ :=
    congrArg (fun t => NatTrans.app t (P.obj i)) e.hom_inv_id
  rw [hh] at h1
  rw [← cancel_epi (eqToHom h'), h1, eqToHom_trans, eqToHom_refl]

theorem EqAlong.of_inv {e : F ≅ G} (h : EqAlong P e.inv) : EqAlong P e.hom :=
  EqAlong.inv (e := e.symm) h

theorem EqAlong.trans {e : F ≅ G} {e' : G ≅ H} (h : EqAlong P e.hom) (h' : EqAlong P e'.hom) :
    EqAlong P (e ≪≫ e').hom :=
  h.comp h'

theorem EqAlong.whiskerLeft {Q : I ⥤ D.carrier} {K : C ⟶ D} [MapsTo K P Q] {F G : D ⟶ E}
    {η : F ⟶ G} (h : EqAlong Q η) : EqAlong P (K ◁ η) := fun i => by
  obtain ⟨h', e⟩ := h i
  have hKQ := MapsTo.obj_eq (F := K) (P := P) i
  refine ⟨(congrArg F.functor.obj hKQ).trans (h'.trans (congrArg G.functor.obj hKQ).symm), ?_⟩
  change NatTrans.app η (K.functor.obj (P.obj i)) = _
  have key : ∀ (x y : D.carrier) (hxy : x = y) (h₀ : F.functor.obj y = G.functor.obj y)
      (_ : NatTrans.app η y = eqToHom h₀), NatTrans.app η x =
        eqToHom ((congrArg F.functor.obj hxy).trans (h₀.trans (congrArg G.functor.obj hxy).symm)) :=
    by rintro x _ rfl h₀ e₀; exact e₀
  exact key _ _ hKQ h' e

theorem EqAlong.whiskerRight {η : F ⟶ G} (h : EqAlong P η) (K : D ⟶ E) :
    EqAlong P (η ▷ K) := fun i => by
  obtain ⟨h', e⟩ := h i
  refine ⟨congrArg K.functor.obj h', ?_⟩
  change K.functor.map (NatTrans.app η (P.obj i)) = _
  rw [e, eqToHom_map]

theorem EqAlong.whiskerLeftIso {Q : I ⥤ D.carrier} {K : C ⟶ D} [MapsTo K P Q] {F G : D ⟶ E}
    {e : F ≅ G} (h : EqAlong Q e.hom) : EqAlong P (Bicategory.whiskerLeftIso K e).hom :=
  h.whiskerLeft

theorem EqAlong.whiskerRightIso {e : F ≅ G} (h : EqAlong P e.hom) (K : D ⟶ E) :
    EqAlong P (Bicategory.whiskerRightIso e K).hom :=
  h.whiskerRight K

theorem eqAlong_associator {E' : FinSemisimpleLinCat.{w, v, u} k} (P : I ⥤ C.carrier) (F : C ⟶ D)
    (G : D ⟶ E) (H : E ⟶ E') : EqAlong P (α_ F G H).hom := fun _ => ⟨rfl, rfl⟩

theorem eqAlong_associator_inv {E' : FinSemisimpleLinCat.{w, v, u} k} (P : I ⥤ C.carrier)
    (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ E') : EqAlong P (α_ F G H).inv := fun _ => ⟨rfl, rfl⟩

theorem eqAlong_leftUnitor (P : I ⥤ C.carrier) (F : C ⟶ D) : EqAlong P (λ_ F).hom :=
  fun _ => ⟨rfl, rfl⟩

theorem eqAlong_leftUnitor_inv (P : I ⥤ C.carrier) (F : C ⟶ D) : EqAlong P (λ_ F).inv :=
  fun _ => ⟨rfl, rfl⟩

theorem eqAlong_rightUnitor (P : I ⥤ C.carrier) (F : C ⟶ D) : EqAlong P (ρ_ F).hom :=
  fun _ => ⟨rfl, rfl⟩

theorem eqAlong_rightUnitor_inv (P : I ⥤ C.carrier) (F : C ⟶ D) : EqAlong P (ρ_ F).inv :=
  fun _ => ⟨rfl, rfl⟩

theorem EqAlong.symm {e : F ≅ G} (h : EqAlong P e.hom) : EqAlong P e.symm.hom :=
  h.inv

theorem eqAlong_refl (P : I ⥤ C.carrier) (F : C ⟶ D) : EqAlong P (Iso.refl F).hom :=
  fun _ => ⟨rfl, rfl⟩

end EqAlong

section Lift

omit [IsAlgClosed k]

variable {P : I ⥤ C.carrier} {F G : C ⟶ D}

/-- The invertible cell between two 1-cells which carry a dense family to the same family, with
identities as components along it. -/
noncomputable def pureIso (hP : IsLinearDense k P) {Q : I ⥤ D.carrier} (F G : C ⟶ D)
    [hF : MapsTo F P Q] [hG : MapsTo G P Q] : F ≅ G :=
  Hom.isoMk (hP.liftIso (eqToIso (hF.eq.trans hG.eq.symm)))

theorem eqAlong_pureIso (hP : IsLinearDense k P) {Q : I ⥤ D.carrier} (F G : C ⟶ D)
    [hF : MapsTo F P Q] [hG : MapsTo G P Q] : EqAlong P (pureIso hP F G).hom := fun i =>
  ⟨Functor.congr_obj (hF.eq.trans hG.eq.symm) i,
    (hP.lift_app _ i).trans (eqToHom_app (hF.eq.trans hG.eq.symm) i)⟩

end Lift

end CategoryTheory.FinSemisimpleLinCat.Deligne
