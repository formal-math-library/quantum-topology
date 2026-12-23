/-
An object that realises the points of a retract represents their families.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic

/-!
# Realisations of retracts

Let `X` be a retract of `R` and `ψ` a multiplicative functor from the endomorphisms of `R` to those
of `I`. A realisation of `X` is an object `P` with a family `x̄ : I ⟶ P` of the points `x` of `X`,
a 1-morphism back to `I` that gives `ψ (x ≫ q)` at the point `x`, and 2-morphisms exhibiting its
identity as a direct summand, compatibly with those of `X`. Then the 1-morphisms `P ⟶ T` are
equivalent to the families of the points of `X` in `T`.

## Main definitions and results

* `CategoryTheory.Bicategory.Realisation`: realisations.
* `CategoryTheory.Bicategory.Realisation.restrict`: the family of a 1-morphism out of one.
* `CategoryTheory.Bicategory.Realisation.restrict_isEquivalence`: it is an equivalence.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : M} {I : D} {ψ : EndoMap R I}

namespace PointFamily

variable {X : M} {T T' T'' : D} (r : PointRetraction R X)

/-- Composing twice is composing with the composite. -/
@[simps!, reducible]
def postcompComp (W : PointFamily ψ X T) (g : T ⟶ T') (h : T' ⟶ T'') :
    W.postcomp (g ≫ h) ≅ (W.postcomp g).postcomp h :=
  isoMk (NatIso.ofComponents (fun x => (α_ _ g h).symm) fun θ => by
    change W.functor.map θ ▷ (g ≫ h) ≫ (α_ _ g h).inv = (α_ _ g h).inv ≫ W.functor.map θ ▷ g ▷ h
    bicategory) fun c x => by
    change ψ.functor.obj c ◁ (α_ (W.functor.obj x) g h).inv ≫ (α_ _ _ h).inv ≫
        ((α_ _ _ g).inv ≫ (W.act c x).hom ▷ g) ▷ h =
      ((α_ _ _ _).inv ≫ (W.act c x).hom ▷ (g ≫ h)) ≫ (α_ _ g h).inv
    bicategory

/-- A morphism of families followed by a 1-morphism. -/
@[simps, reducible]
def postcompHom {W W' : PointFamily ψ X T} (Φ : W ⟶ W') (g : T ⟶ T') :
    W.postcomp g ⟶ W'.postcomp g where
  nat :=
    { app := fun x => Φ.nat.app x ▷ g
      naturality := fun x y θ => by
        change W.functor.map θ ▷ g ≫ Φ.nat.app y ▷ g = Φ.nat.app x ▷ g ≫ W'.functor.map θ ▷ g
        rw [← comp_whiskerRight, ← comp_whiskerRight, NatTrans.naturality] }
  comm c x := by
    change ψ.functor.obj c ◁ Φ.nat.app x ▷ g ≫ (α_ _ _ g).inv ≫ (W'.act c x).hom ▷ g =
      ((α_ _ _ g).inv ≫ (W.act c x).hom ▷ g) ≫ Φ.nat.app (c ≫ x) ▷ g
    rw [Category.assoc, ← comp_whiskerRight, ← Φ.comm, comp_whiskerRight]
    bicategory

/-- An isomorphism of families followed by a 1-morphism. -/
@[simps, reducible]
def postcompIso {W W' : PointFamily ψ X T} (e : W ≅ W') (g : T ⟶ T') :
    W.postcomp g ≅ W'.postcomp g where
  hom := postcompHom e.hom g
  inv := postcompHom e.inv g
  hom_inv_id := hom_ext' fun x => by
    change (appIso e x).hom ▷ g ≫ (appIso e x).inv ▷ g = 𝟙 (W.functor.obj x ≫ g)
    rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  inv_hom_id := hom_ext' fun x => by
    change (appIso e x).inv ▷ g ≫ (appIso e x).hom ▷ g = 𝟙 (W'.functor.obj x ≫ g)
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

/-- Absorption as a morphism of families. -/
def absorbHom (W : PointFamily ψ X T) :
    ((regular ψ).precomp r.back).postcomp (W.functor.obj r.point) ⟶ W where
  nat :=
    { app := fun x => W.absorb r x
      naturality := fun x y θ => W.absorb_naturality r θ }
  comm c x := by
    change ψ.functor.obj c ◁ W.absorb r x ≫ (W.act c x).hom =
      ((α_ _ _ _).inv ≫ ((ψ.comp c (x ≫ r.back)).inv ≫ ψ.functor.map (α_ c x r.back).inv) ▷ _) ≫
        W.absorb r (c ≫ x)
    rw [Category.assoc, W.absorb_act r c x]

/-- Emission is natural in the family. -/
@[reassoc]
theorem Hom.emit_naturality {W W' : PointFamily ψ X T} (Φ : W ⟶ W') (x : R ⟶ X) :
    Φ.nat.app x ≫ W'.emit r x =
      W.emit r x ≫ ψ.functor.obj (x ≫ r.back) ◁ Φ.nat.app r.point := by
  simp only [emit, ← Category.assoc, ← Φ.nat.naturality, Iso.comp_inv_eq]
  simp only [Category.assoc, Φ.comm, Iso.inv_hom_id_assoc]

/-- The emission of a composite family. -/
theorem emit_postcomp (W : PointFamily ψ X T) (g : T ⟶ T') (x : R ⟶ X) :
    (W.postcomp g).emit r x = W.emit r x ▷ g ≫ (α_ _ _ _).hom := by
  simp [emit, Category.assoc]

/-- The absorption of a composite family. -/
theorem absorb_postcomp (W : PointFamily ψ X T) (g : T ⟶ T') (x : R ⟶ X) :
    (W.postcomp g).absorb r x = (α_ _ _ _).inv ≫ W.absorb r x ▷ g := by
  simp [absorb]

end PointFamily

/-- A realisation of the retract `X` of `R` along `ψ`. -/
structure Realisation (ψ : EndoMap R I) {X : M} (r : PointRetraction R X) where
  /-- The object. -/
  obj : D
  /-- The images of the points. -/
  points : PointFamily ψ X obj
  /-- The 1-morphism back. -/
  back : obj ⟶ I
  /-- The points followed by the 1-morphism back. -/
  pointsBack : points.postcomp back ≅ (PointFamily.regular ψ).precomp r.back
  /-- The inclusion of the identity. -/
  sec : 𝟙 obj ⟶ back ≫ points.functor.obj r.point
  /-- The projection onto the identity. -/
  ret : back ≫ points.functor.obj r.point ⟶ 𝟙 obj
  sec_ret : sec ≫ ret = 𝟙 (𝟙 obj)
  ret_points (x : R ⟶ X) :
    points.functor.obj x ◁ ret =
      (α_ _ _ _).inv ≫ pointsBack.hom.nat.app x ▷ points.functor.obj r.point ≫
        points.absorb r x ≫ (ρ_ _).inv
  sec_points (x : R ⟶ X) :
    points.functor.obj x ◁ sec =
      (ρ_ _).hom ≫ points.emit r x ≫
        pointsBack.inv.nat.app x ▷ points.functor.obj r.point ≫ (α_ _ _ _).hom

namespace Realisation

variable {X : M} {r : PointRetraction R X} (P : Realisation ψ r) {T : D}

/-- The family of a 1-morphism out of a realisation. -/
@[simps, reducible]
def restrict (T : D) : (P.obj ⟶ T) ⥤ PointFamily ψ X T where
  obj g := P.points.postcomp g
  map γ := P.points.postcompMap γ
  map_id _ := PointFamily.hom_ext' fun _ => Bicategory.whiskerLeft_id _ _
  map_comp _ _ := PointFamily.hom_ext' fun _ => Bicategory.whiskerLeft_comp _ _ _

/-- A 2-morphism out of a realisation, spread from the point. -/
def spread {g g' : P.obj ⟶ T}
    (β : P.points.functor.obj r.point ≫ g ⟶ P.points.functor.obj r.point ≫ g') : g ⟶ g' :=
  (λ_ g).inv ≫ P.sec ▷ g ≫ (α_ _ _ _).hom ≫ P.back ◁ β ≫ (α_ _ _ _).inv ≫ P.ret ▷ g' ≫
    (λ_ g').hom

theorem spread_whiskerLeft {g g' : P.obj ⟶ T} (γ : g ⟶ g') :
    P.spread (P.points.functor.obj r.point ◁ γ) = γ := by
  calc P.spread (P.points.functor.obj r.point ◁ γ)
      = 𝟙 _ ⊗≫ (P.sec ≫ P.ret) ▷ g ⊗≫ γ := by
        rw [spread, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          comp_whiskerRight]
        bicategory
    _ = γ := by rw [P.sec_ret]; bicategory

theorem restrict_faithful : (P.restrict T).Faithful where
  map_injective {g g' γ γ'} h := by
    have h' : P.points.functor.obj r.point ◁ γ = P.points.functor.obj r.point ◁ γ' :=
      congrArg (fun Φ : P.points.postcomp g ⟶ P.points.postcomp g' => Φ.nat.app r.point) h
    rw [← P.spread_whiskerLeft γ, h', P.spread_whiskerLeft]

theorem restrict_full : (P.restrict T).Full where
  map_surjective {g g'} (Φ : P.points.postcomp g ⟶ P.points.postcomp g') := by
    refine ⟨P.spread (Φ.nat.app r.point), PointFamily.hom_ext' fun x => ?_⟩
    change P.points.functor.obj x ◁ P.spread (Φ.nat.app r.point) = Φ.nat.app x
    rw [PointFamily.Hom.emit_comm r Φ x, PointFamily.emit_postcomp, PointFamily.absorb_postcomp]
    dsimp only [PointFamily.postcomp_functor_obj]
    calc P.points.functor.obj x ◁ P.spread (Φ.nat.app r.point)
        = 𝟙 _ ⊗≫ (P.points.functor.obj x ◁ P.sec) ▷ g ⊗≫
            (P.points.functor.obj x ≫ P.back) ◁ Φ.nat.app r.point ⊗≫
              (P.points.functor.obj x ◁ P.ret) ▷ g' ⊗≫ 𝟙 _ := by
          rw [spread]
          bicategory
      _ = 𝟙 _ ⊗≫ P.points.emit r x ▷ g ⊗≫
            (P.pointsBack.inv.nat.app x ▷ (P.points.functor.obj r.point ≫ g) ≫
              (P.points.functor.obj x ≫ P.back) ◁ Φ.nat.app r.point ≫
              P.pointsBack.hom.nat.app x ▷ (P.points.functor.obj r.point ≫ g')) ⊗≫
            P.points.absorb r x ▷ g' ⊗≫ 𝟙 _ := by
          rw [P.sec_points, P.ret_points]
          bicategory
      _ = _ := by
          rw [whisker_exchange, ← comp_whiskerRight_assoc]
          have h : P.pointsBack.inv.nat.app x ≫ P.pointsBack.hom.nat.app x = 𝟙 _ :=
            (PointFamily.appIso P.pointsBack x).inv_hom_id
          rw [h]
          bicategory

/-- The endomorphism whose image realises a family. -/
def cut (W : PointFamily ψ X T) :
    P.back ≫ W.functor.obj r.point ⟶ P.back ≫ W.functor.obj r.point :=
  (λ_ _).inv ≫ P.sec ▷ _ ≫ (α_ _ _ _).hom ≫
    P.back ◁ ((α_ _ _ _).inv ≫ P.pointsBack.hom.nat.app r.point ▷ _ ≫ W.absorb r r.point)

/-- The value of a family out of the candidate for its realisation. -/
def out (W : PointFamily ψ X T) :
    P.points.postcomp (P.back ≫ W.functor.obj r.point) ⟶ W :=
  (PointFamily.postcompComp _ _ _).hom ≫
    PointFamily.postcompHom P.pointsBack.hom _ ≫ W.absorbHom r

/-- The value of a family into the candidate for its realisation. -/
def into (W : PointFamily ψ X T) (x : R ⟶ X) :
    W.functor.obj x ⟶ P.points.functor.obj x ≫ P.back ≫ W.functor.obj r.point :=
  W.emit r x ≫ P.pointsBack.inv.nat.app x ▷ _ ≫ (α_ _ _ _).hom

theorem out_app (W : PointFamily ψ X T) (x : R ⟶ X) :
    (P.out W).nat.app x =
      (α_ _ _ _).inv ≫ P.pointsBack.hom.nat.app x ▷ _ ≫ W.absorb r x := rfl

@[reassoc]
theorem into_out (W : PointFamily ψ X T) (x : R ⟶ X) :
    P.into W x ≫ (P.out W).nat.app x = 𝟙 _ := by
  have h : P.pointsBack.inv.nat.app x ≫ P.pointsBack.hom.nat.app x = 𝟙 _ :=
    (PointFamily.appIso P.pointsBack x).inv_hom_id
  simp only [into, out_app, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h,
    id_whiskerRight, Category.id_comp, PointFamily.emit_absorb]

theorem whiskerLeft_cut (W : PointFamily ψ X T) (x : R ⟶ X) :
    P.points.functor.obj x ◁ P.cut W = (P.out W).nat.app x ≫ P.into W x := by
  set G := W.functor.obj r.point
  have h := PointFamily.Hom.emit_naturality r P.pointsBack.hom x
  rw [PointFamily.emit_postcomp] at h
  have hm : ((PointFamily.regular ψ).precomp r.back).emit r x ▷ G ≫ (α_ _ _ _).hom ≫
      ψ.functor.obj (x ≫ r.back) ◁ W.absorb r r.point = W.absorb r x ≫ W.emit r x := by
    rw [← cancel_mono (W.act (x ≫ r.back) r.point).hom]
    simp only [PointFamily.emit, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      PointFamily.absorb_act, ← W.absorb_naturality r, comp_whiskerRight]
    simp [G]
    rw [← comp_whiskerRight_assoc (ψ.functor.map (α_ (x ≫ r.back) r.point r.back).hom),
      ← Functor.map_comp, Iso.hom_inv_id]
    simp
  calc P.points.functor.obj x ◁ P.cut W
      = 𝟙 _ ⊗≫ (P.points.functor.obj x ◁ P.sec) ▷ (P.back ≫ G) ⊗≫
          (P.points.functor.obj x ≫ P.back) ◁ P.pointsBack.hom.nat.app r.point ▷ G ⊗≫
            (P.points.functor.obj x ≫ P.back) ◁ W.absorb r r.point ⊗≫ 𝟙 _ := by
        rw [cut]
        bicategory
    _ = 𝟙 _ ⊗≫ P.points.emit r x ▷ (P.back ≫ G) ⊗≫
          (P.pointsBack.inv.nat.app x ▷ ((P.points.functor.obj r.point ≫ P.back) ≫ G) ≫
            (P.points.functor.obj x ≫ P.back) ◁
              (P.pointsBack.hom.nat.app r.point ▷ G ≫ W.absorb r r.point)) ⊗≫ 𝟙 _ := by
        rw [P.sec_points]
        bicategory
    _ = 𝟙 _ ⊗≫ (P.points.emit r x ▷ P.back ≫ (α_ _ _ _).hom ≫
          ψ.functor.obj (x ≫ r.back) ◁ P.pointsBack.hom.nat.app r.point) ▷ G ⊗≫
          ψ.functor.obj (x ≫ r.back) ◁ W.absorb r r.point ⊗≫
            P.pointsBack.inv.nat.app x ▷ G ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [PointFamily.regular_functor]
        bicategory
    _ = 𝟙 _ ⊗≫ P.pointsBack.hom.nat.app x ▷ G ⊗≫
          (((PointFamily.regular ψ).precomp r.back).emit r x ▷ G ≫ (α_ _ _ _).hom ≫
            ψ.functor.obj (x ≫ r.back) ◁ W.absorb r r.point) ⊗≫
          P.pointsBack.inv.nat.app x ▷ G ⊗≫ 𝟙 _ := by
        rw [← Category.assoc (_ ▷ P.back), ← h]
        simp only [PointFamily.regular_functor]
        bicategory
    _ = _ := by
        rw [hm, out_app, into]
        bicategory

theorem cut_idem (W : PointFamily ψ X T) : P.cut W ≫ P.cut W = P.cut W := by
  have h : P.points.functor.obj r.point ◁ (P.cut W ≫ P.cut W) =
      P.points.functor.obj r.point ◁ P.cut W := by
    rw [Bicategory.whiskerLeft_comp, whiskerLeft_cut, Category.assoc, into_out_assoc]
  rw [← P.spread_whiskerLeft (P.cut W ≫ P.cut W), h, P.spread_whiskerLeft]

theorem restrict_essSurj (hT : IsIdempotentComplete (P.obj ⟶ T)) : (P.restrict T).EssSurj where
  mem_essImage W := by
    obtain ⟨g, ι, π, hιπ, hπι⟩ := hT.idempotents_split _ _ (P.cut_idem W)
    have hx (x : R ⟶ X) : IsIso ((P.points.postcompMap ι ≫ P.out W).nat.app x) := by
      refine ⟨P.into W x ≫ P.points.functor.obj x ◁ π, ?_, ?_⟩
      · change (P.points.functor.obj x ◁ ι ≫ (P.out W).nat.app x) ≫ _ = 𝟙 _
        rw [Category.assoc, ← Category.assoc ((P.out W).nat.app x), ← whiskerLeft_cut,
          ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, ← hπι, Category.assoc,
          hιπ, Category.comp_id, hιπ, Bicategory.whiskerLeft_id]
      · change (P.into W x ≫ _) ≫ P.points.functor.obj x ◁ ι ≫ (P.out W).nat.app x = 𝟙 _
        rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hπι, whiskerLeft_cut,
          Category.assoc, into_out_assoc, into_out]
    have := NatIso.isIso_of_isIso_app (P.points.postcompMap ι ≫ P.out W).nat
    exact ⟨g, ⟨PointFamily.isoMk (asIso (P.points.postcompMap ι ≫ P.out W).nat)
      (P.points.postcompMap ι ≫ P.out W).comm⟩⟩

/-- **1-morphisms out of a realisation are families of points.** -/
theorem restrict_isEquivalence (hT : IsIdempotentComplete (P.obj ⟶ T)) :
    (P.restrict T).IsEquivalence where
  faithful := P.restrict_faithful
  full := P.restrict_full
  essSurj := P.restrict_essSurj hT

end Realisation

end CategoryTheory.Bicategory

end
