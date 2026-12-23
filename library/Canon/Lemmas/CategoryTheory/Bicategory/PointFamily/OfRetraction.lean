/-
A projection onto the identity compatible with the points gives a realisation.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Realisation

/-!
# Realisations from a projection

For a family of points with a 1-morphism back, the compatible projection onto the identity
determines a compatible inclusion, provided that it has some section.

* `CategoryTheory.Bicategory.PointFamily.emitHom`: emission as a morphism of families.
* `CategoryTheory.Bicategory.Realisation.nonempty_of_ret`: the realisation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : M} {I : D} {ψ : EndoMap R I} {X : M} (r : PointRetraction R X) {T T' : D}

namespace PointFamily

theorem emit_naturality (W : PointFamily ψ X T) {x y : R ⟶ X} (θ : x ⟶ y) :
    W.functor.map θ ≫ W.emit r y =
      W.emit r x ≫ ψ.functor.map (θ ▷ r.back) ▷ W.functor.obj r.point := by
  rw [← cancel_mono (W.act (y ≫ r.back) r.point).hom]
  simp only [emit, Category.assoc, Iso.inv_hom_id, Category.comp_id, W.act_naturality_left,
    Iso.inv_hom_id_assoc, ← Functor.map_comp]
  congr 1
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  bicategory

/-- Emission as a morphism of families. -/
def emitHom (W : PointFamily ψ X T) :
    W ⟶ ((regular ψ).precomp r.back).postcomp (W.functor.obj r.point) where
  nat :=
    { app := fun x => W.emit r x
      naturality := fun x y θ => W.emit_naturality r θ }
  comm c x := by
    change ψ.functor.obj c ◁ W.emit r x ≫ ((α_ _ _ _).inv ≫
        ((ψ.comp c (x ≫ r.back)).inv ≫ ψ.functor.map (α_ c x r.back).inv) ▷ _) =
      (W.act c x).hom ≫ W.emit r (c ≫ x)
    rw [← cancel_mono (W.act ((c ≫ x) ≫ r.back) r.point).hom]
    simp only [emit, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, W.act_naturality_left]
    have h : (α_ _ _ _).inv ≫ (ψ.comp c (x ≫ r.back)).inv ▷ W.functor.obj r.point ≫
        (W.act (c ≫ x ≫ r.back) r.point).hom =
        ψ.functor.obj c ◁ (W.act (x ≫ r.back) r.point).hom ≫
          (W.act c ((x ≫ r.back) ≫ r.point)).hom ≫
            W.functor.map (α_ c (x ≫ r.back) r.point).inv := by
      rw [← cancel_epi (α_ _ _ _).hom, ← cancel_epi ((ψ.comp c (x ≫ r.back)).hom ▷ _),
        reassoc_of% (W.act_assoc c (x ≫ r.back) r.point)]
      simp [← Functor.map_comp]
    rw [reassoc_of% h]
    simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [W.act_naturality_right_assoc, ← Functor.map_comp]
    congr 2
    bicategory

theorem Hom.absorb_naturality {W W' : PointFamily ψ X T} (Φ : W ⟶ W') (x : R ⟶ X) :
    ψ.functor.obj (x ≫ r.back) ◁ Φ.nat.app r.point ≫ W'.absorb r x =
      W.absorb r x ≫ Φ.nat.app x := by
  simp only [absorb, Φ.comm_assoc, Category.assoc, Φ.nat.naturality]

end PointFamily

/-- **A projection compatible with the points, with some section, gives a realisation.** -/
theorem Realisation.nonempty_of_ret {Y : D} (W : PointFamily ψ X Y) (back : Y ⟶ I)
    (pb : W.postcomp back ≅ (PointFamily.regular ψ).precomp r.back)
    (ret : back ≫ W.functor.obj r.point ⟶ 𝟙 Y) (s₀ : 𝟙 Y ⟶ back ≫ W.functor.obj r.point)
    (hs : s₀ ≫ ret = 𝟙 _)
    (hret : ∀ x : R ⟶ X, W.functor.obj x ◁ ret =
      (α_ _ _ _).inv ≫ pb.hom.nat.app x ▷ W.functor.obj r.point ≫ W.absorb r x ≫ (ρ_ _).inv) :
    Nonempty (Realisation ψ r) := by
  let Φ : W ⟶ W.postcomp (back ≫ W.functor.obj r.point) :=
    W.emitHom r ≫ PointFamily.postcompHom pb.inv _ ≫ (PointFamily.postcompComp W _ _).inv
  have hΦ (x : R ⟶ X) : Φ.nat.app x =
      W.emit r x ≫ pb.inv.nat.app x ▷ W.functor.obj r.point ≫ (α_ _ _ _).hom := rfl
  let sec : 𝟙 Y ⟶ (back ≫ W.functor.obj r.point) := s₀ ≫ back ◁ Φ.nat.app r.point ≫ (α_ _ _ _).inv ≫ ret ▷ (back ≫ W.functor.obj r.point) ≫ (λ_ (back ≫ W.functor.obj r.point)).hom
  have key (x : R ⟶ X) : W.functor.obj x ◁ sec = (ρ_ _).hom ≫ Φ.nat.app x := by
    have hn := PointFamily.Hom.absorb_naturality r Φ x
    rw [PointFamily.absorb_postcomp] at hn
    dsimp only [PointFamily.postcomp_functor_obj] at hn
    calc W.functor.obj x ◁ sec
        = 𝟙 _ ⊗≫ W.functor.obj x ◁ s₀ ⊗≫
            (W.functor.obj x ≫ back) ◁ Φ.nat.app r.point ⊗≫
              (W.functor.obj x ◁ ret) ▷ (back ≫ W.functor.obj r.point) ⊗≫ 𝟙 _ := by
          simp only [sec]; bicategory
      _ = 𝟙 _ ⊗≫ W.functor.obj x ◁ s₀ ⊗≫
            ((W.functor.obj x ≫ back) ◁ Φ.nat.app r.point ≫
              pb.hom.nat.app x ▷ (W.functor.obj r.point ≫ (back ≫ W.functor.obj r.point))) ⊗≫ W.absorb r x ▷ (back ≫ W.functor.obj r.point) ⊗≫ 𝟙 _ := by
          rw [hret]; bicategory
      _ = 𝟙 _ ⊗≫ W.functor.obj x ◁ s₀ ⊗≫ pb.hom.nat.app x ▷ W.functor.obj r.point ⊗≫
            (ψ.functor.obj (x ≫ r.back) ◁ Φ.nat.app r.point ≫ (α_ _ _ _).inv ≫
              W.absorb r x ▷ (back ≫ W.functor.obj r.point)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ W.functor.obj x ◁ s₀ ⊗≫
            ((α_ _ _ _).inv ≫ pb.hom.nat.app x ▷ W.functor.obj r.point ≫ W.absorb r x ≫
              (ρ_ _).inv) ⊗≫ Φ.nat.app x := by
          rw [hn]; bicategory
      _ = 𝟙 _ ⊗≫ W.functor.obj x ◁ (s₀ ≫ ret) ⊗≫ Φ.nat.app x := by
          rw [← hret]; bicategory
      _ = _ := by rw [hs]; bicategory
  refine ⟨⟨Y, W, back, pb, sec, ret, ?_, hret, fun x => by rw [key, hΦ]⟩⟩
  have hp : W.functor.obj r.point ◁ (sec ≫ ret) = 𝟙 (W.functor.obj r.point ≫ 𝟙 Y) := by
    rw [Bicategory.whiskerLeft_comp, key, hΦ, hret]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      PointFamily.inv_hom_app, id_whiskerRight, Category.id_comp, PointFamily.emit_absorb_assoc,
      Iso.hom_inv_id]
  have e (t : 𝟙 Y ⟶ 𝟙 Y) : t =
      𝟙 _ ⊗≫ s₀ ⊗≫ back ◁ (W.functor.obj r.point ◁ t) ⊗≫ ret ⊗≫ 𝟙 _ := by
    symm
    calc 𝟙 _ ⊗≫ s₀ ⊗≫ back ◁ (W.functor.obj r.point ◁ t) ⊗≫ ret ⊗≫ 𝟙 _
        = 𝟙 _ ⊗≫ s₀ ⊗≫ ((back ≫ W.functor.obj r.point) ◁ t ≫ ret ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (s₀ ≫ ret) ⊗≫ t ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
      _ = t := by rw [hs]; bicategory
  rw [e (sec ≫ ret), hp]
  calc _ = 𝟙 _ ⊗≫ (s₀ ≫ ret) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hs]; bicategory

end CategoryTheory.Bicategory

end
