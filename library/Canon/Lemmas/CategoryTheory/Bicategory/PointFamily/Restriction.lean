/-
Transformations determined by their restriction along an equivalence on endomorphisms.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Restriction of transformations to a generator

A transformation whose component at `R` is an equivalence has equivalences as components at all
retracts of `R`. A transformation given along a pseudofunctor that is an equivalence on the
endomorphisms of a point whose image generates extends.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_app_of_retraction`
* `CategoryTheory.Bicategory.PointTrans.exists_trans_of_comp`
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {R X : M} (θ : F ⟶ F')

/-- A square of a transformation followed by a 1-morphism. -/
def pointConj (x : R ⟶ X) {T : D} (g : F'.obj X ⟶ T) :
    θ.app R ≫ F'.map x ≫ g ≅ F.map x ≫ θ.app X ≫ g :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality x).symm g ≪≫ α_ _ _ _

theorem pointConj_natural (x : R ⟶ X) {T : D} {g h : F'.obj X ⟶ T} (μ : g ⟶ h) :
    θ.app R ◁ F'.map x ◁ μ ≫ (pointConj θ x h).hom =
      (pointConj θ x g).hom ≫ F.map x ◁ θ.app X ◁ μ := by
  simp only [pointConj, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

variable (r : PointRetraction R X) (hR : Bicategory.IsEquivalence (θ.app R))

include r hR

theorem whiskerLeft_app_injective {T : D} {g h : F'.obj X ⟶ T} {μ μ' : g ⟶ h}
    (e : θ.app X ◁ μ = θ.app X ◁ μ') : μ = μ' := by
  obtain ⟨w, -, ⟨ε⟩⟩ := hR
  refine PointTrans.hom_ext_point r (eq_of_whiskerLeft ε ?_)
  rw [← cancel_mono (pointConj θ r.point h).hom, pointConj_natural, pointConj_natural, e]

theorem exists_whiskerLeft_app_eq {T : D} {g h : F'.obj X ⟶ T}
    (ν : θ.app X ≫ g ⟶ θ.app X ≫ h) : ∃ μ : g ⟶ h, θ.app X ◁ μ = ν := by
  obtain ⟨w, ⟨u⟩, ⟨ε⟩⟩ := hR
  have hs (x : R ⟶ X) : ∃ μ : F'.map x ≫ g ⟶ F'.map x ≫ h, θ.app R ◁ μ =
      (pointConj θ x g).hom ≫ F.map x ◁ ν ≫ (pointConj θ x h).inv :=
    (precompEquivalenceOfIso u ε T).functor.map_surjective _
  choose μ hμ using hs
  let Φ : (PointFamily.image F' R X).postcomp g ⟶ (PointFamily.image F' R X).postcomp h :=
    { nat :=
        { app := μ
          naturality := fun x y η => eq_of_whiskerLeft ε (by
            change θ.app R ◁ (F'.map₂ η ▷ g ≫ μ y) = θ.app R ◁ (μ x ≫ F'.map₂ η ▷ h)
            have e (k : F'.obj X ⟶ T) : θ.app R ◁ F'.map₂ η ▷ k ≫ (pointConj θ y k).hom =
                (pointConj θ x k).hom ≫ F.map₂ η ▷ (θ.app X ≫ k) := by
              have hn : θ.app R ◁ F'.map₂ η ≫ (θ.naturality y).inv =
                  (θ.naturality x).inv ≫ F.map₂ η ▷ θ.app X := by
                rw [Iso.comp_inv_eq, Category.assoc, θ.naturality_naturality,
                  Iso.inv_hom_id_assoc]
              simp only [pointConj, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
                Category.assoc]
              rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hn]
              simp
            rw [← cancel_mono (pointConj θ y h).hom]
            simp only [Bicategory.whiskerLeft_comp, Category.assoc, hμ, Iso.inv_hom_id,
              Category.comp_id, e, Iso.inv_hom_id_assoc, reassoc_of% (e g), whisker_exchange]) }
      comm := fun c x => eq_of_whiskerLeft ε (by
        change θ.app R ◁ (F'.map c ◁ μ x ≫ (α_ _ _ _).inv ≫ (F'.mapComp c x).inv ▷ h) =
          θ.app R ◁ (((α_ _ _ _).inv ≫ (F'.mapComp c x).inv ▷ g) ≫ μ (c ≫ x))
        have hn : (θ.naturality (c ≫ x)).inv =
            θ.app R ◁ (F'.mapComp c x).hom ≫ (α_ _ _ _).inv ≫ (θ.naturality c).inv ▷ F'.map x ≫
              (α_ _ _ _).hom ≫ F.map c ◁ (θ.naturality x).inv ≫ (α_ _ _ _).inv ≫
                (F.mapComp c x).inv ▷ θ.app X := by
          rw [← cancel_epi (θ.naturality (c ≫ x)).hom, Iso.hom_inv_id,
            reassoc_of% (θ.naturality_comp c x)]
          simp [← Bicategory.whiskerLeft_comp_assoc]
        have e (k : F'.obj X ⟶ T) :
            θ.app R ◁ ((α_ _ _ _).inv ≫ (F'.mapComp c x).inv ▷ k) ≫
              (pointConj θ (c ≫ x) k).hom =
            (α_ _ _ _).inv ≫ (θ.naturality c).inv ▷ (F'.map x ≫ k) ≫ (α_ _ _ _).hom ≫
              F.map c ◁ (pointConj θ x k).hom ≫ (α_ _ _ _).inv ≫
                (F.mapComp c x).inv ▷ (θ.app X ≫ k) := by
          simp only [pointConj, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, hn,
            comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
            ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
            id_whiskerRight, Category.id_comp]
          bicategory
        rw [← cancel_mono (pointConj θ (c ≫ x) h).hom, Bicategory.whiskerLeft_comp,
          Category.assoc, e, Bicategory.whiskerLeft_comp, Category.assoc, hμ]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [reassoc_of% (e g), ← whisker_exchange, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right_assoc,
          ← Bicategory.whiskerLeft_comp_assoc (F.map c), hμ, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Bicategory.whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_right_assoc]) }
  have := (Realisation.image F' r).restrict_full (T := T)
  obtain ⟨m, hm⟩ := ((Realisation.image F' r).restrict T).map_surjective Φ
  have hm' : F'.map r.point ◁ m = μ r.point :=
    congrArg (fun Ψ : (PointFamily.image F' R X).postcomp g ⟶
      (PointFamily.image F' R X).postcomp h => Ψ.nat.app r.point) hm
  refine ⟨m, PointTrans.hom_ext_point r ?_⟩
  rw [← cancel_epi (pointConj θ r.point g).hom, ← pointConj_natural, hm', hμ]
  simp

/-- **A transformation invertible at a generator is invertible at its retracts.** -/
theorem isEquivalence_app_of_retraction (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) :
    Bicategory.IsEquivalence (θ.app X) := by
  obtain ⟨w, ⟨u⟩, ⟨ε⟩⟩ := hR
  have hR' : Bicategory.IsEquivalence (θ.app R) := ⟨w, ⟨u⟩, ⟨ε⟩⟩
  -- the identity is a retract of a 1-morphism through `θ`
  let g₀ : F'.obj X ⟶ F.obj X := F'.map r.back ≫ w ≫ F.map r.point
  let e : θ.app X ≫ g₀ ≅ F.map (r.back ≫ r.point) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality r.back).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso u.symm _ ≪≫ λ_ _) ≪≫
        (F.mapComp r.back r.point).symm
  let i : 𝟙 (F.obj X) ⟶ θ.app X ≫ g₀ := (F.mapId X).inv ≫ F.map₂ r.sec ≫ e.inv
  let p : θ.app X ≫ g₀ ⟶ 𝟙 (F.obj X) := e.hom ≫ F.map₂ r.ret ≫ (F.mapId X).hom
  have hip : i ≫ p = 𝟙 _ := by simp [i, p, ← PrelaxFunctor.map₂_comp_assoc, r.sec_ret]
  obtain ⟨q, hq⟩ := exists_whiskerLeft_app_eq θ r hR' (p ≫ i)
  have hqq : q ≫ q = q := whiskerLeft_app_injective θ r hR' (by
    rw [Bicategory.whiskerLeft_comp, hq, Category.assoc, reassoc_of% hip])
  have := hD (F'.obj X) (F.obj X)
  obtain ⟨g, j, s, hjs, hsj⟩ := IsIdempotentComplete.idempotents_split g₀ q hqq
  let v : 𝟙 (F.obj X) ≅ θ.app X ≫ g :=
    { hom := i ≫ θ.app X ◁ s
      inv := θ.app X ◁ j ≫ p
      hom_inv_id := by
        rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hsj, hq]
        simp [hip]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc p, ← hq, ← Bicategory.whiskerLeft_comp,
          ← Bicategory.whiskerLeft_comp, ← hsj, Category.assoc, hjs, Category.comp_id,
          hjs, Bicategory.whiskerLeft_id] }
  let c : θ.app X ≫ g ≫ θ.app X ≅ θ.app X ≫ 𝟙 (F'.obj X) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso v.symm _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  obtain ⟨a, ha⟩ := exists_whiskerLeft_app_eq θ r hR' c.hom
  obtain ⟨b, hb⟩ := exists_whiskerLeft_app_eq θ r hR' c.inv
  refine ⟨g, ⟨v⟩, ⟨⟨a, b, whiskerLeft_app_injective θ r hR' ?_,
    whiskerLeft_app_injective θ r hR' ?_⟩⟩⟩ <;>
  simp [ha, hb]

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.PointTrans

variable {A : Type u} [Bicategory.{w, v} A] {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] {F F' : M ⥤ᵖ D}

/-- A square conjugated along an isomorphism. -/
def conjSquare {b : M} {u : F.obj b ⟶ F'.obj b} {m c : b ⟶ b} (e : m ≅ c)
    (n : F.map m ≫ u ≅ u ≫ F'.map m) : F.map c ≫ u ≅ u ≫ F'.map c :=
  whiskerRightIso (F.map₂Iso e.symm) u ≪≫ n ≪≫ whiskerLeftIso u (F'.map₂Iso e)

/-- Conjugated squares are natural. -/
theorem conjSquare_natural {b : M} {u : F.obj b ⟶ F'.obj b} {m m' c d : b ⟶ b} {e : m ≅ c}
    {e' : m' ≅ d} {n : F.map m ≫ u ≅ u ≫ F'.map m} {n' : F.map m' ≫ u ≅ u ≫ F'.map m'}
    {η : c ⟶ d} {μ : m ⟶ m'} (hμ : μ ≫ e'.hom = e.hom ≫ η)
    (hn : F.map₂ μ ▷ u ≫ n'.hom = n.hom ≫ u ◁ F'.map₂ μ) :
    F.map₂ η ▷ u ≫ (conjSquare e' n').hom = (conjSquare e n).hom ≫ u ◁ F'.map₂ η := by
  have hη : η = e.inv ≫ μ ≫ e'.hom := by simp [hμ]
  have hμ' : F'.map₂ μ ≫ F'.map₂ e'.hom = F'.map₂ e.hom ≫ F'.map₂ η := by
    rw [← PrelaxFunctor.map₂_comp, hμ, PrelaxFunctor.map₂_comp]
  simp only [conjSquare, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.symm_hom, Category.assoc, ← Bicategory.whiskerLeft_comp,
    ← hμ']
  rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, show η ≫ e'.inv = e.inv ≫ μ by
    rw [hη]; simp, PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, reassoc_of% hn,
    Bicategory.whiskerLeft_comp]

/-- Conjugated squares compose. -/
theorem conjSquare_comp {b : M} {u : F.obj b ⟶ F'.obj b} {m m' mm c d : b ⟶ b} (e : m ≅ c)
    (e' : m' ≅ d) (i : mm ≅ m ≫ m') (n : F.map m ≫ u ≅ u ≫ F'.map m)
    (n' : F.map m' ≫ u ≅ u ≫ F'.map m') (nn : F.map mm ≫ u ≅ u ≫ F'.map mm)
    (h : nn.hom ≫ u ◁ (F'.map₂ i.hom ≫ (F'.mapComp m m').hom) =
      (F.map₂ i.hom ≫ (F.mapComp m m').hom) ▷ u ≫ (α_ _ _ _).hom ≫ F.map m ◁ n'.hom ≫
        (α_ _ _ _).inv ≫ n.hom ▷ F'.map m' ≫ (α_ _ _ _).hom) :
    (conjSquare (i ≪≫ whiskerRightIso e m' ≪≫ whiskerLeftIso c e') nn).hom ≫
        u ◁ (F'.mapComp c d).hom =
      (F.mapComp c d).hom ▷ u ≫ (α_ _ _ _).hom ≫ F.map c ◁ (conjSquare e' n').hom ≫
        (α_ _ _ _).inv ≫ (conjSquare e n).hom ▷ F'.map d ≫ (α_ _ _ _).hom := by
  have h' : nn.hom ≫ u ◁ F'.map₂ i.hom =
      (F.map₂ i.hom ≫ (F.mapComp m m').hom) ▷ u ≫ (α_ _ _ _).hom ≫ F.map m ◁ n'.hom ≫
        (α_ _ _ _).inv ≫ n.hom ▷ F'.map m' ≫ (α_ _ _ _).hom ≫ u ◁ (F'.mapComp m m').inv := by
    rw [← cancel_mono (u ◁ (F'.mapComp m m').hom)]
    simpa using h
  simp only [conjSquare, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂_comp, Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% h']
  simp
  rw [← comp_whiskerRight_assoc (F.map₂ i.inv), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp, inv_hom_whiskerRight_assoc,
    associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,
    associator_inv_naturality_right_assoc (F.map c) u (F'.map₂ e'.hom), whisker_exchange_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp u (F'.map m ◁ F'.map₂ e'.hom), whisker_exchange,
    Bicategory.whiskerLeft_comp]

variable (J : A ⥤ᵖ M) (a : A) [(J.mapFunctor a a).IsEquivalence] (t : J.comp F ⟶ J.comp F')

/-- A transformation along an equivalence on endomorphisms, on the endomorphisms. -/
def ofComp : PointTrans (J.obj a) F F' where
  app := t.app a
  naturality c :=
    conjSquare ((J.mapFunctor a a).objObjPreimageIso c : J.map _ ≅ c) (t.naturality _)
  naturality_naturality {c d} η := by
    obtain ⟨μ, hμ⟩ := (J.mapFunctor a a).map_surjective
      (((J.mapFunctor a a).objObjPreimageIso c).hom ≫ η ≫
        ((J.mapFunctor a a).objObjPreimageIso d).inv)
    have hμ' : (J.mapFunctor a a).map μ ≫ ((J.mapFunctor a a).objObjPreimageIso d).hom =
        ((J.mapFunctor a a).objObjPreimageIso c).hom ≫ η := by rw [hμ]; simp
    exact conjSquare_natural (μ := J.map₂ μ) hμ' (t.naturality_naturality μ)
  naturality_comp c d := by
    let ec : J.map _ ≅ c := (J.mapFunctor a a).objObjPreimageIso c
    let ed : J.map _ ≅ d := (J.mapFunctor a a).objObjPreimageIso d
    let ecd : J.map _ ≅ c ≫ d := (J.mapFunctor a a).objObjPreimageIso (c ≫ d)
    let e' := J.mapComp _ _ ≪≫ whiskerRightIso ec _ ≪≫ whiskerLeftIso c ed
    obtain ⟨μ, hμ⟩ := (J.mapFunctor a a).map_surjective (ecd.hom ≫ e'.inv)
    have hμ' : J.map₂ μ ≫ e'.hom = ecd.hom ≫ 𝟙 _ := by
      rw [show J.map₂ μ = _ from hμ]
      simp
    have h := conjSquare_natural (F := F) (F' := F') (b := J.obj a) (u := t.app a) (e := ecd)
      (e' := e') (η := 𝟙 (c ≫ d))
      (n := t.naturality ((J.mapFunctor a a).objPreimage (c ≫ d)))
      (n' := t.naturality ((J.mapFunctor a a).objPreimage c ≫ (J.mapFunctor a a).objPreimage d))
      (μ := J.map₂ μ) hμ' (t.naturality_naturality μ)
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp,
      Bicategory.whiskerLeft_id, Category.comp_id] at h
    rw [← h]
    exact conjSquare_comp ec ed (J.mapComp _ _) (t.naturality _) (t.naturality _)
      (t.naturality _) (t.naturality_comp _ _)

theorem exists_trans_of_comp (r : ∀ X, PointRetraction (J.obj a) X)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (h : IsEquivalence (t.app a)) :
    ∃ θ : F ⟶ F', ∀ X, IsEquivalence (θ.app X) := by
  let P := ofComp J a t
  refine ⟨P.extend r hD, fun X =>
    Pseudofunctor.StrongTrans.isEquivalence_app_of_retraction _ (r X) ?_ hD⟩
  change IsEquivalence (P.component r hD (J.obj a))
  exact IsEquivalence.of_iso (((λ_ _).symm ≪≫ whiskerRightIso (F.mapId _).symm _ ≪≫ P.square r hD (𝟙 _) ≪≫
    whiskerLeftIso _ (F'.mapId _) ≪≫ ρ_ _).symm) h

end CategoryTheory.Bicategory.PointTrans

end
