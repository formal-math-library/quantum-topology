import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcRigid
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CircleOperations
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.RotationCells
import Canon.Lemmas.CobordismLow.SlidPowers

/-!
# Rotations of framed circles lie over identities

A slide of an endomorphism past two 1-morphisms without automorphisms is the identity as soon as
the endomorphism is isomorphic to the identity, since there is then only one invertible cell for
each half. A rotation of a circle of slid powers is such a slide, so under its value among framed
bordisms lies an identity.

## Main results

* `CobordismLow.SlidPowers.exists_rotate_eq_slide`: a rotation is a slide.
* `CobordismLow.SlidPowers.underlies_rotate`: the values of rotations lie over identities.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

/-- Having no oriented automorphisms is invariant under framed isomorphisms. -/
theorem FramedBordism.rigid_oriented_of_iso {X Y : FramedPoints} {M N : X ⟶ Y} (e : M ≅ N)
    (h : ∀ t : FramedBordism.oriented N ⟶ FramedBordism.oriented N, IsIso t → t = 𝟙 _)
    (t : FramedBordism.oriented M ⟶ FramedBordism.oriented M) (ht : IsIso t) : t = 𝟙 _ :=
  eq_id_of_isIso_of_iso ((orientedFunctor X Y).mapIso e) h t ht

/-- The oriented bordism under an isomorph of turned lines is isomorphic to the identity. -/
theorem FramedBordism.nonempty_oriented_iso_id {Y : FramedPoints} {M : Y ⟶ Y} {k : ℤ}
    (e : M ≅ (FramedBordism.turnedLine Y k : Y ⟶ Y)) :
    Nonempty (FramedBordism.oriented M ≅ 𝟙 Y.orientedPoints) := by
  let l : (FramedBordism.cylinder Y 1 zero_le_one : Y ⟶ Y) ≅ 𝟙 Y :=
    FramedTwoCell.shapeIso (FramedBordism.cylinder Y 1 zero_le_one) (FramedBordism.id Y) rfl
  exact ⟨(orientedFunctor Y Y).mapIso e ≪≫ eqToIso (FramedBordism.oriented_turnedLine Y k) ≪≫
    (orientedFunctor Y Y).mapIso l ≪≫ eqToIso (FramedBordism.oriented_id Y)⟩

section Slide

variable {B : Type u} [Bicategory.{w, v} B] {o P o' : B}

/-- A slide past 1-morphisms without automorphisms is the identity. -/
theorem slide_eq_id {c : o ⟶ P} {v : P ⟶ o'} {p : P ⟶ P} (ι : p ≅ 𝟙 P)
    (rc : ∀ t : c ⟶ c, IsIso t → t = 𝟙 c) (rv : ∀ t : v ⟶ v, IsIso t → t = 𝟙 v)
    (x : c ≅ c ≫ p) (s : p ≫ v ≅ v) :
    x.hom ▷ v ≫ (α_ c p v).hom ≫ c ◁ s.hom = 𝟙 (c ≫ v) := by
  have hx := rc ((x ≪≫ whiskerLeftIso c ι ≪≫ ρ_ c).hom) inferInstance
  have hs := rv (((λ_ v).symm ≪≫ whiskerRightIso ι.symm v ≪≫ s).hom) inferInstance
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hx hs
  have hx' : x.hom = (ρ_ c).inv ≫ c ◁ ι.inv := by
    rw [← cancel_mono (c ◁ ι.hom ≫ (ρ_ c).hom), hx]
    simp
  have hs' : s.hom = ι.hom ▷ v ≫ (λ_ v).hom := by
    rw [← cancel_epi ((λ_ v).inv ≫ ι.inv ▷ v), Category.assoc, hs]
    simp
  rw [hx', hs']
  calc _ = 𝟙 (c ≫ v) ⊗≫ c ◁ (ι.inv ≫ ι.hom) ▷ v ⊗≫ 𝟙 (c ≫ v) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Slide

namespace SlidPowers

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o} (S : SlidPowers ev)
  {L : o ⟶ P} (adj : L ⊣ ev)

/-- The mate of a slide is invertible. -/
theorem isIso_turn (k : ℤ) : IsIso (S.turn adj k) := by
  have key : ∀ m : ℤ, ∃ Y : L ≫ S.pow (m, m) ⟶ L,
      S.turn adj m ≫ Y = 𝟙 L ∧ ∃ i : (L ≫ S.pow (-m, -m)) ≫ S.pow (m, m) ≅ L,
        Y = S.turn adj (-m) ▷ S.pow (m, m) ≫ i.hom := by
    intro m
    have h : ((-m, -m) : ℤ × ℤ) + (m, m) = (0, 0) := by simp
    refine ⟨_, ?_, α_ _ _ _ ≪≫ whiskerLeftIso L (S.add h ≪≫ S.zero) ≪≫ ρ_ L, rfl⟩
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (S.turn_add adj h), turn_zero]
    simp
  obtain ⟨Y, hY, i, hYi⟩ := key k
  obtain ⟨Y', hY', -⟩ := key (-k)
  have hm : Mono Y := by
    have : IsSplitMono (S.turn adj (-k) ▷ S.pow (k, k)) :=
      IsSplitMono.mk' ⟨Y' ▷ S.pow (k, k), by rw [← comp_whiskerRight, hY', id_whiskerRight]⟩
    rw [hYi]
    infer_instance
  exact ⟨⟨Y, hY, by rw [← cancel_mono Y, Category.assoc, hY, Category.comp_id, Category.id_comp]⟩⟩

/-- A rotation is a slide of a power past the coevaluation followed by a power and the
evaluation. -/
theorem exists_rotate_eq_slide (k n : ℤ) :
    ∃ x : L ≫ S.pow (n, 0) ≅ (L ≫ S.pow (n, 0)) ≫ S.pow (k, k),
      S.rotate adj k n = x.hom ▷ ev ≫ (α_ _ _ _).hom ≫ (L ≫ S.pow (n, 0)) ◁ (S.slide k).hom := by
  have := S.isIso_turn adj k
  refine ⟨whiskerRightIso (asIso (S.turn adj k)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso L (S.swap (k, k) (n, 0)) ≪≫ (α_ _ _ _).symm, ?_⟩
  simp only [rotate, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    asIso_hom]
  bicategory

/-- Under the value of a rotation lies the identity, when the values of the coevaluation followed
by a power and of the evaluation have no oriented automorphisms and the value of the diagonal
power lies over an isomorph of the identity. -/
theorem underlies_rotate (J : Pseudofunctor B FramedPoints) (k n : ℤ)
    (rc : ∀ t : FramedBordism.oriented (J.map (L ≫ S.pow (n, 0))) ⟶
      FramedBordism.oriented (J.map (L ≫ S.pow (n, 0))), IsIso t → t = 𝟙 _)
    (rv : ∀ t : FramedBordism.oriented (J.map ev) ⟶ FramedBordism.oriented (J.map ev),
      IsIso t → t = 𝟙 _)
    (hp : Nonempty (FramedBordism.oriented (J.map (S.pow (k, k))) ≅
      𝟙 (J.obj P).orientedPoints))
    {M : J.obj o ⟶ J.obj o} (e : J.map (S.circle adj n) ≅ M) {X : Canon.BordismPoints ℤˣ}
    {A : X ⟶ X} (hA : FramedBordism.Underlies M A) :
    FramedTwoCell.Underlies (e.inv ≫ J.map₂ (S.rotate adj k n) ≫ e.hom) (𝟙 A) := by
  obtain rfl := (J.obj o).eq_orientedPoints hA.source
  obtain ⟨ι⟩ := hp
  obtain ⟨x, hx⟩ := S.exists_rotate_eq_slide adj k n
  let c := J.map (L ≫ S.pow (n, 0))
  let v := J.map ev
  let p := J.map (S.pow (k, k))
  let c' : (J.obj o).orientedPoints ⟶ (J.obj P).orientedPoints := FramedBordism.oriented c
  let v' : (J.obj P).orientedPoints ⟶ (J.obj o).orientedPoints := FramedBordism.oriented v
  let p' : (J.obj P).orientedPoints ⟶ (J.obj P).orientedPoints := FramedBordism.oriented p
  have hc : FramedBordism.Underlies c c' := .oriented c
  have hv : FramedBordism.Underlies v v' := .oriented v
  have hp : FramedBordism.Underlies p p' := .oriented p
  let x₁ : c ≅ c ≫ p := J.map₂Iso x ≪≫ J.mapComp (L ≫ S.pow (n, 0)) (S.pow (k, k))
  let s₁ : p ≫ v ≅ v := (J.mapComp (S.pow (k, k)) ev).symm ≪≫ J.map₂Iso (S.slide k)
  obtain ⟨x', hx', -⟩ := FramedTwoCell.Underlies.exists_iso hc (hc.comp hp) x₁
  obtain ⟨s', hs', -⟩ := FramedTwoCell.Underlies.exists_iso (hp.comp hv) hv s₁
  have hy := (hx'.whiskerRight hv).comp ((FramedTwoCell.Underlies.associator hc hp hv).comp
    (FramedTwoCell.Underlies.whiskerLeft hc hs'))
  rw [slide_eq_id (B := Canon.BordismPoints ℤˣ) (c := c') (v := v') (p := p') ι rc rv x' s']
    at hy
  let i : M ≅ c ≫ v := e.symm ≪≫ J.mapComp (L ≫ S.pow (n, 0)) ev
  obtain ⟨i', hi, -⟩ := FramedTwoCell.Underlies.exists_iso hA (hc.comp hv) i
  have h := hi.comp (hy.comp hi.inv)
  rw [Category.id_comp, Iso.hom_inv_id] at h
  convert h using 1
  simp only [i, x₁, s₁, c, v, p, hx, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_associator, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc]

end SlidPowers

end CobordismLow
