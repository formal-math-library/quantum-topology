import Canon.CategoryTheory.Monoidal.Free.Presentation
import Canon.Lemmas.CategoryTheory.Monoidal.OneObject
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace FreeEndUnitExample

section Helpers

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C]

/-- An isomorphism of `F^{G₀,G₁}(C)` from an isomorphism of symmetric monoidal functors that
commutes with the generators. -/
def graphModelIsoMk {F₀ : Type*} [Category F₀] [MonoidalCategory F₀] [BraidedCategory F₀]
    {G₁ : Type*} {s t : G₁ → F₀} {P Q : GraphModel s t C} (i : P.fn ≅ Q.fn)
    (h : ∀ f, P.gen f ≫ (StrongBraidedFunctor.toNatTrans i.hom).app (t f) =
      (StrongBraidedFunctor.toNatTrans i.hom).app (s f) ≫ Q.gen f) : P ≅ Q where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun f => by
    have e₁ (X : F₀) : (StrongBraidedFunctor.toNatTrans i.hom).app X ≫
        (StrongBraidedFunctor.toNatTrans i.inv).app X = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp, i.hom_inv_id]; rfl
    have e₂ (X : F₀) : (StrongBraidedFunctor.toNatTrans i.inv).app X ≫
        (StrongBraidedFunctor.toNatTrans i.hom).app X = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← StrongBraidedFunctor.toNatTrans_comp, i.inv_hom_id]; rfl
    calc Q.gen f ≫ (StrongBraidedFunctor.toNatTrans i.inv).app (t f)
        = ((StrongBraidedFunctor.toNatTrans i.inv).app (s f) ≫
            (StrongBraidedFunctor.toNatTrans i.hom).app (s f)) ≫ Q.gen f ≫
            (StrongBraidedFunctor.toNatTrans i.inv).app (t f) := by
          rw [e₂, Category.id_comp]
      _ = (StrongBraidedFunctor.toNatTrans i.inv).app (s f) ≫
            (P.gen f ≫ (StrongBraidedFunctor.toNatTrans i.hom).app (t f)) ≫
            (StrongBraidedFunctor.toNatTrans i.inv).app (t f) := by
          rw [h f]; simp only [Category.assoc]
      _ = (StrongBraidedFunctor.toNatTrans i.inv).app (s f) ≫ P.gen f := by
          rw [Category.assoc, e₁, Category.comp_id]⟩
  hom_inv_id := GraphModel.Hom.ext i.hom_inv_id
  inv_hom_id := GraphModel.Hom.ext i.inv_hom_id

end Helpers

section Graph

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The comparison functor `Fun^{⊗,sym}(B(ℕ, +), C) ⥤ F^{G₀,G₁}(C)` of the example. -/
abbrev restrictBN (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :=
  StrongBraidedFunctor.graphRestrict (C := C) (s := sD1) (t := sD1) jD1 genBN

/-- Fullness: a morphism of `F^{G₀,G₁}(C)` between restrictions lifts. -/
def restrictBNPreimage {Φ Ψ : StrongBraidedFunctor BN C}
    (θ : (restrictBN C).obj Φ ⟶ (restrictBN C).obj Ψ) : Φ ⟶ Ψ := by
  let a : Φ.obj.obj BM.pt ⟶ Ψ.obj.obj BM.pt := (StrongBraidedFunctor.toNatTrans θ.nat).app (𝟙_ D1)
  have hnat := comm_of_gen (Φ := Φ.obj.toFunctor) (Ψ := Ψ.obj.toFunctor) a (θ.comm ())
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun _ => a
      naturality := fun _ _ f => hnat (Multiplicative.toAdd (BM.elt f)) }
  have hm := θ.nat.hom.hom.isMonoidal
  have hΦ : Φ.obj.map (ε jD1) = 𝟙 (Φ.obj.obj (jD1.obj (𝟙_ D1))) := Φ.obj.toFunctor.map_id _
  have hΨ : Ψ.obj.map (ε jD1) = 𝟙 (Ψ.obj.obj (jD1.obj (𝟙_ D1))) := Ψ.obj.toFunctor.map_id _
  have hΦ' : Φ.obj.map (μ jD1 (𝟙_ D1) (𝟙_ D1)) =
      𝟙 (Φ.obj.obj (jD1.obj (𝟙_ D1 ⊗ 𝟙_ D1))) := Φ.obj.toFunctor.map_id _
  have hΨ' : Ψ.obj.map (μ jD1 (𝟙_ D1) (𝟙_ D1)) =
      𝟙 (Ψ.obj.obj (jD1.obj (𝟙_ D1 ⊗ 𝟙_ D1))) := Ψ.obj.toFunctor.map_id _
  have e₁ : ε Φ.obj.toFunctor ≫ Φ.obj.map (ε jD1) = ε Φ.obj.toFunctor := by
    rw [hΦ]; exact Category.comp_id _
  have e₂ : ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε jD1) = ε Ψ.obj.toFunctor := by
    rw [hΨ]; exact Category.comp_id _
  have e₃ : μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ jD1 (𝟙_ D1) (𝟙_ D1)) =
      μ Φ.obj.toFunctor BM.pt BM.pt := by
    rw [hΦ']; exact Category.comp_id _
  have e₄ : μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ jD1 (𝟙_ D1) (𝟙_ D1)) =
      μ Ψ.obj.toFunctor BM.pt BM.pt := by
    rw [hΨ']; exact Category.comp_id _
  have : NatTrans.IsMonoidal η := by
    constructor
    · have h : (ε Φ.obj.toFunctor ≫ Φ.obj.map (ε jD1)) ≫ a =
          ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε jD1) := hm.unit
      rw [e₁, e₂] at h
      exact h
    · intro X Y
      have h : (μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ jD1 (𝟙_ D1) (𝟙_ D1))) ≫ a =
          (a ⊗ₘ a) ≫ μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ jD1 (𝟙_ D1) (𝟙_ D1)) :=
        hm.tensor (𝟙_ D1) (𝟙_ D1)
      rw [e₃, e₄] at h
      exact h
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- The endomorphism of `𝟙_ C` that an object of `F^{G₀,G₁}(C)` of the example names:
its generator, carried to the unit along `ε`. -/
noncomputable def genEnd (P : GraphModel sD1 sD1 C) : End (𝟙_ C) :=
  haveI := P.fn.property.1
  ε P.fn.obj.toFunctor ≫ P.gen () ≫ inv (ε P.fn.obj.toFunctor)

/-- Essential surjectivity: the symmetric monoidal functor `B(ℕ, +) ⥤ C` at the unit sending
`n` to the `n`-th power of `genEnd P`. -/
noncomputable def restrictBNObj (P : GraphModel sD1 sD1 C) : StrongBraidedFunctor BN C :=
  unitSBF (powersHom (End (𝟙_ C)) (genEnd P))

/-- The restriction of `restrictBNObj P` is isomorphic to `P`, by `ε` of `P.fn`. -/
noncomputable def restrictBNObjIso (P : GraphModel sD1 sD1 C) :
    (restrictBN C).obj (restrictBNObj P) ≅ P := by
  let φ := powersHom (End (𝟙_ C)) (genEnd P)
  let e : ∀ X : D1, (jD1 ⋙ unitFunctor φ).obj X ≅ P.fn.obj.obj X := fun _ =>
    @asIso _ _ _ _ (ε P.fn.obj.toFunctor) P.fn.property.1
  refine graphModelIsoMk (ObjectProperty.isoMk _ (LaxBraidedFunctor.isoOfComponents e
    (fun {X Y} f => ?_) ?_ fun X Y => ?_)) fun _ => ?_
  · obtain rfl : X = Y := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp
  · change (𝟙 _ ≫ (unitFunctor φ).map (ε jD1)) ≫ ε P.fn.obj.toFunctor = ε P.fn.obj.toFunctor
    rw [unitFunctor_map_eq_id φ (ε jD1) rfl]
    simp
  · obtain ⟨⟨⟩⟩ := X
    obtain ⟨⟨⟩⟩ := Y
    change ((λ_ (𝟙_ C)).hom ≫ (unitFunctor φ).map (μ jD1 (𝟙_ D1) (𝟙_ D1))) ≫
      ε P.fn.obj.toFunctor = (ε P.fn.obj.toFunctor ⊗ₘ ε P.fn.obj.toFunctor) ≫
        μ P.fn.obj.toFunctor (𝟙_ D1) (𝟙_ D1)
    rw [unitFunctor_map_eq_id φ (μ jD1 (𝟙_ D1) (𝟙_ D1)) rfl, Category.comp_id, tensorHom_def',
      Category.assoc, whiskerRight_ε_μ]
    exact (leftUnitor_naturality _).symm
  · change (unitFunctor φ).map (genBN ()) ≫ ε P.fn.obj.toFunctor =
      ε P.fn.obj.toFunctor ≫ P.gen ()
    rw [unitFunctor_powersHom_map_one]
    simp [genEnd]

/-- **Example.** `B(ℕ, +)` is free symmetric monoidal on the graph over
`F₀ = D1` (that `D1` is free on the empty set is not formalised here) and one generating
morphism `f : 𝟙 → 𝟙`, sent to `1 ∈ ℕ`: for every symmetric monoidal `C`, restriction is an
equivalence `Fun^{⊗,sym}(B(ℕ, +), C) ≌ F^{G₀,G₁}(C)`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isFreeSymmetricMonoidalOnGraph_bN :
    IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, v', u'} (s := sD1) (t := sD1) jD1 genBN where
  universal C _ _ _ := by
    let R := restrictBN C
    have : R.Faithful := ⟨fun {Φ Ψ θ θ'} h => by
      ext X
      exact congrArg (fun φ : R.obj Φ ⟶ R.obj Ψ =>
        (StrongBraidedFunctor.toNatTrans φ.nat).app (𝟙_ D1)) h⟩
    have : R.Full := ⟨fun θ => ⟨restrictBNPreimage θ, by
      apply GraphModel.Hom.ext
      ext X
      rfl⟩⟩
    have : R.EssSurj := ⟨fun P => ⟨restrictBNObj P, ⟨restrictBNObjIso P⟩⟩⟩
    exact { }

/-- Near miss: sending the generator to the identity, `B(ℕ, +)` is not free on the graph (the
object of `F^{G₀,G₁}(B(ℕ, +))` with generator `1` is not a restriction).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem not_isFreeSymmetricMonoidalOnGraph_bN_id :
    ¬ IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 0} (s := sD1) (t := sD1) jD1
      (fun _ => 𝟙 _) := by
  intro h
  have := h.universal BN
  let R := StrongBraidedFunctor.graphRestrict (C := BN) (s := sD1) (t := sD1) jD1
    (fun _ => 𝟙 _)
  let P : GraphModel sD1 sD1 BN := ⟨(StrongBraidedFunctor.precomp jD1).obj (idSBF BN), genBN⟩
  let e : R.obj (R.objPreimage P) ≅ P := R.objObjPreimageIso P
  have hg : (R.obj (R.objPreimage P)).gen () = 𝟙 _ :=
    (R.objPreimage P).obj.toFunctor.map_id _
  have h₁ := congrArg BM.elt (e.hom.natTrans_comm ())
  simp only [BM.elt_comp, hg] at h₁
  change _ * 1 = Multiplicative.ofAdd 1 * _ at h₁
  have h₂ := congrArg Multiplicative.toAdd h₁
  simp only [mul_one, toAdd_mul, toAdd_ofAdd] at h₂
  omega

end Graph

section Presentation

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Over a functor that respects `relZ2`, the generator is an involution. -/
lemma genEndN_sq (Φ : StrongBraidedFunctor BN C)
    (h : StrongBraidedFunctor.respectsRel relZ2 Φ) : genEndN Φ ^ 2 = 1 := by
  have := Φ.property.1
  have h₂ := genEndN_pow Φ 2
  rw [h (homBN 2) (homBN 0) ⟨rfl, rfl⟩, show homBN 0 = 𝟙 _ from rfl,
    Φ.obj.toFunctor.map_id] at h₂
  rw [End.one_def, ← cancel_mono (ε Φ.obj.toFunctor), h₂, Category.id_comp]
  exact Category.comp_id _

/-- The comparison functor `Fun^{⊗,sym}(B(ℤ/2), C) ⥤ F^{G₀,G₁,G₂}(C)` of the example. -/
abbrev liftZ2 (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :=
  ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) relZ2)
    (StrongBraidedFunctor.precomp sZ2) fun Φ _ _ f₁ f₂ h =>
      congrArg (fun g => Φ.obj.map g) (sZ2_map_rel f₁ f₂ h)

/-- Fullness: a morphism between restrictions to `B(ℕ, +)` lifts to `B(ℤ/2)`. -/
def liftZ2Preimage {Φ Ψ : StrongBraidedFunctor BZ2 C}
    (θ : (liftZ2 C).obj Φ ⟶ (liftZ2 C).obj Ψ) : Φ ⟶ Ψ := by
  let a : Φ.obj.obj BM.pt ⟶ Ψ.obj.obj BM.pt := (StrongBraidedFunctor.toNatTrans θ.hom).app BM.pt
  have key : ∀ m : Multiplicative (ZMod 2),
      Φ.obj.map (BM.hom m : (BM.pt : BZ2) ⟶ BM.pt) ≫ a = a ≫ Ψ.obj.map (BM.hom m) := by
    intro m
    have hm : red (Multiplicative.ofAdd (Multiplicative.toAdd m).val) = m := by
      rw [red_ofAdd, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have := (StrongBraidedFunctor.toNatTrans θ.hom).naturality (homBN (Multiplicative.toAdd m).val)
    rw [← hm]
    exact this
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun _ => a
      naturality := fun _ _ f => key (BM.elt f) }
  have hm := θ.hom.hom.hom.isMonoidal
  have hΦ : Φ.obj.map (ε sZ2) = 𝟙 (Φ.obj.obj (sZ2.obj (𝟙_ BN))) := Φ.obj.toFunctor.map_id _
  have hΨ : Ψ.obj.map (ε sZ2) = 𝟙 (Ψ.obj.obj (sZ2.obj (𝟙_ BN))) := Ψ.obj.toFunctor.map_id _
  have hΦ' : Φ.obj.map (μ sZ2 (𝟙_ BN) (𝟙_ BN)) =
      𝟙 (Φ.obj.obj (sZ2.obj (𝟙_ BN ⊗ 𝟙_ BN))) := Φ.obj.toFunctor.map_id _
  have hΨ' : Ψ.obj.map (μ sZ2 (𝟙_ BN) (𝟙_ BN)) =
      𝟙 (Ψ.obj.obj (sZ2.obj (𝟙_ BN ⊗ 𝟙_ BN))) := Ψ.obj.toFunctor.map_id _
  have e₁ : ε Φ.obj.toFunctor ≫ Φ.obj.map (ε sZ2) = ε Φ.obj.toFunctor := by
    rw [hΦ]; exact Category.comp_id _
  have e₂ : ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε sZ2) = ε Ψ.obj.toFunctor := by
    rw [hΨ]; exact Category.comp_id _
  have e₃ : μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ sZ2 (𝟙_ BN) (𝟙_ BN)) =
      μ Φ.obj.toFunctor BM.pt BM.pt := by
    rw [hΦ']; exact Category.comp_id _
  have e₄ : μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ sZ2 (𝟙_ BN) (𝟙_ BN)) =
      μ Ψ.obj.toFunctor BM.pt BM.pt := by
    rw [hΨ']; exact Category.comp_id _
  have : NatTrans.IsMonoidal η := by
    constructor
    · have h : (ε Φ.obj.toFunctor ≫ Φ.obj.map (ε sZ2)) ≫ a =
          ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε sZ2) := hm.unit
      rw [e₁, e₂] at h
      exact h
    · intro X Y
      have h : (μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ sZ2 (𝟙_ BN) (𝟙_ BN))) ≫ a =
          (a ⊗ₘ a) ≫ μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ sZ2 (𝟙_ BN) (𝟙_ BN)) :=
        hm.tensor (𝟙_ BN) (𝟙_ BN)
      rw [e₃, e₄] at h
      exact h
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- Essential surjectivity: the symmetric monoidal functor `B(ℤ/2) ⥤ C` at the unit sending
the residue `k` to the `k`-th power of the involution `genEndN Φ`. -/
noncomputable def liftZ2Obj
    (Φ : (StrongBraidedFunctor.respectsRel (C := C) relZ2).FullSubcategory) :
    StrongBraidedFunctor BZ2 C :=
  unitSBF (z2Hom (genEndN Φ.obj) (genEndN_sq Φ.obj Φ.property))

/-- The restriction of `liftZ2Obj Φ` is isomorphic to `Φ`, by `ε` of `Φ`. -/
noncomputable def liftZ2ObjIso
    (Φ : (StrongBraidedFunctor.respectsRel (C := C) relZ2).FullSubcategory) :
    (liftZ2 C).obj (liftZ2Obj Φ) ≅ Φ := by
  let hg := genEndN_sq Φ.obj Φ.property
  let ψ := z2Hom (genEndN Φ.obj) hg
  let e : ∀ X : BN, (sZ2 ⋙ unitFunctor ψ).obj X ≅ Φ.obj.obj.obj X := fun _ =>
    @asIso _ _ _ _ (ε Φ.obj.obj.toFunctor) Φ.obj.property.1
  refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (LaxBraidedFunctor.isoOfComponents e
    (fun {X Y} f => ?_) ?_ fun X Y => ?_))
  · have h := genEndN_pow Φ.obj (Multiplicative.toAdd (BM.elt f))
    rw [← z2Hom_red _ hg] at h
    exact h
  · change (𝟙 _ ≫ (unitFunctor ψ).map (ε sZ2)) ≫ ε Φ.obj.obj.toFunctor =
      ε Φ.obj.obj.toFunctor
    rw [unitFunctor_map_eq_id ψ (ε sZ2) rfl]
    simp
  · change ((λ_ (𝟙_ C)).hom ≫ (unitFunctor ψ).map (μ sZ2 (𝟙_ BN) (𝟙_ BN))) ≫
      ε Φ.obj.obj.toFunctor = (ε Φ.obj.obj.toFunctor ⊗ₘ ε Φ.obj.obj.toFunctor) ≫
        μ Φ.obj.obj.toFunctor (𝟙_ BN) (𝟙_ BN)
    rw [unitFunctor_map_eq_id ψ (μ sZ2 (𝟙_ BN) (𝟙_ BN)) rfl, Category.comp_id]
    have hlu : Φ.obj.obj.map (λ_ (𝟙_ BN)).hom = 𝟙 (Φ.obj.obj.obj (𝟙_ BN)) :=
      Φ.obj.obj.toFunctor.map_id _
    have hlu' : μ Φ.obj.obj.toFunctor (𝟙_ BN) (𝟙_ BN) ≫ Φ.obj.obj.map (λ_ (𝟙_ BN)).hom =
        μ Φ.obj.obj.toFunctor (𝟙_ BN) (𝟙_ BN) := by
      rw [hlu]; exact Category.comp_id _
    have h := leftUnitor_ε Φ.obj.obj.toFunctor
    rw [hlu'] at h
    exact h

/-- **Example.** `B(ℤ/2)` is free symmetric monoidal on the presentation of
`B(ℕ, +)` (free on one endomorphism `f` of the unit) by the one relation `f ∘ f = id`, via the
reduction `S : B(ℕ, +) ⥤ B(ℤ/2)`: for every symmetric monoidal `C`, precomposition with `S` is
an equivalence `Fun^{⊗,sym}(B(ℤ/2), C) ≌ F^{G₀,G₁,G₂}(C)`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem isFreeSymmetricMonoidalOnPresentation_bZ2 :
    IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, v', u'} relZ2 sZ2 where
  map_rel := sZ2_map_rel
  universal C _ _ _ := by
    let L := liftZ2 C
    have : L.Faithful := ⟨fun {Φ Ψ θ θ'} h => by
      have h' := congrArg (fun φ : L.obj Φ ⟶ L.obj Ψ =>
        (StrongBraidedFunctor.toNatTrans φ.hom).app BM.pt) h
      ext X
      exact h'⟩
    have : L.Full := ⟨fun θ => ⟨liftZ2Preimage θ, by ext; rfl⟩⟩
    have : L.EssSurj := ⟨fun Φ => ⟨liftZ2Obj Φ, ⟨liftZ2ObjIso Φ⟩⟩⟩
    exact { }

/-- Near miss: the identity of `B(ℕ, +)` does not identify the related pair `(2, 0)`, so
`B(ℕ, +)` is not free on the presentation.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
theorem not_isFreeSymmetricMonoidalOnPresentation_bN_id :
    ¬ IsFreeSymmetricMonoidalOnPresentation.{0, 0, 0, 0, 0, 0} relZ2 (𝟭 BN) := fun h => by
  have h₂ : Multiplicative.ofAdd (2 : ℕ) = Multiplicative.ofAdd 0 :=
    congrArg BM.elt (h.map_rel (homBN 2) (homBN 0) ⟨rfl, rfl⟩)
  exact absurd h₂ (by decide)

end Presentation

end FreeEndUnitExample
