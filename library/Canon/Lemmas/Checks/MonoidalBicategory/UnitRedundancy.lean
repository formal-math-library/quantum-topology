/-
Two of the four unit equations of a monoidal bicategory follow from the other two.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Associahedron
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Axioms
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Pentagon

/-!
# Two unit equations of a monoidal bicategory are redundant

The unit `I` of a monoidal bicategory satisfies four equations, one for each place of `I` among
four objects.  Schommer-Pries remarks below his Definition C.1 that those with `I` in the first and
in the last place follow from the other two and the associahedron.  We prove it.

For `I` in the first place take the associahedron of `X, I, B, C, D` and, at each of its vertices,
the 1-cell to `X ⊗ (B ⊗ (C ⊗ D))` that cancels `I` and reassociates.  Eight faces respect the
resulting triangles: three by the equation for `A, I, C, D`, the others by naturality.  Hence so
does the ninth, `X ⊗ π_{I,B,C,D}`, and for `X = I` the factor `X` can be cancelled.  For `I` in the
last place the associahedron of `A, B, C, I, Y` is used in the same way.

* `Checks.MonoidalBicategory.unitPrism₁`, `Checks.MonoidalBicategory.unitPrism₄`: the two
  equations.
* `Checks.MonoidalBicategory.monoidalUnit`: the unit of a monoidal bicategory satisfies all four.
* `Checks.MonoidalBicategory.equivMonoidalUnit`: a monoidal bicategory is a tensor product with
  associator, a pentagonator that satisfies the associahedron equation and a unit that satisfies
  all four unit equations.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Checks.MonoidalBicategory

/-- The components of an equivalence of homomorphisms are equivalences. -/
theorem isEquivalence_app {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}
    (E : Bicategory.Equivalence F G) (a : B) : IsEquivalence (E.hom.app a) :=
  ⟨E.inv.app a,
    ⟨{ hom := E.unit.hom.as.app a
       inv := E.unit.inv.as.app a
       hom_inv_id := congrArg (fun m => m.as.app a) E.unit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app a) E.unit.inv_hom_id }⟩,
    ⟨{ hom := E.counit.hom.as.app a
       inv := E.counit.inv.as.app a
       hom_inv_id := congrArg (fun m => m.as.app a) E.counit.hom_inv_id
       inv_hom_id := congrArg (fun m => m.as.app a) E.counit.inv_hom_id }⟩⟩

/-- Whiskering on the right with an equivalence is injective on 2-cells. -/
theorem whiskerRight_injective_of_isEquivalence {B : Type*} [Bicategory B] {a b c : B} {k : b ⟶ c}
    (h : IsEquivalence k) {x y : a ⟶ b} {θ θ' : x ⟶ y} (e : θ ▷ k = θ' ▷ k) : θ = θ' := by
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := h
  exact (Bicategory.Equivalence.mkOfAdjointifyCounit η ε).whiskerRight_cancel e

/-- An equivalence after two triangles can be cancelled. -/
theorem Respects.of_post {B : Type*} [Bicategory B] {a b s t : B} {f g : a ⟶ b} {p : a ⟶ t}
    {q : b ⟶ t} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p} {σ : f ⟶ g} {k : t ⟶ s} (hk : IsEquivalence k)
    (h : Respects (triPost φ k) (triPost ψ k) σ) : Respects φ ψ σ := by
  refine whiskerRight_injective_of_isEquivalence hk ((cancel_epi (α_ f q k).inv).1 ?_)
  simpa only [Respects, triPost, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    comp_whiskerRight, associator_inv_naturality_left_assoc] using h

/-- Identities are equivalences. -/
theorem isEquivalence_id {B : Type*} [Bicategory B] (a : B) : IsEquivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {ν : TwoUnitors U} {π : Pentagonator S}

/-- The associahedron equation, for the pastings of nine faces. -/
theorem associahedron_pasting (h : π.Associahedron) (A B C D E : M) :
    Pasting (S.tensorIso3 (π.app A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E))))
      (π.app A B (S.tensorObj C D) E) (lastNat S A B (S.assocApp C D E)).symm
      (π.app (S.tensorObj A B) C D E) (S.assocNat (𝟙 A) (S.assocApp B C D) (𝟙 E))
      (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C D E))
      (π.app A (S.tensorObj B C) D E) (firstNat S (S.assocApp A B C) D E)
      (π.app A B C (S.tensorObj D E)) :=
  h A B C D E

/-- Pentagon over identities. -/
theorem respects_unit (D : M) :
    Respects (triComp (triPost (λ_ (𝟙 D)) (𝟙 D)) (triComp (idNat (𝟙 D)).symm (λ_ (𝟙 D))))
      (triComp (idNat (𝟙 D)).symm (λ_ (𝟙 D))) (whiskerLeftIso (𝟙 D) (λ_ (𝟙 D))).hom := by
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The unit equation for `A, I, B, C`, tensored with `D`. -/
theorem respects_prism₂_tensor (h : ν.UnitPrism₂ π) (A B C D : M) :
    Respects
      (triComp (triPost (tensorTri S (tensorTri S (ν.middleApp A B) (λ_ (𝟙 C))) (λ_ (𝟙 D)))
          (S.tensorHom (S.assocApp A B C) (𝟙 D)))
        (triComp (S.tensorNat (S.assocNat (𝟙 A) (U.lApp B) (𝟙 C)) (idNat (𝟙 D))).symm
          (tensorTri S (tensorTri S (λ_ (𝟙 A)) (ν.leftApp B C)) (λ_ (𝟙 D)))))
      (triComp (S.tensorNat (firstNat S (U.rApp A) B C) (idNat (𝟙 D))).symm
        (tensorTri S (ν.middleApp A (S.tensorObj B C)) (λ_ (𝟙 D))))
      (S.tensorIso3 (π.app A U.unit B C) (whiskerLeftIso (𝟙 D) (λ_ (𝟙 D)))).hom :=
  (respects_tensorIso3 S (unitPrism₂_respects h A B C) (respects_unit D)).of_carries
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
    ((carries_tensorTri_symm S _ _).comp (Carries.refl _))

/-- The cell `μ` is natural in its second variable. -/
theorem respects_middle_second (X : M) {Y Y' : M} (f : Y ⟶ Y') :
    Respects
      (triComp (triPost (ν.middleApp X Y) (S.tensorHom (𝟙 X) f))
        (S.tensorNat (idNat (𝟙 X)) (U.lNat f)))
      (triComp (S.tensorNat (idNat (U.rApp X)).symm (idNat f)) (ν.middleApp X Y'))
      (lastNat S X U.unit f).symm.hom := by
  have h := middle_second ν X f
  unfold SquareComm at h
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  simp [pasteNat]

/-- Tensoring with the unit on the left is faithful on 2-cells. -/
theorem left_faithful (U : TensorUnit S) {a b : M} {x y : a ⟶ b} {p : U.unit ⟶ U.unit}
    (i : p ≅ 𝟙 U.unit) {θ θ' : x ⟶ y}
    (h : S.tensor.map₂ (f := p ×ₘ x) (g := p ×ₘ y) (𝟙 p ×ₘ θ) =
      S.tensor.map₂ (f := p ×ₘ x) (g := p ×ₘ y) (𝟙 p ×ₘ θ')) : θ = θ' := by
  have e (ζ : x ⟶ y) : (S.tensorHomIso i (Iso.refl x)).inv ≫
      S.tensor.map₂ (f := p ×ₘ x) (g := p ×ₘ y) (𝟙 p ×ₘ ζ) ≫ (S.tensorHomIso i (Iso.refl y)).hom =
      S.tensor.map₂ (f := 𝟙 _ ×ₘ x) (g := 𝟙 _ ×ₘ y) (𝟙 (𝟙 U.unit) ×ₘ ζ) := by
    change S.tensor.map₂ (f := 𝟙 U.unit ×ₘ x) (g := p ×ₘ x) (i.inv ×ₘ 𝟙 x) ≫ _ ≫
      S.tensor.map₂ (f := p ×ₘ y) (g := 𝟙 U.unit ×ₘ y) (i.hom ×ₘ 𝟙 y) = _
    rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
    refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_)
    · change i.inv ≫ 𝟙 p ≫ i.hom = _
      simp
    · change 𝟙 x ≫ ζ ≫ 𝟙 y = _
      simp
  have n (ζ : x ⟶ y) : S.tensor.map₂ (f := 𝟙 _ ×ₘ x) (g := 𝟙 _ ×ₘ y) (𝟙 (𝟙 U.unit) ×ₘ ζ) ▷
      U.lApp b ≫ (U.lNat y).hom = (U.lNat x).hom ≫ U.lApp a ◁ ζ :=
    U.leftUnitor.hom.naturality_naturality ζ
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence (isEquivalence_app U.leftUnitor a)
    _ _ ((cancel_epi (U.lNat x).hom).1 ?_)
  refine (n θ).symm.trans (Eq.trans ?_ (n θ'))
  rw [← e, ← e, h]

/-- The unit equation for `I, B, C, D`, tensored with `X`. -/
theorem respects_inner (hπ : π.Associahedron) (h₂ : ν.UnitPrism₂ π) (X B C D : M) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 X)) (tensorTri S (ν.leftApp B C) (λ_ (𝟙 D))))
          (S.tensorHom (𝟙 X) (S.assocApp B C D)))
        (triComp (triPost (tensorTri S (λ_ (𝟙 X)) (ν.leftApp (S.tensorObj B C) D))
          (S.tensorHom (𝟙 X) (S.assocApp B C D)))
          (S.tensorNat (idNat (𝟙 X)) (U.lNat (S.assocApp B C D)))))
      (triComp (S.tensorNat (idNat (𝟙 X)) (firstNat S (U.lApp B) C D)).symm
        (tensorTri S (λ_ (𝟙 X)) (ν.leftApp B (S.tensorObj C D))))
      (S.tensorIso3 (whiskerLeftIso (𝟙 X) (λ_ (𝟙 X))) (π.app U.unit B C D)).hom := by
  have F₁ := ((respects_prism₂_tensor h₂ X B C D).post (S.assocApp X (S.tensorObj B C) D)).post
    (S.tensorHom (𝟙 X) (S.assocApp B C D))
  have F₂ := (unitPrism₂_respects h₂ X (S.tensorObj B C) D).post
    (S.tensorHom (𝟙 X) (S.assocApp B C D))
  have S₃ := respects_middle_second (ν := ν) X (S.assocApp B C D)
  have F₃ := respects_of_squareComm (pentagonator_first π (U.rApp X) B C D)
  have S₁ := (respects_assocNat S (λ_ (𝟙 X)) (ν.leftApp B C) (λ_ (𝟙 D))).post
    (S.tensorHom (𝟙 X) (S.assocApp B C D))
  have F₄ := respects_of_squareComm (pentagonator_second π X (U.lApp B) C D)
  have S₂ := (respects_firstNat S (ν.middleApp X B) C D).post (S.assocApp X B (S.tensorObj C D))
  have F₆ := unitPrism₂_respects h₂ X B (S.tensorObj C D)
  simp only [triPost_triComp] at F₁ F₂ S₁ S₂
  replace S₂ := S₂.of_carries ((carries_turn _ (π.app X B C D)).comp (Carries.trans _ _))
    ((Carries.trans _ _).comp (Carries.refl _))
  rw [tensorNat_symm (idNat (U.rApp X)), Iso.symm_symm_eq] at F₃
  have he : IsEquivalence (S.tensorHom (S.tensorHom (S.assocApp X U.unit B) (𝟙 C)) (𝟙 D) ≫
      S.tensorHom (S.assocApp X (S.tensorObj U.unit B) C) (𝟙 D) ≫
      S.assocApp X (S.tensorObj (S.tensorObj U.unit B) C) D) := by
    have ha (X Y Z : M) : IsEquivalence (S.assocApp X Y Z) :=
      isEquivalence_app S.associator ((X, Y), Z)
    have hD {X Y : M} {f : X ⟶ Y} (hf : IsEquivalence f) (Z : M) :
        IsEquivalence (S.tensorHom f (𝟙 Z)) :=
      SymBicatGeneral.isEquivalence_tensorHom S hf (isEquivalence_id Z)
    exact (hD (hD (ha _ _ _) C) D).comp ((hD (ha _ _ _) D).comp (ha _ _ _))
  exact (associahedron_pasting hπ X U.unit B C D).respects_inner
    (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence he) F₁ F₂ S₃ F₃ S₁ F₄ S₂ F₆

/-- The unit equation for `I, B, C, D` follows from that for `A, I, C, D` and the associahedron. -/
theorem unitPrism₁ (hπ : π.Associahedron) (h₂ : ν.UnitPrism₂ π) : ν.UnitPrism₁ π := by
  refine unitPrism₁_of_respects fun B C D => ?_
  refine respects_of_tensorIso3 S (fun _ _ => left_faithful U (λ_ (𝟙 U.unit))) ?_
    ((respects_inner hπ h₂ U.unit B C D).of_carries_back
      ((carries_tensorTri_triPost S _ _ _ _).comp ((carries_tensorTri_triPost S _ _ _ _).comp
        (carries_tensorTri_square S _ _)))
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The unit equation for `B, C, I, Y`, tensored with `A`. -/
theorem respects_prism₃_tensor (h : ν.UnitPrism₃ π) (A B C Y : M) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 A)) (tensorTri S (ν.rightApp B C) (λ_ (𝟙 Y))))
          (S.tensorHom (𝟙 A) (S.assocApp B C Y)))
        (triComp (S.tensorNat (idNat (𝟙 A)) (S.assocNat (𝟙 B) (U.rApp C) (𝟙 Y))).symm
          (tensorTri S (λ_ (𝟙 A)) (tensorTri S (λ_ (𝟙 B)) (ν.middleApp C Y)))))
      (triComp (triPost (tensorTri S (λ_ (𝟙 A)) (ν.middleApp (S.tensorObj B C) Y))
          (S.tensorHom (𝟙 A) (S.assocApp B C Y)))
        (S.tensorNat (idNat (𝟙 A)) (lastNat S B C (U.lApp Y))).symm)
      (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C U.unit Y)).hom := by
  refine (respects_tensorIso3 S ?_ (unitPrism₃_respects h B C Y)).of_carries
    ((carries_tensorTri_triPost S (λ_ (𝟙 A)) _ (𝟙 A) _).comp
      ((carries_tensorTri_symm S (idNat (𝟙 A)) _).comp (Carries.refl _)))
    ((carries_tensorTri_triPost S (λ_ (𝟙 A)) _ (𝟙 A) _).comp
      (carries_tensorTri_symm S (idNat (𝟙 A)) _))
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The cell `μ` is natural in its first variable. -/
theorem respects_middle_first {X X' : M} (f : X ⟶ X') (Y : M) :
    Respects
      (triComp (S.tensorNat (U.rNat f) (idNat (𝟙 Y))) (ν.middleApp X' Y))
      (triComp (triPost (ν.middleApp X Y) (S.tensorHom f (𝟙 Y)))
        (S.tensorNat (idNat f) (idNat (U.lApp Y)).symm))
      (firstNat S f U.unit Y).hom := by
  have h := middle_first ν f Y
  unfold SquareComm at h
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  simp [pasteNat]

/-- The unit equation for `A, B, C, I`, tensored with `Y`. -/
theorem respects_outer (hπ : π.Associahedron) (h₃ : ν.UnitPrism₃ π) (A B C Y : M) :
    Respects
      (triComp (S.tensorNat (U.rNat (S.assocApp A B C)) (idNat (𝟙 Y)))
        (triComp (tensorTri S (ν.rightApp A (S.tensorObj B C)) (λ_ (𝟙 Y)))
          (tensorTri S (tensorTri S (λ_ (𝟙 A)) (ν.rightApp B C)) (λ_ (𝟙 Y)))))
      (triComp (triPost (tensorTri S (ν.rightApp (S.tensorObj A B) C) (λ_ (𝟙 Y)))
          (S.tensorHom (S.assocApp A B C) (𝟙 Y)))
        (S.tensorNat (lastNat S A B (U.rApp C)) (idNat (𝟙 Y))).symm)
      (S.tensorIso3 (π.app A B C U.unit) (whiskerLeftIso (𝟙 Y) (λ_ (𝟙 Y)))).hom := by
  have F₂ := respects_of_squareComm (pentagonator_third π A B (U.rApp C) Y)
  have S₃ := (respects_lastNat S (ν.middleApp C Y) A B).inverse
  have F₃ := (unitPrism₃_respects h₃ (S.tensorObj A B) C Y).post (S.assocApp A B (S.tensorObj C Y))
  have S₁ := (respects_assocNat S (λ_ (𝟙 A)) (ν.rightApp B C) (λ_ (𝟙 Y))).post
    (S.tensorHom (𝟙 A) (S.assocApp B C Y))
  have F₅ := respects_prism₃_tensor h₃ A B C Y
  have F₄ := (unitPrism₃_respects h₃ A (S.tensorObj B C) Y).post
    (S.tensorHom (𝟙 A) (S.assocApp B C Y))
  have S₂ := ((respects_middle_first (ν := ν) (S.assocApp A B C) Y).post
    (S.assocApp A (S.tensorObj B C) Y)).post (S.tensorHom (𝟙 A) (S.assocApp B C Y))
  have F₆ := respects_of_squareComm (pentagonator_last π A B C (U.lApp Y))
  simp only [triPost_triComp] at F₃ F₄ S₁ S₂
  rw [tensorNat_symm (idNat (S.assocApp A B C)).symm, Iso.symm_symm_eq] at F₆
  replace F₃ := F₃.of_carries
    ((carries_turn _ (π.app A B C Y)).comp ((Carries.trans _ _).comp (Carries.refl _)))
    ((carries_turn _ (π.app A B C Y)).comp (Carries.trans _ _))
  have h := (associahedron_pasting hπ A B C U.unit Y).respects_outer F₂ S₃ F₃ S₁ F₅ F₄ S₂ F₆
  simp only [← triPost_triComp] at h
  exact (h.of_post (SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_id A)
    (isEquivalence_app S.associator ((B, C), Y)))).of_post
      (isEquivalence_app S.associator ((A, S.tensorObj B C), Y))

/-- Tensoring with the unit on the right is faithful on 2-cells. -/
theorem right_faithful (U : TensorUnit S) {a b : M} {x y : a ⟶ b} {p : U.unit ⟶ U.unit}
    (i : p ≅ 𝟙 U.unit) {θ θ' : x ⟶ y}
    (h : S.tensor.map₂ (f := x ×ₘ p) (g := y ×ₘ p) (θ ×ₘ 𝟙 p) =
      S.tensor.map₂ (f := x ×ₘ p) (g := y ×ₘ p) (θ' ×ₘ 𝟙 p)) : θ = θ' := by
  have e (ζ : x ⟶ y) : (S.tensorHomIso (Iso.refl x) i).inv ≫
      S.tensor.map₂ (f := x ×ₘ p) (g := y ×ₘ p) (ζ ×ₘ 𝟙 p) ≫ (S.tensorHomIso (Iso.refl y) i).hom =
      S.tensor.map₂ (f := x ×ₘ 𝟙 _) (g := y ×ₘ 𝟙 _) (ζ ×ₘ 𝟙 (𝟙 U.unit)) := by
    change S.tensor.map₂ (f := x ×ₘ 𝟙 U.unit) (g := x ×ₘ p) (𝟙 x ×ₘ i.inv) ≫ _ ≫
      S.tensor.map₂ (f := y ×ₘ p) (g := y ×ₘ 𝟙 U.unit) (𝟙 y ×ₘ i.hom) = _
    rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
    refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_)
    · change 𝟙 x ≫ ζ ≫ 𝟙 y = _
      simp
    · change i.inv ≫ 𝟙 p ≫ i.hom = _
      simp
  have n (ζ : x ⟶ y) : S.tensor.map₂ (f := x ×ₘ 𝟙 _) (g := y ×ₘ 𝟙 _) (ζ ×ₘ 𝟙 (𝟙 U.unit)) ▷
      U.rApp b ≫ (U.rNat y).hom = (U.rNat x).hom ≫ U.rApp a ◁ ζ :=
    U.rightUnitor.hom.naturality_naturality ζ
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence (isEquivalence_app U.rightUnitor a)
    _ _ ((cancel_epi (U.rNat x).hom).1 ?_)
  refine (n θ).symm.trans (Eq.trans ?_ (n θ'))
  rw [← e, ← e, h]

/-- The unit equation for `A, B, C, I` follows from that for `A, B, I, D` and the associahedron. -/
theorem unitPrism₄ (hπ : π.Associahedron) (h₃ : ν.UnitPrism₃ π) : ν.UnitPrism₄ π := by
  refine unitPrism₄_of_respects fun A B C => ?_
  refine respects_of_tensorIso3_left S (fun _ _ => right_faithful U (λ_ (𝟙 U.unit))) ?_
    ((respects_outer hπ h₃ A B C U.unit).of_carries_back
      ((carries_tensorTri_square S _ _).comp (Carries.refl _))
      ((carries_tensorTri_triPost S _ _ _ _).comp (carries_tensorTri_symm S _ _)))
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The unit of a monoidal bicategory satisfies all four unit equations. -/
abbrev monoidalUnit (MB : MonoidalBicategory M) :
    Bicategory.TensorUnit MB.toTensorAssociator MB.pentagonator where
  toTensorUnit := MB.tensorUnit
  twoUnitors := MB.twoUnitors
  unitPrism₁ := unitPrism₁ MB.associahedron MB.unitPrism₂
  unitPrism₂ := MB.unitPrism₂
  unitPrism₃ := MB.unitPrism₃
  unitPrism₄ := unitPrism₄ MB.associahedron MB.unitPrism₃

variable (M) in
/-- A monoidal bicategory is a tensor product with associator, a pentagonator that satisfies the
associahedron equation and a unit that satisfies all four unit equations. -/
def equivMonoidalUnit :
    MonoidalBicategory M ≃ Σ (S : TensorAssociator M) (π : {π : Pentagonator S // π.Associahedron}),
      Bicategory.TensorUnit S π.1 where
  toFun MB := ⟨MB.toTensorAssociator, ⟨MB.pentagonator, MB.associahedron⟩, monoidalUnit MB⟩
  invFun x :=
    { toTensorAssociator := x.1
      pentagonator := x.2.1.1
      associahedron := x.2.1.2
      tensorUnit := x.2.2.toTensorUnit
      twoUnitors := x.2.2.twoUnitors
      unitPrism₂ := x.2.2.unitPrism₂
      unitPrism₃ := x.2.2.unitPrism₃ }
  left_inv _ := rfl
  right_inv _ := rfl

end Checks.MonoidalBicategory
