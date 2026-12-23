/-
The naturality cells of the associator, the pentagonator and the middle 2-unitor in one variable.
-/
import Canon.Lemmas.Bicategory.TensorUnitCells
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Tensor

/-!
# Naturality in one variable

At a 1-cell in one variable and identities in the others the naturality cells of the associator
contain the 1-cells `1 ⊗ 1`.  These are replaced by identities along the unit constraint of the
tensor product (`firstNat`, `lastNat`).

* `pentagonator_first`, `pentagonator_second`, `pentagonator_third`, `pentagonator_last`: the
  pentagonator is natural in each of its variables.
* `middle_first`, `middle_second`: so is the 2-unitor `μ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The naturality cell of the associator at a 1-cell in the first variable. -/
def firstNat {X X' : M} (f : X ⟶ X') (Y Z : M) :
    S.tensorHom (S.tensorHom f (𝟙 Y)) (𝟙 Z) ≫ S.assocApp X' Y Z ≅
      S.assocApp X Y Z ≫ S.tensorHom f (𝟙 (S.tensorObj Y Z)) :=
  S.assocNat f (𝟙 Y) (𝟙 Z) ≪≫
    whiskerLeftIso (S.assocApp X Y Z) (S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Z))

/-- The naturality cell of the associator at a 1-cell in the last variable. -/
def lastNat (X Y : M) {Z Z' : M} (f : Z ⟶ Z') :
    S.tensorHom (𝟙 (S.tensorObj X Y)) f ≫ S.assocApp X Y Z' ≅
      S.assocApp X Y Z ≫ S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) f) :=
  whiskerRightIso (S.tensorHomIso (S.tensorIdIso X Y).symm (Iso.refl f)) (S.assocApp X Y Z') ≪≫
    S.assocNat (𝟙 X) (𝟙 Y) f

/-- The tensor of two triangles replaced along invertible 2-cells. -/
theorem slides_tensorTri {a b t a' b' t' : M} {f₁ f₂ : a ⟶ b} {p₁ p₂ : a ⟶ t} {q₁ q₂ : b ⟶ t}
    {f₁' f₂' : a' ⟶ b'} {p₁' p₂' : a' ⟶ t'} {q₁' q₂' : b' ⟶ t'} {φ : f₁ ≫ q₁ ≅ p₁}
    {ψ : f₂ ≫ q₂ ≅ p₂} {φ' : f₁' ≫ q₁' ≅ p₁'} {ψ' : f₂' ≫ q₂' ≅ p₂'} {e : f₁ ≅ f₂} {i : q₁ ≅ q₂}
    {j : p₁ ≅ p₂} {e' : f₁' ≅ f₂'} {i' : q₁' ≅ q₂'} {j' : p₁' ≅ p₂'} (h : Slides φ ψ e i j)
    (h' : Slides φ' ψ' e' i' j') :
    Slides (tensorTri S φ φ') (tensorTri S ψ ψ') (S.tensorHomIso e e') (S.tensorHomIso i i')
      (S.tensorHomIso j j') :=
  Slides.map S.tensor (f := f₁ ×ₘ f₁') (f' := f₂ ×ₘ f₂') (p := p₁ ×ₘ p₁') (p' := p₂ ×ₘ p₂')
    (q := q₁ ×ₘ q₁') (q' := q₂ ×ₘ q₂') (e := Iso.prod e e') (i := Iso.prod i i')
    (j := Iso.prod j j') (φ := Iso.prod φ φ') (φ' := Iso.prod ψ ψ') (Prod.ext h h')

/-- The unit comparison carries the tensor of two unit triangles to the unit triangle. -/
theorem slides_tensorIdIso (X Y : M) :
    Slides (tensorTri S (λ_ (𝟙 X)) (λ_ (𝟙 Y))) (λ_ (𝟙 (S.tensorObj X Y))) (S.tensorIdIso X Y)
      (S.tensorIdIso X Y) (S.tensorIdIso X Y) :=
  slides_mapId S.tensor (X, Y)

section Triangle

variable {X X₁ X₂ : M} {f : X ⟶ X₁} {q : X₁ ⟶ X₂} {p : X ⟶ X₂} (θ : f ≫ q ≅ p)

/-- The naturality cells in the first variable respect the tensors of a triangle. -/
theorem respects_firstNat (Y Z : M) :
    Respects
      (triComp (triPost (tensorTri S (tensorTri S θ (λ_ (𝟙 Y))) (λ_ (𝟙 Z))) (S.assocApp X₂ Y Z))
        (firstNat S q Y Z).symm)
      (triComp (firstNat S p Y Z).symm (tensorTri S θ (λ_ (𝟙 (S.tensorObj Y Z)))))
      (firstNat S f Y Z).hom :=
  (respects_assocNat S θ (λ_ (𝟙 Y)) (λ_ (𝟙 Z))).slide_right
    (slides_tensorTri S (Slides.refl θ) (slides_tensorIdIso S Y Z))

/-- The naturality cells in the last variable respect the tensors of a triangle. -/
theorem respects_lastNat (Y Z : M) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 (S.tensorObj Y Z))) θ) (S.assocApp Y Z X₂))
        (lastNat S Y Z q).symm)
      (triComp (lastNat S Y Z p).symm (tensorTri S (λ_ (𝟙 Y)) (tensorTri S (λ_ (𝟙 Z)) θ)))
      (lastNat S Y Z f).hom :=
  (respects_assocNat S (λ_ (𝟙 Y)) (λ_ (𝟙 Z)) θ).slide_left
    (slides_tensorTri S (slides_tensorIdIso S Y Z).symm (Slides.refl θ))

end Triangle

/-- The tensor of two identity 2-cells. -/
theorem tensorHomIso_refl {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorHomIso (Iso.refl f) (Iso.refl g) = Iso.refl (S.tensorHom f g) :=
  Iso.ext (S.tensor.map₂_id (f ×ₘ g))

/-- A square with identity 2-cells of its legs. -/
theorem legsComm_refl {a b a' b' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) : LegsComm n n (Iso.refl u).hom (Iso.refl v).hom :=
  LegsComm.refl n

/-- Tensored squares and invertible 2-cells of their legs. -/
theorem legsComm_tensorNat {a b a' b' c d c' d' : M} {u₀ u₁ : a ⟶ a'} {u₀' u₁' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v₀ v₁ : c ⟶ c'} {v₀' v₁' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    {σ : u₀ ≫ x' ≅ x ≫ u₀'} {σ' : u₁ ≫ x' ≅ x ≫ u₁'} {τ : v₀ ≫ y' ≅ y ≫ v₀'}
    {τ' : v₁ ≫ y' ≅ y ≫ v₁'} {μ : u₀ ≅ u₁} {μ' : u₀' ≅ u₁'} {ν : v₀ ≅ v₁} {ν' : v₀' ≅ v₁'}
    (h : LegsComm σ σ' μ.hom μ'.hom) (h' : LegsComm τ τ' ν.hom ν'.hom) :
    LegsComm (S.tensorNat σ τ) (S.tensorNat σ' τ') (S.tensorHomIso μ ν).hom
      (S.tensorHomIso μ' ν').hom :=
  S.tensorNat_legs h h'

/-- The tensor of two composites of invertible 2-cells. -/
theorem tensorHomIso_trans {X X' Y Y' : M} {f g h : X ⟶ X'} {f' g' h' : Y ⟶ Y'} (e : f ≅ g)
    (i : g ≅ h) (e' : f' ≅ g') (i' : g' ≅ h') :
    S.tensorHomIso (e ≪≫ i) (e' ≪≫ i') = S.tensorHomIso e e' ≪≫ S.tensorHomIso i i' :=
  Iso.ext (S.tensor.map₂_comp (f := f ×ₘ f') (g := g ×ₘ g') (h := h ×ₘ h') (e.hom ×ₘ e'.hom)
    (i.hom ×ₘ i'.hom))

variable {X X' Y Z : M} (f : X ⟶ X')

/-- The identities of `firstNat` replace 1-cells isomorphic to them. -/
theorem legsComm_firstNat {g : Y ⟶ Y} {h : Z ⟶ Z} (s : g ≅ 𝟙 Y) (t : h ≅ 𝟙 Z) :
    LegsComm (S.assocNat f g h) (firstNat S f Y Z)
      (S.tensorHomIso (S.tensorHomIso (Iso.refl f) s) t).hom
      (S.tensorHomIso (Iso.refl f) (S.tensorHomIso s t ≪≫ S.tensorIdIso Y Z)).hom := by
  have h₁ : LegsComm (S.assocNat f g h) (S.assocNat f (𝟙 Y) (𝟙 Z))
      (S.tensorHomIso (S.tensorHomIso (Iso.refl f) s) t).hom
      (S.tensorHomIso (Iso.refl f) (S.tensorHomIso s t)).hom :=
    S.assocNat_legsComm (𝟙 f) s.hom t.hom
  unfold LegsComm at *
  rw [← Iso.refl_trans (Iso.refl f), tensorHomIso_trans, Iso.refl_trans, firstNat, Iso.trans_hom,
    Iso.trans_hom, reassoc_of% h₁, Bicategory.whiskerLeft_comp, whiskerLeftIso_hom]

/-- The identities of `lastNat` replace 1-cells isomorphic to them. -/
theorem legsComm_lastNat {g : Y ⟶ Y} {h : Z ⟶ Z} (s : g ≅ 𝟙 Y) (t : h ≅ 𝟙 Z) :
    LegsComm (S.assocNat g h f) (lastNat S Y Z f)
      (S.tensorHomIso (S.tensorHomIso s t ≪≫ S.tensorIdIso Y Z) (Iso.refl f)).hom
      (S.tensorHomIso s (S.tensorHomIso t (Iso.refl f))).hom := by
  have h₁ : LegsComm (S.assocNat g h f) (S.assocNat (𝟙 Y) (𝟙 Z) f)
      (S.tensorHomIso (S.tensorHomIso s t) (Iso.refl f)).hom
      (S.tensorHomIso s (S.tensorHomIso t (Iso.refl f))).hom :=
    S.assocNat_legsComm s.hom t.hom (𝟙 f)
  have h₂ : S.tensorHomIso (S.tensorHomIso s t ≪≫ S.tensorIdIso Y Z) (Iso.refl f) ≪≫
      S.tensorHomIso (S.tensorIdIso Y Z).symm (Iso.refl f) =
        S.tensorHomIso (S.tensorHomIso s t) (Iso.refl f) := by
    rw [← tensorHomIso_trans]
    simp
  unfold LegsComm at *
  rw [← h₁, lastNat, Iso.trans_hom, whiskerRightIso_hom, ← comp_whiskerRight_assoc,
    ← Iso.trans_hom, h₂]

/-- The naturality cell of the associator at identities. -/
theorem legsComm_assocNat_id (X Y Z : M) :
    LegsComm (S.assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)) (idNat (S.assocApp X Y Z)).symm
      (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl (𝟙 Z)) ≪≫ S.tensorIdIso _ Z).hom
      (S.tensorHomIso (Iso.refl (𝟙 X)) (S.tensorIdIso Y Z) ≪≫ S.tensorIdIso X _).hom := by
  have h := core_naturality_id S.associator.hom ((X, Y), Z)
    (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl (𝟙 Z)) ≪≫ S.tensorIdIso _ Z)
    (S.tensorHomIso (Iso.refl (𝟙 X)) (S.tensorIdIso Y Z) ≪≫ S.tensorIdIso X _) ?_ ?_
  · unfold LegsComm
    rw [Iso.symm_hom, idNat, Iso.trans_inv, Iso.symm_inv]
    exact h.symm
  · rfl
  · have h₀ : ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂Iso
        ((Bicategory.Prod.reassoc M M M).toPseudofunctor.mapId ((X, Y), Z))).hom = 𝟙 _ :=
      (((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂_id _
    refine Eq.trans ?_ (congrArg (· ≫ ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).mapId
      (X, (Y, Z))).hom) h₀.symm)
    exact (Category.id_comp _).symm

section Pentagonator

variable {S} (π : Pentagonator S)

/-- The pentagonator is natural in its first variable. -/
theorem pentagonator_first {A A' : M} (f : A ⟶ A') (B C D : M) :
    SquareComm
      (pasteNat (S.tensorNat (firstNat S f B C) (idNat (𝟙 D)))
        (pasteNat (firstNat S f (S.tensorObj B C) D)
          (S.tensorNat (idNat f) (idNat (S.assocApp B C D)).symm)))
      (pasteNat (firstNat S (S.tensorHom f (𝟙 B)) C D) (firstNat S f B (S.tensorObj C D)))
      (π.app A B C D).hom (π.app A' B C D).hom := by
  have s₁ := legsComm_tensorNat S (legsComm_firstNat S f (Iso.refl (𝟙 B)) (Iso.refl (𝟙 C)))
    (legsComm_refl (idNat (𝟙 D)))
  have s₂ := legsComm_firstNat S f (S.tensorIdIso B C) (Iso.refl (𝟙 D))
  have s₃ := legsComm_tensorNat S (legsComm_refl (idNat f)) (legsComm_assocNat_id S B C D)
  have t₁ := legsComm_firstNat S (S.tensorHom f (𝟙 B)) (Iso.refl (𝟙 C)) (Iso.refl (𝟙 D))
  have t₂ := legsComm_firstNat S f (Iso.refl (𝟙 B)) (S.tensorIdIso C D)
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂ s₃ t₁ t₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) _ (s₁.pasteNat (s₂.pasteNat s₃)) (t₁.pasteNat t₂)
    (π.app_squareComm f (𝟙 B) (𝟙 C) (𝟙 D))

/-- The pentagonator is natural in its second variable. -/
theorem pentagonator_second (A : M) {B B' : M} (f : B ⟶ B') (C D : M) :
    SquareComm
      (pasteNat (S.tensorNat (S.assocNat (𝟙 A) f (𝟙 C)) (idNat (𝟙 D)))
        (pasteNat (S.assocNat (𝟙 A) (S.tensorHom f (𝟙 C)) (𝟙 D))
          (S.tensorNat (idNat (𝟙 A)) (firstNat S f C D))))
      (pasteNat (firstNat S (S.tensorHom (𝟙 A) f) C D) (S.assocNat (𝟙 A) f (𝟙 (S.tensorObj C D))))
      (π.app A B C D).hom (π.app A B' C D).hom := by
  have s₁ := LegsComm.refl (S.tensorNat (S.assocNat (𝟙 A) f (𝟙 C)) (idNat (𝟙 D)))
  have s₂ := LegsComm.refl (S.assocNat (𝟙 A) (S.tensorHom f (𝟙 C)) (𝟙 D))
  have s₃ := legsComm_tensorNat S
    (legsComm_refl (idNat (𝟙 A)))
    (legsComm_firstNat S f (Iso.refl (𝟙 C)) (Iso.refl (𝟙 D)))
  have t₁ := legsComm_firstNat S (S.tensorHom (𝟙 A) f) (Iso.refl (𝟙 C)) (Iso.refl (𝟙 D))
  have t₂ : LegsComm (S.assocNat (𝟙 A) f (S.tensorHom (𝟙 C) (𝟙 D)))
    (S.assocNat (𝟙 A) f (𝟙 (S.tensorObj C D)))
    (S.tensorHomIso (S.tensorHomIso (Iso.refl (𝟙 A)) (Iso.refl f)) (S.tensorIdIso C D)).hom
    (S.tensorHomIso (Iso.refl (𝟙 A)) (S.tensorHomIso (Iso.refl f) (S.tensorIdIso C D))).hom :=
    S.assocNat_legsComm (𝟙 (𝟙 A)) (𝟙 f) (S.tensorIdIso C D).hom
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₃ t₁ t₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) _ (s₁.pasteNat (s₂.pasteNat s₃)) (t₁.pasteNat t₂)
    (π.app_squareComm (𝟙 A) f (𝟙 C) (𝟙 D))

/-- The pentagonator is natural in its third variable. -/
theorem pentagonator_third (A B : M) {C C' : M} (f : C ⟶ C') (D : M) :
    SquareComm
      (pasteNat (S.tensorNat (lastNat S A B f) (idNat (𝟙 D)))
        (pasteNat (S.assocNat (𝟙 A) (S.tensorHom (𝟙 B) f) (𝟙 D))
          (S.tensorNat (idNat (𝟙 A)) (S.assocNat (𝟙 B) f (𝟙 D)))))
      (pasteNat (S.assocNat (𝟙 (S.tensorObj A B)) f (𝟙 D)) (lastNat S A B (S.tensorHom f (𝟙 D))))
      (π.app A B C D).hom (π.app A B C' D).hom := by
  have s₁ := legsComm_tensorNat S (legsComm_lastNat S f (Iso.refl (𝟙 A)) (Iso.refl (𝟙 B)))
    (legsComm_refl (idNat (𝟙 D)))
  have s₂ := LegsComm.refl (S.assocNat (𝟙 A) (S.tensorHom (𝟙 B) f) (𝟙 D))
  have s₃ := LegsComm.refl (S.tensorNat (idNat (𝟙 A)) (S.assocNat (𝟙 B) f (𝟙 D)))
  have t₁ : LegsComm (S.assocNat (S.tensorHom (𝟙 A) (𝟙 B)) f (𝟙 D))
    (S.assocNat (𝟙 (S.tensorObj A B)) f (𝟙 D))
    (S.tensorHomIso (S.tensorHomIso (S.tensorIdIso A B) (Iso.refl f)) (Iso.refl (𝟙 D))).hom
    (S.tensorHomIso (S.tensorIdIso A B) (S.tensorHomIso (Iso.refl f) (Iso.refl (𝟙 D)))).hom :=
    S.assocNat_legsComm (S.tensorIdIso A B).hom (𝟙 f) (𝟙 (𝟙 D))
  have t₂ := legsComm_lastNat S (S.tensorHom f (𝟙 D)) (Iso.refl (𝟙 A)) (Iso.refl (𝟙 B))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ t₁ t₂
  exact SquareComm.of_legsComm_iso _ (Iso.refl _) (s₁.pasteNat (s₂.pasteNat s₃)) (t₁.pasteNat t₂)
    (π.app_squareComm (𝟙 A) (𝟙 B) f (𝟙 D))

/-- The pentagonator is natural in its last variable. -/
theorem pentagonator_last (A B C : M) {D D' : M} (f : D ⟶ D') :
    SquareComm
      (pasteNat (S.tensorNat (idNat (S.assocApp A B C)).symm (idNat f))
        (pasteNat (lastNat S A (S.tensorObj B C) f)
          (S.tensorNat (idNat (𝟙 A)) (lastNat S B C f))))
      (pasteNat (lastNat S (S.tensorObj A B) C f) (lastNat S A B (S.tensorHom (𝟙 C) f)))
      (π.app A B C D).hom (π.app A B C D').hom := by
  have s₁ := legsComm_tensorNat S (legsComm_assocNat_id S A B C)
    (legsComm_refl (idNat f))
  have s₂ := legsComm_lastNat S f (Iso.refl (𝟙 A)) (S.tensorIdIso B C)
  have s₃ := legsComm_tensorNat S
    (legsComm_refl (idNat (𝟙 A)))
    (legsComm_lastNat S f (Iso.refl (𝟙 B)) (Iso.refl (𝟙 C)))
  have t₁ := legsComm_lastNat S f (S.tensorIdIso A B) (Iso.refl (𝟙 C))
  have t₂ := legsComm_lastNat S (S.tensorHom (𝟙 C) f) (Iso.refl (𝟙 A)) (Iso.refl (𝟙 B))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂ s₃ t₁ t₂
  exact SquareComm.of_legsComm_iso _ (Iso.refl _) (s₁.pasteNat (s₂.pasteNat s₃)) (t₁.pasteNat t₂)
    (π.app_squareComm (𝟙 A) (𝟙 B) (𝟙 C) f)

end Pentagonator

section TwoUnitors

variable {S} {U : TensorUnit S}

/-- The naturality cell of the right unitor at an identity. -/
theorem legsComm_rNat_id (X : M) :
    LegsComm (U.rNat (𝟙 X)) (idNat (U.rApp X)).symm (S.tensorIdIso X U.unit).hom
      (Iso.refl (𝟙 X)).hom := by
  have h := core_naturality_id U.rightUnitor.hom X (S.tensorIdIso X U.unit) (Iso.refl (𝟙 X)) ?_ rfl
  · unfold LegsComm
    rw [Iso.symm_hom, idNat, Iso.trans_inv, Iso.symm_inv]
    exact h.symm
  · have h₀ : (S.tensor.map₂Iso
        ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.mapId X)).hom = 𝟙 _ :=
      S.tensor.map₂_id _
    refine Eq.trans ?_ (congrArg (· ≫ (S.tensor.mapId (X, U.unit)).hom) h₀.symm)
    exact (Category.id_comp _).symm

/-- The naturality cell of the left unitor at an identity. -/
theorem legsComm_lNat_id (X : M) :
    LegsComm (U.lNat (𝟙 X)) (idNat (U.lApp X)).symm (S.tensorIdIso U.unit X).hom
      (Iso.refl (𝟙 X)).hom := by
  have h := core_naturality_id U.leftUnitor.hom X (S.tensorIdIso U.unit X) (Iso.refl (𝟙 X)) ?_ rfl
  · unfold LegsComm
    rw [Iso.symm_hom, idNat, Iso.trans_inv, Iso.symm_inv]
    exact h.symm
  · have h₀ : (S.tensor.map₂Iso
        ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.mapId X)).hom = 𝟙 _ :=
      S.tensor.map₂_id _
    refine Eq.trans ?_ (congrArg (· ≫ (S.tensor.mapId (U.unit, X)).hom) h₀.symm)
    exact (Category.id_comp _).symm

variable (ν : TwoUnitors U)

/-- The inverse of the 2-unitor `μ` is natural in its second variable. -/
theorem middle_second (X : M) {Y Y' : M} (f : Y ⟶ Y') :
    SquareComm
      (pasteNat (lastNat S X U.unit f) (S.tensorNat (idNat (𝟙 X)) (U.lNat f)))
      (S.tensorNat (idNat (U.rApp X)).symm (idNat f)) (ν.middleApp X Y).hom
      (ν.middleApp X Y').hom := by
  have s₁ := legsComm_lastNat S f (Iso.refl (𝟙 X)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_refl (S.tensorNat (idNat (𝟙 X)) (U.lNat f))
  have t := legsComm_tensorNat S (legsComm_rNat_id X (U := U)) (legsComm_refl (idNat f))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ t
  exact SquareComm.of_legsComm_iso _ (Iso.refl _) (s₁.pasteNat s₂) t (ν.middle_naturality (𝟙 X) f)

/-- The inverse of the 2-unitor `μ` is natural in its first variable. -/
theorem middle_first {X X' : M} (f : X ⟶ X') (Y : M) :
    SquareComm
      (pasteNat (firstNat S f U.unit Y) (S.tensorNat (idNat f) (idNat (U.lApp Y)).symm))
      (S.tensorNat (U.rNat f) (idNat (𝟙 Y))) (ν.middleApp X Y).hom
      (ν.middleApp X' Y).hom := by
  have s₁ := legsComm_firstNat S f (Iso.refl (𝟙 U.unit)) (Iso.refl (𝟙 Y))
  have s₂ := legsComm_tensorNat S (legsComm_refl (idNat f)) (legsComm_lNat_id Y (U := U))
  have t := legsComm_refl (S.tensorNat (U.rNat f) (idNat (𝟙 Y)))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) (Iso.refl _) (s₁.pasteNat s₂) t
    (ν.middle_naturality f (𝟙 Y))

end TwoUnitors

end Checks.MonoidalBicategory
