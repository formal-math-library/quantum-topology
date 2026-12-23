import Canon.HigherFusion.FusionTwo.SyllepticCentre.Syllepsis
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Existence

/-!
# The syllepsis at the unit object

In a sylleptic monoidal bicategory the syllepsis trivialises the double braiding of any two objects.
At the unit object this is the canonical trivialisation.

## Main results

* `Supplements.UnitCentre.isUnital_fullTwistIso`: the syllepsis at the unit object is unital.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.UnitCentre

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}
  {H : Hexagonators β} {U : TensorUnit S} {ν : TwoUnitors U}

section Naturality

variable {a b t : M} {p : a ⟶ t} {q : b ⟶ t}

/-- The naturality cells of the inverse braiding are inverse squares. -/
theorem isInverseSquare_bNat (β : Braiding S) {A A' B B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    IsInverseSquare (braidE β A B).unit (braidE β A' B').unit (β.bNat f g) (β.bInvNat f g) :=
  β.unit.hom.as.naturality (f ×ₘ g)

variable (U) in
/-- The naturality cell of the right unitor at the inverse of an equivalence. -/
theorem overEdge_rNat_invTri (E : a ≌ b) (φ : E.hom ≫ q ≅ p) :
    overEdge (U.rNat E.inv) (invTri E φ) =
      invTri (tensorRightE S E U.unit) (overEdge (U.rNat E.hom) φ) := by
  have h := carries_rNat U (invTri E φ)
  rw [tensorTri_invTri_right, invTri_triPost] at h
  have h' := carries_invTri (E := tensorRightE S E U.unit) (carries_rNat U φ)
  ext
  exact (cancel_epi _).1 (Eq.trans h (Eq.symm h'))

variable {f g : a ⟶ b} {φ : f ≫ q ≅ p} {ψ : g ≫ q ≅ p} {σ : f ≅ g}

variable (S) in
/-- The tensor with an object on the left of a 2-cell that respects triangles. -/
theorem respects_tensorLeft (Z : M) (h : Respects φ ψ σ.hom) :
    Respects (tensorTri S (λ_ (𝟙 Z)) φ) (tensorTri S (λ_ (𝟙 Z)) ψ)
      (S.tensorHomIso (Iso.refl (𝟙 Z)) σ).hom :=
  Respects.map (F := S.tensor) (f := 𝟙 Z ×ₘ f) (g := 𝟙 Z ×ₘ g) (p := 𝟙 Z ×ₘ p) (q := 𝟙 Z ×ₘ q)
    (respects_prod (Respects.refl (λ_ (𝟙 Z))) h)

variable (U) in
/-- The right unitor is natural with respect to 2-cells that respect triangles. -/
theorem respects_rNat (h : Respects φ ψ σ.hom) :
    Respects (overEdge (U.rNat f) φ) (overEdge (U.rNat g) ψ)
      (S.tensorHomIso σ (Iso.refl (𝟙 U.unit))).hom := by
  have h₀ : Respects (tensorTri S φ (λ_ (𝟙 U.unit))) (tensorTri S ψ (λ_ (𝟙 U.unit)))
      (S.tensorHomIso σ (Iso.refl (𝟙 U.unit))).hom :=
    Respects.map (F := S.tensor) (f := f ×ₘ 𝟙 U.unit) (g := g ×ₘ 𝟙 U.unit) (p := p ×ₘ 𝟙 U.unit)
      (q := q ×ₘ 𝟙 U.unit) (respects_prod h (Respects.refl (λ_ (𝟙 U.unit))))
  exact (h₀.post (U.rApp t)).of_carries (carries_rNat U φ) (carries_rNat U ψ)

end Naturality

/-- A 2-cell that respects the triangles that squares over an edge become respects the squares. -/
theorem respects_of_overEdge {B : Type u} [Bicategory.{w, v} B] {a b s s' t : B} {f g : a ⟶ b}
    {p : a ⟶ s} {q : b ⟶ s'} {e : s ⟶ s'} {h : s ⟶ t} {h' : s' ⟶ t} (hh : IsEquivalence h')
    {n : f ≫ q ≅ p ≫ e} {m : g ≫ q ≅ p ≫ e} {k : e ≫ h' ≅ h} {σ : f ⟶ g}
    (H : Respects (overEdge n k) (overEdge m k) σ) : Respects n m σ := by
  refine Respects.of_post hh ((cancel_mono (α_ p e h' ≪≫ whiskerLeftIso p k).hom).1 ?_)
  simpa [Respects, overEdge] using H

variable {y : M} {v : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y}

/-- The syllepsis turns the canonical 2-morphism `β_{y,I} ≫ l_y ≅ r_y` into that for `β_{I,y}`. -/
theorem IsRight.isLeft (σ : Syllepsis β) (hσ : σ.CompatS H) (hv : IsRight H ν v) :
    IsLeft H ν (whiskerRightIso (σ.app U.unit y) (U.rApp y) ≪≫ invTri (braidE β y U.unit) v) := by
  have s := respects_trans (σ.app U.unit y) (invTri (braidE β y U.unit) v)
  have h := respects_overEdge v hv
  simp only [overEdge_triPost] at h
  simp only [overEdge_triComp, triPost_triComp] at h
  have h' := respects_mateH (x₁ := assocE S y U.unit U.unit)
    (x₂ := braidE β y (S.tensorObj U.unit U.unit)) (x₃ := assocE S U.unit U.unit y)
    (y₁ := tensorRightE S (braidE β y U.unit) U.unit) (y₂ := assocE S U.unit y U.unit)
    (y₃ := tensorLeftE S U.unit (braidE β y U.unit)) h
  rw [← overEdge_rNat_invTri, ← overEdge_inverse (isInverseSquare_bNat β (𝟙 y) (U.rApp U.unit)),
    ← hexRConj_inv] at h'
  simp only [← invTri_triPost, ← tensorTri_invTri_left] at h'
  refine respects_of_overEdge (h' := U.rApp y) (isEquivalence_app U.rightUnitor y)
    (k := whiskerRightIso (σ.app U.unit y) (U.rApp y) ≪≫ invTri (braidE β y U.unit) v) ?_
  simp only [overEdge_triPost]
  simp only [overEdge_triComp]
  rw [hσ]
  exact respects_sylHex (respects_of_squareComm (σ.naturality (U.rApp U.unit) (𝟙 y)) s) h'
    ((respects_tensorLeft S U.unit s).post (U.lApp y)).inverse (respects_rNat U s).inverse

/-- The syllepsis at the unit object is the canonical trivialisation. -/
theorem isUnital_fullTwistIso (ν : TwoUnitors U) (σ : Syllepsis β) (hσ : σ.CompatS H) (y : M) :
    IsUnital H ν (σ.fullTwistIso U.unit y) := by
  obtain ⟨v, hv⟩ := exists_isRight H ν y
  exact ⟨_, v, hv.isLeft σ hσ, hv, respects_trans_counit (braidE β y U.unit) (σ.app U.unit y) v⟩

end Supplements.UnitCentre
