/-
The anomaly on the cylinder and the anomaly on the sphere.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction
import Canon.Lemmas.BordismPresentation.Signature.AnomalyLoop
import Canon.Lemmas.FurtherTheory.SignatureCircle.UnitTransport

/-!
# The anomaly on the cylinder and the anomaly on the sphere

In a modular object the anomaly on the cylinder is made in three steps: create a sphere next to the
cylinder, apply the anomaly on the sphere, and attach the sphere to the cylinder.  Without the
middle step the composite is the identity, by the zigzags.  Hence the anomaly on the sphere is the
identity if and only if the anomaly on the cylinder is (Lemma 42 and Corollary 43 of Bartlett,
Douglas, Schommer-Pries and Vicary).

## Main definitions

* `BordismPresentation.Signature.attachSphere`: the loop made by a sphere which is created and
  attached.

## Main results

* `BordismPresentation.Signature.attachSphere_nu_comp_anomaly`: the anomaly on the cylinder.
* `BordismPresentation.Signature.anomaly_eq_id_iff`: the two anomalies are trivial together.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar

section Attach

variable {B : Type u} [Bicategory.{w, v} B] {a p q : B} {r : p ⟶ a} {r' : a ⟶ p} {U : p ⟶ q}
  {E : q ⟶ p} {m : q ⟶ a} {d : a ⟶ q}

/-- The cylinder and the cup `U` next to it, joined by `η` and by the unitor `ρ`. -/
def joinCup (κ : r' ≫ r ≅ 𝟙 a) (ρ : U ≫ m ≅ r) (η : 𝟙 q ⟶ m ≫ d) : r' ≫ U ⟶ d :=
  𝟙 _ ⊗≫ (r' ≫ U) ◁ η ⊗≫ r' ◁ ρ.hom ▷ d ⊗≫ κ.hom ▷ d ⊗≫ 𝟙 _

/-- A sphere `s` created next to a cylinder and attached to it, over plain cells: its cup is joined
to the cylinder by `ρ` and its cap by the mate of `ρ⁻¹`, which `ρ⁻¹`, `μ` and `ε` make. -/
def attach (κ : r' ≫ r ≅ 𝟙 a) (ρ : U ≫ m ≅ r) (η : 𝟙 q ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
    (μ : E ≫ U ⟶ 𝟙 q) (s : 𝟙 p ⟶ U ≫ E) : 𝟙 a ⟶ 𝟙 a :=
  κ.inv ⊗≫ r' ◁ s ▷ r ⊗≫ joinCup κ ρ η ▷ (E ≫ r) ⊗≫ (d ≫ E) ◁ ρ.inv ⊗≫ d ◁ μ ▷ m ⊗≫ ε

variable (κ : r' ≫ r ≅ 𝟙 a) (ρ : U ≫ m ≅ r) (η : 𝟙 q ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)
  (μ : E ≫ U ⟶ 𝟙 q)

/-- By the zigzags the sphere made by the unit of an adjunction is attached without effect. -/
theorem attach_unit (ν : 𝟙 p ⟶ U ≫ E) (hν : leftZigzag ν μ = (λ_ U).hom ≫ (ρ_ U).inv)
    (hη : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv) : attach κ ρ η ε μ ν = 𝟙 _ := by
  calc attach κ ρ η ε μ ν
    _ = κ.inv ⊗≫ ((r' ◁ ν ⊗≫ joinCup κ ρ η ▷ E) ▷ r ≫ (d ≫ E) ◁ ρ.inv) ⊗≫ d ◁ μ ▷ m ⊗≫ ε := by
        simp only [attach]; bicategory
    _ = κ.inv ⊗≫ r' ◁ ρ.inv ⊗≫ r' ◁ ν ▷ U ▷ m ⊗≫ (joinCup κ ρ η ▷ (E ≫ U) ≫ d ◁ μ) ▷ m ⊗≫
          ε := by
        rw [← whisker_exchange]; bicategory
    _ = κ.inv ⊗≫ r' ◁ ρ.inv ⊗≫ r' ◁ leftZigzag ν μ ▷ m ⊗≫ joinCup κ ρ η ▷ m ⊗≫ ε := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = κ.inv ⊗≫ r' ◁ ρ.inv ⊗≫ (r' ≫ U) ◁ η ▷ m ⊗≫
          ((r' ◁ ρ.hom ⊗≫ κ.hom) ▷ (d ≫ m) ≫ 𝟙 a ◁ ε) ⊗≫ 𝟙 _ := by
        rw [hν]; simp only [joinCup]; bicategory
    _ = κ.inv ⊗≫ r' ◁ ρ.inv ⊗≫ (r' ≫ U) ◁ leftZigzag η ε ⊗≫ r' ◁ ρ.hom ⊗≫ κ.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = κ.inv ⊗≫ r' ◁ (ρ.inv ≫ ρ.hom) ⊗≫ κ.hom := by
        rw [hη]; bicategory
    _ = κ.inv ≫ κ.hom := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ := Iso.inv_hom_id κ

/-- A loop on the sphere that passes `m` may act on the cylinder after the sphere is attached. -/
theorem attach_inLoop (s : 𝟙 p ⟶ U ≫ E) {y : 𝟙 a ⟶ 𝟙 a} {z : 𝟙 q ⟶ 𝟙 q}
    (h : outLoop m y = inLoop z m) :
    attach κ ρ η ε μ (s ≫ U ◁ inLoop z E) = attach κ ρ η ε μ s ≫ y := by
  have hη : z ≫ η = η ≫ m ◁ inLoop y d := by
    have := inLoop_natural z η
    rw [inLoop_one, inLoop_comp₁, ← h, outLoop_whiskerRight] at this
    exact this
  have hj : outLoop (r' ≫ U) z ≫ joinCup κ ρ η = joinCup κ ρ η ≫ inLoop y d := by
    calc _ = 𝟙 _ ⊗≫ (r' ≫ U) ◁ (z ≫ η) ⊗≫ r' ◁ ρ.hom ▷ d ⊗≫ κ.hom ▷ d ⊗≫ 𝟙 _ := by
          simp only [outLoop, joinCup]; bicategory
      _ = 𝟙 _ ⊗≫ (r' ≫ U) ◁ η ⊗≫ ((r' ≫ U ≫ m) ◁ inLoop y d ≫
            (r' ◁ ρ.hom ⊗≫ κ.hom) ▷ d) ⊗≫ 𝟙 _ := by
          rw [hη]; bicategory
      _ = _ := by rw [whisker_exchange]; simp only [joinCup]; bicategory
  have hy := inLoop_natural y
    (𝟙 (d ≫ E ≫ r) ⊗≫ (d ≫ E) ◁ ρ.inv ⊗≫ d ◁ μ ▷ m ⊗≫ ε)
  rw [inLoop_one] at hy
  calc _ = κ.inv ⊗≫ r' ◁ s ▷ r ⊗≫ (outLoop (r' ≫ U) z ≫ joinCup κ ρ η) ▷ (E ≫ r) ⊗≫
        (d ≫ E) ◁ ρ.inv ⊗≫ d ◁ μ ▷ m ⊗≫ ε := by
        simp only [attach, inLoop, outLoop]; bicategory
    _ = κ.inv ⊗≫ r' ◁ s ▷ r ⊗≫ joinCup κ ρ η ▷ (E ≫ r) ⊗≫ (inLoop y (d ≫ E ≫ r) ≫
          (𝟙 (d ≫ E ≫ r) ⊗≫ (d ≫ E) ◁ ρ.inv ⊗≫ d ◁ μ ▷ m ⊗≫ ε)) := by
        rw [hj, inLoop_comp₁]; bicategory
    _ = _ := by rw [hy]; simp only [attach]; bicategory

end Attach

/-- A loop in the middle of `f ≫ g`, tensored with an identity. -/
theorem leftTensorUnit_comp_outLoop {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B)
    (X : B) {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (s : 𝟙 Y ⟶ f ≫ g) (x : 𝟙 Y' ⟶ 𝟙 Y') :
    S.leftTensorUnit X (s ≫ outLoop f x ▷ g) = S.leftTensorUnit X s ≫
      S.tensorHom (𝟙 X) f ◁ inLoop (pairLoop S (𝟙 _) x) (S.tensorHom (𝟙 X) g) := by
  have h := FurtherTheory.SignatureCircle.tensorCompLeft_inv_natural (S := S) X (outLoop f x) g
  rw [Iso.inv_comp_eq, tensorMap₂_outLoop_right] at h
  have hs := tensorMap₂_comp S.tensor (𝟙 (𝟙 X)) (𝟙 (𝟙 X)) s (outLoop f x ▷ g)
  rw [Category.comp_id, h] at hs
  simp only [TensorAssociator.leftTensorUnit, hs, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← outLoop_whiskerRight]

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The loop on `A` made by a sphere `s` which is created next to the cylinder and attached to
it. -/
def attachSphere (s : 𝟙 N.monoidal.tensorUnit.unit ⟶ D.unit ≫ D.counit) : 𝟙 D.obj ⟶ 𝟙 D.obj :=
  attach (N.monoidal.tensorUnit.rCounitIso D.obj) D.rightUnit D.eta D.epsilon
    (N.monoidal.leftTensorCounit D.obj D.mu) (N.monoidal.leftTensorUnit D.obj s)

/-- The anomaly on the sphere, written with the action of the anomaly on the cylinder. -/
theorem anomaly_eq_outLoop :
    D.anomaly = outLoop D.unit (D.bubble D.twist.hom (𝟙 _)) ▷ D.counit := by
  simp only [ModularObjectData.anomaly, outLoop]
  bicategory

variable {D}

/-- A new sphere is attached to the cylinder without effect. -/
theorem attachSphere_nu (hD : D.IsRibbon) : attachSphere D D.nu = 𝟙 _ := by
  have hB := biadjointLaw_of_isRibbon hD
  exact attach_unit _ _ _ _ _ _ (leftTensorAdjunction N.monoidal.toTensorAssociator D.obj
    ⟨D.nu, D.mu, hB.2.1.1, hB.2.1.2⟩).left_triangle hB.1.1

/-- **The anomaly on the cylinder**, from that on the sphere: let the anomaly act on a newly made
sphere, and join this sphere to the cylinder. -/
theorem attachSphere_nu_comp_anomaly (hD : D.IsRibbon) :
    attachSphere D (D.nu ≫ D.anomaly) = D.bubble D.twist.hom (𝟙 _) := by
  rw [anomaly_eq_outLoop, attachSphere, leftTensorUnit_comp_outLoop,
    attach_inLoop _ _ _ _ _ _ (outLoop_mul_bubble_twist' hD), ← attachSphere, attachSphere_nu hD,
    Category.id_comp]

/-- The anomaly on the sphere is the identity if and only if the anomaly on the cylinder is. -/
theorem anomaly_eq_id_iff (hD : D.IsRibbon) :
    D.anomaly = 𝟙 _ ↔ D.bubble D.twist.hom (𝟙 _) = 𝟙 _ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← attachSphere_nu_comp_anomaly hD, h, Category.comp_id, attachSphere_nu hD]
  · rw [anomaly_eq_outLoop, h, outLoop_id, id_whiskerRight]

end BordismPresentation.Signature
