import Canon.CobordismSingularities.Proofs.Assembly.Model
import Canon.CobordismSingularities.Proofs.Excision.Square

/-!
# The square handed over by excision

In the banded model `W` the union of the part `U` without top stratum and the product parts `V x`
of the labels is local in a part `Y`, which is local in all of `W`.  Forgetting the bands compares
`U` and `W` with a part `U'` and the whole of the model `W'` without bands, which receives the
bordisms with singularities and those of the shorter datum by encodings.  When the product maps of
the models of the parts, encoded, are the forgotten product maps into `W`, the square of the
product maps into `U'` and `W'` is cocartesian: this is what the deduction of the pairs asks for,
with the two encodings.

## Main results

* `CobordismSingularities.Excision.isEquivFor_attached_of_steps`: the locality steps composed.
* `CobordismSingularities.Excision.isCocartesianFor_forget`: the square without bands.
* `CobordismSingularities.Excision.isCocartesianFor_encode`: the square of the encoded products.
* `CobordismSingularities.Excision.isEquivFor_attached_of_forget`: locality without bands from
  locality with bands.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open Collar (attached le_attached partsTop partsBottom)

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {F : Diagram N} {J : Type}
  {U Y W : Sub F} {V : J → Sub F}

/-- **The locality steps composed**: from the union of the parts to a middle part, and from there
to the whole. -/
theorem isEquivFor_attached_of_steps (hC : IsTarget C) (h₁ : attached U V ≤ Y) (h₂ : Y ≤ W)
    (e₁ : IsLocal (Sub.homOfLE h₁)) (e₂ : IsLocal (Sub.homOfLE h₂)) :
    IsEquivFor C (Sub.homOfLE (h₁.trans h₂)) := by
  rw [← Sub.homOfLE_comp h₁ h₂]
  exact .of_isLocal (e₁.comp e₂) hC

/-- **Locality passes along forgetting bands.** A map of diagrams which takes the parts of a
model to those of another, by equivalences on the parts, their overlaps and the wholes, makes
their union an equivalence into the whole when it is one in the first. -/
theorem isEquivFor_attached_of_forget (hC : IsTarget C) {G : Diagram N} (η : F ⟶ G)
    {U₁ W₁ : Sub G} {V₁ : J → Sub G}
    (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U)
    (hmeet₁ : ∀ x y, x ≠ y → Sub.inter (V₁ x) (V₁ y) ≤ U₁)
    (hU : Sub.MapsInto η U U₁) (hV : ∀ x, Sub.MapsInto η (V x) (V₁ x))
    (hW : Sub.MapsInto η W W₁) (hle : attached U V ≤ W) (hle₁ : attached U₁ V₁ ≤ W₁)
    (eU : IsEquivFor C (Sub.restrictMap η U U₁ hU))
    (eV : ∀ x, IsEquivFor C (Sub.restrictMap η (V x) (V₁ x) (hV x)))
    (eUV : ∀ x, IsEquivFor C (Sub.restrictMap η (Sub.inter U (V x)) (Sub.inter U₁ (V₁ x))
      fun z hz ↦ ⟨hU z hz.1, hV x z hz.2⟩))
    (eW : IsEquivFor C (Sub.restrictMap η W W₁ hW)) (he : IsEquivFor C (Sub.homOfLE hle)) :
    IsEquivFor C (Sub.homOfLE hle₁) := by
  have hA : Sub.MapsInto η (attached U V) (attached U₁ V₁) := fun z hz ↦
    hz.imp (hU z) fun ⟨x, hx⟩ ↦ ⟨x, hV x z hx⟩
  let δ := Sub.restrictMap η (attached U V) (attached U₁ V₁) hA
  let α := sigmaMap fun x ↦ Sub.restrictMap η (Sub.inter U (V x)) (Sub.inter U₁ (V₁ x))
    fun z hz ↦ ⟨hU z hz.1, hV x z hz.2⟩
  let ν := sigmaMap fun x ↦ Sub.restrictMap η (V x) (V₁ x) (hV x)
  have sq := Collar.isPushout_attached hmeet
  have sq₁ := Collar.isPushout_attached hmeet₁
  have w' : partsTop U V ≫ Sub.homOfLE (le_attached U V) ≫ δ =
      Collar.partsLeft U V ≫ partsBottom U V ≫ δ := by rw [reassoc_of% sq.w]
  have hδ : IsEquivFor C δ := by
    refine (isCocartesianFor_iff_isEquivFor_gap hC sq δ rfl rfl).1 ?_
    refine (isCocartesianFor_iff_of_isEquivFor (α := α) (ν := ν) (δ := 𝟙 _)
      (β := Sub.restrictMap η U U₁ hU)
      (isEquivFor_sigmaMap hC _ eUV) eU (isEquivFor_sigmaMap hC _ eV)
      (.of_isLocal (isLocal_of_isIso _) hC) ?_ ?_ ?_ ?_ w' sq₁.w).2
      (Collar.isCocartesianFor_attached hmeet₁ hC)
    · exact sigma_hom_ext fun x ↦ rfl
    · exact sigmaMap_square fun x ↦ rfl
    · rw [Category.comp_id]
      rfl
    · rw [Category.comp_id]
      exact sigma_hom_ext fun x ↦ rfl
  refine hδ.of_comp_left ?_
  rw [show δ ≫ Sub.homOfLE hle₁ = Sub.homOfLE hle ≫ Sub.restrictMap η W W₁ hW from rfl]
  exact he.comp eW

variable {P Q : J → Diagram N} {l : ∀ x, P x ⟶ Q x}
  {p : ∀ x, P x ⟶ (Sub.inter U (V x)).toDiagram} {q : ∀ x, Q x ⟶ (V x).toDiagram}
  {U' W' : Diagram N} {ι' : U' ⟶ W'} {gU : U.toDiagram ⟶ U'} {gW : W.toDiagram ⟶ W'}

variable (hC : IsTarget C) (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U)
  (hW : attached U V ≤ W) (he : IsEquivFor C (Sub.homOfLE hW))
  (w : ∀ x, p x ≫ Sub.homOfLE (Sub.inter_le_right U (V x)) = l x ≫ q x)
  (h : ∀ x, IsCocartesianFor C (p x) (l x) (Sub.homOfLE (Sub.inter_le_right U (V x))) (q x))
  (hgU : IsEquivFor C gU) (hgW : IsEquivFor C gW)
  (wg : gU ≫ ι' = Sub.homOfLE ((le_attached U V).trans hW) ≫ gW)

include hC hmeet he w h hgU hgW wg in
/-- **The square without bands.** The models of the product parts, followed by the comparisons of
`U` and `W` with `U'` and `W'`, form a cocartesian square. -/
theorem isCocartesianFor_forget :
    IsCocartesianFor C
      (sigmaDesc fun x ↦ p x ≫ Sub.homOfLE (Sub.inter_le_left U (V x)) ≫ gU) (sigmaMap l) ι'
      (sigmaDesc fun x ↦ q x ≫ Sub.homOfLE ((Collar.part_le_attached U V x).trans hW) ≫ gW) := by
  have et : (sigmaMap p ≫ partsTop U V) ≫ gU =
      sigmaDesc fun x ↦ p x ≫ Sub.homOfLE (Sub.inter_le_left U (V x)) ≫ gU :=
    sigma_hom_ext fun x ↦ rfl
  have eb : (sigmaMap q ≫ partsBottom U V ≫ Sub.homOfLE hW) ≫ gW =
      sigmaDesc fun x ↦ q x ≫ Sub.homOfLE ((Collar.part_le_attached U V x).trans hW) ≫ gW :=
    sigma_hom_ext fun x ↦ by
      change (q x ≫ Sub.homOfLE (Collar.part_le_attached U V x) ≫ Sub.homOfLE hW) ≫ gW = _
      rw [Sub.homOfLE_comp, Category.assoc]
      rfl
  have := (isCocartesianFor_models hC hmeet hW he w h).paste wg
    ((isCocartesianFor_iff_bottom hgU wg).2 hgW)
  rwa [et, eb] at this

include hC hmeet he w h hgU hgW wg in
/-- **The square of the encoded products.** When the products `φ x`, `ψ x` into the bordisms of
the shorter datum and into those with singularities are encoded to the forgotten products, the
square that the deduction of the pairs asks for is cocartesian. -/
theorem isCocartesianFor_encode {B A : Diagram N} {g : B ⟶ U'} {f : A ⟶ W'}
    {φ : ∀ x, P x ⟶ B} {ψ : ∀ x, Q x ⟶ A}
    (hp : ∀ x, φ x ≫ g = p x ≫ Sub.homOfLE (Sub.inter_le_left U (V x)) ≫ gU)
    (hq : ∀ x, ψ x ≫ f =
      q x ≫ Sub.homOfLE ((Collar.part_le_attached U V x).trans hW) ≫ gW) :
    IsCocartesianFor C (sigmaDesc fun x ↦ φ x ≫ g) (sigmaMap l) ι'
      (sigmaDesc fun x ↦ ψ x ≫ f) := by
  simp only [hp, hq]
  exact isCocartesianFor_forget hC hmeet hW he w h hgU hgW wg

end CobordismSingularities.Excision

end
