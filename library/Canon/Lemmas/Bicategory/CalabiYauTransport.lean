/-
Calabi–Yau structures are carried along equivalences in exactly one way.
-/
import Canon.Lemmas.Bicategory.CalabiYauHom
import Canon.Lemmas.Bicategory.SerreNatLegs
import Canon.Lemmas.Bicategory.SerreNatTransport
import Canon.Lemmas.Bicategory.TransportExists

/-!
# Transport of Calabi–Yau structures along equivalences

Let `(X, λ)` be a Calabi–Yau object of a symmetric monoidal bicategory and let `f : X → Y` be
an equivalence to a fully dualizable object `Y` with duality data.  The duality data of `X` can
be transported along `f`, and the naturality 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X` of the Serre
automorphisms does not depend on the transport.  Since whiskering with the equivalence `f` is
bijective on 2-cells and reflects invertible 2-cells, there is exactly one trivialisation `λ'`
of `S_Y` with which `f` is compatible with the trivialisations `λ` and `λ'`.  For the identity
of `X` this says that other duality data of `X` carry exactly one trivialisation joined to `λ`
by the identity: the duality data that a Calabi–Yau object carries do not matter.

## Main results

* `SymMonBicat.CalabiYauObject.isCompatible_iff_forall_transport`: an equivalence is compatible
  with the trivialisations exactly when the equation between the trivialisations holds for
  every transport of the duality data.
* `SymMonBicat.CalabiYauObject.existsUnique_triv_isCompatible`: the unique trivialisation of
  the target along an equivalence.
* `SymMonBicat.CalabiYauObject.IsCompatible.of_iso`: an equivalence isomorphic to a 1-cell
  that is compatible with the trivialisations is compatible with them.
* `SymMonBicat.CalabiYauObject.IsCompatible.of_inverse`: an inverse of an equivalence that is
  compatible with the trivialisations is compatible with them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SymMonBicat.CalabiYauObject

open AdjointDualPair

variable {C : SymMonBicat.{w, v, u}}

/-- An equivalence is compatible with the trivialisations of two Calabi–Yau objects exactly
when the equation between the trivialisations holds for every transport of the duality data
along it: a transport exists, and the equation does not depend on it. -/
theorem isCompatible_iff_forall_transport (X Y : C.CalabiYauObject)
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : IsEquivalence f) :
    X.IsCompatible Y f ↔
      ∀ T : X.dual.TransportAlong Y.dual f,
        f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom := by
  constructor
  · exact fun h T => h.eq_of_transport T
  · intro h
    obtain ⟨T⟩ := nonempty_transportAlong (D := X.dual) (D' := Y.dual) hf
    exact .of_transport hf T (h T)

/-- Along an equivalence `f` from the object of a Calabi–Yau object `(X, λ)` to a fully
dualizable object with duality data `D'`, there is exactly one trivialisation `λ'` of the Serre
automorphism of `D'` with which `f` is compatible with the trivialisations `λ` and `λ'`. -/
theorem existsUnique_triv_isCompatible (X : C.CalabiYauObject) (D' : C.AdjointDualPair)
    (hD' : C.monoidal.IsFullyDualizableObject D'.pair.left)
    {f : X.dual.pair.left ⟶ D'.pair.left} (hf : IsEquivalence f) :
    ∃! t : D'.serre ≅ 𝟙 D'.pair.left, X.IsCompatible ⟨D', hD', t⟩ f := by
  obtain ⟨T⟩ := nonempty_transportAlong (D := X.dual) (D' := D') hf
  obtain ⟨f', -, ⟨j⟩⟩ := id hf
  obtain ⟨χ, hχ⟩ := exists_whiskerLeft_eq hf
    (T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv)
  have : IsIso (f ◁ χ) := by
    rw [hχ]
    infer_instance
  have : IsIso χ := isIso_of_isIso_whiskerLeft j χ
  refine ⟨asIso χ, IsCompatible.of_transport hf T ?_, ?_⟩
  · simp [hχ]
  · intro t ht
    refine Iso.ext (eq_of_whiskerLeft_eq j ?_)
    rw [asIso_hom, hχ, ← cancel_mono (ρ_ f).hom]
    simpa using ht.eq_of_transport T

/-- An equivalence isomorphic to a 1-cell that is compatible with the trivialisations of two
Calabi–Yau objects is compatible with them: the naturality 2-cells of the Serre automorphisms
commute with invertible 2-cells between the 1-cells. -/
theorem IsCompatible.of_iso {X Y : C.CalabiYauObject}
    {f f₂ : X.dual.pair.left ⟶ Y.dual.pair.left} (h : X.IsCompatible Y f)
    (hf₂ : IsEquivalence f₂) (φ : f ≅ f₂) : X.IsCompatible Y f₂ := by
  obtain ⟨T⟩ := nonempty_transportAlong (D := X.dual) (D' := Y.dual) h.1
  have hT := h.eq_of_transport T
  obtain ⟨T₂⟩ := nonempty_transportAlong (D := X.dual) (D' := Y.dual) hf₂
  obtain ⟨θ, hθ⟩ := Y.dual.pair.exists_tensor_map₂_whiskerRight_ev_eq hf₂
    (C.monoidal.tensor.map₂ (φ.inv ×ₘ 𝟙 T.right) ▷ Y.dual.pair.ev ≫ T.evIso.inv ≫ T₂.evIso.hom)
  have h : T.evIso.hom ≫ C.monoidal.tensor.map₂ (φ.hom ×ₘ θ) ▷ Y.dual.pair.ev =
      T₂.evIso.hom := by
    have e : C.monoidal.tensor.map₂ (φ.hom ×ₘ θ) =
        C.monoidal.tensor.map₂ (φ.hom ×ₘ 𝟙 T.right) ≫
          C.monoidal.tensor.map₂ (𝟙 f₂ ×ₘ θ : (f₂ ×ₘ T.right) ⟶ (f₂ ×ₘ T₂.right)) := by
      rw [← C.monoidal.tensor.map₂_comp]
      congr 1
      exact Prod.ext (by simp) (by simp)
    have e' : C.monoidal.tensor.map₂ (φ.hom ×ₘ 𝟙 T.right) ≫
        C.monoidal.tensor.map₂
          (φ.inv ×ₘ 𝟙 T.right : (f₂ ×ₘ T.right) ⟶ (f ×ₘ T.right)) = 𝟙 _ := by
      rw [← C.monoidal.tensor.map₂_comp, ← C.monoidal.tensor_map₂_id_id]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [e, comp_whiskerRight, hθ, ← comp_whiskerRight_assoc, e']
    simp
  have key := TransportAlong.serreNaturality_legs T T₂ φ.hom θ h
  refine .of_transport hf₂ T₂ ?_
  rw [← cancel_epi (φ.hom ▷ Y.dual.serre)]
  calc
    _ = (f ◁ Y.triv.hom ≫ (ρ_ f).hom) ≫ φ.hom := by
      rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
    _ = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom ≫ φ.hom := by
      rw [hT]
      simp
    _ = (T.serreNaturality.hom ≫ X.dual.serre ◁ φ.hom) ≫ X.triv.hom ▷ f₂ ≫ (λ_ f₂).hom := by
      rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
    _ = _ := by
      rw [← key, Category.assoc]

/-- An inverse of an equivalence that is compatible with the trivialisations of two Calabi–Yau
objects is compatible with them in the other direction. -/
theorem IsCompatible.of_inverse {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : X.IsCompatible Y f)
    {f' : Y.dual.pair.left ⟶ X.dual.pair.left}
    (i : 𝟙 X.dual.pair.left ≅ f ≫ f') (j : f' ≫ f ≅ 𝟙 Y.dual.pair.left) :
    Y.IsCompatible X f' := by
  obtain ⟨t, ht, -⟩ := existsUnique_triv_isCompatible Y X.dual X.fullyDualizable
    (f := f') ⟨f, ⟨j.symm⟩, ⟨i.symm⟩⟩
  have h₁ : X.IsCompatible ⟨X.dual, X.fullyDualizable, t⟩ (𝟙 X.dual.pair.left) :=
    (hf.comp ht).of_iso (IsEquivalence.id _) i.symm
  have e : t = X.triv :=
    (existsUnique_triv_isCompatible X X.dual X.fullyDualizable
      (IsEquivalence.id _)).unique h₁ (IsCompatible.id X)
  rw [e] at ht
  exact ht

end CategoryTheory.Bicategory.SymMonBicat.CalabiYauObject
