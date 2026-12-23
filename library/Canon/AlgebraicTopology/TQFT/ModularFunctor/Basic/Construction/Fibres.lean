import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]


namespace Fibres

open ExtendedSurface

lemma param_eq {Y : ExtendedSurface} {i j : Y.boundaryIndex} {s t : stdPLCircle}
    (h : Y.param i s = Y.param j t) : i = j ∧ s = t := by
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨s, rfl⟩ ⟨t, h.symm⟩
  subst hij
  exact ⟨rfl, Y.param_injective i h⟩

lemma gluingRel_iff {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {x y : Y.carrier} :
    Y.GluingRel τ x y ↔ ∃ i s, (τ i ≠ i ∧ τ (τ i) = i) ∧ x = Y.param i s ∧
      y = Y.param (τ i) (stdPLCircle.reflect s) := by
  constructor
  · rintro ⟨i, hi, s, t, ht, rfl, rfl⟩
    have : t = stdPLCircle.reflect s :=
      Subtype.ext (ht.trans (stdPLCircle.reflectLinear_apply _).symm)
    exact ⟨i, s, hi, rfl, by rw [this]⟩
  · rintro ⟨i, s, hi, rfl, rfl⟩
    exact ⟨i, hi, s, _, stdPLCircle.reflectLinear_apply _, rfl, rfl⟩

def R (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (x y : Y.carrier) : Prop :=
  x = y ∨ Y.GluingRel τ x y

lemma gluingRel_symm {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    (hτ : Function.Involutive τ) {x y : Y.carrier} (h : Y.GluingRel τ x y) :
    Y.GluingRel τ y x := by
  obtain ⟨i, s, hi, rfl, rfl⟩ := gluingRel_iff.1 h
  refine gluingRel_iff.2 ⟨τ i, stdPLCircle.reflect s, ?_, rfl, ?_⟩
  · refine ⟨?_, by rw [hτ i]⟩
    rw [hτ i]; exact fun h => hi.1 h.symm
  · rw [hτ i, stdPLCircle.reflect_reflect]

lemma gluingRel_trans {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    (hτ : Function.Involutive τ) {x y z : Y.carrier} (h : Y.GluingRel τ x y)
    (h' : Y.GluingRel τ y z) : x = z := by
  obtain ⟨i, s, -, rfl, rfl⟩ := gluingRel_iff.1 h
  obtain ⟨i₂, s₂, -, hy, rfl⟩ := gluingRel_iff.1 h'
  obtain ⟨rfl, rfl⟩ := param_eq hy
  rw [hτ i, stdPLCircle.reflect_reflect]

lemma equivalence_R {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    (hτ : Function.Involutive τ) : Equivalence (R Y τ) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (gluingRel_symm hτ h)
  trans := by
    rintro x y z (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inl (gluingRel_trans hτ h h')

lemma not_gluingRel_of_fixed {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {i : Y.boundaryIndex} (hi : τ i = i) (t : stdPLCircle) (y : Y.carrier) :
    ¬ Y.GluingRel τ (Y.param i t) y := by
  intro h
  obtain ⟨i', s, hi', hx, -⟩ := gluingRel_iff.1 h
  obtain ⟨rfl, -⟩ := param_eq hx
  exact hi'.1 hi

end Fibres

open DijkgraafWitten.Fibres in
theorem fibre : Fibre := by
  intro Y τ hτ y y'
  show Quot.mk _ y = Quot.mk _ y' ↔ _
  constructor
  · intro h
    have hE := Quot.eqvGen_exact h
    clear h
    induction hE with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact (equivalence_R hτ).symm ih
    | trans a b c _ _ ih₁ ih₂ => exact (equivalence_R hτ).trans ih₁ ih₂
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

namespace Fibres
theorem glueIdx (h1 : Fibre) (h2 : GlueBdry) : GlueIdx := by
  intro Y τ Z e he
  let σf : {i // τ i = i} → Z.boundaryIndex := fun i => Classical.choose (h2 Y τ Z e he i.1 i.2)
  have hσ : ∀ i t, e (Z.param (σf i) t) = Y.gluingMap τ (Y.param i.1 t) :=
    fun i => Classical.choose_spec (h2 Y τ Z e he i.1 i.2)
  have hinj : Function.Injective σf := by
    intro i i' hii'
    have h := (hσ i (vtx 0)).symm.trans (hii' ▸ hσ i' (vtx 0))
    rcases (h1 Y τ he.1 _ _).1 h with h | h
    · exact Subtype.ext (param_eq h).1
    · exact absurd h (not_gluingRel_of_fixed i.2 _ _)
  have hsurj : Function.Surjective σf := by
    intro j
    obtain ⟨i, hi, hj⟩ := he.2.2.2.2 j
    refine ⟨⟨i, hi⟩, ?_⟩
    have h := e.injective ((hσ ⟨i, hi⟩ (vtx 0)).trans (hj (vtx 0)).symm)
    exact (param_eq h).1
  exact ⟨Equiv.ofBijective σf ⟨hinj, hsurj⟩, hσ⟩

end Fibres

end DijkgraafWitten
