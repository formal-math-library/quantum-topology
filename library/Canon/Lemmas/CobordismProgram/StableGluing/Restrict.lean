import Canon.Lemmas.CobordismProgram.StableGluing.Bijective

/-!
# Spectra on levelwise subsets

Levelwise subsets closed under the structure maps form a spectrum, and lifting problems solved
between such spectra are solved inside the subsets.

## Main definitions

* `CobordismProgram.StableGluing.restrict`: the spectrum on levelwise subsets.
* `CobordismProgram.StableGluing.restrictHom`: a map between such spectra.

## Main results

* `CobordismProgram.StableGluing.solvable_of_restrict`
-/

universe u

open CategoryTheory Set SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.StableGluing

/-- The spectrum formed by levelwise subsets that contain the base points and are closed under the
structure maps. -/
def restrict (Y : SequentialSpectrum.{u}) (R : ∀ k, Set (Y.space k)) (hb : ∀ k, Y.base k ∈ R k)
    (hR : ∀ k t y, y ∈ R k → Y.structMap k (t, y) ∈ R (k + 1)) : SequentialSpectrum.{u} where
  space k := R k
  base k := ⟨Y.base k, hb k⟩
  structMap k := ⟨fun p => ⟨Y.structMap k (p.1, p.2.1), hR k _ _ p.2.2⟩,
    ((Y.structMap k).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  structMap_zero k _ := Subtype.ext (Y.structMap_zero k _)
  structMap_one k _ := Subtype.ext (Y.structMap_one k _)
  structMap_base k t := Subtype.ext (Y.structMap_base k t)

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) {S : ∀ k, Set (X.space k)}
  {R : ∀ k, Set (Y.space k)} {hSb : ∀ k, X.base k ∈ S k}
  {hS : ∀ k t x, x ∈ S k → X.structMap k (t, x) ∈ S (k + 1)} {hRb : ∀ k, Y.base k ∈ R k}
  {hR : ∀ k t y, y ∈ R k → Y.structMap k (t, y) ∈ R (k + 1)}

/-- A map of spectra between levelwise subsets. -/
def restrictHom (h : ∀ k x, x ∈ S k → Hom.app f k x ∈ R k) :
    restrict X S hSb hS ⟶ restrict Y R hRb hR where
  app k := ⟨fun x => ⟨Hom.app f k x.1, h k _ x.2⟩,
    ((Hom.app f k).continuous.comp continuous_subtype_val).subtype_mk _⟩
  app_base k := Subtype.ext (f.app_base k)
  app_structMap k t x := Subtype.ext (f.app_structMap k t x.1)

/-- A problem solvable between levelwise subsets is solvable inside them. -/
theorem solvable_of_restrict (h : ∀ k x, x ∈ S k → Hom.app f k x ∈ R k) {k m : ℕ}
    {γ : (Fin m → I) → (restrict X S hSb hS).space k}
    {H : (Fin m → I) → (restrict Y R hRb hR).space k}
    (hs : Solvable (restrictHom f h (hSb := hSb) (hS := hS) (hRb := hRb) (hR := hR))
      (fun _ => univ) k m γ H) :
    ∀ {γ' : (Fin m → I) → X.space k} {H' : (Fin m → I) → Y.space k},
      (∀ x ∈ Cube.boundary (Fin m), γ' x = (γ x).1) → (∀ x, H' x = (H x).1) →
        Solvable f R k m γ' H' := by
  induction hs with
  | solved Sol =>
    intro γ' H' hγ hH
    obtain ⟨Sol⟩ := Sol
    exact .solved ⟨⟨fun x => (Sol.lift x).1, fun p => (Sol.homotopy p).1,
      continuous_subtype_val.comp Sol.continuous_lift,
      continuous_subtype_val.comp Sol.continuous_homotopy,
      fun x => (congrArg Subtype.val (Sol.homotopy_zero x)).trans (hH x).symm,
      fun x => congrArg Subtype.val (Sol.homotopy_one x),
      fun x hx => (congrArg Subtype.val (Sol.lift_boundary x hx)).trans (hγ x hx).symm,
      fun s x hx => (congrArg Subtype.val (Sol.homotopy_boundary s x hx)).trans (hH x).symm,
      fun p => (Sol.homotopy p).2⟩⟩
  | @suspended k m γ H _ ih =>
    intro γ' H' hγ hH
    refine .suspended (ih (fun y hy => ?_) fun y =>
      congrArg (fun z => Y.structMap k (y 0, z)) (hH _))
    rw [← suspendSet_boundary] at hy
    rcases hy with h | h | h
    · exact (suspend_end γ' (Or.inl h)).trans (congrArg Subtype.val (suspend_end γ (Or.inl h))).symm
    · exact (suspend_end γ' (Or.inr h)).trans (congrArg Subtype.val (suspend_end γ (Or.inr h))).symm
    · exact congrArg (fun z => X.structMap k (y 0, z)) (hγ _ h)

end CobordismProgram.StableGluing
