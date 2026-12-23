/-
Lefschetz numbers and Euler characteristics of formal complexes are defined modulo homotopy.
-/
import Canon.BarNatan.FormalComplex
import Canon.Lemmas.BarNatan.TraceEuler

/-!
# Lefschetz numbers and Euler characteristics on `Kom/h(C)`

For a trace `τ` on a preadditive category `C` with a zero object, the Lefschetz number of an
endomorphism of a formal complex depends only on its class in `Kom/h(C)`, and formal complexes
that are isomorphic in `Kom/h(C)` have the same Euler characteristic (Bar-Natan, *Khovanov's
homology for tangles and cobordisms*, Proposition 10.4).  The statements about cochain
complexes are in `Canon/Lemmas/BarNatan/TraceEuler.lean`.
-/

open CategoryTheory

namespace BarNatan

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w}
  [AddCommGroup A]

/-- Two morphisms of formal complexes with the same class in `Kom/h(C)` are homotopic. -/
theorem Kom.nonempty_homotopy_of_quotient_map_eq {K L : Kom C} {f g : K ⟶ L}
    (h : (KomH.quotient C).map f = (KomH.quotient C).map g) : Nonempty (Homotopy f.hom g.hom) := by
  have hc : Congruence (Kom.homotopic C) :=
    { equivalence :=
        ⟨fun f => ⟨Homotopy.refl f.hom⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩
      comp_left := fun f _ _ ⟨h⟩ => ⟨h.compLeft f.hom⟩
      comp_right := fun g ⟨h⟩ => ⟨h.compRight g.hom⟩ }
  exact (@CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic C) hc _ _ f g).1 h

/-- **Lefschetz numbers are defined on `Kom/h(C)`** (Bar-Natan, Proposition 10.4 (1)).  Two
endomorphisms of a formal complex with the same class in `Kom/h(C)` have the same Lefschetz
number with respect to a trace. -/
theorem Kom.lefschetzNumber_eq_of_quotient_map_eq (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {K : Kom C}
    {F G : K ⟶ K} (h : (KomH.quotient C).map F = (KomH.quotient C).map G) :
    lefschetzNumber τ F.hom = lefschetzNumber τ G.hom := by
  obtain ⟨H⟩ := Kom.nonempty_homotopy_of_quotient_map_eq h
  exact lefschetzNumber_eq_of_homotopy τ hτ K.property H

/-- The Lefschetz number with respect to a trace descends to the endomorphisms of a formal
complex in `Kom/h(C)`: there is a function on these whose value on the class of a chain map is
the Lefschetz number of the chain map. -/
theorem Kom.exists_lefschetz_komH (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) (K : Kom C) :
    ∃ ℓ : ((KomH.quotient C).obj K ⟶ (KomH.quotient C).obj K) → A,
      ∀ F : K ⟶ K, ℓ ((KomH.quotient C).map F) = lefschetzNumber τ F.hom := by
  classical
  have hs : ∀ φ : (KomH.quotient C).obj K ⟶ (KomH.quotient C).obj K,
      ∃ F : K ⟶ K, (KomH.quotient C).map F = φ :=
    fun φ => (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective φ
  refine ⟨fun φ => lefschetzNumber τ (hs φ).choose.hom, fun F => ?_⟩
  exact Kom.lefschetzNumber_eq_of_quotient_map_eq τ hτ (hs ((KomH.quotient C).map F)).choose_spec

/-- **Euler characteristics are invariants of `Kom/h(C)`** (Bar-Natan, Proposition 10.4 (2)).
Two formal complexes that are isomorphic in `Kom/h(C)`, that is homotopy equivalent, have the
same Euler characteristic with respect to a trace. -/
theorem Kom.traceEulerChar_eq_of_iso (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {K L : Kom C}
    (e : (KomH.quotient C).obj K ≅ (KomH.quotient C).obj L) :
    traceEulerChar τ K.obj = traceEulerChar τ L.obj := by
  obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective e.hom
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective e.inv
  have h₁ : (KomH.quotient C).map (f ≫ g) = (KomH.quotient C).map (𝟙 K) := by
    rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
    exact (congrArg₂ (· ≫ ·) hf hg).trans e.hom_inv_id
  have h₂ : (KomH.quotient C).map (g ≫ f) = (KomH.quotient C).map (𝟙 L) := by
    rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
    exact (congrArg₂ (· ≫ ·) hg hf).trans e.inv_hom_id
  obtain ⟨H₁⟩ := Kom.nonempty_homotopy_of_quotient_map_eq h₁
  obtain ⟨H₂⟩ := Kom.nonempty_homotopy_of_quotient_map_eq h₂
  exact traceEulerChar_eq_of_homotopyEquiv τ hτ K.property L.property ⟨f.hom, g.hom, H₁, H₂⟩

/-- Homotopy equivalent formal complexes have the same Euler characteristic with respect to a
trace. -/
theorem Kom.HomotopyEquivalent.traceEulerChar_eq (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {K L : Kom C}
    (h : K.HomotopyEquivalent L) : traceEulerChar τ K.obj = traceEulerChar τ L.obj :=
  h.elim fun e => Kom.traceEulerChar_eq_of_iso τ hτ e

end BarNatan
