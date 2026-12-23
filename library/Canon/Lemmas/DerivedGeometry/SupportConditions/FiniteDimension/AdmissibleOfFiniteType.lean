/-
Groupoids of finite type over a field with reduced fibres are admissible.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Admissible
import Canon.Lemmas.RingTheory.SmoothReduced
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Groupoids of finite type with reduced fibres

An affine groupoid of finite type over a field of characteristic zero, with the field fixed by
the arrows and with reduced fibres of the arrows over the primes of the objects, is admissible.

## Main results

* `DerivedGeometry.SupportConditions.IsGroupoidNerve.exists_isAdmissible`
* `DerivedGeometry.SupportConditions.IsGroupoidNerve.exists_isAdmissible_of_smooth`
-/

open CategoryTheory Limits FintypeCat

universe u

namespace DerivedGeometry.SupportConditions

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- A field generated as fractions by a ring receives every map from the ring with its kernel
through the residue field. -/
private lemma exists_residueField_iso {A L : CommRingCat.{u}} (f : A ⟶ L) (hL : IsField L)
    (hf : ∀ x : L, ∃ a b, f b ≠ 0 ∧ x * f b = f a) :
    ∃ (p : Ideal A) (_ : p.IsPrime) (e : CommRingCat.of p.ResidueField ≅ L),
      CommRingCat.ofHom (algebraMap A p.ResidueField) ≫ e.hom = f := by
  let _ : Field L := hL.toField
  let p := RingHom.ker f.hom
  have hp : p.IsPrime := RingHom.ker_isPrime f.hom
  let l : p.ResidueField →+* L := Ideal.ResidueField.lift p f.hom le_rfl fun a ha =>
    isUnit_iff_ne_zero.2 fun h0 => ha h0
  have hl : ∀ a, l (algebraMap A p.ResidueField a) = f a := fun a =>
    Ideal.ResidueField.lift_algebraMap p f.hom _ _ a
  refine ⟨p, hp, (RingEquiv.ofBijective l ⟨l.injective, fun x => ?_⟩).toCommRingCatIso,
    CommRingCat.hom_ext (RingHom.ext hl)⟩
  obtain ⟨a, b, hb, he⟩ := hf x
  refine ⟨algebraMap A p.ResidueField a / algebraMap A p.ResidueField b, ?_⟩
  rw [map_div₀, hl, hl, ← he, mul_div_cancel_right₀ x hb]

/-- A groupoid of finite type over a field of characteristic zero fixed by the arrows, whose
arrows have reduced fibres over the primes of the objects, is admissible. -/
theorem IsGroupoidNerve.exists_isAdmissible (hU : IsGroupoidNerve U) {k : Type u} [Field k]
    [CharZero k] (f : k →+* U.obj point) (hf : f.FiniteType)
    (he : (U.map (vertex (0 : of (Fin 2)))).hom.comp f =
      (U.map (vertex (1 : of (Fin 2)))).hom.comp f)
    (hft : ((U.map (vertex (0 : of (Fin 2)))).hom.comp f).FiniteType)
    (hfib : ∀ (p : Ideal (U.obj point)) [p.IsPrime],
      letI : Algebra (U.obj point) (U.obj (of (Fin 2))) :=
        (U.map (vertex (1 : of (Fin 2)))).hom.toAlgebra
      _root_.IsReduced (p.Fiber (U.obj (of (Fin 2))))) :
    ∃ d, IsAdmissible U d := by
  classical
  have hA : IsNoetherianRing (U.obj point) :=
    let _ : Algebra k (U.obj point) := f.toAlgebra
    have : Algebra.FiniteType k (U.obj point) := hf
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨s, hs⟩ : ∃ s : Finset (U.obj (of (Fin 2))),
      Subring.closure (Set.range (U.map (vertex (0 : of (Fin 2)))).hom ∪
        Set.range (U.map (vertex (1 : of (Fin 2)))).hom ∪ ↑s) = ⊤ := by
    let _ : Algebra k (U.obj (of (Fin 2))) :=
      ((U.map (vertex (0 : of (Fin 2)))).hom.comp f).toAlgebra
    have : Algebra.FiniteType k (U.obj (of (Fin 2))) := hft
    obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k (U.obj (of (Fin 2)))›.out
    refine ⟨s, eq_top_iff.2 fun x _ => ?_⟩
    have hx : x ∈ (Algebra.adjoin k (s : Set (U.obj (of (Fin 2))))).toSubring :=
      hs.ge (Algebra.mem_top (R := k) (x := x))
    rw [Algebra.adjoin_eq_ring_closure] at hx
    refine Subring.closure_mono (Set.union_subset_union_left _ ?_) hx
    rintro _ ⟨a, rfl⟩
    exact Or.inl ⟨f a, rfl⟩
  obtain ⟨d, hd⟩ := hU.exists_hasStableGenerators s hs
  refine ⟨d, hU, ⟨k, inferInstance, inferInstance, f, hf, he⟩, fun {L C} φ g h hL hφ hC => ?_, hd⟩
  obtain ⟨p, hp, e, hpe⟩ := exists_residueField_iso φ hL hφ
  let _ : Algebra (U.obj point) (U.obj (of (Fin 2))) :=
    (U.map (vertex (1 : of (Fin 2)))).hom.toAlgebra
  have hC' : IsPushout (U.map (vertex (1 : of (Fin 2))))
      (CommRingCat.ofHom (algebraMap (U.obj point) p.ResidueField)) g (e.hom ≫ h) :=
    hC.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp [← hpe]) (by simp)
      (by simp)
  let i := (CommRingCat.isPushout_tensorProduct (U.obj point) p.ResidueField
    (U.obj (of (Fin 2)))).isoIsPushout _ _ hC'.flip
  have := hfib p
  exact isReduced_of_injective i.inv.hom i.symm.commRingCatIsoToRingEquiv.injective

/-- A smooth groupoid of finite type over a field of characteristic zero fixed by the arrows is
admissible. -/
theorem IsGroupoidNerve.exists_isAdmissible_of_smooth (hU : IsGroupoidNerve U) {k : Type u}
    [Field k] [CharZero k] (f : k →+* U.obj point) (hf : f.FiniteType)
    (he : (U.map (vertex (0 : of (Fin 2)))).hom.comp f =
      (U.map (vertex (1 : of (Fin 2)))).hom.comp f)
    (hsm : (U.map (vertex (1 : of (Fin 2)))).hom.Smooth) :
    ∃ d, IsAdmissible U d := by
  let _ : Algebra (U.obj point) (U.obj (of (Fin 2))) :=
    (U.map (vertex (1 : of (Fin 2)))).hom.toAlgebra
  have : Algebra.Smooth (U.obj point) (U.obj (of (Fin 2))) := hsm
  have h₁ : (U.map (vertex (1 : of (Fin 2)))).hom.FiniteType :=
    (inferInstance : Algebra.FiniteType (U.obj point) (U.obj (of (Fin 2))))
  have h₀ : (U.map (vertex (0 : of (Fin 2)))).hom.FiniteType := by
    let σ : of (Fin 2) ≅ of (Fin 2) := FintypeCat.equivEquivIso (Equiv.swap 0 1)
    rw [show vertex (0 : of (Fin 2)) = vertex (1 : of (Fin 2)) ≫ σ.hom from
      FintypeCat.hom_ext _ _ fun _ => rfl, U.map_comp, CommRingCat.hom_comp]
    exact (RingHom.FiniteType.of_surjective _
      (U.mapIso σ).commRingCatIsoToRingEquiv.surjective).comp h₁
  exact hU.exists_isAdmissible f hf he (h₀.comp hf) fun p _ =>
    Algebra.Smooth.isReduced_of_field p.ResidueField

end DerivedGeometry.SupportConditions
