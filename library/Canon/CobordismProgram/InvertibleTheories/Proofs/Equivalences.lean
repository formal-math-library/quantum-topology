import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart
import Canon.CobordismProgram.InvertibleTheories.Proofs.Picard.Components

/-!
# Equivalences of targets are inverted

A weak equivalence of targets reflects invertible objects, so it induces a weak equivalence at
every value of `pic`; hence the coherent maps into `pic`, and every functor of the target weakly
equivalent to them, send it to a weak equivalence.

## Main results

* `CobordismProgram.isWeakEquivalence_picardGammaSpace_map`
* `CobordismProgram.AreWeaklyEquivalent.isWeakEquivalence_map`
* `CobordismProgram.isWeakEquivalence_coherentFunctor_picard_map`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace TensorCat

universe u

namespace CobordismProgram

variable {n : ℕ}

/-- A weak equivalence of targets reflects invertible objects. -/
theorem isInvertibleObj_of_app {C C' : Target.{u} n} (G : C ⟶ C')
    (hG : (Target n).weakEquivalences G) (x : (C.obj.obj (1 : ℕ)).Obj)
    (hx : IsInvertibleObj C'.obj (objMap (G.hom.app (1 : ℕ)) x)) : IsInvertibleObj C.obj x := by
  obtain ⟨y', p', e', h0, -, hf⟩ := hx
  have lift : ∀ (k : SegalGamma) (a : (C'.obj.obj k).Obj), ∃ b : (C.obj.obj k).Obj,
      SSet.π₀.mk (objMap (G.hom.app k) b) = SSet.π₀.mk a := fun k a => by
    obtain ⟨c, hc⟩ := (hG k (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk a)
    obtain ⟨b, rfl⟩ := c.mk_surjective
    exact ⟨b, hc⟩
  obtain ⟨p, hp⟩ := lift (2 : ℕ) p'
  obtain ⟨e, he⟩ := lift (0 : ℕ) e'
  have img : ∀ {a b : SegalGamma} (φ : a ⟶ b) {s : (C.obj.obj a).Obj} {s' : (C'.obj.obj a).Obj},
      SSet.π₀.mk (objMap (G.hom.app a) s) = SSet.π₀.mk s' →
      SSet.π₀.mk (objMap (G.hom.app b) (objMap (C.obj.map φ) s)) =
        SSet.π₀.mk (objMap (C'.obj.map φ) s') := fun {a b} φ {s s'} h =>
    (congrArg SSet.π₀.mk (congrArg (fun α => objMap α s) (G.hom.naturality φ))).trans
      (congrArg (SSet.mapπ₀ ((C'.obj.map φ).app (op (zeroIndex n)))) h)
  have reflect : ∀ a b : (C.obj.obj (1 : ℕ)).Obj,
      SSet.π₀.mk (objMap (G.hom.app (1 : ℕ)) a) = SSet.π₀.mk (objMap (G.hom.app (1 : ℕ)) b) →
        IsEquivalentObj (C.obj.obj (1 : ℕ)) a b := fun a b h =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (C.property.2 _) a b).2
      ((hG (1 : ℕ) (op (zeroIndex n))).bijective_mapπ₀.1 h)
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (C'.property.2 _)] at h0 hf
  exact ⟨_, p, e, reflect _ _ ((img _ hp).trans h0), IsEquivalentObj.refl _ _,
    reflect _ _ ((img _ hp).trans (hf.trans (img _ he).symm))⟩

/-- A weak equivalence of targets is a weak equivalence at every value of `pic`. -/
theorem isWeakEquivalence_picardGammaSpace_map {C C' : Target.{u} n} (G : C ⟶ C')
    (hG : (Target n).weakEquivalences G) (k : SegalGamma) :
    IsWeakEquivalence (((picardGammaSpace n).map G).app k) := by
  have := kanComplex_obj C.property k (op (zeroIndex n))
  have := kanComplex_obj C'.property k (op (zeroIndex n))
  refine (isComponentInclusion_picard C.property k (op (zeroIndex n))).isWeakEquivalence
    (isComponentInclusion_picard C'.property k (op (zeroIndex n)))
    (f := (G.hom.app k).app (op (zeroIndex n))) rfl (fun x hx => ?_) (hG k _)
  replace hx := (mem_range_inclusion_iff_part (C := C'.obj) k _ _).1 hx
  refine (mem_range_inclusion_iff_part (C := C.obj) k _ _).2 ?_
  refine fun φ => ⟨fun g => ?_, fun j _ _ g => ?_⟩
  · refine isInvertibleObj_of_app G hG _ ((congrArg (IsInvertibleObj C'.obj) ?_).mp ((hx φ).1 g))
    exact ((congrArg (((C'.obj.map φ).app (op (zeroIndex n))).app (op ⦋0⦌))
        (congrArg (fun α => α.app (op ⦋0⦌) x) ((G.hom.app k).naturality g.op))).symm).trans
      (congrArg (fun α => (α.app (op (zeroIndex n))).app (op ⦋0⦌)
        (((C.obj.obj k).map g.op).app (op ⦋0⦌) x)) (G.hom.naturality φ)).symm
  · have e : g = (cellIndexFunctor j n).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) ≫ toZero _ :=
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    have h : ((C.obj.map φ).app _).app (op ⦋0⦌) (((C.obj.obj k).map g.op).app (op ⦋0⦌) x) =
        (((C.obj.obj (1 : ℕ)).map g.op).app (op ⦋0⦌))
          (((C.obj.map φ).app _).app (op ⦋0⦌) x) :=
      congrArg (fun α => α.app (op ⦋0⦌) x) ((C.obj.map φ).naturality g.op)
    refine (congrArg (IsInvertible _) h).mpr ?_
    rw [e, op_comp, Functor.map_comp]
    exact isInvertible_degenerate ((C.obj.obj (1 : ℕ)).cellLine j) _

/-- Functors connected by natural weak equivalences send the same maps to weak equivalences. -/
theorem AreWeaklyEquivalent.isWeakEquivalence_map {D : Type*} [Category D] {F G : D ⥤ SSet.{u}}
    (h : AreWeaklyEquivalent F G) {x y : D} (f : x ⟶ y) :
    IsWeakEquivalence (F.map f) ↔ IsWeakEquivalence (G.map f) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact ⟨fun hF => IsWeakEquivalence.of_comp_left (hτ x) (τ.naturality f ▸ hF.comp (hτ y)),
      fun hG => IsWeakEquivalence.of_comp_right (hτ y) ((τ.naturality f).symm ▸ (hτ x).comp hG)⟩
  | refl F => exact Iff.rfl
  | symm F G _ ih => exact ih.symm
  | trans F G H _ _ ih ih' => exact ih.trans ih'

/-- Coherent maps into `pic` send weak equivalences of targets to weak equivalences. -/
theorem isWeakEquivalence_coherentFunctor_picard_map (F : SegalGamma ⥤ SSet.{u})
    {C C' : Target.{u} n} (G : C ⟶ C') (hG : (Target n).weakEquivalences G) :
    IsWeakEquivalence ((picardGammaSpace n ⋙ coherentFunctor F).map G) :=
  Bridge.isWeakEquivalence_postcomp F (isWeakEquivalence_picardGammaSpace_map G hG)
    (kanComplex_picardGammaSpace C) (kanComplex_picardGammaSpace C')

end CobordismProgram
