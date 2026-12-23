import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy

/-!
# Retractions from null homotopies of the inclusion into a cone

If the inclusion of `N` in the cone of `f : M → N` is null homotopic, the identity of `N` factors
up to homotopy through `f`.

* `DerivedGeometry.SemifreeModule.exists_retraction_of_coneIncl`.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}
  (f : M.toDGModule ⟶ N.toDGModule)

/-- The part in the target of an element of the cone. -/
noncomputable def coneTargetPart : (N.basis ⊕ M.basis →₀ A.carrier) →+ (N.basis →₀ A.carrier) :=
  Finsupp.comapDomain.addMonoidHom Sum.inl_injective

/-- The part in the shifted source of an element of the cone, untwisted. -/
noncomputable def coneSourcePart : (N.basis ⊕ M.basis →₀ A.carrier) →+ (M.basis →₀ A.carrier) :=
  (Finsupp.mapRange.addMonoidHom (Twist.twist A)).comp
    (Finsupp.comapDomain.addMonoidHom Sum.inr_injective)

theorem conePair_coneTargetPart_coneSourcePart (z : N.basis ⊕ M.basis →₀ A.carrier) :
    conePair (coneTargetPart z) (coneSourcePart z) = z := by
  ext (j | i)
  · rw [conePair_inl]
    rfl
  · rw [conePair_inr]
    exact twist_twist _

theorem coneTargetPart_conePair (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) :
    coneTargetPart (conePair y x) = y :=
  (conePair_injective (conePair_coneTargetPart_coneSourcePart (conePair y x))).1

theorem coneSourcePart_conePair (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) :
    coneSourcePart (conePair y x) = x :=
  (conePair_injective (conePair_coneTargetPart_coneSourcePart (conePair y x))).2

theorem coneTargetPart_smul (a : A.carrier) (z : N.basis ⊕ M.basis →₀ A.carrier) :
    coneTargetPart (a • z) = a • coneTargetPart z :=
  Finsupp.ext fun _ => rfl

theorem coneSourcePart_smul (a : A.carrier) (z : N.basis ⊕ M.basis →₀ A.carrier) :
    coneSourcePart (a • z) = Twist.twist A a • coneSourcePart z :=
  Finsupp.ext fun i => Twist.twist_mul a (z (.inr i))

/-- **A null homotopy of the inclusion into the cone gives a retraction up to homotopy.** -/
theorem exists_retraction_of_coneIncl
    (h : (toHomCycle (coneIncl f)).1 ∈ homBoundaries N.toDGModule (cone f).toDGModule 0) :
    ∃ i ∈ homCycles N.toDGModule M.toDGModule 0,
      AddMonoidHom.id _ - f.toLinearMap.toAddMonoidHom.comp i ∈
        homBoundaries N.toDGModule N.toDGModule 0 := by
  obtain ⟨g, hg, hgd⟩ := AddSubgroup.mem_map.1 h
  let g' : (N.basis →₀ A.carrier) →+ (N.basis ⊕ M.basis →₀ A.carrier) := g
  let s : (N.basis →₀ A.carrier) →+ (N.basis →₀ A.carrier) := coneTargetPart.comp g'
  let i : (N.basis →₀ A.carrier) →+ (M.basis →₀ A.carrier) := coneSourcePart.comp g'
  have hmem : ∀ {n : ℤ} {x : N.basis →₀ A.carrier}, x ∈ N.degSubgroup n →
      s x ∈ N.degSubgroup (n + 1) ∧ i x ∈ M.degSubgroup n := fun {n x} hx => by
    have hgx : g x ∈ (cone f).degSubgroup (n + ((0 : ℤ) + 1)) := hg.1 hx
    rw [zero_add] at hgx
    obtain ⟨y, hy, v, hv, e⟩ := exists_eq_conePair f (z := g' x) (n := n + 1) hgx
    rw [add_sub_cancel_right] at hv
    refine ⟨?_, ?_⟩
    · show coneTargetPart (g' x) ∈ _
      rw [e, coneTargetPart_conePair]
      exact hy
    · show coneSourcePart (g' x) ∈ _
      rw [e, coneSourcePart_conePair]
      exact hv
  have key : ∀ x : N.basis →₀ A.carrier,
      extendD A N.differential (s x) + combMap f (i x) + s (extendD A N.differential x) = x ∧
        i (extendD A N.differential x) = extendD A M.differential (i x) := fun x => by
    have h : (show N.basis ⊕ M.basis →₀ A.carrier from extendD A (cone f).differential (g' x)) -
        (((0 : ℤ) + 1).negOnePow : ℤ) • g' (extendD A N.differential x) =
          (coneIncl f).toLinearMap x := DFunLike.congr_fun hgd x
    rw [zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_neg_eq_add] at h
    have h' : (show N.basis ⊕ M.basis →₀ A.carrier from extendD A (cone f).differential (g' x)) +
        g' (extendD A N.differential x) =
        conePair x 0 := by
      refine h.trans ((mapBasis_apply (M := N) (M' := cone f) _ _ _ x).trans ?_)
      rw [conePair, map_zero, add_zero]
      rfl
    rw [← conePair_coneTargetPart_coneSourcePart (g' x), extendD_conePair f] at h'
    have h₁ := congrArg coneTargetPart h'
    have h₂ := congrArg coneSourcePart h'
    rw [map_add, coneTargetPart_conePair, coneTargetPart_conePair] at h₁
    rw [map_add, coneSourcePart_conePair, coneSourcePart_conePair, neg_add_eq_zero] at h₂
    exact ⟨h₁, h₂.symm⟩
  have hi : i ∈ gradedHom N.toDGModule M.toDGModule 0 := by
    refine ⟨fun {n x} hx => by rw [add_zero]; exact (hmem hx).2, fun {e a} ha x => ?_⟩
    show coneSourcePart (g' (a • x)) = _
    rw [show g' (a • x) = ((((0 : ℤ) + 1) * e).negOnePow : ℤ) • (a • g' x) from hg.2 ha x,
      map_zsmul, coneSourcePart_smul, Twist.twist_apply ha, smul_assoc, smul_smul, zero_add,
      one_mul,
      ← Units.val_mul, Int.units_mul_self, zero_mul, Int.negOnePow_zero]
    rfl
  have hs : s ∈ gradedHom N.toDGModule N.toDGModule (0 + 1) := by
    refine ⟨fun {n x} hx => by rw [zero_add]; exact (hmem hx).1, fun {e a} ha x => ?_⟩
    show coneTargetPart (g' (a • x)) = _
    rw [show g' (a • x) = ((((0 : ℤ) + 1) * e).negOnePow : ℤ) • (a • g' x) from hg.2 ha x,
      map_zsmul, coneTargetPart_smul]
    rfl
  refine ⟨i, ⟨hi, ?_⟩, AddSubgroup.mem_map.2 ⟨s, hs, ?_⟩⟩
  · refine AddMonoidHom.ext fun x => ?_
    show extendD A M.differential (i x) - ((0 : ℤ).negOnePow : ℤ) •
      i (extendD A N.differential x) = 0
    rw [(key x).2, Int.negOnePow_zero, Units.val_one, one_smul, sub_self]
  · refine AddMonoidHom.ext fun x => ?_
    show extendD A N.differential (s x) - (((0 : ℤ) + 1).negOnePow : ℤ) •
      s (extendD A N.differential x) = (show N.basis →₀ A.carrier from x) - combMap f (i x)
    rw [zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_neg_eq_add, eq_sub_iff_add_eq]
    refine Eq.trans ?_ (key x).1
    abel

end DerivedGeometry.SemifreeModule
