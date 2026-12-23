/-
Tests for reduction modulo two and for integral lifts of systems of Floer groups.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Mathlib.Tactic

/-!
# Tests for integral lifts

* When the coefficients of finitely many terms reduce, every class has exactly one reduction, and
  its negative has the same one; without differential twice a generator reduces to zero and the
  generator to itself, not to zero.
* Reduction respects sums and polynomials in `U`; where a differential is twice an arrow, the
  tail of the arrow is a class modulo two that is no reduction.
* Identifications with signs compose up to sign; a quarter turn of the plane does not.
* Minus the identity lifts the identity; the identity does not lift the map to zero, be it from an
  index to itself or to another one.
* At a vertex of the hat flavour whose disks have signs the counts reduce, every class has exactly
  one reduction, and a lift is fixed modulo two by the system that it lifts.
* In a lift every isomorphism from a vertex to itself is the identity or its negative, and a
  system of negatives of a lift is again one.
-/

namespace FloerAnalysis

namespace IntegralLiftSanity

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

section Reduction

variable {G : Type*} {L : Set ℤ}

/-- The reduction of chains. -/
noncomputable abbrev reduce (v : G × L →₀ ℤ) : G × L →₀ ZMod 2 :=
  Finsupp.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero v

/-- Without differential every chain is a cycle. -/
theorem mem_stableCycles_zero {R : Type*} [CommRing R] (v : G × L →₀ R) :
    Module.AEval'.of (lowerLevel R G L) v ∈ stableCycles (lowerLevel R G L)
      (levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L) := fun P => by
  rw [show levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L = 0 from
    Finsupp.lhom_ext fun p r => by simp [levelDifferential]]
  rfl

/-- The class of a chain without differential. -/
noncomputable abbrev classOf {R : Type*} [CommRing R] (v : G × L →₀ R) :
    levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : R)) L :=
  Submodule.Quotient.mk ⟨_, mem_stableCycles_zero v⟩

/-- A class without differential vanishes only for the chain zero. -/
theorem classOf_eq_zero_iff {R : Type*} [CommRing R] (v : G × L →₀ R) :
    classOf v = 0 ↔ v = 0 := by
  have hδ : levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  show Module.AEval'.of (lowerLevel R G L) v ∈ Submodule.span R[X]
    (Module.AEval'.of (lowerLevel R G L) ''
      (LinearMap.range (levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L) :
        Set (G × L →₀ R))) ↔ _
  rw [hδ, LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero,
    Submodule.span_zero_singleton, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

/-- Value: without differential the class of a chain reduces to the class of its reduction. -/
theorem isModTwoReduction_classOf (v : G × L →₀ ℤ) :
    IsModTwoReduction (classOf v) (classOf (reduce v)) :=
  ⟨⟨_, mem_stableCycles_zero v⟩, ⟨_, mem_stableCycles_zero (reduce v)⟩, rfl, by simp, rfl⟩

/-- Value and non-example: twice a generator reduces to zero and a generator does not. -/
theorem isModTwoReduction_generator (p : G × L) :
    IsModTwoReduction (classOf (Finsupp.single p (2 : ℤ))) (classOf (0 : G × L →₀ ZMod 2)) ∧
      ¬ IsModTwoReduction (classOf (Finsupp.single p (1 : ℤ)))
        (classOf (0 : G × L →₀ ZMod 2)) := by
  constructor
  · have h := isModTwoReduction_classOf (Finsupp.single p (2 : ℤ))
    have e : reduce (Finsupp.single p (2 : ℤ)) = 0 := by
      rw [reduce, Finsupp.mapRange_single, show ((2 : ℤ) : ZMod 2) = 0 from by decide,
        Finsupp.single_zero]
    rwa [e] at h
  · rintro ⟨v, w, hv, hvw, hw⟩
    obtain ⟨a, ha⟩ := (Module.AEval'.of (lowerLevel ℤ G L)).surjective v.1
    obtain ⟨b, hb⟩ := (Module.AEval'.of (lowerLevel (ZMod 2) G L)).surjective w.1
    have hv' : classOf a = classOf (Finsupp.single p (1 : ℤ)) :=
      (congrArg Submodule.Quotient.mk (Subtype.ext ha)).trans hv
    have hw' : classOf b = classOf (0 : G × L →₀ ZMod 2) :=
      (congrArg Submodule.Quotient.mk (Subtype.ext hb)).trans hw
    have ea : a - Finsupp.single p (1 : ℤ) = 0 := (classOf_eq_zero_iff _).1 (by
      have : classOf (a - Finsupp.single p (1 : ℤ)) =
          classOf a - classOf (Finsupp.single p (1 : ℤ)) := by
        simp only [classOf, map_sub]
        rfl
      rw [this, hv', sub_self])
    have eb : b = 0 := (classOf_eq_zero_iff _).1 (hw'.trans ((classOf_eq_zero_iff _).2 rfl))
    rw [← ha, ← hb, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, eb,
      sub_eq_zero.1 ea, Finsupp.mapRange_single, Int.cast_one, eq_comm,
      Finsupp.single_eq_zero] at hvw
    exact one_ne_zero hvw

theorem reduce_add (f g : G × L →₀ ℤ) : reduce (f + g) = reduce f + reduce g :=
  map_add (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))) f g

/-- Reduction as an additive map between the modules of chains. -/
noncomputable def reduceHom :
    Module.AEval' (lowerLevel ℤ G L) →+ Module.AEval' (lowerLevel (ZMod 2) G L) :=
  (Module.AEval'.of (lowerLevel (ZMod 2) G L)).toAddEquiv.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))).comp
      (Module.AEval'.of (lowerLevel ℤ G L)).symm.toAddEquiv.toAddMonoidHom)

theorem reduceHom_of (v : G × L →₀ ℤ) :
    reduceHom (Module.AEval'.of (lowerLevel ℤ G L) v) =
      Module.AEval'.of (lowerLevel (ZMod 2) G L) (reduce v) := by
  simp [reduceHom, reduce]

/-- Reduction carries a polynomial in `U` to the reduced polynomial. -/
theorem reduceHom_smul (P : ℤ[X]) (a : Module.AEval' (lowerLevel ℤ G L)) :
    reduceHom (P • a) = P.map (Int.castRingHom (ZMod 2)) • reduceHom a := by
  induction P using Polynomial.induction_on' generalizing a with
  | add P Q hP hQ => rw [add_smul, map_add, hP, hQ, Polynomial.map_add, add_smul]
  | monomial n r =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul]
    induction n generalizing a with
    | zero =>
      obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel ℤ G L)).surjective a
      simp only [pow_zero, one_smul, Module.AEval.C_smul, ← map_smul, reduceHom_of]
      congr 1
      ext p
      simp
    | succ n ih =>
      rw [pow_succ, mul_smul, ih, pow_succ, mul_smul]
      congr 2
      obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel ℤ G L)).surjective a
      rw [Module.AEval'.X_smul_of, reduceHom_of, reduceHom_of, Module.AEval'.X_smul_of]
      congr 1
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, reduce_add, reduce_add, map_add, hf, hg]
      | single p r =>
        simp only [reduce, lowerLevel, Finsupp.linearCombination_single,
          Finsupp.mapRange_single]
        split_ifs <;> simp

variable {c : G → G → ℤ → ℤ}
  (hfin : ∀ p : G × L, {p' : G × L | c p.1 p'.1 ((p.2 : ℤ) - p'.2) ≠ 0}.Finite)

include hfin in
/-- With finitely many terms in each row reduction commutes with the differentials. -/
theorem reduce_levelDifferential (v : G × L →₀ ℤ) :
    reduce (levelDifferential c L v) =
      levelDifferential (fun x y n => (c x y n : ZMod 2)) L (reduce v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, reduce_add, reduce_add, map_add, hf, hg]
  | single p r =>
    simp only [reduce, levelDifferential, Finsupp.linearCombination_single,
      Finsupp.mapRange_single]
    rw [show Finsupp.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero
        (r • ∑ᶠ p' : G × L, Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) =
      Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
        (r • ∑ᶠ p' : G × L, Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) from rfl,
      map_zsmul, AddMonoidHom.map_finsum _ ((hfin p).subset fun p' h => by simpa using h),
      Int.cast_smul_eq_zsmul]
    simp

include hfin in
/-- The characteristic property: when the coefficients reduce, every class has exactly one
reduction. -/
theorem existsUnique_isModTwoReduction (h : levelHomology c L) :
    ∃! g : levelHomology (fun x y n => (c x y n : ZMod 2)) L, IsModTwoReduction h g := by
  have hcyc : ∀ v ∈ stableCycles (lowerLevel ℤ G L) (levelDifferential c L),
      reduceHom v ∈ stableCycles (lowerLevel (ZMod 2) G L)
        (levelDifferential (fun x y n => (c x y n : ZMod 2)) L) := by
    intro v hv P
    obtain ⟨P, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2))
      ZMod.intCast_surjective P
    rw [← reduceHom_smul]
    obtain ⟨u, hu⟩ := (Module.AEval'.of (lowerLevel ℤ G L)).surjective (P • v)
    rw [← hu, reduceHom_of, LinearEquiv.symm_apply_apply, ← reduce_levelDifferential hfin]
    have h0 := hv P
    rw [← hu, LinearEquiv.symm_apply_apply] at h0
    simp [h0]
  have hbd : ∀ v ∈ Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ G L) ''
      (LinearMap.range (levelDifferential c L) : Set (G × L →₀ ℤ))),
      reduceHom v ∈ Submodule.span (ZMod 2)[X] (Module.AEval'.of (lowerLevel (ZMod 2) G L) ''
        (LinearMap.range (levelDifferential (fun x y n => (c x y n : ZMod 2)) L) :
          Set (G × L →₀ ZMod 2))) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := ha
      rw [reduceHom_of, reduce_levelDifferential hfin]
      exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul P a _ ha => rw [reduceHom_smul]; exact Submodule.smul_mem _ _ ha
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  refine ⟨Submodule.Quotient.mk ⟨_, hcyc v.1 v.2⟩, ⟨v, ⟨_, hcyc v.1 v.2⟩, rfl, ?_, rfl⟩, ?_⟩
  · simp [reduceHom]
  · rintro g ⟨v', w, hv, hw, rfl⟩
    refine (Submodule.Quotient.eq _).2 ?_
    have e := (Submodule.Quotient.eq _).1 hv
    have hd := hbd _ e
    have hw' : (w : Module.AEval' (lowerLevel (ZMod 2) G L)) = reduceHom v'.1 := by
      apply (Module.AEval'.of (lowerLevel (ZMod 2) G L)).symm.injective
      rw [hw]
      simp [reduceHom]
    simp only [Submodule.coe_subtype, map_sub] at hd
    rw [← hw'] at hd
    exact hd

/-- A class and its negative have the same reductions. -/
theorem isModTwoReduction_neg {c₂ : G → G → ℤ → ZMod 2} {h : levelHomology c L}
    {g : levelHomology c₂ L} (hg : IsModTwoReduction h g) : IsModTwoReduction (-h) g := by
  obtain ⟨v, w, rfl, hw, rfl⟩ := hg
  refine ⟨-v, w, rfl, hw.trans ?_, rfl⟩
  ext p
  simp [ZMod.neg_eq_self_mod_two]

/-- Reduction respects sums. -/
theorem isModTwoReduction_add {c₂ : G → G → ℤ → ZMod 2} {h h' : levelHomology c L}
    {g g' : levelHomology c₂ L} (hg : IsModTwoReduction h g) (hg' : IsModTwoReduction h' g') :
    IsModTwoReduction (h + h') (g + g') := by
  obtain ⟨v, w, rfl, hw, rfl⟩ := hg
  obtain ⟨v', w', rfl, hw', rfl⟩ := hg'
  refine ⟨v + v', w + w', rfl, ?_, rfl⟩
  rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add, hw, hw']
  exact (reduce_add _ _).symm

/-- A polynomial in `U` over the integers acts on reductions by its reduction. -/
theorem isModTwoReduction_smul {c₂ : G → G → ℤ → ZMod 2} {h : levelHomology c L}
    {g : levelHomology c₂ L} (hg : IsModTwoReduction h g) (P : ℤ[X]) :
    IsModTwoReduction (P • h) (P.map (Int.castRingHom (ZMod 2)) • g) := by
  obtain ⟨v, w, rfl, hw, rfl⟩ := hg
  refine ⟨P • v, P.map (Int.castRingHom (ZMod 2)) • w, rfl, ?_, rfl⟩
  have e : (w : Module.AEval' (lowerLevel (ZMod 2) G L)) =
      reduceHom (v : Module.AEval' (lowerLevel ℤ G L)) :=
    (Module.AEval'.of (lowerLevel (ZMod 2) G L)).symm.injective (hw.trans (by simp [reduceHom]))
  rw [Submodule.coe_smul, Submodule.coe_smul, e, ← reduceHom_smul]
  simp [reduceHom]

/-- Value: minus the identity lifts the identity. -/
theorem lifts_neg {c₂ : G → G → ℤ → ZMod 2} :
    IsIntegralLift.Lifts (ι := Unit)
      (fun _ (h : levelHomology c L) (g : levelHomology c₂ L) => IsModTwoReduction h g)
      (fun _ _ => id) (fun _ _ h => -h) :=
  fun _ _ _ _ hg => isModTwoReduction_neg hg

/-- Non-example: the identity does not lift the map to zero. -/
theorem not_lifts_zero :
    ¬ IsIntegralLift.Lifts (ι := Unit)
      (fun _ (h : levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) Flavour.hat.levels)
          (g : levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : ZMod 2)) Flavour.hat.levels) =>
        IsModTwoReduction h g)
      (fun _ _ _ => classOf 0) (fun _ _ => id) :=
  fun h => (isModTwoReduction_generator ((), (⟨0, rfl⟩ : Flavour.hat.levels))).2
    (h () () _ _ (isModTwoReduction_classOf _))

/-- Non-example: the maps between different indices are lifted too. Identities do not lift a system
that is zero between two of them. -/
theorem not_lifts_zero_of_ne :
    ¬ IsIntegralLift.Lifts (ι := Bool)
      (fun _ (h : levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) Flavour.hat.levels)
          (g : levelHomology (fun (_ _ : Unit) (_ : ℤ) => (0 : ZMod 2)) Flavour.hat.levels) =>
        IsModTwoReduction h g)
      (fun n n' g => if n = n' then g else classOf 0) (fun _ _ => id) :=
  fun h => (isModTwoReduction_generator ((), (⟨0, rfl⟩ : Flavour.hat.levels))).2
    (h false true _ _ (isModTwoReduction_classOf _))

end Reduction

/-- Twice an arrow from `false` to `true`. -/
def doubleArrow (a b : Bool) (n : ℤ) : ℤ :=
  if a = false ∧ b = true ∧ n = 0 then 2 else 0

/-- Value with a differential: modulo two the tail of a doubled arrow is a cycle whose class is no
reduction, as over the integers no cycle has an odd coefficient there. -/
theorem exists_no_reduction_preimage :
    ∃ g : levelHomology (fun a b n => (doubleArrow a b n : ZMod 2)) Flavour.hat.levels,
      ∀ h : levelHomology doubleArrow Flavour.hat.levels, ¬ IsModTwoReduction h g := by
  have hz : ∀ a b n, (doubleArrow a b n : ZMod 2) = 0 := fun a b n => by
    unfold doubleArrow
    split_ifs <;> decide
  have hδ : levelDifferential (fun a b n => (doubleArrow a b n : ZMod 2)) Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, hz]
  let x : Bool × Flavour.hat.levels := (false, ⟨0, rfl⟩)
  have hcyc : Module.AEval'.of (lowerLevel (ZMod 2) Bool Flavour.hat.levels) (Finsupp.single x 1) ∈
      stableCycles (lowerLevel (ZMod 2) Bool Flavour.hat.levels)
        (levelDifferential (fun a b n => (doubleArrow a b n : ZMod 2)) Flavour.hat.levels) :=
    fun P => by rw [hδ]; rfl
  refine ⟨Submodule.Quotient.mk ⟨_, hcyc⟩, fun h hh => ?_⟩
  obtain ⟨v, w, -, hvw, hw⟩ := hh
  obtain ⟨a, ha⟩ := (Module.AEval'.of (lowerLevel ℤ Bool Flavour.hat.levels)).surjective v.1
  have hd : levelDifferential doubleArrow Flavour.hat.levels a = 0 := by
    simpa [← ha] using v.2 1
  have hw' : (w : Module.AEval' (lowerLevel (ZMod 2) Bool Flavour.hat.levels)) =
      Module.AEval'.of _ (Finsupp.single x 1) := by
    have hr : LinearMap.range
        (levelDifferential (fun a b n => (doubleArrow a b n : ZMod 2)) Flavour.hat.levels) = ⊥ := by
      rw [hδ, LinearMap.range_zero]
    have e : (w : Module.AEval' (lowerLevel (ZMod 2) Bool Flavour.hat.levels)) -
        Module.AEval'.of _ (Finsupp.single x 1) ∈ Submodule.span (ZMod 2)[X]
          (Module.AEval'.of (lowerLevel (ZMod 2) Bool Flavour.hat.levels) ''
            (LinearMap.range (levelDifferential (fun a b n => (doubleArrow a b n : ZMod 2))
              Flavour.hat.levels) : Set (Bool × Flavour.hat.levels →₀ ZMod 2))) :=
      (Submodule.Quotient.eq _).1 hw
    rw [hr, Submodule.bot_coe, Set.image_singleton, map_zero, Submodule.span_zero_singleton,
      Submodule.mem_bot] at e
    exact sub_eq_zero.1 e
  have hd' : ∀ u, levelDifferential doubleArrow Flavour.hat.levels u =
      Finsupp.single ((true, ⟨0, rfl⟩) : Bool × Flavour.hat.levels) (2 * u x) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, ← Finsupp.single_add, Finsupp.add_apply, mul_add]
    | single p r =>
      obtain ⟨b, i, hi⟩ := p
      obtain rfl : i = 0 := hi
      rw [levelDifferential, Finsupp.linearCombination_single,
        finsum_eq_single _ (true, ⟨0, rfl⟩) fun q hq => ?_]
      · cases b <;> simp [doubleArrow, x, mul_comm]
      · obtain ⟨b', j, hj⟩ := q
        obtain rfl : j = 0 := hj
        cases b'
        · simp [doubleArrow]
        · exact absurd rfl hq
  have h2 : a x = 0 := by
    have := DFunLike.congr_fun ((hd' a).symm.trans hd) (true, ⟨0, rfl⟩)
    simpa using this
  have h1 := DFunLike.congr_fun hvw x
  rw [hw', ← ha, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    Finsupp.mapRange_apply, h2, Finsupp.single_eq_same] at h1
  exact one_ne_zero (h1.trans Int.cast_zero)

/-- Value: the class of twice a single generator reduces to zero. -/
theorem isModTwoReduction_double :
    IsModTwoReduction
      (classOf (Finsupp.single ((), (⟨0, rfl⟩ : Flavour.hat.levels)) (2 : ℤ)))
      (classOf (0 : Unit × Flavour.hat.levels →₀ ZMod 2)) :=
  (isModTwoReduction_generator _).1

/-- Non-example: the class of a single generator does not reduce to zero. -/
theorem not_isModTwoReduction_single :
    ¬ IsModTwoReduction
      (classOf (Finsupp.single ((), (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ℤ)))
      (classOf (0 : Unit × Flavour.hat.levels →₀ ZMod 2)) :=
  (isModTwoReduction_generator _).2

section Signs

open IsIntegralLift

/-- Example: identifications of all modules with one, each with a sign on the pairs, compose up to
sign. -/
theorem isTransitiveUpToSign_signs {ι : Type*} {A : ι → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module ℤ[X] (A n)] {M : Type*} [AddCommGroup M] [Module ℤ[X] M]
    (e : ∀ n, A n ≃ₗ[ℤ[X]] M) (ε : ι → ι → Bool) :
    IsTransitiveUpToSign fun n n' =>
      if ε n n' then (e n).trans ((LinearEquiv.neg ℤ[X]).trans (e n').symm)
      else (e n).trans (e n').symm := by
  intro a b c
  by_cases h1 : ε a b <;> by_cases h2 : ε b c <;> by_cases h3 : ε a c <;>
    simp [h1, h2, h3]

/-- The sign is needed: minus the identity on every pair composes up to sign and not exactly. -/
theorem exists_signs_not_transitive :
    ∃ Ψ : Bool → Bool → (ℤ[X] ≃ₗ[ℤ[X]] ℤ[X]), IsTransitiveUpToSign (A := fun _ => ℤ[X]) Ψ ∧
      ∃ a b c h, Ψ b c (Ψ a b h) ≠ Ψ a c h := by
  refine ⟨fun _ _ => LinearEquiv.neg ℤ[X], fun a b c => Or.inr fun h => by simp,
    false, false, false, 1, fun h => ?_⟩
  have := congrArg (Polynomial.eval (0 : ℤ)) h
  simp at this

/-- Non-example: a quarter turn of `ℤ[X]²` is no identification up to sign. -/
theorem not_isTransitiveUpToSign_turn :
    ∃ Ψ : Unit → Unit → ((ℤ[X] × ℤ[X]) ≃ₗ[ℤ[X]] ℤ[X] × ℤ[X]),
      ¬ IsTransitiveUpToSign (A := fun _ => ℤ[X] × ℤ[X]) Ψ := by
  let t : (ℤ[X] × ℤ[X]) ≃ₗ[ℤ[X]] ℤ[X] × ℤ[X] :=
    { toFun := fun p => (-p.2, p.1), invFun := fun p => (p.2, -p.1)
      map_add' := fun p q => by simp [add_comm]
      map_smul' := fun r p => by simp
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun _ _ => t, fun h => ?_⟩
  rcases h () () () with h | h <;> · have := congrArg Prod.fst (h (1, 0)); simp [t] at this

end Signs

section Lift

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
  {or : ∀ n : FloerVertex X f s, n.diagram.Orientations}
  {Ψ : ∀ n n' : FloerVertex X f s,
      n.diagram.integralHomology (or n) n.path f (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or n') n'.path f (n'.diagram.spinGenerators s)}

/-- In a lift the isomorphism of a vertex with itself is the identity up to sign. -/
theorem eq_or_neg_self (h : IsIntegralLift Φ or Ψ) (n : FloerVertex X f s) :
    (∀ x, Ψ n n x = x) ∨ ∀ x, Ψ n n x = -x := by
  rcases h.1 n n n with h' | h'
  · exact Or.inl fun x => (Ψ n n).injective (h' x)
  · refine Or.inr fun x => (Ψ n n).injective ?_
    rw [h' x, map_neg]

/-- Modulo two a lift gives back the system: what reduces to `g` goes to what reduces to
`Φ g`, and for a transitive system back again. -/
theorem isModTwoReduction_round_trip (h : IsIntegralLift Φ or Ψ) (hΦ : IsTransitiveSystem Φ)
    {n n' : FloerVertex X f s}
    {x : n.diagram.integralHomology (or n) n.path f (n.diagram.spinGenerators s)}
    {g : n.floerGroup}
    (hx : IsModTwoReduction x g) :
    IsModTwoReduction (Ψ n' n (Ψ n n' x)) g := by
  have := h.2 n' n _ _ (h.2 n n' _ _ hx)
  have e : Φ n' n (Φ n n' g) = g := by
    rw [← LinearEquiv.trans_apply, hΦ.2, hΦ.1, LinearEquiv.refl_apply]
  exact e ▸ this

/-- The disks of a diagram and path between generators of `G` have signs, in finitely many
classes for each pair. -/
def HasSignedDisks {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G,
    (∀ φ, ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y φ,
      CoherentOrientation.diskSign or (x := x) (y := y) J φ O = 1 ∨
        CoherentOrientation.diskSign or (x := x) (y := y) J φ O = -1) ∧
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y | (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
        (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : D.SymProduct) y φ).Nonempty}.Finite

/-- At a vertex of the hat flavour with finitely many generators whose disks have signs the signed
counts reduce to the counts modulo two, so every integral class has exactly one reduction. -/
theorem existsUnique_reduction_vertex {n : FloerVertex X Flavour.hat s}
    {o₁ : n.diagram.Orientations} [Finite (n.diagram.spinGenerators s)]
    (hd : HasSignedDisks o₁ n.path (n.diagram.spinGenerators s))
    (x : n.diagram.integralHomology o₁ n.path Flavour.hat (n.diagram.spinGenerators s)) :
    ∃! g : n.floerGroup, IsModTwoReduction x g := by
  have e : (fun (a b : n.diagram.spinGenerators s) k =>
      ((AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
        (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path
        (a.1.1 : n.diagram.SymProduct) b.1.1
        (fun φ O => CoherentOrientation.diskSign o₁ (x := a.1) (y := b.1) n.path φ O) k : ℤ) :
          ZMod 2)) =
      fun (a b : n.diagram.spinGenerators s) k => levelCount SymmetricProductSpace.mk
        (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path
        (a.1.1 : n.diagram.SymProduct) b.1.1 k :=
    funext fun a => funext fun b => funext fun k =>
      IntegralHomologySanity.count_cast_eq_levelCount o₁ n.path a.1 b.1 k
        (hd _ a.2 _ b.2).1 (hd _ a.2 _ b.2).2
  have : Finite Flavour.hat.levels := Set.finite_singleton (0 : ℤ)
  have hu := existsUnique_isModTwoReduction
    (c := fun (a b : n.diagram.spinGenerators s) k => AnalyticDiagram.integralHomology.count
      SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
      n.diagram.basepoint n.path (a.1.1 : n.diagram.SymProduct) b.1.1
      (fun φ O => CoherentOrientation.diskSign o₁ (x := a.1) (y := b.1) n.path φ O) k)
    (fun _ => Set.toFinite _) x
  rw [e] at hu
  exact hu

/-- A lift is fixed modulo two: at vertices as in `existsUnique_reduction_vertex` the reduction of
an image is the image of the reduction. -/
theorem reduction_eq_of_lift
    {Φ₁ : ∀ n n' : FloerVertex X Flavour.hat s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    {or₁ : ∀ n : FloerVertex X Flavour.hat s, n.diagram.Orientations}
    {Ψ₁ : ∀ n n' : FloerVertex X Flavour.hat s,
      n.diagram.integralHomology (or₁ n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or₁ n') n'.path Flavour.hat (n'.diagram.spinGenerators s)}
    (h : IsIntegralLift Φ₁ or₁ Ψ₁) {n n' : FloerVertex X Flavour.hat s}
    [Finite (n'.diagram.spinGenerators s)]
    (hd : HasSignedDisks (or₁ n') n'.path (n'.diagram.spinGenerators s))
    {x : n.diagram.integralHomology (or₁ n) n.path Flavour.hat (n.diagram.spinGenerators s)}
    {g : n.floerGroup} {g' : n'.floerGroup} (hx : IsModTwoReduction x g)
    (hx' : IsModTwoReduction (Ψ₁ n n' x) g') : g' = Φ₁ n n' g :=
  (existsUnique_reduction_vertex hd _).unique hx' (h.2 n n' x g hx)

end Lift

end IntegralLiftSanity

end FloerAnalysis
