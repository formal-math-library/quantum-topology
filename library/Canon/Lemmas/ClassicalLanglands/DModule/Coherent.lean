/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ModuleLocalization

/-!
# Coherent D-modules on affine open subsets

On a smooth scheme over a field of characteristic zero the sheaf `D_X` is quasi-coherent as a left
`O_X`-module. So a differential operator on a basic open subset `D(g)` of an affine open `U`
becomes, after multiplication by a power of `g`, the restriction of one on `U`, and for a
quasi-coherent `D_X`-module being finitely generated on affine opens is a local property.

## Main results

* `ClassicalLanglands.isQuasicoherentDModule_unit`: `D_X` is quasi-coherent over `O_X`.
* `ClassicalLanglands.isCoherentDModule_iff_forall_finite`: coherent means quasi-coherent with
  finitely generated sections on every affine open.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- If the normal forms of frames over a ring and over its localization at `g` correspond, an
operator over the localization times a power of `g` comes from one over the ring, and operators with
the same image agree up to a power of `g`. -/
private lemma exists_pow_mul_of_map_nf {A B D D' : Type*} [CommRing A] [CommRing B] [Ring D]
    [Ring D'] [Algebra A B] (g : A) [IsLocalization (Submonoid.powers g) B] {n : ℕ}
    (Φ : DifferentialFrame A D n) (Ψ : DifferentialFrame B D' n) (ψ : D → D')
    (h : ∀ p, ψ (Φ.nf p) = Ψ.nf (MvPolynomial.map (algebraMap A B) p)) {μ : A → D} {ν : B → D'}
    (hμ : ∀ a, Φ.coeff a = μ a) (hν : ∀ b, Ψ.coeff b = ν b) :
    (∀ s, ∃ (N : ℕ) (t : D), ψ t = ν (algebraMap A B g ^ N) * s) ∧
      ∀ t t', ψ t = ψ t' → ∃ N : ℕ, μ (g ^ N) * t = μ (g ^ N) * t' := by
  classical
  refine ⟨fun s => ?_, fun t t' ht => ?_⟩
  · obtain ⟨p, rfl⟩ := Ψ.nf.surjective s
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers g)
      p.support p.coeff
    choose b hb using hN
    refine ⟨N, Φ.nf (∑ m ∈ p.support.attach, MvPolynomial.monomial m.1 (b m.1 m.2)), ?_⟩
    rw [h, ← hν, ← DifferentialFrame.nf_C_mul]
    refine congrArg _ (MvPolynomial.ext _ _ fun m => ?_)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, map_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun j _ hj => by
        rw [if_neg fun e => hj (Subtype.ext e), map_zero]) (by simp), if_pos rfl, ← map_pow]
      exact (hb m hm).trans (Algebra.smul_def _ _)
    · rw [Finset.sum_eq_zero fun j _ => by
          rw [if_neg fun e => hm (by rw [← e]; exact j.2), map_zero],
        MvPolynomial.notMem_support_iff.1 hm, mul_zero]
  · obtain ⟨p, rfl⟩ := Φ.nf.surjective t
    obtain ⟨q, rfl⟩ := Φ.nf.surjective t'
    have hpq : MvPolynomial.map (algebraMap A B) p = MvPolynomial.map (algebraMap A B) q :=
      Ψ.nf.injective (by rw [← h, ht, h])
    have h (m : Fin n →₀ ℕ) : ∃ N, g ^ N * p.coeff m = g ^ N * q.coeff m := by
      have hm := congrArg (MvPolynomial.coeff m) hpq
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hm
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g) B).1 hm
      exact ⟨N, hN⟩
    choose N hN using h
    refine ⟨(p.support ∪ q.support).sup N, ?_⟩
    rw [← hμ, ← DifferentialFrame.nf_C_mul, ← DifferentialFrame.nf_C_mul]
    refine congrArg _ (MvPolynomial.ext _ _ fun m => ?_)
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ p.support ∪ q.support
    · rw [← Nat.sub_add_cancel (Finset.le_sup (f := N) hm), pow_add, mul_assoc, hN, mul_assoc]
    · rw [Finset.notMem_union, MvPolynomial.notMem_support_iff,
        MvPolynomial.notMem_support_iff] at hm
      rw [hm.1, hm.2]

private lemma exists_pow_mul_of_coordinateSystem {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (g : Γ(X.left, U)) :
    (∀ s : differentialOperatorsOn X (X.left.basicOpen g),
      ∃ (N : ℕ) (t : differentialOperatorsOn X U), restrictOperators X (X.left.basicOpen_le g) t =
          mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ N) * s) ∧
      ∀ t t' : differentialOperatorsOn X U, restrictOperators X (X.left.basicOpen_le g) t =
          restrictOperators X (X.left.basicOpen_le g) t' →
        ∃ N : ℕ, mulOn X U (g ^ N) * t = mulOn X U (g ^ N) * t' := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  exact exists_pow_mul_of_map_nf g (differentialFrameOn X hU c)
    (differentialFrameBasicOpen X hU g c) (restrictOperators X (X.left.basicOpen_le g))
    (restrictOperators_nf X hU g c) (coe_differentialFrameOn_coeff X hU c)
    (coe_differentialFrameOn_coeff X (hU.basicOpen g) _)

/-- On an affine open with coordinates, an operator on a basic open subset times a power of the
function is a restriction, and an operator restricting to zero is killed by a power. -/
theorem isLocalizingOn_unit_of_coordinateSystem {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    ((forgetAction X).obj
      (SheafOfModules.unit (differentialOperatorSheaf X))).IsLocalizingOn U := by
  refine ⟨fun g s => (exists_pow_mul_of_coordinateSystem hU c g).1 s, fun g t ht => ?_⟩
  obtain ⟨N, h⟩ := (exists_pow_mul_of_coordinateSystem hU c g).2 t _
    (ht.trans (map_zero (((forgetAction X).obj (SheafOfModules.unit
      (differentialOperatorSheaf X))).presheaf.map (homOfLE (X.left.basicOpen_le g)).op).hom).symm)
  exact ⟨N, Eq.trans h (smul_zero (g ^ N))⟩

/-- On a smooth scheme the sheaf of differential operators is quasi-coherent as a left module over
the functions. -/
theorem isQuasicoherentDModule_unit [Smooth X.hom] :
    isQuasicoherentDModule X (SheafOfModules.unit (differentialOperatorSheaf X)) := by
  choose U hxU hU n hc using exists_isAffineOpen_coordinateSystem X
  exact Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ U hU
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
    fun x => isLocalizingOn_unit_of_coordinateSystem (hU x) (hc x).some

/-- An operator on a basic open subset of an affine open becomes a restriction after
multiplication by a power of the function. -/
theorem exists_restrictOperators_eq_pow_mul_of_isAffineOpen [Smooth X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (P : differentialOperatorsOn X (X.left.basicOpen g)) :
    ∃ (j : ℕ) (Q : differentialOperatorsOn X U), restrictOperators X (X.left.basicOpen_le g) Q =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) * P :=
  haveI : ((forgetAction X).obj
      (SheafOfModules.unit (differentialOperatorSheaf X))).IsQuasicoherent :=
    isQuasicoherentDModule_unit
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := (forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))) hU).exists_lift
    g P

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- A section over a basic open subset times a power of the function is a restriction. -/
theorem exists_restrictModule_eq_pow_smul (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U)) (y : sectionsModule X M (X.left.basicOpen g)) :
    ∃ (j : ℕ) (t : sectionsModule X M U), restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU).exists_lift g y

omit [CharZero k] in
/-- A section restricting to zero on a basic open subset is killed by a power of the function. -/
theorem exists_pow_smul_eq_zero (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U)) (t : sectionsModule X M U)
    (ht : restrictModule X M (X.left.basicOpen_le g) t = 0) :
    ∃ j : ℕ, mulOn X U (g ^ j) • t = 0 :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU).exists_torsion
    g t ht

omit [CharZero k] in
/-- Multiplying a section by two functions is multiplying it by their product. -/
theorem mulOn_smul_smul (U : X.left.Opens) (a b : Γ(X.left, U)) (z : sectionsModule X M U) :
    mulOn X U a • mulOn X U b • z = mulOn X U (a * b) • z := by
  rw [smul_smul]
  exact congrArg (· • z) ((mulOn X U).map_mul a b).symm

omit [CharZero k] in
/-- A power of a function is invertible on its basic open subset. -/
theorem exists_mul_pow_restrictSections_eq_one {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (i : ℕ) :
    ∃ v, v * restrictSections X (X.left.basicOpen_le g) g ^ i = 1 :=
  letI := restrictionAlgebra X (X.left.basicOpen_le g)
  haveI : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  ((IsLocalization.Away.algebraMap_isUnit (S := Γ(X.left, X.left.basicOpen g)) g).pow
    i).exists_left_inv

omit [CharZero k] in
/-- Finite generation passes from an affine open to its basic open subsets. -/
theorem finite_sectionsModule_basicOpen (hM : isQuasicoherentDModule X M) {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (h : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U)) :
    Module.Finite (differentialOperatorsOn X (X.left.basicOpen g))
      (sectionsModule X M (X.left.basicOpen g)) := by
  classical
  obtain ⟨S, hS⟩ := h.fg_top
  refine ⟨⟨S.image (restrictModule X M (X.left.basicOpen_le g)), eq_top_iff.2 fun y _ => ?_⟩⟩
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g y
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g j
  have hy : y = mulOn X (X.left.basicOpen g) v • restrictModule X M (X.left.basicOpen_le g) t := by
    rw [ht, mulOn_smul_smul, hv, map_one, one_smul]
  rw [hy]
  refine Submodule.smul_mem _ _ ?_
  have htS : t ∈ Submodule.span (differentialOperatorsOn X U) (S : Set (sectionsModule X M U)) :=
    hS ▸ Submodule.mem_top
  clear hy ht
  induction htS using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul P a _ ha => rw [restrictModule_smul]; exact Submodule.smul_mem _ _ ha

omit [CharZero k] in
/-- Sections belong to a submodule once some power of each of functions generating the unit ideal
multiplies them into it. -/
theorem mem_of_forall_pow_smul_mem {U : X.left.Opens} {s : Set Γ(X.left, U)}
    (hs : Ideal.span s = ⊤) (N : Submodule (differentialOperatorsOn X U) (sectionsModule X M U))
    (m : sectionsModule X M U) (h : ∀ g ∈ s, ∃ j : ℕ, mulOn X U (g ^ j) • m ∈ N) : m ∈ N := by
  let I : Ideal Γ(X.left, U) :=
    { carrier := {a | mulOn X U a • m ∈ N}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, add_smul] at ha hb ⊢
        exact add_mem ha hb
      smul_mem' := fun a b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_smul] at hb ⊢
        exact N.smul_mem _ hb }
  have hI : I.radical = ⊤ := top_le_iff.1 (hs ▸ Ideal.span_le.2 fun g hg => h g hg)
  have h1 : mulOn X U 1 • m ∈ N :=
    (show (1 : Γ(X.left, U)) ∈ I from (Ideal.eq_top_iff_one I).1 (Ideal.radical_eq_top.1 hI))
  rwa [map_one, one_smul] at h1

omit [CharZero k] in
/-- Restriction of a section times a power of a function. -/
theorem restrictModule_pow_smul {U V : X.left.Opens} (h : V ≤ U) (g : Γ(X.left, U)) (j : ℕ)
    (z : sectionsModule X M U) :
    restrictModule X M h (mulOn X U (g ^ j) • z) =
      mulOn X V (restrictSections X h g ^ j) • restrictModule X M h z := by
  rw [restrictModule_smul, restrictOperators_mulOn, map_pow]

/-- A power of the function moves from the right of an operator on its basic open subset to the
left. -/
theorem exists_restrictOperators_mul_eq [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) (P : differentialOperatorsOn X (X.left.basicOpen g)) (i : ℕ) :
    ∃ (l : ℕ) (Q : differentialOperatorsOn X U),
      restrictOperators X (X.left.basicOpen_le g) Q *
          mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) =
        mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ l) * P := by
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g i
  obtain ⟨l, Q, hQ⟩ := exists_restrictOperators_eq_pow_mul_of_isAffineOpen hU g
    (P * mulOn X (X.left.basicOpen g) v)
  exact ⟨l, Q, by rw [hQ, mul_assoc, mul_assoc, ← map_mul, hv, map_one, mul_one]⟩

omit [CharZero k] in
/-- Sums of sections that are restrictions up to powers of a function are of that kind. -/
theorem restrictModule_add_pow_smul {U : X.left.Opens} (g : Γ(X.left, U)) (i i' : ℕ)
    (z z' : sectionsModule X M U) (a b : sectionsModule X M (X.left.basicOpen g))
    (ha : restrictModule X M (X.left.basicOpen_le g) z =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) • a)
    (hb : restrictModule X M (X.left.basicOpen_le g) z' =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i') • b) :
    restrictModule X M (X.left.basicOpen_le g) (mulOn X U (g ^ i') • z + mulOn X U (g ^ i) • z') =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ (i + i')) •
        (a + b) := by
  rewrite [map_add, restrictModule_pow_smul, restrictModule_pow_smul, ha, hb,
    mulOn_smul_smul, mulOn_smul_smul, (pow_mul_comm _ i' i).trans (pow_add _ i i').symm, ← pow_add]
  exact (smul_add (mulOn X (X.left.basicOpen g) _) a b).symm

/-- If generators over a basic open subset are, up to powers of the function, restrictions from a
submodule, then so is every section in their span. -/
theorem exists_mem_restrictModule_eq_pow_smul [Smooth X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (N : Submodule (differentialOperatorsOn X U) (sectionsModule X M U))
    (T : Set (sectionsModule X M (X.left.basicOpen g)))
    (h : ∀ y ∈ T, ∃ i, ∃ z ∈ N, restrictModule X M (X.left.basicOpen_le g) z =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) • y)
    (y : sectionsModule X M (X.left.basicOpen g))
    (hy : y ∈ Submodule.span (differentialOperatorsOn X (X.left.basicOpen g)) T) :
    ∃ i, ∃ z ∈ N, restrictModule X M (X.left.basicOpen_le g) z =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ i) • y := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => exact ⟨0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨i, z, hz, hza⟩ := ha
    obtain ⟨i', z', hz', hzb⟩ := hb
    refine ⟨i + i', mulOn X U (g ^ i') • z + mulOn X U (g ^ i) • z',
      add_mem (N.smul_mem _ hz) (N.smul_mem _ hz'), ?_⟩
    exact restrictModule_add_pow_smul g i i' z z' a b hza hzb
  | smul P a _ ha =>
    obtain ⟨i, z, hz, hza⟩ := ha
    obtain ⟨l, Q, hQ⟩ := exists_restrictOperators_mul_eq hU g P i
    refine ⟨l, Q • z, N.smul_mem _ hz, ?_⟩
    refine (restrictModule_smul X M _ Q z).trans ?_
    rewrite [hza]
    exact (mul_smul _ _ a).symm.trans ((congrArg (· • a) hQ).trans (mul_smul _ P a))

/-- Finite generation on an affine open may be checked on basic open subsets covering it. -/
theorem finite_sectionsModule_of_span [Smooth X.hom] (hM : isQuasicoherentDModule X M)
    {U : X.left.Opens} (hU : IsAffineOpen U) (s : Set Γ(X.left, U)) (hs : Ideal.span s = ⊤)
    (h : ∀ g ∈ s, Module.Finite (differentialOperatorsOn X (X.left.basicOpen g))
      (sectionsModule X M (X.left.basicOpen g))) :
    Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := by
  classical
  obtain ⟨s', hs's, hs'⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : Γ(X.left, U)) ∈ Ideal.span s from hs ▸ Submodule.mem_top)
  have hgen (g : s') : ∃ (T : Finset (sectionsModule X M (X.left.basicOpen g.1))),
      Submodule.span (differentialOperatorsOn X (X.left.basicOpen g.1))
        (T : Set (sectionsModule X M (X.left.basicOpen g.1))) = ⊤ :=
    (h g.1 (hs's g.2)).fg_top
  choose T hT using hgen
  choose j t ht using fun g : s' => exists_restrictModule_eq_pow_smul hM hU g.1
  let S := Finset.univ.biUnion fun g : s' => (T g).image (t g)
  refine ⟨⟨S, eq_top_iff.2 fun m _ => mem_of_forall_pow_smul_mem (s := (s' : Set Γ(X.left, U)))
    ((Ideal.eq_top_iff_one _).2 hs') _ m fun g hg => ?_⟩⟩
  -- on `D(g)` every section is, up to a power of `g`, a restriction from the span
  obtain ⟨i, z, hz, hzy⟩ := exists_mem_restrictModule_eq_pow_smul hU g
    (Submodule.span _ (S : Set (sectionsModule X M U))) _
    (fun z hz => ⟨j ⟨g, hg⟩ z, t ⟨g, hg⟩ z, Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩)),
      ht ⟨g, hg⟩ z⟩) (restrictModule X M (X.left.basicOpen_le g) m)
    (hT ⟨g, hg⟩ ▸ Submodule.mem_top)
  obtain ⟨i', hi'⟩ := exists_pow_smul_eq_zero hM hU g (mulOn X U (g ^ i) • m - z)
    (by rw [map_sub, restrictModule_pow_smul, ← hzy, sub_self])
  refine ⟨i' + i, ?_⟩
  rw [smul_sub, sub_eq_zero] at hi'
  rw [pow_add, map_mul, mul_smul, hi']
  exact Submodule.smul_mem _ _ hz

omit [CharZero k] in
/-- A `D_X`-module is coherent exactly when it is quasi-coherent and has finitely generated
sections on an affine open around each point. -/
theorem isCoherentDModule_iff_exists_finite :
    IsCoherentDModule M ↔ isQuasicoherentDModule X M ∧ ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧
      IsAffineOpen U ∧ Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) :=
  Iff.rfl

/-- A `D_X`-module is coherent exactly when it is quasi-coherent and its sections on every affine
open are finitely generated. -/
theorem isCoherentDModule_iff_forall_finite [Smooth X.hom] :
    IsCoherentDModule M ↔ isQuasicoherentDModule X M ∧ ∀ U : X.left.Opens, IsAffineOpen U →
      Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := by
  rw [isCoherentDModule_iff_exists_finite]
  refine ⟨fun ⟨hM, hloc⟩ => ⟨hM, fun U hU => ?_⟩, fun ⟨hM, h⟩ => ⟨hM, fun x => ?_⟩⟩
  · let s : Set Γ(X.left, U) := {g | Module.Finite
      (differentialOperatorsOn X (X.left.basicOpen g)) (sectionsModule X M (X.left.basicOpen g))}
    refine finite_sectionsModule_of_span hM hU s ?_ fun g hg => hg
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨V, hxV, hV, hfin⟩ := hloc x
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU hV x ⟨hx, hxV⟩
    refine Opens.mem_iSup.2 ⟨⟨f, ?_⟩, hxf⟩
    show Module.Finite (differentialOperatorsOn X (X.left.basicOpen f))
      (sectionsModule X M (X.left.basicOpen f))
    rw [hfg]
    exact finite_sectionsModule_basicOpen hM hV g hfin
  · obtain ⟨U, hU, hxU, -⟩ :=
      Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := ⊤) (x := x) trivial
    exact ⟨U, hxU, hU, h U hU⟩

/-- The sections of a coherent `D_X`-module on an affine open are finitely generated. -/
theorem IsCoherentDModule.finite [Smooth X.hom] (hM : IsCoherentDModule M) {U : X.left.Opens}
    (hU : IsAffineOpen U) : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) :=
  (isCoherentDModule_iff_forall_finite.1 hM).2 U hU

end ClassicalLanglands
