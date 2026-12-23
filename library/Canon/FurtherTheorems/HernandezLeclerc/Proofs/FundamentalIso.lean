/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.HernandezLeclerc.Proofs.RootVariable
import Canon.FurtherTheorems.HernandezLeclerc.Proofs.SimpleReal

/-!
# The isomorphism of Hernandez and Leclerc

There is exactly one isomorphism of the cluster algebra onto the Grothendieck ring of `C_1` with
the fundamental modules as values at the cluster variables of the simple roots and of their
negatives.  It takes the cluster variable of an almost positive root to the class of the simple
module of this root, the frozen variables to classes of Kirillov–Reshetikhin modules, and cluster
monomials to the classes of the simple objects.

## Main statements

* `FurtherTheorems.HernandezLeclerc.exists_isFundamentalIso`,
  `FurtherTheorems.HernandezLeclerc.isFundamentalIso_unique`.
* `FurtherTheorems.HernandezLeclerc.IsFundamentalIso.eq_of_isRootVariable`,
  `FurtherTheorems.HernandezLeclerc.IsFundamentalIso.eq_of_isKirillovReshetikhin`,
  `FurtherTheorems.HernandezLeclerc.IsFundamentalIso.image_clusterMonomials`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open Cluster SkewSymmetrizableSeed Finset QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)} {β : Fin n → ℤ}

/-! ### Modules -/

/-- The polynomials of the simple module of `β` are those of its spectral parameters. -/
theorem prod_rootPoints (i : Fin n) :
    ((rootPoints q I₀ β i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod =
      (1 - Polynomial.C ((q ^ (3 * bipartiteHeight I₀ i) : ℂˣ) : ℂ) * Polynomial.X) ^ (β i).toNat *
        (1 - Polynomial.C ((q ^ (2 - bipartiteHeight I₀ i) : ℂˣ) : ℂ) * Polynomial.X) ^
          (-β i).toNat := by
  rw [rootPoints, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.map_replicate, Multiset.prod_replicate, Multiset.prod_replicate]

/-- There is a simple module of every vector. -/
theorem exists_isRootModule (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (β : Fin n → ℤ) :
    ∃ V, IsRootModule C q I₀ β V := by
  let b : ∀ i, Fin (rootPoints q I₀ β i).toList.length → ℂˣ := fun i j =>
    (rootPoints q I₀ β i).toList.get j
  obtain ⟨W, _, _, _, _, hf, hs, h1, v, hv⟩ := exists_simple_typeOne_of_points.{0} hfin
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    (fun i j => (b i j : ℂ) * (qPow C q i : ℂ))
    fun i j => mul_ne_zero (b i j).ne_zero (qPow C q i).ne_zero
  have hpol : ∀ i, LoweringWord.pointPolynomial (qPow C q i)
      (fun j => (b i j : ℂ) * (qPow C q i : ℂ)) = ((rootPoints q I₀ β i).map fun b : ℂˣ =>
        1 - Polynomial.C (b : ℂ) * Polynomial.X).prod := fun i => by
    conv_rhs =>
      rw [← Multiset.coe_toList (rootPoints q I₀ β i), Multiset.map_coe, Multiset.prod_coe]
    rw [LoweringWord.pointPolynomial]
    simp only [mul_div_assoc, div_self (qPow C q i).ne_zero, mul_one]
    rw [← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun k hk _ => by simp [b]
  rw [funext fun i => (hpol i).trans (prod_rootPoints i)] at hv
  exact ⟨@TypeOneModule.mk _ C q W _ _ _ _ hf h1, hs, v, hv⟩

/-- The simple modules of the simple roots and of their negatives are fundamental modules. -/
theorem isRootModule_single_iff {V : TypeOneModule C q} (i : Fin n) (s : ℤˣ) :
    IsRootModule C q I₀ (Pi.single i (s : ℤ)) V ↔ IsKirillovReshetikhin C q V i 1
      (q ^ if s = 1 then 3 * bipartiteHeight I₀ i else 2 - bipartiteHeight I₀ i) := by
  have hpol : ∀ a : ℂˣ, krPolynomial C q i 1 a = 1 - Polynomial.C (a : ℂ) * Polynomial.X :=
    fun a => by simp [krPolynomial]
  refine ⟨fun ⟨hs, v, hv⟩ => ⟨V.finite, V.typeOne, hs, v, ?_⟩, fun ⟨_, _, hs, v, hv⟩ =>
    ⟨hs, v, ?_⟩⟩ <;> convert hv using 1 <;> funext j <;> rw [hpol] <;>
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases eq_or_ne j i with rfl | hj <;>
    simp [*]

/-! ### The isomorphism -/

/-- A ring isomorphism onto classes of modules remains one after a change of the ring. -/
theorem isClassRingIso_comp {F F' : Type*} [Field F] [Field F'] {R : Subring F} {R' : Subring F'}
    {p : TypeOneModule C q → Prop} (e : R' ≃+* R) {Φ : R →+ RepGroup C q}
    (h : IsClassRingIso C q p Φ) :
    IsClassRingIso C q p (Φ.comp (e : R' →+* R).toAddMonoidHom) := by
  obtain ⟨hi, hr, ⟨V, hV, hpV, h1⟩, ht, hm⟩ := h
  refine ⟨hi.comp e.injective, ?_, ⟨V, hV, hpV, ?_⟩, ht, fun a b V W T hV hW hT ha hb => ?_⟩
  · rw [← hr]
    exact SetLike.coe_injective (e.surjective.range_comp Φ)
  · rw [← h1]
    exact congrArg Φ (map_one e)
  · rw [← hm (e a) (e b) V W T hV hW hT ha hb]
    exact congrArg Φ (map_mul e a b)

/-- The cluster algebras of the seed and of the opposite seed. -/
def oppositeEquiv (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n)) :
    clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀) ≃+*
      clusterSubring (initialSeed A I₀) :=
  RingEquiv.subringCongr (clusterSubring_neg _ _)

/-- The isomorphism of equal subrings keeps the elements. -/
theorem coe_subringCongr {F : Type*} [Field F] {R R' : Subring F} (h : R = R') (a : R) :
    (RingEquiv.subringCongr h a : F) = a := by
  subst h
  rfl

theorem coe_oppositeEquiv {A : Matrix (Fin n) (Fin n) ℤ}
    (a : clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix A I₀)) :
    (oppositeEquiv A I₀ a : DoubledField n) = a :=
  coe_subringCongr (clusterSubring_neg _ _) a

/-- The values at the initial variables and at the variables exchanged for them. -/
theorem exists_fundamental_values (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    {Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q}
    (hΦ : IsFundamentalIso C q I₀ Φ) (i : Fin n) :
    (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
      ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
        (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧
          Φ (oppositeEquiv C.cartan I₀ a) = RepGroup.of C q V) ∧
      ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 (q ^ (3 * bipartiteHeight I₀ i)) ∧
        ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
          (a : DoubledField n) = neighbourVariable C.cartan i ∧
            Φ (oppositeEquiv C.cartan I₀ a) = RepGroup.of C q V := by
  have hpos : Pi.single i 1 ∈ almostPositiveRoots C :=
    .inl ⟨C.single_mem_roots i, fun j => by by_cases h : j = i <;> simp [h]⟩
  have hneg : Pi.single i (-1) ∈ almostPositiveRoots C := .inr ⟨i, (Pi.single_neg i 1).symm⟩
  constructor
  · obtain ⟨a, V, ha, hV, hΦa⟩ := hΦ.2 i (-1)
    obtain ⟨a, rfl⟩ := (oppositeEquiv C.cartan I₀).surjective a
    have h1 := (isRootVariable_iff hfin hd hI₀ hneg).1 ha
    have h2 := (isRootVariable_iff hfin hd hI₀ hneg).1 (isRootVariable_indeterminates i)
    rw [coe_oppositeEquiv] at h1
    exact ⟨V, by simpa using (isRootModule_single_iff i (-1)).1 hV, a, h1.trans h2.symm, hΦa⟩
  · obtain ⟨a, V, ha, hV, hΦa⟩ := hΦ.2 i 1
    obtain ⟨a, rfl⟩ := (oppositeEquiv C.cartan I₀).surjective a
    have h1 := (isRootVariable_iff hfin hd hI₀ hpos).1 ha
    have h2 := (isRootVariable_iff hfin hd hI₀ hpos).1 (isRootVariable_neighbourVariable hI₀ i)
    rw [coe_oppositeEquiv] at h1
    exact ⟨V, by simpa using (isRootModule_single_iff i 1).1 hV, a, h1.trans h2.symm, hΦa⟩

section Values

variable (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable) (hd : C.IsSymmetric)
  (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)

include hfin hsimple hd hI₀ hq

/-- The isomorphism at the opposite seed. -/
theorem exists_neighbourIso :
    ∃ Ψ : clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀) →+
        RepGroup C q,
      IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Ψ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀),
            (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧ Ψ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 (q ^ (3 * bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀),
            (a : DoubledField n) = neighbourVariable C.cartan i ∧ Ψ a = RepGroup.of C q V := by
  obtain ⟨-, -, Ψ, hΨ, hval⟩ :=
    exists_classRingIso_neighbours_of_exists_isTensorProduct hfin hsimple hd hI₀ hq
      fun V W => exists_isTensorProduct hfin hsimple hq V W
  exact ⟨Ψ, hΨ, fun i => ⟨(hval i).1, (hval i).2.2⟩⟩

/-- The isomorphism exists. -/
theorem exists_isFundamentalIso : ∃ Φ, IsFundamentalIso C q I₀ Φ := by
  obtain ⟨Ψ, hΨ, hval⟩ := exists_neighbourIso hfin hsimple hd hI₀ hq
  refine ⟨Ψ.comp ((oppositeEquiv C.cartan I₀).symm : _ →+* _).toAddMonoidHom,
    isClassRingIso_comp _ hΨ, fun i s => ?_⟩
  have key : ∀ {z : DoubledField n} {V : TypeOneModule C q},
      IsRootModule C q I₀ (Pi.single i (s : ℤ)) V →
      IsRootVariable C.cartan I₀ (Pi.single i (s : ℤ)) z →
      (∃ a : clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀),
        (a : DoubledField n) = z ∧ Ψ a = RepGroup.of C q V) →
      ∃ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
        IsRootVariable C.cartan I₀ (Pi.single i (s : ℤ)) a ∧
        IsRootModule C q I₀ (Pi.single i (s : ℤ)) V ∧
        Ψ ((oppositeEquiv C.cartan I₀).symm a) = RepGroup.of C q V := by
    rintro z V hV hz ⟨a, rfl, ha⟩
    refine ⟨oppositeEquiv C.cartan I₀ a, V, by rwa [coe_oppositeEquiv], hV, ?_⟩
    rw [RingEquiv.symm_apply_apply, ha]
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨V, hV, h⟩ := (hval i).2
    exact key ((isRootModule_single_iff i 1).2 (by simpa using hV))
      (isRootVariable_neighbourVariable hI₀ i) h
  · obtain ⟨V, hV, h⟩ := (hval i).1
    exact key ((isRootModule_single_iff i (-1)).2 (by simpa using hV))
      (isRootVariable_indeterminates i) h

/-- The isomorphism is unique. -/
theorem isFundamentalIso_unique {Φ Φ' : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q}
    (hΦ : IsFundamentalIso C q I₀ Φ) (hΦ' : IsFundamentalIso C q I₀ Φ') : Φ = Φ' := by
  have h := classRingIso_ext hfin hsimple hq (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ.1)
    (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ'.1) (closure_neighbours hd hI₀) ?_
  · refine AddMonoidHom.ext fun a => ?_
    obtain ⟨a, rfl⟩ := (oppositeEquiv C.cartan I₀).surjective a
    exact DFunLike.congr_fun h a
  · have hval := exists_fundamental_values hfin hd hI₀ hΦ
    have hval' := exists_fundamental_values hfin hd hI₀ hΦ'
    rintro a ⟨i, ha | ha⟩
    · obtain ⟨V, hV, b, hb, hΦb⟩ := (hval i).1
      obtain ⟨W, hW, c, hc, hΦc⟩ := (hval' i).1
      obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
      obtain rfl : a = c := Subtype.ext (ha.trans hc.symm)
      exact hΦb.trans ((of_eq_of_isKirillovReshetikhin hfin hq hV hW).trans hΦc.symm)
    · obtain ⟨V, hV, b, hb, hΦb⟩ := (hval i).2
      obtain ⟨W, hW, c, hc, hΦc⟩ := (hval' i).2
      obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
      obtain rfl : a = c := Subtype.ext (ha.trans hc.symm)
      exact hΦb.trans ((of_eq_of_isKirillovReshetikhin hfin hq hV hW).trans hΦc.symm)

variable {Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q}
  (hΦ : IsFundamentalIso C q I₀ Φ)

include hΦ

/-- **The frozen variables** go to the classes of Kirillov–Reshetikhin modules. -/
theorem IsFundamentalIso.eq_of_isKirillovReshetikhin (i : Fin n)
    (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q)
    (ha : (a : DoubledField n) = (initialSeed C.cartan I₀).1 (Fin.natAdd n i))
    (hV : IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i)) :
    Φ a = RepGroup.of C q V := by
  obtain ⟨W, hW, b, hb, hΦb⟩ := exists_frozen_of_neighbours hfin hsimple hd hI₀ hq
    (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ.1)
    (exists_fundamental_values hfin hd hI₀ hΦ) i
  obtain rfl : a = oppositeEquiv C.cartan I₀ b :=
    Subtype.ext (ha.trans (hb.symm.trans (coe_oppositeEquiv b).symm))
  exact hΦb.trans (of_eq_of_isKirillovReshetikhin hfin hq hW hV)

/-- **The cluster variable of an almost positive root** goes to the class of its simple module. -/
theorem IsFundamentalIso.eq_of_isRootVariable (hβ : β ∈ almostPositiveRoots C)
    (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q)
    (ha : IsRootVariable C.cartan I₀ β a) (hV : IsRootModule C q I₀ β V) :
    IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧ Φ a = RepGroup.of C q V := by
  obtain ⟨hs, v, hv⟩ := hV
  obtain ⟨hmem, b, hb, hΦb⟩ := exists_eq_rootElement_of_simple hfin hsimple hd hI₀ hq
    (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ.1) (fun i =>
      ⟨(exists_fundamental_values hfin hd hI₀ hΦ i).1, exists_frozen_of_neighbours hfin hsimple hd
        hI₀ hq (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ.1)
        (exists_fundamental_values hfin hd hI₀ hΦ) i⟩) β V hv
    fun i => (prod_rootPoints i).symm
  obtain rfl : a = oppositeEquiv C.cartan I₀ b := Subtype.ext
    (((isRootVariable_iff hfin hd hI₀ hβ).1 ha).trans (hb.symm.trans (coe_oppositeEquiv b).symm))
  exact ⟨hmem, hΦb⟩

/-- **The cluster monomials** go to the classes of the simple objects of `C_1`. -/
theorem IsFundamentalIso.image_clusterMonomials :
    Φ '' {a | (a : DoubledField n) ∈ clusterMonomials (initialSeed C.cartan I₀)} =
      RepGroup.of C q '' {V | IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧
        IsSimpleModule (QuantumGroup.QuantumAffine C q) V} := by
  rw [← image_clusterMonomials_eq_simple hfin hsimple hd hI₀ hq _
    (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ.1) fun i =>
      ⟨(exists_fundamental_values hfin hd hI₀ hΦ i).1, exists_frozen_of_neighbours hfin hsimple hd
        hI₀ hq (isClassRingIso_comp (oppositeEquiv C.cartan I₀) hΦ.1)
        (exists_fundamental_values hfin hd hI₀ hΦ) i⟩]
  have hcm : clusterMonomials (initialSeed C.cartan I₀) =
      clusterMonomials ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀) :=
    (clusterMonomials_neg _ _).symm
  ext w
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨a, rfl⟩ := (oppositeEquiv C.cartan I₀).surjective a
    refine ⟨a, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, hcm, coe_oppositeEquiv] at ha
    exact ha
  · rintro ⟨a, ha, rfl⟩
    refine ⟨oppositeEquiv C.cartan I₀ a, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, hcm, coe_oppositeEquiv]
    exact ha

end Values

end FurtherTheorems.HernandezLeclerc
