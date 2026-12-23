/-
The cup form on relative classes and the split of its signature over two halves.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Inertia
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.CapCycle
import Canon.Lemmas.RelativeCohomology.CupComm

/-!
# Classes of the two halves of a cut space

Let a chain `z` of degree `2m`, with boundary in `S`, be the sum of a chain in `A` and a chain in
`B`.  Classes supported in sets `U ⊆ A` off `B` and `U' ⊆ B` off `A` are orthogonal to each other
and to the classes which are exact on `A` and on `B`.  When, conversely, a class orthogonal to
those supported in `U` is exact on `A`, and likewise for `U'` and `B`, the signature is the sum of
the three signatures.

## Main definitions

* `BordismPresentation.SignatureLayer.cupForm hz`: the cup form on relative classes.
* `BordismPresentation.SignatureLayer.supportedClasses S U m`,
  `BordismPresentation.SignatureLayer.exactClasses S A p`.

## Main results

* `BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_cupForm_eq`.
-/

open Set Module AlgebraicTopology Manifold.IntersectionForm

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X : Type} [TopologicalSpace X] (S : Set X)

/-- The classes with a representative of compact support in `U`. -/
def supportedClasses (U : Set X) (m : ℕ) : Submodule ℝ (relativeCohomology ℝ X ℝ S m) :=
  Submodule.map (Submodule.mkQ _)
    { carrier := {φ : relativeCocycles ℝ X ℝ S m | HasCompactSupportIn φ.1 U}
      add_mem' := fun h h' => h.add h'
      zero_mem' := hasCompactSupportIn_zero m U
      smul_mem' := fun r _ h => h.smul r }

/-- The classes which are coboundaries on `A`. -/
def exactClasses (A : Set X) (p : ℕ) : Submodule ℝ (relativeCohomology ℝ X ℝ S (p + 1)) :=
  Submodule.map (Submodule.mkQ _)
    { carrier := {φ : relativeCocycles ℝ X ℝ S (p + 1) |
        ∃ α : singularCochain X ℝ p, IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ p α) A}
      add_mem' := by
        rintro φ ψ ⟨α, hα⟩ ⟨β, hβ⟩
        refine ⟨α + β, ?_⟩
        rw [map_add, Submodule.coe_add, add_sub_add_comm]
        exact hα.add hβ
      zero_mem' := ⟨0, by simpa using isVanishingOn_zero (A := ℝ) (p + 1) A⟩
      smul_mem' := by
        rintro r φ ⟨α, hα⟩
        refine ⟨r • α, ?_⟩
        rw [map_smul, Submodule.coe_smul, ← smul_sub]
        exact hα.smul r }

variable {S} {U A : Set X} {m p : ℕ}

/-- The class of a cocycle of compact support in `U` is supported in `U`. -/
theorem mk_mem_supportedClasses {φ : relativeCocycles ℝ X ℝ S m} (h : HasCompactSupportIn φ.1 U) :
    Submodule.Quotient.mk φ ∈ supportedClasses S U m :=
  ⟨φ, h, rfl⟩

/-- A class supported in `U` has a representative of compact support in `U`. -/
theorem exists_of_mem_supportedClasses {x : relativeCohomology ℝ X ℝ S m}
    (h : x ∈ supportedClasses S U m) :
    ∃ φ : relativeCocycles ℝ X ℝ S m, Submodule.Quotient.mk φ = x ∧ HasCompactSupportIn φ.1 U :=
  let ⟨φ, hφ, e⟩ := h; ⟨φ, e, hφ⟩

/-- Every representative of a class exact on `A` is a coboundary there. -/
theorem mem_exactClasses_iff {φ : relativeCocycles ℝ X ℝ S (p + 1)} :
    Submodule.Quotient.mk φ ∈ exactClasses S A p ↔
      ∃ α : singularCochain X ℝ p, IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ p α) A := by
  refine ⟨fun h => ?_, fun h => ⟨φ, h, rfl⟩⟩
  obtain ⟨ψ, ⟨α, hα⟩, e⟩ := h
  rw [Submodule.mkQ_apply, relativeCohomology.mk_eq_mk_iff] at e
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 e
  refine ⟨α - η, ?_⟩
  rwa [map_sub, hη, show φ.1 - (singularCoboundary ℝ X ℝ p α - (ψ.1 - φ.1)) =
    ψ.1 - singularCoboundary ℝ X ℝ p α by abel]

section Form

variable {z : singularChain X (m + m)}
  (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))

/-- The cup form of a chain with boundary in `S` on the classes relative to `S`. -/
def cupForm : LinearMap.BilinForm ℝ (relativeCohomology ℝ X ℝ S m) :=
  (Manifold.IntersectionForm.cupPairing S z).liftQ₂ _ _
    (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      Manifold.IntersectionForm.cupPairing_eq_zero_left hz hφ ψ))
    (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      Manifold.IntersectionForm.cupPairing_eq_zero_right hz hφ ψ))

/-- The value of the cup form on two classes. -/
theorem cupForm_mk (φ ψ : relativeCocycles ℝ X ℝ S m) :
    cupForm hz (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) m m (m + m) φ.1 ψ.1) z :=
  rfl

/-- In even degree the cup form is symmetric. -/
theorem cupForm_isSymm (hm : Even m) : (cupForm hz).IsSymm := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [cupForm_mk, cupForm_mk, ← sub_eq_zero]
  have hflip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have h := cochainCupAux_sub_mem_relativeCoboundaries (LinearMap.mul ℝ ℝ) φ.2 ψ.2
  rw [hflip, (hm.mul_right m).neg_one_pow, one_zsmul] at h
  rw [← linearCombination_sub_cochain]
  obtain ⟨η, hη, hηd⟩ := mem_relativeCoboundaries_iff.1 h
  rw [← hηd, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hη hz

end Form

section Split

variable {z : singularChain X (p + 1 + (p + 1))}
  (hz : singularChainBoundary X (p + 1 + (p + 1)) z ∈ singularChainsIn X S (p + 1 + (p + 1) - 1))
  {a b : singularChain X (p + 1 + (p + 1))} {B U' : Set X}

include hz

/-- A class exact on `A` is orthogonal to a class with support off `B` and `S`. -/
theorem cupForm_eq_zero_of_exact (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (p + 1 + (p + 1)))
    (hb : b ∈ singularChainsIn X B (p + 1 + (p + 1))) (hUB : Disjoint U B)
    {x y : relativeCohomology ℝ X ℝ S (p + 1)} (hx : x ∈ exactClasses S A p)
    (hy : y ∈ supportedClasses S U (p + 1)) : cupForm hz x y = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨α, hα⟩ := mem_exactClasses_iff.1 hx
  obtain ⟨ψ, rfl, K, -, hKU, hψK⟩ := exists_of_mem_supportedClasses hy
  have hψB : IsVanishingOn ψ.1 B := hψK.mono fun x hx hxK => disjoint_left.1 hUB (hKU hxK) hx
  have hψS : IsVanishingOn ψ.1 S := mem_relativeCochains_iff_forall.1 ψ.2.1
  rw [cupForm_mk, hab, map_add,
    (hψB.cochainCupAux_right (LinearMap.mul ℝ ℝ) (p + 1) _ φ.1).linearCombination_eq_zero hb,
    add_zero]
  have h1 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (p + 1) (p + 1)
      (p + 1 + (p + 1)) (φ.1 - singularCoboundary ℝ X ℝ p α) ψ.1) a = 0 :=
    (hα.cochainCupAux_left (LinearMap.mul ℝ ℝ) (p + 1) _ ψ.1).linearCombination_eq_zero ha
  rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at h1
  refine h1.trans ?_
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ singularChainsIn X S (p + 1 + (p + 1) - 1),
      ∃ v ∈ singularChainsIn X B (p + 1 + (p + 1) - 1),
        singularChainBoundary X (p + 1 + (p + 1)) a = u + v :=
    ⟨_, hz, _, Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hb), by
      rw [hab, map_add]; abel⟩
  have h2 := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
    (show p + 1 + (p + 1) = p + (p + 1) + 1 by omega) α ψ.1 a
  rw [show singularCoboundary ℝ X ℝ (p + 1) ψ.1 = 0 from ψ.2.2, map_zero,
    linearCombination_zero_cochain, smul_zero, add_zero] at h2
  rw [← h2, huv, map_add,
    (hψS.cochainCupAux_right (LinearMap.mul ℝ ℝ) p _ α).linearCombination_eq_zero hu,
    (hψB.cochainCupAux_right (LinearMap.mul ℝ ℝ) p _ α).linearCombination_eq_zero hv, add_zero]

/-- **The signature splits over two halves and the classes exact on both.** -/
theorem sigPos_sub_sigNeg_cupForm_eq [FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S (p + 1))]
    (hp : Even (p + 1)) (hab : z = a + b) (ha : a ∈ singularChainsIn X A (p + 1 + (p + 1)))
    (hb : b ∈ singularChainsIn X B (p + 1 + (p + 1))) (hUB : Disjoint U B) (hU'A : Disjoint U' A)
    (hU : ∀ x, (∀ y ∈ supportedClasses S U (p + 1), cupForm hz x y = 0) → x ∈ exactClasses S A p)
    (hU' : ∀ x, (∀ y ∈ supportedClasses S U' (p + 1), cupForm hz x y = 0) →
      x ∈ exactClasses S B p) :
    (sigPos (cupForm hz).toQuadraticMap : ℤ) - sigNeg (cupForm hz).toQuadraticMap =
      ((sigPos ((cupForm hz).toQuadraticMap.restrict (supportedClasses S U (p + 1))) : ℤ) -
          sigNeg ((cupForm hz).toQuadraticMap.restrict (supportedClasses S U (p + 1)))) +
        ((sigPos ((cupForm hz).toQuadraticMap.restrict (supportedClasses S U' (p + 1))) : ℤ) -
          sigNeg ((cupForm hz).toQuadraticMap.restrict (supportedClasses S U' (p + 1)))) +
        ((sigPos ((cupForm hz).toQuadraticMap.restrict
            (exactClasses S A p ⊓ exactClasses S B p)) : ℤ) -
          sigNeg ((cupForm hz).toQuadraticMap.restrict
            (exactClasses S A p ⊓ exactClasses S B p))) := by
  have hsymm := cupForm_isSymm hz hp
  have hba : z = b + a := hab.trans (add_comm a b)
  have hCC : ∀ x ∈ supportedClasses S U (p + 1), ∀ y ∈ supportedClasses S U' (p + 1),
      cupForm hz x y = 0 := fun x hx y hy => by
    obtain ⟨φ, rfl, K, -, hKU, hφK⟩ := exists_of_mem_supportedClasses hx
    obtain ⟨ψ, rfl, L, -, hLU, hψL⟩ := exists_of_mem_supportedClasses hy
    have hφB : IsVanishingOn φ.1 B := hφK.mono fun x hx hxK => disjoint_left.1 hUB (hKU hxK) hx
    have hψA : IsVanishingOn ψ.1 A := hψL.mono fun x hx hxK => disjoint_left.1 hU'A (hLU hxK) hx
    rw [cupForm_mk, hab, map_add,
      (hφB.cochainCupAux_left (LinearMap.mul ℝ ℝ) (p + 1) _ ψ.1).linearCombination_eq_zero hb,
      (hψA.cochainCupAux_right (LinearMap.mul ℝ ℝ) (p + 1) _ φ.1).linearCombination_eq_zero ha,
      add_zero]
  have horth : (cupForm hz).orthogonal (supportedClasses S U (p + 1) ⊔
      supportedClasses S U' (p + 1)) = exactClasses S A p ⊓ exactClasses S B p := by
    ext x
    constructor
    · intro hx
      exact ⟨hU x fun y hy => (hsymm.eq x y).trans (hx y (Submodule.mem_sup_left hy)),
        hU' x fun y hy => (hsymm.eq x y).trans (hx y (Submodule.mem_sup_right hy))⟩
    · rintro ⟨hxA, hxB⟩ y hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
      show cupForm hz (y₁ + y₂) x = 0
      rw [hsymm.eq, map_add, cupForm_eq_zero_of_exact hz hab ha hb hUB hxA hy₁,
        cupForm_eq_zero_of_exact hz hba hb ha hU'A hxB hy₂, add_zero]
  obtain ⟨hpos, hneg⟩ := LinearMap.BilinForm.sigPos_restrict_sup (cupForm hz) hsymm _ _ hCC
  rw [← sigPos_sub_sigNeg_add_orthogonal (cupForm hz) hsymm
    (supportedClasses S U (p + 1) ⊔ supportedClasses S U' (p + 1)), hpos, hneg, horth]
  push_cast
  ring

end Split

end BordismPresentation.SignatureLayer
