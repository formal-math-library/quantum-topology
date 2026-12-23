import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Canon.Lemmas.CharacterVariety.Cyclic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Subvarieties of representations over subvarieties of characters

The pull-back of regular functions along the character map is injective, since every character
is the character of a representation. For a finitely generated group every irreducible closed
set of characters is the closure of the image of an irreducible closed set of representations,
and every valuation ring of a field is the trace of one of each extension field.

## Main statements

* `Export.CharacterLift.exists_characterMap_pullback`: the pull-back exists and is injective.
* `Export.CharacterLift.exists_irreducible_over`: over an irreducible closed set of characters
  lies an irreducible closed set of representations.
* `Export.CharacterLift.exists_valuationSubring_comap_eq`: valuation rings extend to extension
  fields.
-/

open AlgebraicSet CharacterVariety Topology

namespace Export.CharacterLift

variable {G : Type*} [Group G]

/-- Composing a regular function on the characters with the character map gives a regular
function on the representations. -/
theorem comp_characterMap_mem {f : characterSet G → ℂ} (hf : f ∈ characterCoordinateRing G) :
    f ∘ characterMapB ∈ coordinateRing G :=
  comp_characterMapSL_mem (n := 2) hf

/-- The pull-back along the character map is an injective homomorphism from the regular
functions on the characters to those on the representations. -/
theorem exists_characterMap_pullback :
    ∃ c : characterCoordinateRing G →ₐ[ℂ] coordinateRing G, Function.Injective c ∧
      ∀ f ρ, (c f).1 ρ = f.1 (characterMapB ρ) := by
  let p : (characterSet G → ℂ) →ₐ[ℂ] ((G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) :=
    AlgHom.pi fun ρ => Pi.evalAlgHom ℂ (fun _ => ℂ) (characterMapB ρ)
  refine ⟨(p.comp (characterCoordinateRing G).val).codRestrict (coordinateRing G)
    fun f => comp_characterMap_mem f.2, fun f g h => ?_, fun _ _ => rfl⟩
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨ρ, hρ⟩ := χ.2
  obtain rfl : characterMapB ρ = χ := Subtype.ext hρ
  exact congrFun (congrArg Subtype.val h) ρ

/-- Over every irreducible subset `Z` of an algebraic set lies a prime ideal of every algebra of
functions that is pulled back along a surjective map onto the set. -/
theorem exists_prime_over {k : Type*} [Field k] {U V : Type*} {A : Subalgebra k (V → k)}
    {B : Subalgebra k (U → k)} (m : U → V) (hm : Function.Surjective m) (c : A →+* B)
    (hc : ∀ f u, (c f).1 u = f.1 (m u)) {Z : Set V}
    (hZ : @IsIrreducible _ (zariskiTopology A) Z) :
    ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap c = vanishingIdeal A Z := by
  have := vanishingIdeal_isPrime A Z hZ
  refine (Ideal.comap_map_eq_self_iff_of_isPrime (f := c) (vanishingIdeal A Z)).1
    (le_antisymm (fun f hf v hv => ?_) Ideal.le_comap_map)
  obtain ⟨u, rfl⟩ := hm v
  have hmap : (vanishingIdeal A Z).map c ≤ vanishingIdeal B {u} :=
    Ideal.map_le_iff_le_comap.2 fun q hq =>
      (mem_vanishingIdeal_singleton B).2 ((hc q u).trans (hq _ hv))
  exact (hc f u).symm.trans ((mem_vanishingIdeal_singleton B).1 (hmap hf))

/-- In an affine algebraic set a subvariety lies over every irreducible subset of an algebraic
set that it maps onto. -/
theorem exists_subvariety_over {k : Type*} [Field k] [IsAlgClosed k] {U V : Type*}
    {A : Subalgebra k (V → k)} {B : Subalgebra k (U → k)} [Algebra.FiniteType k B]
    (hB : ∀ φ : B →ₐ[k] k, ∃ u : U, ∀ f : B, φ f = (f : U → k) u)
    (m : U → V) (hm : Function.Surjective m) (c : A →+* B)
    (hc : ∀ f u, (c f).1 u = f.1 (m u)) {Z : Set V}
    (hZ : @IsIrreducible _ (zariskiTopology A) Z) :
    ∃ W, IsClosed[zariskiTopology B] W ∧ @IsIrreducible _ (zariskiTopology B) W ∧
      (vanishingIdeal B W).comap c = vanishingIdeal A Z := by
  obtain ⟨Q, hQ, hQZ⟩ := exists_prime_over m hm c hc hZ
  refine ⟨zeroLocus B (Q : Set B), isClosed_zeroLocus _ _,
    isIrreducible_zeroLocus_of_isPrime B hB Q, ?_⟩
  rw [vanishingIdeal_zeroLocus_of_isRadical B hB hQ.isRadical]
  exact hQZ

/-- Over an irreducible set of characters of a finitely generated group lies an irreducible
closed set of representations: the functions on the characters whose pull-back vanishes on it
are those vanishing on the given set. -/
theorem exists_irreducible_over [Group.FG G]
    (c : characterCoordinateRing G →ₐ[ℂ] coordinateRing G)
    (hc : ∀ f ρ, (c f).1 ρ = f.1 (characterMapB ρ)) {Z : Set (characterSet G)}
    (hZ : @IsIrreducible _ (zariskiTopology (characterCoordinateRing G)) Z) :
    ∃ W, IsClosed[zariskiTopology (coordinateRing G)] W ∧
      @IsIrreducible _ (zariskiTopology (coordinateRing G)) W ∧
      (vanishingIdeal (coordinateRing G) W).comap c.toRingHom =
        vanishingIdeal (characterCoordinateRing G) Z :=
  exists_subvariety_over coordinateRing.exists_forall_eq_apply characterMapB
    (fun χ => χ.2.imp fun _ h => Subtype.ext h) c.toRingHom hc hZ

/-- A valuation ring of a field is the contraction of a valuation ring of every extension
field. -/
theorem exists_valuationSubring_comap_eq {K L : Type*} [Field K] [Field L] (i : K →+* L)
    (v : ValuationSubring K) : ∃ w : ValuationSubring L, w.comap i = v := by
  obtain ⟨w, hvw, hloc⟩ := IsLocalRing.exists_factor_valuationRing (i.comp v.subtype)
  refine ⟨w, SetLike.ext fun z => ⟨fun hz => ?_, fun hz => hvw ⟨z, hz⟩⟩⟩
  by_contra hzv
  have hz' : z⁻¹ ∈ v := (v.mem_or_inv_mem z).resolve_left hzv
  have hz0 : z ≠ 0 := fun h => hzv (h ▸ zero_mem v)
  have hu := hloc.map_nonunit ⟨z⁻¹, hz'⟩ (IsUnit.of_mul_eq_one ⟨i z, hz⟩ (Subtype.ext ?_))
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hu
    exact hzv (inv_inv z ▸ inv_eq_of_mul_eq_one_right (congrArg Subtype.val hu) ▸ u.2)
  · change i z⁻¹ * i z = 1
    rw [← map_mul, inv_mul_cancel₀ hz0, map_one]

end Export.CharacterLift
