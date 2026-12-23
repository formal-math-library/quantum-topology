/-
Proof that Lusztig's canonical basis of idempotented quantum `sl₂` is the known list.
-/
import Canon.Crystal.Witnesses.RankOneCanonical
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.CanonicalBasis
import Canon.Lemmas.ComparisonTheorems.Sl2Dot.IntegralForm
import Canon.FurtherNotions.IdempotentedSl2.Statements

/-!
# The canonical basis of `U̇(sl₂)`: proof

The isomorphism `Φ` is `QuantumGroup.UdotSl2.totalMap`.  The listed elements belong to Lusztig's
canonical basis, generate the integral form and are almost orthonormal for Lusztig's form, and so
they are the whole basis.
-/

namespace ComparisonTheorems.Sl2Dot

open QuantumGroup QuantumGroup.UdotSl2
open scoped DirectSum

/-- Membership in a span can be tested after injective linear maps. -/
theorem mem_span_iff_of_injective {k M N P : Type*} [Ring k] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module k M] [Module k N] [Module k P] {f : M →ₗ[k] P} {g : N →ₗ[k] P}
    (hf : Function.Injective f) (hg : Function.Injective g) {u : ℕ → ℕ → M} {v : ℕ → ℕ → N}
    (huv : ∀ a b, f (u a b) = g (v a b)) {x : M} {y : N} (hxy : f x = g y) (a b : ℕ) :
    x - u a b ∈ Submodule.span k {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = u a' b'} ↔
      y - v a b ∈ Submodule.span k {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = v a' b'} := by
  have h : (Submodule.span k {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = u a' b'}).map f =
      (Submodule.span k {z | ∃ a' b' : ℕ, a' < a ∧ b' < b ∧ z = v a' b'}).map g := by
    rw [Submodule.map_span, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨a', b', ha, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a', b', ha, hb, rfl⟩, (huv a' b').symm⟩
    · rintro ⟨_, ⟨a', b', ha, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨a', b', ha, hb, rfl⟩, huv a' b'⟩
  have hw : f (x - u a b) = g (y - v a b) := by rw [map_sub, map_sub, hxy, huv]
  rw [← SetLike.mem_coe, ← hf.mem_set_image, hw, ← Submodule.map_coe, h, Submodule.map_coe,
    hg.mem_set_image, SetLike.mem_coe]

/-- Lusztig's canonical basis of `U̇(sl₂)` consists of the canonical bases of the weight spaces of
the idempotented quantum group of the root datum of `sl₂`. -/
theorem canonicalBasis_eq : canonicalBasis =
    {x | ∃ n m : ℤ, ∃ β ∈ AUdot.canonicalBasis CartanDatum.slTwo root coroot n m,
      x = DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo root coroot p.1 p.2)
        (n, m) β.1} := by
  have h (n m : ℤ) (β : AUdot.Hom CartanDatum.slTwo root coroot n m) (a b : ℕ) :=
    mem_span_iff_of_injective (f := (Sl2Dot.idemIdeal.toSubmodule.subtype).comp
        (totalMap CartanDatum.slTwo rfl)) (g := fromMap CartanDatum.slTwo rfl n)
      (Subtype.val_injective.comp (totalMap_injective CartanDatum.slTwo rfl))
      (fromMap_injective CartanDatum.slTwo rfl n) (u := fun a b => divEF a b n)
      (v := classEF CartanDatum.slTwo n)
      (x := DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo root coroot p.1 p.2)
        (n, m) β.1) (y := β.1.1)
      (fun a b => congrArg Subtype.val (totalMap_of CartanDatum.slTwo rfl _ _ _))
      (congrArg Subtype.val (totalMap_of CartanDatum.slTwo rfl n m β.1)) a b
  ext x
  constructor
  · rintro ⟨n, m, β, rfl, hbar, hnorm, a, b, hlead⟩
    exact ⟨n, m, β, IsCanonical.mem_canonicalBasis _
      ⟨hbar, hnorm, a, b, (h n m β a b).1 hlead⟩, rfl⟩
  · rintro ⟨n, m, β, hβ, rfl⟩
    obtain ⟨hbar, hnorm, a, b, hlead⟩ := (mem_canonicalBasis_iff _ rfl β).1 hβ
    exact ⟨n, m, β, rfl, hbar, hnorm, a, b, (h n m β a b).2 hlead⟩

/-- The isomorphism sends a product of generators to the word in `E` and `F`, followed by an
idempotent. -/
theorem incl_totalMap_signedMonomial (w : List (ℤˣ × Fin 1)) (n : ℤ) :
    Sl2Dot.Udot.incl (totalMap CartanDatum.slTwo rfl
      (Udot.signedMonomial CartanDatum.slTwo root coroot w n)) =
        wordHom (UdotOver.word (RatFunc ℚ) w) * Sl2Dot.idem n :=
  (congrArg Sl2Dot.Udot.incl (totalMap_of CartanDatum.slTwo rfl _ _ _)).trans
    (fromMap_mkFrom CartanDatum.slTwo rfl n _)

/-- **The canonical basis of idempotented quantum `sl₂`.**  Lusztig's canonical basis of the
idempotented quantum group of `sl₂` is the list of the elements `E^(a) F^(b) 1_n` with `n ≤ b - a`
and `F^(b) E^(a) 1_n` with `n ≥ b - a`, also in the algebra cut out of `U_q(sl₂)` with idempotents
adjoined.

Route: the canonical basis of `f` is `QuantumGroup.LusztigAlgebraB.RankOne.canonicalBasis_eq`; the
isomorphism is `QuantumGroup.UdotSl2.totalMap`, bijective since the monomials `F^b E^a 1_n` are a
basis on both sides, and `image_integralSubalgebra` compares the integral forms.  The listed
elements satisfy Lusztig's characterisation (`isCanonical_listed`), where the commutation of
divided powers (his 23.1.3) is `QuantumGroup.Udot.mkFrom_divWordFree_FE_sub_mem`; they generate the
integral form (`span_range_listed`), different ones are orthogonal at `q = 0`
(`form_listed_of_ne`), and such a family is the whole basis, by
`QuantumGroup.AUdot.exists_eq_of_mem_canonicalBasis` (his 26.3.1).  Departure: the values of the
form are computed in a tensor product of two copies of `f`, not as limits over tensor products of
finite-dimensional modules with their canonical bases. -/
theorem exists_linearEquiv_image_canonicalBasis_proved :
    LusztigAlgebraB.canonicalBasis CartanDatum.slTwo =
        Set.range (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta CartanDatum.slTwo 0)) ∧
    (∃ Φ : (⨁ p : ℤ × ℤ,
          Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2)
        ≃ₗ[RatFunc ℚ] QuantumGroup.Sl2Dot.Udot,
      (∀ x y, Φ (x * y) = Φ x * Φ y) ∧
      (∀ n : ℤ,
        Φ (Udot.signedMonomial _ _ _ [] n) = QuantumGroup.Sl2Dot.divEF 0 0 n ∧
        Φ (Udot.signedMonomial _ _ _ [(1, 0)] n) = QuantumGroup.Sl2Dot.divEF 1 0 n ∧
        Φ (Udot.signedMonomial _ _ _ [(-1, 0)] n) = QuantumGroup.Sl2Dot.divEF 0 1 n) ∧
      Φ '' SetLike.coe (A := NonUnitalSubring (⨁ p : ℤ × ℤ,
            Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2))
          (AUdot.integralSubalgebra _ _ _) =
        QuantumGroup.Sl2Dot.integralForm ∧
      Φ '' canonicalBasis = Subtype.val '' QuantumGroup.Sl2Dot.canonicalBasis ∧
      ∀ x, x ∈ canonicalBasis ↔ ∃ (a b : ℕ) (n : ℤ),
        n ≤ (b : ℤ) - a ∧ Φ x = QuantumGroup.Sl2Dot.divEF a b n ∨
        n ≥ (b : ℤ) - a ∧ Φ x = QuantumGroup.Sl2Dot.divFE a b n) ∧
    ∀ a b : ℕ, QuantumGroup.Sl2Dot.divEF a b (b - a) = QuantumGroup.Sl2Dot.divFE a b (b - a) := by
  let Φ : Udot.Total CartanDatum.slTwo root coroot ≃ₗ[RatFunc ℚ] QuantumGroup.Sl2Dot.Udot :=
    LinearEquiv.ofBijective (totalMap CartanDatum.slTwo rfl)
      ⟨totalMap_injective CartanDatum.slTwo rfl, totalMap_surjective CartanDatum.slTwo rfl⟩
  have himage : Φ '' canonicalBasis = Subtype.val '' QuantumGroup.Sl2Dot.canonicalBasis := by
    refine Eq.trans ?_ (image_toUdot_canonicalBasis CartanDatum.slTwo rfl)
    rw [canonicalBasis_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨n, m, β, hβ, rfl⟩, rfl⟩
      exact ⟨n, m, β, hβ, (totalMap_of CartanDatum.slTwo rfl n m β.1).symm⟩
    · rintro ⟨n, m, β, hβ, rfl⟩
      exact ⟨_, ⟨n, m, β, hβ, rfl⟩, totalMap_of CartanDatum.slTwo rfl n m β.1⟩
  refine ⟨?_, ⟨Φ, totalMap_mul CartanDatum.slTwo rfl, fun n => ⟨?_, ?_, ?_⟩,
    image_integralSubalgebra CartanDatum.slTwo rfl, himage, fun x => ?_⟩, fun a b => ?_⟩
  · rw [LusztigAlgebraB.RankOne.canonicalBasis_eq, show CartanDatum.slTwo.d default = 1 from rfl,
      pow_one]
    rfl
  · refine Sl2Dot.Udot.incl_injective ((incl_totalMap_signedMonomial [] n).trans ?_)
    rw [Sl2Dot.Udot.incl_coe_divEF, Sl2Dot.divPow_zero, Sl2Dot.divPow_zero]
    simp [UdotOver.word]
  · refine Sl2Dot.Udot.incl_injective ((incl_totalMap_signedMonomial [(1, 0)] n).trans ?_)
    rw [Sl2Dot.Udot.incl_coe_divEF, Sl2Dot.divPow_zero, Sl2Dot.divPow_one]
    simp [UdotOver.word, wordHom_ι, letter_one]
  · refine Sl2Dot.Udot.incl_injective ((incl_totalMap_signedMonomial [(-1, 0)] n).trans ?_)
    rw [Sl2Dot.Udot.incl_coe_divEF, Sl2Dot.divPow_zero, Sl2Dot.divPow_one]
    simp [UdotOver.word, wordHom_ι, letter_neg_one]
  · rw [← Φ.injective.mem_set_image, himage]
    constructor
    · rintro ⟨z, ⟨a, b, n, h, hz⟩ | ⟨a, b, n, h, hz⟩, hx⟩
      · exact ⟨a, b, n, .inl ⟨h, hx ▸ Sl2Dot.Udot.incl_injective
          (hz.trans (Sl2Dot.Udot.incl_coe_divEF a b n).symm)⟩⟩
      · exact ⟨a, b, n, .inr ⟨h, hx ▸ Sl2Dot.Udot.incl_injective
          (hz.trans (Sl2Dot.Udot.incl_coe_divFE a b n).symm)⟩⟩
    · rintro ⟨a, b, n, ⟨h, hx⟩ | ⟨h, hx⟩⟩
      · exact ⟨_, .inl ⟨a, b, n, h, Sl2Dot.Udot.incl_coe_divEF a b n⟩, hx.symm⟩
      · exact ⟨_, .inr ⟨a, b, n, h, Sl2Dot.Udot.incl_coe_divFE a b n⟩, hx.symm⟩
  · have hq : ∀ i : ℕ, Sl2Dot.qNum Sl2Dot.q ((i : ℤ) + 1) ≠ 0 := fun i =>
      Sl2Dot.qNum_q_ne_zero (by omega)
    refine Subtype.ext (Sl2Dot.Udot.incl_injective ?_)
    rw [Sl2Dot.Udot.incl_coe_divEF, Sl2Dot.Udot.incl_coe_divFE, Sl2Dot.divPow_eq, Sl2Dot.divPow_eq]
    exact Sl2Dot.rels.divPow_e_mul_divPow_f_mul_p_sub Sl2Dot.q_ne_zero Sl2Dot.q_sub_inv_ne_zero hq
      a b

end ComparisonTheorems.Sl2Dot
