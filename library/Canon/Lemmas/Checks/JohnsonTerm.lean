/-
The terms of the Johnson filtration carry the Johnson homomorphisms.
-/
import Canon.Lemmas.HomologyCylinder.JohnsonExamples

/-!
# The Johnson filtration of the mapping class group

Garoufalidis and Levine (2005), p. 6: the mapping classes of the surface `Σ_{g,1}` that induce the
identity on `π ⧸ Γ_{k+1} π` form a subgroup of the mapping class group, and on this subgroup the
Johnson homomorphism is defined, with values in `Hom(H, Γ_{k+1} π / Γ_{k+2} π)`.

## Main results

* `Checks.JohnsonTerm.exists_johnsonHom`: the subgroup, the homomorphism and its kernel, which is
  the next term.
-/

noncomputable section

open AlgebraicTopology Surface

namespace Checks.JohnsonTerm

variable {g : ℕ}

/-- **The Johnson homomorphism.**  The classes of the homeomorphisms in the `k`-th term form a
normal subgroup of the mapping class group.  On it `φ ↦ ([x] ↦ φ(x) x⁻¹)` is a homomorphism to
`Hom(H, Γ_{k+1} π / Γ_{k+2} π)`, and its kernel is the next term. -/
theorem exists_johnsonHom (S : OneBoundary g) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (G : Subgroup S.MappingClassGroup)
      (τ : G → (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
      G.Normal ∧ (∀ a b c, τ (a * b) c = τ a c + τ b c) ∧
      ∀ φ : S.homeoGroup, (S.mappingClass φ ∈ G ↔ S.InJohnsonTerm k φ) ∧
        ∀ h : S.mappingClass φ ∈ G,
          (∀ x, QuotientGroup.mk ((S.piMap (S.mappingClass φ)).1 x) =
            (τ ⟨S.mappingClass φ, h⟩ (S.homologyClass x)).toMul.1 * QuotientGroup.mk x) ∧
          (τ ⟨S.mappingClass φ, h⟩ = 0 ↔ S.InJohnsonTerm (k + 1) φ) := by
  let a : S.MappingClassGroup →* Monoid.End (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k) :=
    { toFun := fun m => QuotientGroup.map _ _ (S.piMap m).1.toMonoidHom
        (Group.lowerCentralSeries_le_comap _ k)
      map_one' := QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => by
        rw [map_one]
        rfl)
      map_mul' := fun m n => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => by
        rw [map_mul]
        rfl) }
  have hbij := S.bijective_map_lowerCentralQuotient_id
  have hid := S.map_lowerCentralQuotient_id
  have key : ∀ m : a.ker, ∃ τ, S.IsJohnsonPair (MonoidHom.id _) (S.piMap m.1).1.toMonoidHom k τ :=
    fun m => OneBoundary.exists_isJohnsonPair (hbij k).1 (hbij (k + 1))
      ((hid k).trans (MonoidHom.mem_ker.1 m.2).symm)
  choose τ hτ using key
  have hτ' : ∀ m x, (QuotientGroup.mk ((S.piMap m.1).1 x) : _ ⧸ _) =
      (τ m (S.homologyClass x)).toMul.1 * QuotientGroup.mk x := fun m x => by
    have := hτ m x
    rw [hid] at this
    exact this.symm
  refine ⟨a.ker, τ, inferInstance, fun m n c => ?_, fun φ => ⟨Iff.rfl, fun h =>
    ⟨hτ' ⟨_, h⟩, ?_⟩⟩⟩
  · obtain ⟨x, rfl⟩ := S.homologyClass_surjective c
    have hp := (hτ m).map_lowerCentralPiece hk (τ n (S.homologyClass x)).toMul
    rw [hid] at hp
    have e : (QuotientGroup.mk ((S.piMap (m * n).1).1 x) : _ ⧸ _) =
        (τ n (S.homologyClass x)).toMul.1 *
          ((τ m (S.homologyClass x)).toMul.1 * QuotientGroup.mk x) := by
      rw [← hτ' m x, Subgroup.coe_mul, map_mul]
      exact (congrArg _ (hτ' n x)).trans ((map_mul _ _ _).trans (congrArg (· * _) hp))
    refine Additive.toMul.injective (Subtype.ext (mul_right_cancel
      ((hτ' (m * n) x).symm.trans (e.trans ?_))))
    rw [toMul_add, Subgroup.coe_mul, ← mul_assoc]
    exact congrArg (· * _) (Subgroup.mem_center_iff.1
      (Group.lowerCentralPiece_le_center k (τ m (S.homologyClass x)).toMul.2) _)
  · exact ((hτ ⟨S.mappingClass φ, h⟩).eq_zero_iff (hbij (k + 1)).1).trans
      (by rw [hid (k + 1)]; exact eq_comm)

end Checks.JohnsonTerm

end
