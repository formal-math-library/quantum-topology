import Canon.Lemmas.Braid.Basic
import Canon.Other.Proofs.Braid.Basic

/-!
# The two presentations of the braid group

`Braid.BraidGroup n` and `Canon.BraidGroup n` are presented by the same generators and relations,
so they are isomorphic by an isomorphism that keeps the Artin generators.

## Main definitions

* `Bridge.Braid.groupEquiv`: the isomorphism.
-/

namespace Bridge.Braid

variable {n : ℕ}

/-- The homomorphism that keeps the Artin generators. -/
private def toOther (n : ℕ) : _root_.Braid.BraidGroup n →* Canon.BraidGroup n :=
  _root_.Braid.BraidGroup.lift Canon.BraidGroup.σ (fun _ _ h => Canon.BraidGroup.σ_comm h)
    fun _ _ h => Canon.BraidGroup.σ_braid h

/-- The homomorphism back that keeps the Artin generators. -/
private def ofOther (n : ℕ) : Canon.BraidGroup n →* _root_.Braid.BraidGroup n :=
  Canon.BraidGroup.lift _root_.Braid.BraidGroup.σ
    (fun _ _ h => _root_.Braid.BraidGroup.σ_comm h)
    fun _ _ h => _root_.Braid.BraidGroup.σ_braid h

private theorem toOther_σ (i : Fin (n - 1)) :
    toOther n (_root_.Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i :=
  _root_.Braid.BraidGroup.lift_σ _ _ _ i

private theorem ofOther_σ (i : Fin (n - 1)) :
    ofOther n (Canon.BraidGroup.σ i) = _root_.Braid.BraidGroup.σ i :=
  Canon.BraidGroup.lift_σ _ _ _ i

/-- The isomorphism between the two braid groups that keeps the Artin generators. -/
def groupEquiv (n : ℕ) : _root_.Braid.BraidGroup n ≃* Canon.BraidGroup n :=
  MonoidHom.toMulEquiv (toOther n) (ofOther n)
    (PresentedGroup.ext fun i => (congrArg (ofOther n) (toOther_σ i)).trans (ofOther_σ i))
    (Canon.BraidGroup.hom_ext fun i =>
      (congrArg (toOther n) (ofOther_σ i)).trans (toOther_σ i))

/-- The isomorphism sends a generator to the generator with the same index. -/
@[simp]
theorem groupEquiv_σ (i : Fin (n - 1)) :
    groupEquiv n (_root_.Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i :=
  toOther_σ i

/-- The inverse isomorphism sends a generator to the generator with the same index. -/
@[simp]
theorem groupEquiv_symm_σ (i : Fin (n - 1)) :
    (groupEquiv n).symm (Canon.BraidGroup.σ i) = _root_.Braid.BraidGroup.σ i :=
  (MulEquiv.symm_apply_eq _).2 (groupEquiv_σ i).symm

end Bridge.Braid
