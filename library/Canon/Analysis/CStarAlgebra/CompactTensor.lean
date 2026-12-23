import Canon.Analysis.CStarAlgebra.MinTensorMap
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The compact operators tensor a C*-algebra, and its multipliers

For a Hilbert space `H` and a unital C*-algebra `A`, `K(H) ⊗ A` is the closed subalgebra of
`B(H) ⊗ A` spanned by the `k ⊗ a` with `k` of rank one; it is the minimal tensor product of the
compact operators with `A`, as minimal tensor products are injective and the finite-rank operators
are dense in the compact ones.  Its multiplier algebra is Mathlib's algebra of double centralizers.

## Main definitions

* `CStarMinTensor.compactTensor H A`: the C*-algebra `K(H) ⊗ A`.
* `CStarMinTensor.IsMultiplierExtension φ m m'`: `m'` is the image of the multiplier `m` under
  `id ⊗ φ`.
* `CStarMinTensor.opMultiplier A S`: the multiplier `S ⊗ 1`.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra

universe u

namespace CStarMinTensor

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : Type u) [CStarAlgebra A]

/-- The elementary tensors of a rank-one operator and an element. -/
def rankOneTensors : Set (CStarMinTensor (H →L[ℂ] H) A) :=
  Set.range fun p : (H × H) × A => tmul (rankOne ℂ p.1.1 p.1.2) p.2

theorem star_rankOne (x y : H) : star (rankOne ℂ x y) = rankOne ℂ y x := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

theorem tmul_mul_rankOne (S : H →L[ℂ] H) (x y : H) (a b : A) :
    tmul S a * tmul (rankOne ℂ x y) b = tmul (rankOne ℂ (S x) y) (a * b) := by
  rw [tmul_mul_tmul, ContinuousLinearMap.mul_def, comp_rankOne]

theorem rankOne_mul_tmul (S : H →L[ℂ] H) (x y : H) (a b : A) :
    tmul (rankOne ℂ x y) a * tmul S b =
      tmul (rankOne ℂ x (ContinuousLinearMap.adjoint S y)) (a * b) := by
  rw [tmul_mul_tmul]
  congr 1
  ext z
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- The closed span of the rank-one elementary tensors. -/
def compactSubmodule : Submodule ℂ (CStarMinTensor (H →L[ℂ] H) A) :=
  (Submodule.span ℂ (rankOneTensors H A)).topologicalClosure

theorem isClosed_compactSubmodule :
    IsClosed (compactSubmodule H A : Set (CStarMinTensor (H →L[ℂ] H) A)) :=
  Submodule.isClosed_topologicalClosure _

theorem tmul_rankOne_mem_compactSubmodule (x y : H) (a : A) :
    tmul (rankOne ℂ x y) a ∈ compactSubmodule H A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨((x, y), a), rfl⟩)

/-- A continuous linear map that sends every rank-one tensor into a closed submodule sends the
whole closed span into it. -/
theorem mapsTo_compactSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : CStarMinTensor (H →L[ℂ] H) A →L[ℂ] E) (C : Submodule ℂ E) (hC : IsClosed (C : Set E))
    (h : ∀ x y a, f (tmul (rankOne ℂ x y) a) ∈ C) {z : CStarMinTensor (H →L[ℂ] H) A}
    (hz : z ∈ compactSubmodule H A) : f z ∈ C :=
  Submodule.topologicalClosure_minimal (Submodule.span ℂ (rankOneTensors H A))
    (t := C.comap f.toLinearMap)
    (Submodule.span_le.2 fun _ ⟨p, hp⟩ => hp ▸ h p.1.1 p.1.2 p.2)
    (hC.preimage f.continuous) hz

/-- The closed span of the rank-one elementary tensors is closed under multiplication by elementary
tensors on the left. -/
theorem tmul_mul_mem (S : H →L[ℂ] H) (a : A) {x : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactSubmodule H A) : tmul S a * x ∈ compactSubmodule H A :=
  mapsTo_compactSubmodule H A (ContinuousLinearMap.mul ℂ _ (tmul S a)) _
    (isClosed_compactSubmodule H A)
    (fun u v b => by
      rw [ContinuousLinearMap.mul_apply', tmul_mul_rankOne]
      exact tmul_rankOne_mem_compactSubmodule H A (S u) v (a * b)) hx

/-- The closed span of the rank-one elementary tensors is closed under multiplication by elementary
tensors on the right. -/
theorem mul_tmul_mem (S : H →L[ℂ] H) (a : A) {x : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactSubmodule H A) : x * tmul S a ∈ compactSubmodule H A :=
  mapsTo_compactSubmodule H A
    ((ContinuousLinearMap.mul ℂ (CStarMinTensor (H →L[ℂ] H) A)).flip (tmul S a)) _
    (isClosed_compactSubmodule H A)
    (fun u v b => by
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', rankOne_mul_tmul]
      exact tmul_rankOne_mem_compactSubmodule H A u (ContinuousLinearMap.adjoint S v) (b * a)) hx

theorem mul_mem_compactSubmodule {x y : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactSubmodule H A) (hy : y ∈ compactSubmodule H A) :
    x * y ∈ compactSubmodule H A :=
  mapsTo_compactSubmodule H A
    ((ContinuousLinearMap.mul ℂ (CStarMinTensor (H →L[ℂ] H) A)).flip y) _
    (isClosed_compactSubmodule H A)
    (fun u v b => tmul_mul_mem H A (rankOne ℂ u v) b hy) hx

theorem star_mem_compactSubmodule {x : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactSubmodule H A) : star x ∈ compactSubmodule H A := by
  refine map_mem_closure continuous_star hx fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨⟨u, v⟩, b⟩, rfl⟩ := hz
    refine Submodule.subset_span ⟨((v, u), star b), ?_⟩
    simp only [star_tmul, star_rankOne]
  | zero => simp
  | add z w _ _ hz hw => rw [star_add]; exact add_mem hz hw
  | smul c z _ hz => rw [star_smul]; exact Submodule.smul_mem _ _ hz

/-- The C*-algebra `K(H) ⊗ A`: the closed span in `B(H) ⊗ A` of the `k ⊗ a` with `k` a rank-one
operator.  It is the minimal tensor product of the C*-algebra of all compact operators with `A`, the
completion of their algebraic tensor product for the spatial norm, by `k ⊗ a ↦ k ⊗ a`:
`CStarMinTensor.exists_compactTensor_completion`.  Every such completion is `*`-isomorphic to it:
`CStarMinTensor.exists_compactTensor_equiv`.

See more: bdv-ergodic-coactions-with p.5
Convention: the compact operators are the norm closure of the finite-rank ones, and their minimal tensor product with A is taken inside B(H) ⊗ A, into which it embeds isometrically. -/
def compactTensor : NonUnitalStarSubalgebra ℂ (CStarMinTensor (H →L[ℂ] H) A) where
  __ := compactSubmodule H A
  mul_mem' := mul_mem_compactSubmodule H A
  star_mem' := star_mem_compactSubmodule H A

instance : NonUnitalCStarAlgebra (compactTensor H A) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := isClosed_compactSubmodule H A)

variable {H A}

theorem tmul_rankOne_mem (x y : H) (a : A) :
    tmul (rankOne ℂ x y) a ∈ compactTensor H A :=
  tmul_rankOne_mem_compactSubmodule H A x y a

/-- The element `|x⟩⟨y| ⊗ a` of `K(H) ⊗ A`. -/
def rankOneTmul (x y : H) (a : A) : compactTensor H A :=
  ⟨tmul (rankOne ℂ x y) a, tmul_rankOne_mem x y a⟩

variable {B : Type u} [CStarAlgebra B]

theorem mapRight_mem_compactTensor (φ : A →⋆ₐ[ℂ] B) {x : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactTensor H A) : mapRight (H →L[ℂ] H) φ x ∈ compactTensor H B :=
  mapsTo_compactSubmodule H A
    ⟨(mapRight (H →L[ℂ] H) φ).toAlgHom.toLinearMap, continuous_mapRight _ φ⟩ _
    (isClosed_compactSubmodule H B)
    (fun u v b => (mapRight_tmul _ φ (rankOne ℂ u v) b).symm ▸
      tmul_rankOne_mem_compactSubmodule H B u v (φ b)) hx

/-- The restriction of `id ⊗ φ` to `K(H) ⊗ A`. -/
def mapCompact (φ : A →⋆ₐ[ℂ] B) (x : compactTensor H A) : compactTensor H B :=
  ⟨mapRight _ φ x, mapRight_mem_compactTensor φ x.2⟩

/-- For a unital `*`-homomorphism `φ : A → B`, the multiplier `m'` of `K(H) ⊗ B` is the image of
the multiplier `m` of `K(H) ⊗ A` under the extension of `id ⊗ φ` to multipliers: both actions
commute with `id ⊗ φ`.  This extension is the only `*`-homomorphism of the multiplier algebras that
sends every `k ⊗ a` to `k ⊗ φ(a)`, and it sends `m` to `m'`:
`Checks.MultiplierExtension.exists_starAlgHom_isMultiplierExtension_iff`.

See more: bdv-ergodic-coactions-with p.5
Convention: the extension is given by its defining property, which determines it as id ⊗ φ is nondegenerate for unital φ. -/
def IsMultiplierExtension (φ : A →⋆ₐ[ℂ] B) (m : 𝓜(ℂ, compactTensor H A))
    (m' : 𝓜(ℂ, compactTensor H B)) : Prop :=
  ∀ x, m'.fst (mapCompact φ x) = mapCompact φ (m.fst x) ∧
    m'.snd (mapCompact φ x) = mapCompact φ (m.snd x)

variable (A)

/-- The multiplier `S ⊗ 1` of `K(H) ⊗ A`, acting by multiplication on the left and on the right.

See more: bdv-ergodic-coactions-with p.6 -/
def opMultiplier (S : H →L[ℂ] H) : 𝓜(ℂ, compactTensor H A) where
  fst := ((ContinuousLinearMap.mul ℂ (CStarMinTensor (H →L[ℂ] H) A) (tmul S 1)).comp
      (compactSubmodule H A).subtypeL).codRestrict (compactSubmodule H A)
      (fun x => tmul_mul_mem H A S 1 x.2)
  snd := (((ContinuousLinearMap.mul ℂ (CStarMinTensor (H →L[ℂ] H) A)).flip (tmul S 1)).comp
      (compactSubmodule H A).subtypeL).codRestrict (compactSubmodule H A)
      (fun x => mul_tmul_mem H A S 1 x.2)
  central x y := Subtype.ext (mul_assoc (x : CStarMinTensor (H →L[ℂ] H) A) (tmul S 1) y)

end CStarMinTensor

end
