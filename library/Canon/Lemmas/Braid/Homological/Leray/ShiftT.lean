import Canon.Lemmas.Braid.Homological.Leray.PieceHomology

/-!
# The covering transformation `t` and the inclusions of pieces

The covering transformation `t` of the Lawrence–Krammer cover in ordered coordinates,
`Braid.Leray.OrdCover.shiftT`, exchanges the two points of a pair, and so it carries the piece of
kinds `κ`, `κ'` onto the piece of kinds `κ'`, `κ`.  It is a homeomorphism: its inverse exchanges
the two points back and subtracts `π i` from the logarithm of their difference.  Hence a class
of a piece dies in a larger piece exactly when its image under `t` dies in the image of the
larger piece.

## Main definitions and results

* `SingularHomology.subspaceHomologyMap_leftInverse`,
  `SingularHomology.subspaceHomologyMap_injective_of_leftInverse`: a continuous map with a
  continuous left inverse on a subspace induces an injective map on the homology of the
  subspace.
* `Braid.Leray.OrdCover.shiftTInv`: the inverse of the covering transformation `t`.
* `Braid.Leray.shiftT_mem_piece_iff`: `t` exchanges the kinds of a piece.
* `Braid.Leray.incl_eq_zero_iff_shiftT`: a class of a piece dies in a larger piece exactly when
  its image under `t` dies in the image of the larger piece.
-/

universe w v t

namespace SingularHomology

variable {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- If the continuous map `g` undoes the continuous map `f` on the subspace `S`, then the map
induced by `g` undoes the map induced by `f` on the homology of `S`. -/
theorem subspaceHomologyMap_leftInverse {f : C(X, X')} {g : C(X', X)} {S : Set X} {S' : Set X'}
    (hf : Set.MapsTo f S S') (hg : Set.MapsTo g S' S) (hgf : ∀ x ∈ S, g (f x) = x) (n : ℕ)
    (x : subspaceHomology M S n) :
    subspaceHomologyMap M g hg n (subspaceHomologyMap M f hf n x) = x := by
  rw [subspaceHomologyMap_comp_apply,
    subspaceHomologyMap_congr M (f := g.comp f) (g := ContinuousMap.id X) (hg.comp hf)
      (Set.mapsTo_id S) hgf n, subspaceHomologyMap_id]
  rfl

/-- A continuous map with a continuous left inverse on a subspace induces an injective map on
the homology of the subspace. -/
theorem subspaceHomologyMap_injective_of_leftInverse {f : C(X, X')} {g : C(X', X)} {S : Set X}
    {S' : Set X'} (hf : Set.MapsTo f S S') (hg : Set.MapsTo g S' S)
    (hgf : ∀ x ∈ S, g (f x) = x) (n : ℕ) : Function.Injective (subspaceHomologyMap M f hf n) :=
  Function.LeftInverse.injective (g := subspaceHomologyMap M g hg n)
    (subspaceHomologyMap_leftInverse M hf hg hgf n)

end SingularHomology

namespace Braid

namespace Leray

open Complex SingularHomology

namespace OrdCover

variable {n : ℕ} {p : Fin n → ℝ}

/-- The inverse of the covering transformation `t` in ordered coordinates: it exchanges the two
points and subtracts `π i` from the logarithm of the difference. -/
noncomputable def shiftTInv (z : OrdCover p) : OrdCover p :=
  mk z.snd z.fst z.logProd (z.logDiff - Real.pi * I) z.norm_snd_le z.norm_fst_le
    (by rw [z.exp_logProd]; exact Finset.prod_congr rfl fun j _ => mul_comm _ _)
    (by rw [exp_sub, exp_pi_mul_I, z.exp_logDiff]; ring)

theorem continuous_shiftTInv : Continuous (shiftTInv : OrdCover p → OrdCover p) :=
  continuous_mk continuous_snd continuous_fst continuous_logProd
    (continuous_logDiff.sub continuous_const) _ _ _ _

/-- The inverse of the covering transformation `t` undoes it. -/
theorem shiftTInv_shiftT (z : OrdCover p) : z.shiftT.shiftTInv = z :=
  ext rfl rfl rfl (add_sub_cancel_right _ _)

end OrdCover

variable {n : ℕ} {p : Fin n → ℝ}

/-- The covering transformation `t` exchanges the kinds of a piece. -/
theorem shiftT_mem_piece_iff {κ κ' : Kind} {z : OrdCover p} :
    z.shiftT ∈ piece p κ κ' ↔ z ∈ piece p κ' κ :=
  and_comm

/-- The inverse of the covering transformation `t` exchanges the kinds of a piece. -/
theorem shiftTInv_mem_piece_iff {κ κ' : Kind} {z : OrdCover p} :
    z.shiftTInv ∈ piece p κ κ' ↔ z ∈ piece p κ' κ :=
  and_comm

/-- The covering transformation `t` induces an injective map from the homology of a piece to
the homology of the piece of the exchanged kinds. -/
theorem subspaceHomologyMap_shiftT_injective {κ κ' : Kind}
    (hT : Set.MapsTo (⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ : C(OrdCover p, OrdCover p))
      (piece p κ κ') (piece p κ' κ)) (k : ℕ) :
    Function.Injective (subspaceHomologyMap (ModuleCat.of ℤ ℤ)
      ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ hT k) :=
  subspaceHomologyMap_injective_of_leftInverse (ModuleCat.of ℤ ℤ)
    (g := ⟨OrdCover.shiftTInv, OrdCover.continuous_shiftTInv⟩) hT
    (fun _ hz => shiftTInv_mem_piece_iff.2 hz) (fun z _ => OrdCover.shiftTInv_shiftT z) k

/-- A class of a piece dies in a larger piece exactly when its image under the covering
transformation `t` dies in the image of the larger piece. -/
theorem incl_eq_zero_iff_shiftT {κ₁ κ₁' κ₂ κ₂' : Kind}
    (hsub : piece p κ₁ κ₁' ⊆ piece p κ₂ κ₂') (hsub' : piece p κ₁' κ₁ ⊆ piece p κ₂' κ₂)
    (hT : Set.MapsTo (⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ : C(OrdCover p, OrdCover p))
      (piece p κ₁ κ₁') (piece p κ₁' κ₁)) (k : ℕ)
    (z : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p κ₁ κ₁') k) :
    subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hsub k z = 0 ↔
      subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hsub' k (subspaceHomologyMap (ModuleCat.of ℤ ℤ)
        ⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ hT k z) = 0 := by
  have hT₂ : Set.MapsTo (⟨OrdCover.shiftT, OrdCover.continuous_shiftT⟩ :
      C(OrdCover p, OrdCover p)) (piece p κ₂ κ₂') (piece p κ₂' κ₂) :=
    fun _ hz => shiftT_mem_piece_iff.2 hz
  rw [← subspaceHomologyMap_incl (ModuleCat.of ℤ ℤ) _ hsub hsub' hT hT₂ k z,
    ← (subspaceHomologyMap_shiftT_injective hT₂ k).eq_iff, map_zero]

end Leray

end Braid
