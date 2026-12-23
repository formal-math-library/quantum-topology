import Canon.Topology.VectorBundle.Constructions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Products of lines in complex projective spaces

The projective space `ℂPᵐ` is the space of lines in the vector space `ℂᵐ⁺¹` of polynomials of
degree at most `m`. The product of polynomials gives maps `ℂPᵐ × ℂPⁿ → ℂPᵐ⁺ⁿ`, compatible with the
inclusions `ℂPᵐ ⊆ ℂPᵐ⁺¹`, and they classify the tensor product of line bundles.

## Main definitions

* `FurtherTheory.ProjectiveSpace.mul`: the product of lines.
-/

open Polynomial
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

/-- The complex projective space `ℂPᵐ`: the lines in `ℂᵐ⁺¹`, the space of polynomials of degree at
most `m`. -/
abbrev ProjectiveSpace (m : ℕ) : Type := ℙ ℂ (Fin (m + 1) → ℂ)

namespace ProjectiveSpace

theorem isOpenQuotientMap (m : ℕ) :
    IsOpenQuotientMap (Projectivization.mk' ℂ (V := Fin (m + 1) → ℂ)) := by
  have hq := isQuotientMap_quotient_mk' (s := projectivizationSetoid ℂ (Fin (m + 1) → ℂ))
  refine IsOpenQuotientMap.iff_isOpenMap_isQuotientMap.2 ⟨fun U hU => ?_, hq⟩
  refine hq.isOpen_preimage.1 ?_
  have h : (Projectivization.mk' ℂ) ⁻¹' ((Projectivization.mk' ℂ) '' U) =
      ⋃ c : ℂˣ, (fun w : {v : Fin (m + 1) → ℂ // v ≠ 0} =>
        (⟨c • w.1, (smul_ne_zero_iff_ne c).2 w.2⟩ : {v : Fin (m + 1) → ℂ // v ≠ 0})) ⁻¹' U := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ v.2 w.2).1 h
      exact ⟨c, by convert hv⟩
    · rintro ⟨c, hc⟩
      exact ⟨_, hc, (Projectivization.mk_eq_mk_iff ℂ _ _ _ w.2).2 ⟨c, rfl⟩⟩
  refine (congrArg IsOpen h).mpr (isOpen_iUnion fun c => hU.preimage ?_)
  exact ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk _

instance (m : ℕ) : CompactSpace (ProjectiveSpace m) := by
  have h : Set.SurjOn (Projectivization.mk' ℂ (V := Fin (m + 1) → ℂ))
      (Subtype.val ⁻¹' Metric.sphere 0 1) Set.univ := by
    rintro x -
    obtain ⟨v, rfl⟩ := (isOpenQuotientMap m).surjective x
    have hv : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.2 v.2
    have hc : ((‖v.1‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hv)
    refine ⟨⟨(‖v.1‖ : ℂ)⁻¹ • v.1, smul_ne_zero hc v.2⟩, ?_, ?_⟩
    · simp [norm_smul, hv]
    · exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨Units.mk0 _ hc, rfl⟩
  have hs : IsCompact (Subtype.val ⁻¹' Metric.sphere (0 : Fin (m + 1) → ℂ) 1 :
      Set {v : Fin (m + 1) → ℂ // v ≠ 0}) := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage_iff (fun v hv => ?_) |>.2
      (isCompact_sphere 0 1)
    exact ⟨⟨v, fun h => by simp [h] at hv⟩, rfl⟩
  exact ⟨(hs.image (isOpenQuotientMap m).continuous).of_isClosed_subset isClosed_univ
    fun x hx => h hx⟩

instance (m : ℕ) : T2Space (ProjectiveSpace m) := by
  refine (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap m)).2 ?_
  have h : {q : {v : Fin (m + 1) → ℂ // v ≠ 0} × {v : Fin (m + 1) → ℂ // v ≠ 0} |
      Projectivization.mk' ℂ q.1 = Projectivization.mk' ℂ q.2} =
      ⋂ (i) (j), {q | q.1.1 i * q.2.1 j = q.1.1 j * q.2.1 i} := by
    ext ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨c, rfl⟩ i j
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
      refine ⟨v j / w j, funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj, h i j]
  have hc (i : Fin (m + 1)) : Continuous fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} => v.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    (((hc i).comp continuous_fst).mul ((hc j).comp continuous_snd))
    (((hc j).comp continuous_fst).mul ((hc i).comp continuous_snd))

theorem toFn_ne_zero {k : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hd : P.natDegree < k) : toFn k P ≠ 0 :=
  fun h => hP ((ofFn_comp_toFn_eq_id_of_natDegree_lt hd).symm.trans
    ((congrArg (ofFn k) h).trans (map_zero _)))

/-- The inclusion `ℂPᵐ → ℂPᵐ⁺¹`: a polynomial of degree at most `m` has degree at most `m + 1`. -/
def inclusion (m : ℕ) : C(ProjectiveSpace m, ProjectiveSpace (m + 1)) where
  toFun := Projectivization.map (toFn (m + 2) ∘ₗ ofFn (m + 1)) ((injective_iff_map_eq_zero _).2
    fun v hv => by
      by_contra h
      refine toFn_ne_zero (k := m + 2) ((map_ne_zero_iff _ (injective_ofFn (m + 1))).2 h) ?_ hv
      exact (ofFn_natDegree_lt (by omega) v).trans (by omega))
  continuous_toFun := by
    refine (isOpenQuotientMap m).isQuotientMap.continuous_iff.2 ?_
    refine (isOpenQuotientMap (m + 1)).continuous.comp (Continuous.subtype_mk ?_ _)
    exact (LinearMap.continuous_of_finiteDimensional _).comp continuous_subtype_val

theorem mul_ne_zero {m n : ℕ} {v : Fin (m + 1) → ℂ} {w : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hw : w ≠ 0) : toFn (m + n + 1) (ofFn (m + 1) v * ofFn (n + 1) w) ≠ 0 := by
  refine toFn_ne_zero (_root_.mul_ne_zero ((map_ne_zero_iff _ (injective_ofFn _)).2 hv)
    ((map_ne_zero_iff _ (injective_ofFn _)).2 hw)) ?_
  have h1 := ofFn_natDegree_lt (n := m + 1) (by omega) v
  have h2 := ofFn_natDegree_lt (n := n + 1) (by omega) w
  exact (natDegree_mul_le).trans_lt (by omega)

/-- The map `ℂPᵐ × ℂPⁿ → ℂPᵐ⁺ⁿ` that classifies the tensor product of line bundles: it sends the
lines through two polynomials to the line through their product.

See more: lurie-elliptic-survey p.4
Convention: `ℂP^∞` is the union of the spaces `ℂPᵐ` of lines of polynomials of degree at most `m`. -/
def mul (m n : ℕ) : C(ProjectiveSpace m × ProjectiveSpace n, ProjectiveSpace (m + n)) where
  toFun p := .mk ℂ (toFn (m + n + 1) (ofFn (m + 1) p.1.rep * ofFn (n + 1) p.2.rep))
    (mul_ne_zero p.1.rep_nonzero p.2.rep_nonzero)
  continuous_toFun := by
    refine ((isOpenQuotientMap m).prodMap (isOpenQuotientMap n)).isQuotientMap.continuous_iff.2 ?_
    have h : Continuous fun p : {v : Fin (m + 1) → ℂ // v ≠ 0} × {w : Fin (n + 1) → ℂ // w ≠ 0} =>
        Projectivization.mk ℂ (toFn (m + n + 1) (ofFn (m + 1) p.1.1 * ofFn (n + 1) p.2.1))
          (mul_ne_zero p.1.2 p.2.2) := by
      refine (isOpenQuotientMap (m + n)).continuous.comp (Continuous.subtype_mk ?_ _)
      have hc (k i : ℕ) : Continuous fun v : Fin k → ℂ => (ofFn k v).coeff i := by
        by_cases h : i < k
        · simpa only [ofFn_coeff_eq_val_of_lt _ h] using continuous_apply (⟨i, h⟩ : Fin k)
        · simpa only [ofFn_coeff_eq_zero_of_ge _ (not_lt.1 h)] using continuous_const
      refine continuous_pi fun k => ?_
      show Continuous fun p : {v : Fin (m + 1) → ℂ // v ≠ 0} × {w : Fin (n + 1) → ℂ // w ≠ 0} =>
        (ofFn (m + 1) p.1.1 * ofFn (n + 1) p.2.1).coeff k
      simp only [coeff_mul]
      exact continuous_finsetSum _ fun x _ =>
        ((hc _ _).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((hc _ _).comp (continuous_subtype_val.comp continuous_snd))
    refine h.congr fun p => ?_
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ p.1.1 p.1.2
    obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ p.2.1 p.2.2
    refine ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨a * b, ?_⟩).symm
    simp only [Prod.map, Projectivization.mk'_eq_mk, ← ha, ← hb, Units.smul_def,
      map_smul, smul_mul_smul_comm, Units.val_mul]

end ProjectiveSpace

end FurtherTheory
