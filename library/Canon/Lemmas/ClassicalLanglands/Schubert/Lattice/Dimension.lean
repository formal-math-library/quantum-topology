/-
Dimensions of Schubert varieties and of their intersections with semi-infinite orbits.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Schubert
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Affine
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.PolarForm

/-!
# Dimensions in the lattice model

The closure of the orbit of `t^μ` is the closure of an affine space of dimension `⟨2ρ, μ⟩`.  Its
intersections with the semi-infinite orbits are strata with boundaries cut out by one coordinate
each, so the intersection with the orbit of `η` has pure dimension `⟨ρ, μ + η⟩`.

## Main definitions

* `RootPairing.Base.posRootPairing`: the pairing with the sum of the positive roots.

## Main results

* `HopfAlgebra.WeightRep.exists_projDim_schubertUnion`: irreducibility and dimension.
* `HopfAlgebra.WeightRep.exists_topologicalKrullDim_component`: pure dimension of the
  intersections with semi-infinite orbits.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian

universe u

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The pairing with the sum of the positive roots. -/
def posRootPairing : N →ₗ[ℤ] ℤ := P.toLinearMap (∑ᶠ k ∈ {k | b.IsPos k}, P.root k)

variable [Finite ι] [P.IsReduced]

omit [Finite ι] [P.IsReduced] in
/-- The pairing as a sum over the positive roots. -/
theorem posRootPairing_eq_sum [Fintype ι] [DecidablePred b.IsPos] (x : N) :
    b.posRootPairing x = ∑ k ∈ Finset.univ.filter b.IsPos, P.root' k x := by
  rw [posRootPairing, finsum_mem_eq_sum_of_inter_support_eq (t := Finset.univ.filter b.IsPos) _
    (by ext; simp), map_sum, LinearMap.sum_apply]

/-- A simple coroot pairs to `2` with the sum of the positive roots. -/
theorem posRootPairing_coroot {j : ι} (hj : j ∈ b.support) :
    b.posRootPairing (P.coroot j) = 2 := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : P.flip.IsReduced := RootPairing.instFlipIsReduced P
  have h : {k | b.flip.IsPos k} = {k | b.IsPos k} :=
    Set.ext fun k => ⟨fun h => b.flip.flip_isPos h, fun h => b.flip_isPos h⟩
  have := b.flip.root'_finsum_coroot_isPos (j := j) hj
  rw [h] at this
  exact this

/-- A sum of simple coroots pairs to an even natural number. -/
theorem exists_posRootPairing_eq {v : N} (hv : v ∈ b.corootCone) :
    ∃ m : ℕ, b.posRootPairing v = 2 * m ∧ (m = 0 → v = 0) := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨1, by rw [b.posRootPairing_coroot hj]; norm_num, by simp⟩
  | zero => exact ⟨0, by simp, fun _ => rfl⟩
  | add v w _ _ hv hw =>
    obtain ⟨m, hm, hm0⟩ := hv
    obtain ⟨m', hm', hm0'⟩ := hw
    refine ⟨m + m', by rw [map_add, hm, hm']; push_cast; ring, fun h => ?_⟩
    rw [hm0 (by omega), hm0' (by omega), add_zero]

/-- The pairing on the saturation of `μ` is bounded below by that of `-μ`. -/
theorem neg_le_posRootPairing {μ x : N} (hx : x ∈ b.saturation μ) :
    -b.posRootPairing μ ≤ b.posRootPairing x := by
  classical
  have := Fintype.ofFinite ι
  let := P.indexNeg
  obtain ⟨w, hw, hneg⟩ := b.exists_neg_coroot_apply_mem_corootCone
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
  set S := Finset.univ.filter b.IsPos with hS
  have hnp : ∀ i ∈ S, ¬ b.IsPos (σ i) := by
    intro i hi hp
    have h1 := b.coroot_mem_corootCone_of_isPos hp
    have h2 := hneg _ (b.coroot_mem_corootCone_of_isPos (Finset.mem_filter.1 hi).2)
    rw [← (hσ i).1] at h2
    exact P.flip.ne_zero _ (b.eq_zero_of_mem_corootCone h1 h2)
  have himg : S.image (fun i => -σ i) = S := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (le_of_eq ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (IsPos.neg_iff_not b _).2 (hnp i hi)⟩
    · exact (Finset.card_image_of_injective _ fun i j h => σ.injective (neg_injective h)).symm
  have key : b.posRootPairing (w x) = -b.posRootPairing x := by
    rw [posRootPairing_eq_sum, posRootPairing_eq_sum, ← hS, ← Finset.sum_neg_distrib]
    conv_lhs => rw [← himg]
    rw [Finset.sum_image fun i _ j _ h => σ.injective (neg_injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hσ i).2 x, indexNeg_neg, root', root', root_reflectionPerm, reflection_apply_self,
      map_neg, LinearMap.neg_apply]
  obtain ⟨m, hm, -⟩ := b.exists_posRootPairing_eq (hx w hw)
  rw [map_sub, key] at hm
  omega

end RootPairing.Base

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- A series with coefficients in the degrees from `0` below `m` is a finite sum of monomials. -/
theorem sum_single_coeff {m : ℕ} {r : LaurentSeries k}
    (h : ∀ j : ℤ, r.coeff j ≠ 0 → 0 ≤ j ∧ j < m) :
    ∑ j : Fin m, HahnSeries.single ((j : ℕ) : ℤ) (r.coeff ((j : ℕ) : ℤ)) = r := by
  classical
  ext q
  rw [HahnSeries.coeff_sum]
  by_cases hq : r.coeff q = 0
  · rw [hq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [HahnSeries.coeff_single]
    split_ifs with hj
    · rw [← hj, hq]
    · rfl
  · obtain ⟨h0, hm⟩ := h q hq
    rw [Finset.sum_eq_single (⟨q.toNat, by omega⟩ : Fin m) (fun j _ hj => ?_) (by simp)]
    · have he : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg h0
      simp [he]
    · refine HahnSeries.coeff_single_of_ne fun he => hj (Fin.ext ?_)
      change (j : ℕ) = q.toNat
      omega

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- A product of root points of one root. -/
theorem prod_map_x {α : Type*} (i : ι) (f : α → LaurentSeries k) (l : List α) :
    (l.map fun j => D.x i (f j)).prod = D.x i (l.map f).sum := by
  induction l with
  | nil => simp [D.x_zero]
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, D.x_add]

/-- The union of the orbits below `μ` is stable under the Weyl group on translations. -/
theorem tpow_apply_mem_schubertUnion {μ η : Y}
    (hη : D.tpow (ofAdd η) ∈ D.schubertUnion b μ) {w : Y ≃ₗ[ℤ] Y} (hw : w ∈ b.coweightWeyl) :
    D.tpow (ofAdd (w η)) ∈ D.schubertUnion b μ := by
  have step : ∀ (j : ι) (x : Y), D.tpow (ofAdd x) ∈ D.schubertUnion b μ →
      D.tpow (ofAdd (D.P.coreflection j x)) ∈ D.schubertUnion b μ := by
    intro j x hx
    have hind : ∀ g ∈ D.schubertUnion b μ, ∀ c ∈ (ArcGroup.toLoopGroup k H k).range,
        g * c ∈ D.schubertUnion b μ := fun g ⟨ν, hν, hle, hg⟩ c hc =>
      ⟨ν, hν, hle, D.mul_mem_arcCell hg hc⟩
    have h := hind _ (D.mul_mem_schubertUnion b (D.w_mem_range j) hx) _
      (inv_mem (D.w_mem_range j))
    rwa [D.w_tpow, mul_inv_cancel_right] at h
  induction hw using Subgroup.closure_induction'' generalizing η with
  | one => exact hη
  | mul u v _ _ hu hv => exact hu (hv hη)
  | mem w h => obtain ⟨j, -, rfl⟩ := h; exact step j η hη
  | inv_mem w h =>
    obtain ⟨j, -, rfl⟩ := h
    have : (D.P.coreflection j)⁻¹ = D.P.coreflection j := inv_eq_of_mul_eq_one_right
      (LinearEquiv.ext fun x => D.P.coreflection_same j x)
    rw [this]
    exact step j η hη

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

include V in
/-- The translations in the closure of the orbit of `μ` are in its saturation. -/
theorem mem_saturation_of_tpow_mem (hsurj : Function.Surjective D.torus) {μ η : Y}
    (hμ : b.IsDominantCoweight μ) (hη : D.tpow (ofAdd η) ∈ D.schubertUnion b μ) :
    η ∈ b.saturation μ := by
  intro w hw
  obtain ⟨-, -, hle, -, -⟩ := V.exists_closure_points_unipotentCell b hsurj hμ
  obtain ⟨ζ, hζ, h⟩ := hle (D.tpow_apply_mem_schubertUnion b hη hw)
  rwa [D.semiOrbit_unique b hsurj (y := ζ) (z := w η) h
    ⟨1, one_mem _, 1, one_mem _, by simp⟩] at hζ

/-- The points of the closure of the orbit of `μ` form an irreducible set of dimension
`⟨2ρ, μ⟩`. -/
theorem exists_projDim_schubertUnion (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) :
    ∃ N₀ : ℕ, ∀ N d : ℕ, N₀ ≤ N → (d : ℤ) = n * N + V.degree (D.tpow (ofAdd μ)) →
      ∀ [Nonempty (Fin d → Fin n × Fin (2 * N))],
        IsClosed (V.points N d (D.schubertUnion b μ)) ∧
        IsIrreducible (V.points N d (D.schubertUnion b μ)) ∧
        (AffineVariety.projDim (V.points N d (D.schubertUnion b μ)) : ℤ) =
          b.posRootPairing μ := by
  classical
  obtain ⟨N₀, hband, -, -, hcl⟩ := V.exists_closure_points_unipotentCell b hsurj hμ
  have := Fintype.ofFinite ι
  refine ⟨N₀, fun N d hN hd _ => ?_⟩
  set e := V.degree (D.tpow (ofAdd μ))
  let m : ι → ℕ := fun i => if b.IsPos i then (D.P.root' i μ).toNat else 0
  set L : List ι := (Finset.univ.filter b.IsPos).toList with hL
  have hLmem : ∀ i, i ∈ L ↔ b.IsPos i := fun i => by simp [hL]
  have hLnd : L.Nodup := Finset.nodup_toList _
  let T := Σ i : ι, Fin (m i)
  let Q : List (ι × ℤ × T) :=
    L.flatMap fun i => (List.finRange (m i)).map fun j : Fin (m i) => (i, ((j : ℕ) : ℤ), ⟨i, j⟩)
  let ser : (T → k) → ι → LaurentSeries k := fun a i =>
    ∑ j : Fin (m i), HahnSeries.single ((j : ℕ) : ℤ) (a ⟨i, j⟩)
  have hprod : ∀ a, rootProd D Q a = (L.map fun i => D.x i (ser a i)).prod := by
    intro a
    have : ∀ l : List ι, rootProd D (l.flatMap fun i =>
        (List.finRange (m i)).map fun j : Fin (m i) => (i, ((j : ℕ) : ℤ), (⟨i, j⟩ : T))) a =
          (l.map fun i => D.x i (ser a i)).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.flatMap_cons, rootProd, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, ← ih, List.map_map]
        congr 1
        simp only [ser, Fin.sum_univ_def]
        exact D.prod_map_x i (fun j : Fin (m i) => HahnSeries.single ((j : ℕ) : ℤ) (a ⟨i, j⟩)) _
    exact this L
  have hu : ∀ a, rootProd D Q a ∈ D.unipotentGE b 0 := by
    intro a
    rw [hprod]
    refine list_prod_mem fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    refine D.x_mem_unipotentGE b ((hLmem i).1 hi) ?_
    rw [map_zero]
    exact sum_mem fun j _ => degreeGE_anti (by omega) (single_mem_degreeGE _ _)
  have hser : ∀ a, ∀ i ∈ L, ∀ j, D.P.root' i μ ≤ j → (ser a i).coeff j = 0 := by
    intro a i hi j hj
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun q _ => HahnSeries.coeff_single_of_ne fun he => ?_
    have h1 : m i = (D.P.root' i μ).toNat := if_pos ((hLmem i).1 hi)
    have := q.isLt
    omega
  have hmem : ∀ a, rootProd D Q a * D.tpow (ofAdd μ) ∈ D.unipotentCell b μ := fun a =>
    ⟨_, hu a, 1, one_mem _, (mul_one _).symm⟩
  have hUband : ∀ g ∈ D.unipotentCell b μ, g ∈ V.band N₀ e := fun g hg =>
    hband ⟨μ, hμ, by simp, D.unipotentCell_subset_arcCell b μ hg⟩
  -- the coordinates of the points are polynomials in the parameters
  have hUN := fun a => (hUband _ (hmem a)).1.mono hN
  have hcard : (outside N (V.exps μ)).card = d := by
    have hb := V.exps_bound_of_inBand b (D.unipotentGE_le_loopUnipotent b 0 (hu 0)) (hUN 0)
    have h := card_outside hb
    simp only [e, degree_tpow] at hd
    omega
  obtain ⟨M, -, hM⟩ := V.exists_isPolyFamily_rootProd Q
  choose p hp using hM.2
  let Φ : (Fin d → Fin n × Fin (2 * N)) → MvPolynomial T k := fun J =>
    ((Matrix.of fun r q : Fin n × Fin (2 * N) =>
      p r.1 q.1 (((r.2 : ℤ) - N) - ((q.2 : ℤ) - N))).submatrix (V.baseCoord hcard) J).det
  have hΦ : ∀ a J, MvPolynomial.eval a (Φ J) =
      minors (V.presentation (rootProd D Q a) hcard) J := by
    intro a J
    rw [RingHom.map_det, minors]
    congr 1
    ext r q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply,
      presentation, windowMatrix, id]
    exact (hp _ _ _ a).symm
  have hone : Φ (V.baseCoord hcard) = 1 := MvPolynomial.funext fun a => by
    rw [hΦ, V.minors_presentation_baseCoord b (D.unipotentGE_le_loopUnipotent b 0 (hu a)) hcard,
      map_one]
  have hpt : ∀ a, V.point N d (rootProd D Q a * D.tpow (ofAdd μ)) =
      Projectivization.mk k (fun J => MvPolynomial.eval a (Φ J))
        (AffineVariety.polynomialMap_ne_zero hone a) := by
    intro a
    rw [point, pluckerPoint_eq (V.presents_lattice b
      (D.unipotentGE_le_loopUnipotent b 0 (hu a)) (hUN a) hcard)]
    simp only [hΦ]
  have hrange : V.point N d '' D.unipotentCell b μ = Set.range fun a : T → k =>
      Projectivization.mk k (fun J => MvPolynomial.eval a (Φ J))
        (AffineVariety.polynomialMap_ne_zero hone a) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨g, ⟨u, hu', c, hc, rfl⟩, rfl⟩
      obtain ⟨r, hr, h, hh, rfl⟩ := D.exists_polarForm b hLnd hLmem (ν := 0) (μ := μ)
        (fun i hi => by rw [map_zero]; exact b.root'_nonneg_of_isPos hμ hi) hu'
      refine ⟨fun q => (r q.1).coeff ((q.2 : ℕ) : ℤ), ?_⟩
      dsimp only
      rw [← hpt, hprod]
      have hre : ∀ i ∈ L, ser (fun q => (r q.1).coeff ((q.2 : ℕ) : ℤ)) i = r i := fun i hi =>
        LaurentSeries.sum_single_coeff (m := m i) fun j hj => by
          have h1 := hr i hi j hj
          rw [map_zero] at h1
          have h2 : m i = (D.P.root' i μ).toNat := if_pos ((hLmem i).1 hi)
          omega
      rw [List.map_congr_left (fun i hi => by rw [hre i hi]), point, point]
      refine congrArg (fun Λ => pluckerPoint d (bandWindow N Λ)) (V.lattice_eq_iff.2 ?_)
      have h3 := D.tpow_unipotentGE b μ hh
      convert mul_mem h3 hc using 1
      group
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, hmem a, hpt a⟩
  have hinj : Function.Injective fun (a : T → k) J => MvPolynomial.eval a (Φ J) := by
    intro a a' he
    have he' : V.point N d (rootProd D Q a * D.tpow (ofAdd μ)) =
        V.point N d (rootProd D Q a' * D.tpow (ofAdd μ)) := by
      simp only [hpt, show (fun J => MvPolynomial.eval a (Φ J)) =
        fun J => MvPolynomial.eval a' (Φ J) from he]
    have hlat := V.point_inj b hN hd (hUband _ (hmem a)) (hUband _ (hmem a')) he'
    have h := D.polarForm_unique b hLnd (fun i hi => (hLmem i).1 hi) (hser a) (hser a')
      (by rw [← hprod, ← hprod]; exact V.lattice_eq_iff.1 hlat)
    funext ⟨i, j⟩
    have hi : i ∈ L := (hLmem i).2 (by_contra fun hne => absurd j.isLt (by simp [m, hne]))
    have hc : ∀ c : T → k, (ser c i).coeff ((j : ℕ) : ℤ) = c ⟨i, j⟩ := fun c => by
      rw [HahnSeries.coeff_sum, Finset.sum_eq_single j (fun q _ hq => ?_) (by simp)]
      · simp
      · exact HahnSeries.coeff_single_of_ne fun hh => hq (Fin.ext (by exact_mod_cast hh.symm))
    rw [← hc a, ← hc a', h i hi]
  have hclos := hcl N d hN hd
  rw [hrange] at hclos
  refine ⟨hclos ▸ isClosed_closure, hclos ▸ AffineVariety.isIrreducible_closure_range_mk hone, ?_⟩
  rw [← hclos, AffineVariety.projDim_closure_range_mk hone hinj, Nat.card_sigma,
    b.posRootPairing_eq_sum, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_fin]
  simp only [m]
  split_ifs with hi
  · exact Int.toNat_of_nonneg (b.root'_nonneg_of_isPos hμ hi)
  · rfl

/-- The orbit of `μ` has dimension `⟨2ρ, μ⟩`. -/
theorem exists_topologicalKrullDim_arcCell (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) :
    ∃ N₀ m : ℕ, (m : ℤ) = b.posRootPairing μ ∧ ∀ N d : ℕ, N₀ ≤ N →
      (d : ℤ) = n * N + V.degree (D.tpow (ofAdd μ)) →
        ∀ [Nonempty (Fin d → Fin n × Fin (2 * N))],
          topologicalKrullDim ↥(V.points N d (D.arcCell μ)) = m := by
  classical
  obtain ⟨N₀, h₀⟩ := V.exists_projDim_schubertUnion b hsurj hμ
  obtain ⟨N₁, hband, -, -, -⟩ := V.exists_closure_points_unipotentCell b hsurj hμ
  set e := V.degree (D.tpow (ofAdd μ))
  obtain ⟨Z, hZ, hdiff⟩ := V.arcCell_eq_diff b hsurj hμ
  obtain ⟨N₂, e₂, hm₂, hc₂⟩ := hZ.2 N₁ e
  have hnn : 0 ≤ b.posRootPairing μ := by
    have := Fintype.ofFinite ι
    rw [b.posRootPairing_eq_sum]
    exact Finset.sum_nonneg fun i hi => b.root'_nonneg_of_isPos hμ (Finset.mem_filter.1 hi).2
  refine ⟨N₀ + N₁ + N₂, (b.posRootPairing μ).toNat, Int.toNat_of_nonneg hnn,
    fun N d hN hd _ => ?_⟩
  obtain ⟨hSc, hSi, hSd⟩ := h₀ N d (by omega) hd
  have hWc : IsClosed (V.points N d (Z ∩ V.band N₁ e)) := by
    rcases (Z ∩ V.band N₁ e).eq_empty_or_nonempty with h | ⟨g, hg⟩
    · simp [points, h]
    · have he : e₂ = e := (hm₂ g hg).2.symm.trans hg.2.2
      exact hc₂ N d (by omega) (he ▸ hd)
  have heq : V.points N d (D.arcCell μ) =
      V.points N d (D.schubertUnion b μ) ∩ (V.points N d (Z ∩ V.band N₁ e))ᶜ := by
    ext q
    simp only [points_eq_image, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [hdiff] at hg
      refine ⟨⟨g, hg.1, rfl⟩, fun ⟨z, hz, hzq⟩ => hg.2 ?_⟩
      exact hZ.mem_of_lattice_eq V hz.1
        (V.point_inj b (show N₁ ≤ N by omega) hd hz.2 (hband hg.1) hzq)
    · rintro ⟨⟨g, hg, rfl⟩, hne⟩
      exact ⟨g, hdiff ▸ ⟨hg, fun hgZ => hne ⟨g, ⟨hgZ, hband hg⟩, rfl⟩⟩, rfl⟩
  have hne : (V.points N d (D.arcCell μ)).Nonempty :=
    ⟨_, V.point_mem_points (D.tpow_mem_arcCell μ)⟩
  rw [heq] at hne ⊢
  rw [AffineVariety.topologicalKrullDim_inter_eq_projDim hSc hSi hWc.isOpen_compl hne, ← hSd,
    Int.toNat_natCast]

/-- Every component of the intersection of the orbit of `η` with the closure of the orbit of `μ`
has dimension `⟨ρ, η + μ⟩`. -/
theorem exists_topologicalKrullDim_component (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) :
    ∃ N₀ : ℕ, ∀ N d : ℕ, N₀ ≤ N → (d : ℤ) = n * N + V.degree (D.tpow (ofAdd μ)) →
      ∀ [Nonempty (Fin d → Fin n × Fin (2 * N))], ∀ η, D.tpow (ofAdd η) ∈ D.schubertUnion b μ →
        ∃ m : ℕ, (2 * m : ℤ) = b.posRootPairing (η + μ) ∧
          ∀ C ∈ irreducibleComponents
              ↥(V.points N d (D.semiOrbit b η ∩ D.schubertUnion b μ)),
            topologicalKrullDim ↥C = m := by
  classical
  obtain ⟨N₀, h₀⟩ := V.exists_projDim_schubertUnion b hsurj hμ
  obtain ⟨N₁, hband, hleμ, -, -⟩ := V.exists_closure_points_unipotentCell b hsurj hμ
  set e := V.degree (D.tpow (ofAdd μ))
  have hsat : ∀ η, D.tpow (ofAdd η) ∈ D.schubertUnion b μ → η ∈ b.saturation μ :=
    fun η hη => V.mem_saturation_of_tpow_mem b hsurj hμ hη
  have hfin : {η | D.tpow (ofAdd η) ∈ D.schubertUnion b μ}.Finite :=
    (b.finite_saturation μ).subset hsat
  let J := {η // D.tpow (ofAdd η) ∈ D.schubertUnion b μ}
  have : Finite J := hfin.to_subtype
  have := Fintype.ofFinite J
  choose N₂ e₂ hm₂ hc₂ using fun η : J => (V.isIndClosed_semiOrbitLE b hsurj η.1).2 N₁ e
  refine ⟨N₀ + N₁ + ∑ η : J, N₂ η, fun N d hN hd _ η₀ hη₀ => ?_⟩
  have hN₂ : ∀ η : J, N₂ η ≤ N := fun η =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ η)).trans (by omega)
  obtain ⟨hSc, hSi, hSd⟩ := h₀ N d (by omega) hd
  set S := V.points N d (D.schubertUnion b μ)
  let st : J → Set (Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k)) := fun η =>
    V.points N d (D.semiOrbit b η.1 ∩ D.schubertUnion b μ)
  -- a point of the stratum of `η` and of that of `ζ` only if they are equal
  have horb : ∀ {g g' : LoopGroup k H k} {ζ : Y}, g ∈ D.schubertUnion b μ →
      g' ∈ V.band N₁ e → V.point N d g = V.point N d g' → g ∈ D.semiOrbit b ζ →
      g' ∈ D.semiOrbit b ζ := by
    intro g g' ζ hg hg' he hgζ
    simpa using D.mul_mem_semiOrbit b hgζ
      (V.lattice_eq_iff.1 (V.point_inj b (show N₁ ≤ N by omega) hd (hband hg) hg' he))
  have hU : ⋃ η, st η = S := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun η => ?_) ?_
    · exact Set.image_mono (Set.image_mono Set.inter_subset_right)
    · intro q hq
      simp only [S, points_eq_image] at hq
      obtain ⟨g, hg, rfl⟩ := hq
      obtain ⟨u, hu, η, h, hgη⟩ := D.exists_loopUnipotent_mul b g
      have hgη' : g ∈ D.semiOrbit b η := ⟨u, hu, _, ⟨h, rfl⟩, hgη⟩
      exact Set.mem_iUnion.2 ⟨⟨η, V.tpow_mem_schubertUnion b hsurj hμ hgη' hg⟩,
        V.point_mem_points ⟨hgη', hg⟩⟩
  have hdisj : Pairwise fun a c => Disjoint (st a) (st c) := by
    intro a c hac
    rw [Set.disjoint_left]
    intro q hqa hqc
    simp only [st, points_eq_image] at hqa hqc
    obtain ⟨g, hg, rfl⟩ := hqa
    obtain ⟨g', hg', he⟩ := hqc
    exact hac (Subtype.ext (D.semiOrbit_unique b hsurj hg.1
      (horb hg'.2 (hband hg.2) he hg'.1)))
  let depth : J → ℕ := fun η => (b.posRootPairing (μ - η.1) / 2).toNat
  have hdep : ∀ η : J, (2 * depth η : ℤ) = b.posRootPairing μ - b.posRootPairing η.1 := by
    intro η
    obtain ⟨m, hm, -⟩ := b.exists_posRootPairing_eq
      (b.sub_mem_corootCone_of_mem_saturation (hsat η.1 η.2))
    simp only [depth]
    rw [map_sub] at hm ⊢
    omega
  have hdepth : ∀ η : J, depth η ≤ AffineVariety.projDim (⋃ η, st η) := by
    intro η
    have h1 := b.neg_le_posRootPairing (hsat η.1 η.2)
    have h2 := hdep η
    rw [hU]
    omega
  have hcard : ∀ η : J, (∀ l, -(N : ℤ) ≤ V.exps η.1 l ∧ V.exps η.1 l ≤ N) ∧
      (outside N (V.exps η.1)).card = d := by
    intro η
    have hb := V.exps_bound_of_inBand b (one_mem _) (y := η.1) (N := N)
      (by rw [one_mul]; exact (hband η.2).1.mono (by omega))
    have h := card_outside hb
    have h2 := (hband η.2).2
    rw [degree_tpow] at h2
    exact ⟨hb, by omega⟩
  -- the closure of a stratum meets the strata below it
  have hclose : ∀ η : J, ∀ q ∈ closure (st η), ∃ ζ : J, η.1 - ζ.1 ∈ b.corootCone ∧ q ∈ st ζ := by
    intro η q hq
    have hq1 : q ∈ S := closure_minimal (Set.image_mono (Set.image_mono Set.inter_subset_right))
      hSc hq
    have hq2 : q ∈ V.points N d (D.semiOrbitLE b η.1 ∩ V.band N₁ e) := by
      refine closure_minimal ?_ ?_ hq
      · refine Set.image_mono (Set.image_mono fun g hg => ?_)
        exact ⟨⟨η.1, by simp, hg.1⟩, hband hg.2⟩
      · have he : e₂ η = e := (hm₂ η (D.tpow (ofAdd η.1)) ⟨⟨η.1, by simp, 1, one_mem _, 1,
          one_mem _, by simp⟩, hband η.2⟩).2.symm.trans (hband η.2).2
        exact hc₂ η N d (hN₂ η) (he ▸ hd)
    rw [← hU] at hq1
    obtain ⟨ζ, hqζ⟩ := Set.mem_iUnion.1 hq1
    refine ⟨ζ, ?_, hqζ⟩
    simp only [st, points_eq_image] at hqζ hq2
    obtain ⟨g, hg, rfl⟩ := hqζ
    obtain ⟨g', ⟨⟨ξ, hξ, hg'ξ⟩, hg'b⟩, he⟩ := hq2
    rwa [← D.semiOrbit_unique b hsurj hg'ξ (horb hg.2 hg'b he.symm hg.1)]
  have hbdry : ∀ η, closure (st η) \ st η ⊆ ⋃ (ζ) (_ : depth η < depth ζ), st ζ := by
    rintro η q ⟨hq, hne⟩
    obtain ⟨ζ, hle, hqζ⟩ := hclose η q hq
    refine Set.mem_iUnion₂.2 ⟨ζ, ?_, hqζ⟩
    obtain ⟨m, hm, hm0⟩ := b.exists_posRootPairing_eq hle
    have hm1 : m ≠ 0 := fun h => hne (by rwa [Subtype.ext (sub_eq_zero.1 (hm0 h))])
    rw [map_sub] at hm
    have h1 := hdep η
    have h2 := hdep ζ
    omega
  have hform : ∀ η, ∃ (e : ℕ) (f : MvPolynomial (Fin d → Fin n × Fin (2 * N)) k),
      0 < e ∧ f.IsHomogeneous e ∧
        ∀ q ∈ closure (st η), (q ∈ AffineVariety.formZeros f ↔ q ∉ st η) := by
    intro η
    obtain ⟨hb, hc⟩ := hcard η
    refine ⟨1, MvPolynomial.X (V.baseCoord hc), one_pos, MvPolynomial.isHomogeneous_X k _,
      fun q hq => ?_⟩
    simp only [AffineVariety.formZeros, Set.mem_ofPred_eq, MvPolynomial.eval_X]
    obtain ⟨ζ, hle, hqζ⟩ := hclose η q hq
    obtain ⟨g, hg, rfl⟩ : q ∈ V.point N d '' (D.semiOrbit b ζ.1 ∩ D.schubertUnion b μ) := by
      rw [← points_eq_image]; exact hqζ
    obtain ⟨u, hu, hlat⟩ := V.exists_lattice_eq_of_mem_semiOrbit b hg.1
    obtain ⟨hbζ, hcζ⟩ := hcard ζ
    obtain ⟨a, ha⟩ := exists_rep_pluckerPoint (V.presents_lattice b hu
      (hlat ▸ (hband hg.2).1.mono (show N₁ ≤ N by omega)) hcζ)
    have hrep : (V.point N d g).rep (V.baseCoord hc) =
        (a : k) * minors (V.presentation u hcζ) (V.baseCoord hc) := by
      rw [point, hlat, ha]; rfl
    rw [hrep]
    constructor
    · intro h0 hmem
      have : ζ = η := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) hqζ hmem
      subst this
      rw [V.minors_presentation_baseCoord b hu hc, mul_one] at h0
      exact a.ne_zero h0
    · intro hne
      by_contra h0
      refine hne ?_
      have h1 := (V.exists_perm_of_minors_ne_zero b hu hcζ (right_ne_zero_of_mul h0)).1
      rw [V.coordWeight_baseCoord hbζ hcζ, V.coordWeight_baseCoord hb hc, add_sub_add_right_eq_sub,
        ← map_sub] at h1
      have h2 := V.sub_mem_corootCone_of_traceForm b hsurj (z := ζ.1 - η.1)
        (by rw [← neg_sub]; exact neg_mem (corootCone_le_corootLattice b hle))
        (by rw [two_smul]; exact add_mem h1 h1)
      have h3 : ζ = η := Subtype.ext (sub_eq_zero.1
        (b.eq_zero_of_mem_corootCone h2 (by rwa [neg_sub])))
      rwa [h3] at hqζ
  refine ⟨AffineVariety.projDim S - depth ⟨η₀, hη₀⟩, ?_, fun C hC => ?_⟩
  · have h1 := hdep ⟨η₀, hη₀⟩
    have h2 := hdepth ⟨η₀, hη₀⟩
    rw [hU] at h2
    rw [map_add, Nat.cast_sub h2]
    simp only at h1
    omega
  · have h := AffineVariety.topologicalKrullDim_stratum_component st depth hdisj (hU ▸ hSc)
      (hU ▸ hSi) hdepth hbdry hform ⟨η₀, hη₀⟩ hC
    rwa [hU] at h

end HopfAlgebra.WeightRep
