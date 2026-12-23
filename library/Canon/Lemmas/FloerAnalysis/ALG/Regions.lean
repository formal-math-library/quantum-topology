/-
Subquotient complexes of the full knot complex cut out by finite sets of basis elements.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Blocks of a differential on the full knot complex

Let `D` be an endomorphism of the span of the basis elements `[x, a]` of `CFK^∞`.  Two sets `P`,
`Q` of basis elements give the block `KnotFloer.projection D P Q`.  When `D` squares to zero and
the only basis elements through which `D` passes from one union of sets to itself lie in it, the
block of the union is the mapping cone of the block between its two parts.

## Main results

* `FloerAnalysis.sum_projection_apply`: the coefficients of a composite of two blocks.
* `FloerAnalysis.finrank_homology_union_add`: `dim H(S ∪ Q) + 2 rank δ = dim H(S) + dim H(Q)`.
* `FloerAnalysis.finrank_range_add_le`: the connecting maps of three consecutive parts compose to
  zero, so that their ranks add up to at most the dimension of the homology of the middle part.
* `FloerAnalysis.finrank_homology_image_eq`: a translation of basis elements that commutes with `D`
  keeps the dimension of the homology.
-/

namespace FloerAnalysis

open HeegaardFloer KnotFloer Finsupp

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
  {P Q R S : Set (G × ℤ)}

/-- A block on a basis element. -/
theorem projection_single_apply (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (p : P)
    (q : Q) : projection f P Q (single p 1) q = f (single (p : G × ℤ) 1) q := by
  simp [projection, Finsupp.lsubtypeDomain]

/-- The coefficient of a composite of two blocks is the sum over the middle set. -/
theorem sum_projection_apply [Fintype Q] (f g : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (p : P) (r : R) :
    projection f Q R (projection g P Q (single p 1)) r =
      ∑ q : Q, g (single (p : G × ℤ) 1) q * f (single (q : G × ℤ) 1) r := by
  have h : ∀ v : Q →₀ ZMod 2,
      projection f Q R v r = ∑ q : Q, v q * f (single (q : G × ℤ) 1) r := fun v => by
    conv_lhs => rw [← Finsupp.univ_sum_single v, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show single q (v q) = v q • single q (1 : ZMod 2) by simp, map_smul, Finsupp.smul_apply,
      smul_eq_mul, projection_single_apply]
  rw [h]
  simp [projection_single_apply]

/-- A differential that squares to zero has vanishing sums over every finite set containing all
the intermediate basis elements. -/
theorem sum_coeff_mul_eq_zero (hD : D ∘ₗ D = 0) (p r : G × ℤ) (T : Finset (G × ℤ))
    (hT : ∀ y, D (single p 1) y ≠ 0 → D (single y 1) r ≠ 0 → y ∈ T) :
    ∑ y ∈ T, D (single p 1) y * D (single y 1) r = 0 := by
  classical
  have h0 : D (D (single p 1)) r = 0 := by
    have h := DFunLike.congr_fun (LinearMap.congr_fun hD (single p 1)) r
    simpa using h
  rw [← Finsupp.sum_single (D (single p 1)), map_finsuppSum, Finsupp.sum_apply] at h0
  rw [← h0, Finsupp.sum]
  have hterm : ∀ y, (D (single y (D (single p 1) y))) r =
      D (single p 1) y * D (single y 1) r := fun y => by
    rw [show single y (D (single p 1) y) = D (single p 1) y • single y (1 : ZMod 2) by simp,
      map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [hterm]
  refine Eq.trans (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_left
    (s₂ := (D (single p 1)).support)) (fun y hy => ?_) fun _ _ => rfl)
    (Finset.sum_subset Finset.subset_union_right fun y _ hy => ?_).symm
  · rw [Finset.mem_sdiff, Finset.mem_union] at hy
    by_contra hne
    exact hy.2 (hT y (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
  · rw [Finsupp.notMem_support_iff.1 hy, zero_mul]

/-- The square of the differential on a set through which `D` passes to itself alone is zero. -/
theorem projection_comp_self (hD : D ∘ₗ D = 0) [Finite P]
    (hP : ∀ p ∈ P, ∀ r ∈ P, ∀ y, D (single p 1) y ≠ 0 → D (single y 1) r ≠ 0 → y ∈ P) :
    projection D P P ∘ₗ projection D P P = 0 := by
  classical
  have := Fintype.ofFinite P
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun r => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, Finsupp.zero_apply]
  rw [sum_projection_apply, ← sum_coeff_mul_eq_zero hD p r P.toFinset
    (fun y h1 h2 => Set.mem_toFinset.2 (hP p p.2 r r.2 y h1 h2))]
  exact (Finset.sum_subtype _ (fun _ => Set.mem_toFinset)
    fun y => D (single (p : G × ℤ) 1) y * D (single y 1) r).symm

/-- The block from the quotient part to the sub part is a chain map. -/
theorem projection_comm (hD : D ∘ₗ D = 0) [Finite S] [Finite Q] (hSQ : Disjoint S Q)
    (hP : ∀ q ∈ Q, ∀ s ∈ S, ∀ y, D (single q 1) y ≠ 0 → D (single y 1) s ≠ 0 → y ∈ S ∪ Q) :
    projection D Q S ∘ₗ projection D Q Q = projection D S S ∘ₗ projection D Q S := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite Q
  refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring (Finsupp.ext fun s => ?_)
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [sum_projection_apply, sum_projection_apply]
  have hs : ∀ y, D (single (q : G × ℤ) 1) y ≠ 0 → D (single y 1) s ≠ 0 →
      y ∈ S.toFinset ∪ Q.toFinset := fun y h1 h2 => by
    simpa using hP q q.2 s s.2 y h1 h2
  have h := sum_coeff_mul_eq_zero hD (q : G × ℤ) s _ hs
  rw [Finset.sum_union (Set.disjoint_toFinset.2 hSQ),
    Finset.sum_subtype S.toFinset (fun _ => Set.mem_toFinset),
    Finset.sum_subtype Q.toFinset (fun _ => Set.mem_toFinset), add_comm] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (ZModModule.neg_eq_self _)

/-- The span of a union of two disjoint sets is the product of the two spans. -/
theorem exists_union_equiv [Finite S] [Finite Q] (hSQ : Disjoint S Q) :
    ∃ e : (↥(S ∪ Q) →₀ ZMod 2) ≃ₗ[ZMod 2] (S →₀ ZMod 2) × (Q →₀ ZMod 2),
      e.toLinearMap =
        (projection LinearMap.id (S ∪ Q) S).prod (projection LinearMap.id (S ∪ Q) Q) := by
  classical
  refine ⟨(Finsupp.domLCongr (Equiv.Set.union hSQ)).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2)), ?_⟩
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, LinearMap.prod_apply, Function.prod_apply]
  rcases p.2 with hp | hp
  · rw [Equiv.Set.union_apply_left hSQ hp]
    refine Prod.ext (Finsupp.ext fun s => ?_) (Finsupp.ext fun q => ?_)
    · simp [projection_single_apply, Finsupp.single_apply, Subtype.ext_iff]
    · have : (p : G × ℤ) ≠ q := fun h => Set.disjoint_left.1 hSQ hp (h ▸ q.2)
      simp [projection_single_apply, this]
  · rw [Equiv.Set.union_apply_right hSQ hp]
    refine Prod.ext (Finsupp.ext fun s => ?_) (Finsupp.ext fun q => ?_)
    · have : (p : G × ℤ) ≠ s := fun h => Set.disjoint_left.1 hSQ s.2 (h ▸ hp)
      simp [projection_single_apply, this]
    · simp [projection_single_apply, Finsupp.single_apply, Subtype.ext_iff]

/-- The block of a union with no entry from the sub part to the quotient part is the cone of the
block between them. -/
theorem finrank_homology_union_add (hD : D ∘ₗ D = 0) [Finite S] [Finite Q]
    (hSQ : Disjoint S Q) (hno : ∀ s ∈ S, ∀ q ∈ Q, D (single s 1) q = 0)
    (hP : ∀ q ∈ Q, ∀ s ∈ S, ∀ y, D (single q 1) y ≠ 0 → D (single y 1) s ≠ 0 → y ∈ S ∪ Q) :
    Module.finrank (ZMod 2) (differentialHomology (projection D (S ∪ Q) (S ∪ Q))) +
        2 * Module.finrank (ZMod 2) (LinearMap.range
          (homologyMap (projection D Q S) (projection_comm hD hSQ hP))) =
      Module.finrank (ZMod 2) (differentialHomology (projection D S S)) +
        Module.finrank (ZMod 2) (differentialHomology (projection D Q Q)) := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite Q
  obtain ⟨e, he⟩ := exists_union_equiv (G := G) hSQ
  have hcomm : e.toLinearMap ∘ₗ projection D (S ∪ Q) (S ∪ Q) =
      cone (projection D S S) (projection D Q Q) (projection D Q S) ∘ₗ e.toLinearMap := by
    have : Fintype ↥(S ∪ Q) := Fintype.ofFinite _
    rw [he]
    have hproj : ∀ (T : Set (G × ℤ)), T ⊆ S ∪ Q →
        projection LinearMap.id (S ∪ Q) T ∘ₗ projection D (S ∪ Q) (S ∪ Q) =
          projection D (S ∪ Q) T := fun T hT => by
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun t => ?_)
      simp only [LinearMap.comp_apply, lsingle_apply]
      rw [sum_projection_apply, projection_single_apply,
        Finset.sum_eq_single ⟨t, hT t.2⟩]
      · simp
      · intro q _ hq
        have hne : (q : G × ℤ) ≠ t := fun h => hq (Subtype.ext h)
        simp [hne]
      · simp
    have hS := hproj S Set.subset_union_left
    have hQ := hproj Q Set.subset_union_right
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Prod.ext ?_ ?_)
    · simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.prod_apply, Function.prod_apply,
        cone_apply]
      rw [show projection LinearMap.id (S ∪ Q) S (projection D (S ∪ Q) (S ∪ Q) (single p 1)) =
        projection D (S ∪ Q) S (single p 1) from LinearMap.congr_fun hS _]
      refine Finsupp.ext fun s => ?_
      rw [projection_single_apply, Finsupp.add_apply, sum_projection_apply, sum_projection_apply]
      rcases p.2 with hp | hp
      · rw [Finset.sum_eq_single ⟨p, hp⟩, Finset.sum_eq_zero fun q _ => ?_]
        · simp
        · have hne : (p : G × ℤ) ≠ q := fun h => Set.disjoint_left.1 hSQ hp (h ▸ q.2)
          simp [hne]
        · intro s' _ hs'
          have hne : (p : G × ℤ) ≠ s' := fun h => hs' (Subtype.ext h.symm)
          simp [hne]
        · simp
      · rw [Finset.sum_eq_zero fun s' _ => ?_, zero_add, Finset.sum_eq_single ⟨p, hp⟩]
        · simp
        · intro q _ hq
          have hne : (p : G × ℤ) ≠ q := fun h => hq (Subtype.ext h.symm)
          simp [hne]
        · simp
        · have hne : (p : G × ℤ) ≠ s' := fun h => Set.disjoint_left.1 hSQ s'.2 (h ▸ hp)
          simp [hne]
    · simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.prod_apply, Function.prod_apply,
        cone_apply]
      rw [show projection LinearMap.id (S ∪ Q) Q (projection D (S ∪ Q) (S ∪ Q) (single p 1)) =
        projection D (S ∪ Q) Q (single p 1) from LinearMap.congr_fun hQ _]
      refine Finsupp.ext fun q => ?_
      rw [projection_single_apply, sum_projection_apply]
      rcases p.2 with hp | hp
      · rw [Finset.sum_eq_zero fun q' _ => ?_]
        · exact hno p hp q q.2
        · have hne : (p : G × ℤ) ≠ q' := fun h => Set.disjoint_left.1 hSQ hp (h ▸ q'.2)
          simp [hne]
      · rw [Finset.sum_eq_single ⟨p, hp⟩]
        · simp
        · intro q' _ hq'
          have hne : (p : G × ℤ) ≠ q' := fun h => hq' (Subtype.ext h.symm)
          simp [hne]
        · simp
  rw [(homologyEquivOfEquiv e hcomm).finrank_eq]
  exact finrank_homology_cone_add _ _

/-- The connecting maps from the part `R` to `Q` and from `Q` to `S` compose to a map that is null
homotopic, so their ranks on homology add up to at most `dim H(Q)`. -/
theorem finrank_range_add_le (hD : D ∘ₗ D = 0) [Finite S] [Finite Q] [Finite R]
    (hSQ : Disjoint S Q) (hQR : Disjoint Q R) (hSR : Disjoint S R)
    (h₁ : projection D R Q ∘ₗ projection D R R = projection D Q Q ∘ₗ projection D R Q)
    (h₂ : projection D Q S ∘ₗ projection D Q Q = projection D S S ∘ₗ projection D Q S)
    (hP : ∀ r ∈ R, ∀ s ∈ S, ∀ y, D (single r 1) y ≠ 0 → D (single y 1) s ≠ 0 →
      y ∈ S ∪ Q ∪ R) :
    Module.finrank (ZMod 2) (LinearMap.range (homologyMap (projection D R Q) h₁)) +
        Module.finrank (ZMod 2) (LinearMap.range (homologyMap (projection D Q S) h₂)) ≤
      Module.finrank (ZMod 2) (differentialHomology (projection D Q Q)) := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite R
  have := finite_differentialHomology (projection D Q Q)
  have hk : projection D S S ∘ₗ projection D R S + projection D R S ∘ₗ projection D R R =
      projection D Q S ∘ₗ projection D R Q := by
    refine Finsupp.lhom_ext' fun r => LinearMap.ext_ring (Finsupp.ext fun s => ?_)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, lsingle_apply, Finsupp.add_apply]
    rw [sum_projection_apply, sum_projection_apply, sum_projection_apply]
    have hs : ∀ y, D (single (r : G × ℤ) 1) y ≠ 0 → D (single y 1) s ≠ 0 →
        y ∈ S.toFinset ∪ Q.toFinset ∪ R.toFinset := fun y h1 h2 => by
      simpa [or_assoc] using hP r r.2 s s.2 y h1 h2
    have h := sum_coeff_mul_eq_zero hD (r : G × ℤ) s _ hs
    have hd : Disjoint (S.toFinset ∪ Q.toFinset) R.toFinset :=
      Finset.disjoint_union_left.2 ⟨Set.disjoint_toFinset.2 hSR, Set.disjoint_toFinset.2 hQR⟩
    rw [Finset.sum_union hd, Finset.sum_union (Set.disjoint_toFinset.2 hSQ),
      Finset.sum_subtype S.toFinset (fun _ => Set.mem_toFinset),
      Finset.sum_subtype Q.toFinset (fun _ => Set.mem_toFinset),
      Finset.sum_subtype R.toFinset (fun _ => Set.mem_toFinset), add_right_comm] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (ZModModule.neg_eq_self _)
  have h0 : homologyMap (projection D Q S) h₂ ∘ₗ homologyMap (projection D R Q) h₁ = 0 := by
    rw [← homologyMap_comp h₁ h₂]
    exact homologyMap_eq_zero_of_homotopic (comp_comm h₁ h₂) _ hk
  have hle : LinearMap.range (homologyMap (projection D R Q) h₁) ≤
      LinearMap.ker (homologyMap (projection D Q S) h₂) := LinearMap.range_le_ker_iff.2 h0
  have := Submodule.finrank_mono hle
  have := (homologyMap (projection D Q S) h₂).finrank_range_add_finrank_ker
  omega

/-- A bijection of basis elements that commutes with `D` keeps the dimension of the homology. -/
theorem finrank_homology_image_eq [Finite P] (τ : G × ℤ ≃ G × ℤ)
    (hτ : ∀ p q, D (single (τ p) 1) (τ q) = D (single p 1) q) :
    Module.finrank (ZMod 2) (differentialHomology (projection D (τ '' P) (τ '' P))) =
      Module.finrank (ZMod 2) (differentialHomology (projection D P P)) := by
  refine (homologyEquivOfEquiv (Finsupp.domLCongr (τ.image P)) ?_).finrank_eq.symm
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
  obtain ⟨q, rfl⟩ := (τ.image P).surjective q
  simp only [LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
    Equiv.symm_apply_apply, projection_single_apply]
  exact (hτ p q).symm

end FloerAnalysis
