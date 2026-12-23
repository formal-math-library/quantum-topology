import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.CobordismSingularities.Proofs.Excision.AffineSlice
import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Tangle.AffineImage

/-!
# A factor of a family which is a product with a compact manifold

Let a family of bordisms consist of sums of sequences in selected coordinates and points of a
compact submanifold `K` placed in the others, and let it contain, with each point over `a` in `K`,
the points with `a` replaced by any point of `K`.  Then the points over `a` form a family of
bordisms in the selected coordinates, of dimension less by that of `K`, tangent to the vectors
whose images are tangent.

## Main definitions

* `CobordismSingularities.Excision.overPoint ρ L a p`: a point of the factor placed over `a`.
* `CobordismSingularities.Excision.factorSet ρ L a D`: the points of the factor.

## Main results

* `CobordismSingularities.Excision.exists_chart_factor`: charts and tangent spaces of the factor.
* `CobordismSingularities.Excision.isBordismFamilyOfDim_factor`: the factor is a family.
-/

open Set Filter Module Canon.Bordism
open CobordismSingularities.Collar (push push_apply push_apply_of_notMem push_add push_smul)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n l r : ℕ}

/-- A point of a factor in the coordinates `ρ` placed over the point `a` in the coordinates `L`. -/
def overPoint (ρ L : ℕ → ℕ) (a : ℕ → ℝ) (p : Point n l) : Point n l :=
  ((push ρ p.1.1 + push L a, p.1.2), p.2)

/-- The points of a factor of a set. -/
def factorSet (ρ L : ℕ → ℕ) (a : ℕ → ℝ) (D : Set (Point n l)) : Set (Point n l) :=
  overPoint ρ L a ⁻¹' D

/-- The vectors of a factor in those of the product. -/
def factorLinear (n : ℕ) {ρ : ℕ → ℕ} (hρ : ρ.Injective) : Ambient n →ₗ[ℝ] Ambient n where
  toFun e := (push ρ e.1, e.2)
  map_add' _ _ := Prod.ext (push_add hρ _ _) rfl
  map_smul' b _ := Prod.ext (push_smul hρ b _) rfl

/-- Placing over a point is continuous. -/
theorem continuous_overPoint {ρ : ℕ → ℕ} (hρ : ρ.Injective) (L : ℕ → ℕ) (a : ℕ → ℝ) :
    Continuous (overPoint (n := n) (l := l) ρ L a) := by
  have h : Continuous fun p : Point n l ↦ push ρ p.1.1 := continuous_pi fun q ↦ ?_
  · exact ((h.add continuous_const).prodMk (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd
  by_cases h : q ∈ range ρ
  · obtain ⟨p, rfl⟩ := h
    simp only [push_apply hρ]
    exact (continuous_apply p).comp (continuous_fst.comp continuous_fst)
  · simp only [push_apply_of_notMem h]
    exact continuous_const

section Factor

variable {d e m : ℕ} {Kn : Fin n → ℕ} {I : IntervalGrid Kn l} {D : Set (Point n l)}
  {ρ L : ℕ → ℕ} (hρ : ρ.Injective) (hL : L.Injective) (hc : range L = (range ρ)ᶜ)
  {K : Set (Fin r → ℝ)} (hK : IsFibrewiseSubmanifold e {q : (Fin r → ℝ) × PUnit.{1} | q.1 ∈ K})
  {a : Fin r → ℝ} (ha : a ∈ K) (hD : IsBordismFamilyOfDim d I D) (hed : e ≤ d)
  (hsplit : ∀ p ∈ D, ∃ v ∈ K, p.1.1 ∘ L = extendByZero v)
  (hprod : ∀ p ∈ factorSet ρ L (extendByZero a) D, ∀ v ∈ K,
    overPoint ρ L (extendByZero v) p ∈ D)

include hρ hL hc hK ha hD hed hsplit hprod

/-- In a chart the factor is a fibrewise submanifold, tangent to the vectors whose images are
tangent; and every vector tangent to the product has the times of one tangent to the factor. -/
theorem exists_chart_factor :
    ∃ M : ℕ, (∀ p ∈ factorSet ρ L (extendByZero a) D, ∀ q, M ≤ q → p.1.1 q = 0) ∧
      IsFibrewiseSubmanifold (d - e) (inclPoint M ⁻¹' factorSet ρ L (extendByZero a) D) ∧
      (∀ p ∈ factorSet ρ L (extendByZero a) D,
        verticalTangent (factorSet ρ L (extendByZero a) D) p =
          (verticalTangent D (overPoint ρ L (extendByZero a) p)).comap (factorLinear n hρ)) ∧
      ∀ p ∈ factorSet ρ L (extendByZero a) D,
        ∀ v ∈ verticalTangent D (overPoint ρ L (extendByZero a) p),
          ∃ u ∈ verticalTangent (factorSet ρ L (extendByZero a) D) p, u.2 = v.2 := by
  set A : ℕ → ℝ := extendByZero a
  have hdisj : Disjoint (range ρ) (range L) := hc.symm ▸ disjoint_compl_right
  obtain ⟨N₀, hN₀⟩ := hD.exists_chart_le
  obtain ⟨M, hM⟩ : ∃ M, ∀ q, ρ q < N₀ → q < M := by
    obtain ⟨M, hM⟩ := ((Set.finite_Iio N₀).preimage hρ.injOn).bddAbove
    exact ⟨M + 1, fun q hq ↦ Nat.lt_succ_of_le (hM hq)⟩
  set N := N₀ + (Finset.range M).sup (fun q ↦ ρ q + 1) + (Finset.range r).sup fun q ↦ L q + 1
  have hρN : ∀ q < M, ρ q < N := fun q hq ↦ by
    have := Finset.le_sup (f := fun q ↦ ρ q + 1) (Finset.mem_range.2 hq)
    omega
  have hLN : ∀ q < r, L q < N := fun q hq ↦ by
    have := Finset.le_sup (f := fun q ↦ L q + 1) (Finset.mem_range.2 hq)
    omega
  obtain ⟨hN, hfam⟩ := hN₀ N (by omega)
  have hM' : ∀ p ∈ factorSet ρ L A D, ∀ q, M ≤ q → p.1.1 q = 0 := fun p hp q hq ↦ by
    have h := (hN₀ N₀ le_rfl).1 _ hp (ρ q) (not_lt.1 fun h ↦ absurd (hM q h) (not_lt.2 hq))
    simpa [overPoint, push_apply hρ,
      push_apply_of_notMem (Set.disjoint_left.1 hdisj (mem_range_self q))] using h
  -- the linear maps of the chart
  let E := (Fin M → ℝ) × (Fin n → ℝ)
  let F := (Fin N → ℝ) × (Fin n → ℝ)
  let ι : E →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (fun c ↦ push ρ (extendByZero v.1) c, v.2)
      map_add' := fun v w ↦ Prod.ext (funext fun c ↦ by
        have : extendByZero (v.1 + w.1) = extendByZero v.1 + extendByZero w.1 := funext fun q ↦ by
          simp only [extendByZero, Pi.add_apply]
          split <;> simp
        show push ρ (extendByZero (v.1 + w.1)) c = _
        rw [this, push_add hρ]
        rfl) rfl
      map_smul' := fun b v ↦ Prod.ext (funext fun c ↦ by
        have : extendByZero (b • v.1) = b • extendByZero v.1 := funext fun q ↦ by
          simp [extendByZero]
        show push ρ (extendByZero (b • v.1)) c = _
        rw [this, push_smul hρ]
        rfl) rfl }
  let ret : F →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (fun q ↦ v.1 ⟨ρ q, hρN q q.2⟩, v.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let off : F →L[ℝ] (Fin r → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ v.1 ⟨L i, hLN i i.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let place : (Fin r → ℝ) →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (fun c ↦ push L (extendByZero v) c, 0)
      map_add' := fun v w ↦ Prod.ext (funext fun c ↦ by
        have : extendByZero (v + w) = extendByZero v + extendByZero w := funext fun q ↦ by
          simp only [extendByZero, Pi.add_apply]
          split <;> simp
        show push L (extendByZero (v + w)) c = _
        rw [this, push_add hL]
        rfl) (add_zero _).symm
      map_smul' := fun b v ↦ Prod.ext (funext fun c ↦ by
        have : extendByZero (b • v) = b • extendByZero v := funext fun q ↦ by simp [extendByZero]
        show push L (extendByZero (b • v)) c = _
        rw [this, push_smul hL]
        rfl) (smul_zero _).symm }
  have hret : ∀ v, ret (ι v) = v := fun v ↦ Prod.ext (funext fun q ↦ by
    simp [ret, ι, push_apply hρ, extendByZero]) rfl
  have hoff : ∀ v, off (place v) = v := fun v ↦ funext fun i ↦ by
    simp [off, place, push_apply hL, extendByZero]
  have hoffι : ∀ v, off (ι v) = 0 := fun v ↦ funext fun i ↦ by
    simp [off, ι, push_apply_of_notMem (Set.disjoint_right.1 hdisj (mem_range_self (i : ℕ)))]
  have hincl : ∀ (v : Fin r → ℝ) (u : E) (s : Canon.TopologicalSimplex l),
    inclPoint N (place v + ι u, s) =
      overPoint ρ L (extendByZero v) (inclPoint M (u, s)) := by
    intro v u s
    refine Prod.ext (Prod.ext (funext fun c ↦ ?_) ?_) rfl
    · show (if h : c < N then (place v + ι u).1 ⟨c, h⟩ else 0) =
        (push ρ (extendByZero u.1) + push L (extendByZero v)) c
      by_cases h : c < N
      · rw [dif_pos h, Prod.fst_add, Pi.add_apply, Pi.add_apply, add_comm]
        rfl
      · rw [dif_neg h, Pi.add_apply]
        have h₁ : push ρ (extendByZero u.1) c = 0 := by
          by_cases hc' : c ∈ range ρ
          · obtain ⟨q, rfl⟩ := hc'
            rw [push_apply hρ, extendByZero, dif_neg fun hq ↦ h (hρN q hq)]
          · exact push_apply_of_notMem hc' _
        have h₂ : push L (extendByZero v) c = 0 := by
          by_cases hc' : c ∈ range L
          · obtain ⟨q, rfl⟩ := hc'
            rw [push_apply hL, extendByZero, dif_neg fun hq ↦ h (hLN q hq)]
          · exact push_apply_of_notMem hc' _
        rw [h₁, h₂, add_zero]
    · show (0 : Fin n → ℝ) + u.2 = u.2
      rw [zero_add]
  -- the compact manifold near `a`
  set T := Submodule.span ℝ (tangentConeAt ℝ K a)
  obtain ⟨π, hπ⟩ : ∃ π : (Fin r → ℝ) →L[ℝ] T, ∀ x : T, π x = x := by
    obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
    exact ⟨π.toContinuousLinearMap, fun x ↦ LinearMap.congr_fun hπ x⟩
  have hT : finrank ℝ T = e := hK.finrank_span_tangentConeAt (p := (a, PUnit.unit)) ha
  obtain ⟨O, W, σ, hO, hW, haW, hσ, hval, huniq⟩ :=
    hK.exists_graph (p := (a, PUnit.unit)) ha (T := T) rfl π hπ
  -- the product, moved so that the point is zero
  let S : Set (F × Canon.TopologicalSimplex l) :=
    {q | (q.1 + place a, q.2) ∈ inclPoint N ⁻¹' D}
  have hS : IsFibrewiseSubmanifold d S := hfam.preimage_add (place a)
  have hmem : ∀ u s, ((0 : F) + ι u, s) ∈ S ↔ inclPoint M (u, s) ∈ factorSet ρ L A D := by
    intro u s
    show inclPoint N ((0 : F) + ι u + place a, s) ∈ D ↔ _
    rw [zero_add, add_comm, hincl]
    rfl
  let U : Set (F × Canon.TopologicalSimplex l) := {q | (off q.1 + a, PUnit.unit) ∈ W}
  have hU : IsOpen U := hW.preimage (by fun_prop)
  have hUS : ∀ q ∈ S, q ∈ U → π (off q.1) = 0 → (0 : F) + ι (ret (q.1 - 0)) = q.1 := by
    rintro ⟨y, s⟩ hyS hyU hτ
    obtain ⟨v, hv, hvL⟩ := hsplit _ hyS
    have hq : ∀ c, (inclPoint N (y + place a, s)).1.1 c =
        if h : c < N then y.1 ⟨c, h⟩ + push L A c else 0 := fun c ↦ rfl
    have hv' : v = off y + a := funext fun i ↦ by
      have h := congrFun hvL i
      rw [Function.comp_apply, hq, dif_pos (hLN i i.2)] at h
      simp [push_apply hL, extendByZero, A] at h
      exact h.symm
    have hva : off y + a = a := by
      have h₁ := (huniq (off y + a, PUnit.unit) hyU (show off y + a ∈ K from hv' ▸ hv)).2
      have h₂ := (huniq (a, PUnit.unit) haW ha).2
      have e : π (off y + a) = π a := by rw [map_add, hτ, zero_add]
      simp only at h₁ h₂
      rw [← e] at h₂
      exact h₁.symm.trans h₂
    have hv0 : v = a := hv'.trans hva
    show (0 : F) + ι (ret (y - 0)) = y
    rw [zero_add, sub_zero]
    refine Prod.ext (funext fun c ↦ ?_) rfl
    show push ρ (extendByZero fun q : Fin M ↦ y.1 ⟨ρ q, hρN q q.2⟩) c = y.1 c
    by_cases hc' : (c : ℕ) ∈ range ρ
    · obtain ⟨q, hq'⟩ := hc'
      rw [← hq', push_apply hρ, extendByZero]
      split_ifs with hqM
      · exact congrArg y.1 (Fin.ext hq')
      · have hbig : N₀ ≤ ρ q := not_lt.1 fun h ↦ hqM (hM q h)
        have h := (hN₀ N₀ le_rfl).1 _ hyS (ρ q) hbig
        rw [hq, dif_pos (hq' ▸ c.2), push_apply_of_notMem
          (Set.disjoint_left.1 hdisj (mem_range_self q)), add_zero] at h
        exact h.symm.trans (congrArg y.1 (Fin.ext hq'))
    · rw [push_apply_of_notMem hc']
      obtain ⟨q, hq'⟩ : (c : ℕ) ∈ range L := hc ▸ hc'
      have h := congrFun hvL q
      rw [Function.comp_apply, hq, dif_pos (hq' ▸ c.2), push_apply hL, hv0] at h
      have h' : y.1 ⟨L q, hq' ▸ c.2⟩ = 0 := by
        by_cases hqr : q < r
        · simpa [A] using h
        · simpa [A, extendByZero, hqr] using h
      exact h'.symm.trans (congrArg y.1 (Fin.ext hq'))
  have hUmem : ∀ u s, ((0 : F) + ι u, s) ∈ S → ((0 : F) + ι u, s) ∈ U := fun u s _ ↦ by
    show (off (0 + ι u) + a, PUnit.unit) ∈ W
    rw [zero_add, hoffι, zero_add]
    exact haW
  -- the tangent vectors of the compact manifold are tangent to the product
  have hlift : ∀ u s, ((0 : F) + ι u, s) ∈ S → ∀ v ∈ T,
      place v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, s) ∈ S} ((0 : F) + ι u)) := by
    intro u s hus v hv
    have hsub : (fun w ↦ place w + (ι u - place a)) '' K ⊆ {x | (x, s) ∈ S} := by
      rintro _ ⟨w, hw, rfl⟩
      show inclPoint N (place w + (ι u - place a) + place a, s) ∈ D
      rw [add_assoc, sub_add_cancel, hincl]
      exact hprod _ ((hmem u s).1 hus) w hw
    have hcone : place '' tangentConeAt ℝ K a ⊆ tangentConeAt ℝ {x | (x, s) ∈ S} (0 + ι u) := by
      rw [← tangentConeAt_image_affine place off hoff (ι u - place a) K a,
        show place a + (ι u - place a) = 0 + ι u by abel]
      exact tangentConeAt_mono hsub
    have := Submodule.mem_map_of_mem (f := place.toLinearMap) hv
    rw [Submodule.map_span] at this
    exact Submodule.span_mono hcone this
  obtain ⟨hsub, htan⟩ := isFibrewiseSubmanifold_affineSlice (d' := d - e) hS 0 ι ret hret
    (π.comp off) (by simp) (fun u ↦ by simp [hoffι]) hU hUS hUmem
    (fun u s hus w ↦ ⟨place w, hlift u s hus w w.2, by simp [hoff, hπ]⟩)
    (by rw [hT]; omega)
  have hset : {q : E × Canon.TopologicalSimplex l | ((0 : F) + ι q.1, q.2) ∈ S} =
      inclPoint M ⁻¹' factorSet ρ L A D := Set.ext fun q ↦ hmem q.1 q.2
  have hfl : ∀ u, factorLinear n hρ (inclLinear n M u) = inclLinear n N (ι u) := fun u ↦ by
    refine Prod.ext (funext fun c ↦ ?_) ?_
    · have h₁ : (inclLinear n M u).1 = extendByZero u.1 := funext fun q ↦ by
        by_cases hq : q < M <;> simp [inclLinear, extendByZero, hq]
      show push ρ (inclLinear n M u).1 c = _
      rw [h₁]
      by_cases hc' : c < N
      · simp [inclLinear, hc', ι]
      · simp only [inclLinear]
        by_cases hr : c ∈ range ρ
        · obtain ⟨q, rfl⟩ := hr
          simp [push_apply hρ, hc', extendByZero, show ¬ q < M from fun hq ↦ hc' (hρN q hq)]
        · simp [push_apply_of_notMem hr, hc']
    · simp [factorLinear, inclLinear, ι]
  have hvert : ∀ q, inclPoint M q ∈ factorSet ρ L A D →
      verticalTangent (factorSet ρ L A D) (inclPoint M q) =
        ((Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ S} ((0 : F) + ι q.1))).comap
          ι.toLinearMap).map (inclLinear n M).toLinearMap ∧
      verticalTangent D (overPoint ρ L A (inclPoint M q)) =
        (Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ S} ((0 : F) + ι q.1))).map
          (inclLinear n N).toLinearMap := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rw [verticalTangent_inclPoint hM', ← (htan q.1 q.2 ((hmem q.1 q.2).2 hq)).1]
      congr 3
      exact Set.ext fun x ↦ (hmem x q.2).symm
    · rw [show overPoint ρ L A (inclPoint M q) = inclPoint N (place a + ι q.1, q.2) from
        (hincl a q.1 q.2).symm, verticalTangent_inclPoint hN]
      congr 2
      have h := tangentConeAt_image_affine (ContinuousLinearMap.id ℝ F) (ContinuousLinearMap.id ℝ F)
        (fun _ ↦ rfl) (place a) {x | (x, q.2) ∈ S} ((0 : F) + ι q.1)
      rw [show ⇑(ContinuousLinearMap.id ℝ F) = id from rfl, image_id] at h
      rw [← h, zero_add, id, add_comm (ι q.1)]
      congr 1
      ext x
      exact ⟨fun hx ↦ ⟨x - place a, by simpa [S] using hx, by simp⟩,
        fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz⟩
  refine ⟨M, hM', hset ▸ hsub, fun p hp ↦ ?_, fun p hp v hv ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := exists_inclPoint (hM' p hp)
    obtain ⟨h₁, h₂⟩ := hvert q hp
    rw [h₁, h₂]
    refine Submodule.ext fun u ↦ ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ι x, hx, (hfl x).symm⟩
    · obtain ⟨v, hv, hvu⟩ := hu
      have hfst : ∀ c : Fin N, v.1 c = push ρ u.1 c := fun c ↦ by
        have h := congrFun (congrArg Prod.fst hvu) c
        simpa [inclLinear, factorLinear] using h
      have hτ : (π.comp off) v = 0 := by
        have h : off v = 0 := funext fun i ↦ by
          show v.1 ⟨L i, hLN i i.2⟩ = 0
          rw [hfst, push_apply_of_notMem
            (Set.disjoint_right.1 hdisj (mem_range_self (i : ℕ)))]
        simp [h]
      have hv' := (htan q.1 q.2 ((hmem q.1 q.2).2 hp)).2 v hv hτ
      refine ⟨ret v, show ι (ret v) ∈ _ from hv'.symm ▸ hv, ?_⟩
      have he : factorLinear n hρ (inclLinear n M (ret v)) = factorLinear n hρ u := by
        rw [hfl, hv']
        exact hvu
      refine Prod.ext (funext fun c ↦ ?_) (congrArg Prod.snd he :)
      simpa [factorLinear, push_apply hρ] using
        congrArg (fun z : Ambient n ↦ z.1 (ρ c)) he
  · obtain ⟨q, rfl⟩ := exists_inclPoint (hM' p hp)
    obtain ⟨h₁, h₂⟩ := hvert q hp
    rw [h₂] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    let u₀ : T := π (off v₀)
    have hu := hlift q.1 q.2 ((hmem q.1 q.2).2 hp) u₀ u₀.2
    -- without its part along the compact manifold, which has no times, the vector is the factor's
    have hv' := (htan q.1 q.2 ((hmem q.1 q.2).2 hp)).2 (v₀ - place u₀) (sub_mem hv₀ hu)
      (by simp [hoff, hπ, u₀])
    refine ⟨inclLinear n M (ret (v₀ - place u₀)), ?_, ?_⟩
    swap
    · show v₀.2 - (0 : Fin n → ℝ) = v₀.2
      rw [sub_zero]
    rw [h₁]
    refine Submodule.mem_map_of_mem ?_
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hv']
    exact sub_mem hv₀ hu

/-- **Factors are families of bordisms.** -/
theorem isBordismFamilyOfDim_factor :
    IsBordismFamilyOfDim (d - e) I (factorSet ρ L (extendByZero a) D) := by
  obtain ⟨M, hM, hfam, -, htime⟩ :=
    exists_chart_factor hρ hL hc hK ha hD hed hsplit hprod
  have hdisj : Disjoint (range ρ) (range L) := hc.symm ▸ disjoint_compl_right
  have hclosed : ∀ p ∈ closure (factorSet ρ L (extendByZero a) D), timeParam p ∈ I.box →
      p ∈ factorSet ρ L (extendByZero a) D := fun p hp hb ↦
    hD.isClosed _ (map_mem_closure (continuous_overPoint hρ L _) hp fun _ hq ↦ hq) hb
  have hbdd : Bornology.IsBounded
      ((fun p : Point n l ↦ p.1.1) '' factorSet ρ L (extendByZero a) D) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun q ↦ ?_
    refine (Bornology.forall_isBounded_image_eval_iff.2 hD.bounded (ρ q)).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hp, rfl⟩, by
      simp [overPoint, push_apply hρ,
        push_apply_of_notMem (Set.disjoint_left.1 hdisj (mem_range_self q))]⟩
  refine IsBordismFamilyOfDim.intro (fun p hp ↦ hD.mem_box (overPoint ρ L _ p) hp)
    ⟨M, hM, hfam⟩ hclosed (fun C hC hCb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hC hCb)
    hbdd fun p hp i j hij w ↦ ?_
  obtain ⟨v, hv, hvw⟩ := hD.submersive _ hp i j hij w
  obtain ⟨u, hu, huv⟩ := htime p hp v hv
  exact ⟨u, hu, fun i' hi' ↦ huv ▸ hvw i' hi'⟩

end Factor

end CobordismSingularities.Excision
