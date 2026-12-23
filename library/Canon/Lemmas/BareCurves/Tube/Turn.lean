/-
Lemmas only: the boundary of the curves in the standard tube.
-/
import Canon.Lemmas.BareCurves.InnerMaximum
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.Tube.Area
import Canon.Lemmas.BareCurves.Tube.Covers
import Canon.Lemmas.BareCurves.Tube.Structures
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# The boundary of the curves in the standard tube

## Main results

* `BareCurves.nonempty_boundary`: the curves have no closed components.
* `BareCurves.norm_mem_Ioo_and_turn_pos`: they lie between the two solid tori, and their boundary
  runs round both without turning back.
-/

open Complex Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa (partialDeriv)
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace BareCurves

variable {l c c' ε : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} {u : BareMap (range tubeBrane)}
  {J' : u.carrier → EndoField (Fin 3 → ℂ) tube}

/-- The curves in the tube have no closed components. -/
theorem nonempty_boundary (hl : 0 < l) (hσ : IsProductForm c c' σ) (hε : ε ^ 2 < 1)
    (hu : u.IsHolomorphic J') (hw : ∀ p, IsWithin σ (productStructure l 1) ε (u.toFun p)
      (J' p (u.toFun p)) (productStructure l 1 (u.toFun p))) (p : u.carrier) :
    (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty := by
  classical
  by_contra h
  have h0 : ∀ z ∈ tube, z 0 ≠ 0 := fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩
  have hJ : IsAlmostComplexStructure (productStructure (U := tube) l 1) := by
    obtain ⟨O, hO, h1, -⟩ := isSmoothFamily_productStructure h0 (l := fun _ => l)
      contDiff_const (fun _ => hl) (ρ := fun _ => 1) contDiff_const (fun _ _ => one_pos) 0
    exact h1 0 (mem_of_mem_nhds hO)
  have ht : σ.IsTamed (productStructure l 1) :=
    isTamed_productStructure h0 hl (fun _ => one_pos) hσ hJ
  -- the component as a curve
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let C : Opens u.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let v := part (L' := range tubeBrane) u C isClosed_connectedComponent fun q _ hq =>
    u.mapsTo_boundary hq
  let J'' (q : v.carrier) : EndoField (Fin 3 → ℂ) tube := fun x =>
    if x = v.toFun q then J' q.1 x else productStructure l 1 x
  have hv : v.IsHolomorphic J'' := ⟨(isHolomorphic_part hu).1, fun q =>
    ((isHolomorphic_part hu).2 q).trans (congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ => A _)
      (if_pos rfl).symm)⟩
  have h1 : 0 < area v σ := integral_pos_of_isHolomorphic hJ ht (fun z a b =>
    hσ.apply_productStructure_productStructure hl.ne' (fun _ => one_ne_zero)
      (h0 z z.2) a b) hε (fun q x => ?_) hv ⟨p, mem_connectedComponent⟩
  · obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
      (BorderedRiemannSurface.orientation v.carrier) fun _ => rfl
    have : IsEmpty (Fin n) := ⟨fun k => h ⟨_, (γ k 0).2, by
      have h2 : γ k 0 ∈ (𝓡∂ 2).boundary C := ((hγ.1 k).2 0).2.1
      rwa [ModelWithCorners.boundary_open] at h2⟩⟩
    rw [area_eq_sum hσ hv.1 hγ, Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at h1
    exact h1.false
  · by_cases hx : x = v.toFun q
    · subst hx
      have h2 := hw q.1
      rw [show J'' q (v.toFun q) = J' q.1 (v.toFun q) from if_pos rfl]
      exact h2
    · rw [show J'' q x = productStructure l 1 x from if_neg hx]
      exact isWithin_self ht ε x _

/-- The first coordinate is constant on no component. -/
theorem exists_apply_zero_ne (hl : 0 < l) (hσ : IsProductForm c c' σ) (hε : ε ^ 2 < 1)
    (hu : u.IsHolomorphic J') (hw : ∀ p, IsWithin σ (productStructure l 1) ε (u.toFun p)
      (J' p (u.toFun p)) (productStructure l 1 (u.toFun p)))
    (hJ' : ∀ p, ‖(u.toFun p).1 0‖ ∉ Icc (5 / 4) (7 / 4) →
      J' p (u.toFun p) = productStructure l 1 (u.toFun p)) (p : u.carrier) :
    ∃ q ∈ connectedComponent p, (u.toFun q).1 0 ≠ (u.toFun p).1 0 := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := nonempty_boundary hl hσ hε hu hw p
  have h1 : ‖(u.toFun p).1 0‖ = 1 ∨ ‖(u.toFun p).1 0‖ = 2 := by
    rw [← h b hb]
    exact (mem_range_tubeBrane.1 (u.mapsTo_boundary hb')).imp And.left And.left
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let C : Opens u.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let v := part (L' := range tubeBrane) u C isClosed_connectedComponent fun q _ hq =>
    u.mapsTo_boundary hq
  have hv : v.IsHolomorphic fun _ => productStructure l 1 := ⟨(isHolomorphic_part hu).1, fun q =>
    ((isHolomorphic_part hu).2 q).trans (congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ => A _)
      (hJ' q.1 (by
        rw [h q.1 q.2]
        rintro ⟨h2, h3⟩
        rcases h1 with h1 | h1 <;> linarith)))⟩
  obtain ⟨q, hq, hne⟩ := u.isBare p
  refine hne (Subtype.ext (funext fun k => ?_))
  have h2 := eq_zero_of_isHolomorphic hl hv ⟨q, hq⟩
  have h3 := eq_zero_of_isHolomorphic hl hv ⟨p, mem_connectedComponent⟩
  fin_cases k
  exacts [h q hq, h2.1.trans h3.1.symm, h2.2.1.trans h3.2.1.symm]

/-- **The curves lie between the two solid tori**, and their boundary runs round both without
turning back. -/
theorem norm_mem_Ioo_and_turn_pos (hl : 0 < l) (hσ : IsProductForm c c' σ) (hε : ε ^ 2 < 1)
    (hu : u.IsHolomorphic J') (hw : ∀ p, IsWithin σ (productStructure l 1) ε (u.toFun p)
      (J' p (u.toFun p)) (productStructure l 1 (u.toFun p)))
    (hJ' : ∀ p, ‖(u.toFun p).1 0‖ ∉ Icc (5 / 4) (7 / 4) →
      J' p (u.toFun p) = productStructure l 1 (u.toFun p)) :
    (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) ∧
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier,
        0 < (if ‖(u.toFun p).1 0‖ = 2 then 1 else -1) *
          (partialDeriv (fun q => (u.toFun q).1 0) 1 p / (u.toFun p).1 0).im := by
  have h0 (p) : (u.toFun p).1 0 ≠ 0 := tube_apply_zero_ne_zero _
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (u.toFun p).1 0 :=
    (contDiff_apply ℝ ℂ 0).contMDiff.comp (contMDiff_subtype_val.comp hu.1)
  let f (p : u.carrier) : ℂ := radialPower l ((u.toFun p).1 0)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f :=
    fun p => (contDiffAt_radialPower l (h0 p)).contMDiffAt.comp p (hs p)
  have hf0 (p) : f p ≠ 0 := radialPower_ne_zero l (h0 p)
  have hfn (p) : ‖f p‖ = ‖(u.toFun p).1 0‖ ^ l := norm_radialPower l (h0 p)
  have hne (p) : ¬ ∀ q ∈ connectedComponent p, f q = f p := fun h => by
    obtain ⟨q, hq, h1⟩ := exists_apply_zero_ne hl hσ hε hu hw hJ' p
    exact h1 (eq_of_radialPower_eq hl.ne' (h0 q) (h0 p) (h q hq))
  -- the circles
  have h1 : (1 : ℝ) < (5 / 4) ^ l := Real.one_lt_rpow (by norm_num) hl
  have h2 : ((5 : ℝ) / 4) ^ l ≤ (7 / 4) ^ l :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hl.le
  have h3 : ((7 : ℝ) / 4) ^ l < 2 ^ l := Real.rpow_lt_rpow (by norm_num) (by norm_num) hl
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ((5 / 4 : ℝ) ^ l - 1) (2 ^ l - (7 / 4) ^ l) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (5 / 4 : ℝ) ^ l - 1 := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ (2 : ℝ) ^ l - (7 / 4) ^ l := hδ ▸ min_le_right _ _
  have hrR : 1 + δ ≤ (2 : ℝ) ^ l - δ := by linarith
  have hol (p) (hp : ‖f p‖ ∉ Icc (1 + δ) ((2 : ℝ) ^ l - δ)) :
      partialDeriv f 0 p = I * partialDeriv f 1 p := by
    refine partialDeriv_radialPower (ρ := 1) (hu.1.mdifferentiableAt (by simp)) ?_ hl.ne' (h0 p)
    refine (hu.2 p).trans (congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ => A _)
      (hJ' p fun h => hp ?_))
    rw [hfn]
    have h4 := Real.rpow_le_rpow (by norm_num) h.1 hl.le
    have h5 := Real.rpow_le_rpow (norm_nonneg _) h.2 hl.le
    constructor <;> linarith
  have hb (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : ‖f p‖ = 1 ∨ ‖f p‖ = 2 ^ l := by
    rw [hfn]
    rcases mem_range_tubeBrane.1 (u.mapsTo_boundary hp) with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl (by rw [h, Real.one_rpow])
    · exact .inr (by rw [h])
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have h4 := (norm_mem_Ioo_or_eq hf hf0 one_pos hδ0 hrR hol hb hp).resolve_right (hne p)
    rw [hfn] at h4
    exact ⟨(Real.rpow_lt_rpow_iff zero_le_one (norm_nonneg _) hl).1
      ((Real.one_rpow l).trans_lt h4.1),
        (Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_two hl).1 h4.2⟩
  · obtain ⟨r, hr, h4⟩ := ((norm_mem_and_speed_pos hf hf0 one_pos hδ0 hrR hol hb).2 p
      hp).resolve_left (hne p)
    obtain ⟨a, ha⟩ : ∃ a, a = partialDeriv (fun q => (u.toFun q).1 0) 1 p / (u.toFun p).1 0 :=
      ⟨_, rfl⟩
    have h5 : partialDeriv f 1 p = f p * (l * a.re + I * a.im) := by
      rw [← fderiv_radialPower l (h0 p), ha, mul_div_cancel₀ _ (h0 p)]
      exact partialDeriv_comp_fderiv (f := fun p => (u.toFun p).1 0)
        ((contDiffAt_radialPower l (h0 p)).differentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) 1
    have h6 : ‖f p‖ = 2 ^ l ↔ ‖(u.toFun p).1 0‖ = 2 := by
      rw [hfn, Real.rpow_left_inj (norm_nonneg _) zero_le_two hl.ne']
    rw [h5, mul_comm, mul_left_inj' (hf0 p)] at h4
    have h7 := congrArg im h4
    rw [← ha]
    simp only [h6] at h7
    split_ifs at h7 ⊢ with h8 <;> simp at h7 <;> linarith

end BareCurves
