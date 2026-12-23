import Canon.CobordismLow.DimensionOne.Proofs.Open.GluedSphere
import Canon.CobordismLow.DimensionOne.Proofs.Open.Parameter
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Topology.PartitionOfUnity

/-!
# An increasing parameter over the boundary of a simplex

Near each boundary point the smooth parameter of its member increases along the framings in a
window of times; a partition of unity gives one parameter, smooth along fibres, over the whole
boundary.

## Main results

* `CobordismLow.DimensionOne.exists_sphereParameter`: an increasing parameter in a window.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

variable {d : Index} {l N : ℕ} {σ : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {D : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}
  {α β : C(BoundaryPoints (l + 1), ℝ)}

/-- The part of the members in a window of times is compact. -/
theorem isCompact_sphereCoords_window
    (hD : ∀ i, (sphereFace σ i).family.intervals = D.grid (facePoint i))
    (hN : ∀ q ∈ sphereTotal σ, ∀ j, N ≤ j → q.1.1 j = 0)
    (hα : ∀ s, D.centre 0 s - D.radius s < α s) (hαβ : ∀ s, α s ≤ β s)
    (hβ : ∀ s, β s < D.centre (Fin.last _) s + D.radius s) :
    IsCompact {q | q ∈ sphereCoords σ N ∧ q.1.2 0 ∈ Icc (α q.2) (β q.2)} := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  let c : Fin (l + 2) → unitInterval × Canon.TopologicalSimplex l →
      (Fin 1 → ℝ) × Canon.TopologicalSimplex l := fun i x ↦
    (fun _ ↦ (1 - (x.1 : ℝ)) * α (facePoint i x.2) + x.1 * β (facePoint i x.2), x.2)
  have hcompact : ∀ i, IsCompact
      ((fun p : Point 1 l ↦ (projLinear 1 N p.1, facePoint i p.2)) ''
        ((sphereFace σ i).family.total ∩ timeParam ⁻¹' range (c i))) := fun i ↦ by
    refine ((sphereFace σ i).family.isBordismFamily_total.proper _
      (isCompact_range (by fun_prop)) ?_).image (by fun_prop)
    rintro _ ⟨⟨r, t⟩, rfl⟩
    rw [hD i]
    refine (IntervalData.mem_box_grid (k := fun i ↦ (d.2.unop i).len) D (facePoint i)).2 ?_
    change (1 - (r : ℝ)) * α _ + r * β _ ∈ Ioo _ _
    exact ⟨lt_of_lt_of_le (hα _) (by nlinarith [r.2.1, r.2.2, hαβ (facePoint i t)]),
      lt_of_le_of_lt (by nlinarith [r.2.1, r.2.2, hαβ (facePoint i t)]) (hβ _)⟩
  convert isCompact_iUnion hcompact using 1
  ext ⟨y, s⟩
  simp only [mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hyt⟩
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s
    refine ⟨i, (inclLinear 1 N y, t), ⟨?_, ?_⟩, Prod.ext (projLinear_inclLinear y) rfl⟩
    · exact mem_sphereTotal_facePoint_iff.1 hy
    · have hyt' : y.2 0 ∈ segment ℝ (α (facePoint i t)) (β (facePoint i t)) := by
        rwa [segment_eq_Icc (hαβ _)]
      obtain ⟨a, b, ha, hb, hab, he⟩ := hyt'
      refine ⟨(⟨b, hb, by linarith⟩, t), Prod.ext (funext fun n ↦ ?_) rfl⟩
      obtain rfl : n = 0 := Fin.fin_one_eq_zero n
      change (1 - b) * α _ + b * β _ = y.2 0
      rw [← he]
      obtain rfl : a = 1 - b := by linarith
      rfl
  · rintro ⟨i, ⟨e, t⟩, ⟨he, ⟨r, t'⟩, hrt⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
    obtain ⟨htime, rfl⟩ := Prod.ext_iff.1 hrt
    have he' := mem_sphereTotal_facePoint_iff.2 he
    refine ⟨?_, ?_⟩
    · change (inclLinear 1 N (projLinear 1 N e), facePoint i t') ∈ sphereTotal σ
      rwa [inclLinear_projLinear_of_mem (fun p hp ↦ hN _ (mem_sphereTotal_facePoint_iff.2 hp)) he]
    · change e.2 0 ∈ Icc (α (facePoint i t')) (β (facePoint i t'))
      rw [show e.2 0 = (1 - (r : ℝ)) * α (facePoint i t') + r * β (facePoint i t') from
        (congrFun htime 0).symm]
      constructor <;> nlinarith [r.2.1, r.2.2, hαβ (facePoint i t')]

/-- A function smooth along fibres increases along the framings over the boundary in a window. -/
theorem exists_sphereParameter
    (hD : ∀ i, (sphereFace σ i).family.intervals = D.grid (facePoint i))
    (hN : ∀ q ∈ sphereTotal σ, ∀ j, N ≤ j → q.1.1 j = 0)
    (hS : IsTangentField (sphereCoords σ N) (sphereField σ N))
    (hα : ∀ s, D.centre 0 s - D.radius s < α s) (hαβ : ∀ s, α s ≤ β s)
    (hβ : ∀ s, β s < D.centre (Fin.last _) s + D.radius s) :
    ∃ h : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) → ℝ,
      IsSmoothAlongFibres h univ ∧ ∀ q ∈ sphereCoords σ N, q.1.2 0 ∈ Icc (α q.2) (β q.2) →
        0 < fibreDeriv h q (sphereField σ N q) := by
  classical
  have hK := isCompact_sphereCoords_window hD hN hα hαβ hβ
  set K := {q | q ∈ sphereCoords σ N ∧ q.1.2 0 ∈ Icc (α q.2) (β q.2)}
  -- a parameter near each boundary point
  have hloc : ∀ s₀ : BoundaryPoints (l + 1), ∃ (g : (Fin N → ℝ) × (Fin 1 → ℝ) → ℝ)
      (U : Set (BoundaryPoints (l + 1))), ContDiff ℝ ∞ g ∧ IsOpen U ∧ s₀ ∈ U ∧
      ∀ q ∈ K, q.2 ∈ U → 0 < fderiv ℝ g q.1 (sphereField σ N q) := fun s₀ ↦ by
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s₀
    have hbox : Icc (α (facePoint i t)) (β (facePoint i t)) ⊆
        Ioo (((sphereFace σ i).family.intervals 0).lo 0 t)
          (((sphereFace σ i).family.intervals 0).hi (Fin.last _) t) := by
      rw [hD i]
      exact fun x hx ↦ ⟨lt_of_lt_of_le (hα _) hx.1, lt_of_le_of_lt hx.2 (hβ _)⟩
    obtain ⟨N', g₀, hg₀, -, hpos⟩ := exists_smooth_parameter (sphereFace σ i).str
      (hasNoCompactPiece_sphereFace σ i) t isCompact_Icc hbox
    let L : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin N' → ℝ) × (Fin 1 → ℝ) :=
      (projLinear 1 N').comp (inclLinear 1 N)
    have hg : ContDiff ℝ ∞ (g₀ ∘ L) := hg₀.comp L.contDiff
    have hc : ContinuousOn (fun q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1) ↦
        fderiv ℝ (g₀ ∘ L) q.1 (sphereField σ N q)) K :=
      ((hg.continuous_fderiv (by simp)).comp continuous_fst).continuousOn.clm_apply
        (hS.continuousOn.mono fun q hq ↦ hq.1)
    set B := {q | q ∈ K ∧ fderiv ℝ (g₀ ∘ L) q.1 (sphereField σ N q) ≤ 0}
    have hB : IsCompact B := hK.of_isClosed_subset
      (by simpa only [B, inter_def, mem_preimage, mem_Iic] using
        hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) fun q hq ↦ hq.1
    refine ⟨g₀ ∘ L, (Prod.snd '' B)ᶜ, hg, (hB.image continuous_snd).isClosed.isOpen_compl, ?_,
      fun q hq hqU ↦ not_le.1 fun hle ↦ hqU ⟨q, ⟨hq, hle⟩, rfl⟩⟩
    rintro ⟨⟨y, s⟩, ⟨⟨hy, hyt⟩, hle⟩, rfl : s = facePoint i t⟩
    refine hle.not_gt ?_
    have he : (inclLinear 1 N y, t) ∈ (sphereFace σ i).family.total :=
      mem_sphereTotal_facePoint_iff.1 hy
    have hNi : ∀ p ∈ (sphereFace σ i).family.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦
      hN _ (mem_sphereTotal_facePoint_iff.2 hp)
    have hp := hpos ⟨_, he⟩ rfl hyt
    rw [fderiv_comp _ (hg₀.differentiable (by simp) _) L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply]
    change 0 < fderiv ℝ g₀ (L y)
      (projLinear 1 N'
        (inclLinear 1 N (projLinear 1 N (sphereVec σ (inclLinear 1 N y, facePoint i t)))))
    have hv : inclLinear 1 N (projLinear 1 N (sphereVec σ (inclLinear 1 N y, facePoint i t))) =
        (sphereFace σ i).str.vec ⟨_, he⟩ 0 := by
      rw [sphereVec_facePoint]
      exact (inclLinear_projLinear_framingVec _ hNi he).trans (framingVec_of_mem _ he)
    rw [hv]
    exact hp
  choose g U hg hU hsU hpos using hloc
  have : CompactSpace (BoundaryPoints (l + 1)) := compactSpace_boundaryPoints _
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU fun s _ ↦
    mem_iUnion.2 ⟨s, hsU s⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : T ↦ U i)
    (fun i ↦ hU i) fun s hs ↦ by
      obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hT hs)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hsi⟩
  refine ⟨fun q ↦ ∑ i : T, ρ i q.2 * g i q.1, ?_, fun q hq hqt ↦ ?_⟩
  · exact IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : ((Fin N → ℝ) × (Fin 1 → ℝ)) × (T → ℝ) ↦ ∑ i : T, x.2 i * g i x.1)
      (by fun_prop) (φ := fun s i ↦ ρ i s) (continuous_pi fun i ↦ (ρ i).continuous) _
  have hd : HasFDerivAt (fun y ↦ ∑ i : T, ρ i q.2 * g i y)
      (∑ i : T, ρ i q.2 • fderiv ℝ (g i) q.1) q.1 :=
    HasFDerivAt.fun_sum fun i _ ↦
      (((hg i).differentiable (by simp) q.1).hasFDerivAt).const_mul _
  change 0 < fderiv ℝ (fun y ↦ ∑ i : T, ρ i q.2 * g i y) q.1 (sphereField σ N q)
  rw [hd.fderiv, sum_apply]
  have hmem : ∀ i : T, 0 < ρ i q.2 → q.2 ∈ U i := fun i hi ↦
    hρ i (subset_tsupport _ (Function.mem_support.2 hi.ne'))
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ q.2)
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _,
    mul_pos hi (hpos i q ⟨hq, hqt⟩ (hmem i hi))⟩
  rcases (ρ.nonneg j q.2).eq_or_lt with h | h
  · simp [← h]
  · exact (mul_pos h (hpos j q ⟨hq, hqt⟩ (hmem j h))).le

end CobordismLow.DimensionOne
