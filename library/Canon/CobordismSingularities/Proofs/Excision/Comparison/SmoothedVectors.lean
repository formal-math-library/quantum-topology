import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedFrames
import Canon.CobordismSingularities.Proofs.Excision.DecodeCollar

/-!
# The carried vectors over cones

The vectors of a frame use only the coordinates of their stratum.  So in a zone of a smoothing
around a stratum the projection takes a vector over a cone on a link to the vector over the same
point of the cone on the moved frame: it fixes the radial and link components and moves the
components along the frame as at the slice.

## Main definitions

* `CobordismSingularities.Excision.liftMap`: lifting into coordinates, as a linear map.

## Main results

* `CobordismSingularities.Excision.fst_eq_zero_of_mem_span`
* `CobordismSingularities.Excision.frame_coord_eq_zero`
* `CobordismSingularities.Excision.dropCoords_proj_coneMap`
* `CobordismSingularities.Excision.exists_isConeFrame`
-/

open Bundle Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open Product (colourIncl colourProj footPoint IsZoneProduct)

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {N : ℕ}

variable (n N) in
/-- Lifting a vector of the double into coordinates. -/
def liftMap : Ambient n →ₗ[ℝ] Coords n N :=
  (projLinear n N).toLinearMap ∘ₗ liftLinear n

/-- The value of the lift. -/
theorem liftMap_apply (u : Ambient n) : liftMap n N u = liftCoords N u :=
  rfl

/-- A vector read back from its lift. -/
theorem dropCoords_liftCoords {u : Ambient n}
    (hu : inclLinear n N (liftCoords N u) = liftVector u) : dropCoords N (liftCoords N u) = u := by
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · show coordPart n (inclLinear n N (liftCoords N u)).1 p = _
    rw [hu]
    simp [coordPart, liftVector]
  · show (liftCoords N u).2 = _
    simpa [inclLinear, liftVector] using congrArg Prod.snd hu

/-- **A coordinate that vanishes on a set vanishes on its tangent vectors.** -/
theorem fst_eq_zero_of_mem_span {M : Set (Coords n N)} {x : Coords n N} (hx : x ∈ M) {p : ℕ}
    (hnear : ∀ᶠ e in 𝓝 x, e ∈ M → coordPart n (inclLinear n N e).1 p = 0) {u : Ambient n}
    (hincl : inclLinear n N (liftCoords N u) = liftVector u)
    (hmem : liftCoords N u ∈ Submodule.span ℝ (tangentConeAt ℝ M x)) : u.1 p = 0 := by
  set f : Coords n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (n + 2 + p)).comp
      ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)).comp (inclLinear n N))
  have hle : Submodule.span ℝ (tangentConeAt ℝ M x) ≤ LinearMap.ker f.toLinearMap := by
    obtain ⟨T, hT, hTM⟩ := hnear.exists_mem
    refine Submodule.span_le.2 fun y hy ↦ ?_
    rw [← tangentConeAt_inter_nhds hT] at hy
    have h := f.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hy
    have h' : f y ∈ tangentConeAt ℝ ({0} : Set ℝ) (f x) :=
      tangentConeAt_mono (by rintro _ ⟨e, he, rfl⟩; exact hTM e he.2 he.1) h
    by_contra hne
    exact hne (tangentConeAt_subset_zero (fun hacc ↦ by
      rw [accPt_iff_nhds] at hacc
      have h0 : f x = 0 := hTM _ (mem_of_mem_nhds hT) hx
      obtain ⟨y, ⟨-, hy⟩, hyne⟩ := hacc univ univ_mem
      exact hyne (by rw [mem_singleton_iff.1 hy, h0])) h')
  have h : f (liftCoords N u) = 0 := hle hmem
  simp only [f, ContinuousLinearMap.comp_apply, hincl] at h
  simpa [liftVector] using h

/-- **The vectors of a frame use the coordinates of their stratum.** -/
theorem frame_coord_eq_zero {v : ExtSimplex l → ConfigMember X m K}
    {G : ParamFamily n n m K (ExtSimplex l)} (hv : IsConfigFamily v)
    (hG : G.member = fun s ↦ (v s).base) (hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    {x : Coords n N × (Fin l → ℝ)} {β : Fin m}
    (hβ : inclLinear n N x.1 ∈ (v ((ExtSimplex.chart l).symm x.2)).base.part β)
    {u : ConfigValue X}
    (hu : (v ((ExtSimplex.chart l).symm x.2)).value (inclLinear n N x.1) = some u)
    (hpos : ∀ q < k - codim u, 0 ≤ coordPart n (inclLinear n N x.1).1 q) (d : Fin n) {p : ℕ}
    (hp : p ∉ stratumCoords k (codim u)) : (u.2 d).1 p = 0 := by
  obtain ⟨hincl, hmem⟩ := (frame_foot hv hG hGN hβ hu hpos).2 d
  refine fst_eq_zero_of_mem_span (M := {e | paramIncl N (e, (ExtSimplex.chart l).symm x.2) ∈
    G.total}) (mem_iUnion.2 ⟨β, (mem_part_coords_iff hG).2 hβ⟩) ?_ hincl hmem
  have htag : (inclLinear n N x.1).1 0 = codim u := ((hv.member _).standIn β _ hβ u hu).tag
  have hc : Continuous fun e : Coords n N ↦ (inclLinear n N e).1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp (inclLinear n N).continuous)
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds
      (show (codim u : ℝ) - 1 < (inclLinear n N x.1).1 0 by rw [htag]; linarith)),
    hc.continuousAt.eventually (eventually_lt_nhds
      (show (inclLinear n N x.1).1 0 < (codim u : ℝ) + 1 by rw [htag]; linarith))] with e h₁ h₂ he
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 he
  have hβ'' := (mem_part_coords_iff hG).1 hβ'
  obtain ⟨w, -, hw⟩ := hv.fieldFamily.exists_value
  have hval := (hw ⟨(inclLinear n N e, _), mem_iUnion.2 ⟨β', hβ''⟩⟩).1
  have ht := ((hv.member _).standIn β' _ hβ'' _ hval).tag
  rw [ht] at h₁ h₂
  set u' := w ⟨(inclLinear n N e, _), mem_iUnion.2 ⟨β', hβ''⟩⟩
  have heq : codim u' = codim u := by
    have e₁ : (codim u : ℕ) < codim u' + 1 := by
      exact_mod_cast (show (codim u : ℝ) < codim u' + 1 by linarith)
    have e₂ : (codim u' : ℕ) < codim u + 1 := by exact_mod_cast h₂
    omega
  exact (hv.member _).support β' _ hβ'' u' hval p (heq ▸ hp)

variable {i : Fin k} {z : Coords n N × ((Fin l → ℝ) × I)}
  {P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N}

/-- **Cone vectors move with the frame.** Where the projection is a block for the coordinates of
the stratum, the same on the first piece as at the slice `w'` and fixing the other component of
the vector, the vector over a cone on a frame goes to the one on the moved frame. -/
theorem dropCoords_proj_coneMap (hi : (i : ℕ) < n) {w' : Coords n N × ((Fin l → ℝ) × I)}
    {fr : Fin n → Ambient n} (hfr : ∀ q, inclLinear n N (liftCoords N (fr q)) = liftVector (fr q))
    (hfr₀ : ∀ q, ∀ p ∉ stratumCoords k ((i : ℕ) + 1), (fr q).1 p = 0)
    (hex : ∀ a, P z (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true)
        true a) =
      P w' (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) true a))
    {e : Ambient n}
    (hu : inclLinear n N (liftCoords N (coneMap hi fr e)) = liftVector (coneMap hi fr e))
    (hfix : P z (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
        (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
          (liftCoords N (coneMap hi fr e)))) =
      colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
        (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
          (liftCoords N (coneMap hi fr e)))) :
    dropCoords N (P z (liftCoords N (coneMap hi fr e))) =
      coneMap hi (fun q ↦ dropCoords N (P w' (liftCoords N (fr q)))) e := by
  set c := coordColour n N (stratumCoords k ((i : ℕ) + 1))
  let B : Ambient n := (Pi.single (radialCoord k i) (e.2 ⟨i, hi⟩) + linkEmb k i e.1, 0)
  let co : Fin (n - ((i : ℕ) + 1)) → ℝ := fun q ↦ e.2 ⟨(i : ℕ) + 1 + q, by omega⟩
  have hcone : ∀ f : Fin n → Ambient n,
      coneMap hi f e = B + ∑ q, co q • f (q.castLE (Nat.sub_le _ _)) := fun _ ↦ rfl
  set L := liftMap n N
  have hB0 : colourProj c (fun _ ↦ true) true (L B) = 0 := by
    rw [Product.colourProj_apply]
    refine Prod.ext (funext fun q ↦ ?_) (funext fun d ↦ ?_)
    · obtain ⟨hq₁, hq₂⟩ : n + 2 ≤ (q.1 : ℕ) ∧
          (q.1 : ℕ) - (n + 2) ∈ stratumCoords k ((i : ℕ) + 1) := by
        simpa [c, coordColour] using q.2
      have hne : (q.1 : ℕ) - (n + 2) ≠ radialCoord k i := fun h ↦ radialCoord_notMem i (h ▸ hq₂)
      simp [L, liftMap_apply, liftCoords, projLinear, liftVector, B, not_lt.2 hq₁,
        Pi.single_eq_of_ne hne, linkEmb_eq_zero i _ hq₂]
    · simp [L, liftMap_apply, liftCoords, projLinear, liftVector, B]
  have hA : ∀ q, colourIncl c (fun _ ↦ true) true (colourProj c (fun _ ↦ true) true (L (fr q))) =
      L (fr q) := fun q ↦ by
    rw [Product.colourIncl_apply, Product.colourProj_apply]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun _ ↦ by simp)
    by_cases hr : c r = true
    · simp [hr]
    · simp only [Bool.not_eq_true] at hr
      simp only [dif_neg (show c r ≠ true by simp [hr])]
      simp only [L, liftMap_apply, liftCoords, projLinear, liftVector]
      by_cases hr' : (r : ℕ) < n + 2
      · simp [hr']
      · simp [hr', hfr₀ q _ (by simpa [c, coordColour, not_lt.1 hr'] using hr)]
  have hsum : L (coneMap hi fr e) = L B + ∑ q, co q • L (fr (q.castLE (Nat.sub_le _ _))) := by
    rw [hcone, map_add, map_sum]
    simp
  have htrue : colourIncl c (fun _ ↦ true) true
      (colourProj c (fun _ ↦ true) true (L (coneMap hi fr e))) =
        ∑ q, co q • L (fr (q.castLE (Nat.sub_le _ _))) := by
    rw [hsum, map_add, hB0, zero_add, map_sum, map_sum]
    simp [hA]
  have hsplit := (Product.isSplitting_colour (c := c) (c' := fun _ : Fin n ↦ true)).sum_eq
    (L (coneMap hi fr e))
  rw [Fintype.sum_bool, htrue] at hsplit
  have hBeq : colourIncl c (fun _ ↦ true) false
      (colourProj c (fun _ ↦ true) false (L (coneMap hi fr e))) = L B := by
    rw [eq_sub_of_add_eq' hsplit, hsum, add_sub_cancel_right]
  have hP : P z (L (coneMap hi fr e)) =
      L B + ∑ q, co q • P w' (L (fr (q.castLE (Nat.sub_le _ _)))) := by
    have hPA : ∀ q, P z (L (fr q)) = P w' (L (fr q)) := fun q ↦ by
      rw [← hA q]
      exact hex _
    rw [hsum, map_add, map_sum]
    simp only [map_smul, hPA]
    congr 1
    rw [← hBeq]
    exact hfix
  have hdB : dropCoords N (L B) = B := by
    have h₁ : dropMap n N (L (coneMap hi fr e)) = coneMap hi fr e := dropCoords_liftCoords hu
    rw [hsum, map_add, map_sum, hcone] at h₁
    have h₂ : ∀ q, dropMap n N (L (fr q)) = fr q := fun q ↦ dropCoords_liftCoords (hfr q)
    simp only [map_smul, h₂] at h₁
    exact add_right_cancel h₁
  show dropMap n N (P z (L (coneMap hi fr e))) = _
  rw [hP, map_add, map_sum, hcone]
  exact congrArg₂ (· + ·) hdB (Finset.sum_congr rfl fun q _ ↦ map_smul (dropMap n N) _ _)

/-- Cone vectors exist over every frame at every point of a link. -/
theorem exists_isConeFrame (hi : (i : ℕ) < n) {x : X.Label i.succ} (hlink : X.IsLink i x)
    {j : Fin ((i : ℕ) + 1)} {zE : _} (hE : zE ∈ X.link i x j) (fr : Fin n → Ambient n) :
    ∃ u, IsConeFrame i x j zE.1.1 fr u := by
  obtain ⟨vE, hvE⟩ := exists_linkFrame hlink hE
  have hproj : zE.2.proj = vE.1 := ((hvE zE.1.2 zE.2).1 hE).1
  refine ⟨fun d ↦ if hd : (d : ℕ) < n - (j : ℕ) then coneMap hi fr
    (∑ q : Fin (n - (j : ℕ)), (EuclideanSpace.single (⟨d, hd⟩ : Fin (n - (j : ℕ))) (1 : ℝ)) q •
      vE.2 (q.castLE (Nat.sub_le _ _))) else 0, fun d ↦ ?_⟩
  by_cases hd : (d : ℕ) < n - (j : ℕ)
  · simp only [dif_pos hd]
    exact (isConeVector_iff hi hlink).2
      ⟨((zE.1.1, _), ⟨zE.2.proj, EuclideanSpace.single (⟨d, hd⟩ : Fin (n - (j : ℕ))) (1 : ℝ)⟩),
        (hvE _ _).2 ⟨hproj, rfl⟩, rfl, rfl, rfl⟩
  · simp only [dif_neg hd]

end CobordismSingularities.Excision
