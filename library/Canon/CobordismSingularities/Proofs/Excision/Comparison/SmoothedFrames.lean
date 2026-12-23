import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedFamily
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedPoints

/-!
# The frames of a smoothing of configurations

At a point of the orthant over the standard stand-in whose foot is in the orthant, the frame at the
foot moved by the projection onto the tangent space is independent: the projection is injective
on the tangent vectors at the foot and sends those without stand-in components to such.

## Main results

* `CobordismSingularities.Excision.linearIndependent_smoothedValue`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open Product (exchange colourIncl colourProj footPoint IsZoneProduct)

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {N : ℕ}

variable (n N) in
/-- Dropping the stand-in, as a linear map. -/
def dropMap : Coords n N →ₗ[ℝ] Ambient n where
  toFun u := dropCoords N u
  map_add' u u' := by simp [dropCoords, Prod.ext_iff, funext_iff, coordPart]
  map_smul' r u := by simp [dropCoords, Prod.ext_iff, funext_iff, coordPart]

variable {S : Set (Coords n N × (Fin l → ℝ))} {g : Coords n N × (Fin l → ℝ) → Coords n N}
  {Z : Set (Coords n N × ((Fin l → ℝ) × I))}
  {P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N}
  {v : ExtSimplex l → ConfigMember X m K} {d₀ : ConfigValue X}
  {G : ParamFamily n n m K (ExtSimplex l)} {z : Coords n N × ((Fin l → ℝ) × I)}

/-- At a foot in the orthant the lifted vectors of the frame are independent tangent vectors. -/
theorem frame_foot (hv : IsConfigFamily v) (hG : G.member = fun s ↦ (v s).base)
    (hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) {x : Coords n N × (Fin l → ℝ)} {β : Fin m}
    (hβ : inclLinear n N x.1 ∈ (v ((ExtSimplex.chart l).symm x.2)).base.part β)
    {u : ConfigValue X}
    (hu : (v ((ExtSimplex.chart l).symm x.2)).value (inclLinear n N x.1) = some u)
    (hpos : ∀ q < k - codim u, 0 ≤ coordPart n (inclLinear n N x.1).1 q) :
    LinearIndependent ℝ (fun d : Fin (n - codim u) ↦ u.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, inclLinear n N (liftCoords N (u.2 d)) = liftVector (u.2 d) ∧
        liftCoords N (u.2 d) ∈ Submodule.span ℝ (tangentConeAt ℝ
          {e | paramIncl N (e, (ExtSimplex.chart l).symm x.2) ∈ G.total} x.1) := by
  obtain ⟨hli, hd⟩ := (hv.member _).frame β _ hβ u hu hpos
  refine ⟨hli, fun d ↦ ?_⟩
  have htot : paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ G.part β :=
    (mem_part_coords_iff hG).2 hβ
  obtain ⟨-, -, -, htan⟩ := chartTotal_facts hGN
  have h := (hd d).1
  rw [← congrArg FamilyMember.union (congrFun hG ((ExtSimplex.chart l).symm x.2))] at h
  have hp := G.paramTangent_total_eq_span (inclLinear n N x.1, (ExtSimplex.chart l).symm x.2)
  have h' : liftVector (u.2 d) ∈
      paramTangent G.total (paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) := by
    rw [paramIncl_eq, hp]
    exact h
  rw [htan x (mem_iUnion.2 ⟨β, htot⟩), Submodule.mem_map] at h'
  obtain ⟨w, hw, hwe⟩ := h'
  have hlift : liftCoords N (u.2 d) = w := by
    rw [liftCoords, ← show inclLinear n N w = liftVector (u.2 d) from hwe]
    exact projLinear_inclLinear w
  exact ⟨hlift ▸ hwe, hlift ▸ hw⟩

/-- **Frames.** At a standard point with foot in the orthant the carried frame is independent. -/
theorem linearIndependent_smoothedValue (hv : IsConfigFamily v)
    (hG : G.member = fun s ↦ (v s).base) (hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    (hS : S = (fun x ↦ paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total)
    (hhead : IsHeadZoneProduct S g Z P)
    (hinj : InjOn (P z) (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2.1) ∈ S} (footPoint g z).1)))
    (hz : z ∈ Z) (hfoot : footPoint g z ∈ S)
    (hstd : IsStandard N (footValue g v d₀ (z.1, z.2.1)) z.1)
    (hpos : ∀ q < k - codim (footValue g v d₀ (z.1, z.2.1)),
      0 ≤ coordPart n (inclLinear n N (footPoint g z).1).1 q) :
    LinearIndependent ℝ fun d : Fin (n - codim (footValue g v d₀ (z.1, z.2.1))) ↦
      (smoothedValue N P (footValue g v d₀) z).2 (d.castLE (Nat.sub_le _ _)) := by
  set u := footValue g v d₀ (z.1, z.2.1)
  obtain ⟨β, hβ'⟩ := mem_iUnion.1 (hS ▸ hfoot : paramIncl N ((footPoint g z).1, _) ∈ G.total)
  have hβ := (mem_part_coords_iff hG).1 hβ'
  obtain ⟨hli, hd⟩ := frame_foot hv hG hGN (x := footPoint g z) hβ
    (value_foot hv (x := (z.1, z.2.1)) hβ) hpos
  -- the projection keeps the vectors without stand-in components
  obtain ⟨-, -, hblock, -⟩ := hhead.exchange_mem z hz (by norm_num) (footPoint g z).1 hfoot
    (by norm_num) rfl rfl
  simp only [hhead.exchange_self Product.isSplitting_colour hz (by norm_num)] at hblock
  have hzero : ∀ a q, ¬(n + 2 ≤ q ∧ q - (n + 2) ∈ univ) → (inclLinear n N
      (P z (colourIncl (coordColour n N univ) (fun _ ↦ true) true a))).1 q = 0 := fun a q hq ↦ by
    rw [hblock]
    by_cases hqN : q < N
    · have hc : coordColour n N univ ⟨q, hqN⟩ ≠ true := by simpa [coordColour] using hq
      simp [inclLinear, hqN, Product.colourIncl_apply, hc]
    · simp [inclLinear, hqN]
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  refine hli c ?_
  let L : Fin (n - codim u) → Coords n N := fun d ↦ liftCoords N (u.2 (d.castLE (Nat.sub_le _ _)))
  have hsum : dropMap n N (∑ d, c d • L d) = ∑ d, c d • u.2 (d.castLE (Nat.sub_le _ _)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul]
    refine congrArg _ (Prod.ext (funext fun p ↦ ?_) ?_)
    · show coordPart n (inclLinear n N (L d)).1 p = _
      rw [(hd _).1]
      simp [coordPart, liftVector, u]
    · show (L d).2 = _
      simpa [inclLinear, liftVector] using congrArg Prod.snd (hd (d.castLE (Nat.sub_le _ _))).1
  have hPz : dropMap n N (P z (∑ d, c d • L d)) = 0 := by
    rw [map_sum (P z), map_sum (dropMap n N), ← hc]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul (P z), map_smul (dropMap n N)]
    show c d • dropCoords N (P z (L d)) = c d • dropCoords N (P (standardPoint N u z.1, z.2) (L d))
    rw [SmoothedConfig.standardPoint_eq_self hstd]
  have hhead' : ∀ q, ¬(n + 2 ≤ q ∧ q - (n + 2) ∈ univ) →
      (inclLinear n N (∑ d, c d • L d)).1 q = 0 := fun q hq ↦ by
    have hq' : q < n + 2 := by simpa using hq
    rw [map_sum, Prod.fst_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [map_smul, show inclLinear n N (L d) = liftVector (u.2 (d.castLE (Nat.sub_le _ _))) from
      (hd _).1]
    simp [liftVector, hq']
  have hmem : ∑ d, c d • L d ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, z.2.1) ∈ S} (footPoint g z).1) :=
    hS ▸ Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hd _).2
  generalize ∑ d, c d • L d = T at hsum hPz hhead' hmem
  have hin : ∀ (w : Coords n N) (q : Fin N), (inclLinear n N w).1 q = w.1 q := fun w q ↦ by
    simp [inclLinear, q.isLt]
  have hincl : colourIncl (coordColour n N univ) (fun _ ↦ true) true
      (colourProj (coordColour n N univ) (fun _ ↦ true) true T) = T := by
    rw [Product.colourIncl_apply, Product.colourProj_apply]
    refine Prod.ext (funext fun q ↦ ?_) (funext fun _ ↦ by simp)
    by_cases hq : n + 2 ≤ (q : ℕ)
    · simp [coordColour, hq]
    · simpa [coordColour, hq, hin] using (hhead' q fun h ↦ hq h.1).symm
  have hPzero : P z T = 0 := by
    refine Prod.ext (funext fun q ↦ ?_) ?_
    · rw [← hin]
      by_cases hq : n + 2 ≤ (q : ℕ)
      · have h : coordPart n (inclLinear n N (P z T)).1 ((q : ℕ) - (n + 2)) = 0 :=
          congrFun (congrArg Prod.fst hPz) ((q : ℕ) - (n + 2))
        simpa [coordPart, Nat.add_sub_cancel' hq] using h
      · have h := hzero (colourProj (coordColour n N univ) (fun _ ↦ true) true T) q
          (fun h ↦ hq h.1)
        rwa [hincl] at h
    · exact (congrArg Prod.snd hPz :)
  rw [← hsum, hinj hmem (Submodule.zero_mem _) (hPzero.trans (map_zero _).symm), map_zero]

end CobordismSingularities.Excision
