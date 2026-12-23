import Canon.CobordismSingularities.Proofs.Excision.Comparison.MemberInputs
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedData
import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedVectors

/-!
# The bands of a smoothing of configurations

Where a smoothing keeps the zone of a band and the collars at the times of the feet are exact, a
point of the band lies over its slice, a point of the smoothing over the slice of the foot, and
every cone over a point of the stratum is in the smoothing, over the cone at the foot.  The values
are the cones on the moved frames, so the smoothing has exact collars.

## Main results

* `CobordismSingularities.Excision.band_split`, `band_glue`
* `CobordismSingularities.Excision.exists_band_footValue`: the bands.
-/

open Bundle Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open Product (exchange colourIncl colourProj footPoint IsZoneProduct)

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {N : ℕ}

/-- The slice of a point in coordinates. -/
def sliceCoords (k j : ℕ) (w : Coords n N) : Coords n N :=
  projLinear n N (bandSlice n k j (inclLinear n N w).1, w.2)

/-- The coordinates of a slice. -/
theorem inclLinear_sliceCoords (hN : n + 2 ≤ N) (j : ℕ) (w : Coords n N) :
    inclLinear n N (sliceCoords k j w) = (bandSlice n k j (inclLinear n N w).1, w.2) :=
  inclLinear_projLinear_bandSlice hN j w

/-- Slices see only the coordinates of their stratum. -/
theorem bandSlice_congr {j : ℕ} {y y' : ℕ → ℝ}
    (h : ∀ p ∈ stratumCoords k j, coordPart n y p = coordPart n y' p) :
    bandSlice n k j y = bandSlice n k j y' := by
  rw [bandSlice, bandSlice, indicator_congr h]

/-- A point over the standard stand-in which uses only the coordinates of the stratum is its
slice. -/
theorem bandSlice_eq_self {j : ℕ} {y : ℕ → ℝ}
    (h₁ : ∀ q < n + 2, y q = placeCoord n j (coordPart n y) q)
    (h₂ : ∀ p ∉ stratumCoords k j, coordPart n y p = 0) : bandSlice n k j y = y := by
  funext q
  by_cases hq : q < n + 2
  · rw [h₁ q hq]
    simp [bandSlice, placeCoord, hq]
  · simp only [bandSlice, placeCoord, if_neg hq]
    by_cases hp : q - (n + 2) ∈ stratumCoords k j
    · simp [indicator_of_mem hp, coordPart, Nat.add_sub_cancel' (not_lt.1 hq)]
    · rw [indicator_of_notMem hp]
      simpa [coordPart, Nat.add_sub_cancel' (not_lt.1 hq)] using (h₂ _ hp).symm

/-- Points with the same times and coordinates of a stratum have the same first component. -/
theorem colourProj_true_eq {s : Set ℕ} {a b : Coords n N} (h₂ : a.2 = b.2)
    (h₁ : ∀ p ∈ s, coordPart n (inclLinear n N a).1 p = coordPart n (inclLinear n N b).1 p) :
    colourProj (coordColour n N s) (fun _ ↦ true) true a =
      colourProj (coordColour n N s) (fun _ ↦ true) true b := by
  rw [Product.colourProj_apply, Product.colourProj_apply]
  refine Prod.ext (funext fun q ↦ ?_) (funext fun d ↦ by rw [h₂])
  have hq := q.2
  simp only [coordColour, decide_eq_true_eq] at hq
  simpa [coordPart, inclLinear, Nat.add_sub_cancel' hq.1, q.1.isLt] using h₁ _ hq.2

/-- The time of a point in coordinates. -/
theorem inclLinear_snd (w : Coords n N) : (inclLinear n N w).2 = w.2 := by
  simp [inclLinear]

variable {S : Set (Coords n N × (Fin l → ℝ))} {g : Coords n N × (Fin l → ℝ) → Coords n N}
  {Z : Set (Coords n N × ((Fin l → ℝ) × I))}
  {P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N}
  {v : ExtSimplex l → ConfigMember X m K} {d₀ : ConfigValue X}
  {G : ParamFamily n n m K (ExtSimplex l)} {U : Fin m → Set (Coords n N × (Fin l → ℝ))}
  {i : Fin k} {φ : Coords n N × (Fin l → ℝ) → ℝ} {Λ : Type*}
  {lam : Coords n N × (Fin l → ℝ) → Λ}

variable (hv : IsConfigFamily v) (hG : G.member = fun s ↦ (v s).base)
  (hGN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) (hk : k ≤ n) (hN : n + 2 ≤ N)
  (hlink : ∀ i x, X.IsLink i x)
  (hSdef : S = (fun x ↦ paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total)
  (hfoot : ∀ z ∈ Z, footPoint g z ∈ S) (hUd : Pairwise (Function.onFun Disjoint U))
  (hSU : ∀ β (q : Coords n N × (Fin l → ℝ)),
    inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β → q ∈ U β)
  (hnear : ∀ z ∈ Z, ∃ β, footPoint g z ∈ U β ∧ (z.1, z.2.1) ∈ U β)
  (hpos : ∀ z ∈ Z, IsStandard N (footValue g v d₀ (z.1, z.2.1)) z.1 →
    ∀ q < k - codim (footValue g v d₀ (z.1, z.2.1)),
      0 ≤ coordPart n (inclLinear n N (footPoint g z).1).1 q)
  (hzone : IsZoneProduct S g Z P
    (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true)
    (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true) φ lam)
  (hφ₀ : ∀ p ∈ S, coordTag p = (i : ℕ) + 1 → φ p < 1 / 4)
  (hlam : ∀ p ∈ S, ∀ p' ∈ S, φ p < 1 / 4 → φ p' < 1 / 4 → ∀ β (vS vS' : ConfigValue X),
    (bandSlice n k ((i : ℕ) + 1) (inclLinear n N p.1).1, p.1.2) ∈
        (v ((ExtSimplex.chart l).symm p.2)).base.part β →
    (v ((ExtSimplex.chart l).symm p.2)).value
        (bandSlice n k ((i : ℕ) + 1) (inclLinear n N p.1).1, p.1.2) = some vS →
    (bandSlice n k ((i : ℕ) + 1) (inclLinear n N p'.1).1, p'.1.2) ∈
        (v ((ExtSimplex.chart l).symm p'.2)).base.part β →
    (v ((ExtSimplex.chart l).symm p'.2)).value
        (bandSlice n k ((i : ℕ) + 1) (inclLinear n N p'.1).1, p'.1.2) = some vS' →
    vS.1 = vS'.1 → lam p = lam p')

include hG hSdef in
/-- The smoothed family is the family of the parts of the members. -/
theorem isMemberSet_preimage : IsMemberSet S v := fun q ↦ by
  rw [hSdef]
  exact mem_iUnion.trans (exists_congr fun β ↦ mem_part_coords_iff hG)

include hzone hfoot in
/-- Deep in the zone the projection is a block, fixing the other components of the tangent vectors
at the foot. -/
theorem block_self {z : Coords n N × ((Fin l → ℝ) × I)} (hz : z ∈ Z)
    (hφ : φ (footPoint g z) < 1 / 4) :
    (∀ a, P z (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true)
        true a) =
      colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) true
        (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) true
          (P z (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true)
            true a)))) ∧
      ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2.1) ∈ S} (footPoint g z).1),
        P z (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
          (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false w)) =
        colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
          (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) (fun _ ↦ true) false
            w) := by
  obtain ⟨-, -, h₁, h₂⟩ := hzone.exchange_mem z hz hφ (footPoint g z).1 (hfoot z hz) hφ rfl rfl
  simp only [hzone.exchange_self Product.isSplitting_colour hz hφ] at h₁ h₂
  exact ⟨h₁, h₂⟩

include hv hG hGN hk hN hlink hSdef hfoot hUd hSU hnear hpos hzone hφ₀ hlam in
/-- **Splitting.** A standard point of a band over a time whose foot has an exact collar lies over
a point of the stratum of codimension `i + 1` in the smoothing, with the value of a cone. -/
theorem band_split {z : Coords n N × ((Fin l → ℝ) × I)} (hz : z ∈ Z) {β : Fin m}
    (hzU : (z.1, z.2.1) ∈ U β) (hle : codim (footValue g v d₀ (z.1, z.2.1)) ≤ i)
    (hstd : IsStandard N (footValue g v d₀ (z.1, z.2.1)) z.1) {c : ℝ}
    (hlt : coordPart n (inclLinear n N z.1).1 (radialCoord k i) < c)
    (hcol : IsCollarAt (v ((ExtSimplex.chart l).symm z.2.1)) β i (footPoint g z).1.2 c)
    (hφ : φ (footPoint g z) < 1 / 4) :
    ∃ w' : Coords n N, (w', z.2) ∈ Z ∧ (w', z.2.1) ∈ U β ∧ w'.2 = z.1.2 ∧
      IsStandard N (footValue g v d₀ (w', z.2.1)) w' ∧ ∃ x : X.Label i.succ,
      (footValue g v d₀ (w', z.2.1)).1.ofTopology = ⟨i.succ, x⟩ ∧ ∃ j : Fin ((i : ℕ) + 1),
      ∃ zE ∈ X.link i x j, ∃ a : ℝ, 0 ≤ a ∧
        coordPart n (inclLinear n N z.1).1 = Pi.single (radialCoord k i) a +
          linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N w').1 ∧
        (footValue g v d₀ (z.1, z.2.1)).1.ofTopology =
          ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
        ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
          IsConeVector X i x j zE.1.1 (smoothedValue N P (footValue g v d₀) (w', z.2)).2 ⟨d, hd⟩
            ((smoothedValue N P (footValue g v d₀) z).2 d)
          else (smoothedValue N P (footValue g v d₀) z).2 d = 0 := by
  have hik := i.isLt
  have hi : (i : ℕ) < n := hik.trans_le hk
  have hS := isMemberSet_preimage hG hSdef
  set u := footValue g v d₀ (z.1, z.2.1)
  set e := inclLinear n N (footPoint g z).1 with he_def
  set sl := stratumCoords k ((i : ℕ) + 1)
  have hβ := (mem_nhds_part_iff hUd hSU hS hfoot hnear hz).1 hzU
  have hval := value_foot hv (x := (z.1, z.2.1)) (d₀ := d₀) hβ
  have het : e.2 = (footPoint g z).1.2 := inclLinear_snd _
  have hB : ∀ p ∉ sl, coordPart n (inclLinear n N z.1).1 p = coordPart n e.1 p := fun p hp ↦
    inclLinear_eq_foot_of_notMem (hzone.proj_false z hz hφ) fun h ↦ hp (by simpa using h.2)
  have hrad : radialCoord k i < k - codim u := by simp only [radialCoord]; omega
  have hlte : |coordPart n e.1 (radialCoord k i)| < c := by
    rw [← hB _ (radialCoord_notMem i), abs_of_nonneg (hstd.2 _ hrad)]
    exact hlt
  obtain ⟨vS, x, hx, hσ, hσv, j, zE, hE, a, ha, hl, hu, hfold⟩ :=
    (hv.member _).exists_cone_of_band hi (het.symm ▸ hcol) hβ hval hle hlte
  set w₀ := sliceCoords k ((i : ℕ) + 1) (footPoint g z).1
  have hw₀ : inclLinear n N w₀ = (bandSlice n k ((i : ℕ) + 1) e.1, e.2) := by
    rw [het]; exact inclLinear_sliceCoords hN _ _
  have hw₀t : w₀.2 = (footPoint g z).1.2 := by
    rw [← inclLinear_snd w₀, hw₀, ← het]
  have hw₀S : (w₀, z.2.1) ∈ S := (hS _).2 ⟨β, by rw [hw₀]; exact hσ⟩
  have hφw : φ (w₀, z.2.1) < 1 / 4 := hφ₀ _ hw₀S (by
    show (inclLinear n N w₀).1 0 = _
    rw [hw₀]
    simp [bandSlice, placeCoord])
  have hsl : bandSlice n k ((i : ℕ) + 1) (bandSlice n k ((i : ℕ) + 1) e.1) =
      bandSlice n k ((i : ℕ) + 1) e.1 :=
    bandSlice_congr fun p hp ↦ coordPart_bandSlice_of_mem _ hp
  obtain ⟨hwZ, hwfoot, hblock, -⟩ := hzone.exchange_mem z hz hφ w₀ hw₀S hφw
    (hlam _ hw₀S _ (hfoot z hz) hφw hφ β vS vS (by rw [hw₀, hsl, hw₀t, ← het]; exact hσ)
      (by rw [hw₀, hsl, hw₀t, ← het]; exact hσv)
      (by rw [← het]; exact hσ) (by rw [← het]; exact hσv) rfl)
    (colourProj_true_eq hw₀t fun p hp ↦ by rw [hw₀]; exact coordPart_bandSlice_of_mem _ hp)
  set w' := exchange (colourIncl (coordColour n N sl) fun _ ↦ true)
    (colourProj (coordColour n N sl) fun _ ↦ true) true w₀ z.1
  have hw' : inclLinear n N w' =
      (exchangeCoord n sl (bandSlice n k ((i : ℕ) + 1) e.1) (inclLinear n N z.1).1, z.1.2) := by
    rw [inclLinear_exchange_true, hw₀]
  have hwf : w' - g (w', z.2.1) = w₀ := congrArg Prod.fst hwfoot
  have hwv : footValue g v d₀ (w', z.2.1) = vS := by
    have h := value_foot hv (x := (w', z.2.1)) (g := g) (d₀ := d₀) (β := β)
      (by rw [hwf, hw₀]; exact hσ)
    rw [hwf, hw₀, hσv] at h
    exact (Option.some_injective _ h).symm
  have hcS : codim vS = (i : ℕ) + 1 := by rw [codim, hx]; simp
  have hstd' : IsStandard N vS w' := by
    refine ⟨funext fun q ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hw', hcS]
      by_cases hq : q < n + 2
      · simp [exchangeCoord, bandSlice, placeCoord, hq, not_le.2 hq]
      · simp [placeCoord, hq, coordPart, Nat.add_sub_cancel' (not_lt.1 hq)]
    · rw [hcS] at hq
      rw [hw', coordPart_exchange_of_mem _ _ (Or.inl hq : q ∈ sl)]
      exact hstd.2 q (by omega)
  have hposσ : ∀ q < k - codim vS, 0 ≤ coordPart n (inclLinear n N w₀).1 q := fun q hq ↦ by
    rw [hcS] at hq
    rw [hw₀, coordPart_bandSlice_of_mem _ (Or.inl hq : q ∈ sl)]
    exact hpos z hz hstd q (show q < k - codim u by omega)
  refine ⟨w', hwZ, (mem_nhds_part_iff hUd hSU hS hfoot hnear (z := (w', z.2)) hwZ).2
    (by rw [hwfoot, hw₀]; exact hσ), by rw [← inclLinear_snd w', hw'], hwv ▸ hstd', x,
    hwv.symm ▸ hx, j, zE, hE, a, ha, funext fun p ↦ ?_, hl, fun d ↦ ?_⟩
  · simp only [Pi.add_apply]
    by_cases hp : p ∈ sl
    · rw [linkEmb_eq_zero i _ hp,
        Pi.single_eq_of_ne fun h : p = radialCoord k i ↦ radialCoord_notMem i (h ▸ hp),
        hw', coordPart_exchange_of_mem _ _ hp]
      ring
    · have h := congrFun hfold p
      simp only [Pi.add_apply, (hv.member _).foldedCoord_eq_zero hσ hσv hcS hp, add_zero] at h
      rw [hw', coordPart_exchange_of_notMem _ _ hp, ← h, hB p hp]
      have h0 : coordPart n (bandSlice n k ((i : ℕ) + 1) e.1) p = 0 := by
        rw [bandSlice, coordPart_placeCoord, indicator_of_notMem hp]
      rw [h0, add_zero]
      unfold foldedCoord fold
      split
      · exact (abs_of_nonneg (hpos z hz hstd p ‹_›)).symm
      · rfl
  -- the vectors
  obtain ⟨hself, hfix⟩ := block_self hfoot hzone hz hφ
  obtain ⟨-, hfr⟩ := frame_foot hv hG hGN (x := (w₀, z.2.1)) (β := β)
    (by rw [hw₀]; exact hσ) (u := vS) (by rw [hw₀]; exact hσv) hposσ
  obtain ⟨-, hfre⟩ := frame_foot hv hG hGN (x := footPoint g z) hβ hval (hpos z hz hstd)
  have hfr₀ : ∀ q, ∀ p ∉ sl, (vS.2 q).1 p = 0 := fun q p hp ↦
    frame_coord_eq_zero hv hG hGN (x := (w₀, z.2.1)) (β := β) (by rw [hw₀]; exact hσ) (u := vS)
      (by rw [hw₀]; exact hσv) hposσ q (hcS.symm ▸ hp)
  have hsv : ∀ d, (smoothedValue N P (footValue g v d₀) z).2 d =
      dropCoords N (P z (liftCoords N (u.2 d))) := fun d ↦ by
    show dropCoords N (P (standardPoint N u z.1, z.2) _) = _
    rw [SmoothedConfig.standardPoint_eq_self hstd]
  have hsv' : (smoothedValue N P (footValue g v d₀) (w', z.2)).2 =
      fun q ↦ dropCoords N (P (w', z.2) (liftCoords N (vS.2 q))) := funext fun q ↦ by
    show dropCoords N (P (standardPoint N (footValue g v d₀ (w', z.2.1)) w', z.2)
      (liftCoords N ((footValue g v d₀ (w', z.2.1)).2 q))) = _
    rw [hwv, SmoothedConfig.standardPoint_eq_self hstd']
  have hud := hu d
  rw [hsv]
  by_cases hd : (d : ℕ) < n - (j : ℕ)
  · rw [dif_pos hd] at hud ⊢
    obtain ⟨zE', hE', hxe, hsnd, hcone⟩ := (isConeVector_iff hi (hlink i x)).1 hud
    refine (isConeVector_iff hi (hlink i x)).2 ⟨zE', hE', hxe, hsnd, ?_⟩
    rw [hsv', hcone]
    refine dropCoords_proj_coneMap (w' := (w', z.2)) hi (fun q ↦ (hfr q).1) hfr₀
      (fun b ↦ (hself b).trans (hblock b).symm) (hcone ▸ (hfre d).1) (hfix _ ?_)
    rw [← hcone]
    exact hSdef ▸ (hfre d).2
  · rw [dif_neg hd] at hud ⊢
    rw [hud, ← liftMap_apply, map_zero, map_zero]
    exact (dropMap n N).map_zero

include hv hG hGN hk hN hlink hSdef hfoot hUd hSU hnear hpos hzone hφ₀ hlam in
/-- **Gluing.** The cones over a standard point of the stratum of codimension `i + 1`, over a time
whose foot has an exact collar, are in the smoothing, with the value of the cone. -/
theorem band_glue {z : Coords n N × ((Fin l → ℝ) × I)} (hz : z ∈ Z) {β : Fin m}
    (hzU : (z.1, z.2.1) ∈ U β) (hstd : IsStandard N (footValue g v d₀ (z.1, z.2.1)) z.1)
    {x : X.Label i.succ} (hx : (footValue g v d₀ (z.1, z.2.1)).1.ofTopology = ⟨i.succ, x⟩)
    {j : Fin ((i : ℕ) + 1)} {zE : _} (hE : zE ∈ X.link i x j) {a : ℝ} (ha : 0 ≤ a) {c : ℝ}
    (hlt : (Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 +
      coordPart n (inclLinear n N z.1).1 : ℕ → ℝ) (radialCoord k i) < c)
    (hcol : IsCollarAt (v ((ExtSimplex.chart l).symm z.2.1)) β i (footPoint g z).1.2 c)
    (hφb : ∀ p ∈ S, p.2 = z.2.1 → p.1.2 = (footPoint g z).1.2 → coordTag p ≤ (i : ℕ) →
      |coordPart n (inclLinear n N p.1).1 (radialCoord k i)| < c → φ p < 1 / 4) :
    ∃ w : Coords n N, (w, z.2) ∈ Z ∧ (w, z.2.1) ∈ U β ∧ w.2 = z.1.2 ∧
      IsStandard N (footValue g v d₀ (w, z.2.1)) w ∧
      coordPart n (inclLinear n N w).1 = Pi.single (radialCoord k i) a +
        linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N z.1).1 ∧
      (footValue g v d₀ (w, z.2.1)).1.ofTopology =
        ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
      ∀ u : Fin n → Ambient n, (∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
        IsConeVector X i x j zE.1.1 (smoothedValue N P (footValue g v d₀) z).2 ⟨d, hd⟩ (u d)
        else u d = 0) → (smoothedValue N P (footValue g v d₀) (w, z.2)).2 = u := by
  have hik := i.isLt
  have hji := j.isLt
  have hi : (i : ℕ) < n := hik.trans_le hk
  have hS := isMemberSet_preimage hG hSdef
  set u₁ := footValue g v d₀ (z.1, z.2.1)
  set e := inclLinear n N (footPoint g z).1 with he_def
  set sl := stratumCoords k ((i : ℕ) + 1)
  have hc₁ : codim u₁ = (i : ℕ) + 1 := by rw [codim, hx]; simp
  have hβ := (mem_nhds_part_iff hUd hSU hS hfoot hnear hz).1 hzU
  have hval := value_foot hv (x := (z.1, z.2.1)) (d₀ := d₀) hβ
  have het : e.2 = (footPoint g z).1.2 := inclLinear_snd _
  have htag : e.1 0 = ((i : ℕ) + 1 : ℕ) := hc₁ ▸ ((hv.member _).standIn β e hβ u₁ hval).tag
  have hφ : φ (footPoint g z) < 1 / 4 :=
    hφ₀ _ (hfoot z hz) (htag.trans (by push_cast; rfl))
  have hsupp : ∀ p ∉ sl, coordPart n e.1 p = 0 := fun p hp ↦
    (hv.member _).support β e hβ u₁ hval p (hc₁.symm ▸ hp)
  have hB : ∀ q, ¬(n + 2 ≤ q ∧ q - (n + 2) ∈ sl) → (inclLinear n N z.1).1 q = e.1 q :=
    fun q hq ↦ inclLinear_eq_foot_of_notMem (hzone.proj_false z hz hφ) hq
  have hzsupp : ∀ p ∉ sl, coordPart n (inclLinear n N z.1).1 p = 0 := fun p hp ↦
    (hB (n + 2 + p) fun h ↦ hp (by simpa using h.2)).trans (hsupp p hp)
  have hpose : ∀ q < k - codim u₁, 0 ≤ coordPart n e.1 q := hpos z hz hstd
  have hfolde : foldedCoord e.1 u₁ = coordPart n e.1 := funext fun p ↦ by
    unfold foldedCoord fold
    split
    · exact abs_of_nonneg (hpose p ‹_›)
    · rfl
  have hesl : bandSlice n k ((i : ℕ) + 1) e.1 = e.1 := bandSlice_eq_self (fun q hq ↦ by
    rw [← hB q fun h ↦ absurd h.1 (not_le.2 hq), hstd.1, hc₁]
    simp [placeCoord, hq]) hsupp
  have har : a < c := by
    have := hzsupp _ (radialCoord_notMem i)
    simpa [this, linkEmb_radialCoord] using hlt
  -- the cones over the foot
  let lab₂ : WithDiscreteTopology (Σ j, X.Label j) :=
    WithTopology.toTopology ⊥ ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩
  let x₀ : ℕ → ℝ := Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + coordPart n e.1
  have hcj : ∀ u₀ : Fin n → Ambient n, codim ((lab₂, u₀) : ConfigValue X) = j := fun _ ↦ rfl
  obtain ⟨u₀, hu₀⟩ := exists_isConeFrame hi (hlink i x) hE u₁.2
  have hrad : x₀ (radialCoord k i) = a := by
    simp [x₀, linkEmb_radialCoord, hsupp _ (radialCoord_notMem i)]
  obtain ⟨e₀, he₀, v₀, hv₀, hz₀⟩ := (hcol ((x₀, (footPoint g z).1.2), (lab₂, u₀)) rfl
    (by rw [hcj]; omega) (by show x₀ _ < c; rw [hrad]; exact har)).2
    ⟨_, ⟨e, hβ, u₁, hval, rfl⟩, x, hx, j, zE, hE, a, ha,
      Prod.ext (by simp only [hfolde]; rfl) het.symm, rfl, hu₀⟩
  obtain rfl : ((lab₂, u₀) : ConfigValue X) = v₀ := congrArg Prod.snd hz₀
  have hf₀ : x₀ = fold (k - (j : ℕ)) (coordPart n e₀.1) := congrArg (fun w ↦ w.1.1) hz₀
  have hx₀pos : ∀ q < k - (j : ℕ), 0 ≤ x₀ q := fun q hq ↦ by
    rw [hf₀]
    simp [fold, hq]
  set y := placeCoord n (j : ℕ) x₀
  have hy : ∀ u' : Fin n → Ambient n, IsConeFrame i x j zE.1.1 u₁.2 u' →
      (y, (footPoint g z).1.2) ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β ∧
        (v ((ExtSimplex.chart l).symm z.2.1)).value (y, (footPoint g z).1.2) =
          some (lab₂, u') := fun u' hu' ↦ by
    rw [← het]
    refine (hv.member _).mem_part_of_cone (het.symm ▸ hcol) hβ hval hx hE ha
      (v := (lab₂, u')) rfl hu' (by rw [hcj]; exact isStandIn_placeCoord (by omega) _) ?_ ?_
    · unfold foldedCoord
      rw [hcj, coordPart_placeCoord]
      show fold (k - (j : ℕ)) x₀ = _ + foldedCoord e.1 u₁
      rw [hfolde]
      exact funext fun p ↦ by
        unfold fold
        split
        · exact abs_of_nonneg (hx₀pos p ‹_›)
        · rfl
    · rw [coordPart_placeCoord, hrad, abs_of_nonneg ha]
      exact har
  obtain ⟨hyβ, hyv⟩ := hy u₀ hu₀
  set w₀ : Coords n N := projLinear n N (y, (footPoint g z).1.2)
  have hy0 : ∀ q, N ≤ q → y q = 0 := fun q hq ↦ by
    obtain ⟨p, rfl⟩ : ∃ p, q = n + 2 + p := ⟨q - (n + 2), by omega⟩
    have h := congrFun hf₀ p
    have he0 : e₀.1 (n + 2 + p) = 0 := by
      refine (hGN β).eq_zero (e₀, (ExtSimplex.chart l).symm z.2.1) ?_ _ hq
      rw [← show (G.member _).part = (v _).base.part from
        congrArg (fun μ : FamilyMember n m K ↦ μ.part) (congrFun hG _)] at he₀
      exact he₀
    rw [show y (n + 2 + p) = x₀ p by simp [y, placeCoord], h]
    simp [fold, coordPart, he0]
  have hw₀ : inclLinear n N w₀ = (y, (footPoint g z).1.2) := inclLinear_projLinear hy0
  have hw₀t : w₀.2 = (footPoint g z).1.2 := by rw [← inclLinear_snd w₀, hw₀]
  have hw₀S : (w₀, z.2.1) ∈ S := (hS _).2 ⟨β, by rw [hw₀]; exact hyβ⟩
  have hxA : ∀ p ∈ sl, x₀ p = coordPart n e.1 p := fun p hp ↦ by
    simp [x₀, linkEmb_eq_zero i _ hp,
      Pi.single_eq_of_ne fun h : p = radialCoord k i ↦ radialCoord_notMem i (h ▸ hp)]
  have hslw : bandSlice n k ((i : ℕ) + 1) y = bandSlice n k ((i : ℕ) + 1) e.1 :=
    bandSlice_congr fun p hp ↦ by rw [coordPart_placeCoord]; exact hxA p hp
  have hφw : φ (w₀, z.2.1) < 1 / 4 := by
    refine hφb _ hw₀S rfl hw₀t ?_ ?_
    · show (inclLinear n N w₀).1 0 ≤ _
      rw [hw₀]
      simp [y, placeCoord]
      exact_mod_cast (by omega : (j : ℕ) ≤ i)
    · rw [hw₀, coordPart_placeCoord, hrad, abs_of_nonneg ha]
      exact har
  obtain ⟨hwZ, hwfoot, hblock, hfix⟩ := hzone.exchange_mem z hz hφ w₀ hw₀S hφw
    (hlam _ hw₀S _ (hfoot z hz) hφw hφ β u₁ u₁
      (by rw [hw₀, hslw, hesl, hw₀t, ← het]; exact hβ)
      (by rw [hw₀, hslw, hesl, hw₀t, ← het]; exact hval)
      (by rw [← het, ← he_def, hesl]; exact hβ) (by rw [← het, ← he_def, hesl]; exact hval) rfl)
    (colourProj_true_eq hw₀t fun p hp ↦ by rw [hw₀, coordPart_placeCoord]; exact hxA p hp)
  set w := exchange (colourIncl (coordColour n N sl) fun _ ↦ true)
    (colourProj (coordColour n N sl) fun _ ↦ true) true w₀ z.1
  have hw : inclLinear n N w = (exchangeCoord n sl y (inclLinear n N z.1).1, z.1.2) := by
    rw [inclLinear_exchange_true, hw₀]
  have hwf : w - g (w, z.2.1) = w₀ := congrArg Prod.fst hwfoot
  have hwv : footValue g v d₀ (w, z.2.1) = (lab₂, u₀) := by
    have h := value_foot hv (x := (w, z.2.1)) (g := g) (d₀ := d₀) (β := β)
      (by rw [hwf, hw₀]; exact hyβ)
    rw [hwf, hw₀, hyv] at h
    exact (Option.some_injective _ h).symm
  have hpart : ∀ p, coordPart n (inclLinear n N w).1 p = (Pi.single (radialCoord k i) a +
      linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N z.1).1 : ℕ → ℝ) p := fun p ↦ by
    rw [hw]
    simp only [Pi.add_apply]
    by_cases hp : p ∈ sl
    · rw [coordPart_exchange_of_mem _ _ hp, linkEmb_eq_zero i _ hp,
        Pi.single_eq_of_ne fun h : p = radialCoord k i ↦ radialCoord_notMem i (h ▸ hp)]
      ring
    · rw [coordPart_exchange_of_notMem _ _ hp, coordPart_placeCoord, hzsupp p hp]
      simp [x₀, hsupp p hp]
  have hstdw : IsStandard N (lab₂, u₀) w := by
    refine ⟨funext fun q ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hw, hcj]
      by_cases hq : q < n + 2
      · simp [exchangeCoord, y, placeCoord, hq, not_le.2 hq]
      · simp [placeCoord, hq, coordPart, Nat.add_sub_cancel' (not_lt.1 hq)]
    · rw [hcj] at hq
      rw [hw]
      by_cases hp : q ∈ sl
      · rw [coordPart_exchange_of_mem _ _ hp]
        refine hstd.2 q ?_
        rw [hc₁]
        rcases hp with hp | ⟨hp, -⟩
        · exact hp
        · omega
      · rw [coordPart_exchange_of_notMem _ _ hp, coordPart_placeCoord]
        exact hx₀pos q hq
  refine ⟨w, hwZ, (mem_nhds_part_iff hUd hSU hS hfoot hnear (z := (w, z.2)) hwZ).2
    (by rw [hwfoot, hw₀]; exact hyβ), by rw [← inclLinear_snd w, hw], hwv ▸ hstdw,
    funext hpart, by rw [hwv], fun u hu ↦ ?_⟩
  -- the value is the cone on the moved frame
  obtain ⟨hself, -⟩ := block_self hfoot hzone hz hφ
  obtain ⟨-, hfr⟩ := frame_foot hv hG hGN (x := footPoint g z) hβ hval hpose
  have hfr₀ : ∀ q, ∀ p ∉ sl, (u₁.2 q).1 p = 0 := fun q p hp ↦
    frame_coord_eq_zero hv hG hGN (x := footPoint g z) hβ hval hpose q (hc₁.symm ▸ hp)
  obtain ⟨-, hfrw⟩ := frame_foot hv hG hGN (x := (w₀, z.2.1)) (β := β) (by rw [hw₀]; exact hyβ)
    (u := (lab₂, u₀)) (by rw [hw₀]; exact hyv) fun q hq ↦ by
      rw [hw₀, coordPart_placeCoord]
      exact hx₀pos q hq
  have hsv : (smoothedValue N P (footValue g v d₀) z).2 =
      fun q ↦ dropCoords N (P z (liftCoords N (u₁.2 q))) := funext fun q ↦ by
    show dropCoords N (P (standardPoint N u₁ z.1, z.2) _) = _
    rw [SmoothedConfig.standardPoint_eq_self hstd]
  refine funext fun d ↦ ?_
  show dropCoords N (P (standardPoint N (footValue g v d₀ (w, z.2.1)) w, z.2)
    (liftCoords N ((footValue g v d₀ (w, z.2.1)).2 d))) = u d
  rw [hwv, SmoothedConfig.standardPoint_eq_self hstdw]
  choose ze hzeE hzex hzes hzeu using fun (d : Fin n) (hd : (d : ℕ) < n - (j : ℕ)) ↦
    (isConeVector_iff hi (hlink i x)).1 (dif_pos hd ▸ hu d)
  let u' : Fin n → Ambient n := fun d ↦
    if hd : (d : ℕ) < n - (j : ℕ) then coneMap hi u₁.2 (ze d hd).1.2 else 0
  have hu' : IsConeFrame i x j zE.1.1 u₁.2 u' := fun d ↦ by
    by_cases hd : (d : ℕ) < n - (j : ℕ)
    · rw [dif_pos hd]
      exact (isConeVector_iff hi (hlink i x)).2
        ⟨ze d hd, hzeE d hd, hzex d hd, hzes d hd, dif_pos hd⟩
    · rw [dif_neg hd]
      exact dif_neg hd
  obtain rfl : u₀ = u' :=
    congrArg Prod.snd (Option.some_injective _ (hyv.symm.trans (hy u' hu').2))
  by_cases hd : (d : ℕ) < n - (j : ℕ)
  · rw [hzeu d hd, hsv]
    have hu'd : u' d = coneMap hi u₁.2 (ze d hd).1.2 := dif_pos hd
    show dropCoords N (P (w, z.2) (liftCoords N (u' d))) = _
    rw [hu'd]
    refine dropCoords_proj_coneMap (z := (w, z.2)) (w' := z) hi (fun q ↦ (hfr q).1) hfr₀
      (fun b ↦ (hblock b).trans (hself b).symm) (hu'd ▸ (hfrw d).1) (hfix _ ?_)
    rw [← hu'd]
    exact hSdef ▸ (hfrw d).2
  · have hud := hu d
    rw [dif_neg hd] at hud
    show dropCoords N (P (w, z.2) (liftCoords N (u' d))) = _
    rw [hud, show u' d = 0 from dif_neg hd, ← liftMap_apply, map_zero, map_zero]
    exact (dropMap n N).map_zero

include hv hG hGN hk hN hlink hSdef hfoot hUd hSU hnear hpos hzone hφ₀ hlam in
/-- **The bands.** Where near each time and parameter the collars at the feet are exact below a
width and the zone is deep below it, the smoothing has bands of that width, as a smoothing of
configurations asks. -/
theorem exists_band_footValue
    (hdeep : ∀ q ∈ chartBox G.grid, ∃ c > 0, ∀ᶠ q' in 𝓝 q, ∀ z ∈ Z, z.1.2 = q'.1 →
      z.2.1 = q'.2 →
      (∀ β, IsCollarAt (v ((ExtSimplex.chart l).symm q'.2)) β i (footPoint g z).1.2 c) ∧
      (codim (footValue g v d₀ (z.1, z.2.1)) ≤ i →
        |coordPart n (inclLinear n N z.1).1 (radialCoord k i)| < c → φ (footPoint g z) < 1 / 4) ∧
      ∀ p ∈ S, p.2 = q'.2 → p.1.2 = (footPoint g z).1.2 → coordTag p ≤ (i : ℕ) →
        |coordPart n (inclLinear n N p.1).1 (radialCoord k i)| < c → φ p < 1 / 4)
    (β : Fin m) (q : (Fin n → ℝ) × (Fin l → ℝ))
    (hq : ∀ d, q.1 d ∈ Ioo (G.grid.lo d 0 ((ExtSimplex.chart l).symm q.2))
      (G.grid.hi d (Fin.last (K d)) ((ExtSimplex.chart l).symm q.2))) :
    ∃ c > 0, ∀ᶠ q' in 𝓝 q, ∀ τ : I,
      (∀ w : Coords n N, (w, (q'.2, τ)) ∈ Z → (w, q'.2) ∈ U β → w.2 = q'.1 →
        codim (footValue g v d₀ (w, q'.2)) ≤ i → IsStandard N (footValue g v d₀ (w, q'.2)) w →
        coordPart n (inclLinear n N w).1 (radialCoord k i) < c →
        ∃ w' : Coords n N, (w', (q'.2, τ)) ∈ Z ∧ (w', q'.2) ∈ U β ∧ w'.2 = q'.1 ∧
          IsStandard N (footValue g v d₀ (w', q'.2)) w' ∧ ∃ x : X.Label i.succ,
          (footValue g v d₀ (w', q'.2)).1.ofTopology = ⟨i.succ, x⟩ ∧ ∃ j : Fin ((i : ℕ) + 1),
          ∃ zE ∈ X.link i x j, ∃ a : ℝ, 0 ≤ a ∧
            coordPart n (inclLinear n N w).1 = Pi.single (radialCoord k i) a +
              linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N w').1 ∧
            (footValue g v d₀ (w, q'.2)).1.ofTopology =
              ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
            ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
              IsConeVector X i x j zE.1.1 (smoothedValue N P (footValue g v d₀) (w', (q'.2, τ))).2
                ⟨d, hd⟩ ((smoothedValue N P (footValue g v d₀) (w, (q'.2, τ))).2 d)
              else (smoothedValue N P (footValue g v d₀) (w, (q'.2, τ))).2 d = 0) ∧
      ∀ w' : Coords n N, (w', (q'.2, τ)) ∈ Z → (w', q'.2) ∈ U β → w'.2 = q'.1 →
        IsStandard N (footValue g v d₀ (w', q'.2)) w' → ∀ x : X.Label i.succ,
        (footValue g v d₀ (w', q'.2)).1.ofTopology = ⟨i.succ, x⟩ → ∀ j : Fin ((i : ℕ) + 1),
        ∀ zE ∈ X.link i x j, ∀ a : ℝ, 0 ≤ a →
          (Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 +
            coordPart n (inclLinear n N w').1 : ℕ → ℝ) (radialCoord k i) < c →
          ∃ w : Coords n N, (w, (q'.2, τ)) ∈ Z ∧ (w, q'.2) ∈ U β ∧ w.2 = q'.1 ∧
            IsStandard N (footValue g v d₀ (w, q'.2)) w ∧
            coordPart n (inclLinear n N w).1 = Pi.single (radialCoord k i) a +
              linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N w').1 ∧
            (footValue g v d₀ (w, q'.2)).1.ofTopology =
              ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
            ∀ u : Fin n → Ambient n, (∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
              IsConeVector X i x j zE.1.1 (smoothedValue N P (footValue g v d₀) (w', (q'.2, τ))).2
                ⟨d, hd⟩ (u d)
              else u d = 0) →
                (smoothedValue N P (footValue g v d₀) (w, (q'.2, τ))).2 = u := by
  obtain ⟨c, hc, hev⟩ := hdeep q hq
  refine ⟨c, hc, hev.mono fun q' h τ ↦ ⟨fun w hw hwU ht hle hstd hlt ↦ ?_,
    fun w' hw hwU ht hstd x hx j zE hE a ha hlt ↦ ?_⟩⟩
  · obtain ⟨hcol, hφ, -⟩ := h _ hw ht rfl
    have hrad : radialCoord k i < k - codim (footValue g v d₀ (w, q'.2)) := by
      have := i.isLt
      simp only [radialCoord]
      omega
    obtain ⟨w', h₁, h₂, h₃, h₄⟩ := band_split hv hG hGN hk hN hlink hSdef hfoot hUd hSU hnear hpos
      hzone hφ₀ hlam hw hwU hle hstd hlt (hcol β)
      (hφ hle ((abs_of_nonneg (hstd.2 _ hrad)).trans_lt hlt))
    exact ⟨w', h₁, h₂, h₃.trans ht, h₄⟩
  · obtain ⟨hcol, -, hb⟩ := h _ hw ht rfl
    obtain ⟨w, h₁, h₂, h₃, h₄⟩ := band_glue hv hG hGN hk hN hlink hSdef hfoot hUd hSU hnear hpos
      hzone hφ₀ hlam hw hwU hstd hx hE ha hlt (hcol β) hb
    exact ⟨w, h₁, h₂, h₃.trans ht, h₄⟩

end CobordismSingularities.Excision
