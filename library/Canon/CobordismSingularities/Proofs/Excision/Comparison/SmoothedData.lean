import Canon.CobordismSingularities.Proofs.Excision.Comparison.SmoothedFrames

/-!
# The data of a smoothing of configurations

For a smoothing near its feet the carried values vary continuously, a point is in the neighbourhood
of a part exactly when its foot is in the part, so changed stand-ins and signs stay in it, and the
radial coordinates of a point and of its foot have the same sign: either the band is deep at the
foot and they are equal, or the foot is farther from the wall than from the point.

## Main results

* `CobordismSingularities.Excision.continuousOn_footValue`
* `CobordismSingularities.Excision.mem_nhds_part_iff`, `exists_mirror_nhds`
* `CobordismSingularities.Excision.coordPart_foot_nonneg`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open Product (colourIncl colourProj footPoint IsZoneProduct)

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {N : ℕ}
  {S : Set (Coords n N × (Fin l → ℝ))} {g : Coords n N × (Fin l → ℝ) → Coords n N}
  {Z : Set (Coords n N × ((Fin l → ℝ) × I))}
  {P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N}
  {v : ExtSimplex l → ConfigMember X m K} {d₀ : ConfigValue X}

/-- The values at the feet vary continuously. -/
theorem continuousOn_footValue (hv : IsConfigFamily v) (hS : IsMemberSet S v)
    (hfoot : ∀ z ∈ Z, footPoint g z ∈ S)
    (hg : ContinuousOn g ((fun z : Coords n N × ((Fin l → ℝ) × I) ↦ (z.1, z.2.1)) '' Z)) :
    ContinuousOn (fun z : Coords n N × ((Fin l → ℝ) × I) ↦ footValue g v d₀ (z.1, z.2.1)) Z := by
  obtain ⟨w, hw, hwv⟩ := hv.fieldFamily.exists_value
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hmem : ∀ z : Z, (inclLinear n N (footPoint g z.1).1,
      (ExtSimplex.chart l).symm z.1.2.1) ∈ totalSet (fun s ↦ (v s).base) := fun z ↦
    mem_iUnion.2 ((hS _).1 (hfoot z z.2))
  have hc : Continuous fun z : Z ↦ inclLinear n N (footPoint g z.1).1 := by
    refine (inclLinear n N).continuous.comp ((continuous_fst.comp continuous_subtype_val).sub ?_)
    exact hg.comp_continuous ((continuous_fst.prodMk continuous_snd.fst).comp
      continuous_subtype_val) fun z ↦ mem_image_of_mem _ z.2
  refine (hw.comp ((hc.prodMk ((ExtSimplex.chart l).symm.continuous.comp
    (continuous_subtype_val.snd.fst))).subtype_mk hmem)).congr fun z ↦ ?_
  obtain ⟨β, hβ, hval⟩ := exists_foot_mem hv hS hfoot (d₀ := d₀) z.2
  exact Option.some_injective _ ((hwv ⟨_, hmem z⟩).1.symm.trans hval)

variable {U : Fin m → Set (Coords n N × (Fin l → ℝ))} (hUd : Pairwise (Function.onFun Disjoint U))
  (hSU : ∀ β (q : Coords n N × (Fin l → ℝ)),
    inclLinear n N q.1 ∈ (v ((ExtSimplex.chart l).symm q.2)).base.part β → q ∈ U β)
  (hS : IsMemberSet S v) (hfoot : ∀ z ∈ Z, footPoint g z ∈ S)
  (hnear : ∀ z ∈ Z, ∃ β, footPoint g z ∈ U β ∧ (z.1, z.2.1) ∈ U β)
  {z : Coords n N × ((Fin l → ℝ) × I)}

include hUd hSU hS hfoot hnear in
/-- A point is in the neighbourhood of a part exactly when its foot is in the part. -/
theorem mem_nhds_part_iff (hz : z ∈ Z) {β : Fin m} :
    (z.1, z.2.1) ∈ U β ↔
      inclLinear n N (footPoint g z).1 ∈ (v ((ExtSimplex.chart l).symm z.2.1)).base.part β := by
  obtain ⟨β₀, hf₀, hz₀⟩ := hnear z hz
  obtain ⟨β₁, hβ₁⟩ := (hS _).1 (hfoot z hz)
  have huniq : ∀ {x : Coords n N × (Fin l → ℝ)} {a b}, x ∈ U a → x ∈ U b → a = b :=
    fun ha hb ↦ by_contra fun h ↦ disjoint_left.1 (hUd h) ha hb
  have h₁ : β₁ = β₀ := huniq (hSU β₁ _ hβ₁) hf₀
  exact ⟨fun h ↦ huniq hz₀ h ▸ h₁ ▸ hβ₁, fun h ↦ huniq hf₀ (hSU β _ h) ▸ hz₀⟩

include hUd hSU hS hfoot hnear in
/-- **Invariance.** Changed stand-ins and signs of the radial coordinates stay in the smoothing and
in the neighbourhood of the part, with the value. -/
theorem exists_mirror_nhds (hv : IsConfigFamily v) (hk : k ≤ n) (hN : n + 2 ≤ N)
    (hhead : IsHeadZoneProduct S g Z P) (hsign : IsSignEquivariant k g Z P) (β : Fin m)
    (hz : z ∈ Z) (hzU : (z.1, z.2.1) ∈ U β) (y : ℕ → ℝ)
    (hy : IsStandIn n (codim (footValue g v d₀ (z.1, z.2.1))) y)
    (hfold : foldedCoord y (footValue g v d₀ (z.1, z.2.1)) =
      foldedCoord (inclLinear n N z.1).1 (footValue g v d₀ (z.1, z.2.1))) :
    ∃ w : Coords n N, inclLinear n N w = (y, z.1.2) ∧ (w, z.2) ∈ Z ∧ (w, z.2.1) ∈ U β ∧
      footValue g v d₀ (w, z.2.1) = footValue g v d₀ (z.1, z.2.1) := by
  obtain ⟨w, hw, hwZ, hwβ, hwv⟩ := exists_mirror_point hv hS hk hN hhead hsign hz
    ((mem_nhds_part_iff hUd hSU hS hfoot hnear hz).1 hzU) hy hfold
  exact ⟨w, hw, hwZ, (mem_nhds_part_iff hUd hSU hS hfoot hnear (z := (w, z.2)) hwZ).2 hwβ, hwv⟩

omit hUd hSU hS hfoot hnear in
/-- **Signs.** Where the band is deep at the foot, or the foot is farther from the wall than from
the point, a radial coordinate which is not negative at the point is not negative at the foot. -/
theorem coordPart_foot_nonneg (i : Fin k) {φ : Coords n N × (Fin l → ℝ) → ℝ} {Λ : Type*}
    {lam : Coords n N × (Fin l → ℝ) → Λ}
    (hband : IsZoneProduct S g Z P
      (colourIncl (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true)
      (colourProj (coordColour n N (stratumCoords k ((i : ℕ) + 1))) fun _ ↦ true) φ lam)
    (hz : z ∈ Z)
    (hfar : φ (footPoint g z) < 1 / 4 ∨
      |coordPart n (inclLinear n N z.1).1 (radialCoord k i) -
          coordPart n (inclLinear n N (footPoint g z).1).1 (radialCoord k i)| <
        |coordPart n (inclLinear n N (footPoint g z).1).1 (radialCoord k i)|)
    (hpos : 0 ≤ coordPart n (inclLinear n N z.1).1 (radialCoord k i)) :
    0 ≤ coordPart n (inclLinear n N (footPoint g z).1).1 (radialCoord k i) := by
  rcases hfar with h | h
  · refine hpos.trans_eq (inclLinear_eq_foot_of_notMem (hband.proj_false z hz h) fun hq ↦ ?_)
    exact radialCoord_notMem i (by simpa using hq.2)
  · by_contra hneg
    rw [not_le] at hneg
    rw [abs_of_neg hneg, abs_lt] at h
    linarith

end CobordismSingularities.Excision
