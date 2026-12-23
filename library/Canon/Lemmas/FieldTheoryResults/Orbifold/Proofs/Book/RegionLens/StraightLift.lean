/-
The chart of a region lifted to the rounded handlebody.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Cut
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PageBoundary
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Rounded

/-!
# The chart of a region, lifted

The triangles of a decomposition give the disc with holes the straight points of the region, two
to one over the inside of the slits.  The chart of the region lifts through them to a motion of
the rounded handlebody that keeps the height and fixes the surface.

## Main results

* `FieldTheoryResults.Orbifold.exists_discMap`: maps of the disc with holes from its triangles.
* `FieldTheoryResults.Orbifold.exists_straightLift`: the lifted chart.
-/

open Set Function Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable bookSchedule slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}

/-- The disc with holes, with its boundary. -/
def closedDisc (g : ℕ) : Set (ℝ × ℝ) :=
  {u | 0 ≤ planeProfile g u}

/-- The triangles are in the disc with holes. -/
theorem IsRegionPattern.mem_closedDisc (hδ : IsRegionPattern g δ) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) : δ x q ∈ closedDisc g := by
  rw [closedDisc, ← hδ.cover]
  exact mem_iUnion.2 ⟨x, q, rfl⟩

/-- Every point of the disc with holes is a point of a triangle. -/
theorem IsRegionPattern.exists_eq (hδ : IsRegionPattern g δ) {u : ℝ × ℝ} (hu : u ∈ closedDisc g) :
    ∃ x q, δ x q = u := by
  rw [closedDisc, ← hδ.cover] at hu
  obtain ⟨x, q, e⟩ := mem_iUnion.1 hu
  exact ⟨x, q, e⟩

/-- **Maps of the disc with holes from its triangles.** -/
theorem exists_discMap {Z : Type*} [TopologicalSpace Z] (hδ : IsRegionPattern g δ)
    (τ : RegionIndex g → C(stdSimplex ℝ (Fin 3), Z))
    (hτ : ∀ x x' q q', δ x q = δ x' q' → τ x q = τ x' q') :
    ∃ ψ : C(closedDisc g, Z), ∀ x q, ψ ⟨δ x q, hδ.mem_closedDisc x q⟩ = τ x q :=
  exists_of_cover
    (fun x => ⟨fun q => ⟨δ x q, hδ.mem_closedDisc x q⟩, (δ x).continuous.subtype_mk _⟩)
    (fun u => by
      obtain ⟨x, q, e⟩ := hδ.exists_eq u.2
      exact ⟨x, q, Subtype.ext e⟩) τ
    fun x x' q q' e => hτ x x' q q' (congrArg Subtype.val e)

/-- A point of a triangle of the row is known from its straight point. -/
theorem injective_rowPoint (w : List (Fin (n - 1) × Bool)) (i : Fin (4 * (n + 1))) :
    Injective (rowPoint (n := n) i) := fun q q' e => by
  have hw := (rowPoint_eq_iff w).1 e
  have hinj : Injective (rowTable n i).1 := fun l m hlm => by
    have h := (triangulates_first w).tri_injective i
    simp only [List.take_zero, Stages.after, List.foldl_nil] at h
    refine (Stages.turnover (rowTable n i).2).injective (h ?_)
    simpa only [Stages.anticlockwise_turnover] using hlm
  refine stdSimplex.ext (funext fun l => ?_)
  have := congrFun hw ((rowTable n i).1 l)
  rwa [rowPointWeight, rowPointWeight,
    Triangulates.weight_corner (tri := fun i => (rowTable n i).1) hinj,
    Triangulates.weight_corner (tri := fun i => (rowTable n i).1) hinj] at this

variable {h : a + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}

/-- Where the profile is positive one straight point is one point of the decomposition. -/
theorem IsRegionChart.eq_of_regionPoint_eq (hK : IsRegionChart h δ K) (hδ : IsRegionPattern g δ)
    (ha : 1 ≤ a) (hn : a + g < n) {x x' : RegionIndex g} {q q' : stdSimplex ℝ (Fin 3)}
    (hpos : 0 < planeProfile g (δ x q)) (e : regionPoint h x q = regionPoint h x' q') :
    δ x q = δ x' q' :=
  (hδ.eq_iff_tri [] h ha hn).2
    (tri_zero_eq_of_straight [] ((hK.profile_pos_iff x q).1 hpos).2 e)

/-- **The chart lifts** to a homeomorphism of the rounded handlebody that keeps the height and
fixes the surface. -/
theorem exists_straightLift (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) (ha : 1 ≤ a)
    (hn : a + g < n) : ∃ ℓ : closedRounded g ≃ₜ closedRounded g,
      (∀ y, (ℓ y).1.2.2 = y.1.2.2) ∧ (∀ y, y.1 ∉ openRounded g → ℓ y = y) ∧
      ∀ y x q, δ x q = ((ℓ y).1.1, (ℓ y).1.2.1) → K y.1 = regionPoint h x q := by
  classical
  obtain ⟨s, hs⟩ := exists_discMap hδ
    (fun x => ⟨regionPoint h x, continuous_rowPoint _⟩) fun x x' q q' e =>
      rowPoint_eq_of_tri_eq [] ((hδ.eq_iff_tri [] h ha hn).1 e)
  have hxy : ∀ y : closedRounded g, (y.1.1, y.1.2.1) ∈ closedDisc g := fun y =>
    (sq_nonneg y.1.2.2).trans y.2
  let c : C(closedRounded g, ℂ × ℝ) := ⟨fun y => (s ⟨_, hxy y⟩, y.1.2.2),
    (s.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).prodMk (by fun_prop)⟩
  have hc : ∀ (y : closedRounded g) x q, δ x q = (y.1.1, y.1.2.1) →
      c y = (regionPoint h x q, y.1.2.2) := fun y x q e => by
    show (s ⟨_, hxy y⟩, y.1.2.2) = _
    rw [show (⟨_, hxy y⟩ : closedDisc g) = ⟨δ x q, hδ.mem_closedDisc x q⟩ from Subtype.ext e.symm]
    exact congrArg (·, y.1.2.2) (hs x q)
  have hfin : ∀ m, (c ⁻¹' {m}).Finite := fun m => by
    have hT : {u : ℝ × ℝ | ∃ x q, δ x q = u ∧ regionPoint h x q = m.1}.Finite := by
      have e : {u : ℝ × ℝ | ∃ x q, δ x q = u ∧ regionPoint h x q = m.1} =
          ⋃ x, δ x '' {q | regionPoint h x q = m.1} := by
        ext u
        simp only [mem_ofPred_eq, mem_iUnion, mem_image]
        exact ⟨fun ⟨x, q, e, e'⟩ => ⟨x, q, e', e⟩, fun ⟨x, q, e', e⟩ => ⟨x, q, e, e'⟩⟩
      rw [e]
      exact finite_iUnion fun x => (Set.Subsingleton.finite fun q hq q' hq' =>
        injective_rowPoint [] _ (hq.trans (Eq.symm hq'))).image _
    refine Set.Finite.of_finite_image (f := fun y => ((y.1.1, y.1.2.1), y.1.2.2))
      ((hT.prod (finite_singleton m.2)).subset ?_) fun y _ y' _ e => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, q, e⟩ := hδ.exists_eq (hxy y)
      have h1 := (hc y x q e).symm.trans hy
      exact ⟨⟨x, q, e, congrArg Prod.fst h1⟩, congrArg Prod.snd h1⟩
    · simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Prod.ext e.1.1 (Prod.ext e.1.2 e.2))
  set D : Set (closedRounded g) := Subtype.val ⁻¹' openRounded g
  have huniq : ∀ y ∈ D, ∀ (p : closedRounded g) x q, δ x q = (y.1.1, y.1.2.1) →
      c p = c y → p = y := fun y hy p x q e ep => by
    obtain ⟨x', q', e'⟩ := hδ.exists_eq (hxy p)
    rw [hc y x q e, hc p x' q' e', Prod.mk.injEq] at ep
    have hpos : 0 < planeProfile g (δ x q) := by
      rw [e]; exact (sq_nonneg y.1.2.2).trans_lt hy
    have h' := hK.eq_of_regionPoint_eq hδ ha hn hpos ep.1.symm
    rw [e, e', Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext h'.1.symm (Prod.ext h'.2.symm ep.2))
  have hsurf : ∀ y : closedRounded g, y ∉ D → ∀ x q, δ x q = (y.1.1, y.1.2.1) →
      y.1.2.2 ^ 2 = planeProfile g (δ x q) := fun y hy x q e => by
    rw [e]
    exact le_antisymm y.2 (not_lt.1 hy)
  let G : C(closedRounded g, ℂ × ℝ) := ⟨fun y => (K y.1, y.1.2.2),
    (continuousOn_iff_continuous_domRestrict.1 hK.continuousOn).prodMk (by fun_prop)⟩
  have hex : ∀ y ∈ D, ∃ p ∈ D, c p = G y := fun y hy => by
    obtain ⟨x, q, e₁, e₂⟩ : (K y.1, y.1.2.2) ∈
        {z : ℂ × ℝ | ∃ x q, regionPoint h x q = z.1 ∧ z.2 ^ 2 < planeProfile g (δ x q)} :=
      hK.image_inside ▸ mem_image_of_mem _ hy
    have hp : ((δ x q).1, (δ x q).2, y.1.2.2) ∈ openRounded g := e₂
    refine ⟨⟨_, show _ ∈ closedRounded g from le_of_lt (a := (_ : ℝ)) e₂⟩, hp,
      (hc _ x q rfl).trans (Prod.ext e₁ rfl)⟩
  let f : closedRounded g → closedRounded g := fun y => if hy : y ∈ D then (hex y hy).choose else y
  have hfD : ∀ y ∈ D, f y ∈ D ∧ c (f y) = G y := fun y hy => by
    simp only [f, dif_pos hy]
    exact (hex y hy).choose_spec
  have hone : ∀ y ∈ D, ∀ p, c p = G y → p = f y := fun y hy p hp => by
    obtain ⟨x, q, e⟩ := hδ.exists_eq (hxy (f y))
    exact huniq _ (hfD y hy).1 p x q e (hp.trans (hfD y hy).2.symm)
  have hfc : ContinuousOn f D := fun y hy => by
    refine tendsto_nhds_of_unique_mapClusterPt fun p hp => hone y hy p ?_
    have h₁ : ClusterPt (c p) (Filter.map c (Filter.map f (𝓝[D] y))) :=
      hp.map c.continuous.continuousAt tendsto_map
    rw [Filter.map_map] at h₁
    refine eq_of_nhds_neBot (h₁.mono ?_)
    refine Tendsto.congr' ?_ (G.continuous.tendsto y |>.mono_left nhdsWithin_le_nhds)
    exact eventually_nhdsWithin_of_forall fun z hz => (hfD z hz).2.symm
  obtain ⟨ℓ, hℓD, hℓc⟩ := exists_lift_of_dense c hfin (dense_openRounded g)
    (fun y V hV => by
      obtain ⟨V', h₁, h₂, h₃, -⟩ := exists_nhds_openRounded g y hV
      exact ⟨V', h₁, h₂, h₃⟩) hfc G fun y hy => (hfD y hy).2
  -- the surface stands still
  have hfix : ∀ y, y ∉ D → ℓ y = y := by
    intro y hy
    obtain ⟨x, q, e⟩ := hδ.exists_eq (hxy y)
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, y.1.2.2 = σ * Real.sqrt (planeProfile g (δ x q)) ∧ σ ^ 2 = 1 := by
      rcases le_or_gt 0 y.1.2.2 with hz | hz
      · exact ⟨1, by rw [← hsurf y hy x q e, Real.sqrt_sq hz, one_mul], by norm_num⟩
      · exact ⟨-1, by rw [← hsurf y hy x q e, Real.sqrt_sq_eq_abs, abs_of_neg hz]; ring,
          by norm_num⟩
    have hprof : Continuous (planeProfile g) :=
      (Canon.HandlebodyProfile.contDiff_profile g).continuous.comp
        (Skein.ofCoords3.continuous.comp (by fun_prop))
    let τ : stdSimplex ℝ (Fin 3) → closedRounded g := fun r =>
      ⟨((δ x r).1, (δ x r).2, σ * Real.sqrt (planeProfile g (δ x r))), by
        show (σ * Real.sqrt (planeProfile g (δ x r))) ^ 2 ≤ planeProfile g (δ x r)
        rw [mul_pow, hσ.2, one_mul, Real.sq_sqrt (hδ.mem_closedDisc x r)]⟩
    have hτ : Continuous τ :=
      Continuous.subtype_mk ((δ x).continuous.fst.prodMk ((δ x).continuous.snd.prodMk
        (continuous_const.mul (Real.continuous_sqrt.comp (hprof.comp (δ x).continuous))))) _
    have key : ∀ r, ℓ (τ r) = τ r := congrFun <| Continuous.ext_on
      Layering.dense_pos_simplex (ℓ.continuous.comp hτ) hτ fun r hr => by
        have hpos := hδ.pos x r hr
        have hts : (τ r).1.2.2 ^ 2 = planeProfile g (δ x r) := by
          show (σ * Real.sqrt _) ^ 2 = _
          rw [mul_pow, hσ.2, one_mul, Real.sq_sqrt hpos.le]
        obtain ⟨x', r', e'⟩ := hδ.exists_eq (hxy (ℓ (τ r)))
        have h₁ : (regionPoint h x' r', (ℓ (τ r)).1.2.2) = (K (τ r).1, (τ r).1.2.2) :=
          (hc _ x' r' e').symm.trans (hℓc (τ r))
        rw [show K (τ r).1 = regionPoint h x r from hK.boundary x r _ hts, Prod.mk.injEq] at h₁
        have h₂ := hK.eq_of_regionPoint_eq hδ ha hn hpos h₁.1.symm
        rw [e'] at h₂
        exact Subtype.ext (Prod.ext (congrArg Prod.fst h₂).symm
          (Prod.ext (congrArg Prod.snd h₂).symm h₁.2))
    have hy' : τ q = y := by
      obtain ⟨⟨y₁, y₂, y₃⟩, hmem⟩ := y
      simp only [Prod.ext_iff] at e
      exact Subtype.ext (by simp only [τ, Prod.mk.injEq]; exact ⟨e.1, e.2, hσ.1.symm⟩)
    simpa [hy'] using key q
  have hℓmem : ∀ y ∈ D, ℓ y ∈ D := fun y hy => hℓD y hy ▸ (hfD y hy).1
  have hinj : Injective ℓ := fun y y' e => by
    by_cases hy : y ∈ D <;> by_cases hy' : y' ∈ D
    · refine Subtype.ext (hK.injOn hy hy' ?_)
      have := congrArg c e
      rwa [hℓc, hℓc] at this
    · exact absurd (hℓmem y hy) (by rwa [e, hfix y' hy'])
    · exact absurd (hℓmem y' hy') (by rwa [← e, hfix y hy])
    · rwa [hfix y hy, hfix y' hy'] at e
  have hsurj : Surjective ℓ := fun p => by
    by_cases hp : p ∈ D
    · obtain ⟨x, q, e⟩ := hδ.exists_eq (hxy p)
      obtain ⟨z, hz, ez⟩ : (regionPoint h x q, p.1.2.2) ∈
          (fun z => (K z, z.2.2)) '' openRounded g :=
        hK.image_inside ▸ ⟨x, q, rfl, by rw [e]; exact hp⟩
      have hzc : z ∈ closedRounded g := le_of_lt (a := z.2.2 ^ 2) hz
      refine ⟨⟨z, hzc⟩, ?_⟩
      rw [hℓD _ hz]
      exact (hone ⟨z, hzc⟩ hz p ((hc p x q e).trans ez.symm)).symm
    · exact ⟨p, hfix p hp⟩
  refine ⟨ℓ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ℓ ⟨hinj, hsurj⟩),
    fun y => ?_, hfix, fun y x q e => ?_⟩
  · have e := congrArg Prod.snd (hℓc y)
    exact e
  exact (congrArg Prod.fst ((hc (ℓ y) x q e).symm.trans (hℓc y))).symm

end FieldTheoryResults.Orbifold

end
