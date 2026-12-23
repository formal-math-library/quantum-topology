/-
Thickened discs and sphere tubes are put in general position.
-/
import Canon.Lemmas.DiscEmbedding.Dual.GenericFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# General position of discs and spheres

Finitely many thickened discs with embedded and disjoint rims and finitely many sphere tubes are
moved by small regular homotopies, fixed near the rims, until both families have only transverse
double points and cross each other simply.  If they cross simply from the start, the crossings
and the surfaces near them stay.

Near the rims and the old crossings the double pairs are the crossings alone, so the points there
are in general position.  A small push in each of finitely many charts puts the points of that
chart in general position with those treated before, and keeps apart the pairs of points of a disc
and a sphere away from the crossings.

## Main results

* `DiscEmbedding.exists_generic_position`: the discs and spheres in general position.
-/

open Set Function Filter Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {ι κ : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The families `f, F` and `g, G` come from `f₀, F₀` and `g₀, G₀` by regular homotopies which
fix the points of `A`; the points of `T` are in general position and the pairs of `KC` are
apart. -/
structure IsPlaced (f₀ : ι → Plane → M) (F₀ : ι → Plane × Plane → M) (g₀ : κ → TwoSphere → M)
    (G₀ : κ → TwoSphere × Plane → M) (A : Set (FamilyPoint ι κ))
    (KC : Set (FamilyPoint ι κ × FamilyPoint ι κ)) (f : ι → Plane → M)
    (F : ι → Plane × Plane → M) (g : κ → TwoSphere → M) (G : κ → TwoSphere × Plane → M)
    (T : Set (FamilyPoint ι κ)) : Prop where
  /-- They are thickened discs and sphere tubes. -/
  family : IsTubeFamily f F g G
  /-- The discs moved by regular homotopies. -/
  disc_homotopic : ∀ i,
    IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f₀ i) (f i)
  /-- The spheres moved by regular homotopies. -/
  sphere_homotopic : ∀ j, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (g₀ j) (g j)
  /-- The discs stay on `A`. -/
  disc_eq : ∀ i x, discPoint i x ∈ A → f i x = f₀ i x ∧ ∀ v, F i (x, v) = F₀ i (x, v)
  /-- The spheres stay on `A`. -/
  sphere_eq : ∀ j x, spherePoint j x ∈ A → g j x = g₀ j x
  /-- The points considered are open points. -/
  subset : T ⊆ openPoints ι κ
  /-- They are in general position. -/
  general : IsInGeneralPosition (familyPoints f g) (familyPlanes f g) T
  /-- The pairs are apart. -/
  ne : ∀ r ∈ KC, familyPoints f g r.1 ≠ familyPoints f g r.2

variable [T2Space M] [Finite ι] [Finite κ] {f₀ : ι → Plane → M}
  {F₀ : ι → Plane × Plane → M} {g₀ : κ → TwoSphere → M} {G₀ : κ → TwoSphere × Plane → M}
  {A : Set (FamilyPoint ι κ)} {KC : Set (FamilyPoint ι κ × FamilyPoint ι κ)}
  {f : ι → Plane → M} {F : ι → Plane × Plane → M} {g : κ → TwoSphere → M}
  {G : κ → TwoSphere × Plane → M} {T : Set (FamilyPoint ι κ)} {t : Finset TwoSphere}

/-- A small push in one piece puts its points in general position with those before. -/
theorem IsPlaced.exists_step (h : IsPlaced f₀ F₀ g₀ G₀ A KC f F g G T)
    (ht : ∀ y, ∃ x ∈ t, y ∈ (sphereChart x).target) (hKC : IsCompact KC)
    (hKO : KC ⊆ closedPoints ι κ ×ˢ closedPoints ι κ) (hsymm : ∀ r ∈ KC, r.swap ∈ KC)
    (hsep : ∀ r ∈ KC, r.1.isLeft ≠ r.2.isLeft) (k : ι ⊕ (κ × t)) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (hnn : ∀ z, 0 ≤ χ z)
    (hA : ∀ z, χ z ≠ 0 → familyPiece t k z ∉ A) :
    ∃ f' F' g' G',
      IsPlaced f₀ F₀ g₀ G₀ A KC f' F' g' G' (T ∪ familyPiece t k '' {z | χ z ≠ 0}) := by
  classical
  have hcov : T ⊆ ⋃ l, range (familyPiece (ι := ι) t l) :=
    h.subset.trans (openPoints_subset_iUnion ht)
  have hsub : T ∪ familyPiece t k '' {z | χ z ≠ 0} ⊆ openPoints ι κ :=
    union_subset h.subset (by rintro _ ⟨z, -, rfl⟩; exact familyPiece_mem k z)
  rcases k with i | ⟨j, x₀⟩
  · have hT := isTubeOn_of_isNormalThickening (h.family.disc i)
    have hsep' : ∀ r ∈ KC, r.1 ∈ range (discPoint i) → r.2 ∉ range (discPoint i) := by
      rintro r hr ⟨x, hx⟩ ⟨y, hy⟩
      exact hsep r hr (by rw [← hx, ← hy]; rfl)
    obtain ⟨B, hT', hhom, hgen⟩ := hT.exists_push
      (uniqueDiffOn_convex (convex_closedBall (0 : Plane) 1)
        ⟨0, by simp [interior_closedBall _ one_ne_zero]⟩).uniqueMDiffOn
      isPlaneChart_discChart hχ hsupp hnn (j := discPoint i) (isClosedEmbedding_discPoint i)
      (val := familyPoints f g) (D := familyPlanes f g) (fun _ => rfl) (fun _ => rfl)
      (fun l => h.family.isParametrisedBy l) (fun l => (isOpenEmbedding_familyPiece l).continuous)
      hcov h.general h.family.continuousOn (fun _ hx => hx) hKC hKO hsymm hsep' h.ne
    rw [interior_closedBall _ one_ne_zero] at hhom
    set f' := update f i (pushCore (f i) (F i) discChart χ B)
    set F' := update F i (pushTube (F i) discChart χ B)
    have hball : ∀ {x : Plane}, x ∈ Metric.sphere (0 : Plane) 1 →
        x ∉ discChart '' {z | χ z ≠ 0} := by
      rintro _ hx ⟨z, -, rfl⟩
      have := discChart_target ▸
        discChart.map_source (isPlaneChart_discChart.source_eq ▸ mem_univ z)
      exact (mem_ball.1 this).ne (mem_sphere.1 hx)
    have hrim : ∀ i', ∀ x ∈ Metric.sphere (0 : Plane) 1, f' i' x = f i' x := by
      intro i' x hx
      rcases eq_or_ne i' i with rfl | hne
      · simp [f', hT.pushCore_of_notMem isPlaneChart_discChart (hball hx)]
      · simp [f', update_of_ne hne]
    have hnew := hgen (familyPoints f' g) (familyPlanes f' g) (fun x => by
        simp [familyPoints, discPoint, f']) (fun x => by
        simp [familyPlanes, discPoint, f']) (by
        rintro (⟨i', x⟩ | ⟨j, x⟩) hu
        · have hne : i' ≠ i := fun he => hu ⟨x, by rw [he]; rfl⟩
          simp [familyPoints, familyPlanes, f', update_of_ne hne]
        · exact ⟨rfl, rfl⟩)
    refine ⟨f', F', g, G, ⟨⟨fun i' => ?_, h.family.sphere, h.family.core, ?_⟩, fun i' => ?_,
      h.sphere_homotopic, fun i' x hx => ?_, h.sphere_eq, hsub, hnew.1, hnew.2⟩⟩
    · rcases eq_or_ne i' i with rfl | hne
      · simp only [f', F', update_self]
        refine ⟨hT'.contMDiffOn, hT'.bijective, hT'.apply_zero, fun x hx v => ?_⟩
        by_cases hxb : x ∈ discChart.target
        · obtain ⟨y, hy, w, hw⟩ := exists_pushTube_eq (F := F i') (χ := χ) (A := B)
            isPlaneChart_discChart.source_eq hxb v
          rw [discChart_target] at hy hxb
          rw [hw, (h.family.disc i').mem_boundary_iff y (ball_subset_closedBall hy) w]
          exact iff_of_false (fun hs => (mem_ball.1 hy).ne (mem_sphere.1 hs))
            fun hs => (mem_ball.1 hxb).ne (mem_sphere.1 hs)
        · rw [pushTube_of_notMem (by
            rintro ⟨z, -, rfl⟩
            exact hxb (discChart.map_source (isPlaneChart_discChart.source_eq ▸ mem_univ z)))]
          exact (h.family.disc i').mem_boundary_iff x hx v
      · simp only [f', F', update_of_ne hne]
        exact h.family.disc i'
    · intro i₁ x hx i₂ y hy he
      rw [hrim i₁ x hx, hrim i₂ y hy] at he
      exact h.family.rim i₁ x hx i₂ y hy he
    · rcases eq_or_ne i' i with rfl | hne
      · simpa [f'] using (h.disc_homotopic i').trans hhom
      · simpa [f', update_of_ne hne] using h.disc_homotopic i'
    · rcases eq_or_ne i' i with rfl | hne
      · have hx' : x ∉ discChart '' {z | χ z ≠ 0} := by
          rintro ⟨z, hz, rfl⟩
          exact hA z hz hx
        simp only [f', F', update_self]
        exact ⟨(hT.pushCore_of_notMem isPlaneChart_discChart hx').trans (h.disc_eq i' x hx).1,
          fun v => (pushTube_of_notMem hx' v).trans ((h.disc_eq i' x hx).2 v)⟩
      · simpa [f', F', update_of_ne hne] using h.disc_eq i' x hx
  · have hT := isTubeOn_of_isSphereTube (h.family.sphere j) (h.family.core j)
    have hsep' : ∀ r ∈ KC, r.1 ∈ range (spherePoint j) → r.2 ∉ range (spherePoint j) := by
      rintro r hr ⟨x, hx⟩ ⟨y, hy⟩
      exact hsep r hr (by rw [← hx, ← hy]; rfl)
    obtain ⟨B, hT', hhom, hgen⟩ := hT.exists_push uniqueMDiffOn_univ
      (isPlaneChart_sphereChart x₀.1) hχ hsupp hnn (j := spherePoint j)
      (isClosedEmbedding_spherePoint j)
      (val := familyPoints f g) (D := familyPlanes f g) (fun _ => rfl) (fun _ => rfl)
      (fun l => h.family.isParametrisedBy l) (fun l => (isOpenEmbedding_familyPiece l).continuous)
      hcov h.general h.family.continuousOn (fun x _ => mem_univ x) hKC hKO hsymm hsep' h.ne
    rw [interior_univ] at hhom
    set g' := update g j (pushCore (g j) (G j) (sphereChart x₀.1) χ B)
    set G' := update G j (pushTube (G j) (sphereChart x₀.1) χ B)
    have hnew := hgen (familyPoints f g') (familyPlanes f g') (fun x => by
        simp [familyPoints, spherePoint, g']) (fun x => by
        simp [familyPlanes, spherePoint, g']) (by
        rintro (⟨i, x⟩ | ⟨j', x⟩) hu
        · exact ⟨rfl, rfl⟩
        · have hne : j' ≠ j := fun he => hu ⟨x, by rw [he]; rfl⟩
          simp [familyPoints, familyPlanes, g', update_of_ne hne])
    refine ⟨f, F, g', G', ⟨⟨h.family.disc, fun j' => ?_, fun j' x => ?_, h.family.rim⟩,
      h.disc_homotopic, fun j' => ?_, h.disc_eq, fun j' x hx => ?_, hsub, hnew.1, hnew.2⟩⟩
    · rcases eq_or_ne j' j with rfl | hne
      · simp only [G', update_self]
        refine isSphereTube_of_isTubeOn hT' fun p => ?_
        by_cases hp : p.1 ∈ (sphereChart x₀.1).target
        · obtain ⟨y, -, w, hw⟩ := exists_pushTube_eq (F := G j') (χ := χ) (A := B)
            (isPlaneChart_sphereChart x₀.1).source_eq hp p.2
          exact hw ▸ (h.family.sphere j').mem_interior (y, w)
        · rw [← Prod.mk.eta (p := p), pushTube_of_notMem (by
            rintro ⟨z, -, hz⟩
            exact hp (hz ▸ (sphereChart x₀.1).map_source
              ((isPlaneChart_sphereChart x₀.1).source_eq ▸ mem_univ z)))]
          exact (h.family.sphere j').mem_interior _
      · simpa [G', update_of_ne hne] using h.family.sphere j'
    · rcases eq_or_ne j' j with rfl | hne
      · simpa [g', G'] using hT'.apply_zero x (mem_univ x)
      · simpa [g', G', update_of_ne hne] using h.family.core j' x
    · rcases eq_or_ne j' j with rfl | hne
      · simpa [g'] using (h.sphere_homotopic j').trans hhom
      · simpa [g', update_of_ne hne] using h.sphere_homotopic j'
    · rcases eq_or_ne j' j with rfl | hne
      · have hx' : x ∉ sphereChart x₀.1 '' {z | χ z ≠ 0} := by
          rintro ⟨z, hz, rfl⟩
          exact hA z hz hx
        simp only [g', update_self]
        exact (hT.pushCore_of_notMem (isPlaneChart_sphereChart x₀.1) hx').trans
          (h.sphere_eq j' x hx)
      · simpa [g', update_of_ne hne] using h.sphere_eq j' x hx

/-- The pair of points of a crossing. -/
def crossingPair (c : (ι × Plane) × (κ × TwoSphere)) : FamilyPoint ι κ × FamilyPoint ι κ :=
  (discPoint c.1.1 c.1.2, spherePoint c.2.1 c.2.2)

/-- At most two elements, when there are no three. -/
theorem encard_le_two_of_forall {α : Type*} {s : Set α}
    (h : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, u ≠ v → u ≠ w → v ≠ w → False) : s.encard ≤ 2 := by
  by_contra hlt
  obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq (k := 3)
    (ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤) |>.2 (not_le.1 hlt))
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := encard_eq_three.1 ht
  exact h u (hts (by simp)) v (hts (by simp)) w (hts (by simp)) huv huw hvw

/-- **General position of discs and spheres.** Thickened discs with embedded disjoint rims and
sphere tubes are regularly homotopic, relative to the rims, to families with transverse double
points which cross simply; simple crossings stay, and so do the surfaces near them. -/
theorem exists_generic_position {f : ι → Plane → M} {F : ι → Plane × Plane → M}
    {g : κ → TwoSphere → M} {G : κ → TwoSphere × Plane → M}
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1})
    (hG : ∀ j, IsSphereTube (G j)) (hg : ∀ j x, G j (x, 0) = g j x) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : κ → TwoSphere → M)
      (G' : κ → TwoSphere × Plane → M),
      (∀ i, Manifold.IsNormalThickening (f' i) (F' i)) ∧
      (∀ i, IsRescaledNearRim (F i) (F' i)) ∧
      (∀ i, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f i) (f' i)) ∧
      (∀ j, IsSphereTube (G' j)) ∧ (∀ j x, G' j (x, 0) = g' j x) ∧
      (∀ j, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (g j) (g' j)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ IsGenericFamilyOn (𝓡 2) g' univ ∧
      HasSimpleCrossings f' g' ∧
      (HasSimpleCrossings f g → crossings f' g' = crossings f g ∧
        ∀ c ∈ crossings f g, f' c.1.1 =ᶠ[𝓝 c.1.2] f c.1.1 ∧ g' c.2.1 =ᶠ[𝓝 c.2.2] g c.2.1) := by
  classical
  have hfam : IsTubeFamily f F g G := ⟨hF, hG, hg, fun i x hx i' x' hx' he =>
    Prod.ext_iff.1 (hrim (x₁ := (i, x)) hx (x₂ := (i', x')) hx' he)⟩
  have hcl : IsCompact (closedPoints ι κ) := isCompact_closedPoints
  -- the crossings to keep
  set C : Set ((ι × Plane) × (κ × TwoSphere)) :=
    {c | c ∈ crossings f g ∧ HasSimpleCrossings f g}
  have hCfin : C.Finite := by
    by_cases hs : HasSimpleCrossings f g
    · exact hs.finite.subset fun c hc => hc.1
    · exact finite_empty.subset fun c hc => absurd hc.2 hs
  set CP : Set (FamilyPoint ι κ × FamilyPoint ι κ) :=
    crossingPair '' C ∪ Prod.swap '' (crossingPair '' C)
  set K₀ : Set (FamilyPoint ι κ) := (⋃ i, discPoint i '' Metric.sphere (0 : Plane) 1) ∪
    Prod.fst '' CP
  have hCPcl : ∀ r ∈ CP, r.1 ∈ closedPoints ι κ ∧ r.2 ∈ closedPoints ι κ := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
    · exact ⟨hc.1.1, trivial⟩
    · exact ⟨trivial, hc.1.1⟩
  have hK₀cl : K₀ ⊆ closedPoints ι κ := by
    refine union_subset (iUnion_subset fun i => ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact sphere_subset_closedBall hx
    · rintro _ ⟨r, hr, rfl⟩
      exact (hCPcl r hr).1
  have hK₀c : IsCompact K₀ := (isCompact_iUnion fun i =>
    (isCompact_sphere 0 1).image (isOpenEmbedding_discPoint i).continuous).union
    ((((hCfin.image _).union ((hCfin.image _).image _)).image _).isCompact)
  -- two points over one with one of them at a kept crossing
  have hcross : ∀ r ∈ CP, ∀ v ∈ closedPoints ι κ, r.1 ≠ v →
      familyPoints f g r.1 = familyPoints f g v → (r.1, v) ∈ CP := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩) v hv hne he
    · refine Or.inl ⟨c, hc, Prod.ext rfl ?_⟩
      rcases v with ⟨i, x⟩ | ⟨j, y⟩
      · exact absurd (congrArg (fun z : ι × Plane => (discPoint z.1 z.2 : FamilyPoint ι κ))
          (hc.2.disc_unique c hc.1 i x hv he.symm)).symm hne
      · exact (congrArg (fun z : κ × TwoSphere => (spherePoint z.1 z.2 : FamilyPoint ι κ))
          (hc.2.sphere_unique c hc.1 j y (he.symm.trans hc.1.2))).symm
    · refine Or.inr ⟨crossingPair c, ⟨c, hc, rfl⟩, Prod.ext rfl ?_⟩
      rcases v with ⟨i, x⟩ | ⟨j, y⟩
      · exact (congrArg (fun z : ι × Plane => (discPoint z.1 z.2 : FamilyPoint ι κ))
          (hc.2.disc_unique c hc.1 i x hv (he.symm.trans hc.1.2.symm))).symm
      · exact absurd (congrArg (fun z : κ × TwoSphere => (spherePoint z.1 z.2 : FamilyPoint ι κ))
          (hc.2.sphere_unique c hc.1 j y he.symm)).symm hne
  have htrans : ∀ r ∈ CP,
      Surjective (LinearMap.coprod (familyPlanes f g r.1) (familyPlanes f g r.2)) := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
    · exact hc.2.transverse c hc.1
    · intro y
      obtain ⟨z, hz⟩ := hc.2.transverse c hc.1 y
      refine ⟨z.swap, ?_⟩
      rw [← hz, LinearMap.coprod_apply]
      exact add_comm _ _
  -- near the rims and the kept crossings there are no other double pairs
  set N : Set (FamilyPoint ι κ × FamilyPoint ι κ) := interior {r | r.1 ∈ closedPoints ι κ →
    r.2 ∈ closedPoints ι κ → familyPoints f g r.1 = familyPoints f g r.2 → r.1 = r.2 ∨ r ∈ CP}
  have hN : K₀ ×ˢ K₀ ⊆ N := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hbad : u ≠ v → familyPoints f g u = familyPoints f g v → (u, v) ∈ CP := fun huv heq => by
      have huo := hfam.mem_openPoints (hK₀cl hu) (hK₀cl hv) huv heq
      rcases hu with hu | ⟨r, hr, rfl⟩
      · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hu
        exact absurd (mem_sphere.1 hx) (mem_ball.1 huo).ne
      · exact hcross r hr v (hK₀cl hv) huv heq
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hfam.eventually_eq_or_eq (hK₀cl hu) (hK₀cl hv)
      fun huv heq => htrans _ (hbad huv heq)] with r hr h1 h2 heq
    rcases hr h1 h2 heq with hr' | rfl
    · exact Or.inl hr'
    · exact or_iff_not_imp_left.2 fun hne => hbad hne heq
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    generalized_tube_lemma hK₀c hK₀c isOpen_interior hN
  set W := U ∩ V
  have hKW : K₀ ⊆ W := subset_inter hKU hKV
  obtain ⟨A, A', hA, hA', hKA, hLA, hAA⟩ := SeparatedNhds.of_isCompact_isCompact hK₀c
    (hcl.diff (hU.inter hV)) (disjoint_left.2 fun u hu hu' => hu'.2 (hKW hu))
  have hAW : ∀ u ∈ closedPoints ι κ, u ∉ W → u ∉ closure A := fun u hu hu' hu'' => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hu'' A' hA' (hLA ⟨hu, hu'⟩)
    exact disjoint_left.1 hAA hw' hw
  -- the pairs of a disc and a sphere to keep apart
  set KC : Set (FamilyPoint ι κ × FamilyPoint ι κ) := {r | HasSimpleCrossings f g ∧
    r.1 ∈ closedPoints ι κ ∧ r.2 ∈ closedPoints ι κ ∧ r.1.isLeft ≠ r.2.isLeft ∧ ¬(r ∈ A ×ˢ A)}
  have hKCc : IsCompact KC := by
    by_cases hs : HasSimpleCrossings f g
    · have heq : KC = ((closedPoints ι κ ×ˢ closedPoints ι κ) ∩
          (range Sum.inl ×ˢ range Sum.inr ∪ range Sum.inr ×ˢ range Sum.inl)) \ (A ×ˢ A) := by
        ext ⟨(u | u), (v | v)⟩ <;> simp [KC, hs, and_assoc]
      rw [heq]
      exact ((hcl.prod hcl).inter_right ((isClosed_range_inl.prod isClosed_range_inr).union
        (isClosed_range_inr.prod isClosed_range_inl))).diff (hA.prod hA)
    · exact isCompact_empty.of_isClosed_subset
        (by
          rw [show KC = ∅ from eq_empty_of_forall_notMem fun r hr => hs hr.1]
          exact isClosed_empty)
        fun r hr => absurd hr.1 hs
  have hKCs : ∀ r ∈ KC, r.swap ∈ KC := fun r hr =>
    ⟨hr.1, hr.2.2.1, hr.2.1, Ne.symm hr.2.2.2.1, fun h => hr.2.2.2.2 ⟨h.2, h.1⟩⟩
  have hne : ∀ r ∈ KC, familyPoints f g r.1 ≠ familyPoints f g r.2 := by
    rintro ⟨u | u, v | v⟩ ⟨hs, hu, hv, hlr, hA'⟩ he
    · exact hlr rfl
    · have hc : ((u.1, u.2), (v.1, v.2)) ∈ C := ⟨⟨hu, he⟩, hs⟩
      exact hA' ⟨hKA (Or.inr ⟨_, Or.inl ⟨_, hc, rfl⟩, rfl⟩),
        hKA (Or.inr ⟨_, Or.inr ⟨_, ⟨_, hc, rfl⟩, rfl⟩, rfl⟩)⟩
    · have hc : ((v.1, v.2), (u.1, u.2)) ∈ C := ⟨⟨hv, he.symm⟩, hs⟩
      exact hA' ⟨hKA (Or.inr ⟨_, Or.inr ⟨_, ⟨_, hc, rfl⟩, rfl⟩, rfl⟩),
        hKA (Or.inr ⟨_, Or.inl ⟨_, hc, rfl⟩, rfl⟩)⟩
    · exact hlr rfl
  -- the starting state
  have hWpair : ∀ u ∈ W ∩ openPoints ι κ, ∀ v ∈ W ∩ openPoints ι κ, u ≠ v →
      familyPoints f g u = familyPoints f g v → (u, v) ∈ CP := fun u hu v hv huv heq =>
    ((interior_subset (hUV (mk_mem_prod hu.1.1 hv.1.2)) :) (openPoints_subset hu.2)
      (openPoints_subset hv.2) heq).resolve_left huv
  have hleft : ∀ r ∈ CP, r.1.isLeft ≠ r.2.isLeft := by
    rintro _ (⟨c, -, rfl⟩ | ⟨_, ⟨c, -, rfl⟩, rfl⟩) <;>
      simp [crossingPair, discPoint, spherePoint]
  have hstart : IsPlaced f F g G A KC f F g G (W ∩ openPoints ι κ) := by
    refine ⟨hfam, fun i => ?_, fun j => ?_, fun i x _ => ⟨rfl, fun _ => rfl⟩, fun j x _ => rfl,
      inter_subset_right, ⟨fun u hu v hv w hw huv huw hvw h1 h2 => ?_,
      fun u hu v hv huv h1 => htrans _ (hWpair u hu v hv huv h1)⟩, hne⟩
    · have hT := isTubeOn_of_isNormalThickening (hF i)
      exact .refl hT.contMDiffOn_core fun x hx => hT.injective_mfderivWithin_core
        (uniqueDiffOn_convex (convex_closedBall (0 : Plane) 1)
          ⟨0, by simp [interior_closedBall _ one_ne_zero]⟩).uniqueMDiffOn hx
    · have hT := isTubeOn_of_isSphereTube (hG j) (hg j)
      exact .refl hT.contMDiffOn_core fun x hx =>
        hT.injective_mfderivWithin_core uniqueMDiffOn_univ hx
    · have e1 := hleft _ (hWpair u hu v hv huv h1)
      have e2 := hleft _ (hWpair u hu w hw huw h2)
      have e3 := hleft _ (hWpair v hv w hw hvw (h1.symm.trans h2))
      revert e1 e2 e3
      cases u.isLeft <;> cases v.isLeft <;> cases w.isLeft <;> simp
  -- the pieces and their cut-offs
  obtain ⟨t, ht⟩ := exists_sphereChart_cover
  have hL : closedPoints ι κ \ W ⊆ ⋃ n : ℕ, ⋃ k, familyPiece t k '' ball 0 n := by
    rintro u ⟨hu, huW⟩
    have huo : u ∈ openPoints ι κ := by
      rcases u with ⟨i, x⟩ | ⟨j, y⟩
      · refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hu) fun hx => huW (hKW ?_))
        exact Or.inl (mem_iUnion.2 ⟨i, x, mem_sphere.2 hx, rfl⟩)
      · trivial
    obtain ⟨k, z, rfl⟩ := mem_iUnion.1 (openPoints_subset_iUnion ht huo)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, z, mem_ball_zero_iff.2 hn, rfl⟩⟩
  obtain ⟨R, hR⟩ := (hcl.diff (hU.inter hV)).elim_directed_cover _
    (fun n : ℕ => isOpen_iUnion fun k => (isOpenEmbedding_familyPiece k).isOpenMap _ isOpen_ball)
    hL (Monotone.directed_le fun m n hmn => iUnion_mono fun k =>
      image_mono (ball_subset_ball (Nat.cast_le.2 hmn)))
  have hΩ : ∀ k : ι ⊕ (κ × t), IsOpen (ball (0 : ℂ) R ∩ familyPiece t k ⁻¹' (closure A)ᶜ) :=
    fun k => isOpen_ball.inter
      (isClosed_closure.isOpen_compl.preimage (isOpenEmbedding_familyPiece k).continuous)
  choose χ hχs hχ hχr using fun k => (hΩ k).exists_contDiff_support_eq (n := ⊤)
  have hsupp : ∀ k, HasCompactSupport (χ k) := fun k => by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R) (isClosed_tsupport _) ?_
    refine closure_minimal ?_ isClosed_closedBall
    rw [hχs k]
    exact inter_subset_left.trans ball_subset_closedBall
  -- the induction over the pieces
  have := Fintype.ofFinite (ι ⊕ (κ × t))
  have hind : ∀ S : Finset (ι ⊕ (κ × t)), ∃ f' F' g' G', IsPlaced f F g G A KC f' F' g' G'
      (W ∩ openPoints ι κ ∪ ⋃ k ∈ S, familyPiece t k '' {z | χ k z ≠ 0}) := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨f, F, g, G, by simpa using hstart⟩
    | @insert k S _ ih =>
      obtain ⟨f', F', g', G', h'⟩ := ih
      obtain ⟨f'', F'', g'', G'', h''⟩ := h'.exists_step ht hKCc
        (fun r hr => ⟨hr.2.1, hr.2.2.1⟩) hKCs (fun r hr => hr.2.2.2.1) k (hχ k) (hsupp k)
        (fun z => (hχr k (mem_range_self z)).1) fun z hz hzA =>
          ((hχs k).subset (mem_support.2 hz)).2 (subset_closure hzA)
      refine ⟨f'', F'', g'', G'', ?_⟩
      rwa [Finset.set_biUnion_insert, union_comm (familyPiece t k '' _), ← union_assoc]
  obtain ⟨f', F', g', G', hP⟩ := hind Finset.univ
  have hgen : IsInGeneralPosition (familyPoints f' g') (familyPlanes f' g') (openPoints ι κ) := by
    refine hP.general.mono fun u hu => ?_
    by_cases huW : u ∈ W
    · exact Or.inl ⟨huW, hu⟩
    · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 (hR ⟨openPoints_subset hu, huW⟩)
      refine Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_univ k, z, ?_, rfl⟩)
      exact mem_support.1 ((hχs k).symm.subset ⟨hz, hAW _ (openPoints_subset hu) huW⟩)
  have hopen : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, u ≠ v →
      familyPoints f' g' u = familyPoints f' g' v → u ∈ openPoints ι κ :=
    fun u hu v hv => hP.family.mem_openPoints hu hv
  have htr : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, u ≠ v →
      familyPoints f' g' u = familyPoints f' g' v →
      Surjective (LinearMap.coprod (familyPlanes f' g' u) (familyPlanes f' g' v)) :=
    fun u hu v hv huv he => hgen.transverse u (hopen u hu v hv huv he) v
      (hopen v hv u hu huv.symm he.symm) huv he
  have htriple : ∀ u ∈ closedPoints ι κ, ∀ v ∈ closedPoints ι κ, ∀ w ∈ closedPoints ι κ,
      u ≠ v → u ≠ w → v ≠ w → familyPoints f' g' u = familyPoints f' g' v →
      familyPoints f' g' u ≠ familyPoints f' g' w := fun u hu v hv w hw huv huw hvw h1 h2 =>
    hgen.no_triple u (hopen u hu v hv huv h1) v (hopen v hv u hu huv.symm h1.symm) w
      (hopen w hw u hu huw.symm h2.symm) huv huw hvw h1 h2
  have hdinj : Injective fun z : ι × Plane => (discPoint z.1 z.2 : FamilyPoint ι κ) := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simpa [discPoint] using h
  have hsinj : Injective fun z : κ × TwoSphere => (spherePoint z.1 z.2 : FamilyPoint ι κ) := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simpa [spherePoint] using h
  refine ⟨f', F', g', G', hP.family.disc, fun i => ?_, hP.disc_homotopic, hP.family.sphere,
    hP.family.core, hP.sphere_homotopic, ⟨fun p => encard_le_two_of_forall ?_, ?_⟩,
    ⟨fun p => encard_le_two_of_forall ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun hs => ⟨?_, ?_⟩⟩
  · -- the thickening stays near the rim
    have hKr : IsCompact (closedBall (0 : Plane) 1 \ (discPoint (κ := κ) i ⁻¹' A)) :=
      (isCompact_closedBall 0 1).diff (hA.preimage (isOpenEmbedding_discPoint i).continuous)
    have hKball : ∀ x ∈ closedBall (0 : Plane) 1 \ (discPoint (κ := κ) i ⁻¹' A), ‖x‖ < 1 :=
      fun x hx => lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx.1) fun h => hx.2
        (hKA (Or.inl (mem_iUnion.2 ⟨i, x, mem_sphere_zero_iff_norm.2 h, rfl⟩)))
    obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ < 1, ∀ x ∈ closedBall (0 : Plane) 1 \
        (discPoint (κ := κ) i ⁻¹' A), ‖x‖ ≤ ρ := by
      rcases (closedBall (0 : Plane) 1 \ (discPoint (κ := κ) i ⁻¹' A)).eq_empty_or_nonempty with
        he | he
      · exact ⟨0, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
      · obtain ⟨x, hx, hmax⟩ := hKr.exists_isMaxOn he continuous_norm.continuousOn
        exact ⟨‖x‖, hKball x hx, fun y hy => hmax hy⟩
    refine ⟨(1 - ρ) / 2, id, by linarith, contDiff_id, fun v => by
      rw [fderiv_id]; exact fun _ _ h => h, fun v => ⟨1, one_pos, (one_smul ℝ v).symm⟩,
      fun x hx hx1 v => (hP.disc_eq i x ?_).2 v⟩
    by_contra h
    linarith [hρ x ⟨mem_closedBall_zero_iff.2 hx1, h⟩]
  · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ huv huw hvw
    exact htriple (discPoint u.1 u.2) hu (discPoint v.1 v.2) hv (discPoint w.1 w.2) hw
      (hdinj.ne huv) (hdinj.ne huw) (hdinj.ne hvw) (hu'.trans hv'.symm) (hu'.trans hw'.symm)
  · exact fun a x hx b y hy hne he => htr (discPoint a x) hx (discPoint b y) hy (hdinj.ne hne) he
  · rintro u ⟨-, hu'⟩ v ⟨-, hv'⟩ w ⟨-, hw'⟩ huv huw hvw
    exact htriple (spherePoint u.1 u.2) trivial (spherePoint v.1 v.2) trivial
      (spherePoint w.1 w.2) trivial (hsinj.ne huv) (hsinj.ne huw) (hsinj.ne hvw)
      (hu'.trans hv'.symm) (hu'.trans hw'.symm)
  · exact fun a x _ b y _ hne he =>
      htr (spherePoint a x) trivial (spherePoint b y) trivial (hsinj.ne hne) he
  · refine ((hP.family.finite_doublePairs htr).preimage (f := crossingPair) ?_).subset fun c hc =>
      ⟨hc.1, trivial, by simp [crossingPair, discPoint, spherePoint], hc.2⟩
    rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ - ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ - h
    simpa [crossingPair, discPoint, spherePoint, and_assoc] using h
  · exact fun c hc => hopen (discPoint c.1.1 c.1.2) hc.1 (spherePoint c.2.1 c.2.2) trivial
      (by simp [discPoint, spherePoint]) hc.2
  · exact fun c hc => htr (discPoint c.1.1 c.1.2) hc.1 (spherePoint c.2.1 c.2.2) trivial
      (by simp [discPoint, spherePoint]) hc.2
  · intro c hc a x hx he
    by_contra hne
    exact htriple (discPoint c.1.1 c.1.2) hc.1 (spherePoint c.2.1 c.2.2) trivial
      (discPoint a x) hx (by simp [discPoint, spherePoint]) (hdinj.ne (Ne.symm hne))
      (by simp [discPoint, spherePoint]) hc.2 he.symm
  · intro c hc b y he
    by_contra hne
    exact htriple (spherePoint c.2.1 c.2.2) trivial (discPoint c.1.1 c.1.2) hc.1
      (spherePoint b y) trivial (by simp [discPoint, spherePoint]) (hsinj.ne (Ne.symm hne))
      (by simp [discPoint, spherePoint]) hc.2.symm he.symm
  · have hmem : ∀ c ∈ crossings f g, discPoint c.1.1 c.1.2 ∈ A ∧ spherePoint c.2.1 c.2.2 ∈ A :=
      fun c hc => ⟨hKA (Or.inr ⟨_, Or.inl ⟨c, ⟨hc, hs⟩, rfl⟩, rfl⟩),
        hKA (Or.inr ⟨_, Or.inr ⟨_, ⟨c, ⟨hc, hs⟩, rfl⟩, rfl⟩, rfl⟩)⟩
    ext c
    refine ⟨fun hc => ?_, fun hc => ⟨hc.1, ?_⟩⟩
    · by_cases hcA : crossingPair c ∈ A ×ˢ A
      · refine ⟨hc.1, ?_⟩
        rw [← (hP.disc_eq _ _ hcA.1).1, ← hP.sphere_eq _ _ hcA.2]
        exact hc.2
      · exact absurd hc.2 (hP.ne (crossingPair c)
          ⟨hs, hc.1, trivial, by simp [crossingPair, discPoint, spherePoint], hcA⟩)
    · rw [(hP.disc_eq _ _ (hmem c hc).1).1, hP.sphere_eq _ _ (hmem c hc).2]
      exact hc.2
  · intro c hc
    have h1 : discPoint c.1.1 c.1.2 ∈ A := hKA (Or.inr ⟨_, Or.inl ⟨c, ⟨hc, hs⟩, rfl⟩, rfl⟩)
    have h2 : spherePoint c.2.1 c.2.2 ∈ A :=
      hKA (Or.inr ⟨_, Or.inr ⟨_, ⟨c, ⟨hc, hs⟩, rfl⟩, rfl⟩, rfl⟩)
    constructor
    · filter_upwards [(hA.preimage (isOpenEmbedding_discPoint c.1.1).continuous).mem_nhds h1]
        with x hx
      exact (hP.disc_eq _ x hx).1
    · filter_upwards [(hA.preimage (isOpenEmbedding_spherePoint c.2.1).continuous).mem_nhds h2]
        with x hx
      exact hP.sphere_eq _ x hx

end DiscEmbedding
