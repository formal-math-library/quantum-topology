/-
Holomorphic triangles in the symmetric product whose domain is a union of disjoint triangles.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.HS.AvoidDense
import Canon.Lemmas.FloerAnalysis.HS.ProductSplit
import Canon.Lemmas.FloerAnalysis.HS.ThreePointDisc
import Canon.Lemmas.FloerAnalysis.Stab.SplitDisk
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.StandardDisk

/-!
# The product of small triangles

Let `K 1, …, K d` be disjoint closed triangular regions of a surface, each carried conformally
onto the closed disc with the vertices at `-i`, `-1`, `i`.  For the complex structure of the
symmetric product the product of the inverse maps is a holomorphic triangle, and it is the only
one with these vertices whose multiplicity vanishes at a dense set of points outside the regions.
This is the count behind the leading coefficient of the map to a small translate.

## Main results

* `FloerAnalysis.IsTriangleRegion`: a region with its conformal map.
* `FloerAnalysis.exists_productDisc`: a product of holomorphic maps is a holomorphic disc.
* `FloerAnalysis.exists_components_of_avoids`: a confined disc is such a product.
* `FloerAnalysis.IsTriangleRegion.eqOn_inverse`: one component of a triangle.
* `FloerAnalysis.exists_productTriangle`: the product triangle.
* `FloerAnalysis.eq_productTriangle`: it is the only one.
-/

open Set Filter Topology Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A closed region `K` with a map `Φ` onto the closed disc, holomorphic inside, with inverse
`Ψ`, that sends the points of the curves `A` to the arc of non-negative real part and those of
the curves `B` to the other half of the circle. -/
structure IsTriangleRegion (K A B : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) : Prop where
  continuousOn : ContinuousOn Φ K
  mapsTo : MapsTo Φ K (closedBall 0 1)
  left_inv : ∀ p ∈ K, Ψ (Φ p) = p
  inv_continuousOn : ContinuousOn Ψ (closedBall 0 1)
  inv_mapsTo : MapsTo Ψ (closedBall 0 1) K
  right_inv : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (Ψ z) = z
  mdifferentiable : ∀ p ∈ interior K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ p
  inv_mdifferentiable : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ z
  side_right : ∀ p ∈ K, p ∈ A → ‖Φ p‖ = 1 ∧ 0 ≤ (Φ p).re
  side_left : ∀ p ∈ K, p ∈ B → ‖Φ p‖ = 1 ∧ (Φ p).re ≤ 0

theorem IsTriangleRegion.image_eq {K A B : Set S} {Φ : S → ℂ} {Ψ : ℂ → S}
    (h : IsTriangleRegion K A B Φ Ψ) : Ψ '' closedBall 0 1 = K :=
  Subset.antisymm h.inv_mapsTo.image_subset fun p hp => ⟨Φ p, h.mapsTo hp, h.left_inv p hp⟩

/-- A finite family of disjoint compact sets of a Hausdorff space has disjoint open
neighbourhoods. -/
theorem exists_disjoint_opens {T : Type*} [TopologicalSpace T] [T2Space T] {d : ℕ}
    {K : Fin d → Set T} (hK : ∀ k, IsCompact (K k))
    (hd : Pairwise (Function.onFun Disjoint K)) :
    ∃ U : Fin d → Set T, (∀ k, IsOpen (U k)) ∧ (∀ k, K k ⊆ U k) ∧
      Pairwise (Function.onFun Disjoint U) := by
  choose N M hN hM hKN hKM hNM using fun i j : Fin d => fun h : i ≠ j =>
    SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd h)
  refine ⟨fun k => ⋂ (j : Fin d) (h : k ≠ j), N k j h ∩ M j k h.symm,
    fun k => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h =>
      (hN k j h).inter (hM j k h.symm),
    fun k => subset_iInter fun j => subset_iInter fun h =>
      subset_inter (hKN k j h) (hKM j k h.symm), fun i j h => ?_⟩
  exact (hNM i j h).mono (fun p hp => (mem_iInter₂.1 hp j h).1)
    fun p hp => (mem_iInter₂.1 hp i h.symm).2

variable [RiemannSurface S]

/-- **One triangular component.**  A map of the closed disc into a triangular region, holomorphic
inside, with the two kinds of sides on the curves and the vertices of the region, is the inverse
of its map. -/
theorem IsTriangleRegion.eqOn_inverse {K A B : Set S} {Φ : S → ℂ} {Ψ : ℂ → S}
    (hR : IsTriangleRegion K A B Φ Ψ) {g : ℂ → S} (hgc : ContinuousOn g (closedBall 0 1))
    (hgK : MapsTo g (closedBall 0 1) K)
    (hgd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → g z ∈ A) (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → g z ∈ B)
    (hvert : ∀ z : ℂ, z = -I ∨ z = -1 ∨ z = I → g z = Ψ z) :
    EqOn g Ψ (closedBall 0 1) := by
  have hcm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hgfix : ∀ w : ℂ, w = -I ∨ w = -1 ∨ w = I → Φ (g w) = w := fun w hw => by
    rw [hvert w hw, hR.right_inv w (by rcases hw with rfl | rfl | rfl <;> simp)]
  have hopen : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ interior K := by
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hgd with
      ⟨a, ha⟩ | ho
    · have h := EqOn.of_subset_closure (g := fun _ => a) ha hgc continuousOn_const
        ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
      have h1 := hgfix (-I) (Or.inl rfl)
      have h2 := hgfix I (Or.inr (Or.inr rfl))
      rw [show g (-I) = a from h hcm] at h1
      rw [show g I = a from h (mem_closedBall_zero_iff.2 (by simp)), h1] at h2
      have := congrArg Complex.im h2
      norm_num at this
    · exact fun w hw => interior_maximal
        (by rintro _ ⟨v, hv, rfl⟩; exact hgK (ball_subset_closedBall hv))
        (ho _ Subset.rfl isOpen_ball) (mem_image_of_mem _ hw)
  intro z hz
  have hg := eqOn_id_of_three_arcs (g := fun w => Φ (g w)) (hR.continuousOn.comp hgc hgK)
    (fun w hw => (mdifferentiableAt_iff_differentiableAt.1
      ((hR.mdifferentiable _ (hopen w hw)).comp w (hgd w hw))).differentiableWithinAt)
    (fun w hw => ?_)
    (fun w hw hre => (hR.side_right _ (hgK (mem_closedBall_zero_iff.2 hw.le)) (hA w hw hre)).2)
    (fun w hw hre => (hR.side_left _ (hgK (mem_closedBall_zero_iff.2 hw.le)) (hB w hw hre)).2)
    (hgfix _ (Or.inl rfl)) (hgfix _ (Or.inr (Or.inl rfl))) (hgfix _ (Or.inr (Or.inr rfl))) hz
  · simp only [id_eq] at hg
    rw [← hR.left_inv _ (hgK hz), hg]
  · rcases le_total 0 w.re with h | h
    · exact (hR.side_right _ (hgK (mem_closedBall_zero_iff.2 hw.le)) (hA w hw h)).1
    · exact (hR.side_left _ (hgK (mem_closedBall_zero_iff.2 hw.le)) (hB w hw h)).1

variable [Nonempty S] {d : ℕ} {K : Fin d → Set S} {A B : Set S}
  {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}

/-- **A product disc.**  The product of maps of the closed disc into the surface that are
holomorphic inside is holomorphic for the complex structure of the symmetric product. -/
theorem exists_productDisc (hΨ : ∀ k, ContinuousOn (Ψ k) (closedBall 0 1))
    (hd : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Ψ k) z) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, u z = mk fun k => Ψ k z) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u := by
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => mk fun k => Ψ k z, mk.continuous.comp (continuous_pi fun k =>
      (hΨ k).comp_continuous continuous_subtype_val fun z => z.2)⟩ with hu
  refine ⟨u, fun z => rfl, StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_⟩
  have hext : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension u w = mk fun k => Ψ k w := fun w hw => by
    simp [diskExtension, hw, hu]
  set p : Fin d → S := fun k => Ψ k z with hp
  set c : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k)
  set G := writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
    (mk : (Fin d → S) → SymmetricProductSpace S d) with hG
  have hGd : ∀ᶠ e in 𝓝 c, DifferentiableAt ℂ G e := by
    have h := (contMDiffAt_iff.1 (contMDiff_mk (S := S) p)).2
    rw [show range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = univ from
      eq_univ_of_forall fun y => ⟨y, rfl⟩, contDiffWithinAt_univ] at h
    exact (ContDiffAt.eventually (n := 1) h (by simp)).mono fun e he =>
      he.differentiableAt one_ne_zero
  have hcont : ∀ k, ContinuousAt (Ψ k) z := fun k => (hd k z hz).continuousAt
  have hh : ContinuousAt (fun w k => chartAt ℂ (p k) (Ψ k w)) z := continuousAt_pi.2 fun k =>
    ((chartAt ℂ (p k)).continuousAt (mem_chart_source ℂ (p k))).comp (f := Ψ k) (x := z) (hcont k)
  filter_upwards [(isOpen_ball.eventually_mem hz).eventually_nhds,
    (eventually_all.2 fun k => (hcont k).eventually_mem
      ((chartAt ℂ (p k)).open_source.mem_nhds (mem_chart_source ℂ (p k)))).eventually_nhds,
    hh.eventually hGd] with w hw hws hwG
  have hd : DifferentiableAt ℂ (fun v k => chartAt ℂ (p k) (Ψ k v)) w :=
    differentiableAt_pi.2 fun k => mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (p k)) (hws.self_of_nhds k)).comp w
        (hd k w hw.self_of_nhds))
  refine (hwG.comp w hd).congr_of_eventuallyEq ?_
  filter_upwards [hw, hws] with v hv hvs
  rw [hext z (ball_subset_closedBall hz), hext v (ball_subset_closedBall hv)]
  show _ = G fun k => chartAt ℂ (p k) (Ψ k v)
  rw [hG]
  exact congrArg (fun q => extChartAt 𝓘(ℂ, Fin d → ℂ) (mk p) (mk q))
    (funext fun k => ((chartAt ℂ (p k)).left_inv (hvs k)).symm)

/-- **The product triangle.**  The product of the inverse conformal maps is holomorphic for the
complex structure of the symmetric product. -/
theorem exists_productTriangle (hR : ∀ k, IsTriangleRegion (K k) A B (Φ k) (Ψ k)) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, u z = mk fun k => Ψ k z) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u :=
  exists_productDisc (fun k => (hR k).inv_continuousOn) fun k => (hR k).inv_mdifferentiable

/-- **The components of a confined disc.**  A disc, holomorphic for the complex structure, that
avoids inside a dense set of the points outside disjoint compact sets and has at some parameter
one point in each of them is the product of continuous maps into these sets, holomorphic inside. -/
theorem exists_components_of_avoids (hKc : ∀ k, IsCompact (K k))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    {p₀ : Fin d → S} (hp₀ : ∀ k, p₀ k ∈ K k) {z₀ : ℂ} (hcm : z₀ ∈ closedBall (0 : ℂ) 1)
    (hstart : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = z₀ → u z = mk p₀)
    {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    ∃ f : Fin d → ℂ → S, (∀ k, ContinuousOn (f k) (closedBall 0 1)) ∧
      (∀ k, MapsTo (f k) (closedBall 0 1) (K k)) ∧
      (∀ k, ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f k) z) ∧
      (∀ z : closedBall (0 : ℂ) 1, u z = mk fun k => f k z) ∧
      ∀ z : closedBall (0 : ℂ) 1, ∀ p : Fin d → S, (∀ k, p k ∈ K k) → u z = mk p →
        ∀ k, f k z = p k := by
  obtain ⟨U, hUo, hKU, hUd⟩ := exists_disjoint_opens hKc hdisj
  have huc : ContinuousOn (diskExtension u) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension u
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => by
    simp [diskExtension, z.2]
  have hmd : ∀ z ∈ ball (0 : ℂ) 1,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (diskExtension u) z := fun z hz => by
    refine mdifferentiableAt_iff_target.2
      ⟨huc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall),
        mdifferentiableAt_iff_differentiableAt.2 ?_⟩
    exact StandardDisk.differentiableAt_chartAt_comp hu hz (mem_chart_source _ _)
  have hin : ∀ z : closedBall (0 : ℂ) 1, ∀ p ∈ points (u z), ∃ k, p ∈ K k := by
    intro z p hp
    by_contra hne
    push Not at hne
    refine forall_mem_of_avoids_dense huc hmd
      (isClosed_iUnion_of_finite fun k => (hKc k).isClosed).isOpen_compl hD
      (fun w hw q hq => hext ⟨w, ball_subset_closedBall hw⟩ ▸
        havoid ⟨w, ball_subset_closedBall hw⟩ (mem_ball_zero_iff.1 hw) q hq) hcm ?_ z z.2 p
      (by simpa using hne) (by rw [hext]; exact hp)
    intro q hq hqu
    rw [hext ⟨_, hcm⟩, hstart _ rfl] at hqu
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hqu
    exact hq (mem_iUnion.2 ⟨k, hp₀ k⟩)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨f, hfc, hfU, hfu⟩ := exists_boxSplit hUo hUd u.continuous
    (fun z p hp => (hin z p hp).imp fun k hk => hKU k hk)
    (z₀ := ⟨z₀, hcm⟩) (fun k => hKU k (hp₀ k)) (hstart _ rfl)
  have hfK : ∀ k z, f k z ∈ K k := fun k z => by
    obtain ⟨j, hj⟩ := hin z (f k z) (by rw [hfu]; exact mem_points_mk.2 ⟨k, rfl⟩)
    rcases eq_or_ne j k with rfl | hne
    · exact hj
    · exact absurd (hfU k z) (disjoint_left.1 (hUd hne) (hKU j hj))
  have hpt : ∀ k z, f k z ∈ points (u z) := fun k z => by
    rw [hfu]; exact mem_points_mk.2 ⟨k, rfl⟩
  classical
  let F : ℂ → Fin d → S := fun w k => if h : w ∈ closedBall (0 : ℂ) 1 then f k ⟨w, h⟩
    else f k ⟨z₀, hcm⟩
  have hFc : ∀ k, ContinuousOn (fun w => F w k) (closedBall 0 1) := fun k =>
    continuousOn_iff_continuous_domRestrict.2 ((hfc k).congr fun w => by
      simp only [F, domRestrict_apply, dif_pos w.2])
  have hFK : ∀ k, ∀ w ∈ closedBall (0 : ℂ) 1, F w k ∈ K k := fun k w hw => by
    simp only [F, dif_pos hw]
    exact hfK k _
  have hFinj : ∀ w ∈ closedBall (0 : ℂ) 1, Function.Injective (F w) := fun w hw i j hij => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hFK i w hw) (hij ▸ hFK j w hw)
  have hFd : ∀ k, ∀ w ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v => F v k) w := by
    intro k w hw
    have hnb : closedBall (0 : ℂ) 1 ∈ 𝓝 w :=
      mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
    refine mdifferentiableAt_of_mk_comp (hmd w hw)
      (continuousAt_pi.2 fun j => (hFc j).continuousAt hnb) ?_
      (hFinj w (ball_subset_closedBall hw)) k
    filter_upwards [hnb] with v hv
    rw [hext ⟨v, hv⟩, hfu]
    simp only [F, dif_pos hv]
  refine ⟨fun k w => F w k, hFc, fun k w hw => hFK k w hw, hFd, fun z => ?_, fun z p hp he k => ?_⟩
  · rw [hfu z]
    simp only [F, dif_pos z.2]
  · have h := injOn_mk_box hUd (fun j => hKU j (hFK j z z.2)) (fun j => hKU j (hp j)) (by
      rw [← he, hfu z]
      simp only [F, dif_pos z.2])
    exact congrFun h k

/-- **Uniqueness of the product triangle.**  A triangle that is holomorphic for the complex
structure, has its two kinds of sides on the curves and the vertices of the regions, and avoids
inside a dense set of the points outside the regions is the product triangle. -/
theorem eq_productTriangle (hR : ∀ k, IsTriangleRegion (K k) A B (Φ k) (Ψ k))
    (hdisj : Pairwise (Function.onFun Disjoint K))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      ∀ p ∈ points (u z), p ∈ A)
    (hB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      ∀ p ∈ points (u z), p ∈ B)
    (hvert : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I ∨ (z : ℂ) = -1 ∨ (z : ℂ) = I →
      u z = mk fun k => Ψ k z)
    {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    ∀ z, u z = mk fun k => Ψ k z := by
  have hKc : ∀ k, IsCompact (K k) := fun k =>
    (hR k).image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).inv_continuousOn
  have hcm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hKc hdisj hu
    (fun k => (hR k).inv_mapsTo hcm) hcm (fun z hz => (hvert z (Or.inl hz)).trans (by rw [hz])) hD havoid
  intro z
  rw [hfu z]
  refine congrArg _ (funext fun k => ?_)
  have hpt : ∀ w : closedBall (0 : ℂ) 1, f k w ∈ points (u w) := fun w => by
    rw [hfu]; exact mem_points_mk.2 ⟨k, rfl⟩
  refine (hR k).eqOn_inverse (hfc k) (hfK k) (hfd k)
    (fun w hw hre => hA ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre _ (hpt _))
    (fun w hw hre => hB ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre _ (hpt _))
    (fun w hw => ?_) z.2
  have hwc : w ∈ closedBall (0 : ℂ) 1 := by rcases hw with rfl | rfl | rfl <;> simp
  exact hfp ⟨w, hwc⟩ (fun j => Ψ j w) (fun j => (hR j).inv_mapsTo hwc) (hvert ⟨w, hwc⟩ hw) k

end FloerAnalysis
