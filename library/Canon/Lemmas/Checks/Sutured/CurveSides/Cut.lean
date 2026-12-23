/-
The middle circle of a band bounds exactly when it cuts off a piece that misses the boundary.
-/
import Canon.Lemmas.Checks.Sutured.CurveSides.Band
import Canon.Lemmas.Checks.Sutured.CurveSides.End
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Bounding circles in surfaces with boundary

Let `Y` be a compact connected oriented surface with non-empty boundary.  The middle circle of a
band in `Y` bounds, with integer coefficients, exactly when some component of its complement misses
the boundary of `Y`.

## Main results

* `Checks.CurveSides.injective_homologyMap_core`: if all sides reach the boundary, it does not
  bound.
* `Checks.CurveSides.homologyMap_core_eq_zero`: if a side misses the boundary, it bounds.
* `Checks.CurveSides.homologyMap_core_eq_zero_iff`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

namespace Checks.CurveSides

variable {Y : Type} [TopologicalSpace Y]

/-- The middle circle of a band, as a curve in the surface. -/
def core {u : Circle × ℝ → Y} (hu : Continuous u) : C(Circle, Y) :=
  ⟨fun z => u (z, 0), by fun_prop⟩

/-- If every point off the middle circle of a band is joined off it to a boundary point, no class of
the middle circle bounds. -/
theorem injective_homologyMap_core [CompactSpace Y] (hY : IsTopologicalManifold 2 Y)
    {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u)
    (h : ∀ w, (∀ z, u (z, 0) ≠ w) →
      ∃ b ∈ boundary 2 Y, JoinedIn {y | ∀ z, u (z, 0) ≠ y} w b) :
    Function.Injective
      (HomologicalComplex.homologyMap (singularChainMap ℤ (core hu.continuous)) 1).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  let v : C(↥(univ : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let w : C(Y, ↥(univ : Set Y)) := ⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩
  have e : singularChainMap ℤ (core hu.continuous) ≫ singularChainMap ℤ w =
      singularChainMap ℤ (middle hu.continuous one_pos) ≫
        inclusionChainMap ℤ univ (band u 1) (subset_univ _) := by
    rw [← singularChainMap_comp, inclusionChainMap, ← singularChainMap_comp]
    rfl
  have h1 := congrArg (fun f : singularChainComplexB ℤ Circle ⟶
    singularChainComplexB ℤ (univ : Set Y) => (HomologicalComplex.homologyMap f 1).hom x) e
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hx,
    map_zero] at h1
  obtain ⟨z, hz⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ univ (band u 1)
    (subset_univ _) 1 _).1 h1.symm
  rw [relativeClass_eq_zero hY hu h z, map_zero] at hz
  have hq := quasiIso_middle ℤ hu.isEmbedding one_pos
  have hiso : IsIso (HomologicalComplex.homologyMap
      (singularChainMap ℤ (middle hu.continuous one_pos)) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).1 inferInstance
  exact (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
      (singularChainMap ℤ (middle hu.continuous one_pos)) 1)).1 (hz.symm.trans (map_zero _).symm)

/-- The points of a band are no boundary points. -/
theorem notMem_boundary_band {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u) (p : Circle × ℝ) :
    u p ∉ boundary 2 Y := by
  rw [mem_boundary_iff_of_isOpenEmbedding hu]
  obtain ⟨Θ, hΘ⟩ := exists_chart_prod (k := 1) (m := 1) (y := p.1) (x := p.2)
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) p.1, mem_chart_source _ _⟩
    ⟨(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 1))
      (by simp)).toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
  exact notMem_boundary_of_mem_source Θ hΘ

/-- The complement of the middle circle of a band is open. -/
theorem isOpen_off_middle [T2Space Y] {u : Circle × ℝ → Y} (hu : Continuous u) :
    IsOpen {y | ∀ z, u (z, 0) ≠ y} := by
  have : {y | ∀ z, u (z, 0) ≠ y} = (range (core hu))ᶜ := by
    ext y
    simp [core]
  rw [this]
  exact (isCompact_range (core hu).continuous).isClosed.isOpen_compl

/-- **A component of the complement of the middle circle contains one of the two sides of the
band**, if it is not everything, and its closure is contained in its union with the circle. -/
theorem exists_side_subset [T2Space Y] [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u) {w : Y} (hw : ∀ z, u (z, 0) ≠ w)
    (h : connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w ≠ univ) :
    closure (connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w) ⊆
        connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w ∪ range (core hu.continuous) ∧
      ∃ σ : ℝ, |σ| = 1 ∧
        ∀ p : Circle × ℝ, 0 < σ * p.2 → u p ∈ connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w := by
  set S : Set Y := {y | ∀ z, u (z, 0) ≠ y}
  set U : Set Y := connectedComponentIn S w with hUdef
  have hS : IsOpen S := isOpen_off_middle hu.continuous
  have hU : IsOpen U := hS.connectedComponentIn
  have hUS : U ⊆ S := connectedComponentIn_subset S w
  have hwU : w ∈ U := mem_connectedComponentIn hw
  have hcl : closure U ⊆ U ∪ range (core hu.continuous) := fun y hy => by
    by_cases hyS : y ∈ S
    · refine .inl ?_
      obtain ⟨q, hq, hqU⟩ := mem_closure_iff.1 hy _ hS.connectedComponentIn
        (mem_connectedComponentIn hyS)
      rw [hUdef, connectedComponentIn_eq hqU, ← connectedComponentIn_eq hq]
      exact mem_connectedComponentIn hyS
    · simp only [S, mem_ofPred_eq, not_forall, not_not] at hyS
      exact .inr hyS
  refine ⟨hcl, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, u (z, 0) ∈ closure U := by
    by_contra hne
    push Not at hne
    refine h ((isClopen_iff.1 ⟨isClosed_of_closure_subset fun y hy => ?_, hU⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨w, hwU⟩))
    rcases hcl hy with hy' | ⟨z, rfl⟩
    · exact hy'
    · exact absurd hy (hne z)
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem_closure_iff.1 hz _ hu.isOpen_range (mem_range_self (z, 0))
  have hp0 : p.2 ≠ 0 := fun h0 => hUS hp p.1 (congrArg u (Prod.ext rfl h0.symm))
  have key : ∀ σ : ℝ, σ ≠ 0 → 0 < σ * p.2 → ∀ q : Circle × ℝ, 0 < σ * q.2 → u q ∈ U := by
    intro σ hσ hσp q hq
    have hpre : IsPreconnected {q : Circle × ℝ | 0 < σ * q.2} := by
      have h1 : {q : Circle × ℝ | 0 < σ * q.2} = univ ×ˢ ((fun t => σ * t) ⁻¹' Ioi (0 : ℝ)) := by
        ext q
        simp
      rw [h1]
      exact isPreconnected_univ.prod
        ((convex_Ioi (0 : ℝ)).linear_preimage (σ • LinearMap.id)).isPreconnected
    have h2 := (hpre.image u hu.continuous.continuousOn).subset_connectedComponentIn
      (x := u p) (F := S) (mem_image_of_mem u hσp) (by
        rintro _ ⟨r, hr, rfl⟩ z hz
        have : (0 : ℝ) = r.2 := congrArg Prod.snd (hu.injective hz)
        have hr' : 0 < σ * r.2 := hr
        rw [← this, mul_zero] at hr'
        exact lt_irrefl _ hr')
    rw [hUdef, connectedComponentIn_eq hp]
    exact h2 (mem_image_of_mem u hq)
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · exact ⟨-1, by simp, key (-1) (by norm_num) (by linarith)⟩
  · exact ⟨1, by simp, key 1 one_ne_zero (by linarith)⟩

/-- **If a side of the middle circle of a band misses the boundary, the circle bounds.** -/
theorem homologyMap_core_eq_zero [CompactSpace Y] [PreconnectedSpace Y]
    (hY : IsTopologicalManifold 2 Y) (hb : (boundary 2 Y).Nonempty)
    (μ : ROrientation ℤ 2 ↥(boundary 2 Y)ᶜ) {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u) {w : Y}
    (hw : ∀ z, u (z, 0) ≠ w)
    (h : Disjoint (connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w) (boundary 2 Y))
    (x : (singularChainComplexB ℤ Circle).homology 1) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (core hu.continuous)) 1).hom x = 0 := by
  have := hY.t2Space
  have := hY.locallyPathConnectedSpace
  have hB : band u 1 ⊆ range u := image_subset_range _ _
  obtain ⟨hcl, σ, hσ, hside⟩ := exists_side_subset hu hw fun hU => by
    obtain ⟨b, hbb⟩ := hb
    exact disjoint_left.1 h (hU ▸ mem_univ b) hbb
  set U : Set Y := connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  set O : Set Y := U ∪ band u 1
  have hO : IsOpen O :=
    (isOpen_off_middle hu.continuous).connectedComponentIn.union (isOpen_band hu 1)
  have hOb : Disjoint O (boundary 2 Y) := disjoint_left.2 fun y hy hyb => by
    rcases hy with hy | hy
    · exact disjoint_left.1 h hy hyb
    · obtain ⟨p, rfl⟩ := hB hy
      exact notMem_boundary_band hu p hyb
  have hOc : IsPreconnected O := by
    refine isPreconnected_connectedComponentIn.union (u (1, σ / 2)) (hside _ (by
      show 0 < σ * (σ / 2)
      linarith)) ⟨_, by
      show |σ / 2| < 1
      rw [abs_div, hσ]
      norm_num, rfl⟩ (IsPreconnected.image ?_ u hu.continuous.continuousOn)
    have h1 : {p : Circle × ℝ | |p.2| < 1} = univ ×ˢ Ioo (-1 : ℝ) 1 := by
      ext p
      simp [abs_lt]
    rw [h1]
    exact isPreconnected_univ.prod isPreconnected_Ioo
  have := Subtype.preconnectedSpace hOc
  have : NoncompactSpace O := by
    refine not_compactSpace_iff.1 fun hc => ?_
    have h1 : IsClosed O := (isCompact_iff_compactSpace.2 hc).isClosed
    have h2 := (isClopen_iff.1 ⟨h1, hO⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨u (1, 0), .inr ⟨(1, 0), by simp, rfl⟩⟩)
    obtain ⟨b, hbb⟩ := hb
    exact disjoint_left.1 hOb (h2 ▸ mem_univ b) hbb
  set K : Set O := Subtype.val ⁻¹' (band u 1)ᶜ
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    have h1 : Subtype.val '' K = closure U \ band u 1 := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨subset_closure (q.2.resolve_right hq), hq⟩
      · rintro ⟨hy, hyb⟩
        rcases hcl hy with hy' | ⟨z, rfl⟩
        · exact ⟨⟨y, .inl hy'⟩, hyb, rfl⟩
        · exact absurd ⟨(z, 0), by simp, rfl⟩ hyb
    rw [h1]
    exact (isClosed_closure.sdiff (isOpen_band hu 1)).isCompact
  have hKne : K.Nonempty := ⟨⟨u (1, σ), .inl (hside _ (by
    show 0 < σ * σ
    rw [hσ2]
    exact one_pos))⟩, by
    rintro ⟨p, hp, hpu⟩
    have hp2 : p.2 = σ := congrArg Prod.snd (hu.injective hpu)
    have hp' : |p.2| < 1 := hp
    rw [hp2, hσ] at hp'
    exact lt_irrefl _ hp'⟩
  let g : band u 1 ≃ₜ ↥Kᶜ :=
    { toFun := fun y => ⟨⟨y, .inr y.2⟩, fun hy => hy y.2⟩
      invFun := fun y => ⟨y.1, not_not.1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let gc : C(band u 1, ↥Kᶜ) := ⟨g, g.continuous⟩
  have hg : QuasiIso (singularChainMap ℤ gc) :=
    quasiIso_singularChainMap_of_homotopyEquiv ℤ _ g.toHomotopyEquiv fun _ => rfl
  have hm := quasiIso_middle ℤ hu.isEmbedding one_pos
  have hc : QuasiIso (singularChainMap ℤ (gc.comp (middle hu.continuous one_pos))) := by
    rw [singularChainMap_comp]
    infer_instance
  let j : O → ↥(boundary 2 Y)ᶜ := fun y => ⟨y, disjoint_left.1 hOb y.2⟩
  have hj : IsOpenEmbedding j := by
    refine .of_comp j (isClosed_boundary_of_forall_exists_chart
      fun x => hY.exists_halfSpace_chart x).isOpen_compl.isOpenEmbedding_subtypeVal
      hO.isOpenEmbedding_subtypeVal
  obtain ⟨ν, -⟩ := ROrientation.exists_map_eq j hj μ
  have h0 := homologyMap_eq_zero_of_end (hY.of_isOpen hO) (by
    rw [boundary_subtype_of_isOpen hO]
    ext y
    exact ⟨fun hy => disjoint_left.1 hOb y.2 hy, fun hy => hy.elim⟩) ν hK hKne
    (gc.comp (middle hu.continuous one_pos)) hc x
  let v : C(↥(univ : Set O), Y) := ⟨fun y => y.1, by fun_prop⟩
  have e : singularChainMap ℤ (gc.comp (middle hu.continuous one_pos)) ≫
      inclusionChainMap ℤ univ Kᶜ (subset_univ _) ≫ singularChainMap ℤ v =
        singularChainMap ℤ (core hu.continuous) := by
    rw [inclusionChainMap, ← singularChainMap_comp, ← singularChainMap_comp]
    rfl
  rw [← e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  exact (congrArg (HomologicalComplex.homologyMap (singularChainMap ℤ v) 1).hom h0).trans
    (map_zero _)

/-- **The middle circle of a band in a connected oriented surface with boundary bounds exactly when
it cuts off a piece that misses the boundary.** -/
theorem homologyMap_core_eq_zero_iff [CompactSpace Y] [PreconnectedSpace Y]
    (hY : IsTopologicalManifold 2 Y) (hb : (boundary 2 Y).Nonempty)
    (μ : ROrientation ℤ 2 ↥(boundary 2 Y)ᶜ) {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u) :
    HomologicalComplex.homologyMap (singularChainMap ℤ (core hu.continuous)) 1 = 0 ↔
      ∃ w, (∀ z, u (z, 0) ≠ w) ∧
        Disjoint (connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w) (boundary 2 Y) := by
  have := hY.t2Space
  have := hY.locallyPathConnectedSpace
  refine ⟨fun h => ?_, fun ⟨w, hw, h⟩ => ?_⟩
  · by_contra hne
    push Not at hne
    have hinj := injective_homologyMap_core hY hu fun w hw => by
      obtain ⟨b, hbU, hb⟩ := not_disjoint_iff.1 (hne w hw)
      have hU : IsPathConnected (connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w) :=
        ((isOpen_off_middle hu.continuous).connectedComponentIn.isConnected_iff_isPathConnected).1
          (isConnected_connectedComponentIn_iff.2 (show w ∈ {y | ∀ z, u (z, 0) ≠ y} from hw))
      exact ⟨b, hb, (hU.joinedIn w (mem_connectedComponentIn hw) b hbU).mono
        (connectedComponentIn_subset _ _)⟩
    let ψ : (singularChainComplexB ℤ Circle).homology 1 ≃ₗ[ℤ] ℤ :=
      Hurewicz.circleHomologyOneEquiv (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        ULift.moduleEquiv
    have h1 : ψ.symm 1 = ψ.symm 0 := hinj (by rw [h]; rfl)
    exact one_ne_zero (ψ.symm.injective h1)
  · ext x
    exact homologyMap_core_eq_zero hY hb μ hu hw h x

end Checks.CurveSides
