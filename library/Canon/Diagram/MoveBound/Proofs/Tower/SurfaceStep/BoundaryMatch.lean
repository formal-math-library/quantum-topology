/-
The match of two mirrored boundaries with midpoints for their letters.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Mirror
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Pullback
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Sides
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Spine

/-!
# Mirrored boundaries with midpoints

Over mirrored boundary edges the values pulled back are the values at the other end.  So the
midpoints that are put on the edges with a letter lie over each other, with one letter and one
anchor, and the linear extension of the map of boundaries matches the boundaries with midpoints.

## Main results

* `LowDimensionalTopology.Tower.exists_boundaryMatch`: **the match**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The match.**  The boundaries with midpoints of two mirrored refinements match, with equal
anchors and offsets, and the upper one stays over the edges of the old boundary and fills it. -/
theorem exists_boundaryMatch {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DecidableEq W] [LinearOrder W]
    {T : Finset (Finset V)} {R : Finset (Finset W)} {h f : V → W} {π : V → V → List W} {L A : ℕ}
    {free : Finset W → Finset W} {rank : Finset W → ℕ} (hK : IsCollapse R rank free)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π) (hTP : HasUniqueWeights T)
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x)
    (hπb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y])
    {R₁ : Finset (Finset W)} {ρ₁ : W → W} {ω₁ : W → FreeGroup (W × W)}
    (hA₁ : IsAnchored R R₁ ρ₁) (hP₁ : HasUniqueWeights R₁)
    {T₁ : Finset (Finset V)} {ρt : V → V} {ωt : V → FreeGroup (W × W)}
    (hM : IsMirror T h f R₁ ρ₁ ω₁ T₁ ρt ωt)
    {T₂ : Finset (Finset V)} {ρ₂ : V → V} {ω₂ : V → FreeGroup (W × W)}
    (hP₂ : HasUniqueWeights T₂)
    (hB₂ : boundary T₂ = boundary T₁)
    (hkeep₂ : ∀ x ∈ TriangleSurface.vertices (boundary T₁), ρ₂ x = ρt x ∧ ω₂ x = ωt x)
    {S : Finset (Finset V)} {ρ : V → V} {ω : V → FreeGroup (W × W)} {M : Finset V}
    {lab : V → W × W}
    (hdisj : Disjoint (TriangleSurface.vertices T₂) M)
    (hVS : TriangleSurface.vertices S = TriangleSurface.vertices T₂ ∪ M)
    (hkeep : ∀ x ∈ TriangleSurface.vertices T₂, ρ x = ρ₂ x ∧ ω x = ω₂ x)
    (hmid : ∀ w ∈ M, ∃ a b, ({a, b} : Finset V) ∈ edges T₂ ∧
      transfer (pullbackValue T (collapseValue R free) π) ρ₂ ω₂ a b = FreeGroup.of (lab w) ∧
        w = midpoint ℝ a b ∧ ρ w = ρ₂ a ∧ ω w = ω₂ a)
    (hbd : ∀ e, e ∈ boundary S ↔ ∃ x y, ({x, y} : Finset V) ∈ boundary T₂ ∧
      ((transfer (pullbackValue T (collapseValue R free) π) ρ₂ ω₂ x y = 1 ∧ e = {x, y}) ∨
        (transfer (pullbackValue T (collapseValue R free) π) ρ₂ ω₂ x y ≠ 1 ∧
          e = {midpoint ℝ x y, x})))
    {S' : Finset (Finset W)} {ρ' : W → W} {ω' : W → FreeGroup (W × W)} {M' : Finset W}
    {lab' : W → W × W}
    (hdisj' : Disjoint (TriangleSurface.vertices R₁) M')
    (hVS' : TriangleSurface.vertices S' = TriangleSurface.vertices R₁ ∪ M')
    (hkeep' : ∀ x ∈ TriangleSurface.vertices R₁, ρ' x = ρ₁ x ∧ ω' x = ω₁ x)
    (hmid' : ∀ w ∈ M', ∃ a b, ({a, b} : Finset W) ∈ edges R₁ ∧
      transfer (collapseValue R free) ρ₁ ω₁ a b = FreeGroup.of (lab' w) ∧
        w = midpoint ℝ a b ∧ ρ' w = ρ₁ a ∧ ω' w = ω₁ a)
    (hbd' : ∀ e, e ∈ boundary S' ↔ ∃ x y, ({x, y} : Finset W) ∈ boundary R₁ ∧
      ((transfer (collapseValue R free) ρ₁ ω₁ x y = 1 ∧ e = {x, y}) ∨
        (transfer (collapseValue R free) ρ₁ ω₁ x y ≠ 1 ∧ e = {midpoint ℝ x y, x}))) :
    IsBoundaryMatch S M (transfer (pullbackValue T (collapseValue R free) π) ρ ω) lab
        (anchorClass f ρ ω) S' M' (transfer (collapseValue R free) ρ' ω') lab'
        (anchorClass id ρ' ω') (linearExtend (boundary T) h) ∧
      (∀ x ∈ TriangleSurface.vertices (boundary S),
        f (ρ x) = ρ' (linearExtend (boundary T) h x) ∧ ω x = ω' (linearExtend (boundary T) h x)) ∧
      (∀ e ∈ boundary S, ∃ e₀ ∈ boundary T, e.image ρ ⊆ e₀ ∧
        convexHull ℝ (e : Set V) ⊆ convexHull ℝ (e₀ : Set V)) ∧
      (⋃ e ∈ boundary S, convexHull ℝ (e : Set V)) =
        ⋃ e ∈ boundary T, convexHull ℝ (e : Set V) := by
  classical
  set σ := collapseValue R free
  set H := linearExtend (boundary T) h
  set φT := pullbackValue T σ π
  set ψ₂ := transfer φT ρ₂ ω₂
  set ψ₁ := transfer σ ρ₁ ω₁
  have hσ : IsCocycle R σ := hK.isCocycle_collapseValue
  have hbT : HasUniqueWeights (boundary T) := hasUniqueWeights_boundary hTP
  have hends : ∀ {x y}, ({x, y} : Finset V) ∈ boundary T₁ → x ≠ y ∧
      x ∈ TriangleSurface.vertices (boundary T₁) ∧ y ∈ TriangleSurface.vertices (boundary T₁) :=
    fun {x y} he => ⟨fun e => by
      simpa [e] using (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1,
      TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩,
      TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩⟩
  have hold : ∀ {x}, x ∈ TriangleSurface.vertices (boundary T₁) →
      x ∈ TriangleSurface.vertices T₂ ∧ H x ∈ TriangleSurface.vertices R₁ ∧
        f (ρ₂ x) = ρ₁ (H x) ∧ ω₂ x = ω₁ (H x) := fun {x} hx =>
    ⟨vertices_boundary_subset (hB₂.symm ▸ hx), vertices_boundary_subset (hM.bijOn.mapsTo hx),
      by rw [(hkeep₂ x hx).1]; exact (hM.agree x hx).1,
      by rw [(hkeep₂ x hx).2]; exact (hM.agree x hx).2⟩
  -- one edge
  have hedge : ∀ {x y}, ({x, y} : Finset V) ∈ boundary T₁ →
      ({H x, H y} : Finset W) ∈ boundary R₁ ∧ ψ₂ x y = ψ₁ (H x) (H y) ∧
        H (midpoint ℝ x y) = midpoint ℝ (H x) (H y) := fun {x y} he => by
    obtain ⟨hne, hx, hy⟩ := hends he
    obtain ⟨e₀, he₀, hρe, hhull⟩ := hM.inside _ he
    refine ⟨(hM.edge x hx y hy).1 he, transfer_pullbackValue_eq hσ hf hπb he₀
      (by rw [(hkeep₂ x hx).1]; exact hρe (Finset.mem_image_of_mem _ (by simp)))
      (by rw [(hkeep₂ y hy).1]; exact hρe (Finset.mem_image_of_mem _ (by simp)))
      (hold hx).2.2 (hold hy).2.2 hπ.self,
      linearExtend_midpoint hbT he₀ (hhull (subset_convexHull ℝ _ (by simp)))
        (hhull (subset_convexHull ℝ _ (by simp)))⟩
  -- the vertices on the boundary
  have hvert : ∀ z ∈ TriangleSurface.vertices (boundary S),
      z ∈ TriangleSurface.vertices (boundary T₁) ∨ (z ∈ M ∧ ∃ a b, ({a, b} : Finset V) ∈
        boundary T₁ ∧ ψ₂ a b = FreeGroup.of (lab z) ∧ z = midpoint ℝ a b ∧
          ρ z = ρ₂ a ∧ ω z = ω₂ a) := by
    intro z hz
    obtain ⟨e, he, hze⟩ := TriangleSurface.mem_vertices.1 hz
    obtain ⟨x, y, hxy, hor⟩ := (hbd e).1 he
    rw [hB₂] at hxy
    obtain ⟨hne, hx, hy⟩ := hends hxy
    rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
    · exact .inl (hze.elim (· ▸ hx) (· ▸ hy))
    rcases hze with rfl | rfl
    swap
    · exact .inl hx
    have hnot := hP₂.midpoint_notMem hne (boundary_subset_edges (hB₂.symm ▸ hxy))
    have hzS := vertices_boundary_subset hz
    rw [hVS, Finset.mem_union] at hzS
    have hzM := hzS.resolve_left hnot
    obtain ⟨a, b, hab, hlab, hzab, hρ, hω⟩ := hmid _ hzM
    have hpair := hP₂.pair_eq_of_midpoint_eq hab (boundary_subset_edges (hB₂.symm ▸ hxy))
      hzab.symm
    exact .inr ⟨hzM, a, b, hpair ▸ hxy, hlab, hzab, hρ, hω⟩
  -- a midpoint and the one under it
  have hnew : ∀ {a b} {i : W × W}, ({a, b} : Finset V) ∈ boundary T₁ → ψ₂ a b = FreeGroup.of i →
      H (midpoint ℝ a b) ∈ M' ∧ lab' (H (midpoint ℝ a b)) = i ∧
        ρ' (H (midpoint ℝ a b)) = ρ₁ (H a) ∧ ω' (H (midpoint ℝ a b)) = ω₁ (H a) := by
    intro a b i he hi
    obtain ⟨he', hv, hm⟩ := hedge he
    obtain ⟨hne, ha, hb⟩ := hends he
    have hne' : H a ≠ H b := fun e => hne (hM.bijOn.injOn ha hb e)
    rw [hv] at hi
    have hwS : midpoint ℝ (H a) (H b) ∈ TriangleSurface.vertices S' :=
      vertices_boundary_subset (TriangleSurface.mem_vertices.2 ⟨{midpoint ℝ (H a) (H b), H a},
        (hbd' _).2 ⟨H a, H b, he', .inr ⟨hi.trans_ne (FreeGroup.of_ne_one i), rfl⟩⟩, by simp⟩)
    rw [hVS', Finset.mem_union] at hwS
    rw [hm]
    have hwM := hwS.resolve_left (hP₁.midpoint_notMem hne' (boundary_subset_edges he'))
    obtain ⟨a', b', hab', hlab, hw, hρ, hω⟩ := hmid' _ hwM
    have hpair := hP₁.pair_eq_of_midpoint_eq hab' (boundary_subset_edges he') hw.symm
    rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hwM, FreeGroup.of_injective (hlab.symm.trans hi), hρ, hω⟩
    · refine absurd (hlab.symm.trans ?_).symm (inv_of_ne_of i _)
      rw [← hi]
      exact (hσ.transfer hA₁).inv _ _
  -- the boundary edges
  have himg : ∀ e ∈ boundary S, e.image H ∈ boundary S' := by
    intro e he
    obtain ⟨x, y, hxy, hor⟩ := (hbd e).1 he
    rw [hB₂] at hxy
    obtain ⟨he', hv, hm⟩ := hedge hxy
    rw [hv] at hor
    rcases hor with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> rw [Finset.image_insert, Finset.image_singleton]
    · exact (hbd' _).2 ⟨_, _, he', .inl ⟨h₁, rfl⟩⟩
    · rw [hm]
      exact (hbd' _).2 ⟨_, _, he', .inr ⟨h₁, rfl⟩⟩
  have hsurj : ∀ e' ∈ boundary S', ∃ e ∈ boundary S, e.image H = e' := by
    intro e' he'
    obtain ⟨x', y', hxy, hor⟩ := (hbd' e').1 he'
    obtain ⟨x, hx, rfl⟩ := hM.bijOn.surjOn (Finset.mem_coe.2
      (TriangleSurface.mem_vertices.2 ⟨_, hxy, Finset.mem_insert_self x' {y'}⟩))
    obtain ⟨y, hy, rfl⟩ := hM.bijOn.surjOn (Finset.mem_coe.2 (TriangleSurface.mem_vertices.2
      ⟨_, hxy, Finset.mem_insert_of_mem (Finset.mem_singleton_self y')⟩))
    have he : ({x, y} : Finset V) ∈ boundary T₁ := (hM.edge x hx y hy).2 hxy
    obtain ⟨-, hv, hm⟩ := hedge he
    change ((ψ₁ (H x) (H y) = 1 ∧ _) ∨ (ψ₁ (H x) (H y) ≠ 1 ∧ _)) at hor
    rw [← hv] at hor
    rcases hor with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
    · exact ⟨{x, y}, (hbd _).2 ⟨x, y, hB₂.symm ▸ he, .inl ⟨h₁, rfl⟩⟩,
        by rw [Finset.image_insert, Finset.image_singleton]⟩
    · exact ⟨{midpoint ℝ x y, x}, (hbd _).2 ⟨x, y, hB₂.symm ▸ he, .inr ⟨h₁, rfl⟩⟩,
        by rw [Finset.image_insert, Finset.image_singleton, hm]⟩
  -- anchors, marks and injectivity
  have hagree : ∀ x ∈ TriangleSurface.vertices (boundary S),
      f (ρ x) = ρ' (H x) ∧ ω x = ω' (H x) := fun x hx => by
    rcases hvert x hx with hx' | ⟨-, a, b, hab, hlab, rfl, hρ, hω⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hold hx'
      rw [(hkeep x h₁).1, (hkeep x h₁).2, (hkeep' _ h₂).1, (hkeep' _ h₂).2]
      exact ⟨h₃, h₄⟩
    · obtain ⟨-, -, hρ', hω'⟩ := hnew hab hlab
      obtain ⟨-, -, h₃, h₄⟩ := hold (hends hab).2.1
      rw [hρ, hω, hρ', hω']
      exact ⟨h₃, h₄⟩
  have hmark : ∀ x ∈ TriangleSurface.vertices (boundary S),
      (x ∈ M ↔ H x ∈ M') ∧ (x ∈ M → lab' (H x) = lab x) := fun x hx => by
    rcases hvert x hx with hx' | ⟨hxM, a, b, hab, hlab, rfl, -⟩
    · have h₁ := Finset.disjoint_left.1 hdisj (hold hx').1
      exact ⟨iff_of_false h₁ (Finset.disjoint_left.1 hdisj' (hold hx').2.1), fun h => absurd h h₁⟩
    · obtain ⟨h₁, h₂, -⟩ := hnew hab hlab
      exact ⟨iff_of_true hxM h₁, fun _ => h₂⟩
  have hinj : InjOn H (TriangleSurface.vertices (boundary S) : Set V) := by
    intro x hx y hy hxy
    rcases hvert x hx with hx' | ⟨hxM, a, b, hab, -, rfl, -⟩ <;>
      rcases hvert y hy with hy' | ⟨hyM, c, d, hcd, -, rfl, -⟩
    · exact hM.bijOn.injOn hx' hy' hxy
    · exact absurd (hxy ▸ ((hmark _ hy).1.1 hyM))
        (Finset.disjoint_left.1 hdisj' (hold hx').2.1)
    · exact absurd (hxy ▸ ((hmark _ hx).1.1 hxM))
        (Finset.disjoint_left.1 hdisj' (hold hy').2.1)
    obtain ⟨hab', -, hm⟩ := hedge hab
    obtain ⟨hcd', -, hm'⟩ := hedge hcd
    have hpair := hP₁.pair_eq_of_midpoint_eq (boundary_subset_edges hab')
      (boundary_subset_edges hcd') (hm.symm.trans (hxy.trans hm'))
    obtain ⟨-, ha, hb⟩ := hends hab
    obtain ⟨-, hc, hd⟩ := hends hcd
    rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at hpair
    rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hM.bijOn.injOn ha hc h₁, hM.bijOn.injOn hb hd h₂]
    · rw [hM.bijOn.injOn ha hd h₁, hM.bijOn.injOn hb hc h₂, midpoint_comm]
  have hmaps : ∀ x ∈ TriangleSurface.vertices (boundary S),
      H x ∈ TriangleSurface.vertices (boundary S') := fun x hx => by
    obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 hx
    exact TriangleSurface.mem_vertices.2 ⟨_, himg e he, Finset.mem_image_of_mem H hxe⟩
  have hinside : ∀ e ∈ boundary S, ∃ e₀ ∈ boundary T, e.image ρ ⊆ e₀ ∧
      convexHull ℝ (e : Set V) ⊆ convexHull ℝ (e₀ : Set V) := by
    intro e he
    obtain ⟨x, y, hxy, hor⟩ := (hbd e).1 he
    rw [hB₂] at hxy
    obtain ⟨hne, hx, hy⟩ := hends hxy
    obtain ⟨e₀, he₀, hρe, hhull⟩ := hM.inside _ hxy
    have hρx : ∀ z ∈ ({x, y} : Finset V), ρ z ∈ e₀ := fun z hz => by
      have hz' := TriangleSurface.mem_vertices.2 ⟨_, hxy, hz⟩
      rw [(hkeep z (hold hz').1).1, (hkeep₂ z hz').1]
      exact hρe (Finset.mem_image_of_mem _ hz)
    refine ⟨e₀, he₀, ?_⟩
    rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨fun z hz => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
        exact hρx u hu, hhull⟩
    have hm : midpoint ℝ x y ∈ TriangleSurface.vertices (boundary S) :=
      TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩
    obtain ⟨-, a, b, hab, -, hma, hρm, -⟩ := (hvert _ hm).resolve_left fun hm' =>
      hP₂.midpoint_notMem hne (boundary_subset_edges (hB₂.symm ▸ hxy)) (hold hm').1
    have hpair := hP₂.pair_eq_of_midpoint_eq (boundary_subset_edges (hB₂.symm ▸ hab))
      (boundary_subset_edges (hB₂.symm ▸ hxy)) hma.symm
    refine ⟨fun z hz => ?_, convexHull_min (fun z hz => ?_) (convex_convexHull ℝ _)⟩
    · simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · have ha : a ∈ ({x, y} : Finset V) := hpair ▸ by simp
        rw [hρm, (hkeep₂ a (hends hab).2.1).1]
        exact hρe (Finset.mem_image_of_mem _ ha)
      · exact hρx x (by simp)
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact (convex_convexHull ℝ _).midpoint_mem (hhull (subset_convexHull ℝ _ (by simp)))
          (hhull (subset_convexHull ℝ _ (by simp)))
      · exact hhull (subset_convexHull ℝ _ (by simp))
  refine ⟨⟨⟨fun x hx => hmaps x hx, hinj, fun x' hx' => ?_⟩, fun x hx y hy => ⟨fun he => ?_,
    fun he => ?_⟩, fun x hx => (hmark x hx).1, fun x hx => (hmark x hx).2, fun x y he => ?_,
    fun x hx => ?_⟩, hagree, hinside, ?_⟩
  · obtain ⟨e', he', hxe⟩ := TriangleSurface.mem_vertices.1 (Finset.mem_coe.1 hx')
    obtain ⟨e, he, rfl⟩ := hsurj e' he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hxe
    exact mem_image_of_mem H (Finset.mem_coe.2 (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩))
  · simpa only [Finset.image_insert, Finset.image_singleton] using himg _ he
  · obtain ⟨e, heS, hee⟩ := hsurj _ he
    suffices e = {x, y} from this ▸ heS
    have hsub : (e : Set V) ⊆ TriangleSurface.vertices (boundary S) := fun z hz =>
      TriangleSurface.mem_vertices.2 ⟨e, heS, hz⟩
    rw [← Finset.coe_inj]
    refine (hinj.image_eq_image_iff hsub (by
      simp [Set.insert_subset_iff, Finset.mem_coe.2 hx, Finset.mem_coe.2 hy])).1 ?_
    rw [← Finset.coe_image, ← Finset.coe_image, hee, Finset.image_insert, Finset.image_singleton]
  · obtain ⟨e₀, he₀, hρe, -⟩ := hinside _ he
    exact transfer_pullbackValue_eq hσ hf hπb he₀ (hρe (Finset.mem_image_of_mem _ (by simp)))
      (hρe (Finset.mem_image_of_mem _ (by simp)))
      (hagree x (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩))
      (hagree y (TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩)) hπ.self
  · simp only [anchorClass, (hagree x hx).1, (hagree x hx).2, id_eq]
  · rw [← hM.rim]
    refine Subset.antisymm (iUnion₂_subset fun e he => ?_) (iUnion₂_subset fun e he => ?_)
    · obtain ⟨x, y, hxy, hor⟩ := (hbd e).1 he
      rw [hB₂] at hxy
      refine subset_iUnion₂_of_subset _ hxy ?_
      rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact subset_rfl
      · rw [Finset.coe_pair, Finset.coe_pair, convexHull_pair_eq_halves x y]
        exact Set.subset_union_left
    · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1
        (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
      by_cases h₁ : ψ₂ x y = 1
      · exact subset_iUnion₂_of_subset _
          ((hbd _).2 ⟨x, y, hB₂.symm ▸ he, .inl ⟨h₁, rfl⟩⟩) subset_rfl
      have h₂ : ψ₂ y x ≠ 1 := fun h₂ => h₁ (by
        obtain ⟨-, hv, -⟩ := hedge he
        obtain ⟨-, hv', -⟩ := hedge (Finset.pair_comm x y ▸ he)
        rw [hv, show ψ₁ (H x) (H y) = (ψ₁ (H y) (H x))⁻¹ from (hσ.transfer hA₁).inv _ _, ← hv', h₂,
          inv_one])
      rw [Finset.coe_pair, convexHull_pair_eq_halves x y]
      refine Set.union_subset ?_ ?_
      · exact subset_iUnion₂_of_subset _
          ((hbd _).2 ⟨x, y, hB₂.symm ▸ he, .inr ⟨h₁, rfl⟩⟩) (by rw [Finset.coe_pair])
      · exact subset_iUnion₂_of_subset _
          ((hbd _).2 ⟨y, x, hB₂.symm ▸ Finset.pair_comm x y ▸ he, .inr ⟨h₂, rfl⟩⟩)
          (by rw [Finset.coe_pair, midpoint_comm y x])

end LowDimensionalTopology.Tower
