/-
The rim after surgery along an essential band is not null under the crossing map only where it is
essential.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.CircleArc
import Canon.Bridge.Proofs.Manifold3.BandSurgery.RimCount
import Canon.Bridge.Proofs.Manifold3.BandSurgery.RimEdges
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Topology.InjectiveTrans

/-!
# The crossing map on rim loops

A rim circle of the new surface with one edge is, in the boundary, the band closed up by an arc
of the old rim. With two edges it runs through them in opposite directions, where the crossing
map is null: in the same direction would keep the number of rim circles.

## Main results

* `Canon.SurgeryBand.nullhomotopic_crossing_comp`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

open BandModel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- The lengths and widths of the chart on the boundary. -/
def bandRectangle : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

theorem sq_lt_one_of_mem {v : ℝ × ℝ} (hv : v ∈ bandRectangle) : v.2 ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 hv.2)

theorem simplyConnectedSpace_bandRectangle : SimplyConnectedSpace bandRectangle :=
  have := ((convex_Icc (0 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)).contractibleSpace
    (s := bandRectangle) ⟨(0, 0), by norm_num [bandRectangle]⟩
  SimplyConnectedSpace.ofContractible _

namespace SurgeryBand

variable (B : SurgeryBand S)

/-- The chart on the boundary as a map of lengths and widths. -/
def bottomMap : C(bandRectangle, manifoldBoundary 3 M) :=
  ⟨fun v => ⟨B.bottom v, B.bottom_mem_boundary v.2.1 (sq_lt_one_of_mem v.2)⟩,
    (B.continuousOn_bottom.comp_continuous continuous_subtype_val
      fun v => ⟨v.2.1, sq_lt_one_of_mem v.2⟩).subtype_mk _⟩

/-- The first end of the axis. -/
def foot₀ : manifoldBoundary 3 M := B.bottomMap ⟨(0, 0), by norm_num [bandRectangle]⟩

/-- The second end of the axis. -/
def foot₁ : manifoldBoundary 3 M := B.bottomMap ⟨(1, 0), by norm_num [bandRectangle]⟩

/-- The axis of the band. -/
def axis : Path B.foot₀ B.foot₁ where
  toFun t := B.bottomMap ⟨((t : ℝ), 0), t.2, by norm_num⟩
  continuous_toFun := B.bottomMap.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := rfl
  target' := rfl

theorem coord_bottomMap (v : bandRectangle) :
    B.coord (B.bottomMap v : M) = !₂[0, v.1.1, v.1.2] :=
  B.coord_bottom v.2.1 (sq_lt_one_of_mem v.2)

theorem injective_bottomMap : Injective B.bottomMap := fun v v' h => by
  have e : !₂[(0 : ℝ), v.1.1, v.1.2] = !₂[0, v'.1.1, v'.1.2] := by
    rw [← B.coord_bottomMap, ← B.coord_bottomMap, h]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e
  · simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e

/-- A lift of a map to the circle is constant where the map is one. -/
private theorem lift_eq_of_one {f : I → Circle} (l : C(I, ℝ))
    (hl : ∀ t, Circle.exp (l t) = f t) {a b : I} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, f t = 1) : l b = l a := by
  have := NormalSurfaces.Haken.Hierarchy.sub_eq_sub_of_circleExp_eqOn (s := Icc a b)
    isPreconnected_Icc l.continuous.continuousOn (continuousOn_const (c := (0 : ℝ)))
    (fun t ht => by rw [hl, h t ht, Circle.exp_zero]) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simpa using this

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A rim component of a surface is open in the rim. -/
private theorem isOpen_rimComponent {F : Set M} (hF : IsSmoothTwoSidedSurface F)
    (g : (Subtype.val ⁻¹' F : Set (manifoldBoundary 3 M))) : IsOpen (connectedComponent g) := by
  let φ : manifoldBoundary 2 F ≃ₜ (Subtype.val ⁻¹' F : Set (manifoldBoundary 3 M)) :=
    { toFun := fun w => ⟨⟨w.1.1, (hF.mem_boundary_iff _).1 w.2⟩, w.1.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, (hF.mem_boundary_iff _).2 p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.1.isCompact
  obtain ⟨-, hcomp⟩ := hF.isProperlyEmbeddedSurface.isSurface.boundary_circles
  have h : connectedComponent g = φ '' connectedComponent (φ.symm g) := by
    rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
      φ.image_connectedComponentIn (mem_univ _), image_univ_of_surjective φ.surjective,
      φ.apply_symm_apply]
  exact h ▸ φ.isOpenMap _ (hcomp _).1.2

/-- **The crossing map is null on the rim loops that are null in the manifold**, if the boundary
is incompressible and no arc of the rim closes up the axis of the band to a null loop there. -/
theorem nullhomotopic_crossing_comp (o : Manifold.Orientation (𝓡∂ 3) M)
    (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S)
    (hinc : ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 M),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)).comp γ).Nullhomotopic →
        γ.Nullhomotopic)
    (hband : ∀ β : Path B.foot₁ B.foot₀, Injective β → (∀ t, (β t : M) ∈ S) →
      ¬ (B.axis.trans β).Homotopic (Path.refl _))
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B.surface)) (hγi : Injective γ)
    (hγb : ∀ z, (γ z : M) ∈ manifoldBoundary 3 M)
    (hγn : ((⟨Subtype.val, continuous_subtype_val⟩ : C(B.surface, M)).comp γ).Nullhomotopic) :
    (B.crossing.comp γ).Nullhomotopic := by
  classical
  have hF := B.isSmoothTwoSidedSurface_surface hS.1
  let G : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' B.surface
  let toW : C(G, manifoldBoundary 3 M) := ⟨Subtype.val, continuous_subtype_val⟩
  let cr : C(G, Circle) := ⟨fun z => B.crossing ⟨z.1.1, z.2⟩, B.crossing.continuous.comp
    (by fun_prop : Continuous fun z : G => (⟨z.1.1, z.2⟩ : B.surface))⟩
  let T := circleToPlaneSphere
  let γG : C(Circle, G) := ⟨fun u => ⟨⟨γ (T u), hγb _⟩, (γ (T u)).2⟩, by fun_prop⟩
  -- the circle of the rim
  obtain ⟨c₀, hc₀, hc₀r⟩ :=
    hF.isProperlyEmbeddedSurface.exists_boundary_circle (z := (γG 1).1) (γG 1).2
  have hc₀G : ∀ u, c₀ u ∈ G := fun u =>
    connectedComponentIn_subset _ _ (hc₀r.le (mem_range_self u))
  let c : C(Circle, G) := ⟨fun u => ⟨c₀ u, hc₀G u⟩, c₀.continuous.subtype_mk _⟩
  have hci : Injective c := fun u v h => hc₀.injective (congrArg Subtype.val h)
  have hcr : range c = connectedComponent (γG 1) := by
    ext z
    have := Set.ext_iff.1 hc₀r z.1
    rw [connectedComponentIn_eq_image (γG 1).2, mem_image] at this
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw, he⟩ := this.1 ⟨u, rfl⟩
      exact Subtype.ext he ▸ hw
    · intro hz
      obtain ⟨u, hu⟩ := this.2 ⟨z, hz, rfl⟩
      exact ⟨u, Subtype.ext hu⟩
  have hγc : range γG ⊆ range c :=
    hcr ▸ (isPreconnected_range γG.continuous).subset_connectedComponent ⟨1, rfl⟩
  let ec := (c.continuous.isClosedEmbedding hci).isEmbedding.toHomeomorph
  let h : C(Circle, Circle) := ⟨fun u => ec.symm ⟨γG u, hγc (mem_range_self u)⟩, by fun_prop⟩
  have hh : ∀ u, c (h u) = γG u := fun u => congrArg Subtype.val (ec.apply_symm_apply _)
  have hhi : Injective h := fun u v e => T.injective (hγi (Subtype.ext
    (congrArg (fun z : G => (z : M)) ((hh u).symm.trans ((congrArg c e).trans (hh v))) :)))
  let eh : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h ⟨hhi, surjective_of_injective_circle h.continuous hhi⟩) h.continuous
  have hcγ : ∀ {Z : Type} [TopologicalSpace Z] (j : C(G, Z)),
      j.comp c = (j.comp γG).comp (eh.symm : C(Circle, Circle)) := fun j =>
    ContinuousMap.ext fun u => congrArg j (by
      show c u = γG (eh.symm u)
      rw [← hh]
      exact congrArg c (eh.apply_symm_apply u).symm)
  have hcnull : (toW.comp c).Nullhomotopic := by
    rw [hcγ]
    refine ContinuousMap.Nullhomotopic.comp_left ?_ _
    have hn : (⟨fun z => ⟨γ z, hγb z⟩, by fun_prop⟩ :
        C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 M)).Nullhomotopic :=
      hinc _ hγn
    exact hn.comp_left (T : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
  suffices hgoal : (cr.comp c).Nullhomotopic by
    have h1 := (hgoal.comp_left h).comp_left
      (T.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))
    convert h1 using 1
    refine ContinuousMap.ext fun z => ?_
    show B.crossing (γ z) = cr (c (h (T.symm z)))
    rw [hh]
    show B.crossing (γ z) = B.crossing ⟨(γ (T (T.symm z)) : M), _⟩
    simp
  -- the edges
  obtain ⟨w, hw, hw0, hw1, hwt, hcover⟩ := B.exists_edges
  let y : Bool → ℝ → ℝ := fun s t => if s then w t else -w t
  have hy : ∀ s t, y s t = w t ∨ y s t = -w t := fun s t => by cases s <;> simp [y]
  have hy2 : ∀ s (t : I), y s t ^ 2 ≤ 1 / 2 := fun s t => by
    rcases hy s t with e | e <;> simpa [e] using (hwt t t.2).2.1
  have hrect : ∀ (x : ℝ) (r : ℝ), x ∈ Icc (0 : ℝ) 1 → r ^ 2 ≤ 1 / 2 → (x, r) ∈ bandRectangle :=
    fun x r hx hr => ⟨hx, abs_lt.1 ((sq_lt_one_iff_abs_lt_one r).1 (by linarith))⟩
  let v : Bool → C(I, bandRectangle) := fun s =>
    ⟨fun t => ⟨((t : ℝ), y s t), hrect _ _ t.2 (hy2 s t)⟩, by
      refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
      cases s <;> simp only [y, Bool.false_eq_true, if_false, if_true]
      exacts [(hw.comp_continuous continuous_subtype_val fun t => t.2).neg,
        hw.comp_continuous continuous_subtype_val fun t => t.2]⟩
  let E : Bool → C(I, G) := fun s =>
    ⟨fun t => ⟨B.bottomMap (v s t), ((hwt t t.2).2.2 _ (hy s t)).1⟩, by fun_prop⟩
  have hEc : ∀ s t, B.coord (E s t).1.1 = !₂[0, (t : ℝ), y s t] := fun s t =>
    B.coord_bottomMap (v s t)
  have hEsrc : ∀ s t, (E s t).1.1 ∈ B.chart.source := fun s t =>
    B.bottom_mem_source t.2 (sq_lt_one_of_mem (v s t).2)
  have hEinj : ∀ s s' t t', E s t = E s' t' → s = s' ∧ t = t' := fun s s' t t' e => by
    have e' := B.injective_bottomMap (congrArg Subtype.val e)
    have h1 : (t : ℝ) = t' := congrArg (fun z : bandRectangle => z.1.1) e'
    obtain rfl : t = t' := Subtype.ext h1
    have h2 : y s t = y s' t := congrArg (fun z : bandRectangle => z.1.2) e'
    refine ⟨?_, rfl⟩
    have := (hwt t t.2).1
    cases s <;> cases s' <;> simp [y] at h2 ⊢ <;> linarith
  have hEcov : ∀ z : G, z.1.1 ∈ B.core → ∃ s t, z = E s t := fun z hz => by
    obtain ⟨t, ht, e | e⟩ := hcover _ z.1.2 z.2 hz
    exacts [⟨true, ⟨t, ht⟩, Subtype.ext (Subtype.ext e)⟩,
      ⟨false, ⟨t, ht⟩, Subtype.ext (Subtype.ext e)⟩]
  have hES : ∀ s t, (E s t).1.1 ∈ S ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := fun s t => by
    rw [B.mem_iff_of_source (hEsrc s t), hEc]
    simp
  have hEcr : ∀ s t, cr (E s t) = Circle.exp (2 * π * crossStep t) := fun s t => by
    refine (B.crossing_apply_of_source (hEsrc s t)).trans ?_
    rw [show B.coord ((E s t).1.1) 1 = (t : ℝ) by rw [hEc]; simp]
  have hout : ∀ z : G, (∀ s t, z ≠ E s t) → z.1.1 ∈ S := fun z hz =>
    (B.mem_surface_iff_of_notMem_core fun hzc => by
      obtain ⟨s, t, e⟩ := hEcov z hzc
      exact hz s t e).1 z.2
  have hcrS : ∀ z : G, z.1.1 ∈ S → cr z = 1 := fun z hz => B.crossing_of_mem (z := ⟨z.1.1, z.2⟩) hz
  have hmeets : ∀ s t, E s t ∈ range c → ∀ t', E s t' ∈ range c := fun s t ht t' => by
    rw [hcr] at ht ⊢
    rw [connectedComponent_eq ht]
    exact (isPreconnected_range (E s).continuous).subset_connectedComponent ⟨t, rfl⟩ ⟨t', rfl⟩
  by_cases hnone : ∀ s t, E s t ∉ range c
  · refine ⟨1, ?_⟩
    rw [show cr.comp c = ContinuousMap.const Circle 1 from ContinuousMap.ext fun u =>
      hcrS _ (hout _ fun s t e => hnone s t ⟨u, e⟩)]
  push Not at hnone
  obtain ⟨s, t₀, ht₀⟩ := hnone
  let p : Path (E s 0) (E s 1) := { toContinuousMap := E s, source' := rfl, target' := rfl }
  have hp : range p ⊆ range c := range_subset_iff.2 fun t => hmeets s t₀ ht₀ t
  obtain ⟨β, hβi, hβc, hcov, hβp, hiff⟩ :=
    exists_returnArc c hci p (fun t t' e => (hEinj s s t t' e).2) hp
  have hEp : ∀ t, E (!s) t ∉ range p := fun t ⟨t', e⟩ => by
    simpa using (hEinj _ _ _ _ e).1
  by_cases hother : ∃ t, E (!s) t ∈ range c
  · -- both edges on the circle
    obtain ⟨t₁, ht₁⟩ := hother
    have hsub : ∀ t, E (!s) t ∈ range β := fun t =>
      (hcov (hmeets _ t₁ ht₁ t)).resolve_left (hEp t)
    let eb := (β.continuous.isClosedEmbedding hβi).isEmbedding.toHomeomorph
    let τ : C(I, I) := ⟨fun t => eb.symm ⟨E (!s) t, hsub t⟩, by fun_prop⟩
    have hτ : ∀ t, β (τ t) = E (!s) t := fun t => congrArg Subtype.val (eb.apply_symm_apply _)
    have hτi : Injective τ := fun t t' e => (hEinj _ _ _ _ (by rw [← hτ, ← hτ, e])).2
    have hone : ∀ u, (∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → τ t ≠ u) → (β u).1.1 ∈ S := fun u hu => by
      by_cases hu' : u = 0 ∨ u = 1
      · rcases hu' with rfl | rfl
        · rw [β.source, hES]; simp
        · rw [β.target, hES]; simp
      refine by_contra fun hnS => hnS (hout _ fun s' t e => ?_)
      by_cases hs' : s' = s
      · exact hu' (hβp u ⟨t, by subst hs'; exact e.symm⟩)
      · obtain rfl : s' = !s := Bool.eq_not.2 hs'
        rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · exact hnS (e ▸ (hES _ t).2 (.inl h0.symm))
        rcases eq_or_lt_of_le t.2.2 with h1 | h1
        · exact hnS (e ▸ (hES _ t).2 (.inr h1))
        exact hu t h0 h1 (hβi ((hτ t).trans e.symm))
    rcases τ.continuous.strictMono_of_inj_boundedOrder' hτi with hmono | hanti
    · -- in the same direction: the number of circles would not change
      exfalso
      let core : ℝ → Set (manifoldBoundary 3 M) := fun x =>
        {z | ∃ v : bandRectangle, v.1.1 = x ∧ v.1.2 ^ 2 ≤ 1 / 2 ∧ B.bottomMap v = z}
      have hcore : ∀ x, x = 0 ∨ x = 1 → IsCompact (core x) ∧ IsConnected (core x) := fun x hx => by
        have hxI : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
        have hmem : ∀ r ∈ Icc (-√(1 / 2)) √(1 / 2), r ^ 2 ≤ 1 / 2 := fun r hr => by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          nlinarith [hr.1, hr.2]
        let g : C(Icc (-√(1 / 2)) √(1 / 2), bandRectangle) :=
          ⟨fun r => ⟨(x, r), hrect x r hxI (hmem r r.2)⟩, by fun_prop⟩
        have e : core x = range (B.bottomMap ∘ g) := by
          ext z
          constructor
          · rintro ⟨⟨⟨x', r⟩, hv⟩, rfl : x' = x, hr, rfl⟩
            exact ⟨⟨r, abs_le.1 (Real.abs_le_sqrt hr)⟩, rfl⟩
          · rintro ⟨r, rfl⟩
            exact ⟨g r, rfl, hmem r r.2, rfl⟩
        have : Nonempty (Icc (-√(1 / 2)) √(1 / 2)) :=
          ⟨⟨0, by constructor <;> linarith [Real.sqrt_nonneg (1 / 2)]⟩⟩
        have : ConnectedSpace (Icc (-√(1 / 2)) √(1 / 2)) :=
          isConnected_iff_connectedSpace.1 (isConnected_Icc (by
            linarith [Real.sqrt_nonneg (1 / 2)]))
        rw [e]
        exact ⟨isCompact_range (by fun_prop), isConnected_range (by fun_prop)⟩
      have hEend : ∀ s' (t : I), (E s' t).1 ∈ core t := fun s' t =>
        ⟨v s' t, rfl, hy2 s' t, rfl⟩
      let C : Set (manifoldBoundary 3 M) := toW '' range c
      let P : Set I → Set (manifoldBoundary 3 M) := fun J => (fun u => (β u).1) '' J
      let R : Set (manifoldBoundary 3 M) := P (Iic (τ 0)) ∪ core 0 ∪ P (Ici (τ 1)) ∪ core 1
      let Q : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' (S ∩ B.surface) \ C
      have hPcc : ∀ J : Set I, IsCompact J → IsConnected J →
          IsCompact (P J) ∧ IsConnected (P J) := fun J hJ hJ' =>
        ⟨hJ.image (by fun_prop), hJ'.image _ (by fun_prop)⟩
      have hlt : τ 0 < τ 1 := hmono zero_lt_one
      have hRc : IsConnected R := by
        have m0 := (hτ 0 ▸ hEend (!s) 0 : (β (τ 0)).1 ∈ core 0)
        have m1 := (hτ 1 ▸ hEend (!s) 1 : (β (τ 1)).1 ∈ core 1)
        have h1 := IsConnected.union ⟨_, mem_image_of_mem _ (self_mem_Iic (a := τ 0)), m0⟩
          (hPcc _ isClosed_Iic.isCompact isConnected_Iic).2 (hcore 0 (.inl rfl)).2
        have h2 := IsConnected.union (t := P (Ici (τ 1)))
          ⟨(β 1).1, .inr (by rw [β.target]; exact hEend s 0),
            mem_image_of_mem _ (mem_Ici.2 unitInterval.le_one')⟩ h1
          (hPcc _ isClosed_Ici.isCompact isConnected_Ici).2
        exact IsConnected.union (t := core 1) ⟨_, .inr (mem_image_of_mem _ (self_mem_Ici)), m1⟩ h2
          (hcore 1 (.inr rfl)).2
      have hRcl : IsClosed R :=
        (((((hPcc _ isClosed_Iic.isCompact isConnected_Iic).1.isClosed).union
          (hcore 0 (.inl rfl)).1.isClosed).union
          (hPcc _ isClosed_Ici.isCompact isConnected_Ici).1.isClosed)).union
          (hcore 1 (.inr rfl)).1.isClosed
      have hCcl : IsClosed C := ((isCompact_range c.continuous).image toW.continuous).isClosed
      have hQcl : IsClosed Q := by
        have hop : IsOpen (range c) := hcr ▸ isOpen_rimComponent hF _
        obtain ⟨V, hV, hVc⟩ := isOpen_induced_iff.1 hop
        rw [show Q = Subtype.val ⁻¹' (S ∩ B.surface) \ V from ?_]
        · exact ((hS.1.inter hF.1).preimage continuous_subtype_val).sdiff hV
        ext z
        refine and_congr_right fun hz => not_congr ?_
        exact ⟨fun ⟨z', hz', e⟩ => e ▸ hVc.ge hz', fun hzV => ⟨⟨z, hz.2⟩, hVc.le hzV, rfl⟩⟩
      have hQC : Disjoint Q C := disjoint_sdiff_left
      have hQR : Disjoint Q R := disjoint_left.2 fun z hz hzR => hz.2 <| by
        have hP : ∀ {J}, z ∈ P J → z ∈ C := fun ⟨u, _, e⟩ => ⟨β u, hβc ⟨u, rfl⟩, e⟩
        have hK : ∀ x : ℝ, x = 0 ∨ x = 1 → z ∈ core x → z ∈ C := fun x hx ⟨v', e1, e2, e⟩ => by
          have hzs : (z : M) ∈ B.chart.source := e ▸ B.bottom_mem_source v'.2.1
            (sq_lt_one_of_mem v'.2)
          have hzc : B.coord z = !₂[0, x, v'.1.2] := by rw [← e, B.coord_bottomMap, e1]
          obtain ⟨s', t, ht⟩ := hEcov ⟨z, hz.1.2⟩ (B.mem_core_iff.2 ⟨hzs, by
            rw [hzc]
            rcases hx with rfl | rfl <;> simp <;> constructor <;> linarith [B.margin_pos],
            by rw [hzc]; simpa [BandModel.radiusSq] using e2⟩)
          rw [show z = (E s' t).1 from congrArg Subtype.val ht]
          by_cases hs' : s' = s
          · exact ⟨_, hs' ▸ hmeets s t₀ ht₀ t, rfl⟩
          · exact ⟨_, (Bool.eq_not.2 hs') ▸ hmeets _ t₁ ht₁ t, rfl⟩
        rcases hzR with ((h | h) | h) | h
        exacts [hP h, hK 0 (.inl rfl) h, hP h, hK 1 (.inr rfl) h]
      have hSeq : (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) = Q ∪ R := by
        ext z
        constructor
        · intro hzS
          by_cases hzC : z ∈ C
          · right
            obtain ⟨g, hg, rfl⟩ := hzC
            rcases hcov hg with ⟨t, ht⟩ | ⟨u, rfl⟩
            · subst ht
              rcases (hES s t).1 hzS with h | h
              · exact .inl (.inl (.inr (h ▸ hEend s t)))
              · exact .inr (h ▸ hEend s t)
            · rcases le_or_gt u (τ 0) with h0 | h0
              · exact .inl (.inl (.inl ⟨u, h0, rfl⟩))
              rcases le_or_gt (τ 1) u with h1 | h1
              · exact .inl (.inr ⟨u, h1, rfl⟩)
              obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 τ.continuous
                (show u ∈ Icc (τ 0) (τ 1) from ⟨h0.le, h1.le⟩)
              rw [← ht] at h0 h1 hzS
              rcases (hES (!s) t).1 (hτ t ▸ hzS) with h | h
              · exact absurd h0 (by rw [show t = 0 from Subtype.ext h]; exact lt_irrefl _)
              · exact absurd h1 (by rw [show t = 1 from Subtype.ext h]; exact lt_irrefl _)
          by_cases hzF : (z : M) ∈ B.surface
          · exact .inl ⟨⟨hzS, hzF⟩, hzC⟩
          right
          have hzc : (z : M) ∈ B.core := by_contra fun hn =>
            hzF ((B.mem_surface_iff_of_notMem_core hn).2 hzS)
          obtain ⟨hzs, -, hr⟩ := B.mem_core_iff.1 hzc
          have hx := (B.mem_iff_of_source hzs).1 hzS
          have hz0 := (B.mem_boundary_iff_coord hzs).1 z.2
          have hr' : (B.coord z 2) ^ 2 ≤ 1 / 2 := by simpa [BandModel.radiusSq, hz0] using hr
          have hxI : B.coord z 1 ∈ Icc (0 : ℝ) 1 := by rcases hx with h | h <;> rw [h] <;> norm_num
          have hmem : z ∈ core (B.coord z 1) :=
            ⟨⟨(_, _), hrect _ _ hxI hr'⟩, rfl, hr', Subtype.ext (B.eq_bottom hzs z.2).symm⟩
          rcases hx with h | h <;> rw [h] at hmem
          · exact .inl (.inl (.inr hmem))
          · exact .inr hmem
        · rintro (h | h)
          · exact h.1.1
          have hK : ∀ x : ℝ, x = 0 ∨ x = 1 → z ∈ core x → (z : M) ∈ S := fun x hx ⟨v', e1, _, e⟩ =>
            e ▸ B.bottom_mem (by rw [e1]; exact hx) (sq_lt_one_of_mem v'.2)
          rcases h with ((⟨u, hu, rfl⟩ | h) | ⟨u, hu, rfl⟩) | h
          · exact hone u fun t h0 _ e => (hmono (show (0 : I) < t from h0)).not_ge (e ▸ hu)
          · exact hK 0 (.inl rfl) h
          · exact hone u fun t _ h1 e => (hmono (show t < (1 : I) from h1)).not_ge (e ▸ hu)
          · exact hK 1 (.inr rfl) h
      have hGeq : G = Q ∪ C := by
        ext z
        constructor
        · intro hz
          by_cases hzC : z ∈ C
          · exact .inr hzC
          refine .inl ⟨⟨hout ⟨z, hz⟩ fun s' t e => hzC ?_, hz⟩, hzC⟩
          refine ⟨E s' t, ?_, (congrArg Subtype.val e).symm⟩
          by_cases hs' : s' = s
          · exact hs' ▸ hmeets s t₀ ht₀ t
          · exact (Bool.eq_not.2 hs') ▸ hmeets _ t₁ ht₁ t
        · rintro (h | ⟨g, -, rfl⟩)
          exacts [h.1.2, g.2]
      have hCc : IsConnected C := (isConnected_range c.continuous).image _ toW.continuous.continuousOn
      obtain ⟨e⟩ := nonempty_connectedComponents_equiv_of_swap hQcl hRcl hCcl hQR hQC hRc hCc
      rw [← hSeq, ← hGeq] at e
      exact (B.isEmpty_rimComponents_equiv o hS hc
        ⟨B.foot₀, B.bottom_mem (.inl rfl) (by norm_num), B.foot₀.2⟩
        ⟨(E s 0).1, (E s 0).2, (E s 0).1.2⟩).false e
    · -- in opposite directions: the turns cancel
      let f : C(I, Circle) := cr.comp β.toContinuousMap
      have hf0 : f 0 = Circle.exp (2 * π) := by
        show cr (β 0) = _
        rw [Circle.exp_two_pi]
        exact hcrS _ (by rw [β.source, hES]; simp)
      let gb : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath f (2 * π) hf0
      have hgb : ∀ u, Circle.exp (gb u) = f u := fun u =>
        congrFun (Circle.isCoveringMap_exp.liftPath_lifts f _ hf0) u
      have hgb0 : gb 0 = 2 * π := Circle.isCoveringMap_exp.liftPath_zero f _ hf0
      let gp : C(I, ℝ) := ⟨fun t => 2 * π * crossStep t, by
        have := continuous_crossStep; fun_prop⟩
      have e1 : gb (τ 1) = gb 0 := lift_eq_of_one gb hgb bot_le fun u hu =>
        hcrS _ (hone u fun t _ h1 e => (hanti (show t < (1 : I) from h1)).not_ge (e ▸ hu.2))
      have e2 : gb 1 = gb (τ 0) := lift_eq_of_one gb hgb le_top fun u hu =>
        hcrS _ (hone u fun t h0 _ e => (hanti (show (0 : I) < t from h0)).not_ge (e ▸ hu.1))
      have e3 := NormalSurfaces.Haken.Hierarchy.sub_eq_sub_of_circleExp_eqOn (s := univ)
        isPreconnected_univ (gb.comp τ).continuous.continuousOn gp.continuous.continuousOn
        (fun t _ => by
          show Circle.exp (gb (τ t)) = _
          rw [hgb]
          show cr (β (τ t)) = _
          rw [hτ, hEcr]
          rfl) (mem_univ (0 : I)) (mem_univ (1 : I))
      have hgp0 : gp 0 = 0 := by simp [gp, crossStep_zero]
      have hgp1 : gp 1 = 2 * π := by simp [gp, crossStep_one]
      simp only [ContinuousMap.comp_apply, hgp0, hgp1] at e3
      refine (hiff cr).2 (homotopic_refl_map_of_lifts p β cr gp gb (fun t => (hEcr s t).symm) hgb
        (by rw [hgp1, hgb0]) ?_)
      rw [e2, hgp0]
      linarith
  · -- one edge: the arc closes up the axis
    exfalso
    push Not at hother
    have hβS : ∀ u, (β u).1.1 ∈ S := fun u => by
      by_cases hu' : u = 0 ∨ u = 1
      · rcases hu' with rfl | rfl
        · rw [β.source, hES]; simp
        · rw [β.target, hES]; simp
      refine hout _ fun s' t e => ?_
      by_cases hs' : s' = s
      · exact hu' (hβp u ⟨t, by subst hs'; exact e.symm⟩)
      · obtain rfl : s' = !s := Bool.eq_not.2 hs'
        exact hother t (e ▸ hβc ⟨u, rfl⟩)
    have hseg : ∀ (x : I) (r : I), ((x : ℝ), y s x * r) ∈ bandRectangle := fun x r =>
      hrect _ _ x.2 (by
        rw [mul_pow]
        exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ r.2.1 r.2.2)).trans (hy2 s x))
    let seg : ∀ x : I, C(I, bandRectangle) := fun x =>
      ⟨fun r => ⟨((x : ℝ), y s x * r), hseg x r⟩, by fun_prop⟩
    let segA : Path B.foot₀ (E s 0).1 :=
      { toContinuousMap := B.bottomMap.comp (seg 0)
        source' := congrArg B.bottomMap (Subtype.ext (by simp [seg]))
        target' := congrArg B.bottomMap (Subtype.ext (by simp [seg, v])) }
    let segB : Path B.foot₁ (E s 1).1 :=
      { toContinuousMap := B.bottomMap.comp (seg 1)
        source' := congrArg B.bottomMap (Subtype.ext (by simp [seg]))
        target' := congrArg B.bottomMap (Subtype.ext (by simp [seg, v])) }
    have hy0 : ∀ x : I, y s x ≠ 0 := fun x => by
      rcases hy s x with e | e <;> rw [e] <;> simp [(hwt x x.2).1.ne']
    have hseginj : ∀ x, Injective (B.bottomMap.comp (seg x)) := fun x r r' e => by
      have := congrArg (fun z : bandRectangle => z.1.2) (B.injective_bottomMap e)
      exact Subtype.ext (mul_left_cancel₀ (hy0 x) this)
    let βW : Path (E s 1).1 (E s 0).1 := β.map toW.continuous
    have hsegcore : ∀ (x r : I), (x : ℝ) = 0 ∨ (x : ℝ) = 1 → ∀ u,
        B.bottomMap (seg x r) = βW u → βW u = (E s x).1 := fun x r hx u e => by
      have hcoord : B.coord (β u).1.1 = !₂[0, (x : ℝ), y s x * r] := by
        rw [show (β u).1 = B.bottomMap (seg x r) from e.symm, B.coord_bottomMap]
        rfl
      have hsrc : (β u).1.1 ∈ B.chart.source := by
        rw [show (β u).1 = B.bottomMap (seg x r) from e.symm]
        exact B.bottom_mem_source (hseg x r).1 (sq_lt_one_of_mem (hseg x r))
      obtain ⟨s', t, ht⟩ := hEcov (β u) (B.mem_core_iff.2 ⟨hsrc, by
        rw [hcoord]
        rcases hx with h | h <;> simp [h] <;> constructor <;> linarith [B.margin_pos], by
        rw [hcoord]
        simpa [BandModel.radiusSq, mul_pow] using
          (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ r.2.1 r.2.2)).trans (hy2 s x)⟩)
      have hs' : s' = s := by_contra fun hn => hother t
        ((Bool.eq_not.2 hn) ▸ ht ▸ hβc ⟨u, rfl⟩)
      subst hs'
      obtain rfl : t = x := Subtype.ext (by
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
          ((hEc s' t).symm.trans (ht ▸ hcoord))
        simpa using this)
      exact congrArg Subtype.val ht
    have hi1 : Injective (βW.trans segA.symm) := by
      refine injective_trans (fun u u' e => hβi (Subtype.ext e))
        ((hseginj 0).comp unitInterval.symm_bijective.injective) ?_
      rintro z ⟨⟨u, rfl⟩, r, e⟩
      exact hsegcore 0 _ (.inl rfl) u e
    have hi2 : Injective (segB.trans (βW.trans segA.symm)) := by
      refine injective_trans (hseginj 1) hi1 ?_
      rintro z ⟨⟨r, rfl⟩, hz⟩
      rw [Path.trans_range] at hz
      rcases hz with ⟨u, e⟩ | ⟨r', e⟩
      · exact (e.symm.trans (hsegcore 1 r (.inr rfl) u e.symm))
      · have := congrArg (fun q : bandRectangle => q.1.1) (B.injective_bottomMap e)
        simp [seg] at this
    refine hband _ hi2 (fun u => ?_) ?_
    · have hmem := mem_range_self (f := segB.trans (βW.trans segA.symm)) u
      rw [Path.trans_range, Path.trans_range] at hmem
      rcases hmem with ⟨r, e⟩ | ⟨r, e⟩ | ⟨r, e⟩ <;> rw [← e]
      · exact B.bottom_mem (.inr rfl) (sq_lt_one_of_mem (hseg 1 r))
      · exact hβS r
      · exact B.bottom_mem (.inl rfl) (sq_lt_one_of_mem (hseg 0 _))
    -- the loop is the edge closed by the arc
    have := simplyConnectedSpace_bandRectangle
    let va : Path (⟨(0, 0), by norm_num [bandRectangle]⟩ : bandRectangle) (v s 0) :=
      { toContinuousMap := seg 0
        source' := Subtype.ext (by simp [seg])
        target' := Subtype.ext (by simp [seg, v]) }
    let vb : Path (⟨(1, 0), by norm_num [bandRectangle]⟩ : bandRectangle) (v s 1) :=
      { toContinuousMap := seg 1
        source' := Subtype.ext (by simp [seg])
        target' := Subtype.ext (by simp [seg, v]) }
    let ax : Path (⟨(0, 0), by norm_num [bandRectangle]⟩ : bandRectangle)
        (⟨(1, 0), by norm_num [bandRectangle]⟩ : bandRectangle) :=
      { toFun := fun t => ⟨((t : ℝ), 0), t.2, by norm_num⟩
        continuous_toFun := by fun_prop
        source' := rfl
        target' := rfl }
    let vs : Path (v s 0) (v s 1) := { toContinuousMap := v s, source' := rfl, target' := rfl }
    have hsquare : (B.axis.trans segB).Homotopic (segA.trans (p.map toW.continuous)) := by
      have H := (SimplyConnectedSpace.paths_homotopic (ax.trans vb) (va.trans vs)).map B.bottomMap
      rw [Path.map_trans, Path.map_trans] at H
      exact H
    have hloop : ((p.map toW.continuous).trans βW).Homotopic (Path.refl _) := by
      have H := (hiff toW).1 hcnull
      rwa [Path.map_trans] at H
    refine Path.Homotopic.Quotient.eq.1 ?_
    have q1 := Path.Homotopic.Quotient.eq.2 hsquare
    have q2 := Path.Homotopic.Quotient.eq.2 hloop
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at q1 q2 ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc, q1, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk βW), q2]
    erw [Path.Homotopic.Quotient.refl_trans]
    exact Path.Homotopic.Quotient.trans_symm _

end SurgeryBand

end Canon

end
