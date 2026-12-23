/-
What surgery on a tree of places does to the classes of curve systems: definition and one edge.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Crossing
import Canon.Lemmas.Clasper.TreeSurgery.EdgeFinger

/-!
# Lowering along a tree of places

Surgery on a tree of places changes the class of a curve system by a jump.  If the tree has
`m + 1` free places, the jump vanishes when one of them sees no curve, and its signed sums over
the unfoldings with `j` double points lie in the `(j + m)`-th term of the filtration.  This file
states the property and proves it for a single edge.

## Main results

* `Clasper.TreeSurgery.jump_comp`: the jump does not notice isotopies away from the cores.
* `Clasper.TreeSurgery.PlaceSystem.Lowers`: the property.
* `Clasper.TreeSurgery.PlaceSystem.lowers_edge`: the property for one edge.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TreeSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {a c : ℕ} {Pt : Fin a × Bool → M}

variable (I Pt) in
/-- The change of the class of a curve system under a map. -/
def jump (f : M → M) (X : CurveParam a c → M) :
    FreeAbelianGroup (Quot (Link.Equivalent (I := I) (M := M) (P := Pt) (c := c))) :=
  classOfCurves I Pt (f ∘ X) - classOfCurves I Pt X

variable [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] {o : Manifold.Orientation I M}

/-- **The jump of a regluing does not notice isotopies away from the cores.** -/
theorem jump_comp {κι : Type*} {κ ν : κι → ℝ × ℂ → M} {f : M → M} {D : Set M}
    (h : IsSupportedExchange o κ ν f D) (ψ : SupportedIsotopy I M)
    (hψ : Disjoint ψ.support (GraphClasper.tubeCores κ)) {X : CurveParam a c → M}
    (hX : ∀ x, X x ∉ GraphClasper.tubeCores κ) :
    jump I Pt f (ψ.toFun 1 ∘ X) = jump I Pt f X := by
  set O : Set M := (GraphClasper.tubeCores κ)ᶜ ∩ I.interior M
  have hO : IsOpen O := h.isClosed_cores.isOpen_compl.inter
      (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
  have hψO : ψ.support ⊆ O := fun p hp =>
    ⟨disjoint_left.1 hψ hp, ψ.support_subset_interior hp⟩
  obtain ⟨ψ', hs, hψ', -⟩ := ψ.exists_push hO inter_subset_right
    (h.exchange.1.mono inter_subset_left) (h.exchange.2.1.mono inter_subset_left)
    (fun p hp => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.exchange.2.2.1 p hp.1))
    hψO
  have e : f ∘ (ψ.toFun 1 ∘ X) = ψ'.toFun 1 ∘ (f ∘ X) := by
    funext x
    simp only [comp_apply]
    by_cases hx : X x ∈ ψ.support
    · exact (hψ' 1 _ (hψO hx)).symm
    · rw [ψ.fixed 1 _ hx, ψ'.fixed 1]
      rw [hs]
      rintro ⟨p, hp, hpe⟩
      exact hx (h.exchange.2.1 (hψO hp).1 (hX x) hpe ▸ hp)
  simp only [jump, e, classOfCurves_comp]

namespace PlaceSystem

variable {ι V : Type*} (S : PlaceSystem o ι V)

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The cores of a set of places are avoided. -/
theorem tubeCores_subset_forb (C : Set ι) :
    GraphClasper.tubeCores (fun z : C => S.tube z) ⊆ S.forb C := by
  intro p hp
  obtain ⟨z, t, rfl⟩ := mem_iUnion.1 hp
  exact mem_iUnion₂.2 ⟨z, z.2, _,
    S.tubeRegion_subset_forbAt C z (stdTube_mem_tubeRegion t (by norm_num)), rfl⟩

/-- **The property proved along a tree**: the jump vanishes on curves that a free place does not
see, and signed sums of the jump over unfoldings with `j` double points lie in the `(j + m)`-th
term of the filtration at `γ`. -/
structure Lowers (γ : Link I M Pt c) (C : Set ι) (m : ℕ) (f : M → M) : Prop where
  /-- No curve at a free place: no jump. -/
  eq_zero : ∀ (X : CurveParam a c → M) (x : ι), S.IsFree C x → (∀ y, X y ∉ S.forb C) →
    (∀ y, X y ∉ S.chart x '' endCylinder) → jump I Pt f X = 0
  /-- Signed sums of the jump. -/
  mem : ∀ (j : ℕ) (F : (Fin j → ℝ) → CurveParam a c → M) (A B : Fin j → CurveParam a c),
    Link.vassilievFiltration.IsUnfolding o F A B → CurveHomotopic (F 0) γ.curves →
    (∀ u y, F u y ∉ S.forb C) → IsStatic F (S.reg C) →
    cornerSum (jump I Pt f) F ∈ Link.vassilievFiltration o γ (j + m)

/-- A slightly larger open cylinder than the inner one. -/
def midCylinder : Set (ℝ × ℂ) := {q | |q.1| < 925 / 1000 ∧ ‖q.2 - 1‖ < 2085 / 1000}

/-- The open cylinder of an end. -/
def openEndCylinder : Set (ℝ × ℂ) := {q | |q.1| < 95 / 100 ∧ ‖q.2 - 1‖ < 21 / 10}

/-- A round open cylinder is open. -/
theorem isOpen_setOf_lt (h r : ℝ) : IsOpen {q : ℝ × ℂ | |q.1| < h ∧ ‖q.2 - 1‖ < r} :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)

/-- The two open cylinders are open. -/
theorem isOpen_mid_openEnd : IsOpen midCylinder ∧ IsOpen openEndCylinder :=
  ⟨isOpen_setOf_lt _ _, isOpen_setOf_lt _ _⟩

/-- The larger inner cylinders lie in the open cylinder of an end, and this in the closed one. -/
theorem mid_subset : innerCylinder ⊆ midCylinder ∧
    cylinder (925 / 1000) (2085 / 1000) ⊆ openEndCylinder ∧ openEndCylinder ⊆ endCylinder :=
  ⟨fun _ hq => ⟨hq.1.trans_lt (by norm_num), hq.2.trans_lt (by norm_num)⟩,
    fun _ hq => ⟨hq.1.trans_lt (by norm_num), hq.2.trans_lt (by norm_num)⟩,
    fun _ hq => ⟨hq.1.le, hq.2.le⟩⟩

variable [CompleteSpace E]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- A chart carries an open set of its domain onto an open set. -/
theorem isOpen_chart_image (x : ι) {O : Set (ℝ × ℂ)} (hO : IsOpen O) (hOd : O ⊆ diskLeafDomain) :
    IsOpen (S.chart x '' O) :=
  (SupportedIsotopy.isOpen_image_of_bijective_mfderiv hO
    (fun _ _ => BoundarylessManifold.isInteriorPoint) ((S.contMDiffOn_chart x).mono hOd)
    fun q hq => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (S.preservesAt_chart x q (hOd hq))).1

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The open cylinder lies inside the cylinder of the end, seen in the manifold. -/
theorem chart_openEnd_subset_interior (x : ι) :
    S.chart x '' openEndCylinder ⊆ interior (S.chart x '' endCylinder) :=
  interior_maximal (image_mono mid_subset.2.2) (S.isOpen_chart_image x isOpen_mid_openEnd.2
    (mid_subset.2.2.trans endCylinder_subset_diskLeafDomain))

/-- **One edge lowers by one.** -/
theorem lowers_edge (γ : Link I M Pt c) {x : ι}
    {ν : ({x, S.partner x} : Set ι) → ℝ × ℂ → M} {f : M → M} {D : Set M}
    (h : IsSupportedExchange o (fun z : ({x, S.partner x} : Set ι) => S.tube z.1) ν f D)
    (hf : S.IsEdgeMap x f) : S.Lowers γ {x, S.partner x} 1 f := by
  classical
  set C : Set ι := {x, S.partner x}
  set x' := S.partner x
  have hxC : x ∈ C := Or.inl rfl
  have hx'C : x' ∈ C := Or.inr rfl
  obtain ⟨k, kM, hk, hks, hkM, hkB, -, hk1⟩ :=
    S.exists_edgeFinger x (σ := 1) (by decide)
  have hforb : ∀ {p : M}, p ∉ S.forb C → ∀ z ∈ C, ∀ q ∈ lens ∪ tubeRegion,
      S.chart z q ≠ p := by
    intro p hp z hz q hq he
    refine hp (mem_iUnion₂.2 ⟨z, hz, q, ?_, he⟩)
    exact hq.elim (fun h => S.lens_subset_forbAt C z h) fun h => S.tubeRegion_subset_forbAt C z h
  have htube : ∀ {p : M}, p ∉ S.forb C → ∀ z ∈ C, p ∉ S.chart z '' tubeRegion :=
    fun hp z hz ⟨q, hq, he⟩ => hforb hp z hz q (Or.inr hq) he
  have hlens : ∀ {p : M}, p ∉ S.forb C → p ∈ S.chart x '' endCylinder →
      p ∉ S.chart x' '' endCylinder := by
    rintro p hp ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    exact hforb hp x hxC q (Or.inl (S.mem_lens_of_partner hq hq' he.symm)) rfl
  have hin : ∀ {p : M}, p ∉ S.forb C → p ∈ S.chart x '' endCylinder → f p = p := fun hp hU =>
    hf.apply_of_notMem (htube hp x hxC) fun hc =>
      hlens hp hU (image_mono edgeCylinder_subset hc)
  have hout : ∀ {p : M}, p ∉ S.forb C → p ∉ S.chart x '' endCylinder → kM.toFun 1 p = f p :=
    fun hp hU => hk1 f hf _ hU (htube hp x' hx'C)
  refine ⟨fun X z hz hX hXz => ?_, fun j F A B hF hhom hFC hst => ?_⟩
  · suffices hs : ∃ ψ : SupportedIsotopy I M, f ∘ X = ψ.toFun 1 ∘ X by
      obtain ⟨ψ, hψ⟩ := hs
      rw [jump, hψ, classOfCurves_comp, sub_self]
    rcases hz.1 with rfl | rfl
    · exact ⟨kM, funext fun y => (hout (hX y) (hXz y)).symm⟩
    · refine ⟨SupportedIsotopy.refl, funext fun y => ?_⟩
      exact hf.apply_of_notMem (htube (hX y) x hxC) fun hc =>
        hXz y (image_mono edgeCylinder_subset hc)
  obtain ⟨hsm, hinj, hspec⟩ := S.edgeChart_spec x
  have hUR : S.chart x '' endCylinder ⊆ S.reg C := fun p hp =>
    mem_iUnion₂.2 ⟨x, hxC, image_mono (S.endCylinder_subset_regAt C x) hp⟩
  have hU'R : S.chart x' '' endCylinder ⊆ S.reg C := fun p hp =>
    mem_iUnion₂.2 ⟨x', hx'C, image_mono (S.endCylinder_subset_regAt C x') hp⟩
  have hcl : closure (S.chart x '' midCylinder) ⊆
      S.chart x '' cylinder (925 / 1000) (2085 / 1000) :=
    closure_minimal (image_mono fun q hq => ⟨hq.1.le, hq.2.le⟩)
      (S.isCompact_chart_image x (isCompact_cylinder _ _)
        (cylinder_subset_diskLeafDomain (by norm_num) (by norm_num))).isClosed
  let d : CrossingData o :=
    { chart := S.edgeChart x, Q := edgeDomain, isOpen_Q := isOpen_edgeDomain,
      contMDiffOn_chart := hsm, injOn_chart := hinj, chart_spec := hspec,
      k := k, kM := kM, support_k := hk, support_kM := hks, kM_chart := hkM,
      U := S.chart x '' endCylinder, isClosed_U := (S.isCompact_chart_endCylinder x).isClosed,
      g := SupportedIsotopy.refl, support_g := fun _ hp => hp.elim,
      Forb := S.forb C, Av := ∅, isClosed_Av := isClosed_empty, Av_subset := empty_subset _,
      P := S.chart x '' midCylinder,
      isOpen_P := S.isOpen_chart_image x isOpen_mid_openEnd.1
        fun _ hq => cylinder_subset_diskLeafDomain (by norm_num) (by norm_num)
          (show _ ∈ cylinder (925 / 1000) (2085 / 1000) from ⟨hq.1.le, hq.2.le⟩),
      isCompact_closure_P := ((S.isCompact_chart_image x (isCompact_cylinder _ _)
        (cylinder_subset_diskLeafDomain (by norm_num) (by norm_num)))).of_isClosed_subset
          isClosed_closure hcl,
      closure_P_subset := hcl.trans (subset_inter (fun p ⟨q, hq, he⟩ =>
        ⟨q, Or.inl (cylinder_subset_diskLeafDomain (by norm_num) (by norm_num) hq), by
          rw [S.edgeChart_of_mem x
            (cylinder_subset_diskLeafDomain (by norm_num) (by norm_num) hq), he]⟩)
        ((image_mono mid_subset.2.1).trans (S.chart_openEnd_subset_interior x))),
      disjoint_P := disjoint_empty _, disjoint_kM := disjoint_empty _,
      disjoint_g := disjoint_empty _,
      mem_P := fun p hpU hp hk' => (hkB hk').elim (fun hh => image_mono mid_subset.1 hh)
        fun hh => absurd (image_mono innerCylinder_subset hh) (hlens hp hpU),
      R := S.reg C, isClosed_R := (S.isCompact_reg ((finite_singleton _).insert _)).isClosed,
      U_subset := hUR,
      kM_subset := hkB.trans (union_subset ((image_mono innerCylinder_subset).trans hUR)
        ((image_mono innerCylinder_subset).trans hU'R)),
      R' := ∅,
      push := fun q _ => ⟨univ, Filter.univ_mem, isClosed_univ, SupportedIsotopy.refl,
        disjoint_empty _, disjoint_empty _, fun _ _ => by simp⟩ }
  have key := d.sub_mem (h := classOfCurves I Pt)
    (fun ψ _ X _ => classOfCurves_comp ψ X) hFC hF hst
    (fun y y' hy hy' he => by
      have e1 : f (F 0 y) = F 0 y' := (hout (hFC 0 y) hy).symm.trans he
      have e2 : f (F 0 y') = F 0 y' := hin (hFC 0 y') hy'
      refine hy ?_
      rw [h.exchange.2.1 (fun hc => hFC 0 y (S.tubeCores_subset_forb C hc))
        (fun hc => hFC 0 y' (S.tubeCores_subset_forb C hc)) (e1.trans e2.symm)]
      exact hy')
    hhom (Gen := Link.vassilievFiltration o γ (j + 1))
    fun F' A' B' hF' hhom' _ _ => sum_mem_vassilievFiltration hF' hhom'
  refine (congrArg (· ∈ Link.vassilievFiltration o γ (j + 1)) ?_).mp key
  rw [show cornerSum (jump I Pt f) F = cornerSum (classOfCurves I Pt) (fun u => f ∘ F u) -
    cornerSum (classOfCurves I Pt) F from cornerSum_sub _ _ _]
  congr 1
  refine congrArg _ (funext fun u => funext fun y => ?_)
  simp only [comp_apply]
  by_cases hU : F u y ∈ d.U
  · rw [d.moved_of_mem hU, hin (hFC u y) hU]
    rfl
  · rw [d.moved_of_notMem hU]
    exact hout (hFC u y) hU

end PlaceSystem

end Clasper.TreeSurgery
