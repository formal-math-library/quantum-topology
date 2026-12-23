/-
The trace of a tube as a bordism.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceEnds
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TraceOrientation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.CollarCompare
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# The trace of a tube as a bordism

A collar of the boundary `X ⊔ X'` of the trace is compared with the collars of the cylinder, at
one point of each end: on the incoming end it preserves orientation, on the outgoing end it
reverses it.  So the trace with the orientation extending that of the cylinder is a bordism from
`X` to the manifold of a dual tube.

## Main definitions

* `FloerAnalysis.traceBordism T D`: the bordism.

## Main results

* `FloerAnalysis.traceBordism_inEnd`, `FloerAnalysis.traceBordism_outEnd`: its ends.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Kirby Kirby.HandleRounding Knot.Tube

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The trace is charted over the half space of dimension `3 + 1`. -/
instance chartedSpace_traceSpace_succ :
    ChartedSpace (EuclideanHalfSpace (3 + 1)) (traceSpace T) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) (traceSpace T))

/-- The trace is a smooth manifold over the half space of dimension `3 + 1`. -/
instance isManifold_traceSpace_succ : IsManifold (𝓡∂ (3 + 1)) ∞ (traceSpace T) :=
  isManifold_traceSpace T

/-- A map into the part of the cylinder, carried into the trace. -/
def intoTrace {P : Type} (f : P → cylinderSpace X) (p : P) : traceSpace T :=
  (traceGluing T).inr (toCylRegion T (f p))

/-- A local diffeomorphism into the part of the cylinder gives one into the trace, with the same
behaviour on orientations. -/
theorem isLocalDiffeomorphAt_intoTrace {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {f : EuclideanHalfSpace 1 × Y → cylinderSpace X} {p : EuclideanHalfSpace 1 × Y}
    (hf : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ f p) (hp : f p ∈ cylRegion T)
    {oW : Manifold.Orientation (𝓡∂ 4) (traceSpace T)}
    (hW : ((BordismB.cylinder X.toClosedOrientedManifold).orientation.restrictOpens
      (cylRegion T)).Preserves oW (traceGluing T).inr)
    {oP : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 3)) (EuclideanHalfSpace 1 × Y)}
    {oC : Manifold.Orientation (𝓡∂ 4) (cylinderSpace X)}
    (ho : oP.PreservesAt oC f p)
    (hoC : oC = (BordismB.cylinder X.toClosedOrientedManifold).orientation ∨
      oC = -(BordismB.cylinder X.toClosedOrientedManifold).orientation) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (intoTrace T f) p ∧
      (oC = (BordismB.cylinder X.toClosedOrientedManifold).orientation →
        oP.PreservesAt oW (intoTrace T f) p) ∧
      (oC = -(BordismB.cylinder X.toClosedOrientedManifold).orientation →
        oP.PreservesAt (-oW) (intoTrace T f) p) := by
  have he : Subtype.val ∘ (fun q => toCylRegion T (f q)) =ᶠ[𝓝 p] f :=
    (hf.contMDiffAt.continuousAt.eventually ((cylRegion T).isOpen.mem_nhds hp)).mono
      fun q hq => val_toCylRegion T hq
  have hv : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞
      (Subtype.val ∘ fun q => toCylRegion T (f q)) p :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hf he.symm
  have hg : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞
      (fun q => toCylRegion T (f q)) p :=
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val (cylRegion T) _) hv
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hv.contMDiffAt.continuousAt)
  have hinr := Manifold.OpenGluing.isLocalDiffeomorphAt_inr (traceGluing_isSmooth T)
    (toCylRegion T (f p))
  have hmd := hg.mdifferentiableAt (by simp)
  have hmd' := hinr.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : cylRegion T → cylinderSpace X)
      (toCylRegion T (f p)) :=
    (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
  refine ⟨hg.comp (𝓡∂ 4) (traceSpace T) hinr, fun h => ?_, fun h => ?_⟩
  · subst h
    exact (hW _).comp (f := fun q => toCylRegion T (f q))
      (Manifold.Orientation.PreservesAt.of_comp_left
        (Manifold.Orientation.restrictOpens_preserves _ (cylRegion T) _)
        (ho.congr_of_eventuallyEq he.symm) hval hmd) hmd' hmd
  · subst h
    exact (hW _).neg.comp (f := fun q => toCylRegion T (f q))
      (Manifold.Orientation.PreservesAt.of_comp_left
        (Manifold.Orientation.restrictOpens_preserves _ (cylRegion T) _).neg
        (ho.congr_of_eventuallyEq he.symm) hval hmd) hmd' hmd

variable (D : DualTube X X' T)

/-- The orientation of the trace that extends that of the cylinder. -/
def traceOrientation : Manifold.Orientation (𝓡∂ 4) (traceSpace T) :=
  (exists_orientation_traceSpace T).choose

/-- The two ends are smooth. -/
theorem contMDiff_sumElim_traceEnds :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (Sum.elim (traceIn T) (traceOut T D)) :=
  ContMDiff.sumElim (fun x => (contMDiffAt_traceIn T x).1) fun y => (contMDiffAt_traceOut T D y).1

/-- There is a collar of the two ends. -/
theorem exists_collar_traceEnds :
    ∃ c : EuclideanHalfSpace 1 × (X.carrier ⊕ X'.carrier) → traceSpace T,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c ∧ Injective c ∧
        ∀ x, c (Manifold.halfLineMk 0, x) = Sum.elim (traceIn T) (traceOut T D) x := by
  refine Manifold.exists_collar_of_embedding (contMDiff_sumElim_traceEnds T D)
    (injective_sumElim_traceEnds T D) (fun z => ?_) fun z => ?_
  · have h : Sum.elim (traceIn T) (traceOut T D) z ∈ (𝓡∂ 4).boundary (traceSpace T) :=
      range_sumElim_traceEnds T D ▸ mem_range_self z
    exact h
  · rcases z with x | y
    · rw [← Manifold.mfderiv_comp_inl]
      exact (contMDiffAt_traceIn T x).2
    · rw [← Manifold.mfderiv_comp_inr]
      exact (contMDiffAt_traceOut T D y).2

/-- A collar of the two ends. -/
def traceCollar : EuclideanHalfSpace 1 × (X.carrier ⊕ X'.carrier) → traceSpace T :=
  (exists_collar_traceEnds T D).choose

/-- The collar of the incoming end. -/
def traceInCollar (q : EuclideanHalfSpace 1 × X.carrier) : traceSpace T :=
  traceCollar T D (q.1, Sum.inl q.2)

/-- The collar of the outgoing end. -/
def traceOutCollar (q : EuclideanHalfSpace 1 × X'.carrier) : traceSpace T :=
  traceCollar T D (q.1, Sum.inr q.2)

/-- The collar of the incoming end starts at the end. -/
theorem traceInCollar_zero (x : X.carrier) :
    traceInCollar T D (Manifold.halfLineMk 0, x) = traceIn T x :=
  (exists_collar_traceEnds T D).choose_spec.2.2 (Sum.inl x)

/-- The collar of the outgoing end starts at the end. -/
theorem traceOutCollar_zero (y : X'.carrier) :
    traceOutCollar T D (Manifold.halfLineMk 0, y) = traceOut T D y :=
  (exists_collar_traceEnds T D).choose_spec.2.2 (Sum.inr y)

/-- The collar of the incoming end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_traceInCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (traceInCollar T D) := fun q =>
  ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1 |>.prodMap
    (isLocalDiffeomorphAt_inl q.2)).comp (g := traceCollar T D) (𝓡∂ 4) (traceSpace T)
      ((exists_collar_traceEnds T D).choose_spec.1 _)

/-- The collar of the outgoing end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_traceOutCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (traceOutCollar T D) := fun q =>
  ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1 |>.prodMap
    (isLocalDiffeomorphAt_inr q.2)).comp (g := traceCollar T D) (𝓡∂ 4) (traceSpace T)
      ((exists_collar_traceEnds T D).choose_spec.1 _)

/-- The collar of the incoming end preserves orientation. -/
theorem preserves_traceInCollar :
    (BordismB.halfLine.prod X.orientation).Preserves (traceOrientation T)
      (traceInCollar T D) := by
  intro q
  let C := BordismB.cylinder X.toClosedOrientedManifold
  refine (?_ : (BordismB.halfLine.prod X.orientation).PreservesAt (traceOrientation T)
      (traceInCollar T D) (Manifold.halfLineMk 0, X.basepoint))
    |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun p _ => isLocalDiffeomorph_traceInCollar T D p) (mem_univ _) (mem_univ q)
  have hzero : ∀ x : X.carrier, C.inCollar (Manifold.halfLineMk 0, x) = cylMk 0 x := fun x =>
    (BordismB.inEnd_cylinder_apply X.toClosedOrientedManifold x).trans
      (Prod.ext (Subtype.ext (by simp [cylMk])) rfl)
  have hp : C.inCollar (Manifold.halfLineMk 0, X.basepoint) ∈ cylRegion T :=
    (hzero X.basepoint).symm ▸ cylMk_zero_mem T X.basepoint
  obtain ⟨hld, hpres, -⟩ := isLocalDiffeomorphAt_intoTrace T
    (C.isLocalDiffeomorph_inCollar _) hp (exists_orientation_traceSpace T).choose_spec
    (C.preserves_inCollar _) (Or.inl rfl)
  refine (hpres rfl).of_eventuallyEq_bottom (isLocalDiffeomorph_traceInCollar T D _) hld
    (Eventually.of_forall fun x => ?_) ?_
  · show traceInCollar T D (Manifold.halfLineMk 0, x) = intoTrace T C.inCollar _
    have hm : cylSwap (x, (0 : unitInterval)) ∈ cylRegion T := cylMk_zero_mem T x
    rw [traceInCollar_zero, intoTrace, hzero, traceIn, traceCylinder_eq_inr T hm]
    rfl
  · rw [traceInCollar_zero]
    have h : traceIn T X.basepoint ∈ (𝓡∂ 4).boundary (traceSpace T) :=
      range_sumElim_traceEnds T D ▸ mem_range_self (Sum.inl X.basepoint)
    exact h

/-- Some point of the outgoing manifold lies over a point off the torus of radius `11/10`. -/
theorem exists_notMem_torusOfRadius :
    ∃ y : X'.carrier, y ∉ range (D.knot 0) ∧ y ∉ D.tube.closedTube ∧
      D.toBase y ∉ torusOfRadius T (11 / 10) := by
  have h2 : ‖((0 : ℝ), (2 : ℂ)).2‖ = 2 := by simp
  refine ⟨D.toBase.symm (T 0 ((0 : ℝ), (2 : ℂ))), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← D.toBase_mem_core_iff, Equiv.apply_symm_apply, T.apply_mem_range_core_iff] at h
    norm_num at h
  · rw [← D.toBase_mem_closedTube_iff, Equiv.apply_symm_apply,
      Knot.Tube.mem_closedTube_iff_one] at h
    obtain ⟨p, hp, hpe⟩ := h
    have := congrArg (fun y => ‖(handleCoord T y).2‖) hpe
    simp only [norm_handleCoord_snd, h2] at this
    linarith
  · rw [Equiv.apply_symm_apply, mem_torusOfRadius_iff, norm_handleCoord_snd, h2] at h
    linarith [h.2]

/-- The collar of the outgoing end reverses orientation. -/
theorem reverses_traceOutCollar :
    (BordismB.halfLine.prod X'.orientation).Reverses (traceOrientation T)
      (traceOutCollar T D) := by
  intro q
  let C := BordismB.cylinder X.toClosedOrientedManifold
  obtain ⟨y, hk, hcl, htor⟩ := exists_notMem_torusOfRadius T D
  refine (?_ : (BordismB.halfLine.prod X'.orientation).PreservesAt (-traceOrientation T)
      (traceOutCollar T D) (Manifold.halfLineMk 0, y))
    |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun p _ => isLocalDiffeomorph_traceOutCollar T D p) (mem_univ _) (mem_univ q)
  let f : EuclideanHalfSpace 1 × X'.carrier → cylinderSpace X :=
    C.outCollar ∘ Prod.map id D.toBase
  have hone : ∀ x : X'.carrier, f (Manifold.halfLineMk 0, x) = cylMk 1 (D.toBase x) := fun x =>
    (BordismB.outEnd_cylinder_apply X.toClosedOrientedManifold _).trans
      (Prod.ext (Subtype.ext (by simp [cylMk])) rfl)
  have hp : f (Manifold.halfLineMk 0, y) ∈ cylRegion T := fun h => htor <| by
    have h2 := h.2
    rwa [hone, cylPoint_cylMk] at h2
  have hpm := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
    (Manifold.halfLineMk 0) |>.prodMap (D.isLocalDiffeomorphAt_toBase hk)
  have hpo : (BordismB.halfLine.prod X'.orientation).PreservesAt
      (BordismB.halfLine.prod X.orientation) (Prod.map id D.toBase)
      (Manifold.halfLineMk 0, y) :=
    (Manifold.Orientation.preservesAt_id _ _).prodMap (D.preservesAt_toBase y hk)
      mdifferentiableAt_id ((D.contMDiffAt_toBase y hk).mdifferentiableAt (by simp))
  obtain ⟨hld, -, hrev⟩ := isLocalDiffeomorphAt_intoTrace T (f := f)
    (hpm.comp (g := C.outCollar) _ _ (C.isLocalDiffeomorph_outCollar _)) hp
    (exists_orientation_traceSpace T).choose_spec
    ((C.reverses_outCollar _).comp hpo ((C.isLocalDiffeomorph_outCollar _).mdifferentiableAt
      (by simp)) (hpm.mdifferentiableAt (by simp))) (Or.inr rfl)
  refine (hrev rfl).of_eventuallyEq_bottom (isLocalDiffeomorph_traceOutCollar T D _) hld ?_ ?_
  · have hcont : ContinuousAt (fun x => f (Manifold.halfLineMk 0, x)) y :=
      ((C.isLocalDiffeomorph_outCollar _).contMDiffAt.continuousAt.comp
        (hpm.contMDiffAt.continuousAt)).comp (Continuous.prodMk_right _).continuousAt
    filter_upwards [hcont.eventually ((cylRegion T).isOpen.mem_nhds hp),
      D.tube.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hcl] with x hx hx'
    have hm : cylSwap (D.toBase x, (1 : unitInterval)) ∈ cylRegion T := by
      rw [hone] at hx
      exact hx
    show traceOutCollar T D (Manifold.halfLineMk 0, x) = intoTrace T f _
    rw [traceOutCollar_zero, traceOut_of_notMem_closedTube T D hx', traceCylinder_eq_inr T hm,
      intoTrace, hone]
    rfl
  · rw [traceOutCollar_zero]
    have h : traceOut T D y ∈ (𝓡∂ 4).boundary (traceSpace T) :=
      range_sumElim_traceEnds T D ▸ mem_range_self (Sum.inr y)
    exact h

/-- The trace of a tube as a bordism to the manifold of a dual tube. -/
def traceBordism : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold where
  carrier := traceSpace T
  orientation := traceOrientation T
  inCollar := traceInCollar T D
  outCollar := traceOutCollar T D
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_traceInCollar T D
  injective_inCollar _ _ h := by
    have h' := (exists_collar_traceEnds T D).choose_spec.2.1 h
    rw [Prod.ext_iff] at h'
    exact Prod.ext h'.1 (Sum.inl_injective h'.2)
  preserves_inCollar := preserves_traceInCollar T D
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_traceOutCollar T D
  injective_outCollar _ _ h := by
    have h' := (exists_collar_traceEnds T D).choose_spec.2.1 h
    rw [Prod.ext_iff] at h'
    exact Prod.ext h'.1 (Sum.inr_injective h'.2)
  reverses_outCollar := reverses_traceOutCollar T D
  disjoint_range := disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ => Sum.inl_ne_inr
    (congrArg Prod.snd ((exists_collar_traceEnds T D).choose_spec.2.1 (ha.trans hb.symm)))
  boundary_eq := by
    rw [← range_sumElim_traceEnds T D, Set.Sum.elim_range]
    congr 1
    · ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk],
          traceInCollar_zero T D x⟩
      · rintro ⟨⟨t, x⟩, ht, rfl⟩
        obtain rfl : t = Manifold.halfLineMk 0 := (BordismB.halfLine_coord_eq_zero_iff t).1 ht
        exact ⟨x, (traceInCollar_zero T D x).symm⟩
    · ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk],
          traceOutCollar_zero T D x⟩
      · rintro ⟨⟨t, x⟩, ht, rfl⟩
        obtain rfl : t = Manifold.halfLineMk 0 := (BordismB.halfLine_coord_eq_zero_iff t).1 ht
        exact ⟨x, (traceOutCollar_zero T D x).symm⟩

/-- The incoming end of the bordism is the bottom of the cylinder. -/
theorem traceBordism_inEnd (x : X.carrier) : (traceBordism T D).inEnd x = traceIn T x :=
  traceInCollar_zero T D x

/-- The outgoing end of the bordism is the outgoing end of the trace. -/
theorem traceBordism_outEnd (y : X'.carrier) : (traceBordism T D).outEnd y = traceOut T D y :=
  traceOutCollar_zero T D y

end FloerAnalysis

end
