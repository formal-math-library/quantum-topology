/-
Compressed pushed surfaces make the group of a filling non-cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Pinned
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Amalgam
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Compressed
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Sides
import Canon.Lemmas.GroupTheory.TreeAction.SurfaceIndecomposable
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# The filling is not cyclic

A closed surface off the boundary, labelled so that each component group is conjugate into a side
group and that the complement at the torus sees only the group `H` of the two sides, compresses to
a π₁-injective one with the same property.  A homomorphism of the side groups that keeps closed
surface groups extends from `H` over the compressed surface to the whole manifold and, as it
kills the slope, to the filling.  The filling then contains a surface group, or, without a
surface, two elements of the first side that do not commute.  The same holds for any subgroup
that carries the labels at the torus, and if no surface group fixes a label it is everything.

## Main results

* `CyclicSurgery.exists_surfaceGroup_component`: the group of a closed component.
* `CyclicSurgery.Split.exists_compressed_at_torus`: the compressed surface seen from the torus.
* `CyclicSurgery.Split.eq_top_of_labelling`: without surface groups the subgroup is everything.
* `CyclicSurgery.Split.not_isCyclic_filling_of_subgroup`: the filling is not cyclic, for a
  homomorphism of a subgroup.
* `CyclicSurgery.Split.not_isCyclic_filling_of_labelling`: the filling is not cyclic.
-/

open Set Topology Function Canon
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Manifold3.CyclicSurgery (Tower.strandWord)

noncomputable section

namespace CyclicSurgery

/-- The presenting map of a group presented by one word. -/
theorem exists_presenting_hom {G : Type*} [Group G] {α : Type*} {w : FreeGroup α}
    (c : G ≃* PresentedGroup ({w} : Set (FreeGroup α))) :
    ∃ π : FreeGroup α →* G, Surjective π ∧ π.ker = Subgroup.normalClosure {w} := by
  refine ⟨c.symm.toMonoidHom.comp (PresentedGroup.mk _),
    c.symm.surjective.comp (PresentedGroup.mk_surjective _), ?_⟩
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact (map_eq_one_iff _ c.symm.injective).trans (QuotientGroup.eq_one_iff x)

namespace Compress

/-- Carrying back along composed classes is carrying back twice. -/
theorem pull_trans {M : Type*} [TopologicalSpace M] {x₀ y z : M}
    (p : Path.Homotopic.Quotient x₀ y) (q : Path.Homotopic.Quotient y z)
    (γ : FundamentalGroup M z) : pull (p.trans q) γ = pull p (pull q γ) := by
  show ((p.trans q).trans (FundamentalGroup.toPath γ)).trans (p.trans q).symm =
    (p.trans ((q.trans (FundamentalGroup.toPath γ)).trans q.symm)).trans p.symm
  simp only [symm_trans', Path.Homotopic.Quotient.trans_assoc]

/-- Carrying along a class and back changes nothing. -/
theorem pull_symm_pull {M : Type*} [TopologicalSpace M] {x₀ y : M}
    (p : Path.Homotopic.Quotient x₀ y) (γ : FundamentalGroup M y) :
    pull p.symm (pull p γ) = γ := by
  rw [← pull_trans, Path.Homotopic.Quotient.symm_trans]
  show ((Path.Homotopic.Quotient.refl y).trans (FundamentalGroup.toPath γ)).trans
    (Path.Homotopic.Quotient.refl y).symm = γ
  rw [Path.Homotopic.Quotient.refl_trans, show (Path.Homotopic.Quotient.refl y).symm =
    Path.Homotopic.Quotient.refl y by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm],
    Path.Homotopic.Quotient.trans_refl]

end Compress

section Component

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The group of a closed component.** A component off the boundary of a smooth two-sided
surface of an oriented manifold that is not simply connected has the group of a closed orientable
surface of positive genus. -/
theorem exists_surfaceGroup_component (o : ManifoldOrientation (𝓡∂ 3) M) {T : Set M}
    (hT : IsSmoothTwoSidedSurface T) (hoff : T ∩ manifoldBoundary 3 M = ∅) {z : M} (hz : z ∈ T)
    (hsc : ¬ SimplyConnectedSpace (connectedComponentIn T z)) (w : connectedComponentIn T z) :
    ∃ g, 1 ≤ g ∧ Nonempty (FundamentalGroup (connectedComponentIn T z) w ≃*
      PresentedGroup {SurfaceWord.orientableWord g}) := by
  have hC := hT.component z
  obtain ⟨P, e, -, hbd⟩ := hC.exists_markedSurface hC.1.isCompact o
  have hempty : P.boundary = ∅ := eq_empty_of_forall_notMem fun t ht => by
    have h : e t ∈ manifoldBoundary 2 (connectedComponentIn T z) := hbd ▸ mem_image_of_mem e ht
    exact (hoff ▸ notMem_empty (e t : M))
      ⟨connectedComponentIn_subset T z (e t).2, (hC.mem_boundary_iff _).1 h⟩
  have hint : ∀ t, t ∈ (𝓡∂ 2).interior P.carrier := fun t =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint t).resolve_right fun h =>
      (hempty ▸ notMem_empty t) h
  have : ConnectedSpace (connectedComponentIn T z) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hz)
  have : ConnectedSpace P.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  have : LocallyPathConnectedSpace P.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) P.carrier
  have : PathConnectedSpace P.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (connectedComponentIn T z) :=
    e.surjective.pathConnectedSpace e.continuous
  obtain ⟨g, ⟨c⟩⟩ := (SurfaceCells.surfaceGroup_of_forall_mem_interior
    finrank_euclideanSpace_fin hint (e.symm w)).2 ⟨P.orientation⟩
  obtain ⟨d⟩ := e.symm.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv w
  refine ⟨g, Nat.one_le_iff_ne_zero.2 fun hg => hsc ?_, ⟨d.trans c⟩⟩
  subst hg
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨‹_›, fun x γ => ?_⟩
  have : Subsingleton (PresentedGroup ({SurfaceWord.orientableWord 0} :
      Set (FreeGroup (Fin 0 × Fin 2)))) :=
    Function.Surjective.subsingleton (f := PresentedGroup.mk _) (PresentedGroup.mk_surjective _)
  have : Subsingleton (FundamentalGroup (connectedComponentIn T z) x) :=
    (((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x w).trans d).trans
      c).toEquiv.subsingleton
  exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
    (FundamentalGroup.fromPath (qmk γ)) (FundamentalGroup.fromPath (qmk (Path.refl x))))

end Component

namespace Split

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- The torus point at which the surface is seen from the base point. -/
abbrev outPoint : M := S.mark (0, 1)

/-- The path class to it along the surface. -/
def outPath : Path.Homotopic.Quotient (x₀ : M) S.outPoint :=
  qmk ((PathConnectedSpace.somePath x₀ (S.mark (0, 1))).map continuous_subtype_val)

omit [PathConnectedSpace S.surface] in
/-- It lies on the torus. -/
theorem outPoint_mem : S.outPoint ∈ range S.torus := ⟨_, rfl⟩

/-- The periods are loops in the torus carried back along that class. -/
theorem exists_periodHom_eq_pull (v : ℤ × ℤ) {A : Set M} (hA : range S.torus ⊆ A)
    (hy : S.outPoint ∈ A) :
    ∃ γ : FundamentalGroup A ⟨S.outPoint, hy⟩, S.periodHom x₀ (.ofAdd v) =
      Compress.pull (S.outPath x₀)
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) _ γ) := by
  set Q : ℤ × ℤ := (0, 1) + (v.1, 2 * S.num * v.2)
  have hend : S.mark Q = S.mark (0, 1) := S.mark_add _ v.1 v.2
  let δ : Path (⟨S.outPoint, hy⟩ : A) ⟨S.outPoint, hy⟩ :=
    { toFun := fun t => ⟨S.plane (Path.segment (lattice (0, 1)) (lattice Q) t), hA ⟨_, rfl⟩⟩
      continuous_toFun := (S.plane.continuous.comp (Path.continuous _)).subtype_mk _
      source' := Subtype.ext (congrArg S.plane (Path.source _))
      target' := Subtype.ext
        ((congrArg S.plane (Path.target _)).trans (congrArg Subtype.val hend)) }
  refine ⟨FundamentalGroup.fromPath (qmk δ), ?_⟩
  refine congrArg FundamentalGroup.fromPath (congrArg qmk (Path.ext (funext fun t => ?_)))
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs
  · rfl
  · rfl
  · show ((PathConnectedSpace.somePath x₀ (S.mark Q)) _ : M) = _
    rw [hend]

variable {W : Type} [TopologicalSpace W] {a b : ℤ} {j : M → W}
  {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W}
  [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {Ip Im G : Type} [Group Ip] [Group Im] [Group G]

/-- **The compressed surface seen from the torus.** A surface off the boundary labelled by the
sides, and by the subgroup `H` at the torus, compresses to a π₁-injective one off the torus whose
component groups are surface groups fixing a label, and beside which the loops at the torus lie
in `H`. -/
theorem exists_compressed_at_torus (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (H : Subgroup (FundamentalGroup M (x₀ : M)))
    {E V : Type} {actE : FundamentalGroup M (x₀ : M) → E → E}
    {actV : FundamentalGroup M (x₀ : M) → V → V}
    {S₀ : Set M} (hS₀ : IsSmoothTwoSidedSurface S₀) (hS₀b : S₀ ∩ manifoldBoundary 3 M = ∅)
    (Ls : Labelling actE S₀) (Lc : Labelling actV S₀ᶜ) (v₀ : V)
    (hactV : ∀ γ, actV γ v₀ = v₀ → γ ∈ H)
    (hLc : ∀ hy : S.outPoint ∈ S₀ᶜ, Lc.toFun S.outPoint hy (S.outPath x₀) = v₀) :
    ∃ T : Set M, IsSmoothTwoSidedSurface T ∧ IsPi1Injective T ∧ range S.torus ⊆ Tᶜ ∧
      (∀ (hp : S.outPoint ∈ connectedComponentIn Tᶜ S.outPoint)
        (γ : FundamentalGroup (connectedComponentIn Tᶜ S.outPoint) ⟨S.outPoint, hp⟩),
        Compress.pull (S.outPath x₀)
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨S.outPoint, hp⟩ γ) ∈ H) ∧
      ∀ (z : M) (hz : z ∈ connectedComponentIn T z) (q : Path.Homotopic.Quotient (x₀ : M) z),
        ∃ n, 1 ≤ n ∧ Nonempty (FundamentalGroup (connectedComponentIn T z) ⟨z, hz⟩ ≃*
            PresentedGroup {SurfaceWord.orientableWord n}) ∧
          ∃ v, ∀ γ, actE (Compress.pull q
            (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩ γ)) v = v := by
  obtain ⟨T, hT, hTb, hTi, hTs, Lc', Ls', hagree⟩ :=
    Compress.exists_compressed hirr hS₀ hS₀b Lc Ls
  have hpb : S.outPoint ∈ manifoldBoundary 3 M := hbd S.outPoint_mem
  refine ⟨T, hT, hTi, fun z hz hzT => (hTb ▸ notMem_empty z) ⟨hzT, hbd hz⟩, fun hp γ => ?_,
    fun z hz q => ?_⟩
  · have hpT : S.outPoint ∈ Tᶜ := connectedComponentIn_subset _ _ hp
    refine hactV _ ?_
    rw [← hLc fun hh => (hS₀b ▸ notMem_empty S.outPoint) ⟨hh, hpb⟩,
      ← hagree S.outPoint hpb hpT]
    induction γ using Quotient.ind with | _ l => ?_
    exact Compress.act_eq_of_loop Lc' hpT (S.outPath x₀) (l.map continuous_subtype_val)
      fun t => connectedComponentIn_subset Tᶜ _ (l t).2
  · have hzT : z ∈ T := connectedComponentIn_subset T z hz
    obtain ⟨n, hn, hc⟩ := exists_surfaceGroup_component o hT hTb hzT (hTs z hzT) ⟨z, hz⟩
    refine ⟨n, hn, hc, Ls'.toFun z hzT q, fun γ => ?_⟩
    induction γ using Quotient.ind with | _ l => ?_
    exact Compress.act_eq_of_loop Ls' hzT _ (l.map continuous_subtype_val)
      fun t => connectedComponentIn_subset T z (l t).2

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- With nothing removed the loops at the torus are all loops. -/
theorem exists_pull_eq_of_eq_empty [PreconnectedSpace M] {T : Set M} (hT : T = ∅)
    (hp : S.outPoint ∈ connectedComponentIn Tᶜ S.outPoint)
    (u : FundamentalGroup M (x₀ : M)) :
    ∃ γ, Compress.pull (S.outPath x₀) (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn Tᶜ S.outPoint, M))
      ⟨S.outPoint, hp⟩ γ) = u := by
  subst hT
  have hO : connectedComponentIn (∅ : Set M)ᶜ S.outPoint = univ := by
    rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  obtain ⟨l, hl⟩ : ∃ l, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(connectedComponentIn (∅ : Set M)ᶜ S.outPoint, M)) ⟨S.outPoint, hp⟩ l =
        Compress.pull (S.outPath x₀).symm u := by
    generalize Compress.pull (S.outPath x₀).symm u = w
    induction w using Quotient.ind with | _ l => ?_
    exact ⟨FundamentalGroup.fromPath (qmk
      { toFun := fun t => ⟨l t, hO ▸ mem_univ _⟩
        continuous_toFun := l.continuous.subtype_mk _
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }), rfl⟩
  refine ⟨l, ?_⟩
  rw [hl]
  simpa [Compress.symm_symm'] using Compress.pull_symm_pull (S.outPath x₀).symm u

/-- **Without surface groups the subgroup is everything.** If no surface group fixes a label of
the surface, the subgroup at the torus is the whole group. -/
theorem eq_top_of_labelling [PathConnectedSpace M] (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (H : Subgroup (FundamentalGroup M (x₀ : M)))
    {E V : Type} {actE : FundamentalGroup M (x₀ : M) → E → E}
    {actV : FundamentalGroup M (x₀ : M) → V → V}
    {S₀ : Set M} (hS₀ : IsSmoothTwoSidedSurface S₀) (hS₀b : S₀ ∩ manifoldBoundary 3 M = ∅)
    (Ls : Labelling actE S₀) (Lc : Labelling actV S₀ᶜ) (v₀ : V)
    (hactV : ∀ γ, actV γ v₀ = v₀ → γ ∈ H)
    (hLc : ∀ hy : S.outPoint ∈ S₀ᶜ, Lc.toFun S.outPoint hy (S.outPath x₀) = v₀)
    (hnone : ∀ n, 1 ≤ n →
      ∀ κ : PresentedGroup {SurfaceWord.orientableWord n} →* FundamentalGroup M (x₀ : M),
        Injective κ → ∀ v, ¬ ∀ γ, actE (κ γ) v = v) : H = ⊤ := by
  obtain ⟨T, -, hTi, hoff, hOH, hsurf⟩ :=
    S.exists_compressed_at_torus x₀ o hirr hbd H hS₀ hS₀b Ls Lc v₀ hactV hLc
  have hp := mem_connectedComponentIn (hoff S.outPoint_mem)
  have hTe : T = ∅ := eq_empty_of_forall_notMem fun z hzT => by
    have hz : z ∈ connectedComponentIn T z := mem_connectedComponentIn hzT
    obtain ⟨n, hn, ⟨c⟩, v, hv⟩ := hsurf z hz (qmk (PathConnectedSpace.somePath (x₀ : M) z))
    refine hnone n hn (((Compress.pull (qmk (PathConnectedSpace.somePath (x₀ : M) z))).comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩)).comp
        c.symm.toMonoidHom) ?_ v fun γ => hv _
    exact ((TwoSidedCut.pull_injective _).comp
      (IsPi1Injective.connectedComponentIn hTi z ⟨z, hz⟩)).comp c.symm.injective
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨γ, rfl⟩ := S.exists_pull_eq_of_eq_empty x₀ hTe hp u
  exact hOH hp γ

/-- **The filling is not cyclic, for a subgroup.** A surface off the boundary labelled by a
subgroup at the torus, with a homomorphism of that subgroup that kills the slope, keeps the
surface groups fixing a label and has values that do not commute, makes the group of the filling
non-cyclic. -/
theorem not_isCyclic_filling_of_subgroup (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    {H : Subgroup (FundamentalGroup M (x₀ : M))} (fH : H →* G)
    (hmem : S.periodHom x₀ (.ofAdd (a, b)) ∈ H)
    (hslope : fH ⟨S.periodHom x₀ (.ofAdd (a, b)), hmem⟩ = 1)
    {x y : H} (hxy : fH x * fH y ≠ fH y * fH x)
    {E V : Type} {actE : FundamentalGroup M (x₀ : M) → E → E}
    {actV : FundamentalGroup M (x₀ : M) → V → V}
    {S₀ : Set M} (hS₀ : IsSmoothTwoSidedSurface S₀) (hS₀b : S₀ ∩ manifoldBoundary 3 M = ∅)
    (Ls : Labelling actE S₀) (Lc : Labelling actV S₀ᶜ) (v₀ : V)
    (hactV : ∀ γ, actV γ v₀ = v₀ → γ ∈ H)
    (hLc : ∀ hy : S.outPoint ∈ S₀ᶜ, Lc.toFun S.outPoint hy (S.outPath x₀) = v₀)
    (hkeep : ∀ n, 1 ≤ n → ∀ κ : PresentedGroup {SurfaceWord.orientableWord n} →* H,
      Injective κ → ∀ v, (∀ γ, actE (κ γ) v = v) → Injective (fH.comp κ)) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  intro hcyc
  obtain ⟨T, hT, hTi, hoff, hOH, hsurf⟩ :=
    S.exists_compressed_at_torus x₀ o hirr hbd H hS₀ hS₀b Ls Lc v₀ hactV hLc
  -- the component at the torus
  set p := S.outPoint with hpdef
  have hp : p ∈ connectedComponentIn Tᶜ p := mem_connectedComponentIn (hoff S.outPoint_mem)
  have htor : range S.torus ⊆ connectedComponentIn Tᶜ p :=
    (isConnected_range S.torus.continuous).isPreconnected.subset_connectedComponentIn
      S.outPoint_mem hoff
  set ιO : FundamentalGroup (connectedComponentIn Tᶜ p) ⟨p, hp⟩ →* FundamentalGroup M p :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨p, hp⟩
  set κO : FundamentalGroup (connectedComponentIn Tᶜ p) ⟨p, hp⟩ →* H :=
    ((Compress.pull (S.outPath x₀)).comp ιO).codRestrict H (hOH hp)
  set f := fH.comp κO
  -- `f` keeps the component groups beside the component at the torus
  have hinj : ∀ (z : M) (hz : z ∈ connectedComponentIn T z) (q : Path.Homotopic.Quotient p z)
      (φ : FundamentalGroup (connectedComponentIn T z) ⟨z, hz⟩ →*
        FundamentalGroup (connectedComponentIn Tᶜ p) ⟨p, hp⟩),
      ιO.comp φ = (Compress.pull q).comp
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩) →
      Injective (f.comp φ) := by
    intro z hz q φ hφ
    obtain ⟨n, hn, ⟨c⟩, v, hv⟩ := hsurf z hz ((S.outPath x₀).trans q)
    set ιC : FundamentalGroup (connectedComponentIn T z) ⟨z, hz⟩ →* FundamentalGroup M z :=
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨z, hz⟩
    have hval : ∀ γ, (κO (φ γ) : FundamentalGroup M (x₀ : M)) =
        Compress.pull ((S.outPath x₀).trans q) (ιC γ) := fun γ =>
      (congrArg (Compress.pull (S.outPath x₀)) (DFunLike.congr_fun hφ γ)).trans
        (Compress.pull_trans _ q _).symm
    have hιC : Injective ιC := IsPi1Injective.connectedComponentIn hTi z ⟨z, hz⟩
    have hκ : Injective (κO.comp φ) := fun γ δ hγδ => hιC
      (TwoSidedCut.pull_injective ((S.outPath x₀).trans q) (by
        rw [← hval, ← hval]
        exact congrArg Subtype.val hγδ))
    have hκ' := hkeep n hn ((κO.comp φ).comp c.symm.toMonoidHom) (hκ.comp c.symm.injective) v
      fun γ => by
        show actE (κO (φ (c.symm γ))) v = v
        rw [hval]
        exact hv _
    exact fun γ δ hγδ => c.injective (hκ' (by simpa [f] using hγδ))
  have hM : TopManifold.IsTopologicalManifold 3 M := hW.1
  have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
    (S.union_eq_univ ▸ h₁.union h₂ ⟨x₀, x₀.2⟩)
  obtain ⟨G', _, i, F, hi, hF, hne⟩ := exists_extension_of_isPi1Injective hT hTi p hp f hinj
  -- the slope is killed
  set ψ : FundamentalGroup M (x₀ : M) →* G' := F.comp (Compress.pull (S.outPath x₀).symm)
  have hψO : ∀ γ, ψ (κO γ) = i (f γ) := fun γ => by
    show F (Compress.pull _ (Compress.pull _ (ιO γ))) = _
    rw [Compress.pull_symm_pull]
    exact DFunLike.congr_fun hF γ
  have hkill : ψ (S.periodHom x₀ (.ofAdd (a, b))) = 1 := by
    obtain ⟨γ, hγ⟩ := S.exists_periodHom_eq_pull x₀ (a, b) htor hp
    have hval : (κO γ : FundamentalGroup M (x₀ : M)) = S.periodHom x₀ (.ofAdd (a, b)) := hγ.symm
    rw [← hval, hψO, show f γ = 1 from (congrArg fH (Subtype.ext hval : κO γ = ⟨_, hmem⟩)).trans
      hslope, map_one]
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_killsLoopsThrough S.torus
    (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hab hW hg (x₀ : M) ψ
    (S.killsLoopsThrough_slope x₀ hkill _ fun _ => rfl)
  have hψ : ∀ γ, ψ γ = Φ (FundamentalGroup.map ⟨j, hg.1.continuous⟩ (x₀ : M) γ) := fun γ =>
    (DFunLike.congr_fun hΦ γ).symm
  rcases eq_empty_or_nonempty T with hTe | hTne
  · -- no surface: two elements of the subgroup
    obtain ⟨γ, hγ⟩ := S.exists_pull_eq_of_eq_empty x₀ hTe hp x
    obtain ⟨δ, hδ⟩ := S.exists_pull_eq_of_eq_empty x₀ hTe hp y
    have hγ' : κO γ = x := Subtype.ext hγ
    have hδ' : κO δ = y := Subtype.ext hδ
    refine hxy (hi ?_)
    rw [← hγ', ← hδ', map_mul, map_mul]
    show i (f γ) * i (f δ) = i (f δ) * i (f γ)
    rw [← hψO, ← hψO, hψ, hψ, ← map_mul Φ, ← map_mul Φ]
    exact congrArg Φ ((IsCyclic.isMulCommutative (α := FundamentalGroup W (j x₀))).is_comm.comm _ _)
  · -- a component keeps its group in the filling
    obtain ⟨z, hz, q, φ, hφ⟩ := hne hTne
    obtain ⟨n, hn, ⟨c⟩, -⟩ := hsurf z hz ((S.outPath x₀).trans q)
    obtain ⟨π, hπ, hker⟩ := exists_presenting_hom c
    refine SurfaceDegree.not_isCyclic π (by omega) hπ hker (isCyclic_of_injective
      ((FundamentalGroup.map ⟨j, hg.1.continuous⟩ (x₀ : M)).comp
        (H.subtype.comp (κO.comp φ))) fun γ δ hγδ => hinj z hz q φ hφ (hi ?_))
    show i (f (φ γ)) = i (f (φ δ))
    rw [← hψO, ← hψO, hψ, hψ]
    exact congrArg Φ hγδ

/-- **The filling is not cyclic.** Groups injected into those of the two pieces over the surface,
with homomorphisms to a group in which the relation of the slope holds that keep closed surface
groups, and a surface off the boundary labelled by the sides and by `H` at the torus make the
group of the filling non-cyclic. -/
theorem not_isCyclic_filling_of_labelling (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b) (hb : b ≠ 0)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hD₁ : Injective (S.surfaceHomOne x₀)) (hD₂ : Injective (S.surfaceHomTwo x₀))
    (h : Ip →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (ip : FundamentalGroup S.surface x₀ →* Ip)
    (hip : ∀ d, h (ip d) = S.surfaceHomOne x₀ d) (str : ℕ → Ip)
    (hstr : ∀ i < S.num, h (str i) = S.strandOne x₀ i)
    (h' : Im →* FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀))
    (hh' : Injective h') (im : FundamentalGroup S.surface x₀ →* Im)
    (him : ∀ d, h' (im d) = S.surfaceHomTwo x₀ d) (str' : ℕ → Im)
    (hstr' : ∀ i < S.num, h' (str' i) = S.strandTwo x₀ i)
    (fp : Ip →* G) (fm : Im →* G) (hagree : ∀ d, fp (ip d) = fm (im d))
    (hrel : Tower.strandWord (fun i => fp (str i)) (fun i => fm (str' i)) S.num ^
        b.natAbs * fp (ip (S.loop x₀ 0)) ^ (b.sign * a) = 1)
    (hfp : ∀ n, 1 ≤ n → ∀ φ : PresentedGroup {SurfaceWord.orientableWord n} →* Ip,
      Injective φ → Injective (fp.comp φ))
    (hfm : ¬ Surjective h' → ∀ n, 1 ≤ n →
      ∀ φ : PresentedGroup {SurfaceWord.orientableWord n} →* Im,
        Injective φ → Injective (fm.comp φ))
    {x y : Ip} (hxy : fp x * fp y ≠ fp y * fp x)
    {E V : Type} {actE : FundamentalGroup M (x₀ : M) → E → E}
    {actV : FundamentalGroup M (x₀ : M) → V → V}
    (hactE : ∀ v, ∃ e, (∀ γ, actE γ v = v →
        e⁻¹ * γ * e ∈ ((S.pieceHomOne x₀).comp h).range) ∨
      (¬ Surjective h' ∧ ∀ γ, actE γ v = v →
        e⁻¹ * γ * e ∈ ((S.pieceHomTwo x₀).comp h').range))
    {S₀ : Set M} (hS₀ : IsSmoothTwoSidedSurface S₀) (hS₀b : S₀ ∩ manifoldBoundary 3 M = ∅)
    (Ls : Labelling actE S₀) (Lc : Labelling actV S₀ᶜ) (v₀ : V)
    (hactV : ∀ γ, actV γ v₀ = v₀ →
      γ ∈ ((S.pieceHomOne x₀).comp h).range ⊔ ((S.pieceHomTwo x₀).comp h').range)
    (hLc : ∀ hy : S.outPoint ∈ S₀ᶜ, Lc.toFun S.outPoint hy (S.outPath x₀) = v₀) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  set H := ((S.pieceHomOne x₀).comp h).range ⊔ ((S.pieceHomTwo x₀).comp h').range with hHdef
  obtain ⟨fH, hfHp, hfHm, hconj⟩ := S.exists_sideHom x₀ hW.1 h₁ h₂ hflat hD₁ hD₂ h hh ip hip
    h' hh' im him fp fm hagree hHdef
  let up : Ip →* H := ((S.pieceHomOne x₀).comp h).codRestrict H fun w =>
    Subgroup.mem_sup_left ⟨w, rfl⟩
  let um : Im →* H := ((S.pieceHomTwo x₀).comp h').codRestrict H fun w =>
    Subgroup.mem_sup_right ⟨w, rfl⟩
  have hup : ∀ w, fH (up w) = fp w := fun w => hfHp w _
  have hum : ∀ w, fH (um w) = fm w := fun w => hfHm w _
  -- the slope, up to its sign
  set z : H := Tower.strandWord (fun n => up (str n)) (fun n => um (str' n)) S.num ^ b.natAbs *
    up (ip (S.loop x₀ 0)) ^ (b.sign * a) with hzdef
  have hz : (z : FundamentalGroup M (x₀ : M)) = S.periodHom x₀ (.ofAdd (a, b)) ^ b.sign := by
    rw [← S.strandWord_pow_mul_zpow x₀ a b, hzdef, Subgroup.coe_mul, Subgroup.coe_pow,
      Subgroup.coe_zpow]
    congr 2
    · exact map_strandWord_of_eq H.subtype S.num
        (fun n hn => congrArg (S.pieceHomOne x₀) (hstr n hn))
        fun n hn => congrArg (S.pieceHomTwo x₀) (hstr' n hn)
    · exact congrArg (S.pieceHomOne x₀) (hip _)
  have hz1 : fH z = 1 := by
    rw [hzdef, map_mul, map_pow, map_zpow, hup,
      map_strandWord_of_eq fH S.num (fun n _ => hup (str n)) fun n _ => hum (str' n)]
    exact hrel
  have hsgn : b.sign * b.sign = 1 := by
    rcases hb.lt_or_gt with hb' | hb' <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hb']
  have hmem : S.periodHom x₀ (.ofAdd (a, b)) ∈ H := by
    rw [← zpow_one (S.periodHom x₀ (.ofAdd (a, b))), ← hsgn, zpow_mul, ← hz]
    exact zpow_mem z.2 _
  refine S.not_isCyclic_filling_of_subgroup x₀ o hirr hbd hab h₁ h₂ hW hg fH hmem ?_
    (x := up x) (y := up y) (by rw [hup, hup]; exact hxy) hS₀ hS₀b Ls Lc v₀ hactV hLc
    fun n hn κ hκ v hv => ?_
  · rw [show (⟨_, hmem⟩ : H) = z ^ b.sign from Subtype.ext (by
      rw [Subgroup.coe_zpow, hz, ← zpow_mul, hsgn, zpow_one]), map_zpow, hz1, one_zpow]
  obtain ⟨e, he⟩ := hactE v
  obtain ⟨k, (⟨θ, hω, hfω⟩ | ⟨hns, θ, hω, hfω⟩)⟩ := hconj κ hκ e
    (he.imp (fun he γ => he _ (hv γ)) fun he => ⟨he.1, fun γ => he.2 _ (hv γ)⟩)
  · exact fun γ δ hγδ => hfp n hn θ hω
      (mul_left_cancel (mul_right_cancel ((hfω γ).symm.trans (hγδ.trans (hfω δ)))))
  · exact fun γ δ hγδ => hfm hns n hn θ hω
      (mul_left_cancel (mul_right_cancel ((hfω γ).symm.trans (hγδ.trans (hfω δ)))))

end Split

end CyclicSurgery

end
