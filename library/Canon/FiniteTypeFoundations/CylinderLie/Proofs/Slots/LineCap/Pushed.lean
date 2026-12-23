/-
A presented cobordism pushed along a map of the cube which carries tubes to tubes.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.CubeTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.MatchedCollars

/-!
# Pushed presentations

A map of the cube which is the identity on its boundary and carries the tubes of one tangle to
those of another carries the boundary of the one exterior to that of the other.  So a cobordism
presented by the one tangle gives one presented by the other, with the pushed parametrisation.

## Main results

* `FiniteTypeFoundations.LineCap.exists_pushed_presents`.
-/

open Set Topology TopManifold Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {g f : ℕ} {S₀ S : FramedTangleB (g + f) 0} {K₀ K : ArcIndex g f → ℝ × ℂ → Space}
  {J₀ J : Fin 0 → ℝ × ℂ → Space}

/-- The inclusion of the carrier of a tangle of tubes in space. -/
def tangleVal (hT : AreTubesOf S K J) : C((cubeTangle hT).carrier, Space) :=
  ⟨(fun x : ↥standardCube => (x : Space)), continuous_subtype_val⟩

/-- **A pushed presentation.** -/
theorem exists_pushed_presents (hT₀ : AreTubesOf S₀ K₀ J₀) (hT : AreTubesOf S K J)
    {F : Space → Space} {D : Set Space} (hF : ContinuousOn F D)
    (hD : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ 2 → K₀ a (t, v) ∈ D)
    (hK : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ 2 → F (K₀ a (t, v)) = K a (t, v))
    (hfix : ∀ q ∉ openCube, q ∈ D ∧ F q = q) {M : Cobordism g f}
    {j : C(M.carrier, (cubeTangle hT₀).carrier)} (hj : IsEmbedding j)
    (hr : range j = (cubeTangle hT₀).exterior)
    (hside : ∀ p, j (M.side p) = (cubeTangle hT₀).side p)
    (hbot : ∀ (q : standardSurface f) (q' : standardSurface 0),
      (q' : Space) = q → j (M.bottom q) = (cubeTangle hT₀).bottom q')
    (hhandle : ∀ (i : Fin f) (t : I) (θ : ℝ) (q : standardSurface f),
      (q : Space) = handleTubePoint i t θ → j (M.bottom q) = (cubeTangle hT₀).tube (.inr i)
        (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num)))
    (htop : range (j.comp M.top) = (cubeTangle hT₀).dugFace true)
    (hloops : ∀ i : Fin g,
      HomotopicWithin ((cubeTangle hT₀).dugFace true)
          ((cubeTangle hT₀).basePoint (.inl i) : (cubeTangle hT₀).carrier)
          (fun s => j (M.top (alphaLoop i s))) (fun s => (cubeTangle hT₀).longitude (.inl i) s) ∧
      HomotopicWithin ((cubeTangle hT₀).dugFace true)
          ((cubeTangle hT₀).basePoint (.inl i) : (cubeTangle hT₀).carrier)
          (fun s => j (M.top (betaLoop i s))) (fun s => (cubeTangle hT₀).meridian (.inl i) s)) :
    ∃ (M' : Cobordism g f) (ι : M'.carrier → Space), IsEmbedding ι ∧
      range ι = standardCube \ ⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ q, ι (M'.param q) = F (tangleVal hT₀ (j (M.param q)))) ∧
      (cubeTangle hT).Presents M' := by
  have := M.isTopologicalManifold.t2Space
  -- the map on the boundary of the exterior
  have hface : ∀ q : modelSurface 0 0, (q : Space) ∉ openCube := fun q =>
    (mem_modelSurface_zero.1 q.2).2
  have hparam : ∀ q, tangleVal hT₀ ((cubeTangle hT₀).param q) ∈ D ∧
      F (tangleVal hT₀ ((cubeTangle hT₀).param q)) = tangleVal hT ((cubeTangle hT).param q) :=
    fun q => hfix _ (hface q)
  have htube : ∀ a p, tangleVal hT₀ ((cubeTangle hT₀).tube a p) ∈ D ∧
      F (tangleVal hT₀ ((cubeTangle hT₀).tube a p)) = tangleVal hT ((cubeTangle hT).tube a p) :=
    fun a p =>
    ⟨hD a _ p.1.2 _ (mem_closedBall_zero_iff.1 p.2.2),
      hK a _ p.1.2 _ (mem_closedBall_zero_iff.1 p.2.2)⟩
  have hrim : ∀ x, tangleVal hT₀ ((cubeTangle hT₀).rim x) ∈ D ∧
      F (tangleVal hT₀ ((cubeTangle hT₀).rim x)) = tangleVal hT ((cubeTangle hT).rim x) :=
      fun x => by
    rcases x with q | ⟨a, p⟩
    exacts [hparam q.1, htube a _]
  have hinj : Function.Injective (tangleVal hT) := Subtype.val_injective
  -- the boundary of `M` is the rim
  have hje : ∀ y, j y ∈ (cubeTangle hT₀).exterior := fun y => hr.subset (mem_range_self y)
  let e : M.carrier ≃ₜ (cubeTangle hT₀).exterior :=
    (hj.codRestrict _ hje).toHomeomorphOfSurjective fun y =>
      (hr.symm.subset y.2).elim fun u hu => ⟨u, Subtype.ext hu⟩
  have he : ∀ u : M.carrier, ((e u).1 : (cubeTangle hT₀).carrier) = j u := fun _ => rfl
  have hb : ∀ q, j (M.param q) ∈ range (cubeTangle hT₀).rim := fun q => by
    refine (cubeTangle hT₀).mem_range_rim (he _ ▸ (e (M.param q)).2) ?_
    exact (image_boundary (n := 3) e).subset ⟨_, M.range_param.subset ⟨q, rfl⟩, rfl⟩
  choose x hx using hb
  let ext : modelSurface g f → (cubeTangle hT).exterior := fun q =>
    ⟨(cubeTangle hT).rim (x q), (cubeTangle hT).rim_mem_exterior _⟩
  have hext : ∀ q, tangleVal hT (ext q) = F (tangleVal hT₀ (j (M.param q))) := fun q => by
    rw [← hx q, (hrim _).2]
  have hextc : Continuous ext := by
    refine Continuous.subtype_mk
      ((IsInducing.subtypeVal (t := standardCube)).continuous_iff.2 ?_) _
    show Continuous fun q => tangleVal hT (ext q)
    simp only [hext]
    exact hF.comp_continuous
      ((tangleVal hT₀).continuous.comp (j.continuous.comp M.param.continuous))
      fun q => hx q ▸ (hrim _).1
  have hexti : Function.Injective ext := fun q q' h => by
    refine M.isEmbedding_param.injective (hj.injective ?_)
    rw [← hx q, ← hx q']
    exact (cubeTangle hT).rim_eq_rim (congrArg Subtype.val h) (cubeTangle hT₀)
  let m : C(modelSurface g f, (cubeTangle hT).exterior) := ⟨ext, hextc⟩
  have hrange : range m = manifoldBoundary 3 (cubeTangle hT).exterior := by
    refine Subset.antisymm (range_subset_iff.2 fun q =>
      (cubeTangle hT).rim_mem_boundary (x q)) ?_
    rintro ⟨y, hy⟩ hyb
    obtain ⟨z, rfl⟩ := (cubeTangle hT).mem_range_rim hy hyb
    obtain ⟨y₀, hy₀⟩ :=
      e.surjective ⟨(cubeTangle hT₀).rim z, (cubeTangle hT₀).rim_mem_exterior z⟩
    have hy₀b : y₀ ∈ range M.param := by
      rw [M.range_param]
      refine ((preimage_boundary (n := 3) e).subset ?_)
      show e y₀ ∈ boundary 3 (cubeTangle hT₀).exterior
      rw [hy₀]
      exact (cubeTangle hT₀).rim_mem_boundary z
    obtain ⟨q, rfl⟩ := hy₀b
    refine ⟨q, Subtype.ext ?_⟩
    exact (cubeTangle hT₀).rim_eq_rim
      ((hx q).trans ((he _).symm.trans (congrArg Subtype.val hy₀))) (cubeTangle hT)
  have : CompactSpace (cubeTangle hT).exterior := isCompact_iff_compactSpace.1
    (haveI := (cubeTangle hT).compactSpace; (cubeTangle hT).isClosed_exterior.isCompact)
  have : T2Space (cubeTangle hT).exterior :=
    (cubeTangle hT).isTopologicalManifold_exterior.t2Space
  have hme : IsEmbedding m := (hextc.isClosedEmbedding hexti).isEmbedding
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation
    (cubeTangle hT).isTopologicalManifold_exterior hme
    hrange (cubeTangle hT).nonempty_orientation_exterior
  let M' : Cobordism g f :=
    { carrier := (cubeTangle hT).exterior
      isTopologicalManifold := (cubeTangle hT).isTopologicalManifold_exterior
      compactSpace := inferInstance
      connectedSpace := (cubeTangle hT).connectedSpace_exterior
      orientation := o
      param := m
      isEmbedding_param := hme
      range_param := hrange
      preservesBoundaryOrientation := ho }
  have hdug : ∀ y ∈ (cubeTangle hT₀).dugFace true, tangleVal hT₀ y ∈ D ∧
      ∃ z ∈ (cubeTangle hT).dugFace true, F (tangleVal hT₀ y) = tangleVal hT z := by
    rintro y (⟨⟨q, hq, rfl⟩, hy⟩ | hy)
    · exact ⟨(hparam q).1, _, .inl ⟨⟨q, hq, rfl⟩,
        ((cubeTangle hT).param_mem_exterior_iff q).2
          (((cubeTangle hT₀).param_mem_exterior_iff q).1 hy)⟩, (hparam q).2⟩
    · obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨(htube a p).1, _, .inr (mem_iUnion₂.2 ⟨a, ha, p, hp, rfl⟩), (htube a p).2⟩
  refine ⟨M', fun y => tangleVal hT y.1, IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_,
    hext, ⟨⟨Subtype.val, continuous_subtype_val⟩, IsEmbedding.subtypeVal, Subtype.range_val,
      fun p => ?_, fun q q' e' => ?_, fun i t θ q e' => ?_, ?_, fun i => ?_⟩⟩
  · ext q
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨(y : ↥standardCube).2, (mem_exterior_cubeTangle hT y).1 hy⟩
    · rintro ⟨hq, hn⟩
      exact ⟨⟨⟨q, hq⟩, (mem_exterior_cubeTangle hT _).2 hn⟩, rfl⟩
  · refine hinj ((hext _).trans ?_)
    rw [show j (M.param (modelSide g f p)) = (cubeTangle hT₀).side p from hside p]
    exact (hparam _).2
  · refine hinj ((hext _).trans ?_)
    rw [show j (M.param (modelBottom g f q)) = (cubeTangle hT₀).bottom q' from hbot q q' e']
    exact (hparam _).2
  · refine hinj ((hext _).trans ?_)
    rw [show j (M.param (modelBottom g f q)) = _ from hhandle i t θ q e']
    exact (htube _ _).2
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨-, z, hz, e'⟩ := hdug (j (M.top u)) (htop ▸ ⟨u, rfl⟩)
      show (ext (modelTop g f u)).1 ∈ _
      rw [hinj ((hext _).trans e')]
      exact hz
    · rintro z (⟨⟨q, hq, rfl⟩, hy⟩ | hy)
      · obtain ⟨u, hu⟩ := htop.symm.subset
          (show (cubeTangle hT₀).param q ∈ (cubeTangle hT₀).dugFace true from .inl
            ⟨⟨q, hq, rfl⟩, ((cubeTangle hT₀).param_mem_exterior_iff q).2
              (((cubeTangle hT).param_mem_exterior_iff q).1 hy)⟩)
        refine ⟨u, hinj ((hext _).trans ?_)⟩
        rw [show j (M.param (modelTop g f u)) = (cubeTangle hT₀).param q from hu]
        exact (hparam q).2
      · obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hy
        obtain ⟨u, hu⟩ := htop.symm.subset
          (show (cubeTangle hT₀).tube a p ∈ (cubeTangle hT₀).dugFace true from .inr
            (mem_iUnion₂.2 ⟨a, ha, p, hp, rfl⟩))
        refine ⟨u, hinj ((hext _).trans ?_)⟩
        rw [show j (M.param (modelTop g f u)) = (cubeTangle hT₀).tube a p from hu]
        exact (htube a p).2
  · -- the loops
    have push : ∀ (γ : I → modelSurface g f) (L₀ : I → (cubeTangle hT₀).carrier)
        (L : I → (cubeTangle hT).carrier),
        (∀ s, F (tangleVal hT₀ (L₀ s)) = tangleVal hT (L s)) →
        HomotopicWithin ((cubeTangle hT₀).dugFace true)
          ((cubeTangle hT₀).basePoint (.inl i) : (cubeTangle hT₀).carrier)
          (fun s => j (M.param (γ s))) L₀ →
        HomotopicWithin ((cubeTangle hT).dugFace true)
          ((cubeTangle hT).basePoint (.inl i) : (cubeTangle hT).carrier)
          (fun s => ((m (γ s)) : (cubeTangle hT).carrier)) L := by
      rintro γ L₀ L hL ⟨G, h0, h1, hend, hmem⟩
      choose z hz hFz using fun p => (hdug (G p) (hmem p)).2
      have hzc : Continuous z := by
        refine (IsInducing.subtypeVal (t := standardCube)).continuous_iff.2 ?_
        show Continuous fun p => tangleVal hT (z p)
        simp only [← hFz]
        exact hF.comp_continuous ((tangleVal hT₀).continuous.comp G.continuous)
          fun p => (hdug _ (hmem p)).1
      refine ⟨⟨z, hzc⟩, fun s => hinj ?_, fun s => hinj ?_, fun t => ⟨hinj ?_, hinj ?_⟩, hz⟩
      · show tangleVal hT (z (0, s)) = _
        rw [← hFz, h0]
        exact (hext _).symm
      · show tangleVal hT (z (1, s)) = _
        rw [← hFz, h1]
        exact hL s
      · show tangleVal hT (z (t, 0)) = _
        rw [← hFz, (hend t).1]
        exact (hparam _).2
      · show tangleVal hT (z (t, 1)) = _
        rw [← hFz, (hend t).2]
        exact (hparam _).2
    refine ⟨push _ _ _ (fun s => ?_) (hloops i).1, push _ _ _ (fun s => ?_) (hloops i).2⟩ <;>
      simp only [BottomTopTangle.longitude, BottomTopTangle.meridian, Path.trans_apply,
        Path.symm_apply] <;>
      split_ifs <;>
      first
        | exact (hparam _).2
        | exact (htube _ _).2

end FiniteTypeFoundations.LineCap

end
