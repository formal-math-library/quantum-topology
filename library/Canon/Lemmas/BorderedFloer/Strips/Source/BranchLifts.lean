/-
The lifts on all branch discs.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchPiece
import Canon.Lemmas.BorderedFloer.Strips.Source.Lifts

/-!
# The lifts on the branch discs

Late curves near an embedded curve have, on one closed disc inside each deformation disc, lifts of
the unfolded powers by parameters tending to zero, with values tending to those of the curve.

## Main results

* `BorderedFloer.Strips.IsEmbeddedApproximationOn.exists_branchLifts`: the lifts in the coordinates.
* `BorderedFloer.Strips.isLift_branch`: the lifts on the source.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O' : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ}

namespace IsEmbeddedApproximationOn

/-- **The lifts in the coordinates of the discs.** -/
theorem exists_branchLifts
    (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O')
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hord : ∀ i, 2 ≤ D.order i) :
    ∃ (r : ι → ℝ) (b : ℕ → ∀ i, Fin (D.order i - 1) → ℂ) (Ψ : ∀ (_ : ι) (n : ℕ), ℂ → Xn n),
      (∀ i, 0 < r i ∧ r i < (D.cut i).rIn) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ i, ∀ᶠ n in atTop, ContinuousOn (Ψ i n) (closedBall 0 (r i)) ∧
        InjOn (Ψ i n) (closedBall 0 (r i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r i),
          Ψ i n z ∉ Pmn n ∪ Ppn n ∧
            vn n (Ψ i n z) = D.value i + (z ^ D.order i + ∑ j, b n i j * z ^ (j : ℕ))) ∧
      ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
        Tendsto (fun a : ℕ × ℂ => un a.1 (Ψ i a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
          (𝓝 (u ((D.disc i).symm z))) := by
  classical
  have := hA.borderedRiemannSurface
  choose ϑ R ρ hc using fun i => exists_branchCoordinate hJ hA.embedded D (hord i)
  choose r hr hrc hrs b θ hb hθ hpiece using fun i => hA.exists_branchPiece hO hJ hJn (hc i)
  set P : ∀ (_ : ι) (n : ℕ), (ℂ → Xn n) → Prop := fun i n Ψ =>
    ContinuousOn Ψ (closedBall 0 (r i)) ∧ InjOn Ψ (closedBall 0 (r i)) ∧
      ∀ z ∈ closedBall (0 : ℂ) (r i), θ i n z ∈ (ϑ i).source ∧
        Ψ z ∈ (𝓡∂ 2).interior (Xn n) ∧ Ψ z ∉ Pmn n ∪ Ppn n ∧
        vn n (Ψ z) = D.value i + (z ^ D.order i + ∑ j, b i n j * z ^ (j : ℕ)) ∧
        un n (Ψ z) = (chartAt ℂ (u ((D.disc i).symm 0))).symm (ϑ i (θ i n z))
  have hne : ∀ (_ : ι) n, Nonempty (Xn n) := fun i n =>
    hA.nonempty_source n ((D.disc i).symm 0)
  set Ψ : ∀ (_ : ι) (n : ℕ), ℂ → Xn n := fun i n =>
    if h : ∃ Ψ, P i n Ψ then h.choose else fun _ => (hne i n).some
  have hΨ : ∀ i, ∀ᶠ n in atTop, P i n (Ψ i n) := fun i => (hpiece i).mono fun n hn => by
    have hex : ∃ Ψ, P i n Ψ := hn.2
    simp only [Ψ, dif_pos hex]
    exact hex.choose_spec
  refine ⟨r, fun n i => b i n, Ψ, fun i => ⟨hr i, hrc i⟩, tendsto_pi_nhds.2 hb,
    fun i => (hΨ i).mono fun n hn => ⟨hn.1, hn.2.1, fun z hz =>
      ⟨(hn.2.2 z hz).2.2.1, (hn.2.2 z hz).2.2.2.1⟩⟩, fun i z hz => ?_⟩
  set c := chartAt ℂ (u ((D.disc i).symm 0))
  have hzs : z ∈ (ϑ i).source := hrs i hz
  obtain ⟨-, hu, hϑ⟩ := (hc i).value z hzs
  have hθlim : Tendsto (fun a : ℕ × ℂ => θ i a.1 a.2) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
      (𝓝 z) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [tendsto_fst.eventually
        (Metric.tendstoUniformlyOn_iff.1 (hθ i) (ε / 2) (half_pos hε)),
      tendsto_snd.eventually (eventually_mem_nhdsWithin (a := z)),
      tendsto_snd.eventually (nhdsWithin_le_nhds (ball_mem_nhds z (half_pos hε)))]
      with a ha ham had
    refine (dist_triangle _ a.2 _).trans_lt ((add_lt_add ?_ had).trans_eq (add_halves ε))
    rw [dist_comm]
    exact ha a.2 ham
  have hval : Tendsto (fun a : ℕ × ℂ => c.symm (ϑ i (θ i a.1 a.2)))
      (atTop ×ˢ 𝓝[closedBall 0 (r i)] z) (𝓝 (u ((D.disc i).symm z))) := by
    rw [show u ((D.disc i).symm z) = c.symm (ϑ i z) by rw [hϑ, c.left_inv hu]]
    exact ((c.symm.continuousAt ((hc i).target_subset ((ϑ i).map_source hzs))).tendsto.comp
      ((ϑ i).continuousAt hzs).tendsto).comp hθlim
  refine hval.congr' ?_
  filter_upwards [tendsto_fst.eventually (hΨ i),
    tendsto_snd.eventually (eventually_mem_nhdsWithin (a := z))] with a ha ham
  exact (ha.2.2 a.2 ham).2.2.2.2.symm

end IsEmbeddedApproximationOn

omit [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] [Fintype ι] in
/-- Lifts in the coordinate of a disc give lifts on the disc of the source. -/
theorem isLift_branch (hv : IsStripMap v Pm Pp) {i : ι} {r : ℝ} (hr : r < (D.cut i).rIn)
    {b : ℕ → D.Parameter} {Ψ : ∀ n, ℂ → Xn n}
    (hΨ : ∀ᶠ n in atTop, ContinuousOn (Ψ n) (closedBall 0 r) ∧
      InjOn (Ψ n) (closedBall 0 r) ∧ ∀ z ∈ closedBall (0 : ℂ) r,
        Ψ n z ∉ Pmn n ∪ Ppn n ∧
          vn n (Ψ n z) = D.value i + (z ^ D.order i + ∑ j, (b n).1 i j * z ^ (j : ℕ)))
    (hlim : ∀ z ∈ closedBall (0 : ℂ) r,
      Tendsto (fun a : ℕ × ℂ => un a.1 (Ψ a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 r] z)
        (𝓝 (u ((D.disc i).symm z)))) :
    IsLift Pm Pp u D b Pmn Ppn un vn ((D.disc i).symm '' closedBall 0 r)
      fun n p => Ψ n (D.disc i p) := by
  set Φ := D.disc i
  set K := Φ.symm '' closedBall 0 r
  have hsub : closedBall (0 : ℂ) r ⊆ Φ.target :=
    (closedBall_subset_closedBall (hr.le.trans (D.cut i).rIn_lt_rOut.le)).trans
      (D.closedBall_subset i)
  have hKs : K ⊆ Φ.source := image_subset_iff.2 fun z hz => Φ.map_target (hsub hz)
  have hKr : MapsTo Φ K (closedBall 0 r) := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [Φ.right_inv (hsub hz)]
  refine ⟨hΨ.mono fun n hn => ⟨hn.1.comp (Φ.continuousOn.mono hKs) hKr,
    hn.2.1.comp (Φ.injOn.mono hKs) hKr, fun p hp => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨hP, hval⟩ := hn.2.2 _ (hKr hp)
    have hpP : p ∉ Pm ∪ Pp := fun h => D.inside i p (hKs hp) (hv.subset_boundary h)
    rw [IsStripMap.completion_of_notMem hP, IsStripMap.completion_of_notMem hpP, hval,
      D.deform_of_mem _ (hKs hp),
      unfolding_of_le_rIn _ _ ((mem_closedBall_zero_iff.1 (hKr hp)).trans hr.le)]
  · have h1 : Tendsto (fun a : ℕ × X => (a.1, Φ a.2)) (atTop ×ˢ 𝓝[K] p)
        (atTop ×ˢ 𝓝[closedBall 0 r] Φ p) :=
      tendsto_fst.prodMk ((tendsto_nhdsWithin_iff.2
        ⟨(Φ.continuousAt (hKs hp)).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun q hq => hKr hq⟩).comp tendsto_snd)
    have h2 := (hlim _ (hKr hp)).comp h1
    rwa [Φ.left_inv (hKs hp)] at h2

end BorderedFloer.Strips
