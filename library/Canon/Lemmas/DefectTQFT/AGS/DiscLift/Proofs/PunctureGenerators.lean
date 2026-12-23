import Canon.Lemmas.DefectTQFT.AGS.DiscLift.Proofs.CiliumPath
import Canon.Lemmas.DefectTQFT.AGS.PunctureLoops
import Canon.Lemmas.DefectTQFT.AGS.PuncturePermutation
import Canon.Lemmas.DefectTQFT.AGS.PunctureWords

/-!
# The loops around the marked points run around the punctures

Every generator around a marked point can be moved into a plaquette of the fat graph.  It is neither
trivial nor, but for the sphere with one puncture, a power of the element around the cilium, so this
plaquette has a puncture.  A homeomorphism permutes the punctures.  If it fixes the disc at the end
of the cilium, it permutes the conjugacy classes of these generators.

## Main results

* `DefectTQFT.AGS.CiliumDisc.exists_isLoopAt`: the generators are loops at the punctures.
* `DefectTQFT.AGS.CiliumDisc.Induces.exists_perm`: a homeomorphism that fixes the disc permutes the
  conjugacy classes of the generators.
-/

open Set Metric Topology FundamentalGroup Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}
  {e : FatGraph (_root_.AGS.graphPattern g m) o}

namespace CiliumDisc

variable {D : CiliumDisc e} (c : Path (D.graphMap (basePoint _)) D.rimPoint)

/-- The loop around a marked point represents a closed curve off every compact set. -/
theorem exists_representsLoop_puncture (j : Fin m)
    {Q : Set (GluingPattern.Carrier.{0} (_root_.AGS.graphPattern g m))} (hQ : IsCompact Q) :
    ∃ b : C(Circle, D.Compl), RepresentsLoop
        (D.loopHom c (FreeGroup.of (Fin.natAdd (2 * g) j))).unop b ∧
      ∀ z, ∃ t ∉ Q, e.toMap t = b z := by
  obtain ⟨x, γ, β, hβ, hw⟩ := exists_loop_puncture g m j hQ
  obtain ⟨b, hb⟩ := exists_circleMap (β.map D.graphMap.continuous)
  refine ⟨b, ?_, fun z => ?_⟩
  · have h1 : (D.loopHom c (FreeGroup.of (Fin.natAdd (2 * g) j))).unop =
        fundamentalGroupMulEquivOfPath c (fundamentalGroupMulEquivOfPath
          (γ.map D.graphMap.continuous).symm
            (fromPath (Path.Homotopic.Quotient.mk (β.map D.graphMap.continuous)))) := by
      rw [mulEquivOfPath_symm_fromPath]
      show fundamentalGroupMulEquivOfPath c (Concat.map D.graphMap rfl (graphClassHom _
        (FreeGroup.of (Fin.natAdd (2 * g) j)))).unop = _
      rw [hw]
      refine congrArg _ ((mapOfEq_rfl_apply _ _).trans (Path.Homotopic.Quotient.eq.2 ?_))
      beta_reduce
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
      exact ⟨Path.Homotopy.transAssoc _ _ _⟩
    rw [h1]
    exact (representsLoop_mulEquivOfPath_iff _).2 ((representsLoop_mulEquivOfPath_iff _).2
      (representsLoop_fromPath _ _ hb))
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    exact ⟨β t, hβ t, congrArg Subtype.val (hb t).symm⟩

/-- The class of an element of the free group is conjugate to a power only if the element is. -/
theorem isConj_zpow_of_loopHom {c : Path (D.graphMap (basePoint _)) D.rimPoint}
    (hJ : Bijective (D.loopHom c)) {a b : FreeGroup (Fin (2 * g + m))} {k : ℤ}
    (h : IsConj (D.loopHom c a).unop ((D.loopHom c b).unop ^ k)) : IsConj a (b ^ k) := by
  obtain ⟨u, hu⟩ := isConj_iff.1 h
  obtain ⟨v, hv⟩ := hJ.2 (MulOpposite.op u⁻¹)
  refine isConj_iff.2 ⟨v, hJ.1 (MulOpposite.unop_injective ?_)⟩
  rw [map_mul, map_mul, map_inv, map_zpow, hv, MulOpposite.unop_zpow, ← hu]
  simp [mul_assoc]

/-- Let the plaquettes be discs in disjoint planes of a larger surface.  Unless it is conjugate to a
power of the element around the cilium, the loop around a marked point is a loop at a puncture. -/
theorem exists_isLoopAt {c : Path (D.graphMap (basePoint _)) D.rimPoint}
    (hJ : Bijective (D.loopHom c)) (hc : D.IsCiliumPath c) (he : IsCiliumFilled e) {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] {N : ℕ} {ι : C(S, M)}
    {d : Fin N → EuclideanSpace ℝ (Fin 2) → M} (hι : IsOpenEmbedding ι)
    (hd : ∀ i, IsOpenEmbedding (d i)) (hdd : Pairwise (Disjoint on fun i => range (d i)))
    (hcov : (range (ι ∘ e.toMap))ᶜ = ⋃ i, d i '' closedBall 0 1)
    (hcen : ∀ i, (d i '' closedBall 0 1) \ range ι ⊆ {d i 0})
    (hcomp : ∀ x ∉ range e.toMap, ∃ i, ι '' connectedComponentIn (range e.toMap)ᶜ x =
      (d i '' closedBall 0 1) ∩ range ι) (j : Fin m)
    (hj : ∀ k : ℤ, ¬IsConj (FreeGroup.of (Fin.natAdd (2 * g) j)) (markedBoundaryWord g m ^ k)) :
    ∃ i, d i 0 ∉ range ι ∧ (∀ v ≠ 0, d i v ∈ range fun x : D.Compl => ι x) ∧
      IsLoopAt (fun x : D.Compl => ι x)
        (D.loopHom c (FreeGroup.of (Fin.natAdd (2 * g) j))).unop (d i 0) := by
  have hιe : IsOpenEmbedding (ι ∘ e.toMap) := hι.comp e.isFatGraphEmbedding.1
  have hne : ∀ i v, v ≠ 0 → d i v ∈ range ι := by
    intro i v hv
    by_contra h
    have h1 : d i v ∈ (range (ι ∘ e.toMap))ᶜ := fun ⟨y, hy⟩ => h ⟨_, hy⟩
    rw [hcov, mem_iUnion] at h1
    obtain ⟨i', w, hw, h1⟩ := h1
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (hdd hne) ⟨w, h1⟩ ⟨v, rfl⟩
    exact hv ((hd i').injective (hcen i' ⟨⟨w, hw, h1⟩, h⟩))
  -- the loop runs in the plane of a plaquette
  have hQ : IsCompact ((ι ∘ e.toMap) ⁻¹' (⋃ i, range (d i))ᶜ) := by
    refine (hιe.isInducing.isCompact_preimage_iff ?_).2
      (isOpen_iUnion fun i => (hd i).isOpen_range).isClosed_compl.isCompact
    rw [compl_subset_comm, hcov]
    exact iUnion_mono fun i => image_subset_range _ _
  obtain ⟨b, hb, hbQ⟩ := exists_representsLoop_puncture c j hQ
  have hbd : ∀ z, ι (b z) ∈ ⋃ i, range (d i) := fun z => by
    obtain ⟨t, ht, htz⟩ := hbQ z
    rw [← htz]
    exact not_not.1 ht
  obtain ⟨i, hi⟩ : ∃ i, ∀ z, ι (b z) ∈ range (d i) := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hbd 1)
    refine ⟨i, fun z => (isPreconnected_range (ι.continuous.comp (continuous_subtype_val.comp
      b.continuous))).subset_left_of_subset_union (hd i).isOpen_range
        (isOpen_biUnion (s := {i}ᶜ) fun i' _ => (hd i').isOpen_range)
          (disjoint_iUnion₂_right.2 fun i' hi' => hdd (Ne.symm hi')) ?_ ⟨_, mem_range_self 1, hi⟩
            (mem_range_self z)⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨i', h⟩ := mem_iUnion.1 (hbd z)
    by_cases hi' : i' = i
    · exact Or.inl (hi' ▸ h)
    · exact Or.inr (mem_biUnion hi' h)
  -- the plane of the plaquette with the disc
  obtain ⟨x, hx, hxD⟩ := D.subset_plaquette
  have hxe : x ∉ range e.toMap := connectedComponentIn_nonempty_iff.1
    ⟨_, hxD ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
  obtain ⟨i₀, hi₀⟩ := hcomp x hxe
  have hDi : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ι (D.toFun v) ∈ range (d i₀) :=
    fun v hv => image_subset_range _ _ (hi₀.subset (mem_image_of_mem ι (hxD ⟨v, hv, rfl⟩))).1
  have h0 : d i₀ 0 ∈ range ι := by
    have h1 : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0} ⊆
        d i₀ ⁻¹' (ι '' connectedComponentIn (range e.toMap)ᶜ x) := fun v hv => by
      rw [hi₀]
      exact ⟨mem_image_of_mem _ hv.1, hne i₀ v hv.2⟩
    refine image_subset_range _ _ (((((he x hx hxe).image ι.continuous).isClosed.preimage
      (hd i₀).continuous).closure_subset_iff.2 h1) (closure_mono
        (sdiff_subset_sdiff_left ball_subset_closedBall) ?_))
    exact (dense_compl_singleton _).open_subset_closure_inter isOpen_ball (mem_ball_self one_pos)
  by_cases hii : i = i₀
  · subst hii
    have hr : range (d i) ⊆ range ι := by
      rintro _ ⟨v, rfl⟩
      rcases eq_or_ne v 0 with rfl | hv
      exacts [h0, hne i v hv]
    choose δ hδ using fun v => hr (mem_range_self v)
    have hδe : IsOpenEmbedding δ := .of_comp δ hι ((funext hδ : ι ∘ δ = d i) ▸ hd i)
    have hδr : ∀ s, ι s ∈ range (d i) → s ∈ range δ := fun s ⟨v, hv⟩ =>
      ⟨v, hι.injective ((hδ v).trans hv)⟩
    obtain ⟨θ, hθ⟩ := exists_homotopic_rim hδe (D := D) (b := b) (by
      rintro _ ⟨v, hv, rfl⟩
      exact hδr _ (hDi v hv)) fun z => hδr _ (hi z)
    obtain ⟨u, hu, hbu⟩ := Surface.FiniteOrderSimple.exists_eq_zpow_of_representsLoop_comp
      D.rim θ (hb.of_homotopic hθ)
    obtain ⟨a, ha⟩ := isConj_iff.1 (hu.isConj D.representsLoop_boundaryLoop)
    rcases hc with hc | hc
    · refine absurd (isConj_zpow_of_loopHom hJ (b := markedBoundaryWord g m)
        (k := Circle.degree θ) (isConj_iff.2 ⟨a, ?_⟩)) (hj _)
      rw [hbu, ← conj_zpow, ha, hc]
      rfl
    · refine absurd (isConj_zpow_of_loopHom hJ (b := markedBoundaryWord g m)
        (k := -Circle.degree θ) (isConj_iff.2 ⟨a, ?_⟩)) (hj _)
      rw [hbu, ← conj_zpow, ha, hc, MulOpposite.unop_inv, inv_zpow', neg_neg]
      rfl
  · have hf : IsEmbedding fun x : D.Compl => ι x := hι.isEmbedding.comp .subtypeVal
    have hoff : ∀ v, d i v ∈ range ι → d i v ∈ range fun x : D.Compl => ι x := by
      rintro v ⟨s, hs⟩
      refine ⟨⟨s, ?_⟩, hs⟩
      rintro ⟨w, hw, rfl⟩
      exact disjoint_left.1 (hdd hii) ⟨v, rfl⟩ (hs ▸ hDi w (ball_subset_closedBall hw))
    by_cases hp : d i 0 ∈ range ι
    · -- a plaquette without puncture
      have hr : ∀ v, d i v ∈ range fun x : D.Compl => ι x := fun v => hoff v (by
        rcases eq_or_ne v 0 with rfl | hv
        exacts [hp, hne i v hv])
      choose δ hδ using hr
      choose b' hb' using hi
      have hδc : Continuous δ := hf.isInducing.continuous_iff.2
        ((hd i).continuous.congr fun v => (hδ v).symm)
      have hbc : Continuous b' := (hd i).isInducing.continuous_iff.2
        ((hf.continuous.comp b.continuous).congr fun z => (hb' z).symm)
      have hbb : b = (⟨δ, hδc⟩ : C(EuclideanSpace ℝ (Fin 2), D.Compl)).comp ⟨b', hbc⟩ :=
        ContinuousMap.ext fun z => hf.injective ((hb' z).symm.trans (hδ (b' z)).symm)
      have h1 := hb.eq_one_iff_nullhomotopic.2 (hbb ▸
        ((id_nullhomotopic _).comp_left ⟨b', hbc⟩).comp_right ⟨δ, hδc⟩)
      refine absurd ?_ (hj 0)
      rw [zpow_zero, hJ.1 ((MulOpposite.unop_injective h1).trans (map_one (D.loopHom c)).symm)]
    · have h := fun v hv => hoff v (hne i v hv)
      exact ⟨i, hp, h, IsLoopAt.of_plane hf (hd i) (fun ⟨x, hx⟩ => hp ⟨x, hx⟩) h hb hi⟩

/-- A homeomorphism that fixes the disc fixes the element around the cilium. -/
theorem Induces.apply_markedBoundaryWord {c : Path (D.graphMap (basePoint _)) D.rimPoint}
    (hJ : Bijective (D.loopHom c)) (hc : D.IsCiliumPath c) {h : S ≃ₜ S}
    (hh : EqOn h id (D.toFun '' closedBall 0 1)) {ρ : MulAut (FreeGroup (Fin (2 * g + m)))}
    (hρ : D.Induces c h ρ) : ρ (markedBoundaryWord g m) = markedBoundaryWord g m := by
  obtain ⟨k, hk, hkh, hρ⟩ := hρ
  have h1 : Concat.map k hk (Concat.mk D.boundaryLoop) = Concat.mk D.boundaryLoop := by
    refine congrArg MulOpposite.op ((mapOfEq_apply _ _ _).trans ?_)
    refine congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
      (a₁ := (D.boundaryLoop.map k.continuous).cast hk.symm hk.symm) (Path.ext (funext fun t =>
        Subtype.ext ((hkh _).trans (hh ⟨_, mem_closedBall_zero_iff.2 (le_of_eq ?_), rfl⟩))))
    simp [EuclideanSpace.norm_eq]
  refine hJ.1 ?_
  rw [← hρ]
  rcases hc with hc | hc <;> rw [hc]
  · exact h1
  · rw [map_inv, h1]

/-- **A homeomorphism that fixes the disc permutes the loops around the punctures.** -/
theorem Induces.exists_perm (hS : Surface.IsOfType S g 0 m) (he : IsCiliumFilled e)
    {c : Path (D.graphMap (basePoint _)) D.rimPoint} (hJ : Bijective (D.loopHom c))
    (hc : D.IsCiliumPath c) {h : S ≃ₜ S} (hh : EqOn h id (D.toFun '' closedBall 0 1))
    {ρ : MulAut (FreeGroup (Fin (2 * g + m)))} (hρ : D.Induces c h ρ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j, IsConj (ρ (FreeGroup.of (Fin.natAdd (2 * g) j)))
      (FreeGroup.of (Fin.natAdd (2 * g) (σ j))) := by
  have hw := hρ.apply_markedBoundaryWord hJ hc hh
  refine exists_perm_of_isConj_zpow hw fun j => ?_
  by_cases H : ∀ (j : Fin m) (k : ℤ),
    ¬IsConj (FreeGroup.of (Fin.natAdd (2 * g) j)) (markedBoundaryWord g m ^ k)
  · have : CompactSpace (Surface.standard g) :=
      isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
    obtain ⟨N, ι, d, hι, hfin, hcard, hd, hdd, hcov, hcen, hcomp⟩ := exists_plaquette_planes hS e
    choose i hi hdi hl using fun j =>
      exists_isLoopAt hJ hc he hι hd hdd hcov hcen hcomp j (H j)
    have hf : IsEmbedding fun x : D.Compl => ι x := hι.isEmbedding.comp .subtypeVal
    -- two loops at one puncture
    have key : ∀ {a b : FreeGroup (Fin (2 * g + m))} (j : Fin m),
        IsLoopAt (fun x : D.Compl => ι x) (D.loopHom c a).unop (d (i j) 0) →
        IsLoopAt (fun x : D.Compl => ι x) (D.loopHom c b).unop (d (i j) 0) →
          ∃ (u : FreeGroup (Fin (2 * g + m))) (k l : ℤ), IsConj a (u ^ k) ∧ IsConj b (u ^ l) := by
      intro a b j ha hb
      obtain ⟨u, k, l, h1, h2⟩ := IsLoopAt.exists_isConj_zpow hf (hd _)
        (fun ⟨x, hx⟩ => hi j ⟨x, hx⟩) (hdi j) ha hb
      obtain ⟨v, hv⟩ := hJ.2 (MulOpposite.op u)
      rw [← MulOpposite.unop_op u, ← hv] at h1 h2
      exact ⟨v, k, l, isConj_zpow_of_loopHom hJ h1, isConj_zpow_of_loopHom hJ h2⟩
    let p : Fin m → ↥(range ι)ᶜ := fun j => ⟨d (i j) 0, hi j⟩
    have hp : Injective p := fun j j' h => by
      have h1 : d (i j) 0 = d (i j') 0 := congrArg Subtype.val h
      obtain ⟨u, k, l, h1, h2⟩ := key j (hl j) (by rw [h1]; exact hl j')
      exact eq_of_isConj_zpow h1 h2
    have := hfin.to_subtype
    obtain ⟨τ, hτ⟩ := exists_perm_tendsto hι hfin h
    obtain ⟨i', hi'⟩ := (hp.bijective_of_nat_card_le (by
      rw [Nat.card_coe_set_eq, hcard, Nat.card_fin])).2 (τ (p j))
    obtain ⟨k, hk, hkh, hρ⟩ := hρ
    refine ⟨i', key i' ?_ (hl i')⟩
    rw [← hρ, show d (i i') 0 = τ (p j) from congrArg Subtype.val hi']
    refine (hl j).map hk ?_
    rw [show (fun x : D.Compl => ι x) = ι ∘ Subtype.val from rfl, ← comap_comap]
    exact (tendsto_comap.comp ((hτ (p j)).comp tendsto_comap)).congr fun x =>
      congrArg ι (hkh x).symm
  · -- the sphere with one puncture
    push Not at H
    obtain ⟨i, k, hk⟩ := H
    have : Subsingleton (Fin m) := by
      rw [(eq_zero_of_isConj_zpow hk).2]
      infer_instance
    obtain rfl := Subsingleton.elim i j
    refine ⟨i, _, k, k, ?_, hk⟩
    have := ρ.toMonoidHom.map_isConj hk
    rwa [map_zpow, show ρ.toMonoidHom (markedBoundaryWord g m) = _ from hw] at this

end CiliumDisc

end DefectTQFT.AGS
