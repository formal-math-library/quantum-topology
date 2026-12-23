import Canon.Lemmas.DefectTQFT.AGS.CiliumDisc
import Canon.Lemmas.DefectTQFT.AGS.PatternGroup
import Canon.Lemmas.DefectTQFT.AGS.PlaquettePlanes
import Canon.Lemmas.DefectTQFT.AGS.StandardModelGroup
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.TopManifold.FiniteHomogeneity

/-!
# The loops of the graph in the surface without a disc

The loops of the standard fat graph generate the fundamental group of the surface without the disc
at the end of the cilium freely.  The thickened graph leaves out finitely many discs of the closed
surface, so its loops generate the fundamental group of the surface without their centres, which is
free; a free group maps onto one of no smaller rank only by an isomorphism.

## Main results

* `DefectTQFT.AGS.bijective_map_of_compl_discs`: the fundamental group of a part of a closed surface
  that leaves out finitely many discs.
* `DefectTQFT.AGS.CiliumDisc.bijective_loopHom`: the loops of the graph are a free basis.
-/

open Set Function Metric Topology FundamentalGroup MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

/-- A homomorphism of free groups onto one of no smaller finite rank is injective, and the ranks
agree. -/
theorem injective_of_surjective_freeGroup {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α ≤ Nat.card β) {f : FreeGroup α →* FreeGroup β} (hf : Surjective f) :
    Injective f ∧ Nat.card α = Nat.card β := by
  classical
  obtain ⟨ι⟩ : Nonempty (α ↪ β) := by
    have := Fintype.ofFinite α
    have := Fintype.ofFinite β
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact Function.Embedding.nonempty_of_card_le h
  let r : FreeGroup β →* FreeGroup α := FreeGroup.lift fun b =>
    if hb : ∃ a, ι a = b then FreeGroup.of hb.choose else 1
  have hr : ∀ a, r (FreeGroup.of (ι a)) = FreeGroup.of a := fun a => by
    have ha : ∃ a', ι a' = ι a := ⟨a, rfl⟩
    simp only [r, FreeGroup.lift_apply_of, dif_pos ha, ι.injective ha.choose_spec]
  have hrs : Surjective r := fun x => by
    refine ⟨FreeGroup.map ι x, ?_⟩
    have : r.comp (FreeGroup.map ι) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun a => by
      simp [hr]
    exact DFunLike.congr_fun this x
  have hi : Injective (r.comp f) := FreeGroup.injective_of_surjective_endomorphism
    (f := r.comp f) (hrs.comp hf)
  have hri : Injective r := fun x y hxy => by
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    exact congrArg f (hi hxy)
  refine ⟨fun x y hxy => hi (congrArg r hxy), Nat.card_congr (Equiv.ofBijective ι
    ⟨ι.injective, fun b => ?_⟩)⟩
  by_contra hb
  have h1 : r (FreeGroup.of b) = r 1 := by
    rw [map_one]
    simp only [r, FreeGroup.lift_apply_of, dif_neg hb]
  exact FreeGroup.of_ne_one b (hri h1)

/-- An open part of a surface that leaves out finitely many disjoint closed discs generates the
fundamental group of the surface without their centres. -/
theorem surjective_map_of_compl_discs {M X V : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] [PathConnectedSpace X] [TopologicalSpace V] {k : ℕ}
    {d : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) → M} (hd : ∀ i, IsOpenEmbedding (d i))
    (hdisj : Pairwise (Disjoint on fun i => range (d i))) {u : C(X, M)} (hu : IsOpenEmbedding u)
    (hur : (range u)ᶜ = ⋃ i, d i '' closedBall 0 1) {ι : V → M} (hι : IsEmbedding ι)
    (hιr : range ι = (range fun i => d i 0)ᶜ) (u' : C(X, V)) (hu' : ∀ x, ι (u' x) = u x) (x : X) :
    Surjective (FundamentalGroup.map u' x) := by
  let D : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) → M := fun i v => d i ((3 / 2 : ℝ) • v)
  have hD : ∀ i, IsOpenEmbedding (D i) := fun i =>
    (hd i).comp (Homeomorph.smulOfNeZero (3 / 2 : ℝ) (by norm_num)).isOpenEmbedding
  have hDd : ∀ i s, D i '' s ⊆ range (d i) := fun i s => by
    rintro _ ⟨v, -, rfl⟩
    exact ⟨_, rfl⟩
  have hball : ∀ i v, d i v ∈ D i '' ball 0 1 ↔ ‖v‖ < 3 / 2 := fun i v => by
    constructor
    · rintro ⟨w, hw, hwv⟩
      rw [← (hd i).injective hwv, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_ball_zero_iff.1 hw]
    · intro hv
      refine ⟨(2 / 3 : ℝ) • v, mem_ball_zero_iff.2 ?_, by simp [D, smul_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
  let K : Set M := (⋃ i, D i '' ball 0 1)ᶜ
  have hK : ∀ z : K, (z : M) ∈ range u := fun z => by
    by_contra hz
    obtain ⟨i, v, hv, hvz⟩ := mem_iUnion.1 (hur.subset hz)
    refine z.2 (mem_iUnion.2 ⟨i, ?_⟩)
    rw [← hvz, hball]
    linarith [mem_closedBall_zero_iff.1 hv]
  let lam : C(K, X) := ⟨fun z => hu.isEmbedding.toHomeomorph.symm ⟨z, hK z⟩,
    hu.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hlam : ∀ z, u (lam z) = z := fun z =>
    congrArg Subtype.val (hu.isEmbedding.toHomeomorph.apply_symm_apply ⟨(z : M), hK z⟩)
  have hval : (fun z => ι ((u'.comp lam) z)) = (Subtype.val : K → M) :=
    funext fun z => (hu' _).trans (hlam z)
  obtain ⟨he, hhe⟩ := Surface.exists_homotopyEquiv_compl_balls hD
    (fun i j hij => (hdisj hij).mono (hDd i _) (hDd j _)) hι
    (hιr.trans (by simp [D])) (u'.comp lam) (hval ▸ IsEmbedding.subtypeVal)
    (by rw [hval, Subtype.range_coe])
  -- a point outside the discs
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  have hw : d 0 w ∈ K := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hball] at hi
      norm_num [w] at hi
    · exact disjoint_left.1 (hdisj hi0) (hDd i _ hi) ⟨w, rfl⟩
  let b : K := ⟨_, hw⟩
  have hb : Surjective (FundamentalGroup.map (u'.comp lam) b) := by
    rw [← hhe]
    intro g
    obtain ⟨γ, rfl⟩ := (mulEquivOfHomotopyEquiv he b).surjective g
    refine ⟨γ, ?_⟩
    induction γ using Quotient.inductionOn with
    | _ γ => rfl
  let p : Path (lam b) x := PathConnectedSpace.somePath _ _
  intro g
  obtain ⟨g', rfl⟩ := (fundamentalGroupMulEquivOfPath (p.map u'.continuous)).surjective g
  obtain ⟨γ, rfl⟩ := hb g'
  refine ⟨fundamentalGroupMulEquivOfPath p (FundamentalGroup.map lam b γ), ?_⟩
  rw [map_fundamentalGroupMulEquivOfPath, ← map_comp_apply]

/-- An open part of a closed surface that leaves out finitely many disjoint closed discs, and has a
free fundamental group on no more loops than the surface without their centres, has the fundamental
group of that surface. -/
theorem bijective_map_of_compl_discs {M X V : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] [PathConnectedSpace X] [TopologicalSpace V] {g k n : ℕ}
    (hM : Surface.IsOfType M g 0 0)
    {d : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) → M} (hd : ∀ i, IsOpenEmbedding (d i))
    (hdisj : Pairwise (Disjoint on fun i => range (d i))) {u : C(X, M)} (hu : IsOpenEmbedding u)
    (hur : (range u)ᶜ = ⋃ i, d i '' closedBall 0 1) {ι : V → M} (hι : IsEmbedding ι)
    (hιr : range ι = (range fun i => d i 0)ᶜ) (u' : C(X, V)) (hu' : ∀ x, ι (u' x) = u x) (x : X)
    (f : FreeGroup (Fin n) ≃* FundamentalGroup X x) (hn : n ≤ 2 * g + k) :
    Bijective (FundamentalGroup.map u' x) ∧ n = 2 * g + k := by
  have hsurj := surjective_map_of_compl_discs hd hdisj hu hur hι hιr u' hu' x
  obtain ⟨ψ, -⟩ := Surface.exists_mulEquiv_freeGroup_punctured hM hι hd
    (fun i j hij => (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)) hιr (u' x)
  have hcard : Nat.card ((Fin g ⊕ Fin g) ⊕ Fin k) = 2 * g + k := by
    simp [two_mul]
  obtain ⟨h1, h2⟩ := injective_of_surjective_freeGroup
    (f := ψ.toMonoidHom.comp ((FundamentalGroup.map u' x).comp f.toMonoidHom))
    (by rw [hcard, Nat.card_fin]; exact hn) (ψ.surjective.comp (hsurj.comp f.surjective))
  refine ⟨⟨fun a b hab => ?_, hsurj⟩, by rw [← hcard, ← h2, Nat.card_fin]⟩
  obtain ⟨a, rfl⟩ := f.surjective a
  obtain ⟨b, rfl⟩ := f.surjective b
  exact congrArg f (h1 (congrArg ψ hab))

/-- A closed disc in a plane can be centred at any point of its interior. -/
theorem exists_recentre {M : Type*} [TopologicalSpace M] {d : EuclideanSpace ℝ (Fin 2) → M}
    (hd : IsOpenEmbedding d) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 1) :
    ∃ d' : EuclideanSpace ℝ (Fin 2) → M, IsOpenEmbedding d' ∧ range d' = range d ∧
      d' '' closedBall 0 1 = d '' closedBall 0 1 ∧ d' 0 = d v := by
  obtain ⟨r, hvr, hr⟩ := exists_between hv
  obtain ⟨H, hH0, hH⟩ := TopManifold.exists_homeomorph_push_of_norm_lt
    (0 : EuclideanSpace ℝ (Fin 2)) hvr
  have hc : H '' (closedBall 0 1)ᶜ = (closedBall 0 1)ᶜ := EqOn.image_eq_self fun z hz =>
    hH z fun h => hz (closedBall_subset_closedBall hr.le h)
  rw [image_compl_eq H.bijective, compl_inj_iff] at hc
  refine ⟨d ∘ H, hd.comp H.isOpenEmbedding, H.surjective.range_comp d, ?_, by simp [hH0]⟩
  rw [image_comp, hc]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}

/-- **The loops of the graph are a free basis** of the fundamental group of the surface without the
disc at the end of the cilium. -/
theorem CiliumDisc.bijective_loopHom (hS : Surface.IsOfType S g 0 m)
    {e : FatGraph (_root_.AGS.graphPattern g m) o} (he : IsCiliumFilled e) (D : CiliumDisc e)
    (c : Path (D.graphMap (basePoint _)) D.rimPoint) : Bijective (D.loopHom c) := by
  obtain ⟨N, j, d, hj, hfin, hcard, hd, hdisj, hcov, hcen, hpl⟩ := exists_plaquette_planes hS e
  obtain ⟨x, hx, hxD⟩ := D.subset_plaquette
  have h0 : D.toFun 0 ∈ connectedComponentIn (range e.toMap)ᶜ x :=
    hxD ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have hxe : x ∉ range e.toMap := fun h => by
    rw [connectedComponentIn_eq_empty (notMem_compl_iff.2 h)] at h0
    exact h0
  obtain ⟨i₀, hi₀⟩ := hpl x hxe
  -- the plaquette at the end of the cilium has no puncture
  have hcl : IsClosed (j '' connectedComponentIn (range e.toMap)ᶜ x) :=
    ((he x hx hxe).image j.continuous).isClosed
  have hin : d i₀ '' closedBall 0 1 ⊆ range j := fun q hq => by
    by_contra hqj
    obtain rfl : q = d i₀ 0 := hcen i₀ ⟨hq, hqj⟩
    have hsub : d i₀ '' (closedBall 0 1 \ {0}) ⊆ j '' connectedComponentIn (range e.toMap)ᶜ x := by
      rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
      rw [hi₀]
      refine ⟨⟨v, hv, rfl⟩, ?_⟩
      by_contra h
      exact hv0 ((hd i₀).injective (hcen i₀ ⟨⟨v, hv, rfl⟩, h⟩))
    have hmem : d i₀ 0 ∈ j '' connectedComponentIn (range e.toMap)ᶜ x := by
      refine hcl.closure_subset_iff.2 hsub (image_closure_subset_closure_image
        (hd i₀).continuous ⟨0, closure_mono ?_ ((dense_compl_singleton
          (0 : EuclideanSpace ℝ (Fin 2))).open_subset_closure_inter isOpen_ball
          (mem_ball_self one_pos)), rfl⟩)
      exact inter_subset_inter_left _ ball_subset_closedBall
    exact hqj (image_subset_range _ _ hmem)
  -- the disc at the end of the cilium
  obtain ⟨v, hv, hvp⟩ : ∃ v, ‖v‖ < 1 ∧ d i₀ v = j (D.toFun 0) := by
    have hO : IsOpen (d i₀ ⁻¹' (j '' (D.toFun '' ball 0 1))) :=
      (hj.isOpenMap _ (D.isOpenEmbedding.isOpenMap _ isOpen_ball)).preimage (hd i₀).continuous
    have hsub : d i₀ ⁻¹' (j '' (D.toFun '' ball 0 1)) ⊆ closedBall 0 1 := by
      intro w hw
      have h1 : d i₀ w ∈ j '' connectedComponentIn (range e.toMap)ᶜ x :=
        image_mono ((image_mono ball_subset_closedBall).trans hxD) hw
      rw [hi₀] at h1
      obtain ⟨w', hw', hww'⟩ := h1.1
      rwa [← (hd i₀).injective hww']
    have h1 : j (D.toFun 0) ∈ j '' connectedComponentIn (range e.toMap)ᶜ x := ⟨_, h0, rfl⟩
    rw [hi₀] at h1
    obtain ⟨v, -, hv⟩ := h1.1
    refine ⟨v, ?_, hv⟩
    have h2 := interior_maximal hsub hO (show v ∈ d i₀ ⁻¹' (j '' (D.toFun '' ball 0 1)) from
      ⟨_, ⟨0, mem_ball_self one_pos, rfl⟩, hv.symm⟩)
    rw [interior_closedBall _ one_ne_zero] at h2
    exact mem_ball_zero_iff.1 h2
  obtain ⟨d₀, hd₀, hr₀, hb₀, hc₀⟩ := exists_recentre (hd i₀) hv
  let d' := Function.update d i₀ d₀
  have hd' : ∀ i, IsOpenEmbedding (d' i) ∧ range (d' i) = range (d i) ∧
      d' i '' closedBall 0 1 = d i '' closedBall 0 1 := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    · simpa [d'] using ⟨hd₀, hr₀, hb₀⟩
    · simpa [d', h] using hd i
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  let u : C(GluingPattern.Carrier.{0} (_root_.AGS.graphPattern g m), Surface.standard g) :=
    j.comp e.toMap
  have hu : IsOpenEmbedding u := hj.comp e.isFatGraphEmbedding.1
  have hur : (range u)ᶜ = ⋃ i, d' i '' closedBall 0 1 :=
    hcov.trans (iUnion_congr fun i => (hd' i).2.2.symm)
  have hoff : ∀ y, u y ∈ (range fun i => d' i 0)ᶜ := by
    rintro y ⟨i, hi⟩
    exact (hur.symm.subset (mem_iUnion.2 ⟨i, 0, mem_closedBall_self zero_le_one, hi⟩)) ⟨y, rfl⟩
  -- the punctures are centres of the other discs
  have hpun : (range j)ᶜ ⊆ (fun i => d i 0) '' {i₀}ᶜ := fun q hq => by
    have h1 : q ∈ (range (j ∘ e.toMap))ᶜ := fun h => hq (range_comp_subset_range _ _ h)
    rw [hcov] at h1
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    refine ⟨i, ?_, (hcen i ⟨hi, hq⟩).symm⟩
    rintro rfl
    exact hq (hin hi)
  have hk : ((fun i => d i 0) '' {i₀}ᶜ).ncard ≤ k := by
    refine (ncard_image_le (toFinite _)).trans_eq ?_
    rw [ncard_compl, ncard_singleton, Nat.card_fin, Nat.add_sub_cancel]
  have hmk : m ≤ k := hcard ▸ (ncard_le_ncard hpun (toFinite _)).trans hk
  -- the group of the graph
  obtain ⟨f⟩ : Nonempty (FreeGroup (Fin (2 * g + m)) ≃* FundamentalGroup
      (GluingPattern.Carrier.{0} (_root_.AGS.graphPattern g m)) (basePoint _)) := by
    obtain ⟨κ, -⟩ := exists_unop (Fin (2 * g + m))
    exact ⟨κ.symm.trans ((MulEquiv.op (MulEquiv.ofBijective _ (bijective_graphClassHom _))).trans
      (MulEquiv.opOp _).symm)⟩
  have := pathConnectedSpace_carrier (_root_.AGS.graphPattern g m)
  have hM : Surface.IsOfType (Surface.standard g) g 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have hdisj' : Pairwise (Disjoint on fun i => range (d' i)) := fun i i' h => by
    simpa only [onFun, (hd' _).2.1] using hdisj h
  have hmk' := (bijective_map_of_compl_discs hM (fun i => (hd' i).1) hdisj' hu hur
    IsEmbedding.subtypeVal Subtype.range_coe ⟨fun y => ⟨u y, hoff y⟩, by fun_prop⟩ (fun _ => rfl)
    (basePoint _) f (by omega)).2
  obtain rfl : m = k := by omega
  have hpun' := eq_of_subset_of_ncard_le hpun (hk.trans hcard.ge) (toFinite _)
  -- the surface without the centre of the disc
  have hoff' : ∀ y, e.toMap y ≠ D.toFun 0 := fun y h =>
    D.toMap_mem y ⟨0, mem_ball_self one_pos, h.symm⟩
  have hrange : range (fun y : ↥({D.toFun 0}ᶜ : Set S) => j y) = (range fun i => d' i 0)ᶜ := by
    have h0' : d' i₀ 0 = j (D.toFun 0) := by simp [d', hc₀, hvp]
    have hne : ∀ i, i ≠ i₀ → d' i 0 = d i 0 := fun i h => by simp [d', h]
    ext q
    constructor
    · rintro ⟨y, rfl⟩ ⟨i, hi⟩
      rcases eq_or_ne i i₀ with rfl | h
      · exact y.2 (hj.injective (hi.symm.trans h0'))
      · exact hpun'.symm.subset ⟨i, h, (hne i h).symm.trans hi⟩ ⟨y, rfl⟩
    · intro hq
      by_cases hqj : q ∈ range j
      · obtain ⟨y, rfl⟩ := hqj
        exact ⟨⟨y, fun h => hq ⟨i₀, h0'.trans (congrArg j h.symm)⟩⟩, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := hpun'.subset hqj
        exact absurd ⟨i, hne i hi⟩ hq
  have hB := (bijective_map_of_compl_discs hM (fun i => (hd' i).1) hdisj' hu hur
    (hj.isEmbedding.comp IsEmbedding.subtypeVal) hrange ⟨fun y => ⟨e.toMap y, hoff' y⟩,
      e.toMap.continuous.subtype_mk _⟩ (fun _ => rfl) (basePoint _) f (by omega)).1
  let ι' : C(D.Compl, ↥({D.toFun 0}ᶜ : Set S)) :=
    ⟨fun y => ⟨y, fun h => y.2 ⟨0, mem_ball_self one_pos, h.symm⟩⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hι := bijective_map_compl_centre D.isOpenEmbedding ⟨_, continuous_subtype_val⟩
    IsEmbedding.subtypeVal Subtype.range_coe ι' (fun _ => rfl) (D.graphMap (basePoint _))
  have hG : Bijective (Concat.map D.graphMap (rfl : D.graphMap (basePoint _) = _)) := by
    have key : ∀ a, Concat.map ι' rfl (Concat.map D.graphMap rfl a) = op (FundamentalGroup.map
        (ι'.comp D.graphMap) (basePoint _) (unop a)) := fun a => by
      induction a using MulOpposite.rec' with | _ a =>
      induction a using Quotient.inductionOn with | _ a =>
      change Concat.map ι' rfl (Concat.map D.graphMap rfl (Concat.mk a)) = _
      rw [map_concat_mk, map_concat_mk]
      rfl
    refine (Bijective.of_comp_iff' hι _).1 ?_
    rw [show _ ∘ _ = _ from funext key]
    exact op_bijective.comp (hB.comp unop_bijective)
  exact (Concat.basepointChange c).bijective.comp (hG.comp (bijective_graphClassHom _))

end DefectTQFT.AGS
