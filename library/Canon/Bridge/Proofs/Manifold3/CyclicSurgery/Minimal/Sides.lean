/-
Surfaces of an action on a tree with equal or neighbouring labels on their two sides.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InitialLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion

/-!
# The two sides of a surface of an action on a tree

For the minimality of a slope with cyclic filling, a surface needs a labelling of its complement
by vertices of the tree in which labels just across the surface are equal or neighbours: then
whatever fixes a vertex and all its neighbours fixes the labels on both sides.

The level of the band of an action has this property, and the property stays when a labelling is
changed off a neighbourhood of the surface only.

## Main definitions

* `Manifold3.CyclicSurgery.SidesNear`: labels on the two sides are equal or adjacent.

## Main results

* `Manifold3.CyclicSurgery.exists_level_sidesNear`: the closed surface of an action with a
  labelled boundary.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon Canon.TreePotential

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}

section Definition

variable {act : FundamentalGroup M x₀ → V → V}

/-- Near each point of `S` any two labels of the complement, read along paths that differ by a
short path, are equal or adjacent. -/
def SidesNear (T : SimpleGraph V) {S : Set M} (L : Labelling act Sᶜ) : Prop :=
  ∀ x ∈ S, ∃ O ∈ 𝓝 x, ∀ (y z : M) (hy : y ∈ Sᶜ) (hz : z ∈ Sᶜ)
    (p : Path.Homotopic.Quotient x₀ y) (η : Path y z), (∀ t, η t ∈ O) →
    L.toFun z hz (p.trans (.mk η)) = L.toFun y hy p ∨
      T.Adj (L.toFun y hy p) (L.toFun z hz (p.trans (.mk η)))

/-- The property passes to a surface and a labelling that agree with the old ones off a closed
set missing the new surface. -/
theorem SidesNear.of_agree {T : SimpleGraph V} {S S' : Set M} {L : Labelling act Sᶜ}
    (h : SidesNear T L) (L' : Labelling act S'ᶜ) {K : Set M} (hK : IsClosed K)
    (hS : S' ⊆ S \ K) (hsame : ∀ y, y ∈ S'ᶜ → y ∉ K → y ∈ Sᶜ)
    (hagree : ∀ y (hy' : y ∈ S'ᶜ) (hy : y ∈ Sᶜ), y ∉ K →
      ∀ p, L'.toFun y hy' p = L.toFun y hy p) : SidesNear T L' := by
  intro x hx
  obtain ⟨O, hO, h'⟩ := h x (hS hx).1
  refine ⟨O ∩ Kᶜ, inter_mem hO (hK.isOpen_compl.mem_nhds (hS hx).2), fun y z hy hz p η hη => ?_⟩
  have hyK : y ∉ K := by simpa using (hη 0).2
  have hzK : z ∉ K := by simpa using (hη 1).2
  rw [hagree y hy (hsame y hy hyK) hyK, hagree z hz (hsame z hz hzK) hzK]
  exact h' y z _ _ p η fun t => (hη t).1

end Definition

variable [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}

/-- If an edge has potential strictly inside the unit interval and above its threshold, its end
is the favoured vertex of all edges. -/
theorem isSink_of_potential_mem {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → V}
    {thr : V → V → ℝ} (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {a b : V} (hab : T.Adj a b)
    (hpot : potential T w z a b ∈ Ioo 0 1) (hlt : thr a b < potential T w z a b) :
    IsSink T w z thr b := fun x hx => by
  rcases eq_or_ne x a with rfl | hne
  · exact hlt
  have hb : OnSide T b a b := onSide_self hab.symm
  have hxb : OnSide T b a x := by
    refine onSide_of_adj hT hab.symm hx (fun he => ?_) hb
    rcases Sym2.eq_iff.1 he with ⟨-, he⟩ | ⟨he, -⟩
    exacts [hne he, hab.ne he.symm]
  have hba : OnSide T b x a := by
    refine onSide_of_adj hT hx hab.symm (fun he => ?_) (onSide_self hx)
    rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨-, h⟩
    exacts [hne h.symm, hab.ne h]
  have h2 := potential_away_lt (z := z) hT h0 h1 hab hx ⟨hb, hxb, hba⟩
  rw [potential_symm hT h1 hx]
  have h3 := hthr b x hx
  linarith [hpot.2, h3.1, h3.2]

/-- The labels on the two sides of a level of the band are ends of the band edge. -/
theorem sidesNear_level {ι : Type*} [Fintype ι] [LocallyPathConnectedSpace M]
    (D : BandData T x₀ ι) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      {x ∈ D.band | D.height x = c}ᶜ)
    (hL : ∀ x hx p, IsSink T (fun i => D.weight i x) (D.labels x p) (D.thr c) (L.toFun x hx p)) :
    SidesNear T L := by
  rintro x ⟨⟨p₀, e, he⟩, -⟩
  obtain ⟨O, hO⟩ := D.exists_isSmallNhd x
  set P := O ∩ (fun y => D.pot x p₀ y e) ⁻¹' Ioo 0 1
  refine ⟨P, (hO.isOpen.inter (isOpen_Ioo.preimage (D.continuous_pot x p₀ e))).mem_nhds
    ⟨hO.mem, he.2.2⟩, fun y z hy hz p η hη => ?_⟩
  obtain ⟨g, δ, hδ, rfl⟩ := D.exists_eq_loop_trans hO (η.source ▸ (hη 0).1) p₀ p
  -- along a path from the centre the label is an end of the transported edge
  have key : ∀ w (hw : w ∈ {x ∈ D.band | D.height x = c}ᶜ), w ∈ P → ∀ ζ : Path x w,
      (∀ t, ζ t ∈ O) →
      L.toFun w hw ((g.toPath.trans p₀).trans (.mk ζ)) = g⁻¹ • e.1 ∨
        L.toFun w hw ((g.toPath.trans p₀).trans (.mk ζ)) = g⁻¹ • e.2 := by
    intro w hw hwP ζ hζ
    set q := (g.toPath.trans p₀).trans (Path.Homotopic.Quotient.mk ζ)
    have hadj : T.Adj (g⁻¹ • e.1) (g⁻¹ • e.2) := D.preservesAdj g⁻¹ he.1
    have hpe : D.pot w q w (g⁻¹ • e) = D.pot x p₀ w e :=
      (D.pot_trans hO _ ζ hζ hwP.1 _).trans (D.pot_loop (fun i => hO.weight_mem D hwP.1) g p₀ e)
    have hmem : D.pot w q w (g⁻¹ • e.1, g⁻¹ • e.2) ∈ Ioo (0 : ℝ) 1 := by
      rw [show (g⁻¹ • e.1, g⁻¹ • e.2) = g⁻¹ • e from rfl, hpe]
      exact hwP.2
    have hsink : ∀ a b, T.Adj a b → D.pot w q w (a, b) ∈ Ioo 0 1 →
        D.thr c a b < D.pot w q w (a, b) → L.toFun w hw q = b := fun a b hab hm hlt =>
      isSink_unique D.isTree (fun i => D.weight_nonneg i w) (D.sum_weight w) (D.thr_spec hc)
        (hL w hw q) (isSink_of_potential_mem D.isTree (fun i => D.weight_nonneg i w)
          (D.sum_weight w) (D.thr_spec hc) hab hm hlt)
    rcases lt_or_gt_of_ne (D.pot_ne_thr hc hw q _ _ hadj) with hlt | hlt
    · refine Or.inl (hsink _ _ hadj.symm ?_ ?_)
      · rw [D.pot_symm w q w hadj]
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · rw [D.pot_symm w q w hadj, (D.thr_spec hc _ _ hadj).2]
        linarith
    · exact Or.inr (hsink _ _ hadj hmem hlt)
  have h1 := key y hy (η.source ▸ hη 0) δ hδ
  have h2 := key z hz (η.target ▸ hη 1) (δ.trans η) fun t => by
    rcases Path.trans_range δ η ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
    exacts [hs ▸ hδ s, hs ▸ (hη s).1]
  rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc] at h2
  have hadj : T.Adj (g⁻¹ • e.1) (g⁻¹ • e.2) := D.preservesAdj g⁻¹ he.1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
  exacts [Or.inl rfl, Or.inr hadj, Or.inr hadj.symm, Or.inl rfl]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- An action on a tree without inversions whose boundary is labelled gives a closed smooth
two-sided surface with a labelling of its complement that agrees with the given one on the
boundary and has equal or adjacent labels on the two sides. -/
theorem exists_level_sidesNear [CompactSpace M] [T2Space M] (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) ((𝓡∂ 3).boundary M)) :
    ∃ S : Set M, IsSmoothTwoSidedSurface S ∧ Disjoint S ((𝓡∂ 3).boundary M) ∧
      ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ, SidesNear T L := by
  classical
  obtain ⟨root⟩ := hT.1.nonempty
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  choose B hBo hxB hBpc hBhom hBbd using fun x : M => exists_goodBall x
  choose L hL using fun x : M =>
    exists_labelling_of_simple L₀ root (hBpc x) (hBhom x) (hBbd x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B hBo
    fun x _ => mem_iUnion.2 ⟨x, hxB x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_univ
    (fun i : t => B i) (fun i => hBo i) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨pos, hpos, hposiff⟩ := exists_orientation hinv
  let D : BandData T x₀ t :=
    { dom := fun i => B i
      isOpen_dom := fun i => hBo i
      label := fun i => L i
      weight := fun i => f i
      continuous_weight := fun i => (f i).contMDiff.continuous
      weight_nonneg := fun i x => f.nonneg i x
      sum_weight := fun x => by
        rw [← finsum_eq_sum_of_fintype]
        exact f.sum_eq_one (mem_univ x)
      tsupport_subset := hf
      root := root
      isTree := hT
      preservesAdj := hadj
      pos := pos
      pos_smul := hpos
      pos_iff := hposiff }
  have hdisj : Disjoint D.band ((𝓡∂ 3).boundary M) := disjoint_right.2 fun x hx =>
    D.notMem_band_of_labels_eq fun p => ⟨L₀.toFun x hx p, fun i hi => by
      simp only [BandData.labels, dif_pos (D.mem_dom_of_weight_ne hi)]
      exact hL i x _ hx p⟩
  have hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D.height D.band := fun x hx => by
    obtain ⟨p, e, he⟩ := id hx
    refine ContMDiffAt.contMDiffWithinAt
      (ContMDiffAt.congr_of_eventuallyEq ?_ (D.eventuallyEq_height he))
    exact (contMDiff_finsetSum fun i _ => (f i).contMDiff.mul contMDiff_const).contMDiffAt
  obtain ⟨c, hc, hS⟩ := exists_isSmoothTwoSidedSurface_level D.isOpen_band hh
    (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (D.isClosed_band_preimage isClosed_Icc
      (Icc_subset_Ioo (by norm_num) (by norm_num))).isCompact
  have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨Lv, hLv⟩ := D.exists_vertexLabelling hc'
  exact ⟨_, hS, hdisj.mono_left fun x hx => hx.1, Lv, sidesNear_level D hc' Lv hLv⟩

end Manifold3.CyclicSurgery
