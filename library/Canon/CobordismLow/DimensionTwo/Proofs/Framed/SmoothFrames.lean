import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# Frames of a family of manifolds, made smooth along fibres near a compact set

A continuous family of independent tangent vectors on a fibrewise submanifold moves through such
families to one which, near each point of a compact set, is the restriction of a map smooth along
fibres.  It stays put over a closed set of parameters over which it is already of this kind.  The
move is a finite sequence of convex combinations with smooth tangent extensions of single values.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.IsSmoothableAt`: near a point a map on a set is the
  restriction of a map smooth along fibres.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_smooth_extension`: one extension near a compact set.
* `CobordismLow.DimensionTwo.Framed.exists_frame_smoothing`: the homotopy.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type} [TopologicalSpace P] {S : Set (E × P)}

/-- Near the point the map agrees on the set with a map smooth along fibres. -/
def IsSmoothableAt (w : E × P → F) (S : Set (E × P)) (q : E × P) : Prop :=
  ∃ (W : Set (E × P)) (f : E × P → F),
    IsOpen W ∧ q ∈ W ∧ IsSmoothAlongFibres f W ∧ EqOn w f (W ∩ S)

/-- The points at which a map is smoothable form an open set. -/
theorem isOpen_setOf_isSmoothableAt (w : E × P → F) :
    IsOpen {q | IsSmoothableAt w S q} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨W, f, hW, hq, hf, he⟩ ↦
    ⟨W, fun _ hp ↦ ⟨W, f, hW, hp, hf, he⟩, hW, hq⟩

/-- A function of compact parameters and a point, smooth along fibres, one near a given point and
supported in a given neighbourhood of it. -/
theorem exists_bump [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P] {W : Set (E × P)}
    (hW : IsOpen W) {q : E × P} (hq : q ∈ W) :
    ∃ (b : E × P → ℝ) (N : Set (E × P)), IsSmoothAlongFibres b univ ∧
      (∀ p, b p ∈ Icc (0 : ℝ) 1) ∧ tsupport b ⊆ W ∧ IsOpen N ∧ q ∈ N ∧ EqOn b 1 N := by
  obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := isOpen_prod_iff.1 hW q.1 q.2 hq
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hqU)
  let φ : ContDiffBump q.1 := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨K₂, hK₂, hK₂c, hK₂V⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hqV)
  obtain ⟨K₁, hK₁, hK₁c, hK₁i⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hK₂)
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
    hK₁c (disjoint_compl_left_iff_subset.2 hK₁i)
  refine ⟨fun p ↦ φ p.1 * ψ p.2, Metric.ball q.1 (R / 2) ×ˢ interior K₁,
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ φ x.1 * x.2)
      ((φ.contDiff.comp contDiff_fst).mul contDiff_snd) ψ.continuous _,
    fun p ↦ ⟨mul_nonneg φ.nonneg (hψ p.2).1,
      mul_le_one₀ φ.le_one (hψ p.2).1 (hψ p.2).2⟩, ?_,
    Metric.isOpen_ball.prod isOpen_interior,
    ⟨Metric.mem_ball_self (half_pos hR), mem_interior_iff_mem_nhds.2 hK₁⟩, fun p hp ↦ ?_⟩
  · refine (closure_minimal (fun p hp ↦ ?_) (Metric.isClosed_closedBall.prod hK₂c)).trans
      ((prod_mono hRU hK₂V).trans hUV)
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp (mul_eq_zero_of_left (φ.zero_of_le_dist ?_) _)
      exact (not_le.1 fun h' ↦ h (Metric.mem_closedBall.2 h')).le
    · by_contra h
      exact hp (mul_eq_zero_of_right _ (hψ0 fun h' ↦ h (interior_subset h')))
  · show φ p.1 * ψ p.2 = 1
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1),
      hψ1 (interior_subset hp.2), Pi.one_apply, one_mul]

/-- Smoothing a map with values in convex sets near a compact set, given smooth maps with these
values near each of its points, relative to a closed set of parameters. -/
theorem exists_smoothing [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P] {C : Set (E × P)}
    {w : E × P → F} (hw : ContinuousOn w S) (K : E × P → Set F)
    (hK : ∀ p ∈ S, Convex ℝ (K p)) (hwK : ∀ p ∈ S, w p ∈ K p) {A : Set P} (hA : IsClosed A)
    (hC : IsCompact C) (hgood : ∀ q ∈ C, q.2 ∈ A → IsSmoothableAt w S q)
    (hpatch : ∀ q ∈ C, q.2 ∉ A → ∃ (W : Set (E × P)) (f : E × P → F),
      IsOpen W ∧ q ∈ W ∧ IsSmoothAlongFibres f W ∧ ∀ p ∈ W ∩ S, f p ∈ K p) :
    ∃ w' : E × P → F, ContinuousOn w' S ∧ (∀ p ∈ S, w' p ∈ K p) ∧
      (∀ p, p.2 ∈ A → w' p = w p) ∧ (∀ q, IsSmoothableAt w S q → IsSmoothableAt w' S q) ∧
      ∀ q ∈ C, IsSmoothableAt w' S q := by
  classical
  set C' := C \ {q | IsSmoothableAt w S q}
  have hC' : IsCompact C' := hC.diff (isOpen_setOf_isSmoothableAt w)
  have hloc : ∀ q : C', ∃ (b : E × P → ℝ) (N W : Set (E × P)) (f : E × P → F),
      IsSmoothAlongFibres b univ ∧ (∀ p, b p ∈ Icc (0 : ℝ) 1) ∧ tsupport b ⊆ W ∧
      IsOpen N ∧ q.1 ∈ N ∧ EqOn b 1 N ∧ IsOpen W ∧ IsSmoothAlongFibres f W ∧
      (∀ p ∈ W ∩ S, f p ∈ K p) ∧ ∀ p ∈ W, p.2 ∉ A := by
    rintro ⟨q, hqC, hq⟩
    have hqA : q.2 ∉ A := fun h ↦ hq (hgood q hqC h)
    obtain ⟨W, f, hW, hqW, hf, hfK⟩ := hpatch q hqC hqA
    have hW' : IsOpen (W ∩ Prod.snd ⁻¹' Aᶜ) := hW.inter (hA.isOpen_compl.preimage continuous_snd)
    obtain ⟨b, N, hb, hb01, hbW, hN, hqN, hbN⟩ := exists_bump hW' ⟨hqW, hqA⟩
    exact ⟨b, N, _, f, hb, hb01, hbW, hN, hqN, hbN, hW', hf.mono inter_subset_left,
      fun p hp ↦ hfK p ⟨hp.1.1, hp.2⟩, fun p hp ↦ hp.2⟩
  choose b N W f hb hb01 hbW hN hqN hbN hW hf hfK hWA using hloc
  obtain ⟨t, ht⟩ := hC'.elim_finite_subcover N hN fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqN _⟩
  suffices H : ∀ s : Finset C', ∃ w' : E × P → F, ContinuousOn w' S ∧ (∀ p ∈ S, w' p ∈ K p) ∧
      (∀ p, p.2 ∈ A → w' p = w p) ∧ (∀ q, IsSmoothableAt w S q → IsSmoothableAt w' S q) ∧
      ∀ i ∈ s, ∀ q ∈ N i ∩ W i, IsSmoothableAt w' S q by
    obtain ⟨w', h₁, h₂, h₃, h₄, h₅⟩ := H t
    refine ⟨w', h₁, h₂, h₃, h₄, fun q hq ↦ ?_⟩
    by_cases hs : IsSmoothableAt w S q
    · exact h₄ q hs
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (ht ⟨hq, hs⟩)
    exact h₅ i hi q ⟨hqi, hbW i (subset_tsupport _ (show b i q ≠ 0 by simp [hbN i hqi]))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨w, hw, hwK, fun _ _ ↦ rfl, fun _ h ↦ h, by simp⟩
  | insert i s _ ih =>
    obtain ⟨w', h₁, h₂, h₃, h₄, h₅⟩ := ih
    let v : E × P → F := fun p ↦ (1 - b i p) • w' p + b i p • f i p
    have hoff : ∀ p ∉ tsupport (b i), v p = w' p := fun p hp ↦ by
      simp [v, image_eq_zero_of_notMem_tsupport hp]
    have hkeep : ∀ q, IsSmoothableAt w' S q → IsSmoothableAt v S q := by
      rintro q ⟨U, g, hU, hqU, hg, he⟩
      by_cases hqs : q ∈ tsupport (b i)
      · refine ⟨U ∩ W i, fun p ↦ (1 - b i p) • g p + b i p • f i p, hU.inter (hW i),
          ⟨hqU, hbW i hqs⟩, ?_, fun p hp ↦ ?_⟩
        · have hUW := hU.inter (hW i)
          exact (HigherBord.isSmoothAlongFibres_smul hUW
            (IsSmoothAlongFibres.comp_contDiff (g := fun x : ℝ ↦ 1 - x)
              (contDiff_const.sub contDiff_id) ((hb i).mono (subset_univ _)) hUW)
            (hg.mono inter_subset_left)).add (HigherBord.isSmoothAlongFibres_smul hUW
              ((hb i).mono (subset_univ _)) ((hf i).mono inter_subset_right))
        · simp only [v, he ⟨hp.1.1, hp.2⟩]
      · exact ⟨U ∩ (tsupport (b i))ᶜ, g, hU.inter (isClosed_tsupport _).isOpen_compl, ⟨hqU, hqs⟩,
          hg.mono inter_subset_left,
          fun p hp ↦ (hoff p hp.1.2).trans (he ⟨hp.1.1, hp.2⟩)⟩
    refine ⟨v, fun q hq ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun q h ↦ hkeep q (h₄ q h), ?_⟩
    · by_cases hqs : q ∈ tsupport (b i)
      · have hqW := hbW i hqs
        have hbc : ContinuousWithinAt (b i) S q :=
          ((hb i).continuousOn.continuousAt univ_mem).continuousWithinAt
        exact ((continuousWithinAt_const.sub hbc).smul (h₁ q hq)).add (hbc.smul
          ((hf i).continuousOn.continuousAt ((hW i).mem_nhds hqW)).continuousWithinAt)
      · exact (h₁ q hq).congr_of_eventuallyEq (eventually_of_mem (mem_nhdsWithin_of_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hqs)) hoff) (hoff q hqs)
    · by_cases hps : p ∈ tsupport (b i)
      · exact hK p hp (h₂ p hp) (hfK i p ⟨hbW i hps, hp⟩) (sub_nonneg.2 (hb01 i p).2)
          (hb01 i p).1 (by ring)
      · exact hoff p hps ▸ h₂ p hp
    · exact (hoff p fun h ↦ hWA i p (hbW i h) hp).trans (h₃ p hp)
    · intro j hj q hq
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact ⟨N j ∩ W j, f j, (hN j).inter (hW j), hq, (hf j).mono inter_subset_right,
          fun p hp ↦ by simp [v, hbN j hp.1.1]⟩
      · exact hkeep q (h₅ j hj q hq)

/-- Near a compact set at whose points a map is smoothable, it is the restriction of one map
smooth along fibres: the local ones are averaged. -/
theorem exists_smooth_extension [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P]
    {C : Set (E × P)} (hC : IsCompact C) {w : E × P → F}
    (h : ∀ q ∈ C, IsSmoothableAt w S q) :
    ∃ (W : Set (E × P)) (f : E × P → F),
      IsOpen W ∧ C ⊆ W ∧ IsSmoothAlongFibres f W ∧ EqOn w f (W ∩ S) := by
  classical
  choose U g hU hqU hg he using h
  have hb : ∀ q : C, ∃ (b : E × P → ℝ) (N : Set (E × P)), IsSmoothAlongFibres b univ ∧
      (∀ p, b p ∈ Icc (0 : ℝ) 1) ∧ tsupport b ⊆ U q.1 q.2 ∧ IsOpen N ∧ q.1 ∈ N ∧ EqOn b 1 N :=
    fun q ↦ exists_bump (hU q.1 q.2) (hqU q.1 q.2)
  choose b N hb hb01 hbU hN hqN hbN using hb
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover N hN fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqN _⟩
  let total : E × P → ℝ := fun p ↦ ∑ i ∈ t, b i p
  have htotal : IsSmoothAlongFibres total univ :=
    HigherBord.isSmoothAlongFibres_sum (g := b) t fun i _ ↦ hb i
  have hW : IsOpen {p | 0 < total p} :=
    isOpen_lt continuous_const (continuousOn_univ.1 htotal.continuousOn)
  refine ⟨{p | 0 < total p}, fun p ↦ (total p)⁻¹ • ∑ i ∈ t, b i p • g i.1 i.2 p, hW,
    fun q hq ↦ ?_, ?_, fun p hp ↦ ?_⟩
  · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (ht hq)
    exact zero_lt_one.trans_le ((hbN i hqi).symm.le.trans
      (Finset.single_le_sum (f := fun i ↦ b i q) (fun j _ ↦ (hb01 j q).1) hi))
  · refine HigherBord.isSmoothAlongFibres_smul hW
      ((IsSmoothAlongFibres.of_contDiffOn_fst (P := P) isOpen_compl_singleton
        (contDiffOn_inv ℝ) (W := {x : ℝ × P | x.1 ≠ 0}) fun _ hx ↦ hx).comp
          (htotal.mono (subset_univ _)) hW (isOpen_ne_fun continuous_fst continuous_const)
          fun p hp ↦ ne_of_gt hp) (HigherBord.isSmoothAlongFibres_sum t fun i _ ↦ ?_)
    refine IsSmoothAlongFibres.of_local fun p _ ↦ ?_
    by_cases hp : p ∈ tsupport (b i)
    · exact ⟨U i.1 i.2, hU _ _, hbU i hp, HigherBord.isSmoothAlongFibres_smul (hU _ _)
        ((hb i).mono (subset_univ _)) (hg _ _)⟩
    · exact ⟨(tsupport (b i))ᶜ, (isClosed_tsupport _).isOpen_compl, hp,
        (HigherBord.isSmoothAlongFibres_const (0 : F)).congr
          (isClosed_tsupport _).isOpen_compl fun y hy ↦ by
            simp [image_eq_zero_of_notMem_tsupport hy]⟩
  · have hsum : ∑ i ∈ t, b i p • g i.1 i.2 p = total p • w p := by
      simp only [total, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : p ∈ tsupport (b i)
      · rw [he i.1 i.2 ⟨hbU i hi, hp.2⟩]
      · simp [image_eq_zero_of_notMem_tsupport hi]
    show w p = (total p)⁻¹ • ∑ i ∈ t, b i p • g i.1 i.2 p
    rw [hsum, inv_smul_smul₀ (ne_of_gt hp.1)]

variable [FiniteDimensional ℝ E] {d r : ℕ}

/-- Tangent vectors at a point of a fibrewise submanifold extend near it to tangent vectors which
are smooth along fibres. -/
theorem exists_tangent_extension (hS : IsFibrewiseSubmanifold d S) {q : E × P} (hq : q ∈ S)
    (c : Fin r → E)
    (hc : ∀ i, c i ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) :
    ∃ (W : Set (E × P)) (f : E × P → Fin r → E), IsOpen W ∧ q ∈ W ∧ IsSmoothAlongFibres f W ∧
      f q = c ∧
      ∀ p ∈ W ∩ S, ∀ i, f p i ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) := by
  obtain ⟨Φ, L, hΦ, -, hsnd, hs, hs', hmem⟩ := hS q hq
  set B := fibreDeriv (fun z : E × P ↦ (Φ.symm z).1)
  have htan : ∀ p ∈ Φ.source ∩ S, Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) =
      L.map (B (Φ p)).toLinearMap := fun p hp ↦
    (span_tangentConeAt_eq_map hp.2 hp.1 hsnd hs hs' hmem).1
  choose y hy hyc using fun i ↦ Submodule.mem_map.1 ((htan q ⟨hΦ, hq⟩).le (hc i))
  refine ⟨Φ.source, fun p i ↦ B (Φ p) (y i), Φ.open_source, hΦ, ?_, funext hyc,
    fun p hp i ↦ (htan p hp).ge ⟨y i, hy i, rfl⟩⟩
  have hpair : ∀ p ∈ Φ.source, ((Φ p).1, p.2) = Φ p := fun p hp ↦
    Prod.ext rfl (hsnd p hp).symm
  have h : IsSmoothAlongFibres (fun p ↦ B ((Φ p).1, p.2)) Φ.source :=
    IsSmoothAlongFibres.comp (hs'.fibreDeriv Φ.open_target) hs Φ.open_source Φ.open_target
      fun p hp ↦ by
        show ((Φ p).1, p.2) ∈ Φ.target
        rw [hpair p hp]
        exact Φ.map_source hp
  exact (h.comp_left (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ E (y i))).congr
    Φ.open_source fun p hp ↦ funext fun i ↦ by simp [hpair p hp]

/-- **Frames become smooth along fibres.** A continuous family of independent tangent vectors on a
fibrewise submanifold over compact parameters moves through such families, within a given
tolerance and fixed over a closed set of parameters over which it is smoothable at the given
points, to a family smoothable at every point of a given compact set and wherever the first one
is. -/
theorem exists_frame_smoothing [T2Space P] [CompactSpace P] [NeZero r]
    (hS : IsFibrewiseSubmanifold d S) {w : E × P → Fin r → E} (hw : ContinuousOn w S)
    (htan : ∀ p ∈ S, ∀ i, w p i ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1))
    (hind : ∀ p ∈ S, LinearIndependent ℝ (w p)) {A : Set P} (hA : IsClosed A) {C : Set (E × P)}
    (hC : IsCompact C) (hCS : C ⊆ S) (hgood : ∀ q ∈ C, q.2 ∈ A → IsSmoothableAt w S q)
    {ε : E × P → ℝ} (hε : ContinuousOn ε S) (hεpos : ∀ p ∈ S, 0 < ε p) :
    ∃ G : ℝ → E × P → Fin r → E,
      ContinuousOn (fun x : ℝ × E × P ↦ G x.1 x.2) (univ ×ˢ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, LinearIndependent ℝ (G t p) ∧ dist (G t p) (w p) < ε p ∧
        ∀ i, G t p i ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)) ∧
      (∀ p, G 0 p = w p) ∧ (∀ t p, p.2 ∈ A → G t p = w p) ∧
      (∀ q, IsSmoothableAt w S q → IsSmoothableAt (G 1) S q) ∧
      ∀ q ∈ C, IsSmoothableAt (G 1) S q := by
  let dep : Set (Fin r → E) := {c | ¬ LinearIndependent ℝ c}
  have hdep : IsClosed dep := isOpen_setOfPred_linearIndependent.isClosed_compl
  have hne : dep.Nonempty := ⟨0, fun h ↦ h.ne_zero 0 rfl⟩
  let K : E × P → Set (Fin r → E) := fun p ↦
    ((Submodule.pi univ fun _ ↦ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) :
      Submodule ℝ (Fin r → E)) : Set (Fin r → E)) ∩
        Metric.ball (w p) (min (ε p) (Metric.infDist (w p) dep))
  have hpos : ∀ p ∈ S, 0 < min (ε p) (Metric.infDist (w p) dep) := fun p hp ↦
    lt_min (hεpos p hp) ((hdep.notMem_iff_infDist_pos hne).1 fun h ↦ h (hind p hp))
  have hK : ∀ p, Convex ℝ (K p) := fun p ↦
    (Submodule.convex _).inter (convex_ball _ _)
  have hwK : ∀ p ∈ S, w p ∈ K p := fun p hp ↦
    ⟨fun i _ ↦ htan p hp i, Metric.mem_ball_self (hpos p hp)⟩
  obtain ⟨w', hw', hw'K, hw'A, hkeep, hgood'⟩ := exists_smoothing hw K (fun p _ ↦ hK p) hwK hA hC
    hgood fun q hq _ ↦ by
      obtain ⟨W, f, hW, hqW, hf, hfq, hfT⟩ := exists_tangent_extension hS (hCS hq) (w q)
        (htan q (hCS hq))
      have hlt : ∀ᶠ p in 𝓝[S] q, dist (f p) (w p) < min (ε p) (Metric.infDist (w p) dep) := by
        have hwq := hw q (hCS hq)
        refine (((hf.continuousOn.continuousAt (hW.mem_nhds hqW)).continuousWithinAt).dist
          hwq).eventually_lt ((hε q (hCS hq)).min
            ((Metric.continuous_infDist_pt dep).continuousAt.comp_continuousWithinAt hwq)) ?_
        simpa [hfq] using hpos q (hCS hq)
      obtain ⟨U, hU, hqU, hUS⟩ := mem_nhdsWithin.1 hlt
      exact ⟨W ∩ U, f, hW.inter hU, ⟨hqW, hqU⟩, hf.mono inter_subset_left,
        fun p hp ↦ ⟨fun i _ ↦ hfT p ⟨hp.1.1, hp.2⟩ i, hUS ⟨hp.1.2, hp.2⟩⟩⟩
  refine ⟨fun t p ↦ (1 - t) • w p + t • w' p, ?_, fun t ht p hp ↦ ?_, fun p ↦ by simp,
    fun t p hp ↦ by simp [hw'A p hp, ← add_smul], fun q hq ↦ by simpa using hkeep q hq,
    fun q hq ↦ by simpa using hgood' q hq⟩
  · have hsnd : ∀ g : E × P → Fin r → E, ContinuousOn g S →
        ContinuousOn (fun x : ℝ × E × P ↦ g x.2) (univ ×ˢ S) :=
      fun g hg ↦ hg.comp continuous_snd.continuousOn fun _ hx ↦ hx.2
    show ContinuousOn (fun x : ℝ × E × P ↦ (1 - x.1) • w x.2 + x.1 • w' x.2) _
    have hc : ContinuousOn (fun x : ℝ × E × P ↦ x.1) (univ ×ˢ S) := continuous_fst.continuousOn
    have h₀ : ContinuousOn (fun x : ℝ × E × P ↦ (1 - x.1) • w x.2) (univ ×ˢ S) :=
      ContinuousOn.smul (continuousOn_const.sub hc) (hsnd w hw)
    have h₁ : ContinuousOn (fun x : ℝ × E × P ↦ x.1 • w' x.2) (univ ×ˢ S) :=
      ContinuousOn.smul hc (hsnd w' hw')
    exact ContinuousOn.fun_add h₀ h₁
  · have h : (1 - t) • w p + t • w' p ∈ K p :=
      (hK p).segment_subset (hwK p hp) (hw'K p hp)
        ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
    exact ⟨by_contra fun hn ↦ Metric.notMem_of_dist_lt_infDist
        ((Metric.mem_ball'.1 h.2).trans_le (min_le_right _ _)) hn,
      (Metric.mem_ball.1 h.2).trans_le (min_le_left _ _), fun i ↦ h.1 i (mem_univ i)⟩

end CobordismLow.DimensionTwo.Framed
