/-
Discs on the sockets of one kind of a first stage over a covering.
-/
import Canon.Lemmas.DiscEmbedding.Grope.DiscUnion
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleStage
import Canon.Lemmas.DiscEmbedding.Grope.StageStep
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Grope.StoreySurfaces
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.Avoid
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.DualSource
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.PairTube.SocketSign
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RootDisc
import Canon.Lemmas.DiscEmbedding.Tower.SocketDuals
import Canon.Lemmas.DiscEmbedding.Tower.SurfaceSheets

/-!
# Discs on the sockets of a first stage

Let the interior less a first stage and what it stands on have simply connected preimage in a
covering into which the sockets lift.  Then on the sockets of one kind, off a negligible set
built on the other kind, discs with collars turned in bands can be built one after another, each
made negligible before the next: meridian discs avoid what is built, as this has dual tori.  The
discs are negligible together and have dual tori.

## Main results

* `DiscEmbedding.DualTori.hasMeridianDiscs_diff_support`: meridian discs avoid negligible discs
  with dual tori.
* `DiscEmbedding.PairedDiscs.exists_socketDiscs`: the discs.
-/

open Set Metric Function Filter Complex Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [SecondCountableTopology M]

/-- **Meridian discs avoid negligible discs with dual tori.** -/
theorem DualTori.hasMeridianDiscs_diff_support (hdim : finrank ℝ EM = 4)
    (o : Manifold.Orientation J M) {κ : Type*} [Finite κ] {X : Set M} {D : PlumbedDiscs J M κ}
    (DT : DualTori J X D) (hXc : IsClosed X) (hX : D.AttachedTo X)
    (hneg : IsNegligible (J.interior M \ X) D.support) {C : ℂ × ℂ → M} {z : ℂ}
    (hC : ContinuousAt C (z, 0)) (hoff : C (z, 0) ∉ D.support)
    (hmer : HasMeridianDiscs J (J.interior M \ X) C z) :
    HasMeridianDiscs J (J.interior M \ (X ∪ D.support)) C z := by
  rw [← Set.sdiff_sdiff]
  have hO : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hT : ∀ i p, DT.torus i p ∈ J.interior M \ X := fun i p =>
    ⟨(DT.isTube i).mem_interior p, DT.notMem i p⟩
  have h1 : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (mem_insert _ _)
  have hI : I ∈ gaussLattice := AddSubgroup.subset_closure (mem_insert_of_mem _ rfl)
  have hlat : ∀ {a : ℂ}, a ∈ gaussLattice → a.re ≠ 1 / 2 ∧ a.im ≠ 1 / 2 := fun {a} ha => by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 ha
    have key : ∀ l : ℤ, (l : ℝ) ≠ 1 / 2 := fun l h => by
      rcases le_or_gt l 0 with h' | h'
      · have : (l : ℝ) ≤ 0 := by exact_mod_cast h'
        linarith
      · have : (1 : ℝ) ≤ l := by exact_mod_cast h'
        linarith
    exact ⟨by rw [hm]; exact key m, by rw [hn]; exact key n⟩
  have hnull : ∀ i, ∀ w : ℂ, w.re < 0 →
      IsNullIn ((J.interior M \ X) \ D.support) (DT.torus i) (I / 2) 1 w ∧
        IsNullIn ((J.interior M \ X) \ D.support) (DT.torus i) (1 / 2) I w := fun i w hw =>
    ⟨(IsNullIn.translate (DT.isTube i) (hT i) (DT.null_fst i) h1 (I / 2) w).of_isNegligible hneg
        fun s hm => (hlat (DT.mem_support i _ w hw.le hm)).2 (by simp),
      (IsNullIn.translate (DT.isTube i) (hT i) (DT.null_snd i) hI (1 / 2) w).of_isNegligible hneg
        fun s hm => (hlat (DT.mem_support i _ w hw.le hm)).1 (by simp)⟩
  -- small meridian circles miss the discs
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ y : ℂ, ‖y‖ = 1 →
      meridianGerm C z c (y, 0) ∉ D.support := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
      (hC.preimage_mem_nhds (D.isClosed_support.isOpen_compl.mem_nhds hoff))
    filter_upwards [Ioo_mem_nhdsGT hρ] with c hc y hy
    refine hball ?_
    simpa [meridianGerm, Prod.dist_eq, norm_smul, hy, abs_of_pos hc.1, hρ] using hc.2
  filter_upwards [hmer, hsmall] with c ⟨d, hd⟩ hc
  exact hd.exists_avoid hdim hO
    (fun i x hx h => h.2 ((hX i x (mem_closedBall_zero_iff.2 hx.le)).2 hx))
    (fun i x hx => ⟨D.mem_interior i _ ⟨mem_ball_zero_iff.2 (by linarith),
      mem_ball_self D.radius_pos⟩, fun h =>
        hx.ne ((hX i x (mem_closedBall_zero_iff.2 hx.le)).1 h)⟩)
    hc fun i => DT.exists_hasMeridianDiscs hdim o i hO subset_rfl (N := 0) (fun z w _ => hT i _)
      fun w hw => hnull i w hw

namespace PairedDiscs

variable {ι : Type*} [Finite ι] {P : PairedDiscs J M ι}
  {E : Type*} [TopologicalSpace E] {p : E → M} {X : Set M} {ε δ : ℝ}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  (hdim : finrank ℝ EM = 4) (hP : P.PreservesOrientation ν o) (hXc : IsClosed X)
  (hX : P.AttachedTo X) (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
  (hδr : δ ≤ P.radius) (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X)
  (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
    ∀ q, P.socket ε δ s k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0)
  (hp : IsCoveringMap p)
  (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ ⋃ j, P.stage ε j))))
  (hlift : ∀ k s, ∃ L : ℂ × ℂ → E, Continuous L ∧ (∀ z w, L (z + 1, w) = L (z, w)) ∧
    ∀ q, p (L q) = P.socket ε δ s k q)

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [SecondCountableTopology M] in
include hXc hε hεr in
/-- The stages with what they stand on form a closed set. -/
theorem isClosed_union_stages : IsClosed (X ∪ ⋃ j, P.stage ε j) :=
  hXc.union (isClosed_iUnion_of_finite fun j =>
    (P.isCompact_stage hε (by linarith) j).isClosed)

omit [IsManifold J 1 M] [SecondCountableTopology M] in
include hdim hXc hε hεr hp hs in
/-- A negligible closed set covered by surfaces keeps the preimage simply connected. -/
theorem isSimplyConnected_preimage_of_isNegligible {A : Set M} (hAc : IsClosed A)
    (hAs : IsSurfaceCovered J A)
    (hAneg : IsNegligible (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) A) :
    IsSimplyConnected (p ⁻¹' (J.interior M \ ((X ∪ ⋃ j, P.stage ε j) ∪ A))) := by
  rw [← Set.sdiff_sdiff]
  exact isSimplyConnected_preimage_diff_of_isSurfaceCovered hp (by omega)
    ((J.isOpen_interior (n := ∞) (by simp)).sdiff (isClosed_union_stages hXc hε hεr))
    sdiff_subset hs hAc hAs hAneg

omit [IsManifold J 1 M] [SecondCountableTopology M] in
include hdim hXc hX hε hεr hδ hδr htube hsock hp hs hlift in
/-- **Dual tori of discs on sockets of one kind.** -/
theorem exists_dualTori_socket (s : Bool) {A : Set M} (hAc : IsClosed A)
    (hAs : IsSurfaceCovered J A)
    (hAneg : IsNegligible (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) A)
    {κ : Type*} [Finite κ] {f : κ → {k // k ∈ P.couples}} (hf : Injective f)
    (hA : A ∩ (X ∪ ⋃ j, P.stage ε j) ⊆
      (⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ (!s) k ((x : ℂ), 0)) ∪
        ⋃ k ∈ (range f)ᶜ, range fun x : ℝ => P.socket ε δ s k ((x : ℂ), 0))
    (j : κ → ℤ) {D : PlumbedDiscs J M κ} (hD : D.AttachedTo ((X ∪ ⋃ j, P.stage ε j) ∪ A))
    (hcol : ∀ i, D.HasCollar i (P.turnedSocket ε δ (j i) s (f i))) :
    Nonempty (DualTori J ((X ∪ ⋃ j, P.stage ε j) ∪ A) D) := by
  have hs' := isSimplyConnected_preimage_of_isNegligible hdim hXc hε hεr hp hs hAc hAs hAneg
  cases s
  · exact P.exists_dualTori_socket_false hp.continuous hε hεr hXc hAc hf j hA htube hδ hδr hsock
      hs' (fun k => hlift k true) hD hcol
  · exact P.exists_dualTori_socket_true hp.continuous hε hεr hXc hAc hX hf j hA htube hδ hδr hsock
      hs' (fun k => hlift k false) hD hcol

omit [IsManifold J 1 M] [SecondCountableTopology M] [Finite ι] in
include hXc hX hε hεr hδ hδr htube hsock in
/-- Dual discs at the sockets give meridian discs. -/
theorem exists_hasMeridianDiscs_socket
    (hdual : ∀ k s, ∃ r > (0 : ℝ), ∀ z : ℂ, |z.im| < r →
      HasDualDiscs J (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) (P.socket ε δ s k) z)
    (k : {k // k ∈ P.couples}) (s : Bool) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, |z.im| < r →
      HasMeridianDiscs J (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) (P.socket ε δ s k) z := by
  obtain ⟨r, hr, hd⟩ := hdual k s
  obtain ⟨r', hr', hflat⟩ := exists_flat_union (fun _ : Unit => (hsock k s).1) hXc
    (fun _ q => (hsock k s).2 q) fun _ a => P.socket_line_notMem hX htube hε hεr hδ hδr s k a
  refine ⟨min r r', lt_min hr hr', fun z hz => ?_⟩
  have hev : ∀ᶠ q in 𝓝 (z, (0 : ℂ)), P.socket ε δ s k q ∈ X ∪ ⋃ j, P.stage ε j ↔ q.2 = 0 := by
    filter_upwards [((continuous_abs.comp (continuous_im.comp continuous_fst)).tendsto'
        (z, (0 : ℂ)) |z.im| rfl).eventually_lt_const (hz.trans_le (min_le_right _ _)),
      (continuous_snd.norm.tendsto' (z, (0 : ℂ)) 0 (by simp)).eventually_lt_const hr']
      with q hq1 hq2
    exact hflat () q.1 q.2 hq1 hq2
  obtain ⟨U, hU, hzU⟩ := DiscEmbedding.exists_sheetChart (X := ∅)
    ((hsock k s).1.isLocalDiffeomorphAt _) ((hsock k s).1.mem_interior _) isClosed_empty
    (notMem_empty _) hev
  exact (hd z (hz.trans_le (min_le_left _ _))).hasMeridianDiscs (by simpa using hU) hzU

variable [LocallyPathConnectedSpace M]
  (hsurj : Surjective p) {s : Bool} {A : Set M} (hAc : IsClosed A) (hAs : IsSurfaceCovered J A)
  (hAneg : IsNegligible (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) A)
  (hA : A ∩ (X ∪ ⋃ j, P.stage ε j) ⊆
    ⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ (!s) k ((x : ℂ), 0))
  (hside : ∀ k, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → P.socket ε δ s k (z, w) ∈ A →
    w.re ≤ 0 ∧ ∃ n : ℤ, z.re = (if s then 1 / 2 else 0) + n)
  (hmer : ∀ k, ∃ r > (0 : ℝ), ∀ z : ℂ, |z.im| < r → z.re = (if s then 1 / 2 else 0) + 1 / 2 →
    HasMeridianDiscs J (J.interior M \ ((X ∪ ⋃ j, P.stage ε j) ∪ A)) (P.socket ε δ s k) z)

include hdim hP hXc hX hε hεr hδ hδr htube hsock hp hs hlift hsurj hAc hAs hAneg hA hside hmer in
/-- **Discs on the sockets of one kind**, negligible together and with dual tori. -/
theorem exists_socketDiscs :
    ∃ (j : {k // k ∈ P.couples} → ℤ) (D : PlumbedDiscs J M {k // k ∈ P.couples}),
      D.AttachedTo ((X ∪ ⋃ j, P.stage ε j) ∪ A) ∧
      (∀ k, D.HasCollar k (P.turnedSocket ε δ (j k) s k)) ∧ D.PreservesOrientation ν o ∧
      (∀ pq ∈ D.pairs, pq.1.1 = pq.2.1) ∧
      IsNegligible ((J.interior M \ (X ∪ ⋃ j, P.stage ε j)) \ A) D.support ∧
      Nonempty (DualTori J ((X ∪ ⋃ j, P.stage ε j) ∪ A) D) := by
  classical
  set B₀ := X ∪ ⋃ j, P.stage ε j with hB₀
  set W := J.interior M \ B₀ with hW_def
  set c : ℝ := if s then 1 / 2 else 0 with hc_def
  have hB₀c : IsClosed B₀ := isClosed_union_stages hXc hε hεr
  have hc : ∀ j, bandPhase j c = 1 := fun j => by
    cases s
    · exact bandPhase_eq_one_of_abs_le j (by simp [hc_def])
    · simpa [hc_def] using bandPhase_middle j (t := 0) (by simp)
  have hline : ∀ k (x : ℝ), P.socket ε δ s k ((x : ℂ), 0) ∈ B₀ := fun k x =>
    Or.inr (((hsock k s).2 _).2 rfl)
  have hlines : ∀ {k k' : {k // k ∈ P.couples}} {y : M},
      y ∈ (range fun x : ℝ => P.socket ε δ s k ((x : ℂ), 0)) →
      y ∈ (range fun x : ℝ => P.socket ε δ s k' ((x : ℂ), 0)) → k = k' := by
    rintro k k' _ ⟨x, rfl⟩ ⟨x', hx'⟩
    cases s
    · simp [socket_false] at hx'
      exact (Subtype.ext (P.eq_of_longitude_longitude hε hεr k'.2 k.2 hx')).symm
    · simp [socket_true] at hx'
      exact (Subtype.ext (P.eq_of_meridian_meridian hε (by linarith) k'.2 k.2 hδ hδr hx')).symm
  suffices key : ∀ F : Finset {k // k ∈ P.couples}, ∃ (j : {k // k ∈ P.couples} → ℤ)
      (D : F → PlumbedDiscs J M Unit),
      (∀ k, (D k).AttachedTo (B₀ ∪ A) ∧ (D k).HasCollar () (P.turnedSocket ε δ (j k) s k)) ∧
      (Pairwise fun k l => Disjoint (D k).support (D l).support) ∧
      IsNegligible (W \ A) (⋃ k, (D k).support) by
    have := Fintype.ofFinite {k // k ∈ P.couples}
    obtain ⟨j, D, hD, hd, hneg⟩ := key Finset.univ
    have hd' : Pairwise fun k l : {k // k ∈ P.couples} =>
        Disjoint (D ⟨k, Finset.mem_univ k⟩).support (D ⟨l, Finset.mem_univ l⟩).support :=
      fun k l hkl => hd fun h => hkl (congrArg Subtype.val h)
    obtain ⟨G, hG, -, hGs, -⟩ := PlumbedDiscs.exists_iUnion
      (fun k : {k // k ∈ P.couples} => D ⟨k, Finset.mem_univ k⟩) hd'
    have hs' : G.support = ⋃ k, (D k).support := hGs.trans <| subset_antisymm
      (iUnion_subset fun k => subset_iUnion (fun k => (D k).support) _)
      (iUnion_subset fun k => subset_iUnion_of_subset k.1 subset_rfl)
    have hGX : G.AttachedTo (B₀ ∪ A) := fun k x hx => by
      rw [hG]
      exact (hD _).1 () x hx
    have hGC : ∀ k, G.HasCollar k (P.turnedSocket ε δ (j k) s k) := fun k => by
      obtain ⟨η, hη, h⟩ := (hD ⟨k, Finset.mem_univ k⟩).2
      exact ⟨η, hη, fun a b v h1 h2 => by rw [hG]; exact h a b v h1 h2⟩
    refine ⟨j, G, hGX, hGC, preservesOrientation_of_turnedSocket hdim hP hε (by linarith) hδ hδr
      (f := id) (fun k => (hsock k s).1) hGC, fun pq hpq => ?_, hs' ▸ hneg,
      exists_dualTori_socket hdim hXc hX hε hεr hδ hδr htube hsock hp hs hlift s hAc hAs hAneg
        (f := id) injective_id (hA.trans subset_union_left) j hGX hGC⟩
    by_contra hne
    have he := G.plumbed pq hpq 0 0 (by simpa using G.radius_pos) (by simpa using G.radius_pos)
    simp only [add_zero, sheetFlip_zero, hG] at he
    obtain ⟨h1, h2⟩ := G.norm_pairs pq hpq
    exact disjoint_left.1 (hd' hne)
      (mem_iUnion.2 ⟨(), pq.1.2, mem_closedBall_zero_iff.2 (by linarith [G.radius_pos]), rfl⟩)
      (mem_iUnion.2 ⟨(), pq.2.2, mem_closedBall_zero_iff.2 (by linarith [G.radius_pos]), he.symm⟩)
  intro F
  induction F using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0, isEmptyElim, fun k => isEmptyElim k, fun k => isEmptyElim k,
      by simpa using isNegligible_empty (W \ A)⟩
  | insert a F ha ih =>
    obtain ⟨j, D, hD, hd, hneg⟩ := ih
    obtain ⟨G, hG, -, hGs, -⟩ := PlumbedDiscs.exists_iUnion D hd
    set B := G.support with hB
    rw [← hGs] at hneg
    have hBc : IsClosed B := G.isClosed_support
    have hGX : G.AttachedTo (B₀ ∪ A) := fun k x hx => by
      rw [hG]
      exact (hD k).1 () x hx
    have hGC : ∀ k : F, G.HasCollar k (P.turnedSocket ε δ (j k) s k) := fun k => by
      obtain ⟨η, hη, h⟩ := (hD k).2
      exact ⟨η, hη, fun a b v h1 h2 => by rw [hG]; exact h a b v h1 h2⟩
    have hrim : B ∩ (B₀ ∪ A) ⊆
        ⋃ k : F, range fun x : ℝ => P.socket ε δ s k.1 ((x : ℂ), 0) := by
      rintro y ⟨hy, hy'⟩
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨t, ht⟩ := (hGC k).rim_eq.subset
        ⟨x, mem_sphere_zero_iff_norm.2 ((hGX k x hx).1 hy'), rfl⟩
      exact mem_iUnion.2 ⟨k, t, ht ▸ ((P.turnedSocket_spec (hsock k.1 s) (j k)).2.1 _).symm⟩
    have hABneg : IsNegligible W (A ∪ B) := hAneg.union hneg
    have hABs : IsSurfaceCovered J (A ∪ B) := hAs.union
      ((IsSurfaceCovered.iUnion fun k => G.isSurfaceCovered_disc k).mono
        (iUnion_mono fun k => image_mono (closedBall_subset_ball one_lt_two)))
    have hBline : ∀ x : ℝ, P.socket ε δ s a ((x : ℂ), 0) ∈ Bᶜ := fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hrim ⟨hx, Or.inl (hline a x)⟩)
      exact ha (hlines hk ⟨x, rfl⟩ ▸ k.2)
    obtain ⟨r₁, hr₁, hout⟩ := (hsock a s).1.exists_circle_mem hBc.isOpen_compl hBline
    obtain ⟨r₂, hr₂, hflat⟩ := exists_flat_union (fun _ : Unit => (hsock a s).1) hXc
      (fun _ q => (hsock a s).2 q) fun _ x => P.socket_line_notMem hX htube hε hεr hδ hδr s a x
    obtain ⟨r₃, hr₃, hsideA⟩ := hside a
    obtain ⟨r₄, hr₄, hmerA⟩ := hmer a
    obtain ⟨r, hr, hrle⟩ : ∃ r > (0 : ℝ), r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ :=
      ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨hle1, hle2, hle3, hle4⟩ := hrle
    set Y := B₀ ∪ (A ∪ B) with hY_def
    have hY : IsClosed Y := hB₀c.union (hAc.union hBc)
    have hsY : IsSimplyConnected (p ⁻¹' (J.interior M \ Y)) :=
      isSimplyConnected_preimage_of_isNegligible hdim hXc hε hεr hp hs (hAc.union hBc) hABs hABneg
    have hsideY : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → P.socket ε δ s a (z, w) ∈ Y →
        w = 0 ∨ w.re ≤ 0 ∧ ∃ n : ℤ, z.re = c + n := by
      rintro z w hz hw (h | h | h)
      · exact Or.inl ((hflat () z w (hz.trans_le hle2) (hw.trans_le hle2)).1 h)
      · exact Or.inr (hsideA z w (hz.trans_le hle3) (hw.trans_le hle3) h)
      · exact absurd h (hout z w (hz.trans_le hle1) (hw.trans_le hle1))
    have hmerY : ∀ z : ℂ, |z.im| < r → z.re = c + 1 / 2 →
        HasMeridianDiscs J (J.interior M \ Y) (P.socket ε δ s a) z := by
      intro z hz hre
      obtain ⟨DG⟩ := exists_dualTori_socket hdim hXc hX hε hεr hδ hδr htube hsock hp hs hlift s
        hAc hAs hAneg (f := fun k : F => k.1) Subtype.val_injective
        (hA.trans subset_union_left) (fun k => j k) hGX hGC
      have h := DG.hasMeridianDiscs_diff_support hdim o (hB₀c.union hAc) hGX
        (by rwa [← Set.sdiff_sdiff]) (z := z)
        (hsock a s).1.contMDiff.continuous.continuousAt
        (hout z 0 (hz.trans_le hle1) (by simpa using hr₁)) (hmerA z (hz.trans_le hle4) hre)
      rwa [union_assoc] at h
    obtain ⟨L, hL, hLper, hLp⟩ := hlift a s
    obtain ⟨ja, E₀, hE₀X, hE₀C⟩ := exists_plumbedDisc_bandTurn hdim (hsock a s).1
      (preservesAt_socket hP hε (by linarith) hδ hδr s a) hY hc hr
      (fun z hz => Or.inl (Or.inr (((hsock a s).2 _).2 rfl))) hsideY
      (fun ρ hρ => isNullIn_of_lift hp.continuous hsY (L := fun t : ℝ => L ((c : ℂ) + t * 1, ρ))
        (hL.comp (by fun_prop)) (fun t => by simp [← add_assoc, hLper]) (fun t => hLp _)
        fun t => ⟨(hsock a s).1.mem_interior _, fun hm => by
          obtain h | h := hsideY _ _ (by simpa using hr)
            (by simpa [abs_of_pos hρ.1] using hρ.2) hm
          · exact hρ.1.ne' (by exact_mod_cast h)
          · exact absurd hρ.1 (by simpa using h.1)⟩) hmerY
    have hE₀C' : E₀.HasCollar () (P.turnedSocket ε δ ja s a) := hE₀C
    have hAB : (A ∪ B) ∩ B₀ ⊆
        (⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ (!s) k ((x : ℂ), 0)) ∪
          ⋃ k ∈ (range fun _ : Unit => a)ᶜ, range fun x : ℝ => P.socket ε δ s k ((x : ℂ), 0) := by
      rintro y ⟨hy | hy, hy'⟩
      · exact Or.inl (hA ⟨hy, hy'⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hrim ⟨hy, Or.inl hy'⟩)
        exact Or.inr (mem_iUnion₂.2 ⟨k.1, fun ⟨_, (he : a = k.1)⟩ => ha (he ▸ k.2), hk⟩)
    obtain ⟨DT⟩ := exists_dualTori_socket hdim hXc hX hε hεr hδ hδr htube hsock hp hs hlift s
      (hAc.union hBc) hABs hABneg (f := fun _ : Unit => a) (injective_of_subsingleton _) hAB
      (fun _ => ja) hE₀X fun _ => hE₀C'
    have hcY : IsPathConnected (J.interior M \ Y) := by
      have h := hsY.isPathConnected.image hp.continuous
      rwa [image_preimage_eq _ hsurj] at h
    obtain ⟨E', K, -, -, hmove, hE'X, -, -, -, hE'neg⟩ := DT.exists_isNegligible_moved hdim
      (preservesOrientation_of_turnedSocket hdim hP hε (by linarith) hδ hδr
        (f := fun _ : Unit => a) (fun _ => (hsock a s).1) fun _ => hE₀C') hY hE₀X hcY
    have hE'C := hmove.hasCollar hE₀C'
    have hE'rim : ∀ {y : M}, y ∈ E'.rim () →
        y ∈ range fun t : ℝ => P.socket ε δ s a ((t : ℂ), 0) := fun {y} hy => by
      obtain ⟨x, rfl⟩ := hE'C.rim_eq.subset hy
      exact ⟨x, ((P.turnedSocket_spec (hsock a s) ja).2.1 _).symm⟩
    have hE'A : E'.AttachedTo (B₀ ∪ A) := fun i x hx =>
      ⟨fun h => (hE'X i x hx).1 (h.imp id Or.inl), fun h => Or.inl (by
        obtain ⟨t, ht⟩ := hE'rim ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩
        exact mem_of_eq_of_mem ht.symm (hline a t))⟩
    have hdisj : ∀ k, Disjoint E'.support (D k).support := fun k =>
      disjoint_left.2 fun y hy hy' => by
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
        have hyB : E'.toFun i (x, 0) ∈ B := hGs.symm.subset (mem_iUnion.2 ⟨k, hy'⟩)
        obtain ⟨t, ht⟩ := hE'rim ⟨x, mem_sphere_zero_iff_norm.2
          ((hE'X i x hx).1 (Or.inr (Or.inr hyB))), rfl⟩
        exact hBline t (mem_of_eq_of_mem ht hyB)
    let j' : {k // k ∈ P.couples} → ℤ := fun k => if k = a then ja else j k
    let D' : ↥(insert a F) → PlumbedDiscs J M Unit := fun k =>
      if h : k.1 = a then E' else D ⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 h⟩
    have hsupp : (⋃ k, (D' k).support) = B ∪ E'.support := by
      rw [hGs]
      refine subset_antisymm (iUnion_subset fun k => ?_)
        (union_subset (iUnion_subset fun k => ?_) ?_)
      · by_cases h : k.1 = a
        · simp [D', h]
        · simp only [D', dif_neg h]
          exact subset_union_of_subset_left (subset_iUnion (fun k => (D k).support) _) _
      · refine subset_iUnion_of_subset ⟨k.1, Finset.mem_insert_of_mem k.2⟩ ?_
        simp [D', show k.1 ≠ a from fun h => ha (h ▸ k.2)]
      · refine subset_iUnion_of_subset ⟨a, Finset.mem_insert_self a F⟩ ?_
        simp [D']
    refine ⟨j', D', fun k => ?_, fun k l hkl => ?_, ?_⟩
    · by_cases h : k.1 = a
      · simp only [D', dif_pos h, j', if_pos h]
        exact ⟨hE'A, by rw [h]; exact hE'C⟩
      · simp only [D', dif_neg h, j', if_neg h]
        exact hD ⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 h⟩
    · by_cases h : k.1 = a <;> by_cases h' : l.1 = a <;> simp only [D', h, h', ↓reduceDIte]
      · exact absurd (Subtype.ext (h.trans h'.symm)) hkl
      · exact hdisj _
      · exact (hdisj _).symm
      · exact hd fun e => hkl (Subtype.ext (congrArg (fun q : ↥F => q.1) e))
    · rw [hsupp]
      refine hneg.union ?_
      rwa [hW_def, Set.sdiff_sdiff, Set.sdiff_sdiff]

end PairedDiscs

end DiscEmbedding
