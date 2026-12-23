/-
The top of a node: parts on the sockets of a storey with hung caps.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.LastStage
import Canon.Lemmas.DiscEmbedding.Tower.NodeLeaves
import Canon.Lemmas.DiscEmbedding.Tower.NodeParts
import Canon.Lemmas.DiscEmbedding.Tower.RootSockets

/-!
# The top of a node

Let pieces hang on the caps of a storey of height seven. Cut above its first stage, the storey
with these pieces falls into one part on each socket of that stage. The parts meet the stage in
the sockets only and one another only where two sockets of a torus cross, and near a socket each
other part lies on the nonpositive side, so trimmed parts are disjoint. Below them the first stage
has thin models with halved children, whose leaves are read on the sockets.

## Main results

* `DiscEmbedding.TubedDiscs.exists_socket_sides_flat`: sides of parts near sockets.
* `DiscEmbedding.TubedDiscs.hasThinModels_stage_parts`: thin models of one stage below parts.
* `DiscEmbedding.IsStorey.exists_nodeTop`: the parts and the models.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding


variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

variable [IsManifold J ∞ M] [T2Space M] [Finite ι]

/-- **Sides of parts near sockets**: parts on the sockets which meet the stages in their sockets
only and leave them on the positive side lie on the nonpositive side of one another's sockets, and
two sockets have positive coordinate together nowhere near their circles. -/
theorem exists_socket_sides_flat {S : {pq // pq ∈ T.pairs} × Bool → Set M}
    (hS : ∀ c, IsClosed (S c))
    (hST : ∀ c, S c ∩ (⋃ k, T.stage k) ⊆ range fun s : ℝ => T.socket c.2 c.1 ((s : ℂ), 0))
    (hcollar : ∀ c, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      T.socket c.2 c.1 (z, w) ∈ S c → 0 ≤ w.re) :
    ∃ r > (0 : ℝ), ∀ c z w, |z.im| < r → ‖w‖ < r → ∀ d, d ≠ c →
      (T.socket c.2 c.1 (z, w) ∈ S d → w.re ≤ 0) ∧ ∀ z' w', |z'.im| < r → ‖w'‖ < r →
        T.socket c.2 c.1 (z, w) = T.socket d.2 d.1 (z', w') → 0 < w.re → w'.re ≤ 0 := by
  have hflat : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : {pq // pq ∈ T.pairs} × Bool, ∀ z w : ℂ, |z.im| < r →
      ‖w‖ < r → (T.socket c.2 c.1 (z, w) ∈ ⋃ k, T.stage k ↔ w = 0) := by
    refine eventually_all.2 fun c => ?_
    obtain ⟨δ, hδ, hfl⟩ := T.exists_flat_socket c.2 c.1
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr z w hz hw
    refine ⟨hfl z w (hz.trans hr.2) (hw.trans hr.2), fun h => h ▸ ?_⟩
    exact T.mem_iUnion_stage_iff.2
      (Or.inr ⟨_, c.1.2, Or.inr (T.socket_zero_mem_punctured c.2 c.1 z)⟩)
  have hcross : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c d : {pq // pq ∈ T.pairs} × Bool, c ≠ d →
      ∀ z w z' w' : ℂ, |z.im| < r → ‖w‖ < r → |z'.im| < r → ‖w'‖ < r →
      T.socket c.2 c.1 (z, w) = T.socket d.2 d.1 (z', w') → w'.re = -w.re := by
    refine eventually_all.2 fun c => eventually_all.2 fun d => ?_
    by_cases hcd : c.1 = d.1
    · refine .of_forall fun r hne z w z' w' _ _ _ _ he => ?_
      obtain ⟨pq, b⟩ := c
      obtain ⟨pq', b'⟩ := d
      obtain rfl : pq = pq' := hcd
      cases b <;> cases b'
      · exact absurd rfl hne
      · simpa using congrArg Complex.re (T.socket_fibre_eq pq he.symm)
      · have := congrArg Complex.re (T.socket_fibre_eq pq he)
        simp only [Complex.neg_re] at this
        linarith
      · exact absurd rfl hne
    obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox (T.isTube_socket c.2 c.1)
      (T.isTube_socket d.2 d.1) (T.socket_core_ne hcd)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr _ z w z' w' hz hw hz' hw' he
    exact absurd ⟨(z', w'), ⟨(hz'.trans hr.2).le, (hw'.trans hr.2).le⟩, he.symm⟩
      (disjoint_left.1 hd ⟨(z, w), ⟨(hz.trans hr.2).le, (hw.trans hr.2).le⟩, rfl⟩)
  obtain ⟨r₁, hflat, hr₁⟩ := (hflat.and self_mem_nhdsWithin).exists
  obtain ⟨r₂, hcross, hr₂⟩ := (hcross.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, h⟩ := exists_socket_sides (fun c => T.isTube_socket c.2 c.1) hS hST hcollar
    ⟨r₁, hr₁, hflat⟩ ⟨r₂, hr₂, hcross⟩
  exact ⟨r, hr, fun c z w hz hw => (h c z w hz hw).2⟩

end TubedDiscs

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **Thin models of one stage below parts**: on parts on the sockets of the stage, apart on
either side and on opposite sides at the crossings, whose low collars lie in them, the stage has
thin models with halved children, the leaves read on the sockets. -/
theorem TubedDiscs.hasThinModels_stage_parts {ι : Type} [Finite ι] {T : TubedDiscs J M ι}
    {X : Set M} {C : ι → ℂ × ℂ → M} (hC : ∀ k, IsTube J circlePeriods (C k))
    (hX : T.StagesAttachedTo X) (hcol : ∀ k, T.HasCollar k (C k))
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hT : HasStageMaps T C) {μ : Type} {sock : μ → ℂ × ℂ → M} {full : μ → Set M} {δ : ℝ}
    (hδ : 0 < δ) (hsock : ∀ c, IsTube J circlePeriods (sock c))
    (g : {pq // pq ∈ T.pairs} → Bool → μ) (hg : ∀ b, Injective fun q => g q b)
    (hsockeq : ∀ q b, sock (g q b) = T.socket b q)
    (hc : ∀ c, IsCompact (full c))
    (hray : ∀ c, ∀ ρ ∈ Icc 0 δ, ∀ s : ℝ, sock c ((s : ℂ), (ρ : ℂ)) ∈ full c)
    (hfX : ∀ c, Disjoint (full c) X)
    (hfT : ∀ q b, full (g q b) ∩ (⋃ k, T.stage k) ⊆
      range fun s : ℝ => T.socket b q ((s : ℂ), 0))
    (hsame : ∀ q q' b, q ≠ q' → Disjoint (full (g q b)) (full (g q' b)))
    (hopp : ∀ q q', full (g q true) ∩ full (g q' false) ⊆
      (range fun s : ℝ => T.socket true q ((s : ℂ), 0)) ∩
        range fun s : ℝ => T.socket false q' ((s : ℂ), 0))
    (hown : ∀ c, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → sock c (z, w) ∈ full c →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) :
    HasThinModels (HasLastModels (NodeLeaves sock (fun ε c => trimPart (sock c) (full c) ε) δ)) []
      C ((⋃ k, T.stage k) ∪ (⋃ q, full (g q true)) ∪ ⋃ q, full (g q false)) := by
  have hcore : ∀ q b, (range fun s : ℝ => T.socket b q ((s : ℂ), 0)) ⊆ full (g q b) := by
    rintro q b _ ⟨s, rfl⟩
    simpa [hsockeq] using hray (g q b) 0 ⟨le_rfl, hδ.le⟩ s
  have hcol' : ∀ q b, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      T.socket b q (z, w) ∈ (⋃ q', full (g q' b)) → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := fun q b => by
    obtain ⟨r, hr, hin⟩ := hown (g q b)
    obtain ⟨r', hr', hout⟩ := exists_disjoint_tubeBox_of_isClosed (T.isTube_socket b q)
      (isClosed_iUnion_of_finite fun q' : {q' // q' ≠ q} => (hc (g q' b)).isClosed) fun s hs => by
        obtain ⟨q', hq'⟩ := mem_iUnion.1 hs
        exact disjoint_left.1 (hsame q' q b q'.2) hq' (hcore q b ⟨s, rfl⟩)
    refine ⟨min r r', lt_min hr hr', fun z w hz hw hm => ?_⟩
    obtain ⟨q', hq'⟩ := mem_iUnion.1 hm
    obtain rfl : q' = q := by_contra fun hne => disjoint_left.1 hout
      ⟨(z, w), ⟨(hz.trans_le (min_le_right _ _)).le, (hw.trans_le (min_le_right _ _)).le⟩, rfl⟩
      (mem_iUnion.2 ⟨⟨q', hne⟩, hq'⟩)
    exact hin z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
      (by rwa [hsockeq])
  refine hT.hasThinModels_last (Z := fun b => ⋃ q, full (g q b))
    (isSigmaClosed_nodeLeaves (part := fun ε c => trimPart (sock c) (full c) ε) hsock
      fun c ε hε => ⟨by simpa using hray c δ ⟨hδ.le, le_rfl⟩ 0, ?_⟩)
    hC hX hcol hoff (fun b => isCompact_iUnion fun q => hc _)
    (fun b => disjoint_iUnion_left.2 fun q => hfX _) (fun b => ?_) ?_ (fun b q => hcol' q b)
    fun b => ?_
  · rintro ⟨⟨s, ρ⟩, ⟨-, -, hρ⟩, he⟩
    have h2 := ((hsock c).eq_iff _ _).1 he
    have := congrArg Complex.re h2.1
    simp at this
    linarith [hε.2]
  · rw [iUnion_inter]
    exact iUnion_mono fun q => hfT q b
  · rintro y ⟨h1, h2⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 h1
    obtain ⟨q', hq'⟩ := mem_iUnion.1 h2
    exact ⟨mem_iUnion.2 ⟨q, (hopp q q' ⟨hq, hq'⟩).1⟩, mem_iUnion.2 ⟨q', (hopp q q' ⟨hq, hq'⟩).2⟩⟩
  · have hz : ∀ ε ∈ Ioo (0 : ℝ) δ, (⋃ q, full (g q b)) =
        (⋃ q, rimCollar (sock (g q b)) ε) ∪ ⋃ q, trimPart (sock (g q b)) (full (g q b)) ε := by
      refine fun ε hε => Subset.antisymm (iUnion_subset fun q y hy => ?_) (union_subset
        (iUnion_mono fun q => ?_) (iUnion_mono fun q => sdiff_subset))
      · by_cases h : y ∈ (fun p : ℝ × ℝ => sock (g q b) ((p.1 : ℂ), (p.2 : ℂ))) '' (univ ×ˢ Ico 0 ε)
        · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := h
          exact Or.inl (mem_iUnion.2 ⟨q, s, t, Ico_subset_Icc_self ht, rfl⟩)
        · exact Or.inr (mem_iUnion.2 ⟨q, hy, h⟩)
      · rintro _ ⟨s, t, ht, rfl⟩
        exact hray _ t ⟨ht.1, ht.2.trans hε.2.le⟩ s
    have hp : ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ i j, trimPart (sock (g j b)) (full (g j b)) ε ∩
        rimCollar (sock (g i b)) ε ⊆
        range fun s : ℝ => shiftCircle (sock (g j b)) ε ((s : ℂ), 0) := by
      rintro ε hε i j _ ⟨⟨hy, hyt⟩, s, t, ht, rfl⟩
      obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hsame i j b hne)
        (hray _ t ⟨ht.1, ht.2.trans hε.2.le⟩ s) hy
      obtain rfl : t = ε := ht.2.antisymm <| not_lt.1 fun h =>
        hyt ⟨(s, t), ⟨trivial, ht.1, h⟩, rfl⟩
      exact ⟨s, by simp [shiftCircle]⟩
    obtain ⟨κ₀, hκ₀, hleaf⟩ := exists_nodeLeaves (ι := {pq // pq ∈ T.pairs})
      (part := fun ε c => trimPart (sock c) (full c) ε) hδ hsock (fun q => g q b) (hg b)
      (fun q q' hne s t => by simpa only [hsockeq] using T.socket_core_ne hne s t)
      hz hp fun q => by simpa only [hsockeq] using hcol' q b
    exact ⟨κ₀, hκ₀, fun κ hκ W hW hZW => by simpa only [hsockeq] using hleaf κ hκ W hW hZW⟩

omit [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M] in
/-- What stands on the caps of a storey misses what the storey is built on. -/
private theorem IsStorey.hung_notMem_base {X Y : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    {Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M}
    {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1} (hs : s.1 ∈ P)
    (hZ : Z s ∩ Y ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1) {y : M} (hy : y ∈ Z s)
    (hy' : y ∈ Y) : y ∈ S ∧ y ∉ X :=
  h.mem_of_mem_cap_inside y (mem_iUnion₂.2 ⟨s.1, hs, mem_iUnion.2 ⟨s.2, hZ ⟨hy, hy'⟩⟩⟩)

/-- Near its circle the part of a storey with what is hung on its caps is the collar. -/
private theorem IsStorey.exists_collar_hung {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (k : κ)
    {Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M} {K : κ → Set M}
    (hu : (S ∪ ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P}, Z s) = ⋃ k, K k)
    (hZ : ∀ s, s.1 ∈ P → Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
    (hZc : ∀ s, s.1 ∈ P → IsCompact (Z s)) :
    ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → C k (z, w) ∈ K k →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := by
  obtain ⟨L, -, -, -, hLX, hfin, -, hPf, -⟩ := IsStorey.exists_components_hung.{0, _, _, _, 0} h
  set Z' := ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P}, Z s
  have hZ' : IsClosed Z' := by
    refine ((hPf.preimage' (f := Sigma.fst) fun d hd => ?_).isCompact_biUnion hZc).isClosed
    have := (hfin d hd).1
    refine (finite_range fun i : d.1 => (⟨d, i⟩ : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1))
      |>.subset ?_
    rintro ⟨d', i⟩ (rfl : d' = d)
    exact ⟨i, rfl⟩
  obtain ⟨r, hr, hin⟩ := h.exists_collar hC k
  obtain ⟨r', hr', hout⟩ := exists_disjoint_tubeBox_of_isClosed (hC k) hZ' fun t ht => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 ht
    have hyX : C k ((t : ℂ), 0) ∈ X := ((hLX k).superset ⟨t, rfl⟩).2
    exact (h.hung_notMem_base hs (hZ s hs) hys (Or.inr hyX)).2 hyX
  refine ⟨min r r', lt_min hr hr', fun z w hz hw hm => hin z w (hz.trans_le (min_le_left _ _))
    (hw.trans_le (min_le_left _ _)) ((hu.superset (mem_iUnion.2 ⟨k, hm⟩)).resolve_right
      (disjoint_left.1 hout ⟨(z, w), ⟨(hz.trans_le (min_le_right _ _)).le,
        (hw.trans_le (min_le_right _ _)).le⟩, rfl⟩))⟩

/-- **The parts over the circles of a stage**: each circle gets its stage with the parts on its
sockets, and thin models of the stage below these parts. -/
private theorem TubedDiscs.exists_circle_parts
    (hstage : ∀ {X : Set M} {ι : Type} [Finite ι] (T : TubedDiscs J M ι) (C : ι → ℂ × ℂ → M),
      T.StagesAttachedTo X → (∀ k, IsTube J circlePeriods (C k)) → (∀ k, T.HasCollar k (C k)) →
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) → HasStageMaps T C)
    {κ : Type} [Finite κ] (T : TubedDiscs J M κ) {X : Set M} {C : κ → ℂ × ℂ → M}
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hXa : T.StagesAttachedTo X)
    (hcol : ∀ k, T.HasCollar k (C k))
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hself : ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1)
    (hin : ∀ k, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      C k (z, w) ∈ (⋃ k, T.stage k) → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re)
    {full : {pq // pq ∈ T.pairs} × Bool → Set M} {δ : ℝ} (hδ : 0 < δ)
    (hfc : ∀ c, IsCompact (full c))
    (hray : ∀ c, ∀ ρ ∈ Icc 0 δ, ∀ s : ℝ, T.socket c.2 c.1 ((s : ℂ), (ρ : ℂ)) ∈ full c)
    (hfX : ∀ c, Disjoint (full c) X)
    (hfT : ∀ q b, full (q, b) ∩ (⋃ k, T.stage k) ⊆
      range fun s : ℝ => T.socket b q ((s : ℂ), 0))
    (hsame : ∀ q q' b, q ≠ q' → Disjoint (full (q, b)) (full (q', b)))
    (hopp : ∀ q q', full (q, true) ∩ full (q', false) ⊆
      (range fun s : ℝ => T.socket true q ((s : ℂ), 0)) ∩
        range fun s : ℝ => T.socket false q' ((s : ℂ), 0))
    (hown : ∀ c, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      T.socket c.2 c.1 (z, w) ∈ full c → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) :
    ∃ K : κ → Set M, (∀ k, IsCompact (K k)) ∧ Pairwise (Disjoint on K) ∧
      (∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0)) ∧
      (∀ k, ∃ δ' > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ' → ‖w‖ < δ' → C k (z, w) ∈ K k →
        z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) ∧
      (⋃ k, K k) = (⋃ k, T.stage k) ∪ ((⋃ q, full (q, true)) ∪ ⋃ q, full (q, false)) ∧
      ∀ k, HasThinModels (HasLastModels (NodeLeaves (fun c => T.socket c.2 c.1)
        (fun ε c => trimPart (T.socket c.2 c.1) (full c) ε) δ)) []
        (fun _ : Unit => C k) (K k) := by
  have hsockt : ∀ c : {pq // pq ∈ T.pairs} × Bool, IsTube J circlePeriods (T.socket c.2 c.1) :=
    fun c => T.isTube_socket _ _
  have hcoreT : ∀ b (q : {pq // pq ∈ T.pairs}),
      (range fun s : ℝ => T.socket b q ((s : ℂ), 0)) ⊆ T.stage q.1.1.1 := fun b q y hy =>
    T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset b q hy).1⟩)
  have hstageU : ∀ k, T.stage k ⊆ ⋃ k, T.stage k := fun k => subset_iUnion T.stage k
  let K : κ → Set M := fun k => T.stage k ∪
    ⋃ q : {q : {pq // pq ∈ T.pairs} // q.1.1.1 = k}, full (q.1, true) ∪ full (q.1, false)
  have hcoreC : ∀ k (t : ℝ), C k ((t : ℂ), 0) ∈ T.stage k ∩ X := fun k t => by
    have := (hcol k).rim_eq.superset ⟨t, rfl⟩
    rwa [← T.stage_inter_eq_rim hXa hoff k] at this
  have hKall : (⋃ k, K k) =
      (⋃ k, T.stage k) ∪ ((⋃ q, full (q, true)) ∪ ⋃ q, full (q, false)) := by
    simp only [K, iUnion_union_distrib]
    refine congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) ?_ ?_) <;>
    exact Subset.antisymm (iUnion₂_subset fun k q => subset_iUnion_of_subset q.1 subset_rfl)
      (iUnion_subset fun q => subset_iUnion₂_of_subset q.1.1.1 ⟨q, rfl⟩ subset_rfl)
  refine ⟨K, fun k => (T.isCompact_stage k).union (isCompact_iUnion fun q =>
    (hfc _).union (hfc _)), fun k l hkl => disjoint_left.2 fun y hy hy' => ?_, fun k => ?_,
    fun k => ?_, hKall, fun k => ?_⟩
  · have key : ∀ {q : {pq // pq ∈ T.pairs}} {b : Bool} {y : M}, y ∈ full (q, b) → ∀ i,
        y ∈ T.stage i → q.1.1.1 = i := fun {q b y} hy i hi => by_contra fun hne =>
      disjoint_left.1 (T.disjoint_stage hne) (hcoreT b q (hfT q b ⟨hy, hstageU i hi⟩)) hi
    rcases hy with hy | hy <;> rcases hy' with hy' | hy'
    · exact disjoint_left.1 (T.disjoint_stage hkl) hy hy'
    · obtain ⟨q, hq | hq⟩ := mem_iUnion.1 hy'
      exacts [hkl ((key hq k hy).symm.trans q.2), hkl ((key hq k hy).symm.trans q.2)]
    · obtain ⟨q, hq | hq⟩ := mem_iUnion.1 hy
      exacts [hkl (q.2.symm.trans (key hq l hy')), hkl (q.2.symm.trans (key hq l hy'))]
    · obtain ⟨q, hq⟩ := mem_iUnion.1 hy
      obtain ⟨q', hq'⟩ := mem_iUnion.1 hy'
      have hne : q.1 ≠ q'.1 := fun e => hkl (q.2.symm.trans ((congrArg (·.1.1.1) e).trans q'.2))
      have hx : ∀ {a b : {pq // pq ∈ T.pairs}}, a ≠ b →
          Disjoint (full (a, true)) (full (b, false)) :=
        fun {a b} hab => disjoint_left.2 fun z hz hz' => by
          obtain ⟨⟨s, hs⟩, t, ht⟩ := hopp a b ⟨hz, hz'⟩
          exact T.socket_core_ne hab s t (hs.trans ht.symm)
      rcases hq with hq | hq <;> rcases hq' with hq' | hq'
      exacts [disjoint_left.1 (hsame _ _ true hne) hq hq', disjoint_left.1 (hx hne) hq hq',
        disjoint_left.1 (hx hne.symm) hq' hq, disjoint_left.1 (hsame _ _ false hne) hq hq']
  · refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨Or.inl (hcoreC k t).1, (hcoreC k t).2⟩)
    rintro y ⟨hy | hy, hyX⟩
    · rw [← (hcol k).rim_eq, ← T.stage_inter_eq_rim hXa hoff k]
      exact ⟨hy, hyX⟩
    · obtain ⟨q, hq | hq⟩ := mem_iUnion.1 hy <;> exact absurd hyX (disjoint_left.1 (hfX _) hq)
  · obtain ⟨a, ha, hin⟩ := hin k
    obtain ⟨b, hb, hout⟩ := exists_disjoint_tubeBox_of_isClosed (hC k)
      (isClosed_iUnion_of_finite fun c => (hfc c).isClosed) fun t ht => by
        obtain ⟨c, hc⟩ := mem_iUnion.1 ht
        exact disjoint_left.1 (hfX c) hc (hcoreC k t).2
    refine ⟨min a b, lt_min ha hb, fun z w hz hw hm => hin z w (hz.trans_le (min_le_left _ _))
      (hw.trans_le (min_le_left _ _)) ?_⟩
    have hno := disjoint_left.1 hout ⟨(z, w), ⟨(hz.trans_le (min_le_right _ _)).le,
      (hw.trans_le (min_le_right _ _)).le⟩, rfl⟩
    rcases hm with hm | hm
    · exact hstageU k hm
    · obtain ⟨q, hq | hq⟩ := mem_iUnion.1 hm <;> exact absurd (mem_iUnion.2 ⟨_, hq⟩) hno
  · have hf : Injective fun _ : Unit => k := injective_of_subsingleton _
    set T' := T.comap (fun _ : Unit => k) hf
    let e : {q // q ∈ T'.pairs} → {pq // pq ∈ T.pairs} := fun q =>
      ⟨pairMap (fun _ : Unit => k) q.1, TubedDiscs.mem_pairs_comap.1 q.2⟩
    have he : Injective e := fun q q' h =>
      Subtype.ext (pairMap_injective hf (congrArg Subtype.val h))
    have hoff' : ∀ q ∈ T'.pairs, Disjoint (T'.tube q ∪ T'.punctured q) X := fun q hq =>
      hoff _ (TubedDiscs.mem_pairs_comap.1 hq)
    have hstage' : (⋃ u, T'.stage u) = T.stage k := by
      simp only [T', T.stage_comap hself _ hf, iUnion_const]
    have hm := TubedDiscs.hasThinModels_stage_parts (T := T') (fun _ => hC k)
      (hXa.comap hself _ hf) (fun _ => hcol k) hoff'
      (hstage T' (fun _ => C k) (hXa.comap hself _ hf) (fun _ => hC k) (fun _ => hcol k) hoff')
      hδ hsockt (fun q b => (e q, b)) (fun b q q' h => he (congrArg Prod.fst h))
      (fun q b => rfl) hfc hray hfX
      (fun q b => (inter_subset_inter_right _ (hstage'.subset.trans (hstageU k))).trans (hfT _ b))
      (fun q q' b h => hsame _ _ b fun h' => h (he h')) (fun q q' => hopp _ _) hown
    convert hm using 1
    rw [hstage', union_assoc, ← iUnion_union_distrib]
    refine congrArg (T.stage k ∪ ·) (Subset.antisymm (iUnion_subset fun q => ?_)
      (iUnion_subset fun q => subset_iUnion_of_subset ⟨e q, rfl⟩ subset_rfl))
    obtain ⟨⟨⟨⟨i, x⟩, j, y⟩, hpq⟩, rfl : i = k⟩ := q
    obtain rfl : i = j := hself _ hpq
    exact subset_iUnion_of_subset ⟨(((), x), ((), y)), TubedDiscs.mem_pairs_comap.2 hpq⟩ subset_rfl

/-- **The top of a node.** -/
theorem IsStorey.exists_nodeTop
    (hstage : ∀ {X : Set M} {ι : Type} [Finite ι] (T : TubedDiscs J M ι) (C : ι → ℂ × ℂ → M),
      T.StagesAttachedTo X → (∀ k, IsTube J circlePeriods (C k)) → (∀ k, T.HasCollar k (C k)) →
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) → HasStageMaps T C)
    {X : Set M} (hX : IsClosed X) {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M}
    (hC : ∀ k, IsTube J circlePeriods (C k)) {P : Set (Σ ι : Type, PlumbedDiscs J M ι)}
    {S U : Set M} (h : IsStorey J X C 7 P S)
    {Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M}
    (hZ : ∀ s, s.1 ∈ P → IsHung J s.1.2 s.2 (Z s) U ∧
      Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
    (hZi : ∀ s, s.1 ∈ P → Z s ⊆ J.interior M)
    (hZd : ∀ s t, s.1 ∈ P → t.1 ∈ P → s ≠ t → Disjoint (Z s) (Z t)) :
    ∃ (μ : Type) (_ : Finite μ) (sock : μ → ℂ × ℂ → M) (full : μ → Set M) (δ : ℝ), 0 < δ ∧
      (∀ c, IsTube J circlePeriods (sock c)) ∧
      (∀ c, full c ⊆ J.interior M ∧ IsCompact (full c)) ∧
      (∀ c, ∀ ε ∈ Ioo (0 : ℝ) δ, Disjoint (trimPart (sock c) (full c) ε) X) ∧
      (∀ c d, c ≠ d → ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ ε' ∈ Ioo (0 : ℝ) δ,
        Disjoint (trimPart (sock c) (full c) ε) (trimPart (sock d) (full d) ε')) ∧
      (∀ c, ∀ ρ ∈ Icc 0 δ, ∀ s : ℝ, sock c ((s : ℂ), (ρ : ℂ)) ∈ full c) ∧
      (∀ c, ∀ p : ℂ × ℂ, |p.1.im| ≤ δ → ‖p.2‖ ≤ δ → 0 < p.2.re → sock c p ∉ X ∧
        ∀ d, (sock c p ∈ full d → c = d ∧ p.1.im = 0 ∧ p.2.im = 0) ∧
          ∀ q : ℂ × ℂ, |q.1.im| ≤ δ → ‖q.2‖ ≤ δ → 0 < q.2.re → sock c p = sock d q → c = d) ∧
      (∀ c, ∀ ε ∈ Ioo (0 : ℝ) δ,
        IsCompact (trimPart (sock c) (full c) ε) ∧
        IsGraphCollapsible J (trimPart (sock c) (full c) ε)
          (range fun s : ℝ => shiftCircle (sock c) ε ((s : ℂ), 0)) ∧
        (∀ W, IsOpen W → W ⊆ J.interior M → U ⊆ W → trimPart (sock c) (full c) ε ⊆ W →
          LoopNullPiece (Subtype.val ⁻¹' trimPart (sock c) (full c) ε : Set ↥W)) ∧
        ∀ R, IsOpen R → R ⊆ J.interior M →
          trimPart (sock c) (full c) ε \ range (fun s : ℝ => shiftCircle (sock c) ε ((s : ℂ), 0))
            ⊆ R →
          Disjoint (range fun s : ℝ => shiftCircle (sock c) ε ((s : ℂ), 0)) R →
          HasNullCaps J Rᶜ fun _ : Unit => shiftCircle (sock c) ε) ∧
      ∃ K : κ → Set M, (∀ k, IsCompact (K k)) ∧ Pairwise (Disjoint on K) ∧
        (∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0)) ∧
        (∀ k, ∃ δ' > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ' → ‖w‖ < δ' → C k (z, w) ∈ K k →
          z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) ∧
        (⋃ k, K k) = S ∪ ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P}, Z s ∧
        ∀ k, HasThinModels
          (HasLastModels (NodeLeaves sock (fun ε c => trimPart (sock c) (full c) ε) δ)) []
          (fun _ : Unit => C k) (K k) := by
  cases h with
  | @stage _ _ _ _ n A B PA PB T hXa hcol hoff hself hA hB =>
  have hs := hA.subset_interior
  have hs' := hB.subset_interior
  have hbA : A ∪ (X ∪ ⋃ k, T.stage k) ⊆ ((⋃ k, T.stage k) ∪ A ∪ B) ∪ X := by
    rintro y (hy | hy | hy)
    exacts [Or.inl (Or.inl (Or.inr hy)), Or.inr hy, Or.inl (Or.inl (Or.inl hy))]
  have hbB : B ∪ ((X ∪ ⋃ k, T.stage k) ∪ A) ⊆ ((⋃ k, T.stage k) ∪ A ∪ B) ∪ X := by
    rintro y (hy | (hy | hy) | hy)
    exacts [Or.inl (Or.inr hy), Or.inr hy, Or.inl (Or.inl (Or.inl hy)),
      Or.inl (Or.inl (Or.inr hy))]
  obtain ⟨δA, hδA, KA, hAd, hAc, hAu, hAX, hAray, hAtrim⟩ :=
    hA.exists_trimmed_parts (U := U) (n := 6) le_rfl (T.isTube_socket true) (Z := Z)
      (fun s hs => ⟨(hZ s (Or.inl hs)).1,
        (inter_subset_inter_right _ hbA).trans (hZ s (Or.inl hs)).2⟩)
      fun s t hs ht => hZd s t (Or.inl hs) (Or.inl ht)
  obtain ⟨δB, hδB, KB, hBd, hBc, hBu, hBX, hBray, hBtrim⟩ :=
    hB.exists_trimmed_parts (U := U) (n := 6) le_rfl (T.isTube_socket false) (Z := Z)
      (fun s hs => ⟨(hZ s (Or.inr hs)).1,
        (inter_subset_inter_right _ hbB).trans (hZ s (Or.inr hs)).2⟩)
      fun s t hs ht => hZd s t (Or.inr hs) (Or.inr ht)
  have hcoreT : ∀ b (q : {pq // pq ∈ T.pairs}),
      (range fun s : ℝ => T.socket b q ((s : ℂ), 0)) ⊆ T.stage q.1.1.1 := fun b q y hy =>
    T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset b q hy).1⟩)
  have hstageU : ∀ k, T.stage k ⊆ ⋃ k, T.stage k := fun k => subset_iUnion T.stage k
  have hcoreX : ∀ b (q : {pq // pq ∈ T.pairs}),
      Disjoint (range fun s : ℝ => T.socket b q ((s : ℂ), 0)) X := fun b q =>
    (hoff _ q.2).mono_left fun y hy => Or.inr (T.core_socket_subset b q hy).1
  -- the parts of either side
  let sock : {pq // pq ∈ T.pairs} × Bool → ℂ × ℂ → M := fun c => T.socket c.2 c.1
  let full : {pq // pq ∈ T.pairs} × Bool → Set M := fun c => bif c.2 then KA c.1 else KB c.1
  have hsockt : ∀ c, IsTube J circlePeriods (sock c) := fun c => T.isTube_socket _ _
  have hfc : ∀ c, IsCompact (full c) := by rintro ⟨q, _ | _⟩ <;> [exact hBc q; exact hAc q]
  have hfbase : ∀ c, full c ∩ (X ∪ ⋃ k, T.stage k) ⊆
      range fun s : ℝ => T.socket c.2 c.1 ((s : ℂ), 0) := by
    rintro ⟨q, _ | _⟩
    exacts [(inter_subset_inter_right _ subset_union_left).trans (hBX q).subset, (hAX q).subset]
  have hfT : ∀ q b, full (q, b) ∩ (⋃ k, T.stage k) ⊆
      range fun s : ℝ => T.socket b q ((s : ℂ), 0) := fun q b =>
    (inter_subset_inter_right _ subset_union_right).trans (hfbase (q, b))
  have hfX : ∀ c, Disjoint (full c) X := fun c => disjoint_left.2 fun y hy hyX =>
    disjoint_left.1 (hcoreX _ _) (hfbase c ⟨hy, Or.inl hyX⟩) hyX
  have hsame : ∀ q q' b, q ≠ q' → Disjoint (full (q, b)) (full (q', b)) := by
    rintro q q' (_ | _) hne
    exacts [hBd hne, hAd hne]
  have hline : ∀ b q, (range fun s : ℝ => T.socket b q ((s : ℂ), 0)) ⊆ full (q, b) := by
    rintro (_ | _) q
    exacts [(hBX q).superset.trans inter_subset_left, (hAX q).superset.trans inter_subset_left]
  -- parts of opposite sides meet in crossings only
  have hopp : ∀ q q', full (q, true) ∩ full (q', false) ⊆
      (range fun s : ℝ => T.socket true q ((s : ℂ), 0)) ∩
        range fun s : ℝ => T.socket false q' ((s : ℂ), 0) := by
    rintro q q' y ⟨hy, hy'⟩
    have hyA := hAu.superset (mem_iUnion.2 ⟨q, hy⟩)
    have hyB := hBu.superset (mem_iUnion.2 ⟨q', hy'⟩)
    have hAB : y ∈ A ∧ y ∈ B := by
      rcases hyA with hyA | hyA <;> rcases hyB with hyB | hyB
      · exact ⟨hyA, hyB⟩
      · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyB
        exact absurd (Or.inr hyA) (hB.hung_notMem_base ht (hZ t (Or.inr ht)).2 hyt
          (Or.inl (Or.inl (Or.inr hyA)))).2
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyA
        exact ⟨(hA.hung_notMem_base hs (hZ s (Or.inl hs)).2 hys (Or.inl (Or.inr hyB))).1, hyB⟩
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyA
        obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyB
        obtain rfl : s = t := by_contra fun hne =>
          disjoint_left.1 (hZd s t (Or.inl hs) (Or.inr ht) hne) hys hyt
        have hz : s.1.2.toFun s.2 (0, 0) ∈
            ⋃ i, (fun x : ℂ => s.1.2.toFun i (x, 0)) '' ball 0 1 :=
          mem_iUnion.2 ⟨s.2, 0, mem_ball_self one_pos, rfl⟩
        exact absurd (Or.inr (hA.mem_of_mem_cap_inside _ (mem_iUnion₂.2 ⟨s.1, hs, hz⟩)).1)
          (hB.mem_of_mem_cap_inside _ (mem_iUnion₂.2 ⟨s.1, ht, hz⟩)).2
    obtain ⟨l', hl'⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hAB.2, Or.inr hAB.1⟩)
    obtain rfl : l' = q' := by_contra fun hne =>
      disjoint_left.1 (hsame l' q' false hne) (hline false l' hl') hy'
    exact ⟨hfT q true ⟨hy, hstageU _ (hcoreT false l' hl')⟩, hl'⟩
  -- near its socket a part is the collar
  have hown : ∀ c, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → sock c (z, w) ∈ full c →
      z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := by
    rintro ⟨q, _ | _⟩
    · exact hB.exists_collar_hung (T.isTube_socket false) q hBu (fun s hs =>
        (inter_subset_inter_right _ hbB).trans (hZ s (Or.inr hs)).2) fun s hs =>
        (hZ s (Or.inr hs)).1.isCompact
    · exact hA.exists_collar_hung (T.isTube_socket true) q hAu (fun s hs =>
        (inter_subset_inter_right _ hbA).trans (hZ s (Or.inl hs)).2) fun s hs =>
        (hZ s (Or.inl hs)).1.isCompact
  obtain ⟨r, hr, hside⟩ := T.exists_socket_sides_flat (S := full) (fun c => (hfc c).isClosed)
    (fun c => hfT c.1 c.2) fun c => (hown c).imp fun r hr =>
      ⟨hr.1, fun z w hz hw hm => (hr.2 z w hz hw hm).2.2⟩
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < δA ∧ d < δB ∧ d < r ∧
      ∀ c, ∀ p : ℂ × ℂ, |p.1.im| ≤ d → ‖p.2‖ ≤ d → sock c p ∉ X ∧
        (sock c p ∈ full c → p.1.im = 0 ∧ p.2.im = 0) := by
    have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d < a := fun ha =>
      (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
    refine (hlt hδA).and ((hlt hδB).and ((hlt hr).and (eventually_all.2 fun c => ?_)))
    obtain ⟨a, ha, hd⟩ := exists_disjoint_tubeBox_of_isClosed (hsockt c) hX fun s hs =>
      disjoint_left.1 (hcoreX c.2 c.1) ⟨s, rfl⟩ hs
    obtain ⟨b, hb, hb'⟩ := hown c
    filter_upwards [hlt ha, hlt hb] with d hda hdb p h1 h2
    exact ⟨disjoint_left.1 hd ⟨p, ⟨h1.trans hda.le, h2.trans hda.le⟩, rfl⟩, fun hm =>
      ⟨(hb' p.1 p.2 (h1.trans_lt hdb) (h2.trans_lt hdb) hm).1,
        (hb' p.1 p.2 (h1.trans_lt hdb) (h2.trans_lt hdb) hm).2.1⟩⟩
  obtain ⟨δ, ⟨hdA, hdB, hdr, hthin⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hray : ∀ c, ∀ ρ ∈ Icc 0 δ, ∀ s : ℝ, sock c ((s : ℂ), (ρ : ℂ)) ∈ full c := by
    rintro ⟨q, _ | _⟩ ρ hρ s
    exacts [hBray q ρ ⟨hρ.1, hρ.2.trans hdB.le⟩ s, hAray q ρ ⟨hρ.1, hρ.2.trans hdA.le⟩ s]
  have hfi : ∀ c, full c ⊆ J.interior M := by
    rintro ⟨q, _ | _⟩ y hy
    · refine (hBu.superset (mem_iUnion.2 ⟨q, hy⟩)).elim (fun h => hs' h) fun h => ?_
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 h
      exact hZi s (Or.inr hs) hys
    · refine (hAu.superset (mem_iUnion.2 ⟨q, hy⟩)).elim (fun h => hs h) fun h => ?_
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 h
      exact hZi s (Or.inl hs) hys
  refine ⟨{pq // pq ∈ T.pairs} × Bool, inferInstance, sock, full, δ, hδ, hsockt,
    fun c => ⟨hfi c, hfc c⟩, fun c ε _ => (hfX c).mono_left sdiff_subset, ?_, hray, ?_, ?_, ?_⟩
  · rintro ⟨q, b⟩ ⟨q', b'⟩ hne ε hε ε' hε'
    by_cases hb : b = b'
    · subst hb
      exact (hsame q q' b fun e => hne (by rw [e])).mono sdiff_subset sdiff_subset
    refine disjoint_left.2 fun y hy hy' => hy.2 ?_
    obtain ⟨s, rfl⟩ : y ∈ range fun s : ℝ => sock (q, b) ((s : ℂ), 0) := by
      cases b <;> cases b'
      exacts [absurd rfl hb, (hopp q' q ⟨hy'.1, hy.1⟩).2, (hopp q q' ⟨hy.1, hy'.1⟩).1,
        absurd rfl hb]
    exact ⟨(s, 0), ⟨trivial, le_rfl, hε.1⟩, by simp⟩
  · intro c p h1 h2 hp
    refine ⟨(hthin c p h1 h2).1, fun d => ⟨fun hd => ?_, fun q h1' h2' hq he => ?_⟩⟩
    · obtain rfl : d = c := by_contra fun hne => absurd
        ((hside c p.1 p.2 (h1.trans_lt hdr) (h2.trans_lt hdr) d hne).1 hd) (not_le.2 hp)
      exact ⟨rfl, (hthin d p h1 h2).2 hd⟩
    · by_contra hne
      exact absurd ((hside c p.1 p.2 (h1.trans_lt hdr) (h2.trans_lt hdr) d (Ne.symm hne)).2 q.1 q.2
        (h1'.trans_lt hdr) (h2'.trans_lt hdr) he hp) (not_le.2 hq)
  · rintro ⟨q, _ | _⟩ ε hε
    exacts [hBtrim q ε ⟨hε.1, hε.2.trans hdB⟩, hAtrim q ε ⟨hε.1, hε.2.trans hdA⟩]
  have hin : ∀ k, ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r →
      C k (z, w) ∈ (⋃ k, T.stage k) → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := fun k => by
    obtain ⟨r, hr, hcolS⟩ := (IsStorey.stage T hXa hcol hoff hself hA hB).exists_collar hC k
    exact ⟨r, hr, fun z w hz hw hm => hcolS z w hz hw (Or.inl (Or.inl hm))⟩
  obtain ⟨K, hKc, hKd, hKX, hKcol, hKu, hKm⟩ := TubedDiscs.exists_circle_parts hstage T hC hXa hcol
    hoff hself hin (full := full) hδ hfc hray hfX hfT hsame hopp hown
  refine ⟨K, hKc, hKd, hKX, hKcol, hKu.trans ?_, hKm⟩
  show (⋃ k, T.stage k) ∪ ((⋃ q, KA q) ∪ ⋃ q, KB q) = _
  rw [← hAu, ← hBu, show {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ PA ∪ PB} =
    {s | s.1 ∈ PA} ∪ {s | s.1 ∈ PB} from rfl, biUnion_union]
  simp only [union_assoc, union_comm, union_left_comm]

end DiscEmbedding
