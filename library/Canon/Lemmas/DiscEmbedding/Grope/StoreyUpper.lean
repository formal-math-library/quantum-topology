/-
The upper parts of a storey.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBody
import Canon.Lemmas.DiscEmbedding.Grope.StoreyConnected
import Canon.Lemmas.FundamentalGroup.ThinNeighbourhood
import Canon.Lemmas.Port.Topology.FundamentalGroupFG

/-!
# The upper parts of a storey

Cut a storey at a depth `j ≥ 1`: above are the stages from depth `j` on with the caps, below the
stages of smaller depth. The upper part misses what the storey is built on, the next upper part
misses the lower one, the body is negligible off the lower part and off anything missing the
upper one, and loops of the upper part die as soon as the double point loops of the caps do.

## Main definitions and results

* `DiscEmbedding.IsUpperPart`: what is known about such a cut.
* `DiscEmbedding.IsTopStage`: the stage under a family of caps.
* `DiscEmbedding.IsUpperCut`: sets which are the upper parts of a storey at all depths.
* `DiscEmbedding.TubedDiscs.isUpperCut_stage`: the upper parts over one more stage.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A cut of a storey `S` over `X` with caps `P` and body `G` into the upper part `K`, caps
included, and the lower part `L`. -/
structure IsUpperPart (J : ModelWithCorners ℝ EM HM) (X : Set M)
    (P : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (S G K L : Set M) : Prop where
  /-- The upper part is compact. -/
  isCompact : IsCompact K
  /-- It is locally path connected. -/
  locallyPathConnected : LocallyPathConnectedSpace ↥K
  /-- The lower part is closed. -/
  isClosed : IsClosed L
  /-- The upper part lies in the storey. -/
  subset : K ⊆ S
  /-- The lower part lies in the body. -/
  lower_subset : L ⊆ G
  /-- It misses what the storey is built on. -/
  disjoint : Disjoint K X
  /-- It holds the caps. -/
  caps : ∀ d ∈ P, d.2.support ⊆ K
  /-- The body is negligible off the lower part and off what misses the upper one. -/
  negligible : ∀ Z : Set M, IsClosed Z → Disjoint Z K → IsNegligible (J.interior M \ (Z ∪ L)) G
  /-- Its loops die with the double point loops of the caps. -/
  null : ∀ W : Set M, IsOpen W → K ⊆ W → (∀ d ∈ P, d.2.HasNullDoubleLoops W) →
    ∀ (x : ↥W) (γ : Path x x), (∀ t, (γ t : M) ∈ K) → γ.Homotopic (Path.refl x)

/-- The stage `T` carries the caps `D` of the storey `S` over `X` with caps `P` on its sockets `s`
and other caps on its other sockets. -/
structure IsTopStage (J : ModelWithCorners ℝ EM HM) (X : Set M)
    (P : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (S : Set M) {κ' : Type u}
    (T : TubedDiscs J M κ') (s : Bool) (D : PlumbedDiscs J M {pq // pq ∈ T.pairs}) : Prop where
  /-- There are finitely many roots. -/
  finite : Finite κ'
  /-- The caps are a family of the storey. -/
  mem : (⟨_, D⟩ : Σ ι : Type u, PlumbedDiscs J M ι) ∈ P
  /-- They leave the sockets `s`. -/
  collar : ∀ q, D.HasCollar q (T.socket s q)
  /-- A family of the storey leaves the other sockets. -/
  partner : ∃ D' : PlumbedDiscs J M {pq // pq ∈ T.pairs},
    (⟨_, D'⟩ : Σ ι : Type u, PlumbedDiscs J M ι) ∈ P ∧ ∀ q, D'.HasCollar q (T.socket (!s) q)
  /-- The stage is in the body. -/
  stage_subset : (⋃ i, T.stage i) ⊆ storeyBody P S
  /-- Its tori miss what the storey is built on. -/
  punctured_disjoint : ∀ pq ∈ T.pairs, Disjoint (T.punctured pq) X
  /-- The rest of the body is closed and misses its tori. -/
  rest : ∃ R : Set M, IsClosed R ∧ R ⊆ storeyBody P S ∧
    storeyBody P S ⊆ (⋃ i, T.stage i) ∪ R ∧ ∀ pq ∈ T.pairs, Disjoint (T.punctured pq) R
  /-- The other caps meet its tori only in the other sockets. -/
  others : ∀ e ∈ P, e ≠ ⟨_, D⟩ → ∀ q : {pq // pq ∈ T.pairs},
    e.2.support ∩ T.punctured q.1 ⊆ range fun t : ℝ => T.socket (!s) q ((t : ℂ), 0)

/-- The sets `K j` are upper parts of a storey `S` of height `n` over `X` with caps `P` at the
depths `j` from `1` to `n`: each next one is in the one before and misses the lower part under it,
and below each family of caps is a stage in the upper parts, off the lower ones. -/
def IsUpperCut (J : ModelWithCorners ℝ EM HM) (X : Set M)
    (P : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (S : Set M) (n : ℕ) (K : ℕ → Set M) : Prop :=
  ∃ L : ℕ → Set M,
    (∀ j, 1 ≤ j → j ≤ n → IsUpperPart J X P S (storeyBody P S) (K j) (L j)) ∧
    (∀ j, 1 ≤ j → j < n → K (j + 1) ⊆ K j ∧ Disjoint (K (j + 1)) (L j)) ∧
    ∀ d ∈ P, 1 ≤ n → ∃ (κ' : Type u) (T : TubedDiscs J M κ') (s : Bool)
      (D : PlumbedDiscs J M {pq // pq ∈ T.pairs}), d = ⟨_, D⟩ ∧ IsTopStage J X P S T s D ∧
      ∀ j, 1 ≤ j → j < n → ∀ pq ∈ T.pairs,
        T.punctured pq ⊆ K j ∧ Disjoint (T.punctured pq) (L j)

/-- Off the lower part, in an open set `V` off the body together with an open set `N` about the
upper part, the body is negligible. -/
theorem IsUpperPart.isNegligible_union {X S G K L : Set M}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (a : IsUpperPart J X P S G K L) {V N : Set M}
    (hV : IsOpen V) (hVi : V ⊆ J.interior M) (hVG : Disjoint V G) (hN : IsOpen N) (hKN : K ⊆ N)
    (hNi : N ⊆ J.interior M) : IsNegligible (V ∪ N \ L) G := by
  have heq : J.interior M \ ((V ∪ N)ᶜ ∪ L) = V ∪ N \ L := by
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_compl_iff, not_or]
    refine ⟨fun h => (em (y ∈ V)).imp_right fun hy => ⟨not_imp_comm.1 (fun hn => ?_) h.2.1, h.2.2⟩,
      ?_⟩
    · exact ⟨hy, hn⟩
    rintro (h | ⟨h, h'⟩)
    exacts [⟨hVi h, fun hh => hh.1 h, fun hL => disjoint_left.1 hVG h (a.lower_subset hL)⟩,
      ⟨hNi h, fun hh => hh.2 h, h'⟩]
  exact heq ▸ a.negligible _ (hV.union hN).isClosed_compl
    (disjoint_left.2 fun y hy hyK => hy (Or.inr (hKN hyK)))

/-- A path in a finite disjoint union of closed sets stays in one of them. -/
theorem exists_forall_mem_of_pairwise_disjoint {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    [Finite ι] {K : ι → Set Y} (hK : ∀ i, IsClosed (K i)) (hd : Pairwise (Disjoint on K))
    {x y : Y} (γ : Path x y) (hγ : ∀ t, γ t ∈ ⋃ i, K i) : ∃ i, ∀ t, γ t ∈ K i := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ 0)
  have hc : γ ⁻¹' K i = (γ ⁻¹' ⋃ j : {j // j ≠ i}, K j)ᶜ := by
    ext t
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists, Subtype.forall]
    refine ⟨fun h j hj h' => disjoint_left.1 (hd hj) h' h, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hγ t)
    exact (not_imp_comm.1 (fun hne : j ≠ i => fun h' => h j hne h') (not_not.2 hj)) ▸ hj
  have hopen : IsOpen (γ ⁻¹' K i) := hc ▸
    ((isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hK j).preimage
      γ.continuous).isOpen_compl
  exact ⟨i, fun t => (IsClopen.eq_univ ⟨(hK i).preimage γ.continuous, hopen⟩ ⟨0, hi⟩).superset
    (mem_univ t)⟩

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

omit [T2Space M] [CompleteSpace EM] [LocallyPathConnectedSpace M] in
/-- In an open set small loops are null-homotopic. -/
theorem exists_nhds_loops_null (J : ModelWithCorners ℝ EM HM) {W : Set M} (hW : IsOpen W)
    (x : ↥W) : ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a) := by
  obtain ⟨B, hBW, hB, hxB, hBs⟩ :=
    Port.exists_isOpen_isSimplyConnected_subset J (x : M) W (hW.mem_nhds x.2)
  exact ⟨Subtype.val ⁻¹' B, (hB.preimage continuous_subtype_val).mem_nhds hxB, fun a l hl =>
    FundamentalGroup.homotopic_of_subset_isSimplyConnected hBs hBW l _ hl
      fun _ => by simpa using hl 0⟩

/-- Above the first stages: the two families of sub-storeys on their sockets, in pairs meeting
in one point. -/
theorem TubedDiscs.exists_isUpperPart_one {κ : Type u} [Finite κ] (T : TubedDiscs J M κ)
    {X : Set M} {n : ℕ} {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {A B : Set M}
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hA : IsStorey J (X ∪ ⋃ j, T.stage j) (T.socket true) n PA A)
    (hB : IsStorey J ((X ∪ ⋃ j, T.stage j) ∪ A) (T.socket false) n PB B) :
    IsUpperPart J X (PA ∪ PB) ((⋃ j, T.stage j) ∪ A ∪ B)
      ((⋃ j, T.stage j) ∪ storeyBody PA A ∪ storeyBody PB B) (A ∪ B) (⋃ j, T.stage j) := by
  have hmisX : ∀ (s : Bool) (q : {pq // pq ∈ T.pairs}) (t : ℝ),
      T.socket s q ((t : ℂ), 0) ∉ X := fun s q t => disjoint_left.1 (hoff _ q.2)
    (Or.inr (T.core_socket_subset s q ⟨t, rfl⟩).1)
  obtain ⟨hGAc, -, hAcaps, hAG⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
  obtain ⟨hGBc, -, hBcaps, hBG⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
  refine
    { isCompact := hA.isCompact.union hB.isCompact
      locallyPathConnected := locallyPathConnected_union hA.isCompact hA.locallyPathConnected
        hB.isCompact hB.locallyPathConnected
      isClosed := isClosed_iUnion_of_finite fun j => T.isClosed_stage j
      subset := union_subset (subset_union_right.trans subset_union_left) subset_union_right
      lower_subset := subset_union_left.trans subset_union_left
      disjoint := disjoint_left.2 fun y hy hyX => ?_
      caps := fun d hd => hd.elim (fun h => (hAcaps d h).2.2.trans subset_union_left)
        fun h => (hBcaps d h).2.2.trans subset_union_right
      negligible := fun Z hZ hd => ?_
      null := fun W hW hKW hnull x γ hγ => ?_ }
  · obtain hy | hy := hy
    · obtain ⟨q, t, rfl⟩ := mem_iUnion.1 (hA.inter_eq_cores.subset ⟨hy, Or.inl hyX⟩)
      exact hmisX true q t hyX
    · obtain ⟨q, t, rfl⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hy, Or.inl (Or.inl hyX)⟩)
      exact hmisX false q t hyX
  · obtain ⟨hA', hB'⟩ :=
      T.isNegligible_children hA hB hGAc hGBc sdiff_subset sdiff_subset hAG hBG hZ hd
    refine IsNegligible.union_children (isNegligible_of_disjoint ?_) ?_ ?_
    · exact disjoint_left.2 fun y hy h => hy.2 (Or.inr h)
    · rwa [union_assoc, union_self]
    · rwa [union_assoc Z, union_self]
  obtain ⟨KA, hAeq, hAd, hAKc, hAX, -, -, -, hAn⟩ := hA.exists_components
  obtain ⟨KB, hBeq, hBd, hBKc, hBX, -, -, -, hBn⟩ := hB.exists_components
  have hloc := exists_nhds_loops_null J hW
  have hAW : A ⊆ W := subset_union_left.trans hKW
  have hBW : B ⊆ W := subset_union_right.trans hKW
  have hKA : ∀ q, KA q ⊆ A := fun q => hAeq ▸ subset_iUnion KA q
  have hKB : ∀ q, KB q ⊆ B := fun q => hBeq ▸ subset_iUnion KB q
  -- the two sub-storeys meet only at the crossing of two sockets
  have hmeet : ∀ q q' y, y ∈ KA q → y ∈ KB q' →
      q = q' ∧ y = T.socket true q ((0 : ℝ), 0) := fun q q' y hy hy' => by
    obtain ⟨t, rfl⟩ : y ∈ range fun t : ℝ => T.socket false q' ((t : ℂ), 0) :=
      (hBX q').subset ⟨hy', Or.inr (hKA q hy)⟩
    have hp : T.socket false q' ((t : ℂ), 0) ∈ T.punctured q'.1 :=
      (T.core_socket_subset false q' ⟨t, rfl⟩).1
    obtain ⟨s, hs⟩ : T.socket false q' ((t : ℂ), 0) ∈
        range fun s : ℝ => T.socket true q ((s : ℂ), 0) :=
      (hAX q).subset ⟨hy, Or.inr (mem_iUnion.2 ⟨_, T.mem_stage_iff.2
        (Or.inr ⟨_, q'.2, rfl, Or.inr hp⟩)⟩)⟩
    have hs' : T.socket true q ((s : ℂ), 0) ∈ T.punctured q.1 :=
      (T.core_socket_subset true q ⟨s, rfl⟩).1
    obtain rfl : q = q' := Subtype.ext
      (T.eq_of_mem_tube_or_punctured q.2 q'.2 (Or.inr hs') (Or.inr (by rwa [← hs] at hp)))
    refine ⟨rfl, hs.symm.trans ?_⟩
    simp only [T.socket_core_apply] at hs
    obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 ((T.isTube_torus _ q.2).eq_iff _ _ |>.1 hs).2
    simp at hm
    simp only [T.socket_core_apply]
    refine ((T.isTube_torus _ q.2).eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ⟨⟨m, ?_⟩, 0, by simp⟩⟩
    simp
    linarith
  set Kc : {pq // pq ∈ T.pairs} → Set ↥W := fun q => Subtype.val ⁻¹' (KA q ∪ KB q)
  have hpiece : ∀ q, LoopNullPiece (Kc q) := fun q => by
    have hA1 := hAn W hloc hAW (fun d hd => hnull d (Or.inl hd)) q
    have hB1 := hBn W hloc hBW (fun d hd => hnull d (Or.inr hd)) q
    refine hA1.union hloc hB1 ?_
    have h0A : T.socket true q ((0 : ℝ), 0) ∈ KA q := ((hAX q).superset ⟨0, rfl⟩).1
    have h0B : T.socket true q ((0 : ℝ), 0) ∈ KB q := by
      rw [show T.socket true q ((0 : ℝ), 0) = T.socket false q ((0 : ℝ), 0) by
        rw [T.socket_core_apply, T.socket_core_apply]; simp]
      exact ((hBX q).superset ⟨(0 : ℝ), rfl⟩).1
    have : (Subtype.val ⁻¹' KA q ∩ Subtype.val ⁻¹' KB q : Set ↥W) =
        {⟨T.socket true q ((0 : ℝ), 0), hAW (hKA q h0A)⟩} :=
      Subset.antisymm (fun z hz => Subtype.ext (hmeet q q z hz.1 hz.2).2)
        (singleton_subset_iff.2 ⟨h0A, h0B⟩)
    exact this.symm ▸ isPathConnected_singleton _
  obtain ⟨q, hq⟩ := exists_forall_mem_of_pairwise_disjoint
    (K := Kc) (fun q => ((hAKc q).union (hBKc q)).isClosed.preimage continuous_subtype_val)
    (fun q q' hne => disjoint_left.2 fun z hz hz' => by
      obtain hz | hz := hz <;> obtain hz' | hz' := hz'
      exacts [disjoint_left.1 (hAd hne) hz hz', hne (hmeet q q' _ hz hz').1,
        hne (hmeet q' q _ hz' hz).1.symm, disjoint_left.1 (hBd hne) hz hz'])
    γ fun t => by
      obtain h | h := hγ t
      · obtain ⟨q, hq⟩ := mem_iUnion.1 (hAeq.subset h)
        exact mem_iUnion.2 ⟨q, Or.inl hq⟩
      · obtain ⟨q, hq⟩ := mem_iUnion.1 (hBeq.subset h)
        exact mem_iUnion.2 ⟨q, Or.inr hq⟩
  exact (hpiece q).homotopic hq fun _ => by simpa using hq 0

/-- A stage with caps on all sockets is their top stage. -/
theorem TubedDiscs.exists_isTopStage_one {κ : Type u} [Finite κ] (T : TubedDiscs J M κ)
    {X : Set M} {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {A B : Set M}
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hA : IsStorey J (X ∪ ⋃ j, T.stage j) (T.socket true) 0 PA A)
    (hB : IsStorey J ((X ∪ ⋃ j, T.stage j) ∪ A) (T.socket false) 0 PB B)
    (hbody : storeyBody (PA ∪ PB) ((⋃ j, T.stage j) ∪ A ∪ B) =
      (⋃ j, T.stage j) ∪ storeyBody PA A ∪ storeyBody PB B)
    {d : Σ ι : Type u, PlumbedDiscs J M ι} (hd : d ∈ PA ∪ PB) :
    ∃ (s : Bool) (D : PlumbedDiscs J M {pq // pq ∈ T.pairs}), d = ⟨_, D⟩ ∧
      IsTopStage J X (PA ∪ PB) ((⋃ j, T.stage j) ∪ A ∪ B) T s D := by
  have hinA := hA.inter_eq_cores
  have hinB := hB.inter_eq_cores
  obtain ⟨-, -, -, hAnear⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
  obtain ⟨-, -, -, hBnear⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
  cases hA with
  | caps DA hXA hCA hDA =>
  cases hB with
  | caps DB hXB hCB hDB =>
  have hcores : ∀ (s : Bool), (⋃ q, range fun t : ℝ => T.socket s q ((t : ℂ), 0)) ⊆
      ⋃ j, T.stage j := fun s => iUnion_subset fun q y hy => mem_iUnion.2
    ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset s q hy).1⟩)⟩
  -- the bodies of single caps are their rims, in the stage
  have hrims : ∀ (s : Bool) (D : PlumbedDiscs J M {pq // pq ∈ T.pairs}),
      (∀ q, D.HasCollar q (T.socket s q)) →
        storeyBody {(⟨_, D⟩ : Σ ι : Type u, PlumbedDiscs J M ι)} D.support ⊆ ⋃ j, T.stage j := by
    rintro s D hD y ⟨hy, hno⟩
    obtain ⟨q, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain h1 | h1 := (mem_closedBall_zero_iff.1 hx).lt_or_eq
    · refine absurd ?_ hno
      exact mem_iUnion₂.2 ⟨(⟨_, D⟩ : Σ ι : Type u, PlumbedDiscs J M ι), rfl,
        mem_iUnion.2 ⟨q, x, mem_ball_zero_iff.2 h1, rfl⟩⟩
    · exact hcores s (mem_iUnion.2 ⟨q, (hD q).rim_eq.subset
        ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩⟩)
  have hstage : (⋃ j, T.stage j) ⊆ storeyBody
      ({⟨_, DA⟩} ∪ {⟨_, DB⟩}) ((⋃ j, T.stage j) ∪ DA.support ∪ DB.support) :=
    hbody ▸ subset_union_left.trans subset_union_left
  have hcov : storeyBody ({⟨_, DA⟩} ∪ {⟨_, DB⟩})
      ((⋃ j, T.stage j) ∪ DA.support ∪ DB.support) ⊆ (⋃ j, T.stage j) ∪ ∅ :=
    (union_empty (⋃ j, T.stage j)).symm ▸ hbody ▸
      union_subset (union_subset subset_rfl (hrims true DA hCA)) (hrims false DB hCB)
  have hpst : ∀ q : {pq // pq ∈ T.pairs}, T.punctured q.1 ⊆ ⋃ j, T.stage j := fun q y hy =>
    mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr hy⟩)⟩
  obtain rfl | rfl := hd
  · exact ⟨true, DA, rfl,
      { finite := inferInstance
        mem := Or.inl rfl
        collar := hCA
        partner := ⟨DB, Or.inr rfl, hCB⟩
        stage_subset := hstage
        punctured_disjoint := fun pq h => (hoff pq h).mono_left subset_union_right
        rest := ⟨∅, isClosed_empty, empty_subset _, hcov, fun _ _ => disjoint_empty _⟩
        others := by
          rintro e (rfl | rfl) hne q
          · exact absurd rfl hne
          · exact fun y hy => T.mem_core_socket_of_mem_punctured hy.2
              (hinB.subset ⟨hy.1, Or.inl (Or.inr (hpst q hy.2))⟩) }⟩
  · exact ⟨false, DB, rfl,
      { finite := inferInstance
        mem := Or.inr rfl
        collar := hCB
        partner := ⟨DA, Or.inl rfl, hCA⟩
        stage_subset := hstage
        punctured_disjoint := fun pq h => (hoff pq h).mono_left subset_union_right
        rest := ⟨∅, isClosed_empty, empty_subset _, hcov, fun _ _ => disjoint_empty _⟩
        others := by
          rintro e (rfl | rfl) hne q
          · exact fun y hy => T.mem_core_socket_of_mem_punctured hy.2
              (hinA.subset ⟨hy.1, Or.inr (hpst q hy.2)⟩)
          · exact absurd rfl hne }⟩

/-- **Cutting over one more stage.**  Upper parts of the two sub-storeys on the sockets of a stage
give the upper parts of the storey: the sub-storeys and the unions of their parts. -/
theorem TubedDiscs.isUpperCut_stage {κ : Type u} [Finite κ] (T : TubedDiscs J M κ) {X : Set M}
    {n : ℕ} {PA PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {A B : Set M}
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hA : IsStorey J (X ∪ ⋃ j, T.stage j) (T.socket true) n PA A)
    (hB : IsStorey J ((X ∪ ⋃ j, T.stage j) ∪ A) (T.socket false) n PB B) {K KA KB : ℕ → Set M}
    (hcA : IsUpperCut J (X ∪ ⋃ j, T.stage j) PA A n KA)
    (hcB : IsUpperCut J ((X ∪ ⋃ j, T.stage j) ∪ A) PB B n KB) (hK1 : K 1 = A ∪ B)
    (hK : ∀ m, 1 ≤ m → K (m + 1) = KA m ∪ KB m) :
    IsUpperCut J X (PA ∪ PB) ((⋃ j, T.stage j) ∪ A ∪ B) (n + 1) K := by
  obtain ⟨LA, hKA, hKAs, hKAt⟩ := hcA
  obtain ⟨LB, hKB, hKBs, hKBt⟩ := hcB
  unfold IsUpperCut
  obtain ⟨hGAc, -, hAcaps, -⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
  obtain ⟨hGBc, -, hBcaps, -⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
  have hbody := T.storeyBody_stage hB (fun d hd => (hAcaps d hd).2) fun d hd => (hBcaps d hd).2
  have hone := T.exists_isUpperPart_one hoff hA hB
  rw [hbody]
  have hst : IsClosed (⋃ j, T.stage j) := isClosed_iUnion_of_finite fun j => T.isClosed_stage j
  -- deeper parts of the first sub-storey miss the second one
  have hAB : ∀ m, 1 ≤ m → m ≤ n → Disjoint (KA m) B := fun m h1 h2 => disjoint_left.2
    fun y hy hyB => by
      obtain ⟨q, t, rfl⟩ := mem_iUnion.1
        (hB.inter_eq_cores.subset ⟨hyB, Or.inr ((hKA m h1 h2).subset hy)⟩)
      exact disjoint_left.1 (hKA m h1 h2).disjoint hy (Or.inr (mem_iUnion.2
        ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl,
          Or.inr (T.core_socket_subset false q ⟨t, rfl⟩).1⟩)⟩))
  have hLA : ∀ m, 1 ≤ m → m ≤ n → LA m ⊆ A := fun m h1 h2 =>
    (hKA m h1 h2).lower_subset.trans sdiff_subset
  have hLB : ∀ m, 1 ≤ m → m ≤ n → LB m ⊆ B := fun m h1 h2 =>
    (hKB m h1 h2).lower_subset.trans sdiff_subset
  refine ⟨fun j => if j = 1 then ⋃ i, T.stage i else (⋃ i, T.stage i) ∪ LA (j - 1) ∪ LB (j - 1),
    fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun d hd _ => ?_⟩
  · obtain rfl | hj := h1.eq_or_lt
    · simpa [hK1] using hone
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hm2 : m ≤ n := by omega
    simp only [show ¬ m + 1 = 1 by omega, if_false, Nat.add_sub_cancel, hK m hm1]
    have a := hKA m hm1 hm2
    have b := hKB m hm1 hm2
    exact
      { isCompact := a.isCompact.union b.isCompact
        locallyPathConnected := locallyPathConnected_union a.isCompact a.locallyPathConnected
          b.isCompact b.locallyPathConnected
        isClosed := (hst.union a.isClosed).union b.isClosed
        subset := union_subset (a.subset.trans (subset_union_right.trans subset_union_left))
          (b.subset.trans subset_union_right)
        lower_subset := union_subset_union (union_subset_union_right _ a.lower_subset)
          b.lower_subset
        disjoint := (a.disjoint.mono_right subset_union_left).union_left
          (b.disjoint.mono_right (subset_union_left.trans subset_union_left))
        caps := fun d hd => hd.elim (fun h => (a.caps d h).trans subset_union_left)
          fun h => (b.caps d h).trans subset_union_right
        negligible := fun Z hZ hd => by
          obtain ⟨hdA, hdB⟩ := disjoint_union_right.1 hd
          refine IsNegligible.union_children
            (isNegligible_of_disjoint (disjoint_left.2 fun y hy h =>
              hy.2 (Or.inr (Or.inl (Or.inl h))))) ?_ ?_
          · have := a.negligible (Z ∪ (⋃ i, T.stage i) ∪ LB m) ((hZ.union hst).union b.isClosed)
              ((hdA.union_left (a.disjoint.mono_right subset_union_right).symm).union_left
                ((hAB m hm1 hm2).mono_right (hLB m hm1 hm2)).symm)
            rwa [show Z ∪ ((⋃ i, T.stage i) ∪ LA m ∪ LB m) ∪ ⋃ i, T.stage i =
              Z ∪ (⋃ i, T.stage i) ∪ LB m ∪ LA m by ext y; simp only [mem_union]; tauto]
          · have := b.negligible (Z ∪ (⋃ i, T.stage i) ∪ LA m ∪ storeyBody PA A)
              (((hZ.union hst).union a.isClosed).union hGAc)
              (((hdB.union_left (b.disjoint.mono_right
                (subset_union_right.trans subset_union_left)).symm).union_left
                (b.disjoint.mono_right
                  ((hLA m hm1 hm2).trans subset_union_right)).symm).union_left
                (b.disjoint.mono_right (sdiff_subset.trans subset_union_right)).symm)
            rwa [show Z ∪ ((⋃ i, T.stage i) ∪ LA m ∪ LB m) ∪ (⋃ i, T.stage i) ∪
                storeyBody PA A = Z ∪ (⋃ i, T.stage i) ∪ LA m ∪ storeyBody PA A ∪ LB m by
              ext y; simp only [mem_union]; tauto]
        null := fun W hW hKW hnull x γ hγ => by
          obtain ⟨s, hs⟩ := exists_forall_mem_of_pairwise_disjoint
            (K := fun s : Bool => Subtype.val ⁻¹' (if s then KA m else KB m))
            (fun s => by
              cases s
              exacts [b.isCompact.isClosed.preimage continuous_subtype_val,
                a.isCompact.isClosed.preimage continuous_subtype_val])
            (by
              have h' : Disjoint (KA m) (KB m) := (hAB m hm1 hm2).mono_right b.subset
              rintro (_ | _) (_ | _) hne <;>
                first | exact absurd rfl hne | exact (h'.preimage _).symm | exact h'.preimage _)
            γ fun t => by
              obtain h | h := hγ t
              exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩]
          cases s
          · exact b.null W hW (subset_union_right.trans hKW) (fun d hd => hnull d (Or.inr hd))
              x γ hs
          · exact a.null W hW (subset_union_left.trans hKW) (fun d hd => hnull d (Or.inl hd))
              x γ hs }
  · obtain rfl | hj := h1.eq_or_lt
    · have a := hKA 1 le_rfl (by omega)
      have b := hKB 1 le_rfl (by omega)
      simp only [if_true, hK1, hK 1 le_rfl]
      exact ⟨union_subset_union a.subset b.subset,
        (a.disjoint.mono_right subset_union_right).union_left
          (b.disjoint.mono_right (subset_union_right.trans subset_union_left))⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    simp only [show ¬ m + 1 = 1 by omega, if_false, Nat.add_sub_cancel, hK m hm1,
      hK (m + 1) (by omega)]
    obtain ⟨hsA, hdA⟩ := hKAs m hm1 (by omega)
    obtain ⟨hsB, hdB⟩ := hKBs m hm1 (by omega)
    have a := hKA (m + 1) (by omega) (by omega)
    have b := hKB (m + 1) (by omega) (by omega)
    refine ⟨union_subset_union hsA hsB, ((a.disjoint.mono_right subset_union_right).union_right
      hdA).union_right ((hAB (m + 1) (by omega) (by omega)).mono_right
        (hLB m hm1 (by omega))) |>.union_left ?_⟩
    exact ((b.disjoint.mono_right (subset_union_right.trans subset_union_left)).union_right
      (b.disjoint.mono_right ((hLA m hm1 (by omega)).trans subset_union_right))).union_right hdB
  · -- the stage under the caps `d`
    have hstA : ∀ {y}, y ∈ A → y ∈ B → y ∈ ⋃ i, T.stage i := fun {y} hyA hyB => by
      obtain ⟨q, t, rfl⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hyB, Or.inr hyA⟩)
      exact mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl,
        Or.inr (T.core_socket_subset false q ⟨t, rfl⟩).1⟩)⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · obtain ⟨s, D, hdD, htop⟩ := T.exists_isTopStage_one hoff hA hB hbody hd
      exact ⟨κ, T, s, D, hdD, htop, fun j h1 h2 => absurd h2 (by omega)⟩
    obtain hd | hd := hd
    · obtain ⟨κ', T', s, D, rfl, htop, hj⟩ := hKAt d hd hn
      obtain ⟨R, hR, hRsub, hRcov, hRd⟩ := htop.rest
      have hp : ∀ pq ∈ T'.pairs, T'.punctured pq ⊆ A := fun pq h y hy => sdiff_subset
        (htop.stage_subset (mem_iUnion.2 ⟨_, T'.mem_stage_iff.2 (Or.inr ⟨_, h, rfl, Or.inr hy⟩)⟩))
      have hmissB : ∀ pq ∈ T'.pairs, Disjoint (T'.punctured pq) B := fun pq h =>
        disjoint_left.2 fun y hy hyB => disjoint_left.1 (htop.punctured_disjoint pq h) hy
          (Or.inr (hstA (hp pq h hy) hyB))
      refine ⟨κ', T', s, D, rfl,
        { finite := htop.finite
          mem := Or.inl htop.mem
          collar := htop.collar
          partner := htop.partner.imp fun D' h => ⟨Or.inl h.1, h.2⟩
          stage_subset := hbody ▸ htop.stage_subset.trans
            (subset_union_right.trans subset_union_left)
          punctured_disjoint := fun pq h =>
            (htop.punctured_disjoint pq h).mono_right subset_union_left
          rest := ⟨R ∪ (⋃ i, T.stage i) ∪ storeyBody PB B, (hR.union hst).union hGBc,
            hbody ▸ union_subset (union_subset (hRsub.trans
              (subset_union_right.trans subset_union_left))
              (subset_union_left.trans subset_union_left)) subset_union_right,
            hbody ▸ union_subset (union_subset (fun y hy => Or.inr (Or.inl (Or.inr hy)))
              fun y hy => (hRcov hy).imp_right fun h => Or.inl (Or.inl h))
              fun y hy => Or.inr (Or.inr hy),
            fun pq h => ((hRd pq h).union_right ((htop.punctured_disjoint pq h).mono_right
              subset_union_right)).union_right ((hmissB pq h).mono_right sdiff_subset)⟩
          others := fun e he hne q => he.elim (fun he => htop.others e he hne q) fun he y hy =>
            absurd ((hBcaps e he).2.2 hy.1) (disjoint_left.1 (hmissB q.1 q.2) hy.2) },
        fun j h1 h2 pq hpq => ?_⟩
      obtain rfl | hj' := h1.eq_or_lt
      · simp only [if_true, hK1]
        exact ⟨(hp pq hpq).trans subset_union_left,
          (htop.punctured_disjoint pq hpq).mono_right subset_union_right⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      simp only [show ¬ m + 1 = 1 by omega, if_false, Nat.add_sub_cancel, hK m (by omega)]
      obtain ⟨hs1, hs2⟩ := hj m (by omega) (by omega) pq hpq
      exact ⟨hs1.trans subset_union_left, (((htop.punctured_disjoint pq hpq).mono_right
        subset_union_right).union_right hs2).union_right
          ((hmissB pq hpq).mono_right (hLB m (by omega) (by omega)))⟩
    · obtain ⟨κ', T', s, D, rfl, htop, hj⟩ := hKBt d hd hn
      obtain ⟨R, hR, hRsub, hRcov, hRd⟩ := htop.rest
      have hp : ∀ pq ∈ T'.pairs, T'.punctured pq ⊆ B := fun pq h y hy => sdiff_subset
        (htop.stage_subset (mem_iUnion.2 ⟨_, T'.mem_stage_iff.2 (Or.inr ⟨_, h, rfl, Or.inr hy⟩)⟩))
      refine ⟨κ', T', s, D, rfl,
        { finite := htop.finite
          mem := Or.inr htop.mem
          collar := htop.collar
          partner := htop.partner.imp fun D' h => ⟨Or.inr h.1, h.2⟩
          stage_subset := hbody ▸ htop.stage_subset.trans subset_union_right
          punctured_disjoint := fun pq h =>
            (htop.punctured_disjoint pq h).mono_right (subset_union_left.trans subset_union_left)
          rest := ⟨R ∪ (⋃ i, T.stage i) ∪ storeyBody PA A, (hR.union hst).union hGAc,
            hbody ▸ union_subset (union_subset (hRsub.trans subset_union_right)
              (subset_union_left.trans subset_union_left))
              (subset_union_right.trans subset_union_left),
            hbody ▸ union_subset (union_subset (fun y hy => Or.inr (Or.inl (Or.inr hy)))
              fun y hy => Or.inr (Or.inr hy))
              fun y hy => (hRcov hy).imp_right fun h => Or.inl (Or.inl h),
            fun pq h => ((hRd pq h).union_right ((htop.punctured_disjoint pq h).mono_right
              (subset_union_right.trans subset_union_left))).union_right
              ((htop.punctured_disjoint pq h).mono_right
                (sdiff_subset.trans subset_union_right))⟩
          others := fun e he hne q => he.elim (fun he y hy => absurd
            (Or.inr ((hAcaps e he).2.2 hy.1)) (disjoint_left.1
              (htop.punctured_disjoint q.1 q.2) hy.2)) fun he => htop.others e he hne q },
        fun j h1 h2 pq hpq => ?_⟩
      obtain rfl | hj' := h1.eq_or_lt
      · simp only [if_true, hK1]
        exact ⟨(hp pq hpq).trans subset_union_right, (htop.punctured_disjoint pq hpq).mono_right
          (subset_union_right.trans subset_union_left)⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      simp only [show ¬ m + 1 = 1 by omega, if_false, Nat.add_sub_cancel, hK m (by omega)]
      obtain ⟨hs1, hs2⟩ := hj m (by omega) (by omega) pq hpq
      exact ⟨hs1.trans subset_union_right, (((htop.punctured_disjoint pq hpq).mono_right
        (subset_union_right.trans subset_union_left)).union_right
          ((htop.punctured_disjoint pq hpq).mono_right ((hLA m (by omega) (by omega)).trans
            subset_union_right))).union_right hs2⟩

end DiscEmbedding
