/-
Disjoint spheres, none bounding a ball and no two parallel, are bounded in number.
-/
import Canon.Bridge.Proofs.KneserMilnor.DisjointCollars
import Canon.Bridge.Proofs.KneserMilnor.GaugeInvariant
import Canon.Bridge.Proofs.KneserMilnor.PlanarPieces
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Lemmas.Manifold3.SphereBicollar
import Canon.Lemmas.Manifold3.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Inward.Reflect

/-!
# Counting disjoint spheres by the non-planar parts

Disjoint collared spheres cut a compact manifold into pieces with two ends for each sphere.  A
planar piece has an end, since no compact open set embeds in space.  If it has one end, the sphere
there bounds a ball; if it has two ends at different spheres, these are parallel; if it has two
ends at one sphere, it fills a component with the collar.  Every other planar piece has three ends
or more, and the transports with values in the group of order two bound the spheres by the pieces,
so the spheres are bounded by the non-planar parts, the components and the classes of transports.

* `KneserMilnor.exists_bound_of_hasNonplanarParts`: the bound of Kneser and Haken for smooth
  spheres, from a bound on non-planar parts.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

/-- The height of a boundary sphere of a collar. -/
def lev (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The boundary spheres are at distance one from the middle. -/
theorem abs_lev (b : Bool) : |lev b| = 1 := by
  cases b <;> simp [lev]

private theorem lev_mul_self (b : Bool) : lev b * lev b = 1 := by
  cases b <;> simp [lev]

/-- A point of the unit sphere. -/
def pole : S2 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The unit sphere in space is connected. -/
theorem preconnectedSpace_sphere : PreconnectedSpace S2 :=
  Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_space (0 : E3) zero_le_one).isPreconnected

section Pieces

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {B : ι → S2 × ℝ → X}

/-- The piece at an end of a collar. -/
def endPiece (B : ι → S2 × ℝ → X) (e : ι × Bool) : Set X :=
  connectedComponentIn (cutComplement B) (B e.1 (pole, lev e.2))

variable (hB : ∀ i, IsOpenEmbedding (B i))
  (hd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))

include hB hd in
/-- The piece at an end is a piece. -/
theorem endPiece_mem (e : ι × Bool) : endPiece B e ∈ cutPieces B :=
  ⟨_, (collar_mem_cutComplement hB hd).2 (abs_lev _).ge, rfl⟩

include hB hd in
/-- The outer half of a collar lies in the piece at its end. -/
theorem collar_mem_endPiece {i : ι} {b : Bool} {p : S2 × ℝ} (h : 1 ≤ lev b * p.2) :
    B i p ∈ endPiece B (i, b) := by
  have := preconnectedSpace_sphere
  have hT : ({t : ℝ | 1 ≤ lev b * t}).OrdConnected := by
    cases b
    · simpa [lev, le_neg, ← Iic_def] using (ordConnected_Iic (a := (-1 : ℝ)))
    · simpa [lev, ← Ici_def] using (ordConnected_Ici (a := (1 : ℝ)))
  refine ((isPreconnected_univ.prod hT.isPreconnected).image (B i)
    (hB i).continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mk_mem_prod (mem_univ pole) ?_)) ?_
    (mem_image_of_mem _ (mk_mem_prod (mem_univ p.1) h))
  · show 1 ≤ lev b * lev b
    rw [lev_mul_self]
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    refine (collar_mem_cutComplement hB hd).2 ?_
    have := le_abs_self (lev b * q.2)
    rw [abs_mul, abs_lev, one_mul] at this
    exact le_trans hq this

/-- A piece lies off the open shells. -/
theorem piece_subset {P : Set X} (hP : P ∈ cutPieces B) :
    P ⊆ cutComplement B := by
  obtain ⟨y, -, rfl⟩ := hP
  exact connectedComponentIn_subset _ _

/-- A piece is the component of each of its points. -/
theorem piece_eq {P : Set X} (hP : P ∈ cutPieces B) {y : X} (hy : y ∈ P) :
    connectedComponentIn (cutComplement B) y = P := by
  obtain ⟨z, -, rfl⟩ := hP
  exact (connectedComponentIn_eq hy).symm

include hB hd in
/-- A collar meets a piece only outside its shell and only at an end of that piece. -/
theorem exists_end_of_mem {P : Set X} (hP : P ∈ cutPieces B) {i : ι} {p : S2 × ℝ}
    (hp : B i p ∈ P) : ∃ b, 1 ≤ lev b * p.2 ∧ endPiece B (i, b) = P := by
  have habs := (collar_mem_cutComplement hB hd).1 (piece_subset hP hp)
  obtain ⟨b, hb⟩ : ∃ b, 1 ≤ lev b * p.2 := by
    rcases le_abs.1 habs with h | h
    · exact ⟨true, by simpa [lev] using h⟩
    · exact ⟨false, by simpa [lev] using h⟩
  refine ⟨b, hb, ?_⟩
  rw [← piece_eq (endPiece_mem hB hd (i, b)) (collar_mem_endPiece hB hd hb), piece_eq hP hp]

variable [T2Space X] [CompactSpace X]

include hB in
omit [T2Space X] in
/-- A piece is compact. -/
theorem isCompact_piece {P : Set X} (hP : P ∈ cutPieces B) : IsCompact P := by
  refine (isClosed_of_closure_subset ?_).isCompact
  obtain ⟨y, hy, rfl⟩ := hP
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hy))
    (closure_minimal (connectedComponentIn_subset _ _) (isClosed_cutComplement hB))

variable [Fintype ι] [LocallyConnectedSpace X]

include hB hd in
omit [CompactSpace X] in
/-- A piece is open away from its boundary spheres. -/
theorem isOpen_piece_diff {P : Set X} (hP : P ∈ cutPieces B) :
    IsOpen (P \ ⋃ e ∈ {e | endPiece B e = P}, B e.1 '' (univ ×ˢ {lev e.2})) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set O : Set X := (⋃ i, B i '' (univ ×ˢ Icc (-1) 1))ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (hB i).continuous).isClosed).isOpen_compl
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hxO : x ∈ O := by
    simp only [O, mem_compl_iff, mem_iUnion, not_exists]
    rintro i ⟨p, ⟨-, hp⟩, rfl⟩
    obtain ⟨b, hb, he⟩ := exists_end_of_mem hB hd hP hx.1
    refine hx.2 (mem_biUnion (x := (i, b)) he ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩)
    show p.2 = lev b
    rw [mem_Icc] at hp
    cases b <;> simp only [lev, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> linarith [hp.1, hp.2]
  refine mem_of_superset (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxO)) ?_
  intro y hy
  refine ⟨subset_of_mem_cutPieces hP isPreconnected_connectedComponentIn ?_
    ⟨x, mem_connectedComponentIn hxO, hx.1⟩ hy, ?_⟩
  · intro z hz i hzi
    exact connectedComponentIn_subset _ _ hz
      (mem_iUnion.2 ⟨i, image_mono (prod_mono_right Ioo_subset_Icc_self) hzi⟩)
  · simp only [mem_iUnion, not_exists]
    rintro e - ⟨p, ⟨-, hp⟩, rfl⟩
    refine connectedComponentIn_subset _ _ hy (mem_iUnion.2 ⟨e.1, p, ⟨mem_univ _, ?_⟩, rfl⟩)
    rw [mem_singleton_iff] at hp
    exact abs_le.1 (hp ▸ (abs_lev e.2).le)

/-- The collar at an end, entering the piece there in its nonpositive half. -/
def endCollar (B : ι → S2 × ℝ → X) (e : ι × Bool) :
    S2 × Ioo (-1 : ℝ) 1 → X :=
  fun p => B e.1 (p.1, lev e.2 * (1 - (p.2 : ℝ) / 2))

include hB in
omit [T2Space X] [CompactSpace X] [Fintype ι] [LocallyConnectedSpace X] in
/-- The collar of an end is an open embedding. -/
theorem isOpenEmbedding_endCollar (e : ι × Bool) : IsOpenEmbedding (endCollar B e) := by
  have hl : lev e.2 ≠ 0 := fun h => by simpa [h] using abs_lev e.2
  let a : ℝ ≃ₜ ℝ := ((Homeomorph.mulRight₀ (-(1 / 2) : ℝ) (by norm_num)).trans
    (Homeomorph.addLeft 1)).trans (Homeomorph.mulLeft₀ _ hl)
  convert (hB e.1).comp (IsOpenEmbedding.id.prodMap
    (a.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)) using 1
  funext p
  show B e.1 (p.1, lev e.2 * (1 - (p.2 : ℝ) / 2)) =
    B e.1 (p.1, lev e.2 * (1 + (p.2 : ℝ) * -(1 / 2)))
  congr 2
  ring

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [Fintype ι] [LocallyConnectedSpace X] in
/-- The middle of the collar of an end is the boundary sphere there. -/
theorem middle_endCollar (e : ι × Bool) :
    middle (endCollar B e) = B e.1 '' (univ ×ˢ {lev e.2}) := by
  ext x
  simp [middle, endCollar]

include hB hd in
omit [T2Space X] [CompactSpace X] [Fintype ι] [LocallyConnectedSpace X] in
/-- The collar of an end enters its piece on the near half, unless the other end is there too. -/
theorem endCollar_mem_iff {P : Set X} (hP : P ∈ cutPieces B) {e : ι × Bool}
    (he : endPiece B e = P) (v : S2) (s : Ioo (-1 : ℝ) 1) :
    endCollar B e (v, s) ∈ P ↔ (s : ℝ) ≤ 0 := by
  refine ⟨fun h => ?_, fun h => he ▸ collar_mem_endPiece hB hd ?_⟩
  · have := (collar_mem_cutComplement hB hd).1 (piece_subset hP h)
    rw [abs_mul, abs_lev, one_mul, abs_of_pos (by linarith [s.2.2])] at this
    linarith
  · show 1 ≤ lev e.2 * (lev e.2 * (1 - (s : ℝ) / 2))
    rw [← mul_assoc, lev_mul_self, one_mul]
    linarith

include hB hd in
omit [T2Space X] [LocallyConnectedSpace X] in
/-- A homeomorphism moves one boundary sphere of every collar to the middle. -/
theorem exists_levels [T2Space X] (s : ι → Bool) :
    ∃ Φ : X ≃ₜ X, ∀ i, Φ '' (B i '' (univ ×ˢ {lev (s i)})) = range fun v => B i (v, 0) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hγ : ∀ b, ∃ γ : ℝ ≃ₜ ℝ, γ (lev b) = 0 ∧ ∀ t ∉ Icc (-2 : ℝ) 2, γ t = t := by
    rintro (_ | _)
    · obtain ⟨γ, h1, h2⟩ := exists_shift (b := 2) (t := -1) (u := 0) (by norm_num) (by norm_num)
        (by norm_num)
      exact ⟨γ, by simpa [lev] using h1, h2⟩
    · obtain ⟨γ, h1, h2⟩ := exists_shift (b := 2) (t := 0) (u := 1) (by norm_num) (by norm_num)
        (by norm_num)
      exact ⟨γ.symm, by simpa [lev] using γ.symm_apply_eq.2 h1.symm,
        fun t ht => γ.symm_apply_eq.2 (h2 t ht).symm⟩
  choose γ hγ0 hγid using hγ
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let j : ι × (S2 × ℝ) → X := fun q => B q.1 q.2
  have hjc : Continuous j := continuous_prod_of_discrete_left.2 fun i => (hB i).continuous
  have hji : Injective j := by
    rintro ⟨i, p⟩ ⟨k, q⟩ h
    obtain rfl : i = k := by
      by_contra hne
      exact disjoint_left.1 (hd hne) (mem_range_self p) ⟨q, h.symm⟩
    exact Prod.ext rfl ((hB i).injective h)
  have hjo : IsOpenMap j := by
    intro V hV
    have : j '' V = ⋃ i, B i '' ((fun p => (i, p)) ⁻¹' V) := by
      ext x
      simp [j]
    rw [this]
    exact isOpen_iUnion fun i => (hB i).isOpenMap _ (hV.preimage (by fun_prop))
  let g : ι × (S2 × ℝ) → ι × (S2 × ℝ) := fun q => (q.1, (q.2.1, γ (s q.1) q.2.2))
  have hg : Continuous g := continuous_prod_of_discrete_left.2 fun i =>
    continuous_const.prodMk (continuous_fst.prodMk ((γ (s i)).continuous.comp continuous_snd))
  have hgb : Bijective g := by
    refine ⟨fun ⟨i, v, t⟩ ⟨k, w, u⟩ h => ?_, fun ⟨i, v, t⟩ => ⟨(i, v, (γ (s i)).symm t), ?_⟩⟩
    · simp only [g, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      rw [(γ (s i)).injective h]
    · simp [g]
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_extend
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hjc hji hjo) hg hgb
    (isCompact_univ.prod ((isCompact_univ (X := S2)).prod (isCompact_Icc (a := -2) (b := 2))))
    fun q hq => by
      refine Prod.ext rfl (Prod.ext rfl (hγid _ _ fun h => hq ?_))
      exact ⟨mem_univ _, mem_univ _, h⟩
  refine ⟨Φ, fun i => ?_⟩
  have hv : ∀ v, Φ (B i (v, lev (s i))) = B i (v, 0) := fun v => by
    refine (hΦ (i, (v, lev (s i)))).trans ?_
    simp [j, g, hγ0]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
    obtain rfl : t = lev (s i) := ht
    exact ⟨v, (hv v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨(v, lev (s i)), ⟨mem_univ _, rfl⟩, rfl⟩, hv v⟩

include hB hd in
/-- A planar piece has an end. -/
theorem exists_end_of_isPlanar {P : Set X} (hP : P ∈ cutPieces B) (hPl : IsPlanar P) :
    ∃ e, endPiece B e = P := by
  by_contra hno
  have hopen := isOpen_piece_diff hB hd hP
  simp only [not_exists] at hno
  simp only [mem_ofPred_eq, hno, iUnion_of_empty, iUnion_empty, sdiff_empty] at hopen
  obtain ⟨U, hU, hPU, f, hf⟩ := hPl
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hne : (f '' P).Nonempty := by
    obtain ⟨y, hy, rfl⟩ := hP
    exact ⟨_, mem_image_of_mem f (mem_connectedComponentIn hy)⟩
  have hc := (isCompact_piece hB hP).image_of_continuousOn (hfc.mono hPU)
  have hu := IsClopen.eq_univ ⟨hc.isClosed, isOpen_image_of_domRestrict hf hPU hopen⟩ hne
  exact noncompact_univ E3 (hu ▸ hc)

include hB hd in
/-- The only end of a planar piece is at a sphere which bounds a ball. -/
private theorem boundsBall_of_one_end {P : Set X} (hP : P ∈ cutPieces B) (hPl : IsPlanar P)
    {e : ι × Bool} (he : ∀ e', endPiece B e' = P ↔ e' = e) :
    Manifold3.BoundsBall (range fun v => B e.1 (v, 0)) := by
  obtain ⟨Φ, hΦ⟩ := exists_levels hB hd fun _ => e.2
  rw [← hΦ e.1, ← middle_endCollar]
  refine Manifold3.Transport.boundsBall_image Φ (boundsBall_middle
    (isOpenEmbedding_endCollar hB e) (isCompact_piece hB hP) ?_ hPl
    (endCollar_mem_iff hB hd hP ((he e).2 rfl)) ?_)
  · obtain ⟨y, -, rfl⟩ := hP
    exact isPreconnected_connectedComponentIn
  · have := isOpen_piece_diff hB hd hP
    rw [middle_endCollar]
    simpa [he] using this

include hB hd in
/-- The two ends of a planar piece at different spheres make these parallel. -/
private theorem exists_parallel_of_two_ends {P : Set X} (hP : P ∈ cutPieces B)
    (hPl : IsPlanar P) {e₁ e₂ : ι × Bool} (hne : e₁.1 ≠ e₂.1)
    (he : ∀ e, endPiece B e = P ↔ e = e₁ ∨ e = e₂) :
    ∃ h : S2 × unitInterval → X, IsEmbedding h ∧
      (range fun v => h (v, 0)) = (range fun v => B e₁.1 (v, 0)) ∧
      (range fun v => h (v, 1)) = (range fun v => B e₂.1 (v, 0)) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_levels hB hd fun i => if i = e₁.1 then e₁.2 else e₂.2
  have hsub : ∀ e, range (endCollar B e) ⊆ range (B e.1) := fun e => by
    rintro _ ⟨p, rfl⟩
    exact mem_range_self _
  have hPc : IsPreconnected P := by
    obtain ⟨y, -, rfl⟩ := hP
    exact isPreconnected_connectedComponentIn
  obtain ⟨h, hh, h0, h1⟩ := exists_parallel_middle (isOpenEmbedding_endCollar hB e₁)
    (isOpenEmbedding_endCollar hB e₂) ((hd hne).mono (hsub e₁) (hsub e₂))
    (isCompact_piece hB hP) hPc hPl (endCollar_mem_iff hB hd hP ((he e₁).2 (Or.inl rfl)))
    (endCollar_mem_iff hB hd hP ((he e₂).2 (Or.inr rfl))) (by
      rw [middle_endCollar, middle_endCollar]
      simpa [he, iUnion_or, iUnion_union_distrib] using isOpen_piece_diff hB hd hP)
  refine ⟨Φ ∘ h, Φ.isEmbedding.comp hh, ?_, ?_⟩
  · rw [← hΦ e₁.1, if_pos rfl, ← middle_endCollar, ← h0, ← range_comp]
    rfl
  · rw [← hΦ e₂.1, if_neg (Ne.symm hne), ← middle_endCollar, ← h1, ← range_comp]
    rfl

include hB hd in
/-- A piece whose ends are both at one sphere fills a component with the collar. -/
private theorem connectedComponent_eq_of_self_ends {P : Set X} (hP : P ∈ cutPieces B) {i : ι}
    (he : ∀ e, endPiece B e = P ↔ e = (i, true) ∨ e = (i, false)) :
    connectedComponent (B i (pole, 0)) = P ∪ range (B i) := by
  have := preconnectedSpace_sphere
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set K := P ∪ range (B i)
  have hmem : B i (pole, 1) ∈ P := by
    rw [← (he (i, true)).2 (Or.inl rfl)]
    exact collar_mem_endPiece hB hd (by simp [lev])
  have hout : ∀ p : S2 × ℝ, 1 ≤ |p.2| → B i p ∈ P := fun p hp => by
    rcases le_abs.1 hp with h | h
    · rw [← (he (i, true)).2 (Or.inl rfl)]
      exact collar_mem_endPiece hB hd (by simpa [lev] using h)
    · rw [← (he (i, false)).2 (Or.inr rfl)]
      exact collar_mem_endPiece hB hd (by simpa [lev] using h)
  have hKc : IsPreconnected K := by
    refine IsPreconnected.union (B i (pole, 1)) hmem (mem_range_self _) ?_
      (isPreconnected_range (hB i).continuous)
    obtain ⟨y, -, rfl⟩ := hP
    exact isPreconnected_connectedComponentIn
  have hKcl : IsClosed K := by
    have : K = P ∪ B i '' (univ ×ˢ Icc (-1) 1) := by
      refine Subset.antisymm ?_ (union_subset_union_right _ (image_subset_range _ _))
      rintro x (hx | ⟨p, rfl⟩)
      · exact Or.inl hx
      · rcases le_total 1 |p.2| with h | h
        · exact Or.inl (hout p h)
        · exact Or.inr ⟨p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩
    rw [this]
    exact (isCompact_piece hB hP).isClosed.union
      ((isCompact_univ.prod isCompact_Icc).image (hB i).continuous).isClosed
  have hKo : IsOpen K := by
    have : K = (P \ ⋃ e ∈ {e | endPiece B e = P}, B e.1 '' (univ ×ˢ {lev e.2})) ∪ range (B i) := by
      refine Subset.antisymm ?_ (union_subset_union_left _ sdiff_subset)
      rintro x (hx | hx)
      · by_cases hlev : x ∈ ⋃ e ∈ {e | endPiece B e = P}, B e.1 '' (univ ×ˢ {lev e.2})
        · obtain ⟨e, hee, p, -, rfl⟩ := mem_iUnion₂.1 hlev
          refine Or.inr ?_
          rcases (he e).1 hee with rfl | rfl <;> exact mem_range_self _
        · exact Or.inl ⟨hx, hlev⟩
      · exact Or.inr hx
    rw [this]
    exact (isOpen_piece_diff hB hd hP).union (hB i).isOpen_range
  refine Subset.antisymm
    (IsClopen.connectedComponent_subset ⟨hKcl, hKo⟩ (Or.inr (mem_range_self _)))
    (hKc.subset_connectedComponent (Or.inr (mem_range_self _)))

end Pieces

section Count

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [LocallyPathConnectedSpace X]

/-- Collared spheres with disjoint ranges, none bounding a ball and no two parallel, are bounded
by the non-planar parts, the components and the classes of transports. -/
private theorem three_mul_le {k : ℕ} {B : Fin (k + 1) → S2 × ℝ → X}
    (hB : ∀ i, IsOpenEmbedding (B i))
    (hd : Pairwise fun i j => Disjoint (range (B i)) (range (B j))) {b : ℕ}
    (hb : ∀ n, HasNonplanarParts X n → n ≤ b) {κ : Type*} [Finite κ]
    (T : PathTransport X (Multiplicative (ZMod 2)) → κ)
    (hT : ∀ τ τ', T τ = T τ' → ∃ h, τ' = τ.gauge h)
    (hball : ∀ i, ¬Manifold3.BoundsBall (range fun v => B i (v, 0)))
    (hpar : Pairwise fun i j => ¬∃ h : S2 × unitInterval → X, IsEmbedding h ∧
      (range fun v => h (v, 0)) = (range fun v => B i (v, 0)) ∧
      (range fun v => h (v, 1)) = (range fun v => B j (v, 0))) :
    k + 1 ≤ 3 * (b + Nat.card (ConnectedComponents X) + Nat.card κ) := by
  classical
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have hfin := finite_cutPieces hB hd
  set V : Finset (Set X) := hfin.toFinset with hV
  have hmem : ∀ {P}, P ∈ V ↔ P ∈ cutPieces B := hfin.mem_toFinset
  -- the two kinds of pieces with few ends
  set N := V.filter fun P => ¬IsPlanar P
  let Self : Set X → Prop := fun P =>
    ∃ i, ∀ e, endPiece B e = P ↔ e = (i, true) ∨ e = (i, false)
  set S := V.filter Self
  have hN : N.card ≤ b := by
    refine hb _ ⟨k, ⟨B, hB, fun i j hij => (hd hij).mono (image_subset_range _ _)
      (image_subset_range _ _)⟩, fun l => (N.equivFin.symm l : Set X),
      Subtype.val_injective.comp N.equivFin.symm.injective, fun l => ?_⟩
    obtain ⟨hlV, hlp⟩ := Finset.mem_filter.1 (N.equivFin.symm l).2
    obtain ⟨y, hy, e⟩ := hmem.1 hlV
    rw [← SphereFamily.cutComplement_chart]
    exact ⟨hlp, y, hy, e⟩
  have hS : S.card ≤ Nat.card (ConnectedComponents X) := by
    choose ix hix using fun P : S => (Finset.mem_filter.1 P.2).2
    let comp : S → ConnectedComponents X := fun P => ConnectedComponents.mk (B (ix P) (pole, 0))
    have hinj : Injective comp := by
      intro P Q h
      have hPV := hmem.1 (Finset.mem_filter.1 P.2).1
      have hQV := hmem.1 (Finset.mem_filter.1 Q.2).1
      have hc := ConnectedComponents.coe_eq_coe.1 h
      rw [connectedComponent_eq_of_self_ends hB hd hPV (hix P),
        connectedComponent_eq_of_self_ends hB hd hQV (hix Q)] at hc
      have hx : B (ix Q) (pole, 1) ∈ (P : Set X) ∪ range (B (ix P)) :=
        hc.superset (Or.inr (mem_range_self _))
      have hxP : B (ix Q) (pole, 1) ∈ (P : Set X) := by
        rcases hx with hx | hx
        · exact hx
        · have hij : ix Q = ix P := by
            by_contra hne
            exact disjoint_left.1 (hd hne) (mem_range_self _) hx
          rw [hij, ← (hix P (ix P, true)).2 (Or.inl rfl)]
          exact collar_mem_endPiece hB hd (by simp [lev])
      have hxQ : B (ix Q) (pole, 1) ∈ (Q : Set X) := by
        rw [← (hix Q (ix Q, true)).2 (Or.inl rfl)]
        exact collar_mem_endPiece hB hd (by simp [lev])
      exact Subtype.ext ((piece_eq hPV hxP).symm.trans (piece_eq hQV hxQ))
    simpa using Nat.card_le_card_of_injective comp hinj
  -- the other pieces have three ends
  have hsum : ∑ P ∈ V, (Finset.univ.filter fun e => endPiece B e = P).card = 2 * (k + 1) := by
    rw [← Finset.card_eq_sum_card_fiberwise fun e _ => hmem.2 (endPiece_mem hB hd e)]
    simp [mul_comm]
  have hlow : ∀ P ∈ V \ (N ∪ S), 3 ≤ (Finset.univ.filter fun e => endPiece B e = P).card := by
    intro P hP
    obtain ⟨hPV, hPNS⟩ := Finset.mem_sdiff.1 hP
    have hPl : IsPlanar P := by_contra fun h =>
      hPNS (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hPV, h⟩))
    have hPS : ¬Self P := fun h =>
      hPNS (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hPV, h⟩))
    have hPc := hmem.1 hPV
    by_contra! hlt
    obtain ⟨e, he⟩ := exists_end_of_isPlanar hB hd hPc hPl
    have hpos : 0 < (Finset.univ.filter fun e => endPiece B e = P).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    rcases (show (Finset.univ.filter fun e => endPiece B e = P).card = 1 ∨
        (Finset.univ.filter fun e => endPiece B e = P).card = 2 by omega) with h | h
    · obtain ⟨e₁, h₁⟩ := Finset.card_eq_one.1 h
      refine hball e₁.1 (boundsBall_of_one_end hB hd hPc hPl fun e' => ?_)
      simpa using Finset.ext_iff.1 h₁ e'
    · obtain ⟨e₁, e₂, hne, h₂⟩ := Finset.card_eq_two.1 h
      have he' : ∀ e, endPiece B e = P ↔ e = e₁ ∨ e = e₂ := fun e => by
        simpa using Finset.ext_iff.1 h₂ e
      by_cases hi : e₁.1 = e₂.1
      · refine hPS ⟨e₁.1, fun e => (he' e).trans ?_⟩
        obtain ⟨i, a⟩ := e₁
        obtain ⟨j, a'⟩ := e₂
        obtain rfl : i = j := hi
        cases a <;> cases a' <;> simp_all [or_comm]
      · exact hpar hi (exists_parallel_of_two_ends hB hd hPc hPl hi he')
  have h3 : 3 * (V \ (N ∪ S)).card ≤ 2 * (k + 1) := by
    rw [← hsum, mul_comm]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.sdiff_subset : V \ (N ∪ S) ⊆ V))
    simpa using Finset.card_nsmul_le_sum _ _ _ hlow
  have hV' : V.card ≤ (V \ (N ∪ S)).card + N.card + S.card := by
    have := Finset.card_union_le N S
    have := Finset.card_le_card_sdiff_add_card (s := V) (t := N ∪ S)
    omega
  have hcount := card_add_ncard_le hB hd T hT
  rw [Fintype.card_fin, ncard_eq_toFinset_card _ hfin, ← hV] at hcount
  omega

end Count

/-- A smoothly embedded sphere in the interior of a manifold has a collar inside a given
neighbourhood. -/
private theorem exists_collar_within {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {f : S2 → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f) (hint : ∀ x, (𝓡∂ 3).IsInteriorPoint (f x))
    {Ω : Set M} (hΩ : IsOpen Ω) (hfΩ : range f ⊆ Ω) :
    ∃ c : S2 × ℝ → M, IsOpenEmbedding c ∧ range c ⊆ Ω ∧ ∀ v, c (v, 0) = f v := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨C, hC, hC0⟩ := Manifold3.exists_bicollar_of_isSmoothEmbedding hf hint
  obtain ⟨u, w, -, hw, hu, h0w, huw⟩ := generalized_tube_lemma (s := univ (α := S2))
    isCompact_univ (t := {(⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)}) isCompact_singleton
    (hΩ.preimage C.continuous) (by
      rintro ⟨v, s⟩ ⟨-, rfl⟩
      exact hfΩ ⟨v, (hC0 v).symm⟩)
  obtain ⟨ε, hε, hεw⟩ := Metric.isOpen_iff.1 hw _ (h0w rfl)
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hlt : ∀ t : ℝ, |δ * (Homeomorph.unitBall t : ℝ)| < δ := fun t => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 (Homeomorph.unitBall t).2)
  let φ : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨δ * (Homeomorph.unitBall t : ℝ),
    abs_le.1 ((hlt t).le.trans (min_le_right _ _))⟩
  let c : S2 × ℝ → M := fun p => C (p.1, φ p.2)
  have hφ : Continuous φ := by fun_prop
  have hc : Continuous c := C.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))
  have hci : Injective c := by
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hC.injective h)
    exact Prod.ext h1 (Homeomorph.unitBall.injective (Subtype.ext
      (mul_left_cancel₀ hδ.ne' (congrArg Subtype.val h2))))
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have : Nonempty (S2 × ℝ) := ⟨(pole, 0)⟩
  have hinv : ∀ p, invFun r (r p) = p := leftInverse_invFun hr.injective
  have hco : IsOpenMap c := by
    intro V hV
    have hcont : ContinuousOn (c ∘ invFun r) (r '' V) := by
      rintro _ ⟨p, -, rfl⟩
      refine (hc.continuousAt.comp ?_).continuousWithinAt
      have : ContinuousAt (invFun r) (r p) := by
        rw [← hr.continuousAt_iff, show invFun r ∘ r = id from funext hinv]
        exact continuousAt_id
      exact this
    have hinj : InjOn (c ∘ invFun r) (r '' V) := by
      rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
      simp only [comp_apply, hinv] at h
      rw [hci h]
    have := (Canon.isOpen_image_and_interior_of_injOn (I := 𝓡∂ 3) (P := E3) rfl
      (hr.isOpenMap V hV) hcont hinj).1
    rwa [image_image, image_congr (g := c) fun p _ => by simp [hinv]] at this
  refine ⟨c, .of_continuous_injective_isOpenMap hc hci hco, ?_, fun v => ?_⟩
  · rintro _ ⟨p, rfl⟩
    refine huw ⟨hu (mem_univ _), hεw ?_⟩
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    exact (hlt p.2).trans_le (min_le_left _ _)
  · rw [← hC0 v]
    exact congrArg (fun s => C (v, s)) (Subtype.ext (by simp [φ]))

/-- Disjoint smoothly embedded spheres in the interior have disjoint collars. -/
theorem exists_disjoint_collars {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {m : ℕ}
    {f : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f i))
    (hint : ∀ i x, (𝓡∂ 3).IsInteriorPoint (f i x))
    (hdis : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) :
    ∃ B : Fin m → S2 × ℝ → M, (∀ i, IsOpenEmbedding (B i)) ∧
      Pairwise (fun i j => Disjoint (range (B i)) (range (B j))) ∧ ∀ i v, B i (v, 0) = f i v := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hK : ∀ i, IsCompact (range (f i)) := fun i => isCompact_range (hf i).isEmbedding.continuous
  have hsep : ∀ i j, i ≠ j → ∃ A A' : Set M, IsOpen A ∧ IsOpen A' ∧
      range (f i) ⊆ A ∧ range (f j) ⊆ A' ∧ Disjoint A A' :=
    fun i j hij => SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hdis hij)
  choose A A' hA hA' hiA hjA hAA using hsep
  let Ω : Fin m → Set M := fun i =>
    ⋂ (j : Fin m) (h : i ≠ j), A i j h ∩ A' j i (Ne.symm h)
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun h => (hA i j h).inter (hA' j i _)
  choose B hB hBΩ hB0 using fun i => exists_collar_within (hf i) (hint i) (hΩ i)
    (subset_iInter₂ fun j h => subset_inter (hiA i j h) (hjA j i _))
  have hd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)) := fun i j hij =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hAA i j hij)
      (mem_iInter₂.1 (hBΩ i hx) j hij).1 (mem_iInter₂.1 (hBΩ j hx') i hij.symm).2
  exact ⟨B, hB, hd, hB0⟩

/-- **Kneser–Haken finiteness from the bound on parts.**  In a compact smooth manifold with
boundedly many non-planar parts, disjoint smooth spheres, none bounding a ball and no two
parallel, are bounded in number. -/
theorem exists_bound_of_hasNonplanarParts (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : ∃ b, ∀ n, HasNonplanarParts M n → n ≤ b) :
    ∃ c : ℕ, ∀ (m : ℕ) (f : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f i)) →
      (∀ i x, (𝓡∂ 3).IsInteriorPoint (f i x)) →
      Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) →
      (∀ i, ¬Manifold3.BoundsBall (range (f i))) →
      Pairwise (fun i j => ¬∃ h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval → M,
        IsEmbedding h ∧ range (fun x => h (x, 0)) = range (f i) ∧
          range (fun x => h (x, 1)) = range (f j)) →
      m ≤ c := by
  classical
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨b, hb⟩ := hM
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨κ, _, T, hT⟩ := exists_gaugeInvariant
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)
    (Multiplicative (ZMod 2))
  refine ⟨3 * (b + Nat.card (ConnectedComponents M) + Nat.card κ),
    fun m f hf hint hdis hball hpar => ?_⟩
  rcases m with _ | k
  · exact Nat.zero_le _
  obtain ⟨B, hB, hd, hB0⟩ := exists_disjoint_collars hf hint hdis
  have hrange : ∀ i, (range fun v => B i (v, 0)) = range (f i) := fun i =>
    congrArg range (funext (hB0 i))
  refine three_mul_le hB hd hb T hT (fun i => by rw [hrange]; exact hball i) fun i j hij => ?_
  simp only [hrange]
  exact hpar hij

end KneserMilnor

end
