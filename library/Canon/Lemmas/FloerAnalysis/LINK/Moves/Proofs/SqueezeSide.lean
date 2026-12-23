/-
The arcs of a placed link in one closed side moved to normal charts about their axes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedOfDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SideArcs
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.StraightPoint
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ArcNormalChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NormalChartShadow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ShadowSquash

/-!
# Moving the arcs of one side

A placed link is straightened at all marks.  Then every arc in a closed side has a normal chart
over a plane through its axis, off the other arcs of the side, and is moved in the interior of
the side to the profile of the chart squeezed into a given open set about the axis.  The arcs are
moved one after the other; the link stays placed and straight, and nothing moves elsewhere.

## Main definitions

* `FloerAnalysis.Link.IsStraightened`, `FloerAnalysis.Link.HasChartWithin`.
* `FloerAnalysis.Link.LinkPointed.IsSideSetting`, `FloerAnalysis.Link.LinkPointed.IsMovedWithin`.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_bicollars`.
* `FloerAnalysis.Link.exists_axisPlane`.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_straightened`.
* `FloerAnalysis.Link.LinkPointed.IsSideSetting.exists_arcMoves`: moving arc after arc.
* `FloerAnalysis.Link.LinkPointed.IsSideSetting.exists_squeezed`.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {T : Canon.ClosedOrientedManifold 2}

/-- At its crossings of the surface the link runs along the collar. -/
def IsStraightened {S : Type*} (L : Knot.Link (𝓡 3) M.carrier r) (e : S → M.carrier)
    (u : T.carrier × ℝ → M.carrier) (d : S → T.carrier) : Prop :=
  ∀ c x, e x ∈ range (L c) → IsStraightAt u (range (L c)) (d x)

/-- The set `a` has a normal chart over `σ` in the side `A` with range in `V`. -/
def HasChartWithin (u : T.carrier × ℝ → M.carrier) (A : Set M.carrier)
    (σ : EuclideanSpace ℝ (Fin 2) → T.carrier)
    (V a : Set M.carrier) : Prop :=
  ∃ η ψ, IsNormalChart u A σ η a ψ ∧ range ψ ⊆ V

/-- A plane through an axis with the same shadow. -/
theorem exists_axisPlane {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier) {ξ : ℂ → S} {O : Set ℂ}
    (hξ : BP.IsDisc ξ O) (hseg : axisSeg ⊆ O) :
    ∃ σ : EuclideanSpace ℝ (Fin 2) → T.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, σ !₂[x, 0] = d (ξ x) := by
  set c : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hc : ∀ x : ℝ, c !₂[x, 0] = (x : ℂ) := fun x => by
    simp [c, Complex.orthonormalBasisOneI_repr_symm_apply]
  obtain ⟨κ, ε, hε, hκ, hκi, hκr, hκid⟩ :=
    exists_shadowSquash (hξ.isOpen.preimage c.continuous) fun x hx => by
      show c _ ∈ O
      rw [hc]
      exact hseg (mem_image_of_mem _ hx)
  have hmem : ∀ v, c (κ v) ∈ O := fun v => hκr (mem_range_self v)
  refine ⟨fun v => d (ξ (c (κ v))), fun v => ?_, fun v w e => ?_, fun x hx => ?_⟩
  · exact ((hκ v).comp (g := fun v => d (ξ (c v)))
      (hg := ((c.toDiffeomorph.isLocalDiffeomorph _).comp (g := fun z => d (ξ z))
        (hg := (hξ.isLocalDiffeomorphAt (hmem v)).comp (g := d) (hg := d.isLocalDiffeomorph _)))))
  · exact hκi (c.injective (hξ.injOn (hmem v) (hmem w) (d.injective e)))
  · show d (ξ (c (κ _))) = _
    rw [hκid _ (by simp; linarith [abs_le.2 hx]) (by simpa using hε), hc]

namespace LinkPointed

variable {P : LinkPointed k} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- A placed diagram has bicollars of both closed sides over one parametrisation of its surface. -/
theorem IsPlacedFor.exists_bicollars {L : Knot.Link (𝓡 3) M.carrier r}
    (h : P.IsPlacedFor L comp U e) :
    ∃ (T : Canon.ClosedOrientedManifold 2) (d : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier)
      (u : T.carrier × ℝ → M.carrier), Bridge.IsSideBicollar (closure U) u ∧
      Bridge.IsSideBicollar Uᶜ (fun q => u (q.1, -q.2)) ∧ ∀ x, u (d x, 0) = e x := by
  have := h.isEmbedding.t2Space
  obtain ⟨T, d, -⟩ := exists_closedSurface_diffeomorph P.D.Surface P.D.isOfType
  obtain ⟨C, hC, hCi, hC0, hCU⟩ :=
    exists_collar_of_embedding h.isSide h.isEmbedding h.contMDiff h.injective_mfderiv h.range_eq
  set u : T.carrier × ℝ → M.carrier := fun q => C (d.symm q.1, q.2)
  have hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((d.symm.isLocalDiffeomorph q.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q.2)) (hC _)
  have hui : Injective u := fun q q' hq => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hCi hq)
    exact Prod.ext (d.symm.injective h1) h2
  have hlev : ∀ x, u (d x, 0) = e x := fun x => by
    simp only [u, d.symm_apply_apply, hC0]
  have hUo := BP.isOpen_of_isSide h.isSide
  have hcl : ∀ q t, u (q, t) ∈ closure U ↔ t ≤ 0 := fun q t => by
    refine ⟨fun hm => ?_, fun ht => ?_⟩
    · by_contra! hpos
      obtain ⟨y, ⟨⟨x', t'⟩, ht', rfl⟩, hy⟩ := mem_closure_iff.1 hm _
        (hu.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)) ⟨(q, t), ⟨mem_univ _, hpos⟩, rfl⟩
      exact lt_irrefl (0 : ℝ) (ht'.2.trans ((hCU _ t').1 hy))
    · rcases ht.lt_or_eq with hlt | rfl
      · exact subset_closure ((hCU _ t).2 hlt)
      · rw [show q = d (d.symm q) from (d.apply_symm_apply q).symm, hlev]
        exact (h.mem_sides _).1
  have hfr : ∀ y ∈ frontier U, y ∈ range fun q => u (q, 0) := fun y hy => by
    obtain ⟨x, rfl⟩ := h.range_eq.ge hy
    exact ⟨d x, hlev x⟩
  refine ⟨T, d, u, .of_interior isClosed_closure hu hui hcl fun y hy => ?_,
    .of_interior hUo.isClosed_compl (fun q => ?_) (fun q q' hq => ?_) (fun q t => ?_)
      (fun y hy => ?_), hlev⟩
  · refine interior_maximal subset_closure hUo ?_
    by_contra hyU
    exact hy.2 (hfr y ⟨hy.1, by rwa [hUo.interior_eq]⟩)
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((Diffeomorph.refl (𝓡 2) T.carrier ∞).prodCongr
        (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph |>.isLocalDiffeomorph q) (hu _)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hui hq)
    exact Prod.ext h1 (neg_inj.1 h2)
  · show u (q, -t) ∉ U ↔ _
    rw [show u (q, -t) ∈ U ↔ -t < 0 from hCU _ _, not_lt, neg_nonneg]
  · rw [interior_compl]
    intro hcl'
    obtain ⟨q, hq⟩ := hfr y ⟨hcl', by rw [hUo.interior_eq]; exact hy.1⟩
    exact hy.2 ⟨q, by simpa using hq⟩

/-- **A straight link.**  A placed link is isotopic to a placed one which runs along the collar
at every crossing. -/
theorem IsPlacedFor.exists_straightened {L : Knot.Link (𝓡 3) M.carrier r}
    (h : P.IsPlacedFor L comp U e) {d : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier}
    {u : T.carrier × ℝ → M.carrier} (hu : Bridge.IsSideBicollar (closure U) u)
    (hu' : Bridge.IsSideBicollar Uᶜ fun q => u (q.1, -q.2)) (hlev : ∀ x, u (d x, 0) = e x) :
    ∃ L₁, L.IsotopicB L₁ ∧ P.IsPlacedFor L₁ comp U e ∧ IsStraightened L₁ e u d := by
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨c₀⟩⟩
  · exact ⟨L, .refl L, h, fun c => hr.elim c⟩
  have h₁ : ∀ q t, u (q, t) ∈ closure U ↔ t ≤ 0 := hu.mem_iff
  have h₂ : ∀ q t, u (q, t) ∈ Uᶜ ↔ 0 ≤ t := fun q t => by simpa using hu'.mem_iff q (-t)
  set Z : Set T.carrier := d '' (range P.w ∪ range P.z)
  have hpass : ∀ q ∈ Z, ∃ c θ σ, L c θ = u (q, 0) ∧ PassesAt (closure U) Uᶜ (L c) θ σ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
      refine ⟨comp i, θ, 1, by rw [← L.toCircle_exp, hθ, hlev], Or.inl rfl, hev.mono fun v hv => ?_⟩
      simpa only [Knot.Link.toCircle_exp, one_mul, mem_compl_iff, not_not] using hv
    · obtain ⟨θ, hθ, hev⟩ := h.crossesIn i
      refine ⟨comp i, θ, -1, by rw [← L.toCircle_exp, hθ, hlev], Or.inr rfl,
        hev.mono fun v hv => ?_⟩
      simpa only [Knot.Link.toCircle_exp, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
        mem_compl_iff, not_not] using And.intro hv.2 hv.1
  obtain ⟨Φ, T', hm, hst⟩ := Link.exists_straightEnds hu.isLocalDiffeomorph hu.injective h₁ h₂ L
    (((finite_range P.w).union (finite_range P.z)).image d) hpass isOpen_univ fun _ _ => mem_univ _
  obtain ⟨φ, hφ, hφ0, hφ1, -⟩ := (hm c₀).isotopic
  have hmid : ∀ x, e x ∈ closure U ∩ Uᶜ := h.mem_sides
  have hL : ∀ j v, (L.mapDiffeo Φ).toCircle j v = T' (L.toCircle j v) := fun j v => by
    obtain ⟨w, rfl⟩ := Circle.exp_surjective v
    rw [Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
    exact ((hm j).eq_on w).symm
  refine ⟨L.mapDiffeo Φ, hφ1 ▸ isotopicB_mapDiffeo_of_family L hφ hφ0,
    h.map_homeomorph T' (fun x => (hm c₀).fix _ (hmid x))
      (fun y => not_iff_not.1 ((hm c₀).mem_snd y)) (hm c₀).mem_fst hL, fun c x hx => ?_⟩
  obtain ⟨v, hv⟩ := hx
  have hv' : L c v = e x := by
    have h1 : T' (L c v) = e x := ((hm c).eq_on v).trans hv
    exact T'.injective (h1.trans ((hm c).fix _ (hmid x)).symm)
  have hxZ : x ∈ range P.w ∪ range P.z :=
    h.preimage_carrier.le (show e x ∈ L.carrier from mem_iUnion.2 ⟨c, v, hv'⟩)
  exact hst c (d x) (mem_image_of_mem d hxZ) ⟨v, by rw [hlev, hv']⟩

/-- A closed side `A` with a bicollar over the surface of a placed diagram, in which arcs run
from the points `x` to the points `y`. -/
structure IsSideSetting (P : LinkPointed k) (U : Set M.carrier) (e : P.D.Surface → M.carrier)
    (A : Set M.carrier) (u : T.carrier × ℝ → M.carrier) (d : P.D.Surface → T.carrier)
    (x y : Fin k → P.D.Surface) : Prop where
  bicollar : Bridge.IsSideBicollar A u
  level : ∀ p, u (d p, 0) = e p
  keeps : ∀ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, (∀ q ∉ interior A, Φ q = q) → Φ '' U = U
  injective : Injective e
  left_injective : Injective x
  right_injective : Injective y
  ne : ∀ i j, x i ≠ y j

/-- The link `L'` is `L` moved inside the interior of the side, placed and straight. -/
structure IsMovedWithin (P : LinkPointed k) (comp : Fin k → Fin r) (U : Set M.carrier)
    (e : P.D.Surface → M.carrier) (A : Set M.carrier) (u : T.carrier × ℝ → M.carrier)
    (d : P.D.Surface → T.carrier) (L L' : Knot.Link (𝓡 3) M.carrier r) : Prop where
  isotopic : L.IsotopicB L'
  placed : P.IsPlacedFor L' comp U e
  straight : IsStraightened L' e u d
  eq_off : ∀ c t, L c t ∉ interior A → L' c t = L c t
  mem_iff : ∀ c t, L' c t ∈ interior A ↔ L c t ∈ interior A

namespace IsSideSetting

variable {A : Set M.carrier} {u : T.carrier × ℝ → M.carrier} {d : P.D.Surface → T.carrier}
  {x y : Fin k → P.D.Surface} {L : Knot.Link (𝓡 3) M.carrier r} {θ θ' : Fin k → ℝ}

/-- The surface is in the side and not in its interior. -/
theorem mem_sdiff_interior (hS : P.IsSideSetting U e A u d x y) (p : P.D.Surface) :
    e p ∈ A ∧ e p ∉ interior A := by
  have h : e p ∈ frontier A := by
    rw [hS.bicollar.frontier_eq]
    exact ⟨d p, hS.level p⟩
  exact ⟨hS.bicollar.isClosed.frontier_subset h, h.2⟩

/-- The arcs of the side of a moved link are the moved arcs. -/
theorem isArcSide (hS : P.IsSideSetting U e A u d x y) (ha : IsArcSide L comp e A x y θ θ')
    {L' : Knot.Link (𝓡 3) M.carrier r} (h : P.IsMovedWithin comp U e A u d L L') :
    IsArcSide L' comp e A x y θ θ' :=
  ⟨ha.lt, fun i => (h.eq_off _ _ (ha.left i ▸ (hS.mem_sdiff_interior _).2)).trans (ha.left i),
    fun i => (h.eq_off _ _ (ha.right i ▸ (hS.mem_sdiff_interior _).2)).trans (ha.right i),
    fun i s hs => (h.mem_iff _ _).2 (ha.mem i s hs)⟩

/-- A diffeomorphism at the end of a family supported in a compact part of the interior of the
side moves a moved link to a moved link. -/
theorem isMovedWithin_mapDiffeo (hS : P.IsSideSetting U e A u d x y)
    {L' : Knot.Link (𝓡 3) M.carrier r} (h : P.IsMovedWithin comp U e A u d L L')
    {Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} {C : Set M.carrier}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => Φ p.1 p.2)
    (h0 : ∀ q, Φ 0 q = q) (hC : IsCompact C) (hCA : C ⊆ interior A)
    (hfix : ∀ t, ∀ q ∉ C, Φ t q = q) :
    P.IsMovedWithin comp U e A u d L (L'.mapDiffeo (Φ 1)) := by
  have hfixA : ∀ q ∉ interior A, Φ 1 q = q := fun q hq => hfix 1 q fun h => hq (hCA h)
  have hiff : ∀ q, Φ 1 q ∈ interior A ↔ q ∈ interior A := fun q => by
    by_cases hq : q ∈ interior A
    · refine iff_of_true ?_ hq
      by_contra hout
      have : Φ 1 q = q := (Φ 1).injective (hfixA _ hout)
      exact hout (this.symm ▸ hq)
    · rw [hfixA q hq]
  have he : Φ 1 ∘ e = e := funext fun p => hfixA _ (hS.mem_sdiff_interior p).2
  have hpl := h.placed.mapDiffeo (Φ 1) (isOrientationPreserving_of_family hΦ h0)
  rw [hS.keeps _ hfixA, he] at hpl
  refine ⟨h.isotopic.trans (isotopicB_mapDiffeo_of_family L' hΦ h0), hpl, fun c p hp => ?_,
    fun c t ht => ?_, fun c t => ?_⟩
  · have hr : range (L'.mapDiffeo (Φ 1) c) = Φ 1 '' range (L' c) := by
      rw [← range_comp]; rfl
    rw [hr] at hp ⊢
    obtain ⟨q, hq, hqp⟩ := hp
    obtain rfl : q = e p := (Φ 1).injective (hqp.trans (congrFun he p).symm)
    exact (h.straight c p hq).image hS.bicollar.isLocalDiffeomorph.contMDiff.continuous
      hS.bicollar.injective hC.isClosed.isOpen_compl
      (by rw [hS.level]; exact fun hm => (hS.mem_sdiff_interior p).2 (hCA hm))
      (Φ 1) (Φ 1).injective fun q hq => hfix 1 q hq
  · rw [Knot.Link.mapDiffeo_apply, h.eq_off c t ht, hfixA _ ht]
  · rw [Knot.Link.mapDiffeo_apply, hiff, h.mem_iff]

/-- **Arc after arc.**  When each arc which has not moved can be moved in the interior of the
side, off the other arcs, into a given class, all of them can. -/
theorem exists_arcMoves (hS : P.IsSideSetting U e A u d x y) (hL : P.IsPlacedFor L comp U e)
    (hst : IsStraightened L e u d) (Q : Fin k → Set M.carrier → Prop)
    (hstep : ∀ L', P.IsMovedWithin comp U e A u d L L' →
      (∀ j, arcSet L' comp θ θ' j = arcSet L comp θ θ' j ∨ Q j (arcSet L' comp θ θ' j)) → ∀ i,
      arcSet L' comp θ θ' i = arcSet L comp θ θ' i →
      ∃ (Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (C : Set M.carrier),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => Φ p.1 p.2) ∧
        (∀ q, Φ 0 q = q) ∧ IsCompact C ∧ C ⊆ interior A ∧ (∀ t, ∀ q ∉ C, Φ t q = q) ∧
        (∀ j, j ≠ i → Disjoint C (arcSet L' comp θ θ' j)) ∧
        Q i (Φ 1 '' arcSet L' comp θ θ' i)) :
    ∃ L', P.IsMovedWithin comp U e A u d L L' ∧ ∀ i, Q i (arcSet L' comp θ θ' i) := by
  suffices ∀ s : Finset (Fin k), ∃ L', P.IsMovedWithin comp U e A u d L L' ∧
      (∀ i ∈ s, Q i (arcSet L' comp θ θ' i)) ∧
      ∀ i ∉ s, arcSet L' comp θ θ' i = arcSet L comp θ θ' i by
    obtain ⟨L', h1, h2, -⟩ := this Finset.univ
    exact ⟨L', h1, fun i => h2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨L, ⟨.refl L, hL, hst, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩, by simp, fun _ _ => rfl⟩
  | @insert i s his ih =>
    obtain ⟨L', hmv, hdone, hrest⟩ := ih
    obtain ⟨Φ, C, hΦ, h0, hC, hCA, hfix, hoff, hQ⟩ := hstep L' hmv
      (fun j => (em (j ∈ s)).elim (fun hj => Or.inr (hdone j hj)) fun hj => Or.inl (hrest j hj))
      i (hrest i his)
    have himg : ∀ j, arcSet (L'.mapDiffeo (Φ 1)) comp θ θ' j =
        Φ 1 '' arcSet L' comp θ θ' j := fun j => by
      rw [arcSet, arcSet, image_image]; rfl
    have hsame : ∀ j, j ≠ i → arcSet (L'.mapDiffeo (Φ 1)) comp θ θ' j = arcSet L' comp θ θ' j :=
      fun j hj => by
        rw [himg]
        exact (image_congr fun q hq => hfix 1 q fun hqC =>
          disjoint_left.1 (hoff j hj) hqC hq).trans (image_id' _)
    refine ⟨L'.mapDiffeo (Φ 1), hS.isMovedWithin_mapDiffeo hmv hΦ h0 hC hCA hfix,
      fun j hj => ?_, fun j hj => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact himg j ▸ hQ
      · rw [hsame j fun e => his (e ▸ hj)]
        exact hdone j hj
    · obtain ⟨hne, hjs⟩ := not_or.1 (mt Finset.mem_insert.2 hj)
      rw [hsame j hne]
      exact hrest j hjs

/-- **The arcs of a side squeezed about their axes.**  In each of the open sets about the axes
the moved arc has a normal chart over the plane through its axis. -/
theorem exists_squeezed (hS : P.IsSideSetting U e A u d x y) (hL : P.IsPlacedFor L comp U e)
    (hst : IsStraightened L e u d) (ha : IsArcSide L comp e A x y θ θ')
    {ξ : Fin k → ℂ → P.D.Surface} (hξx : ∀ i, ξ i (-1) = x i) (hξy : ∀ i, ξ i 1 = y i)
    {σ : Fin k → EuclideanSpace ℝ (Fin 2) → T.carrier}
    (hσ : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (σ i))
    (hσi : ∀ i, Injective (σ i))
    (hσξ : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, σ i !₂[s, 0] = d (ξ i s))
    {V : Fin k → Set M.carrier} (hV : ∀ i, IsOpen (V i))
    (hξV : ∀ i, e '' (ξ i '' axisSeg) ⊆ V i)
    (hsh : ∀ L', P.IsPlacedFor L' comp U e → IsArcSide L' comp e A x y θ θ' → ∀ i,
      BP.IsAvoidingHomotopic (A ∩ offOthers L' (comp i)) (range (L'.toCircle (comp i)))
        (fun s => e (ξ i ((2 * s - 1 : ℝ) : ℂ)))
        fun s => L'.toCircle (comp i) (Circle.exp ((1 - s) * θ i + s * θ' i))) :
    ∃ L', P.IsMovedWithin comp U e A u d L L' ∧
      ∀ i, HasChartWithin u A (σ i) (V i) (arcSet L' comp θ θ' i) := by
  refine hS.exists_arcMoves hL hst _ fun L' hmv _ i _ => ?_
  have hi := hS.isArcSide ha hmv
  have he := fun p => (hS.mem_sdiff_interior p).2
  have hdis := hi.pairwise_disjoint he hS.injective hS.left_injective hS.right_injective hS.ne
  set c := comp i
  set K := L'.component c
  have hK : ∀ t, K 0 t = L' c t := fun t => rfl
  have hσ0 : σ i !₂[-1, 0] = d (x i) := by
    rw [hσξ i _ (left_mem_Icc.2 (by norm_num))]; simp [hξx]
  have hσ1 : σ i !₂[1, 0] = d (y i) := by
    rw [hσξ i _ (right_mem_Icc.2 (by norm_num))]; simp [hξy]
  -- the other arcs of the side
  set O : Set M.carrier := (⋃ j ∈ ({i}ᶜ : Set (Fin k)), arcSet L' comp θ θ' j)ᶜ with hOdef
  have hO : IsOpen O := ((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_Icc.image (L'.contMDiff _).continuous).isClosed).isOpen_compl
  obtain ⟨G, hG, hGs, hGt, hGA, hGK⟩ := hsh L' hmv.placed hi i
  simp only [Knot.Link.toCircle_exp, Knot.Link.range_toCircle] at hGs hGt hGK
  have hlevel : ∀ s ∈ Icc (0 : ℝ) 1,
      e (ξ i ((2 * s - 1 : ℝ) : ℂ)) = u (σ i !₂[2 * s - 1, 0], 0) := fun s hs => by
    rw [hσξ i _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, hS.level]
  have hGt' : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K 0 (θ i) ∧ G (1, t) = K 0 (θ' i) := fun t ht => by
    refine ⟨(hGt t ht).1.trans ?_, (hGt t ht).2.trans ?_⟩
    · rw [hK, hi.left]; simp [hξx]
    · rw [hK, hi.right]; norm_num [hξy]
  have hGO : MapsTo G (Icc 0 1 ×ˢ Icc 0 1) O := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ hm
    obtain ⟨j, hj, hmj⟩ := mem_iUnion₂.1 hm
    have hout : G (s, t) ∉ arcSet L' comp θ θ' i := fun hm' =>
      disjoint_left.1 (hdis (show j ≠ i from hj)) hmj hm'
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · exact hout ⟨θ i, left_mem_Icc.2 (hi.lt i).le, ((hGt' t ht).1.trans (hK _)).symm⟩
    · exact hout ⟨θ' i, right_mem_Icc.2 (hi.lt i).le, ((hGt' t ht).2.trans (hK _)).symm⟩
    rcases ht.2.lt_or_eq with ht1 | rfl
    · obtain ⟨v, -, hv⟩ := hmj
      have hcar : G (s, t) ∈ L'.carrier := mem_iUnion.2 ⟨_, v, hv⟩
      obtain ⟨w, hw⟩ := mem_offOthers_iff.1 (hGA _ ⟨Ioo_subset_Icc_self hs, ht⟩).2 hcar
      obtain ⟨t', rfl⟩ := Circle.exp_surjective w
      exact hGK s hs t ⟨ht.1, ht1⟩ ⟨t', (L'.toCircle_exp _ _).symm.trans hw⟩
    · exact hout ⟨_, ⟨by nlinarith [hs.1, hi.lt i], by nlinarith [hs.2, hi.lt i]⟩,
        (hGs s (Ioo_subset_Icc_self hs)).2.symm⟩
  have hs0 : IsStraightAt u (range (K 0)) (σ i !₂[-1, 0]) := by
    rw [hσ0]; exact hmv.straight c (x i) ⟨θ i, hi.left i⟩
  have hs1 : IsStraightAt u (range (K 0)) (σ i !₂[1, 0]) := by
    rw [hσ1]; exact hmv.straight c (y i) ⟨θ' i, hi.right i⟩
  obtain ⟨η, ψ, hψ, hψO⟩ := exists_arcNormalChart_of_homotopy hS.bicollar K (hi.lt i).ne
    (hi.length_lt he hS.injective (fun j => hS.ne j j) i) (hσ i) (hσi i)
    (by rw [hK, hi.left, hσ0, hS.level]) (by rw [hK, hi.right, hσ1, hS.level])
    (fun s hs => hi.mem i _ ⟨by nlinarith [hs.1, hi.lt i], by nlinarith [hs.2, hi.lt i]⟩)
    hs0 hs1 hG (fun s hs => ⟨(hGs s hs).1.trans (hlevel s hs), (hGs s hs).2⟩) hGt'
    (fun p hp => (hGA p hp).1) hGK hO hGO
  have harc : K 0 '' uIcc (θ i) (θ' i) = arcSet L' comp θ θ' i := by
    rw [uIcc_of_le (hi.lt i).le]; rfl
  rw [harc] at hψ
  obtain ⟨η', ψ', hψ', hψ'r⟩ := hψ.exists_squashed (hV i) fun s hs => by
    rw [hσξ i s hs, hS.level]
    exact hξV i (mem_image_of_mem e (mem_image_of_mem _ (mem_image_of_mem _ hs)))
  obtain ⟨Φ, C, hΦ, h0, hC, hCA, hCr, hfix, himg⟩ := hψ.exists_isotopy hψ'
  refine ⟨Φ, C, hΦ, h0, hC, hCA, hfix, fun j hj => disjoint_left.2 fun q hq hqj => ?_,
    himg ▸ ⟨η', ψ', hψ', hψ'r.trans inter_subset_left⟩⟩
  have hqO : q ∈ O := (hCr hq).elim (fun hr => hψO hr) fun hr => hψO (hψ'r hr).2
  exact hqO (mem_iUnion₂.2 ⟨j, hj, hqj⟩)

end IsSideSetting

end LinkPointed

end FloerAnalysis.Link

end
