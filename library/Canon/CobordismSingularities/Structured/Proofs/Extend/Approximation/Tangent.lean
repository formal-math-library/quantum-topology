import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Member
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Retraction

/-!
# The vectors of a wall along its links

In the coordinates of `ℝ^N` the free parts of a wall over a point of the stratum come from a smooth
map near the link, injective on its points and on the vectors at each of them.  The derivatives
of the retractions onto the links give projections onto those vectors.

## Main definitions

* `CobordismSingularities.Extend.freeVector p i β N j s u`: the free part of a vector of the wall.
* `CobordismSingularities.Extend.tangentMap r N j e`: the projection at a point of a link.

## Main results

* `CobordismSingularities.Extend.linkPoint_spec`: the points and vectors of a link in `ℝ^N`.
* `CobordismSingularities.Extend.exists_smooth_free`: the smooth map.
* `CobordismSingularities.Extend.eq_of_free_eq`: the injectivity.
* `CobordismSingularities.Extend.tangentMap_spec`: the projection.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

open StrataSmoothing (foldSeq_of_nonneg exists_fibreCylinder padTo padTo_apply)

variable {n k m l : ℕ} {K : Fin n → ℕ}

section Link

variable {X : StructuredShape n k} {i : Fin k} {x : (X.bundle i.succ).Base} {M N : ℕ}

/-- The move into the coordinates of a link is continuous. -/
theorem continuous_linkEmb (h : (i : ℕ) ≤ k) : Continuous (linkEmb k i) := by
  refine continuous_pi fun c => ?_
  by_cases hc : ∃ d, linkCoord k i d = c
  · obtain ⟨d, rfl⟩ := hc
    simp only [linkEmb_apply_linkCoord h]
    exact continuous_apply d
  · simp only [linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩]
    exact continuous_const

/-- Reading the coordinates of a link is continuous. -/
theorem continuous_linkProj : Continuous (linkProj k i) :=
  continuous_pi fun _ => continuous_apply _

/-- A point and vector of a link in the free coordinates of `ℝ^N` with room: nothing is lost, the
point lies on the double, and its tangents are the vectors of the link. -/
theorem linkPoint_spec (hX : ∀ α, X.IsLinkFibre i α) (hn : (i : ℕ) < n)
    (hroom : IsLinkRoom X i x M N) {j : Fin ((i : ℕ) + 1)} {q : PointVector}
    (hq : (x, q) ∈ X.linkVectors i j) :
    (extendZero N (restrictSeq N (linkEmb k i q.1)) = linkEmb k i q.1 ∧
        extendZero N (restrictSeq N (linkEmb k i q.2)) = linkEmb k i q.2) ∧
      restrictSeq N (linkEmb k i q.1) ∈ linkDouble X i x N j ∧
      ∀ u, u ∈ Submodule.span ℝ
          (tangentConeAt ℝ (linkDouble X i x N j) (restrictSeq N (linkEmb k i q.1))) ↔
        ∃ w, extendZero N u = linkEmb k i w ∧ (x, (q.1, w)) ∈ X.linkVectors i j := by
  have hz : ∀ (v : ℕ → ℝ), (∀ d, M ≤ d → v d = 0) → ∀ c, N ≤ c → linkEmb k i v c = 0 := by
    intro v hv c hc
    by_cases hc' : ∃ d, linkCoord k i d = c
    · obtain ⟨d, rfl⟩ := hc'
      rw [linkEmb_apply_linkCoord i.isLt.le]
      exact hv d (not_lt.1 fun h => absurd (hroom.lt d h) (not_lt.2 hc))
    · exact linkEmb_eq_zero (fun d hd => hc' ⟨d, hd⟩) _
  have h1 := extendZero_restrictSeq (hz q.1 fun d hd => (hroom.zero j q hq d hd).1)
  have h2 := extendZero_restrictSeq (hz q.2 fun d hd => (hroom.zero j q hq d hd).2)
  have hpos : ∀ d < (i : ℕ) - (j : ℕ), 0 ≤ q.1 d := by
    obtain ⟨r, σ, -, -, hσ, -⟩ := exists_fibreCylinder X i j (x := x) hX
    obtain ⟨e, u, v, he, -, hpos, -⟩ := hσ q hq _ (StrataSmoothing.isSlabTime_slabTime_add i
      (n := n) (δ := 0) (fun d => by simp) fun d _ => rfl) (ExtSimplex.vertex 0)
    intro d hd
    rw [show q.1 = extendZero r e from congrArg Prod.fst he]
    unfold extendZero
    split_ifs with hdr
    exacts [hpos ⟨d, hdr⟩ hd, le_rfl]
  have hmem : restrictSeq N (linkEmb k i q.1) ∈ linkDouble X i x N j := by
    refine ⟨q.1, h1, ?_⟩
    rw [foldSeq_of_nonneg hpos]
    exact (isRegularLink_of_isLinkFibre hn hX j).zero_mem hq
  exact ⟨⟨h1, h2⟩, hmem, mem_span_tangentConeAt_linkDouble hX hn hroom h1 hmem hpos⟩

variable (N) in
/-- The derivative of a retraction at a point of the link, in the coordinates of `ℝ^N`. -/
def tangentMap (r : LinkRetraction X i x) (j : Fin ((i : ℕ) + 1)) (e : ℕ → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (padTo r.N N).comp ((fderiv ℝ (fun y => r.R j (y, 0)) (restrictSeq r.N (linkEmb k i e))).comp
    (padTo N r.N))

end Link

variable {X : SingularityShape n k} {p : X.toStructured.Tuple m K l} {i : Fin k} {W : ℝ}
  {β : Fin m} {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {N : ℕ} {j : Fin ((i : ℕ) + 1)}

/-- **The derivative of a retraction projects onto the vectors of the link.** -/
theorem tangentMap_spec (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    {x : (X.toStructured.bundle i.succ).Base} (r : LinkRetraction X.toStructured i x)
    (hN : r.N ≤ N) {q : PointVector} (hq : (x, q) ∈ X.toStructured.linkVectors i j) :
    (∀ v, ∃ u, (x, (q.1, u)) ∈ X.toStructured.linkVectors i j ∧
      tangentMap N r j q.1 v = restrictSeq N (linkEmb k i u)) ∧
      tangentMap N r j q.1 (restrictSeq N (linkEmb k i q.2)) =
        restrictSeq N (linkEmb k i q.2) := by
  have hn := i.isLt.trans_le hkn
  obtain ⟨⟨-, h2⟩, hmem, hspan⟩ := linkPoint_spec
    (SingularityShape.isLinkFibre_toStructured hX i) hn r.room hq
  have hpad : ∀ {w : Fin r.N → ℝ} {u : ℕ → ℝ}, extendZero r.N w = linkEmb k i u →
      padTo r.N N w = restrictSeq N (linkEmb k i u) := fun {w u} h => funext fun c => by
    rw [padTo_apply]
    exact congrFun h c
  refine ⟨fun v => ?_, ?_⟩
  · have h := r.fderiv_mem (j := j) (e := restrictSeq r.N (linkEmb k i q.1))
      (r.isBandedRetraction.subset j hmem) (padTo N r.N v)
    rw [show r.R j (restrictSeq r.N (linkEmb k i q.1), 0) = _ from
      r.isBandedRetraction.eq_self j (_, 0) hmem, hspan] at h
    obtain ⟨u, hu, hmu⟩ := h
    exact ⟨u, hmu, hpad hu⟩
  · have h : padTo N r.N (restrictSeq N (linkEmb k i q.2)) = restrictSeq r.N (linkEmb k i q.2) :=
      funext fun c => by
        rw [padTo_apply]
        exact dif_pos (c.isLt.trans_le hN)
    show padTo r.N N (fderiv ℝ (fun y => r.R j (y, 0)) _ (padTo N r.N _)) = _
    rw [h, r.fderiv_eq_self hmem ((hspan _).2 ⟨q.2, h2, hq⟩)]
    exact hpad h2

variable (p i β) in
/-- The free part of the vector of a wall at a point of its sources and a vector of the link. -/
def freeVector (N : ℕ) (j : Fin ((i : ℕ) + 1)) (s : TotalInf n l × (ℕ → ℝ)) (u : ℕ → ℝ) :
    Fin N → ℝ :=
  restrictSeq N (freePart k i (wallFun p i j β ((s.1, 0), (s.2, u))).2)

/-- There is room for the links at the labels of the stratum. -/
theorem IsWallRoom.linkRoom (hroom : IsWallRoom X p i β R N)
    {zS : X.toStructured.Graph i.succ l} (hS : zS ∈ p.strata i.succ β) :
    IsLinkRoom X.toStructured i zS.2.proj (R zS.2.proj).M N :=
  ⟨fun d hd => ((R zS.2.proj).room.lt d hd).trans_le (hroom.width zS hS),
    (R zS.2.proj).room.zero⟩

/-- The coordinates of a link at a source lose nothing by restricting. -/
theorem extendZero_restrictSeq_linkEmb (hroom : IsWallRoom X p i β R N)
    {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β) :
    extendZero N (restrictSeq N (linkEmb k i q.2.1)) = linkEmb k i q.2.1 ∧
      extendZero N (restrictSeq N (linkEmb k i q.2.2)) = linkEmb k i q.2.2 :=
  ⟨extendZero_restrictSeq fun c hc => (hroom.zero j q hq c hc).2.2.2.1,
    extendZero_restrictSeq fun c hc => (hroom.zero j q hq c hc).2.2.2.2⟩

/-- **A source is determined by its vector of the stratum and the free parts of its wall.** -/
theorem eq_of_free_eq (hroom : IsWallRoom X p i β R N) {q q' : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) (hq' : q' ∈ wallSource p i j β) (h : q.1 = q'.1)
    (h1 : restrictSeq N (freePart k i (wallFun p i j β q).1) =
      restrictSeq N (freePart k i (wallFun p i j β q').1))
    (h2 : restrictSeq N (freePart k i (wallFun p i j β q).2) =
      restrictSeq N (freePart k i (wallFun p i j β q').2)) : q = q' := by
  obtain ⟨a1, a2, a3, a4⟩ := wallFun_proj hq
  obtain ⟨b1, b2, b3, b4⟩ := wallFun_proj hq'
  obtain ⟨e1, e2⟩ := extendZero_restrictSeq_free hroom hq
  obtain ⟨e1', e2'⟩ := extendZero_restrictSeq_free hroom hq'
  refine injOn_wallImage hq hq' (Prod.ext
    (Prod.ext ?_ (congrArg (fun z : FamilyVector n l => z.1.2) h :))
    (Prod.ext ?_ (congrArg (fun z : FamilyVector n l => z.2.2) h :)))
  · exact eq_of_freePart_eq (i := i) (e1.symm.trans ((congrArg _ h1).trans e1'))
      (a1.trans ((congrArg (fun z : FamilyVector n l => z.1.1) h).trans b1.symm))
      (a3.trans b3.symm)
  · exact eq_of_freePart_eq (i := i) (e2.symm.trans ((congrArg _ h2).trans e2'))
      (a2.trans ((congrArg (fun z : FamilyVector n l => z.2.1) h).trans b2.symm))
      (a4.trans b4.symm)

/-- The free parts of the vectors at a point of the sources determine the vectors of the link. -/
theorem freeVector_injective (hroom : IsWallRoom X p i β R N) {s : TotalInf n l × (ℕ → ℝ)}
    {u u' : ℕ → ℝ} (hu : ((s.1, 0), (s.2, u)) ∈ wallSource p i j β)
    (hu' : ((s.1, 0), (s.2, u')) ∈ wallSource p i j β)
    (h : freeVector p i β N j s u = freeVector p i β N j s u') : u = u' :=
  congrArg (fun q : FamilyVector n l × PointVector => q.2.2) (eq_of_free_eq hroom hu hu' rfl
    (by rw [wallFun_fst_eq hu hu' rfl rfl]) h)

/-- **Along a link the free parts of a wall are those of a smooth map**, with derivative the free
parts of the vectors. -/
theorem exists_smooth_free (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    (hroom : IsWallRoom X p i β R N) {s : TotalInf n l × (ℕ → ℝ)} (hs : s ∈ srcPoints p i β j) :
    ∃ h : (Fin N → ℝ) → Fin N → ℝ, ContDiff ℝ ∞ h ∧
      ∀ e u, ((s.1, 0), (e, u)) ∈ wallSource p i j β →
        h (restrictSeq N (linkEmb k i e)) =
            restrictSeq N (freePart k i (wallFun p i j β ((s.1, 0), (e, u))).1) ∧
          fderiv ℝ h (restrictSeq N (linkEmb k i e)) (restrictSeq N (linkEmb k i u)) =
            freeVector p i β N j (s.1, e) u := by
  obtain ⟨r, r', Ψ, hΨ, hval⟩ := exists_smooth_left (isRegularLink_toStructured hkn hX i j)
    (q₀ := ((s.1, 0), (s.2, 0))) hs
  let L := linkReadFin r N k i
  let L' := (keepCoords N (range (linkCoord k i))).comp (padTo r' N)
  have hL' : ∀ z, L' z = restrictSeq N (freePart k i (extendZero r' z)) := fun z =>
      funext fun c => by
    rw [freePart_eq_indicator i.isLt.le]
    simp only [L', ContinuousLinearMap.comp_apply, keepCoords_apply, padTo_apply]
    rfl
  refine ⟨fun y => L' (Ψ (L y)), L'.contDiff.comp (hΨ.comp L.contDiff), fun e u hq => ?_⟩
  obtain ⟨e₀, u₀, he, -, hv, -⟩ := hval ((s.1, 0), (e, u)) hq rfl
  obtain ⟨rfl, rfl⟩ : e = extendZero r e₀ ∧ u = extendZero r u₀ := Prod.ext_iff.1 he
  obtain ⟨z1, z2⟩ := extendZero_restrictSeq_linkEmb hroom hq
  have hread : ∀ v : Fin r → ℝ, extendZero N (restrictSeq N (linkEmb k i (extendZero r v))) =
      linkEmb k i (extendZero r v) →
      L (restrictSeq N (linkEmb k i (extendZero r v))) = v := fun v h => funext fun c => by
    have h' := congrFun h (linkCoord k i c)
    rw [linkEmb_apply_linkCoord i.isLt.le] at h'
    simp only [extendZero, dif_pos c.isLt] at h'
    by_cases hc : linkCoord k i (c : ℕ) < N
    · simpa [L, linkReadFin, hc] using h'
    · simpa [L, linkReadFin, hc] using h'
  have h1 : L' (Ψ (L (restrictSeq N (linkEmb k i (extendZero r e₀))))) =
      restrictSeq N (freePart k i (extendZero r' (Ψ e₀))) := by rw [hread e₀ z1, hL']
  refine ⟨h1.trans (by rw [hv]), ?_⟩
  have hd : fderiv ℝ (fun y => L' (Ψ (L y))) (restrictSeq N (linkEmb k i (extendZero r e₀))) =
      L'.comp ((fderiv ℝ Ψ e₀).comp L) := by
    refine (L'.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ L.hasFDerivAt)).fderiv
    rw [hread e₀ z1]
    exact (hΨ.differentiable (by simp) e₀).hasFDerivAt
  rw [hd]
  show L' (fderiv ℝ Ψ e₀ (L _)) = _
  rw [hread u₀ z2, hL', freeVector, hv]

end CobordismSingularities.Extend
