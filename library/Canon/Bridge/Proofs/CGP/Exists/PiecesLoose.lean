import Canon.Bridge.Proofs.CGP.Exists.LoosePath
import Canon.Bridge.Proofs.CGP.Exists.Pieces
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# Loose data from the pieces of a closed ribbon graph

Curves with vectors and squares that form a closed graph, attached as the embedded graph of a
diagram, are brought back to space: they give loose data on the graph of the diagram, with the
framings perpendicular to the bands.

## Main definitions

* `RibbonGraphB.Diagram.Realisation.pieceData`

## Main results

* `RibbonGraphB.Diagram.Realisation.isLoose_pieceData`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe v u v' u'

noncomputable section

namespace RibbonGraphB

/-- A curve reparametrised in a direction keeps a period one. -/
theorem periodic_comp_dirParam {β : Type*} {f : ℝ → β} (hf : Function.Periodic f 1) (d : Bool) :
    Function.Periodic (fun s => f (dirParam d s)) 1 := fun s => by
  cases d
  · show f (dirParam false (s + 1)) = f (dirParam false s)
    simp only [dirParam, Bool.false_eq_true, if_false]
    rw [show 1 - (s + 1) = 1 - s - 1 by ring, hf.sub_eq]
  · show f (dirParam true (s + 1)) = f (dirParam true s)
    simp only [dirParam, if_true]
    exact hf s

/-- Places on one base follow one another from left to right. -/
theorem portAt_lt {Γ : RibbonGraphB} {c : Fin Γ.coupons} {top : Bool}
    {i j : Fin (Γ.legs c top).length} (h : i < j) :
    (portAt (⟨c, top, i⟩ : Γ.Leg)).1 < (portAt (⟨c, top, j⟩ : Γ.Leg)).1 := by
  show _ / _ < _ / _
  have h' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram.Realisation

variable {A B : Boundary C} {D : Diagram A B} (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ : ℝ × ℝ × ℝ → E} {U : Set (ℝ × ℝ × ℝ)}
  {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}
  (Λ : D.graph.Labelling κ Coupon)
  (hψ : IsEmbeddingOn 𝓘(ℝ, E) ψ U) (hU : D.support ⊆ U) (hfree : ∀ b, ¬ D.graph.IsFree b)

/-- The strands of the embedded diagram are its ribbons. -/
def strandEquiv : (R.embedded Λ hψ hU hfree).1.Strand ≃ Fin D.graph.ribbons :=
  Equiv.ofBijective (R.strandRibbon Λ hψ hU hfree) ⟨by
    rintro (i | i) (j | j) h
    · exact congrArg _ ((loopIndex D).injective (Subtype.ext h))
    · exact absurd ((loopIndex D i).2.symm.trans
        ((congrArg D.graph.annular (h : (loopIndex D i).1 = (edgeIndex D j).1)).trans
          (edgeIndex D j).2)) (by simp)
    · exact absurd ((loopIndex D j).2.symm.trans
        ((congrArg D.graph.annular (h : (edgeIndex D i).1 = (loopIndex D j).1).symm).trans
          (edgeIndex D i).2)) (by simp)
    · exact congrArg _ ((edgeIndex D).injective (Subtype.ext h)), fun r => by
    obtain ⟨e, -, -, h, -⟩ := R.exists_strand_embedded Λ hψ hU hfree r
      (left_mem_Icc.2 zero_le_one)
    exact ⟨e, h⟩⟩

omit [FiniteDimensional ℝ E] in
theorem strandEquiv_apply (e : (R.embedded Λ hψ hU hfree).1.Strand) :
    R.strandEquiv Λ hψ hU hfree e = R.strandRibbon Λ hψ hU hfree e := rfl

omit [FiniteDimensional ℝ E] in
/-- A ribbon is an annulus exactly when its strand is a circle. -/
theorem annular_strandEquiv (e : (R.embedded Λ hψ hU hfree).1.Strand) :
    D.graph.annular (R.strandEquiv Λ hψ hU hfree e) = e.isLeft := by
  rcases e with i | i
  · exact (loopIndex D i).2
  · exact (edgeIndex D i).2

variable (L : (ℝ × ℝ × ℝ) ≃L[ℝ] E)
  (x v : (R.embedded Λ hψ hU hfree).1.Strand → ℝ → E)
  (y : Fin (R.embedded Λ hψ hU hfree).1.numCoupons → ℝ × ℝ → E)

/-- The curves, squares and perpendiculars of the bands of pieces, brought back to space. -/
def pieceData : Exists.Data D.graph where
  strand r s := L.symm (x ((R.strandEquiv Λ hψ hU hfree).symm r) (dirParam (D.graph.dir r) s))
  framing r s :=
    cross3 (outward (D.graph.dir r) • deriv (fun s =>
      L.symm (x ((R.strandEquiv Λ hψ hU hfree).symm r) (dirParam (D.graph.dir r) s))) s)
      (L.symm (v ((R.strandEquiv Λ hψ hU hfree).symm r) (dirParam (D.graph.dir r) s)))
  plaque c q := L.symm (y c q)

variable {x v y}

omit [FiniteDimensional ℝ E] in
/-- The velocity in the direction of a brought back piece. -/
theorem outward_deriv_pieceData (hx : ∀ e, Differentiable ℝ (x e)) (r : Fin D.graph.ribbons)
    (s : ℝ) : outward (D.graph.dir r) • deriv ((R.pieceData Λ hψ hU hfree L x v y).strand r) s =
      L.symm (deriv (x ((R.strandEquiv Λ hψ hU hfree).symm r)) (dirParam (D.graph.dir r) s)) := by
  set e := (R.strandEquiv Λ hψ hU hfree).symm r with he
  have h : ∀ u, HasDerivAt (fun u => L.symm (x e u)) (L.symm (deriv (x e) u)) u := fun u =>
    L.symm.hasFDerivAt.comp_hasDerivAt u (hx e u).hasDerivAt
  show outward (D.graph.dir r) •
    deriv (fun s => L.symm (x e (dirParam (D.graph.dir r) s))) s = _
  rw [deriv_comp_dirParam (fun u => (h u).differentiableAt), (h _).deriv, smul_smul]
  cases D.graph.dir r <;> simp [outward]

omit [FiniteDimensional ℝ E] in
/-- **Attached pieces give loose data.** -/
theorem isLoose_pieceData (hx : ∀ e, ContDiff ℝ ∞ (x e)) (hv : ∀ e, ContDiff ℝ ∞ (v e))
    (hy : ∀ c, ContDiff ℝ ∞ (y c)) (h : (R.embedded Λ hψ hU hfree).IsPieces x v y)
    (ha : (R.embedded Λ hψ hU hfree).IsAttachedAs x v y) :
    ((R.pieceData Λ hψ hU hfree L x v y).shape D.colouring).IsLoose := by
  set σ := R.strandEquiv Λ hψ hU hfree with hσ
  set d := R.pieceData Λ hψ hU hfree L x v y with hd
  have hdom : ∀ (e : (R.embedded Λ hψ hU hfree).1.Strand), ∀ u ∈ Icc (0 : ℝ) 1,
      u ∈ (R.embedded Λ hψ hU hfree).1.domain e := by
    rintro (i | i) u hu
    exacts [mem_univ u, hu]
  have hxd : ∀ e, Differentiable ℝ (x e) := fun e => (hx e).differentiable (by simp)
  have hT := R.outward_deriv_pieceData Λ hψ hU hfree L (v := v) (y := y) hxd
  have hN : ∀ r s, d.framing r s = cross3 (L.symm (deriv (x (σ.symm r))
      (dirParam (D.graph.dir r) s))) (L.symm (v (σ.symm r) (dirParam (D.graph.dir r) s))) :=
    fun r s => congrArg (cross3 · _) (hT r s)
  have hS : ∀ r, ContDiff ℝ ∞ (d.strand r) := fun r =>
    L.symm.contDiff.comp ((hx _).comp (contDiff_dirParam _))
  have hdy : ∀ c q w, fderiv ℝ (d.plaque c) q w = L.symm (fderiv ℝ (y c) q w) := fun c q w => by
    show fderiv ℝ (L.symm ∘ y c) q w = _
    rw [L.symm.comp_fderiv]
    rfl
  refine ⟨hfree, hS, fun r => ?_, fun c => L.symm.contDiff.comp (hy c), fun r s hs => ?_,
    fun c q hq => ?_, fun r hr => ?_, fun r r' s hs s' hs' he => ?_,
    fun c c' q hq q' hq' he => h.coupon_injective c c' q hq q' hq' (L.symm.injective he),
    fun r c s hs q hq he => ?_, fun c top => ?_⟩
  · show ContDiff ℝ ∞ (d.framing r)
    rw [show d.framing r = _ from funext (hN r)]
    exact ContDiff.cross3
      (L.symm.contDiff.comp ((contDiff_infty_iff_deriv.1 (hx _)).2.comp (contDiff_dirParam _)))
      (L.symm.contDiff.comp ((hv _).comp (contDiff_dirParam _)))
  · show LinearIndependent ℝ ![deriv (d.strand r) s, d.framing r s]
    have h1 := h.independent (σ.symm r) _ (hdom _ _ (dirParam_mem_Icc (d := D.graph.dir r) hs))
    have h2 : LinearIndependent ℝ ![L.symm (deriv (x (σ.symm r)) (dirParam (D.graph.dir r) s)),
        L.symm (v (σ.symm r) (dirParam (D.graph.dir r) s))] :=
      LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 h1 a b
        (L.symm.injective (by simpa only [map_add, map_smul, map_zero] using hab))
    have h3 : LinearIndependent ℝ ![L.symm (deriv (x (σ.symm r)) (dirParam (D.graph.dir r) s)),
        cross3 (L.symm (deriv (x (σ.symm r)) (dirParam (D.graph.dir r) s)))
          (L.symm (v (σ.symm r) (dirParam (D.graph.dir r) s)))] := by
      simpa using linearIndependent_cross3 h2 (x := 1) (y := 0) (by simpa using h2.ne_zero 0)
    rw [← hN r s, ← hT r s] at h3
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 h3 (a * outward (D.graph.dir r)) b (by
      rw [smul_smul, show a * outward (D.graph.dir r) * outward (D.graph.dir r) = a by
        cases D.graph.dir r <;> simp [outward]]
      exact hab)
    exact ⟨(mul_eq_zero.1 e1).resolve_right (by cases D.graph.dir r <;> simp [outward]), e2⟩
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    refine (injective_iff_map_eq_zero _).1 (h.immersion c q hq) w (L.symm.injective ?_)
    rw [map_zero, ← hdy]
    exact hw
  · obtain ⟨i, hi⟩ : ∃ i, σ.symm r = Sum.inl i := by
      have := R.annular_strandEquiv Λ hψ hU hfree (σ.symm r)
      rw [Equiv.apply_symm_apply, show D.graph.annular r = true from hr] at this
      exact Sum.isLeft_iff.1 this.symm
    obtain ⟨p1, p2⟩ := h.periodic i
    have p3 : Function.Periodic (deriv (x (.inl i))) 1 := fun s => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f s) (funext p1)
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show L.symm (x (σ.symm r) _) = L.symm (x (σ.symm r) _)
      rw [hi]
      exact congrArg L.symm (periodic_comp_dirParam p1 _ s)
    · show d.framing r (s + 1) = d.framing r s
      rw [hN, hN, hi]
      exact congrArg₂ cross3 (congrArg L.symm (periodic_comp_dirParam p3 _ s))
        (congrArg L.symm (periodic_comp_dirParam p2 _ s))
  · obtain ⟨e1, e2⟩ := h.injective _ _ _ (hdom _ _ (dirParam_mem_Icc (d := D.graph.dir r) hs)) _
      (hdom _ _ (dirParam_mem_Icc (d := D.graph.dir r') hs')) (L.symm.injective he)
    obtain rfl := σ.symm.injective e1
    refine ⟨rfl, ?_⟩
    rcases e2 with e2 | ⟨hl, k, hk⟩
    · left
      simpa [dirParam_dirParam] using congrArg (dirParam (D.graph.dir r)) e2
    · have hann : D.graph.annular r = true := by
        have := R.annular_strandEquiv Λ hψ hU hfree (σ.symm r)
        rwa [Equiv.apply_symm_apply, hl] at this
      have habs : |s - s'| = |(k : ℝ)| := by
        cases hdir : D.graph.dir r <;> rw [hdir] at hk <;>
          simp only [dirParam, Bool.false_eq_true, if_false, if_true] at hk
        · exact congrArg abs (by linarith : s - s' = (k : ℝ))
        · rw [show (k : ℝ) = -(s - s') by linarith, abs_neg]
      have hk1 : |k| ≤ 1 := by
        have : |(k : ℝ)| ≤ 1 := habs ▸ abs_sub_le_iff.2
          ⟨by linarith [hs.2, hs'.1], by linarith [hs'.2, hs.1]⟩
        exact_mod_cast this
      rcases eq_or_ne k 0 with rfl | hk0
      · left
        rw [Int.cast_zero, abs_zero, abs_eq_zero, sub_eq_zero] at habs
        exact habs
      · right
        refine ⟨hann, ?_⟩
        have : |k| = 1 := le_antisymm hk1 (Int.one_le_abs hk0)
        rw [habs]
        exact_mod_cast this
  · have hxy : x (σ.symm r) (dirParam (D.graph.dir r) s) = y c q := L.symm.injective he
    rcases hr : σ.symm r with i | i <;> rw [hr] at hxy
    · exact absurd hxy (h.loop_notMem i _ c q hq)
    have hri : (edgeIndex D i).1 = r := by
      rw [← σ.apply_symm_apply r, hr]
      rfl
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = dirParam (D.graph.dir r) s := by
      rcases (dirParam_mem_Icc (d := D.graph.dir r) hs).1.eq_or_lt with h0 | h0
      · exact ⟨0, by simpa using h0⟩
      · rcases (dirParam_mem_Icc (d := D.graph.dir r) hs).2.eq_or_lt with h1 | h1
        · exact ⟨1, by simpa using h1.symm⟩
        · exact absurd hxy (h.edge_notMem i _ ⟨h0, h1⟩ c q hq)
    rcases hend : (R.embedded Λ hψ hU hfree).1.endpoint (i, b) with ⟨c', p⟩ | e
    · obtain ⟨hp, -⟩ := ha i b c' p hend
      obtain ⟨rfl, rfl⟩ := h.coupon_injective c c' q hq _
        (Canon.ClosedEmbeddedRibbonGraph.portPoint_mem _ p)
        (hxy.symm.trans (by rw [← hb]; exact hp))
      have hl := legEnd_of_endpointEquiv Λ hfree (x := ⟨c, p⟩) hend
      rw [hri] at hl
      set ℓ := portEquiv Λ ⟨c, p⟩ with hℓ
      have hc : ℓ.coupon = c := by rcases p with p | p <;> rfl
      refine ⟨finTwoEquiv b == D.graph.dir r, ℓ.top, ?_, ?_, ?_⟩
      · have hm : D.graph.legEnd ℓ ∈ D.graph.legs ℓ.coupon ℓ.top := List.getElem_mem _
        rwa [hl, hc] at hm
      · rw [← dirParam_end, hb, dirParam_dirParam]
      · exact congrArg Prod.snd (portPoint_eq Λ c p)
    · exact e.elim0
  · refine ⟨List.ofFn fun j => (portAt (⟨c, top, j⟩ : D.graph.Leg)).1,
      List.sortedLT_ofFn_iff.2 fun i j hij => portAt_lt hij, fun z hz => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      exact portAt_fst_mem _
    refine List.forall₂_iff_get.2 ⟨by simp [Exists.Data.shape], fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    set ℓ : D.graph.Leg := ⟨c, top, ⟨j, hj⟩⟩ with hℓ
    obtain ⟨⟨c', p⟩, hz⟩ := (portEquiv Λ).surjective ℓ
    have hc : c = c' := by
      refine Eq.trans (congrArg (·.coupon) hz).symm ?_
      rcases p with p | p <;> rfl
    obtain rfl := hc
    obtain ⟨⟨i, b⟩, hend⟩ := (R.embedded Λ hψ hU hfree).1.endpoint.surjective (Sum.inl ⟨c, p⟩)
    obtain ⟨hp, a, ee, hsgn, hae, hvel, hfr⟩ := ha i b c p hend
    have hl := legEnd_of_endpointEquiv Λ hfree (x := ⟨c, p⟩) hend
    rw [hz] at hl
    set r := (edgeIndex D i).1 with hr
    set dr := D.graph.dir r with hdr
    set e := finTwoEquiv b == dr with he
    have hle : (D.graph.legs c top)[j] = (r, e) := hl
    have hport : ((R.embedded Λ hψ hU hfree).1.label c).portPoint p =
        ((portAt ℓ).1, level top) := by
      refine (portPoint_eq Λ c p).trans ?_
      rw [hz]
      rfl
    have hup : (((R.embedded Λ hψ hU hfree).1.label c).portEnd p).2 = ((e == dr) == !top) := by
      refine (congrArg Prod.snd (portEnd_eq Λ c p)).trans ?_
      rw [hz, hl]
      rfl
    have hx' : σ.symm r = Sum.inr i := σ.symm_apply_eq.2 rfl
    have hlev : dirParam dr (level e) = (b : ℕ) := by
      rw [he, ← dirParam_end, dirParam_dirParam]
    rw [hport] at hp hvel hfr
    rw [hup] at hsgn
    show IsLegAt (d.strand ((D.graph.legs c top)[j]).1) (d.framing ((D.graph.legs c top)[j]).1)
      (d.plaque c) ((D.graph.legs c top)[j]).2 top (portAt ℓ).1
    rw [hle]
    have hTe : outward dr • deriv (d.strand r) (level e) =
        a • fderiv ℝ (d.plaque c) ((portAt ℓ).1, level top) (0, 1) := by
      rw [hT, hx', hlev, hvel, map_smul, hdy]
    refine ⟨?_, ⟨0, -(outward e) * outward dr * a * outward top, ?_, ?_⟩, ?_⟩
    · show L.symm (x (σ.symm r) (dirParam dr (level e))) = _
      rw [hx', hlev, hp]
      rfl
    · clear_value e dr
      cases e <;> cases dr <;> cases top <;> simp [outward] at hsgn ⊢ <;> linarith
    · rw [show deriv (d.strand r) (level e) = outward dr •
        (a • fderiv ℝ (d.plaque c) ((portAt ℓ).1, level top) (0, 1)) by
          rw [← hTe, smul_smul]; cases dr <;> simp [outward],
        smul_smul, smul_smul, zero_smul, zero_add]
      congr 1
      cases top <;> simp [outward]
    · rw [hN, hx', hlev, hvel, hfr]
      set U := fderiv ℝ (d.plaque c) ((portAt ℓ).1, level top) (1, 0) with hUdef
      set V := fderiv ℝ (d.plaque c) ((portAt ℓ).1, level top) (0, 1) with hVdef
      have e1 : L.symm (a • fderiv ℝ (y c) ((portAt ℓ).1, level top) (0, 1)) = a • V := by
        rw [map_smul, hVdef, hdy]
      have e2 : L.symm (ee • fderiv ℝ (y c) ((portAt ℓ).1, level top) (1, 0)) = ee • U := by
        rw [map_smul, hUdef, hdy]
      show 0 < det3 U V (cross3 (L.symm (a • fderiv ℝ (y c) _ (0, 1)))
        (L.symm (ee • fderiv ℝ (y c) _ (1, 0))))
      rw [e1, e2]
      have hUV : LinearIndependent ℝ ![U, V] := LinearIndependent.pair_iff.2 fun p q hpq => by
        have hi := h.immersion c ((portAt ℓ).1, level top)
          ⟨Ioo_subset_Icc_self (portAt_fst_mem ℓ), by cases top <;> simp [level]⟩
        refine Prod.mk_eq_zero.1 ((injective_iff_map_eq_zero _).1 hi (p, q) (L.symm.injective ?_))
        rw [map_zero, ← hdy, show ((p, q) : ℝ × ℝ) = p • (1, 0) + q • (0, 1) by simp, map_add,
          map_smul, map_smul]
        exact hpq
      have e3 : det3 U V (cross3 (a • V) (ee • U)) = -(a * ee) * det3 U V (cross3 U V) := by
        simp only [det3, cross3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e3]
      exact mul_pos (neg_pos.2 hae) (det3_cross3_pos hUV)

end Diagram.Realisation

end RibbonGraphB

end
