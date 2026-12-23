/-
The meetings of straight bands without circles and returns run across the bands.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReturn
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSpanningArcs

/-!
# Crossing arcs of bands

Where a straight set meets the middle discs in arcs only, each meeting lies on one arc with its
ends on the rims.  In a family of bands this arc lies in one band, and its two ends do not lie on
one side of it when no side crosses a disc back directly.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsStraight.exists_arc_of_arcPart`: the arc through a meeting.
* `SkeinStructure.Guts.IsBandFamily.exists_spans_annulus`,
  `SkeinStructure.Guts.IsBandFamily.exists_spans_square`: the arc runs across its band.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- In a straight set a meeting with a middle disc whose component reaches the boundary lies on
an arc between two rim points, and the component is in this arc. -/
theorem DiscSystem.IsStraight.exists_arc_of_arcPart {T : Set X} (hS : D.IsStraight T) {x : X}
    (hx : x ∈ D.arcPart T) :
    ∃ (i : Fin m) (α : C(I, closedBall (0 : ℂ) 1)), Function.Injective α ∧
      (∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧
      (∀ s, D.slab i (α s, 0) ∈ T) ∧ x ∈ range (fun s => D.slab i (α s, 0)) ∧
      connectedComponentIn (T ∩ D.middle) x ⊆ range (fun s => D.slab i (α s, 0)) := by
  classical
  obtain ⟨hxT, y, hyc, hyb⟩ := hx
  obtain ⟨i, ⟨z, t⟩, ht, hze⟩ := mem_iUnion.1 hxT.2
  obtain rfl : t = 0 := ht
  obtain ⟨a, b, α, γ, hα, -, hαd, hγd, hαγ, hend, hcirc, hset⟩ := hS.arcs i
  let piece : Fin a ⊕ Fin b → Set X := fun w => (fun v => D.slab i (v, 0)) ''
    Sum.elim (fun j => range (α j)) (fun j => range (γ j)) w
  have hemb : Function.Injective fun v : closedBall (0 : ℂ) 1 => D.slab i (v, 0) := fun u v h =>
    (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h)).1
  have hc : Continuous fun v : closedBall (0 : ℂ) 1 => D.slab i (v, 0) :=
    (D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const)
  have hpc : ∀ w, IsClosed (piece w) := by
    rintro (j | j) <;> exact ((isCompact_range (map_continuous _)).image hc).isClosed
  have hpd : Pairwise fun w w' => Disjoint (piece w) (piece w') := by
    rintro (j | j) (j' | j') hne <;> refine (disjoint_image_iff hemb).2 ?_
    · exact hαd fun e => hne (by rw [e])
    · exact hαγ j j'
    · exact (hαγ j' j).symm
    · exact hγd fun e => hne (by rw [e])
  have hmem : z ∈ {z | D.slab i (z, 0) ∈ T} := by
    show D.slab i (z, 0) ∈ T
    rw [hze]
    exact hxT.1
  rw [hset] at hmem
  obtain ⟨w, hw⟩ : ∃ w, x ∈ piece w := by
    rcases hmem with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exacts [⟨.inl j, z, hj, hze⟩, ⟨.inr j, z, hj, hze⟩]
  -- the component stays in its piece
  let rest : Set X := (⋃ w' ∈ {w' | w' ≠ w}, piece w') ∪
    ⋃ l ∈ {l | l ≠ i}, D.slab l '' {p | p.2 = 0}
  have hrest : IsClosed rest := by
    refine ((toFinite _).isClosed_biUnion fun w' _ => hpc w').union
      ((toFinite _).isClosed_biUnion fun l _ => IsCompact.isClosed ?_)
    refine IsCompact.image ?_ (D.isOpenEmbedding_slab l).continuous
    rw [show {p : closedBall (0 : ℂ) 1 × ℝ | p.2 = 0} =
      (univ : Set (closedBall (0 : ℂ) 1)) ×ˢ ({0} : Set ℝ) from ext fun p => by simp]
    exact isCompact_univ.prod isCompact_singleton
  have hdis : Disjoint (piece w) rest := by
    refine disjoint_union_right.2 ⟨disjoint_iUnion₂_right.2 fun w' hw' => hpd hw'.symm,
      disjoint_iUnion₂_right.2 fun l hl => disjoint_left.2 ?_⟩
    rintro _ ⟨v, -, rfl⟩ ⟨p, -, hp⟩
    exact disjoint_left.1 (D.disjoint_range hl) ⟨p, hp⟩ ⟨_, rfl⟩
  have hcov : T ∩ D.middle ⊆ piece w ∪ rest := by
    rintro _ ⟨hyT, hym⟩
    obtain ⟨l, ⟨v, r⟩, hr, rfl⟩ := mem_iUnion.1 hym
    obtain rfl : r = 0 := hr
    by_cases hl : l = i
    · subst hl
      have hv : v ∈ {z | D.slab l (z, 0) ∈ T} := hyT
      rw [hset] at hv
      obtain ⟨w', hw'⟩ : ∃ w', D.slab l (v, 0) ∈ piece w' := by
        rcases hv with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exacts [⟨.inl j, v, hj, rfl⟩, ⟨.inr j, v, hj, rfl⟩]
      by_cases e : w' = w
      · exact Or.inl (e ▸ hw')
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨w', e, hw'⟩))
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, hl, _, rfl, rfl⟩))
  have hcomp : connectedComponentIn (T ∩ D.middle) x ⊆ piece w :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      (piece w) rest (hpc w) hrest ((connectedComponentIn_subset _ _).trans hcov)
      (by rw [hdis.inter_eq, inter_empty])).resolve_right fun h =>
        disjoint_left.1 hdis hw (h (mem_connectedComponentIn hxT))
  rcases w with j | j
  · have hsub : piece (.inl j) = range fun s => D.slab i (α j s, 0) :=
      (range_comp (fun v => D.slab i (v, 0)) (α j)).symm
    exact ⟨i, α j, (hα j).injective, hend j,
      fun s => hset.superset (Or.inl (mem_iUnion.2 ⟨j, mem_range_self s⟩)),
      hsub ▸ hw, hsub ▸ hcomp⟩
  · obtain ⟨v, ⟨s, rfl⟩, hv⟩ := hcomp hyc
    rw [← hv, D.slab_mem_boundary_iff] at hyb
    exact absurd hyb (hcirc j s).ne

/-- A connected part of a set covered by a band and a closed rest apart from it, which meets the
band, lifts to it. -/
theorem exists_lift_of_meets {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f : C(Y, X)}
    (hf : IsEmbedding f) {R T : Set X} (hR : IsClosed R) (hd : Disjoint (range f) R)
    (hcov : T ⊆ range f ∪ R) (g : C(I, X)) (hg : ∀ s, g s ∈ T) {p : Y}
    (hp : f p ∈ range g) : ∃ v : C(I, Y), ∀ s, f (v s) = g s := by
  have hin : range g ⊆ range f :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range g.continuous) _ R
      (isCompact_range f.continuous).isClosed hR ((range_subset_iff.2 hg).trans hcov)
      (by rw [hd.inter_eq, inter_empty])).resolve_right fun h =>
        disjoint_left.1 hd (mem_range_self p) (h hp)
  exact ⟨⟨fun s => hf.toHomeomorph.symm ⟨g s, hin (mem_range_self s)⟩,
    hf.toHomeomorph.symm.continuous.comp (g.continuous.subtype_mk _)⟩,
    fun s => congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨g s, _⟩)⟩

namespace IsBandFamily

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

variable (hk : ∀ i, D.sides i ≠ 0) (hS : D.IsStraight (bandUnion a q))
  (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
    (D.slab i (z, t) ∈ bandUnion a q ↔ D.slab i (z, 0) ∈ bandUnion a q))
  (hback : D.HasNoBacktrack (bandUnion a q))
  (hcirc : D.arcPart (bandUnion a q) = bandUnion a q ∩ D.middle)

include hk hS hwid hback hcirc

/-- A meeting of an annulus lies on an arc across it in the middle discs. -/
theorem exists_spans_annulus (H : IsBandFamily P a q) (i : Fin k) {p : Circle × I}
    (hp : a i p ∈ D.middle) :
    ∃ (i' : Fin m) (α : C(I, closedBall (0 : ℂ) 1)) (v : C(I, Circle × I)),
      (∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧ (∀ s, a i (v s) = D.slab i' (α s, 0)) ∧
      p ∈ range v ∧ ((v 0).2 = 0 ∧ (v 1).2 = 1 ∨ (v 0).2 = 1 ∧ (v 1).2 = 0) ∧
      connectedComponentIn (bandUnion a q ∩ D.middle) (a i p) ⊆
        range (fun s => D.slab i' (α s, 0)) := by
  obtain ⟨R, hR, hd, hsub, hcov⟩ := H.exists_rest (.inl i)
  simp only [Sum.elim_inl] at hd hsub hcov
  obtain ⟨i', α, hα, hend, hαT, hxα, hcomp⟩ := hS.exists_arc_of_arcPart (x := a i p)
    (hcirc ▸ ⟨hsub (mem_range_self p), hp⟩)
  obtain ⟨v, hv⟩ := exists_lift_of_meets (H.annulus i).1 hR hd hcov
    ⟨fun s => D.slab i' (α s, 0), (D.isOpenEmbedding_slab i').continuous.comp
      (α.continuous.prodMk continuous_const)⟩ hαT hxα
  have hmemv : p ∈ range v := by
    obtain ⟨s, hs⟩ := hxα
    exact ⟨s, (H.annulus i).1.injective ((hv s).trans hs)⟩
  have hside : ∀ s : I, s = 0 ∨ s = 1 → (v s).2 = 0 ∨ (v s).2 = 1 := fun s hs =>
    (H.annulus_boundary i _).1 (by
      rw [hv]
      exact (D.slab_mem_boundary_iff _ _).2 ((hend s).2 hs))
  refine ⟨i', α, v, hend, hv, hmemv, ?_, hcomp⟩
  have hne : (v 0).2 ≠ (v 1).2 := fun h => by
    obtain ⟨θ, hθ⟩ := exists_turnLift v
    have hγ := H.isSideCurve_annulus i (hside 0 (Or.inl rfl))
    refine hγ.false_of_return (i := i') hk hwid (hback _ _ hγ)
      ⟨fun r => a i (Circle.exp r.1, r.2), (a i).continuous.comp
        ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd)⟩ (fun s => rfl)
      α hα ⟨fun s => 2 * π * θ s, by fun_prop⟩ ⟨fun s => (v s).2, by fun_prop⟩ rfl h.symm
      (fun s => ?_) trivial trivial
    show a i (Circle.exp (2 * π * θ s), (v s).2) = _
    rw [hθ s, Prod.mk.eta, hv]
    rfl
  rcases hside 0 (Or.inl rfl) with h0 | h0 <;> rcases hside 1 (Or.inr rfl) with h1 | h1
  exacts [absurd (h0.trans h1.symm) hne, Or.inl ⟨h0, h1⟩, Or.inr ⟨h0, h1⟩,
    absurd (h0.trans h1.symm) hne]

/-- A meeting of a square lies on an arc across it in the middle discs, when its vertical sides
miss them. -/
theorem exists_spans_square (H : IsBandFamily P a q) (j : Fin l)
    (hvert : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) → q j p ∉ D.middle) {p : I × I}
    (hp : q j p ∈ D.middle) :
    ∃ (i' : Fin m) (α : C(I, closedBall (0 : ℂ) 1)) (v : C(I, I × I)),
      (∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧ (∀ s, q j (v s) = D.slab i' (α s, 0)) ∧
      p ∈ range v ∧ ((v 0).2 = 0 ∧ (v 1).2 = 1 ∨ (v 0).2 = 1 ∧ (v 1).2 = 0) ∧
      connectedComponentIn (bandUnion a q ∩ D.middle) (q j p) ⊆
        range (fun s => D.slab i' (α s, 0)) := by
  obtain ⟨R, hR, hd, hsub, hcov⟩ := H.exists_rest (.inr j)
  simp only [Sum.elim_inr] at hd hsub hcov
  obtain ⟨i', α, hα, hend, hαT, hxα, hcomp⟩ := hS.exists_arc_of_arcPart (x := q j p)
    (hcirc ▸ ⟨hsub (mem_range_self p), hp⟩)
  obtain ⟨v, hv⟩ := exists_lift_of_meets (H.square j).1 hR hd hcov
    ⟨fun s => D.slab i' (α s, 0), (D.isOpenEmbedding_slab i').continuous.comp
      (α.continuous.prodMk continuous_const)⟩ hαT hxα
  have hmemv : p ∈ range v := by
    obtain ⟨s, hs⟩ := hxα
    exact ⟨s, (H.square j).1.injective ((hv s).trans hs)⟩
  have hside : ∀ s : I, s = 0 ∨ s = 1 →
      ((v s).2 = 0 ∨ (v s).2 = 1) ∧ ((v s).1 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have hm : q j (v s) ∈ D.middle := by
      rw [hv]
      exact mem_iUnion.2 ⟨i', _, rfl, rfl⟩
    have hn : ¬ ((v s).1 = 0 ∨ (v s).1 = 1) := fun h => hvert _ h hm
    refine ⟨((H.square_boundary j _).1 ?_).resolve_left hn,
      unitInterval.pos_iff_ne_zero.2 fun h => hn (Or.inl h),
      unitInterval.lt_one_iff_ne_one.2 fun h => hn (Or.inr h)⟩
    rw [hv]
    exact (D.slab_mem_boundary_iff _ _).2 ((hend s).2 hs)
  refine ⟨i', α, v, hend, hv, hmemv, ?_, hcomp⟩
  have hne : (v 0).2 ≠ (v 1).2 := fun h => by
    have hγ := H.isSideCurve_square j (hside 0 (Or.inl rfl)).1
    refine hγ.false_of_return (i := i') hk hwid (hback _ _ hγ)
      ⟨fun r => q j (projIcc 0 1 zero_le_one r.1, r.2), (q j).continuous.comp
        (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk continuous_snd)⟩
      (fun s => rfl) α hα ⟨fun s => ((v s).1 : ℝ), by fun_prop⟩ ⟨fun s => (v s).2, by fun_prop⟩
      rfl h.symm (fun s => ?_) (hside 0 (Or.inl rfl)).2 (hside 1 (Or.inr rfl)).2
    show q j (projIcc 0 1 zero_le_one ((v s).1 : ℝ), (v s).2) = _
    rw [projIcc_val, Prod.mk.eta, hv]
    rfl
  rcases (hside 0 (Or.inl rfl)).1 with h0 | h0 <;> rcases (hside 1 (Or.inr rfl)).1 with h1 | h1
  exacts [absurd (h0.trans h1.symm) hne, Or.inl ⟨h0, h1⟩, Or.inr ⟨h0, h1⟩,
    absurd (h0.trans h1.symm) hne]

end IsBandFamily

end SkeinStructure.Guts

end
