/-
The vertical sides of squares are moved off the middle discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Changes
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.Squares
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Parabolic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFreeArcs

/-!
# Vertical sides off the discs

In a prime system the middle discs meet the parabolic annuli in gaps, each an arc across its
annulus.  The vertical sides of squares whose ends are not joined beside their annulus are arcs
across it too.  So annulus by annulus they are moved off the gaps.

## Main results

* `SkeinStructure.Guts.exists_isSpanningArc_of_not_joinedIn`: arcs across the annuli.
* `SkeinStructure.Guts.IsBandFamily.exists_vertical_off_middle`: the vertical sides moved off the
  middle discs.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X}

/-- An injective arc of disjoint closed annuli with exactly its ends on their circles, the ends
not joined along the circles, spans one of the annuli. -/
theorem exists_isSpanningArc_of_not_joinedIn {k : ℕ} {A : Fin k → C(Circle × I, X)}
    (hA : ∀ i, IsEmbedding (A i))
    (hd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hcov : parabolic P = ⋃ i, range (A i)) (hP : ∀ i p, A i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    {f : C(I, X)} (hf : Function.Injective f) (hfpar : ∀ t, f t ∈ parabolic P)
    (hfP : ∀ t, f t ∈ P ↔ t = 0 ∨ t = 1) (hn : ¬ JoinedIn (P ∩ parabolic P) (f 0) (f 1)) :
    ∃ (i : Fin k) (u : C(I, Circle × I)), IsSpanningArc u ∧ range (A i ∘ u) = range f := by
  obtain ⟨i, hi⟩ := exists_subset_of_isPreconnected
    (fun i => (isCompact_range (A i).continuous).isClosed) hd (isPreconnected_range f.continuous)
    (range_nonempty f) (by rintro _ ⟨t, rfl⟩; exact hcov.subset (hfpar t))
  let e := (hA i).toHomeomorph
  let u : C(I, Circle × I) := ⟨fun t => e.symm ⟨f t, hi (mem_range_self t)⟩,
    e.symm.continuous.comp (f.continuous.subtype_mk _)⟩
  have hu : ∀ t, A i (u t) = f t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
  have hinj : Function.Injective u := fun t t' h => hf (by rw [← hu, ← hu, h])
  have hend : ∀ t, ((u t).2 = 0 ∨ (u t).2 = 1) ↔ (t = 0 ∨ t = 1) := fun t => by
    rw [← hP i, hu, hfP]
  have hne : (u 0).2 ≠ (u 1).2 := fun h => hn <| by
    obtain ⟨γ⟩ : Joined (u 0).1 (u 1).1 := PathConnectedSpace.joined _ _
    refine ⟨⟨⟨fun t => A i (γ t, (u 0).2),
      (A i).continuous.comp (γ.continuous.prodMk continuous_const)⟩, ?_, ?_⟩, fun t => ?_⟩
    · show A i (γ 0, (u 0).2) = f 0
      rw [γ.source, ← hu]
    · show A i (γ 1, (u 0).2) = f 1
      rw [γ.target, h, ← hu]
    · exact ⟨(hP i _).2 ((hend 0).2 (Or.inl rfl)), hcov.superset (mem_iUnion.2 ⟨i, _, rfl⟩)⟩
  have hemb : IsEmbedding u := (u.continuous.isClosedEmbedding hinj).isEmbedding
  rcases (hend 0).2 (Or.inl rfl) with h0 | h0
  · have h1 : (u 1).2 = 1 := ((hend 1).2 (Or.inr rfl)).resolve_left fun h => hne (h0.trans h.symm)
    refine ⟨i, u, ⟨hemb, fun s => ⟨fun h => ?_, fun h => h ▸ h0⟩,
      fun s => ⟨fun h => ?_, fun h => h ▸ h1⟩⟩, congrArg range (funext hu)⟩
    · exact ((hend s).1 (Or.inl h)).resolve_right fun e => zero_ne_one ((e ▸ h).symm.trans h1)
    · exact ((hend s).1 (Or.inr h)).resolve_left fun e => zero_ne_one (h0.symm.trans (e ▸ h))
  · have h1 : (u 1).2 = 0 := ((hend 1).2 (Or.inr rfl)).resolve_right fun h => hne (h0.trans h.symm)
    let v : C(I, Circle × I) :=
      u.comp (unitInterval.symmHomeomorph : C(I, I))
    have hv : ∀ s, v s = u (unitInterval.symm s) := fun s => rfl
    refine ⟨i, v, ⟨hemb.comp unitInterval.symmHomeomorph.isEmbedding, fun s => ?_, fun s => ?_⟩, ?_⟩
    · rw [hv]
      refine ⟨fun h => ?_, fun h => by rw [h, unitInterval.symm_zero, h1]⟩
      rcases (hend _).1 (Or.inl h) with e | e
      · exact absurd ((e ▸ h).symm.trans h0) zero_ne_one
      · exact unitInterval.symm_eq_one.1 e
    · rw [hv]
      refine ⟨fun h => ?_, fun h => by rw [h, unitInterval.symm_one, h0]⟩
      rcases (hend _).1 (Or.inr h) with e | e
      · exact unitInterval.symm_eq_zero.1 e
      · exact absurd (h1.symm.trans (e ▸ h)) zero_ne_one
    · show range (A i ∘ u ∘ unitInterval.symm) = range f
      rw [← Function.comp_assoc]
      refine (unitInterval.symmHomeomorph.surjective.range_comp _).trans ?_
      exact congrArg range (funext hu)

variable {m : ℕ} {D : DiscSystem P m}

/-- The vertical side `e` of a square, as an arc. -/
private def verticalSide (q : C(I × I, X)) (e : Bool) : C(I, X) :=
  q.comp ⟨fun v => (endOf e, v), continuous_const.prodMk continuous_id⟩

/-- The gap after an edge on the middle of its disc, as an arc. -/
private def gapCurve (D : DiscSystem P m) (g : Σ i, Fin (D.sides i)) : C(I, X) :=
  ⟨fun u => D.slab g.1 (D.gapArc g.1 g.2 u, 0), (D.isOpenEmbedding_slab g.1).continuous.comp
    ((DiscSystem.continuous_gapArc g.1 g.2).prodMk continuous_const)⟩

omit [T2Space X] in
/-- **The vertical sides of squares are moved off the middle discs.** -/
theorem IsBandFamily.exists_vertical_off_middle (hX : IsPared P) (hD : D.IsPrime) {k l : ℕ}
    {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q)
    (hq : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1))) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      ∀ j p, (p.1 = 0 ∨ p.1 = 1) → h 1 (q j p) ∉ D.middle := by
  classical
  have := hX.t2Space
  obtain ⟨n, A, hA, hAd, hcov, hAP, -, -⟩ := hX.exists_annuli
  -- the vertical sides span annuli
  have hspanV : ∀ v : Fin l × Bool, ∃ (i : Fin n) (u : C(I, Circle × I)),
      IsSpanningArc u ∧ range (A i ∘ u) = range (verticalSide (q v.1) v.2) := fun v =>
    exists_isSpanningArc_of_not_joinedIn hA hAd hcov hAP
      (fun x y h => congrArg Prod.snd ((H.square v.1).1.injective h))
      (fun x => H.vertical_mem_parabolic v.1 (p := (endOf v.2, x)) (endOf_eq v.2))
      (fun x => (H.square v.1).2.2 _) (hq v.1 _ (endOf_eq v.2))
  -- so do the gaps
  have hspanG : ∀ g : Σ i, Fin (D.sides i), ∃ (i : Fin n) (u : C(I, Circle × I)),
      IsSpanningArc u ∧ range (A i ∘ u) = range (gapCurve D g) := fun g => by
    refine exists_isSpanningArc_of_not_joinedIn hA hAd hcov hAP (fun x y h => ?_)
      (fun x => (DiscSystem.slab_gapArc_mem g.1 g.2 x 0).1)
      (fun x => (DiscSystem.slab_gapArc_mem g.1 g.2 x 0).2) ?_
    · exact (DiscSystem.eq_of_gapArc_eq
        (Prod.mk.inj ((D.isOpenEmbedding_slab g.1).injective h)).1).2
    · have := hD.not_joinedIn_gap hX g.1 g.2 0
      have e : ∀ u : I, D.gapArc g.1 g.2 u =
          DiscSystem.rimPoint (π * (2 * (g.2 : ℕ) + 1 + (u : ℝ)) / D.sides g.1) := fun u => rfl
      show ¬ JoinedIn _ (D.slab g.1 (D.gapArc g.1 g.2 0, 0)) (D.slab g.1 (D.gapArc g.1 g.2 1, 0))
      rw [e, e, Icc.coe_zero, Icc.coe_one]
      norm_num [add_assoc] at this ⊢
      exact this
  choose iv uv huv hrv using hspanV
  choose ig ug hug hrg using hspanG
  have hne : ∀ {i i' : Fin n} {x : X}, x ∈ range (A i) → x ∈ range (A i') → i = i' :=
    fun {i i' x} h h' => by_contra fun hii => disjoint_left.1 (hAd hii) h h'
  -- the vertical sides are disjoint, and so are the gaps
  have hVd : ∀ v v' : Fin l × Bool, v ≠ v' →
      Disjoint (range (verticalSide (q v.1) v.2)) (range (verticalSide (q v'.1) v'.2)) := by
    rintro ⟨j, e⟩ ⟨j', e'⟩ hvv
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain rfl : j' = j := by
      by_contra hjj
      exact disjoint_left.1
        (H.disjoint (show (Sum.inr j' : Fin k ⊕ Fin l) ≠ Sum.inr j by simp [hjj]))
        (mem_range_self _) ⟨_, hy.symm⟩
    have he : e' = e := endOf_injective (congrArg Prod.fst ((H.square j').1.injective hy))
    exact hvv (he ▸ rfl)
  have hGd : ∀ g g' : Σ i, Fin (D.sides i), g ≠ g' →
      Disjoint (range (gapCurve D g)) (range (gapCurve D g')) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hgg
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain rfl : i' = i := by
      by_contra hii
      exact disjoint_left.1 (D.disjoint_range hii) (mem_range_self _) ⟨_, hy.symm⟩
    have he : j' = j := (DiscSystem.eq_of_gapArc_eq
      (Prod.mk.inj ((D.isOpenEmbedding_slab i').injective hy)).1).1
    exact hgg (he ▸ rfl)
  -- one annulus after another
  have key : ∀ s : Finset (Fin n), ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ v, iv v ∈ s → ∀ x, h 1 (verticalSide (q v.1) v.2 x) ∉ D.middle) ∧
      ∀ y ∈ parabolic P, (∀ i ∈ s, y ∉ range (A i)) → h 1 y = y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Homeomorph.refl X, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
        fun v hv => absurd hv (Finset.notMem_empty _), fun _ _ _ => rfl⟩
    | insert i s his ih =>
      obtain ⟨h, hh, hmove, hfix⟩ := ih
      let Vi := {v : Fin l × Bool // iv v = i}
      let Gi := {g : Σ i, Fin (D.sides i) // ig g = i}
      let eV := (Fintype.equivFin Vi).symm
      let eG := (Fintype.equivFin Gi).symm
      have hdis : ∀ {ι : Type} (c : ι → C(I, X)) (w : ι → C(I, Circle × I)),
          (∀ b, range (A i ∘ w b) = range (c b)) → ∀ b b',
          Disjoint (range (c b)) (range (c b')) → Disjoint (range (w b)) (range (w b')) := by
        intro ι c w hw b b' hd
        rw [← hw, ← hw, range_comp (A i), range_comp (A i)] at hd
        exact Disjoint.of_image hd
      have hwV : ∀ b, range (A i ∘ uv (eV b).1) = range (verticalSide (q (eV b).1.1) (eV b).1.2) :=
        fun b => by
          have := hrv (eV b).1
          rwa [(eV b).2] at this
      have hwG : ∀ b, range (A i ∘ ug (eG b).1) = range (gapCurve D (eG b).1) :=
        fun b => by
          have := hrg (eG b).1
          rwa [(eG b).2] at this
      obtain ⟨K, hK, hKfix, hKoff⟩ :=
        (isParabolicAnnulus_of_disjoint hA hAd hcov hAP i).exists_free_arcs hX
          (v := fun b => uv (eV b).1) (g := fun b => ug (eG b).1)
          (fun b => huv _) (fun b => hug _)
          (fun b b' hbb => hdis _ _ hwV b b' (hVd _ _ fun e => hbb (eV.injective (Subtype.ext e))))
          (fun b b' hbb => hdis _ _ hwG b b' (hGd _ _ fun e => hbb (eG.injective (Subtype.ext e))))
      refine ⟨_, hh.trans hK, fun v hv x => ?_, fun y hy hyn => ?_⟩
      · show K 1 (h 1 (verticalSide (q v.1) v.2 x)) ∉ D.middle
        have hvpar : verticalSide (q v.1) v.2 x ∈ parabolic P :=
          H.vertical_mem_parabolic v.1 (p := (endOf v.2, x)) (endOf_eq v.2)
        have hvA : verticalSide (q v.1) v.2 x ∈ range (A (iv v)) :=
          range_comp_subset_range _ _ ((hrv v).superset (mem_range_self x))
        by_cases hvs : iv v ∈ s
        · have hpar : h 1 (verticalSide (q v.1) v.2 x) ∈ parabolic P :=
            (image_parabolic_homeomorph (h 1) (hh.2.2 1)).subset (mem_image_of_mem _ hvpar)
          rw [hKfix 1 _ hpar fun hi => ?_]
          · exact hmove v hvs x
          · have h1 : h 1 (verticalSide (q v.1) v.2 x) = verticalSide (q v.1) v.2 x :=
              (h 1).injective (hfix _ hpar fun j hj hjm => his (hne hi hjm ▸ hj))
            exact his (hne (h1 ▸ hi) hvA ▸ hvs)
        · obtain rfl : iv v = i := (Finset.mem_insert.1 hv).resolve_right hvs
          rw [hfix _ hvpar fun j hj hjm => hvs (hne hjm hvA ▸ hj)]
          obtain ⟨t, ht⟩ := (hrv v).superset (mem_range_self x)
          rw [← ht]
          intro hmid
          obtain ⟨i', ⟨z, r⟩, (rfl : r = 0), he⟩ := mem_iUnion.1 hmid
          have hpar : D.slab i' (z, 0) ∈ parabolic P := by
            rw [he]
            exact (image_parabolic_homeomorph (K 1) (hK.2.2 1)).subset
              (mem_image_of_mem _ (hcov.superset (mem_iUnion.2 ⟨_, mem_range_self _⟩)))
          obtain ⟨j, w, rfl⟩ :=
            DiscSystem.exists_eq_gapArc (by have := hD.two_le_sides i'; omega) hpar
          -- the moved point stays on its annulus
          have hin : K 1 (A (iv v) (uv v t)) ∈ range (A (iv v)) := by
            by_contra hout
            have hpar' := (image_parabolic_homeomorph (K 1) (hK.2.2 1)).subset
              (mem_image_of_mem (K 1)
                (hcov.superset (mem_iUnion.2 ⟨iv v, mem_range_self (uv v t)⟩)))
            exact hout ⟨_, ((K 1).injective (hKfix 1 _ hpar' hout)).symm⟩
          have hgA : ig ⟨i', j⟩ = iv v :=
            hne (range_comp_subset_range _ _ ((hrg ⟨i', j⟩).superset
              ⟨w, show gapCurve D ⟨i', j⟩ w = K 1 (A (iv v) (uv v t)) from he⟩)) hin
          obtain ⟨r', hr'⟩ := (hrg ⟨i', j⟩).superset
            ⟨w, show gapCurve D ⟨i', j⟩ w = K 1 (A (iv v) (uv v t)) from he⟩
          have hoff := hKoff (eV.symm ⟨v, rfl⟩) t (eG.symm ⟨⟨i', j⟩, hgA⟩) r'
          simp only [Equiv.apply_symm_apply] at hoff
          exact hoff (by rw [← hr', Function.comp_apply, hgA])
      · show K 1 (h 1 y) = y
        rw [hfix y hy fun j hj => hyn j (Finset.mem_insert_of_mem hj),
          hKfix 1 y hy (hyn i (Finset.mem_insert_self i s))]
  obtain ⟨h, hh, hmove, -⟩ := key Finset.univ
  refine ⟨h, hh, fun j p hp => ?_⟩
  obtain ⟨e, he⟩ := exists_endOf hp
  have := hmove (j, e) (Finset.mem_univ _) p.2
  rwa [show verticalSide (q j) e p.2 = q j p from congrArg (q j) (Prod.ext he rfl)] at this

end SkeinStructure.Guts

end
