/-
Potentials on the curves of a torus with two punctures.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurveSteps
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CutLabels

/-!
# Potentials on the curves of a torus with two punctures

Labels of the pairs of disjoint essential curves which cancel round triangles and pentagons are the
differences of a function.  On the curves which do not separate the function is known.  It is
continued to a curve `D` over any curve which does not separate and misses `D`.  The value does not
depend on this curve: if `D` separates, then all of them lie in one side of `D`, and there they are
joined by steps.

## Main results

* `AdditionalLemmas.Lego.mul_label_eq`: the continued function depends on the curve alone.
* `AdditionalLemmas.Lego.exists_potential_curve`: labels are the differences of a function.
-/

noncomputable section

open Set Surface Topology SimpleGraph Relation
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex
open Canon (SimpleClosedCurve ManifoldOrientation CutVertex NonseparatingCurve)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Lego

variable {P : Finset (standard 1)} {Γ : Type*} [Group Γ]

/-- Curves of one cut system each which have the same points or cross at most once are a step. -/
theorem isStep_of_isNear (o : ManifoldOrientation (𝓡 2) (puncturedTorus P))
    {x y : CutVertex 1 (puncturedTorus P)} (h : (x.curve 0).range = (y.curve 0).range ∨
      (x.curve 0).IsTransverse (y.curve 0) ∧ ((x.curve 0).range ∩ (y.curve 0).range).ncard ≤ 1) :
    x.IsStep y := by
  rcases h with h | ⟨ht, h⟩
  · refine .inl (.inl ⟨id, Equiv.refl _,
      (Canon.IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId, fun i => ?_⟩)
    rw [image_id, Subsingleton.elim i 0]
    exact h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · rw [ncard_eq_zero (Canon.finite_inter_range o ht)] at h
    exact .inl (.inr ⟨0, Equiv.refl _, disjoint_iff_inter_eq_empty.2 h,
      fun j hj => absurd (Subsingleton.elim j 0) hj⟩)
  · exact .inr ⟨0, ⟨ht, h⟩, fun j hj => absurd (Subsingleton.elim j 0) hj⟩

variable [CompactSpace (standard 1)] [ConnectedSpace (puncturedTorus P)]
  {L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
    {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ}
  {D : {C : Set (puncturedTorus P) // IsEssentialCurve C}}

/-- A potential continued to a curve off both ends of a step. -/
theorem mul_label_of_isStep (hP : P.card = 2) (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {k : CutVertex 1 (puncturedTorus P) → Γ} (hk : ∀ x y, x.IsStep y →
      linkLabel L (cutCurve hP x) (cutCurve hP y) = (k x)⁻¹ * k y)
    {x y : CutVertex 1 (puncturedTorus P)} (h : x.IsStep y) (hx : Disjoint (x.curve 0).range D.1)
    (hy : Disjoint (y.curve 0).range D.1) :
    k x * L (cutCurve hP x) D = k y * L (cutCurve hP y) D := by
  have hn : ∀ {x : CutVertex 1 (puncturedTorus P)}, Disjoint (x.curve 0).range D.1 →
      Near (curveGraph (puncturedTorus P)) (classOf (cutCurve hP x)) (classOf D) := fun h =>
    near_classOf (literalGraph_adj_of_disjoint h)
  have := hk x y h
  rw [linkLabel_of_isStep hP hL h (hn hx) (hn hy).symm, eq_inv_mul_iff_mul_eq] at this
  rw [← this, ← nearLabel_eq hL (C := cutCurve hP x) hx, ← nearLabel_eq hL (C := cutCurve hP y) hy,
    mul_assoc, mul_assoc, nearLabel_mul_symm hL (hn hy).symm, mul_one]

/-- **The continued potential** depends on the curve alone, for smooth curves which separate. -/
theorem mul_label_eq_of_areSides (hP : P.card = 2)
    (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {k : CutVertex 1 (puncturedTorus P) → Γ} (hk : ∀ x y, x.IsStep y →
      linkLabel L (cutCurve hP x) (cutCurve hP y) = (k x)⁻¹ * k y)
    {d : SimpleClosedCurve (𝓡 2) (puncturedTorus P)} (hd : D.1 = d.range)
    {e : ℝ × ℝ → puncturedTorus P} {U V : Set (puncturedTorus P)} (h : d.AreSides e U V)
    {x y : CutVertex 1 (puncturedTorus P)} (hx : (x.curve 0).range ⊆ U)
    (hy : (y.curve 0).range ⊆ U) :
    k x * L (cutCurve hP x) D = k y * L (cutCurve hP y) D := by
  let o : ManifoldOrientation (𝓡 2) (puncturedTorus P) :=
    Manifold.Orientation.toOther ((standardOrientation 1).restrictOpens (puncturedTorus P))
  have hc : ∀ c : NonseparatingCurve U,
      ∃ z : CutVertex 1 (puncturedTorus P), z.curve = fun _ => c.1 := fun c =>
    exists_cutVertex hP ⟨h.isConnected_right.nonempty.mono fun p hp hpc =>
      disjoint_left.1 h.disjoint (c.2.1 hpc) hp, by
      have := isPreconnected_compl_union h c.1.isCompact_range.isClosed isClosed_empty c.2.1
        (empty_subset V) c.2.2 (by rw [sdiff_empty]; exact h.isConnected_right.isPreconnected)
      rwa [union_empty] at this⟩
  choose v hv using hc
  have hoff : ∀ {z : CutVertex 1 (puncturedTorus P)}, (z.curve 0).range ⊆ U →
      Disjoint (z.curve 0).range D.1 := fun hz => hd ▸ disjoint_left.2 fun p hp =>
    h.left_subset (hz hp)
  have hvU : ∀ c, ((v c).curve 0).range ⊆ U := fun c => by
    rw [hv]
    exact c.2.1
  have hstep : ∀ {a b : NonseparatingCurve U}, NonseparatingCurve.IsNear a b →
      k (v a) * L (cutCurve hP (v a)) D = k (v b) * L (cutCurve hP (v b)) D := fun {a b} hab =>
    mul_label_of_isStep hP hL hk (isStep_of_isNear o (by rw [hv, hv]; exact hab)) (hoff (hvU a))
      (hoff (hvU b))
  have hcut : ∀ {z : CutVertex 1 (puncturedTorus P)}, (z.curve 0).range ⊆ U →
      ∃ c : NonseparatingCurve U, k z * L (cutCurve hP z) D = k (v c) * L (cutCurve hP (v c)) D :=
    fun {z} hz => ⟨⟨z.curve 0, hz, isPreconnected_sdiff h (z.curve 0).isCompact_range.isClosed hz
      (isConnected_compl_curve z).isPreconnected⟩, mul_label_of_isStep hP hL hk
        (isStep_of_isNear o (by rw [hv]; exact .inl rfl)) (hoff hz) (hoff (hvU _))⟩
  obtain ⟨a, ha⟩ := hcut hx
  obtain ⟨b, hb⟩ := hcut hy
  rw [ha, hb]
  obtain ⟨l, hl, hlast⟩ := NonseparatingCurve.exists_isChain_isNear o h.isOpen_left
    h.isConnected_left.isPreconnected a b
  refine (List.relationReflTransGen_of_exists_isChain_cons l hl hlast).rec ?_ ?_
  exacts [rfl, fun _ h ih => ih.trans (hstep h)]

/-- **The continued potential** depends on the curve alone. -/
theorem mul_label_eq (hP : P.card = 2) (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {k : CutVertex 1 (puncturedTorus P) → Γ} (hk : ∀ x y, x.IsStep y →
      linkLabel L (cutCurve hP x) (cutCurve hP y) = (k x)⁻¹ * k y)
    {x y : CutVertex 1 (puncturedTorus P)} (hx : Disjoint (x.curve 0).range D.1)
    (hy : Disjoint (y.curve 0).range D.1) :
    k x * L (cutCurve hP x) D = k y * L (cutCurve hP y) D := by
  let o : ManifoldOrientation (𝓡 2) (puncturedTorus P) :=
    Manifold.Orientation.toOther ((standardOrientation 1).restrictOpens (puncturedTorus P))
  have hn : ∀ {A B : {C : Set (puncturedTorus P) // IsEssentialCurve C}}, Disjoint A.1 B.1 →
      Near (curveGraph (puncturedTorus P)) (classOf A) (classOf B) := fun h =>
    near_classOf (literalGraph_adj_of_disjoint h)
  -- a smooth curve beside the given one
  obtain ⟨d, hdO, hDd, hd, -, -⟩ := exists_push o D.2
    (O := ((x.curve 0).range ∪ (y.curve 0).range)ᶜ)
    ((x.curve 0).isCompact_range.union (y.curve 0).isCompact_range).isClosed.isOpen_compl
    (subset_compl_iff_disjoint_right.2 (hx.union_left hy).symm)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) (puncturedTorus P)))
  obtain ⟨hdx, hdy⟩ := disjoint_union_right.1 (subset_compl_iff_disjoint_right.1 hdO)
  suffices h : k x * L (cutCurve hP x) ⟨d.range, hd⟩ = k y * L (cutCurve hP y) ⟨d.range, hd⟩ by
    have key : ∀ {z : CutVertex 1 (puncturedTorus P)}, Disjoint (z.curve 0).range D.1 →
        Disjoint d.range (z.curve 0).range →
        L (cutCurve hP z) ⟨d.range, hd⟩ * L ⟨d.range, hd⟩ D = L (cutCurve hP z) D :=
      fun {z} hz hdz => by
      have h1 : Disjoint (cutCurve hP z).1 d.range := hdz.symm
      have h2 : Disjoint d.range D.1 := hDd.symm
      rw [← nearLabel_eq hL (D := ⟨d.range, hd⟩) h1, ← nearLabel_eq hL (C := ⟨d.range, hd⟩) h2,
        ← nearLabel_eq hL (C := cutCurve hP z) hz, nearLabel_mul hL (hn h1) (hn h2) (hn hz)]
    rw [← key hx hdx, ← key hy hdy, ← mul_assoc, h, mul_assoc]
  by_cases hc : IsPreconnected d.rangeᶜ
  · -- a curve which does not separate is a step away
    obtain ⟨z, hz⟩ := exists_cutVertex hP (c := d) ⟨⟨_, disjoint_right.1 hdx ⟨0, rfl⟩⟩, hc⟩
    have hzd : cutCurve hP z = ⟨d.range, hd⟩ := Subtype.ext (by simp only [cutCurve, hz])
    have key : ∀ {x : CutVertex 1 (puncturedTorus P)}, Disjoint d.range (x.curve 0).range →
        k x * L (cutCurve hP x) ⟨d.range, hd⟩ = k z := fun {x} hx => by
      have h1 : x.IsStep z := .inl (.inr ⟨0, Equiv.refl _, by simpa only [hz] using hx.symm,
        fun j hj => absurd (Subsingleton.elim j 0) hj⟩)
      rw [← hzd, ← nearLabel_eq hL (by rw [hzd]; exact hx.symm), ← linkLabel_of_near hL
        (hn (by rw [hzd]; exact hx.symm)), hk x z h1, mul_inv_cancel_left]
    rw [key hdx, key hdy]
  -- curves off a curve which separates lie on one side of it
  obtain ⟨e, U, V, h⟩ := SimpleClosedCurve.exists_areSides o hc
  have hside : ∀ {x : CutVertex 1 (puncturedTorus P)}, Disjoint d.range (x.curve 0).range →
      (x.curve 0).range ⊆ U ∨ (x.curve 0).range ⊆ V := fun {x} hx =>
    (isPreconnected_range (x.curve 0).contMDiff_toFun.continuous).subset_or_subset h.isOpen_left
      h.isOpen_right h.disjoint (h.union_eq ▸ subset_compl_iff_disjoint_left.2 hx)
  have hno : ∀ {x y : CutVertex 1 (puncturedTorus P)}, (x.curve 0).range ⊆ U →
      (y.curve 0).range ⊆ V → False := fun {x y} hx hy => by
    refine x.maximal (y.curve 0) (fun i => ?_) ?_
    · rw [Subsingleton.elim i 0]
      exact h.disjoint.mono hx hy
    have hX := (x.curve 0).isCompact_range.isClosed
    have hY := (y.curve 0).isCompact_range.isClosed
    have := isPreconnected_compl_union h hX hY hx hy
      (isPreconnected_sdiff h hX hx (isConnected_compl_curve x).isPreconnected)
      (isPreconnected_sdiff h.symm hY hy (isConnected_compl_curve y).isPreconnected)
    rwa [compl_union, ← sdiff_eq,
      ← show ⋃ i, (x.curve i).range = (x.curve 0).range from ciSup_unique] at this
  rcases hside hdx with hx' | hx' <;> rcases hside hdy with hy' | hy'
  exacts [mul_label_eq_of_areSides hP hL hk rfl h hx' hy', (hno hx' hy').elim, (hno hy' hx').elim,
    mul_label_eq_of_areSides hP hL hk rfl h.symm hx' hy']

/-- **Potentials of labels.**  Labels of the pairs of disjoint curves of a torus with two punctures
which cancel round triangles and pentagons are the differences of a function, as long as one of the
two curves does not separate. -/
theorem exists_potential_curve (hP : P.card = 2) (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    (hp : IsPentagonal L) : ∃ h : {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ,
      ∀ C D, Disjoint C.1 D.1 → IsPreconnected C.1ᶜ → L C D = (h C)⁻¹ * h D := by
  classical
  let o : ManifoldOrientation (𝓡 2) (puncturedTorus P) :=
    Manifold.Orientation.toOther ((standardOrientation 1).restrictOpens (puncturedTorus P))
  obtain ⟨k, hk⟩ := exists_potential_cutVertex hP hL hp
  let h : {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ := fun D =>
    if hD : ∃ x : CutVertex 1 (puncturedTorus P), Disjoint (x.curve 0).range D.1 then
      k hD.choose * L (cutCurve hP hD.choose) D else 1
  have hh : ∀ {x : CutVertex 1 (puncturedTorus P)} {D}, Disjoint (x.curve 0).range D.1 →
      h D = k x * L (cutCurve hP x) D := fun {x D} hx => by
    have hD : ∃ x : CutVertex 1 (puncturedTorus P), Disjoint (x.curve 0).range D.1 := ⟨x, hx⟩
    simp only [h, dif_pos hD]
    exact mul_label_eq hP hL hk hD.choose_spec hx
  refine ⟨h, fun C D hCD hC => ?_⟩
  obtain ⟨c, H, hc, hcO, hCc, -, -⟩ := exists_homeomorph_push o C.2
    D.2.1.isCompact.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.2 hCD)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) (puncturedTorus P)))
  have hcD : Disjoint c.range D.1 := subset_compl_iff_disjoint_right.1 hcO
  obtain ⟨η, -, hη⟩ := D.2.1
  obtain ⟨x, hx⟩ := exists_cutVertex hP (c := c)
    ⟨⟨η 1, disjoint_right.1 hcD (hη ▸ mem_range_self 1)⟩, by
      rw [← hc, ← image_compl_eq H.bijective]
      exact hC.image H H.continuous.continuousOn⟩
  have hxc : (x.curve 0).range = c.range := by rw [hx]
  have hn : ∀ {A B : {C : Set (puncturedTorus P) // IsEssentialCurve C}}, Disjoint A.1 B.1 →
      Near (curveGraph (puncturedTorus P)) (classOf A) (classOf B) := fun h =>
    near_classOf (literalGraph_adj_of_disjoint h)
  have h1 : Disjoint C.1 (x.curve 0).range := hxc ▸ hCc
  have h2 : Disjoint (x.curve 0).range D.1 := hxc ▸ hcD
  change Disjoint C.1 (cutCurve hP x).1 at h1
  change Disjoint (cutCurve hP x).1 D.1 at h2
  rw [hh (x := x) h1.symm, hh (x := x) h2, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    ← nearLabel_eq hL hCD, ← nearLabel_mul hL (hn h1) (hn h2) (hn hCD), nearLabel_eq hL h2,
    ← nearLabel_eq hL h1.symm, inv_eq_of_mul_eq_one_left (nearLabel_mul_symm hL (hn h1))]

end AdditionalLemmas.Lego
