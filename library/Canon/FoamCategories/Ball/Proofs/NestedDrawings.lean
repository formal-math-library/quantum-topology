/-
One drawing of descending arcs adapted to two concentric discs.
-/
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.Lemmas.FloerLinks.Adapted.RunsSides
import Canon.Lemmas.FloerLinks.MorseFlat.DiscDrawing
import Canon.Lemmas.FloerLinks.MoveStep.RimDrawing

/-!
# Nested drawings

A link with descending arcs over a disc meets its rim transversally, one point over each point
there.  With such arcs over two concentric discs it is drawn with each segment and each crossing
on one side of each rim by a chart that keeps both discs; the crossings outside the larger disc
are numbered first, then those between the rims.

## Main results

* `FloerLinks.LocalMaps.crossesRim_of_descendingArcs`: the link at the rim.
* `FloerLinks.LocalMaps.exists_nestedDrawing`: one drawing for two crossed rims.
* `FloerLinks.LocalMaps.hasNestedDrawings`: **the drawing adapted to both discs.**
-/

noncomputable section

open Set FoamCat GlFoam
open scoped Manifold ContDiff

namespace FloerLinks.LocalMaps

variable {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- The squared distance from a place has the radial speed of a moved parameter as before. -/
theorem radialSpeed_add_int (L : Canon.Link) (c : ℝ × ℝ) (i : Fin L.numComponents) (s : ℝ)
    (k : ℤ) : L.radialSpeed c i (s + k) = L.radialSpeed c i s := by
  have h := (L.hasDerivAt_sqDist_self c i (s + k)).comp_add_const s (k : ℝ)
  have e : (fun x => L.sqDist c i (x + k)) = L.sqDist c i :=
    funext fun x => by simp only [Canon.Link.sqDist, L.shadow_add_int]
  rw [e] at h
  linarith [h.unique (L.hasDerivAt_sqDist_self c i s)]

/-- A parameter over the rim is an end of an arc, moved by an integer. -/
theorem exists_end_of_sqDist_eq (A : L.DescendingArcs c r m) {i : Fin L.numComponents} {s : ℝ}
    (h : L.sqDist c i s = r ^ 2) :
    ∃ j, A.comp j = i ∧ ∃ k : ℤ, s + k ∈ ({A.lo j, A.hi j} : Set ℝ) := by
  obtain ⟨j, rfl, k, hk⟩ := A.cover i s (show L.sqDist c i s ≤ r ^ 2 from h.le)
  refine ⟨j, rfl, k, ?_⟩
  by_contra hne
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
  have hin : L.sqDist c (A.comp j) (s + k) < r ^ 2 :=
    A.mem_open j _ ⟨lt_of_le_of_ne hk.1 (Ne.symm hne.1), lt_of_le_of_ne hk.2 hne.2⟩
  simp only [Canon.Link.sqDist, L.shadow_add_int] at hin h
  linarith

/-- **Descending arcs cross the rim** transversally, one point over each point of it. -/
theorem crossesRim_of_descendingArcs (A : L.DescendingArcs c r m) :
    Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r where
  radius_pos := A.radius_pos
  transverse i θ h0 := by
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at h0 ⊢
    have hd := (L.hasDerivAt_sqDist_self c i ((2 * Real.pi)⁻¹ * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)⁻¹)
    rw [show deriv (fun t => (L.curve i ((2 * Real.pi)⁻¹ * t) 0 - c.1) ^ 2 +
      (L.curve i ((2 * Real.pi)⁻¹ * t) 1 - c.2) ^ 2) θ = _ from hd.deriv]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (by positivity)
    obtain ⟨j, rfl, k, hk⟩ := exists_end_of_sqDist_eq A h0
    rw [← radialSpeed_add_int L c _ _ k]
    rcases mem_insert_iff.1 hk with e | e
    · rw [e]
      exact (A.speed_lo j).ne
    · rw [mem_singleton_iff.1 e]
      exact (A.speed_hi j).ne'
  injective i i' s s' hst hrim := by
    simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply] at hst hrim ⊢
    have h0 : L.sqDist c i ((2 * Real.pi)⁻¹ * s) = r ^ 2 :=
      sub_eq_zero.1 ((MorseFlat.mem_frontier_iff_discFun A.radius_pos.ne').1 hrim)
    have hsh : L.shadow i ((2 * Real.pi)⁻¹ * s) = L.shadow i' ((2 * Real.pi)⁻¹ * s') := hst
    have h1 : L.sqDist c i' ((2 * Real.pi)⁻¹ * s') = r ^ 2 := by
      rw [← h0, Canon.Link.sqDist, Canon.Link.sqDist, hsh]
    obtain ⟨j, rfl, k, hk⟩ := exists_end_of_sqDist_eq A h0
    obtain ⟨j', rfl, k', hk'⟩ := exists_end_of_sqDist_eq A h1
    obtain ⟨rfl, e⟩ := A.rim_injective j j' _ hk _ hk' (by
      rw [L.shadow_add_int, L.shadow_add_int, hsh])
    exact (L.curve_add_int _ _ k).symm.trans
      ((congrArg (L.curve (A.comp j)) e).trans (L.curve_add_int _ _ k'))

/-- The first places are those of a down closed predicate. -/
theorem lt_card_filter_iff {n : ℕ} {Q : Fin n → Prop} [DecidablePred Q]
    (hQ : ∀ ⦃a b : Fin n⦄, a ≤ b → Q b → Q a) (x : Fin n) :
    (x : ℕ) < (Finset.univ.filter Q).card ↔ Q x := by
  constructor
  · intro hx
    by_contra h
    have hsub : Finset.univ.filter Q ⊆ Finset.Iio x := fun y hy =>
      Finset.mem_Iio.2 (not_le.1 fun hle => h (hQ hle (Finset.mem_filter.1 hy).2))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic x ⊆ Finset.univ.filter Q := fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ (Finset.mem_Iic.1 hy) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- A diagram with every segment and quadrilateral on one side of each rim of two discs, one in
the other, fits both once renumbered from outside. -/
theorem exists_renumber_fitsNested (D : DrawnDiagram) {U U₁ : Set (ℝ × ℝ)} (hsub : U ⊆ U₁)
    (hseg : ∀ e, InDisc D U e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅)
    (hhull : ∀ x, convexHull ℝ (corners D x) ⊆ interior U ∨
      Disjoint (convexHull ℝ (corners D x)) U)
    (hseg₁ : ∀ e, InDisc D U₁ e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior U₁ = ∅)
    (hhull₁ : ∀ x, convexHull ℝ (corners D x) ⊆ interior U₁ ∨
      Disjoint (convexHull ℝ (corners D x)) U₁) :
    ∃ (σ : Equiv.Perm (Fin D.numCrossings)) (n n₁ : ℕ), n₁ ≤ n ∧
      FitsDisc (renumber D σ) U n ∧ FitsDisc (renumber D σ) U₁ n₁ := by
  classical
  let P := fun x => ¬convexHull ℝ (corners D x) ⊆ interior U
  let P₁ := fun x => ¬convexHull ℝ (corners D x) ⊆ interior U₁
  have hP : ∀ x, P₁ x → P x := fun x h₁ h => h₁ (h.trans (interior_mono hsub))
  let f : Fin D.numCrossings → ℕ := fun x => if P₁ x then 0 else if P x then 1 else 2
  let τ := Tuple.sort f
  have hmono : Monotone (f ∘ τ) := Tuple.monotone_sort f
  have hdown : ∀ ⦃a b : Fin D.numCrossings⦄, a ≤ b → P (τ b) → P (τ a) := by
    intro a b hab hb
    refine Classical.byContradiction fun ha => ?_
    have := hmono hab
    simp only [Function.comp_apply, f, if_neg ha, if_neg (fun h => ha (hP _ h)), if_pos hb] at this
    split_ifs at this <;> omega
  have hdown₁ : ∀ ⦃a b : Fin D.numCrossings⦄, a ≤ b → P₁ (τ b) → P₁ (τ a) := by
    intro a b hab hb
    refine Classical.byContradiction fun ha => ?_
    have := hmono hab
    simp only [Function.comp_apply, f, if_neg ha, if_pos hb] at this
    split_ifs at this <;> omega
  have hfit : ∀ (V : Set (ℝ × ℝ)),
      (∀ e, InDisc D V e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior V = ∅) →
      (∀ x, convexHull ℝ (corners D x) ⊆ interior V ∨
        Disjoint (convexHull ℝ (corners D x)) V) →
      (∀ ⦃a b : Fin D.numCrossings⦄, a ≤ b → ¬convexHull ℝ (corners D (τ b)) ⊆ interior V →
        ¬convexHull ℝ (corners D (τ a)) ⊆ interior V) →
      FitsDisc (renumber D τ.symm) V (Finset.univ.filter fun x =>
        ¬convexHull ℝ (corners D (τ x)) ⊆ interior V).card := by
    intro V hs hh hd
    refine ⟨(Finset.card_filter_le _ _).trans (by simp), hs, fun x hx => ?_,
      fun x hx => ?_⟩
    · exact eq_empty_iff_forall_notMem.2 fun z hz => disjoint_left.1
        ((hh _).resolve_left ((lt_card_filter_iff hd x).1 hx)) hz.1 (interior_subset hz.2)
    · have hin : convexHull ℝ (corners D (τ x)) ⊆ interior V :=
        not_not.1 fun h => not_lt.2 hx ((lt_card_filter_iff hd x).2 h)
      have hc := (subset_convexHull ℝ _).trans (hin.trans interior_subset)
      exact ⟨⟨hc (by simp [corners]), hc (by simp [corners])⟩,
        ⟨hc (by simp [corners]), hc (by simp [corners])⟩⟩
  exact ⟨τ.symm, _, _, Finset.card_le_card (Finset.monotone_filter_right _ fun x _ => hP _),
    hfit U hseg hhull hdown, hfit U₁ hseg₁ hhull₁ hdown₁⟩

/-- A drawn link that crosses two concentric rims has one drawing adapted to both discs. -/
theorem exists_nestedDrawing (X : Canon.DrawnDiagram) {r₁ : ℝ} (hlt : r < r₁)
    (hc : Adapted.CrossesRim (Knot.Link.ofPeriodOne X.link (Equiv.refl _)) c r)
    (hc₁ : Adapted.CrossesRim (Knot.Link.ofPeriodOne X.link (Equiv.refl _)) c r₁) :
    ∃ (A : Drawn X.link) (o o₁ : ℝ × ℝ) (ρ ρ₁ : ℝ) (n n₁ : ℕ),
      IsSelfAdapted c r A o ρ n ∧ IsSelfAdapted c r₁ A o₁ ρ₁ n₁ ∧
      Canon.roundDisc o ρ ⊆ Canon.roundDisc o₁ ρ₁ ∧ n₁ ≤ n := by
  have hr := hc.radius_pos
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne X.link (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact X.drawing.generic)
  let R : Bool → ℝ := fun b => cond b r₁ r
  have hR : ∀ b, Adapted.CrossesRim (Knot.Link.ofPeriodOne X.link (Equiv.refl _)) c (R b) :=
    Bool.forall_bool.2 ⟨hc, hc₁⟩
  have hne : ∀ b b', b ≠ b' → Disjoint (frontier (FoamCat.roundDisc c (R b)))
      (frontier (FoamCat.roundDisc c (R b'))) := fun b b' hbb => disjoint_left.2 fun z hz hz' => by
    rw [MorseFlat.mem_frontier_iff_discFun (hR b).radius_pos.ne'] at hz
    rw [MorseFlat.mem_frontier_iff_discFun (hR b').radius_pos.ne'] at hz'
    simp only [MorseFlat.discFun] at hz hz'
    have hsq : R b ^ 2 = R b' ^ 2 := by linarith
    have := (pow_left_inj₀ (hR b).radius_pos.le (hR b').radius_pos.le two_ne_zero).1 hsq
    cases b <;> cases b' <;> simp_all [R, hlt.ne, hlt.ne']
  obtain ⟨D, h, hD, hA, hdraw, hl⟩ := MorseFlat.exists_draws_fitsRims hP (c := fun _ => c) (r := R)
    (fun b => (hR b).radius_pos) hne (fun b => (hR b).transverse) fun b => (hR b).injective
  obtain ⟨-, himg, -, hseg, hhull⟩ := hl false
  obtain ⟨-, himg₁, -, hseg₁, hhull₁⟩ := hl true
  have hsub : Canon.roundDisc c r ⊆ Canon.roundDisc c r₁ := fun z hz =>
    le_trans (show _ ≤ r ^ 2 from hz) (pow_le_pow_left₀ hr.le hlt.le 2)
  obtain ⟨σ, n, n₁, hn, hfit, hfit₁⟩ :=
    exists_renumber_fitsNested D (U := Canon.roundDisc c r) (U₁ := Canon.roundDisc c r₁) hsub
      hseg hhull hseg₁ hhull₁
  let B : Drawn X.link :=
    ⟨renumber D σ, hD, MoveStep.crossingsApart_renumber hA σ, h, MoveStep.draws_renumber hdraw σ⟩
  have key : ∀ (b : Bool) (k : ℕ), FitsDisc B.diagram (FoamCat.roundDisc c (R b)) k →
      h '' FoamCat.roundDisc c (R b) = FoamCat.roundDisc c (R b) →
      IsSelfAdapted c (R b) B c (R b) k := fun b k hk hi =>
    have hag : AgreeOutside B.diagram B.diagram (FoamCat.roundDisc c (R b)) k :=
      ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _,
        ⟨c, FoamCat.lt_mem_interior (by simpa using pow_pos (hR b).radius_pos 2)⟩,
        B.uncoloured, B.uncoloured, hk, hk, rfl, fun x x' he _ => by
          obtain rfl := Fin.ext he
          exact ⟨rfl, rfl, rfl, rfl⟩⟩
    have hrim := Adapted.touchesRimAtEnds_of_draws B.draws (hR b) hi
    ⟨(hR b).radius_pos, hag, hrim, hrim, hi, hi, fun i => i.elim, fun i => i.elim⟩
  exact ⟨B, c, c, r, r₁, n, n₁, key false n hfit himg, key true n₁ hfit₁ himg₁, hsub, hn⟩

/-- **Descending arcs over two concentric discs have one drawing adapted to both.** -/
theorem hasNestedDrawings : HasNestedDrawings := fun {X} _ _ _ _ hlt A A₁ =>
  exists_nestedDrawing X hlt (crossesRim_of_descendingArcs A) (crossesRim_of_descendingArcs A₁)

end FloerLinks.LocalMaps

end
