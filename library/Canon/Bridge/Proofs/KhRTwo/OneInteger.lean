/-
Chain maps of labelled states that keep all dots are integers.
-/
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.Bridge.Proofs.KhRTwo.CubeEdges
import Canon.Bridge.Proofs.LevineZemke.PointMatrix

/-!
# One integer

A chain map of the labelled states of a drawn link that keeps the degrees, the dots and what lies
outside a disc with at most one crossing is an integer: on each state it is fixed by the labelling
with all labels `1`, and the edges of the cube join the states.

## Main results

* `KhRTwo.exists_edgeCoeff_ne_zero`: the edges of the cube are non-zero on the labelling `1`;
* `KhRTwo.KeepsOutside.exists_eq_smul`: a chain map that keeps all but one crossing is an integer.
-/

noncomputable section

open Function Set
open Canon Canon.LinkHomology

namespace KhRTwo

/-- Each edge of the cube of a planar diagram has a non-zero coefficient at the labelling by
`1`. -/
theorem exists_edgeCoeff_ne_zero {D : LinkDiagram} (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    ∃ y : D.Circle (insert a B) → KhovanovLabel,
      KhovanovGenerator.edgeCoeff (0 : ℤ) 0 a (D := D.toUnorientedDiagram)
        ⟨B, fun _ => .one⟩ ⟨insert a B, y⟩ ≠ 0 := by
  classical
  have hms := mergeOrSplit_circleOf hD ha
  by_cases h0 : D.circleThrough B (a, 0) = D.circleThrough B (a, 2)
  · have hs := hms.split h0
    let y : D.Circle (insert a B) → KhovanovLabel :=
      update (fun _ => .one) (D.circleThrough (insert a B) (a, 2)) .x
    have hy : ∀ C, C ≠ D.circleThrough (insert a B) (a, 2) → y C = .one := fun C hC =>
      update_of_ne hC _ _
    have h2 : D.circleThrough (insert a B) (a, 0) ≠ D.circleThrough (insert a B) (a, 2) := hs.1
    have hag : KhovanovGenerator.AgreeAwayFrom a (D := D.toUnorientedDiagram)
        ⟨B, fun _ => .one⟩ ⟨insert a B, y⟩ :=
      ⟨fun x _ hx => (hy _ fun h => hx (hs.of_fine_eq (u := .inl x) (v := .inl (a, 2)) h)).symm,
        fun i => (hy (.inr i) Sum.inr_ne_inl).symm⟩
    refine ⟨y, ?_⟩
    simp [KhovanovGenerator.edgeCoeff, hag, h0, h2, y, frobeniusComul]
  · refine ⟨fun _ => .one, ?_⟩
    simp [KhovanovGenerator.edgeCoeff, KhovanovGenerator.AgreeAwayFrom, h0, frobeniusMul]

variable {Z : Canon.DrawnDiagram} {S : Set (ℝ × ℝ)}
  {E : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ Z.diagram}

/-- The degree of a labelling is at most the number of circles, and all labels are `1` if it is
that. -/
theorem eq_one_of_bracketDegree_eq {D : Canon.UnorientedDiagram} {B : Finset (Fin D.numCrossings)}
    {y : D.Circle B → KhovanovLabel}
    (h : KhovanovGenerator.bracketDegree (D := D) ⟨B, y⟩ =
      KhovanovGenerator.bracketDegree (D := D) ⟨B, fun _ => .one⟩) : y = fun _ => .one := by
  by_contra hy
  obtain ⟨C, hC⟩ := Function.ne_iff.1 hy
  refine absurd h (ne_of_lt ?_)
  refine add_lt_add_left (Finset.sum_lt_sum (fun C _ => ?_) ⟨C, Finset.mem_univ _, ?_⟩) _
  · show (y C).degree ≤ KhovanovLabel.degree .one
    cases y C <;> decide
  · show (y C).degree < KhovanovLabel.degree .one
    cases hc : y C
    · exact absurd hc hC
    · decide

/-- A map that keeps everything commutes with the dots without their signs. -/
theorem KeepsOutside.pointDot_apply (hE : KeepsOutside Z Z id S E) {y : ℝ × ℝ} (hy : y ∈ S)
    {q : MarkedPoint Z.diagram.toUnorientedDiagram} (hq : IsOver Z q y) (v : Chains ℤ Z.diagram) :
    E (pointDot ℤ Z.diagram q v) = pointDot ℤ Z.diagram q (E v) := by
  have h := LinearMap.congr_fun (hE.dot y hy q q hq hq) v
  simp only [signedDot, LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul] at h
  split_ifs at h <;> simpa using h.symm

/-- Sets of one size that agree off one point are equal. -/
theorem eq_of_card_eq {α : Type*} [DecidableEq α] {B B' : Finset α} {p : α → Prop}
    (h : ∀ x, p x → (x ∈ B ↔ x ∈ B')) (hp : ∀ x x', ¬p x → ¬p x' → x = x')
    (hcard : B.card = B'.card) : B = B' := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ B ↔ x ∈ B') := by
    by_contra! hall
    exact hne (Finset.ext hall)
  have hxp : ¬p x := fun hp => hx (h x hp)
  have herase : B.erase x = B'.erase x := Finset.ext fun z => by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact and_congr_right fun hz => h z (by_contra fun hzp => hz (hp _ _ hzp hxp))
  have hB := Finset.card_erase_add_one (s := B) (a := x)
  have hB' := Finset.card_erase_add_one (s := B') (a := x)
  by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ B'
  · exact hx (iff_of_true h1 h2)
  · have := hB h1
    rw [herase, Finset.erase_eq_of_notMem h2] at this
    omega
  · have := hB' h2
    rw [← herase, Finset.erase_eq_of_notMem h1] at this
    omega
  · exact hx (iff_of_false h1 h2)

/-- On each state a map that keeps all but one crossing is an integer. -/
theorem KeepsOutside.apply_single (hE : KeepsOutside Z Z id S E)
    (hcross : ∀ x x', Z.drawing.crossingPoint x ∉ S → Z.drawing.crossingPoint x' ∉ S → x = x')
    (hover : ∀ B (k : Z.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver Z q y ∧
      markedCircle q B = k)
    (hdeg : ∀ v g', E v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ g.homologicalDegree = g'.homologicalDegree ∧
      g.quantumDegree = g'.quantumDegree)
    (g : KhovanovGenerator Z.diagram.toUnorientedDiagram) :
    E (Pi.single g 1) =
      E (onesChain ℤ Z.diagram g.state) ⟨g.state, fun _ => .one⟩ • Pi.single g 1 := by
  classical
  obtain ⟨B, x⟩ := g
  induction hn : (Finset.univ.filter fun c => x c = .x).card generalizing x with
  | zero =>
    have hx : x = fun _ => .one := funext fun c => by
      cases hc : x c
      · rfl
      · exact absurd (Finset.card_eq_zero.1 hn) (Finset.ne_empty_of_mem (a := c) (by simp [hc]))
    subst hx
    funext g'
    rw [Pi.smul_apply, Pi.single_apply]
    by_cases h0 : E (Pi.single ⟨B, fun _ => .one⟩ 1) g' = 0
    · split_ifs with h
      · subst h
        simp [onesChain, h0]
      · simp [h0]
    obtain ⟨g, hg, hst⟩ := hE.state _ _ h0
    obtain ⟨g₁, hg₁, hhom, hdg⟩ := hdeg _ _ h0
    obtain rfl : g = ⟨B, fun _ => .one⟩ := by
      by_contra h
      exact hg (Pi.single_eq_of_ne h _)
    obtain rfl : g₁ = ⟨B, fun _ => .one⟩ := by
      by_contra h
      exact hg₁ (Pi.single_eq_of_ne h _)
    obtain ⟨B', y⟩ := g'
    obtain rfl : B = B' := eq_of_card_eq (fun c hc => hst c c hc rfl) hcross (by
      simpa [KhovanovGenerator.homologicalDegree, KhovanovGenerator.bracketHeight] using hhom)
    obtain rfl : y = fun _ => .one := eq_one_of_bracketDegree_eq (by
      simpa [KhovanovGenerator.quantumDegree] using hdg.symm)
    simp [onesChain]
  | succ n ih =>
    have hpos : 0 < (Finset.univ.filter fun c => x c = .x).card := by rw [hn]; exact n.succ_pos
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hc
    obtain ⟨p, y, hy, hp, rfl⟩ := hover B c
    have hdot : pointDot ℤ Z.diagram p (Pi.single ⟨B, update x (markedCircle p B) .one⟩ 1) =
        Pi.single (⟨B, x⟩ : KhovanovGenerator Z.diagram.toUnorientedDiagram) 1 := by
      rw [pointDot_single, if_pos (update_self _ _ _)]
      congr
      exact (update_idem ..).trans (update_eq_self_iff.2 hc.2.symm)
    have e := ih (update x (markedCircle p B) .one) (by
      have : (Finset.univ.filter fun c => update x (markedCircle p B) .one c = .x) =
          (Finset.univ.filter fun c => x c = .x).erase (markedCircle p B) := by
        ext c
        rcases eq_or_ne c (markedCircle p B) with rfl | hne <;> simp [*]
      rw [this, Finset.card_erase_of_mem, hn]
      · rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc.2⟩)
    rw [← hdot, hE.pointDot_apply hy hp, e, map_zsmul]

/-- The differential has a non-zero entry along each edge of the cube at the labelling by `1`. -/
theorem exists_khovanovDifferential_onesChain_ne_zero {D : LinkDiagram} (hD : D.IsPlanar)
    {a : Fin D.numCrossings} {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    ∃ y : D.Circle (insert a B) → KhovanovLabel,
      khovanovDifferential ℤ D (onesChain ℤ D B) ⟨insert a B, y⟩ ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := exists_edgeCoeff_ne_zero hD ha
  refine ⟨y, ?_⟩
  have h : khovanovDifferential ℤ D (onesChain ℤ D B) ⟨insert a B, y⟩ =
      KhovanovGenerator.differentialCoeff 0 0 ⟨B, fun _ => .one⟩ ⟨insert a B, y⟩ :=
    congrFun (Matrix.mulVec_single_one _ _) _
  rw [h, KhovanovGenerator.differentialCoeff, Finset.sum_eq_single a]
  · rw [if_pos ⟨ha, rfl⟩]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hy
  · rintro b - hb
    refine if_neg fun h => h.1 ?_
    have : b ∈ insert a B := (show insert a B = insert b B from h.2) ▸ Finset.mem_insert_self b B
    exact (Finset.mem_insert.1 this).resolve_left hb
  · exact fun h => absurd (Finset.mem_univ a) h

/-- **One integer.**  A chain map of degree zero that keeps all but one crossing is an integer. -/
theorem KeepsOutside.exists_eq_smul (hE : KeepsOutside Z Z id S E)
    (hcross : ∀ x x', Z.drawing.crossingPoint x ∉ S → Z.drawing.crossingPoint x' ∉ S → x = x')
    (hover : ∀ B (k : Z.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver Z q y ∧
      markedCircle q B = k)
    (hdeg : ∀ v g', E v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ g.homologicalDegree = g'.homologicalDegree ∧
      g.quantumDegree = g'.quantumDegree)
    (hd : khovanovDifferential ℤ Z.diagram ∘ₗ E = E ∘ₗ khovanovDifferential ℤ Z.diagram) :
    ∃ n : ℤ, E = n • LinearMap.id := by
  classical
  let n : Finset (Fin Z.diagram.numCrossings) → ℤ := fun B =>
    E (onesChain ℤ Z.diagram B) ⟨B, fun _ => .one⟩
  have hs : ∀ g, E (Pi.single g 1) = n g.state • Pi.single g 1 :=
    hE.apply_single hcross hover hdeg
  have happ : ∀ v g, E v g = n g.state * v g := fun v g => by
    have hE' : E = LinearMap.pi fun g => n g.state • LinearMap.proj g :=
      (Pi.basisFun ℤ _).ext fun g => by
        rw [Pi.basisFun_apply, hs]
        funext g'
        by_cases h : g' = g
        · subst h
          simp
        · simp [h]
    rw [hE']
    simp
  have hins : ∀ a B, a ∉ B → n (insert a B) = n B := fun a B ha => by
    obtain ⟨y, hy⟩ := exists_khovanovDifferential_onesChain_ne_zero (isPlanar_diagram Z) ha
    have h := congrFun (LinearMap.congr_fun hd (onesChain ℤ Z.diagram B)) ⟨insert a B, y⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, happ, onesChain, hs, map_zsmul,
      Pi.smul_apply, smul_eq_mul] at h
    exact (mul_right_cancel₀ hy h).symm
  have hn : ∀ B, n B = n ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih => rw [hins a B ha, ih]
  refine ⟨n ∅, LinearMap.ext fun v => funext fun g => ?_⟩
  rw [happ, hn]
  rfl

end KhRTwo

end
