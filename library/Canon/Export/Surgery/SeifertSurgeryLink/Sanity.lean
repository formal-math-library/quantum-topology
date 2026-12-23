/-
Tests for the standard surgery link of Seifert type.
-/
import Canon.Export.Surgery.SeifertSurgeryLink
import Canon.Braid.LabelledClosure.Sanity
import Canon.Export.Invariant.SeifertSurgeryBraid.Sanity
import Canon.Knot.BorromeanLink
import Canon.Lemmas.Braid.ClosedBraid.BorromeanRings
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FixedStrand
import Canon.Lemmas.Braid.PlatMoves.Descent
import Canon.Lemmas.Export.ClosureLinking
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Knot.BorromeanGraph
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Tests for the standard surgery link of Seifert type

* every list of legs, genus and central framing has such a link, and only one up to isotopy; a
  surgery on it does not see its orientations; isotopy preserves the notion;
* every component is an unknot; the centre alone gives the lens spaces `L(|f|, 1)`;
* the centre carries the framing given, so two central framings give different framed links;
* a chain links once positively along the chain and not further, two legs do not link one
  another, a handle links nothing algebraically, but forms the Borromean rings with the centre; the
  framings are the entries;
* the link of one leg is not split, and a leg framed with the opposite sign is no such link.
-/

namespace Export.SeifertSurgeryLinkSanity

open scoped Manifold ContDiff

open Braid Braid.BraidGroup

/-- Example. Every list of legs, genus and central framing has a standard link. -/
theorem exists_isSeifertSurgeryLink (cs : List (List ℤ)) (g : ℕ) (b : ℤ) :
    ∃ L : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g),
      IsSeifertSurgeryLink cs g b L := by
  obtain ⟨x, hx⟩ := BraidGroup.mk_surjective _ (seifertSurgeryBraid cs g)
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  have hw : BraidGroup.mk _ (FreeGroup.mk w) = seifertSurgeryBraid cs g := hx
  have hp : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv, hw,
      PureBraidGroup.mem_iff.1 (SeifertSurgeryBraidSanity.braid_pure cs g), inv_one]
  have hf : ∀ k, ∃! c, (strandPerm w).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c h => by
      rw [hp] at h
      simpa using h⟩
  exact ⟨⟨(ClosedBraid.closedBraid w id hf).toSphere, seifertSurgeryFraming cs g b⟩, rfl, w, _,
    hw,
    ClosedBraid.isClosedBraidFrom_closedBraid w id hf, Knot.Link.IsotopicB.refl _⟩

/-- Property. A link isotopic to a standard one, with its framings, is standard. -/
theorem isSeifertSurgeryLink_of_isotopicB {cs : List (List ℤ)} {g : ℕ} {b : ℤ}
    {L L' : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g)}
    (h : IsSeifertSurgeryLink cs g b L) (hi : L'.toLink.IsotopicB L.toLink)
    (hf : L'.framing = L.framing) : IsSeifertSurgeryLink cs g b L' := by
  obtain ⟨hfr, w, L₀, hw, hc, hiso⟩ := h
  exact ⟨hf.trans hfr, w, L₀, hw, hc, hi.trans hiso⟩

/-- Two words of one braid have the same closures with numbered components. -/
theorem isLabelledClosure_congr {n m : ℕ} {w w' : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    IsLabelledClosure w f L ↔ IsLabelledClosure w' f L := by
  have key : ∀ (u v : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
      {ρ : Fin n → ℤ}, StrictLayered x ρ → StrictLayered y ρ → strandPerm x = strandPerm y →
      IsLabelledClosure (u ++ (x ++ v)) f L → IsLabelledClosure (u ++ (y ++ v)) f L := by
    intro u v x y ρ hx hy hp h
    rw [← List.append_assoc] at h ⊢
    obtain ⟨L', hL', hi⟩ := LabelledClosureSanity.isLabelledClosure_append_comm h
    rw [← List.append_assoc] at hL'
    obtain ⟨L'', hL'', hi'⟩ := hL'.exists_isotopic_append hx hy hp
    rw [List.append_assoc] at hL''
    refine LabelledClosureSanity.isLabelledClosure_of_sameCycle
      (LabelledClosureSanity.isLabelledClosure_append_comm ⟨L'', hL'', hi'.symm.trans hi⟩)
      fun c => ⟨1, ?_⟩
    rw [zpow_one, strandPerm_append, Equiv.Perm.mul_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  exact iff_of_eq (wordInvariant_of_context (fun w => IsLabelledClosure w f L)
    (fun u v i b => propext
      ⟨key u v (strictLayered_cancel i b) (strictLayered_nil _) (strandPerm_cancel i b),
        key u v (strictLayered_nil _) (strictLayered_cancel i b) (strandPerm_cancel i b).symm⟩)
    (fun u v i j hij => propext
      ⟨key u v (strictLayered_far hij) (strictLayered_far' hij) (strandPerm_far hij),
        key u v (strictLayered_far' hij) (strictLayered_far hij) (strandPerm_far hij).symm⟩)
    (fun u v i j hij => propext
      ⟨key u v (strictLayered_braid hij) (strictLayered_braid' hij) (strandPerm_braid hij),
        key u v (strictLayered_braid' hij) (strictLayered_braid hij) (strandPerm_braid hij).symm⟩)
    h)

/-- Property. The data fix the link up to isotopy of oriented links with numbered components. -/
theorem isotopicB_of_isSeifertSurgeryLink {cs : List (List ℤ)} {g : ℕ} {b : ℤ}
    {L L' : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g)}
    (h : IsSeifertSurgeryLink cs g b L) (h' : IsSeifertSurgeryLink cs g b L') :
    L.toLink.IsotopicB L'.toLink ∧ L.framing = L'.framing := by
  obtain ⟨hf, w, L₀, hw, hc, hi⟩ := h
  obtain ⟨hf', w', L₀', hw', hc', hi'⟩ := h'
  have h0 := (isLabelledClosure_congr (hw.trans hw'.symm)).1
    (LabelledClosureSanity.isLabelledClosure_of_isClosedBraidFrom hc)
  exact ⟨hi.trans ((LabelledClosureSanity.isotopicB_of_isLabelledClosure h0
    (LabelledClosureSanity.isLabelledClosure_of_isClosedBraidFrom hc')).toSphere.trans hi'.symm),
    hf.trans hf'.symm⟩

/-- Property. Surgery does not see the orientations: with some components reversed, a standard link
gives the same manifolds as every standard link of the same data. -/
theorem isSurgery_reorient_iff {cs : List (List ℤ)} {g : ℕ} {b : ℤ}
    {L L' : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g)}
    (h : IsSeifertSurgeryLink cs g b L) (h' : IsSeifertSurgeryLink cs g b L')
    (ε : Fin (1 + cs.flatten.length + 2 * g) → Bool) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    Kirby.IsSurgery ⟨L'.toLink.reorient ε, L'.framing⟩ M o ↔ Kirby.IsSurgery L M o := by
  obtain ⟨hi, hf⟩ := isotopicB_of_isSeifertSurgeryLink h h'
  refine ⟨fun hM => hM.of_isotopicB ⟨Equiv.refl _, ε, ?_, fun j => congrFun hf j⟩,
    fun hM => hM.of_isotopicB ⟨Equiv.refl _, ε, hi.reorient ε, fun j => congrFun hf.symm j⟩⟩
  exact (Knot.Link.IsotopicB.of_eq (L'.toLink.reorient_reorient_self ε)).trans hi.symm

/-- Property. Every component is an unknot. -/
theorem isotopicB_unknot {cs : List (List ℤ)} {g : ℕ} {b : ℤ}
    {L : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g)}
    (h : IsSeifertSurgeryLink cs g b L) (e : Fin 1 ↪ Fin (1 + cs.flatten.length + 2 * g)) :
    (L.toLink.sublink e).IsotopicB Knot.unknot.toSphere := by
  obtain ⟨-, w, L₀, hw, hc, hi⟩ := h
  have hp : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv, hw,
      PureBraidGroup.mem_iff.1 (SeifertSurgeryBraidSanity.braid_pure cs g), inv_one]
  refine (hi.sublink e).trans ?_
  rw [← Knot.Link.toSphere_sublink]
  exact (hc.isotopicB_unknot_of_strandPerm_eq e (by rw [hp]; rfl)).toSphere

/-- Value. The centre alone, framed `f ≠ 0`, gives the lens space `L(|f|, 1)`. -/
theorem nonempty_homeomorph_lensSpace {f : ℤ} (hf : f ≠ 0) {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsSeifertSurgeryLink [] 0 f L)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (hM : Kirby.IsSurgery L M o) :
    Nonempty (Manifold3.LensSpace f.natAbs 1 ≃ₜ M) := by
  refine Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs hf (o := o)
    (hM.of_isotopicB ⟨Equiv.refl _, fun _ => false, ?_, fun j => ?_⟩)
  · rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    exact isotopicB_unknot h (Function.Embedding.refl _)
  · rw [h.1, Subsingleton.elim j 0]
    rfl

/-- Value. A chain `[2, 3]`: the centre clasps the first unknot, this the second, and the framings
are that of the centre, `2`, `3`. -/
theorem chain {b : ℤ} {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h : IsSeifertSurgeryLink [[2, 3]] 0 b L) :
    L.toLink.sphereLinkingNumber 0 1 = 1 ∧ L.toLink.sphereLinkingNumber 0 2 = 0 ∧
      L.toLink.sphereLinkingNumber 1 2 = 1 ∧ L.framing = ![b, 2, 3] := by
  obtain ⟨hfr, w, L₀, hw, hc, hiso⟩ := h
  have hu : BraidGroup.mk 3 (FreeGroup.mk w) = BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (0, true), (1, true), (1, true)]) := by
    refine hw.trans (SeifertSurgeryBraidSanity.braid_chain.trans ?_)
    rfl
  refine ⟨?_, ?_, ?_, hfr.trans ?_⟩
  iterate 3
    · rw [sphereLinkingNumber_of_closedBraidFrom hu hc hiso (by decide)]
      decide
  funext p
  fin_cases p <;> rfl

/-- Value. Two legs of one unknot each clasp the centre and not one another. -/
theorem two_legs {b : ℤ} {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      3} (h : IsSeifertSurgeryLink [[2], [3]] 0 b L) :
    L.toLink.sphereLinkingNumber 0 1 = 1 ∧ L.toLink.sphereLinkingNumber 0 2 = 1 ∧
      L.toLink.sphereLinkingNumber 1 2 = 0 := by
  obtain ⟨hfr, w, L₀, hw, hc, hiso⟩ := h
  have hu : BraidGroup.mk 3 (FreeGroup.mk w) = BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (0, true), (1, true), (0, true), (0, true), (1, false)]) := by
    refine hw.trans (SeifertSurgeryBraidSanity.braid_two_legs.trans ?_)
    rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [sphereLinkingNumber_of_closedBraidFrom hu hc hiso (by decide)]
    decide

/-- Value. In a handle no two components link algebraically, and its two unknots are framed `0`. -/
theorem handle {b : ℤ} {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3} (h : IsSeifertSurgeryLink [] 1 b L) :
    L.toLink.sphereLinkingNumber 0 1 = 0 ∧ L.toLink.sphereLinkingNumber 0 2 = 0 ∧
      L.toLink.sphereLinkingNumber 1 2 = 0 ∧ L.framing = ![b, 0, 0] := by
  obtain ⟨hfr, w, L₀, hw, hc, hiso⟩ := h
  have hu : BraidGroup.mk 3 (FreeGroup.mk w) = BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (0, true), (1, true), (0, true), (0, true), (1, false),
        (0, false), (0, false), (1, true), (0, false), (0, false), (1, false)]) := by
    refine hw.trans (SeifertSurgeryBraidSanity.braid_handle.trans ?_)
    rfl
  refine ⟨?_, ?_, ?_, hfr.trans ?_⟩
  iterate 3
    · rw [sphereLinkingNumber_of_closedBraidFrom hu hc hiso (by decide)]
      decide
  funext p
  fin_cases p <;> rfl

/-- In a group with the braid relation the commutator of a handle is a conjugate of a cube. -/
theorem conj_commutator_eq_cube {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * b * a * (a ^ 2 * (b * a ^ 2 * b⁻¹) * (a ^ 2)⁻¹ * (b * a ^ 2 * b⁻¹)⁻¹) * (a * b * a)⁻¹ =
      a⁻¹ * b * (a⁻¹ * b) * (a⁻¹ * b) := by
  have e0 : b * a * b⁻¹ = a⁻¹ * b * a := by
    calc b * a * b⁻¹ = a⁻¹ * (a * b * a) * b⁻¹ := by group
      _ = a⁻¹ * b * a := by rw [h]; group
  have e1 : b * a ^ 2 * b⁻¹ = a⁻¹ * b * (b * a) := by
    calc b * a ^ 2 * b⁻¹ = b * a * b⁻¹ * (b * a * b⁻¹) := by rw [sq]; group
      _ = _ := by rw [e0]; group
  have e2 : a ^ 2 * (b * a ^ 2 * b⁻¹) * (a ^ 2)⁻¹ * (b * a ^ 2 * b⁻¹)⁻¹ =
      b⁻¹ * a * (b⁻¹ * a) * (b⁻¹ * a) := by
    rw [e1, sq]
    calc _ = b⁻¹ * (b * a * b) * b * a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ * a := by group
      _ = b⁻¹ * a * b * a * b * a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ * a := by rw [← h]; group
      _ = b⁻¹ * a * (b * a * b) * a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ * a := by group
      _ = b⁻¹ * a * a * b * a⁻¹ * b⁻¹ * b⁻¹ * a := by rw [← h]; group
      _ = b⁻¹ * a * b⁻¹ * (b * a * b) * a⁻¹ * b⁻¹ * b⁻¹ * a := by group
      _ = b⁻¹ * a * (b⁻¹ * a) * (b⁻¹ * a) := by rw [← h]; group
  have h2 : SemiconjBy (a * b * a) a b := by
    rw [SemiconjBy]
    calc a * b * a * a = b * a * b * a := by rw [h]
      _ = b * (a * b * a) := by group
  have h3 : SemiconjBy (a * b * a) b a := by
    rw [SemiconjBy]
    calc a * b * a * b = a * (b * a * b) := by group
      _ = a * (a * b * a) := by rw [← h]
  have h4 := h3.inv_right.mul_right h2
  rw [e2, ((h4.mul_right h4).mul_right h4).eq, mul_inv_cancel_right]

/-- Value. A handle and the centre are the Borromean rings. -/
theorem isBorromeanRings_handle : ∀ (b : ℤ) (L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3),
    IsSeifertSurgeryLink [] 1 b L → L.toLink.IsBorromeanRings := by
  rintro b L ⟨-, w, L₀, hw, hc, hi⟩
  have h1 := IsClosure.conj (n := 3) (L := L₀)
    ⟨w, L₀, hw.trans SeifertSurgeryBraidSanity.braid_handle, ⟨id, hc⟩, .refl _⟩
    (σ (n := 3) 0 * σ (n := 3) 1 * σ (n := 3) 0)
  rw [conj_commutator_eq_cube (σ_braid (by decide))] at h1
  have h2 : L₀.Equivalent Knot.borromeanGraph :=
    h1.equivalent (L' := Knot.borromeanGraph) ClosedBraid.isClosure_borromeanGraph
  exact (hi.equivalent.trans (Knot.Link.equivalent_toSphere_iff.2 h2)).unorientedEquivalent.trans
    Knot.isBorromeanRings_borromeanGraph

/-- Value. A leg of one unknot gives the positive Hopf link, framed `b` and `2`. -/
theorem hopf {b : ℤ} {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} (h : IsSeifertSurgeryLink [[2]] 0 b L) :
    L.toLink.sphereLinkingNumber 0 1 = 1 ∧ L.framing = ![b, 2] := by
  obtain ⟨hfr, w, L₀, hw, hc, hiso⟩ := h
  have hu : BraidGroup.mk 2 (FreeGroup.mk w) =
      BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]) := by
    refine hw.trans ?_
    have hA : PureBraidGroup.A (n := 2) 0 1 = σ (n := 2) 0 ^ 2 :=
      PureBraidGroup.A_adjacent (n := 2) 0
    simp [seifertSurgeryBraid, legsBraid, legBraid, handlesBraid, fullTwistAt, List.range_succ]
    rw [hA]
    rfl
  refine ⟨?_, hfr.trans ?_⟩
  · rw [sphereLinkingNumber_of_closedBraidFrom hu hc hiso (by decide)]
    decide
  funext p
  fin_cases p <;> rfl

/-- Non-example. A two-component link with linking number `0` is not the link of one leg, whatever
its framings. -/
theorem not_isSeifertSurgeryLink_of_unlinked (b : ℤ) (L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : L.toLink.sphereLinkingNumber 0 1 = 0) : ¬ IsSeifertSurgeryLink [[2]] 0 b L := fun h => by
  simp [(hopf h).1] at h0

/-- Non-example. The leg framed `2` is not the leg framed `-2`. -/
theorem not_isSeifertSurgeryLink_neg {b : ℤ} {L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsSeifertSurgeryLink [[2]] 0 b L) : ¬ IsSeifertSurgeryLink [[-2]] 0 b L := fun h' => by
  have e := congrFun ((hopf h).2.symm.trans h'.1) 1
  simp [seifertSurgeryFraming] at e

/-- Property. The framing of the centre is the integer given. -/
theorem framing_centre {cs : List (List ℤ)} {g : ℕ} {b : ℤ}
    {L : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g)}
    (h : IsSeifertSurgeryLink cs g b L) : L.framing ⟨0, by omega⟩ = b :=
  (congrFun h.1 _).trans (SeifertSurgeryBraidSanity.framing_centre_any cs g b)

/-- Non-example. A standard link has one central framing only. -/
theorem not_isSeifertSurgeryLink_of_ne {cs : List (List ℤ)} {g : ℕ} {b b' : ℤ}
    {L : Knot.IntFramedLink (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + cs.flatten.length + 2 * g)}
    (h : IsSeifertSurgeryLink cs g b L) (hb : b ≠ b') : ¬ IsSeifertSurgeryLink cs g b' L :=
  fun h' => hb ((framing_centre h).symm.trans (framing_centre h'))

end Export.SeifertSurgeryLinkSanity
