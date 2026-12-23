/-
Labelled states of relabelled diagrams.
-/
import Canon.Bridge.Proofs.KhRTwo.States
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip

/-!
# Labelled states of relabelled diagrams

A relabelling of a diagram carries its labelled states to those of the other diagram, in the same
degrees, and commutes with the differentials.

## Main results

* `KhRTwo.exists_stateEquiv`: the labelled states correspond.
* `KhRTwo.relabelChains_apply`, `KhRTwo.exists_relabelled`: the values of relabelled chains.
* `KhRTwo.khovanovDifferential_comp_relabelChains`: the differentials.
-/

noncomputable section

open Function
open Canon.LinkHomology
open Canon (LinkDiagram VirtualTangleDiagram)

namespace KhRTwo

/-- Inversions and the signs of an edge of the cube. -/
theorem neg_one_pow_inversionsOn_insert {m n : ℕ} {e : Fin m → Fin n} (he : Injective e) {a : Fin m}
    {B : Finset (Fin m)} (ha : a ∉ B) :
    (-1 : ℤ) ^ inversionsOn e (insert a B) * (-1) ^ (B.filter fun b => a < b).card =
      (-1) ^ ((B.image e).filter fun b => e a < b).card * (-1) ^ inversionsOn e B := by
  rw [← pow_add, ← pow_add]
  refine neg_one_pow_congr (Nat.even_add.1 ?_)
  have h₁ : inversionsOn e (insert a B) = inversionsOn e B +
      ∑ b ∈ B, ((if a < b ∧ e b < e a then 1 else 0) + if b < a ∧ e a < e b then 1 else 0) := by
    simp only [inversionsOn, Finset.sum_insert ha, lt_irrefl, false_and, if_false, zero_add,
      Finset.sum_add_distrib]
    ring
  have h₂ : ((B.image e).filter fun b => e a < b).card = ∑ b ∈ B, if e a < e b then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_image he.injOn]
  have h₃ : Even (∑ b ∈ B, ((if a < b ∧ e b < e a then 1 else 0) +
      (if b < a ∧ e a < e b then 1 else 0) + (if a < b then 1 else 0) +
        if e a < e b then 1 else 0)) := by
    refine Finset.even_sum _ fun b hb => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · rcases lt_trichotomy (e a) (e b) with h' | h' | h'
      · simp [h, h.not_gt, h', h'.not_gt]
      · exact absurd (he h') h.ne
      · simp [h, h.not_gt, h', h'.not_gt]
    · exact absurd hb ha
    · rcases lt_trichotomy (e a) (e b) with h' | h' | h'
      · simp [h, h.not_gt, h', h'.not_gt]
      · exact absurd (he h') h.ne'
      · simp [h, h.not_gt, h', h'.not_gt]
  rw [h₁, h₂, Finset.card_filter]
  simp only [Finset.sum_add_distrib] at h₃ ⊢
  obtain ⟨k, hk⟩ := h₃
  exact ⟨inversionsOn e B + k, by omega⟩

variable {D D' : LinkDiagram} (M : D.Relabelling D')

/-- The value of relabelled chains at a relabelled state. -/
theorem relabelChains_apply {g : KhovanovGenerator D.toUnorientedDiagram}
    {g' : KhovanovGenerator D'.toUnorientedDiagram} (hs : g'.state = g.state.image M.crossing)
    (hl : ∀ p, g'.label (markedCircle (M.point p) g'.state) = g.label (markedCircle p g.state))
    (v : Chains ℤ D) : relabelChains ℤ M v g' = (-1) ^ inversionsOn M.crossing g.state * v g := by
  classical
  refine (Finset.sum_eq_single g (fun h _ hh => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · refine mul_eq_zero_of_left (if_neg fun hc => hh ?_) _
    obtain ⟨B, x⟩ := g
    obtain ⟨B', x'⟩ := h
    obtain ⟨-, -, hst, hlab⟩ := hc
    simp only [Finset.sdiff_empty] at hst
    obtain rfl : B' = B := Finset.image_injective M.crossing.injective (hst.symm.trans hs)
    congr 1
    funext C
    obtain ⟨p, rfl⟩ := markedCircle_surjective B' C
    exact (hlab p).symm.trans (hl p)
  · exact (congrArg (· * _) (if_pos ⟨Finset.inter_empty _, Finset.inter_empty _,
      by simpa using hs, hl⟩)).trans (one_mul _)

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
include hD hD'

/-- The circles of a relabelled state. -/
theorem exists_circleEquiv (B : Finset (Fin D.numCrossings)) :
    ∃ e : D.Circle B ≃ D'.Circle (B.image M.crossing),
      ∀ p, e (markedCircle p B) = markedCircle (M.point p) (B.image M.crossing) := by
  have hiff := markedCircle_relabelling_eq_iff M hD hD' B
  let q := surjInv (markedCircle_surjective B)
  have hq : ∀ C, markedCircle (q C) B = C := surjInv_eq (markedCircle_surjective B)
  have he : ∀ p, markedCircle (M.point (q (markedCircle p B))) (B.image M.crossing) =
      markedCircle (M.point p) (B.image M.crossing) := fun p => (hiff _ _).2 (hq _)
  refine ⟨Equiv.ofBijective (fun C => markedCircle (M.point (q C)) (B.image M.crossing))
    ⟨fun C C' h => ?_, fun C' => ?_⟩, he⟩
  · rw [← hq C, ← hq C']
    exact (hiff _ _).1 h
  · obtain ⟨p', rfl⟩ := markedCircle_surjective _ C'
    obtain ⟨p, rfl⟩ : ∃ p, M.point p = p' :=
      (M.crossing.surjective.prodMap surjective_id).sumMap M.circle.surjective p'
    exact ⟨_, he p⟩

/-- **The labelled states of a relabelled diagram.** -/
theorem exists_stateEquiv : ∃ τ : KhovanovGenerator D.toUnorientedDiagram ≃
    KhovanovGenerator D'.toUnorientedDiagram, ∀ g, (τ g).state = g.state.image M.crossing ∧
      (τ g).homologicalDegree = g.homologicalDegree ∧ (τ g).quantumDegree = g.quantumDegree ∧
      ∀ p, (τ g).label (markedCircle (M.point p) (τ g).state) =
        g.label (markedCircle p g.state) := by
  choose e he using exists_circleEquiv M hD hD'
  let τ : KhovanovGenerator D.toUnorientedDiagram → KhovanovGenerator D'.toUnorientedDiagram :=
    fun g => ⟨g.state.image M.crossing, fun C => g.label ((e g.state).symm C)⟩
  have hcard : ∀ b, Finset.card {c | D'.isPositive c = b} = Finset.card {c | D.isPositive c = b} :=
    fun b => (Finset.card_equiv M.crossing fun c => by simp [M.isPositive_eq]).symm
  have hB : ∀ B : Finset (Fin D.numCrossings), (B.image M.crossing).card = B.card := fun B =>
    Finset.card_image_of_injective B M.crossing.injective
  have hτ : Bijective τ := by
    constructor
    · rintro ⟨B, x⟩ ⟨B', x'⟩ h
      obtain rfl : B = B' := Finset.image_injective M.crossing.injective
        (congrArg KhovanovGenerator.state h)
      refine congrArg _ (funext fun C => ?_)
      have := congrFun (eq_of_heq (KhovanovGenerator.mk.inj h).2) (e B C)
      simpa using this
    · rintro ⟨B', x'⟩
      obtain ⟨B, rfl⟩ : ∃ B, B.image M.crossing = B' := ⟨B'.image M.crossing.symm, by
        simp [Finset.image_image]⟩
      exact ⟨⟨B, fun C => x' (e B C)⟩, congrArg _ (funext fun C => by simp)⟩
  refine ⟨Equiv.ofBijective τ hτ, fun g => ⟨rfl, ?_, ?_, fun p => ?_⟩⟩
  · exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (hB _) (hcard false)
  · refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg _ (hB _)))
      (congrArg _ (hcard true))) (congrArg (2 * ·) (congrArg _ (hcard false)))
    exact (e g.state).symm.sum_comp fun C => (g.label C).degree
  · show g.label ((e g.state).symm (markedCircle (M.point p) (g.state.image M.crossing))) = _
    rw [← he, Equiv.symm_apply_apply]

/-- A relabelling takes a labelled state to one in the same degrees, up to sign. -/
theorem exists_relabelled (g : KhovanovGenerator D.toUnorientedDiagram) :
    ∃ g' : KhovanovGenerator D'.toUnorientedDiagram, g'.state = g.state.image M.crossing ∧
      g'.homologicalDegree = g.homologicalDegree ∧ g'.quantumDegree = g.quantumDegree ∧
      ∀ v : Chains ℤ D, relabelChains ℤ M v g' = 0 ↔ v g = 0 := by
  obtain ⟨τ, hτ⟩ := exists_stateEquiv M hD hD'
  obtain ⟨hs, hh, hq, hl⟩ := hτ g
  exact ⟨τ g, hs, hh, hq, fun v => by rw [relabelChains_apply M hs hl]; simp⟩

/-- The edges of the cube of a relabelled diagram. -/
theorem edgeCoeff_relabelled {g h : KhovanovGenerator D.toUnorientedDiagram}
    {g' h' : KhovanovGenerator D'.toUnorientedDiagram} (hg : g'.state = g.state.image M.crossing)
    (hh : h'.state = h.state.image M.crossing)
    (hgl : ∀ p, g'.label (markedCircle (M.point p) g'.state) = g.label (markedCircle p g.state))
    (hhl : ∀ p, h'.label (markedCircle (M.point p) h'.state) = h.label (markedCircle p h.state))
    (a : Fin D.numCrossings) : KhovanovGenerator.edgeCoeff (0 : ℤ) 0 (M.crossing a) g' h' =
      KhovanovGenerator.edgeCoeff 0 0 a g h := by
  obtain ⟨B, x⟩ := g
  obtain ⟨A, y⟩ := h
  obtain ⟨B', x'⟩ := g'
  obtain ⟨A', y'⟩ := h'
  obtain rfl : B' = B.image M.crossing := hg
  obtain rfl : A' = A.image M.crossing := hh
  have hc : ∀ {B : Finset (Fin D.numCrossings)} {u v : Fin D.numCrossings × Fin 4},
      D'.circleThrough (B.image M.crossing) (M.crossing u.1, u.2) ≠
        D'.circleThrough (B.image M.crossing) (M.crossing v.1, v.2) ↔
      D.circleThrough B u ≠ D.circleThrough B v := fun {B u v} =>
    (markedCircle_relabelling_eq_iff M hD hD' B (.inl u) (.inl v)).not
  have hx : ∀ u : Fin D.numCrossings × Fin 4, x' (D'.circleThrough (B.image M.crossing)
      (M.crossing u.1, u.2)) = x (D.circleThrough B u) := fun u => hgl (.inl u)
  have hy : ∀ u : Fin D.numCrossings × Fin 4, y' (D'.circleThrough (A.image M.crossing)
      (M.crossing u.1, u.2)) = y (D.circleThrough A u) := fun u => hhl (.inl u)
  refine @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr ?_ ?_) (if_congr (hc (u := (a, 0))
    (v := (a, 2))) ?_ (if_congr (hc (u := (a, 0)) (v := (a, 2))) ?_ rfl)) rfl
  · exact ((M.crossing.prodCongr (Equiv.refl (Fin 4))).forall_congr fun u => imp_congr
      hc.symm (imp_congr hc.symm (Iff.of_eq (congrArg₂ _ (hx u).symm (hy u).symm)))).symm
  · exact (M.circle.forall_congr fun k =>
      Iff.of_eq (congrArg₂ _ (hgl (.inr k)).symm (hhl (.inr k)).symm)).symm
  · exact congr (congrArg₂ (frobeniusMul 0 0) (hx (a, 0)) (hx (a, 2))) (hy (a, 0))
  · exact congr (congrArg₂ (frobeniusComul 0 0) (hx (a, 0)) (hy (a, 0))) (hy (a, 2))

/-- **Relabellings commute with the differentials.** -/
theorem khovanovDifferential_comp_relabelChains : khovanovDifferential ℤ D' ∘ₗ relabelChains ℤ M =
    relabelChains ℤ M ∘ₗ khovanovDifferential ℤ D := by
  classical
  obtain ⟨τ, hτ⟩ := exists_stateEquiv M hD hD'
  refine LinearMap.ext fun v => funext fun g' => ?_
  obtain ⟨g, rfl⟩ := τ.surjective g'
  refine Eq.trans ?_ (relabelChains_apply M (hτ g).1 (hτ g).2.2.2 _).symm
  show ∑ h', KhovanovGenerator.differentialCoeff 0 0 h' (τ g) * relabelChains ℤ M v h' =
    _ * ∑ h, KhovanovGenerator.differentialCoeff 0 0 h g * v h
  rw [← τ.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [relabelChains_apply M (hτ h).1 (hτ h).2.2.2, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * v h) ?_
  rw [KhovanovGenerator.differentialCoeff, KhovanovGenerator.differentialCoeff,
    ← M.crossing.sum_comp, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [edgeCoeff_relabelled M hD hD' (hτ h).1 (hτ g).1 (hτ h).2.2.2 (hτ g).2.2.2, (hτ h).1, (hτ g).1]
  have hiff : M.crossing a ∉ h.state.image M.crossing ∧
      g.state.image M.crossing = insert (M.crossing a) (h.state.image M.crossing) ↔
        a ∉ h.state ∧ g.state = insert a h.state := by
    rw [M.crossing.injective.mem_finset_image, ← Finset.image_insert,
      (Finset.image_injective M.crossing.injective).eq_iff]
  simp only [hiff]
  split_ifs with ha
  · rw [ha.2, ← mul_assoc, neg_one_pow_inversionsOn_insert M.crossing.injective ha.1]
    ring
  · simp

end KhRTwo

end
