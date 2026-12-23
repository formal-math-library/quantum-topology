/-
Pants carried onto the image net.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Image
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsEdges
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNetGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsPlanarReading

/-!
# The image net as a target

The places of the image net are the places of the coupon of the round pants, and any pants of the
second construction are carried onto the graph of the image net by a diffeomorphism that respects
the orientations and the three spheres. A reading of pants puts the ends on the coupon at the places
of any net with the same free ends and ports: the colours decide them, or, for equal degrees, the
impossibility of two nets with swapped places.

## Main results

* `Canon.RoundPants.IsReading.pos_eq_of_net`;
* `CGP.PantsMoves.imagePlace_eq_portPoint`;
* `CGP.PantsMoves.IsPantsMove.exists_carried_netGraph`.
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff

namespace Canon.RoundPants

variable {k l : ℤ} {r : ℕ} [r.AtLeastTwo]

/-- The ports for the ends of upper arcs lie on the top, those for lower arcs on the bottom. -/
theorem portPoint_snd_of_endpoint {i : Fin (slots k l).length} {b : Fin 2}
    {p : (label k l r).Port} (h : endpoint k l r (i, b) = Sum.inl ⟨0, p⟩) :
    ((label k l r).portPoint p).2 = if b = 1 then 0 else 1 := by
  rw [endpoint_eq_iff] at h
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h
  rcases p with j | j
  · rw [(label_lower k l r j).2.2]
    rfl
  · rw [(label_upper k l r j).2.2.1]
    rfl

private lemma eq_of_side_eq : ∀ {c c' : Fin 2},
    (if c = 1 then (0 : ℝ) else 1) = (if c' = 1 then 0 else 1) → c = c' := by
  intro c c'
  fin_cases c <;> fin_cases c' <;> simp

private lemma eq_of_ne_of_ne : ∀ a b c : Fin 6, (a = 4 ∨ a = 5) → (b = 4 ∨ b = 5) →
    (c = 4 ∨ c = 5) → a ≠ b → c ≠ b → a = c := by
  decide

/-- A reading of pants puts the ends on the coupon where a net with the same free ends and ports
puts them. -/
theorem IsReading.pos_eq_of_net
    {M : DecoratedCobordism (source k l r) (target k l r)}
    {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    {e : Fin (slots k l).length ≃ Fin M.graph.numEdges} {sq sq' : ℝ × ℝ → ℂ}
    {arc arc' : Fin (slots k l).length → ℝ → ℂ} {pos pos' : Fin (slots k l).length → ℝ × ℝ}
    (h : IsReading M ι e sq arc pos)
    (hN : IsPlaneNet sq' arc' (fun i ↦ slotPort (slot k l i)) pos')
    (hfree : ∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
      arc' i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)))
    (hpos : ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
      pos' i = (label k l r).portPoint p)
    {i : Fin (slots k l).length} {b : Fin 2} (hb : slotPort (slot k l i) = some b) :
    pos' i = pos i := by
  rcases ne_or_eq k l with hkl | rfl
  · obtain ⟨p, hp⟩ := exists_endpoint_eq_inl (r := r) hb
    rw [hpos i b p hp, h.pos_of_ne hkl i b p hp]
  have hinj : ∀ {q : ℝ × ℝ → ℂ} {a : Fin (slots k k).length → ℝ → ℂ}
      {P : Fin (slots k k).length → ℝ × ℝ},
      IsPlaneNet q a (fun i ↦ slotPort (slot k k i)) P →
      ∀ {x y bx bc}, slotPort (slot k k x) = some bx → slotPort (slot k k y) = some bc →
        P x = P y → x = y := by
    intro q a P hQ x y bx bc hx hy e
    refine congrArg Prod.fst (hQ.injOn_arc (x₁ := (x, ((bx : ℕ) : ℝ))) ?_
      (x₂ := (y, ((bc : ℕ) : ℝ))) ?_ ?_)
    · fin_cases bx <;> simp
    · fin_cases bc <;> simp
    · simp only
      rw [(hQ.port_end x bx hx).2.2.1, (hQ.port_end y bc hy).2.2.1, e]
  have hsnd : ∀ {j c}, slotPort (slot k k j) = some c → (pos' j).2 = if c = 1 then 0 else 1 := by
    intro j c hj
    obtain ⟨p, hp⟩ := exists_endpoint_eq_inl (r := r) hj
    rw [hpos j c p hp]
    exact portPoint_snd_of_endpoint hp
  -- an end goes to the place of an end on the same side
  have hmatch : ∀ {j c}, slotPort (slot k k j) = some c →
      ∃ j', slotPort (slot k k j') = some c ∧ pos j' = pos' j := by
    intro j c hj
    obtain ⟨p, hp⟩ := exists_endpoint_eq_inl (r := r) hj
    obtain ⟨j', hj', e⟩ := h.port_range.subset ⟨p, (hpos j c p hp).symm⟩
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hj'
    have h₁ := (h.pos_snd j' c' hc').symm.trans ((congrArg Prod.snd e).trans (hsnd hj))
    exact ⟨j', eq_of_side_eq h₁ ▸ hc', e⟩
  have hget := (nodup_slots k k).injective_get
  have hside : ∀ {j c}, slotPort (slot k k j) = some c →
      slot k k j = 3 ∧ c = 1 ∨ (slot k k j = 4 ∨ slot k k j = 5) ∧ c = 0 := by
    intro j c hj
    revert hj
    generalize slot k k j = s
    revert s c
    decide
  obtain ⟨i', hi', ei⟩ := hmatch hb
  rcases hside hb with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · rcases hside hi' with ⟨hs', -⟩ | ⟨-, hc⟩
    · rw [← ei, hget (hs'.trans hs.symm : slot k k i' = slot k k i)]
    · exact absurd hc (by decide)
  by_contra hne
  have hii : i ≠ i' := fun e' ↦ hne (by subst e'; exact ei.symm)
  obtain ⟨i'', hi'', ei'⟩ := hmatch hi'
  have hup : ∀ {j}, slotPort (slot k k j) = some 0 → slot k k j = 4 ∨ slot k k j = 5 := fun hj ↦
    (hside hj).elim (fun h ↦ absurd h.2 (by decide)) And.left
  have hii' : i'' ≠ i' := fun e' ↦
    hii (hinj hN hb hi' (ei.symm.trans (((congrArg pos e').symm).trans ei')))
  have heq : i'' = i := hget (eq_of_ne_of_ne _ _ _ (hup hi'') (hup hi') hs
    (fun e' ↦ hii' (hget e')) fun e' ↦ hii (hget e'))
  subst heq
  obtain ⟨i₃, h₃⟩ := List.mem_iff_get.1 ((mem_slots k k (i := 3)).2 (by
    have hk : k ≠ 0 := fun hk ↦ by
      have hm := (mem_slots k k).1 (slot_mem k k i'')
      rcases hs with e | e <;> rw [e] at hm <;> simp [legDegree, hk] at hm
    simp [legDegree]; omega))
  replace h₃ : slot k k i₃ = 3 := h₃
  have p₃ : slotPort (slot k k i₃) = some 1 := by rw [h₃]; rfl
  obtain ⟨j₃, hj₃, e₃⟩ := hmatch p₃
  obtain rfl : j₃ = i₃ := by
    rcases hside hj₃ with ⟨a, -⟩ | ⟨-, a⟩
    · exact hget (a.trans h₃.symm)
    · exact absurd a (by decide)
  exact IsPlaneNet.false_of_swapped h.net hN
    (fun j c hc ↦ (hfree j c hc).trans (h.free_end j c hc).1.symm) p₃ hi'' hi' hii
    ((h.pos_snd _ 1 p₃).trans (if_pos rfl)) ((h.pos_snd _ 0 hi'').trans (if_neg (by decide)))
    ((h.pos_snd _ 0 hi').trans (if_neg (by decide))) e₃.symm ei.symm ei'.symm

end Canon.RoundPants

namespace CGP.PantsMoves

open Canon (collarModel EmbeddedRibbonGraph IsOrientationPreserving slicePoint sliceCoord)
open Canon.RoundPants (source target endpoint label slot domain bordism netGraph netBand region
  slicePoint_mem_interior)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {k l : ℤ} {F : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}

/-- The places of the net are those of the coupon of the round pants. -/
theorem imagePlace_eq_portPoint {i b p}
    (h : endpoint k l r (i, b) = Sum.inl ⟨0, p⟩) :
    imagePlace k l (slot k l i) = (label k l r).portPoint p := by
  rw [Canon.RoundPants.endpoint_eq_iff] at h
  obtain ⟨hi, -⟩ := Prod.ext_iff.1 h
  replace hi : slot k l i = (Canon.RoundPants.portLeg k l r ⟨0, p⟩).1 := hi.symm
  rw [hi]
  rcases p with j | j
  · rw [(Canon.RoundPants.label_lower k l r j).2.2]
    show imagePlace k l 3 = _
    simp [imagePlace, Canon.RoundPants.coreX]
  · obtain ⟨-, -, h2, -, hx⟩ := Canon.RoundPants.label_upper k l r j
    refine Prod.ext ?_ ?_
    · show 1 / 2 - 2 * Canon.RoundPants.coreX (Canon.RoundPants.offset k l)
        (Canon.RoundPants.upperLeg l j.val) 0 = _
      rw [hx]
      ring
    · show (if Canon.RoundPants.upperLeg l j.val = 3 then (0 : ℝ) else 1) = _
      rw [h2, if_neg]
      unfold Canon.RoundPants.upperLeg
      split <;> decide

/-- Pants are carried onto the graph of the image net; the lower half
space comes from the lower half space. -/
theorem IsPantsMove.exists_carried_netGraph (hF : IsPantsMove F)
    {N : Canon.DecoratedCobordism (source k l r) (target k l r)} (hN : N.IsPants k l) :
    ∃ (ι : N.Carrier → E3) (φ : N.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space),
      N.IsPlanarIn region ι ∧
      (∀ x, ι (N.bordism.inFace (Sum.inl x)) = Canon.RoundPants.leftCentre + Subtype.val x) ∧
      (∀ x, ι (N.bordism.inFace (Sum.inr x)) = Canon.RoundPants.rightCentre + Subtype.val x) ∧
      (∀ y, ι (N.bordism.outFace y) = (4 : ℝ) • Subtype.val y) ∧
      (∀ x, domain.val (φ x) 2 ≤ 0 → ι x 2 ≤ 0) ∧
      IsOrientationPreserving N.bordism.orientation bordism.orientation φ ∧
      (∀ x, φ (N.bordism.inFace x) = bordism.inFace x) ∧
      (∀ y, φ (N.bordism.outFace y) = bordism.outFace y) ∧
      EmbeddedRibbonGraph.IsCarriedBy φ N.graph
        (netGraph (r := r) (hF.isPlaneNet k l) (imageSquare_mem_slice k l)
          fun _ _ _ h ↦ imagePlace_eq_portPoint h) := by
  obtain ⟨-, -, hL, hNC, -, -, -, ι, hι, hl, hr, ho, h₀, h₁, h₂⟩ := id hN
  obtain ⟨e, he⟩ := hN.exists_edgeEquiv hι hl hr ho h₀ h₁ h₂
  obtain ⟨sq, arc, pos, h⟩ := hN.exists_isReading hι hl hr ho e (fun i ↦ (he i).1)
    (fun i b x hx ↦ ((he i).2 b).1 x hx) fun i b c p hp ↦ ((he i).2 b).2 c p hp
  have hnet := hF.isPlaneNet k l
  have hfree := fun i (b : Fin 2) (hb : Canon.RoundPants.slotPort (slot k l i) ≠ some b) ↦
    hF.free_end (Canon.RoundPants.offset k l) (slot k l i) b hb
  have hp : ∀ i b, Canon.RoundPants.slotPort (slot k l i) = some b →
      imagePlace k l (slot k l i) = pos i := fun i b hb ↦
    h.pos_eq_of_net hnet (fun i b hb ↦ (hfree i b hb).1)
      (fun _ _ _ h ↦ imagePlace_eq_portPoint h) hb
  obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩ := id hnet
  have hnet' : Canon.RoundPants.IsPlaneNet (imageSquare k l)
      (fun j : Fin (Canon.RoundPants.slots k l).length ↦ imageArc F (slot k l j))
      (fun j ↦ Canon.RoundPants.slotPort (slot k l j)) pos :=
    ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, fun i b hb ↦ hp i b hb ▸ h10 i b hb⟩
  obtain ⟨Ψ, ρ, g, hΨ, ⟨hρ, hρb, hρfix⟩, hsqΨ, harcΨ, hfield⟩ :=
    Canon.RoundPants.exists_motion_slots h.net hnet' h.free_end hfree
  obtain ⟨φ, hor, hin, hout, hφ⟩ := Canon.RoundPants.exists_diffeomorph_motion (B := bordism) hΨ hι
    hl hr ho domain.contMDiff_val domain.val_injective
    (fun x ↦ (domain.bijective_differential_val x).1) domain.isOrientationPreserving_val
    domain.range_val Canon.RoundPants.val_inFace_inl Canon.RoundPants.val_inFace_inr
    Canon.RoundPants.val_outFace
  have hm : ∀ q, slicePoint (imageSquare k l q) ∈ region := fun q ↦
    interior_subset (slicePoint_mem_interior (imageSquare_mem_slice k l q)).1
  refine ⟨ι, φ, hι, hl, hr, ho, fun x hx ↦ ?_, hor, hin, hout, ?_⟩
  · obtain ⟨Ψ', hΨ', hl', -⟩ := hΨ.exists_inverse
    have := hΨ'.apply_of_nonpos hx
    rw [hφ x, hl'] at this
    rwa [hφ x, ← this] at hx
  exact h.isCarriedBy hι hL hNC (B := bordism)
    (G := netGraph hnet (imageSquare_mem_slice k l) fun _ _ _ h ↦ imagePlace_eq_portPoint h)
    domain.contMDiff_val domain.val_injective (fun x ↦ (domain.bijective_differential_val x).1)
    rfl rfl (e' := Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ p _ ↦ domain.val_retract (hm p))
    (fun i t ht ↦ Canon.RoundPants.val_netBand hnet i ht)
    (fun i t ht ↦ Canon.RoundPants.differential_val_velocity_netBand hnet i ht)
    (fun i t ht ↦ ⟨1, one_pos, by
      rw [one_smul]; exact Canon.RoundPants.differential_val_netBand hnet i ht⟩)
    hnet.contDiff_arc hΨ hρ hρb hρfix hsqΨ harcΨ hfield hφ

end CGP.PantsMoves

end
