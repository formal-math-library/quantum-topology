/-
The contents of the discs of a net joined along the cut segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Rim
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Content
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.LineDirection
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Segments
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Legs
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# Joining the contents of discs

The segments of a divided net, cut at the slots of the contents of its discs and pushed into the
model, begin at slots on top bases and end at slots on bottom bases once they are turned: inside
they run from a vertex to an edge, on the boundary forwards along the line of the module ribbons.
So they glue the parts in the discs to one network.

## Main definitions

* `DefectTQFT.FRS.Assembly`: contents of all discs with cut segments that run from outgoing to
  incoming slots.
* `DefectTQFT.FRS.Assembly.gluing`, `DefectTQFT.FRS.Assembly.network`: the joined network.

## Main results

* `DefectTQFT.FRS.exists_assembly`: contents of all discs can be joined.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier}
  {n : X.carrier → ℕ} {θ : ∀ q, Fin (n q) → ℝ → ℝ} {t : X.Bulk → ℝ → ℝ} {ε : ℝ}
  {K₁ : Network X}

/-- What is needed to draw the outer part along the divided net: the discs, their contents and
cut segments, each of which begins at an outgoing slot and ends at an incoming one. -/
structure Assembly (P : Model D) (G V E : Set X.carrier)
    (disc : X.carrier → Net.Disc X.carrier) (n : X.carrier → ℕ)
    (θ : ∀ q, Fin (n q) → ℝ → ℝ) (t : X.Bulk → ℝ → ℝ) (ε : ℝ) (K₁ : Network X) where
  net : Net.IsNet G
  division : IsDivision (markSet X) G V E
  fringe : IsFringe P K₁ ε
  rest : ∀ b, ∀ x ∈ P.ring b (Iic ((P.zone b).radius + 2 * ε)), P.push x = x
  centre : ∀ q ∈ V ∪ E, (disc q).centrePt = q
  star : ∀ q ∈ V ∪ E, Net.IsStar G (disc q) (θ q)
  clean : ∀ q ∈ V ∪ E, Net.CutsCleanly ∅ G (disc q)
  apart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' → Disjoint (disc q).carrier (disc q').carrier
  marks : ∀ q ∈ V ∪ E, markSet X ∩ (disc q).carrier ⊆ {q}
  inner : ∀ q ∈ V ∪ E, q ∈ (𝓡∂ 2).interior X.carrier →
    (disc q).carrier ⊆ (𝓡∂ 2).interior X.carrier
  zone : ∀ b, (disc (X.bulkPt b)).chart = (P.zone b).chart ∧
    (disc (X.bulkPt b)).centre = (P.zone b).centre ∧
    (P.zone b).radius + 2 * ε < (disc (X.bulkPt b)).radius
  off : ∀ b, ∀ ρ ∈ Ioc 0 (disc (X.bulkPt b)).radius,
    (disc (X.bulkPt b)).coord.symm (Net.polar (disc (X.bulkPt b)).centre ρ (t b ρ)) ∉ G
  /-- The contents of the discs. -/
  content : ∀ i : ↥(V ∪ E), Content P G E t ε K₁ i.1 (disc i.1) (θ i.1)
  /-- The number of segments. -/
  count : ℕ
  /-- The segments. -/
  γ : Fin count → ℝ → X.carrier
  /-- Their ends. -/
  slot : Fin count × Bool → Σ i : ↥(V ∪ E), Fin (n i.1)
  cuts : Net.IsCuts G (V ∪ E) (fun i => disc i.1) (fun i => θ i.1) (fun i => (content i).a) γ slot
  out_slot : ∀ σ e, (content (slot (σ, e)).1).out (slot (σ, e)).2 = !e

/-- The velocity of a pushed curve. -/
theorem Model.mfderivWithin_push_comp (P : Model D) {f : ℝ → X.carrier} {I : Set ℝ} {s : ℝ}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f I s) (hI : UniqueDiffWithinAt ℝ I s) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.push ∘ f) I s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) (𝓡∂ 2) P.push (f s))
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f I s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) :=
  DFunLike.congr_fun (mfderiv_comp_mfderivWithin s
    (P.contMDiff_push.mdifferentiable (by simp) _) hf hI.uniqueMDiffWithinAt) (1 : ℝ)

/-- The velocity of a cut segment, pushed, is along that of its slot. -/
theorem Content.exists_velocity {c : ∀ i : ↥(V ∪ E), Content P G E t ε K₁ i.1 (disc i.1) (θ i.1)}
    {S : Type*} {γ : S → ℝ → X.carrier} {slot : S × Bool → Σ i : ↥(V ∪ E), Fin (n i.1)}
    (hcuts : Net.IsCuts G (V ∪ E) (fun i => disc i.1) (fun i => θ i.1) (fun i => (c i).a) γ slot)
    (hstar : ∀ q ∈ V ∪ E, Net.IsStar G (disc q) (θ q)) (σ : S) (e : Bool) :
    ∃ x > (0 : ℝ), -outward e •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.push ∘ γ σ) (Icc 0 1) (level e) 1 :
        EuclideanSpace ℝ (Fin 2)) = x • (c (slot (σ, e)).1).vec (slot (σ, e)).2 := by
  obtain ⟨x, hx, hv⟩ := hcuts.velocity σ e
  obtain ⟨y, hy, hw⟩ := (c (slot (σ, e)).1).vec_eq (slot (σ, e)).2
  have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hW := hstar (slot (σ, e)).1.1 (slot (σ, e)).1.2
  have hj := Ioo_subset_Icc_self ((c (slot (σ, e)).1).a_mem (slot (σ, e)).2)
  have h1 := P.mfderivWithin_push_comp ((hcuts.smooth σ _ he).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_Icc zero_lt_one _ he)
  have h2 := P.mfderivWithin_push_comp
    (((hW.arcChart (slot (σ, e)).2).smooth _ hj).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_Icc (disc (slot (σ, e)).1.1).radius_pos _ hj)
  refine ⟨x * y, mul_pos hx hy, ?_⟩
  generalize hL : (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderiv (𝓡∂ 2) (𝓡∂ 2) P.push (γ σ (level e))) = L at h1
  rw [hcuts.point σ e] at hL
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => -outward e • w) h1).trans ?_
  refine ((map_smul L (-outward e) _).symm.trans ((congrArg L hv).trans (map_smul L x _))).trans ?_
  rw [mul_smul]
  refine congrArg (fun w : EuclideanSpace ℝ (Fin 2) => x • w) ?_
  rw [← hL]
  exact h2.symm.trans hw

/-- A segment on the boundary runs everywhere in the direction `τ`, in which its two slots point. -/
theorem Content.exists_direction (hstar : ∀ q ∈ V ∪ E, Net.IsStar G (disc q) (θ q))
    {c : ∀ i : ↥(V ∪ E), Content P G E t ε K₁ i.1 (disc i.1) (θ i.1)}
    {N : ℕ} {γ : Fin N → ℝ → X.carrier} {slot : Fin N × Bool → Σ i : ↥(V ∪ E), Fin (n i.1)}
    (hcuts : Net.IsCuts G (V ∪ E) (fun i => disc i.1) (fun i => θ i.1) (fun i => (c i).a) γ slot)
    (σ : Fin N) (hb : ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ (𝓡∂ 2).boundary X.carrier) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (∀ s ∈ Icc (0 : ℝ) 1,
      ∀ v : TangentSpace (𝓡∂ 2) (P.push (γ σ s)),
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (P.push (γ σ s)) v) < 0 →
        IsPositivePair X.orientation (P.push (γ σ s)) v
          (τ • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.push ∘ γ σ) (Icc 0 1) s (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ e, 0 < (if (c (slot (σ, e)).1).out (slot (σ, e)).2 then (1 : ℝ) else -1) *
        -outward e * τ := by
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := level_mem_Icc
  set f := P.push ∘ γ σ
  have hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1) :=
    P.contMDiff_push.comp_contMDiffOn (hcuts.smooth σ)
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ) ≠ 0 := fun s hs h0 =>
    hcuts.regular σ s hs (P.injective_mfderiv_push _ (((P.mfderivWithin_push_comp
      ((hcuts.smooth σ _ hs).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_Icc zero_lt_one _ hs)).symm.trans h0).trans (map_zero _).symm))
  have hdesc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ v : TangentSpace (𝓡∂ 2) (f s),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (f s) v) < 0 := fun s hs =>
    P.exists_mfderiv_depth_neg (P.push_boundary _ (hb s hs)).1.le
  -- the direction of the segment against those of its slots
  have hsign : ∀ (e : Bool) (τ : ℝ), (τ = 1 ∨ τ = -1) →
      (∀ v : TangentSpace (𝓡∂ 2) (f (level e)),
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (f (level e)) v) < 0 →
        IsPositivePair X.orientation (f (level e)) v
          (τ • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) (level e) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2)))) →
      0 < (if (c (slot (σ, e)).1).out (slot (σ, e)).2 then (1 : ℝ) else -1) * -outward e * τ := by
    intro e τ hτ hpos
    obtain ⟨x, hx, hxv'⟩ := Content.exists_velocity hcuts hstar σ e
    have hxv : -outward e • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) (level e) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) = x • (c (slot (σ, e)).1).vec (slot (σ, e)).2 := hxv'
    have hpt : f (level e) = (c (slot (σ, e)).1).pt (slot (σ, e)).2 := by
      show P.push (γ σ (level e)) = _
      rw [hcuts.point, (c _).pt_eq]
    obtain ⟨v, hv⟩ := hdesc _ (hlev e)
    have hall := ((c (slot (σ, e)).1).out_boundary (slot (σ, e)).2
      (hcuts.point σ e ▸ hb _ (hlev e))).2
    rw [← hpt] at hall
    set o : ℝ := if (c (slot (σ, e)).1).out (slot (σ, e)).2 then (1 : ℝ) else -1
    have ho : o ≠ 0 := by simp only [o]; split_ifs <;> norm_num
    have hout : -outward e ≠ 0 := by cases e <;> simp [outward]
    have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    by_contra hle
    have hlt : o * -outward e * τ < 0 :=
      lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero (mul_ne_zero ho hout) hτ0)
    refine IsPositivePair.not_of_smul_neg (x := o * -outward e * τ * x⁻¹)
      (mul_neg_of_neg_of_pos hlt (inv_pos.2 hx)) ?_ (hall v hv) (hpos v hv)
    have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have key : ∀ w u : EuclideanSpace ℝ (Fin 2), -outward e • w = x • u →
        o • u = (o * -outward e * τ * x⁻¹) • τ • w := fun w u h => by
      rw [smul_smul, show o * -outward e * τ * x⁻¹ * τ = o * x⁻¹ * -outward e by
        linear_combination (o * x⁻¹ * -outward e) * hττ, mul_smul, h, smul_smul,
        mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
    exact key _ _ hxv
  obtain ⟨τ, hτ, hp⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ v : TangentSpace (𝓡∂ 2) (f s),
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (f s) v) < 0 →
        IsPositivePair X.orientation (f s) v
          (τ • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))) := by
    rcases forall_isPositivePair_or_neg X.orientation P.isCollar.1.contMDiff hf hreg hdesc
      (c := 1) (fun s hs => (P.push_boundary _ (hb s hs)).1) with hp | hp
    · refine ⟨1, Or.inl rfl, fun s hs v hv => ?_⟩
      rw [one_smul]
      exact hp s hs v hv
    · refine ⟨-1, Or.inr rfl, fun s hs v hv => ?_⟩
      rw [neg_one_smul]
      exact hp s hs v hv
  exact ⟨τ, hτ, hp, fun e => hsign e τ hτ (hp _ (hlev e))⟩

/-- The slots of a segment go in opposite ways. -/
theorem Content.out_ne (hdiv : IsDivision (markSet X) G V E)
    (hcentre : ∀ q ∈ V ∪ E, (disc q).centrePt = q)
    (hstar : ∀ q ∈ V ∪ E, Net.IsStar G (disc q) (θ q))
    (hapart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' → Disjoint (disc q).carrier (disc q').carrier)
    {c : ∀ i : ↥(V ∪ E), Content P G E t ε K₁ i.1 (disc i.1) (θ i.1)}
    {N : ℕ} {γ : Fin N → ℝ → X.carrier} {slot : Fin N × Bool → Σ i : ↥(V ∪ E), Fin (n i.1)}
    (hcuts : Net.IsCuts G (V ∪ E) (fun i => disc i.1) (fun i => θ i.1) (fun i => (c i).a) γ slot)
    (σ : Fin N) :
    (c (slot (σ, false)).1).out (slot (σ, false)).2 ≠
      (c (slot (σ, true)).1).out (slot (σ, true)).2 := by
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  by_cases hi : γ σ 0 ∈ (𝓡∂ 2).interior X.carrier
  · have hends := hdiv.ends_of_interior (fun i => hcentre i.1 i.2) hcuts
      (fun i => hstar i.1 i.2) (fun i => (c i).a_mem)
      (fun i i' h => hapart i.1 i.2 i'.1 i'.2 fun e => h (Subtype.ext e)) hi
    have hout : ∀ e, ((c (slot (σ, e)).1).out (slot (σ, e)).2 = true ↔
        (slot (σ, e)).1.1 ∉ E) := fun e => by
      refine ((c _).out_interior _ ?_).2
      rw [← hcuts.point σ e]
      exact (hdiv.segment_interior_iff hcuts σ (hlev e)).2 hi
    intro h
    have h0 := hout false
    rw [h, hout true, ← hends] at h0
    exact iff_not_self h0
  obtain ⟨τ, -, -, hτ⟩ := Content.exists_direction hstar hcuts σ fun s hs => by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => hi ((hdiv.segment_interior_iff hcuts σ hs).1 h)
  intro hout
  have h₀ := hτ false
  have h₁ := hτ true
  rw [hout] at h₀
  simp only [outward, Bool.false_eq_true, if_false, if_true] at h₀ h₁
  nlinarith

/-- **Contents of all discs can be joined along segments.** -/
theorem exists_assembly (hG : Net.IsNet G) (hdiv : IsDivision (markSet X) G V E)
    (hK₁ : IsFringe P K₁ ε)
    (hnear : ∀ b, ∀ x ∈ P.ring b (Iic ((P.zone b).radius + 2 * ε)), P.push x = x)
    (hcentre : ∀ q ∈ V ∪ E, (disc q).centrePt = q)
    (hstar : ∀ q ∈ V ∪ E, Net.IsStar G (disc q) (θ q))
    (hcuts : ∀ q ∈ V ∪ E, Net.CutsCleanly ∅ G (disc q))
    (hapart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' → Disjoint (disc q).carrier (disc q').carrier)
    (hmarks : ∀ q ∈ V ∪ E, markSet X ∩ (disc q).carrier ⊆ {q})
    (hinner : ∀ q ∈ V ∪ E, q ∈ (𝓡∂ 2).interior X.carrier →
      (disc q).carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hzone : ∀ b, (disc (X.bulkPt b)).chart = (P.zone b).chart ∧
      (disc (X.bulkPt b)).centre = (P.zone b).centre ∧
      (P.zone b).radius + 2 * ε < (disc (X.bulkPt b)).radius)
    (ht : ∀ b, ∀ ρ ∈ Ioc 0 (disc (X.bulkPt b)).radius,
      (disc (X.bulkPt b)).coord.symm (Net.polar (disc (X.bulkPt b)).centre ρ (t b ρ)) ∉ G)
    (hc : ∀ q ∈ V ∪ E, Nonempty (Content P G E t ε K₁ q (disc q) (θ q))) :
    Nonempty (Assembly P G V E disc n θ t ε K₁) := by
  have := (hdiv.finite.union hdiv.finite').to_subtype
  let c : ∀ i : ↥(V ∪ E), Content P G E t ε K₁ i.1 (disc i.1) (θ i.1) :=
    fun i => (hc i.1 i.2).some
  obtain ⟨N, γ, slot, h⟩ := Net.exists_isCuts (D := fun i : ↥(V ∪ E) => disc i.1)
    (θ := fun i => θ i.1) (a := fun i => (c i).a) hG
    (by ext x; exact ⟨fun ⟨i, hi⟩ => (hi.symm.trans (hcentre i.1 i.2)) ▸ i.2,
      fun hx => ⟨⟨x, hx⟩, hcentre x hx⟩⟩)
    (fun i i' e => Subtype.ext (by simpa [hcentre i.1 i.2, hcentre i'.1 i'.2] using e))
    (fun x hx => hdiv.exists_line hx) (fun x hx => hdiv.component_inter_nonempty hG hx)
    (fun i => hstar i.1 i.2)
    (fun i i' hne => hapart i.1 i.2 i'.1 i'.2 fun e => hne (Subtype.ext e))
    (fun i => (c i).a_mem)
  set f : Fin N → Bool := fun σ => !(c (slot (σ, false)).1).out (slot (σ, false)).2
  refine ⟨⟨hG, hdiv, hK₁, hnear, hcentre, hstar, hcuts, hapart, hmarks, hinner, hzone, ht, c, N, _,
    _, h.flip f, fun σ e => ?_⟩⟩
  have hne := Content.out_ne hdiv hcentre hstar hapart h σ
  revert hne
  show _ → (c (slot (σ, xor e (f σ))).1).out (slot (σ, xor e (f σ))).2 = !e
  simp only [f]
  generalize hg : (fun e => (c (slot (σ, e)).1).out (slot (σ, e)).2) = g
  simp only [funext_iff] at hg
  simp only [hg]
  cases h₀ : g false <;> cases h₁ : g true <;> cases e <;> simp [h₀, h₁]

namespace Assembly

variable (S : Assembly P G V E disc n θ t ε K₁)
include S

/-- The colours at the two ends of a segment agree. -/
theorem col_slot (σ : Fin S.count) (e : Bool) :
    (S.content (S.slot (σ, e)).1).col (S.slot (σ, e)).2 =
      (S.content (S.slot (σ, false)).1).col (S.slot (σ, false)).2 := by
  by_cases hi : S.γ σ 0 ∈ (𝓡∂ 2).interior X.carrier
  · have hA : ∀ e, (S.content (S.slot (σ, e)).1).col (S.slot (σ, e)).2 = A := fun e => by
      refine ((S.content _).out_interior _ ?_).1
      rw [← S.cuts.point σ e]
      exact (S.division.segment_interior_iff S.cuts σ (level_mem_Icc e)).2 hi
    rw [hA, hA]
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, S.γ σ s ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
    fun s hs => ⟨by
      rw [← ModelWithCorners.compl_interior]
      exact fun h => hi ((S.division.segment_interior_iff S.cuts σ hs).1 h),
      fun h => (S.cuts.mem_sdiff σ hs).2 (Or.inl (S.division.marks (Or.inr h)))⟩
  let g : Icc (0 : ℝ) 1 → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) :=
    fun s => ⟨S.γ σ s, hy _ s.2⟩
  have hg : Continuous g :=
    ((S.cuts.smooth σ).continuousOn.domRestrict).subtype_mk _
  have hlab : ∀ e, (S.content (S.slot (σ, e)).1).col (S.slot (σ, e)).2 =
      (X.segmentLabel (g ⟨level e, level_mem_Icc e⟩)).X := fun e => by
    refine ((S.content _).out_boundary _ ?_).1 _ (S.cuts.point σ e)
    rw [← S.cuts.point σ e]
    exact (hy _ (level_mem_Icc e)).1
  rw [hlab, hlab]
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact congrArg Mod.X
    ((X.isLocallyConstant_segmentLabel.comp_continuous hg).apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ _))

/-- The segment at a slot, with its end there. -/
def segEquiv : (Σ i : ↥(V ∪ E), Fin (n i.1)) ≃ Fin S.count × Bool :=
  (Equiv.ofBijective S.slot S.cuts.bijective).symm

theorem slot_segEquiv (x : Σ i : ↥(V ∪ E), Fin (n i.1)) : S.slot (S.segEquiv x) = x :=
  Equiv.ofBijective_apply_symm_apply S.slot S.cuts.bijective x

theorem segEquiv_snd (i : ↥(V ∪ E)) (j : Fin (n i.1)) :
    (S.segEquiv ⟨i, j⟩).2 = !(S.content i).out j := by
  have h := S.out_slot (S.segEquiv ⟨i, j⟩).1 (S.segEquiv ⟨i, j⟩).2
  rw [Prod.mk.eta, S.slot_segEquiv] at h
  rw [h, Bool.not_not]

theorem push_apply_slot (σ : Fin S.count) (e : Bool) :
    P.push (S.γ σ (level e)) = (S.content (S.slot (σ, e)).1).pt (S.slot (σ, e)).2 := by
  rw [S.cuts.point, (S.content _).pt_eq]

/-- **The contents joined along the segments.** -/
def gluing : Gluing X where
  Place := ↥(V ∪ E)
  fintypePlace := (S.division.finite.union S.division.finite').fintype
  size i := n i.1
  pt i := (S.content i).pt
  vec i := (S.content i).vec
  out i := (S.content i).out
  col i := (S.content i).col
  part i := (S.content i).part
  Seg := Fin S.count
  seg σ := P.push ∘ S.γ σ
  segColour σ := (S.content (S.slot (σ, false)).1).col (S.slot (σ, false)).2
  slot i j := (S.segEquiv ⟨i, j⟩).1
  slot_unique i i' j j' h h' := S.segEquiv.injective
    (Prod.ext h (by rw [S.segEquiv_snd, S.segEquiv_snd, h']))
  slot_point i j := by
    rw [← S.segEquiv_snd i j]
    show P.push (S.γ _ _) = _
    rw [S.push_apply_slot, Prod.mk.eta, S.slot_segEquiv]
  slot_velocity i j := by
    rw [← S.segEquiv_snd i j]
    have := Content.exists_velocity S.cuts S.star (S.segEquiv ⟨i, j⟩).1 (S.segEquiv ⟨i, j⟩).2
    rwa [Prod.mk.eta, S.slot_segEquiv] at this
  slot_colour i j := by
    have := S.col_slot (S.segEquiv ⟨i, j⟩).1 (S.segEquiv ⟨i, j⟩).2
    rw [Prod.mk.eta, S.slot_segEquiv] at this
    exact this.symm
  seg_smooth σ := P.contMDiff_push.comp_contMDiffOn (S.cuts.smooth σ)
  seg_regular σ s hs h0 := S.cuts.regular σ s hs (P.injective_mfderiv_push _
    (((P.mfderivWithin_push_comp ((S.cuts.smooth σ _ hs).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_Icc zero_lt_one _ hs)).symm.trans h0).trans (map_zero _).symm))
  seg_injective σ σ' s hs s' hs' h := S.cuts.injective σ σ' s hs s' hs' (P.injective_push h)
  apart i i' hne :=
    (P.disjoint_reach (((S.apart i.1 i.2 i'.1 i'.2 fun e => hne (Subtype.ext e)).mono
    (disc i.1).openPart_subset_carrier (disc i'.1).openPart_subset_carrier))).mono
    (fun _ h => ((S.content i).image_subset h).1) (fun _ h => ((S.content i').image_subset h).1)
  seg_part i σ s hs h := by
    have hmem := (disc i.1).openPart_subset_carrier
      (P.push_mem_reach_iff.1 ((S.content i).image_subset h).1)
    obtain ⟨e, j, he, ρ, hρ, hx, -⟩ := S.cuts.tail i σ s hs hmem
    have hne : (S.segEquiv ⟨i, j⟩) = (σ, e) := by
      rw [segEquiv, Equiv.symm_apply_eq]
      exact he.symm
    refine ⟨j, congrArg Prod.fst hne, ?_⟩
    rw [← S.segEquiv_snd i j, hne]
    rcases (S.content i).meet _ (S.cuts.mem_sdiff σ hs).1 h with hq | ⟨j', ρ', hρ', hx'⟩
    · exact absurd (hq ▸ i.2) (S.cuts.mem_sdiff σ hs).2
    obtain ⟨rfl, rfl⟩ := (S.star i.1 i.2).rayCurve_injective
      ⟨hρ'.1, hρ'.2.trans ((S.content i).a_mem j').2.le⟩ ⟨((S.content i).a_mem j).1.le.trans hρ.1,
        hρ.2⟩ (hx'.symm.trans hx)
    obtain rfl : ρ' = (S.content i).a j' := le_antisymm hρ'.2 hρ.1
    refine (S.cuts.injective σ σ s hs _ (level_mem_Icc e) (hx.trans ?_)).2
    rw [S.cuts.point, he]

/-- The joined network. -/
def network : Network X :=
  S.gluing.network

end Assembly

end DefectTQFT.FRS

end
