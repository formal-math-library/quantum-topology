/-
Flat events split into Morse events through sequences of one shape.
-/
import Canon.FoamCategories.Ball.Proofs.FlatEventValues
import Canon.Lemmas.FloerLinks.FlatMap.HomologyMaps
import Canon.Lemmas.FloerLinks.FlatMap.Shapes

/-!
# Flat events as shaped sequences

A sequence of planar events and Morse events over one disc is shaped when its map is the map of a
flat piece over that disc whose points are those of its cobordism, seen in the plane and time.
Shaped sequences compose, and a sequence of planar events and Morse events is also one of every
isotopic cobordism.

## Main definitions

* `FloerLinks.EventValues.flatShadow`: a cobordism over a disc, seen in the plane and time.
* `FloerLinks.EventValues.IsShapedMovie`: shaped sequences.

## Main results

* `FloerLinks.EventValues.IsShapedMovie.comp`: shaped sequences compose.
* `FloerLinks.EventValues.flatShadow_eq_image`: the shadow of a flat event is the moved piece.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {X Y Z : DrawnLink} {U : Set (ℝ × ℝ)}

/-- The points of a cobordism over `V`, seen in the plane and time. -/
def flatShadow {X Y : DrawnLink} (S : Knot.LinkCobordism X.link Y.link) (V : Set (ℝ × ℝ)) :
    Set Trace.Space :=
  {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ x.1 ∈ V ∧ ∃ p, planeProj p = x.1 ∧ (p, x.2) ∈ S.carrier}

/-- The shadow of a stack is the stack of the shadows. -/
theorem flatShadow_stack (S : Knot.LinkCobordism X.link Y.link)
    (S' : Knot.LinkCobordism Y.link Z.link) (V : Set (ℝ × ℝ)) :
    flatShadow (S.stack S') V = lowerHalf '' flatShadow S V ∪ upperHalf '' flatShadow S' V := by
  ext ⟨q, t⟩
  constructor
  · rintro ⟨ht, hV, p, hp, ⟨h, hS⟩ | ⟨h, hS⟩⟩ <;> simp only at h hS hp
    · exact Or.inl ⟨(q, 2 * t), ⟨⟨by linarith [ht.1], by linarith⟩, hV, p, hp, hS⟩,
        Prod.ext rfl (by simp [lowerHalf])⟩
    · exact Or.inr ⟨(q, 2 * t - 1), ⟨⟨by linarith, by linarith [ht.2]⟩, hV, p, hp, hS⟩,
        Prod.ext rfl (by simp [upperHalf])⟩
  · rintro (⟨⟨r, s⟩, ⟨hs, hV, p, hp, hS⟩, e⟩ | ⟨⟨r, s⟩, ⟨hs, hV, p, hp, hS⟩, e⟩) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> simp only at hs hp hS
    · refine ⟨⟨by show 0 ≤ s / 2; linarith [hs.1], by show s / 2 ≤ 1; linarith [hs.2]⟩, hV, p, hp,
        Or.inl ⟨by show s / 2 ≤ 1 / 2; linarith [hs.2], ?_⟩⟩
      show (p, 2 * (s / 2)) ∈ S.carrier
      rwa [show 2 * (s / 2) = s by ring]
    · refine ⟨⟨by show 0 ≤ (s + 1) / 2; linarith [hs.1], by show (s + 1) / 2 ≤ 1; linarith [hs.2]⟩,
        hV, p, hp, Or.inr ⟨by show 1 / 2 ≤ (s + 1) / 2; linarith [hs.1], ?_⟩⟩
      show (p, 2 * ((s + 1) / 2) - 1) ∈ S'.carrier
      rwa [show 2 * ((s + 1) / 2) - 1 = s by ring]

variable (N k) in
/-- The cobordism is that of a sequence of planar events and Morse events whose map is the map of
a flat piece over `U`, of the shape of the cobordism over `V`; the placements agree where the
first diagram leaves the disc. -/
structure IsShapedMovie (U V : Set (ℝ × ℝ)) (X Y : DrawnLink)
    (S : Knot.LinkCobordism X.link Y.link) : Prop where
  /-- The placements agree where the first diagram leaves the disc. -/
  chart_eq : EqOn X.chart Y.chart (rimPoints X.diagram U)
  /-- The piece. -/
  exists_piece : ∃ (T : LocalTerm N) (d : ℤ) (F : GradedChainMap N X.diagram Y.diagram d),
    IsFlatMap U T F ∧
    IsShaped X.chart Y.chart (rimPoints X.diagram U) T (flatShadow S V) ∧
    IsMorseMovie N k X Y S (F.homologyMap k)

/-- A sequence is one of every isotopic cobordism. -/
theorem IsMorseMovie.of_isotopicB {S S' : Knot.LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (h : IsMorseMovie N k X Y S f)
    (hS : S'.IsotopicB S) : IsMorseMovie N k X Y S' f := by
  cases h with
  | planar he h' => exact .planar he (hS.comp h')
  | morse he h' => exact .morse he (hS.comp h')
  | comp h₁ h₂ h' => exact .comp h₁ h₂ (hS.comp h')

/-- **Shaped sequences compose**, if the middle diagram has no points on the rim but those of the
first. -/
theorem IsShapedMovie.comp {S : Knot.LinkCobordism X.link Y.link}
    {S' : Knot.LinkCobordism Y.link Z.link} {V : Set (ℝ × ℝ)} (h : IsShapedMovie N k U V X Y S)
    (h' : IsShapedMovie N k U V Y Z S') (hrim : TangleMaps.SharesRim X.diagram Y.diagram U) :
    IsShapedMovie N k U V X Z (S.stack S') := by
  obtain ⟨heq, T, d, F, hF, hT, hf⟩ := h
  obtain ⟨heq', R, d', G, hG, hR, hg⟩ := h'
  obtain ⟨m, hA, -⟩ := id hF
  rw [← rimPoints_congr hA] at hR heq'
  obtain ⟨hc, hsub⟩ := isCompact_support_of_isFlatMap hF
  obtain ⟨hc', hsub'⟩ := isCompact_support_of_isFlatMap hG
  refine ⟨heq.trans heq', stackTerm T R, _, FoamKom.compose F G, isFlatMap_compose hF hG hrim,
    ?_, ?_⟩
  · rw [flatShadow_stack]
    exact hT.stack hR heq hc hc' (fun x hx => (hsub hx).2)
      (fun x hx => (hsub' hx).2) (fun x hx => hx.1) fun x hx => hx.1
  · rw [FoamKom.homologyMap_compose]
    exact .comp hf hg (Knot.LinkCobordism.SameFrames.refl _).isotopicB

/-- The shadow of a flat event is the moved piece. -/
theorem flatShadow_eq_image {E : Knot.LinkCobordism X.link Y.link} {T : LocalTerm N} {z₀ : ℝ}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hsub : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support)) :
    flatShadow E (X.chart '' U) = movedPoint H '' T.support := by
  ext ⟨y, t⟩
  constructor
  · rintro ⟨ht, hy, p, hp, hE⟩
    simp only at ht hy hp hE
    obtain ⟨-, q, -, hq, hT⟩ := (hin t ht p (hp ▸ hy)).1 hE
    exact ⟨(q, t), hT, Prod.ext (hq.trans hp) rfl⟩
  · rintro ⟨⟨q, s⟩, hT, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨hq, hs⟩ := hsub hT
    refine ⟨hs, apply_mem_image (hout s hs) hq,
      WithLp.toLp 2 ![(H s q).1, (H s q).2, z₀], rfl, ?_⟩
    exact (hin s hs (WithLp.toLp 2 ![(H s q).1, (H s q).2, z₀])
      (apply_mem_image (hout s hs) hq)).2 ⟨rfl, q, hq, rfl, hT⟩

end FloerLinks.EventValues

end
