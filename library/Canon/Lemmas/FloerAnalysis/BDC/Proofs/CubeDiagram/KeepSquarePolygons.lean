import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareFingerRegions
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareRealised
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.StepOne

/-!
# Polygon regions with given faces left alone

Fingers between the faces of one region make all regions polygons. If in each region with several
faces every face has an alpha and a beta edge without any of the given faces beyond, the fingers
can avoid the given faces, which then keep their edges; the other old faces are merged at most.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.CanFingerAround`: the condition on a set of faces;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.KeepsFaces`: what stays of the given faces.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_hasPolygonRegions_keepsFaces`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' H'' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

namespace CurveFrame

/-- In a region with more than one face no face is among the given ones, and each has an alpha
edge and a beta edge beyond which there is none of them. -/
def CanFingerAround (F : H.CurveFrame o) (K : Set H.Dart) : Prop :=
  ∀ d d', dartRegion F.isTransverse d = dartRegion F.isTransverse d' → ¬ F.SameFace d d' →
    d ∉ K ∧ ∀ b, ∃ e, F.SameFace d e ∧ H.flipDart b e ∉ K

/-- Old darts stay at their places and in their faces, with their marking; the given faces keep
their edges, and the beta curves stay near those of them which join two crossings with no
parallel one. -/
structure KeepsFaces (F : H.CurveFrame o) (F' : H'.CurveFrame o) (K : Set H.Dart)
    (O : H.Dart → H'.Dart) : Prop where
  samePlaces : F.SamePlaces F' O
  injective : Injective O
  alpha_eq : H'.alpha = H.alpha
  edgeStep_eq : ∀ b, ∀ y ∈ K, F'.edgeStep b (O y) = O (F.edgeStep b y)
  sameFace : ∀ x y, F.SameFace x y → F'.SameFace (O x) (O y)
  marked_iff : ∀ y, (∃ l, H'.base l ∈ H'.regionSet (dartRegion F'.isTransverse (O y))) ↔
    ∃ l, H.base l ∈ H.regionSet (dartRegion F.isTransverse y)
  eq_of_edgeStep : ∀ y y', F'.edgeStep false (O y) = O y' → F.edgeStep false y = y'
  edgeArc : ∀ y ∈ K, y.1 ≠ (F.edgeStep false y).1 →
    (F.edgeStep false (H.flipDart true y)).1 ≠ (F.edgeStep false y).1 →
    ∀ p ∈ F.edgeArc false y, p ∈ F'.edgeArc false (O y) ∧
      ∀ᶠ q in 𝓝 p, q ∈ H'.betaUnion ↔ q ∈ H.betaUnion

variable {F : H.CurveFrame o} {F' : H'.CurveFrame o} {F'' : H''.CurveFrame o} {K : Set H.Dart}
  {O : H.Dart → H'.Dart} {O' : H'.Dart → H''.Dart}

theorem KeepsFaces.refl (F : H.CurveFrame o) (K : Set H.Dart) : F.KeepsFaces F K id where
  samePlaces _ := ⟨rfl, fun _ _ _ _ h => h⟩
  injective := injective_id
  alpha_eq := rfl
  edgeStep_eq _ _ _ := rfl
  sameFace _ _ h := h
  marked_iff _ := .rfl
  eq_of_edgeStep _ _ h := h
  edgeArc _ _ _ _ _ hp := ⟨hp, Eventually.of_forall fun _ => .rfl⟩

/-- A kept rung still joins two crossings with no parallel one. -/
theorem KeepsFaces.rung (h : F.KeepsFaces F' K O) {y : H.Dart} (hy : y ∈ K)
    (h₁ : y.1 ≠ (F.edgeStep false y).1)
    (h₂ : (F.edgeStep false (H.flipDart true y)).1 ≠ (F.edgeStep false y).1) :
    (O y).1 ≠ (F'.edgeStep false (O y)).1 ∧
      (F'.edgeStep false (H'.flipDart true (O y))).1 ≠ (F'.edgeStep false (O y)).1 := by
  rw [h.edgeStep_eq false y hy, ← h.samePlaces.flipDart]
  refine ⟨fun e => h₁ (Subtype.ext ?_), fun e => h₂ ?_⟩
  · rw [← (h.samePlaces y).1, ← (h.samePlaces (F.edgeStep false y)).1, e]
  · obtain ⟨y', hy', hy'₁, -⟩ := h.samePlaces.exists_eq (F.edgeStep false y)
      (F'.edgeStep false (O (H.flipDart true y))) ((congrArg Subtype.val e).trans (h.samePlaces _).1)
    rw [h.eq_of_edgeStep _ _ hy', hy'₁]

theorem KeepsFaces.trans (h : F.KeepsFaces F' K O) (h' : F'.KeepsFaces F'' (O '' K) O') :
    F.KeepsFaces F'' K (O' ∘ O) where
  samePlaces d := ⟨(h'.samePlaces (O d)).1.trans (h.samePlaces d).1,
    fun i t σ w hd => (h'.samePlaces (O d)).2 i t σ w ((h.samePlaces d).2 i t σ w hd)⟩
  injective := h'.injective.comp h.injective
  alpha_eq := h'.alpha_eq.trans h.alpha_eq
  edgeStep_eq b y hy :=
    (h'.edgeStep_eq b _ (mem_image_of_mem O hy)).trans (congrArg O' (h.edgeStep_eq b y hy))
  sameFace x y hxy := h'.sameFace _ _ (h.sameFace x y hxy)
  marked_iff y := (h'.marked_iff (O y)).trans (h.marked_iff y)
  eq_of_edgeStep y y' he := h.eq_of_edgeStep y y' (h'.eq_of_edgeStep _ _ he)
  edgeArc y hy h₁ h₂ p hp := by
    obtain ⟨hp', hn⟩ := h.edgeArc y hy h₁ h₂ p hp
    obtain ⟨hr₁, hr₂⟩ := h.rung hy h₁ h₂
    obtain ⟨hp'', hn'⟩ := h'.edgeArc _ (mem_image_of_mem O hy) hr₁ hr₂ p hp'
    exact ⟨hp'', (hn'.and hn).mono fun q hq => hq.1.trans hq.2⟩

/-- Closed sets of darts go to closed sets. -/
theorem KeepsFaces.edgeStep_mem_image (h : F.KeepsFaces F' K O)
    (hK : ∀ b, ∀ y ∈ K, F.edgeStep b y ∈ K) (b : Bool) :
    ∀ y ∈ O '' K, F'.edgeStep b y ∈ O '' K := by
  rintro - ⟨y, hy, rfl⟩
  exact ⟨_, hK b y hy, (h.edgeStep_eq b y hy).symm⟩

/-- The face of a kept dart is the image of its face. -/
theorem KeepsFaces.exists_of_sameFace (h : F.KeepsFaces F' K O)
    (hK : ∀ b, ∀ y ∈ K, F.edgeStep b y ∈ K) {x : H.Dart} (hx : x ∈ K) {z : H'.Dart}
    (hz : F'.SameFace (O x) z) : ∃ y ∈ K, F.SameFace x y ∧ z = O y := by
  refine (hz.mem_iff (T := {z | ∃ y ∈ K, F.SameFace x y ∧ z = O y}) ?_).1
    ⟨x, hx, Relation.EqvGen.refl _, rfl⟩
  rintro b - ⟨y, hy, hxy, rfl⟩
  exact ⟨_, hK b y hy, hxy.trans (sameFace_edgeStep b y), h.edgeStep_eq b y hy⟩

variable [CompactSpace S] (F)

/-- A finger between two faces of one region from edges without given faces on either side keeps
these faces and leaves it possible to finger around them. -/
theorem exists_fingerChart_keepsFaces (hw : ∀ l, H.base l ∈ H.complement)
    (hne : ∀ b i, (F.times b i).Nonempty) {K : Set H.Dart} (hK : ∀ b, ∀ y ∈ K, F.edgeStep b y ∈ K)
    (hsplit : F.CanFingerAround K) {t a : H.Dart}
    (hR : dartRegion F.isTransverse t = dartRegion F.isTransverse a) (hta : ¬ F.SameFace t a)
    (htK : t ∉ K ∧ H.flipDart false t ∉ K) (haK : a ∉ K ∧ H.flipDart true a ∉ K) :
    ∃ c : H.FingerChart o, ∀ H' (_ : CurveFrame H' o), c.IsFingered H' → Finite H'.Region →
      ∃ (F' : CurveFrame H' o) (O : H.Dart → H'.Dart), F.KeepsFaces F' K O ∧
        F'.CanFingerAround (O '' K) ∧ (∀ b l, (F'.times b l).Nonempty) ∧
        F'.faceCount + Nat.card H.Region < F.faceCount + Nat.card H'.Region := by
  have key : ∀ b d, ∃ i u v, F.OnEdge b i u v d := fun b d => by
    obtain ⟨i, t₀, σ, v, hd⟩ := F.exists_dartAt b d
    obtain ⟨w, hw', hpos⟩ :=
      (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i, _, v, hw' hpos⟩
  obtain ⟨i, u, v, ht⟩ := key false t
  obtain ⟨j, u', v', ha⟩ := key true a
  obtain ⟨c, u₁, u₂, -, hu₁, hu₂, h0, h1, hn, hn'⟩ :=
    F.exists_fingerChart ht.1 ha.1 ht.dartRegion (hR ▸ ha.dartRegion) hw
  refine ⟨c, fun H' G hf hfin => ?_⟩
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame F G h0 h1 hn hn'
  replace ht := ht.congr hu₁
  replace ha := ha.congr hu₂
  have hinj : Injective FF.old := fun x y h => Sum.inl_injective (FF.bijective.1 h)
  -- none of the given darts is at a cut edge
  have hoff : ∀ (b : Bool) (i₀ : Fin m) (u₀ : ℝ) (w₀ : Bool) (e : H.Dart),
      F.OnEdge b i₀ u₀ w₀ e → e ∉ K → H.flipDart b e ∉ K →
        ∀ y ∈ K, ∀ w, ¬ F.OnEdge b i₀ u₀ w y := by
    intro b i₀ u₀ w₀ e he he₀ he₁ y hy w hyw
    by_cases hww : w = w₀
    · rcases (hww ▸ hyw).eq_or_eq_edgeStep he with h | h
      exacts [he₀ (h ▸ hy), he₀ (h ▸ hK b y hy)]
    · obtain rfl : w = !w₀ := Bool.eq_not.2 hww
      rcases hyw.eq_or_eq_edgeStep he.flip_side with h | h
      exacts [he₁ (h ▸ hy), he₁ (h ▸ hK b y hy)]
  have hstep : ∀ b, ∀ y ∈ K, FF.frame.edgeStep b (FF.old y) = FF.old (F.edgeStep b y) := by
    intro b y hy
    cases b
    · exact FF.insertion_beta.edgeStep_of_not_onEdge (hoff _ _ _ _ t ht htK.1 htK.2 y hy)
    · exact FF.insertion_alpha.edgeStep_of_not_onEdge (hoff _ _ _ _ a ha haK.1 haK.2 y hy)
  have hsB : ∀ y y', FF.frame.edgeStep false (FF.old y) = FF.old y' →
      F.edgeStep false y = y' := by
    intro y y' he
    by_cases hon : ∃ w, F.OnEdge false i u₁ w y
    · obtain ⟨w, hw'⟩ := hon
      obtain ⟨l, rfl⟩ : ∃ l : Bool, (l == !v) = w :=
        ⟨w == !v, by cases w <;> cases v <;> rfl⟩
      rw [FF.edgeStep_false_old hw'] at he
      exact absurd (FF.bijective.1 (a₁ := Sum.inr _) (a₂ := Sum.inl _) he) Sum.inr_ne_inl
    · rw [not_exists] at hon
      exact hinj ((FF.insertion_beta.edgeStep_of_not_onEdge hon).symm.trans he)
  have hplaces : F.SamePlaces FF.frame FF.old := fun d =>
    ⟨FF.coe_old d, fun _ _ _ _ hd => FF.insertion_alpha.dartAt hd⟩
  have hne' : ∀ b l, (FF.frame.times b l).Nonempty := fun b l => (hne b l).mono fun x hx => by
    cases b
    exacts [(FF.insertion_beta.mem_times_iff l x).2 (Or.inl hx),
      (FF.insertion_alpha.mem_times_iff l x).2 (Or.inl hx)]
  refine ⟨FF.frame, FF.old, ⟨hplaces, hinj, hf.alpha_eq, hstep,
    fun x y hxy => FF.sameFace_old ht ha hta hxy,
    fun y => exists_congr (FF.base_mem_regionSet_old_iff hf hw ht ha hta y), hsB, ?_⟩, ?_, hne',
    ?_⟩
  · -- the beta edges of the given faces
    intro y hy h₁ h₂ p hp
    have hnear : ∀ q ∈ F.edgeArc false y, ∀ᶠ x in 𝓝 q, x ∈ H'.betaUnion ↔ x ∈ H.betaUnion := by
      intro q hq
      refine (hf.eventually_or_mem_edgeArc F ht h0 (edgeArc_subset_circleUnion hq)).resolve_right ?_
      rintro ⟨hqc, hqt⟩
      obtain ⟨e₀, e₁⟩ := ends_mem_of_mem_edgeArc (G := F) rfl
        (edgeArc_subset_circleUnion (a := false)) hq hqc hqt
      refine (KeepsFaces.refl F K).samePlaces.not_ends (fun _ _ h => h) h₁ h₂ ?_ e₀ e₁
      rintro e (rfl | rfl)
      · exact ⟨fun h => htK.1 (h ▸ hy), fun h => htK.2 (h ▸ hy)⟩
      · refine ⟨fun h => htK.1 ?_, fun h => htK.2 ?_⟩
        · have := hK false y hy
          rwa [show y = _ from h, F.involutive_edgeStep false t] at this
        · have := hK false y hy
          rwa [show y = _ from h, edgeStep_flipDart, F.involutive_edgeStep false t] at this
    exact ⟨hplaces.edgeArc_subset hsB hf.alphaUnion_eq (hne' false) h₁ h₂
      (fun q hq => (hnear q hq).self_of_nhds.2 (edgeArc_subset_circleUnion hq)) hp, hnear p hp⟩
  · -- fingers can go on
    intro d d' hdd hface
    have htip := fun b => FF.dartRegion_old_ne_tip hf b true
    rcases FF.exists_sameFace_old_or_tip ht ha d with ⟨x, hx⟩ | hx <;>
      rcases FF.exists_sameFace_old_or_tip ht ha d' with ⟨x', hx'⟩ | hx'
    · have hxx : dartRegion F.isTransverse x = dartRegion F.isTransverse x' :=
        (FF.dartRegion_old_eq_iff hf ht ha hta x x').1
          (hx.dartRegion_eq.trans (hdd.trans hx'.dartRegion_eq.symm))
      obtain ⟨hxK, hex⟩ := hsplit x x' hxx fun h =>
        hface (hx.symm.trans ((FF.sameFace_old ht ha hta h).trans hx'))
      refine ⟨fun hd => hxK ?_, fun b => ?_⟩
      · have hcl : ∀ b, ∀ y ∈ FF.old '' K, FF.frame.edgeStep b y ∈ FF.old '' K := by
          rintro b - ⟨y, hy, rfl⟩
          exact ⟨_, hK b y hy, (hstep b y hy).symm⟩
        exact hinj.mem_set_image.1 ((hx.mem_iff hcl).2 hd)
      · obtain ⟨e, hxe, he⟩ := hex b
        refine ⟨FF.old e, hx.symm.trans (FF.sameFace_old ht ha hta hxe), ?_⟩
        rwa [← FF.old_flipDart, hinj.mem_set_image]
    · exact absurd (hx.dartRegion_eq.trans (hdd.trans hx'.dartRegion_eq.symm)).symm (htip x)
    · exact absurd (hx.dartRegion_eq.trans (hdd.trans hx'.dartRegion_eq.symm)) (htip x')
    · exact absurd (hx.symm.trans hx') hface
  · have := FF.faceCount_le ht ha hta
    have := FF.card_region_lt hf
    omega

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

open CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- If a class of systems on the surface of a diagram realises every finger, from a system of it
with all circles crossed a system of polygons is reached which keeps given faces, provided that
fingers can go around them. -/
theorem exists_hasPolygonRegions_keepsFaces
    (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (hgood : ∀ c, Good c → (∀ i, z i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H')
    (hmove : ∀ c, Good c → ∀ χ : (c.addBases z).FingerChart H.orientation,
      ∃ d, Good d ∧ χ.IsFingered (d.addBases z))
    (hm : 0 < H.genus + H.numBasepoints - 1)
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints} (hc : Good c)
    (F : (c.addBases z).CurveFrame H.orientation) (hne : ∀ b i, (F.times b i).Nonempty)
    {K : Set (c.addBases z).Dart} (hK : ∀ b, ∀ y ∈ K, F.edgeStep b y ∈ K)
    (hsplit : F.CanFingerAround K) :
    ∃ d, Good d ∧ (d.addBases z).HasPolygonRegions H.orientation ∧
      ∃ (G : (d.addBases z).CurveFrame H.orientation)
        (O : (c.addBases z).Dart → (d.addBases z).Dart), F.KeepsFaces G K O := by
  have : ConnectedSpace H.surface := H.isSurfaceOfGenus.connectedSpace
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (F.card_region_le_faceCount hm hne)
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  obtain ⟨hz, H', hα, hβ, hαd, hβd, hT, hw, hwα, -⟩ := hgood c hc
  by_cases hface : ∀ t a, dartRegion F.isTransverse t = dartRegion F.isTransverse a →
      F.SameFace t a
  · let F₀ : c.CurveFrame H.orientation :=
      ⟨F.isTransverse, F.band, F.isOrientedBand, F.range_core, F.disjoint⟩
    exact ⟨c, hc, F₀.hasPolygonRegions_of_sameFace H.isSurfaceOfGenus
      (by have := H.numBasepoints_pos; omega) hm (fun y hy => (hwα y hy).exists) hne hface,
      F, id, .refl F K⟩
  push Not at hface
  obtain ⟨d₁, d₂, hR, hdd⟩ := hface
  obtain ⟨hd₁, he₁⟩ := hsplit d₁ d₂ hR hdd
  obtain ⟨hd₂, he₂⟩ := hsplit d₂ d₁ hR.symm fun h => hdd h.symm
  obtain ⟨t, ht, htK⟩ := he₁ false
  obtain ⟨a, ha, haK⟩ := he₂ true
  obtain ⟨χ, hχ⟩ := F.exists_fingerChart_keepsFaces (base_addBases_mem_complement hw hz) hne hK
    hsplit (ht.dartRegion_eq.symm.trans (hR.trans ha.dartRegion_eq))
    (fun h => hdd (ht.trans (h.trans ha.symm))) ⟨fun h => hd₁ ((ht.mem_iff hK).2 h), htK⟩
    ⟨fun h => hd₂ ((ha.mem_iff hK).2 h), haK⟩
  obtain ⟨d, hd, hf⟩ := hmove c hc χ
  obtain ⟨-, -, hα', hβ', hαd', hβd', hT', -⟩ := hgood d hd
  have slice : ∀ e : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = e i) →
      ∀ i, IsSliceCircle (e i) := fun e he i => by
    obtain ⟨f, hf, hr⟩ := he i
    exact hr ▸ isSliceCircle_range hf
  obtain ⟨F'⟩ : Nonempty ((d.addBases z).CurveFrame H.orientation) :=
    exists_frame hT' hα' hβ' hαd' hβd'
  obtain ⟨G, O, hO, hsplit', hne', hlt⟩ :=
    hχ _ F' hf (finite_region (slice _ hα') (slice _ hβ') hT' hαd' hβd')
  have := G.card_region_le_faceCount hm hne'
  obtain ⟨d', hd', hpoly, G', O', hO'⟩ :=
    ih (G.faceCount - Nat.card (d.addBases z).Region) (by omega) hd G hne'
      (hO.edgeStep_mem_image hK) hsplit' (by omega)
  exact ⟨d', hd', hpoly, G', O' ∘ O, hO.trans hO'⟩

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
