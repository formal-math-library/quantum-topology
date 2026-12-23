/-
The sheets of a collision on a curve.
-/
import Canon.Lemmas.BorderedFloer.CountModule.EndChords
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSplit
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsStrands

/-!
# The sheets of a collision

On a curve with the join of two neighbouring levels of a strongly boundary monotone sequence, whose
embedded index is one less than that of the sequence, the level can be split so that the sheets run
between the same arcs as chords of the two levels, meet different arcs below, between and above,
none of which another point of the height meets, and do not cross twice.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.IsSplitAlong`: a split along such sheets.

## Main results

* `BorderedFloer.Strips.East.exists_isSplitAlong`: the split.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

/-- The sheets of the level run from the ends `p` through the ends `m` to the ends `r`, along the
chords of `ρ` and of `σ`, meet different arcs at each stage, none that of another point of the
height, and do not cross twice. -/
structure LevelSplit.IsSplitAlong (S : LevelSplit M t₀)
    (ρ σ : Finset (Fin (4 * k) × Fin (4 * k))) (p m r : X → Fin (4 * k)) : Prop where
  /-- The angle of a disc and its exponents are those of the ends. -/
  angles : ∀ q ∈ S.level, S.angle q = H.angle (r q) ∧
    π * S.exps q 1 = H.angle (m q) - H.angle (r q) ∧
    π * S.exps q 0 = H.angle (p q) - H.angle (m q)
  /-- The ends of a sheet are in order. -/
  order : ∀ q ∈ S.level, p q ≤ m q ∧ m q ≤ r q
  /-- The chords of the lower level. -/
  lower : ∀ e, e ∈ ρ ↔ ∃ q ∈ S.level, p q ≠ m q ∧ (p q, m q) = e
  /-- The chords of the upper level. -/
  upper : ∀ e, e ∈ σ ↔ ∃ q ∈ S.level, m q ≠ r q ∧ (m q, r q) = e
  /-- Different sheets meet different arcs. -/
  apart : InjOn (Z.matching ∘ p) S.level ∧ InjOn (Z.matching ∘ m) S.level ∧
    InjOn (Z.matching ∘ r) S.level
  /-- The other points of the height meet none of these arcs. -/
  free : ∀ z ∉ Pm ∪ Pp ∪ E, v z = 1 + t₀ * Complex.I → ∀ i, u z ∈ range (H.arc i) →
    ∀ q ∈ S.level, i ≠ Z.matching (p q) ∧ i ≠ Z.matching (m q) ∧ i ≠ Z.matching (r q)
  /-- No two sheets cross twice. -/
  uncrossed : ∀ q ∈ S.level, ∀ q' ∈ S.level, ¬ (p q < p q' ∧ m q' < m q ∧ r q < r q')

/-- The ends of a sheet from its chords at the two levels. -/
private theorem ends_of_merge {a b : Option (Fin (4 * k) × Fin (4 * k))}
    {f : Fin (4 * k) × Fin (4 * k)} (hsame : ∀ e e', a = some e → b = some e' → e.2 = e'.1)
    (hf : Option.merge (fun e e' => (e.1, e'.2)) a b = some f)
    (ha : ∀ e, a = some e → e.1 < e.2) (hb : ∀ e, b = some e → e.1 < e.2) :
    (∀ e, a = some e ↔ f.1 ≠ b.elim f.2 Prod.fst ∧ (f.1, b.elim f.2 Prod.fst) = e) ∧
      (∀ e, b = some e ↔ b.elim f.2 Prod.fst ≠ f.2 ∧ (b.elim f.2 Prod.fst, f.2) = e) ∧
      f.1 ≤ b.elim f.2 Prod.fst ∧ b.elim f.2 Prod.fst ≤ f.2 ∧ f.1 < f.2 ∧
      π * pairExponent H a b 1 = H.angle (b.elim f.2 Prod.fst) - H.angle f.2 ∧
      π * pairExponent H a b 0 = H.angle f.1 - H.angle (b.elim f.2 Prod.fst) := by
  have hπ := Real.pi_pos.ne'
  rcases a with _ | e <;> rcases b with _ | e' <;> simp at hf
  · subst hf
    have h := hb _ rfl
    simp [pairExponent, exponent, mul_div_cancel₀ _ hπ, h.ne, h.le, h]
  · subst hf
    have h := ha _ rfl
    simp [pairExponent, exponent, mul_div_cancel₀ _ hπ, h.ne, h.le, h]
  · subst hf
    have h := ha _ rfl
    have h' := hb _ rfl
    have he := hsame _ _ rfl rfl
    have h₂ : e.1 < e'.1 := he ▸ h
    simp [pairExponent, exponent, mul_div_cancel₀ _ hπ, he, h₂.ne, h₂.le, h'.ne, h'.le,
      h₂.trans h', Prod.ext_iff]

/-- The end of the arc of a sheet at a height for offsets in order. -/
theorem LevelSplit.IsSplitAlong.angle_eq {S : LevelSplit M t₀}
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {p m r : X → Fin (4 * k)}
    (hS : S.IsSplitAlong ρ σ p m r) {q : X} (hq : q ∈ S.level) {δ : Fin 2 → ℝ} (hδ : δ 0 < δ 1)
    (s : ℝ) :
    S.angle q + π * ∑ j, (if s < δ j then S.exps q j else 0) =
      H.angle (if s < δ 0 then p q else if s < δ 1 then m q else r q) := by
  obtain ⟨ha, hb₁, hb₀⟩ := hS.angles q hq
  rw [Fin.sum_univ_two]
  by_cases h0 : s < δ 0
  · rw [if_pos h0, if_pos h0, if_pos (h0.trans hδ), mul_add]
    linarith
  · by_cases h1 : s < δ 1
    · rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, zero_add]
      linarith
    · rw [if_neg h0, if_neg h0, if_neg h1, if_neg h1, add_zero, mul_zero, add_zero, ha]

variable [CompactSpace X] [BorderedRiemannSurface X] {Js : H.StructureFamily} {x y : H.Generator}
  {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

open AnalyticBorderedDiagram in
/-- **The sheets of a collision.** -/
theorem exists_isSplitAlong (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) {l : ℕ} (hl : l + 1 < ρs.length)
    (hc : H.IsEmbeddedCurve Js x y (ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
      Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      (ρs[l]).card + (ρs[l + 1]).card)
    (L : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    {t : Fin L.length → ℝ} {lab : E → Fin L.length × (Fin (4 * k) × Fin (4 * k))}
    (ht : StrictMono t) (hlab : BijOn lab univ {e | e.2 ∈ L[(e.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < L.length)
    (hindex : H.embeddedIndex x y n ρs =
      H.embeddedIndex x y n (ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2)) + 1) :
    ∃ (S : LevelSplit M (t ⟨l, hlL⟩)) (p m r : X → Fin (4 * k)),
      S.IsSplitAlong ρs[l] ρs[l + 1] p m r ∧ ∀ δ : Fin 2 → ℝ, δ 0 < δ 1 → S.IsRayOffset δ := by
  classical
  rw [← hL] at hc hindex
  obtain ⟨-, hup, hlev⟩ := hm
  set ρ := ρs[l]
  set σ := ρs[l + 1]
  have hget : L[l] = joinChordSets ρ σ := by
    simp [List.getElem_of_eq hL, Nat.min_eq_left (show l ≤ ρs.length by omega)]
  set i₀ : Fin L.length := ⟨l, hlL⟩
  have hincρ : ∀ e ∈ ρ ∪ σ, e.1 < e.2 := fun e he => (Finset.mem_union.1 he).elim
    (hup _ (List.getElem_mem _) e) (hup _ (List.getElem_mem _) e)
  obtain ⟨hρ₁, hρ₂, -, hρfree⟩ := hlev ⟨l, by omega⟩
  obtain ⟨hσ₁, hσ₂, -, -⟩ := hlev ⟨l + 1, hl⟩
  have hpt : ∀ {T : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → Fin (4 *
      k)},
      InjOn (fun c => Z.matching (g c)) (T : Set _) → InjOn g (T : Set _) :=
    fun h c hc d hd e => h hc hd (congrArg Z.matching e)
  have hne : (joinChordSets ρ σ).Nonempty := hget ▸ hc.nonempty_chords _ (List.getElem_mem hlL)
  obtain ⟨S, a, b, hlevel, hexps, hangle, hab, hlow, hupp, -, -, hray⟩ :=
    exists_levelSplit M (Strips.isSimpleCurve_of_isCurve hc) hV hJ ht hlab hch (i₀ := i₀) hget
      (hpt hρ₂) (hpt hσ₁) hincρ hcard hne
  have hlev' : ∀ q, q ∈ S.level ↔ ∃ hq : q ∈ E, (lab ⟨q, hq⟩).1 = i₀ := fun q =>
    (Set.ext_iff.1 hlevel q)
  -- the ends of the sheets
  let d : Fin (4 * k) × Fin (4 * k) → X → Fin (4 * k) × Fin (4 * k) := fun c q =>
    if hq : q ∈ E then (lab ⟨q, hq⟩).2 else c
  obtain ⟨c₀, -⟩ := hne
  let p : X → Fin (4 * k) := fun q => (d c₀ q).1
  let r : X → Fin (4 * k) := fun q => (d c₀ q).2
  let m : X → Fin (4 * k) := fun q => (b q).elim (r q) Prod.fst
  -- what the merged chord of a sheet says
  have hends : ∀ q ∈ S.level,
      (∀ e, a q = some e ↔ p q ≠ m q ∧ (p q, m q) = e) ∧
      (∀ e, b q = some e ↔ m q ≠ r q ∧ (m q, r q) = e) ∧
      p q ≤ m q ∧ m q ≤ r q ∧ p q < r q ∧
      π * pairExponent H (a q) (b q) 1 = H.angle (m q) - H.angle (r q) ∧
      π * pairExponent H (a q) (b q) 0 = H.angle (p q) - H.angle (m q) := by
    intro q hq
    obtain ⟨hqE, hqi⟩ := (hlev' q).1 hq
    obtain ⟨hsame, hmerge⟩ := hab ⟨q, hqE⟩ hqi
    have hd : d c₀ q = (lab ⟨q, hqE⟩).2 := dif_pos hqE
    simp only [p, m, r, hd]
    exact ends_of_merge hsame hmerge
      (fun e he => hincρ e (Finset.mem_union_left _ ((hlow e).2 ⟨q, hq, he⟩)))
      fun e he => hincρ e (Finset.mem_union_right _ ((hupp e).2 ⟨q, hq, he⟩))
  have hlower : ∀ e, e ∈ ρ ↔ ∃ q ∈ S.level, p q ≠ m q ∧ (p q, m q) = e := fun e =>
    (hlow e).trans (exists_congr fun q => and_congr_right fun hq => (hends q hq).1 e)
  have hupper : ∀ e, e ∈ σ ↔ ∃ q ∈ S.level, m q ≠ r q ∧ (m q, r q) = e := fun e =>
    (hupp e).trans (exists_congr fun q => and_congr_right fun hq => (hends q hq).2.1 e)
  have hjoin : ∀ e, e ∈ joinChordSets ρ σ ↔ ∃ q ∈ S.level, (p q, r q) = e := fun e => by
    constructor
    · intro he
      obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i₀, e) ∈ {l | l.2 ∈ L[(l.1 : ℕ)]} by
        simpa [i₀, hget] using he)
      exact ⟨q, (hlev' q).2 ⟨q.2, congrArg Prod.fst hq⟩, by simp [p, r, d, hq]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hqE, hqi⟩ := (hlev' q).1 hq
      have h1 : (lab ⟨q, hqE⟩).2 ∈ L[((lab ⟨q, hqE⟩).1 : ℕ)] := hlab.mapsTo (mem_univ _)
      simp only [hqi, i₀, hget] at h1
      simpa [p, r, d, hqE] using h1
  -- the arcs met at the level
  have hJ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ V, ∀ w : ℂ, (Js s z w : ℂ) = Complex.I * w :=
    fun s hs z hz w => (hJ.2 s hs).2 z hz w
  have hvq : ∀ q ∈ S.level, v q = 1 + t i₀ * Complex.I := fun q hq => hq.2
  have hinj : InjOn (fun q => (p q, r q)) S.level := fun q hq q' hq' e => by
    obtain ⟨hqE, hqi⟩ := (hlev' q).1 hq
    obtain ⟨hqE', hqi'⟩ := (hlev' q').1 hq'
    exact congrArg Subtype.val (hlab.injOn (mem_univ ⟨q, hqE⟩) (mem_univ ⟨q', hqE'⟩)
      (Prod.ext (hqi.trans hqi'.symm) (by simpa [p, r, d, hqE, hqE'] using e)))
  obtain ⟨τ, hτ, hstep, hkey⟩ := CurveOccupancy.exists_heights hc hV hJ'
  obtain ⟨g, hg, hgch⟩ := hstep i₀
  obtain ⟨e₀, he₀⟩ := hget ▸ hc.nonempty_chords _ (List.getElem_mem hlL)
  have hτt : τ i₀ = t i₀ := by
    obtain ⟨hgE, hgv⟩ := hg.mapsTo (by simpa [i₀, hget] using he₀ : e₀ ∈ (L[(i₀ : ℕ)] : Set _))
    have htl : ∀ l', ∀ q ∈ E, v q = 1 + τ l' * Complex.I → ∃ l'', t l'' = τ l' := fun l' q hq hv =>
      ⟨(lab ⟨q, hq⟩).1, by simpa using congrArg Complex.im ((hch ⟨q, hq⟩).1.symm.trans hv)⟩
    have hnonempty : ∀ l' : Fin L.length, ∃ q ∈ E, v q = 1 + τ l' * Complex.I := fun l' => by
      obtain ⟨g', hg', -⟩ := hstep l'
      obtain ⟨e, he⟩ := hc.nonempty_chords _ (List.getElem_mem l'.2)
      exact ⟨g' e, hg'.mapsTo he⟩
    choose! s hs using fun l' => (hnonempty l').elim fun q hq => htl l' q hq.1 hq.2
    have hsm : StrictMono s := fun a b hab => ht.lt_iff_lt.1 (by rw [hs, hs]; exact hτ hab)
    rw [← hs i₀, hsm.range_inj strictMono_id |>.1 (by
      simp [(Finite.injective_iff_surjective.1 hsm.injective).range_eq])]
    rfl
  set A := CurveArcs.arcsAt H Pm Pp E u v (t i₀)
  have hset : ∀ q, q ∈ E ∧ v q = 1 + t i₀ * Complex.I ↔ q ∈ S.level := fun q => Iff.rfl
  -- the level as the image of the join
  have hlevchord : ∀ c ∈ joinChordSets ρ σ, ∀ q ∈ S.level, (p q, r q) = c → H.HasChord u q c :=
    fun c _ q hq e => by
      obtain ⟨hqE, -⟩ := (hlev' q).1 hq
      have := (hch ⟨q, hqE⟩).2
      rw [← e]
      simpa [p, r, d, hqE] using this
  choose qOf hqOf hqOfe using fun c (hc : c ∈ joinChordSets ρ σ) => (hjoin c).1 hc
  let g' : Fin (4 * k) × Fin (4 * k) → X := fun c =>
    if hc : c ∈ joinChordSets ρ σ then qOf c hc else qOf e₀ he₀
  have hg' : BijOn g' ↑(joinChordSets ρ σ) {q | q ∈ E ∧ v q = 1 + t i₀ * Complex.I} := by
    refine ⟨fun c hc' => ?_, fun c hc' c' hc'' e => ?_, fun q hq => ⟨(p q, r q), ?_, ?_⟩⟩
    · simp only [g', dif_pos (Finset.mem_coe.1 hc')]
      exact hqOf c hc'
    · simp [g', Finset.mem_coe.1 hc', Finset.mem_coe.1 hc''] at e
      rw [← hqOfe c hc', ← hqOfe c' hc'', e]
    · exact (hjoin _).2 ⟨q, hq, rfl⟩
    · have hc' := (hjoin (p q, r q)).2 ⟨q, hq, rfl⟩
      simp only [g', dif_pos hc']
      exact hinj (hqOf _ hc') hq (hqOfe _ hc')
  have hside := fun c (hc' : c ∈ joinChordSets ρ σ) N (hN : N ∈ 𝓝 (g' c)) =>
    CurveOccupancy.eventually_exists_near_sides hc hV hJ' (hg'.mapsTo hc').1
      (by simpa [g', hc'] using hlevchord c hc' _ (hqOf c hc') (hqOfe c hc'))
      (hg'.mapsTo hc').2 hN
  obtain ⟨hbelow, hdbelow⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg'
    (f := fun c => Z.matching c.1) (l := 𝓝[<] t i₀)
    (nhdsWithin_mono _ fun s (hs : s < t i₀) => ne_of_lt hs) fun c hc' N hN => (hside c hc' N hN).2
  obtain ⟨habove, hdabove⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg'
    (f := fun c => Z.matching c.2) (l := 𝓝[>] t i₀)
    (nhdsWithin_mono _ fun s (hs : t i₀ < s) => ne_of_gt hs) fun c hc' N hN => (hside c hc' N hN).1
  have himage : ∀ (f : Fin (4 * k) × Fin (4 * k) → Fin (4 * k)),
      (fun c => Z.matching (f c)) '' ↑(joinChordSets ρ σ) =
        range fun q : S.level => Z.matching (f (p q, r q)) := fun f => by
    ext i
    simp only [mem_image, Finset.mem_coe, hjoin, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨c, ⟨q, hq, e⟩, hi⟩ => ⟨q, hq, e ▸ hi⟩, fun ⟨q, hq, hi⟩ => ⟨_, ⟨q, hq, rfl⟩, hi⟩⟩
  -- distinct arcs below and above
  have hfree : ∀ {F : Filter ℝ}, F ≤ 𝓝[≠] t i₀ → ∀ᶠ s : ℝ in F, ∀ q ∈ E, v q ≠ 1 + s * Complex.I :=
    fun {F} hF => hF (by
      filter_upwards [(((hc.punctures.1.subset subset_union_right).image fun q => (v q).im).sdiff
        (t := {t i₀})).isClosed.isOpen_compl.mem_nhds (x := t i₀) (by simp) |>
          mem_nhdsWithin_of_mem_nhds, self_mem_nhdsWithin] with s hs hsT q hq hvq'
      exact hs ⟨⟨q, hq, by simp [hvq']⟩, hsT⟩)
  have hinjarcs : ∀ (f : Fin (4 * k) × Fin (4 * k) → Fin (4 * k)) (F : Filter ℝ) [F.NeBot],
      F ≤ 𝓝[≠] t i₀ →
      (∀ᶠ s in F, CurveArcs.arcsAt H Pm Pp E u v s =
        A ∪ (fun c => Z.matching (f c)) '' ↑(joinChordSets ρ σ)) →
      Disjoint A ((fun c => Z.matching (f c)) '' ↑(joinChordSets ρ σ)) →
      InjOn (fun c => Z.matching (f c)) (joinChordSets ρ σ : Set _) := fun f F _ hF h₁ h₂ => by
    obtain ⟨s, hs, hs'⟩ := (h₁.and (hfree hF)).exists
    have hk := CurveArcs.ncard_arcsAt_of_noPuncture hc hs'
    have hk' := CurveArcs.ncard_arcsAt hc (t i₀)
    rw [← hg'.image_eq, hg'.injOn.ncard_image, ncard_coe_finset] at hk'
    rw [hs, ncard_union_eq h₂] at hk
    exact injOn_of_ncard_image_eq (by rw [ncard_coe_finset]; linarith) (toFinite _)
  have hbot : InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.1) (joinChordSets ρ σ : Set
      _) :=
    hinjarcs Prod.fst (𝓝[<] (t i₀)) (nhdsWithin_mono _ fun s (hs : s < t i₀) => ne_of_lt hs)
      hbelow hdbelow
  have htop : InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.2) (joinChordSets ρ σ : Set
      _) :=
    hinjarcs Prod.snd (𝓝[>] (t i₀)) (nhdsWithin_mono _ fun s (hs : t i₀ < s) => ne_of_gt hs)
      habove hdabove
  have hp' : InjOn (Z.matching ∘ p) S.level := fun q hq q' hq' e =>
    hinj hq hq' (hbot ((hjoin _).2 ⟨q, hq, rfl⟩) ((hjoin _).2 ⟨q', hq', rfl⟩) e)
  have hr' : InjOn (Z.matching ∘ r) S.level := fun q hq q' hq' e =>
    hinj hq hq' (htop ((hjoin _).2 ⟨q, hq, rfl⟩) ((hjoin _).2 ⟨q', hq', rfl⟩) e)
  -- the arcs occupied below are those after the sets below
  have hO : (occupiedAfter Z (H.occupied x) (ρs.take l) : Set (Fin (2 * k))) =
      A ∪ range fun q : S.level => Z.matching (p q) := by
    have hbefore : ∀ᶠ s in 𝓝[<] τ i₀, ∀ l' : Fin L.length, l' < i₀ → τ l' < s :=
      eventually_all.2 fun l' => eventually_imp_distrib_left.2 fun hl' =>
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl'))
    rw [hτt] at hbefore
    obtain ⟨s, hs, hsl, hst⟩ := (hbelow.and (hbefore.and self_mem_nhdsWithin)).exists
    have h1 := hkey l hlL.le s (fun l' h => hsl l' h) fun l' h =>
      lt_of_lt_of_le (hst : s < t i₀) (hτt ▸ hτ.monotone (show i₀ ≤ l' from h))
    have htake : L.take l = ρs.take l :=
      hL ▸ List.take_left' (List.length_take_of_le (by omega))
    rw [htake, hs, himage Prod.fst] at h1
    exact h1.symm
  have hd' : Disjoint A (range fun q : S.level => Z.matching (p q)) := himage Prod.fst ▸ hdbelow
  have hd'' : Disjoint A (range fun q : S.level => Z.matching (r q)) := himage Prod.snd ▸ hdabove
  obtain ⟨hm', hmA⟩ := matching_middle (p := fun q : S.level => p q) (m := fun q : S.level => m q)
    Z.matching (ρ := ρ) (fun e => (hlower e).trans
      ⟨fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩, fun ⟨⟨q, hq⟩, h⟩ => ⟨q, hq, h⟩⟩) hρ₂
    (fun c hc' h => hρfree c hc' h) hp'.injective hO hd'
  have : Fintype S.level :=
    ((hc.punctures.1.subset subset_union_right).subset fun q hq => hq.1).fintype
  -- the index forbids double crossings
  have hι : twiceIota (joinChordSets ρ σ) = twiceIota ρ + twiceIota σ + twiceLink ρ σ := by
    obtain ⟨hmult, hincj⟩ := mult_joinChordSets (hpt hρ₁) (hpt hρ₂) (hpt hσ₁) (hpt hσ₂)
      (hup _ (List.getElem_mem _)) (hup _ (List.getElem_mem _))
      ((card_joinChordSets_eq_iff (hpt hρ₁) (hpt hρ₂) (hpt hσ₁) (hpt hσ₂)).1 hcard)
    have hsplit : ρs = ρs.take l ++ ρ :: σ :: ρs.drop (l + 2) := by
      conv_lhs => rw [← List.take_append_drop l ρs, List.drop_eq_getElem_cons (by omega : l < _),
        List.drop_eq_getElem_cons hl]
    have hcol := ChordIota.twiceIotaSequence_collide (l := ρs.take l) (r := ρs.drop (l + 2))
      (fun e he => hup e (List.drop_subset _ _ he)) (hup _ (List.getElem_mem _))
      (hup _ (List.getElem_mem _)) hincj hmult
    rw [← hsplit, ← hL] at hcol
    have hlen : (L.length : ℚ) + 1 = ρs.length := by
      have : L.length + 1 = ρs.length := by simp [hL]; omega
      exact_mod_cast this
    have hq : (twiceIotaSequence L : ℚ) = twiceIotaSequence ρs := by
      simp only [embeddedIndex] at hindex
      linarith
    have hz : twiceIotaSequence L = twiceIotaSequence ρs := by exact_mod_cast hq
    linarith
  have huncr : ∀ q ∈ S.level, ∀ q' ∈ S.level, ¬ (p q < p q' ∧ m q' < m q ∧ r q < r q') :=
    fun q hq q' hq' => not_crossed_twice (p := fun q : S.level => p q)
      (m := fun q : S.level => m q) (r := fun q : S.level => r q)
      (fun a b e => hp'.injective (congrArg Z.matching e))
      (fun a b e => hm' (congrArg Z.matching e))
      (fun a b e => hr'.injective (congrArg Z.matching e))
      (fun q => (hends q q.2).2.2.1) (fun q => (hends q q.2).2.2.2.1)
      (fun e => (hlower e).trans
      ⟨fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩, fun ⟨⟨q, hq⟩, h⟩ => ⟨q, hq, h⟩⟩)
      (fun e => (hupper e).trans
      ⟨fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩, fun ⟨⟨q, hq⟩, h⟩ => ⟨q, hq, h⟩⟩)
      (fun e => by
        exact (hjoin e).trans ⟨fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, (hends q hq).2.2.2.2.1.ne, h⟩,
          fun ⟨⟨q, hq⟩, _, h⟩ => ⟨q, hq, h⟩⟩)
      hι ⟨q, hq⟩ ⟨q', hq'⟩
  refine ⟨S, p, m, r, ⟨fun q hq => ?_, fun q hq => ⟨(hends q hq).2.2.1, (hends q hq).2.2.2.1⟩,
    hlower, hupper, ⟨hp', fun q hq q' hq' e => congrArg Subtype.val
      (hm' (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩) e), hr'⟩, fun z hz hvz i hi q hq => ?_, huncr⟩, hray⟩
  · obtain ⟨hqE, hqi⟩ := (hlev' q).1 hq
    obtain ⟨-, -, -, -, -, h1, h0⟩ := hends q hq
    refine ⟨by rw [hangle ⟨q, hqE⟩ hqi]; simp [r, d, hqE], ?_, ?_⟩ <;> rw [hexps q hq]
    exacts [h1, h0]
  · have hiA : i ∈ A := ⟨z, hz, hvz, hi⟩
    exact ⟨fun e => disjoint_left.1 hd' hiA ⟨⟨q, hq⟩, e.symm⟩, fun e => hmA ⟨q, hq⟩ (e ▸ hiA),
      fun e => disjoint_left.1 hd'' hiA ⟨⟨q, hq⟩, e.symm⟩⟩

end BorderedFloer.Strips.East
