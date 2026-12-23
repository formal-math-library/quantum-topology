/-
The sets of chords of a simple curve are read from its punctures height by height.
-/
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets

/-!
# Chords at a height

A puncture at east infinity has only one chord, so the set of chords at a height is the set of the
chords of the punctures there, different ones for different punctures.  Two sheets over a half
disc are equal as soon as they meet.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.eq_of_hasChord`: one chord at a puncture.
* `BorderedFloer.Strips.IsSimpleCurve.exists_chords_iff`: the chords at each height.
* `BorderedFloer.Strips.East.IsSheet.eqOn`: sheets that meet are equal.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **One chord at a puncture.**  Both choices of the angle lie within one turn. -/
theorem IsSimpleCurve.eq_of_hasChord (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X}
    {c c' : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u q c) (hc' : H.HasChord u q c') :
    c = c' := by
  have := h.source.2
  have key : ∀ {d d' : Fin (4 * k) × Fin (4 * k)}, H.HasChord u q d → H.HasChord u q d' →
      H.angle d.1 ≤ H.angle d'.1 ∧ H.angle d'.2 ≤ H.angle d.2 := by
    intro d d' hd hd'
    obtain ⟨-, U, hU, θ, -, hθ, hval⟩ := hd
    obtain ⟨-, U', hU', θ', -, hθ', -⟩ := hd'
    have hN : U' ∩ (E \ {q})ᶜ ∈ 𝓝 q := inter_mem hU'
      (((h.punctures.1.subset subset_union_right).subset
        sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun hh => hh.2 rfl)
    have hmem : ∀ a, a = d.1 ∨ a = d.2 → H.angle a ∈ Icc (H.angle d'.2) (H.angle d'.1) :=
      fun a ha => by
      obtain ⟨r, ⟨⟨⟨⟨hrU', hrE⟩, hrU⟩, -⟩, hrq⟩, hra⟩ := hval _ hN a ha
      obtain ⟨hsrc, hp, -⟩ := hθ r ⟨hrU, hrq⟩
      obtain ⟨-, hp', hI'⟩ := hθ' r ⟨hrU', hrq⟩
      have hne : H.endChart (u r) ≠ 0 := fun e => hrE ⟨(h.eq_puncture_iff r).1
        (H.endChart.injOn hsrc H.endChart_spec.1 (e.trans H.endChart_spec.2.1.symm)), hrq⟩
      have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))
        (hp'.symm.trans hp)
      rw [hra] at he
      rwa [EastInfinity.eq_angle_of_exp_eq ⟨(H.angle_spec.2 _).1.trans_le hI'.1,
        hI'.2.trans (H.angle_spec.2 _).2.le⟩ he] at hI'
    exact ⟨(hmem _ (.inl rfl)).2, (hmem _ (.inr rfl)).1⟩
  obtain ⟨h1, h2⟩ := key hc hc'
  obtain ⟨h3, h4⟩ := key hc' hc
  exact Prod.ext (H.angle_spec.1.injective (le_antisymm h1 h3))
    (H.angle_spec.1.injective (le_antisymm h4 h2))

/-- **The chords at each height.** -/
theorem IsSimpleCurve.exists_chords_iff (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    ∃ t : Fin ρs.length → ℝ, StrictMono t ∧ (∀ q ∈ E, ∃ l, v q = 1 + t l * Complex.I) ∧
      (∀ (l : Fin ρs.length) c, c ∈ ρs[(l : ℕ)] ↔ ∃ q ∈ E, v q = 1 + t l * Complex.I ∧
        H.HasChord u q c) ∧
      ∀ q ∈ E, ∀ q' ∈ E, v q = v q' → ∀ c, H.HasChord u q c → H.HasChord u q' c → q = q' := by
  obtain ⟨t, lab, ht, hlab, hv⟩ := h.chords
  have hheight : ∀ (q : E) (l : Fin ρs.length), v q = 1 + t l * Complex.I → (lab q).1 = l :=
    fun q l he => ht.injective (by simpa using congrArg Complex.im ((hv q).1.symm.trans he))
  refine ⟨t, ht, fun q hq => ⟨_, (hv ⟨q, hq⟩).1⟩, fun l c => ⟨fun hcl => ?_, ?_⟩, ?_⟩
  · obtain ⟨q, -, hq⟩ := hlab.surjOn (show (l, c) ∈ {l | l.2 ∈ ρs[(l.1 : ℕ)]} from hcl)
    refine ⟨q, q.2, ?_, ?_⟩
    · rw [(hv q).1, hq]
    · have := (hv q).2
      rwa [hq] at this
  · rintro ⟨q, hq, hqv, hqc⟩
    have hl : lab ⟨q, hq⟩ = (l, c) :=
      Prod.ext (hheight ⟨q, hq⟩ l hqv) (h.eq_of_hasChord (hv ⟨q, hq⟩).2 hqc)
    have := hlab.mapsTo (mem_univ ⟨q, hq⟩)
    rw [hl] at this
    exact this
  · intro q hq q' hq' hvv c hc hc'
    refine congrArg Subtype.val (hlab.injOn (mem_univ ⟨q, hq⟩) (mem_univ ⟨q', hq'⟩)
      (Prod.ext ?_ ?_))
    · exact hheight _ _ (hvv.trans (hv ⟨q', hq'⟩).1)
    · exact (h.eq_of_hasChord (hv ⟨q, hq⟩).2 hc).trans
        (h.eq_of_hasChord (hv ⟨q', hq'⟩).2 hc').symm

namespace East.IsSheet

variable {t R : ℝ} {σ σ' : ℂ → X}

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **Sheets that meet are equal.** -/
theorem eqOn [T2Space X] (hσ : IsSheet Pm Pp v t R σ) (hσ' : IsSheet Pm Pp v t R σ') {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) (he : σ a = σ' a) :
    EqOn σ σ' (ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}) := by
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  have : PreconnectedSpace D := Subtype.preconnectedSpace
    ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)).isPreconnected
  have hset : IsClopen {ζ : D | σ ζ = σ' ζ} := by
    refine ⟨isClosed_eq hσ.continuousOn.domRestrict hσ'.continuousOn.domRestrict,
      isOpen_iff_mem_nhds.2 fun ζ hζ => ?_⟩
    have ht : Tendsto (fun ζ' : D => σ' ζ') (𝓝 ζ) (𝓝 (σ ζ)) :=
      (show σ ζ = σ' ζ from hζ) ▸ hσ'.continuousOn.domRestrict.tendsto ζ
    filter_upwards [ht.eventually (hσ.isolated ζ ζ.2)] with ζ' hζ'
    exact hζ' ζ' ζ'.2 (hσ'.lifts ζ' ζ'.2).2
  intro ζ hζ
  exact (hset.eq_univ ⟨⟨a, ha⟩, he⟩).ge (mem_univ (⟨ζ, hζ⟩ : D))

end East.IsSheet

end BorderedFloer.Strips

end
