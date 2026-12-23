/-
The chords of a curve are known from its image.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Holomorphic
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.Strips.East.ChordsAtHeight
import Canon.Lemmas.BorderedFloer.Strips.Source.Transport

/-!
# The chords of a curve are known from its image

A curve with the same image has the same punctures at the same heights, each with one chord, so
the same list of sets of chords, and a point of a moduli space knows its chords.

## Main results

* `BorderedFloer.Strips.exists_homeomorph_chords`: curves with the same image.
* `BorderedFloer.Strips.chords_eq_of_image_eq`: the image of a curve knows the chords.
* `BorderedFloer.Strips.chords_eq_of_mem_moduliSpace`: so does a point of a moduli space.
* `BorderedFloer.Strips.ends_eq_of_mem_moduliSpace`: it knows its generators.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {u : X → H.Surface} {u' : X' → H.Surface} {v : X → ℂ} {v' : X' → ℂ}
  {J J' : H.StructureFamily} {x y x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {Pm' Pp' E' : Set X'}

/-- Curves with the same image differ by a homeomorphism of their sources, which respects the
punctures and the chords there. -/
theorem exists_homeomorph_chords (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v')
    (hC : (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (u' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ) :
    ∃ Φ : X ≃ₜ X', Φ '' Pm = Pm' ∧ Φ '' Pp = Pp' ∧ Φ '' E = E' ∧ (∀ q, u' (Φ q) = u q) ∧
      (∀ q ∉ Pm ∪ Pp, v' (Φ q) = v q) ∧ ∀ q c, H.HasChord u' (Φ q) c → H.HasChord u q c := by
  have := h.source.2
  have := h'.source.2
  obtain ⟨Φ, hm, hp, hE, hu, hv⟩ := h.exists_homeomorph_of_image_eq h' hC
  have hP : Φ '' (Pm ∪ Pp ∪ E) = Pm' ∪ Pp' ∪ E' := by rw [image_union, image_union, hm, hp, hE]
  have hi := h.mapsTo_interior h' hP hv
  have hP' : Φ.symm '' (Pm' ∪ Pp' ∪ E') = Pm ∪ Pp ∪ E := by
    rw [← hP, Φ.image_symm, Φ.preimage_image]
  have hv' : ∀ r ∉ Pm' ∪ Pp' ∪ E', v (Φ.symm r) = v' r := fun r hr => by
    have := hv (Φ.symm r) fun hq => hr (hP ▸ ⟨_, hq, Φ.apply_symm_apply r⟩)
    rwa [Φ.apply_symm_apply, eq_comm] at this
  have hi' := h'.mapsTo_interior h hP' hv'
  have hb : ∀ r, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X := fun r => by
    rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior, mem_compl_iff,
      mem_compl_iff, not_iff_not]
    exact ⟨fun hr => Φ.symm_apply_apply r ▸ hi' hr, fun hr => hi hr⟩
  refine ⟨Φ, hm, hp, hE, hu, fun q hq => ?_, fun q c hc =>
    HasChord.comp_openPartialHomeomorph Φ.toOpenPartialHomeomorph (fun r _ => hb r)
      (fun r _ => (hu r).symm) (mem_univ _) hc⟩
  by_cases hqE : q ∈ E
  · -- at a puncture at east infinity the heights are limits
    have hΦq : Φ q ∈ (Pm' ∪ Pp')ᶜ := fun hq' =>
      disjoint_left.1 h'.punctures.2.2.2 hq' (hE ▸ mem_image_of_mem Φ hqE)
    have hopen : IsOpen (Pm ∪ Pp)ᶜ :=
      (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
    have hopen' : IsOpen (Pm' ∪ Pp')ᶜ :=
      (h'.punctures.1.subset subset_union_left).isClosed.isOpen_compl
    have hc : ContinuousAt (v' ∘ Φ) q :=
      (h'.continuous.2.continuousAt (hopen'.mem_nhds hΦq)).comp Φ.continuous.continuousAt
    have hc' : ContinuousAt v q := h.continuous.2.continuousAt (hopen.mem_nhds hq)
    have : (𝓝[≠] q).NeBot := (Filter.frequently_true_iff_neBot _).1
      ((BorderedRiemannSurface.frequently_mem_interior q).mono fun _ _ => trivial)
    exact tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds)
      ((hc'.mono_left nhdsWithin_le_nhds).congr'
        ((TopologicalSpace.eventually_notMem_of_finite h.punctures.1 q).mono fun r hr =>
          (hv r hr).symm))
  · exact hv q fun e => e.elim hq hqE

/-- **The image of a curve knows the chords.** -/
theorem chords_eq_of_image_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x' y' ρs' Pm' Pp' E' u' v')
    (hC : (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (u' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ) : ρs = ρs' := by
  have := h.source.2
  obtain ⟨Φ, -, -, hE, -, hv, hchord⟩ := exists_homeomorph_chords h h' hC
  obtain ⟨t, lab, ht, hlab, hspec⟩ := h.chords
  obtain ⟨t', lab', ht', hlab', hspec'⟩ := h'.chords
  let Ψ : E → E' := fun q => ⟨Φ q, hE ▸ mem_image_of_mem Φ q.2⟩
  have hΨ : Function.Surjective Ψ := fun r => by
    obtain ⟨q, hq, e⟩ := (hE ▸ r.2 : (r : X') ∈ Φ '' E)
    exact ⟨⟨q, hq⟩, Subtype.ext e⟩
  have key : ∀ q : E, t' (lab' (Ψ q)).1 = t (lab q).1 ∧ (lab' (Ψ q)).2 = (lab q).2 := fun q => by
    obtain ⟨e₁, c₁⟩ := hspec q
    obtain ⟨e₂, c₂⟩ := hspec' (Ψ q)
    exact ⟨by simpa using congrArg Complex.im ((e₂.symm.trans (hv q fun hq =>
        disjoint_left.1 h.punctures.2.2.2 hq q.2)).trans e₁),
      (isSimpleCurve_of_isCurve h).eq_of_hasChord (hchord q _ c₂) c₁⟩
  have hr : ∀ {X : Type} {E : Set X} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
      {t : Fin ρs.length → ℝ} {lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))},
      (∀ ρ ∈ ρs, ρ.Nonempty) → BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} →
      range t = range fun q : E => t (lab q).1 := by
    intro X E ρs t lab hne hlab
    refine subset_antisymm ?_ (range_comp_subset_range (fun q => (lab q).1) t)
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := hne _ (List.getElem_mem i.2)
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i, c) ∈ _ from hc)
    exact ⟨q, congrArg t (congrArg Prod.fst hq)⟩
  have hrange : range t = range t' := by
    rw [hr h.nonempty_chords hlab, hr h'.nonempty_chords hlab', ← hΨ.range_comp]
    exact congrArg range (funext fun q => ((key q).1).symm)
  have hlen : ρs.length = ρs'.length := by
    have := congrArg Set.ncard hrange
    rwa [ncard_range_of_injective ht.injective, ncard_range_of_injective ht'.injective,
      Nat.card_fin, Nat.card_fin] at this
  have htt : t = t' ∘ Fin.cast hlen := by
    refine (StrictMono.range_inj ht (ht'.comp (Fin.cast_strictMono hlen))).1 ?_
    rw [show t' ∘ Fin.cast hlen = t' ∘ finCongr hlen from rfl,
      (finCongr hlen).surjective.range_comp,
      hrange]
  have hfst : ∀ q : E, (lab' (Ψ q)).1 = Fin.cast hlen (lab q).1 := fun q =>
    ht'.injective ((key q).1.trans (congrFun htt _))
  refine List.ext_getElem hlen fun i hi hi' => ?_
  ext c
  constructor
  · intro hc
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ _ from hc)
    have := hlab'.mapsTo (mem_univ (Ψ q))
    simpa [mem_ofPred_eq, hfst q, (key q).2, hq] using this
  · intro hc
    obtain ⟨r, -, hr⟩ := hlab'.surjOn (show ((⟨i, hi'⟩ : Fin ρs'.length), c) ∈ _ from hc)
    obtain ⟨q, rfl⟩ := hΨ r
    have := hlab.mapsTo (mem_univ q)
    have e₁ : ((lab q).1 : ℕ) = i := by
      simpa [hr] using (congrArg Fin.val (hfst q)).symm
    have e₂ : (lab q).2 = c := by rw [← (key q).2, hr]
    simpa [mem_ofPred_eq, e₁, e₂] using this

/-- **A point of a moduli space knows its chords.** -/
theorem chords_eq_of_mem_moduliSpace {n n' : H.Surface → ℤ} {O : Set (Set (H.Surface × ℂ))}
    (h : O ∈ H.imageModuliSpace J x y n ρs) (h' : O ∈ H.imageModuliSpace J' x' y' n' ρs') :
    ρs = ρs' := by
  obtain ⟨C, hC, rfl⟩ := h
  obtain ⟨C', hC', he⟩ := h'
  obtain ⟨r, hr⟩ : C' ∈ H.translates C := he ▸ ⟨0, by simp⟩
  have hC'' : C' ∈ H.curves J x y n ρs := hr ▸ (image_translate_mem_curves hC r :)
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, -, e⟩ := hC''
  obtain ⟨X', _, _, Pm', Pp', E', u', v', hc', -, e'⟩ := hC'
  exact chords_eq_of_image_eq hc hc' (e.symm.trans e')

/-- **A point of a moduli space knows its generators.** -/
theorem ends_eq_of_mem_moduliSpace {n n' : H.Surface → ℤ} {O : Set (Set (H.Surface × ℂ))}
    (h : O ∈ H.imageModuliSpace J x y n ρs) (h' : O ∈ H.imageModuliSpace J' x' y' n' ρs') :
    x = x' ∧ y = y' := by
  obtain ⟨C, hC, rfl⟩ := h
  obtain ⟨C', hC', he⟩ := h'
  obtain ⟨r, hr⟩ : C' ∈ H.translates C := he ▸ ⟨0, by simp⟩
  have hC'' : C' ∈ H.curves J x y n ρs := hr ▸ (image_translate_mem_curves hC r :)
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, -, e⟩ := hC''
  obtain ⟨X', _, _, Pm', Pp', E', u', v', hc', -, e'⟩ := hC'
  obtain ⟨Φ, hm, hp, -, hu, -⟩ := hc.exists_homeomorph_of_image_eq hc' (e.symm.trans e')
  have key : ∀ S : Set X, u' '' (Φ '' S) = u '' S := fun S => by
    rw [image_image]
    exact image_congr fun q _ => hu q
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [← hc.asymptotic.1.2, ← hc'.asymptotic.1.2, ← hm, key]
  · rw [← hc.asymptotic.2.2, ← hc'.asymptotic.2.2, ← hp, key]

end BorderedFloer.Strips
