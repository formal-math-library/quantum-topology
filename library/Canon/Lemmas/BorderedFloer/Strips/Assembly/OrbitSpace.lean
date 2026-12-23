/-
The space of curves up to translation as an orbit space of tautological maps.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.DomainCorners
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Orbits
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological

/-!
# Curves up to translation

The tautological maps of the embedded curves of a class are preserved by the translations of the
strip, and their orbits are the points of the moduli space of the class.  Where the index is not
zero none of them is constant, so the orbit space is Hausdorff, and it is second countable.

## Main results

* `BorderedFloer.Strips.translate_mem_tautMaps`: translations act.
* `BorderedFloer.Strips.orbitEquiv`: the orbits are the points of the moduli space.
* `BorderedFloer.Strips.exists_translate_eq_of_translates_eq`: maps of one point are translates.
* `BorderedFloer.Strips.exists_ne_of_mem_tautMaps`: no map is constant.
* `BorderedFloer.Strips.t2Space_orbits`, `BorderedFloer.Strips.secondCountableTopology_orbits`.
-/

open scoped Manifold ContDiff Topology
open Set Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- The tautological maps of the embedded curves of a class. -/
def tautMaps (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
  {w | ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
    (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n ∧ IsTautological H Pm Pp u v w}

/-- The value of a translate on the strip. -/
theorem stripForm_translate_eq (τ : ℝ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    stripForm (translate τ w) (s, t) = stripForm w (s, t + τ) := by
  rw [← GLUB.apply_stripPointIn (translate τ w) ⟨s, hs⟩ t,
    GLUB.translate_stripPointIn, GLUB.apply_stripPointIn]

/-- The graph of a translate. -/
theorem graph_translate (τ : ℝ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    graph H (translate τ w) = H.translatePoint (-τ) '' graph H w := by
  ext ⟨a, c⟩
  constructor
  · rintro ⟨hc, hne, ha⟩
    refine ⟨(a, c + τ * Complex.I), ⟨by simpa using hc, hne, ?_⟩, ?_⟩
    · rw [stripForm_translate_eq τ w hc] at ha
      simpa using ha
    · simp [translatePoint]
  · rintro ⟨⟨a', c'⟩, ⟨hc, hne, ha⟩, he⟩
    simp only [translatePoint, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hre : (c' + ((-τ : ℝ) : ℂ) * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hc
    refine ⟨hre, hne, ?_⟩
    rw [stripForm_translate_eq τ w hre]
    simpa using ha

variable {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- The tautological map of a translated curve is the translated map. -/
theorem isTautological_translate {X : Type} {Pm Pp : Set X} {u : X → H.Surface} {v : X → ℂ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (r : ℝ) :
    IsTautological H Pm Pp u (fun q => v q + r * Complex.I) (translate (-r) w) := by
  obtain ⟨B, hB, hBw⟩ := hw
  refine ⟨(fun p : ℝ × ℝ => (p.1, p.2 + r)) '' B, hB.image _, fun p hp hp1 => ?_⟩
  obtain ⟨s, hs, he⟩ := hBw (p.1, p.2 - r) (fun h => hp ⟨_, h, by simp⟩) hp1
  refine ⟨s, fun q => (hs q).trans (and_congr_right' ?_), ?_⟩
  · push_cast
    constructor <;> intro h
    · rw [h]; ring
    · linear_combination h
  · rw [show p = (p.1, p.2) from rfl, stripForm_translate_eq _ _ (Ioo_subset_Icc_self hp1), ← he]
    ring_nf

/-- **Translations act on the tautological maps.** -/
theorem translate_mem_tautMaps (τ : ℝ) :
    ∀ w ∈ tautMaps H J x y n ρs, translate τ w ∈ tautMaps H J x y n ρs := by
  rintro w ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩
  refine ⟨X, _, _, Pm, Pp, E, u, _, hc.translate (-τ), hn, ?_⟩
  simpa using isTautological_translate hw (-τ)

/-- The graph of a tautological map is a curve of the class. -/
theorem graph_mem_curves {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : w ∈ tautMaps H J x y n ρs) : graph H w ∈ H.curves J x y n ρs := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩ := h
  exact ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, graph_eq_image hc hw⟩

/-- A tautological map is determined by its graph. -/
theorem injOn_graph : InjOn (graph H) (tautMaps H J x y n ρs) := by
  rintro w ⟨X, _, _, Pm, Pp, E, u, v, hc, -, hw⟩ w' ⟨X', _, _, Pm', Pp', E', u', v', hc', -, hw'⟩
    he
  rw [graph_eq_image hc hw, graph_eq_image hc' hw'] at he
  exact (eq_iff_image_eq hc hc' hw hw').2 he

/-- Every curve of the class is the graph of a tautological map. -/
theorem exists_graph_eq {C : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x y n ρs) :
    ∃ w ∈ tautMaps H J x y n ρs, graph H w = C := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, rfl⟩ := hC
  obtain ⟨w, hw, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  exact ⟨w, ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩, graph_eq_image hc hw⟩

/-- The translates of the graph of a translate. -/
theorem translates_graph_translate (τ : ℝ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    H.translates (graph H (translate τ w)) = H.translates (graph H w) := by
  have key : ∀ r, H.translatePoint r '' (H.translatePoint (-τ) '' graph H w) =
      H.translatePoint (-τ + r) '' graph H w := fun r => by
    rw [image_image]
    exact image_congr fun a _ => translatePoint_add r (-τ) a
  show range (fun r => H.translatePoint r '' graph H (translate τ w)) =
    range fun r => H.translatePoint r '' graph H w
  simp only [graph_translate, key]
  exact (Equiv.addLeft (-τ)).surjective.range_comp fun r => H.translatePoint r '' graph H w

/-- Tautological maps of one point are translates, whatever their classes. -/
theorem exists_translate_eq_of_translates_eq {x' y' : H.Generator} {n' : H.Surface → ℤ}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {v v' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv : v ∈ tautMaps H J x y n ρs) (hv' : v' ∈ tautMaps H J x' y' n' ρs')
    (he : H.translates (graph H v) = H.translates (graph H v')) :
    ∃ τ, translate τ v = v' := by
  obtain ⟨r, hr⟩ : graph H v' ∈ H.translates (graph H v) := he ▸ ⟨0, by simp⟩
  obtain ⟨X, _, _, Pm, Pp, E, u, w, hc, -, hw⟩ := translate_mem_tautMaps (-r) _ hv
  obtain ⟨X', _, _, Pm', Pp', E', u', w', hc', -, hw'⟩ := hv'
  refine ⟨-r, (eq_iff_image_eq hc hc' hw hw').2 ?_⟩
  rw [← graph_eq_image hc hw, ← graph_eq_image hc' hw', graph_translate, neg_neg]
  exact hr

variable (H J x y n ρs) in
/-- The point of the moduli space given by an orbit of tautological maps. -/
def orbitMap : Orbits.Space (tautMaps H J x y n ρs) → H.imageModuliSpace J x y n ρs :=
  Quotient.lift (fun w => ⟨H.translates (graph H w.1), _, graph_mem_curves w.2, rfl⟩)
    fun w w' h => by
      obtain ⟨τ, hτ⟩ := h
      exact Subtype.ext (hτ ▸ translates_graph_translate τ w.1).symm

variable (H J x y n ρs) in
/-- **The orbits of the tautological maps are the points of the moduli space.** -/
def orbitEquiv : Orbits.Space (tautMaps H J x y n ρs) ≃ H.imageModuliSpace J x y n ρs :=
  Equiv.ofBijective (orbitMap H J x y n ρs) <| by
    constructor
    · intro a b
      obtain ⟨w, rfl⟩ := Quotient.mk_surjective a
      obtain ⟨w', rfl⟩ := Quotient.mk_surjective b
      intro he
      have he' : H.translates (graph H w.1) = H.translates (graph H w'.1) := congrArg Subtype.val he
      obtain ⟨r, hr⟩ : graph H w'.1 ∈ H.translates (graph H w.1) := he' ▸ ⟨0, by simp⟩
      refine Orbits.mk_eq_mk_iff.2 ⟨-r, injOn_graph (translate_mem_tautMaps _ _ w.2) w'.2 ?_⟩
      rw [graph_translate, neg_neg]
      exact hr
    · rintro ⟨O, C, hC, rfl⟩
      obtain ⟨w, hw, rfl⟩ := exists_graph_eq hC
      exact ⟨Orbits.mk _ ⟨w, hw⟩, rfl⟩

/-- **No tautological map is constant** where the index is not zero. -/
theorem exists_ne_of_mem_tautMaps (hindex : H.embeddedIndex x y n ρs ≠ 0)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : w ∈ tautMaps H J x y n ρs) : ∃ z z', w z ≠ w z' := by
  by_contra! hconst
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, ⟨hreg, B, hB, hnB⟩, hw⟩ := h
  have hfix : translate (-1) w = w := ContinuousMap.ext fun z => hconst _ _
  have hinv := graph_translate (-1) w
  rw [hfix, neg_neg, graph_eq_image hc hw] at hinv
  obtain ⟨-, hu, -, hρ, -⟩ := hc.trivial_of_translate_eq one_ne_zero hinv.symm
  obtain rfl : ρs = [] := List.eq_nil_iff_forall_not_mem.2 fun ρ hρs =>
    Finset.not_nonempty_empty (hρ ρ hρs ▸ hc.nonempty_chords ρ hρs)
  refine hindex ((H.embeddedIndex_eq_of_eq_zero (fun a ha => ?_) x y []).trans (by
    simp [show twiceIotaSequence (n := 4 * k) [] = 0 from rfl]))
  obtain ⟨b, hb, hbB⟩ := DomainCorners.exists_mem_component ha hB
  have hb' : b ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hb
  rw [← hreg a ha b hb, hnB b fun e => e.elim hb' hbB]
  refine Int.ofNat_eq_zero.2 ?_
  rw [show u ⁻¹' {b} = ∅ from eq_empty_of_forall_notMem fun q hq =>
    hb' (.inl (x.2.1 (hu ⟨q, hq⟩)).1.1), ncard_empty]

/-- The symmetric product of the surface has a countable base. -/
theorem secondCountableTopology_symmetricProduct :
    SecondCountableTopology (SymmetricProductSpace H.Surface H.genus) :=
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  ChartedSpace.secondCountable_of_sigmaCompact (Fin H.genus → ℂ) _

/-- The orbit space is second countable. -/
theorem secondCountableTopology_orbits :
    SecondCountableTopology (Orbits.Space (tautMaps H J x y n ρs)) :=
  have := secondCountableTopology_symmetricProduct (H := H)
  Orbits.secondCountableTopology translate_mem_tautMaps

/-- **The orbit space is Hausdorff** where the index is not zero. -/
theorem t2Space_orbits (hindex : H.embeddedIndex x y n ρs ≠ 0) :
    T2Space (Orbits.Space (tautMaps H J x y n ρs)) :=
  Orbits.t2Space translate_mem_tautMaps fun _ h => exists_ne_of_mem_tautMaps hindex h

end BorderedFloer.Strips
