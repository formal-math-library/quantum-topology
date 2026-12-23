/-
Intersections of punctured surfaces near their ends.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.EmbeddedContact.EndEstimate

/-!
# Punctured surfaces near their ends

Two punctured surfaces in the symplectisation whose ends lie at closed orbits meet in a compact set
only, as soon as the orbits have been moved off each other.

## Main definitions

* `EmbeddedContact.Parametrisation.surface`: the punctured surface as an open subset.

## Main results

* `EmbeddedContact.Parametrisation.isProperMap_restrict`: punctured surfaces are proper.
* `EmbeddedContact.Parametrisation.exists_isCompact_meeting`: moved surfaces with disjoint moved
  orbits meet in a compact set.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The image of a closed Reeb orbit is compact. -/
theorem isCompact_range_of_isReebOrbit {γ : ℝ → M} {T : ℝ} (h : Manifold3.IsReebOrbit α γ T) :
    IsCompact (range γ) := by
  rw [← h.2.2.1.image_uIcc h.1.ne' 0]
  exact isCompact_uIcc.image h.2.1.1.continuous

namespace Parametrisation

variable {v : Parametrisation M} {p : v.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}

/-- The orbit of an end is compact. -/
theorem IsEnd.isCompact (h : v.IsEnd α p σ C m) : IsCompact C := by
  obtain ⟨-, γ, T, c, hγ, rfl, -⟩ := h
  exact isCompact_range_of_isReebOrbit hγ

/-- Near an end a curve is near the orbit. -/
theorem IsEnd.eventually_mem [T2Space M] (h : v.IsEnd α p σ C m) {O : Set M} (hO : IsOpen O)
    (hCO : C ⊆ O) : ∀ᶠ z in 𝓝 p, z ≠ p → (v.map z).2 ∈ O := by
  have hC := h.isCompact.isClosed
  obtain ⟨-, γ, T, c, -, rfl, -, hW⟩ := h
  refine eventually_of_endPoint σ ((hW (Prod.fst ⁻¹' O ∪ Prod.snd ⁻¹' (range γ)ᶜ) ?_).mono
    fun r hr t => (hr t).resolve_right fun h => h (mem_range_self _))
  refine ((hO.preimage continuous_fst).union (hC.isOpen_compl.preimage
    continuous_snd)).mem_nhdsSet.2 fun q (hq : q.1 = q.2) => ?_
  by_cases hx : q.2 ∈ range γ
  · exact Or.inl (hq ▸ hCO hx : q.1 ∈ O)
  · exact Or.inr hx

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The punctured surface is open in the closed one. -/
theorem isOpen_compl_punctures [T1Space v.Domain] : IsOpen v.interior :=
  v.punctures.finite_toSet.isClosed.isOpen_compl

/-- The punctured surface as an open subset of the closed one. -/
def surface (v : Parametrisation M) [T1Space v.Domain] : TopologicalSpace.Opens v.Domain :=
  ⟨v.interior, v.isOpen_compl_punctures⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A set of points of the punctured surface whose closure contains no puncture is contained in a
compact set. -/
theorem exists_isCompact_of_eventually {u v : Parametrisation M} [CompactSpace u.Domain]
    [T2Space u.Domain] [CompactSpace v.Domain] [T2Space v.Domain] {P : u.Domain → v.Domain → Prop}
    (h : ∀ a b, a ∉ u.interior ∨ b ∉ v.interior →
      ∀ᶠ q in 𝓝 (a, b), q.1 ∈ u.interior → q.2 ∈ v.interior → ¬ P q.1 q.2) :
    ∃ K : Set (u.surface × v.surface), IsCompact K ∧
      ∀ (a : u.surface) (b : v.surface), P a b → (a, b) ∈ K := by
  let Z : Set (u.Domain × v.Domain) := {q | q.1 ∈ u.interior ∧ q.2 ∈ v.interior ∧ P q.1 q.2}
  have hZ : closure Z ⊆ range (Prod.map Subtype.val Subtype.val :
      u.surface × v.surface → u.Domain × v.Domain) := by
    rintro ⟨a, b⟩ hab
    have h' : a ∈ u.interior ∧ b ∈ v.interior := by
      by_contra hn
      obtain ⟨q, hq, hqZ⟩ := mem_closure_iff_frequently.1 hab |>.and_eventually
        (h a b (not_and_or.1 hn)) |>.exists
      exact hqZ hq.1 hq.2.1 hq.2.2
    exact ⟨(⟨a, h'.1⟩, ⟨b, h'.2⟩), rfl⟩
  exact ⟨_, (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
    ).isCompact_preimage' isClosed_closure.isCompact hZ, fun a b hP =>
      subset_closure ⟨a.2, b.2, hP⟩⟩

/-- At an end the height leaves every bounded set. -/
theorem IsEnd.eventually_abs (h : v.IsEnd α p σ C m) (R : ℝ) :
    ∀ᶠ z in 𝓝 p, z ≠ p → R < |(v.map z).1| := by
  filter_upwards [h.eventually_height R] with z hz hzp
  refine (hz hzp).trans_le ((le_abs_self _).trans_eq ?_)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The punctured surface is mapped properly to the symplectisation. -/
theorem isProperMap_restrict [T2Space M] [CompactSpace M] {u : Parametrisation M}
    [CompactSpace u.Domain] [T2Space u.Domain] (hu : ContinuousOn u.map u.interior)
    (hue : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m) :
    IsProperMap fun z : u.surface => u.map z := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hu.comp_continuous continuous_subtype_val
    fun z => z.2, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  have hZ : IsClosed {z | z ∈ u.interior ∧ u.map z ∈ K} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    by_cases hzi : z ∈ u.interior
    · filter_upwards [(hu.continuousAt (isOpen_compl_punctures.mem_nhds hzi)).preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hz ⟨hzi, h⟩)] with w hw hwK using hw hwK.2
    · obtain ⟨σ, C, m, h⟩ := hue z (not_not.1 hzi)
      filter_upwards [h.eventually_abs R] with w hw hwK
      exact absurd (hR _ ⟨_, hwK.2, rfl⟩) (not_le.2 (hw fun e => hzi (e ▸ hwK.1)))
  have h := Topology.IsInducing.subtypeVal.isCompact_preimage' (f := (Subtype.val : u.surface → _))
    hZ.isCompact fun z hz => ⟨⟨z, hz.1⟩, rfl⟩
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨z.2, hz⟩, fun hz => hz.2⟩

/-- **Intersections stay away from the ends**: two surfaces whose components in the manifold are
moved by homotopies meet in a compact set only, if the moved orbits at their ends are disjoint. -/
theorem exists_isCompact_meeting [T2Space M] {u v : Parametrisation M} [CompactSpace u.Domain]
    [T2Space u.Domain] [CompactSpace v.Domain] [T2Space v.Domain]
    (hu : ContinuousOn u.map u.interior) (hv : ContinuousOn v.map v.interior)
    (hue : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m)
    (hve : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m)
    {f g : ℝ × M → M} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ p ∈ u.punctures, ∀ q ∈ v.punctures, ∀ σ C m σ' C' m', u.IsEnd α p σ C m →
      v.IsEnd α q σ' C' m' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, ∀ y ∈ C', f (s, x) ≠ g (s, y)) :
    ∃ K : Set (u.surface × v.surface), IsCompact K ∧ ∀ (a : u.surface) (b : v.surface),
      (∃ s ∈ Icc (0 : ℝ) 1, (u.map a).1 = (v.map b).1 ∧ f (s, (u.map a).2) = g (s, (v.map b).2)) →
        (a, b) ∈ K := by
  have hbd : ∀ {w : Parametrisation M} [T1Space w.Domain], ContinuousOn w.map w.interior →
      ∀ a ∈ w.interior, ∀ᶠ z in 𝓝 a, |(w.map z).1| < |(w.map a).1| + 1 := fun hw a ha =>
    (continuous_fst.continuousAt.comp (hw.continuousAt
      (isOpen_compl_punctures.mem_nhds ha))).abs.eventually_lt continuousAt_const (by simp)
  have hne : ∀ {w : Parametrisation M} {z p : w.Domain}, z ∈ w.interior → p ∉ w.interior → z ≠ p :=
    fun hz hp e => hp (e ▸ hz)
  refine exists_isCompact_of_eventually (P := fun a b => ∃ s ∈ Icc (0 : ℝ) 1,
    (u.map a).1 = (v.map b).1 ∧ f (s, (u.map a).2) = g (s, (v.map b).2)) fun a b hab => ?_
  by_cases ha : a ∈ u.interior
  · have hb := hab.resolve_left (not_not_intro ha)
    obtain ⟨σ, C, m, h⟩ := hve b (not_not.1 hb)
    filter_upwards [(hbd hu a ha).prod_nhds (h.eventually_abs _)] with q hq hq1 hq2 hP
    obtain ⟨s, -, he, -⟩ := hP
    exact lt_asymm hq.1 (he ▸ hq.2 (hne hq2 hb))
  obtain ⟨σ, C, m, h⟩ := hue a (not_not.1 ha)
  by_cases hb : b ∈ v.interior
  · filter_upwards [(h.eventually_abs _).prod_nhds (hbd hv b hb)] with q hq hq1 hq2 hP
    obtain ⟨s, -, he, -⟩ := hP
    exact lt_asymm hq.2 (he ▸ hq.1 (hne hq1 ha))
  obtain ⟨σ', C', m', h'⟩ := hve b (not_not.1 hb)
  have hopen : IsOpen {q : ℝ × M × M | f (q.1, q.2.1) ≠ g (q.1, q.2.2)} :=
    isOpen_ne_fun (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨I, W, -, hW, hI, hCW, hIW⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (h.isCompact.prod h'.isCompact) hopen fun q hq =>
      hfg a (not_not.1 ha) b (not_not.1 hb) σ C m σ' C' m' h h' _ hq.1 _ hq.2.1 _ hq.2.2
  obtain ⟨O, O', hO, hO', hCO, hCO', hOW⟩ := generalized_tube_lemma h.isCompact h'.isCompact hW hCW
  filter_upwards [(h.eventually_mem hO hCO).prod_nhds (h'.eventually_mem hO' hCO')]
    with q hq hq1 hq2 hP
  obtain ⟨s, hs, -, he⟩ := hP
  exact hIW (show (s, (u.map q.1).2, (v.map q.2).2) ∈ I ×ˢ W from
    ⟨hI hs, hOW ⟨hq.1 (hne hq1 ha), hq.2 (hne hq2 hb)⟩⟩) he

end Parametrisation

end EmbeddedContact
