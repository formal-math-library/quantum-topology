import Canon.CobordismGeneral.Generation.Proofs.Steps.Centred
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact

/-!
# The centre of a member, continuously in the parameter

The centres of a family form a compact set. So when each member has at most one centre and the
members next to one with a centre have centres too, either no member has one or each has exactly
one, continuously in the parameter.

## Main results

* `CobordismGeneral.Generation.isCompact_centres`.
* `CobordismGeneral.Generation.exists_centre_section`: the section of centres.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismGeneral.Generation

open CobordismLow

variable {n m : ℕ} {D : FieldType (n + 1)} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure D) m k a}

/-- The centres of a family form a compact set. -/
theorem isCompact_centres (σ : StructuredFamily (fieldStructure D) m k a) :
    IsCompact {q : Point (n + 1) a.len | IsCentre σ q.1 q.2} :=
  DimensionTwo.isCompact_criticalPoints σ.family (i₀ := Fin.last n) Fin.le_last

/-- **The section of centres.** When each member has at most one centre and next to a member with
a centre the members have centres, a family with a centre has exactly one in each member,
continuously in the parameter. -/
theorem exists_centre_section
    (huniq : ∀ e e' s, IsCentre σ e s → IsCentre σ e' s → e = e')
    (hnear : ∀ e s, IsCentre σ e s → ∀ᶠ s' in 𝓝 s, ∃ e', IsCentre σ e' s')
    {e₀ : Ambient (n + 1)} {s₀ : Canon.TopologicalSimplex a.len} (h₀ : IsCentre σ e₀ s₀) :
    ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1), Continuous c ∧
      ∀ q : Point (n + 1) a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2 := by
  have hC := isCompact_centres σ
  have hclopen : IsClopen (Prod.snd '' {q : Point (n + 1) a.len | IsCentre σ q.1 q.2}) := by
    refine ⟨(hC.image continuous_snd).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    filter_upwards [hnear q.1 q.2 hq] with s ⟨e, he⟩
    exact ⟨(e, s), he, rfl⟩
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have huniv := hclopen.eq_univ ⟨s₀, (e₀, s₀), h₀, rfl⟩
  have hex : ∀ s, ∃ e, IsCentre σ e s := fun s ↦ by
    obtain ⟨q, hq, rfl⟩ := huniv.symm ▸ mem_univ s
    exact ⟨q.1, hq⟩
  choose c hc using hex
  refine ⟨c, continuous_iff_isClosed.2 fun A hA ↦ ?_,
    fun q ↦ ⟨fun hq ↦ huniq _ _ _ hq (hc q.2), fun hq ↦ hq ▸ hc q.2⟩⟩
  have he : c ⁻¹' A =
      Prod.snd '' ({q : Point (n + 1) a.len | IsCentre σ q.1 q.2} ∩ Prod.fst ⁻¹' A) := by
    ext s
    refine ⟨fun hs ↦ ⟨(c s, s), ⟨hc s, hs⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨hq, hqA⟩, rfl⟩
    exact (huniq _ _ _ hq (hc q.2) ▸ hqA : c q.2 ∈ A)
  rw [he]
  exact ((hC.inter_right (hA.preimage continuous_fst)).image continuous_snd).isClosed

end CobordismGeneral.Generation
