import Canon.CobordismProgram.Submanifolds.Proofs.LocalFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pullbacks of families along fibrewise local diffeomorphisms

A map smooth along fibres with bijective fibre derivatives pulls families back: the members are
the preimages, with the values carried by the inverse derivatives.  A family of local
diffeomorphisms gives in this way moves of members, continuous in the parameters.

## Main definitions

* `CobordismProgram.Submanifolds.pullValue`: the pulled back value.
* `CobordismProgram.Submanifolds.pullMember`: the member pulled back along one map on a set.

## Main results

* `CobordismProgram.Submanifolds.IsFamilyOn.preimage`: preimage under a transverse map, with
  values moved by given linear maps.
* `CobordismProgram.Submanifolds.IsFamilyOn.pullback`: pullback over open sets.
* `CobordismProgram.Submanifolds.IsFamily.pullback`: pullback to a family on an open set.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}

open Classical in
/-- The member pulled back along a map `g` on a set `U`, with values carried by the inverse
derivatives. -/
def pullMember (U : Set E) (g : E → E) (μ : Member D) : Member D := fun e ↦
  if e ∈ U then (μ (g e)).map (D.map (fderiv ℝ g e).inverse) else none

/-- The points of a pulled back member. -/
theorem carrier_pullMember (U : Set E) (g : E → E) (μ : Member D) :
    carrier (pullMember U g μ) = U ∩ g ⁻¹' carrier μ := by
  ext e
  by_cases he : e ∈ U <;> simp [carrier, pullMember, he]

variable {P P' : Type*}

/-- The value at `q` of a family pulled back along `g` over `f`. -/
def pullValue (g : E × P' → E) (f : P' → P) (v : P → Member D) (q : E × P') : Option D.Value :=
  (v (f q.2) (g q)).map (D.map (fibreDeriv g q).inverse)

/-- The value of a pulled back family in the open set. -/
theorem pullMember_of_mem {U : Set E} {g : E × P' → E} {f : P' → P} {v : P → Member D}
    {q : E × P'} (hq : q.1 ∈ U) :
    pullMember U (fun e ↦ g (e, q.2)) (v (f q.2)) q.1 = pullValue g f v q :=
  if_pos hq

variable [FiniteDimensional ℝ E]

/-- A bijective continuous linear map of `E` is invertible. -/
theorem exists_equiv_of_bijective {L : E →L[ℝ] E} (h : Function.Bijective L) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = L :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

variable [TopologicalSpace P] [TopologicalSpace P'] {d : ℕ} {v : P → Member D}
  {v' : P' → Member D} {g : E × P' → E} {f : P' → P}

/-- The preimage of a family over an open set under a map transverse to it, with values moved by
linear maps which carry each old tangent space isomorphically onto the new one, is a family. -/
theorem IsFamilyOn.preimage {W₀ : Set (E × P)} {W : Set (E × P')} {L : E × P' → E →L[ℝ] E}
    (hv : IsFamilyOn D d W₀ v) (hW₀ : IsOpen W₀) (hW : IsOpen W) (hf : Continuous f)
    (hg : IsSmoothAlongFibres g W) (hmaps : MapsTo (fun q ↦ (g q, f q.2)) W W₀)
    (htrans : ∀ q ∈ W, g q ∈ carrier (v (f q.2)) →
      (fibreDeriv g q).range ⊔ tangentSpan (carrier (v (f q.2))) (g q) = ⊤)
    (hL : ContinuousOn L {q | q ∈ W ∧ g q ∈ carrier (v (f q.2))})
    (hLmap : ∀ q ∈ W, g q ∈ carrier (v (f q.2)) →
      InjOn (L q) (tangentSpan (carrier (v (f q.2))) (g q)) ∧
        (tangentSpan (carrier (v (f q.2))) (g q)).map (L q).toLinearMap =
          (tangentSpan (carrier (v (f q.2))) (g q)).comap (fibreDeriv g q).toLinearMap)
    (hv' : ∀ q ∈ W, v' q.2 q.1 = (v (f q.2) (g q)).map (D.map (L q))) :
    IsFamilyOn D d W v' := by
  set S := familyGraph v ∩ W₀
  have hmem : ∀ q ∈ W, (q ∈ familyGraph v' ↔ (g q, f q.2) ∈ S) := fun q hq ↦ by
    refine ⟨fun h ↦ ⟨?_, hmaps hq⟩, fun h ↦ ?_⟩
    · simpa [familyGraph, carrier, hv' q hq] using h
    · simpa [S, familyGraph, carrier, hv' q hq, hmaps hq] using h
  have hslice : ∀ q ∈ W, tangentSpan {x | (x, f q.2) ∈ S} (g q) =
      tangentSpan (carrier (v (f q.2))) (g q) := fun q hq ↦
    congrArg (Submodule.span ℝ) (tangentConeAt_inter_nhds
      ((hW₀.preimage (Continuous.prodMk_left (f q.2))).mem_nhds (hmaps hq)))
  obtain ⟨hS', hT⟩ := hv.isSubmanifold.preimage_transverse (Ψ := g) (d' := d) hf hW hg rfl
    fun q hq h ↦ by
      refine Eq.trans ?_ (htrans q hq h.1)
      exact congrArg ((fibreDeriv g q).range ⊔ ·) (hslice q hq)
  have heq : familyGraph v' ∩ W = W ∩ (fun q ↦ (g q, f q.2)) ⁻¹' S := by
    ext q
    exact ⟨fun h ↦ ⟨h.2, (hmem q h.2).1 h.1⟩, fun h ↦ ⟨(hmem q h.1).2 h.2, h.1⟩⟩
  have hcont : ContinuousOn (fun q ↦ (g q, f q.2)) W :=
    hg.continuousOn.prodMk (hf.comp continuous_snd).continuousOn
  let p₀ : ↥(familyGraph v' ∩ W) → ↥S := fun p ↦ ⟨(g p.1, f p.1.2), (hmem p.1 p.2.2).1 p.2.1⟩
  have hval : ∀ p : ↥(familyGraph v' ∩ W), fieldValue v' ⟨p.1, p.2.1⟩ =
      D.map (L p.1) (fieldValue v ⟨(p₀ p).1, (p₀ p).2.1⟩) := fun p ↦ by
    refine Option.some_injective _ ((some_fieldValue v' ⟨p.1, p.2.1⟩).trans ?_)
    rw [hv' p.1 p.2.2]
    change (v (p₀ p).1.2 (p₀ p).1.1).map _ = _
    rw [← some_fieldValue v ⟨(p₀ p).1, (p₀ p).2.1⟩]
    rfl
  refine ⟨heq ▸ hS', fun p hp hpW ↦ (hmem p hpW).2 ⟨?_, hmaps hpW⟩, ?_, fun p hpW ↦ ?_⟩
  · refine hv.isClosed _ ?_ (hmaps hpW)
    exact ((hcont.continuousAt (hW.mem_nhds hpW)).continuousWithinAt).mem_closure hp
      fun q hq ↦ (hmem q hq.2).1 hq.1
  · refine Continuous.congr ?_ fun p ↦ (hval p).symm
    have h₁ : Continuous fun p : ↥(familyGraph v' ∩ W) ↦ L p.1 :=
      hL.comp_continuous continuous_subtype_val
        fun p ↦ ⟨p.2.2, ((hmem p.1 p.2.2).1 p.2.1).1⟩
    have h₂ : Continuous p₀ := Continuous.subtype_mk
      (hcont.comp_continuous continuous_subtype_val fun p : ↥(familyGraph v' ∩ W) ↦ p.2.2) _
    exact D.continuous_map.comp (h₁.prodMk (hv.continuous_value.comp h₂))
  · have hgp : g p.1 ∈ carrier (v (f p.1.2)) := ((hmem p.1 hpW).1 p.2).1
    have h₁ : tangentSpan {x | (x, p.1.2) ∈ W ∩ (fun q ↦ (g q, f q.2)) ⁻¹' S} p.1.1 =
        tangentSpan (carrier (v' p.1.2)) p.1.1 := by
      rw [← heq]
      refine congrArg (Submodule.span ℝ) ?_
      exact tangentConeAt_inter_nhds ((hW.preimage (Continuous.prodMk_left p.1.2)).mem_nhds hpW)
    have hT' : tangentSpan {x | (x, p.1.2) ∈ W ∩ (fun q ↦ (g q, f q.2)) ⁻¹' S} p.1.1 =
        (tangentSpan {x | (x, f p.1.2) ∈ S} (g p.1)).comap (fibreDeriv g p.1).toLinearMap :=
      hT p.1 ⟨hpW, (hmem p.1 hpW).1 p.2⟩
    rw [h₁, hslice p.1 hpW, ← (hLmap p.1 hpW hgp).2] at hT'
    rw [hval ⟨p.1, p.2, hpW⟩, hT']
    exact D.isAdmissible_map (hv.isAdmissible ⟨(g p.1, f p.1.2), hgp⟩ (hmaps hpW))
      (hLmap p.1 hpW hgp).1

/-- Families over open sets pull back along fibrewise local diffeomorphisms. -/
theorem IsFamilyOn.pullback {W₀ : Set (E × P)} {W : Set (E × P')} (hv : IsFamilyOn D d W₀ v)
    (hW₀ : IsOpen W₀) (hW : IsOpen W) (hf : Continuous f) (hg : IsSmoothAlongFibres g W)
    (hbij : ∀ q ∈ W, Function.Bijective (fibreDeriv g q))
    (hmaps : MapsTo (fun q ↦ (g q, f q.2)) W W₀)
    (hv' : ∀ q ∈ W, v' q.2 q.1 = pullValue g f v q) : IsFamilyOn D d W v' := by
  refine hv.preimage (L := fun q ↦ (fibreDeriv g q).inverse) hW₀ hW hf hg hmaps
    (fun q hq _ ↦ eq_top_iff.2 (le_sup_of_le_left fun x _ ↦ (hbij q hq).2 x))
    (fun q hq ↦ ?_) (fun q hq _ ↦ ?_) hv'
  · obtain ⟨e, he⟩ := exists_equiv_of_bijective (hbij q hq.1)
    have h₁ : ContinuousWithinAt (fibreDeriv g) {q | q ∈ W ∧ g q ∈ carrier (v (f q.2))} q :=
      (((hg.fibreDeriv hW).continuousOn).continuousAt (hW.mem_nhds hq.1)).continuousWithinAt
    refine ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse) ?_ h₁
    rw [← he]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  · obtain ⟨e, he⟩ := exists_equiv_of_bijective (hbij q hq)
    rw [← he, ContinuousLinearMap.inverse_equiv]
    refine ⟨e.symm.injective.injOn, ?_⟩
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap]
    exact ⟨fun ⟨y, hy, h⟩ ↦ by subst h; simpa using hy, fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩⟩

/-- Families pull back along fibrewise local diffeomorphisms of open sets. -/
theorem IsFamily.pullback {U U' : Set E} (hv : IsFamily D d U v) (hU : IsOpen U)
    (hU' : IsOpen U') (hf : Continuous f) (hg : IsSmoothAlongFibres g (U' ×ˢ univ))
    (hbij : ∀ q ∈ U' ×ˢ (univ : Set P'), Function.Bijective (fibreDeriv g q))
    (hmaps : ∀ e ∈ U', ∀ s, g (e, s) ∈ U) :
    IsFamily D d U' fun s ↦ pullMember U' (fun e ↦ g (e, s)) (v (f s)) := by
  refine IsFamily.of_isFamilyOn (fun s ↦ by rw [carrier_pullMember]; exact inter_subset_left)
    fun e he s ↦ ⟨U' ×ˢ univ, hU'.prod isOpen_univ, ⟨he, trivial⟩, ?_⟩
  exact (hv.isFamilyOn (W := U ×ˢ univ) (hU.prod isOpen_univ) subset_rfl).pullback
    (hU.prod isOpen_univ) (hU'.prod isOpen_univ) hf hg hbij
    (fun q hq ↦ ⟨hmaps q.1 hq.1 q.2, trivial⟩) fun q hq ↦ pullMember_of_mem hq.1

end CobordismProgram.Submanifolds
