/-
Lifts of paths in a collar to its universal cover.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Strip
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The universal cover of a collar

The strip over a collar is written in complex coordinates.  Paths in the closed collar lift to
the closed strip.

## Main definitions

* `Skein.MarkedBridge.collarStrip π`: the map `π` in complex coordinates.

## Main results

* `Skein.MarkedBridge.IsBoundaryStrip.exists_lift`: paths in the closed collar lift.
-/

noncomputable section

open Set Canon Topology
open scoped Manifold ContDiff unitInterval

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- The map `π` of a strip in complex coordinates. -/
def collarStrip (π : ℝ × ℝ → S.carrier) (z : ℂ) : S.carrier := π (z.re, z.im)

namespace IsBoundaryStrip

/-- The strip map is continuous on the strip. -/
lemma continuousOn_collarStrip (h : IsBoundaryStrip S π) :
    ContinuousOn (collarStrip π) {z | z.im ∈ Ico (0 : ℝ) 2} :=
  h.continuousOn.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn
    fun _ hz => ⟨trivial, hz⟩

/-- Two points of the strip lie over one point exactly when they differ by a whole number. -/
lemma collarStrip_eq_iff (h : IsBoundaryStrip S π) {z w : ℂ} (hz : z.im ∈ Ico (0 : ℝ) 2)
    (hw : w.im ∈ Ico (0 : ℝ) 2) :
    collarStrip π z = collarStrip π w ↔ ∃ n : ℤ, w = z + n := by
  rw [collarStrip, collarStrip, h.eq_iff _ ⟨trivial, hz⟩ _ ⟨trivial, hw⟩]
  constructor
  · rintro ⟨him, n, hre⟩
    exact ⟨n, Complex.ext (by simpa using hre) (by simpa using him.symm)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨by simp, n, by simp⟩

/-- Translation by a whole number does not change the point of the collar. -/
lemma collarStrip_add_int (h : IsBoundaryStrip S π) {z : ℂ} (hz : z.im ∈ Ico (0 : ℝ) 2) (n : ℤ) :
    collarStrip π (z + n) = collarStrip π z :=
  ((h.collarStrip_eq_iff hz (by simpa using hz)).2 ⟨n, rfl⟩).symm

/-- Images of relatively open subsets of the strip are open. -/
lemma isOpen_collarStrip_image (h : IsBoundaryStrip S π) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (collarStrip π '' (U ∩ {z | z.im ∈ Ico (0 : ℝ) 2})) := by
  have hc : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  convert h.isOpen_image _ (hU.preimage hc) using 1
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
    exact ⟨(z.re, z.im), ⟨hz, trivial, hzi⟩, rfl⟩
  · rintro ⟨p, ⟨hp, -, hpi⟩, rfl⟩
    exact ⟨⟨p.1, p.2⟩, ⟨hp, hpi⟩, rfl⟩

/-- A point of the strip lies over the boundary exactly when it is on the real line. -/
lemma collarStrip_mem_boundary_iff (h : IsBoundaryStrip S π) {z : ℂ}
    (hz : z.im ∈ Ico (0 : ℝ) 2) : collarStrip π z ∈ S.boundary ↔ z.im = 0 :=
  h.mem_boundary_iff _ ⟨trivial, hz⟩

/-- **Paths in the closed collar lift to the closed strip.** -/
theorem exists_lift (h : IsBoundaryStrip S π) {γ : ℝ → S.carrier}
    (hγ : ContinuousOn γ (Icc 0 1)) (hA : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedCollar π) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (L t).im ∈ Icc (0 : ℝ) 1 ∧ collarStrip π (L t) = γ t := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  -- the closed annulus maps onto the closed collar homeomorphically
  let G : AddCircle (1 : ℝ) × I → S.carrier := fun q =>
    π ((AddCircle.equivIco (1 : ℝ) 0 q.1 : ℝ), (q.2 : ℝ))
  have hq : ∀ (x : ℝ) (r : I), G ((x : AddCircle (1 : ℝ)), r) = π (x, r) := fun x r => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) : ℝ) = x + n :=
      ⟨-⌊x⌋, by
        rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract]
        push_cast
        ring⟩
    show π _ = _
    rw [hn]
    exact h.apply_add_int (p := (x, (r : ℝ))) ⟨trivial, r.2.1, r.2.2.trans_lt one_lt_two⟩ n
  have hGc : Continuous G := by
    rw [((QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap (IsOpenQuotientMap.id (X := I))).isQuotientMap
      |>.continuous_iff]
    have e : G ∘ Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id = fun p : ℝ × I => π (p.1, p.2) :=
      funext fun p => hq p.1 p.2
    show Continuous (G ∘ Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id)
    rw [e]
    exact h.continuousOn.comp_continuous (continuous_fst.prodMk (by fun_prop)) fun p =>
      ⟨trivial, p.2.2.1, p.2.2.2.trans_lt one_lt_two⟩
  have hGi : Function.Injective G := by
    rintro ⟨a, r⟩ ⟨b, s⟩ e
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [hq, hq] at e
    obtain ⟨hrs, n, hn⟩ := (h.eq_iff (a, (r : ℝ)) ⟨trivial, r.2.1, r.2.2.trans_lt one_lt_two⟩
      (b, (s : ℝ)) ⟨trivial, s.2.1, s.2.2.trans_lt one_lt_two⟩).1 e
    refine Prod.ext (QuotientAddGroup.eq_iff_sub_mem.2 ?_) (Subtype.ext hrs)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-n, by simp at hn; simp [hn]⟩
  have hrange : range G = closedCollar π := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, ⟨trivial, q.2.2⟩, rfl⟩
    · rintro _ ⟨⟨x, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(x, ⟨r, hr⟩), hq x ⟨r, hr⟩⟩
  let E := (hGc.isClosedEmbedding hGi).isEmbedding.toHomeomorph
  let δ : C(I, range G) := ⟨fun t => ⟨γ t, hrange ▸ hA t t.2⟩,
    (hγ.comp_continuous continuous_subtype_val Subtype.coe_prop).subtype_mk _⟩
  let δ₁ : C(I, AddCircle (1 : ℝ)) := ⟨fun t => (E.symm (δ t)).1, by fun_prop⟩
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (δ₁ 0)
  obtain ⟨Γ, hΓ, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts δ₁ x₀ hx₀.symm
  refine ⟨fun t => ⟨Γ (projIcc 0 1 zero_le_one t), (E.symm (δ (projIcc 0 1 zero_le_one t))).2⟩,
    ?_, fun t ht => ⟨(E.symm (δ _)).2.2, ?_⟩⟩
  · have : Continuous fun t : ℝ => Complex.equivRealProdCLM.symm
        ((Γ (projIcc 0 1 zero_le_one t) : ℝ),
          ((E.symm (δ (projIcc 0 1 zero_le_one t))).2 : ℝ)) := by fun_prop
    exact this.continuousOn
  · simp only [projIcc_of_mem zero_le_one ht]
    show π (Γ ⟨t, ht⟩, ((E.symm (δ ⟨t, ht⟩)).2 : ℝ)) = γ t
    rw [← hq]
    have h1 : ((Γ ⟨t, ht⟩ : ℝ) : AddCircle (1 : ℝ)) = (E.symm (δ ⟨t, ht⟩)).1 :=
      congrFun hΓ ⟨t, ht⟩
    rw [h1, Prod.mk.eta]
    exact congrArg Subtype.val (E.apply_symm_apply (δ ⟨t, ht⟩))

end IsBoundaryStrip

end Skein.MarkedBridge
