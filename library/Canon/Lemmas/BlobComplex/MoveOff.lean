/-
Moving finitely many points of a manifold off a finite set.
-/
import Canon.BlobComplex.Fields
import Canon.Lemmas.BlobComplex.Interior
import Canon.Lemmas.TopManifold.MovePoint
import Mathlib.Topology.Separation.Connected

/-!
# General position for finite sets

Interior points are moved off a finite set by homeomorphisms that are as near to the identity as
wanted and isotopic to it relative to the boundary.  A gluing sends a boundary point off the seam
to the boundary.

## Main results

* `BlobComplex.exists_isotopic_avoid`: moving off a finite set.
* `BlobComplex.Gluing.mem_boundary_proj_iff`: boundary points off the seam.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- An isotopy relative to the boundary keeps the boundary pointwise. -/
theorem IsIsotopicRelBoundary.apply_boundary {W : Manifold (k + 1)} {e : W ≃ₜ W}
    (he : IsIsotopicRelBoundary e) (p : W.boundary) : e p.1 = p.1 := by
  obtain ⟨H, -, -, h₁, hb⟩ := he
  rw [← h₁]
  exact hb 1 p

/-- An interior point has a Euclidean chart. -/
theorem exists_chart_of_notMem_boundary (W : Manifold (k + 1)) {p : W}
    (hp : p ∉ TopManifold.boundary (k + 1) W) :
    ∃ ψ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin (k + 1))), p ∈ ψ.source :=
  (W.isTopologicalManifold.2.2 p).resolve_right fun ⟨_, Φ, hΦ, h0⟩ => hp ⟨Φ, hΦ, h0⟩

/-- Near the identity there is a homeomorphism, isotopic to it relative to the boundary, that moves
finitely many interior points off a finite set. -/
theorem exists_isotopic_avoid (W : Manifold (k + 1)) {A B : Set W} (hA : A.Finite)
    (hB : B.Finite) {O : Set C(W, W)} (hO : O ∈ 𝓝 (ContinuousMap.id W)) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧ (⟨e, e.continuous⟩ : C(W, W)) ∈ O ∧
      ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W → e a ∉ B := by
  obtain ⟨O', hO'O, hO'open, hid⟩ := mem_nhds_iff.1 hO
  suffices h : ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧ (⟨e, e.continuous⟩ : C(W, W)) ∈ O' ∧
      ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W → e a ∉ B by
    obtain ⟨e, he, heO, hav⟩ := h
    exact ⟨e, he, hO'O heO, hav⟩
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl W, ⟨⟨Prod.snd, continuous_snd⟩, fun _ => (Homeomorph.refl W).isHomeomorph,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, hid, fun _ h => h.elim⟩
  | @insert c A _ hA ih =>
    obtain ⟨e, he, heO, hav⟩ := ih
    by_cases hc : c ∈ TopManifold.boundary (k + 1) W ∨ e c ∉ B
    · refine ⟨e, he, heO, fun a ha hab => ?_⟩
      rcases mem_insert_iff.1 ha with rfl | ha
      exacts [hc.resolve_left hab, hav a ha hab]
    · push Not at hc
      obtain ⟨hcb, hcB⟩ := hc
      have hpb : e c ∉ TopManifold.boundary (k + 1) W := fun h =>
        hcb ((TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding c).1 h)
      obtain ⟨ψ, hψ⟩ := exists_chart_of_notMem_boundary W hpb
      obtain ⟨H, hH, hH0, hHfix, hHmove⟩ := TopManifold.exists_isotopy_move_point ψ
        W.isClosed_boundarySet.isOpen_compl hψ hpb
      let γ : I → C(W, W) := fun s => (H.curry s).comp ⟨e, e.continuous⟩
      have hγ : Continuous γ :=
        (ContinuousMap.continuous_precomp (Z := W) ⟨e, e.continuous⟩).comp H.curry.continuous
      have hγ0 : γ 0 = ⟨e, e.continuous⟩ := ContinuousMap.ext fun x => hH0 (e x)
      have h1 : ∀ᶠ s in 𝓝 (0 : I), γ s ∈ O' := hγ.continuousAt.eventually
        (by rw [hγ0]; exact hO'open.mem_nhds heO)
      have h2 : ∀ᶠ s in 𝓝 (0 : I), ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W →
          H (s, e a) ∉ B := by
        refine (hA.eventually_all).2 fun a ha => ?_
        by_cases hab : a ∈ TopManifold.boundary (k + 1) W
        · exact .of_forall fun s h => absurd hab h
        · refine (((H.continuous.comp (Continuous.prodMk_left (e a))).continuousAt).eventually
            (hB.isClosed.isOpen_compl.mem_nhds (x := H (0, e a)) ?_)).mono fun s hs _ => hs
          rw [hH0]
          exact hav a ha hab
      have h3 : ∀ᶠ s in 𝓝 (0 : I), H (s, e c) ∉ B \ {e c} := by
        refine ((H.continuous.comp (Continuous.prodMk_left (e c))).continuousAt).eventually
          (hB.sdiff.isClosed.isOpen_compl.mem_nhds (x := H (0, e c)) ?_)
        rw [hH0]
        exact fun h => h.2 rfl
      obtain ⟨s, hs, hs0⟩ := (((h1.and h2).and h3).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[≠] (0 : I), s ≠ 0)).exists
      obtain ⟨⟨hsO, hsA⟩, hsc⟩ := hs
      let h : W ≃ₜ W := (hH s).homeomorph
      obtain ⟨K, hK, hK0, hK1, hKb⟩ := he
      refine ⟨e.trans h, ⟨⟨fun z => H (s * z.1, K z), by fun_prop⟩, fun t => ?_, fun x => ?_,
        fun x => ?_, fun t x => ?_⟩, ?_, fun a ha hab => ?_⟩
      · exact (hH (s * t)).comp (hK t)
      · show H (s * 0, K (0, x)) = x
        rw [hK0, mul_zero, hH0]
      · show H (s * 1, K (1, x)) = H (s, e x)
        rw [hK1, mul_one]
      · show H (s * t, K (t, x.1)) = x.1
        rw [hKb]
        exact hHfix _ _ fun h => h x.2
      · exact hsO
      · show H (s, e a) ∉ B
        rcases mem_insert_iff.1 ha with rfl | ha
        · exact fun h => hsc ⟨h, fun e' => hHmove s hs0 e'⟩
        · exact hsA a ha hab

/-- Off the seam a gluing sends boundary points to boundary points, and only those. -/
theorem Gluing.mem_boundary_proj_iff {X W : Manifold (k + 1)} (g : Gluing X W) {x : X}
    (h₁ : ∀ p, x ≠ (g.fst p).1) (h₂ : ∀ p, x ≠ (g.snd p).1) :
    g.proj x ∈ TopManifold.boundary (k + 1) W ↔ x ∈ TopManifold.boundary (k + 1) X := by
  let S : Set X := range (fun p => (g.fst p).1) ∪ range fun p => (g.snd p).1
  have hS : IsOpen Sᶜ := ((isCompact_range (continuous_subtype_val.comp g.fst.continuous)).union
    (isCompact_range (continuous_subtype_val.comp g.snd.continuous))).isClosed.isOpen_compl
  have hsingle : ∀ a ∈ Sᶜ, ∀ b, g.proj a = g.proj b → a = b := fun a ha b h => by
    rcases (g.proj_eq_iff a b).1 h with h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩
    exacts [h, absurd (Or.inl ⟨p, h.symm⟩) ha, absurd (Or.inr ⟨p, h.symm⟩) ha]
  have hq : IsQuotientMap g.proj :=
    g.proj.continuous.isClosedMap.isQuotientMap g.proj.continuous g.proj_surjective
  have hf : IsOpenEmbedding (fun a : (Sᶜ : Set X) => g.proj a) := by
    refine .of_continuous_injective_isOpenMap (g.proj.continuous.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (hsingle a.1 a.2 b.1 h)) fun V hV => ?_
    obtain ⟨V', hV', rfl⟩ := hV
    rw [← hq.isOpen_preimage]
    convert hS.inter hV' using 1
    ext b
    constructor
    · rintro ⟨a, ha, h⟩
      obtain rfl := hsingle a.1 a.2 b h
      exact ⟨a.2, ha⟩
    · rintro ⟨hb, hb'⟩
      exact ⟨⟨b, hb⟩, hb', rfl⟩
  have hx : x ∈ Sᶜ := by
    rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    exacts [h₁ p hp.symm, h₂ p hp.symm]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf ⟨x, hx⟩).trans
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hS.isOpenEmbedding_subtypeVal ⟨x, hx⟩).symm

end BlobComplex

end
