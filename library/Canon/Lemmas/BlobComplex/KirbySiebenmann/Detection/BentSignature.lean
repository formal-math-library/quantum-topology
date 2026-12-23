/-
The signature of four-manifolds that lie on the bent hypersurface.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.Inside
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.NearbyClasses
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureCover
import Canon.Lemmas.Manifold.SignatureCover

/-!
# The signature on the bent hypersurface

A four-manifold on the bent hypersurface consists of a part on the closed-up hypersurface and a part
on the hyperplane in which the bend lies. If the closed-up hypersurface has no second rational
cohomology, the signature is zero.

## Main results

* `KirbySiebenmann.isSignature_zero_of_bend`.
-/

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff

namespace KirbySiebenmann

/-- If the classes of a space that vanish on a set `A` vanish on `B`, so do those of an open and
closed part. -/
theorem forall_mem_coboundariesOn_of_isClopen {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
    (f : C(W, V)) (hf : IsEmbedding f) (hcl : IsClopen (range f)) {A B : Set V}
    (h : ∀ φ ∈ cocyclesOn (univ : Set V) 2, φ ∈ coboundariesOn A 2 → φ ∈ coboundariesOn B 2)
    (φ : singularCochain W ℚ 2) (h1 : φ ∈ cocyclesOn (univ : Set W) 2)
    (hA : φ ∈ coboundariesOn (f ⁻¹' A) 2) : φ ∈ coboundariesOn (f ⁻¹' B) 2 := by
  have hext (k : ℕ) (ψ : singularCochain W ℚ k) (S : Set V) (hψ : IsVanishingOn ψ (f ⁻¹' S)) :
      IsVanishingOn (singularCochainExtend ℚ ℚ k f ψ) S := by
    intro σ hσ
    by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (.op (.mk k)) τ = σ
    · obtain ⟨τ, rfl⟩ := h
      rw [singularCochainExtend_apply_map k f hf.injective]
      exact hψ τ fun t => mem_preimage.2 (toMap_toSSet_map f τ t ▸ hσ t)
    · exact singularCochainExtend_apply_of_not_exists k f ψ σ h
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hA
  have h2 := h (singularCochainExtend ℚ ℚ 2 f φ) (by
    rw [mem_cocyclesOn, ← singularCochainExtend_singularCoboundary 2 f hf hcl]
    exact hext 3 _ _ h1) (mem_coboundariesOn_succ.2 ⟨singularCochainExtend ℚ ℚ 1 f β, by
      rw [← singularCochainExtend_singularCoboundary 1 f hf hcl, ← map_sub]
      exact hext 2 _ _ hβ⟩)
  obtain ⟨γ, hγ⟩ := mem_coboundariesOn_succ.1 h2
  refine mem_coboundariesOn_succ.2 ⟨singularCochainMap ℚ ℚ 1 f γ, ?_⟩
  have h3 := hγ.singularCochainMap ℚ f
  rwa [map_sub, singularCochainMap_singularCochainExtend 2 f hf.injective,
    singularCochainMap_singularCoboundary] at h3

/-- The part of one set that lies over an open set, inside another set. -/
theorem isOpenEmbedding_of_inter_subset {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    {V X Ω : Set E} {f : W → V} (hf : IsOpenEmbedding f) {S : Set W} (hS : IsOpen S)
    (hΩ : IsOpen Ω) (h : ∀ w ∈ S, (f w : E) ∈ X ∩ Ω) (hV : X ∩ Ω ⊆ V) :
    IsOpenEmbedding fun w : S => (⟨f w, (h w w.2).1⟩ : X) := by
  have h0 : IsEmbedding fun w : S => (f w : E) :=
    IsEmbedding.subtypeVal.comp (hf.isEmbedding.comp .subtypeVal)
  have he : IsEmbedding fun w : S => (⟨f w, (h w w.2).1⟩ : X) :=
    .of_comp (h0.continuous.subtype_mk _) continuous_subtype_val h0
  refine ⟨he, ?_⟩
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (hf.isOpenMap S hS)
  have h1 : (range fun w : S => (⟨f w, (h w w.2).1⟩ : X)) = Subtype.val ⁻¹' (O ∩ Ω) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨show f w ∈ Subtype.val ⁻¹' O from hO' ▸ mem_image_of_mem f w.2, (h w w.2).2⟩
    · rintro ⟨h2, h3⟩
      have h4 : (⟨x, hV ⟨x.2, h3⟩⟩ : V) ∈ f '' S := hO' ▸ h2
      obtain ⟨w, hw, hw'⟩ := h4
      exact ⟨⟨w, hw⟩, Subtype.ext (show (f w : E) = x by rw [hw'])⟩
  rw [h1]
  exact (hO.inter hΩ).preimage continuous_subtype_val

/-- Let a four-manifold with boundary be an open part of the bent hypersurface, with boundary at the
end `p₁ = -N`. If the boundary has no first and the closed-up hypersurface no second rational
cohomology, the signature is zero. -/
theorem isSignature_zero_of_bend {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 4) W)
    {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} {b c C N K : ℝ} (hp : Continuous p)
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C)
    (hK : 0 < K) (hb : -K < b) (hc : C < c + N)
    (h2 : ∀ x, (p x).2 = b → x.2.1 = c → IsStraightPairAt (fun y => (p y).2) (fun y => y.2.1) x)
    {f : W → {x // bend p b K c x = 0 ∧ -N - (p x).1 ≤ 0}} (hf : IsOpenEmbedding f)
    (hfb : ∀ w, -N - (p (f w)).1 = 0 ↔ (𝓡∂ 4).IsBoundaryPoint w)
    (hD : cocyclesOn ((𝓡∂ 4).boundary W) 1 ≤ coboundariesOn ((𝓡∂ 4).boundary W) 1)
    (hX : cocyclesOn (univ : Set {x // inside p b K x = 0}) 2 ≤ coboundariesOn univ 2) :
    Manifold.IsSignature 1 o 0 := by
  have hi := continuous_inside (b := b) (K := K) hp
  have hend {x} (hx : -N - (p x).1 = 0) : x.2.1 < c := fst_lt_of_fst_eq hC hc (by linarith)
  have hin (w) (hw : w ∉ (𝓡∂ 4).boundary W) : -N - (p (f w)).1 < 0 :=
    (f w).2.2.lt_of_ne fun h => hw ((hfb w).1 h)
  have hcl : IsClosed ((𝓡∂ 4).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (n := ∞) (by simp)
  have hfc : Continuous f := hf.continuous
  obtain ⟨δ, hδ, hext⟩ := exists_forall_mem_coboundariesOn (a := inside p b K)
    (h := fun x => x.2.1 - c) (q := fun x => -N - (p x).1) hi (by fun_prop) (by fun_prop)
    (isCompact_bend (N := N) hp hC) fun x hx hx' hx'' => by
      obtain ⟨v, w, h4, h5, h6, h7⟩ := isStraightPairAt_bend hp hout hK hb h2 hx (sub_eq_zero.1 hx')
      refine ⟨hx''.lt_of_ne fun h8 => (hend h8).ne (sub_eq_zero.1 hx'),
        (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w, ?_⟩
      filter_upwards [h4.add h5, (h6.sub_const c).add (h7.sub_const c)] with y h8 h9
      have h10 : y.1 + ((LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w) y.2 =
          y.1 + y.2.1 • v + y.2.2 • w := by simp [add_assoc]
      rw [h10]
      exact Prod.ext (by simpa using h8) (by simpa using h9)
  have hcon : ContractibleSpace (univ : Set {x : (Fin 3 → ℝ) × ℝ × ℝ | x.2.1 = c}) := by
    have : ContractibleSpace {x : (Fin 3 → ℝ) × ℝ × ℝ | x.2.1 = c} :=
      (convex_hyperplane ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c).contractibleSpace ⟨(0, c, 0), rfl⟩
    exact (Homeomorph.Set.univ _).contractibleSpace
  refine Manifold.isSignature_zero_of_supported o hD (U := f ⁻¹' {x | x.1.2.1 - c < 0})
    (U' := f ⁻¹' {x | inside p b K x.1 < 0}) (O := f ⁻¹' {x | -δ < inside p b K x.1})
    ?_ ?_ ?_ (fun w hw => ?_) (fun w hw => ?_)
    (forall_mem_coboundariesOn_of_isClopen ⟨f, hfc⟩ hf.isEmbedding
      ⟨(isCompact_range hfc).isClosed, hf.isOpen_range⟩ hext)
    (X := {x | inside p b K x = 0}) (X' := {x : (Fin 3 → ℝ) × ℝ × ℝ | x.2.1 = c})
    (isOpenEmbedding_of_inter_subset (Ω := {x | x.2.1 < c ∧ -N - (p x).1 < 0}) hf ?_ ?_
      (fun w hw => ⟨?_, ?_⟩) fun x hx => ⟨?_, hx.2.2.le⟩)
    (isOpenEmbedding_of_inter_subset (Ω := {x | inside p b K x < 0 ∧ -N - (p x).1 < 0}) hf ?_ ?_
      (fun w hw => ⟨?_, ?_⟩) fun x hx => ⟨?_, hx.2.2.le⟩)
    hX (BordismPresentation.Signature.cocyclesOn_le_coboundariesOn_of_contractible univ)
  · exact (isOpen_lt (by fun_prop) continuous_const).preimage hfc
  · exact (isOpen_lt (by fun_prop) continuous_const).preimage hfc
  · exact (isOpen_lt continuous_const (by fun_prop)).preimage hfc
  · exact (not_lt.1 (show ¬ -δ < inside p b K (f w).1 from hw)).trans_lt (neg_lt_zero.2 hδ)
  · show -δ < inside p b K (f w).1
    rw [(bend_eventuallyEq hp (f w).2.1 (hend ((hfb w).2 hw))).1]
    exact neg_lt_zero.2 hδ
  · exact .sdiff ((isOpen_lt (by fun_prop) continuous_const).preimage hfc) hcl
  · exact .and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
  · exact (bend_eventuallyEq hp (f w).2.1 (sub_neg.1 hw.1)).1
  · exact ⟨sub_neg.1 hw.1, hin w hw.2⟩
  · show max _ _ = _
    rw [hx.1]
    exact max_eq_left (sub_neg.2 hx.2.1).le
  · exact .sdiff ((isOpen_lt (by fun_prop) continuous_const).preimage hfc) hcl
  · exact .and (isOpen_lt hi continuous_const) (isOpen_lt (by fun_prop) continuous_const)
  · by_contra h4
    have h5 := sub_nonpos.1 ((le_max_right _ _).trans_eq (f w).2.1)
    exact (max_lt hw.1 (sub_neg.2 (h5.lt_of_ne h4))).ne (f w).2.1
  · exact ⟨hw.1, hin w hw.2⟩
  · show max _ _ = _
    rw [show x.2.1 = c from hx.1, sub_self]
    exact max_eq_right hx.2.1.le

end KirbySiebenmann
