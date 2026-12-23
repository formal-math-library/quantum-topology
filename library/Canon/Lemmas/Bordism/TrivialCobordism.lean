/-
A Morse function without critical points: the bordism is a union of cylinders.  The circles of
the levels of a slicing are circles.  The index of a critical point, read on an upper part.
-/
import Canon.Bordism.Elementary
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.MorseNormalise
import Canon.Lemmas.Bordism.MorseStateSum
import Canon.Lemmas.Bordism.RegularInterval
import Canon.Lemmas.Manifold.MorseInvariance
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Trivial cobordisms, the circles of a level, and the index on an upper part

A two-dimensional bordism with a Morse function without critical points is a trivial cobordism
(`BordismB.IsTrivialBetween`): a union of cylinders, each joining a circle of the incoming end to
a circle of the outgoing end.  The connected components of the regular levels of a slicing of an
adapted Morse function are circles.  The index of a critical point does not change when the
function is restricted to the part of the bordism above a level.

## Main results

* `BordismB.hasFormBetween_cylinder_of_homeomorph`: a bordism which is a product `[0, 1] × M`,
  with a function whose two extreme levels are the two ends of the product, consists of
  cylinders over circles.
* `BordismB.AdaptedMorseFunction.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint`:
  an adapted Morse function without critical points exhibits the bordism as a union of
  cylinders between the levels `0` and `1`.
* `BordismB.AdaptedMorseFunction.Slicing.nonempty_circle_homeomorph`: every circle of every level
  of a slicing is homeomorphic to the circle.
* `BordismB.AdaptedMorseFunction.Slicing.IsUpperPart.morseIndex_comp`: the index on an upper part
  of a slicing is the index on the bordism.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The incoming end of the cylinder over `M` is the level `0` of `[0, 1] × M`. -/
theorem image_inCollar_cylinder_eq (M : ClosedOrientedManifold 1) :
    (cylinder M).inCollar '' {p | p.1.1 0 = 0} =
      {w | ((cylinderDiffeomorph M w).1 : ℝ) = 0} := by
  ext w
  constructor
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    have ht' : t = halfLineMk 0 := (val_zero_eq_zero_iff t).1 ht
    subst ht'
    show ((cylinderDiffeomorph M ((cylinder M).inCollar (halfLineMk 0, x))).1 : ℝ) = 0
    rw [cylinderDiffeomorph_inCollar_zero]
  · intro hw
    refine ⟨(halfLineMk 0, (cylinderDiffeomorph M w).2),
      (val_zero_eq_zero_iff _).2 rfl, (cylinderDiffeomorph M).injective ?_⟩
    exact (cylinderDiffeomorph_inCollar_zero _).trans (Prod.ext (Subtype.ext hw.symm) rfl)

/-- The outgoing end of the cylinder over `M` is the level `1` of `[0, 1] × M`. -/
theorem image_outCollar_cylinder_eq (M : ClosedOrientedManifold 1) :
    (cylinder M).outCollar '' {p | p.1.1 0 = 0} =
      {w | ((cylinderDiffeomorph M w).1 : ℝ) = 1} := by
  ext w
  constructor
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    have ht' : t = halfLineMk 0 := (val_zero_eq_zero_iff t).1 ht
    subst ht'
    show ((cylinderDiffeomorph M ((cylinder M).outCollar (halfLineMk 0, x))).1 : ℝ) = 1
    rw [cylinderDiffeomorph_outCollar_zero]
  · intro hw
    refine ⟨(halfLineMk 0, (cylinderDiffeomorph M w).2),
      (val_zero_eq_zero_iff _).2 rfl, (cylinderDiffeomorph M).injective ?_⟩
    exact (cylinderDiffeomorph_outCollar_zero _).trans (Prod.ext (Subtype.ext hw.symm) rfl)

/-- A bordism which is a product `[0, 1] × M`, with a function whose extreme levels `a` and `b`
are the two ends of the product, is a union of cylinders between these levels: every component
has the form of the cylinder over the circle. -/
theorem hasFormBetween_cylinder_of_homeomorph {W : BordismB M N}
    (Φ : W.carrier ≃ₜ Icc (0 : ℝ) 1 × M.carrier) {f : W.carrier → ℝ} {a b : ℝ}
    (hf : ∀ x, f x ∈ Icc a b) (ha : ∀ x, f x = a ↔ ((Φ x).1 : ℝ) = 0)
    (hb : ∀ x, f x = b ↔ ((Φ x).1 : ℝ) = 1) (y : W.carrier) :
    HasFormBetween W f a b y (cylinder circle) := by
  obtain ⟨φ, hφ⟩ := ClosedOrientedManifold.exists_isParam M (ConnectedComponents.mk (Φ y).2)
  have hI : ConnectedSpace (Icc (0 : ℝ) 1) := inferInstanceAs (ConnectedSpace unitInterval)
  have hC : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Icc (0 : ℝ) 1 × circle.carrier → W.carrier,
      ∀ q, Ψ q = Φ.symm (q.1, φ q.2) := ⟨_, fun _ => rfl⟩
  have hΦΨ : ∀ q, Φ (Ψ q) = (q.1, φ q.2) := fun q => by rw [hΨ, Φ.apply_symm_apply]
  have hΨc : Continuous Ψ := by
    have : Ψ = fun q => Φ.symm (q.1, φ q.2) := funext hΨ
    rw [this]
    exact Φ.symm.continuous.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  have hΨi : Injective Ψ := by
    intro q q' h
    have h2 : (q.1, φ q.2) = (q'.1, φ q'.2) := by rw [← hΦΨ, ← hΦΨ, h]
    exact Prod.ext (Prod.ext_iff.1 h2).1 (hφ.injective (Prod.ext_iff.1 h2).2)
  have hemb := hΨc.isClosedEmbedding hΨi
  have hrange : range Ψ = Φ ⁻¹' (univ ×ˢ
      (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Φ y).2})) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      show ConnectedComponents.mk (Φ (Ψ q)).2 = _
      rw [hΦΨ]
      exact (hφ.eq_mk q.2).symm
    · rintro ⟨-, hx⟩
      have hx' : (Φ x).2 ∈ range φ := by rw [hφ.range_eq]; exact hx
      obtain ⟨z, hz⟩ := hx'
      refine ⟨((Φ x).1, z), ?_⟩
      rw [hΨ]
      show Φ.symm ((Φ x).1, φ z) = x
      rw [hz]
      exact Φ.symm_apply_apply x
  have hy : y ∈ range Ψ := by
    rw [hrange]
    exact ⟨mem_univ _, rfl⟩
  have hcomp : connectedComponentIn (f ⁻¹' Icc a b) y = range Ψ := by
    have huniv : f ⁻¹' Icc a b = univ := eq_univ_of_forall hf
    rw [huniv, connectedComponentIn_univ]
    refine Subset.antisymm (IsClopen.connectedComponent_subset ?_ hy)
      ((isPreconnected_range hΨc).subset_connectedComponent hy)
    rw [hrange, connectedComponents_preimage_singleton]
    exact (isClopen_univ.prod
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩).preimage Φ.continuous
  obtain ⟨e, he⟩ : ∃ e : connectedComponentIn (f ⁻¹' Icc a b) y ≃ₜ (cylinder circle).carrier,
      ∀ w, (e.symm w : W.carrier) = Ψ (cylinderDiffeomorph circle w) :=
    ⟨(Homeomorph.setCongr hcomp).trans (hemb.isEmbedding.toHomeomorph.symm.trans
      (cylinderDiffeomorph circle).symm.toHomeomorph), fun w => rfl⟩
  have hkey : ∀ w, ((Φ (e.symm w)).1 : ℝ) = ((cylinderDiffeomorph circle w).1 : ℝ) := by
    intro w
    rw [he, hΦΨ]
  refine ⟨e, ?_, ?_⟩
  · rw [image_inCollar_cylinder_eq, e.image_eq_preimage_symm]
    ext w
    show f (e.symm w) = a ↔ _
    rw [ha, hkey]
    rfl
  · rw [image_outCollar_cylinder_eq, e.image_eq_preimage_symm]
    ext w
    show f (e.symm w) = b ↔ _
    rw [hb, hkey]
    rfl

/-- **A Morse function without critical points.**  If a Morse function adapted to a
two-dimensional bordism `W` has no critical point, then `W` is a union of cylinders from the
incoming end, the level `0`, to the outgoing end, the level `1`. -/
theorem AdaptedMorseFunction.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint
    {W : BordismB M N} (f : AdaptedMorseFunction W)
    (h : ∀ x, ¬ IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) :
    IsTrivialBetween W f.toFun 0 1 := by
  obtain ⟨g, hg, -, -, -, hcrit, -⟩ := f.exists_isMorseOn (τ₀ := 1 / 3) (τ₁ := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have h0 : criticalSet W g = ∅ := eq_empty_of_forall_notMem fun x hx =>
    h x (f.nondegenerate x ((hcrit x).1 hx))
  obtain ⟨ψ, hψ, hE⟩ := hg.exists_equiv_ofDiffeo h0
  obtain ⟨ψh, hin, hout⟩ := hE.exists_homeomorph
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W.carrier ≃ₜ Icc (0 : ℝ) 1 × M.carrier,
      ∀ x, Φ x = cylinderDiffeomorph M (ψh x) :=
    ⟨ψh.trans (cylinderDiffeomorph M).toHomeomorph, fun _ => rfl⟩
  have hΦin : ∀ m, Φ (W.inCollar (halfLineMk 0, m)) = (⟨0, by simp⟩, m) := fun m => by
    rw [hΦ]
    exact (congrArg (cylinderDiffeomorph M) (hin m)).trans (cylinderDiffeomorph_inCollar_zero m)
  have hΦout : ∀ n, Φ (W.outCollar (halfLineMk 0, n)) = (⟨1, by simp⟩, ψ.symm n) := fun n => by
    rw [hΦ]
    exact (congrArg (cylinderDiffeomorph M) (hout n)).trans
      (cylinderDiffeomorph_ofDiffeo_outCollar_zero ψ hψ n)
  intro y _
  refine hasFormBetween_cylinder_of_homeomorph Φ f.mem_Icc (fun x => ?_) (fun x => ?_) y
  · constructor
    · intro hx
      have hx' : x ∈ f.toFun ⁻¹' {0} := hx
      rw [f.preimage_zero] at hx'
      obtain ⟨⟨t, m⟩, ht, rfl⟩ := hx'
      obtain rfl : t = halfLineMk 0 := (val_zero_eq_zero_iff t).1 ht
      rw [hΦin]
    · intro hx
      have hx' : x = W.inCollar (halfLineMk 0, (Φ x).2) := by
        refine Φ.injective ?_
        rw [hΦin]
        exact Prod.ext (Subtype.ext hx) rfl
      have h2 : x ∈ f.toFun ⁻¹' {0} := by
        rw [f.preimage_zero, hx']
        exact ⟨_, (val_zero_eq_zero_iff _).2 rfl, rfl⟩
      exact h2
  · constructor
    · intro hx
      have hx' : x ∈ f.toFun ⁻¹' {1} := hx
      rw [f.preimage_one] at hx'
      obtain ⟨⟨t, n⟩, ht, rfl⟩ := hx'
      obtain rfl : t = halfLineMk 0 := (val_zero_eq_zero_iff t).1 ht
      rw [hΦout]
    · intro hx
      have hx' : x = W.outCollar (halfLineMk 0, ψ (Φ x).2) := by
        refine Φ.injective ?_
        rw [hΦout]
        exact Prod.ext (Subtype.ext hx) (ψ.symm_apply_apply _).symm
      have h2 : x ∈ f.toFun ⁻¹' {1} := by
        rw [f.preimage_one, hx']
        exact ⟨_, (val_zero_eq_zero_iff _).2 rfl, rfl⟩
      exact h2

/-- The part of a collar of a closed one-dimensional manifold `L` over one component of `L`, at
the parameter zero, is carried by a continuous injective map into a Hausdorff space onto a
circle. -/
theorem nonempty_homeomorph_circle_image_collar_zero {L : ClosedOrientedManifold 1} {X : Type*}
    [TopologicalSpace X] [T2Space X] {A : EuclideanHalfSpace 1 × L.carrier → X}
    (hA : Continuous A) (hAi : Injective A) (c : ConnectedComponents L.carrier) :
    Nonempty (↥(A '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = c}) ≃ₜ Circle) := by
  obtain ⟨φ, hφ⟩ := ClosedOrientedManifold.exists_isParam L c
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Circle → X, ∀ u, ψ u = A (halfLineMk 0, φ u) := ⟨_, fun _ => rfl⟩
  have hψc : Continuous ψ := by
    have : ψ = fun u => A (halfLineMk 0, φ u) := funext hψ
    rw [this]
    exact hA.comp (continuous_const.prodMk φ.continuous)
  have hψi : Injective ψ := by
    intro u v huv
    rw [hψ, hψ] at huv
    exact hφ.injective (Prod.ext_iff.1 (hAi huv)).2
  have hrange : range ψ = A '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = c} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(halfLineMk 0, φ u), ⟨(val_zero_eq_zero_iff _).2 rfl, (hφ.eq_mk u).symm⟩, (hψ u).symm⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      obtain rfl : t = halfLineMk 0 := (val_zero_eq_zero_iff t).1 ht
      have hy' : y ∈ range φ := by
        rw [hφ.range_eq]
        exact hy
      obtain ⟨u, rfl⟩ := hy'
      exact ⟨u, hψ u⟩
  exact ⟨((hψc.isClosedEmbedding hψi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm⟩

namespace AdaptedMorseFunction.Slicing

variable {W : BordismB M N} {f : AdaptedMorseFunction W} {p q : ℕ}
  {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}
  (s : f.Slicing oin oout)

/-- The circles of the levels of a slicing of a function normalised along the collars are
circles. -/
theorem nonempty_circle_homeomorph_of_isMorseOn (hf : IsMorseOn W f.toFun 0 1)
    (i : Fin (s.slabs + 1)) (a : Fin (s.count i)) : Nonempty (s.circle i a ≃ₜ Circle) := by
  by_cases hi : i = Fin.last s.slabs
  · rw [s.circle_eq_of_eq_last i hi a]
    exact nonempty_homeomorph_circle_image_collar_zero W.continuous_outCollar
      W.injective_outCollar _
  · obtain ⟨L, V, ι, e, h⟩ := s.exists_isUpperPart hf i hi
    rw [h.circle_eq a, ← image_comp]
    exact nonempty_homeomorph_circle_image_collar_zero
      (h.continuous.comp V.continuous_inCollar) (h.injective.comp V.injective_inCollar) _

/-- **The circles of a level.**  Every circle of every level of a slicing of an adapted Morse
function on a two-dimensional bordism is homeomorphic to the circle. -/
theorem nonempty_circle_homeomorph (i : Fin (s.slabs + 1)) (a : Fin (s.count i)) :
    Nonempty (s.circle i a ≃ₜ Circle) := by
  obtain ⟨g, hg, hcrit, hval, hle⟩ := s.exists_isMorseOn_le_iff
  exact (s.transfer g hcrit hval hle).nonempty_circle_homeomorph_of_isMorseOn hg i a

/-- The index of the function pulled back to an upper part, at a critical point, is the index of
the function at the image of the point. -/
theorem IsUpperPart.morseIndex_comp {i : Fin (s.slabs + 1)} {L : ClosedOrientedManifold 1}
    {V : BordismB L N} {ι : V.carrier → W.carrier}
    {e : Fin (s.count i) ≃ ConnectedComponents L.carrier} (h : s.IsUpperPart i V ι e)
    {x : V.carrier} (hx : x ∈ criticalSet V (f.toFun ∘ ι)) :
    morseIndexB (𝓡∂ 2) (f.toFun ∘ ι) x = morseIndexB (𝓡∂ 2) f.toFun (ι x) := by
  have hnb := h.isMorseOn.not_mem_boundary_of_mem_criticalSet hx
  have hint : (𝓡∂ 2).IsInteriorPoint x := by
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with h1 | h1
    · exact h1
    · exact absurd h1 hnb
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ι x := by
    refine h.isLocalDiffeomorphAt x fun hin => hnb ?_
    rw [V.boundary_eq]
    exact Or.inl hin
  exact morseIndex_comp_of_isLocalDiffeomorphAt hloc f.contMDiff_toFun.contMDiffAt
    (h.isCriticalPoint_apply hx) hint ((hloc.isInteriorPoint_iff (by simp)).1 hint)

end AdaptedMorseFunction.Slicing

end BordismB
