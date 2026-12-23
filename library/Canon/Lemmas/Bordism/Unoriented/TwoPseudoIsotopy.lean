/-
Replacing the identifications of the sides of a bordism between bordisms by pseudo-isotopic ones
does not change its class.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.SegmentTwist
import Canon.Lemmas.Bordism.Unoriented.TwoFacesNear
import Canon.Lemmas.Manifold.CollarConj
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Pseudo-isotopic identifications of the sides

Let `W` and `W'` be bordisms from the bordism `S` to the bordism `T`, both from `M` to `N`, and
let `ψ : W → W'` be a diffeomorphism which respects the collars of the source and of the target
near the boundary, and which carries the collars of the two sides of `W` to the collars of the
sides of `W'` run through maps `φ` of the cylinder over `M` and `χ` of the cylinder over `N`:
`ψ (W.inCollar (t, c)) = W'.inCollar (t, φ c)` and `ψ (W.outCollar (t, c)) = W'.outCollar (t, χ c)`
for small `t`.  So `W'` is `W` with the identifications of its sides replaced by other ones.

If `φ` and `χ` are pseudo-isotopic to the identity relative to the ends of the cylinders, then
`W` and `W'` are equivalent.  Here a pseudo-isotopy from `φ` to the identity is a diffeomorphism
`F` of `[0, ∞) × ([0, 1] × M)` which is `(t, c) ↦ (t, φ c)` for small `t`, the identity for large
`t`, and the identity on the collars of the two ends of the cylinder, near the ends.

The equivalence is `ψ` followed by a diffeomorphism of `W'` supported in the collars of its two
sides: the collar of a side is cut down to a small width, and its points are moved by the
inverse of the pseudo-isotopy (`Manifold.collarConj`).  Near the source and the target of `W'`
nothing moves, as the pseudo-isotopy is the identity near the ends of the cylinder.

A reparametrisation `(u, x) ↦ (ℓ u, x)` of the segment of a cylinder, by an increasing
diffeomorphism `ℓ` of `[0, 1]` which is the identity near both ends, is pseudo-isotopic to the
identity in this sense, by the straight path from `ℓ` to the identity.  So the class of a bordism
between bordisms does not depend on the parametrisation of the segments of its sides.

## Main results

* `Unoriented.BordismB.TwoBordism.exists_diffeomorph_of_pseudoIsotopy_in`,
  `Unoriented.BordismB.TwoBordism.exists_diffeomorph_of_pseudoIsotopy_out`: the diffeomorphism of
  a bordism which undoes a pseudo-isotopy along one side.
* `Unoriented.BordismB.TwoBordism.equiv_of_pseudoIsotopy`: the statement above.
* `Unoriented.BordismB.exists_pseudoIsotopy_cylinderMap`: reparametrisations of the segment are
  pseudo-isotopic to the identity.
* `Unoriented.BordismB.TwoBordism.equiv_of_cylinderMap`: the class does not depend on the
  parametrisation of the segments of the sides.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

namespace TwoBordism

/-- Moving the collar of the side over `M`, cut down to a small width, by a self-map `Θ` of the
collar domain which is the identity on the collars of the two ends of the cylinder fixes the
collars of the source and of the target near the boundary. -/
theorem collarConj_shrunkCollar_inCollar_of_ends (W : TwoBordism S T) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (Θ : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier →
          EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) (ε : ℝ),
        (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
          Θ (t, (BordismB.cylinder M).inCollar p) = (t, (BordismB.cylinder M).inCollar p)) →
        (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
          Θ (t, (BordismB.cylinder M).outCollar p) = (t, (BordismB.cylinder M).outCollar p)) →
        (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < min ε δ₀ →
          collarConj (shrunkCollar W.inCollar δ) Θ (W.sourceCollar p) = W.sourceCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < min ε δ₀ →
          collarConj (shrunkCollar W.inCollar δ) Θ (W.targetCollar p) = W.targetCollar p := by
  obtain ⟨a₁, ha₁, hFS⟩ := W.exists_of_inCollar_eq_sourceCollar
  obtain ⟨a₂, ha₂, hFT⟩ := W.exists_of_inCollar_eq_targetCollar
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun δ hδ hδ₀ Θ ε hin hout => ?_⟩
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  constructor
  · intro p hp
    by_cases hr : W.sourceCollar p ∈ range (shrunkCollar W.inCollar δ)
    · obtain ⟨q, hq⟩ := hr
      have hq' : W.inCollar (halfLineMap (SmoothReparam.shrink δ) q.1, q.2) =
          W.sourceCollar (p.1, p.2) := hq
      obtain ⟨x, hx, -⟩ := hFS p.1 _ q.2 p.2
        (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))
        (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ q.1)
          (hδ₀.trans (min_le_left _ _))) hq'
      rw [← hq]
      refine collarConj_apply_of_eq hinj ?_
      have hq2 : q = (q.1, (BordismB.cylinder M).inCollar (p.1, x)) := Prod.ext rfl hx
      rw [hq2]
      exact hin q.1 (p.1, x) (lt_of_lt_of_le hp (min_le_left _ _))
    · exact collarConj_of_notMem_range hr Θ
  · intro p hp
    by_cases hr : W.targetCollar p ∈ range (shrunkCollar W.inCollar δ)
    · obtain ⟨q, hq⟩ := hr
      have hq' : W.inCollar (halfLineMap (SmoothReparam.shrink δ) q.1, q.2) =
          W.targetCollar (p.1, p.2) := hq
      obtain ⟨x, hx, -⟩ := hFT p.1 _ q.2 p.2
        (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))
        (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ q.1)
          (hδ₀.trans (min_le_right _ _))) hq'
      rw [← hq]
      refine collarConj_apply_of_eq hinj ?_
      have hq2 : q = (q.1, (BordismB.cylinder M).outCollar (p.1, x)) := Prod.ext rfl hx
      rw [hq2]
      exact hout q.1 (p.1, x) (lt_of_lt_of_le hp (min_le_left _ _))
    · exact collarConj_of_notMem_range hr Θ

/-- Moving the collar of the side over `N`, cut down to a small width, by a self-map `Θ` of the
collar domain which is the identity on the collars of the two ends of the cylinder fixes the
collars of the source and of the target near the boundary. -/
theorem collarConj_shrunkCollar_outCollar_of_ends (W : TwoBordism S T) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (Θ : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier →
          EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier) (ε : ℝ),
        (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
          Θ (t, (BordismB.cylinder N).inCollar p) = (t, (BordismB.cylinder N).inCollar p)) →
        (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
          Θ (t, (BordismB.cylinder N).outCollar p) = (t, (BordismB.cylinder N).outCollar p)) →
        (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < min ε δ₀ →
          collarConj (shrunkCollar W.outCollar δ) Θ (W.sourceCollar p) = W.sourceCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < min ε δ₀ →
          collarConj (shrunkCollar W.outCollar δ) Θ (W.targetCollar p) = W.targetCollar p := by
  obtain ⟨a₁, ha₁, hFS⟩ := W.exists_of_outCollar_eq_sourceCollar
  obtain ⟨a₂, ha₂, hFT⟩ := W.exists_of_outCollar_eq_targetCollar
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun δ hδ hδ₀ Θ ε hin hout => ?_⟩
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  constructor
  · intro p hp
    by_cases hr : W.sourceCollar p ∈ range (shrunkCollar W.outCollar δ)
    · obtain ⟨q, hq⟩ := hr
      have hq' : W.outCollar (halfLineMap (SmoothReparam.shrink δ) q.1, q.2) =
          W.sourceCollar (p.1, p.2) := hq
      obtain ⟨x, hx, -⟩ := hFS p.1 _ q.2 p.2
        (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))
        (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ q.1)
          (hδ₀.trans (min_le_left _ _))) hq'
      rw [← hq]
      refine collarConj_apply_of_eq hinj ?_
      have hq2 : q = (q.1, (BordismB.cylinder N).inCollar (p.1, x)) := Prod.ext rfl hx
      rw [hq2]
      exact hin q.1 (p.1, x) (lt_of_lt_of_le hp (min_le_left _ _))
    · exact collarConj_of_notMem_range hr Θ
  · intro p hp
    by_cases hr : W.targetCollar p ∈ range (shrunkCollar W.outCollar δ)
    · obtain ⟨q, hq⟩ := hr
      have hq' : W.outCollar (halfLineMap (SmoothReparam.shrink δ) q.1, q.2) =
          W.targetCollar (p.1, p.2) := hq
      obtain ⟨x, hx, -⟩ := hFT p.1 _ q.2 p.2
        (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))
        (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ q.1)
          (hδ₀.trans (min_le_right _ _))) hq'
      rw [← hq]
      refine collarConj_apply_of_eq hinj ?_
      have hq2 : q = (q.1, (BordismB.cylinder N).outCollar (p.1, x)) := Prod.ext rfl hx
      rw [hq2]
      exact hout q.1 (p.1, x) (lt_of_lt_of_le hp (min_le_left _ _))
    · exact collarConj_of_notMem_range hr Θ

/-- **Undoing a pseudo-isotopy along the side over `M`.**  Let `F` be a diffeomorphism of the
collar domain `[0, ∞) × ([0, 1] × M)` which is `(t, c) ↦ (t, φ c)` for `t < ε`, the identity for
`R ≤ t`, and the identity on the collars of the two ends of the cylinder.  There is a
diffeomorphism of `W` which respects the collars of the source and of the target near the
boundary, fixes the collar of the side over `N`, and moves `W.inCollar (t, φ c)`, for small `t`,
to `W.inCollar (t, c)`; it fixes every point outside the part of the collar of the side over `M`
below some level `r`. -/
theorem exists_diffeomorph_of_pseudoIsotopy_in (W : TwoBordism S T)
    (F : (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier))
    (φ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier) {ε R : ℝ} (hε : 0 < ε)
    (hF₀ : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, q.1.1 0 < ε →
      F q = (q.1, φ q.2))
    (hFR : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, R ≤ q.1.1 0 → F q = q)
    (hFin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder M).inCollar p) = (t, (BordismB.cylinder M).inCollar p))
    (hFout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder M).outCollar p) = (t, (BordismB.cylinder M).outCollar p)) :
    ∃ (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier)
      (ε' r : ℝ), 0 < ε' ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε' →
        e (W.sourceCollar p) = W.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε' →
        e (W.targetCollar p) = W.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε' →
        e (W.inCollar (p.1, φ p.2)) = W.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier,
        e (W.outCollar p) = W.outCollar p) ∧
      ∀ y, y ∉ W.inCollar '' {q | halfLineCoord q.1 ≤ r} → e y = y := by
  obtain ⟨δ, hδ, h₁⟩ := W.collarConj_shrunkCollar_inCollar_of_ends
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.inCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  have hFs : ∀ q, F q = q → F.symm q = q := fun q hq => by
    conv_lhs => rw [← hq]
    exact F.symm_apply_apply q
  let e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier :=
    collarConjDiffeomorph hc hinj F.symm.contMDiff F.contMDiff (R := R)
      (fun q hq => hFs q (hFR q hq)) (fun q hq => hFR q hq) F.symm_apply_apply
      F.apply_symm_apply
  have he : ∀ w, e w = collarConj (shrunkCollar W.inCollar δ) F.symm w := fun _ => rfl
  obtain ⟨hs, ht⟩ := h₁ δ hδ le_rfl F.symm ε
    (fun t p hp => hFs _ (hFin t p hp)) (fun t p hp => hFs _ (hFout t p hp))
  refine ⟨e, min (min ε δ) (δ / 4), δ, lt_min (lt_min hε hδ) (by linarith),
    fun p hp => (he _).trans (hs p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => (he _).trans (ht p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => ?_, fun p => ?_, fun y hy => ?_⟩
  · have hpε : p.1.1 0 < ε := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _))
    have hpδ : p.1.1 0 < δ / 4 := lt_of_lt_of_le hp (min_le_right _ _)
    have hq : ((p.1, φ p.2) : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier).1.1 0 <
        δ / 4 := hpδ
    rw [he, ← shrunkCollar_of_lt (c := W.inCollar) hδ hq, collarConj_apply hinj, ← hF₀ p hpε,
      F.symm_apply_apply, shrunkCollar_of_lt hδ hpδ]
  · rw [he]
    refine collarConj_of_notMem_range ?_ _
    rintro ⟨q, hq⟩
    exact W.inCollar_ne_outCollar _ p hq
  · rw [he]
    refine collarConj_of_notMem_range ?_ _
    rintro ⟨q, rfl⟩
    obtain ⟨q', hq', hq''⟩ := shrunkCollar_mem_image W.inCollar hδ q
    exact hy ⟨q', show halfLineCoord q'.1 ≤ δ from le_of_lt hq', hq''⟩

/-- **Undoing a pseudo-isotopy along the side over `N`.**  The statement of
`Unoriented.BordismB.TwoBordism.exists_diffeomorph_of_pseudoIsotopy_in` for the other side: the
diffeomorphism respects the collars of the source and of the target near the boundary, fixes the
collar of the side over `M`, and moves `W.outCollar (t, χ c)`, for small `t`, to
`W.outCollar (t, c)`; it fixes every point outside the part of the collar of the side over `N`
below some level `r`. -/
theorem exists_diffeomorph_of_pseudoIsotopy_out (W : TwoBordism S T)
    (G : (EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier))
    (χ : (BordismB.cylinder N).carrier → (BordismB.cylinder N).carrier) {ε R : ℝ} (hε : 0 < ε)
    (hG₀ : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, q.1.1 0 < ε →
      G q = (q.1, χ q.2))
    (hGR : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, R ≤ q.1.1 0 → G q = q)
    (hGin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
      G (t, (BordismB.cylinder N).inCollar p) = (t, (BordismB.cylinder N).inCollar p))
    (hGout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
      G (t, (BordismB.cylinder N).outCollar p) = (t, (BordismB.cylinder N).outCollar p)) :
    ∃ (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier)
      (ε' r : ℝ), 0 < ε' ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε' →
        e (W.sourceCollar p) = W.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε' →
        e (W.targetCollar p) = W.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier,
        e (W.inCollar p) = W.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε' →
        e (W.outCollar (p.1, χ p.2)) = W.outCollar p) ∧
      ∀ y, y ∉ W.outCollar '' {q | halfLineCoord q.1 ≤ r} → e y = y := by
  obtain ⟨δ, hδ, h₁⟩ := W.collarConj_shrunkCollar_outCollar_of_ends
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.outCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  have hGs : ∀ q, G q = q → G.symm q = q := fun q hq => by
    conv_lhs => rw [← hq]
    exact G.symm_apply_apply q
  let e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier :=
    collarConjDiffeomorph hc hinj G.symm.contMDiff G.contMDiff (R := R)
      (fun q hq => hGs q (hGR q hq)) (fun q hq => hGR q hq) G.symm_apply_apply
      G.apply_symm_apply
  have he : ∀ w, e w = collarConj (shrunkCollar W.outCollar δ) G.symm w := fun _ => rfl
  obtain ⟨hs, ht⟩ := h₁ δ hδ le_rfl G.symm ε
    (fun t p hp => hGs _ (hGin t p hp)) (fun t p hp => hGs _ (hGout t p hp))
  refine ⟨e, min (min ε δ) (δ / 4), δ, lt_min (lt_min hε hδ) (by linarith),
    fun p hp => (he _).trans (hs p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => (he _).trans (ht p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p => ?_, fun p hp => ?_, fun y hy => ?_⟩
  · rw [he]
    refine collarConj_of_notMem_range ?_ _
    rintro ⟨q, hq⟩
    exact W.inCollar_ne_outCollar p _ hq.symm
  · have hpε : p.1.1 0 < ε := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _))
    have hpδ : p.1.1 0 < δ / 4 := lt_of_lt_of_le hp (min_le_right _ _)
    have hq : ((p.1, χ p.2) : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier).1.1 0 <
        δ / 4 := hpδ
    rw [he, ← shrunkCollar_of_lt (c := W.outCollar) hδ hq, collarConj_apply hinj, ← hG₀ p hpε,
      G.symm_apply_apply, shrunkCollar_of_lt hδ hpδ]
  · rw [he]
    refine collarConj_of_notMem_range ?_ _
    rintro ⟨q, rfl⟩
    obtain ⟨q', hq', hq''⟩ := shrunkCollar_mem_image W.outCollar hδ q
    exact hy ⟨q', show halfLineCoord q'.1 ≤ δ from le_of_lt hq', hq''⟩

/-- **Pseudo-isotopic identifications of the sides give equivalent bordisms.**  Let `ψ : W → W'`
be a diffeomorphism between two bordisms from `S` to `T` which respects the collars of the
source and of the target near the boundary and carries the collars of the sides of `W` to the
collars of the sides of `W'` run through maps `φ` and `χ` of the cylinders over `M` and over
`N`.  If `φ` and `χ` are pseudo-isotopic to the identity relative to the ends, by
diffeomorphisms `F` and `G` of the collar domains which are `(t, c) ↦ (t, φ c)` and
`(t, c) ↦ (t, χ c)` for `t < ε`, the identity for `R ≤ t`, and the identity on the collars of
the ends of the cylinders, then `W` and `W'` are equivalent. -/
theorem equiv_of_pseudoIsotopy {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (F : (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier))
    (G : (EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier))
    (φ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier)
    (χ : (BordismB.cylinder N).carrier → (BordismB.cylinder N).carrier) {ε R : ℝ} (hε : 0 < ε)
    (hF₀ : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, q.1.1 0 < ε →
      F q = (q.1, φ q.2))
    (hFR : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, R ≤ q.1.1 0 → F q = q)
    (hFin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder M).inCollar p) = (t, (BordismB.cylinder M).inCollar p))
    (hFout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder M).outCollar p) = (t, (BordismB.cylinder M).outCollar p))
    (hG₀ : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, q.1.1 0 < ε →
      G q = (q.1, χ q.2))
    (hGR : ∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, R ≤ q.1.1 0 → G q = q)
    (hGin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
      G (t, (BordismB.cylinder N).inCollar p) = (t, (BordismB.cylinder N).inCollar p))
    (hGout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier), p.1.1 0 < ε →
      G (t, (BordismB.cylinder N).outCollar p) = (t, (BordismB.cylinder N).outCollar p))
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (W.targetCollar p) = W'.targetCollar p)
    (hi : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar (p.1, φ p.2))
    (ho : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar (p.1, χ p.2)) : W.Equiv W' := by
  obtain ⟨e₁, ε₁, -, hε₁, h₁s, h₁t, h₁i, h₁o, -⟩ :=
    W'.exists_diffeomorph_of_pseudoIsotopy_in F φ hε hF₀ hFR hFin hFout
  obtain ⟨e₂, ε₂, -, hε₂, h₂s, h₂t, h₂i, h₂o, -⟩ :=
    W'.exists_diffeomorph_of_pseudoIsotopy_out G χ hε hG₀ hGR hGin hGout
  refine ⟨ψ.trans (e₁.trans e₂), min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;>
  have hpε : p.1.1 0 < ε := lt_of_lt_of_le hp (min_le_left _ _) <;>
  have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)) <;>
  have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
  · change e₂ (e₁ (ψ (W.sourceCollar p))) = _
    rw [hs p hpε, h₁s p hp₁, h₂s p hp₂]
  · change e₂ (e₁ (ψ (W.targetCollar p))) = _
    rw [ht p hpε, h₁t p hp₁, h₂t p hp₂]
  · change e₂ (e₁ (ψ (W.inCollar p))) = _
    rw [hi p hpε, h₁i p hp₁, h₂i]
  · change e₂ (e₁ (ψ (W.outCollar p))) = _
    rw [ho p hpε, h₁o, h₂o p hp₂]

end TwoBordism

/-- **A reparametrisation of the segment is pseudo-isotopic to the identity.**  Let `ℓ` be a map
of the segment `[0, 1]` given by a smooth function `L` with positive derivative which is the
identity on `(-∞, δ]` and on `[1 - δ, ∞)`, `δ > 0`.  The map `(u, x) ↦ (ℓ u, x)` of the cylinder
over `A` is pseudo-isotopic to the identity relative to the ends: there is a diffeomorphism `F`
of `[0, ∞) × ([0, 1] × A)` which is `(t, c) ↦ (t, cylinderMap A ℓ c)` for small `t`, the
identity for `2 ≤ t`, and the identity on the collars of the two ends of the cylinder, near the
ends. -/
theorem exists_pseudoIsotopy_cylinderMap (A : ClosedManifold m) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    ∃ (F : (EuclideanHalfSpace 1 × (cylinder A).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (cylinder A).carrier)) (ε : ℝ),
      0 < ε ∧
      (∀ q : EuclideanHalfSpace 1 × (cylinder A).carrier, q.1.1 0 < ε →
        F q = (q.1, cylinderMap A ℓ q.2)) ∧
      (∀ q : EuclideanHalfSpace 1 × (cylinder A).carrier, 2 ≤ q.1.1 0 → F q = q) ∧
      (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × A.carrier), p.1.1 0 < ε →
        F (t, (cylinder A).inCollar p) = (t, (cylinder A).inCollar p)) ∧
      ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × A.carrier), p.1.1 0 < ε →
        F (t, (cylinder A).outCollar p) = (t, (cylinder A).outCollar p) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  obtain ⟨e, he₁, he₂⟩ := exists_segmentTwist_diffeomorph
    (X := EuclideanHalfSpace 1 × (cylinder A).carrier) (c := id)
    (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡∂ (m + 1))) _ ∞).isLocalDiffeomorph injective_id hL hL'
    hδ.le h0 h1 hℓ one_pos
  have hprof : ∀ s : ℝ, 0 ≤ s → _root_.BordismB.collarProfile s ≤ s := fun s hs => by
    unfold _root_.BordismB.collarProfile
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨e, min (1 / 2) δ, lt_min (by norm_num) hδ,
    fun q hq => he₁ q (le_of_lt (lt_of_lt_of_le hq (min_le_left _ _))),
    fun q hq => he₂ q ?_, fun t p hp => he₂ _ ?_, fun t p hp => he₂ _ ?_⟩
  · rintro ⟨q', ⟨hq1, -, -⟩, rfl⟩
    have hq2 : (2 : ℝ) ≤ halfLineCoord q'.1 := hq
    linarith
  · rintro ⟨q', ⟨-, hq2, -⟩, hq'⟩
    have hq'' : q' = (t, (cylinder A).inCollar p) := hq'
    rw [hq'', cylinderDiffeomorph_inCollar, _root_.BordismB.cylinderInCollar_fst] at hq2
    have h3 := hprof _ (halfLineCoord_nonneg p.1)
    have h4 : halfLineCoord p.1 < δ := lt_of_lt_of_le hp (min_le_right _ _)
    linarith
  · rintro ⟨q', ⟨-, -, hq3⟩, hq'⟩
    have hq'' : q' = (t, (cylinder A).outCollar p) := hq'
    rw [hq'', cylinderDiffeomorph_outCollar, _root_.BordismB.cylinderOutCollar_fst] at hq3
    have h3 := hprof _ (halfLineCoord_nonneg p.1)
    have h4 : halfLineCoord p.1 < δ := lt_of_lt_of_le hp (min_le_right _ _)
    linarith

namespace TwoBordism

/-- **The class of a bordism does not depend on the parametrisation of the segments of its
sides.**  Let `ψ : W → W'` be a diffeomorphism between two bordisms from `S` to `T` which
respects the collars of the source and of the target near the boundary, and which carries the
collars of the two sides of `W` to the collars of the sides of `W'` with the segment run through
`ℓ` and `κ`: increasing diffeomorphisms of the segment `[0, 1]`, given by smooth functions `L`
and `K` with positive derivative which are the identity near both ends.  Then `W` and `W'` are
equivalent. -/
theorem equiv_of_cylinderMap {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {L K : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) (hK : ContDiff ℝ ∞ K)
    (hK' : ∀ u, 0 < deriv K u) {δ : ℝ} (hδ : 0 < δ) (hL0 : ∀ u, u ≤ δ → L u = u)
    (hL1 : ∀ u, 1 - δ ≤ u → L u = u) (hK0 : ∀ u, u ≤ δ → K u = u)
    (hK1 : ∀ u, 1 - δ ≤ u → K u = u) {ℓ κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hℓ : ∀ u, (ℓ u : ℝ) = L u) (hκ : ∀ u, (κ u : ℝ) = K u) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (W.targetCollar p) = W'.targetCollar p)
    (hi : ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
      ψ (W.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
        W'.inCollar (t, (cylinderDiffeomorph M).symm (ℓ u, x)))
    (ho : ∀ (t : EuclideanHalfSpace 1) (u : Icc (0 : ℝ) 1) (y : N.carrier), t.1 0 < ε →
      ψ (W.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
        W'.outCollar (t, (cylinderDiffeomorph N).symm (κ u, y))) : W.Equiv W' := by
  obtain ⟨F, ε₁, hε₁, hF₀, hFR, hFin, hFout⟩ :=
    exists_pseudoIsotopy_cylinderMap M hL hL' hδ hL0 hL1 hℓ
  obtain ⟨G, ε₂, hε₂, hG₀, hGR, hGin, hGout⟩ :=
    exists_pseudoIsotopy_cylinderMap N hK hK' hδ hK0 hK1 hκ
  have h₁ : min ε (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : min ε (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine equiv_of_pseudoIsotopy ψ F G (cylinderMap M ℓ) (cylinderMap N κ)
    (lt_min hε (lt_min hε₁ hε₂))
    (fun q hq => hF₀ q (lt_of_lt_of_le hq h₁)) hFR
    (fun t p hp => hFin t p (lt_of_lt_of_le hp h₁))
    (fun t p hp => hFout t p (lt_of_lt_of_le hp h₁))
    (fun q hq => hG₀ q (lt_of_lt_of_le hq h₂)) hGR
    (fun t p hp => hGin t p (lt_of_lt_of_le hp h₂))
    (fun t p hp => hGout t p (lt_of_lt_of_le hp h₂))
    (fun p hp => hs p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => ht p (lt_of_lt_of_le hp (min_le_left _ _)))
    (fun p hp => ?_) (fun p hp => ?_)
  · have h := hi p.1 (cylinderDiffeomorph M p.2).1 (cylinderDiffeomorph M p.2).2
      (lt_of_lt_of_le hp (min_le_left _ _))
    rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
    exact h
  · have h := ho p.1 (cylinderDiffeomorph N p.2).1 (cylinderDiffeomorph N p.2).2
      (lt_of_lt_of_le hp (min_le_left _ _))
    rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
    exact h

end TwoBordism

end BordismB

end

end Unoriented
