/-
Fillings of two closed manifolds with a common piece, glued along the piece.
-/
import Canon.Lemmas.Bordism.P1.BicollarVector
import Canon.Lemmas.Bordism.P1.GluedData
import Canon.Lemmas.Bordism.P1.GluedIntegral
import Canon.Lemmas.Bordism.P1.NormalPair
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws
import Canon.Lemmas.Bordism.SeamOfGluing

/-!
# Fillings of two manifolds with a common piece

The closed three-manifolds `X₁ ∪ Y` and `X₂ ∪ Y` have fillings with tangent data given near the
boundary by trivialisations of the complexified tangent bundles which agree on `Y`.  Glued along
`Y`, the second with the opposite orientation, they fill `X₁ ∪ -X₂`, and the data near the boundary
of the result depend on the trivialisations on `X₁` and `X₂` alone.

## Main definitions

* `BordismB.Bounding.reverse`: a bounding manifold with the opposite orientation.
* `BordismB.coframeAlong`: families of linear maps of the tangent spaces, pulled back.
* `BordismB.Bounding.IsNormalData`: data given near the boundary by a trivialisation.

## Main results

* `BordismB.exists_glued_filling`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace BordismB

/-- A family of linear maps of the tangent spaces, pulled back along a map. -/
def coframeAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ρ : M → E →L[ℝ] V) (f : N → M) (n : N) : E' →L[ℝ] V :=
  (ρ (f n)).comp (show E' →L[ℝ] E from mfderiv J I f n)

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A bounding manifold with the opposite orientation** bounds the opposite of its boundary. -/
def Bounding.reverse (W : Bounding I P o) : Bounding I P (-o) where
  carrier := W.carrier
  orientation := -W.orientation
  collar := W.collar
  isLocalDiffeomorph_collar := W.isLocalDiffeomorph_collar
  injective_collar := W.injective_collar
  reverses_collar := by
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_collar
  boundary_eq := W.boundary_eq

/-- Tangent data on a filling which up to the height `ε` are given by the multiple `c` of the inward
normal and the family `ρ`, and whose form vanishes there. -/
structure Bounding.IsNormalData [FiniteDimensional ℝ G] (W : Bounding I P o)
    (D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)) (c : ℝ)
    (ρ : P → E →L[ℝ] (Fin 3 → ℂ)) (ε : ℝ) : Prop where
  pullsBack : ∀ t x, 0 < t → t < ε → PullsBack (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) D.toPair
    (fun q : ℝ × P => W.collar (halfLineMk q.1, q.2)) (t, x) (normalPair G c (ρ x))
  form_eq_zero : ∀ q, halfLineCoord q.1 < ε → D.form (W.collar q) = 0

variable [FiniteDimensional ℝ G] {W : Bounding I P o}
  {D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)} {c ε : ℝ}
  {ρ : P → E →L[ℝ] (Fin 3 → ℂ)}

/-- Data adapted to a p₁-structure are given by the outward normal and the structure. -/
theorem _root_.Manifold.TangentData.IsAdapted.isNormalData {α : P1Lift o 0}
    {hα : P1Lift.IsSmoothFamily fun _ : ℝ => α} (hD : D.IsAdapted hα ε) :
    W.IsNormalData D (-1) α.coframe ε :=
  ⟨fun _ _ h0 hε => hD.pullsBack_collar h0 hε, fun _ hq => hD.form_eq_zero hq⟩

/-- The opposite bounding manifold, with the sign of the normal changed. -/
theorem Bounding.IsNormalData.reverse (hD : W.IsNormalData D c ρ ε) :
    W.reverse.IsNormalData D.reflect (-c) ρ ε :=
  ⟨fun t x h0 hε => (hD.pullsBack t x h0 hε).reflect, fun q hq =>
    (congrFun D.form_reflect _).trans (hD.form_eq_zero q hq)⟩

/-- Data given near the boundary by a trivialisation, read over a local diffeomorphism. -/
theorem Bounding.IsNormalData.pullsBack_along (hD : W.IsNormalData D c ρ ε)
    {e : N → P} {n : N} (he : IsLocalDiffeomorphAt J I ∞ e n) {t : ℝ} (ht : 0 < t) (htε : t < ε) :
    PullsBack (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) D.toPair
      (fun q : ℝ × N => W.collar (halfLineMk q.1, e q.2)) (t, n)
      (normalPair G c (coframeAlong I J ρ e n)) :=
  PullsBack.normalPair_comp (q := (t, n)) (hD.pullsBack t (e n) ht htε)
    ((W.isLocalDiffeomorphAt_collar_pos (e := id) (q := (t, e n))
      ((Diffeomorph.refl I P ∞).isLocalDiffeomorph _) ht).mdifferentiableAt (by simp)) he

/-- The same with the height reflected. -/
theorem Bounding.IsNormalData.pullsBack_along_neg (hD : W.IsNormalData D c ρ ε)
    {e : N → P} {n : N} (he : IsLocalDiffeomorphAt J I ∞ e n) {t : ℝ} (ht : t < 0) (htε : -ε < t) :
    PullsBack (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) D.toPair
      (fun q : ℝ × N => W.collar (halfLineMk (-q.1), e q.2)) (t, n)
      (normalPair G (-c) (coframeAlong I J ρ e n)) :=
  PullsBack.normalPair_comp_neg (q := (t, n))
    (hD.pullsBack (-t) (e n) (neg_pos.2 ht) (neg_lt.1 htε))
    ((W.isLocalDiffeomorphAt_collar_pos (e := id) (q := (-t, e n))
      ((Diffeomorph.refl I P ∞).isLocalDiffeomorph _) (neg_pos.2 ht)).mdifferentiableAt (by simp))
    he

end Collar

variable {S M₁ M₂ N : ClosedOrientedManifold 2} [IsEmpty M₁.carrier] [IsEmpty M₂.carrier]
  [IsEmpty N.carrier] {X₁ : BordismB M₁ S} {X₂ : BordismB M₂ S} {Y : BordismB S N}
  {C₁ : BordismB M₁ N} {C₂ : BordismB M₂ N}
  {u₁ : X₁.carrier → C₁.carrier} {f₁ : Y.carrier → C₁.carrier}
  {u₂ : X₂.carrier → C₂.carrier} {f₂ : Y.carrier → C₂.carrier}
  {P : BordismB M₁ M₂} {u : X₁.carrier → P.carrier} {v : X₂.carrier → P.carrier}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))]

/-- **Two fillings glued along a common piece.** -/
theorem exists_glued_filling [Nonempty S.carrier] (h₁ : IsGluing X₁ Y C₁ u₁ f₁)
    (h₂ : IsGluing X₂ Y C₂ u₂ f₂) (hP : IsGluing X₁ X₂.reverse P u v)
    (A : Bounding (𝓡∂ 3) C₁.carrier C₁.orientation)
    (B : Bounding (𝓡∂ 3) C₂.carrier (-C₂.orientation))
    (DA : TangentData ((𝓡∂ 1).prod (𝓡∂ 3)) A.carrier ((Fin 4 → ℂ) × G))
    (DB : TangentData ((𝓡∂ 1).prod (𝓡∂ 3)) B.carrier ((Fin 4 → ℂ) × G))
    {ρ₁ : C₁.carrier → EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ)}
    {ρ₂ : C₂.carrier → EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ)} {ε : ℝ} (hε : 0 < ε)
    (hDA : A.IsNormalData DA (-1) ρ₁ ε) (hDB : B.IsNormalData DB 1 ρ₂ ε)
    (hρ₁ : ∀ x, IsSmoothCoframeAt (𝓡∂ 3) ρ₁ x)
    (hi : ∀ x, (complexExtension (Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ))
      (ρ₁ x)).IsInvertible)
    (hρ : ∀ y, coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₁ f₁ y = coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₂ f₂ y) :
    ∃ (Z : Bounding (𝓡∂ 3) P.carrier P.orientation) (i₁ : A.carrier → Z.carrier)
      (i₂ : B.carrier → Z.carrier)
      (p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        (Fin 4 → ℂ) × G) × ((Fin 4 → ℂ) × G →L[ℝ]
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))),
      IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ 3) (A.collar ∘ Prod.map id f₁)
        (B.collar ∘ Prod.map id f₂) A.orientation B.orientation Z.orientation i₁ i₂ ∧
      (∀ x ∉ ((𝓡∂ 1).prod (𝓡∂ 3)).boundary Z.carrier, IsDataAt ((𝓡∂ 1).prod (𝓡∂ 3)) p x) ∧
      Z.HasPushedIntegral p (integral ((𝓡∂ 1).prod (𝓡∂ 3)) A.orientation DA.form +
        integral ((𝓡∂ 1).prod (𝓡∂ 3)) B.orientation DB.form) ∧
      ∃ δ : ℝ, 0 < δ ∧ IsReadNear (𝓡 2) X₁.outCollar X₂.outCollar u v
        (fun r => normalPair G (-1)
          (coframeAlong (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ρ₁ (bicollar X₁ Y u₁ f₁) r.2))
        (fun r => normalPair G 1
          (coframeAlong (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ρ₂ (bicollar X₂ Y u₂ f₂) r.2))
        (fun r => normalPair G (-1) (coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₁ u₁ r.2))
        (fun r => normalPair G 1 (coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₂ u₂ r.2)) Z p δ := by
  have hbP : BoundarylessManifold (𝓡∂ 3) P.carrier := by
    refine ⟨fun x => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
      fun hx => ?_⟩
    rcases P.boundary_eq.le hx with ⟨q, -, -⟩ | ⟨q, -, -⟩ <;> exact isEmptyElim q.2
  have hbY : (𝓡∂ 3).boundary Y.carrier = Y.inCollar '' {p | p.1.1 0 = 0} := by
    rw [Y.boundary_eq]
    exact union_eq_left.2 (by rintro _ ⟨q, -, -⟩; exact isEmptyElim q.2)
  have h₂' := BordismPresentation.isSeamGluing_swap
    (BordismPresentation.isSeamGluing_neg h₂.isSeamGluing)
  have hf₁ : ∀ y ∉ (𝓡∂ 3).boundary Y.carrier, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f₁ y :=
    fun y hy => (h₁.isSeamGluing.2.2.2.2.1 y (hbY ▸ hy)).1
  have hf₂ : ∀ y ∉ (𝓡∂ 3).boundary Y.carrier, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f₂ y :=
    fun y hy => (h₂.isSeamGluing.2.2.2.2.1 y (hbY ▸ hy)).1
  obtain ⟨Z, i₁, i₂, p, hZ, hp, hpA, hpB, δ, hδ, hr⟩ := exists_glued_data h₁.isSeamGluing h₂' rfl
    hP.isSeamGluing X₁.isLocalDiffeomorph_outCollar X₁.injective_outCollar
    X₂.isLocalDiffeomorph_outCollar X₂.injective_outCollar Y.isLocalDiffeomorph_inCollar
    Y.injective_inCollar hbY (fun _ => inferInstance) A B DA DB hε
    (σ := fun q => normalPair G (-1) (coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₁ f₁ q.2))
    (θA := fun r => normalPair G (-1)
      (coframeAlong (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ρ₁ (bicollar X₁ Y u₁ f₁) r.2))
    (θB := fun r => normalPair G 1
      (coframeAlong (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ρ₂ (bicollar X₂ Y u₂ f₂) r.2))
    (τU := fun r => normalPair G (-1) (coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₁ u₁ r.2))
    (τV := fun r => normalPair G 1 (coframeAlong (𝓡∂ 3) (𝓡∂ 3) ρ₂ u₂ r.2))
    (fun s y hy _ => isDataAt_normalPair (q := (s, y)) G (neg_ne_zero.2 one_ne_zero)
      ((hρ₁ (f₁ y)).comp_mfderiv (hf₁ y hy).contMDiffAt) (by
        filter_upwards [(ModelWithCorners.isClosed_boundary
          (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.mem_nhds hy] with z hz
        obtain ⟨e, he⟩ := isInvertible_mfderiv (hf₁ z hz)
        rw [coframeAlong, ← he, complexExtension_comp]
        exact (hi _).comp ⟨e.prodCongr e, rfl⟩))
    (fun s y hy hs hsε => hDA.pullsBack_along (hf₁ y hy) hs hsε)
    (fun s y hy hs hs0 => by
      have h := hDB.pullsBack_along_neg (hf₂ y hy) hs0 hs
      rwa [← hρ y] at h)
    (fun t s y ht htε _ => hDA.pullsBack_along (h₁.isLocalDiffeomorph_bicollar (s, y)) ht
      htε)
    (fun t s y ht htε _ => by
      have h := hDB.pullsBack_along (h₂.isLocalDiffeomorph_bicollar (s, y)) ht htε
      refine h.congr (Eventually.of_forall fun r => ?_)
      rw [BordismPresentation.seamBicollar_swap h₂.isSeamGluing]
      simp only [neg_neg]
      rfl)
    (fun t w hw ht htε => hDA.pullsBack_along
      (h₁.isSeamGluing.2.2.2.1 w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩).1 ht htε)
    (fun t w hw ht htε => hDB.pullsBack_along
      (h₂.isSeamGluing.2.2.2.1 w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩).1 ht htε)
  exact ⟨Z, i₁, i₂, p, hZ, hp, hZ.hasPushedIntegral DA DB hpA hpB hε hDA.form_eq_zero
    hDB.form_eq_zero, δ, hδ, hr⟩

end BordismB

end
