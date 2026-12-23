/-
Tangent data on a gluing along a piece of the boundary.
-/
import Canon.Bordism.SignatureGluing.Piece
import Canon.Lemmas.Bordism.P1.PairPullback
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# Tangent data on a piece gluing

Two bounding manifolds are glued along a piece of their boundaries, with a crease along the edge of
the piece.  Tangent data on them which near the piece are pulled back from one family on the product
of the line and the piece glue to local tangent data on the interior of the result.

## Main results

* `BordismB.IsPieceGluing.exists_isDataAt`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace BordismB

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {e : F → P} {q : ℝ × F}

/-- Positive reals as heights, over a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_halfLineMk_prod (he : IsLocalDiffeomorphAt J I ∞ e q.2)
    (hq : 0 < q.1) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) ∞
      (fun q : ℝ × F => (halfLineMk q.1, e q.2)) q := by
  have h1 := isLocalDiffeomorphAt_prod_halfLineMk_add (J := J) (N := F) (a := 0) (p := q)
    (by simpa using hq)
  have h2 := h1.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
    (halfLineMk (0 + q.1))).prodMap he)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 (Eventually.of_forall fun r => ?_)
  simp

/-- The collar over a piece of the boundary, on the side of positive heights. -/
theorem Bounding.isLocalDiffeomorphAt_collar_pos (W : Bounding I P o)
    (he : IsLocalDiffeomorphAt J I ∞ e q.2) (hq : 0 < q.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) ∞
      (fun q : ℝ × F => W.collar (halfLineMk q.1, e q.2)) q :=
  (isLocalDiffeomorphAt_halfLineMk_prod he hq).comp _ _ (W.isLocalDiffeomorph_collar _)

/-- The collar over a piece of the boundary, with the heights reversed. -/
theorem Bounding.isLocalDiffeomorphAt_collar_neg (W : Bounding I P o)
    (he : IsLocalDiffeomorphAt J I ∞ e q.2) (hq : q.1 < 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) ∞
      (fun q : ℝ × F => W.collar (halfLineMk (-q.1), e q.2)) q := by
  have h1 := isLocalDiffeomorphAt_prod_halfLineMk_sub (J := J) (N := F) (a := 0) (p := q) hq
  have h2 := h1.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
    (halfLineMk (0 - q.1))).prodMap he)
  have h3 := h2.comp _ _ (W.isLocalDiffeomorph_collar _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 (Eventually.of_forall fun r => ?_)
  simp

end Collar

namespace IsPieceGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {oA : Manifold.Orientation I PA}
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H PB] [IsManifold I ∞ PB]
  {oB : Manifold.Orientation I PB}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {A : Bounding I PA oA} {B : Bounding I PB oB} {Z : Bounding I P o} {e : F → PA} {e' : F → PB}
  {j : A.carrier → Z.carrier} {j' : B.carrier → Z.carrier}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Data on a gluing along a piece.**  Data on two bounding manifolds which near the interior of
the piece are pulled back from one family `σ` on `ℝ × F`, the first manifold on the side `0 < s`,
glue on the interior of the result. -/
theorem exists_isDataAt
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (A.collar ∘ Prod.map id e) (B.collar ∘ Prod.map id e')
      A.orientation B.orientation Z.orientation j j')
    (he : Injective e) (he' : Injective e')
    (hel : ∀ y ∉ J.boundary F, IsLocalDiffeomorphAt J I ∞ e y)
    (hel' : ∀ y ∉ J.boundary F, IsLocalDiffeomorphAt J I ∞ e' y)
    (hedge : ∀ y ∈ J.boundary F,
      j (A.collar (halfLineMk 0, e y)) ∈ ((𝓡∂ 1).prod I).boundary Z.carrier)
    (DA : TangentData ((𝓡∂ 1).prod I) A.carrier V) (DB : TangentData ((𝓡∂ 1).prod I) B.carrier V)
    {σ : ℝ × F → (ℝ × E' →L[ℝ] V) × (V →L[ℝ] ℝ × E')} {ε : ℝ} (hε : 0 < ε)
    (hσ : ∀ s y, y ∉ J.boundary F → |s| < ε → IsDataAt (𝓘(ℝ, ℝ).prod J) σ (s, y))
    (hσA : ∀ s y, y ∉ J.boundary F → 0 < s → s < ε →
      PullsBack (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) DA.toPair
        (fun q : ℝ × F => A.collar (halfLineMk q.1, e q.2)) (s, y) (σ (s, y)))
    (hσB : ∀ s y, y ∉ J.boundary F → -ε < s → s < 0 →
      PullsBack (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) DB.toPair
        (fun q : ℝ × F => B.collar (halfLineMk (-q.1), e' q.2)) (s, y) (σ (s, y))) :
    ∃ p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] V) ×
        (V →L[ℝ] EuclideanSpace ℝ (Fin 1) × E),
      (∀ x ∉ ((𝓡∂ 1).prod I).boundary Z.carrier, IsDataAt ((𝓡∂ 1).prod I) p x) ∧
      (∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
        PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p j a (DA.toPair a)) ∧
      ∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
        PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p j' b (DB.toPair b) := by
  classical
  have hcE : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hcE' : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨-, ⟨hji, hji'⟩, ⟨hcov, hglue⟩, hjl, hjl', hbi, -⟩ := hj
  have hzero : ∀ z : EuclideanHalfSpace 1, z.1 0 = 0 → z = halfLineMk 0 := fun z hz =>
    halfLine_ext (hz.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
  have hfaceA : ∀ y, A.collar (halfLineMk 0, e y) ∈ ((𝓡∂ 1).prod I).boundary A.carrier := fun y =>
    A.boundary_eq ▸ ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hfaceB : ∀ y, B.collar (halfLineMk 0, e' y) ∈ ((𝓡∂ 1).prod I).boundary B.carrier := fun y =>
    B.boundary_eq ▸ ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hcA : ∀ s : ℝ, 0 < s → ∀ y, A.collar (halfLineMk s, y) ∉
      ((𝓡∂ 1).prod I).boundary A.carrier := fun s hs y h => by
    rw [A.boundary_eq] at h
    obtain ⟨r, hr, hrs⟩ := h
    have h1 := congrArg (fun z => halfLineCoord z.1) (A.injective_collar hrs)
    simp only [show halfLineCoord r.1 = 0 from hr, halfLineCoord_mk_of_nonneg hs.le] at h1
    exact hs.ne h1
  have hcB : ∀ s : ℝ, 0 < s → ∀ y, B.collar (halfLineMk s, y) ∉
      ((𝓡∂ 1).prod I).boundary B.carrier := fun s hs y h => by
    rw [B.boundary_eq] at h
    obtain ⟨r, hr, hrs⟩ := h
    have h1 := congrArg (fun z => halfLineCoord z.1) (B.injective_collar hrs)
    simp only [show halfLineCoord r.1 = 0 from hr, halfLineCoord_mk_of_nonneg hs.le] at h1
    exact hs.ne h1
  have hA : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j a := fun a ha => (hjl a (by
    rintro ⟨⟨z, y⟩, hz, rfl⟩
    obtain rfl := hzero z hz
    exact ha (hfaceA y))).1
  have hB : ∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j' b := fun b hb => (hjl' b (by
    rintro ⟨⟨z, y⟩, hz, rfl⟩
    obtain rfl := hzero z hz
    exact hb (hfaceB y))).1
  -- the two-sided collar of the piece, the first manifold on the side `0 < s`
  set β : ℝ × F → Z.carrier := fun q =>
    seamBicollar (A.collar ∘ Prod.map id e) (B.collar ∘ Prod.map id e') j j' (-q.1, q.2)
  have hβA : ∀ q : ℝ × F, 0 ≤ q.1 → β q = j (A.collar (halfLineMk q.1, e q.2)) := fun q hq => by
    simp [β, seamBicollar, hq]
  have hβB : ∀ q : ℝ × F, q.1 < 0 → β q = j' (B.collar (halfLineMk (-q.1), e' q.2)) :=
    fun q hq => by simp [β, seamBicollar, not_le.2 hq]
  have hβi : Injective β := by
    have h1 : ∀ q r : ℝ × F, 0 ≤ q.1 → r.1 < 0 → β q ≠ β r := fun q r hq hr h => by
      rw [hβA q hq, hβB r hr] at h
      obtain ⟨y, -, hy⟩ := (hglue _ _).1 h
      have h2 := congrArg (fun z => halfLineCoord z.1) (B.injective_collar hy)
      simp only [Prod.map, id, halfLineCoord_mk_of_nonneg le_rfl,
        halfLineCoord_mk_of_nonneg (neg_pos.2 hr).le] at h2
      linarith
    intro q r h
    rcases le_or_gt 0 q.1 with hq | hq <;> rcases le_or_gt 0 r.1 with hr | hr
    · rw [hβA q hq, hβA r hr] at h
      obtain ⟨h3, h4⟩ := Prod.mk.inj (A.injective_collar (hji h))
      refine Prod.ext ?_ (he h4)
      rw [← halfLineCoord_mk_of_nonneg hq, h3, halfLineCoord_mk_of_nonneg hr]
    · exact absurd h (h1 q r hq hr)
    · exact absurd h.symm (h1 r q hr hq)
    · rw [hβB q hq, hβB r hr] at h
      obtain ⟨h3, h4⟩ := Prod.mk.inj (B.injective_collar (hji' h))
      refine Prod.ext (neg_injective ?_) (he' h4)
      rw [← halfLineCoord_mk_of_nonneg (neg_pos.2 hq).le, h3,
        halfLineCoord_mk_of_nonneg (neg_pos.2 hr).le]
  let S : Set (ℝ × F) := {q | q.2 ∉ J.boundary F ∧ |q.1| < ε ∧
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) ∞ β q}
  set O : Set (ℝ × F) := interior S
  have hO : ∀ q ∈ O, q.2 ∉ J.boundary F ∧ |q.1| < ε ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) ∞ β q := fun q hq =>
    (interior_subset hq : q ∈ S)
  have hO0 : ∀ y ∉ J.boundary F, ((0 : ℝ), y) ∈ O := fun y hy => by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) ((𝓡∂ 1).prod I) ∞ β (0, y) := by
      let ρ : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × F) :=
        (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl J F ∞)
      exact (ρ.isLocalDiffeomorph (0, y)).comp _ _ (by
        rw [show ρ (0, y) = (0, y) from Prod.ext neg_zero rfl]
        exact hbi y hy)
    obtain ⟨Φ, hΦ, hΦβ⟩ := h1
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Φ.open_source.mem_nhds hΦ,
      ((ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.preimage
        continuous_snd).mem_nhds hy,
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
        (show |((0 : ℝ), y).1| < ε by simpa using hε)] with q hq hqy hqε
    exact ⟨hqy, hqε, Φ, hq, hΦβ⟩
  obtain ⟨hoA, pA, hpA⟩ := exists_isDataAt_push (J := (𝓡∂ 1).prod I) (h := j)
    (I := (𝓡∂ 1).prod I) (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl
    hA hji.injOn fun a _ => DA.isDataAt_toPair a
  obtain ⟨hoB, pB, hpB⟩ := exists_isDataAt_push (J := (𝓡∂ 1).prod I) (h := j')
    (I := (𝓡∂ 1).prod I) (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl
    hB hji'.injOn fun a _ => DB.isDataAt_toPair a
  obtain ⟨hoF, pF, hpF⟩ := exists_isDataAt_push (J := (𝓡∂ 1).prod I) (h := β) (O := O)
    isOpen_interior (fun q hq => (hO q hq).2.2) hβi.injOn
    fun q hq => hσ q.1 q.2 (hO q hq).1 (hO q hq).2.1
  have hAB : ∀ x ∈ j '' (((𝓡∂ 1).prod I).boundary A.carrier)ᶜ, x ∉ range j' := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb⟩
    obtain ⟨y, rfl, -⟩ := (hglue _ _).1 hb.symm
    exact ha (hfaceA y)
  have hBA : ∀ x ∈ j' '' (((𝓡∂ 1).prod I).boundary B.carrier)ᶜ, x ∉ range j := by
    rintro _ ⟨b, hb, rfl⟩ ⟨a, ha⟩
    obtain ⟨y, -, rfl⟩ := (hglue _ _).1 ha
    exact hb (hfaceB y)
  set p := (j '' (((𝓡∂ 1).prod I).boundary A.carrier)ᶜ).piecewise pA
    ((j' '' (((𝓡∂ 1).prod I).boundary B.carrier)ᶜ).piecewise pB pF)
  have hp₁ : ∀ x ∈ j '' (((𝓡∂ 1).prod I).boundary A.carrier)ᶜ, p x = pA x := fun x hx =>
    piecewise_eq_of_mem _ _ _ hx
  have hp₂ : ∀ x ∈ j' '' (((𝓡∂ 1).prod I).boundary B.carrier)ᶜ, p x = pB x := fun x hx =>
    (piecewise_eq_of_notMem _ _ _ fun h => hBA x hx (image_subset_range _ _ h)).trans
      (piecewise_eq_of_mem _ _ _ hx)
  have hp₃ : ∀ x ∈ β '' O, p x = pF x := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hqF, hqε, hqβ⟩ := hO q hq
    have hqF' := (hpF q hq).2
    rcases lt_trichotomy q.1 0 with h | h | h
    · have hb : B.collar (halfLineMk (-q.1), e' q.2) ∉ ((𝓡∂ 1).prod I).boundary B.carrier :=
        hcB _ (neg_pos.2 h) _
      have hval : β q = j' (B.collar (halfLineMk (-q.1), e' q.2)) := hβB q h
      rw [hp₂ _ ⟨_, hb, hval.symm⟩]
      have h1 := (hσB q.1 q.2 hqF (abs_lt.1 hqε).1 h).comp (hpB _ hb).2
        ((B.isLocalDiffeomorphAt_collar_neg (hel' _ hqF) h).mdifferentiableAt (by simp))
        ((hB _ hb).mdifferentiableAt (by simp))
      have h2 := h1.congr (g := β) (by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with r hr
        exact (hβB r hr).symm)
      exact h2.eq_of_surjective hqF' (isInvertible_mfderiv hqβ).surjective
    · have hval : β q = j (A.collar (halfLineMk q.1, e q.2)) := hβA q h.ge
      rw [h] at hval
      refine (piecewise_eq_of_notMem _ _ _ ?_).trans (piecewise_eq_of_notMem _ _ _ fun hx =>
        hBA _ hx (hval ▸ mem_range_self _))
      rintro ⟨a, ha, haq⟩
      exact ha (hji (haq.trans hval) ▸ hfaceA q.2)
    · have ha : A.collar (halfLineMk q.1, e q.2) ∉ ((𝓡∂ 1).prod I).boundary A.carrier :=
        hcA _ h _
      have hval : β q = j (A.collar (halfLineMk q.1, e q.2)) := hβA q h.le
      rw [hp₁ _ ⟨_, ha, hval.symm⟩]
      have h1 := (hσA q.1 q.2 hqF h (abs_lt.1 hqε).2).comp (hpA _ ha).2
        ((A.isLocalDiffeomorphAt_collar_pos (hel _ hqF) h).mdifferentiableAt (by simp))
        ((hA _ ha).mdifferentiableAt (by simp))
      have h2 := h1.congr (g := β) (by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with r hr
        exact (hβA r (le_of_lt hr)).symm)
      exact h2.eq_of_surjective hqF' (isInvertible_mfderiv hqβ).surjective
  refine ⟨p, fun x hx => ?_, fun a ha => ?_, fun b hb => ?_⟩
  · by_cases hxA : x ∈ j '' (((𝓡∂ 1).prod I).boundary A.carrier)ᶜ
    · obtain ⟨a, ha, rfl⟩ := id hxA
      exact (hpA a ha).1.congr (eventually_of_mem (hoA.mem_nhds hxA) fun y hy => (hp₁ y hy).symm)
    by_cases hxB : x ∈ j' '' (((𝓡∂ 1).prod I).boundary B.carrier)ᶜ
    · obtain ⟨b, hb, rfl⟩ := id hxB
      exact (hpB b hb).1.congr (eventually_of_mem (hoB.mem_nhds hxB) fun y hy => (hp₂ y hy).symm)
    have hxF : ∃ y, β (0, y) = x := by
      rcases hcov.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a ∈ ((𝓡∂ 1).prod I).boundary A.carrier := not_not.1 fun h => hxA ⟨a, h, rfl⟩
        have ha' : a ∈ (A.collar ∘ Prod.map id e) '' {q | q.1.1 0 = 0} := not_not.1 fun h =>
          hx (((hjl a h).1.isBoundaryPoint_iff (by simp)).1 ha)
        obtain ⟨⟨z, y⟩, hz, rfl⟩ := ha'
        obtain rfl := hzero z hz
        exact ⟨y, hβA _ le_rfl⟩
      · have hb : b ∈ ((𝓡∂ 1).prod I).boundary B.carrier := not_not.1 fun h => hxB ⟨b, h, rfl⟩
        have hb' : b ∈ (B.collar ∘ Prod.map id e') '' {q | q.1.1 0 = 0} := not_not.1 fun h =>
          hx (((hjl' b h).1.isBoundaryPoint_iff (by simp)).1 hb)
        obtain ⟨⟨z, y⟩, hz, rfl⟩ := hb'
        obtain rfl := hzero z hz
        exact ⟨y, (hβA _ le_rfl).trans ((hglue _ _).2 ⟨y, rfl, rfl⟩)⟩
    obtain ⟨y, rfl⟩ := hxF
    have hy : y ∉ J.boundary F := fun h => hx (by
      rw [hβA _ le_rfl]
      exact hedge y h)
    exact (hpF _ (hO0 y hy)).1.congr (eventually_of_mem (hoF.mem_nhds ⟨_, hO0 y hy, rfl⟩)
      fun z hz => (hp₃ z hz).symm)
  · exact (hpA a ha).2.congr_value (hp₁ _ ⟨a, ha, rfl⟩).symm
  · exact (hpB b hb).2.congr_value (hp₂ _ ⟨b, hb, rfl⟩).symm

end IsPieceGluing

end BordismB

end
