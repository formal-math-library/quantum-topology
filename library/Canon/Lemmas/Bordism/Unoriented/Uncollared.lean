/-
Unoriented bordisms with identified boundary and no collars, and the bordism category.
-/
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.MeetingCollars
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.EquationBicollar
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.PieceCollar

/-!
# The unoriented bordism category without collars

Calaque and Scheimbauer define the category of bordisms without collars (Definition 8.18).  A
bordism from `M` to `N` is a compact manifold with a diffeomorphism of its boundary with `M ⊔ N`, a
morphism is a diffeomorphism class of bordisms, composition is gluing along the common end, and the
identity of `M` is the class of the cylinder `M × [0, 1]`.  The bordisms `Unoriented.BordismB M N`,
whose classes are the morphisms of the category `Unoriented.BordismB.ClosedManifold.category`, carry
collars.  This file proves that the two categories agree.

A gluing has any smooth structure for which the two pieces are smoothly embedded.  To give the
pieces fitting collars, one takes an equation of the common end and flows along a field on which it
grows with speed one.

## Main definitions

* `Unoriented.UncollaredBordism M N`: a bordism without collars.
* `Unoriented.UncollaredBordism.IsGluing`: a bordism is the union of two with a common end.
* `Unoriented.UncollaredBordism.toHom`: the morphism of the bordism category given by a bordism
  without collars.

## Main results

* `Unoriented.UncollaredBordism.exists_toHom_uncollared`: the bordism category is that of the
  source.
-/

open scoped Manifold ContDiff
open CategoryTheory Filter Function Manifold Set Topology

noncomputable section

variable {m : ℕ}

/-- The inclusion of the boundary of a manifold is a smooth immersion. -/
theorem Manifold.contMDiff_boundary_val (A : Type*) [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) A] [IsManifold (𝓡∂ (m + 1)) ∞ A] :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary A) :=
      BoundaryChart.boundaryChartedSpace (m + 1) A
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Subtype.val : (𝓡∂ (m + 1)).boundary A → A) ∧
      ∀ x, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1))
        (Subtype.val : (𝓡∂ (m + 1)).boundary A → A) x) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary A) :=
    BoundaryChart.boundaryChartedSpace (m + 1) A
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace (m + 1) A
  refine ⟨BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs, fun x v w hvw => ?_⟩
  have h := (BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs x v).symm.trans
    (hvw.trans (BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs x w))
  exact (BoundaryChartChange.dropZero_insertZero (n := m + 1) v).symm.trans
    ((congrArg (BoundaryStatement.dropZero (m + 1)) h).trans
      (BoundaryChartChange.dropZero_insertZero (n := m + 1) w))

namespace Unoriented

open _root_.Unoriented.BordismB (ClosedManifold)

/-- A bordism from `M` to `N` without collars: a compact manifold `W` with boundary, together with a
specified diffeomorphism of `M ⊔ N` with the boundary of `W`. -/
structure UncollaredBordism (M N : ClosedManifold m) where
  /-- The set of points of the bordism. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (m + 1)) carrier]
  [isManifold : IsManifold (𝓡∂ (m + 1)) ∞ carrier]
  /-- The specified diffeomorphism of `M ⊔ N` with the boundary, a manifold with the restricted
  charts. -/
  boundaryDiffeo :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary carrier) :=
      BoundaryChart.boundaryChartedSpace (m + 1) carrier
    (M.carrier ⊕ N.carrier) ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (𝓡∂ (m + 1)).boundary carrier

namespace UncollaredBordism

variable {M N P : ClosedManifold m}

instance (V : UncollaredBordism M N) : TopologicalSpace V.carrier := V.topologicalSpace

instance (V : UncollaredBordism M N) : T2Space V.carrier := V.t2Space

instance (V : UncollaredBordism M N) : CompactSpace V.carrier := V.compactSpace

instance (V : UncollaredBordism M N) : ChartedSpace (EuclideanHalfSpace (m + 1)) V.carrier :=
  V.chartedSpace

instance (V : UncollaredBordism M N) : IsManifold (𝓡∂ (m + 1)) ∞ V.carrier := V.isManifold

variable (V : UncollaredBordism M N)

/-- The inclusion of the two ends `M ⊔ N` in a bordism from `M` to `N`. -/
def incl (x : M.carrier ⊕ N.carrier) : V.carrier :=
  V.boundaryDiffeo x

/-- The two ends fill the boundary. -/
theorem range_incl : range V.incl = (𝓡∂ (m + 1)).boundary V.carrier := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary V.carrier) :=
    BoundaryChart.boundaryChartedSpace (m + 1) V.carrier
  exact (V.boundaryDiffeo.surjective.range_comp Subtype.val).trans Subtype.range_val

/-- The inclusion of the two ends is injective. -/
theorem injective_incl : Injective V.incl := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary V.carrier) :=
    BoundaryChart.boundaryChartedSpace (m + 1) V.carrier
  exact Subtype.val_injective.comp V.boundaryDiffeo.injective

/-- The inclusion of the two ends is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ V.incl := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary V.carrier) :=
    BoundaryChart.boundaryChartedSpace (m + 1) V.carrier
  exact (contMDiff_boundary_val V.carrier).1.comp V.boundaryDiffeo.contMDiff

/-- The inclusion of the two ends is an immersion. -/
theorem injective_mfderiv_incl (x : M.carrier ⊕ N.carrier) :
    Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) V.incl x) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary V.carrier) :=
    BoundaryChart.boundaryChartedSpace (m + 1) V.carrier
  obtain ⟨h1, h2⟩ := contMDiff_boundary_val (m := m) V.carrier
  have h := mfderiv_comp x (h1.mdifferentiable (by simp) _)
    (V.boundaryDiffeo.mdifferentiable (by simp) x)
  exact h ▸ (h2 _).comp (V.boundaryDiffeo.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- **Collars of the ends**: with any two collars of its ends a bordism is a collared one. -/
theorem exists_bordismB_of_collars {c : EuclideanHalfSpace 1 × M.carrier → V.carrier}
    {d : EuclideanHalfSpace 1 × N.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ d) (hdi : Injective d)
    (hc0 : ∀ x, c (halfLineMk 0, x) = V.incl (Sum.inl x))
    (hd0 : ∀ y, d (halfLineMk 0, y) = V.incl (Sum.inr y)) :
    ∃ W : BordismB M N, ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier, ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε → ψ (W.inCollar p) = c p) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε → ψ (W.outCollar p) = d p := by
  refine BordismB.exists_eq_collars_near_boundary hc hci hd hdi (fun x y h => ?_) ?_
  · rw [hc0, hd0] at h
    exact Sum.inl_ne_inr (V.injective_incl h)
  · rw [← V.range_incl]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x | y, rfl⟩
      · exact Or.inl ⟨(halfLineMk 0, x), by simp [halfLineMk], hc0 x⟩
      · exact Or.inr ⟨(halfLineMk 0, y), by simp [halfLineMk], hd0 y⟩
    · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
      obtain rfl := (BordismB.halfLine_coord_eq_zero_iff t).1 ht
      exact ⟨_, (hc0 x).symm⟩
    · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
      obtain rfl := (BordismB.halfLine_coord_eq_zero_iff t).1 ht
      exact ⟨_, (hd0 y).symm⟩

/-- The ends have collars. -/
theorem exists_collars : (∃ c : EuclideanHalfSpace 1 × M.carrier → V.carrier,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
        ∀ x, c (halfLineMk 0, x) = V.incl (Sum.inl x)) ∧
    ∃ d : EuclideanHalfSpace 1 × N.carrier → V.carrier,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ d ∧ Injective d ∧
        ∀ y, d (halfLineMk 0, y) = V.incl (Sum.inr y) := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding V.contMDiff_incl V.injective_incl
    (fun x => V.range_incl.subset (mem_range_self x)) V.injective_mfderiv_incl
  have h := isLocalDiffeomorph_sum_iff.1 fun q =>
    ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
      ∞).symm.isLocalDiffeomorph q).comp (𝓡∂ (m + 1)) V.carrier (hc _)
  exact ⟨⟨_, h.1, hci.comp (injective_id.prodMap Sum.inl_injective), fun _ => hc0 _⟩,
    _, h.2, hci.comp (injective_id.prodMap Sum.inr_injective), fun _ => hc0 _⟩

/-- The collared bordism `W` is, without its collars, the bordism `V`. -/
def IsUnderlying (W : BordismB M N) : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier, ∀ x, ψ (W.boundaryMap x) = V.incl x

/-- Every bordism has collars. -/
theorem exists_isUnderlying : ∃ W : BordismB M N, V.IsUnderlying W := by
  obtain ⟨⟨c, hc, hci, hc0⟩, d, hd, hdi, hd0⟩ := V.exists_collars
  obtain ⟨W, ψ, ε, hε, h1, h2⟩ := V.exists_bordismB_of_collars hc hci hd hdi hc0 hd0
  refine ⟨W, ψ, ?_⟩
  rintro (x | y)
  · exact (h1 _ (by simpa [halfLineMk] using hε)).trans (hc0 x)
  · exact (h2 _ (by simpa [halfLineMk] using hε)).trans (hd0 y)

/-- Every collared bordism has an underlying bordism without collars. -/
theorem exists_isUnderlying_of_bordismB (W : BordismB M N) :
    ∃ V : UncollaredBordism M N, V.IsUnderlying W := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W.carrier) :=
    BoundaryChart.boundaryChartedSpace (m + 1) W.carrier
  obtain ⟨h1, h2⟩ := contMDiff_boundary_val (m := m) W.carrier
  have hW : W.boundaryMap = elimCollar W.inCollar W.outCollar ∘ fun z => (halfLineMk 0, z) :=
    funext (by rintro (x | y) <;> rfl)
  have hs : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ W.boundaryMap :=
    hW ▸ W.isLocalDiffeomorph_collar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : ∀ x, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.boundaryMap x) := fun x v w h => by
    have hc := W.isLocalDiffeomorph_collar (halfLineMk 0, x)
    have hι : HasMFDerivAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m))
        (fun y : M.carrier ⊕ N.carrier => (halfLineMk 0, y)) x _ :=
      (hasMFDerivAt_const (I := 𝓡 m) (I' := 𝓡∂ 1) (halfLineMk 0) x).prodMk
        (hasMFDerivAt_id (I := 𝓡 m) x)
    rw [hW, ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp x hι).mfderiv] at h
    exact congrArg Prod.snd ((hc.mfderivToContinuousLinearEquiv (by simp)).injective h)
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq hs h1
    (hs.continuous.isClosedEmbedding W.injective_boundaryMap).isEmbedding .subtypeVal hd h2
    (W.range_boundaryMap.trans Subtype.range_val.symm)
  exact ⟨⟨W.carrier, e⟩, Diffeomorph.refl _ _ _, fun x => (he x).symm⟩

/-- The bordism `X` is the gluing `V₁ ⊔_N V₂`: it is the union of `V₁` and `V₂`, embedded by smooth
maps with invertible differentials, which meet in `N`, and its ends are the incoming end of `V₁` and
the outgoing end of `V₂`.  Nothing is asked of the smooth structure across `N`. -/
def IsGluing (V₁ : UncollaredBordism M N) (V₂ : UncollaredBordism N P)
    (X : UncollaredBordism M P) : Prop :=
  ∃ (j₁ : V₁.carrier → X.carrier) (j₂ : V₂.carrier → X.carrier),
    (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ ∧ Injective j₁ ∧
      ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w)) ∧
    (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧ Injective j₂ ∧
      ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w)) ∧
    range j₁ ∪ range j₂ = univ ∧
    (∀ a b, j₁ a = j₂ b ↔ ∃ y, V₁.incl (Sum.inr y) = a ∧ V₂.incl (Sum.inl y) = b) ∧
    (∀ x, j₁ (V₁.incl (Sum.inl x)) = X.incl (Sum.inl x)) ∧
    ∀ z, j₂ (V₂.incl (Sum.inr z)) = X.incl (Sum.inr z)

/-- **The collars of a gluing**: the pieces of a gluing have collars which fit. -/
theorem IsGluing.exists_isGluing {V₁ : UncollaredBordism M N} {V₂ : UncollaredBordism N P}
    {X : UncollaredBordism M P} (h : V₁.IsGluing V₂ X) :
    ∃ (W₁ : BordismB M N) (W₂ : BordismB N P) (Y : BordismB M P) (j₁ : W₁.carrier → Y.carrier)
      (j₂ : W₂.carrier → Y.carrier), V₁.IsUnderlying W₁ ∧ V₂.IsUnderlying W₂ ∧
        X.IsUnderlying Y ∧ BordismB.IsGluing W₁ W₂ Y j₁ j₂ := by
  obtain ⟨j₁, j₂, ⟨hs₁, hi₁, hd₁⟩, ⟨hs₂, hi₂, hd₂⟩, hu, he, hin, hout⟩ := h
  have hseam : ∀ y, j₁ (V₁.incl (Sum.inr y)) = j₂ (V₂.incl (Sum.inl y)) := fun y =>
    (he _ _).2 ⟨y, rfl, rfl⟩
  -- the seam lies in the interior
  have hint : ∀ y, (𝓡∂ (m + 1)).IsInteriorPoint (j₂ (V₂.incl (Sum.inl y))) := fun y => by
    refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    obtain ⟨x | z, hx⟩ := X.range_incl.ge hb
    · rw [← hin] at hx
      obtain ⟨a, ha, -⟩ := (he _ _).1 hx
      exact Sum.inr_ne_inl (V₁.injective_incl ha)
    · rw [← hout] at hx
      exact Sum.inr_ne_inl (V₂.injective_incl (hi₂ hx))
  -- an equation of the seam
  have hB : IsClosed (range fun y => V₂.incl (Sum.inl y)) :=
    (isCompact_range (V₂.contMDiff_incl.continuous.comp continuous_inl)).isClosed
  obtain ⟨g, U, hg, hU, hBU, hUg, -, hgB⟩ := Checks.EmbeddedPiece.exists_definingFunction (e := j₂)
    hs₂ hi₂ hd₂ hB (by rintro _ ⟨y, rfl⟩; exact V₂.range_incl.le (mem_range_self _))
    (by rintro _ ⟨y, rfl⟩; exact hint y)
  obtain ⟨β, ε, hε, hβ, hβ0, hβi, hβU⟩ := exists_bicollar_of_equation hg
    (j := fun y => j₂ (V₂.incl (Sum.inl y)))
    (hs₂.comp (V₂.contMDiff_incl.comp (ContMDiff.inl (I := 𝓡 m))))
    (hi₂.comp (V₂.injective_incl.comp Sum.inl_injective)) (fun y => by
      have h1 : MDifferentiableAt (𝓡 m) (𝓡 m) (Sum.inl : N.carrier → N.carrier ⊕ P.carrier) y :=
        ContMDiff.inl.mdifferentiable (n := ∞) (by simp) y
      have h2 := V₂.contMDiff_incl.mdifferentiable (by simp) (Sum.inl y)
      have h3 := mfderiv_comp y (g := j₂) (hs₂.mdifferentiable (by simp) _) (h2.comp y h1)
      rw [mfderiv_comp y h2 h1] at h3
      exact h3 ▸ (hd₂ _).1.comp ((V₂.injective_mfderiv_incl _).comp
        ((isLocalDiffeomorphAt_inl (n := ∞) y).mfderivToContinuousLinearEquiv (by simp)).injective))
    (by simp) (fun y => (hgB _ ⟨y, rfl⟩).1) (fun y => (hgB _ ⟨y, rfl⟩).2) hint hU
    fun y => hBU (mem_image_of_mem j₂ ⟨y, rfl⟩)
  -- collars of the two sides
  obtain ⟨c₂, hc₂, hci₂, δ₂, hδ₂, hcβ₂⟩ := exists_collar_of_bicollar hs₂ hi₂ hd₂ hβ hε hβi (σ := 1)
    abs_one (fun t y h0 ht => by
      have h := hβU (1 * t, y) (by rwa [one_mul, abs_of_nonneg h0])
      exact (hUg _ h.1).2 (by rw [h.2, one_mul]; exact h0))
    fun y => ⟨_, V₂.range_incl.le (mem_range_self (Sum.inl y)), (hβ0 y).symm⟩
  obtain ⟨c₁, hc₁, hci₁, δ₁, hδ₁, hcβ₁⟩ := exists_collar_of_bicollar hs₁ hi₁ hd₁ hβ hε hβi (σ := -1)
    (by simp) (fun t y h0 ht => by
      rcases h0.eq_or_lt with rfl | h0
      · rw [mul_zero, hβ0, ← hseam]
        exact mem_range_self _
      · have h := hβU (-1 * t, y) (by rwa [neg_one_mul, abs_neg, abs_of_pos h0])
        refine (hu.ge (mem_univ _)).resolve_right fun hr => ?_
        have := (hUg _ h.1).1 hr
        rw [h.2] at this
        linarith)
    fun y => ⟨_, V₁.range_incl.le (mem_range_self (Sum.inr y)), (hseam y).trans (hβ0 y).symm⟩
  obtain ⟨a₁, ha₁, hai₁, ha0₁⟩ := V₁.exists_collars.1
  obtain ⟨a₂, ha₂, hai₂, ha0₂⟩ := V₂.exists_collars.2
  have hz : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε => by simpa [halfLineMk] using hε
  have hz0 : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hc0₁ : ∀ y, c₁ (halfLineMk 0, y) = V₁.incl (Sum.inr y) := fun y => hi₁ <| by
    rw [hcβ₁ _ (hz hδ₁), hseam, ← hβ0]
    simp
  have hc0₂ : ∀ y, c₂ (halfLineMk 0, y) = V₂.incl (Sum.inl y) := fun y => hi₂ <| by
    rw [hcβ₂ _ (hz hδ₂), ← hβ0]
    simp
  obtain ⟨W₁, ψ₁, ε₁, hε₁, hin₁, hout₁⟩ :=
    V₁.exists_bordismB_of_collars ha₁ hai₁ hc₁ hci₁ ha0₁ hc0₁
  obtain ⟨W₂, ψ₂, ε₂, hε₂, hin₂, hout₂⟩ :=
    V₂.exists_bordismB_of_collars hc₂ hci₂ ha₂ hai₂ hc0₂ ha0₂
  have hW₁ : ∀ y, ψ₁ (W₁.outCollar (halfLineMk 0, y)) = V₁.incl (Sum.inr y) := fun y =>
    (hout₁ _ (hz hε₁)).trans (hc0₁ y)
  have hW₂ : ∀ y, ψ₂ (W₂.inCollar (halfLineMk 0, y)) = V₂.incl (Sum.inl y) := fun y =>
    (hin₂ _ (hz hε₂)).trans (hc0₂ y)
  have hk : ∀ w₁ w₂, j₁ (ψ₁ w₁) = j₂ (ψ₂ w₂) ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (halfLineMk 0, y) ∧ w₂ = W₂.inCollar (halfLineMk 0, y) := fun w₁ w₂ => by
    refine (he _ _).trans (exists_congr fun y => ?_)
    rw [← hW₁, ← hW₂]
    exact and_congr (ψ₁.injective.eq_iff.trans eq_comm) (ψ₂.injective.eq_iff.trans eq_comm)
  -- the two maps are local diffeomorphisms off the seam
  have hl₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (fun w => j₁ (ψ₁ w)) w := fun w hw => by
    refine (ψ₁.isLocalDiffeomorph w).comp _ _
      (isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hs₁ (hd₁ _) ?_)
    have hc : IsClosed (range fun y => V₁.incl (Sum.inr y)) :=
      (isCompact_range (V₁.contMDiff_incl.continuous.comp continuous_inr)).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds (x := ψ₁ w) fun ⟨y, hy⟩ => hw
      ⟨_, hz0, ψ₁.injective ((hW₁ y).trans hy)⟩] with v hv hb
    obtain ⟨x | y, rfl⟩ := V₁.range_incl.ge hb
    · exact hin x ▸ X.range_incl.le (mem_range_self _)
    · exact absurd ⟨y, rfl⟩ hv
  have hl₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (fun w => j₂ (ψ₂ w)) w := fun w hw => by
    refine (ψ₂.isLocalDiffeomorph w).comp _ _
      (isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hs₂ (hd₂ _) ?_)
    filter_upwards [hB.isOpen_compl.mem_nhds (x := ψ₂ w) fun ⟨y, hy⟩ => hw
      ⟨_, hz0, ψ₂.injective ((hW₂ y).trans hy)⟩] with v hv hb
    obtain ⟨y | z, rfl⟩ := V₂.range_incl.ge hb
    · exact absurd ⟨y, rfl⟩ hv
    · exact hout z ▸ X.range_incl.le (mem_range_self _)
  obtain ⟨Y, φ, ε₃, hε₃, hin₃, hout₃⟩ := X.exists_bordismB_of_collars
    (BordismB.isLocalDiffeomorph_comp_inCollar hl₁)
    (hi₁.comp (ψ₁.injective.comp W₁.injective_inCollar))
    (BordismB.isLocalDiffeomorph_comp_outCollar hl₂)
    (hi₂.comp (ψ₂.injective.comp W₂.injective_outCollar))
    (fun x => by rw [hin₁ _ (hz hε₁), ha0₁, hin]) fun z => by rw [hout₂ _ (hz hε₂), ha0₂, hout]
  refine ⟨W₁, W₂, Y, fun w => φ.symm (j₁ (ψ₁ w)), fun w => φ.symm (j₂ (ψ₂ w)), ⟨ψ₁, ?_⟩, ⟨ψ₂, ?_⟩,
    ⟨φ, ?_⟩, .mk (φ.symm.continuous.comp (hs₁.continuous.comp ψ₁.continuous))
      (φ.symm.continuous.comp (hs₂.continuous.comp ψ₂.continuous))
      (φ.symm.injective.comp (hi₁.comp ψ₁.injective))
      (φ.symm.injective.comp (hi₂.comp ψ₂.injective)) (eq_univ_of_forall fun y => ?_)
      (fun w₁ w₂ => φ.symm.injective.eq_iff.trans (hk w₁ w₂))
      (fun w hw => (hl₁ w hw).comp _ _ (φ.symm.isLocalDiffeomorph _))
      (fun w hw => (hl₂ w hw).comp _ _ (φ.symm.isLocalDiffeomorph _)) (fun y => ?_)
      ⟨ε₃, hε₃, fun p hp => φ.symm_apply_eq.2 (hin₃ p hp).symm⟩
      ⟨ε₃, hε₃, fun p hp => φ.symm_apply_eq.2 (hout₃ p hp).symm⟩⟩
  · rintro (x | y)
    · exact (hin₁ _ (hz hε₁)).trans (ha0₁ x)
    · exact hW₁ y
  · rintro (y | z)
    · exact hW₂ y
    · exact (hout₂ _ (hz hε₂)).trans (ha0₂ z)
  · rintro (x | z)
    · refine (hin₃ _ (hz hε₃)).trans ?_
      rw [hin₁ _ (hz hε₁), ha0₁, hin]
    · refine (hout₃ _ (hz hε₃)).trans ?_
      rw [hout₂ _ (hz hε₂), ha0₂, hout]
  · rcases hu.ge (mem_univ (φ y)) with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact Or.inl ⟨ψ₁.symm v, by simp [hv]⟩
    · exact Or.inr ⟨ψ₂.symm v, by simp [hv]⟩
  · refine ((hβ (0, y)).comp _ _ (φ.symm.isLocalDiffeomorph _)).congr_of_eventuallyEq ?_
    have hmin : 0 < min (min δ₁ ε₁) (min δ₂ ε₂) :=
      lt_min (lt_min hδ₁ hε₁) (lt_min hδ₂ hε₂)
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds
      (show |((0, y) : ℝ × N.carrier).1| < min (min δ₁ ε₁) (min δ₂ ε₂) by simpa using hmin)]
      with q hq
    obtain ⟨⟨hqδ₁, hqε₁⟩, hqδ₂, hqε₂⟩ := (lt_min_iff.1 hq).imp lt_min_iff.1 lt_min_iff.1
    unfold BordismB.bicollar
    split_ifs with h0
    · have hc : halfLineCoord (halfLineMk (-q.1)) = |q.1| := by
        rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0), abs_of_nonpos h0]
      refine congrArg φ.symm ?_
      rw [hout₁ _ (hc.trans_lt hqε₁), hcβ₁ _ (hc.trans_lt hqδ₁), hc, abs_of_nonpos h0]
      simp
    · have hc : halfLineCoord (halfLineMk q.1) = |q.1| := by
        rw [halfLineCoord_mk_of_nonneg (not_le.1 h0).le, abs_of_pos (not_le.1 h0)]
      refine congrArg φ.symm ?_
      rw [hin₂ _ (hc.trans_lt hqε₂), hcβ₂ _ (hc.trans_lt hqδ₂), hc, abs_of_pos (not_le.1 h0)]
      simp

/-- **Collared gluings are gluings**: the bordisms underlying a collared gluing and its pieces are
a gluing. -/
theorem isGluing_of_isUnderlying {V₁ : UncollaredBordism M N} {V₂ : UncollaredBordism N P}
    {X : UncollaredBordism M P} {W₁ : BordismB M N} {W₂ : BordismB N P} {Y : BordismB M P}
    {j₁ : W₁.carrier → Y.carrier} {j₂ : W₂.carrier → Y.carrier} (h₁ : V₁.IsUnderlying W₁)
    (h₂ : V₂.IsUnderlying W₂) (h₃ : X.IsUnderlying Y) (h : BordismB.IsGluing W₁ W₂ Y j₁ j₂) :
    V₁.IsGluing V₂ X := by
  obtain ⟨ψ₁, hψ₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂⟩ := h₂
  obtain ⟨φ, hφ⟩ := h₃
  have hz : ∀ {ε : ℝ}, 0 < ε → (halfLineMk 0).1 0 < ε := fun hε => by simpa [halfLineMk] using hε
  have hb : ∀ {σ : ℝ} {p : EuclideanHalfSpace 1 × N.carrier}, p.1.1 0 = 0 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (BordismB.bicollar W₁ W₂ j₁ j₂)
        (σ * halfLineCoord p.1, p.2) := fun {σ p} hp => by
    rw [show halfLineCoord p.1 = 0 from hp, mul_zero]
    exact h.isLocalDiffeomorphAt_bicollar p.2
  have hs₁ : ∀ w, ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w) := fun w => by
    by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := hw
      refine contMDiffAt_and_bijective_mfderiv_of_comp_collar (σ := -1) (by simp)
        (W₁.isLocalDiffeomorph_outCollar p) (hb hp) (funext fun q => ?_)
      rw [BordismB.bicollar, if_pos (by simpa using halfLineCoord_nonneg q.1)]
      simp
    · have hl := h.isLocalDiffeomorphAt_left w hw
      exact ⟨hl.contMDiffAt, (hl.mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  have hs₂ : ∀ w, ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w) := fun w => by
    by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := hw
      refine contMDiffAt_and_bijective_mfderiv_of_comp_collar (σ := 1) one_ne_zero
        (W₂.isLocalDiffeomorph_inCollar p) (hb hp) (funext fun ⟨t, y⟩ => ?_)
      rw [BordismB.bicollar, one_mul]
      split_ifs with h0
      · obtain rfl := (BordismB.halfLine_coord_eq_zero_iff t).1
          (le_antisymm h0 (halfLineCoord_nonneg t))
        simpa using ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
      · simp
    · have hl := h.isLocalDiffeomorphAt_right w hw
      exact ⟨hl.contMDiffAt, (hl.mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  have hm₁ := fun w => (hs₁ w).1.mdifferentiableAt (by simp)
  have hm₂ := fun w => (hs₂ w).1.mdifferentiableAt (by simp)
  have hiff : ∀ v₁ v₂, φ (j₁ (ψ₁.symm v₁)) = φ (j₂ (ψ₂.symm v₂)) ↔
      ∃ y, V₁.incl (Sum.inr y) = v₁ ∧ V₂.incl (Sum.inl y) = v₂ := fun v₁ v₂ => by
    refine φ.injective.eq_iff.trans ((h.eq_iff _ _).trans (exists_congr fun y => ?_))
    rw [← hψ₁, ← hψ₂]
    exact and_congr (ψ₁.symm_apply_eq.trans eq_comm) (ψ₂.symm_apply_eq.trans eq_comm)
  refine ⟨fun v => φ (j₁ (ψ₁.symm v)), fun v => φ (j₂ (ψ₂.symm v)),
    ⟨φ.contMDiff.comp (fun v => (hs₁ _).1.comp v (ψ₁.symm.contMDiff v)),
      φ.injective.comp (h.injective_left.comp ψ₁.symm.injective), fun v => ?_⟩,
    ⟨φ.contMDiff.comp (fun v => (hs₂ _).1.comp v (ψ₂.symm.contMDiff v)),
      φ.injective.comp (h.injective_right.comp ψ₂.symm.injective), fun v => ?_⟩,
    eq_univ_of_forall fun x => ?_, hiff, fun x => ?_, fun z => ?_⟩
  · have h1 := mfderiv_comp v (hm₁ (ψ₁.symm v)) (ψ₁.symm.mdifferentiable (by simp) v)
    have h2 := mfderiv_comp v (g := φ) (φ.mdifferentiable (by simp) _)
      ((hm₁ (ψ₁.symm v)).comp v (ψ₁.symm.mdifferentiable (by simp) v))
    rw [h1] at h2
    exact h2 ▸ (φ.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
      ((hs₁ _).2.comp (ψ₁.symm.mfderivToContinuousLinearEquiv (by simp) v).bijective)
  · have h1 := mfderiv_comp v (hm₂ (ψ₂.symm v)) (ψ₂.symm.mdifferentiable (by simp) v)
    have h2 := mfderiv_comp v (g := φ) (φ.mdifferentiable (by simp) _)
      ((hm₂ (ψ₂.symm v)).comp v (ψ₂.symm.mdifferentiable (by simp) v))
    rw [h1] at h2
    exact h2 ▸ (φ.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
      ((hs₂ _).2.comp (ψ₂.symm.mfderivToContinuousLinearEquiv (by simp) v).bijective)
  · rcases h.range_union.ge (mem_univ (φ.symm x)) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨ψ₁ w, by simp [hw]⟩
    · exact Or.inr ⟨ψ₂ w, by simp [hw]⟩
  · obtain ⟨ε, hε, h'⟩ := h.exists_inCollar
    refine (congrArg φ ?_).trans (hφ (Sum.inl x))
    rw [← hψ₁, ψ₁.symm_apply_apply]
    exact h' _ (hz hε)
  · obtain ⟨ε, hε, h'⟩ := h.exists_outCollar
    refine (congrArg φ ?_).trans (hφ (Sum.inr z))
    rw [← hψ₂, ψ₂.symm_apply_apply]
    exact h' _ (hz hε)

/-- The morphism of the bordism category given by a bordism without collars. -/
def toHom : M ⟶ N :=
  BordismB.Hom.mk V.exists_isUnderlying.choose

variable {V} in
/-- The morphism of `V` is the class of the collared bordisms whose underlying bordism is `V`. -/
theorem toHom_eq_mk_iff {W : BordismB M N} : V.toHom = BordismB.Hom.mk W ↔ V.IsUnderlying W := by
  obtain ⟨φ, hφ⟩ := V.exists_isUnderlying.choose_spec
  refine BordismB.Hom.mk_eq_mk_iff.trans (BordismB.equiv_iff_boundary.trans
    ⟨fun ⟨ψ, h₁, h₂⟩ => ⟨ψ.symm.trans φ, ?_⟩, fun ⟨ψ, h⟩ => ⟨φ.trans ψ.symm, fun x => ?_,
      fun y => ?_⟩⟩)
  · rintro (x | y)
    · exact (congrArg φ (ψ.symm_apply_eq.2 (h₁ x).symm)).trans (hφ (Sum.inl x))
    · exact (congrArg φ (ψ.symm_apply_eq.2 (h₂ y).symm)).trans (hφ (Sum.inr y))
  · exact ψ.symm_apply_eq.2 ((hφ (Sum.inl x)).trans (h (Sum.inl x)).symm)
  · exact ψ.symm_apply_eq.2 ((hφ (Sum.inr y)).trans (h (Sum.inr y)).symm)

/-- Every morphism is given by a bordism without collars. -/
theorem surjective_toHom : Surjective (toHom : UncollaredBordism M N → (M ⟶ N)) := fun f => by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  exact (exists_isUnderlying_of_bordismB W).imp fun V h => toHom_eq_mk_iff.2 h

variable {V} in
/-- Two bordisms give the same morphism exactly when they are diffeomorphic compatibly with the
identifications of their boundaries. -/
theorem toHom_eq_toHom_iff {V' : UncollaredBordism M N} :
    V.toHom = V'.toHom ↔ ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier,
      ∀ x, ψ (V.incl x) = V'.incl x := by
  obtain ⟨W, ψ, hψ⟩ := V'.exists_isUnderlying
  rw [toHom_eq_mk_iff.2 (⟨ψ, hψ⟩ : V'.IsUnderlying W), toHom_eq_mk_iff]
  refine ⟨fun ⟨φ, hφ⟩ => ⟨φ.symm.trans ψ, fun x => ?_⟩,
    fun ⟨φ, hφ⟩ => ⟨ψ.trans φ.symm, fun x => ?_⟩⟩
  · exact (congrArg ψ (φ.symm_apply_eq.2 (hφ x).symm)).trans (hψ x)
  · exact φ.symm_apply_eq.2 ((hψ x).trans (hφ x).symm)

/-- The bordisms which give the identity of `M` are the cylinders `M × [0, 1]`. -/
theorem toHom_eq_id_iff {V : UncollaredBordism M M} : V.toHom = 𝟙 M ↔
    ∃ ψ : (M.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 m).prod (𝓡∂ 1), 𝓡∂ (m + 1)⟯ V.carrier,
      (∀ x, ψ (x, 0) = V.incl (Sum.inl x)) ∧ ∀ x, ψ (x, 1) = V.incl (Sum.inr x) := by
  set D := BordismB.cylinderDiffeomorph M
  have h₀ : ∀ x, D ((BordismB.cylinder M).inCollar (halfLineMk 0, x)) = (0, x) :=
    BordismB.cylinderDiffeomorph_inCollar_zero
  have h₁ : ∀ x, D ((BordismB.cylinder M).outCollar (halfLineMk 0, x)) = (1, x) :=
    BordismB.cylinderDiffeomorph_outCollar_zero
  refine (toHom_eq_mk_iff (W := BordismB.cylinder M)).trans ⟨fun ⟨φ, hφ⟩ =>
    ⟨((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (Icc (0 : ℝ) 1) ∞).trans D.symm).trans φ,
      fun x => ?_, fun x => ?_⟩, fun ⟨φ, hφ₀, hφ₁⟩ =>
    ⟨(D.trans (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) M.carrier ∞)).trans φ, ?_⟩⟩
  · exact (congrArg φ (D.symm_apply_eq.2 (h₀ x).symm)).trans (hφ (Sum.inl x))
  · exact (congrArg φ (D.symm_apply_eq.2 (h₁ x).symm)).trans (hφ (Sum.inr x))
  · rintro (x | x)
    · exact (congrArg (fun q => φ (Prod.swap q)) (h₀ x)).trans (hφ₀ x)
    · exact (congrArg (fun q => φ (Prod.swap q)) (h₁ x)).trans (hφ₁ x)

/-- The composite of the morphisms of two bordisms is the morphism of their gluings. -/
theorem toHom_comp_toHom_eq_iff {V₁ : UncollaredBordism M N} {V₂ : UncollaredBordism N P}
    {X : UncollaredBordism M P} : V₁.toHom ≫ V₂.toHom = X.toHom ↔ V₁.IsGluing V₂ X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨W₁, h₁⟩ := V₁.exists_isUnderlying
    obtain ⟨W₂, h₂⟩ := V₂.exists_isUnderlying
    obtain ⟨Y, h₃⟩ := X.exists_isUnderlying
    rw [toHom_eq_mk_iff.2 h₁, toHom_eq_mk_iff.2 h₂, toHom_eq_mk_iff.2 h₃] at h
    obtain ⟨j₁, j₂, h⟩ := BordismB.Hom.mk_comp_mk_eq_mk_iff.1 h
    exact isGluing_of_isUnderlying h₁ h₂ h₃ h
  · obtain ⟨W₁, W₂, Y, j₁, j₂, h₁, h₂, h₃, h⟩ := h.exists_isGluing
    rw [toHom_eq_mk_iff.2 h₁, toHom_eq_mk_iff.2 h₂, toHom_eq_mk_iff.2 h₃]
    exact BordismB.Hom.mk_comp_mk_eq_of_isGluing h

/-- **The bordism category is that of Calaque and Scheimbauer** (Definition 8.18).  A bordism from
`M` to `N` is a compact manifold `V` with a diffeomorphism `V.boundaryDiffeo` of `M ⊔ N` with its
boundary.  Each gives a morphism, and each morphism is given by one.  Two of them give the same
morphism exactly when they are diffeomorphic, compatibly with the identifications of their
boundaries.  The identity of `M` is given by the cylinder `M × [0, 1]`, and the composite of the
morphisms of `V₁` and `V₂` by the gluing `V₁ ⊔_N V₂`, the union of `V₁` and `V₂` with `N` in
common. -/
theorem exists_toHom_uncollared (m : ℕ) :
    ∃ c : ∀ M N : ClosedManifold m, UncollaredBordism M N → ClosedManifold.category.Hom M N,
      (∀ M N, Surjective (c M N)) ∧
      (∀ M N (V V' : UncollaredBordism M N), c M N V = c M N V' ↔
        ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier,
          ∀ x, ψ (V.boundaryDiffeo x) = V'.boundaryDiffeo x) ∧
      (∀ M (V : UncollaredBordism M M), c M M V = 𝟙 M ↔
        ∃ ψ : (M.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 m).prod (𝓡∂ 1), 𝓡∂ (m + 1)⟯ V.carrier,
          (∀ x, ψ (x, 0) = V.boundaryDiffeo (Sum.inl x)) ∧
            ∀ x, ψ (x, 1) = V.boundaryDiffeo (Sum.inr x)) ∧
      ∀ M N P (V₁ : UncollaredBordism M N) (V₂ : UncollaredBordism N P) (X : UncollaredBordism M P),
        c M N V₁ ≫ c N P V₂ = c M P X ↔
          ∃ (j₁ : V₁.carrier → X.carrier) (j₂ : V₂.carrier → X.carrier),
            (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ ∧ Injective j₁ ∧
              ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w)) ∧
            (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧ Injective j₂ ∧
              ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w)) ∧
            range j₁ ∪ range j₂ = univ ∧
            (∀ a b, j₁ a = j₂ b ↔
              ∃ y : N.carrier, V₁.boundaryDiffeo (Sum.inr y) = a ∧
                V₂.boundaryDiffeo (Sum.inl y) = b) ∧
            (∀ x, j₁ (V₁.boundaryDiffeo (Sum.inl x)) = X.boundaryDiffeo (Sum.inl x)) ∧
            ∀ z, j₂ (V₂.boundaryDiffeo (Sum.inr z)) = X.boundaryDiffeo (Sum.inr z) :=
  ⟨fun _ _ => toHom, fun _ _ => surjective_toHom, fun _ _ _ _ => toHom_eq_toHom_iff,
    fun _ _ => toHom_eq_id_iff, fun _ _ _ _ _ _ => toHom_comp_toHom_eq_iff⟩

end UncollaredBordism

end Unoriented
