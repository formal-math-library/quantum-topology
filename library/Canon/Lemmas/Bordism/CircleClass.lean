/-
The product with the circle of a class of bordisms.
-/
import Canon.Bordism.Dual
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Bordism.CircleGluing

/-!
# Products with the circle of classes of bordisms

The product with the circle of a bordism from `M` to `N` is a bordism from `S` to `S'`, for
identifications of `S` with `M × S¹` and of `S'` with `N × S¹`.  It respects equivalence, gluing
and reversal, so it is an operation on morphisms of the bordism category.

## Main definitions

* `BordismB.Hom.prodCircle`: the product of a class with the circle.
* `BordismB.emptyCircleProd`: the identification of the ends when they are empty.

## Main results

* `BordismB.Hom.prodCircle_comp`, `BordismB.Hom.prodCircle_reverse`: composites and duals.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S S' S'' : ClosedOrientedManifold (m + 1)}

/-- The empty manifold is the product of the empty manifold with the circle. -/
def emptyCircleProd (m : ℕ) : (ClosedOrientedManifold.empty (m + 1)).carrier
    ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ (ClosedOrientedManifold.empty m).carrier × Circle where
  toEquiv := Equiv.equivOfIsEmpty _ _
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := isEmptyElim x

/-- Two bordisms which near their ends are the products with the circle of one bordism are
equivalent, also when the bordism is replaced by an equivalent one. -/
theorem Equiv.of_prodCircle {W W' : BordismB S S'} {Y Y' : BordismB M N} (h : Y.Equiv Y')
    {e : S.carrier → M.carrier × Circle} {e' : S'.carrier → N.carrier × Circle}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y.carrier × Circle}
    {ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y'.carrier × Circle}
    (hψ : W.orientation.Preserves (Y.orientation.prod Surface.circleOrientation) ψ)
    (hψ' : W'.orientation.Preserves (Y'.orientation.prod Surface.circleOrientation) ψ')
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (p : S.carrier), t.1 0 < ε →
      ψ (W.inCollar (t, p)) = (Y.inCollar (t, (e p).1), (e p).2))
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (p : S.carrier), t.1 0 < ε →
      ψ' (W'.inCollar (t, p)) = (Y'.inCollar (t, (e p).1), (e p).2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : S'.carrier), t.1 0 < ε →
      ψ (W.outCollar (t, q)) = (Y.outCollar (t, (e' q).1), (e' q).2))
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : S'.carrier), t.1 0 < ε →
      ψ' (W'.outCollar (t, q)) = (Y'.outCollar (t, (e' q).1), (e' q).2)) : W.Equiv W' := by
  obtain ⟨ε, hε, hin⟩ := hin
  obtain ⟨ε', hε', hout⟩ := hout
  obtain ⟨δ, hδ, hin'⟩ := hin'
  obtain ⟨δ', hδ', hout'⟩ := hout'
  obtain ⟨φ, hφ, ⟨η, hη, hφin⟩, ⟨η', hη', hφout⟩⟩ := h
  let Φ := Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl (𝓡 1) Circle ∞)
  have hprod : (Y.orientation.prod Surface.circleOrientation).Preserves
      (Y'.orientation.prod Surface.circleOrientation) Φ :=
    Manifold.Orientation.Preserves.prodMap hφ
      (Manifold.Orientation.preserves_diffeomorph_refl Surface.circleOrientation)
      (φ.mdifferentiable (by simp)) ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
  refine ⟨(ψ.trans Φ).trans ψ'.symm, Manifold.Orientation.Preserves.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans hψ hprod) hψ'.diffeomorph_symm,
    ⟨min ε (min δ η), lt_min hε (lt_min hδ hη), fun q hq => ψ'.injective ?_⟩,
    ⟨min ε' (min δ' η'), lt_min hε' (lt_min hδ' hη'), fun q hq => ψ'.injective ?_⟩⟩
  · have h₂ : q.1.1 0 < δ := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    have h₃ : q.1.1 0 < η := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
    refine (ψ'.apply_symm_apply _).trans (Eq.trans ?_ (hin' q.1 q.2 h₂).symm)
    exact (congrArg (Prod.map φ id) (hin q.1 q.2 (lt_of_lt_of_le hq (min_le_left _ _)))).trans
      (Prod.ext (hφin (q.1, (e q.2).1) h₃) rfl)
  · have h₂ : q.1.1 0 < δ' := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    have h₃ : q.1.1 0 < η' := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
    refine (ψ'.apply_symm_apply _).trans (Eq.trans ?_ (hout' q.1 q.2 h₂).symm)
    exact (congrArg (Prod.map φ id) (hout q.1 q.2 (lt_of_lt_of_le hq (min_le_left _ _)))).trans
      (Prod.ext (hφout (q.1, (e' q.2).1) h₃) rfl)

variable (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
  (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
  (e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle)
  (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e')
  (e'' : S''.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ P.carrier × Circle)
  (he'' : S''.orientation.Preserves (P.orientation.prod Surface.circleOrientation) e'')

/-- The products of equivalent bordisms with the circle are equivalent. -/
theorem Equiv.prodCircleBordism {Y Y' : BordismB M N} (h : Y.Equiv Y') :
    (prodCircleBordism Y e he e' he').Equiv (prodCircleBordism Y' e he e' he') :=
  Equiv.of_prodCircle h (CircleBordism.preserves_toProd Y) (CircleBordism.preserves_toProd Y')
    ⟨1, one_pos, fun t p _ => toProd_inCollar_prodCircleBordism Y e he e' he' t p⟩
    ⟨1, one_pos, fun t p _ => toProd_inCollar_prodCircleBordism Y' e he e' he' t p⟩
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y e he e' he' t q⟩
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y' e he e' he' t q⟩

/-- **The product with the circle of a class of bordisms** from `M` to `N`, for oriented
identifications of the ends with `M × S¹` and `N × S¹`. -/
def Hom.prodCircle (f : Hom M N) : Hom S S' :=
  Quotient.map (fun Y => prodCircleBordism Y e he e' he')
    (fun _ _ h => Equiv.prodCircleBordism e he e' he' h) f

/-- The product of the class of a bordism with the circle. -/
theorem Hom.prodCircle_mk (Y : BordismB M N) :
    Hom.prodCircle e he e' he' (Hom.mk Y) = Hom.mk (prodCircleBordism Y e he e' he') :=
  rfl

/-- **The product of a composite with the circle** is the composite of the products. -/
theorem Hom.prodCircle_comp (f : Hom M N) (g : Hom N P) :
    Hom.prodCircle e he e'' he'' (f.comp g) =
      (Hom.prodCircle e he e' he' f).comp (Hom.prodCircle e' he' e'' he'' g) := by
  obtain ⟨Y₁, Y₂, Y, k₁, k₂, rfl, rfl, h, hY⟩ := isComp_comp f g
  rw [← h]
  set W₁ := prodCircleBordism Y₁ e he e' he'
  set W₂ := prodCircleBordism Y₂ e' he' e'' he''
  have hX := isGluing_glue W₁ W₂
  refine ((comp_eq_of_isComp ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, hX⟩).trans
    (Quotient.sound ?_)).symm
  obtain ⟨ψ, hψ, hl, hr⟩ := hX.exists_diffeomorph_prodCircle (e' := e') hY
    (CircleBordism.preserves_toProd Y₁) (CircleBordism.preserves_toProd Y₂)
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y₁ e he e' he' t q⟩
    ⟨1, one_pos, fun t q _ => toProd_inCollar_prodCircleBordism Y₂ e' he' e'' he'' t q⟩
  obtain ⟨δ, hδ, hXin⟩ := hX.exists_inCollar
  obtain ⟨δ', hδ', hXout⟩ := hX.exists_outCollar
  obtain ⟨η, hη, hYin⟩ := hY.exists_inCollar
  obtain ⟨η', hη', hYout⟩ := hY.exists_outCollar
  refine Equiv.of_prodCircle ((equiv_equivalence M P).refl Y) hψ (CircleBordism.preserves_toProd Y)
    ⟨min δ η, lt_min hδ hη, fun t p ht => ?_⟩
    ⟨1, one_pos, fun t p _ => toProd_inCollar_prodCircleBordism Y e he e'' he'' t p⟩
    ⟨min δ' η', lt_min hδ' hη', fun t q ht => ?_⟩
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y e he e'' he'' t q⟩
  · exact (congrArg ψ (hXin (t, p) (lt_of_lt_of_le ht (min_le_left _ _))).symm).trans
      ((hl _).trans ((congrArg (fun w => (k₁ w.1, w.2))
        (toProd_inCollar_prodCircleBordism Y₁ e he e' he' t p)).trans
          (congrArg (·, (e p).2) (hYin (t, (e p).1) (lt_of_lt_of_le ht (min_le_right _ _))))))
  · exact (congrArg ψ (hXout (t, q) (lt_of_lt_of_le ht (min_le_left _ _))).symm).trans
      ((hr _).trans ((congrArg (fun w => (k₂ w.1, w.2))
        (toProd_outCollar_prodCircleBordism Y₂ e' he' e'' he'' t q)).trans
          (congrArg (·, (e'' q).2)
            (hYout (t, (e'' q).1) (lt_of_lt_of_le ht (min_le_right _ _))))))

/-- **The product of a dual with the circle** is the dual of the product. -/
theorem Hom.prodCircle_reverse (f : Hom M N) :
    Hom.prodCircle e' he' e he (Hom.reverse f) = Hom.reverse (Hom.prodCircle e he e' he' f) := by
  obtain ⟨Y, rfl⟩ := exists_rep f
  refine Quotient.sound (Equiv.of_prodCircle (W' := (prodCircleBordism Y e he e' he').reverse)
    ((equiv_equivalence N M).refl Y.reverse) (e := e') (e' := e)
    (CircleBordism.preserves_toProd Y.reverse) (ψ' := CircleBordism.toProd Y) ?_
    ⟨1, one_pos, fun t p _ => toProd_inCollar_prodCircleBordism Y.reverse e' he' e he t p⟩
    ⟨1, one_pos, fun t p _ => toProd_outCollar_prodCircleBordism Y e he e' he' t p⟩
    ⟨1, one_pos, fun t q _ => toProd_outCollar_prodCircleBordism Y.reverse e' he' e he t q⟩
    ⟨1, one_pos, fun t q _ => toProd_inCollar_prodCircleBordism Y e he e' he' t q⟩)
  have h := Manifold.Orientation.preserves_neg_neg_iff.2 (CircleBordism.preserves_toProd Y)
  rwa [← Manifold.Orientation.neg_prod] at h

end BordismB
