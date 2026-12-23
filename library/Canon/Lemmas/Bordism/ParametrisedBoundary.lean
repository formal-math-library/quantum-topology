/-
Bordisms as compact oriented manifolds with a parametrised boundary.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Bordism.Oriented.OrientationReversal
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Bordisms as compact oriented manifolds with a parametrised boundary

A bordism from `M` to `N` is usually a compact oriented manifold together with an
orientation-preserving diffeomorphism of the disjoint union of `M`, with the opposite orientation,
and `N` onto its boundary.  The bordisms of this library carry collars of the ends in place of the
diffeomorphism.  By the existence and the uniqueness of collars this makes no difference up to
diffeomorphism.

## Main results

* `BordismB.isBoundary_ends`: the ends of a bordism are its oriented boundary, in all dimensions.
* `BordismB.exists_forall_equiv_iff_isBoundary`: a compact oriented manifold with a parametrisation
  of its boundary is a bordism, in exactly one way up to equivalence.
-/

open scoped Manifold ContDiff
open Module Manifold Manifold.Orientation

noncomputable section

namespace BordismB

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- On a line two vectors on the same side of the origin are bases with the same orientation. -/
theorem orientation_eq_of_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : E →ₗ[ℝ] ℝ) {k : ℕ}
    (hk : k = 1) (b c : Basis (Fin k) ℝ E) (hb : ∀ i, ℓ (b i) < 0) (hc : ∀ i, ℓ (c i) < 0) :
    b.orientation = c.orientation := by
  subst hk
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
  have h := congrArg ℓ (b.sum_repr (c 0))
  rw [Fin.sum_univ_one, map_smul, smul_eq_mul] at h
  exact pos_of_mul_neg_left (h ▸ hc 0) (hb 0).le

/-- An outward vector at a point of the outgoing end of a one-dimensional bordism is positive
exactly when the point is. -/
theorem orientation_eq_iff_outEnd (W : BordismB M N) (hn : n = 0) (y : N.carrier)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) y))
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (TangentSpace (𝓡∂ (n + 1)) (W.outEnd y)))
    (hc : IsOutwardPointing (𝓡∂ (n + 1)) (W.outEnd y) (c (Fin.cast h 0))) :
    b.orientation = N.orientation.toFun y ↔ c.orientation = W.orientation.toFun (W.outEnd y) := by
  let ℓ : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = 1 := by simp [hn]
  have hall : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))), i = Fin.cast h 0 :=
    fun i => Fin.ext (by have := i.2; simp; omega)
  have hneg : ∀ c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))),
      IsOutwardPointing (𝓡∂ (n + 1)) (W.outEnd y) (c' (Fin.cast h 0)) → ∀ i, ℓ (c' i) < 0 :=
    fun c' hc' i => by
      rw [hall i]
      exact ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc').2
  rcases Basis.orientation_eq_or_eq_neg b (N.orientation.toFun y) with hb | hb
  · obtain ⟨C, hC, hC0, -⟩ := W.exists_outward_basis y h b hb.symm
    exact ⟨fun _ => (orientation_eq_of_neg ℓ h1 c C (hneg c hc) (hneg C hC0)).trans hC,
      fun _ => hb.symm⟩
  · have hb' : b.orientation = N.reverse.orientation.toFun y :=
      (_root_.Orientation.neg_eq_iff.2 hb).symm
    obtain ⟨C, hC, hC0, -⟩ := W.reversed.exists_outward_basis y h b hb'
    have hcC := (orientation_eq_of_neg ℓ h1 c C (hneg c hc) (hneg C hC0)).trans hC
    exact ⟨fun e => absurd (e.trans hb) (Module.Ray.ne_neg_self _),
      fun e => absurd (e.symm.trans hcC) (Module.Ray.ne_neg_self _)⟩

/-- The incoming end with the opposite orientation together with the outgoing end is the oriented
boundary of a bordism, in all dimensions. -/
theorem isBoundary_ends (W : BordismB M N) :
    ((-M.orientation).sum N.orientation).IsBoundary (Sum.elim W.inEnd W.outEnd)
      W.orientation := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
        finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
    refine ⟨W.contMDiff_sumElim_ends.of_le (by simp), W.isClosedEmbedding_sumElim_ends.isEmbedding,
      W.range_sumElim_ends, W.injective_mfderiv_sumElim_ends, h, ?_⟩
    rintro (x | y) b c hc -
    · let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) := b
      let c₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) := c
      have key : b₀.orientation = M.orientation.toFun x ↔
          c₀.orientation = -W.orientation.toFun (W.inEnd x) :=
        W.reverse.orientation_eq_iff_outEnd hn x h b c hc
      have h1 : b₀.orientation = -M.orientation.toFun x ↔
          c₀.orientation = W.orientation.toFun (W.inEnd x) :=
        (_root_.Orientation.ne_iff_eq_neg _ _ (by simp)).symm.trans ((not_congr key).trans
          ((_root_.Orientation.ne_iff_eq_neg _ _ (by simp)).symm.not.trans not_not))
      exact h1
    · exact W.orientation_eq_iff_outEnd hn y h b c hc
  · have : NeZero n := ⟨hn.ne'⟩
    exact W.isBoundary_sumElim_ends

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {oX : Orientation (𝓡∂ (n + 1)) X} {i : M.carrier → X} {j : N.carrier → X}

/-- A compact oriented manifold with a parametrisation of its oriented boundary by two manifolds
is a bordism between them. -/
theorem exists_bordism_of_isBoundary (hi : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ i)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hb : ((-M.orientation).sum N.orientation).IsBoundary (Sum.elim i j) oX) :
    ∃ (W : BordismB M N) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ X),
      W.orientation.Preserves oX ψ ∧ (∀ x, ψ (W.inEnd x) = i x) ∧ ∀ y, ψ (W.outEnd y) = j y := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hb.exists_collar_reverses (hi.sumElim hj)
  have hor := (preserves_prod_sum_iff _ _ _ _ _).1 hrev
  have hrefl := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  let W : BordismB M N :=
    { carrier := X
      orientation := oX
      inCollar := c ∘ Prod.map id Sum.inl
      outCollar := c ∘ Prod.map id Sum.inr
      isLocalDiffeomorph_inCollar := fun p =>
        (IsLocalDiffeomorphAt.prodMap (hrefl p.1) (isLocalDiffeomorphAt_inl p.2)).comp _ _ (hc _)
      injective_inCollar := hci.comp (Function.injective_id.prodMap Sum.inl_injective)
      preserves_inCollar := preserves_neg_neg_iff.1 (prod_neg halfLine M.orientation ▸ hor.1)
      isLocalDiffeomorph_outCollar := fun p =>
        (IsLocalDiffeomorphAt.prodMap (hrefl p.1) (isLocalDiffeomorphAt_inr p.2)).comp _ _ (hc _)
      injective_outCollar := hci.comp (Function.injective_id.prodMap Sum.inr_injective)
      reverses_outCollar := hor.2
      disjoint_range := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact Sum.inr_ne_inl (congrArg Prod.snd (hci hq))
      boundary_eq := by
        have h0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
          halfLine_ext (by
            show t.1 0 = _
            rw [ht]
            simp [halfLineCoord, halfLineMk])
        have h1 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
        rw [← hb.2.2.1, Set.Sum.elim_range]
        refine congrArg₂ (· ∪ ·) (Set.ext fun z => ?_) (Set.ext fun z => ?_)
        · refine ⟨fun ⟨x, hx⟩ => ⟨(halfLineMk 0, x), h1, (hc0 (Sum.inl x)).trans hx⟩, ?_⟩
          rintro ⟨⟨t, x⟩, ht, rfl⟩
          exact ⟨x, by rw [h0 t ht]; exact (hc0 (Sum.inl x)).symm⟩
        · refine ⟨fun ⟨x, hx⟩ => ⟨(halfLineMk 0, x), h1, (hc0 (Sum.inr x)).trans hx⟩, ?_⟩
          rintro ⟨⟨t, x⟩, ht, rfl⟩
          exact ⟨x, by rw [h0 t ht]; exact (hc0 (Sum.inr x)).symm⟩ }
  exact ⟨W, Diffeomorph.refl (𝓡∂ (n + 1)) X ∞, fun z => oX.preservesAt_id z,
    fun x => hc0 (Sum.inl x), fun y => hc0 (Sum.inr y)⟩

/-- **Bordisms are compact oriented manifolds with a parametrised boundary.**  Let `X` be a compact
oriented manifold with boundary, with maps `i` of `M` and `j` of `N` into `X`.  These are smooth
and `M`, with the opposite orientation, together with `N` is by `i` and `j` the oriented boundary
of `X` exactly when the bordisms from `M` to `N` that are diffeomorphic to `X`, by a diffeomorphism
that preserves orientation and carries the ends to `i` and `j`, form one equivalence class. -/
theorem exists_forall_equiv_iff_isBoundary (oX : Orientation (𝓡∂ (n + 1)) X) (i : M.carrier → X)
    (j : N.carrier → X) :
    (∃ W : BordismB M N, ∀ W' : BordismB M N, W.Equiv W' ↔
      ∃ ψ : W'.carrier ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ X, W'.orientation.Preserves oX ψ ∧
        (∀ x, ψ (W'.inEnd x) = i x) ∧ ∀ y, ψ (W'.outEnd y) = j y) ↔
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ i ∧ ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j ∧
      ((-M.orientation).sum N.orientation).IsBoundary (Sum.elim i j) oX := by
  constructor
  · rintro ⟨W, hW⟩
    obtain ⟨ψ, hψ, hi, hj⟩ := (hW W).1 (equiv_iff_exists_boundary.2
      ⟨Diffeomorph.refl _ _ _, fun z => W.orientation.preservesAt_id z, fun _ => rfl, fun _ => rfl⟩)
    have hi' : i = ψ ∘ W.inEnd := funext fun x => (hi x).symm
    have hj' : j = ψ ∘ W.outEnd := funext fun y => (hj y).symm
    refine ⟨hi' ▸ ψ.contMDiff.comp W.contMDiff_inEnd, hj' ▸ ψ.contMDiff.comp W.contMDiff_outEnd, ?_⟩
    let Φ : X ≃ₘ^1⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W.carrier :=
      ⟨ψ.symm.toEquiv, ψ.symm.contMDiff.of_le (by simp), ψ.contMDiff.of_le (by simp)⟩
    have h := IsBoundary.of_diffeomorph W.isBoundary_ends rfl Φ hψ.diffeomorph_symm
    rw [hi', hj', ← Sum.comp_elim]
    exact h
  · rintro ⟨hi, hj, hb⟩
    obtain ⟨W, ψ, hψ, hψi, hψj⟩ := exists_bordism_of_isBoundary hi hj hb
    refine ⟨W, fun W' => ?_⟩
    rw [equiv_iff_exists_boundary]
    constructor
    · rintro ⟨φ, hφ, hφi, hφj⟩
      refine ⟨φ.symm.trans ψ, hφ.diffeomorph_symm.diffeomorph_trans hψ, fun x => ?_, fun y => ?_⟩
      · exact (congrArg ψ ((φ.symm_apply_eq).2 (hφi x).symm)).trans (hψi x)
      · exact (congrArg ψ ((φ.symm_apply_eq).2 (hφj y).symm)).trans (hψj y)
    · rintro ⟨ψ', hψ', hψi', hψj'⟩
      refine ⟨ψ.trans ψ'.symm, hψ.diffeomorph_trans hψ'.diffeomorph_symm, fun x => ?_,
        fun y => ?_⟩
      · exact (ψ'.symm_apply_eq).2 ((hψi x).trans (hψi' x).symm)
      · exact (ψ'.symm_apply_eq).2 ((hψj y).trans (hψj' y).symm)

end BordismB
