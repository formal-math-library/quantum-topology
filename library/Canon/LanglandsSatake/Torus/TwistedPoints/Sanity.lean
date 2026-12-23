import Canon.LanglandsSatake.Torus.TwistedPoints
import Canon.Lemmas.LanglandsSatake.Torus.DiscretePoints
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# Tests for the convolution Grassmannian of a torus
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.TwistedPointsTests

open LanglandsSatake.Torus

section Sheaf

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

variable (k M) in
/-- The classes of pairs of a loop and a point are determined by their two projections, which are
arbitrary. -/
def twistedPointsPairEquiv :
    TwistedPoints k M ≃ TorusGrassmannianPoints k M × TorusGrassmannianPoints k M where
  toFun q := (q.basePoint, q.fibrePoint)
  invFun p := TwistedPoints.ofPair p.1 p.2
  left_inv _ := TwistedPoints.ext (TwistedPoints.basePoint_ofPair _ _)
    (TwistedPoints.fibrePoint_ofPair _ _)
  right_inv _ := Prod.ext (TwistedPoints.basePoint_ofPair _ _) (TwistedPoints.fibrePoint_ofPair _ _)

variable (k M) in
/-- **The classes of pairs are the rational points of the sheaf `LT ×^{L⁺T} Gr_T`.** -/
def twistedPointsEquiv :
    TwistedPoints k M ≃ (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k) :=
  (twistedPointsPairEquiv k M).trans (twistedRationalEquiv k M).symm

/-- The class of `(g, x L⁺T)` is the point `[g, x L⁺T]` of the sheaf. -/
theorem twistedPointsEquiv_mk (g x : Loop k M) :
    twistedPointsEquiv k M (TwistedPoints.mk g (loopClass x)) =
      twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x :=
  (twistedRationalEquiv k M).symm_apply_eq.2 (twistedRationalEquiv_point g x).symm

/-- The convolution map of classes is that of the sheaf. -/
theorem convolutionMul_twistedPointsEquiv (q : TwistedPoints k M) :
    (convolutionMul k (AddMonoidAlgebra k M)).app (CommAlgCat.of k k) (twistedPointsEquiv k M q) =
      rationalPointsEquiv k M q.convolutionMap := by
  rw [convolutionMul_twistedRationalEquiv, twistedPointsEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply, TwistedPoints.convolutionMap_eq]
  rfl

/-- The projection of classes is that of the sheaf. -/
theorem twistedFst_twistedPointsEquiv (q : TwistedPoints k M) :
    (twistedFst k (AddMonoidAlgebra k M)).app (CommAlgCat.of k k) (twistedPointsEquiv k M q) =
      rationalPointsEquiv k M q.basePoint := by
  rw [twistedFst_twistedRationalEquiv, twistedPointsEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

end Sheaf

/-! ### Tests -/

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The loop `t^λ`. -/
abbrev powerLoop (lam : M →+ ℤ) : Loop k M :=
  AffineGrassmannian.tPow k (AddMonoidAlgebra k M) (AddMonoidAlgebra.mapDomainBialgHom k lam)

/-- The projection and the convolution map identify the twisted product with `Gr × Gr`. -/
theorem bijective_basePoint_convolutionMap :
    Function.Bijective fun q : TwistedPoints k M =>
      (TwistedPoints.basePoint q, TwistedPoints.convolutionMap q) := by
  refine ⟨fun q q' h => ?_, fun p => ⟨TwistedPoints.ofPair p.1 (Additive.ofMul ((Additive.toMul p.1)⁻¹ * Additive.toMul p.2)), ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    refine TwistedPoints.ext h₁ ?_
    simp only at h₂
    rw [TwistedPoints.convolutionMap_eq, TwistedPoints.convolutionMap_eq] at h₂
    have h₁' : TwistedPoints.basePoint q = TwistedPoints.basePoint q' := h₁
    rw [h₁'] at h₂
    exact add_left_cancel h₂
  · refine Prod.ext (TwistedPoints.basePoint_ofPair _ _) ?_
    change TwistedPoints.convolutionMap (TwistedPoints.ofPair p.1 (Additive.ofMul ((Additive.toMul p.1)⁻¹ * Additive.toMul p.2))) = p.2
    rw [TwistedPoints.convolutionMap_ofPair]
    exact congrArg Additive.ofMul (mul_inv_cancel_left (Additive.toMul p.1) (Additive.toMul p.2))

/-- The classes of pairs are the rational points of the fppf sheaf `LT ×^{L⁺T} Gr_T`, so that the
projection and the convolution map are those of the sheaf. -/
theorem twistedPoints_are_sheaf_points :
    ∃ e : TwistedPoints k M ≃ (twistedSquare k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k),
      (∀ g x : Loop k M, e (TwistedPoints.mk g (loopClass x)) =
        twistedSquarePoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g x) ∧
      (∀ q, (twistedFst k (AddMonoidAlgebra k M)).app (CommAlgCat.of k k) (e q) =
        rationalPointsEquiv k M q.basePoint) ∧
      ∀ q, (convolutionMul k (AddMonoidAlgebra k M)).app (CommAlgCat.of k k) (e q) =
        rationalPointsEquiv k M q.convolutionMap :=
  ⟨twistedPointsEquiv k M, twistedPointsEquiv_mk, twistedFst_twistedPointsEquiv,
    convolutionMul_twistedPointsEquiv⟩

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The convolution map takes `(t^λ, t^μ)` to `t^(λ+μ)`. -/
theorem convolutionMap_cocharacters (lam mu : M →+ ℤ) :
    TwistedPoints.convolutionMap (TwistedPoints.mk (powerLoop lam) (cocharacterPoint k mu)) =
      cocharacterPoint k (lam + mu) := by
  rw [cocharacterPoint_map_add]
  exact translate_eq_add _ _

/-- The convolution map is not the projection to either factor. -/
theorem convolutionMap_cocharacters_ne {lam : M →+ ℤ} (h : lam ≠ 0) :
    TwistedPoints.convolutionMap (TwistedPoints.mk (powerLoop lam) (cocharacterPoint k lam)) ≠
      cocharacterPoint k lam := by
  rw [convolutionMap_cocharacters]
  exact fun e => h (add_eq_right.1 ((cocharacterPoint_bijective k).1 e))

/-- The twisted product has more than one point over a point of its base. -/
theorem exists_ne_of_basePoint_eq {lam : M →+ ℤ} (h : lam ≠ 0) :
    ∃ q q' : TwistedPoints k M,
      TwistedPoints.basePoint q = TwistedPoints.basePoint q' ∧ q ≠ q' :=
  ⟨TwistedPoints.mk 1 (cocharacterPoint k lam), TwistedPoints.mk 1 (cocharacterPoint k 0),
    (TwistedPoints.basePoint_mk _ _).trans (TwistedPoints.basePoint_mk _ _).symm,
    fun e => h ((cocharacterPoint_bijective k).1 (congrArg TwistedPoints.fibrePoint e))⟩

end LanglandsSatake.TwistedPointsTests

end
