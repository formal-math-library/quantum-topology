/-
Bordisms of dimension 0|1 over the ordinary point.
-/
import Canon.Lemmas.Supergeometry.ConnectedBordisms
import Canon.Lemmas.Supergeometry.OddBordisms
import Canon.Lemmas.Supergeometry.OddLocalFrames
import Canon.Lemmas.Supergeometry.OddPathPoint
import Canon.Lemmas.Supergeometry.OddTangentUniversal
import Canon.Lemmas.Supergeometry.PointSupermanifold

/-!
# Maps of the odd line over the ordinary point

The supermanifold `ℝ^{0|0}` has no odd functions, so every map of `ℝ^{0|1}` to a manifold over it
is constant, and the bordisms over it are finite collections of points of the manifold.

## Main results

* `Checks.eq_const_of_point`: a map over the ordinary point is constant.
* `Checks.nonempty_hom_point_iff`: bordisms over the point are isometric if and only
  if equally many components lie at every point.
-/

open TopologicalSpace Set CategoryTheory Supermanifold
open scoped Manifold ContDiff

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Functions on the ordinary point are even. -/
theorem parity_function_point {U : Opens pointSupermanifold.space}
    (a : pointSupermanifold.functions U) : (pointSupermanifold.functions U).parity a = a :=
  (congrArg _ (eq_algebraMap_pointValue a)).trans
    ((AlgEquiv.commutes _ _).trans (eq_algebraMap_pointValue a).symm)

/-- Over the ordinary point a map of the odd line to a manifold is constant. -/
theorem eq_const_of_point (P : OddPath I X pointSupermanifold) :
    P = OddPath.const I pointSupermanifold (P.toContinuousMap basePoint) := by
  generalize hx : P.toContinuousMap basePoint = x
  obtain ⟨c, p, hp, hr⟩ := P
  obtain rfl : c = ContinuousMap.const _ x :=
    ContinuousMap.ext fun q => (congrArg c (Subsingleton.elim q basePoint)).trans hx
  refine OddPath.ext_pullback rfl (heq_of_eq (funext fun V => AlgHom.ext fun f => ?_))
  by_cases h : x ∈ V
  · have hc : (p V f).coeff = 0 := by
      have e : -(pointSupermanifold.functions _).parity (p V f).coeff = (p V f).coeff :=
        congrArg SuperCommAlgebra.ThetaPair.coeff (hp V f)
      rw [parity_function_point] at e
      have e' : (p V f).coeff + (p V f).coeff = 0 := by nth_rw 1 [← e]; exact neg_add_cancel _
      rw [← one_smul ℝ (p V f).coeff, ← inv_mul_cancel₀ (two_ne_zero (α := ℝ)), mul_smul,
        two_smul, e', smul_zero]
    let r := pointValue (p V f).const
    have hv : valueAt f x = r := by
      by_contra hne
      rw [valueAt, dif_pos h] at hne
      let W : Opens X := ⟨Subtype.val '' {y : V | f y ≠ r},
        V.2.isOpenMap_subtype_val _ (isOpen_ne.preimage f.contMDiff.continuous)⟩
      have hW : W ≤ V := by rintro _ ⟨y, -, rfl⟩; exact y.2
      have hxW : x ∈ W := ⟨⟨x, h⟩, hne, rfl⟩
      have hf : ∀ y : W, f ⟨y.1, hW y.2⟩ - r ≠ 0 := by
        rintro ⟨_, y, hy, rfl⟩
        exact sub_ne_zero.mpr hy
      let u : C^∞⟮I, W; 𝓘(ℝ), ℝ⟯ := restrictFunction I hW (f - algebraMap ℝ _ r)
      have hu : IsUnit u := by
        refine IsUnit.of_mul_eq_one
          (⟨fun y => (u y)⁻¹, u.contMDiff.inv₀ hf⟩ : C^∞⟮I, W; 𝓘(ℝ), ℝ⟯) ?_
        ext y
        exact mul_inv_cancel₀ (hf y)
      have h₀ : (p V (f - algebraMap ℝ _ r)).const = 0 := by
        rw [map_sub, AlgHom.commutes]
        exact sub_eq_zero.mpr (eq_algebraMap_pointValue (p V f).const)
      have h₁ : (p W u).const = 0 :=
        (congrArg SuperCommAlgebra.ThetaPair.const (hr hW (f - algebraMap ℝ _ r))).trans
          ((congrArg (pointSupermanifold.restrict _).toAlgHom h₀).trans (map_zero _))
      have h₂ : IsUnit (p W u).const := (hu.map (p W)).map (OddPath.constHom _)
      rw [h₁, isUnit_zero_iff] at h₂
      have h₃ := congrArg pointValue h₂
      have hb : basePoint ∈ Opens.comap (ContinuousMap.const pointSupermanifold.space x) W := hxW
      simp only [pointValue, dif_pos hb] at h₃
      exact zero_ne_one ((map_zero _).symm.trans (h₃.trans (map_one _)))
    refine SuperCommAlgebra.ThetaPair.ext ?_ hc
    rw [eq_algebraMap_pointValue (p V f).const]
    exact congrArg (algebraMap ℝ _) hv.symm
  · have hb : Opens.comap (ContinuousMap.const pointSupermanifold.space x) V = ⊥ :=
      eq_bot_iff.mpr fun _ hs => (h hs).elim
    exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot _ hb _ _) (eq_of_eq_bot _ hb _ _)

/-- A bordism over the ordinary point is a disjoint union of finitely many odd lines. -/
theorem exists_frame_point (B : EuclideanBordism I X pointSupermanifold) :
    ∃ (k : ℕ) (φ : B.Frame pointSupermanifold k), φ.base = .id pointSupermanifold := by
  obtain ⟨V, k, φ, hV, -⟩ := OddFamily.exists_frame B.isProperMap basePoint
  obtain ⟨r, -, -⟩ := (isOpenEmbeddingOn_incl V).existsUnique (.id pointSupermanifold) fun t =>
    ⟨⟨basePoint, hV⟩, Subsingleton.elim _ _⟩
  exact ⟨k, φ.comp r, (eq_toPoint _).trans (eq_toPoint _).symm⟩

/-- The members of a frame are the points of the total space over the ordinary point. -/
theorem bijective_frame_point {B : EuclideanBordism I X pointSupermanifold} {k : ℕ}
    (φ : B.Frame pointSupermanifold k) :
    Function.Bijective fun i => (φ.map i).map.toContinuousMap basePoint :=
  Function.bijective_iff_existsUnique _ |>.2 fun y =>
    φ.2 basePoint y (Subsingleton.elim _ _)

/-- A bordism with a frame is the disjoint union of the members of the frame. -/
theorem nonempty_copies_hom {S : Supermanifold} {B : EuclideanBordism I X S} {k : ℕ}
    (φ : B.Frame S k) (h : φ.base = .id S) :
    Nonempty (EuclideanBordism.copies (B.path φ) ⟶ B) := by
  obtain ⟨⟨b, m⟩, u⟩ := φ
  obtain rfl : b = _ := h
  exact ⟨EuclideanBordism.ofFrame ⟨⟨_, m⟩, u⟩ fun _ => rfl⟩

/-- **Over the ordinary point the bordisms are finite collections of points of the manifold**: two
are isometric if and only if equally many components lie at every point. -/
theorem nonempty_hom_point_iff (B B' : EuclideanBordism I X pointSupermanifold) :
    Nonempty (B ⟶ B') ↔ ∀ x, Nat.card {y // B.toTarget.toContinuousMap y = x} =
      Nat.card {y // B'.toTarget.toContinuousMap y = x} := by
  constructor
  · rintro ⟨h⟩ x
    refine Nat.card_congr ((Equiv.ofBijective _ h.bijective).subtypeEquiv fun y => ?_)
    exact Eq.congr_left (congrArg (fun F : SheafMap I X _ => F.toContinuousMap y)
      h.toTarget_comp).symm
  · intro h
    obtain ⟨k, φ, hφ⟩ := exists_frame_point B
    obtain ⟨k', φ', hφ'⟩ := exists_frame_point B'
    let e := Equiv.ofBijective _ (bijective_frame_point φ)
    let e' := Equiv.ofBijective _ (bijective_frame_point φ')
    have : Finite B.total.space := .of_equiv _ e
    have : Finite B'.total.space := .of_equiv _ e'
    let τ := ((Equiv.sigmaFiberEquiv B.toTarget.toContinuousMap).symm.trans
      (Equiv.sigmaCongrRight fun x => (Finite.card_eq.1 (h x)).some)).trans
        (Equiv.sigmaFiberEquiv B'.toTarget.toContinuousMap)
    have hτ (y : B.total.space) :
        B'.toTarget.toContinuousMap (τ y) = B.toTarget.toContinuousMap y :=
      ((Finite.card_eq.1 (h _)).some ⟨y, rfl⟩).2
    let σ := (e.trans τ).trans e'.symm
    obtain rfl : k = k' := Fin.equiv_iff_eq.1 ⟨σ⟩
    obtain ⟨g⟩ := nonempty_copies_hom φ hφ
    obtain ⟨g'⟩ := nonempty_copies_hom (φ'.reparam σ fun _ => 1) hφ'
    have hp : B'.path (φ'.reparam σ fun _ => 1) = B.path φ := by
      funext i
      rw [eq_const_of_point (B.path φ i), eq_const_of_point (B'.path _ i)]
      refine congrArg (OddPath.const I pointSupermanifold) (Eq.trans ?_ (hτ (e i)))
      exact congrArg B'.toTarget.toContinuousMap (e'.apply_symm_apply (τ (e i)))
    rw [hp] at g'
    exact ⟨inv g ≫ g'⟩

/-- A constant family is pulled back along every map of the parameters. -/
theorem const_comp {S T : Supermanifold} (x : X) (f : Supermanifold.Hom T S) :
    (OddPath.const I S x).comp f = OddPath.const I T x := by
  unfold OddPath.comp OddPath.const
  congr 1
  funext V
  exact AlgHom.ext fun g => AlgHom.commutes (f.pullback _).adjoinOdd.toAlgHom _

end Checks
