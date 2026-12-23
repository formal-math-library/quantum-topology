/-
Tests for the regular functions of a projective variety.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Projective.Sanity
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.RegularFunctions

/-!
# Tests for the regular functions of a projective variety

* On a closed subset of a projective space the regular functions are locally the quotients of two
  homogeneous polynomials of the same degree in the homogeneous coordinates, and the Zariski closed
  sets are the sets of zeros of finitely many homogeneous polynomials.
* A projective space is irreducible: two non-empty Zariski open sets meet.
* The quotient of two homogeneous coordinates is regular on the open sets where its denominator is
  nowhere zero, and on no others.  Its complex conjugate is regular on no non-empty open set.
* The functions that are regular on a whole projective space are constant.
* On the cuspidal cubic `y² z = x³` the function `y / x` is continuous at the cusp and not regular on
  any open set around it.
* The quotients of the Plücker coordinates of either factor are regular where their denominators are
  nowhere zero.
* Sums and products of regular functions are regular, and so are the inverses of those that are
  nowhere zero.
* The morphisms of closed sets of pairs of subspaces are the maps that pull back regular functions.
-/

namespace FurtherNotions.RegularFunctionsSanity

open CategoryTheory (homOfLE)
open FurtherTheory Module Module.Grassmannian MvPolynomial Set Topology TopologicalSpace
open ProjectiveSanity WeightFiltration

/-! ## Pairs of subspaces -/

section Pairs

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {a b a' b' : ℕ} {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {T : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}

/-- A function that near every point of an open set is regular at it is regular on the set. -/
theorem pred_iff (hS : IsZariskiClosedPair S) {U : @Opens S (pairFunctions S).1} {z : S → ℂ} :
    (pairFunctions S).2.pred (fun y : U => z y) ↔ ∀ x ∈ U, FurtherNotions.IsRegularAt z x :=
  (isGerms_pairFunctions hS).pred_iff U z

/-- Where its denominator is nowhere zero, a quotient of two Plücker coordinates of the first
subspace is regular. -/
theorem pred_pluckerCoord_div_fst {U : @Opens S (pairFunctions S).1} {z : U → ℂ} {v w : Fin a → V}
    (h : ∀ (y : U) φ, y.1.1.1.IsCoframe φ →
      pluckerCoord φ w ≠ 0 ∧ z y = pluckerCoord φ v / pluckerCoord φ w) :
    (pairFunctions S).2.pred z :=
  fun x => ⟨U, x.2, homOfLE le_rfl, X (.inl v), X (.inl w), fun y φ ψ hφ _ => by
    rw [eval_X, eval_X]
    exact h y φ hφ⟩

/-- Where its denominator is nowhere zero, a quotient of two Plücker coordinates of the second
subspace is regular. -/
theorem pred_pluckerCoord_div_snd {U : @Opens S (pairFunctions S).1} {z : U → ℂ} {v w : Fin b → V}
    (h : ∀ (y : U) ψ, y.1.1.2.IsCoframe ψ →
      pluckerCoord ψ w ≠ 0 ∧ z y = pluckerCoord ψ v / pluckerCoord ψ w) :
    (pairFunctions S).2.pred z :=
  fun x => ⟨U, x.2, homOfLE le_rfl, X (.inr v), X (.inr w), fun y φ ψ _ hψ => by
    rw [eval_X, eval_X]
    exact h y ψ hψ⟩

/-- Sums of regular functions are regular. -/
theorem pred_add {U : @Opens S (pairFunctions S).1} {z w : U → ℂ} (hz : (pairFunctions S).2.pred z)
    (hw : (pairFunctions S).2.pred w) : (pairFunctions S).2.pred (z + w) := fun x => by
  obtain ⟨A, hxA, i, P, Q, hP⟩ := hz x
  obtain ⟨B, hxB, j, P', Q', hP'⟩ := hw x
  refine ⟨A ⊓ B, ⟨hxA, hxB⟩, homOfLE (inf_le_left.trans i.le), P * Q' + Q * P', Q * Q',
    fun y φ ψ hφ hψ => ?_⟩
  obtain ⟨hQ, h⟩ := hP ⟨y, y.2.1⟩ φ ψ hφ hψ
  obtain ⟨hQ', h'⟩ := hP' ⟨y, y.2.2⟩ φ ψ hφ hψ
  rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ hQ hQ']
  exact ⟨mul_ne_zero hQ hQ', congrArg₂ (· + ·) h h'⟩

/-- Products of regular functions are regular. -/
theorem pred_mul {U : @Opens S (pairFunctions S).1} {z w : U → ℂ} (hz : (pairFunctions S).2.pred z)
    (hw : (pairFunctions S).2.pred w) : (pairFunctions S).2.pred (z * w) := fun x => by
  obtain ⟨A, hxA, i, P, Q, hP⟩ := hz x
  obtain ⟨B, hxB, j, P', Q', hP'⟩ := hw x
  refine ⟨A ⊓ B, ⟨hxA, hxB⟩, homOfLE (inf_le_left.trans i.le), P * P', Q * Q',
    fun y φ ψ hφ hψ => ?_⟩
  obtain ⟨hQ, h⟩ := hP ⟨y, y.2.1⟩ φ ψ hφ hψ
  obtain ⟨hQ', h'⟩ := hP' ⟨y, y.2.2⟩ φ ψ hφ hψ
  rw [map_mul, map_mul, ← div_mul_div_comm]
  exact ⟨mul_ne_zero hQ hQ', congrArg₂ (· * ·) h h'⟩

/-- The inverse of a regular function that is nowhere zero is regular. -/
theorem pred_inv {U : @Opens S (pairFunctions S).1} {z : U → ℂ} (hz : (pairFunctions S).2.pred z)
    (h0 : ∀ x, z x ≠ 0) : (pairFunctions S).2.pred z⁻¹ := fun x => by
  obtain ⟨A, hxA, i, P, Q, hP⟩ := hz x
  refine ⟨A, hxA, i, Q, P, fun y φ ψ hφ hψ => ?_⟩
  obtain ⟨hQ, h⟩ := hP y φ ψ hφ hψ
  refine ⟨fun hP => h0 ⟨y, i.le y.2⟩ (h.trans (by rw [hP, zero_div])), ?_⟩
  rw [← inv_div]
  exact congrArg (·⁻¹) h

/-- **Morphisms** of closed sets of pairs of subspaces are the maps for which Zariski open sets have
Zariski open inverse images, to which regular functions pull back. -/
theorem isRegularPairMap_iff_pred [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T) (ε : S → T) :
    IsRegularPairMap S T ε ↔
      ∀ (U : @Opens T (pairFunctions T).1) (z : U → ℂ), (pairFunctions T).2.pred z →
        ∃ U' : @Opens S (pairFunctions S).1, ∃ h : ∀ y, y ∈ U' ↔ ε y ∈ U,
          (pairFunctions S).2.pred fun y : U' => z ⟨ε y, (h y).1 y.2⟩ := by
  refine (ProjectiveSanity.isRegularMap_ofPair_iff hS hT ε).symm.trans
    (forall₃_congr fun U z _ => exists_congr fun U' => ⟨?_, ?_⟩)
  · rintro ⟨w, hw, hU, h⟩
    have h1 (y : S) : y ∈ U' ↔ ε y ∈ U := by
      rw [← SetLike.mem_coe, hU]
      simp
    obtain rfl : w = fun y : U' => z ⟨ε y, (h1 y).1 y.2⟩ :=
      _root_.funext fun y => h y ⟨ε y, (h1 y).1 y.2⟩ rfl
    exact ⟨h1, hw⟩
  · rintro ⟨h, hw⟩
    refine ⟨_, hw, ?_, fun y x hyx => ?_⟩
    · ext y
      exact (h y).trans ⟨fun hy => ⟨_, hy, rfl⟩, fun ⟨_, hx, e⟩ => OnePoint.coe_injective e ▸ hx⟩
    · exact congrArg z (Subtype.ext (OnePoint.coe_injective hyx))

end Pairs

variable {n : ℕ} {Z : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0)}

/-- On a closed subset of a projective space a function is regular when near every point it is the
quotient of two homogeneous polynomials of the same degree in the homogeneous coordinates. -/
theorem pred_iff_isHomogeneous (hZ : IsZariskiClosedPair Z) {T : @Opens Z (pairFunctions Z).1}
    {z : T → ℂ} : (pairFunctions Z).2.pred z ↔
      ∀ x : T, ∃ (d : ℕ) (P Q : MvPolynomial (Fin n) ℂ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧
        x.1.1 ∉ hypersurface Q ∧ ∀ (y : T) φ, y.1.1 ∉ hypersurface Q → y.1.1.1.IsCoframe φ →
          z y = eval (homogeneousCoord φ) P / eval (homogeneousCoord φ) Q := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ w : Z → ℂ, (fun y : T => w y) = z :=
      ⟨Function.extend Subtype.val z 0, funext fun y => Subtype.val_injective.extend_apply z 0 y⟩
    obtain ⟨d, P, Q, hP, hQ, hx, hz⟩ := (isRegularAt_iff_isHomogeneous hZ z x).1 ⟨T, x.2, h⟩
    exact ⟨d, P, Q, hP, hQ, hx, fun y φ => hz y φ⟩
  · obtain ⟨d, P, Q, hP, hQ, hx, hz⟩ := h x
    let D : @Opens Z (pairFunctions Z).1 := @Opens.mk Z (pairFunctions Z).1
      {y | y.1 ∉ hypersurface Q} ⟨(hypersurface Q)ᶜ, by
        show IsZariskiClosedPair _ᶜᶜ
        rw [compl_compl]
        exact isZariskiClosedPair_hypersurface hQ, rfl⟩
    let k (j : Fin n) : (Fin 1 → Fin n → ℂ) ⊕ (Fin 0 → Fin n → ℂ) := .inl fun _ => Pi.single j 1
    have key (φ ψ) (R : MvPolynomial (Fin n) ℂ) :
        eval (pairCoord φ ψ) (rename k R) = eval (homogeneousCoord φ) R := by
      rw [eval_rename]
      exact congrArg (eval · R) (funext fun j => (homogeneousCoord_eq_pluckerCoord φ j).symm)
    refine ⟨T ⊓ D, ⟨x.2, hx⟩, homOfLE inf_le_left, rename k P, rename k Q, fun y φ ψ hφ _ => ?_⟩
    rw [key, key]
    exact ⟨fun h0 => y.2.2 ((mem_hypersurface_iff hQ hφ).2 h0), hz ⟨y, y.2.1⟩ φ y.2.2 hφ⟩

/-- On a closed subset of a projective space the Zariski closed sets are the sets of zeros of
finitely many homogeneous polynomials in the homogeneous coordinates. -/
theorem isClosed_iff_isHomogeneous (hZ : IsZariskiClosedPair Z) (A : Set Z) :
    IsClosed[(pairFunctions Z).1] A ↔
      ∃ S : Finset (MvPolynomial (Fin n) ℂ), (∀ P ∈ S, ∃ d, P.IsHomogeneous d) ∧
        ∀ y : Z, y ∈ A ↔ ∀ P ∈ S, y.1 ∈ hypersurface P :=
  ProjectiveSanity.isClosed_iff_isHomogeneous hZ A

/-- **Projective spaces are irreducible**: two non-empty Zariski open sets meet. -/
theorem exists_mem_of_mem_of_mem (hZ : IsZariskiClosedPair Z) (h1 : Z = univ)
    {U U' : @Opens Z (pairFunctions Z).1} {x x' : Z} (hx : x ∈ U) (hx' : x' ∈ U') :
    ∃ y, y ∈ U ∧ y ∈ U' := by
  have key (U : @Opens Z (pairFunctions Z).1) {x : Z} (hx : x ∈ U) :
      IsZariskiClosedPair (Subtype.val '' (U : Set Z)ᶜ) ∧ Subtype.val '' (U : Set Z)ᶜ ≠ univ := by
    refine ⟨(isOpen_ofPair_iff hZ).1 (@Opens.isOpen Z (pairFunctions Z).1 U),
      (ne_univ_iff_exists_notMem _).2 ⟨x, ?_⟩⟩
    rintro ⟨y, hy, hyx⟩
    exact hy (Subtype.val_injective hyx ▸ hx)
  obtain ⟨y, hy, hy'⟩ := exists_notMem_of_isZariskiClosedPair (key U hx).1 (key U' hx').1
    (key U hx).2 (key U' hx').2
  exact ⟨⟨y, h1.ge (mem_univ y)⟩, by_contra fun h => hy ⟨_, h, rfl⟩,
    by_contra fun h => hy' ⟨_, h, rfl⟩⟩

/-- The quotient of two different homogeneous coordinates is regular on the open sets where its
denominator is nowhere zero, and on no others. -/
theorem pred_coordRatio_iff (hZ : IsZariskiClosedPair Z) (h1 : Z = univ) {i k : Fin n} (hik : i ≠ k)
    (T : @Opens Z (pairFunctions Z).1) : (pairFunctions Z).2.pred
      (fun y : T => coordRatio y.1.1.1 i k) ↔ ∀ y ∈ T, y.1 ∉ hypersurface (X i) := by
  refine (pred_iff hZ (z := fun y => coordRatio y.1.1 i k)).trans (forall₂_congr fun y _ => ?_)
  rw [← isRegularAt_coordRatio_iff hZ h1 hik, isRegularAt_ofPair]

/-- The complex conjugate of a quotient of homogeneous coordinates is not regular. -/
theorem not_pred_star_coordRatio (hZ : IsZariskiClosedPair Z) (h1 : Z = univ) {i k : Fin n}
    (hik : i ≠ k) {T : @Opens Z (pairFunctions Z).1} {x : Z} (hxT : x ∈ T)
    (hx : x.1 ∉ hypersurface (X i)) :
    ¬ (pairFunctions Z).2.pred fun y : T => star (coordRatio y.1.1.1 i k) :=
  fun h => not_isRegularAt_star_coordRatio hZ h1 hik hx ⟨T, hxT, h⟩

/-- The functions that are regular on a whole projective space are constant. -/
theorem eq_of_pred_top (hZ : IsZariskiClosedPair Z) (h1 : Z = univ)
    {z : (⊤ : @Opens Z (pairFunctions Z).1) → ℂ} (h : (pairFunctions Z).2.pred z)
    (x y : (⊤ : @Opens Z (pairFunctions Z).1)) : z x = z y :=
  eq_of_forall_isRegularAt hZ h1 (z := fun x => z ⟨x, trivial⟩) (fun _ => ⟨⊤, trivial, h⟩) x y

attribute [local instance] Grassmannian.classicalTopology

/-- At the cusp of the cubic `y² z = x³` the function `y / x` is continuous, and it is not regular on
any open set around it. -/
theorem exists_continuousAt_not_pred : ∃ x : hypersurface cuspidalCubic,
    ContinuousAt (fun y : hypersurface cuspidalCubic => coordRatio y.1.1 0 1) x ∧
      ∀ T : @Opens (hypersurface cuspidalCubic) (pairFunctions _).1, x ∈ T →
        ¬ (pairFunctions _).2.pred fun y : T => coordRatio y.1.1.1 0 1 :=
  exists_continuousAt_not_isRegularAt.imp fun _ h => ⟨h.1, fun T hx hT => h.2 ⟨T, hx, hT⟩⟩

end FurtherNotions.RegularFunctionsSanity
