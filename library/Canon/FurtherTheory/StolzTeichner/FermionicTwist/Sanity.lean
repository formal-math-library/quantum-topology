import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleAlgebra
import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordExample
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedDimension
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantFermion
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantPowers
import Canon.Lemmas.FurtherTheory.StolzTeichner.CutVacua
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderVacuum
import Canon.Lemmas.FurtherTheory.StolzTeichner.InfiniteClifford
import Canon.Lemmas.FurtherTheory.StolzTeichner.InvertibleTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelProduct
import Canon.Lemmas.FurtherTheory.StolzTeichner.NoEquivalence
import Canon.Lemmas.FurtherTheory.StolzTeichner.PowerMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.PowerRank
import Canon.Lemmas.FurtherTheory.StolzTeichner.SpinorPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnionSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnionVacua

/-!
# Tests of the fermionic twist and its powers
-/

namespace FurtherTheory.FermionicTwistTest

open CSManifold ModuleSheaf SuperCylinder TopologicalSpace Set Module Bordism.Over
open scoped Manifold ContDiff ComplexConjugate

universe u

section Spinors

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}

/-- The rotation of the circle by `τ` multiplies the Fourier mode `exp (2πikx) θ` by the number
`exp (2πikτ)`. -/
theorem isPullback_rotation {h : ∀ s ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), (τ s).im = 0} (k : ℤ)
    {a : (circle (p := 0) ⊤ 0).core.oddFunctions ⊤} :
    Fermion.IsPullback (rotation 0 hτ h) (mode ⊤ 0 k) a ↔ a = wind (k * τ 0) • mode ⊤ 0 k :=
  ⟨fun ha => ha.unique (SuperCylinder.isPullback_rotation k),
    fun e => e ▸ SuperCylinder.isPullback_rotation k⟩

/-- The rotation of the square torus by `v`, where `v ^ 2 = i`, divides its harmonic spinors by `v`.
So it multiplies the forms of degree `k` on them by `v ^ k`. -/
theorem relates_squareMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) {k : ℕ} {d d' :
    (SuperTorus.pointTorus (τ := fun _ => Complex.I) contDiffOn_const SuperTorus.im_I_pos
      1).closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ} :
    Fermion.Relates (SuperTorus.squareMap hv).toMap d d' ↔ d' = (v : ℂ) ^ k • d :=
  SuperTorus.relates_squareMap hv

/-- Forms of degree zero are numbers, and maps relate them if these are equal. -/
theorem relates_zero {S' S : CSManifold.{u}} {f : Hom S' S} {Y₀' Y₁' : Collar S'} {Y₀ Y₁ : Collar S}
    {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁} (φ : Bordism.Map f B' B)
    {d : B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ} {d' : B'.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ} :
    Fermion.Relates φ d d' ↔ d ![] = d' ![] :=
  ⟨fun h => h _ _ fun i => i.elim0, fun h a a' _ => Subsingleton.elim ![] a ▸
    Subsingleton.elim ![] a' ▸ h⟩

/-- Two closed surfaces have a disjoint union, whose harmonic spinors have a basis `d` that consists
of bases `b` and `c` of theirs.  The exterior product of the determinants of `b` and `c` is that of
`d`. -/
theorem exists_isWedge {S : CSManifold.{0}} (hS : S.IsPoint) {Y Z : EuclideanFamily S}
    (hY : IsProperMap Y.proj) (hZ : IsProperMap Z.proj) {k l : ℕ}
    (b : Basis (Fin k) ℂ (closedOverPoint Y hY).closedSpinors)
    (c : Basis (Fin l) ℂ (closedOverPoint Z hZ).closedSpinors) :
    ∃ (D : Bordism.Over (emptyOver 𝓘(ℝ, Unit) Unit S) (emptyOver _ _ _))
      (w : Union (closedOverPoint Y hY) (closedOverPoint Z hZ) D)
      (d : Basis (Fin (k + l)) ℂ D.closedSpinors),
      (∀ i, w.left.onSurface.IsPullback (d (Fin.castAdd l i)).1 (b i).1 ∧
        w.right.onSurface.IsPullback (d (Fin.castAdd l i)).1 (0 : Z.total.functions ⊤)) ∧
      (∀ i, w.left.onSurface.IsPullback (d (Fin.natAdd k i)).1 (0 : Y.total.functions ⊤) ∧
        w.right.onSurface.IsPullback (d (Fin.natAdd k i)).1 (c i).1) ∧
      ∀ d', Fermion.IsWedge w b.det c.det d' ↔ d' = d.det :=
  exists_union_closed hS hY hZ b c

open SuperTorus in
/-- Two circles cut the torus with periodic spin structure, which has the harmonic spinors `c θ`.
The pairing of these with a spinor `b` along the circles is given by the integral `∮ b θ`. -/
theorem isDeterminant_cut {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im}
    {b : (pointCut hτ h0 1).1.core.oddFunctions ⊤} {w : ℂ}
    (hw : (cutCollar hτ h0 1).IsPairing b (cutTheta hτ h0) w)
    {d : (pointTorus hτ h0 1).closedSpinors [⋀^Fin 1]→ₗ[ℂ] ℂ} :
    Fermion.IsDeterminant (pointGluing hτ h0 1) ![b] d ↔ d = w • thetaBasis.det :=
  isDeterminant_pointGluing hw

end Spinors

section Fermion

/-- The constant twist is not fermionic. -/
theorem isEmpty_fermion {T : Twist.{0} 𝓘(ℝ, Unit) Unit} (hT : FermionicPowers.IsConstant T) :
    IsEmpty (Fermion T) :=
  hT.isEmpty_fermion

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit} (F : Fermion T)
  (hS : (superDomain 0 0 ⊤).IsPoint)

/-- In the algebra of the circle the Fourier modes `ψₖ` of spinors satisfy the canonical
anticommutation relations `ψₖ ψₗ + ψₗ ψₖ = δ_{k+l,0}`. -/
theorem anticommute_mode (k l : ℤ) :
    (T.glue (.reflRight (refl pointCircle))).app ⊤ (F.spinor hS pointCircle (mode ⊤ 0 k))
      (F.spinor hS pointCircle (mode ⊤ 0 l)) +
    (T.glue (.reflRight (refl pointCircle))).app ⊤ (F.spinor hS pointCircle (mode ⊤ 0 l))
      (F.spinor hS pointCircle (mode ⊤ 0 k)) = if k + l = 0 then T.one pointCircle else 0 :=
  (F.isCliffordAlgebra hS (.reflRight _) rfl).2.1.anticommute k l

include F in
/-- This algebra is not zero. -/
theorem one_pointCircle_ne_zero : T.one pointCircle ≠ 0 :=
  (F.isCliffordAlgebra isPoint_superDomain (.reflRight _) rfl).one_ne_zero

/-- The vacuum of an identity bordism is the unit. -/
theorem vacuum_refl {S : CSManifold.{0}} (hS : S.IsPoint) (A : Collar.OverPoint S)
    (h : finrank ℂ (refl A).toBordism.closedSpinors = 0) :
    F.vacuum hS (refl A) 0 h (.constOfIsEmpty ℂ _ _ 1) = T.one A :=
  F.vacuum_refl hS A h

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}

/-- The rotation of the circle by `τ` multiplies the Fourier mode `ψₖ` in its algebra by the number
`exp (2πikτ)`. -/
theorem map_rotation {h : ∀ s ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), (τ s).im = 0} (k : ℤ) :
    (T.map (.ofCollar (A' := pointCircle) (A := pointCircle) (rotation 0 hτ h)
      (isFibrewise_rotation 0 hτ h) (Germ.isOver_const _ _))).app ⊤
        (F.spinor hS pointCircle (mode ⊤ 0 k)) =
          wind (k * τ 0) • F.spinor hS pointCircle (mode ⊤ 0 k) :=
  (F.map_spinor hS hS _ _ _ (SuperCylinder.isPullback_rotation (h := h) k)).trans (map_smul _ _ _)

section Cylinder

variable {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 ≤ (τ s).im}

/-- The cylinder over the point, with its map to the point. -/
noncomputable def pointCylinder (hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
    (h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 ≤ (τ s).im) :
    Bordism.Over pointCircle pointCircle :=
  ⟨cylinder 0 hτ h0, .const _ _ (), Germ.isOver_const _ _, Germ.isOver_const _ _⟩

/-- The vacuum of a cylinder commutes with the Fourier modes up to numbers, which are those by which
the modes change along the cylinder. -/
theorem mode_vacuum (k : ℤ) (h : finrank ℂ (pointCylinder hτ h0).closedSpinors = 0) (d) :
    (T.glue (.reflRight (pointCylinder hτ h0))).app ⊤ (F.spinor hS pointCircle (mode ⊤ 0 k))
      (F.vacuum hS (pointCylinder hτ h0) 0 h d) =
    wind (k * conj (τ 0)) • (T.glue (.reflLeft (pointCylinder hτ h0))).app ⊤
      (F.vacuum hS (pointCylinder hτ h0) 0 h d) (F.spinor hS pointCircle (mode ⊤ 0 k)) :=
  isVacuum_mode hτ h0 ((F.isFockModule_vacuum hS h).2.2.2.2.1 d) k

end Cylinder

section Closed

include F in
/-- A closed surface over the point gets a line, with the parity of the dimension of its harmonic
spinors, which is finite. -/
theorem exists_isFreeOn {S : CSManifold.{0}} (hS : S.IsPoint) {A₀ A₁ : Collar.OverPoint S}
    (B : Bordism.Over A₀ A₁) (_ : IsEmpty A₀.1.core.space) (_ : IsEmpty A₁.1.core.space) :
    FiniteDimensional ℂ B.closedSpinors ∧ ∃ e : (T.obj B).sections ⊤,
      (T.obj B).IsFreeOn e ∧ (T.obj B).HasDegree e (finrank ℂ B.closedSpinors) :=
  have := B.toBordism.finiteDimensional_closedSpinors hS
  ⟨this, F.exists_isFreeOn hS B rfl⟩

variable {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im}

include F in
/-- The torus with periodic spin structure has the harmonic spinors `c θ`, and its line is odd. -/
theorem exists_isFreeOn_periodic : ∃ e : (T.obj (SuperTorus.pointTorus hτ h0 1)).sections ⊤,
    (T.obj (SuperTorus.pointTorus hτ h0 1)).IsFreeOn e ∧
      (T.obj (SuperTorus.pointTorus hτ h0 1)).HasDegree e 1 :=
  SuperTorus.exists_isFreeOn_periodic F

include F in
/-- The lines of the other tori are even. -/
theorem exists_isFreeOn_torus {s : ℤˣ × ℤˣ} (hs : s ≠ 1) :
    ∃ e : (T.obj (SuperTorus.pointTorus hτ h0 s)).sections ⊤,
      (T.obj (SuperTorus.pointTorus hτ h0 s)).IsFreeOn e ∧
        (T.obj (SuperTorus.pointTorus hτ h0 s)).HasDegree e 0 :=
  SuperTorus.exists_isFreeOn_torus F hs

include F in
/-- The line is the dual of the harmonic spinors: the rotation of the square torus by `v`, where
`v ^ 2 = i`, divides these by `v` and multiplies the line by `v`. -/
theorem map_squareMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I)
    (x : (T.obj (SuperTorus.pointTorus contDiffOn_const SuperTorus.im_I_pos 1)).sections ⊤) :
    (T.map (SuperTorus.squareMap hv)).app ⊤ x = (v : ℂ) • x :=
  SuperTorus.map_squareMap F hv x

end Closed

section Union

open Fermion in
/-- Two circles have a disjoint union, on which the modes of both extend by zero.  The product of
two modes is that of these extensions in the algebra of the union. -/
theorem exists_union_mode : ∃ (D : Collar.OverPoint (superDomain 0 0 ⊤))
    (w : Union (refl pointCircle) (refl pointCircle) (refl D)), ∀ k l, ∃ d d',
      (IsPullback w.left.onSource d (mode ⊤ 0 k) ∧ IsPullback w.right.onSource d 0) ∧
      (IsPullback w.left.onSource d' 0 ∧ IsPullback w.right.onSource d' (mode ⊤ 0 l)) ∧
        (T.union w).app ⊤ (F.spinor hS pointCircle (mode ⊤ 0 k))
          (F.spinor hS pointCircle (mode ⊤ 0 l)) =
            (T.glue (.reflRight (refl D))).app ⊤ (F.spinor hS D d) (F.spinor hS D d') :=
  SuperCylinder.exists_union_mode.imp fun _ => .imp fun w h k l =>
    (h k l).imp fun _ => .imp fun _ h => ⟨h.1, h.2, F.union_spinor_mul hS w h.1 h.2⟩

/-- The vacua of a disjoint union of two closed surfaces are products. -/
theorem exists_union_vacuum {S : CSManifold.{0}} (hS : S.IsPoint) {Y Z : EuclideanFamily S}
    (hY : IsProperMap Y.proj) (hZ : IsProperMap Z.proj) {k l : ℕ}
    (b : Basis (Fin k) ℂ (closedOverPoint Y hY).closedSpinors)
    (c : Basis (Fin l) ℂ (closedOverPoint Z hZ).closedSpinors) (hb hc) :
    ∃ (D : Bordism.Over (emptyOver 𝓘(ℝ, Unit) Unit S) (emptyOver _ _ _))
      (w : Union (closedOverPoint Y hY) (closedOverPoint Z hZ) D) (hD : _)
      (d : Basis (Fin (k + l)) ℂ D.closedSpinors), Fermion.IsWedge w b.det c.det d.det ∧
        (T.union w).app ⊤ (F.vacuum hS _ k hb b.det) (F.vacuum hS _ l hc c.det) =
          F.vacuum hS D (k + l) hD d.det :=
  (exists_union_closed hS hY hZ b c).imp fun _ => .imp fun w h => h.elim fun d h =>
    ⟨(finrank_eq_card_basis d).trans (Fintype.card_fin _), d, (h.2.2 _).2 rfl,
      F.union_vacuum hS w k l hb hc _ _ _ _ ((h.2.2 _).2 rfl)⟩

end Union

section Cut

open SuperTorus

variable {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im}

/-- Two circles cut a torus into two annuli.  Gluing sends the vacua of the annuli to a generator of
the line of the torus if the spin structure is not periodic. -/
theorem isFreeOn_glue {s : ℤˣ × ℤˣ} (hs : s ≠ 1) :
    (T.obj (pointTorus hτ h0 s)).IsFreeOn ((T.glue (pointGluing hτ h0 s)).app ⊤
      (F.vacuum hS _ 0 finrank_pointSecond (.constOfIsEmpty ℂ _ _ 1))
      (F.vacuum hS _ 0 finrank_pointFirst (.constOfIsEmpty ℂ _ _ 1))) :=
  F.isFreeOn_glue hS _ _ _ (closedSpinors_pointTorus hs)

/-- If it is periodic, then the torus has the harmonic spinors `c θ` and gluing sends the vacua to
zero. -/
theorem glue_eq_zero : (T.glue (pointGluing hτ h0 1)).app ⊤
    (F.vacuum hS _ 0 finrank_pointSecond (.constOfIsEmpty ℂ _ _ 1))
    (F.vacuum hS _ 0 finrank_pointFirst (.constOfIsEmpty ℂ _ _ 1)) = 0 :=
  F.glue_eq_zero hS _ _ _ finrank_periodic odd_one

end Cut

end Fermion

section Powers

open FermionicPowers

/-- The twist of degree zero is constant, the fermionic one of degree minus one is not. -/
theorem isConstant_twist (P : FermionicPowers.{0}) :
    IsConstant (P.twist 0) ∧ ¬ IsConstant (P.twist (-1)) :=
  ⟨P.isPower 0, fun h => h.isEmpty_fermion.elim P.isFermionic.some⟩

/-- The twist of the empty part of the point, which is zero on nonempty collars and bordisms, is not
constant. -/
theorem not_isConstant_partTwist :
    ¬ IsConstant (partTwist 𝓘(ℝ, Unit) (⊥ : Clopens Unit)) :=
  fun h => zero_ne_one (finrank_partTwist.symm.trans h.hasRank.finrank_eq)

/-- The twists of degree one and minus one give dual lines to closed surfaces. -/
theorem exists_isTensor (P : FermionicPowers.{u}) {S : CSManifold.{u}} {A₀ A₁ : Collar.OverPoint S}
    (B : Bordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) :
    ∃ b : Bilinear ((P.twist 1).obj B) ((P.twist (-1)).obj B) (functionsSheaf S), b.IsTensor :=
  P.exists_isTensor B h₀ h₁

/-- The rotation of the square torus by `v`, where `v ^ 2 = i`, multiplies the line in degree `n` by
`v ^ (-n)`. -/
theorem map_squareMap_twist (P : FermionicPowers.{0}) (n : ℤ) {v : Circle}
    (hv : (v : ℂ) ^ 2 = Complex.I) (x : ((P.twist n).obj
      (SuperTorus.pointTorus contDiffOn_const SuperTorus.im_I_pos 1)).sections ⊤) :
    ((P.twist n).map (SuperTorus.squareMap hv)).app ⊤ x = (v : ℂ) ^ (-n) • x :=
  P.map_squareMap n hv x

/-- So a field theory of degree `n` is zero on the square torus unless `n` is divisible by eight, as
modular forms of weight `n / 2` are at `i`. -/
theorem act_square (P : FermionicPowers.{0}) {n : ℤ} (hn : ¬ 8 ∣ n)
    (Φ : FieldTheory (P.twist n) 𝓘(ℝ, Unit) Unit) : (Φ.act
      (SuperTorus.pointTorus (τ := fun _ => Complex.I) contDiffOn_const SuperTorus.im_I_pos 1)).app
        ⊤ = 0 :=
  P.act_square hn Φ

/-- Every twist is its own first power. -/
theorem isPower_one (T : Twist.{u} 𝓘(ℝ, Unit) Unit) : IsPower T 1 T :=
  ⟨_, isConstant_constantTwist, isProduct_constantTwist T⟩

/-- The powers of the constant twist are constant. -/
theorem isPower_constant (n : ℕ) :
    IsPower (constantTwist.{u} 𝓘(ℝ, Unit) Unit) n (constantTwist _ _) :=
  isPower_constantTwist n

/-- The second power of the twist of a set of labels is the twist of the pairs of labels. -/
theorem isPower_labelTwist (F : Type) [Finite F] :
    IsPower (labelTwist F 𝓘(ℝ, Unit) Unit) 2 (labelTwist (F × F) _ _) :=
  ⟨_, isPower_one _, isProduct_labelTwist⟩

/-- If the algebra that a twist gives to the circle has `m` generators, then that of its power with
the exponent `n` has the dimension `m ^ n`. -/
theorem finrank_isPower {T P : Twist.{0} 𝓘(ℝ, Unit) Unit} {m n : ℕ} (hT : T.HasRank m)
    (h : IsPower T n P) : finrank ℂ ((P.obj (refl pointCircle)).sections ⊤) = m ^ n :=
  (hT.isPower h).finrank_eq

/-- The identity of the constant twist is an equivalence. -/
theorem isEquivalence_constantTheory :
    IsEquivalence (constantTheory.{u}
      (.const () : C^∞⟮𝓘(ℝ, Unit), Unit; 𝓘(ℝ, Unit), Unit⟯)) := by
  have hm {S : CSManifold.{u}} (U) : Function.Injective ((mulBilinear S).app U) := fun x y h =>
    (mul_one (M := S.functions U) x).symm.trans ((LinearMap.congr_fun h (1 : S.functions U)).trans
      (mul_one (M := S.functions U) y))
  exact ⟨fun {S} _ => ⟨functionsSheaf S, functionsSheaf S, mulBilinear S, mulBilinear S,
    (1 : S.functions ⊤), hm, isTensorOver_mulBilinear S, (map_one (S.functions ⊤).parity).trans
      (one_smul ℤ (1 : S.functions ⊤)).symm, isFreeOn_functionsSheaf S⟩,
    fun {S} _ _ _ U => ⟨hm U, fun b v => subset_closure ⟨b.app U v (1 : S.functions U),
      congrArg _ (b.app_eq_mul v).symm⟩⟩⟩

section Invertible

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit} {Φ : FieldTheory T 𝓘(ℝ, Unit) Unit} (h : IsEquivalence Φ)
  {S : CSManifold.{0}} (hS : S.IsPoint)

include h hS

/-- If the values of a twist have finite dimension, then an equivalence is one in the sense of
Morita: `T(B)` consists of all linear maps between the modules of the collars of `B`. -/
theorem exists_act_eq {A₀ A₁ : Collar.OverPoint S} (B : Bordism.Over A₀ A₁)
    [FiniteDimensional ℂ ((T.obj B).sections ⊤)]
    (f : (Φ.obj A₀).sections ⊤ →L[ℂ] (Φ.obj A₁).sections ⊤) :
    ∃! x, ∀ y, (Φ.act B).app ⊤ x y = f y :=
  h.exists_act_eq hS B f

/-- The modules of an equivalence are irreducible. -/
theorem eq_top {A : Collar.OverPoint S} {W : Submodule ℂ ((Φ.obj A).sections ⊤)}
    (hW : IsClosed (W : Set ((Φ.obj A).sections ⊤)))
    (hm : ∀ a, ∀ x ∈ W, (Φ.act (refl A)).app ⊤ a x ∈ W) (h0 : W ≠ ⊥) : W = ⊤ :=
  h.eq_top hS hW hm h0

/-- The modules of an equivalence from the constant twist to itself have dimension one. -/
theorem finrank_eq_one (hT : IsConstant T) (A : Collar.OverPoint S) :
    finrank ℂ ((Φ.obj A).sections ⊤) = 1 :=
  h.finrank_eq_one hS hT A

end Invertible

/-- The twists of degree one and minus one are dual only up to completion: the algebra of the circle
in their product does not consist of maps of finite rank. -/
theorem not_isTensor (P : FermionicPowers.{0}) {Q : Twist.{0} 𝓘(ℝ, Unit) Unit}
    (hQ : IsProduct (P.twist 1) (P.twist (-1)) Q) {Φ : FieldTheory Q 𝓘(ℝ, Unit) Unit}
    (hΦ : IsEquivalence Φ) {N : ModuleSheaf (superDomain 0 0 ⊤)}
    (m : Bilinear N (Φ.obj pointCircle) (functionsSheaf _))
    (l : Bilinear (Φ.obj pointCircle) N (Q.obj (refl pointCircle)))
    (h : ∀ x n y, (Φ.act (refl pointCircle)).app ⊤ (l.app ⊤ x n) y =
      (show (superDomain 0 0 ⊤).functions ⊤ from m.app ⊤ n y) • x) : ¬ l.IsTensor :=
  P.not_isTensor hQ hΦ m l h

/-- The theory that evaluates functions on labellings at one of several labels is no equivalence:
its action is not injective. -/
theorem not_isEquivalence_labelTheory {F : Type} [Finite F] [Nontrivial F] (i : F) :
    ¬ IsEquivalence (labelTheory i (.const () : C^∞⟮𝓘(ℝ, Unit), Unit; 𝓘(ℝ, Unit), Unit⟯)) :=
  FurtherTheory.not_isEquivalence_labelTheory i

/-- The theory of the empty part of the point is no equivalence: its action on a torus does not give
all functions. -/
theorem not_isEquivalence_partTheory :
    ¬ IsEquivalence (partTheory ⊥ (.const () : C^∞⟮𝓘(ℝ, Unit), Unit; 𝓘(ℝ, Unit), Unit⟯)) :=
  FurtherTheory.not_isEquivalence_partTheory

end Powers

end FurtherTheory.FermionicTwistTest

namespace Supplements.FermionicTwist

open FurtherTheory CSManifold ModuleSheaf SuperTorus TopologicalSpace
open scoped Manifold ContDiff

universe u

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im}

/-- **Duality**: the twist of degree one is dual to the fermionic twist, which has the degree minus
one.  On closed surfaces their lines are dual to each other. -/
theorem exists_isTensor (P : FermionicPowers.{u}) : Nonempty (Fermion (P.twist (-1))) ∧
    ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.OverPoint S} (B : Bordism.Over A₀ A₁),
      IsEmpty A₀.1.core.space → IsEmpty A₁.1.core.space →
        ∃ b : Bilinear ((P.twist 1).obj B) ((P.twist (-1)).obj B) (functionsSheaf S), b.IsTensor :=
  ⟨P.isFermionic, fun B h₀ h₁ => P.exists_isTensor B h₀ h₁⟩

/-- Two circles cut a torus with periodic spin structure into two annuli.  What gluing makes of the
vacua of the annuli with a spinor `b` inserted along the circles. -/
noncomputable def glueSpinor {T : Twist.{0} 𝓘(ℝ, Unit) Unit} (F : Fermion T)
    (b : (pointCut hτ h0 1).1.core.oddFunctions ⊤) : (T.obj (pointTorus hτ h0 1)).sections ⊤ :=
  (T.glue (pointGluing hτ h0 1)).app ⊤
    (F.vacuum isPoint_superDomain _ 0 finrank_pointSecond (.constOfIsEmpty ℂ _ _ 1))
    ((T.glue (.reflRight (pointFirst hτ h0 1))).app ⊤
      (F.spinor isPoint_superDomain (pointCut hτ h0 1) b)
      (F.vacuum isPoint_superDomain _ 0 finrank_pointFirst (.constOfIsEmpty ℂ _ _ 1)))

/-- It is the integral `∮ b θ`, which is not always zero, times a generator of the line of the
torus. -/
theorem exists_glueSpinor {T : Twist.{0} 𝓘(ℝ, Unit) Unit} (F : Fermion T) :
    ∃ e, (T.obj (pointTorus hτ h0 1)).IsFreeOn e ∧
      (∃ b, (cutCollar hτ h0 1).IsPairing b (cutTheta hτ h0) 1) ∧
      ∀ b w, (cutCollar hτ h0 1).IsPairing b (cutTheta hτ h0) w → glueSpinor F b = w • e :=
  ⟨_, F.isFreeOn_vacuum isPoint_superDomain _ thetaBasis finrank_periodic,
    exists_isPairing_cutTheta, fun b _ h => (F.glue_vacuum isPoint_superDomain (pointGluing hτ h0 1)
      (.reflRight _) rfl 1 finrank_pointFirst finrank_pointSecond finrank_periodic ![b] _
        ((isDeterminant_pointGluing h).2 rfl)).trans (map_smul _ _ _)⟩

end Supplements.FermionicTwist
