import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Torus.Curves
import Canon.Lemmas.Goldman.Torus.Halting
import Canon.Lemmas.Goldman.Torus.Orientation
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Topology.CircleDegree
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar


/-!
# Goldman's bracket of closed curves: tests

The sign of a crossing is independent of the representative of the orientation, changes with the
order of the curves and with the orientation; the product runs first along the first curve; the
bracket is antisymmetric.  On the flat torus the meridian and the longitude are a generic pair with
bracket the class of the diagonal, the bracket of the meridian with a line counts all their
crossings, parallel lines are freely homotopic exactly when their directions agree, and examples
separate the two notions of position.  The free classes of loops in the circle are the integers, by
the degree.  Links with the earlier notions on closed curves.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Set Real Manifold

namespace Goldman

namespace LoopBracketSanity

section General

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Free loop classes are equal exactly when the loops are freely homotopic. -/
theorem freeLoopClass_mk_eq_iff (c c' : C(Circle, S)) :
    FreeLoopClass.mk c = FreeLoopClass.mk c' ↔ c.Homotopic c' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Every class is the class of a loop. -/
theorem freeLoopClass_mk_surjective : Function.Surjective (FreeLoopClass.mk (S := S)) :=
  fun c => Quotient.exists_rep c

/-- A quantity of loops that free homotopies leave alone is a function of the free class, and its
value on the class of a loop is the one on that loop, run in its direction. -/
theorem lift_freeLoopClass_mk {X : Type*} (f : C(Circle, S) → X)
    (hf : ∀ c c' : C(Circle, S), c.Homotopic c' → f c = f c') (c : C(Circle, S)) :
    Quotient.lift f hf (FreeLoopClass.mk c) = f c :=
  rfl

/-- The product at a crossing runs through the first curve in the first half of the turn and
through the second curve in the second half. -/
theorem productLoop_halves (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) (h : α s = β t) :
    productLoop α β s t h (Circle.exp (π / 2)) = α (s * Circle.exp π) ∧
      productLoop α β s t h (Circle.exp (3 * π / 2)) = β (t * Circle.exp π) := by
  constructor
  · rw [show π / 2 = 2 * π * (1 / 4) by ring]
    rw [productLoop, Torus.circleMapOfLoop_exp _ (by norm_num : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1),
      Path.extend_apply _ (by norm_num : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1), Path.trans_apply,
      dif_pos (show ((1 : ℝ) / 4) ≤ 1 / 2 by norm_num)]
    show α (s * Circle.exp (2 * π * (2 * (1 / 4)))) = _
    rw [show 2 * π * (2 * (1 / 4)) = π by ring]
  · rw [show 3 * π / 2 = 2 * π * (3 / 4) by ring]
    rw [productLoop, Torus.circleMapOfLoop_exp _ (by norm_num : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1),
      Path.extend_apply _ (by norm_num : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1), Path.trans_apply,
      dif_neg (show ¬ ((3 : ℝ) / 4) ≤ 1 / 2 by norm_num)]
    show β (t * Circle.exp (2 * π * (2 * (3 / 4) - 1))) = _
    rw [show 2 * π * (2 * (3 / 4) - 1) = π by ring]

/-- The based loop of a curve at any parameter has the free class of the curve itself: it runs
once around it, in its direction. -/
theorem mk_loopFrom (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) :
    FreeLoopClass.mk (circleMapOfLoop (loopFrom α s)) =
      FreeLoopClass.mk ⟨α, α.contMDiff.continuous⟩ := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  have he : ∀ z, circleMapOfLoop (loopFrom α (Circle.exp a)) z = α (Circle.exp a * z) := fun z => by
    obtain ⟨b, rfl⟩ := Circle.exp_surjective z
    have hb : Circle.exp b = Circle.exp (2 * π * Int.fract (b / (2 * π))) := by
      refine Circle.exp_eq_exp.2 ⟨⌊b / (2 * π)⌋, ?_⟩
      rw [Int.fract]
      field_simp
      ring
    have hu : Int.fract (b / (2 * π)) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [hb, Torus.circleMapOfLoop_exp _ hu, Path.extend_apply _ hu]
    rfl
  refine Quotient.sound ⟨{
    toFun := fun p => α (Circle.exp ((1 - (p.1 : ℝ)) * a) * p.2)
    continuous_toFun := α.contMDiff.continuous.comp (by fun_prop)
    map_zero_left := fun z => by simp [he z]
    map_one_left := fun z => by simp }⟩

/-- The free class of the product does not depend on the order of the two curves. -/
theorem mk_productLoop_comm (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) (h : α s = β t) :
    FreeLoopClass.mk (productLoop α β s t h) = FreeLoopClass.mk (productLoop β α t s h.symm) := by
  have hm : ∀ {p q : S} (e : p = q) (L : Path p p),
      FreeLoopClass.mk (circleMapOfLoop (L.cast e.symm e.symm)) =
        FreeLoopClass.mk (circleMapOfLoop L) := by
    rintro p q rfl L
    rfl
  have hc := freeClassOf_trans_comm (Path.Homotopic.Quotient.mk (loopFrom α s))
    (Path.Homotopic.Quotient.mk ((loopFrom β t).cast h h))
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans] at hc
  refine hc.trans (Eq.trans ?_ (hm h.symm _))
  rfl

/-- In a generic pair a crossing of the two curves is a simple point of the first. -/
theorem isGenericPair_simple (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (h : IsGenericPair α β) {s s' t : Circle}
    (hst : α s = β t) (hs : α s' = α s) : s' = s := by
  by_contra hne
  have h2 := h.2.2.1 (β t)
  have hsub : ({Sum.inl s, Sum.inl s', Sum.inr t} : Set (Circle ⊕ Circle)) ⊆
      Sum.elim α β ⁻¹' {β t} := by
    rintro a (rfl | rfl | rfl) <;> simp [hst, hs]
  have h3 := (Set.encard_le_encard hsub).trans h2
  rw [Set.encard_insert_of_notMem (by simp [Ne.symm hne]), Set.encard_pair (by simp)] at h3
  norm_num at h3

/-- General position does not depend on the order of the curves. -/
theorem meetsInGeneralPosition_comm (α β : C^∞⟮𝓡 1, Circle; J, S⟯) :
    MeetsInGeneralPosition α β ↔ MeetsInGeneralPosition β α := by
  suffices ∀ γ δ : C^∞⟮𝓡 1, Circle; J, S⟯,
      MeetsInGeneralPosition γ δ → MeetsInGeneralPosition δ γ from ⟨this α β, this β α⟩
  rintro γ δ ⟨h1, h2, h3, h4⟩
  refine ⟨h2, h1, (h3.image Prod.swap).subset fun st hst => ⟨st.swap, hst.symm, st.swap_swap⟩,
    fun t s h => ⟨LinearIndependent.pair_symm_iff.1 (h4 s t h.symm).1, (h4 s t h.symm).2.2,
      (h4 s t h.symm).2.1⟩⟩

variable [IsManifold J ∞ S] (o : Manifold.Orientation J S)

/-- The pair of velocities at a crossing. -/
abbrev velocities (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) :
    Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
  Torus.pair (circleVelocity α s) (circleVelocity β t)

/-- The value of a representative of the orientation on two vectors. -/
theorem someVector_pair (p : S) (v w : EuclideanSpace ℝ (Fin 2)) :
    (Module.Ray.someVector (o.toFun p) (Torus.pair v w) : ℝ) =
      (v 0 * w 1 - v 1 * w 0) * Module.Ray.someVector (o.toFun p)
        (Torus.pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) :=
  Torus.alternatingMap_pair (o.toFun p).someVector v w

/-- The sign is that of any representative of the orientation on the pair of velocities. -/
theorem intersectionSign_eq_of_representative (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle)
    (f : EuclideanSpace ℝ (Fin 2) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (hrep : rayOfNeZero ℝ f hf = o.toFun (α s)) :
    intersectionSign o α β s t = (SignType.sign (f (velocities α β s t)) : ℤ) := by
  have hray : rayOfNeZero ℝ _ (o.toFun (α s)).someVector_ne_zero = rayOfNeZero ℝ f hf :=
    (Module.Ray.someVector_ray _).trans hrep.symm
  obtain ⟨r, hr, hreq⟩ := ((ray_eq_iff _ _).1 hray).symm.exists_pos_left hf
    (o.toFun (α s)).someVector_ne_zero
  show ((SignType.sign ((Module.Ray.someVector (o.toFun (α s))) (velocities α β s t)) :
    SignType) : ℤ) = _
  rw [← hreq]
  show ((SignType.sign (r * f (velocities α β s t)) : SignType) : ℤ) = _
  rw [sign_mul, sign_pos hr, one_mul]

/-- Dependent velocities have sign zero, independent ones `1` or `-1`. -/
theorem intersectionSign_eq_zero_iff (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) :
    intersectionSign o α β s t = 0 ↔
      circleVelocity α s 0 * circleVelocity β t 1 -
        circleVelocity α s 1 * circleVelocity β t 0 = 0 := by
  set f := Module.Ray.someVector (o.toFun (α s)) with hf
  show ((SignType.sign (f (velocities α β s t)) : SignType) : ℤ) = 0 ↔ _
  have hne : f (Torus.pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ≠ 0 := by
    intro h0
    refine (o.toFun (α s)).someVector_ne_zero ?_
    rw [← hf]
    refine AlternatingMap.ext fun v => ?_
    have hv : v = Torus.pair (v (Fin.cast finrank_euclideanSpace_fin.symm 0))
        (v (Fin.cast finrank_euclideanSpace_fin.symm 1)) := by
      funext i
      have hi : i = Fin.cast finrank_euclideanSpace_fin.symm
          (Fin.cast finrank_euclideanSpace_fin i) := by simp
      generalize Fin.cast finrank_euclideanSpace_fin i = j at hi
      subst hi
      fin_cases j <;> simp [Torus.pair]
    rw [hv]
    exact (Torus.alternatingMap_pair f _ _).trans (mul_eq_zero_of_right _ h0)
  rw [show (f (velocities α β s t) : ℝ) = _ from someVector_pair o (α s) _ _, sign_mul, ← hf]
  rcases lt_trichotomy (circleVelocity α s 0 * circleVelocity β t 1 -
    circleVelocity α s 1 * circleVelocity β t 0) 0 with h | h | h
  · rcases hne.lt_or_gt with h' | h' <;> simp [sign_neg, sign_pos, h, h', h.ne]
  · simp [h]
  · rcases hne.lt_or_gt with h' | h' <;> simp [sign_neg, sign_pos, h, h', h.ne']

/-- Exchanging the curves changes the sign. -/
theorem intersectionSign_swap (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) (h : α s = β t) :
    intersectionSign o β α t s = -intersectionSign o α β s t := by
  have hf : Module.Ray.someVector (o.toFun (β t)) (velocities β α t s) =
      -Module.Ray.someVector (o.toFun (α s)) (velocities α β s t) := by
    have : ∀ p, p = α s → (Module.Ray.someVector (o.toFun p) (velocities β α t s) : ℝ) =
        -Module.Ray.someVector (o.toFun (α s)) (velocities α β s t) := by
      rintro p rfl
      rw [velocities, velocities, someVector_pair, someVector_pair o (α s) (circleVelocity α s)]
      ring
    exact this _ h.symm
  show ((SignType.sign (Module.Ray.someVector (o.toFun (β t)) (velocities β α t s)) :
    SignType) : ℤ) = -((SignType.sign (Module.Ray.someVector (o.toFun (α s))
      (velocities α β s t)) : SignType) : ℤ)
  rw [hf, Left.sign_neg]
  generalize SignType.sign (Module.Ray.someVector (o.toFun (α s)) (velocities α β s t) : ℝ) = e
  cases e <;> rfl

/-- Reversing the orientation changes the sign. -/
theorem intersectionSign_neg (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (s t : Circle) :
    intersectionSign (-o) α β s t = -intersectionSign o α β s t := by
  set f := Module.Ray.someVector (o.toFun (α s)) with hf
  have hne : f ≠ 0 := (o.toFun (α s)).someVector_ne_zero
  have h := intersectionSign_eq_of_representative (-o) α β s t (-f) (neg_ne_zero.2 hne) (by
    exact (neg_rayOfNeZero (R := ℝ) f hne).symm.trans (congrArg Neg.neg (Module.Ray.someVector_ray _)))
  rw [h]
  show ((SignType.sign (-(f (velocities α β s t))) : SignType) : ℤ) =
    -((SignType.sign (f (velocities α β s t)) : SignType) : ℤ)
  rw [Left.sign_neg]
  generalize SignType.sign (f (velocities α β s t) : ℝ) = e
  cases e <;> rfl

/-- Goldman's bracket is antisymmetric. -/
theorem loopBracket_comm (α β : C^∞⟮𝓡 1, Circle; J, S⟯) :
    loopBracket o β α = -loopBracket o α β := by
  let e : {st : Circle × Circle // α st.1 = β st.2} ≃ {st : Circle × Circle // β st.1 = α st.2} :=
    (Equiv.prodComm _ _).subtypeEquiv fun _ => eq_comm
  rw [loopBracket, loopBracket, ← finsum_neg_distrib, ← finsum_comp_equiv e]
  refine finsum_congr fun st => ?_
  rw [← Finsupp.single_neg, ← intersectionSign_swap o α β _ _ st.2,
    mk_productLoop_comm α β _ _ st.2]
  rfl

/-- Curves that do not meet have bracket zero. -/
theorem loopBracket_of_disjoint (α β : C^∞⟮𝓡 1, Circle; J, S⟯) (h : ∀ s t, α s ≠ β t) :
    loopBracket o α β = 0 := by
  have : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => h _ _ st.2⟩
  exact finsum_of_isEmpty _

end General

/-! ### Links with the earlier notions on closed curves -/

section Link

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The velocity is that of closed curves. -/
theorem circleVelocity_eq_velocity (α : ClosedCurve S) (s : Circle) :
    circleVelocity α s = α.velocity s :=
  rfl

/-- The loop at a point of a curve is the loop of closed curves. -/
theorem loopFrom_eq_loopAt (α : ClosedCurve S) (s : Circle) :
    loopFrom α s = α.loopAt (s := s) rfl :=
  Path.ext rfl

/-- The sign is that of closed curves, for the orientation with the same sign on the standard
basis. -/
theorem intersectionSign_eq_closedCurve [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (o' : HQFT.ManifoldOrientation (𝓡 2) S)
    (ho : ∀ x, (o'.sign x : ℤ) = (SignType.sign ((Module.Ray.someVector (o.toFun x))
      (Torus.pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) : ℝ) : ℤ))
    (α β : ClosedCurve S) (s t : Circle) :
    intersectionSign o α β s t = ClosedCurve.intersectionSign o' α β s t := by
  show ((SignType.sign ((Module.Ray.someVector (o.toFun (α s)))
    (Torus.pair (circleVelocity α s) (circleVelocity β t)) : ℝ) : SignType) : ℤ) = _
  rw [someVector_pair, sign_mul, ClosedCurve.intersectionSign, ho]
  simp only [ClosedCurve.velocityDet, circleVelocity_eq_velocity]
  generalize SignType.sign (ClosedCurve.velocity α s 0 * ClosedCurve.velocity β t 1 -
    ClosedCurve.velocity α s 1 * ClosedCurve.velocity β t 0) = a
  generalize SignType.sign ((Module.Ray.someVector (o.toFun (α s)))
    (Torus.pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) : ℝ) = b
  cases a <;> cases b <;> rfl

/-- The velocity is the value of the differential on a nonzero tangent vector of the circle. -/
theorem exists_mfderiv_eq_circleVelocity [IsManifold (𝓡 2) ∞ S] (α : ClosedCurve S) (s : Circle) :
    ∃ ξ : EuclideanSpace ℝ (Fin 1), ξ ≠ 0 ∧
      (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) α s) ξ = circleVelocity α s := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  refine ⟨Manifold.circleExpVelocity a, Manifold.circleExpVelocity_ne_zero a, ?_⟩
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => Circle.exp a * Circle.exp u) 0 :=
    (contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt (n := 1) one_ne_zero
  have hα : MDifferentiableAt (𝓡 1) (𝓡 2) α (Circle.exp a * Circle.exp 0) :=
    α.contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (I'' := 𝓡 2) (x := (0 : ℝ)) (g := α)
    (f := fun u : ℝ => Circle.exp a * Circle.exp u) hα hc (1 : ℝ)
  have he := Manifold.mfderiv_circleExp_mul_circleExp a 1
  have hfun : (fun t : ℝ => Circle.exp a * Circle.exp (1 * t)) =
      fun u => Circle.exp a * Circle.exp u := funext fun t => by rw [one_mul]
  rw [one_smul, hfun] at he
  rw [Circle.exp_zero, mul_one] at h
  refine Eq.trans ?_ h.symm
  exact congrArg _ he.symm

/-- On a surface without boundary a generic pair is exactly a generic immersion of two circles. -/
theorem isGenericPair_iff_isGenericImmersion [IsManifold (𝓡 2) ∞ S] (α β : ClosedCurve S) :
    IsGenericPair α β ↔ IsGenericImmersion (Sum.elim α β) := by
  have hsm : ContMDiff (𝓡 1) (𝓡 2) ∞ (Sum.elim α β) := α.contMDiff.sumElim β.contMDiff
  let T : Circle ⊕ Circle → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun a =>
    show _ →L[ℝ] _ from mfderiv (𝓡 1) (𝓡 2) (Sum.elim α β) a
  let vel : Circle ⊕ Circle → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (circleVelocity α) (circleVelocity β)
  have hd : ∀ a, MDifferentiableAt (𝓡 1) (𝓡 2) (Sum.elim α β) a :=
    fun a => hsm.mdifferentiableAt (by simp)
  have hl : ∀ s, T (Sum.inl s) = (show _ →L[ℝ] _ from mfderiv (𝓡 1) (𝓡 2) α s) := by
    intro s
    have h := mfderiv_comp (I := 𝓡 1) (I'' := 𝓡 2) (g := Sum.elim α β) (f := Sum.inl) s (hd _)
      ((ContMDiff.inl (n := 1)).mdifferentiableAt one_ne_zero)
    rw [show mfderiv (𝓡 1) (𝓡 1) (@Sum.inl Circle Circle) s = ContinuousLinearMap.id ℝ _ from
      mfderiv_sumInl (p := Sum.inl s) (q := s)] at h
    exact (h.trans (ContinuousLinearMap.comp_id _)).symm
  have hr : ∀ t, T (Sum.inr t) = (show _ →L[ℝ] _ from mfderiv (𝓡 1) (𝓡 2) β t) := by
    intro t
    have h := mfderiv_comp (I := 𝓡 1) (I'' := 𝓡 2) (g := Sum.elim α β) (f := Sum.inr) t (hd _)
      ((ContMDiff.inr (n := 1)).mdifferentiableAt one_ne_zero)
    rw [show mfderiv (𝓡 1) (𝓡 1) (@Sum.inr Circle Circle) t = ContinuousLinearMap.id ℝ _ from
      mfderiv_sumInr (q' := t)] at h
    exact (h.trans (ContinuousLinearMap.comp_id _)).symm
  have hT : ∀ a, ∃ ξ : EuclideanSpace ℝ (Fin 1), ξ ≠ 0 ∧ T a ξ = vel a ∧
      ∀ v, ∃ c : ℝ, v = c • ξ := by
    intro a
    have hspan : ∀ ξ : EuclideanSpace ℝ (Fin 1), ξ ≠ 0 → ∀ v, ∃ c : ℝ, v = c • ξ := fun ξ hξ v =>
      ((finrank_eq_one_iff_of_nonzero' ξ hξ).1 finrank_euclideanSpace_fin v).imp fun c hc => hc.symm
    rcases a with s | t
    · obtain ⟨ξ, hξ, h⟩ := exists_mfderiv_eq_circleVelocity α s
      exact ⟨ξ, hξ, by rw [hl]; exact h, hspan ξ hξ⟩
    · obtain ⟨ξ, hξ, h⟩ := exists_mfderiv_eq_circleVelocity β t
      exact ⟨ξ, hξ, by rw [hr]; exact h, hspan ξ hξ⟩
  have hinj : ∀ a, Function.Injective (T a) ↔ vel a ≠ 0 := by
    intro a
    obtain ⟨ξ, hξ, he, hs⟩ := hT a
    constructor
    · intro hi h0
      exact hξ (hi ((he.trans h0).trans (map_zero _).symm))
    · intro h0
      rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨c, rfl⟩ := hs v
      rw [map_smul, he, smul_eq_zero] at hv
      rw [hv.resolve_right h0, zero_smul]
  have hrange : ∀ a, LinearMap.range (T a).toLinearMap = Submodule.span ℝ {vel a} := by
    intro a
    obtain ⟨ξ, hξ, he, hs⟩ := hT a
    refine le_antisymm ?_ ?_
    · rintro w ⟨v, rfl⟩
      obtain ⟨c, rfl⟩ := hs v
      rw [ContinuousLinearMap.coe_coe, map_smul, he]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨ξ, he⟩
  have htr : ∀ a b, LinearMap.range (T a).toLinearMap ⊔ LinearMap.range (T b).toLinearMap = ⊤ ↔
      LinearIndependent ℝ ![vel a, vel b] := by
    intro a b
    rw [hrange, hrange, ← Submodule.span_union, Set.singleton_union,
      ← Matrix.range_cons_cons_empty (vel a) (vel b) Fin.elim0]
    constructor
    · intro h
      exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge
        finrank_euclideanSpace_fin.symm
    · intro h
      exact h.span_eq_top_of_card_eq_finrank finrank_euclideanSpace_fin.symm
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hsm, fun a => (hinj a).2 ?_, h3, fun a b hab he => (htr a b).2 (h4 a b hab he)⟩
    rcases a with s | t
    · exact h1 s
    · exact h2 t
  · intro h
    exact ⟨fun s => (hinj (Sum.inl s)).1 (h.injective_mfderiv _),
      fun t => (hinj (Sum.inr t)).1 (h.injective_mfderiv _), h.encard_fiber_le,
      fun a b hab he => (htr a b).1 (h.transverse a b hab he)⟩

end Link

/-! ### Based loops -/

section BasedLoops

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The free class of an element of the fundamental group. -/
def classOfLoop (g : FundamentalGroup X x) : FreeLoopClass X :=
  freeClassOf (FundamentalGroup.toPath g)

/-- The class of the element of a loop is the class of the loop run as a map of the circle. -/
theorem classOfLoop_fromPath (L : Path x x) :
    classOfLoop (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      FreeLoopClass.mk (circleMapOfLoop L) :=
  rfl

/-- The class of a based loop does not change under conjugation. -/
theorem classOfLoop_conj (c g : FundamentalGroup X x) :
    classOfLoop (c * g * c⁻¹) = classOfLoop g := by
  have h := freeClassOf_trans_comm (FundamentalGroup.toPath c⁻¹)
    (FundamentalGroup.toPath (c * g))
  refine (show classOfLoop (c * g * c⁻¹) = classOfLoop (c⁻¹ * (c * g)) from h).trans ?_
  rw [inv_mul_cancel_left]

/-- The classes of two based loops agree exactly when the loops are conjugate. -/
theorem classOfLoop_eq_iff (g g' : FundamentalGroup X x) :
    classOfLoop g = classOfLoop g' ↔ IsConj g g' := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_conj_of_freeClassOf_eq h
    refine isConj_iff.2 ⟨(FundamentalGroup.fromPath e)⁻¹, ?_⟩
    rw [inv_inv, mul_assoc]
    exact he.symm
  · intro h
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact (classOfLoop_conj c g).symm

/-- In a path-connected space every class is the class of a loop at the base point. -/
theorem classOfLoop_surjective [PathConnectedSpace X] :
    Function.Surjective (classOfLoop (x := x)) := fun z => by
  obtain ⟨p, a, rfl⟩ := exists_freeClassOf_eq z
  let c := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x p)
  exact ⟨FundamentalGroup.fromPath ((c.trans a).trans c.symm), freeClassOf_conj c a⟩

/-- **Free classes are conjugacy classes.** For a path-connected space the map `α ↦ |α|` from the
fundamental group is onto and induces a bijection of the conjugacy classes with the free
classes. -/
theorem exists_conjClasses_equiv [PathConnectedSpace X] (x : X) :
    ∃ e : ConjClasses (FundamentalGroup X x) ≃ FreeLoopClass X, ∀ L : Path x x,
      e (ConjClasses.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))) =
        FreeLoopClass.mk (circleMapOfLoop L) := by
  let φ : ConjClasses (FundamentalGroup X x) → FreeLoopClass X :=
    Quotient.lift classOfLoop fun g g' h => (classOfLoop_eq_iff g g').2 h
  refine ⟨Equiv.ofBijective φ ⟨fun a b h => ?_, fun z => ?_⟩, fun L => rfl⟩
  · obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨g', rfl⟩ := ConjClasses.mk_surjective b
    exact ConjClasses.mk_eq_mk_iff_isConj.2 ((classOfLoop_eq_iff g g').1 h)
  · obtain ⟨g, rfl⟩ := classOfLoop_surjective (x := x) z
    exact ⟨ConjClasses.mk g, rfl⟩

/-- For a commutative fundamental group the based loops have different free classes: they are its
elements. -/
theorem classOfLoop_injective_of_comm (h : ∀ a b : FundamentalGroup X x, a * b = b * a) :
    Function.Injective (classOfLoop (x := x)) := fun g g' e => by
  obtain ⟨c, rfl⟩ := isConj_iff.1 ((classOfLoop_eq_iff g g').1 e)
  rw [h c g, mul_inv_cancel_right]

variable (R : Type*) [CommRing R]

/-- The linear extension `Rπ → R π̂` of `α ↦ |α|`. -/
def classMapLinear : MonoidAlgebra R (FundamentalGroup X x) →ₗ[R] (FreeLoopClass X →₀ R) :=
  Finsupp.lmapDomain R R classOfLoop ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The span of the commutators of the group algebra. -/
def commutatorSpan : Submodule R (MonoidAlgebra R (FundamentalGroup X x)) :=
  Submodule.span R {z | ∃ a b, z = a * b - b * a}

/-- The linear extension sends the element of a loop to the class of the loop. -/
theorem classMapLinear_of (g : FundamentalGroup X x) :
    classMapLinear R (MonoidAlgebra.of R _ g) = Finsupp.single (classOfLoop g) 1 := by
  simp [classMapLinear]

/-- **`R π̂ ≅ Rπ / [Rπ, Rπ]`.** In a path-connected space the linear extension is onto and its
kernel is the span of the commutators. -/
theorem classMapLinear_ker [PathConnectedSpace X] :
    Function.Surjective (classMapLinear R (x := x)) ∧
      LinearMap.ker (classMapLinear R (x := x)) = commutatorSpan R := by
  classical
  let s : FreeLoopClass X → FundamentalGroup X x := Function.surjInv classOfLoop_surjective
  let back : (FreeLoopClass X →₀ R) →ₗ[R] MonoidAlgebra R (FundamentalGroup X x) :=
    Finsupp.linearCombination R fun z => MonoidAlgebra.of R _ (s z)
  have hs : ∀ z, classOfLoop (s z) = z := Function.surjInv_eq classOfLoop_surjective
  have hcomp : ∀ y, classMapLinear R (back y) = y := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
    | single z r =>
      simp only [back, Finsupp.linearCombination_single, map_smul, classMapLinear_of, hs,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨fun y => ⟨back y, hcomp y⟩, le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)⟩
  · suffices h : ∀ b, b - back (classMapLinear R b) ∈ commutatorSpan (x := x) R by
      have := h a
      rwa [LinearMap.mem_ker.1 ha, map_zero, sub_zero] at this
    intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hb hb'
    | single g r =>
      rw [← MonoidAlgebra.smul_of, map_smul, map_smul, classMapLinear_of, ← smul_sub]
      refine Submodule.smul_mem _ r ?_
      simp only [back, Finsupp.linearCombination_single, one_smul]
      obtain ⟨c, hc⟩ := isConj_iff.1 ((classOfLoop_eq_iff g _).1 (hs (classOfLoop g)).symm)
      refine Submodule.subset_span ⟨MonoidAlgebra.of R _ (g * c⁻¹), MonoidAlgebra.of R _ c, ?_⟩
      rw [← map_mul, ← map_mul, inv_mul_cancel_right, ← mul_assoc, hc]
  · rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']
    | single g r =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => rw [add_mul, mul_add, map_add, map_add, hb, hb']
      | single g' r' =>
        rw [← MonoidAlgebra.smul_of, ← MonoidAlgebra.smul_of, smul_mul_smul_comm,
          smul_mul_smul_comm, ← map_mul, ← map_mul, map_smul, map_smul, classMapLinear_of,
          classMapLinear_of, mul_comm r]
        congr 2
        rw [show g' * g = g⁻¹ * (g * g') * g⁻¹⁻¹ by group]
        exact (classOfLoop_conj g⁻¹ (g * g')).symm

end BasedLoops

/-! ### Loops in the circle -/

/-- The degree of a free homotopy class of loops in the circle, the number of turns of its loops. -/
def classDegree : FreeLoopClass Circle → ℤ :=
  Quotient.lift Circle.degree fun _ _ => Circle.degree_eq_of_homotopic

/-- The class of the loop `z ↦ z ^ n` in the circle has degree `n`. -/
theorem classDegree_mk_zpow (n : ℤ) :
    classDegree (FreeLoopClass.mk ⟨fun z => z ^ n, continuous_zpow n⟩) = n :=
  Circle.degree_zpow n

/-- Loops in the circle are freely homotopic when they have the same degree: their quotient is the
exponential of a real function, which is shrunk to `0`. -/
theorem homotopic_of_degree_eq {f g : C(Circle, Circle)} (h : Circle.degree f = Circle.degree g) :
    f.Homotopic g := by
  have hd : Circle.degree ⟨fun z => f z ^ (1 : ℤ) * g z ^ (-1 : ℤ), by fun_prop⟩ = 0 := by
    rw [Circle.degree_zpow_mul_zpow, h]
    ring
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hd
  have hf (z : Circle) : f z = Circle.exp (φ z) * g z := by
    rw [← hφ z]
    simp
  exact ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * φ p.2) * g p.2, by fun_prop⟩,
    fun z => by simp [hf], fun z => by simp⟩⟩

/-- The free homotopy classes of loops in the circle are the integers, by the degree. -/
theorem classDegree_bijective : Function.Bijective classDegree :=
  ⟨by
    rintro ⟨f⟩ ⟨g⟩ h
    exact Quotient.sound (homotopic_of_degree_eq h), fun n => ⟨_, classDegree_mk_zpow n⟩⟩

/-! ### The flat torus -/

open Torus

/-- The curve of a straight line of the torus. -/
abbrev tline (m n : ℤ) (q : EuclideanSpace ℝ (Fin 2)) : C^∞⟮𝓡 1, Circle; 𝓡 2, FlatTorus 2⟯ :=
  (line m n q).curve

/-- The class of a straight line. -/
abbrev lineClass (m n : ℤ) : FreeLoopClass (FlatTorus 2) :=
  FreeLoopClass.mk ⟨tline m n 0, (tline m n 0).contMDiff.continuous⟩

/-- Lines are freely homotopic exactly when their directions agree. -/
theorem lineClass_eq_iff (m n m' n' : ℤ) : lineClass m n = lineClass m' n' ↔ m = m' ∧ n = n' :=
  ⟨fun h => eq_of_mk_line_eq h, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- The meridian is not freely homotopic to a constant loop. -/
theorem mk_meridian_ne_mk_constant_line :
    FreeLoopClass.mk (⟨(line 1 0 0).curve, (line 1 0 0).curve.contMDiff.continuous⟩ :
        C(Circle, FlatTorus 2)) ≠
      FreeLoopClass.mk ⟨(line 0 0 0).curve, (line 0 0 0).curve.contMDiff.continuous⟩ :=
  fun h => one_ne_zero (α := ℤ) ((lineClass_eq_iff 1 0 0 0).1 h).1

/-- A line run backwards has another class: loops are oriented. -/
theorem lineClass_reverse_ne : lineClass (-1) 0 ≠ lineClass 1 0 :=
  fun h => absurd ((lineClass_eq_iff _ _ _ _).1 h).1 (by norm_num)


/-- The sign at a crossing of two lines is the sign of the determinant of their directions. -/
theorem intersectionSign_line (m n m' n' : ℤ) (q r : EuclideanSpace ℝ (Fin 2)) (s t : Circle) :
    intersectionSign (FlatTorus.orientation 2) (tline m n q) (tline m' n' r) s t =
      (SignType.sign ((m : ℝ) * n' - n * m') : ℤ) := by
  show ((SignType.sign ((Module.Ray.someVector ((FlatTorus.orientation 2).toFun _))
    (pair (circleVelocity (line m n q).curve s) (circleVelocity (line m' n' r).curve t)) : ℝ) :
      SignType) : ℤ) = _
  rw [someVector_pair, circleVelocity_line, circleVelocity_line, sign_mul,
    sign_pos (orientation_pos _), mul_one]
  simp only [PiLp.smul_apply, smul_eq_mul, vec_zero, vec_one]
  rw [show 1 / (2 * π) * (m : ℝ) * (1 / (2 * π) * (n' : ℝ)) -
      1 / (2 * π) * (n : ℝ) * (1 / (2 * π) * (m' : ℝ)) =
      (1 / (2 * π)) ^ 2 * ((m : ℝ) * n' - n * m') by ring, sign_mul, sign_pos (by positivity),
    one_mul]

/-- The meridian and the longitude meet only at their parameters `1`. -/
theorem meridian_eq_longitude_iff (s t : Circle) :
    meridian s = longitude t ↔ s = 1 ∧ t = 1 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective s
    obtain ⟨b, rfl⟩ := Circle.exp_surjective t
    rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
    obtain ⟨k, hk⟩ := h 0
    obtain ⟨l, hl⟩ := h 1
    simp [line, vec] at hk hl
    constructor
    · refine Circle.exp_eq_one.2 ⟨-k, ?_⟩
      push_cast
      field_simp at hk
      linarith
    · refine Circle.exp_eq_one.2 ⟨l, ?_⟩
      field_simp at hl
      linarith
  · rintro ⟨rfl, rfl⟩
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    simp [line]

/-- A straight line of primitive direction along an axis has no self crossing. -/
theorem axis_injective : Function.Injective meridian ∧ Function.Injective longitude := by
  constructor <;>
  · intro s t h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective s
    obtain ⟨b, rfl⟩ := Circle.exp_surjective t
    rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
    obtain ⟨k, hk⟩ := h 0
    obtain ⟨l, hl⟩ := h 1
    simp [line, vec] at hk hl
    first
      | (refine (Circle.exp_eq_exp.2 ⟨k, ?_⟩).symm; field_simp at hk; linarith)
      | (refine (Circle.exp_eq_exp.2 ⟨l, ?_⟩).symm; field_simp at hl; linarith)

/-- The velocities of the meridian and the longitude are independent. -/
theorem linearIndependent_meridian_longitude (s t : Circle) :
    LinearIndependent ℝ ![circleVelocity meridian s, circleVelocity longitude t] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [circleVelocity_line, circleVelocity_line] at hab
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
  simp [vec, pi_ne_zero] at h0 h1
  exact ⟨h0, h1⟩

/-- The meridian and the longitude are immersions. -/
theorem velocity_ne_zero :
    (∀ s, circleVelocity meridian s ≠ 0) ∧ ∀ t, circleVelocity longitude t ≠ 0 :=
  ⟨fun s => by simpa using (linearIndependent_meridian_longitude s 1).ne_zero 0,
    fun t => by simpa using (linearIndependent_meridian_longitude 1 t).ne_zero 1⟩

/-- The meridian and the longitude are in general position. -/
theorem meetsInGeneralPosition_meridian_longitude :
    MeetsInGeneralPosition meridian longitude := by
  refine ⟨velocity_ne_zero.1, velocity_ne_zero.2, ?_, fun s t h =>
    ⟨linearIndependent_meridian_longitude s t, fun s' hs => axis_injective.1 hs,
      fun t' ht => axis_injective.2 ht⟩⟩
  refine (Set.finite_singleton ((1 : Circle), (1 : Circle))).subset fun st hst => ?_
  obtain ⟨h1, h2⟩ := (meridian_eq_longitude_iff st.1 st.2).1 hst
  exact Prod.ext h1 h2

/-- The meridian and the longitude are a generic pair. -/
theorem isGenericPair_meridian_longitude : IsGenericPair meridian longitude := by
  refine ⟨velocity_ne_zero.1, velocity_ne_zero.2, fun p => ?_, ?_⟩
  · have hl : (meridian ⁻¹' {p}).Subsingleton :=
      fun x hx y hy => axis_injective.1 (hx.trans hy.symm)
    have hr : (longitude ⁻¹' {p}).Subsingleton :=
      fun x hx y hy => axis_injective.2 (hx.trans hy.symm)
    have : Sum.elim meridian longitude ⁻¹' {p} ⊆
        Sum.inl '' (meridian ⁻¹' {p}) ∪ Sum.inr '' (longitude ⁻¹' {p}) := by
      rintro (x | x) hx
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
    rw [show (2 : ℕ∞) = 1 + 1 by norm_num]
    exact add_le_add (Set.encard_le_one_iff_subsingleton.2 (hl.image _))
      (Set.encard_le_one_iff_subsingleton.2 (hr.image _))
  · rintro (s | s) (t | t) hne h
    · exact absurd (congrArg Sum.inl (axis_injective.1 h)) hne
    · exact linearIndependent_meridian_longitude s t
    · exact LinearIndependent.pair_symm_iff.1 (linearIndependent_meridian_longitude t s)
    · exact absurd (congrArg Sum.inr (axis_injective.2 h)) hne

/-- The sign of the meridian followed by the longitude is `1`, in the other order `-1`. -/
theorem intersectionSign_meridian_longitude (s t : Circle) :
    intersectionSign (FlatTorus.orientation 2) meridian longitude s t = 1 ∧
      intersectionSign (FlatTorus.orientation 2) longitude meridian t s = -1 := by
  constructor <;> rw [intersectionSign_line] <;> simp

/-- The product of the meridian and the longitude has the class of the diagonal: both are run
once and forwards. -/
theorem mk_productLoop_meridian_longitude (h : meridian 1 = longitude 1) :
    FreeLoopClass.mk (productLoop meridian longitude 1 1 h) = lineClass 1 1 :=
  (mk_productLoop_line 1 0 0 1 0 0 0 1 1 h).trans rfl

/-- The product of a meridian run twice with the longitude run backwards has the class `(2, -1)`. -/
theorem mk_productLoop_doubled (h : tline 2 0 0 1 = tline 0 (-1) 0 1) :
    FreeLoopClass.mk (productLoop (tline 2 0 0) (tline 0 (-1) 0) 1 1 h) = lineClass 2 (-1) :=
  (mk_productLoop_line 2 0 0 (-1) 0 0 0 1 1 h).trans rfl

/-- The bracket of meridian and longitude is the class of the diagonal, and in the other order
its negative. -/
theorem loopBracket_meridian_longitude :
    loopBracket (FlatTorus.orientation 2) meridian longitude =
        Finsupp.single (lineClass 1 1) 1 ∧
      loopBracket (FlatTorus.orientation 2) longitude meridian =
        Finsupp.single (lineClass 1 1) (-1) := by
  have h0 : meridian 1 = longitude 1 := (meridian_eq_longitude_iff 1 1).2 ⟨rfl, rfl⟩
  constructor
  · unfold loopBracket
    rw [finsum_eq_single _ ⟨(1, 1), h0⟩ (fun st hne => absurd
      (Subtype.ext (Prod.ext ((meridian_eq_longitude_iff _ _).1 st.2).1
        ((meridian_eq_longitude_iff _ _).1 st.2).2)) hne)]
    rw [(intersectionSign_meridian_longitude 1 1).1, mk_productLoop_line 1 0 0 1 0 0 0]
    rfl
  · unfold loopBracket
    rw [finsum_eq_single _ ⟨(1, 1), h0.symm⟩ (fun st hne => absurd
      (Subtype.ext (Prod.ext ((meridian_eq_longitude_iff _ _).1 st.2.symm).2
        ((meridian_eq_longitude_iff _ _).1 st.2.symm).1)) hne)]
    rw [(intersectionSign_meridian_longitude 1 1).2, mk_productLoop_line 0 1 1 0 0 0 0]
    rfl

/-- The bracket of meridian and longitude is not zero, and its class is neither factor's. -/
theorem loopBracket_meridian_longitude_ne_zero :
    loopBracket (FlatTorus.orientation 2) meridian longitude ≠ 0 ∧
      lineClass 1 1 ≠ lineClass 1 0 ∧ lineClass 1 1 ≠ lineClass 0 1 ∧
      lineClass 1 1 ≠ lineClass 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loopBracket_meridian_longitude.1]
    simp
  all_goals rw [Ne, lineClass_eq_iff]; norm_num

/-- The meridian meets a line of direction `(p, q)` where the parameter `t` of the line has
`t ^ q = 1`. -/
theorem meridian_eq_tline_iff (p q : ℤ) (s t : Circle) :
    meridian s = tline p q 0 t ↔ s = t ^ p ∧ t ^ q = 1 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  obtain ⟨b, rfl⟩ := Circle.exp_surjective t
  rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff, Fin.forall_fin_two,
    ← Circle.exp_zsmul, ← Circle.exp_zsmul, eq_comm (a := Circle.exp a), Circle.exp_eq_exp,
    Circle.exp_eq_one]
  refine and_congr (exists_congr fun k => ?_) (exists_congr fun k => ?_)
  · simp [line, vec]
    field_simp
    constructor <;> intro h <;> linarith
  · simp [line, vec]
    field_simp

/-- The meridian and a line of direction `(p, q)` cross at `|q|` pairs of parameters. -/
theorem card_crossings (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    Nat.card {st : Circle × Circle // meridian st.1 = tline p q 0 st.2} = q.natAbs := by
  have : NeZero q.natAbs := ⟨Int.natAbs_ne_zero.mpr hq⟩
  let e : {st : Circle × Circle // meridian st.1 = tline p q 0 st.2} ≃ {t : Circle // t ^ q = 1} :=
    { toFun st := ⟨st.1.2, ((meridian_eq_tline_iff p q _ _).1 st.2).2⟩
      invFun t := ⟨(t ^ p, t), (meridian_eq_tline_iff p q _ _).2 ⟨rfl, t.2⟩⟩
      left_inv st := Subtype.ext (Prod.ext ((meridian_eq_tline_iff p q _ _).1 st.2).1.symm rfl)
      right_inv _ := rfl }
  rw [Nat.card_congr (e.trans (toUnits.toEquiv.subtypeEquiv
    (q := (· ∈ rootsOfUnity q.natAbs Circle)) fun t => ?_)),
    Nat.card_congr (rootsOfUnityCircleEquiv q.natAbs).toEquiv, Complex.card_rootsOfUnity]
  rw [mem_rootsOfUnity, ← pow_natAbs_eq_one]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

/-- The bracket of the meridian with a line of direction `(p, q)` is `q` times the class of the line
of direction `(1 + p, q)`: all crossings are counted, with their signs. -/
theorem loopBracket_meridian_line (p q : ℤ) :
    loopBracket (FlatTorus.orientation 2) meridian (tline p q 0) =
      Finsupp.single (lineClass (1 + p) q) q := by
  have hterm : ∀ st : {st : Circle × Circle // meridian st.1 = tline p q 0 st.2},
      Finsupp.single (FreeLoopClass.mk (productLoop meridian (tline p q 0) st.1.1 st.1.2 st.2))
        (intersectionSign (FlatTorus.orientation 2) meridian (tline p q 0) st.1.1 st.1.2) =
      Finsupp.single (lineClass (1 + p) q) q.sign := fun st => by
    rw [intersectionSign_line, mk_productLoop_line 1 0 p q 0 0 0 st.1.1 st.1.2 st.2, zero_add,
      Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, sign_intCast, Int.sign_eq_sign]
  rw [loopBracket, finsum_congr hterm]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have : Finite {st : Circle × Circle // meridian st.1 = tline p q 0 st.2} :=
    Nat.finite_of_card_ne_zero (by rw [card_crossings p hq]; exact Int.natAbs_ne_zero.mpr hq)
  have := Fintype.ofFinite {st : Circle × Circle // meridian st.1 = tline p q 0 st.2}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_crossings p hq, Finsupp.smul_single, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]

/-- A curve is not in general position with itself, nor a generic pair with itself. -/
theorem not_meetsInGeneralPosition_self :
    ¬ MeetsInGeneralPosition meridian meridian ∧ ¬ IsGenericPair meridian meridian := by
  constructor
  · intro h
    exact (h.2.2.2 1 1 rfl).1.injective.ne (show (0 : Fin 2) ≠ 1 by decide) rfl
  · intro h
    exact (h.2.2.2 (Sum.inl 1) (Sum.inr 1) Sum.inl_ne_inr rfl).injective.ne
      (show (0 : Fin 2) ≠ 1 by decide) rfl

/-- A line run twice and a parallel line are in general position without being a generic
pair. -/
theorem doubled_line_generalPosition_not_generic :
    MeetsInGeneralPosition (tline 2 0 0) (tline 1 0 (!₂[0, 1 / 2])) ∧
      ¬ IsGenericPair (tline 2 0 0) (tline 1 0 (!₂[0, 1 / 2])) := by
  have hdis : ∀ s t, tline 2 0 0 s ≠ tline 1 0 (!₂[0, 1 / 2]) t := by
    intro s t h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective s
    obtain ⟨b, rfl⟩ := Circle.exp_surjective t
    rw [Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
    obtain ⟨l, hl⟩ := h 1
    simp [line, vec] at hl
    have h2 : ((2 * l : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  have hv : ∀ (m : ℤ) (q : EuclideanSpace ℝ (Fin 2)) (s : Circle), m ≠ 0 →
      circleVelocity (tline m 0 q) s ≠ 0 := by
    intro m q s hm h
    rw [circleVelocity_line] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [vec, pi_ne_zero] at h0
    exact hm h0
  refine ⟨⟨fun s => hv 2 _ s two_ne_zero, fun t => hv 1 _ t one_ne_zero,
    Set.finite_empty.subset fun st hst => hdis _ _ hst, fun s t h => absurd h (hdis s t)⟩, ?_⟩
  intro h
  have heq : tline 2 0 0 (1 : Circle) = tline 2 0 0 (Circle.exp π) := by
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp [line, vec]; field_simp⟩
    · exact ⟨0, by simp [line, vec]⟩
  have hne : (Sum.inl 1 : Circle ⊕ Circle) ≠ Sum.inl (Circle.exp π) := by
    intro hh
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (Sum.inl.inj hh).symm
    have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      exact mul_left_cancel₀ pi_ne_zero (by linarith)
    have := Int.cast_injective h2
    omega
  have hli := h.2.2.2 _ _ hne heq
  refine hli.injective.ne (show (0 : Fin 2) ≠ 1 by decide) ?_
  simp [circleVelocity_line]

/-- A constant curve is in no general position. -/
theorem not_meetsInGeneralPosition_constant (β : C^∞⟮𝓡 1, Circle; 𝓡 2, FlatTorus 2⟯) :
    ¬ MeetsInGeneralPosition (tline 0 0 0) β ∧ ¬ IsGenericPair (tline 0 0 0) β := by
  have h0 : circleVelocity (tline 0 0 0) 1 = 0 := by
    rw [circleVelocity_line]
    ext i
    fin_cases i <;> simp [vec]
  exact ⟨fun h => h.1 1 h0, fun h => h.1 1 h0⟩

/-- Both curves of a generic pair are immersions: the longitude, run so that it stands still at one
moment, has no double point and does not meet a parallel line, but the two are no generic pair. -/
theorem not_isGenericPair_halting : ¬ IsGenericPair halting.curve (tline 0 1 !₂[1 / 2, 0]) :=
  fun h => h.1 1 circleVelocity_halting

/-- The same in the other order. -/
theorem not_isGenericPair_halting_right :
    ¬ IsGenericPair (tline 0 1 !₂[1 / 2, 0]) halting.curve :=
  fun h => h.2.1 1 circleVelocity_halting

/-- A figure eight and a line through its double point have a triple point, so are not a generic
pair, although at that point every two branches cross transversally. -/
theorem not_isGenericPair_triple_point :
    ¬ IsGenericPair eight.curve meridian := by
  have h01 : eight.curve 1 = eight.curve (Circle.exp π) := by
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    simp [eight]
  have h0m : eight.curve 1 = meridian 1 := by
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp [eight, line, vec]
  intro h
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (isGenericPair_simple _ _ h h0m h01.symm)
  have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    exact mul_left_cancel₀ pi_ne_zero (by linarith)
  have := Int.cast_injective h2
  omega

/-- At that triple point every two branches cross transversally. -/
theorem triple_point_transversal :
    eight.curve 1 = eight.curve (Circle.exp π) ∧ eight.curve 1 = meridian 1 ∧
      LinearIndependent ℝ ![circleVelocity eight.curve 1,
        circleVelocity eight.curve (Circle.exp π)] ∧
      LinearIndependent ℝ ![circleVelocity eight.curve 1, circleVelocity meridian 1] := by
  have hd : ∀ a : ℝ, HasDerivAt eight.toFun
      !₂[Real.cos a / 4, Real.cos (2 * a) * 2 / 4] a := by
    intro a
    have h2 : HasDerivAt (fun t : ℝ => ![Real.sin t / 4, Real.sin (2 * t) / 4])
        ![Real.cos a / 4, Real.cos (2 * a) * 2 / 4] a := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using (Real.hasDerivAt_sin a).div_const 4
      · simpa [mul_comm] using (((Real.hasDerivAt_sin (2 * a)).comp a
          ((hasDerivAt_id a).const_mul 2)).div_const 4)
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt a h2
  have hv0 : circleVelocity eight.curve 1 = !₂[(1 : ℝ) / 4, 2 / 4] := by
    rw [← Circle.exp_zero, eight.circleVelocity_curve (hd 0)]
    simp
  have hvπ : circleVelocity eight.curve (Circle.exp π) = !₂[-(1 : ℝ) / 4, 2 / 4] := by
    rw [eight.circleVelocity_curve (hd π)]
    simp [neg_div]
  have h01 : eight.curve 1 = eight.curve (Circle.exp π) := by
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    simp [eight]
  have h0m : eight.curve 1 = meridian 1 := by
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp [eight, line, vec]
  refine ⟨h01, h0m, ?_, ?_⟩
  · rw [hv0, hvπ, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
    simp at e0 e1
    constructor <;> linarith
  · rw [hv0, circleVelocity_line, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
    simp [vec] at e0 e1
    have hb : b = 0 := by
      subst e1
      simpa [pi_ne_zero] using e0
    exact ⟨by simpa using e1, hb⟩

/-- Exchanging the meridian and the longitude changes the sign of the bracket. -/
theorem loopBracket_longitude_meridian :
    loopBracket (FlatTorus.orientation 2) longitude meridian =
      -loopBracket (FlatTorus.orientation 2) meridian longitude := by
  rw [loopBracket_meridian_longitude.1, loopBracket_meridian_longitude.2, ← Finsupp.single_neg]

/-- A curve that touches the meridian is not in general position with it. -/
theorem not_meetsInGeneralPosition_touching :
    ¬ MeetsInGeneralPosition touching.curve meridian := by
  intro h
  have h0 : touching.curve 1 = meridian 1 := by
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp [touching, line, vec]
  have hd : HasDerivAt touching.toFun ((1 / (2 * π)) • vec 1 0) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => ![t / (2 * π), (1 - Real.cos t) / 4])
        ![1 / (2 * π), 0] 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 * π)
      · simpa using (((Real.hasDerivAt_cos 0).const_sub 1).div_const 4)
    refine ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 h2).congr_deriv ?_
    ext i
    fin_cases i <;> simp [vec]
  have hv : circleVelocity touching.curve 1 = circleVelocity meridian 1 := by
    conv_lhs => rw [← Circle.exp_zero, touching.circleVelocity_curve hd]
    rw [circleVelocity_line]
  have hli := (h.2.2.2 1 1 h0).1
  rw [hv] at hli
  exact hli.injective.ne (show (0 : Fin 2) ≠ 1 by decide) rfl

/-- A curve with a double point on the other curve is not in general position with it. -/
theorem not_meetsInGeneralPosition_triple_point :
    ¬ MeetsInGeneralPosition eight.curve meridian := by
  intro h
  have hs := (h.2.2.2 1 1 triple_point_transversal.2.1).2.1 (Circle.exp π)
    triple_point_transversal.1.symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hs
  have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    exact mul_left_cancel₀ pi_ne_zero (by linarith)
  have := Int.cast_injective h2
  omega

/-- In the second place too, a curve with a double point on the other curve is not in general
position with it. -/
theorem not_meetsInGeneralPosition_triple_point_right :
    ¬ MeetsInGeneralPosition meridian eight.curve := fun h =>
  not_meetsInGeneralPosition_triple_point ((meetsInGeneralPosition_comm _ _).1 h)

/-- The second curve must be an immersion, even away from the first. -/
theorem not_meetsInGeneralPosition_constant_right :
    ¬ MeetsInGeneralPosition meridian (line 0 0 (!₂[0, 1 / 2])).curve := by
  intro h
  refine h.2.1 1 ?_
  rw [circleVelocity_line]
  ext i
  fin_cases i <;> simp [vec]

/-- Constant loops of the line are freely homotopic. -/
theorem mk_const_line :
    FreeLoopClass.mk (ContinuousMap.const Circle (0 : ℝ)) =
      FreeLoopClass.mk (ContinuousMap.const Circle 1) :=
  Quotient.sound ⟨{
    toFun := fun p => (p.1 : ℝ)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩

/-- At their crossing the meridian runs first in the product with the longitude. -/
theorem productLoop_meridian_longitude (h : meridian 1 = longitude 1) :
    productLoop meridian longitude 1 1 h (Circle.exp (π / 2)) = meridian (Circle.exp π) := by
  rw [(productLoop_halves meridian longitude 1 1 h).1, one_mul]

/-- A curve along the longitude that turns back on the far side of the torus. -/
def turning : Lift where
  toFun u := !₂[0, u / (2 * π) + Real.sin u / 5]
  smooth := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  periodic t k := by
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨-k, by simp [Real.sin_add_int_mul_two_pi]; field_simp; ring⟩

/-- The meridian begun half a turn away from the origin. -/
abbrev farMeridian : C^∞⟮𝓡 1, Circle; 𝓡 2, FlatTorus 2⟯ := tline 1 0 (!₂[1 / 2, 0])

/-- The turning curve starts upwards. -/
theorem circleVelocity_turning :
    circleVelocity turning.curve 1 = !₂[0, 1 / (2 * π) + 1 / 5] := by
  have h2 : HasDerivAt (fun u : ℝ => ![0, u / (2 * π) + Real.sin u / 5])
      ![0, 1 / (2 * π) + 1 / 5] 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have := ((hasDerivAt_id (0 : ℝ)).div_const (2 * π)).add
        ((Real.hasDerivAt_sin 0).div_const 5)
      rwa [Real.cos_zero] at this
  have h3 : HasDerivAt turning.toFun (!₂[0, 1 / (2 * π) + 1 / 5]) 0 :=
    ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 h2 :)
  rw [← Circle.exp_zero, turning.circleVelocity_curve h3]

/-- The far meridian meets the turning curve once, half a turn along the first and at the start
of the second. -/
theorem farMeridian_eq_turning_iff (s t : Circle) :
    farMeridian s = turning.curve t ↔ s = Circle.exp π ∧ t = 1 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective s
    rw [← Circle.exp_arg t, Lift.curve_exp, Lift.curve_exp, FlatTorus.proj_eq_proj_iff] at h
    have hb := Complex.abs_arg_le_pi (t : ℂ)
    rw [← Circle.exp_arg t]
    set b := Complex.arg (t : ℂ)
    obtain ⟨k, hk⟩ := h 0
    obtain ⟨l, hl⟩ := h 1
    simp [line, vec, turning] at hk hl
    have hl0 : l = 0 := by
      have hb1 : |b / (2 * π)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
        linarith
      have hb2 := Real.abs_sin_le_one b
      rw [abs_le] at hb1 hb2
      rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one, abs_lt]
      constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
    rw [hl0, Int.cast_zero] at hl
    have hb0 : b = 0 := by
      rw [abs_le] at hb
      rcases lt_trichotomy b 0 with h0 | h0 | h0
      · linarith [div_neg_of_neg_of_pos h0 Real.two_pi_pos,
          Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le hb.1]
      · exact h0
      · linarith [div_pos h0 Real.two_pi_pos, Real.sin_nonneg_of_nonneg_of_le_pi h0.le hb.2]
    refine ⟨Circle.exp_eq_exp.2 ⟨-k - 1, ?_⟩, by rw [hb0, Circle.exp_zero]⟩
    push_cast
    rw [← hk]
    field_simp
    ring
  · rintro ⟨rfl, rfl⟩
    rw [← Circle.exp_zero, Lift.curve_exp, Lift.curve_exp]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · refine ⟨-1, ?_⟩
      simp [line, vec, turning]
      field_simp
      norm_num
    · exact ⟨0, by simp [line, vec, turning]⟩

/-- The product of the far meridian and the turning curve at their crossing has the class of the
diagonal. -/
theorem mk_productLoop_turning (h : farMeridian (Circle.exp π) = turning.curve 1) :
    FreeLoopClass.mk (productLoop farMeridian turning.curve (Circle.exp π) 1 h) =
      lineClass 1 1 := by
  refine Quotient.sound (homotopic_of_lifts
    (fun u => !₂[1 + min (2 * u) 1, max (2 * u - 1) 0 + Real.sin (2 * π * max (2 * u - 1) 0) / 5])
    (fun u => 0 + u • vec 1 1) (by fun_prop) (by fun_prop) (fun u hu => ?_) (fun u _ => ?_) ?_)
  · rw [productLoop, Torus.circleMapOfLoop_exp _ hu, Path.extend_apply _ hu, Path.trans_apply]
    split_ifs with hu2
    · replace hu2 : u ≤ 1 / 2 := hu2
      show farMeridian (Circle.exp π * Circle.exp (2 * π * (2 * u))) = _
      rw [← Circle.exp_add, Lift.curve_exp, min_eq_left (by linarith), max_eq_right (by linarith)]
      congr 1
      ext i
      fin_cases i
      · simp [line, vec]
        field_simp
        ring
      · simp [line, vec]
    · replace hu2 : 1 / 2 < u := not_le.1 hu2
      rw [Path.cast_coe]
      show turning.curve (1 * Circle.exp (2 * π * (2 * u - 1))) = _
      rw [one_mul, Lift.curve_exp, min_eq_right (by linarith), max_eq_left (by linarith)]
      refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
      fin_cases i
      · exact ⟨2, by simp [turning]; norm_num⟩
      · refine ⟨0, ?_⟩
        simp [turning]
  · exact ((line _ _ 0).curve_exp _).trans (by simp [line])
  · ext i
    fin_cases i
    · simp [vec]
    · simp [vec]
      norm_num

/-- The bracket of the far meridian and the turning curve is the class of the diagonal: the sign
is read where the two curves cross. -/
theorem loopBracket_turning :
    loopBracket (FlatTorus.orientation 2) farMeridian turning.curve =
      Finsupp.single (lineClass 1 1) 1 := by
  have h0 := (farMeridian_eq_turning_iff _ _).2 ⟨rfl, rfl⟩
  have hs : intersectionSign (FlatTorus.orientation 2) farMeridian turning.curve (Circle.exp π) 1 =
      1 := by
    show ((SignType.sign ((Module.Ray.someVector ((FlatTorus.orientation 2).toFun _))
      (pair (circleVelocity farMeridian (Circle.exp π)) (circleVelocity turning.curve 1)) : ℝ) :
        SignType) : ℤ) = _
    rw [someVector_pair, circleVelocity_line, circleVelocity_turning, sign_mul,
      sign_pos (orientation_pos _), mul_one, sign_pos]
    · rfl
    simp [vec]
    positivity
  unfold loopBracket
  rw [finsum_eq_single _ ⟨(Circle.exp π, 1), h0⟩ (fun st hne => absurd
    (Subtype.ext (Prod.ext ((farMeridian_eq_turning_iff _ _).1 st.2).1
      ((farMeridian_eq_turning_iff _ _).1 st.2).2)) hne), hs, mk_productLoop_turning]

end LoopBracketSanity

end Goldman

end
