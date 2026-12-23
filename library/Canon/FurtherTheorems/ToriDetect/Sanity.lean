import Canon.Bordism.Higher.ClosedOneMorphism.Sanity
import Canon.Lemmas.HigherCat.TwoFold.Rules
import Canon.Lemmas.FurtherTheorems.ToriDetect.ClosedTorus
import Canon.Lemmas.FurtherTheorems.ToriDetect.MovedTorus
import Canon.Lemmas.FurtherTheorems.ToriDetect.SolidTorus
import Canon.FurtherTheorems.ToriDetect

/-!
# Tests of the framed torus and of invertible values there

* The framing carries the velocity of a curve on the first circle to its velocity in `ℂ` and the
  unit vector of the line to a unit vector pointing into the disc. It turns once along the first
  circle and is invariant under the rotations of the others.
* The framed torus bounds: a 2-morphism, the solid torus, leads from it to the empty manifold.
* It is the torus as a closed 1-morphism, lies over one point and determines the point.
* Up to isotopy the framed torus depends only on the component of the point, and for theories with a
  complete target so does the invertibility of the value there: one point and one frame in each
  component may be replaced by all points and frames.
* Invertible values at all structured tori, and the invertibility of a theory, give invertible
  values at the framed tori. The identity theory has none.
* Every component of `X` counts: the theory that records where one of two colours occurs has an
  invertible value at the framed torus of the other colour and none at that of its own.
-/

namespace FurtherTheorems.ToriDetect

open Bundle CategoryTheory Simplicial Opposite HigherCat HigherBord
open scoped Manifold ContDiff

variable {k : ℕ}

/-! ### The framing -/

/-- The tangent vectors of the first circle go to themselves: along a curve whose angles move with
the speeds `w` the first circle is passed with the velocity that the framing gives for `w`. -/
theorem hasDerivAt_exp_torusFraming {θ : ℝ → Fin (k + 1) → ℝ} {w : Fin (k + 1) → ℝ} {t : ℝ}
    (h : HasDerivAt θ w t) :
    HasDerivAt (fun s => (Circle.exp (θ s 0) : ℂ))
      (torusFraming (Circle.exp (θ t 0)) (w, 0)).1 t := by
  have h1 := ((hasDerivAt_pi.1 h 0).ofReal_comp.mul_const Complex.I).cexp
  have h2 : (torusFraming (Circle.exp (θ t 0)) (w, 0)).1 =
      Complex.exp (θ t 0 * Complex.I) * (w 0 * Complex.I) := by
    change (Circle.exp (θ t 0) : ℂ) * (w 0 * Complex.I - ((0 : ℝ) : ℂ)) = _
    rw [Circle.coe_exp, Complex.ofReal_zero, sub_zero]
  rw [h2]
  simpa only [Circle.coe_exp] using h1

/-- The unit vector of the line goes to the unit vector that points from the circle to the centre of
the disc. -/
theorem torusFraming_line (z : Circle) :
    (torusFraming z (0, 1) : ℂ × (Fin k → ℝ)) = (-(z : ℂ), 0) :=
  Prod.ext (by change (z : ℂ) * (((0 : ℝ) : ℂ) * Complex.I - ((1 : ℝ) : ℂ)) = -(z : ℂ); simp) rfl

/-- The framing turns once along the first circle. -/
theorem torusFraming_fst (z : Circle) (u : (Fin (k + 1) → ℝ) × ℝ) :
    (torusFraming z u).1 = z * (torusFraming 1 u).1 := by
  change (z : ℂ) * _ = z * (((1 : Circle) : ℂ) * _)
  rw [Circle.coe_one, one_mul]

/-! ### The framed torus -/

section FramedTorus

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The framed torus is a torus, regarded as a 1-morphism from the empty manifold to itself. -/
theorem exists_isClosedOneMorphism_framedTorus (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    ∃ M : Unoriented.BordismB.ClosedManifold (k + 1),
      Nonempty (M.carrier ≃ₘ⟮𝓡 (k + 1), ModelWithCorners.pi fun _ : Fin (k + 1) => 𝓡 1⟯
        (Fin (k + 1) → Circle)) ∧
      PBordStrGamma.IsClosedOneMorphism (framedTorus F x b) M :=
  ⟨Torus.flatTorusManifold (k + 1), ⟨Manifold.FlatTorus.piCircle⟩,
    isClosedOneMorphism_structuredTorus x _ _⟩

/-- The framed torus lies over the point `x`. -/
theorem proj_framedTorus {x : X} {b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x} :
    ∀ q ∈ (framedTorus F x b).1.2 0, q.2.proj = x := by
  rintro _ ⟨z, t, w, s, rfl⟩
  rfl

/-- The framed torus has points. -/
theorem nonempty_framedTorus (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    ((framedTorus F x b).1.2 0).Nonempty :=
  ⟨_, fun _ => 1, ⟨0, by norm_num⟩, 0, 0, rfl⟩

/-- Framed tori over different points of `X` are different. -/
theorem framedTorus_ne {x y : X} (h : x ≠ y) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x)
    (b' : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E y) : framedTorus F x b ≠ framedTorus F y b' := fun he => by
  obtain ⟨q, hq⟩ := nonempty_framedTorus (F := F) x b
  exact h ((proj_framedTorus q hq).symm.trans (proj_framedTorus q (he ▸ hq)))

/-- **The choices do not matter**: the framed tori for all points of one component of `X` and all
frames lie in one component of the space of 1-morphisms. -/
theorem piZero_mk_framedTorus {x y : X} (h : ZerothHomotopy.mk x = ZerothHomotopy.mk y)
    (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) (b' : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E y) :
    SSet.π₀.mk (framedTorus F x b) = SSet.π₀.mk (framedTorus F y b') :=
  piZero_mk_framedTorus_eq (Quotient.exact h) b b'

/-- **The framed torus bounds**: it is the source of a 2-morphism to the empty manifold, which fills
the first circle by a disc. -/
theorem framedTorus_bounds (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    ∃ q : TwoFold.Cell (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) 1 1 1,
      q.vertFace 1 = framedTorus F x b ∧ (q.vertFace 0).1.2 0 = ∅ :=
  exists_vertFace_eq_framedTorus x b

/-- The coordinates in `ℝ^∞` determine a complex vector. -/
theorem extendZero_realCoords_inj {m : ℕ} {v w : Fin m → ℂ}
    (h : extendZero (m + m) (realCoords v) = extendZero (m + m) (realCoords w)) : v = w :=
  funext fun i => by
    have hre := congrFun h (Fin.castAdd m i)
    have him := congrFun h (Fin.natAdd m i)
    simp only [extendZero, Fin.is_lt, dite_true, Fin.eta, realCoords, Fin.append_left,
      Fin.append_right] at hre him
    exact Complex.ext hre him

/-- **Rotations of the circles**: a rotation by `ζ` turns the value of the structure in the plane of
the disc by `ζ 0` and leaves its other components. So the framing turns with the first circle, and
it is invariant under the rotations of the others, as the framing of a Lie group is. -/
theorem rotate_mem_framedTorus {x : X} {b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x}
    (ζ : Fin (k + 1) → Circle) {z v : Fin (k + 1) → ℂ} {t s : ℝ} {c : ℂ × (Fin k → ℝ)}
    (h : (((extendZero ((k + 1) + (k + 1)) (realCoords z), ![0, t], ExtSimplex.vertex 0),
      (extendZero ((k + 1) + (k + 1)) (realCoords v), ![0, s])), TotalSpace.mk' F x (b c)) ∈
        (framedTorus F x b).1.2 0) :
    (((extendZero ((k + 1) + (k + 1)) (realCoords fun i => ζ i * z i), ![0, t],
      ExtSimplex.vertex 0), (extendZero ((k + 1) + (k + 1)) (realCoords fun i => ζ i * v i),
        ![0, s])), TotalSpace.mk' F x (b (ζ 0 * c.1, c.2))) ∈ (framedTorus F x b).1.2 0 := by
  obtain ⟨z', t', w, s', he⟩ := h
  obtain rfl := extendZero_realCoords_inj (congrArg (fun q : GraphInf F E (1 + 1) 0 => q.1.1.1) he)
  obtain rfl := extendZero_realCoords_inj (congrArg (fun q : GraphInf F E (1 + 1) 0 => q.1.2.1) he)
  obtain rfl : t = t' := congrFun (congrArg (fun q : GraphInf F E (1 + 1) 0 => q.1.1.2.1) he) 1
  obtain rfl : s = s' := congrFun (congrArg (fun q : GraphInf F E (1 + 1) 0 => q.1.2.2) he) 1
  have hc : c = torusFraming (z' 0) (w, s) :=
    b.injective (eq_of_heq (TotalSpace.mk.inj (congrArg Prod.snd he)).2)
  have hv : (fun i => (ζ i : ℂ) * (w i * Complex.I * z' i)) =
      fun i => w i * Complex.I * (ζ i * z' i : Circle) := funext fun i => by
    rw [Circle.coe_mul]
    ring
  have hc' : ((ζ 0 : ℂ) * c.1, c.2) = torusFraming (ζ 0 * z' 0) (w, s) := by
    rw [hc]
    exact Prod.ext (mul_assoc _ _ _).symm rfl
  exact ⟨fun i => ζ i * z' i, t', w, s, by rw [hv, hc']; rfl⟩

/-- At every point of the torus the structure sends the unit vector of the second direction to the
image under the frame of the inward normal of the first circle. -/
theorem snd_eq_of_mem_framedTorus {x : X} {b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x}
    {q : GraphInf F E (1 + 1) 0} (hq : q ∈ (framedTorus F x b).1.2 0) (h : q.1.2 = (0, ![0, 1])) :
    ∃ z : Fin (k + 1) → Circle,
      q.1.1.1 = extendZero ((k + 1) + (k + 1)) (realCoords fun i => (z i : ℂ)) ∧
        q.2 = TotalSpace.mk' F x (b (-(z 0 : ℂ), 0)) := by
  obtain ⟨z, t, w, s, rfl⟩ := hq
  have hs : s = 1 := congrFun (congrArg Prod.snd h) 1
  have hw : w = 0 := funext fun i => by
    have h0 := congrFun (congrArg Prod.fst h)
    have hre := h0 (Fin.castAdd (k + 1) i)
    have him := h0 (Fin.natAdd (k + 1) i)
    simp only [extendZero, Fin.is_lt, dite_true, Fin.eta, realCoords, Fin.append_left,
      Fin.append_right, Pi.zero_apply] at hre him
    have hz : (w i : ℂ) * Complex.I * z i = 0 := Complex.ext hre him
    simpa using hz
  subst hs hw
  exact ⟨z, rfl, congrArg (fun v => TotalSpace.mk' F x (b v)) (torusFraming_line (z 0))⟩

end FramedTorus

/-! ### Invertible values -/

section Values

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) C).Obj}

/-- Over every point of `X` the fibre has a frame. -/
theorem nonempty_frame (hF : Module.finrank ℝ F = 1 + (k + 1)) (x : X) :
    Nonempty ((ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  let e : (ℂ × (Fin k → ℝ)) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hF, Module.finrank_prod, Module.finrank_fin_fun, Complex.finrank_real_complex]
    omega)
  exact ⟨e.trans ((trivializationAt F E x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F E x)).symm⟩

/-- **One point and one frame in each component are enough**: for a complete target, a theory with
invertible values at the framed tori has an invertible value at the framed torus of every point and
every frame. -/
theorem hasInvertibleFramedTorusValues_iff (hF : Module.finrank ℝ F = 1 + (k + 1))
    (hC : IsSymmetricMonoidalComplete C) : HasInvertibleFramedTorusValues Z ↔
      ∀ (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x), IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
        ((symmMonoidalFun.evalAt C _ (framedTorus F x b)).app (op ⦋0⦌) Z) := by
  constructor
  · intro h x b
    obtain ⟨y, b', hy, h'⟩ := h (ZerothHomotopy.mk x)
    exact (TwoFold.invHor_congr hC (piZero_mk_framedTorus hy b' b)).1 h'
  · exact fun h => ZerothHomotopy.rec fun x =>
      (nonempty_frame (F := F) (E := E) hF x).elim fun b => ⟨x, b, rfl, h x b⟩

/-- Invertible values at the tori with all structures give invertible values at the framed tori. -/
theorem hasInvertibleFramedTorusValues_of_hasInvertibleTorusValues
    (hF : Module.finrank ℝ F = 1 + (k + 1)) (hZ : PBordStrGamma.HasInvertibleTorusValues Z) :
    HasInvertibleFramedTorusValues Z :=
  ZerothHomotopy.rec fun x => by
    obtain ⟨b⟩ := nonempty_frame (F := F) (E := E) hF x
    obtain ⟨M, hM, hp⟩ := exists_isClosedOneMorphism_framedTorus (F := F) x b
    exact ⟨x, b, rfl, hZ _ M hM hp⟩

/-- An invertible theory has invertible values at the framed tori. -/
theorem hasInvertibleFramedTorusValues_of_isInvertibleTheory
    (hF : Module.finrank ℝ F = 1 + (k + 1)) (hZ : symmMonoidalFun.IsInvertibleTheory Z) :
    HasInvertibleFramedTorusValues Z :=
  hasInvertibleFramedTorusValues_of_hasInvertibleTorusValues hF fun p _ _ _ =>
    hZ.2 1 Nat.one_pos (by omega) p

/-- The identity theory has no invertible value at a framed torus, for no manifold with points is an
invertible 1-morphism from the empty manifold to itself. -/
theorem not_hasInvertibleFramedTorusValues_id [Nonempty X] :
    ¬ HasInvertibleFramedTorusValues
      (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrGamma F E (1 + (k + 1)) (1 + 1)))) := fun h => by
  obtain ⟨x, b, -, h'⟩ := h (ZerothHomotopy.mk (Classical.arbitrary X))
  rw [MonoidalFunSanity.evalAt_ofNatTrans_id] at h'
  exact not_isInvertible_cellLine_of_nonempty _ (nonempty_framedTorus x b)
    (ClosedOneMorphismSanity.edgeSource_eq_empty (isClosedOneMorphism_structuredTorus x _ _)) h'

end Values

section Colours

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Bool → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The theory that records where the colour `true` occurs has an invertible value at the framed
torus of the colour `false`. -/
theorem isInvertible_colourTrans_framedTorus_false (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E false) :
    IsInvertible ((twoColourTarget.obj (1 : ℕ)).cellLine 1)
      ((symmMonoidalFun.evalAt twoColourTarget _ (framedTorus F false b)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (colourTrans F E (1 + (k + 1)) {true}))) := by
  rw [MonoidalFunSanity.evalAt_ofNatTrans]
  exact isInvertible_colours _ (Set.mem_singleton true)
    fun q hq => by rw [proj_framedTorus q hq]; exact Bool.false_ne_true

/-- **One component is not enough**: that theory has no invertible value at the framed torus of the
colour `true`, and so does not have invertible values at the framed tori. -/
theorem not_hasInvertibleFramedTorusValues_colourTrans :
    ¬ HasInvertibleFramedTorusValues (k := k)
      (symmMonoidalFun.ofNatTrans (colourTrans F E (1 + (k + 1)) {true})) := fun h => by
  obtain ⟨x, b, hx, h'⟩ := h (ZerothHomotopy.mk true)
  let γ := Joined.somePath (show Joined x true from Quotient.exact hx)
  obtain rfl : x = true := γ.source.symm.trans
    ((PreconnectedSpace.constant inferInstance γ.continuous).trans γ.target)
  rw [MonoidalFunSanity.evalAt_ofNatTrans] at h'
  refine not_isInvertible_colours (Set.mem_singleton true) _ (fun y hy =>
    ((isClosedOneMorphism_structuredTorus true _ _).2 y hy).1) (fun c hc => ?_) h'
  obtain ⟨q, hq⟩ := nonempty_framedTorus (F := F) true b
  exact ⟨q, hq, (proj_framedTorus q hq).trans hc.symm⟩

end Colours

end FurtherTheorems.ToriDetect
