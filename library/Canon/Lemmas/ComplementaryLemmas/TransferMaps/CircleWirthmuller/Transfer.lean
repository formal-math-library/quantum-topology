import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Join
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Polar
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.SmashLevels

/-!
# The transfer of representatives for the circle

A representative `g` of a stable class of `Y ∧ S^1` for the roots of unity gives a representative of
a stable class of `S^1 ⋉ Y` for the circle, on an indexing space that is larger by the plane. Its
value at the point `z ^ s * exp x` of the plane is `z [1, g (z⁻¹ q, y) x]`.

## Main definitions

* `ComplementaryLemmas.TransferMaps.transferRep`: the transfer of representatives.
-/

open CategoryTheory OrthogonalGSpectrum Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild UnderlyingPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse Circle U}
  {s : ℕ+} {Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)} {T W : 𝒰.indexingSet}
  (E : PlaneExtension s W) {A : Type} [TopologicalSpace A] {B : Set A}

theorem halfMap_infty (q : SmashLevel Y.obj.V 1 (nn W)) :
    halfMap Y E (q, .infty) = Y.obj.V.base (nn E.V) := by
  induction q using Quot.ind with | mk p => ?_
  obtain ⟨y, l⟩ := p
  induction l using OnePoint.rec <;> exact planeMap_infty Y E y

variable (Y T W B) in
/-- The representatives of stable classes of `Y ∧ S^1` for the roots of unity. -/
abbrev RootsRep : Type :=
  (smashPre 𝒰 Y).StableRep ⊤ (restrictIndex _ T) B (fun _ y => y) (restrictIndex _ W)

/-- The function of a representative. -/
def repMap (g : RootsRep Y T W B) : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × A, SmashLevel Y.obj.V 1 (nn W)) :=
  g.toFun

theorem repMap_act (g : RootsRep Y T W B) (h : rootsOfUnity s) (q : OnePoint ↥(W.1 ⊓ T.1ᗮ))
    (y : A) : repMap g (sphereAct W T h q, y) =
      (smashPre 𝒰 Y).act (restrictIndex _ W) h (repMap g (q, y)) := by
  induction q using OnePoint.rec with
  | infty =>
    exact (g.map_infty y).trans (((smashPre 𝒰 Y).act_base (restrictIndex _ W) h).symm.trans
      (congrArg _ (g.map_infty y).symm))
  | coe q => exact g.map_act h (Subgroup.mem_top _) q _ y rfl

theorem continuous_inductionMk {S : Type*} [TopologicalSpace S] {n : ℕ} {f : S → Circle}
    {y : S → Y.obj.V.X n} (hf : Continuous f) (hy : Continuous y) :
    Continuous fun x => inductionMk (Y := Y) (f x) (y x) :=
  (isQuotientMap_inductionMk (Y := Y) n).continuous.comp (hf.prodMk hy)

/-- The map `(z, q, y, x) ↦ z [1, g (z⁻¹ q, y) x]`. -/
def twistMap (g : RootsRep Y T W B) :
    C(Circle × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℝ, InductionLevel Y (nn E.V)) where
  toFun p := inductionMk (Y := Y) p.1 (turnLevel Y E.V p.1
    (halfMap Y E (repMap g (sphereAct W T p.1⁻¹ p.2.1.1, p.2.1.2), p.2.2)))
  continuous_toFun := by
    have h : Continuous fun p : Circle × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℝ =>
        sphereAct W T p.1⁻¹ p.2.1.1 := continuous_sphereAct W T (by fun_prop) (by fun_prop)
    exact continuous_inductionMk continuous_fst
      (continuous_turnLevel Y continuous_fst ((halfMap Y E).continuous.comp (by fun_prop)))

theorem twistMap_mul (g : RootsRep Y T W B) (z : Circle) (h : rootsOfUnity s)
    (p : (OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℝ) :
    twistMap E g (z * h, p) = twistMap E g (z, p) := by
  obtain ⟨⟨q, y⟩, x⟩ := p
  have e : repMap g (sphereAct W T z⁻¹ q, y) = (smashPre 𝒰 Y).act (restrictIndex _ W) h
      (repMap g (sphereAct W T (z * (h : Circle))⁻¹ q, y)) := by
    rw [← repMap_act, ← sphereAct_mul, mul_inv, mul_comm z⁻¹, mul_inv_cancel_left]
  have e' := halfMap_act Y E h (repMap g (sphereAct W T (z * (h : Circle))⁻¹ q, y)) x
  refine (inductionMk_mul (Y := Y) z h _).trans (congrArg (inductionMk (Y := Y) z) ?_)
  rw [← turnLevel_smul, turnLevel_mul, e, e', turnLevel_smul]

theorem inductionMk_turnLevel_base (V : 𝒰.indexingSet) (w z : Circle) :
    inductionMk (Y := Y) w (turnLevel Y V z (Y.obj.V.base _)) = (inducedPre 𝒰 Y).base V :=
  (congrArg (inductionMk (Y := Y) w) (turnLevel_base Y z)).trans (inductionMk_base _ _ _)

theorem twistMap_infty (g : RootsRep Y T W B) (z : Circle) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) :
    twistMap E g (z, p, .infty) = (inducedPre 𝒰 Y).base E.V :=
  (congrArg (fun y => inductionMk (Y := Y) z (turnLevel Y E.V z y)) (halfMap_infty E _)).trans
    (inductionMk_turnLevel_base _ _ _)

/-- The map from `S^{W-T} × A × S^ℂ` to `S^1 ⋉ Y_V` that is given by a representative. -/
def transferMap (g : RootsRep Y T W B) :
    C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℂ, InductionLevel Y (nn E.V)) :=
  polarLift (twistMap E g) (twistMap_mul E g) (twistMap_infty E g)

theorem transferMap_congr {A' : Type} [TopologicalSpace A'] {B' : Set A'} (g : RootsRep Y T W B)
    (g' : RootsRep Y T W B') {y : A} {y' : A'} (h : ∀ q, repMap g (q, y) = repMap g' (q, y'))
    (q : OnePoint ↥(W.1 ⊓ T.1ᗮ)) (v : OnePoint ℂ) :
    transferMap E g ((q, y), v) = transferMap E g' ((q, y'), v) := by
  induction v using polar_ind s with
  | infty => exact (polarLift_infty _ _ _ _).trans (polarLift_infty _ _ _ _).symm
  | zero => exact (polarLift_zero _ _ _ _).trans (polarLift_zero _ _ _ _).symm
  | polar z x =>
    refine (polarLift_polar _ _ _ _ _ _).trans (Eq.trans ?_ (polarLift_polar _ _ _ z _ x).symm)
    exact congrArg (fun p => inductionMk (Y := Y) z (turnLevel Y E.V z (halfMap Y E (p, x)))) (h _)

theorem transferMap_base (g : RootsRep Y T W B) {p : OnePoint ↥(W.1 ⊓ T.1ᗮ) × A}
    (h : ∀ z, repMap g (sphereAct W T z p.1, p.2) = SmashProduct.base _ _) (v : OnePoint ℂ) :
    transferMap E g (p, v) = (inducedPre 𝒰 Y).base E.V := by
  induction v using polar_ind s with
  | infty => exact polarLift_infty _ _ _ _
  | zero => exact polarLift_zero _ _ _ _
  | polar z x =>
    refine (polarLift_polar _ _ _ _ _ _).trans (Eq.trans ?_ (inductionMk_turnLevel_base E.V z z))
    exact congrArg (fun y => inductionMk (Y := Y) z (turnLevel Y E.V z y))
      ((congrArg (fun q => halfMap Y E (q, x)) (h _)).trans (planeMap_base Y E _))

theorem transferMap_act (g : RootsRep Y T W B) (z : Circle) (q : OnePoint ↥(W.1 ⊓ T.1ᗮ)) (y : A)
    (v : OnePoint ℂ) : transferMap E g ((sphereAct W T z q, y), turnSphere (z ^ (s : ℕ)) v) =
      (inducedPre 𝒰 Y).act E.V z (transferMap E g ((q, y), v)) := by
  have h₀ := (inducedPre 𝒰 Y).act_base E.V z
  induction v using polar_ind s with
  | infty =>
    exact (polarLift_infty _ _ _ _).trans
      (h₀.symm.trans (congrArg _ (polarLift_infty _ _ _ _).symm))
  | zero =>
    exact (congrArg (fun v : ℂ => transferMap E g ((_, y), .some v)) (mul_zero _)).trans
      ((polarLift_zero _ _ _ _).trans (h₀.symm.trans (congrArg _ (polarLift_zero _ _ _ _).symm)))
  | polar w x =>
    have e : ((z ^ (s : ℕ) : Circle) : ℂ) * ((w ^ (s : ℕ) : Circle) * Complex.exp x) =
        ((z * w) ^ (s : ℕ) : Circle) * Complex.exp x := by
      rw [mul_pow, Circle.coe_mul, mul_assoc]
    refine (congrArg (fun v : ℂ => transferMap E g ((_, y), .some v)) e).trans
      ((polarLift_polar _ _ _ _ _ _).trans
        (Eq.trans ?_ (congrArg _ (polarLift_polar _ _ _ w _ x).symm)))
    have e' : sphereAct W T (z * w)⁻¹ (sphereAct W T z q) = sphereAct W T w⁻¹ q := by
      rw [← sphereAct_mul, mul_inv_rev, inv_mul_cancel_right]
    show inductionMk (Y := Y) (z * w) (turnLevel Y E.V (z * w) (halfMap Y E
      (repMap g (sphereAct W T (z * w)⁻¹ (sphereAct W T z q), y), x))) = inductionMk (Y := Y)
        (z * w) (turnLevel Y E.V z (turnLevel Y E.V w (halfMap Y E
          (repMap g (sphereAct W T w⁻¹ q, y), x))))
    rw [← turnLevel_mul, ← e']

theorem isJoinable_transfer (g : RootsRep Y T W B) :
    IsJoinable (X := inducedPre 𝒰 Y) B (coordMap (T := T) E (transferMap E g)) :=
  isJoinable_circle E (fun y => transferMap_base E g fun _ => g.map_infty y)
    (fun _ => polarLift_infty _ _ _ _)
    (fun _ y hy => transferMap_base E g fun _ => g.map_base _ y hy) (transferMap_act E g)

/-- The representative for the circle that is given by one for the roots of unity. -/
def transferRep (g : RootsRep Y T W B) : (inducedPre 𝒰 Y).StableRep ⊤ T B (fun _ y => y) E.V :=
  joinRep g.le E.le _ (isJoinable_transfer E g)

theorem transferRep_homot {g g' : RootsRep Y T W B} (h : g.Homot g') :
    (transferRep E g).Homot (transferRep E g') := by
  obtain ⟨F, h₀, h₁⟩ := exists_rep_of_homot h
  exact homot_of_isJoinable (T := T) (W := W) g.le E.le (isJoinable_transfer E F)
    (fun _ y => transferMap_congr E F g (fun q => h₀ q y) _ _)
    fun _ y => transferMap_congr E F g' (fun q => h₁ q y) _ _

end ComplementaryLemmas.TransferMaps
