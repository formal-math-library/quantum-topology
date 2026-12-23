import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleData
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Levels

/-!
# Levels of a suspension over representations of the circle

For an orthogonal spectrum `Y` with an action of the roots of unity and indexing spaces `W` and `V`
of the circle with complement the plane, the structure map of `Y ∧ S^1` from the level of `W` to the
level of `V` is homotopic to a map in which the line of the suspension has changed places with a
line of the plane.

## Main definitions

* `ComplementaryLemmas.TransferMaps.halfMap`: the map `(y ∧ l, x) ↦ y (x - i l)` from `(Y_W ∧ S^1) × S^1`
  to `Y_V`.
* `ComplementaryLemmas.TransferMaps.turnMap`: the homotopy from the structure map to the map
  `(y ∧ l, x + i u) ↦ y (x - i l) ∧ u`.
-/

open CategoryTheory OrthogonalGSpectrum Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild UnderlyingPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse Circle U}
  {s : ℕ+} (Y : OrthogonalGSpectrum.{0} (rootsOfUnity s)) {W : 𝒰.indexingSet}
  (E : PlaneExtension s W)

/-- The coordinates `(v, l) ↦ (x + i (u cos θ - l sin θ), u sin θ + l cos θ)`, for `v = x + i u` and
`θ = π t / 2`. -/
def quarterTurn (t : ℝ) (p : ℂ × (Fin 1 → ℝ)) : ℂ × (Fin 1 → ℝ) :=
  (⟨p.1.re, Real.cos (Real.pi / 2 * t) * p.1.im - Real.sin (Real.pi / 2 * t) * p.2 0⟩,
    fun _ => Real.sin (Real.pi / 2 * t) * p.1.im + Real.cos (Real.pi / 2 * t) * p.2 0)

theorem continuous_quarterTurn :
    Continuous fun p : ℝ × ℂ × (Fin 1 → ℝ) => quarterTurn p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℂ × (Fin 1 → ℝ) =>
      ((p.2.1.re, Real.cos (Real.pi / 2 * p.1) * p.2.1.im -
        Real.sin (Real.pi / 2 * p.1) * p.2.2 0) : ℝ × ℝ) := by fun_prop
  exact (Complex.equivRealProdCLM.symm.continuous.comp h).prodMk (by fun_prop)

theorem quarterTurn_neg (t : ℝ) (p : ℂ × (Fin 1 → ℝ)) :
    quarterTurn (-t) (quarterTurn t p) = p := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
  refine Prod.ext (Complex.ext rfl ?_) (funext fun i => ?_)
  · simp only [quarterTurn, mul_neg, Real.cos_neg, Real.sin_neg]
    linear_combination p.1.im * h
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [quarterTurn, mul_neg, Real.cos_neg, Real.sin_neg]
    linear_combination p.2 0 * h

/-- The rotations of the sphere `(ℂ × ℝ) ∪ {∞}`. -/
def quarterSphere : C(I × OnePoint (ℂ × (Fin 1 → ℝ)), OnePoint (ℂ × (Fin 1 → ℝ))) where
  toFun p := OnePoint.map (quarterTurn p.1) p.2
  continuous_toFun := by
    have h (t : ℝ) : Continuous (quarterTurn t) :=
      continuous_quarterTurn.comp (continuous_const.prodMk continuous_id)
    refine Published3.continuous_onePointCongr_family
      (φ := fun t : I => ⟨⟨quarterTurn t, quarterTurn (-t), quarterTurn_neg t, fun p => ?_⟩,
        h t, h (-t)⟩)
      (continuous_quarterTurn.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd))
      (continuous_quarterTurn.comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk
        continuous_snd))
    simpa using quarterTurn_neg (-(t : ℝ)) p

variable {Y} in
/-- A map on `Y_n ∧ S^1` with parameters, given by a map of `y` and `l`. -/
def smashLift {n : ℕ} {C Z : Type} [TopologicalSpace C] [LocallyCompactSpace C]
    [TopologicalSpace Z] (F : C((Y.obj.V.X n × OnePoint (Fin 1 → ℝ)) × C, Z)) (b : C → Z)
    (hF : ∀ p c, p.1 = Y.obj.V.base n ∨ p.2 = .infty → F (p, c) = b c) :
    C(SmashLevel Y.obj.V 1 n × C, Z) where
  toFun x := Quot.lift (fun p => F (p, x.2))
    (fun p q h => (hF p x.2 h.1).trans (hF q x.2 h.2).symm) x.1
  continuous_toFun := (isQuotientMap_smashLevel Y.obj.V 1 n).continuous_lift_prod_left F.continuous

/-- The map `(x, l) ↦ x - i l`. -/
def slant : C(OnePoint ℝ × OnePoint (Fin 1 → ℝ), OnePoint ℂ) :=
  let e : ℝ × (Fin 1 → ℝ) ≃ₜ ℂ := ((Homeomorph.refl ℝ).prodCongr
    ((Homeomorph.funUnique (Fin 1) ℝ).trans (Homeomorph.neg ℝ))).trans
      Complex.equivRealProdCLM.symm.toHomeomorph
  (⟨e.onePointCongr, e.onePointCongr.continuous⟩ : C(_, OnePoint ℂ)).comp
    (onePointProd ℝ (Fin 1 → ℝ))

theorem slant_some (x : ℝ) (l : Fin 1 → ℝ) :
    slant (.some x, .some l) = .some (⟨x, -l 0⟩ : ℂ) := rfl

theorem slant_infty_right (x : OnePoint ℝ) : slant (x, .infty) = .infty := by
  induction x using OnePoint.rec <;> rfl

/-- The map `(y ∧ l, x) ↦ y · (x - i l)` from `(Y_W ∧ S^1) × S^1` to `Y_V`. -/
def halfMap : C(SmashLevel Y.obj.V 1 (nn W) × OnePoint ℝ, Y.obj.V.X (nn E.V)) :=
  smashLift ((planeMap Y E).comp ⟨fun x => (x.1.1, slant (x.2, x.1.2)), by fun_prop⟩)
    (fun _ => Y.obj.V.base _) (by
      rintro ⟨y, l⟩ c (rfl | rfl)
      · exact planeMap_base Y E _
      · exact (congrArg (fun v => planeMap Y E (y, v)) (slant_infty_right c)).trans
          (planeMap_infty Y E y))

/-- The map `((v, l), y) ↦ y v ∧ l` from `S^{ℂ × ℝ} × Y_W` to `Y_V ∧ S^1`. -/
def wedgeMap : C(OnePoint (ℂ × (Fin 1 → ℝ)) × Y.obj.V.X (nn W), SmashLevel Y.obj.V 1 (nn E.V)) :=
  onePointSplitExt (.id _) .id (SmashProduct.base _ _)
    ⟨fun x => SmashProduct.mk _ _ (planeMap Y E (x.2.1, x.1)) x.2.2,
      continuous_quot_mk.comp (by fun_prop)⟩
    (fun y _ => Quot.sound ⟨Or.inl (planeMap_infty Y E y), Or.inl rfl⟩)
    fun _ _ => Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩

theorem wedgeMap_some (v : ℂ) (l : Fin 1 → ℝ) (y : Y.obj.V.X (nn W)) :
    wedgeMap Y E (.some (v, l), y) = SmashProduct.mk _ _ (planeMap Y E (y, .some v)) (.some l) :=
  rfl

theorem wedgeMap_base (x : OnePoint (ℂ × (Fin 1 → ℝ))) :
    wedgeMap Y E (x, Y.obj.V.base (nn W)) = SmashProduct.base _ _ := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => exact Quot.sound ⟨Or.inl (planeMap_base Y E _), Or.inl rfl⟩

/-- The homotopy from `(y ∧ l, v) ↦ y v ∧ l` to `(y ∧ l, x + i u) ↦ y (x - i l) ∧ u`. -/
def turnMap : C(SmashLevel Y.obj.V 1 (nn W) × (I × OnePoint ℂ), SmashLevel Y.obj.V 1 (nn E.V)) :=
  smashLift ((wedgeMap Y E).comp
    ⟨fun x => (quarterSphere (x.2.1, onePointProd ℂ (Fin 1 → ℝ) (x.2.2, x.1.2)), x.1.1),
      by fun_prop⟩) (fun _ => SmashProduct.base _ _) (by
      rintro ⟨y, l⟩ ⟨t, v⟩ (rfl | rfl)
      · exact wedgeMap_base Y E _
      · induction v using OnePoint.rec <;> rfl)

variable (𝒰) in
/-- The prespectrum of `Y ∧ S^1`. -/
abbrev smashPre : GPrespectrum.{0, 0, 0} (restrictUniverse (rootsOfUnity s) 𝒰) :=
  (underlyingPrespectrum _).functor.obj ((sphereSmash (m := 1) 1 continuous_const).obj Y)

variable (𝒰) in
/-- The prespectrum of the induced spectrum. -/
abbrev inducedPre : GPrespectrum.{0, 0, 0} 𝒰 :=
  (underlyingPrespectrum 𝒰).functor.obj ((induction (rootsOfUnity s)).obj Y)

theorem turnMap_infty (q : SmashLevel Y.obj.V 1 (nn W)) (t : I) :
    turnMap Y E (q, t, .infty) = SmashProduct.base _ _ := by
  induction q using Quot.ind
  rfl

theorem smashPre_structureMap (y : Y.obj.V.X (nn W)) (l : OnePoint (Fin 1 → ℝ)) (v : OnePoint ℂ) :
    (smashPre 𝒰 Y).structureMap (restrictIndex _ W) (restrictIndex _ E.V) E.le
      (SmashProduct.mk _ _ y l, E.coord.onePointCongr v) =
        SmashProduct.mk _ _ (planeMap Y E (y, v)) l :=
  rfl

theorem turnMap_zero (q : SmashLevel Y.obj.V 1 (nn W)) (v : OnePoint ℂ) :
    turnMap Y E (q, 0, v) = (smashPre 𝒰 Y).structureMap (restrictIndex _ W) (restrictIndex _ E.V)
      E.le (q, E.coord.onePointCongr v) := by
  induction q using Quot.ind with | mk p => ?_
  obtain ⟨y, l⟩ := p
  refine Eq.trans ?_ (smashPre_structureMap Y E y l v).symm
  induction v using OnePoint.rec with
  | infty => exact Quot.sound ⟨Or.inr rfl, Or.inl (planeMap_infty Y E y)⟩
  | coe v =>
    induction l using OnePoint.rec with
    | infty => exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
    | coe l =>
      have h : quarterTurn ((0 : I) : ℝ) (v, l) = (v, l) := by
        refine Prod.ext (Complex.ext rfl ?_) (funext fun i => ?_)
        · simp [quarterTurn]
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          simp [quarterTurn]
      exact (congrArg (fun x : ℂ × (Fin 1 → ℝ) => wedgeMap Y E (.some x, y)) h).trans
        (wedgeMap_some Y E _ _ y)

theorem turnMap_one (q : SmashLevel Y.obj.V 1 (nn W)) (v : ℂ) : turnMap Y E (q, 1, .some v) =
    SmashProduct.mk _ _ (halfMap Y E (q, .some v.re)) (.some fun _ => v.im) := by
  induction q using Quot.ind with | mk p => ?_
  obtain ⟨y, l⟩ := p
  induction l using OnePoint.rec with
  | infty => exact Quot.sound ⟨Or.inr rfl, Or.inl (planeMap_infty Y E y)⟩
  | coe l =>
    have h : quarterTurn ((1 : I) : ℝ) (v, l) = (⟨v.re, -l 0⟩, fun _ => v.im) := by
      refine Prod.ext (Complex.ext rfl ?_) (funext fun i => ?_) <;> simp [quarterTurn]
    exact (congrArg (fun x : ℂ × (Fin 1 → ℝ) => wedgeMap Y E (.some x, y)) h).trans
      (wedgeMap_some Y E _ _ y)

theorem planeMap_act (h : rootsOfUnity s) (y : Y.obj.V.X (nn W)) (v : OnePoint ℂ) :
    planeMap Y E (turnLevel Y W h (h • y), v) = turnLevel Y E.V h (h • planeMap Y E (y, v)) := by
  have hh : ((h : Circle) ^ (s : ℕ) : Circle) = 1 := h.2
  have e := planeMap_turn Y E h (h • y) v
  rwa [hh, turnSphere_one, planeMap_smul] at e

theorem smashPre_act (W : 𝒰.indexingSet) (h : rootsOfUnity s) (y : Y.obj.V.X (nn W))
    (l : OnePoint (Fin 1 → ℝ)) :
    (smashPre 𝒰 Y).act (restrictIndex _ W) h (SmashProduct.mk _ _ y l) =
      SmashProduct.mk _ _ (turnLevel Y W h (h • y)) l := by
  have e : OnePoint.map (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec l = l := by
    induction l using OnePoint.rec with
    | infty => rfl
    | coe l => exact congrArg OnePoint.some (Matrix.one_mulVec l)
  exact congrArg (SmashProduct.mk _ _ (turnLevel Y W h (h • y))) e

theorem halfMap_act (h : rootsOfUnity s) (q : SmashLevel Y.obj.V 1 (nn W)) (x : OnePoint ℝ) :
    halfMap Y E ((smashPre 𝒰 Y).act (restrictIndex _ W) h q, x) =
      turnLevel Y E.V h (h • halfMap Y E (q, x)) := by
  induction q using Quot.ind with | mk p => ?_
  exact (congrArg (fun q => halfMap Y E (q, x)) (smashPre_act Y W h p.1 p.2)).trans
    (planeMap_act Y E h p.1 _)

theorem turnMap_act (h : rootsOfUnity s) (q : SmashLevel Y.obj.V 1 (nn W)) (t : I)
    (v : OnePoint ℂ) : turnMap Y E ((smashPre 𝒰 Y).act (restrictIndex _ W) h q, t, v) =
      (smashPre 𝒰 Y).act (restrictIndex _ E.V) h (turnMap Y E (q, t, v)) := by
  have key (x : OnePoint (ℂ × (Fin 1 → ℝ))) (y : Y.obj.V.X (nn W)) :
      wedgeMap Y E (x, turnLevel Y W h (h • y)) =
        (smashPre 𝒰 Y).act (restrictIndex _ E.V) h (wedgeMap Y E (x, y)) := by
    induction x using OnePoint.rec with
    | infty => exact ((smashPre 𝒰 Y).act_base (restrictIndex _ E.V) h).symm
    | coe x =>
      exact (congrArg (SmashProduct.mk (Y.obj.V.base (nn E.V)) (.infty : OnePoint (Fin 1 → ℝ)) ·
        (.some x.2)) (planeMap_act Y E h y _)).trans (smashPre_act Y E.V h _ _).symm
  induction q using Quot.ind with | mk p => ?_
  exact (congrArg (fun q => turnMap Y E (q, t, v)) (smashPre_act Y W h p.1 p.2)).trans
    (key _ p.1)

end ComplementaryLemmas.TransferMaps
