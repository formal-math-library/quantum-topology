/-
Tests for the groupoid of based bundles over the cylinder.
-/
import Canon.FiniteGauge.CylinderGroupoid
import Canon.FiniteGauge.BasedBundle.Sanity
import Canon.FiniteGauge.Holonomy.Sanity
import Canon.Lemmas.FiniteGauge.CylinderModel

/-!
# Tests for `FiniteGauge.cylinderGroupoid`

The models `[T]` of `Canon.Lemmas.FiniteGauge.CylinderModel` are used: a principal bundle `R`
over the circle with a point `e` over the base point, at which the holonomy around the circle is
`x`, and a group element `g` give the based bundle over the cylinder which is `R` over every
circle `{t} × S¹`, with the chosen points `e` over `(0, 1)` and `e g⁻¹` over `(1, 1)`.

* The class `[T]_{⟨x, g⟩}` of a model is determined by `x`, the holonomy around `{0} × S¹` at the
  chosen point, and by `g`, the parallel transport along `[0, 1] × {1}` from the one chosen
  point to the other; every class is one of these, and there are `|Γ|²` of them.
* The composition: `[T]_{⟨x₁, g₁⟩} ∘ [T]_{⟨x₂, g₂⟩}` is defined exactly when
  `x₂ = g₁ x₁ g₁⁻¹`, and then it is `[T]_{⟨x₁, g₂ g₁⟩}`.
* The composition is associative, each bracketing being defined when the other is, and every
  class has a unit on each side and an inverse.
* The groupoid: its objects are the classes `⟨x, 1⟩`, one for each `x` in `Γ`; an arrow with the
  labels `⟨x, g⟩` runs from `x` to `g x g⁻¹`; every class is an arrow between exactly one pair
  of objects, so there are `Γ × Γ` arrows in all; the arrows compose as the labels say, an
  identity has the label `g = 1` and the inverse of `⟨x, g⟩` is `⟨g x g⁻¹, g⁻¹⟩`.
* The product bundles with the chosen points `(0, 1, 1)` and `(1, 1, h)`: the composite of the
  classes with `h₁` and `h₂` is the class with `h₁ h₂`, in this order.
* Non-examples: a class with non-trivial holonomy has no composite with the class of a product
  bundle, so for a non-trivial group the composition is not everywhere defined.
* The labels spelled out by lifted paths (`FiniteGauge.BasedBundle.HasLabels`): every based
  bundle has exactly one pair of labels, two based bundles are isomorphic exactly when they have
  the same labels, and the rule of composition holds in these terms.
-/

namespace FiniteGauge

universe v

open CategoryTheory MulOpposite unitInterval _root_.FiniteGauge.PrincipalBundleB

noncomputable section

variable {Γ : Type v} [Group Γ]

/-! ### The halves of the cylinder -/

/-- The first half of the cylinder runs from the marked point `(0, 1)` to the base point of the
middle circle, and the second half from there to the marked point `(1, 1)`. -/
theorem cylinderHalf_apply_cylinderPoints :
    cylinderHalf 0 (cylinderPoints 0) = cylinderPoints 0 ∧
      cylinderHalf 0 (cylinderPoints 1) = cylinderMid ∧
      cylinderHalf 1 (cylinderPoints 0) = cylinderMid ∧
      cylinderHalf 1 (cylinderPoints 1) = cylinderPoints 1 := by
  refine ⟨Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) rfl,
    Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) rfl⟩ <;>
  simp [cylinderHalf, cylinderPoints, cylinderMid]

/-- The halves of the cylinder keep the point of the circle and halve the height: the first
half is `[0, 1/2] × S¹`, the second is `[1/2, 1] × S¹`. -/
theorem cylinderHalf_apply (t : I) (z : Circle) :
    (cylinderHalf 0 (t, z)).2 = z ∧ (cylinderHalf 1 (t, z)).2 = z ∧
      ((cylinderHalf 0 (t, z)).1 : ℝ) = t / 2 ∧ ((cylinderHalf 1 (t, z)).1 : ℝ) = (1 + t) / 2 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [cylinderHalf]

/-- The pieces of a based bundle which is cut along the middle circle at `p` have `p` as the
chosen point over `(1, 1)` of the first piece and over `(0, 1)` of the second piece, and keep
the chosen points of the bundle at the two ends. -/
theorem cylinderFirst_cylinderSecond_point (Q : BasedBundle Γ cylinderPoints)
    (p : Q.bundle.TotalSpace) (hp : Q.bundle.proj p = cylinderMid) :
    ((Q.cylinderFirst p hp).point 0).1.2 = Q.point 0 ∧ ((Q.cylinderFirst p hp).point 1).1.2 = p ∧
      ((Q.cylinderSecond p hp).point 0).1.2 = p ∧
      ((Q.cylinderSecond p hp).point 1).1.2 = Q.point 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The classes `[T]_{⟨x, g⟩}` -/

/-- The labels of a class, read from any bundle of the class: a based bundle `Q` over the
cylinder has the class of the model with `⟨x, g⟩` exactly when its holonomy around `{0} × S¹`
at the chosen point over `(0, 1)` is `x` and the lift of the segment `[0, 1] × {1}` which starts
at the chosen point over `(0, 1)` ends at the chosen point over `(1, 1)` moved by `g`. -/
theorem mk_eq_cylinderClass_iff (Q : BasedBundle Γ cylinderPoints)
    (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (g : Γ) :
    Quotient.mk _ Q = cylinderClass R e he g ↔
      Q.holonomy 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cylinderLoop)) =
          circleLoopHolonomy R e he ∧
        ∃ L : C(I, Q.bundle.TotalSpace), L 0 = Q.point 0 ∧
          (∀ t, Q.bundle.proj (L t) = (t, 1)) ∧ L 1 = op g • Q.point 1 := by
  have key : ∀ (R' : PrincipalBundleB Γ Circle) (e' : R'.TotalSpace) (he' : R'.proj e' = 1)
      (g' : Γ), Quotient.mk _ Q = cylinderClass R' e' he' g' →
      Q.holonomy 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cylinderLoop)) =
          circleLoopHolonomy R' e' he' ∧
        ∃ L : C(I, Q.bundle.TotalSpace), L 0 = Q.point 0 ∧
          (∀ t, Q.bundle.proj (L t) = (t, 1)) ∧ L 1 = op g' • Q.point 1 := by
    intro R' e' he' g' h
    obtain ⟨f⟩ := BasedBundle.mk_eq_mk_iff_nonempty_hom.mp h.symm
    refine ⟨?_, ?_⟩
    · rw [← holonomy_cylinderModel R' e' he' g']
      exact DFunLike.congr_fun (BasedBundle.holonomy_point_eq_of_hom f 0) _
    · obtain ⟨L, h0, hL, h1⟩ := exists_lift_cylinderModel R' e' he' g'
      refine ⟨⟨fun t => f.hom.toFun (L t), f.hom.continuous_toFun.comp L.continuous⟩, ?_,
        fun t => (f.hom.proj_toFun (L t)).trans (hL t), ?_⟩
      · exact (congrArg f.hom.toFun h0).trans (f.map_point 0)
      · refine (congrArg f.hom.toFun h1).trans ((f.hom.map_smul' _ _).trans ?_)
        exact congrArg (op g' • ·) (f.map_point 1)
  refine ⟨key R e he g, ?_⟩
  rintro ⟨hx, L, h0, hL, h1⟩
  obtain ⟨R', e', he', g', h⟩ := exists_eq_cylinderClass (Quotient.mk _ Q)
  obtain ⟨hx', L', h0', hL', h1'⟩ := key R' e' he' g' h
  have hLL : (L : I → Q.bundle.TotalSpace) = L' :=
    Q.bundle.isCoveringMap_proj.eq_of_comp_eq L.continuous L'.continuous
      (funext fun t => (hL t).trans (hL' t).symm) 0 (h0.trans h0'.symm)
  have h2 : op g • Q.point 1 = op g' • Q.point 1 := by
    rw [← h1, ← h1']
    exact congrFun hLL 1
  have h3 : (op g')⁻¹ * op g = 1 :=
    (Q.bundle.smul_eq_self_iff _ (Q.point 1)).mp (by rw [mul_smul, h2, inv_smul_smul])
  have hg : g = g' := op_injective (inv_mul_eq_one.mp h3).symm
  rw [h]
  exact (cylinderClass_eq_iff R' R e' he' e he g' g).mpr ⟨hx'.symm.trans hx, hg.symm⟩

/-- The classes of two models are equal exactly when the models have the same holonomy `x` and
the same parallel transport `g`. -/
theorem cylinderClass_eq_cylinderClass_iff (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (e' : R'.TotalSpace) (he' : R'.proj e' = 1) (g g' : Γ) :
    cylinderClass R e he g = cylinderClass R' e' he' g' ↔
      circleLoopHolonomy R e he = circleLoopHolonomy R' e' he' ∧ g = g' :=
  cylinderClass_eq_iff R R' e he e' he' g g'

/-! ### Product bundles -/

/-- The point `(1, 1)` of the product bundle over the circle, over the base point. -/
def trivialCirclePoint : (PrincipalBundleB.trivial Γ Circle).TotalSpace :=
  (((1 : Circle), (1 : Γ)) : Circle × Γ)

/-- The point `(1, 1)` of the product bundle over the circle lies over the base point. -/
theorem proj_trivialCirclePoint :
    (PrincipalBundleB.trivial Γ Circle).proj (trivialCirclePoint (Γ := Γ)) = 1 :=
  rfl

/-- The product bundle over the circle has trivial holonomy around the circle. -/
theorem circleLoopHolonomy_trivial :
    circleLoopHolonomy (PrincipalBundleB.trivial Γ Circle) trivialCirclePoint
      proj_trivialCirclePoint = 1 :=
  DFunLike.congr_fun (holonomy_trivial (Γ := Γ) (x := (1 : Circle))
    ⟨trivialCirclePoint, proj_trivialCirclePoint⟩) _

/-- The product bundle over the cylinder with the chosen points `(0, 1, 1)` and `(1, 1, h)` has
the class `[T]_{⟨1, h⁻¹⟩}`: it is the model of the product bundle over the circle. -/
theorem mk_trivial_eq_cylinderClass (h : Γ) :
    Quotient.mk _ (BasedBundle.trivial cylinderPoints ![1, h]) =
      cylinderClass (PrincipalBundleB.trivial Γ Circle) trivialCirclePoint
        proj_trivialCirclePoint h⁻¹ := by
  refine BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr ⟨⟨⟨fun q : (I × Circle) × Γ =>
    (⟨(q.1, ((q.1.2, q.2) : Circle × Γ)), rfl⟩ :
      {r : (I × Circle) × (Circle × Γ) // cylinderToCircle r.1 = r.2.1}), ?_, fun _ _ => rfl,
    fun _ => rfl⟩, Fin.forall_fin_two.2 ⟨rfl, ?_⟩⟩⟩
  · let _ : TopologicalSpace Γ := ⊥
    exact Continuous.subtype_mk (continuous_fst.prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) _
  · refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    change h = 1 * h⁻¹⁻¹
    rw [one_mul, inv_inv]

/-! ### The labels, spelled out by lifted paths -/

/-- The loop around the boundary circle `{0} × S¹` runs through the points
`(0, exp (2πit))`. -/
theorem cylinderLoop_apply (t : I) : cylinderLoop t = (0, Circle.exp (2 * Real.pi * t)) := by
  refine Prod.ext rfl ?_
  change Circle.exp (0 + ((1 : ℤ) : ℝ) * (t : ℝ) * (2 * Real.pi)) = _
  congr 1
  push_cast
  ring

/-- A based bundle `Q` over the cylinder with the marked points `(0, 1)` and `(1, 1)` has the
labels `⟨x, g⟩`: the lift of the loop `t ↦ (0, exp (2πit))` around the boundary circle
`{0} × S¹` which starts at the chosen point over `(0, 1)` ends at this point moved by `x`, and
the lift of the segment `t ↦ (t, 1)` which starts at the chosen point over `(0, 1)` ends at the
chosen point over `(1, 1)` moved by `g`.  The marked points may be given under any name `y`. -/
def BasedBundle.HasLabels {y : Fin 2 → I × Circle} (Q : BasedBundle Γ y) (x g : Γ) : Prop :=
  (∃ K : C(I, Q.bundle.TotalSpace), K 0 = Q.point 0 ∧
      (∀ t : I, Q.bundle.proj (K t) = (0, Circle.exp (2 * Real.pi * t))) ∧
      K 1 = op x • Q.point 0) ∧
    ∃ L : C(I, Q.bundle.TotalSpace), L 0 = Q.point 0 ∧
      (∀ t : I, Q.bundle.proj (L t) = (t, 1)) ∧ L 1 = op g • Q.point 1

/-- A based bundle has at most one pair of labels: lifts of paths are unique and the structure
group acts freely. -/
theorem BasedBundle.HasLabels.unique {y : Fin 2 → I × Circle} {Q : BasedBundle Γ y}
    {x g x' g' : Γ} (h : Q.HasLabels x g) (h' : Q.HasLabels x' g') : x = x' ∧ g = g' := by
  obtain ⟨⟨K, hK0, hK, hK1⟩, L, hL0, hL, hL1⟩ := h
  obtain ⟨⟨K', hK0', hK', hK1'⟩, L', hL0', hL', hL1'⟩ := h'
  have hKK : (K : I → Q.bundle.TotalSpace) = K' :=
    Q.bundle.isCoveringMap_proj.eq_of_comp_eq K.continuous K'.continuous
      (funext fun t => (hK t).trans (hK' t).symm) 0 (hK0.trans hK0'.symm)
  have hLL : (L : I → Q.bundle.TotalSpace) = L' :=
    Q.bundle.isCoveringMap_proj.eq_of_comp_eq L.continuous L'.continuous
      (funext fun t => (hL t).trans (hL' t).symm) 0 (hL0.trans hL0'.symm)
  have hx : op x • Q.point 0 = op x' • Q.point 0 := by
    rw [← hK1, ← hK1']
    exact congrFun hKK 1
  have hg : op g • Q.point 1 = op g' • Q.point 1 := by
    rw [← hL1, ← hL1']
    exact congrFun hLL 1
  have h3 : (op x')⁻¹ * op x = 1 :=
    (Q.bundle.smul_eq_self_iff _ (Q.point 0)).mp (by rw [mul_smul, hx, inv_smul_smul])
  have h4 : (op g')⁻¹ * op g = 1 :=
    (Q.bundle.smul_eq_self_iff _ (Q.point 1)).mp (by rw [mul_smul, hg, inv_smul_smul])
  exact ⟨op_injective (inv_mul_eq_one.mp h3).symm, op_injective (inv_mul_eq_one.mp h4).symm⟩

/-- The lift of the loop around `{0} × S¹` from the chosen point over `(0, 1)` ends at this
point moved by `x` exactly when `x` is the holonomy of the loop at the chosen point. -/
theorem BasedBundle.exists_lift_cylinderLoop_iff (Q : BasedBundle Γ cylinderPoints) (x : Γ) :
    (∃ K : C(I, Q.bundle.TotalSpace), K 0 = Q.point 0 ∧
        (∀ t : I, Q.bundle.proj (K t) = (0, Circle.exp (2 * Real.pi * t))) ∧
        K 1 = op x • Q.point 0) ↔
      Q.holonomy 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cylinderLoop)) =
        x := by
  constructor
  · rintro ⟨K, h0, hK, h1⟩
    exact Q.bundle.holonomy_eq_of_lift ⟨Q.point 0, Q.proj_point 0⟩ cylinderLoop K.continuous
      (fun t => (hK t).trans (cylinderLoop_apply t).symm) h0 x h1
  · intro hx
    obtain ⟨K, hK, h0⟩ := Q.bundle.isCoveringMap_proj.exists_path_lifts
      (cylinderLoop : C(I, I × Circle)) (Q.point 0)
      (cylinderLoop.source.trans (Q.proj_point 0).symm)
    have h1 : Q.bundle.proj (K 1) = Q.bundle.proj (Q.point 0) :=
      ((congrFun hK 1).trans cylinderLoop.target).trans (Q.proj_point 0).symm
    obtain ⟨a, ha⟩ := Q.bundle.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp h1
    have ha' : K 1 = op (unop a) • Q.point 0 := ha.symm
    have hlift := Q.bundle.holonomy_eq_of_lift ⟨Q.point 0, Q.proj_point 0⟩ cylinderLoop
      K.continuous (fun t => congrFun hK t) h0 (unop a) ha'
    refine ⟨K, h0, fun t => (congrFun hK t).trans (cylinderLoop_apply t), ?_⟩
    rw [← hx]
    exact ha'.trans (congrArg (fun y => op y • Q.point 0) hlift.symm)

/-- The labels of the classes: a based bundle has the labels `⟨x, g⟩` exactly when its class is
the class `[T]_{⟨x, g⟩}` of a model. -/
theorem BasedBundle.hasLabels_iff (Q : BasedBundle Γ cylinderPoints)
    (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (g : Γ) :
    Q.HasLabels (circleLoopHolonomy R e he) g ↔ Quotient.mk _ Q = cylinderClass R e he g := by
  rw [mk_eq_cylinderClass_iff, BasedBundle.HasLabels, Q.exists_lift_cylinderLoop_iff]

/-- Every based bundle over the cylinder has labels, and only one pair of them. -/
theorem BasedBundle.existsUnique_hasLabels (Q : BasedBundle Γ cylinderPoints) :
    ∃! xg : Γ × Γ, Q.HasLabels xg.1 xg.2 := by
  obtain ⟨R, e, he, g, h⟩ := exists_eq_cylinderClass (Quotient.mk _ Q)
  refine ⟨(circleLoopHolonomy R e he, g), (Q.hasLabels_iff R e he g).mpr h, ?_⟩
  rintro ⟨x', g'⟩ h'
  obtain ⟨R', e', he', rfl⟩ := exists_circleLoopHolonomy_eq x'
  have h2 := (cylinderClass_eq_iff R' R e' he' e he g' g).mp
    (((Q.hasLabels_iff R' e' he' g').mp h').symm.trans h)
  exact Prod.ext h2.1 h2.2

/-- Two based bundles over the cylinder are isomorphic exactly when they have the same
labels. -/
theorem BasedBundle.nonempty_hom_iff_hasLabels {Q Q' : BasedBundle Γ cylinderPoints} {x g : Γ}
    (h : Q.HasLabels x g) : Nonempty (Q ⟶ Q') ↔ Q'.HasLabels x g := by
  obtain ⟨R, e, he, rfl⟩ := exists_circleLoopHolonomy_eq x
  rw [Q'.hasLabels_iff R e he g, ← (Q.hasLabels_iff R e he g).mp h, eq_comm,
    BasedBundle.mk_eq_mk_iff_nonempty_hom]

/-- The product bundle over the cylinder with the chosen points `(0, 1, 1)` and `(1, 1, h)` has
the labels `⟨1, h⁻¹⟩`. -/
theorem hasLabels_trivial (h : Γ) :
    (BasedBundle.trivial cylinderPoints ![1, h]).HasLabels 1 h⁻¹ := by
  have h1 := (BasedBundle.hasLabels_iff _ (PrincipalBundleB.trivial Γ Circle) trivialCirclePoint
    proj_trivialCirclePoint h⁻¹).mpr (mk_trivial_eq_cylinderClass h)
  rwa [circleLoopHolonomy_trivial] at h1

/-! ### The composition -/

/-- The rule of composition: the class `⟨x₁, g₁⟩` composed with `⟨x₂, g₂⟩` exists exactly when
`x₂ = g₁ x₁ g₁⁻¹`, and is then the class `⟨x₁, g₂ g₁⟩`. -/
theorem isCylinderComposite_cylinderClass_iff (R R' : PrincipalBundleB Γ Circle)
    (e : R.TotalSpace) (he : R.proj e = 1) (e' : R'.TotalSpace) (he' : R'.proj e' = 1)
    (g₁ g₂ : Γ) (c : CylinderClasses Γ) :
    IsCylinderGluing (cylinderClass R e he g₁) (cylinderClass R' e' he' g₂) c ↔
      circleLoopHolonomy R' e' he' = g₁ * circleLoopHolonomy R e he * g₁⁻¹ ∧
        c = cylinderClass R e he (g₂ * g₁) :=
  isCylinderGluing_cylinderClass_iff R R' e he e' he' g₁ g₂ c

/-- The rule of composition in terms of the labels of bundles. -/
theorem exists_isCylinderComposite_iff_hasLabels (Q₁ Q₂ Q : BasedBundle Γ cylinderPoints)
    {x₁ g₁ x₂ g₂ : Γ} (h₁ : Q₁.HasLabels x₁ g₁) (h₂ : Q₂.HasLabels x₂ g₂) :
    IsCylinderGluing (Quotient.mk _ Q₁) (Quotient.mk _ Q₂) (Quotient.mk _ Q) ↔
      x₂ = g₁ * x₁ * g₁⁻¹ ∧ Q.HasLabels x₁ (g₂ * g₁) := by
  obtain ⟨R, e, he, rfl⟩ := exists_circleLoopHolonomy_eq x₁
  obtain ⟨R', e', he', rfl⟩ := exists_circleLoopHolonomy_eq x₂
  rw [(Q₁.hasLabels_iff R e he g₁).mp h₁, (Q₂.hasLabels_iff R' e' he' g₂).mp h₂,
    isCylinderComposite_cylinderClass_iff, BasedBundle.hasLabels_iff]

/-- The composition is associative, each bracketing being defined when the other is. -/
theorem isCylinderComposite_assoc (a b c d : CylinderClasses Γ) :
    (∃ ab, IsCylinderGluing a b ab ∧ IsCylinderGluing ab c d) ↔
      ∃ bc, IsCylinderGluing b c bc ∧ IsCylinderGluing a bc d := by
  obtain ⟨R, e, he, g, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨R', e', he', g', rfl⟩ := exists_eq_cylinderClass b
  obtain ⟨R'', e'', he'', g'', rfl⟩ := exists_eq_cylinderClass c
  simp only [isCylinderComposite_cylinderClass_iff]
  constructor
  · rintro ⟨ab, ⟨hb, rfl⟩, h⟩
    rw [isCylinderComposite_cylinderClass_iff] at h
    refine ⟨_, ⟨?_, rfl⟩, (isCylinderComposite_cylinderClass_iff ..).mpr ⟨hb, ?_⟩⟩
    · rw [h.1, hb]; group
    · rw [h.2, mul_assoc]
  · rintro ⟨bc, ⟨hc, rfl⟩, h⟩
    rw [isCylinderComposite_cylinderClass_iff] at h
    refine ⟨_, ⟨h.1, rfl⟩, (isCylinderComposite_cylinderClass_iff ..).mpr ⟨?_, ?_⟩⟩
    · rw [hc, h.1]; group
    · rw [h.2, mul_assoc]

/-- Every class has a unit on each side and an inverse: the classes form a groupoid. -/
theorem exists_units_and_inverse (a : CylinderClasses Γ) :
    ∃ u u' i : CylinderClasses Γ, IsCylinderGluing u a a ∧ IsCylinderGluing a u' a ∧
      IsCylinderGluing a i u ∧ IsCylinderGluing i a u' ∧
      IsCylinderGluing u u u ∧ IsCylinderGluing u' u' u' := by
  obtain ⟨R, e, he, g, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨R', e', he', hx⟩ := exists_circleLoopHolonomy_eq (g * circleLoopHolonomy R e he * g⁻¹)
  refine ⟨cylinderClass R e he 1, cylinderClass R' e' he' 1, cylinderClass R' e' he' g⁻¹,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [isCylinderComposite_cylinderClass_iff]
    refine ⟨?_, (cylinderClass_eq_iff _ _ _ _ _ _ _ _).mpr ⟨rfl, ?_⟩⟩ <;> simp [hx, mul_assoc]

/-- The product bundles with the second chosen points `h₁` and `h₂` compose to the one with
`h₁ h₂`, in this order, and to no other. -/
theorem isCylinderComposite_trivial_iff (h₁ h₂ h : Γ) :
    IsCylinderGluing (Quotient.mk _ (BasedBundle.trivial cylinderPoints ![1, h₁]))
        (Quotient.mk _ (BasedBundle.trivial cylinderPoints ![1, h₂]))
        (Quotient.mk _ (BasedBundle.trivial cylinderPoints ![1, h])) ↔ h = h₁ * h₂ := by
  rw [mk_trivial_eq_cylinderClass, mk_trivial_eq_cylinderClass, mk_trivial_eq_cylinderClass,
    isCylinderComposite_cylinderClass_iff, cylinderClass_eq_iff, circleLoopHolonomy_trivial,
    ← mul_inv_rev, inv_inj]
  simp

/-- A class with non-trivial holonomy has no composite with the class of a product bundle: the
composition is not defined everywhere. -/
theorem not_isCylinderComposite_trivial_of_holonomy_ne_one (R : PrincipalBundleB Γ Circle)
    (e : R.TotalSpace) (he : R.proj e = 1) (hx : circleLoopHolonomy R e he ≠ 1) (g h : Γ)
    (c : CylinderClasses Γ) :
    ¬ IsCylinderGluing (cylinderClass R e he g)
      (Quotient.mk _ (BasedBundle.trivial cylinderPoints ![1, h])) c := by
  rw [mk_trivial_eq_cylinderClass, isCylinderComposite_cylinderClass_iff,
    circleLoopHolonomy_trivial]
  rintro ⟨h1, -⟩
  exact hx (conj_eq_one_iff.mp h1.symm)

/-- For a non-trivial group such a class exists. -/
theorem exists_not_isCylinderComposite [Nontrivial Γ] :
    ∃ a b : CylinderClasses Γ, ∀ c, ¬ IsCylinderGluing a b c := by
  obtain ⟨x, hx⟩ := exists_ne (1 : Γ)
  obtain ⟨R, e, he, hR⟩ := exists_circleLoopHolonomy_eq x
  exact ⟨_, _, not_isCylinderComposite_trivial_of_holonomy_ne_one R e he (hR.trans_ne hx) 1 1⟩

/-! ### The groupoid -/

/-- The objects are the classes with the labels `⟨x, 1⟩`. -/
theorem isCylinderGluing_self_iff (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (g : Γ) :
    IsCylinderGluing (cylinderClass R e he g) (cylinderClass R e he g) (cylinderClass R e he g) ↔
      g = 1 := by
  rw [isCylinderGluing_cylinderClass_iff, cylinderClass_eq_iff]
  refine ⟨fun h => left_eq_mul.mp h.2.2, ?_⟩
  rintro rfl
  simp

/-- An arrow with the labels `⟨x, g⟩` runs from the object `⟨x, 1⟩` to the object
`⟨g x g⁻¹, 1⟩`. -/
theorem eq_of_hom_val_eq {u v : cylinderGroupoid Γ} (f : u ⟶ v)
    (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (e' : R'.TotalSpace)
    (he' : R'.proj e' = 1) (g : Γ) (hf : CylinderUnit.classOfHom f = cylinderClass R e he g)
    (hR' : circleLoopHolonomy R' e' he' = g * circleLoopHolonomy R e he * g⁻¹) :
    u.1 = cylinderClass R e he 1 ∧ v.1 = cylinderClass R' e' he' 1 := by
  change f.1 = _ at hf
  obtain ⟨Ru, eu, heu, gu, hu⟩ := exists_eq_cylinderClass u.1
  obtain ⟨Rv, ev, hev, gv, hv⟩ := exists_eq_cylinderClass v.1
  have h0 := f.2.1
  have h1 := f.2.2
  have hu' := u.2
  have hv' := v.2
  rw [hf, hu, isCylinderGluing_cylinderClass_iff, cylinderClass_eq_iff] at h0
  rw [hf, hv, isCylinderGluing_cylinderClass_iff] at h1
  rw [hu, isCylinderGluing_self_iff] at hu'
  rw [hv, isCylinderGluing_self_iff] at hv'
  rw [hu, hv, cylinderClass_eq_iff, cylinderClass_eq_iff]
  exact ⟨⟨h0.2.1.symm, hu'⟩, h1.1.trans hR'.symm, hv'⟩

/-- Every class of a based bundle is an arrow between exactly one pair of objects. -/
theorem existsUnique_hom_val (a : CylinderClasses Γ) :
    ∃! uv : cylinderGroupoid Γ × cylinderGroupoid Γ, ∃ f : uv.1 ⟶ uv.2, CylinderUnit.classOfHom f = a := by
  obtain ⟨R, e, he, g, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨R', e', he', hR'⟩ :=
    exists_circleLoopHolonomy_eq (g * circleLoopHolonomy R e he * g⁻¹)
  refine ⟨(⟨cylinderClass R e he 1, (isCylinderGluing_self_iff R e he 1).mpr rfl⟩,
    ⟨cylinderClass R' e' he' 1, (isCylinderGluing_self_iff R' e' he' 1).mpr rfl⟩),
    ⟨⟨cylinderClass R e he g, ?_, ?_⟩, rfl⟩, ?_⟩
  · simp [isCylinderGluing_cylinderClass_iff]
  · simp [isCylinderGluing_cylinderClass_iff, hR']
  · rintro ⟨u, v⟩ ⟨f, hf⟩
    obtain ⟨hu, hv⟩ := eq_of_hom_val_eq f R R' e he e' he' g hf hR'
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

/-- Arrows compose as their labels say, `⟨x₁, g₁⟩` followed by `⟨x₂, g₂⟩` being `⟨x₁, g₂ g₁⟩`. -/
theorem comp_val_eq {u v w : cylinderGroupoid Γ} (f : u ⟶ v) (h : v ⟶ w)
    (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (e' : R'.TotalSpace)
    (he' : R'.proj e' = 1) (g₁ g₂ : Γ) (hf : CylinderUnit.classOfHom f = cylinderClass R e he g₁)
    (hh : CylinderUnit.classOfHom h = cylinderClass R' e' he' g₂) :
    circleLoopHolonomy R' e' he' = g₁ * circleLoopHolonomy R e he * g₁⁻¹ ∧
      CylinderUnit.classOfHom (f ≫ h) = cylinderClass R e he (g₂ * g₁) := by
  change f.1 = _ at hf
  change h.1 = _ at hh
  have hc := CylinderUnit.Arrow.glue_spec f h
  rw [hf, hh, isCylinderGluing_cylinderClass_iff] at hc
  exact hc

/-- An identity has the label `g = 1`, and the inverse of `⟨x, g⟩` is `⟨g x g⁻¹, g⁻¹⟩`. -/
theorem id_val_eq_and_inv_val_eq {u v : cylinderGroupoid Γ} (f : u ⟶ v)
    (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (e' : R'.TotalSpace)
    (he' : R'.proj e' = 1) (g : Γ) (hf : CylinderUnit.classOfHom f = cylinderClass R e he g)
    (hR' : circleLoopHolonomy R' e' he' = g * circleLoopHolonomy R e he * g⁻¹) :
    CylinderUnit.classOfHom (𝟙 u) = cylinderClass R e he 1 ∧
      CylinderUnit.classOfHom (Groupoid.inv f) = cylinderClass R' e' he' g⁻¹ := by
  obtain ⟨hu, hv⟩ := eq_of_hom_val_eq f R R' e he e' he' g hf hR'
  refine ⟨hu, ?_⟩
  obtain ⟨S, b, hb, k, hk⟩ := exists_eq_cylinderClass (Groupoid.inv f).1
  obtain ⟨hx, hc⟩ := comp_val_eq f (Groupoid.inv f) R S e he b hb g k hf hk
  have hc' : CylinderUnit.classOfHom (𝟙 u) = cylinderClass R e he (k * g) :=
    (congrArg CylinderUnit.classOfHom (Groupoid.comp_inv f)).symm.trans hc
  have hkg : k * g = 1 := ((cylinderClass_eq_iff ..).mp (hc'.symm.trans hu)).2
  change (Groupoid.inv f).1 = _
  rw [hk, cylinderClass_eq_iff]
  exact ⟨hx.trans hR'.symm, mul_eq_one_iff_eq_inv.mp hkg⟩

/-- Value: there is one object for each element of `Γ`, the holonomy `x` of `⟨x, 1⟩`, and one
arrow for each pair `⟨x, g⟩`. -/
theorem nonempty_equiv_objects_and_arrows :
    Nonempty (cylinderGroupoid Γ ≃ Γ) ∧
      Nonempty ((Σ u v : cylinderGroupoid Γ, u ⟶ v) ≃ Γ × Γ) := by
  choose S hS using fun x : Γ => exists_circleLoopHolonomy_eq x
  choose b hS using hS
  choose hb hS using hS
  let o : Γ → cylinderGroupoid Γ := fun x =>
    ⟨cylinderClass (S x) (b x) (hb x) 1, (isCylinderGluing_self_iff _ _ _ 1).mpr rfl⟩
  have ho : Function.Bijective o := by
    refine ⟨fun x y h => ?_, fun u => ?_⟩
    · have := ((cylinderClass_eq_iff ..).mp (congrArg Subtype.val h)).1
      rwa [hS, hS] at this
    · obtain ⟨R, e, he, g, hu⟩ := exists_eq_cylinderClass u.1
      have hg : g = 1 := by
        have := u.2
        rwa [hu, isCylinderGluing_self_iff] at this
      refine ⟨circleLoopHolonomy R e he, Subtype.ext ?_⟩
      rw [hu, hg]
      exact (cylinderClass_eq_iff ..).mpr ⟨hS _, rfl⟩
  let t : (Σ u v : cylinderGroupoid Γ, u ⟶ v) → CylinderClasses Γ := fun q => q.2.2.1
  have ht : Function.Bijective t := by
    refine ⟨?_, fun a => ?_⟩
    · rintro ⟨u, v, f⟩ ⟨u', v', f'⟩ (h : f.1 = f'.1)
      obtain ⟨uv, -, huniq⟩ := existsUnique_hom_val f.1
      have h1 := (huniq (u, v) ⟨f, rfl⟩).trans (huniq (u', v') ⟨f', h.symm⟩).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain rfl : f = f' := Subtype.ext h
      rfl
    · obtain ⟨⟨u, v⟩, ⟨f, hf⟩, -⟩ := existsUnique_hom_val a
      exact ⟨⟨u, v, f⟩, hf⟩
  let l : Γ × Γ → CylinderClasses Γ := fun p => cylinderClass (S p.1) (b p.1) (hb p.1) p.2
  have hl : Function.Bijective l := by
    refine ⟨fun p q h => ?_, fun a => ?_⟩
    · obtain ⟨h1, h2⟩ := (cylinderClass_eq_iff ..).mp h
      rw [hS, hS] at h1
      exact Prod.ext h1 h2
    · obtain ⟨R, e, he, g, rfl⟩ := exists_eq_cylinderClass a
      exact ⟨(circleLoopHolonomy R e he, g), (cylinderClass_eq_iff ..).mpr ⟨hS _, rfl⟩⟩
  exact ⟨⟨(Equiv.ofBijective o ho).symm⟩,
    ⟨(Equiv.ofBijective t ht).trans (Equiv.ofBijective l hl).symm⟩⟩

end

end FiniteGauge
