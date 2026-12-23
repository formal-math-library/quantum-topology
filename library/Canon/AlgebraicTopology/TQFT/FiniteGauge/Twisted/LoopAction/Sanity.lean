import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle

noncomputable section

namespace HomotopyGaugeTheory.LoopActionSanity

open HomotopyGaugeTheory

variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

/-- The loop action keeps the point of the apex.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_apex (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) (ℓ : Path p p) :
    (hofibLoopAct c p F ℓ).1.2.1 = F.1.2.1 := rfl

/-- The new path starts at `c x`, where the old one did.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_start (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) (ℓ : Path p p) :
    (hofibLoopAct c p F ℓ).1.1 0 = F.1.1 0 := by
  simpa [hofibLoopAct, hofibMk] using F.2.1.symm

/-- The new path runs the loop on the second half: at time `5/8` it is at `ℓ (1/4)`. (The action
by the reversed loop would be at `ℓ (3/4)`, the trivial action at `γ (5/8)`.)
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_apply_five_eighths (c : C(C, X × Y)) (p : X × Y) (F : hofib c p)
    (ℓ : Path p p) :
    (hofibLoopAct c p F ℓ).1.1 ⟨5 / 8, by norm_num, by norm_num⟩ =
      ℓ ⟨1 / 4, by norm_num, by norm_num⟩ := by
  simp only [hofibLoopAct, hofibMk, Path.coe_toContinuousMap, Path.trans_apply]
  rw [dif_neg (by norm_num)]
  congr 1
  ext
  norm_num

/-- A pair of loops `(ℓX, ℓY)` of `ΩX × ΩY` acts through `Path.prod`; acting by `(ℓX, ℓY)` and then
by `(ℓX', ℓY')` is acting by `(ℓX · ℓX', ℓY · ℓY')`, on path components.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_prod_trans (c : C(C, X × Y)) (p : X × Y) (F : hofib c p)
    (ℓX ℓX' : Path p.1 p.1) (ℓY ℓY' : Path p.2 p.2) :
    Joined (hofibLoopAct c p (hofibLoopAct c p F (ℓX.prod ℓY)) (ℓX'.prod ℓY'))
      (hofibLoopAct c p F ((ℓX.trans ℓX').prod (ℓY.trans ℓY'))) := by
  refine (hofibLoopAct_trans c p F _ _).trans (joined_hofibLoopAct_of_homotopic c p F ?_)
  rw [Path.trans_prod_eq_prod_trans]

/-- The actions of `ΩX` and of `ΩY` commute on path components (as the two sides of a bimodule
must): acting by `(ℓX, 1)` then by `(1, ℓY)` lands in the component of acting in the other order.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_left_right_commute (c : C(C, X × Y)) (p : X × Y) (F : hofib c p)
    (ℓX : Path p.1 p.1) (ℓY : Path p.2 p.2) :
    Joined
      (hofibLoopAct c p (hofibLoopAct c p F (ℓX.prod (Path.refl p.2))) ((Path.refl p.1).prod ℓY))
      (hofibLoopAct c p (hofibLoopAct c p F ((Path.refl p.1).prod ℓY)) (ℓX.prod (Path.refl p.2)))
    := by
  have key : ∀ {a b : Path p.1 p.1} {a' b' : Path p.2 p.2}, a.Homotopic b → a'.Homotopic b' →
      (a.prod a').Homotopic (b.prod b') := fun ⟨H⟩ ⟨H'⟩ =>
    ⟨Path.Homotopic.prodHomotopy H H'⟩
  refine (hofibLoopAct_prod_trans c p F _ _ _ _).trans
    ((joined_hofibLoopAct_of_homotopic c p F ?_).trans
      (hofibLoopAct_prod_trans c p F _ _ _ _).symm)
  exact key (Path.Homotopic.trans ⟨Path.Homotopy.transRefl ℓX⟩
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans ℓX⟩))
    (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans ℓY⟩
      (Path.Homotopic.symm ⟨Path.Homotopy.transRefl ℓY⟩))

/-- The action on `π₀ F` of a product is the composite (the laws of `MulAction`, checked on a
point).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentAction_mul (c : C(C, X × Y)) (p : X × Y) (F : hofib c p)
    (a b : FundamentalGroup (X × Y) p) :
    letI := hofibComponentAction c p
    (a * b) • (show ZerothHomotopy (hofib c p) from ⟦F⟧) =
      a • b • (show ZerothHomotopy (hofib c p) from ⟦F⟧) := by
  let _ := hofibComponentAction c p
  exact mul_smul a b _

/-- The class of a loop acts on the component of `F` as the loop acts on `F`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentAction_mk (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) (ℓ : Path p p) :
    letI := hofibComponentAction c p
    FundamentalGroup.fromPath ⟦ℓ⟧ • (show ZerothHomotopy (hofib c p) from ⟦F⟧) =
      ⟦hofibLoopAct c p F ℓ⟧ := rfl

/-- With a point as apex, two points of the homotopy fibre in one path component have homotopic
paths (rel end points): a path in `F` is a homotopy of paths.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem homotopic_of_joined_hofibMk {x₀ p : X × Y} {γ γ' : Path x₀ p}
    (h : Joined (hofibMk (ContinuousMap.const Unit x₀) p () γ)
      (hofibMk (ContinuousMap.const Unit x₀) p () γ')) : γ.Homotopic γ' := by
  obtain ⟨q⟩ := h
  refine ⟨{ toFun := fun st => (q st.1).1.1 st.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · exact continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
      (q.continuous.comp continuous_fst))).prodMk continuous_snd)
  · intro x
    show (q 0).1.1 x = γ x
    rw [q.source]
    rfl
  · intro x
    show (q 1).1.1 x = γ' x
    rw [q.target]
    rfl
  · intro t x hx
    rcases hx with rfl | hx
    · exact (q t).2.1.trans γ.source.symm
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact (q t).2.2.trans γ.target.symm

/-- The base point `(1, *)` of `S¹ × pt`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev base : Circle × Unit := (1, ())

/-- The correspondence `pt → S¹ × pt` at the base point.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev pointCorr : C(Unit, Circle × Unit) := ContinuousMap.const Unit base

/-- The point of the homotopy fibre given by the constant path.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev constPoint : hofib pointCorr base := hofibMk pointCorr base () (Path.refl base)

/-- The class of the loop winding once around the circle is not trivial.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem generator_ne_one :
    Circle.fundamentalGroupEquivZMultiples.symm
      (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩)) ≠ 1 := by
  intro h
  have h' := congrArg Circle.fundamentalGroupEquivZMultiples h
  rw [MulEquiv.apply_symm_apply, map_one, MulOpposite.op_eq_one_iff, ofAdd_eq_one] at h'
  have h'' := congrArg Subtype.val h'
  simp [Real.pi_ne_zero] at h''

/-- A separating example: a loop `ℓ` at `1` in `S¹` that winds once (a representative of the
generator), paired with the constant loop of the point, moves the component of the constant path:
`F · (ℓ, 1)` and `F` lie in different path components of the homotopy fibre.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem loop_moves_component (ℓ : Path (1 : Circle) 1)
    (hℓ : FundamentalGroup.fromPath ⟦ℓ⟧ =
      Circle.fundamentalGroupEquivZMultiples.symm
        (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩))) :
    (⟦hofibLoopAct pointCorr base constPoint (ℓ.prod (Path.refl ()))⟧ :
      ZerothHomotopy (hofib pointCorr base)) ≠ ⟦constPoint⟧ := by
  intro h
  have hj := homotopic_of_joined_hofibMk (Quotient.exact h)
  have h1 : (ℓ.prod (Path.refl ())).Homotopic (Path.refl base) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩).trans hj
  have h2 := h1.map (ContinuousMap.fst : C(Circle × Unit, Circle))
  have h3 : ℓ.Homotopic (Path.refl 1) := h2
  apply generator_ne_one
  rw [← hℓ]
  exact Quotient.sound h3

/-- A representative of the generator exists, so the separating check is not vacuous: the class of
the loop winding once moves the component of the constant path.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem generator_moves_component :
    ∃ ℓ : Path (1 : Circle) 1,
      (⟦hofibLoopAct pointCorr base constPoint (ℓ.prod (Path.refl ()))⟧ :
        ZerothHomotopy (hofib pointCorr base)) ≠ ⟦constPoint⟧ := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath
    (Circle.fundamentalGroupEquivZMultiples.symm
      (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩))))
  exact ⟨ℓ, loop_moves_component ℓ (by rw [hℓ])⟩

/-- The induced action of `π₁(S¹ × pt, (1, *))` on `π₀ F` is not trivial: some class moves the
component of the constant path (a trivial action, or one that ignores the loop, fails this).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentAction_not_trivial :
    letI := hofibComponentAction pointCorr base
    ∃ g : FundamentalGroup (Circle × Unit) base,
      g • (show ZerothHomotopy (hofib pointCorr base) from ⟦constPoint⟧) ≠ ⟦constPoint⟧ := by
  obtain ⟨ℓ, hℓ⟩ := generator_moves_component
  exact ⟨FundamentalGroup.fromPath ⟦ℓ.prod (Path.refl ())⟧, hℓ⟩

end HomotopyGaugeTheory.LoopActionSanity
