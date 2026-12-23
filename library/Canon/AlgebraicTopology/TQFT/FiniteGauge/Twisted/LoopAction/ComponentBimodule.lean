import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction

noncomputable section

namespace HomotopyGaugeTheory

open GroupoidRing

variable (K : Type*) [CommRing K]
variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

/-- The loops `(ℓ, 1)` and `(1, m)` of `X × Y` at `p`, for loops `ℓ` of `X` at `p.1` and `m` of
`Y` at `p.2`, commute in `π₁(X × Y, p)`: both products are the class of `(ℓ, m)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem commute_map_inl_map_inr (p : X × Y) (g : FundamentalGroup X p.1)
    (h : FundamentalGroup Y p.2) :
    Commute
      (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1 g)
      (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2 h) := by
  induction g using Quotient.inductionOn with | h ℓ => ?_
  induction h using Quotient.inductionOn with | h m => ?_
  have key : ∀ {a b : Path p.1 p.1} {a' b' : Path p.2 p.2}, a.Homotopic b → a'.Homotopic b' →
      (a.prod a').Homotopic (b.prod b') := fun ⟨H⟩ ⟨H'⟩ =>
    ⟨Path.Homotopic.prodHomotopy H H'⟩
  refine Quotient.sound (?_ : (((Path.refl p.1).prod m).trans (ℓ.prod (Path.refl p.2))).Homotopic
    ((ℓ.prod (Path.refl p.2)).trans ((Path.refl p.1).prod m)))
  rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
  exact (key ⟨Path.Homotopy.reflTrans ℓ⟩ ⟨Path.Homotopy.transRefl m⟩).trans
    (key ⟨Path.Homotopy.transRefl ℓ⟩ ⟨Path.Homotopy.reflTrans m⟩).symm

/-- `R_0(F)` as a representation of `π₁(X × Y, p)`: the permutation representation on the
`K`-valued functions on the path components of the homotopy fibre `F` of `c` over `p`, induced by
the loop action on `F`: `(g · φ)(q) = φ(g⁻¹ · q)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibComponentRep (c : C(C, X × Y)) (p : X × Y) :
    Representation K (FundamentalGroup (X × Y) p) (ComponentFunctions K (hofib c p)) :=
  letI := hofibComponentAction c p
  { toFun := fun g => LinearMap.funLeft K K fun q => g⁻¹ • q
    map_one' := by
      refine LinearMap.ext fun φ => funext fun q => ?_
      change φ ((1 : FundamentalGroup (X × Y) p)⁻¹ • q) = φ q
      rw [inv_one, one_smul]
    map_mul' := fun g h => by
      refine LinearMap.ext fun φ => funext fun q => ?_
      change φ ((g * h)⁻¹ • q) = φ (h⁻¹ • g⁻¹ • q)
      rw [mul_inv_rev, mul_smul] }

/-- The left action of `R_1(X) = K[π₁(X, p.1)]` (connected `X`) on `R_0(F)`: a loop `ℓ` of `X`
acts as the loop `(ℓ, 1)` of `X × Y` in `hofibComponentRep`, `(ℓ · φ)(q) = φ((ℓ, 1)⁻¹ · q)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibLeftAction (c : C(C, X × Y)) (p : X × Y) :
    MonoidAlgebra K (FundamentalGroup X p.1) →ₐ[K]
      Module.End K (ComponentFunctions K (hofib c p)) :=
  MonoidAlgebra.lift K _ _ ((hofibComponentRep K c p).comp
    (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1))

/-- The right action of `R_1(Y) = K[π₁(Y, p.2)]` (connected `Y`) on `R_0(F)`, as an algebra map
into the opposite of the endomorphisms: a loop `m` of `Y` acts as the loop `(1, m)` of `X × Y`
through its inverse, `(φ · m)(q) = φ((1, m) · q)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibRightAction (c : C(C, X × Y)) (p : X × Y) :
    MonoidAlgebra K (FundamentalGroup Y p.2) →ₐ[K]
      (Module.End K (ComponentFunctions K (hofib c p)))ᵐᵒᵖ :=
  let ψ : FundamentalGroup Y p.2 →* Module.End K (ComponentFunctions K (hofib c p)) :=
    (hofibComponentRep K c p).comp
      (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2)
  MonoidAlgebra.lift K _ _
    { toFun := fun m => MulOpposite.op (ψ m⁻¹)
      map_one' := by
        change MulOpposite.op (ψ 1⁻¹) = 1
        rw [inv_one, map_one, MulOpposite.op_one]
      map_mul' := fun a b => by
        change MulOpposite.op (ψ (a * b)⁻¹) = MulOpposite.op (ψ a⁻¹) * MulOpposite.op (ψ b⁻¹)
        rw [mul_inv_rev, map_mul, MulOpposite.op_mul] }

/-- The left and right actions commute: `R_0(F)` is a `(K[π₁(X, p.1)], K[π₁(Y, p.2)])`-bimodule,
the `n = 2` case of the printed bimodule structure on `R_{n-2}(F)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLeftAction_commute (c : C(C, X × Y)) (p : X × Y)
    (a : MonoidAlgebra K (FundamentalGroup X p.1)) (b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    Commute (hofibLeftAction K c p a) (hofibRightAction K c p b).unop := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      simp only [hofibLeftAction, hofibRightAction, MonoidAlgebra.lift_of, MonoidHom.coe_mk,
        OneHom.coe_mk, MulOpposite.unop_op]
      exact (commute_map_inl_map_inr p g h⁻¹).map (hofibComponentRep K c p)
    | add b b' hb hb' =>
      rw [map_add, MulOpposite.unop_add]
      exact hb.add_right hb'
    | smul r b hb =>
      rw [map_smul, MulOpposite.unop_smul]
      exact hb.smul_right r
  | add a a' ha ha' =>
    rw [map_add]
    exact ha.add_left ha'
  | smul r a ha =>
    rw [map_smul]
    exact ha.smul_left r

/-- The left action of the standing `R_1(X)` (the product over path components `c` of
`K[π₁(X, x_c)]`) on `R_0(F)`, `F` the homotopy fibre over the base points `(x_{c_X}, y_{c_Y})` of
chosen components: the factor of `c_X` acts by `hofibLeftAction`, every other factor by zero.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def componentBimoduleLeft (cX : ZerothHomotopy X) (cY : ZerothHomotopy Y)
    (c : C(C, X × Y)) :
    GroupoidAlgebra K X →ₐ[K]
      Module.End K (ComponentFunctions K (hofib c (basepoint cX, basepoint cY))) :=
  (hofibLeftAction K c (basepoint cX, basepoint cY)).comp (Pi.evalAlgHom K _ cX)

/-- The right action of the standing `R_1(Y)` on `R_0(F)`, `F` the homotopy fibre over the base
points `(x_{c_X}, y_{c_Y})`: the factor of `c_Y` acts by `hofibRightAction`, every other factor
by zero; an algebra map into the opposite of the endomorphisms.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def componentBimoduleRight (cX : ZerothHomotopy X) (cY : ZerothHomotopy Y)
    (c : C(C, X × Y)) :
    GroupoidAlgebra K Y →ₐ[K]
      (Module.End K (ComponentFunctions K (hofib c (basepoint cX, basepoint cY))))ᵐᵒᵖ :=
  (hofibRightAction K c (basepoint cX, basepoint cY)).comp (Pi.evalAlgHom K _ cY)

/-- The actions of `R_1(X)` and `R_1(Y)` on `R_0(F)` commute: `R_0(F)` is an
`(R_1(X), R_1(Y))`-bimodule, the block of `Sum_2(C)` at the chosen pair of components
(the identification with `Sum_2(C)` is not proved here).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimodule_commute (cX : ZerothHomotopy X) (cY : ZerothHomotopy Y)
    (c : C(C, X × Y)) (a : GroupoidAlgebra K X) (b : GroupoidAlgebra K Y) :
    Commute (componentBimoduleLeft K cX cY c a) (componentBimoduleRight K cX cY c b).unop :=
  hofibLeftAction_commute K c _ _ _

/-- The path in `X × Y` from `c (δ s)` back to `c x`, along the image of the part of `δ` up to
time `s`: at time `t` it is at `c (δ (s (1 - t)))`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def slideBack (c : C(C, X × Y)) {x x' : C} (δ : Path x x') (s : unitInterval) :
    Path (c (δ s)) (c x) where
  toFun t := c (δ (s * unitInterval.symm t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Sliding the apex along a path `δ` from `x` to `x'` in `C`: `(γ, x, *)` and
`((c ∘ δ)⁻¹ · γ, x', *)` lie in one path component of the homotopy fibre.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem joined_hofibMk_slide (c : C(C, X × Y)) (p : X × Y) {x x' : C} (δ : Path x x')
    (γ : Path (c x) p) :
    Joined (hofibMk c p x γ) (hofibMk c p x' ((δ.map c.continuous).symm.trans γ)) := by
  have h₁ : Continuous ↿(slideBack c δ) := by
    change Continuous fun st : unitInterval × unitInterval =>
      c (δ (st.1 * unitInterval.symm st.2))
    fun_prop
  have hcont :
      Continuous fun s : unitInterval => hofibMk c p (δ s) ((slideBack c δ s).trans γ) := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact Path.trans_continuous_family (slideBack c δ) h₁ (fun _ => γ) (by fun_prop)
    · exact δ.continuous.prodMk continuous_const
  have j : Joined (hofibMk c p x ((Path.refl (c x)).trans γ))
      (hofibMk c p x' ((δ.map c.continuous).symm.trans γ)) := by
    refine ⟨⟨⟨fun s => hofibMk c p (δ s) ((slideBack c δ s).trans γ), hcont⟩, ?_, ?_⟩⟩
    · refine Subtype.ext (Prod.ext ?_ (Prod.ext δ.source rfl))
      ext t <;> simp [hofibMk, slideBack, Path.trans_apply]
    · refine Subtype.ext (Prod.ext ?_ (Prod.ext δ.target rfl))
      ext t <;> simp [hofibMk, slideBack, Path.trans_apply, Path.symm_apply]
  exact (joined_hofibMk c p x ⟨Path.Homotopy.reflTrans γ⟩).symm.trans j

/-- For a path-connected apex `C`, the action of `π₁(X × Y, p)` on the path components of the
homotopy fibre is transitive: `π₀ F`, if nonempty, is a quotient of `π₁(X × Y, p) = π₁ X × π₁ Y`
(one half of the source's description of the fibre, on path components).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentAction_exists_smul_eq [PathConnectedSpace C] (c : C(C, X × Y))
    (p : X × Y) (F₁ F₂ : hofib c p) :
    ∃ g : FundamentalGroup (X × Y) p,
      (hofibComponentAction c p).smul g ⟦F₂⟧ = ⟦F₁⟧ := by
  let γ₁ : Path (c F₁.1.2.1) p := ⟨F₁.1.1, F₁.2.1, F₁.2.2⟩
  let γ₂ : Path (c F₂.1.2.1) p := ⟨F₂.1.1, F₂.2.1, F₂.2.2⟩
  let δ := PathConnectedSpace.somePath F₁.1.2.1 F₂.1.2.1
  let γ' : Path (c F₂.1.2.1) p := (δ.map c.continuous).symm.trans γ₁
  refine ⟨FundamentalGroup.fromPath ⟦γ₂.symm.trans γ'⟧, Quotient.sound ?_⟩
  have e : (γ₂.trans (γ₂.symm.trans γ')).Homotopic γ' :=
    (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc γ₂ γ₂.symm γ'⟩).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm γ₂⟩)
        (Path.Homotopic.refl γ')).trans ⟨Path.Homotopy.reflTrans γ'⟩)
  exact (joined_hofibMk c p F₂.1.2.1 e).trans (joined_hofibMk_slide c p δ γ₁).symm

end HomotopyGaugeTheory
