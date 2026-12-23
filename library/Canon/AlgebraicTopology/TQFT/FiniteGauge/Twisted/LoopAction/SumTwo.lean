import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.ComponentBimodule
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.RepresentationTheory.Induced

noncomputable section

namespace HomotopyGaugeTheory

open CategoryTheory

variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

/-- The path coordinate of a point `(γ, x, *)` of the homotopy fibre of `c` over `p`: the path `γ`
in `X × Y` from `c x` to `p`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibPath (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) : Path (c F.1.2.1) p :=
  ⟨F.1.1, F.2.1, F.2.2⟩

/-- The path coordinate of `(γ, x, *)` is `γ`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibPath_hofibMk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    hofibPath c p (hofibMk c p x γ) = γ :=
  rfl

/-- A path in the homotopy fibre from `(γ₁, x₁, *)` to `(γ₂, x₂, *)` gives a path `δ` from `x₁`
to `x₂` in the apex with `γ₁ ≃ (c ∘ δ) · γ₂` rel end points: the path in the fibre is a square in
`X × Y` whose sides are `γ₁`, `γ₂`, `c ∘ δ` and the constant path at `p`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem exists_homotopic_of_joined (c : C(C, X × Y)) (p : X × Y) {F₁ F₂ : hofib c p}
    (h : Joined F₁ F₂) :
    ∃ δ : Path F₁.1.2.1 F₂.1.2.1,
      (hofibPath c p F₁).Homotopic ((δ.map c.continuous).trans (hofibPath c p F₂)) := by
  obtain ⟨q⟩ := h
  let H : ContinuousMap.Homotopy F₁.1.1 F₂.1.1 :=
    { toFun := fun st => (q st.1).1.1 st.2
      continuous_toFun := continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
        (q.continuous.comp continuous_fst))).prodMk continuous_snd)
      map_zero_left := fun t => by simp [q.source]
      map_one_left := fun t => by simp [q.target] }
  let δ : Path F₁.1.2.1 F₂.1.2.1 :=
    { toFun := fun s => (q s).1.2.1
      continuous_toFun := (continuous_fst.comp continuous_snd).comp
        (continuous_subtype_val.comp q.continuous)
      source' := by simp [q.source]
      target' := by simp [q.target] }
  refine ⟨δ, ?_⟩
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  have K' : ((((Path.id).map F₁.1.1.continuous).cast F₁.2.1.symm F₁.2.2.symm).trans
      ((H.evalAt 1).cast F₁.2.2.symm F₂.2.2.symm)).Homotopic
      (((H.evalAt 0).cast F₁.2.1.symm F₂.2.1.symm).trans
        (((Path.id).map F₂.1.1.continuous).cast F₂.2.1.symm F₂.2.2.symm)) :=
    ⟨K.pathCast F₁.2.1.symm F₂.2.2.symm⟩
  have e1 : ((Path.id).map F₁.1.1.continuous).cast F₁.2.1.symm F₁.2.2.symm =
      hofibPath c p F₁ :=
    Path.ext rfl
  have e2 : (H.evalAt 1).cast F₁.2.2.symm F₂.2.2.symm = Path.refl p :=
    Path.ext (funext fun s => (q s).2.2)
  have e3 : (H.evalAt 0).cast F₁.2.1.symm F₂.2.1.symm = δ.map c.continuous :=
    Path.ext (funext fun s => (q s).2.1)
  have e4 : ((Path.id).map F₂.1.1.continuous).cast F₂.2.1.symm F₂.2.2.symm =
      hofibPath c p F₂ :=
    Path.ext rfl
  rw [e1, e2, e3, e4] at K'
  exact (Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩).trans K'

/-- Two points `(γ₁, x₁, *)`, `(γ₂, x₂, *)` of the homotopy fibre lie in one path component if and
only if some path `δ` from `x₁` to `x₂` in the apex has `γ₁ ≃ (c ∘ δ) · γ₂` rel end points: the
path components of the fibre are the classes of paths to `p` up to the paths of `C`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem joined_hofibMk_iff (c : C(C, X × Y)) (p : X × Y) {x₁ x₂ : C} (γ₁ : Path (c x₁) p)
    (γ₂ : Path (c x₂) p) :
    Joined (hofibMk c p x₁ γ₁) (hofibMk c p x₂ γ₂) ↔
      ∃ δ : Path x₁ x₂, γ₁.Homotopic ((δ.map c.continuous).trans γ₂) := by
  constructor
  · exact exists_homotopic_of_joined c p
  · rintro ⟨δ, h⟩
    refine (joined_hofibMk_slide c p δ γ₁).trans (joined_hofibMk c p x₂ ?_)
    refine (Path.Homotopic.hcomp (Path.Homotopic.refl (δ.map c.continuous).symm) h).trans ?_
    exact (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans _⟩)
        (Path.Homotopic.refl γ₂)).trans ⟨Path.Homotopy.reflTrans γ₂⟩)

/-- The image of `π₁(C, x)` in `π₁(X × Y, p)`: a loop `δ` of the apex at `x` goes to the class of
`γ⁻¹ · (c ∘ δ) · γ`, its image under `c` carried from `c x` to `p` along `γ`. It is the
stabiliser of the component of `(γ, x, *)` (`stabilizer_hofibComponentAction`), the `ΩC` of the
printed anti-diagonal quotient on `π₁`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibComponentStabilizer (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    Subgroup (FundamentalGroup (X × Y) p) :=
  (FundamentalGroup.map c x).range.map
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom

/-- The class of a loop `ℓ` at `p` lies in `hofibComponentStabilizer c p x γ` if and only if
`γ · ℓ ≃ (c ∘ δ) · γ` for some loop `δ` of the apex at `x`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem mem_hofibComponentStabilizer_iff (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (ℓ : Path p p) :
    FundamentalGroup.fromPath ⟦ℓ⟧ ∈ hofibComponentStabilizer c p x γ ↔
      ∃ δ : Path x x, (γ.trans ℓ).Homotopic ((δ.map c.continuous).trans γ) := by
  let α := (Groupoid.isoEquivHom _ _).symm
    (show FundamentalGroupoid.mk (c x) ⟶ FundamentalGroupoid.mk p from ⟦γ⟧)
  have key : ∀ δ : Path x x,
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map c x (FundamentalGroup.fromPath ⟦δ⟧)) =
        FundamentalGroup.fromPath ⟦ℓ⟧ ↔
      (γ.trans ℓ).Homotopic ((δ.map c.continuous).trans γ) := by
    intro δ
    change α.inv ≫ ((FundamentalGroupoid.map c).map
      (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x from ⟦δ⟧) ≫ α.hom) =
        (show FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk p from ⟦ℓ⟧) ↔ _
    rw [Iso.inv_comp_eq]
    change (⟦(δ.map c.continuous).trans γ⟧ : Path.Homotopic.Quotient _ _) = ⟦γ.trans ℓ⟧ ↔ _
    exact ⟨fun h => Path.Homotopic.symm (Quotient.exact h), fun h => Quotient.sound h.symm⟩
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, hd⟩
    induction d using Quotient.inductionOn with
    | h δ => exact ⟨δ, (key δ).mp hd⟩
  · rintro ⟨δ, h⟩
    exact ⟨_, ⟨FundamentalGroup.fromPath ⟦δ⟧, rfl⟩, (key δ).mpr h⟩

/-- An element of `π₁(X × Y, p)` fixes the path component of `(γ, x, *)` if and only if it lies in
`hofibComponentStabilizer c p x γ`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem smul_hofibMk_eq_iff (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (g : FundamentalGroup (X × Y) p) :
    (hofibComponentAction c p).smul g ⟦hofibMk c p x γ⟧ = ⟦hofibMk c p x γ⟧ ↔
      g ∈ hofibComponentStabilizer c p x γ := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  subst hg
  rw [mem_hofibComponentStabilizer_iff]
  change (⟦hofibMk c p x (γ.trans ℓ)⟧ : ZerothHomotopy (hofib c p)) = ⟦hofibMk c p x γ⟧ ↔ _
  exact Quotient.eq.trans (joined_hofibMk_iff c p _ _)

/-- The stabiliser of the path component of `(γ, x, *)` under the action of `π₁(X × Y, p)` is the
image of `π₁(C, x)`, carried to `p` along `γ`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem stabilizer_hofibComponentAction (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) :
    @MulAction.stabilizer _ _ _ (hofibComponentAction c p)
        (⟦hofibMk c p x γ⟧ : ZerothHomotopy (hofib c p)) =
      hofibComponentStabilizer c p x γ :=
  Subgroup.ext fun g => smul_hofibMk_eq_iff c p x γ g

/-- For a path-connected apex, the path components of the homotopy fibre are the left cosets of
the image of `π₁(C, x)` in `π₁(X × Y, p) = π₁ X × π₁ Y`: the printed anti-diagonal quotient
`(ΩX × ΩY)/ΩC` on path components. A coset `g` goes to the component `g · (γ, x, *)`
(`hofibComponentsEquiv_symm_mk`).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibComponentsEquiv [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) :
    ZerothHomotopy (hofib c p) ≃
      FundamentalGroup (X × Y) p ⧸ hofibComponentStabilizer c p x γ :=
  letI := hofibComponentAction c p
  have hmem : ∀ z : ZerothHomotopy (hofib c p), z ∈ MulAction.orbit
      (FundamentalGroup (X × Y) p) (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧) := by
    intro z
    induction z using Quotient.inductionOn with
    | h F => exact hofibComponentAction_exists_smul_eq c p F (hofibMk c p x γ)
  ((Equiv.subtypeUnivEquiv hmem).symm.trans
    (MulAction.orbitEquivQuotientStabilizer _
      (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧))).trans
    (Subgroup.quotientEquivOfEq (stabilizer_hofibComponentAction c p x γ))

/-- `hofibComponentsEquiv` sends the component `g · (γ, x, *)` to the coset of `g`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentsEquiv_symm_mk [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y)
    (x : C) (γ : Path (c x) p) (g : FundamentalGroup (X × Y) p) :
    (hofibComponentsEquiv c p x γ).symm (QuotientGroup.mk g) =
      (hofibComponentAction c p).smul g ⟦hofibMk c p x γ⟧ := by
  have h1 : (Subgroup.quotientEquivOfEq (stabilizer_hofibComponentAction c p x γ)).symm
      (QuotientGroup.mk g) = QuotientGroup.mk g :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [hofibComponentsEquiv, Equiv.symm_trans_apply, h1]
  rfl

section Finsupp

variable (K : Type*) [CommRing K]

/-- The finitely supported `R_0(F)`, the free `K`-module `K[π₀ F]` on the path components of the
homotopy fibre, as a representation of `π₁(X × Y, p)`: the permutation representation of the
action `hofibComponentAction`, the component `z` going to `g · z`. This is the form in which a
tensor product `R_1(X) ⊗_{R_1(C)} R_1(Y)` lands; `hofibComponentRep` acts on all functions on
`π₀ F`, and on the finitely supported ones it agrees with this one.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibFinsuppRep (c : C(C, X × Y)) (p : X × Y) :
    Representation K (FundamentalGroup (X × Y) p)
      (MonoidAlgebra K (ZerothHomotopy (hofib c p))) :=
  letI := hofibComponentAction c p
  Representation.ofMulAction K _ _

/-- On the basis element of a component `z`, the class `g` gives the basis element of `g · z`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibFinsuppRep_single (c : C(C, X × Y)) (p : X × Y) (g : FundamentalGroup (X × Y) p)
    (z : ZerothHomotopy (hofib c p)) (r : K) :
    hofibFinsuppRep K c p g (MonoidAlgebra.single z r) =
      MonoidAlgebra.single ((hofibComponentAction c p).smul g z) r := by
  let _ := hofibComponentAction c p
  exact Representation.ofMulAction_single g z r

/-- The left action of `R_1(X) = K[π₁(X, p.1)]` (connected `X`) on the finitely supported
`R_0(F)`: a loop `ℓ` of `X` acts as the loop `(ℓ, 1)` of `X × Y`, sending the basis element of a
component `z` to that of `(ℓ, 1) · z`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibFinsuppLeft (c : C(C, X × Y)) (p : X × Y) :
    MonoidAlgebra K (FundamentalGroup X p.1) →ₐ[K]
      Module.End K (MonoidAlgebra K (ZerothHomotopy (hofib c p))) :=
  MonoidAlgebra.lift K _ _ ((hofibFinsuppRep K c p).comp
    (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1))

/-- The right action of `R_1(Y) = K[π₁(Y, p.2)]` (connected `Y`) on the finitely supported
`R_0(F)`, an algebra map into the opposite of the endomorphisms: a loop `m` of `Y` acts as the
loop `(1, m)` of `X × Y` through its inverse, sending the basis element of `z` to that of
`(1, m)⁻¹ · z`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibFinsuppRight (c : C(C, X × Y)) (p : X × Y) :
    MonoidAlgebra K (FundamentalGroup Y p.2) →ₐ[K]
      (Module.End K (MonoidAlgebra K (ZerothHomotopy (hofib c p))))ᵐᵒᵖ :=
  let ψ : FundamentalGroup Y p.2 →* Module.End K (MonoidAlgebra K (ZerothHomotopy (hofib c p))) :=
    (hofibFinsuppRep K c p).comp
      (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2)
  MonoidAlgebra.lift K _ _
    { toFun := fun m => MulOpposite.op (ψ m⁻¹)
      map_one' := by
        change MulOpposite.op (ψ 1⁻¹) = 1
        rw [inv_one, map_one, MulOpposite.op_one]
      map_mul' := fun a b => by
        change MulOpposite.op (ψ (a * b)⁻¹) = MulOpposite.op (ψ a⁻¹) * MulOpposite.op (ψ b⁻¹)
        rw [mul_inv_rev, map_mul, MulOpposite.op_mul] }

/-- The left and right actions on the finitely supported `R_0(F)` commute: it is a
`(K[π₁(X, p.1)], K[π₁(Y, p.2)])`-bimodule, the `n = 2` bimodule in the form a tensor product takes.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibFinsuppLeft_commute (c : C(C, X × Y)) (p : X × Y)
    (a : MonoidAlgebra K (FundamentalGroup X p.1)) (b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    Commute (hofibFinsuppLeft K c p a) (hofibFinsuppRight K c p b).unop := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      simp only [hofibFinsuppLeft, hofibFinsuppRight, MonoidAlgebra.lift_of, MonoidHom.coe_mk,
        OneHom.coe_mk, MulOpposite.unop_op]
      exact (commute_map_inl_map_inr p g h⁻¹).map (hofibFinsuppRep K c p)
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

/-- A loop class `g` of `X` sends the basis element of a component `z` to that of `(g, 1) · z`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibFinsuppLeft_of_single (c : C(C, X × Y)) (p : X × Y) (g : FundamentalGroup X p.1)
    (z : ZerothHomotopy (hofib c p)) (r : K) :
    hofibFinsuppLeft K c p (MonoidAlgebra.of K _ g) (MonoidAlgebra.single z r) =
      MonoidAlgebra.single ((hofibComponentAction c p).smul
        (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1 g)
        z) r := by
  rw [hofibFinsuppLeft, MonoidAlgebra.lift_of]
  exact hofibFinsuppRep_single K c p _ z r

/-- A loop class `m` of `Y` sends, on the right, the basis element of a component `z` to that of
`(1, m⁻¹) · z`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibFinsuppRight_of_single (c : C(C, X × Y)) (p : X × Y) (m : FundamentalGroup Y p.2)
    (z : ZerothHomotopy (hofib c p)) (r : K) :
    (hofibFinsuppRight K c p (MonoidAlgebra.of K _ m)).unop (MonoidAlgebra.single z r) =
      MonoidAlgebra.single ((hofibComponentAction c p).smul
        (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2 m⁻¹)
        z) r := by
  rw [hofibFinsuppRight, MonoidAlgebra.lift_of]
  exact hofibFinsuppRep_single K c p _ z r

/-- The finitely supported `R_0(F)` inside all functions on `π₀ F` (the standing
`GroupoidRing.ComponentFunctions`): an element goes to its coefficient function.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibFinsuppToFunctions (c : C(C, X × Y)) (p : X × Y) :
    MonoidAlgebra K (ZerothHomotopy (hofib c p)) →ₗ[K]
      GroupoidRing.ComponentFunctions K (hofib c p) :=
  Finsupp.lcoeFun ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The inclusion of the finitely supported `R_0(F)` into all functions on `π₀ F` intertwines
`hofibFinsuppRep` with `hofibComponentRep`: the two bimodules agree where both are defined.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibFinsuppToFunctions_comm (c : C(C, X × Y)) (p : X × Y)
    (g : FundamentalGroup (X × Y) p) :
    hofibFinsuppToFunctions K c p ∘ₗ hofibFinsuppRep K c p g =
      hofibComponentRep K c p g ∘ₗ hofibFinsuppToFunctions K c p := by
  refine MonoidAlgebra.lhom_ext' fun z => LinearMap.ext_ring ?_
  let _ := hofibComponentAction c p
  change hofibFinsuppToFunctions K c p (hofibFinsuppRep K c p g (MonoidAlgebra.single z 1)) =
    hofibComponentRep K c p g (hofibFinsuppToFunctions K c p (MonoidAlgebra.single z 1))
  rw [hofibFinsuppRep_single]
  funext q
  change (MonoidAlgebra.coeffLinearEquiv K (MonoidAlgebra.single (g • z) (1 : K))) q =
    (MonoidAlgebra.coeffLinearEquiv K (MonoidAlgebra.single z (1 : K))) (g⁻¹ • q)
  classical
  simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
  by_cases h : g • z = q
  · subst h
    rw [inv_smul_smul, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg h,
      if_neg (fun h' => h (by rw [h', smul_inv_smul]))]

end Finsupp

section Induced

open Representation

variable (K : Type*) [CommRing K]

/-- The map `π₁(C, x) → π₁(X × Y, p)` of the correspondence at the point `(γ, x, *)`: a loop `δ`
of the apex goes to the class of `γ⁻¹ · (c ∘ δ) · γ`. Its range is
`hofibComponentStabilizer` (not proved here).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibApexMap (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    FundamentalGroup C x →* FundamentalGroup (X × Y) p :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp (FundamentalGroup.map c x)

/-- Every value of `hofibApexMap` fixes the path component of `(γ, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibApexMap_smul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (k : FundamentalGroup C x) :
    (hofibComponentAction c p).smul (hofibApexMap c p x γ k) ⟦hofibMk c p x γ⟧ =
      ⟦hofibMk c p x γ⟧ :=
  (smul_hofibMk_eq_iff c p x γ _).mpr ⟨_, ⟨k, rfl⟩, rfl⟩

/-- For `k` a loop class of the apex, `(k · h)⁻¹` and `h⁻¹` send the component of `(γ, x, *)` to
the same component: the relation of the tensor product over `K[π₁ C]`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibApexMap_mul_inv_smul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (k : FundamentalGroup C x) (h : FundamentalGroup (X × Y) p) :
    (hofibComponentAction c p).smul (hofibApexMap c p x γ k * h)⁻¹ ⟦hofibMk c p x γ⟧ =
      (hofibComponentAction c p).smul h⁻¹ ⟦hofibMk c p x γ⟧ := by
  let _ := hofibComponentAction c p
  change (hofibApexMap c p x γ k * h)⁻¹ •
      (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧) =
    h⁻¹ • (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧)
  rw [mul_inv_rev, mul_smul, ← map_inv]
  have e := hofibApexMap_smul c p x γ k⁻¹
  exact congrArg (fun z => h⁻¹ • z) e

/-- The tensor side of the printed presentation at `n = 2`, for connected `X`, `Y`, `C`:
`R_1(X) ⊗_{R_1(C)} R_1(Y)` taken as the representation of `π₁(X × Y, p) = π₁ X × π₁ Y` induced
from the trivial representation `K` of `π₁(C, x)` along `hofibApexMap`, that is
`K[π₁ X × π₁ Y] ⊗_{K[π₁ C]} K` (Mathlib's `Representation.ind`: coinvariants of
`K[π₁(X × Y)] ⊗ K` under `π₁ C`). Mathlib has no tensor product over a non-commutative ring; the
balanced product `K[π₁ X] ⊗_{K[π₁ C]} K[π₁ Y]` is this module (not proved here), the
class of `a ⊗ b` read as the class of `(a⁻¹, b) ⊗ 1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev sumTwoInduced (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    Representation K (FundamentalGroup (X × Y) p)
      (IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)) :=
  ind (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)

/-- The comparison map from the tensor side to the finitely supported `R_0(F)`: the class of
`h ⊗ a` goes to `a` times the basis element of the component `h⁻¹ · (γ, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoToComponents (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) →ₗ[K]
      MonoidAlgebra K (ZerothHomotopy (hofib c p)) :=
  Coinvariants.lift _
    (MonoidAlgebra.mapDomainLinearMap K K
        (fun h : FundamentalGroup (X × Y) p =>
          (hofibComponentAction c p).smul h⁻¹ ⟦hofibMk c p x γ⟧) ∘ₗ
      (TensorProduct.rid K _).toLinearMap)
    (fun k => by
      ext h
      simp only [LinearMap.coe_comp, Function.comp_apply]
      simp
      exact congrFun (congrArg (fun z => ⇑(Finsupp.single z (1 : K)))
        (hofibApexMap_mul_inv_smul c p x γ k h)) _)

/-- The comparison map sends the class of `h ⊗ a` to `a` times the basis element of the component
`h⁻¹ · (γ, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoToComponents_mk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (h : FundamentalGroup (X × Y) p) (a : K) :
    sumTwoToComponents K c p x γ (IndV.mk _ _ h a) =
      MonoidAlgebra.single ((hofibComponentAction c p).smul h⁻¹ ⟦hofibMk c p x γ⟧) a := by
  simp [sumTwoToComponents]

/-- The comparison map intertwines the induced action of `π₁(X × Y, p)` with its action on the
finitely supported `R_0(F)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoToComponents_comm (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (g : FundamentalGroup (X × Y) p) :
    sumTwoToComponents K c p x γ ∘ₗ sumTwoInduced K c p x γ g =
      hofibFinsuppRep K c p g ∘ₗ sumTwoToComponents K c p x γ := by
  apply IndV.hom_ext
  intro h
  apply LinearMap.ext_ring
  change sumTwoToComponents K c p x γ (ind _ _ g (IndV.mk _ _ h 1)) =
    hofibFinsuppRep K c p g (sumTwoToComponents K c p x γ (IndV.mk _ _ h 1))
  rw [ind_mk, sumTwoToComponents_mk, sumTwoToComponents_mk, hofibFinsuppRep_single]
  let _ := hofibComponentAction c p
  change MonoidAlgebra.single ((h * g⁻¹)⁻¹ •
      (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧)) (1 : K) =
    MonoidAlgebra.single (g • h⁻¹ • (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧)) 1
  rw [mul_inv_rev, inv_inv, mul_smul]

/-- In the tensor side, `k · h ⊗ 1 = h ⊗ 1` for a loop class `k` of the apex: the balancing over
`K[π₁ C]`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwo_mk_apex_mul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (k : FundamentalGroup C x) (h : FundamentalGroup (X × Y) p) :
    IndV.mk (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)
        (hofibApexMap c p x γ k * h) 1 =
      IndV.mk (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) h 1 := by
  have e := Coinvariants.mk_self_apply
    (tprod ((leftRegular K (FundamentalGroup (X × Y) p)).comp (hofibApexMap c p x γ))
      (trivial K (FundamentalGroup C x) K)) k (MonoidAlgebra.single h 1 ⊗ₜ (1 : K))
  simpa [Representation.tprod_apply] using e

/-- For a path-connected apex every path component of the fibre is `g · (γ, x, *)` for some `g`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem exists_smul_hofibMk_eq [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (z : ZerothHomotopy (hofib c p)) :
    ∃ g : FundamentalGroup (X × Y) p, (hofibComponentAction c p).smul g ⟦hofibMk c p x γ⟧ = z := by
  induction z using Quotient.inductionOn with
  | h F => exact hofibComponentAction_exists_smul_eq c p F (hofibMk c p x γ)

/-- The inverse comparison map, for a path-connected apex: the basis element of a component
`z = g · (γ, x, *)` goes to the class of `g⁻¹ ⊗ 1` (`g` a chosen such class; the resulting
class does not depend on the choice).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def componentsToSumTwo [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) :
    MonoidAlgebra K (ZerothHomotopy (hofib c p)) →ₗ[K]
      IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) :=
  Finsupp.lsum K (fun z => IndV.mk (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)
      (Classical.choose (exists_smul_hofibMk_eq c p x γ z))⁻¹) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The inverse comparison map on a basis element.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsToSumTwo_single [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (z : ZerothHomotopy (hofib c p)) (r : K) :
    componentsToSumTwo K c p x γ (MonoidAlgebra.single z r) =
      IndV.mk _ _ (Classical.choose (exists_smul_hofibMk_eq c p x γ z))⁻¹ r := by
  simp [componentsToSumTwo]

/-- The printed presentation at `n = 2`, for path-connected `C` (and `X`, `Y` read at the point
`p`): `R_1(X) ⊗_{R_1(C)} R_1(Y) = R_0(F)`. The tensor side, taken as the representation
`sumTwoInduced` of `π₁(X × Y, p)` induced from the trivial representation of `π₁(C, x)`, is
`K`-linearly isomorphic to the finitely supported functions on `π₀ F`, the class of `h ⊗ a` going
to `a` times the basis element of `h⁻¹ · (γ, x, *)` (`sumTwoEquiv_comm`: the isomorphism
intertwines the two actions of `π₁(X × Y, p)`, so those of `π₁ X` and `π₁ Y`).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoEquiv [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) :
    IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K) ≃ₗ[K]
      MonoidAlgebra K (ZerothHomotopy (hofib c p)) :=
  LinearEquiv.ofLinearMap (sumTwoToComponents K c p x γ) (componentsToSumTwo K c p x γ)
    (MonoidAlgebra.lhom_ext' fun z => LinearMap.ext_ring (by
      change sumTwoToComponents K c p x γ
          (componentsToSumTwo K c p x γ (MonoidAlgebra.single z 1)) = MonoidAlgebra.single z 1
      rw [componentsToSumTwo_single, sumTwoToComponents_mk, inv_inv,
        Classical.choose_spec (exists_smul_hofibMk_eq c p x γ z)]))
    (IndV.hom_ext _ _ fun h => LinearMap.ext_ring (by
      let _ := hofibComponentAction c p
      change componentsToSumTwo K c p x γ (sumTwoToComponents K c p x γ (IndV.mk _ _ h 1)) =
        IndV.mk _ _ h 1
      rw [sumTwoToComponents_mk, componentsToSumTwo_single]
      have hs := Classical.choose_spec (exists_smul_hofibMk_eq c p x γ
        ((hofibComponentAction c p).smul h⁻¹ ⟦hofibMk c p x γ⟧))
      generalize Classical.choose (exists_smul_hofibMk_eq c p x γ
        ((hofibComponentAction c p).smul h⁻¹ ⟦hofibMk c p x γ⟧)) = g at hs ⊢
      have hfix : (h * g) • (show ZerothHomotopy (hofib c p) from ⟦hofibMk c p x γ⟧) =
          ⟦hofibMk c p x γ⟧ := by
        rw [mul_smul]
        change h • (hofibComponentAction c p).smul g ⟦hofibMk c p x γ⟧ = _
        rw [hs]
        exact smul_inv_smul h _
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (smul_hofibMk_eq_iff c p x γ (h * g)).mp hfix
      have hk' : hofibApexMap c p x γ k = h * g := hk
      have hh : h = hofibApexMap c p x γ k * g⁻¹ := by
        rw [hk', mul_inv_cancel_right]
      rw [hh, sumTwo_mk_apex_mul]))

/-- `sumTwoEquiv` intertwines the induced action of `π₁(X × Y, p)` on the tensor side with its
action on the finitely supported `R_0(F)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoEquiv_comm [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (g : FundamentalGroup (X × Y) p)
    (v : IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)) :
    sumTwoEquiv K c p x γ (sumTwoInduced K c p x γ g v) =
      hofibFinsuppRep K c p g (sumTwoEquiv K c p x γ v) :=
  LinearMap.congr_fun (sumTwoToComponents_comm K c p x γ g) v

/-- The bimodule structure matches on the left: `sumTwoEquiv` carries the induced action of a loop
class `(a, 1)` to the left action of `a ∈ π₁(X, p.1)` on the finitely supported `R_0(F)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoEquiv_left [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (a : FundamentalGroup X p.1)
    (v : IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)) :
    sumTwoEquiv K c p x γ (sumTwoInduced K c p x γ
        (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)) p.1 a)
        v) =
      hofibFinsuppLeft K c p (MonoidAlgebra.of K _ a) (sumTwoEquiv K c p x γ v) :=
  (sumTwoEquiv_comm K c p x γ _ v).trans (by rw [hofibFinsuppLeft, MonoidAlgebra.lift_of]; rfl)

/-- The bimodule structure matches on the right: `sumTwoEquiv` carries the induced action of the
loop class `(1, b⁻¹)` to the right action of `b ∈ π₁(Y, p.2)` on the finitely supported `R_0(F)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoEquiv_right [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y) (x : C)
    (γ : Path (c x) p) (b : FundamentalGroup Y p.2)
    (v : IndV (hofibApexMap c p x γ) (trivial K (FundamentalGroup C x) K)) :
    sumTwoEquiv K c p x γ (sumTwoInduced K c p x γ
        (FundamentalGroup.map ((ContinuousMap.const Y p.1).prodMk (ContinuousMap.id Y)) p.2 b⁻¹)
        v) =
      (hofibFinsuppRight K c p (MonoidAlgebra.of K _ b)).unop (sumTwoEquiv K c p x γ v) :=
  (sumTwoEquiv_comm K c p x γ _ v).trans (by rw [hofibFinsuppRight, MonoidAlgebra.lift_of]; rfl)

end Induced

end HomotopyGaugeTheory
