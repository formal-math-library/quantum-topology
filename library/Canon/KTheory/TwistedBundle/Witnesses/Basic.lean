import Canon.KTheory.TwistedBundle
import Canon.KTheory.RealK
import Canon.Lemmas.BandInsulator.KHom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

/-!
# Examples of twisted bundles: constructions

Split twistings, trivial bundles on which the extended group acts by operators, Real bundles as
twisted bundles and back, and the trace of gradations at a point as a homomorphism on the K-group.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory.TwistedSanity

/-! ### Split twistings -/

/-- The action of `A` on the circle through a sign. -/
def signAut {A : Type} [Group A] (φ : A →* ℤˣ) : A →* MulAut Circle where
  toFun g :=
    { toFun := signAct (φ g)
      invFun := signAct (φ g)
      left_inv := fun z => by
        simp only [signAct, ← zpow_mul]
        rcases Int.units_eq_one_or (φ g) with h | h <;> simp [h]
      right_inv := fun z => by
        simp only [signAct, ← zpow_mul]
        rcases Int.units_eq_one_or (φ g) with h | h <;> simp [h]
      map_mul' := fun z w => mul_zpow z w _ }
  map_one' := by ext z; simp [signAct]
  map_mul' g h := by
    ext z
    show ((signAct (φ (g * h)) z : Circle) : ℂ) = (signAct (φ g) (signAct (φ h) z) : Circle)
    rw [signAct, signAct, signAct, map_mul, Units.val_mul, ← zpow_mul,
      mul_comm ((φ g : ℤˣ) : ℤ)]

/-- With trivial `φ` the group acts trivially on the circle. -/
theorem signAut_one_apply {A : Type} [Group A] (g : A) (z : Circle) :
    signAut (1 : A →* ℤˣ) g z = z :=
  zpow_one z

/-- The split twisted extension. -/
def splitExtension {A : Type} [Group A] (φ : A →* ℤˣ) : TwistedExtension φ where
  carrier := Circle ⋊[signAut φ] A
  ext := SemidirectProduct.toGroupExtension (signAut φ)
  conj_inl e z := by
    show e * SemidirectProduct.inl z * e⁻¹ = SemidirectProduct.inl (signAct (φ e.right) z)
    refine mul_inv_eq_iff_eq_mul.2 (SemidirectProduct.ext ?_ ?_)
    · show e.left * signAut φ e.right z = signAct (φ e.right) z * signAut φ 1 e.left
      rw [map_one]
      exact mul_comm _ _
    · simp

/-- The lift by which the trivial subgroup acts. -/
abbrev noPhase {A : Type} [Group A] {φ : A →* ℤˣ} (τ : TwistedExtension φ) :
    (⊥ : Subgroup A) →* τ.carrier := 1

/-- The twisting of a space with a group action and split extension, no subgroup acting by
phases. -/
abbrev splitTwist (X : Type) [TopologicalSpace X] {A : Type} [Group A] (φ c : A →* ℤˣ)
    (act : A → C(X, X)) (h₁ : ∀ x, act 1 x = x)
    (h₂ : ∀ g h x, act (g * h) x = act g (act h x)) : EquivariantTwist where
  space := X
  sym := A
  antilinearSign := φ
  paritySign := c
  extension := splitExtension φ
  act := act
  act_one := h₁
  act_mul := h₂
  kernel := ⊥
  act_kernel n hn x := by rw [Subgroup.mem_bot.1 hn, h₁]
  lift := noPhase _
  rightHom_lift n := by simp [noPhase, Subgroup.mem_bot.1 n.2]
  scalar _ := ContinuousMap.const _ 1
  scalar_mul _ _ _ := (mul_one 1).symm
  normal := inferInstance
  antilinearSign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  paritySign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  conj_lift e n := by simp [noPhase]
  scalar_conj g n x := by simp [signAct]

/-! ### Trivial bundles -/

/-- The inducing map of the total space of a trivial bundle into the product. -/
theorem product_isInducing (X : Type) [TopologicalSpace X] (n : ℕ) :
    Topology.IsInducing fun p : TotalSpace ℂ
      (ComplexVectorBundle.trivial n : ComplexVectorBundle X).E => (p.proj, (p.snd : Fin n → ℂ)) :=
  (Trivial.isInducing_toProd X (Fin n → ℂ)).comp (Topology.IsInducing.induced
    fun p : TotalSpace ℂ (ComplexVectorBundle.trivial n : ComplexVectorBundle X).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial X (Fin n → ℂ))))

theorem trivial_isInducing (n : ℕ) :
    Topology.IsInducing fun p : TotalSpace ℂ
      (ComplexVectorBundle.trivial n : ComplexVectorBundle PUnit.{1}).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
  product_isInducing PUnit n

/-- The trivial bundle with fibre `ℂⁿ` on which `e` carries the vector `v` over `x` to `u e x v`. -/
def operatorBundle {τ : EquivariantTwist} {n : ℕ}
    (u : τ.extension.carrier → τ.space → (Fin n → ℂ) → Fin n → ℂ)
    (add : ∀ e x v w, u e x (v + w) = u e x v + u e x w)
    (smul : ∀ e x a v, u e x (a • v) =
      signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) a • u e x v)
    (mul : ∀ e e' x v, u (e * e') x v = u e (τ.act (τ.extension.ext.rightHom e') x) (u e' x v))
    (inl : ∀ z x v, u (τ.extension.ext.inl z) x v = (z : ℂ) • v)
    (lift : ∀ k x v, u (τ.lift k) x v = (τ.scalar k x : ℂ) • v)
    (continuous : ∀ e, Continuous fun p : τ.space × (Fin n → ℂ) => u e p.1 p.2) :
    TwistedBundle τ where
  bundle := ComplexVectorBundle.trivial n
  op e x _ _ := { toFun := u e x, map_add' := add e x, map_smul' := smul e x }
  op_mul e e' x _ _ h _ _ v := by subst h; exact mul e e' x v
  op_inl z x _ v := inl z x v
  op_lift k x _ v := lift k x v
  continuous_op e :=
    have hi := product_isInducing τ.space n
    hi.continuous_iff.2 (((τ.act _).continuous.comp (continuous_fst.comp hi.continuous)).prodMk
      ((continuous e).comp hi.continuous))

/-! ### Real bundles -/

/-- The action of the two signs on a Real space. -/
def realAct (X : RealSpace) (g : ℤˣ) : C(X.carrier, X.carrier) :=
  if g = 1 then ContinuousMap.id _ else X.conj

theorem realAct_mul (X : RealSpace) (g h : ℤˣ) (x : X.carrier) :
    realAct X (g * h) x = realAct X g (realAct X h x) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    simp [realAct, X.conj_conj]

/-- The twisting whose bundles are Real bundles: the sign group acting antilinearly through the
involution. -/
abbrev realTwist (X : RealSpace) : EquivariantTwist :=
  splitTwist X.carrier (MonoidHom.id ℤˣ) 1 (realAct X) (fun x => by simp [realAct]) (realAct_mul X)

/-- The action of a sign on a Real bundle. -/
def realOp {X : RealSpace} (ξ : RealBundle X) (g : ℤˣ) {x y : X.carrier}
    (h : y = realAct X g x) : ξ.bundle.E x →+ ξ.bundle.E y :=
  if hg : g = 1 then
    AddMonoidHom.mk' (fun v => (show x = y by simp [h, hg, realAct]) ▸ v) fun v w => by
      subst hg
      obtain rfl : y = x := by simpa [realAct] using h
      rfl
  else
    (ξ.conjMap (show y = X.conj x by simp [h, realAct, hg])).toAddMonoidHom

theorem realOp_one {X : RealSpace} (ξ : RealBundle X) {x : X.carrier} (h : x = realAct X 1 x)
    (v : ξ.bundle.E x) : realOp ξ 1 h v = v := by
  simp [realOp]

theorem realOp_neg_one {X : RealSpace} (ξ : RealBundle X) {x y : X.carrier}
    (h : y = realAct X (-1) x) (v : ξ.bundle.E x) :
    realOp ξ (-1) h v = ξ.conjMap (show y = X.conj x by simpa [realAct] using h) v := by
  simp [realOp]

theorem realOp_smul {X : RealSpace} (ξ : RealBundle X) (g : ℤˣ) {x y : X.carrier}
    (h : y = realAct X g x) (a : ℂ) (v : ξ.bundle.E x) :
    realOp ξ g h (a • v) = signConj g a • realOp ξ g h v := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · obtain rfl : y = x := by simpa [realAct] using h
    simp [realOp_one, signConj]
  · simp [realOp_neg_one, signConj, LinearMap.map_smulₛₗ]

theorem realOp_mul {X : RealSpace} (ξ : RealBundle X) (g k : ℤˣ) {x y z : X.carrier}
    (h : y = realAct X k x) (h' : z = realAct X g y) (h'' : z = realAct X (g * k) x)
    (v : ξ.bundle.E x) : realOp ξ (g * k) h'' v = realOp ξ g h' (realOp ξ k h v) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · obtain rfl : z = y := by simpa [realAct] using h'
    simp only [one_mul] at h'' ⊢
    rw [realOp_one]
  · rcases Int.units_eq_one_or k with rfl | rfl
    · obtain rfl : y = x := by simpa [realAct] using h
      simp only [mul_one] at h'' ⊢
      rw [realOp_one]
    · obtain rfl : z = x := by simpa [realAct, X.conj_conj] using h''
      simp only [neg_one_mul, neg_neg] at h'' ⊢
      rw [realOp_one, realOp_neg_one, realOp_neg_one, ξ.conjMap_conjMap]

theorem continuous_smul_total {B : Type} [TopologicalSpace B] (α : ComplexVectorBundle B) (a : ℂ) :
    Continuous fun p : TotalSpace ℂ α.E => (⟨p.proj, a • p.snd⟩ : TotalSpace ℂ α.E) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, -, c, c'⟩ := α.locallyTrivial p.proj
  refine ContinuousOn.continuousAt ?_ ((hU.preimage α.continuous_proj).mem_nhds hx)
  refine (c'.comp (c.fst.prodMk (c.snd.const_smul a)) fun q hq => ⟨hq, trivial⟩).congr
    fun q hq => ?_
  simp [map_smul, h₁ _ hq]

theorem realOp_total {X : RealSpace} (ξ : RealBundle X) {x y y' : X.carrier}
    (h : y = X.conj x) (h' : y' = X.conj x) (v : ξ.bundle.E x) :
    (⟨y, ξ.conjMap h v⟩ : TotalSpace ℂ ξ.bundle.E) = ⟨y', ξ.conjMap h' v⟩ := by
  subst h h'
  rfl

theorem continuous_realOp {X : RealSpace} (ξ : RealBundle X) (g : ℤˣ) :
    Continuous fun p : TotalSpace ℂ ξ.bundle.E =>
      (⟨realAct X g p.proj, realOp ξ g rfl p.snd⟩ : TotalSpace ℂ ξ.bundle.E) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · refine continuous_id.congr fun p => ?_
    have key : ∀ (y : X.carrier) (h : y = realAct X 1 p.proj),
        (⟨y, realOp ξ 1 h p.snd⟩ : TotalSpace ℂ ξ.bundle.E) = p := fun y h => by
      obtain rfl : y = p.proj := by simpa [realAct] using h
      rw [realOp_one]
    exact (key _ rfl).symm
  · refine ξ.continuous_conjMap.congr fun p => ?_
    rw [realOp_neg_one]
    exact realOp_total ξ _ _ _

/-- The split extension that goes with Real bundles. -/
abbrev RealExt : Type := Circle ⋊[signAut (MonoidHom.id ℤˣ)] ℤˣ

/-- The action of the split extension on a Real bundle. -/
def realExtOp {X : RealSpace} (ξ : RealBundle X) (e : RealExt) {x y : X.carrier}
    (h : y = realAct X e.right x) : ξ.bundle.E x →+ ξ.bundle.E y :=
  AddMonoidHom.mk' (fun v => ((e.left : Circle) : ℂ) • realOp ξ e.right h v) fun v w => by
    rw [map_add, smul_add]

theorem realExtOp_smul {X : RealSpace} (ξ : RealBundle X) (e : RealExt) {x y : X.carrier}
    (h : y = realAct X e.right x) (a : ℂ) (v : ξ.bundle.E x) :
    realExtOp ξ e h (a • v) = signConj e.right a • realExtOp ξ e h v := by
  simp only [realExtOp, AddMonoidHom.mk'_apply, realOp_smul]
  rw [smul_comm]

theorem realExtOp_mul {X : RealSpace} (ξ : RealBundle X) (e e' : RealExt) {x y z : X.carrier}
    (h : y = realAct X e'.right x) (h' : z = realAct X e.right y)
    (h'' : z = realAct X (e * e').right x) (v : ξ.bundle.E x) :
    realExtOp ξ (e * e') h'' v = realExtOp ξ e h' (realExtOp ξ e' h v) := by
  simp only [realExtOp, AddMonoidHom.mk'_apply, realOp_smul]
  rw [smul_smul, ← realOp_mul ξ e.right e'.right h h' h'']
  refine congrArg₂ (· • ·) ?_ rfl
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    simp [hg, signAut, signConj, signAct, ← Circle.coe_inv_eq_conj]

theorem realExtOp_inl {X : RealSpace} (ξ : RealBundle X) (z : Circle) {x : X.carrier}
    (h : x = realAct X (SemidirectProduct.inl z : RealExt).right x) (v : ξ.bundle.E x) :
    realExtOp ξ (SemidirectProduct.inl z) h v = (z : ℂ) • v := by
  show (z : ℂ) • realOp ξ 1 h v = (z : ℂ) • v
  exact congrArg _ (realOp_one ξ h v)

theorem realExtOp_inr {X : RealSpace} (ξ : RealBundle X) {x y : X.carrier}
    (h : y = realAct X (SemidirectProduct.inr (-1 : ℤˣ) : RealExt).right x) (v : ξ.bundle.E x) :
    realExtOp ξ (SemidirectProduct.inr (-1 : ℤˣ)) h v =
      ξ.conjMap (show y = X.conj x by simpa [realAct] using h) v := by
  refine (one_smul ℂ _).trans ?_
  exact realOp_neg_one ξ h v

/-- A Real bundle as a twisted bundle. -/
def ofReal {X : RealSpace} (ξ : RealBundle X) : TwistedBundle (realTwist X) where
  bundle := ξ.bundle
  op e {x y} h :=
    { toFun := realExtOp ξ e h
      map_add' := map_add (realExtOp ξ e h)
      map_smul' := realExtOp_smul ξ e h }
  op_mul e e' {x y z} h h' h'' v := realExtOp_mul ξ e e' h h' h'' v
  op_inl z {x} h v := realExtOp_inl ξ z h v
  op_lift _ {x} h v := realExtOp_inl ξ 1 h v
  continuous_op e := by
    refine (continuous_smul_total ξ.bundle ((e : RealExt).left : ℂ)).comp
      (f := fun p : TotalSpace ℂ ξ.bundle.E =>
        (⟨realAct X (e : RealExt).right p.proj, realOp ξ (e : RealExt).right rfl p.snd⟩ :
          TotalSpace ℂ ξ.bundle.E)) ?_
    exact continuous_realOp ξ _

theorem op_total {τ : EquivariantTwist} (E : TwistedBundle τ) (e : τ.extension.carrier)
    {x y y' : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x)
    (h' : y' = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    (⟨y, E.op e h v⟩ : TotalSpace ℂ E.bundle.E) = ⟨y', E.op e h' v⟩ := by
  subst h h'
  rfl

/-- Time reversal as an element of the split extension. -/
abbrev realReversal : RealExt := SemidirectProduct.inr (-1 : ℤˣ)

theorem realReversal_target {X : RealSpace} {x y : X.carrier} (h : y = X.conj x) :
    y = (realTwist X).act ((realTwist X).extension.ext.rightHom realReversal) x := by
  show y = realAct X (-1) x
  simpa [realAct] using h

theorem realReversal_smul {X : RealSpace} (E : TwistedBundle (realTwist X)) {x y : X.carrier}
    (h : y = X.conj x) (a : ℂ) (v : E.bundle.E x) :
    E.op realReversal (realReversal_target h) (a • v) =
      starRingEnd ℂ a • E.op realReversal (realReversal_target h) v := by
  refine (LinearMap.map_smulₛₗ (E.op _ _) a v).trans ?_
  show signConj (-1) a • _ = _
  simp [signConj]

theorem realReversal_sq {X : RealSpace} (E : TwistedBundle (realTwist X)) {x y : X.carrier}
    (h : y = X.conj x) (h' : x = X.conj y) (v : E.bundle.E x) :
    E.op realReversal (realReversal_target h') (E.op realReversal (realReversal_target h) v) =
      v := by
  have hx : x = (realTwist X).act ((realTwist X).extension.ext.rightHom
      (realReversal * realReversal)) x := by
    show x = realAct X (-1 * -1) x
    simp [realAct]
  refine (E.op_mul _ _ _ _ hx v).symm.trans ?_
  have h₁ : realReversal * realReversal = SemidirectProduct.inl 1 := by
    rw [← map_mul, Int.units_mul_self, map_one, map_one]
  have key : ∀ (e : (realTwist X).extension.carrier) (he : e = (realTwist X).extension.ext.inl 1)
      (hx : x = (realTwist X).act ((realTwist X).extension.ext.rightHom e) x), E.op e hx v = v := by
    rintro _ rfl hx
    rw [E.op_inl]
    exact one_smul ℂ v
  exact key _ h₁ hx

/-- The conjugation of a twisted bundle of the Real twisting. -/
def toReal {X : RealSpace} (E : TwistedBundle (realTwist X)) : RealBundle X where
  bundle := E.bundle
  conjMap h :=
    { toFun := E.op realReversal (realReversal_target h)
      map_add' := map_add _
      map_smul' := realReversal_smul E h }
  conjMap_conjMap := realReversal_sq E
  continuous_conjMap := (E.continuous_op realReversal).congr fun _ => op_total E _ _ _ _

/-! ### Operators on the fibres -/

section Operators

variable {τ : EquivariantTwist}

/-- The endomorphisms of the fibre of a twisted bundle over a point. -/
abbrev FibreEnd (E : TwistedBundle τ) (x : τ.space) : Type := E.bundle.E x →ₗ[ℂ] E.bundle.E x

/-- The endomorphism `a` is the action of the element `e` on the fibre over a point that it
fixes. -/
def IsActionOf (E : TwistedBundle τ) {e : τ.extension.carrier} {x : τ.space}
    (h : x = τ.act (τ.extension.ext.rightHom e) x) (a : FibreEnd E x) : Prop :=
  ∀ v, a v = E.op e h v

/-- The maps `q` of the fibres are continuous on the total space. -/
def IsContinuous (E : TwistedBundle τ) (q : ∀ x, E.bundle.E x → E.bundle.E x) : Prop :=
  Continuous fun p : TotalSpace ℂ E.bundle.E =>
    (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ E.bundle.E)

/-- The maps `q` of the fibres exchange the even and the odd parts. -/
def IsOddMap (P : GradedTwistedBundle τ (.trivial τ))
    (q : ∀ x, P.toTwistedBundle.bundle.E x → P.toTwistedBundle.bundle.E x) : Prop :=
  ∀ x v, q x (P.grading.toFun x v) = -P.grading.toFun x (q x v)

/-- Each element of the group commutes with the maps `q` of the fibres up to its sign `s`. -/
def MeetsAction (E : TwistedBundle τ) (s : τ.sym →* ℤˣ)
    (q : ∀ x, E.bundle.E x → E.bundle.E x) : Prop :=
  ∀ (e : τ.extension.carrier) {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x)
    (v : E.bundle.E x), E.op e h (q x v) =
      ((s (τ.extension.ext.rightHom e) : ℤ) : ℂ) • q y (E.op e h v)

end Operators

/-! ### Traces at a point -/

section Traces

variable {τ : EquivariantTwist}

theorem inv_act_act (g : τ.sym) (x : τ.space) : τ.act g⁻¹ (τ.act g x) = x := by
  rw [← τ.act_mul, inv_mul_cancel, τ.act_one]

theorem op_inv_op (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x)
    (h' : x = τ.act (τ.extension.ext.rightHom e⁻¹) y) (v : E.bundle.E x) :
    E.op e⁻¹ h' (E.op e h v) = v := by
  have h'' : x = τ.act (τ.extension.ext.rightHom (e⁻¹ * e)) x := by
    rw [inv_mul_cancel, map_one, τ.act_one]
  have key : ∀ (g : τ.extension.carrier) (hg : g = τ.extension.ext.inl 1)
      (hx : x = τ.act (τ.extension.ext.rightHom g) x), E.op g hx v = v := by
    rintro _ rfl hx
    rw [E.op_inl]
    exact one_smul ℂ v
  exact (E.op_mul e⁻¹ e h h' h'' v).symm.trans
    (key _ (by rw [inv_mul_cancel, map_one]) h'')

theorem fibre_finite (E : TwistedBundle τ) (x : τ.space) : FiniteDimensional ℂ (E.bundle.E x) := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, -, hx, h₁, -, -, -⟩ := E.bundle.locallyTrivial x
  exact FiniteDimensional.of_injective (φ x)
    (Function.LeftInverse.injective (fun v => h₁ x hx v))

theorem trace_sum {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂]
    (f : V ≃ₗ[ℂ] V₁ × V₂) (a : V →ₗ[ℂ] V) (b : V₁ →ₗ[ℂ] V₁) (c : V₂ →ₗ[ℂ] V₂)
    (h : ∀ v, f (a v) = (b (f v).1, c (f v).2)) :
    LinearMap.trace ℂ V a = LinearMap.trace ℂ V₁ b + LinearMap.trace ℂ V₂ c := by
  have h₁ : f.conj a = LinearMap.prodMap b c := LinearMap.ext fun w => by
    rw [LinearEquiv.conj_apply_apply, h, f.apply_symm_apply]
    rfl
  rw [← LinearMap.trace_conj' a f, h₁, LinearMap.trace_prodMap']

theorem trace_involution_integer {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : V →ₗ[ℂ] V) (h : ∀ v, η (η v) = v) :
    ∃ n : ℤ, LinearMap.trace ℂ V η = (n : ℂ) := by
  let p : V →ₗ[ℂ] V := (2⁻¹ : ℂ) • (LinearMap.id + η)
  have hp : IsIdempotentElem p := LinearMap.ext fun v => by
    simp only [p, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, h]
    module
  have h₁ := ((LinearMap.isProj_range_iff_isIdempotentElem p).2 hp).trace
  have h₂ : η = (2 : ℂ) • p - LinearMap.id := by
    simp [p, smul_smul]
  refine ⟨2 * Module.finrank ℂ (LinearMap.range p) - Module.finrank ℂ V, ?_⟩
  rw [h₂, map_sub, map_smul, h₁, LinearMap.trace_id]
  simp

theorem continuous_trace_path (E : TwistedBundle τ) (x : τ.space)
    (a : unitInterval → E.Gradation)
    (ha : Continuous fun p : unitInterval × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) :
    Continuous fun t => LinearMap.trace ℂ _ ((a t).toFun x) := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := E.bundle.locallyTrivial x
  let e : E.bundle.E x ≃ₗ[ℂ] F :=
    { φ x with invFun := ψ x, left_inv := h₁ x hx, right_inv := h₂ x hx }
  let b := Module.finBasis ℂ F
  have key : ∀ t, LinearMap.trace ℂ _ ((a t).toFun x) =
      ∑ i, b.repr (φ x ((a t).toFun x (ψ x (b i)))) i := fun t => by
    rw [← LinearMap.trace_conj' ((a t).toFun x) e, LinearMap.trace_eq_matrix_trace ℂ b,
      Matrix.trace]
    simp [LinearMap.toMatrix_apply, e, LinearEquiv.conj_apply_apply]
  refine (continuous_finsetSum Finset.univ fun i _ => ?_).congr fun t => (key t).symm
  refine (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
    (g := b.coord i) (f := fun t => φ x ((a t).toFun x (ψ x (b i)))) ?_
  exact (c.comp_continuous
    (ha.comp (continuous_id.prodMk continuous_const) (f := fun t =>
      ((t, ⟨x, ψ x (b i)⟩) : unitInterval × TotalSpace ℂ E.bundle.E))) fun _ => hx).snd

theorem trace_path_constant (E : TwistedBundle τ) (x : τ.space)
    (a : unitInterval → E.Gradation)
    (ha : Continuous fun p : unitInterval × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) :
    LinearMap.trace ℂ _ ((a 0).toFun x) = LinearMap.trace ℂ _ ((a 1).toFun x) := by
  have := fibre_finite E x
  choose n hn using fun t => trace_involution_integer _ ((a t).toFun_toFun x)
  have hc : Continuous fun t => (n t : ℂ) :=
    (continuous_trace_path E x a ha).congr hn
  have hn' : Continuous n :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
      ((Complex.continuous_re.comp hc).congr fun t => by simp)
  rw [hn, hn, PreconnectedSpace.constant inferInstance hn' (x := 0) (y := 1)]

theorem trace_sub_isDirectSum (x : τ.space) (P Q R : GradationTriple τ) (h : P.IsDirectSum Q R) :
    LinearMap.trace ℂ _ (P.first.toFun x) - LinearMap.trace ℂ _ (P.second.toFun x) =
      LinearMap.trace ℂ _ (Q.first.toFun x) - LinearMap.trace ℂ _ (Q.second.toFun x) +
        (LinearMap.trace ℂ _ (R.first.toFun x) - LinearMap.trace ℂ _ (R.second.toFun x)) := by
  obtain ⟨f, -, h, h'⟩ := h
  have := fibre_finite Q.toTwistedBundle x
  have := fibre_finite R.toTwistedBundle x
  rw [trace_sum (f x) _ _ _ (h x), trace_sum (f x) _ _ _ (h' x)]
  ring

theorem trace_sub_homotopic (x : τ.space) (P : GradationTriple τ) (h : P.Homotopic) :
    LinearMap.trace ℂ _ (P.first.toFun x) - LinearMap.trace ℂ _ (P.second.toFun x) = 0 := by
  obtain ⟨a, ha, h₀, h₁⟩ := h
  rw [← h₀, ← h₁, trace_path_constant _ x a ha, sub_self]

/-- The difference of the traces of the two gradations at a point. -/
def KaroubiK.traceAt (x : τ.space) : KaroubiK τ →+ ℂ :=
  KTheory.KaroubiK.liftHom
    (fun P => LinearMap.trace ℂ _ (P.first.toFun x) - LinearMap.trace ℂ _ (P.second.toFun x))
    (trace_sub_isDirectSum x) (trace_sub_homotopic x)

/-- The action of an element that fixes the point and is linear, as a linear equivalence. -/
theorem exists_opEquiv (E : TwistedBundle τ) (e : τ.extension.carrier) {x : τ.space}
    (h : x = τ.act (τ.extension.ext.rightHom e) x)
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = 1) :
    ∃ f : E.bundle.E x ≃ₗ[ℂ] E.bundle.E x, ∀ v, f v = E.op e h v := by
  have h' : x = τ.act (τ.extension.ext.rightHom e⁻¹) x := by
    rw [map_inv]; exact ((congrArg _ h).trans (inv_act_act _ x)).symm
  let f : E.bundle.E x →ₗ[ℂ] E.bundle.E x :=
    { toFun := E.op e h
      map_add' := map_add (E.op e h)
      map_smul' := fun a v => by
        rw [LinearMap.map_smulₛₗ]
        simp [signConj, hφ] }
  have hf : Function.Injective f := fun v w hvw => by
    rw [← op_inv_op E e h h' v, ← op_inv_op E e h h' w]
    exact congrArg (E.op e⁻¹ h') hvw
  have := fibre_finite E x
  exact ⟨LinearEquiv.ofInjectiveEndo f hf, fun v => rfl⟩

theorem signConj_signConj (s t : ℤˣ) (a : ℂ) : signConj s (signConj t a) = signConj (s * t) a := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [signConj]

/-- Semilinear bijections carry traces to their conjugates. -/
theorem trace_semilinear {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] {s : ℤˣ} (f : V →ₛₗ[signConj s] W)
    (hf : Function.Bijective f) (T : V →ₗ[ℂ] V) (T' : W →ₗ[ℂ] W) (h : ∀ v, T' (f v) = f (T v)) :
    LinearMap.trace ℂ W T' = signConj s (LinearMap.trace ℂ V T) := by
  have hs : ∀ a, signConj s (signConj s a) = a := fun a => by
    rw [signConj_signConj, Int.units_mul_self]
    rfl
  let b := Module.finBasis ℂ V
  let e := Equiv.ofBijective f hf
  have he : ∀ v, f (e.symm v) = v := e.apply_symm_apply
  let c : Module.Basis (Fin (Module.finrank ℂ V)) ℂ W := .ofEquivFun
    { toFun := fun w i => signConj s (b.repr (e.symm w) i)
      invFun := fun z => ∑ i, z i • f (b i)
      map_add' := fun v w => funext fun i => by
        have : e.symm (v + w) = e.symm v + e.symm w := hf.1 (by rw [map_add f, he, he, he])
        simp [this]
      map_smul' := fun a w => funext fun i => by
        have : e.symm (a • w) = signConj s a • e.symm w := hf.1 (by
          rw [LinearMap.map_smulₛₗ, he, he, hs])
        simp [this, hs]
      left_inv := fun w => by
        conv_rhs => rw [← he w, ← b.sum_repr (e.symm w), map_sum]
        exact Finset.sum_congr rfl fun i _ => (LinearMap.map_smulₛₗ f _ _).symm
      right_inv := fun z => funext fun i => by
        have : e.symm (∑ i, z i • f (b i)) = ∑ i, signConj s (z i) • b i := hf.1 (by
          simp [he, map_sum, LinearMap.map_smulₛₗ, hs])
        simp [this, hs, Finsupp.single_apply] }
  have hc : ∀ i, c i = f (b i) := fun i => by
    simp [c, Pi.single_apply]
  have hr : ∀ v i, c.repr (f v) i = signConj s (b.repr v i) := fun v i => by
    have : e.symm (f v) = v := e.symm_apply_apply v
    show signConj s (b.repr (e.symm (f v)) i) = _
    rw [this]
  rw [LinearMap.trace_eq_matrix_trace ℂ c, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp [LinearMap.toMatrix_apply, hc, h, hr]

/-- An element of the extended group carries endomorphisms of one fibre to endomorphisms of the
other with the same or the conjugate trace. -/
theorem op_trace (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (T : E.bundle.E x →ₗ[ℂ] E.bundle.E x)
    (T' : E.bundle.E y →ₗ[ℂ] E.bundle.E y) (hT : ∀ v, T' (E.op e h v) = E.op e h (T v)) :
    LinearMap.trace ℂ _ T' =
      signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) (LinearMap.trace ℂ _ T) := by
  have := fibre_finite E x
  have h' : x = τ.act (τ.extension.ext.rightHom e⁻¹) y := by rw [h, map_inv, inv_act_act]
  have h'' : y = τ.act (τ.extension.ext.rightHom e⁻¹⁻¹) x := by rw [inv_inv, h]
  refine trace_semilinear (E.op e h) ⟨fun v w hvw => ?_, fun w => ⟨E.op e⁻¹ h' w, ?_⟩⟩ _ _ hT
  · rw [← op_inv_op E e h h' v, hvw, op_inv_op]
  · have key : ∀ e', e' = e → ∀ (k : y = τ.act (τ.extension.ext.rightHom e') x) v,
        E.op e' k v = E.op e h v := by
      rintro _ rfl k v
      rfl
    exact (key _ (inv_inv e) h'' _).symm.trans (op_inv_op _ e⁻¹ h' h'' w)

/-- The trace of a continuous family of endomorphisms of a vector bundle over an open set is
continuous. -/
theorem continuous_trace {X : Type} [TopologicalSpace X] (ξ : ComplexVectorBundle X) (D : Set X)
    (T : ∀ x : D, ξ.E x →ₗ[ℂ] ξ.E x)
    (hT : Continuous fun p : {p : TotalSpace ℂ ξ.E // p.proj ∈ D} =>
      (⟨p.1.proj, T ⟨p.1.proj, p.2⟩ p.1.snd⟩ : TotalSpace ℂ ξ.E)) :
    Continuous fun x => LinearMap.trace ℂ _ (T x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := ξ.locallyTrivial x
  let b := Module.finBasis ℂ F
  have key : ∀ y : D, (y : X) ∈ U → LinearMap.trace ℂ _ (T y) =
      ∑ i, b.coord i (φ y (T y (ψ y (b i)))) := fun y hy => by
    let e : ξ.E y ≃ₗ[ℂ] F :=
      { φ y with invFun := ψ y, left_inv := h₁ y hy, right_inv := h₂ y hy }
    rw [← LinearMap.trace_conj' (T y) e, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp [LinearMap.toMatrix_apply, e, LinearEquiv.conj_apply_apply]
  refine ContinuousOn.continuousAt (s := Subtype.val ⁻¹' U) (ContinuousOn.congr ?_ key)
    ((hU.preimage continuous_subtype_val).mem_nhds hx)
  refine continuousOn_finsetSum _ fun i _ => ?_
  refine (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp_continuousOn
    (f := fun y : D => φ y (T y (ψ y (b i)))) ?_
  have h₃ : ContinuousOn (fun y : D => (⟨y, ψ y (b i)⟩ : TotalSpace ℂ ξ.E)) (Subtype.val ⁻¹' U) :=
    c'.comp (continuous_subtype_val.continuousOn.prodMk continuousOn_const) fun y hy =>
      ⟨hy, trivial⟩
  have h₄ : ContinuousOn (fun y : D =>
      (⟨⟨y, ψ y (b i)⟩, y.2⟩ : {p : TotalSpace ℂ ξ.E // p.proj ∈ D})) (Subtype.val ⁻¹' U) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuousOn_iff_continuous_domRestrict.1 h₃).subtype_mk _)
  exact continuous_snd.comp_continuousOn (c.comp (hT.comp_continuousOn h₄) fun y hy => hy)

end Traces

end KTheory.TwistedSanity

end
