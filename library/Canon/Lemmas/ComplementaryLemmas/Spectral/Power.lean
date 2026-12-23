import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyModule
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Powers of a ring space

For an `E∞` ring space `A` and a set `S` the functions from `S` to `A`, with the pointwise
operations, form a ring space `Aˢ` under `A`. Its ring `π₀` and its homotopy groups are the powers
of those of `A`, so if `S` is finite, the map from `A` to `Aˢ` is flat.

## Main definitions and results

* `ComplementaryLemmas.Spectral.power A S`: the power `Aˢ`.
* `ComplementaryLemmas.Spectral.powerFunctor A`: the powers as a contravariant functor from sets to ring
  spaces under `A`.
* `ComplementaryLemmas.Spectral.powerPi0Ring`, `ComplementaryLemmas.Spectral.powerHomotopyModule`: the ring `π₀`
  of a power and its homotopy groups, as modules over this ring.
* `ComplementaryLemmas.Spectral.isFlat_diagonal`: the map from `A` to a finite power is flat.
-/

universe u

open CategoryTheory TensorProduct
open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.Spectral

/-- The pointwise action of an operad on the functions to an algebra. -/
def powerAlgebra {C : Operad.{u}} {X : Type u} [TopologicalSpace X] (θ : C.UnbasedAlgebra X)
    (S : Type u) : C.UnbasedAlgebra (S → X) where
  base := fun _ => θ.base
  toAlgebra :=
    { act := fun c y s => θ.act c fun i => y i s
      continuous_act := fun n => continuous_pi fun s => (θ.continuous_act n).comp
        (continuous_fst.prodMk (continuous_pi fun i =>
          (continuous_apply s).comp ((continuous_apply i).comp continuous_snd)))
      act_zero := funext fun _ =>
        (congrArg (θ.act default) (Subsingleton.elim _ _)).trans θ.act_zero
      act_one := fun _ => funext fun _ => θ.act_one _
      act_comp := fun js c d y => funext fun s => θ.act_comp js c d fun i => y i s
      act_relabel := fun e c y => funext fun s => θ.act_relabel e c fun i => y i s }

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- The power `Aˢ` of a ring space: the functions from `S` to `A` with the pointwise operations. -/
def power (S : Type u) : EInfinityRingSpace P where
  carrier := S → A.carrier
  addAct := powerAlgebra A.addAct S
  mulAct := powerAlgebra A.mulAct S
  act_distrib := fun i g c x y => funext fun s => by
    have h : ∀ v : S → A.carrier, (fun l => Function.update x i v l s) =
        Function.update (fun l => x l s) i (v s) := fun v => by
      funext l
      by_cases hl : l = i
      · subst hl
        simp
      · simp [Function.update_of_ne hl]
    change A.mulAct.act g (fun l => Function.update x i ((powerAlgebra A.addAct S).act c y) l s) =
      A.addAct.act (P.distrib i g c) fun l => A.mulAct.act g fun m => Function.update x i (y l) m s
    simp only [h]
    exact A.act_distrib i g c _ _

variable {S T : Type u}

/-- A map of sets induces a map of powers in the opposite direction. -/
def powerMap (f : S → T) : EInfinityRingSpace.Hom (power A T) (power A S) where
  toContinuousMap := ⟨fun x s => x (f s), continuous_pi fun s => continuous_apply (f s)⟩
  isHom_add := fun _ _ => rfl
  isHom_mul := fun _ _ => rfl

variable (S) in
/-- The map from a ring space to its power that sends an element to the constant function. -/
def diagonal : EInfinityRingSpace.Hom A (power A S) where
  toContinuousMap := ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩
  isHom_add := fun _ _ => rfl
  isHom_mul := fun _ _ => rfl

/-- The powers of a ring space `A`, as a functor from sets to ring spaces under `A`. -/
def powerFunctor : (Type u)ᵒᵖ ⥤ Under A where
  obj S := Under.mk (Y := power A S.unop) (diagonal A S.unop)
  map f := Under.homMk (powerMap A f.unop) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### The path components of a power -/

section Components

variable {X : Type u} [TopologicalSpace X]

/-- The path components of a power are the families of path components. -/
noncomputable def zerothHomotopyPowerEquiv : ZerothHomotopy (S → X) ≃ (S → ZerothHomotopy X) where
  toFun := ZerothHomotopy.lift (fun x s => ZerothHomotopy.mk (x s)) fun _ _ γ =>
    funext fun s => ZerothHomotopy.sound (γ.map (continuous_apply s))
  invFun x := ZerothHomotopy.mk fun s => (ZerothHomotopy.mk_surjective (x s)).choose
  left_inv x := by
    induction x with | mk x => ?_
    have h : ∀ s, Joined ((ZerothHomotopy.mk_surjective (ZerothHomotopy.mk (x s))).choose) (x s) :=
      fun s => Quotient.exact (ZerothHomotopy.mk_surjective (ZerothHomotopy.mk (x s))).choose_spec
    exact ZerothHomotopy.sound (Path.pi fun s => (h s).somePath)
  right_inv x := funext fun s => (ZerothHomotopy.mk_surjective (x s)).choose_spec

end Components

variable {A}

/-- The values at a point of a pair of functions. -/
theorem vecPair_apply {X : Type u} (a b : S → X) (s : S) :
    (fun i => ![a, b] i s) = ![a s, b s] := by
  funext i
  fin_cases i <;> rfl

/-- The binary operations on the path components of a power are pointwise. -/
theorem zerothHomotopyPowerEquiv_pi0Op {C : Operad.{u}} (θ : C.UnbasedAlgebra A.carrier)
    (c : C.ops 2) (a b : ZerothHomotopy (power A S).carrier) :
    zerothHomotopyPowerEquiv ((power A S).pi0Op (powerAlgebra θ S) c a b) =
      fun s => A.pi0Op θ c (zerothHomotopyPowerEquiv a s) (zerothHomotopyPowerEquiv b s) := by
  induction a with | mk a => ?_
  induction b with | mk b => ?_
  exact funext fun s => congrArg (fun x => ZerothHomotopy.mk (θ.act c x)) (vecPair_apply a b s)

variable (S) in
/-- The ring `π₀` of a power is the power of the ring `π₀`. -/
noncomputable def powerPi0Ring (R : A.Pi0Ring) : (power A S).Pi0Ring :=
  let e : (S → R.ring) ≃ ZerothHomotopy (power A S).carrier :=
    (Equiv.piCongrRight fun _ => R.equiv).trans zerothHomotopyPowerEquiv.symm
  have he : ∀ x s, zerothHomotopyPowerEquiv (e x) s = R.equiv (x s) := fun _ s =>
    congrFun (zerothHomotopyPowerEquiv.apply_symm_apply _) s
  { ring := CommRingCat.of (S → R.ring)
    equiv := e
    map_add := fun x y => zerothHomotopyPowerEquiv.injective <|
      Eq.trans (funext fun s => ((he (x + y) s).trans (R.map_add (x s) (y s))).trans
          (congrArg₂ A.pi0Add (he x s) (he y s)).symm)
        (zerothHomotopyPowerEquiv_pi0Op A.addAct _ _ _).symm
    map_mul := fun x y => zerothHomotopyPowerEquiv.injective <|
      Eq.trans (funext fun s => ((he (x * y) s).trans (R.map_mul (x s) (y s))).trans
          (congrArg₂ A.pi0Mul (he x s) (he y s)).symm)
        (zerothHomotopyPowerEquiv_pi0Op A.mulAct _ _ _).symm }

/-! ### The homotopy groups of a power -/

section HomotopyGroups

open GenLoop

/-- The zero of a power is the constant function. -/
theorem power_zero_apply (s : S) : (power A S).zero s = A.zero :=
  congrArg (A.addAct.act default) (Subsingleton.elim _ _)

variable {N : Type*}

/-- A component of a loop in a power. -/
def componentLoop (γ : Ω^ N (power A S).carrier (power A S).zero) (s : S) :
    Ω^ N A.carrier A.zero :=
  ⟨⟨fun t => γ t s, (continuous_apply s).comp γ.1.continuous⟩,
    fun t ht => (congrFun (γ.2 t ht) s).trans (power_zero_apply s)⟩

/-- The loop in a power with given components. -/
def loopOfComponents (γ : S → Ω^ N A.carrier A.zero) :
    Ω^ N (power A S).carrier (power A S).zero :=
  ⟨⟨fun t s => γ s t, continuous_pi fun s => (γ s).1.continuous⟩,
    fun t ht => funext fun s => ((γ s).2 t ht).trans (power_zero_apply s).symm⟩

/-- Loops in a power with homotopic components are homotopic. -/
theorem homotopyClass_eq_of_components {γ γ' : Ω^ N (power A S).carrier (power A S).zero}
    (h : ∀ s, homotopyClass (componentLoop γ s) = homotopyClass (componentLoop γ' s)) :
    homotopyClass γ = homotopyClass γ' := by
  have F := fun s => (homotopyClass_eq_iff.1 (h s)).some
  refine homotopyClass_eq_of_family ⟨fun x s => F s x, continuous_pi fun s => (F s).continuous⟩
    (fun t => funext fun s => (F s).apply_zero t) (fun t => funext fun s => (F s).apply_one t)
    fun r t ht => funext fun s => ?_
  exact ((F s).eq_fst r ht).trans (congrFun (γ.2 t ht) s)

/-- The homotopy groups of a power are the powers of the homotopy groups. -/
noncomputable def homotopyGroupPowerEquiv :
    HomotopyGroup N (power A S).carrier (power A S).zero ≃
      (S → HomotopyGroup N A.carrier A.zero) where
  toFun := Quotient.lift (fun γ s => homotopyClass (componentLoop γ s)) fun γ γ' ⟨F⟩ => funext
    fun s => homotopyClass_eq_of_family
      ⟨fun x => F x s, (continuous_apply s).comp F.continuous⟩
      (fun t => congrFun (F.apply_zero t) s) (fun t => congrFun (F.apply_one t) s)
      fun r t ht => (congrFun ((F.eq_fst r ht).trans (γ.2 t ht)) s).trans (power_zero_apply s)
  invFun x := homotopyClass (loopOfComponents fun s => (Quotient.exists_rep (x s)).choose)
  left_inv x := by
    induction x using Quotient.inductionOn with | h γ => ?_
    exact homotopyClass_eq_of_components fun s =>
      (Quotient.exists_rep (homotopyClass (componentLoop γ s))).choose_spec
  right_inv x := funext fun s => (Quotient.exists_rep (x s)).choose_spec

/-- The component of the class of a loop is the class of its component. -/
theorem homotopyGroupPowerEquiv_mk (γ : Ω^ N (power A S).carrier (power A S).zero) (s : S) :
    homotopyGroupPowerEquiv (homotopyClass γ) s = homotopyClass (componentLoop γ s) :=
  rfl

/-- The components of a product are the products of the components. -/
theorem homotopyGroupPowerEquiv_mul [DecidableEq N] [Nonempty N]
    (x y : HomotopyGroup N (power A S).carrier (power A S).zero) (s : S) :
    homotopyGroupPowerEquiv (x * y) s =
      homotopyGroupPowerEquiv x s * homotopyGroupPowerEquiv y s := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  induction x using Quotient.inductionOn with | h p => ?_
  induction y using Quotient.inductionOn with | h q => ?_
  change homotopyGroupPowerEquiv (homotopyClass p * homotopyClass q) s =
    homotopyClass (componentLoop p s) * homotopyClass (componentLoop q s)
  rw [← homotopyClass_transAt i, ← homotopyClass_transAt i, homotopyGroupPowerEquiv_mk]
  refine congrArg homotopyClass (GenLoop.ext _ _ fun t => ?_)
  change transAt i q p t s = _
  simp only [transAt, coe_copy]
  split_ifs <;> rfl

end HomotopyGroups

/-! ### The diagonal is flat -/

variable (S) in
/-- The homotopy groups of a power, as modules over the power of the ring `π₀`. -/
noncomputable def powerHomotopyModule {R : A.Pi0Ring} {n : ℕ} (M : A.HomotopyModule R n) :
    (power A S).HomotopyModule (powerPi0Ring S R) n :=
  let e : (S → M.mod) ≃ π_ (n + 1) (power A S).carrier (power A S).zero :=
    (Equiv.piCongrRight fun _ => M.equiv).trans homotopyGroupPowerEquiv.symm
  have he : ∀ x s, homotopyGroupPowerEquiv (e x) s = M.equiv (x s) := fun _ s =>
    congrFun (homotopyGroupPowerEquiv.apply_symm_apply _) s
  { mod := ModuleCat.of (S → R.ring) (S → M.mod)
    equiv := e
    map_add := fun x y => homotopyGroupPowerEquiv.injective <| funext fun s =>
      ((he (x + y) s).trans (M.map_add (x s) (y s))).trans
        ((homotopyGroupPowerEquiv_mul (e x) (e y) s).trans
          (congrArg₂ (· * ·) (he x s) (he y s))).symm
    map_smul := fun a c γ γ' h => homotopyGroupPowerEquiv.injective <| funext fun s => by
      refine (he _ s).trans ?_
      exact M.map_smul (a s) c (componentLoop γ s) (componentLoop γ' s) fun t =>
        (congrFun (h t) s).trans (congrArg (A.mulAct.act c) (vecPair_apply a (γ t) s)) }

variable (S) in
/-- The map from a ring space to a finite power is flat: its homotopy groups are the finite powers
of those of the ring space. -/
noncomputable def diagonalFlatStructure [Fintype S] [DecidableEq S] (R : A.Pi0Ring) :
    (diagonal A S).FlatStructure where
  R := R
  S := powerPi0Ring S R
  φ := CommRingCat.ofHom (RingHom.pi fun _ => RingHom.id R.ring)
  φ_mk _ := ((powerPi0Ring S R).equiv.eq_symm_apply).1 rfl
  flat := inferInstanceAs (Module.Flat R.ring (S → R.ring))
  M n := homotopyModule R n
  N n := powerHomotopyModule S (homotopyModule R n)
  tensorMap n :=
    (piScalarRight R.ring R.ring (homotopyModule R n).mod S).toLinearMap.toAddMonoidHom
  tensorMap_tmul n γ γ' s h := by
    refine (piScalarRightHom_tmul R.ring R.ring (homotopyModule R n).mod S _ _).trans
      (funext fun i => ?_)
    have hi : componentLoop γ' i = γ := GenLoop.ext _ _ fun t => congrFun (h t) i
    exact congrArg
      (fun c => s i • (homotopyModule R n).equiv.symm (GenLoop.homotopyClass c)) hi.symm
  bijective n := (piScalarRight R.ring R.ring (homotopyModule R n).mod S).bijective

/-- The map from a ring space to a finite power is flat. -/
theorem isFlat_diagonal [Finite S] (R : A.Pi0Ring) : (diagonal A S).IsFlat := by
  classical
  have := Fintype.ofFinite S
  exact ⟨diagonalFlatStructure S R⟩

end ComplementaryLemmas.Spectral
