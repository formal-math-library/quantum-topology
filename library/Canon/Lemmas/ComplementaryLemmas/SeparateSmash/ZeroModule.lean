import Canon.AlgebraicTopology.Spectrum.SModule.TorExt
import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.ModuleMaps
import Canon.Lemmas.CellRounds.Coproducts

/-!
# The zero module in the model of separate continuity

Equalizers of based spaces are subspaces. The module with one point is a cell module without cells,
and its smash products and function modules have one point, hence no homotopy.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree LSmashStructure.SAlgebra Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

/-- The equalizer of two maps of based spaces, with the subspace topology. -/
abbrev eqObj {X Y : Space} (f g : X ⟶ Y) : Space :=
  spc {x : car X // fn f x = fn g x} ⟨pt X, (fn_base f).trans (fn_base g).symm⟩

/-- The inclusion of the equalizer. -/
def eqFork {X Y : Space} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (homMk (M := eqObj f g) Subtype.val continuous_subtype_val rfl) (hom_ext fun x => x.2)

/-- The subspace is an equalizer. -/
def eqIsLimit {X Y : Space} (f g : X ⟶ Y) : IsLimit (eqFork f g) :=
  Fork.IsLimit.mk _
    (fun s => homMk (N := eqObj f g) (fun x => ⟨fn s.ι x, congrArg (fun k => fn k x) s.condition⟩)
      ((continuous_fn s.ι).subtype_mk _) (Subtype.ext (fn_base s.ι)))
    (fun _ => hom_ext fun _ => rfl)
    (fun _ _ hm => hom_ext fun x => Subtype.ext (congrArg (fun k => fn k x) hm))

/-- Two maps of based spaces have an equalizer. -/
instance hasLimit_parallelPair {X Y : Space} (f g : X ⟶ Y) : HasLimit (parallelPair f g) :=
  HasLimit.mk ⟨_, eqIsLimit f g⟩

/-- Based spaces have equalizers. -/
instance hasEqualizers : HasEqualizers Space := hasEqualizers_of_hasLimit_parallelPair Space

/-- A based space with one point has no homotopy, at any level. -/
theorem subsingleton_homotopyGroup (X : Space) [Subsingleton (car X)]
    (V : BasedSetModel.univR0) (N : Type) (x : X.A.obj.space V) :
    Subsingleton (HomotopyGroup N (X.A.obj.space V) x) := by
  obtain rfl : V = BasedSetModel.V0 := Subsingleton.elim _ _
  exact ⟨Quotient.ind₂ fun a b => congrArg _ (Subtype.ext (ContinuousMap.ext fun _ =>
    Subsingleton.elim (α := car X) _ _))⟩

instance (X : Space) [Subsingleton (car X)] (n : ℤ) (V : BasedSetModel.univR0)
    (h : 0 ≤ n + Module.finrank ℝ V.1) : Subsingleton (X.A.homotopyGroup n V h) :=
  subsingleton_homotopyGroup X V _ _

variable (A : Type) [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- The left module with one point. -/
def zeroMod : (alg A).Mod :=
  lmod (X := PUnit) (x₀ := PUnit.unit) (fun _ x => x) (fun _ => continuous_id) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl

/-- The right module with one point. -/
def zeroRightMod : (alg A).RightMod :=
  rmod (X := PUnit) (x₀ := PUnit.unit) (fun x _ => x) (fun _ => continuous_id) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl

/-- The module with one point is initial. -/
def isInitialZeroMod : IsInitial (zeroMod A) :=
  have h (M : (alg A).Mod) (f : zeroMod A ⟶ M) (x : Pt (zeroMod A)) :
      fn f.hom.hom x = pt M.obj.carrier := fn_base f.hom.hom
  IsInitial.ofUniqueHom
    (fun M => modHom (M := zeroMod A) (fun _ => pt M.obj.carrier) continuous_const rfl
      fun a _ => (actFn_pt M a).symm)
    fun M f => mod_hom_ext fun x => h M f x

variable {A} in
/-- If `0 ≠ 1` in `A`, then the identity of the module `A` does not factor through zero. -/
theorem comp_ne_id (h : (0 : A) ≠ 1) (a : separateSmash.selfRModule (alg A) ⟶ zeroMod A)
    (b : zeroMod A ⟶ separateSmash.selfRModule (alg A)) : a ≫ b ≠ 𝟙 _ := fun e =>
  h ((fn_base b.hom.hom).symm.trans (congrArg (fun k : separateSmash.selfRModule (alg A) ⟶
    separateSmash.selfRModule (alg A) => fn k.hom.hom (1 : A)) e))

/-- The module with one point is its own cell approximation, without cells. -/
def zeroApprox : CellApprox (alg A) (zeroMod A) where
  obj := zeroMod A
  isCell := ⟨zeroMod A, isInitialZeroMod A,
    ⟨CellRounds.ofArrowIso (CellRounds.refl _ (isInitialZeroMod A) (zeroMod A))
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) ((isInitialZeroMod A).hom_ext _ _))⟩⟩
  hom := 𝟙 _
  weq := SpectrumEquivalence.isWeakEquivalence_id _

variable {A}

/-- The smash product over `A` with the module with one point has one point. -/
instance subsingleton_relSmash (E : (alg A).RightMod) :
    Subsingleton (car (relSmash E (zeroMod A))) := by
  refine ⟨fun y y' => ?_⟩
  have h (y : car (relSmash E (zeroMod A))) : y = pt _ := by
    obtain ⟨z, rfl⟩ := Cantor.surjective_relSmashπ E (zeroMod A) y
    induction z using SmPt.ind (M := E.carrier) (N := (zeroMod A).obj.carrier) with | h a x
    exact (congrArg (fn (relSmashπ E (zeroMod A)))
      (sm_pt_right (N := (zeroMod A).obj.carrier) a)).trans (fn_base _)
  exact (h y).trans (h y').symm

instance : Subsingleton (car (zeroMod A).obj.carrier) := inferInstanceAs (Subsingleton PUnit)

instance : Subsingleton (car (zeroRightMod A).carrier) := inferInstanceAs (Subsingleton PUnit)

/-- The smash product over `A` of a right module with one point has one point. -/
instance subsingleton_relSmash_left (E : (alg A).RightMod) [Subsingleton (car E.carrier)]
    (M : (alg A).Mod) : Subsingleton (car (relSmash E M)) := by
  have h (y : car (relSmash E M)) : y = pt _ := by
    obtain ⟨z, rfl⟩ := Cantor.surjective_relSmashπ E M y
    induction z using SmPt.ind (M := E.carrier) (N := M.obj.carrier) with | h a x
    rw [Subsingleton.elim a (pt E.carrier)]
    exact (congrArg (fn (relSmashπ E M)) (sm_pt_left (M := E.carrier) x)).trans (fn_base _)
  exact ⟨fun y y' => (h y).trans (h y').symm⟩

/-- When all maps of based spaces `M → E` agree, the function module has one point. -/
theorem subsingleton_functionSModule_of_forall {M E : (alg A).Mod}
    (h : ∀ f g : car ((separateSmash.function.obj (op M.obj.carrier)).obj E.obj.carrier), f = g) :
    Subsingleton (car ((alg A).functionSModule M E)) := by
  let Q : Space := (alg A).functionEq M E
  let p (y : car Q) : sphere ⟶ Q :=
    homMk (fun b : Bool => cond b y (pt Q)) continuous_of_discreteTopology rfl
  have hQ (y y' : car Q) : y = y' := by
    have h : p y = p y' := equalizer.hom_ext (hom_ext fun b => h _ _)
    exact congr_fn h (true : Bool)
  refine ⟨SmPt.ind (M := sphere) (N := Q) fun b y => SmPt.ind (M := sphere) (N := Q)
    fun b' y' => ?_⟩
  rw [hQ y (pt Q), hQ y' (pt Q)]
  exact (sm_pt_right (M := sphere) (N := Q) b).trans (sm_pt_right (M := sphere) (N := Q) b').symm

/-- The function module out of the module with one point has one point. -/
instance subsingleton_functionSModule (E : (alg A).Mod) :
    Subsingleton (car ((alg A).functionSModule (zeroMod A) E)) :=
  subsingleton_functionSModule_of_forall fun f g =>
    Subtype.ext (funext fun _ => f.2.2.trans g.2.2.symm)

/-- The function module into a module with one point has one point. -/
instance subsingleton_functionSModule_right (M E : (alg A).Mod)
    [Subsingleton (car E.obj.carrier)] : Subsingleton (car ((alg A).functionSModule M E)) :=
  subsingleton_functionSModule_of_forall fun _ _ =>
    Subtype.ext (funext fun _ => Subsingleton.elim (α := car E.obj.carrier) _ _)

end ComplementaryLemmas.SeparateSmash
