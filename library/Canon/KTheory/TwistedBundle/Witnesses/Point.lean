import Canon.KTheory.TwistedBundle.Witnesses.Basic
import Canon.Lemmas.KTheory.DifferenceClass
import Canon.Lemmas.KTheory.GradedKaroubi
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Examples of twisted bundles over a point

A group of order two and the trivial group acting on a point, with the triples whose gradations
are diagonal with signs, and a group that acts by phases.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory.TwistedSanity

variable {τ : EquivariantTwist}

/-! ### A group of order two -/

/-- The group of order two acting trivially on a point and linearly, with a parity. -/
abbrev signTwist (c : ℤˣ →* ℤˣ) : EquivariantTwist :=
  splitTwist PUnit.{1} (1 : ℤˣ →* ℤˣ) c (fun _ => ContinuousMap.id _) (fun _ => rfl)
    fun _ _ _ => rfl

/-- The group of order two acting trivially on a point, linearly and evenly. -/
abbrev pointTwist : EquivariantTwist := signTwist 1

/-- The group of order two acting trivially on a point, linearly and oddly. -/
abbrev oddPointTwist : EquivariantTwist := signTwist (MonoidHom.id ℤˣ)

/-- The operator by which an element of the split extension acts. -/
def pointOp {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ((e.left : Circle) : ℂ) • if e.right = 1 then LinearMap.id else u

theorem pointOp_mul {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hu : ∀ v, u (u v) = v)
    (e e' : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (v : Fin n → ℂ) :
    pointOp u (e * e') v = pointOp u e (pointOp u e' v) := by
  rw [pointOp, pointOp, pointOp, SemidirectProduct.mul_right, SemidirectProduct.mul_left]
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    rcases Int.units_eq_one_or e'.right with hg' | hg' <;>
    simp [hg, hg', signAut, signAct, smul_smul, hu, mul_comm]

theorem pointOp_inl {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (z : Circle) (v : Fin n → ℂ) :
    pointOp u (SemidirectProduct.inl z) v = (z : ℂ) • v := by
  simp [pointOp]

theorem pointOp_comm {n : ℕ} (u η : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hc : ∀ v, u (η v) = η (u v)) (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (v : Fin n → ℂ) :
    pointOp u e (η v) = (((1 : ℤˣ) : ℤ) : ℂ) • η (pointOp u e v) := by
  rcases Int.units_eq_one_or e.right with hg | hg <;> simp [pointOp, hg, hc]

/-- Over a point, `ℂ^n` with the sign acting by a linear involution. -/
def pointBundle {c : ℤˣ →* ℤˣ} (n : ℕ) (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ v, u (u v) = v) : TwistedBundle (signTwist c) :=
  operatorBundle (fun e _ => pointOp u e) (fun e _ => map_add (pointOp u e))
    (fun e _ => map_smul (pointOp u e)) (fun e e' _ => pointOp_mul u hu e e')
    (fun z _ => pointOp_inl u z) (fun _ _ => pointOp_inl u 1)
    fun e => (LinearMap.continuous_of_finiteDimensional (pointOp u e)).comp continuous_snd

/-- A linear map of `ℂⁿ` is continuous on the total space. -/
theorem continuous_pointMap {n : ℕ} (η : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    Continuous fun p : TotalSpace ℂ
        (ComplexVectorBundle.trivial n : ComplexVectorBundle PUnit.{1}).E =>
      (⟨p.proj, η (p.snd : Fin n → ℂ)⟩ : TotalSpace ℂ
        (ComplexVectorBundle.trivial n : ComplexVectorBundle PUnit.{1}).E) :=
  have hi := trivial_isInducing n
  hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk
    ((LinearMap.continuous_of_finiteDimensional η).comp (continuous_snd.comp hi.continuous)))

/-- A gradation of a bundle over a point. -/
def pointGradation (n : ℕ) (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hu : ∀ v, u (u v) = v)
    (η : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hη : ∀ v, η (η v) = v) (hc : ∀ v, u (η v) = η (u v)) :
    (pointBundle n u hu : TwistedBundle pointTwist).Gradation where
  toFun _ := η
  toFun_toFun _ := hη
  continuous_toFun := continuous_pointMap η
  op_toFun e _ _ _ := pointOp_comm u η hc e

theorem pointOp_anticomm {n : ℕ} (u η : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hc : ∀ v, u (η v) = -η (u v)) (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (v : Fin n → ℂ) :
    pointOp u e (η v) = (((e.right : ℤˣ) : ℤ) : ℂ) • η (pointOp u e v) := by
  rcases Int.units_eq_one_or e.right with hg | hg <;> simp [pointOp, hg, hc]

/-- A gradation of a bundle over a point whose involution is odd. -/
def oddPointGradation (n : ℕ) (u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hu : ∀ v, u (u v) = v)
    (η : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hη : ∀ v, η (η v) = v) (hc : ∀ v, u (η v) = -η (u v)) :
    (pointBundle n u hu : TwistedBundle oddPointTwist).Gradation where
  toFun _ := η
  toFun_toFun _ := hη
  continuous_toFun := continuous_pointMap η
  op_toFun e _ _ _ := pointOp_anticomm u η hc e

/-- `diag (1, -1)` on `ℂ²`. -/
def diagSign : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![LinearMap.proj 0, -LinearMap.proj 1]

theorem diagSign_apply (v : Fin 2 → ℂ) : diagSign v = ![v 0, -v 1] := by
  ext i; fin_cases i <;> simp [diagSign]

theorem diagSign_sq (v : Fin 2 → ℂ) : diagSign (diagSign v) = v := by
  ext i; fin_cases i <;> simp [diagSign_apply]

/-- The even and the odd line, with trivial action. -/
def balanced : GradedTwistedBundle pointTwist (.trivial _) :=
  .ofGradation (pointGradation 2 LinearMap.id (fun _ => rfl) diagSign diagSign_sq fun _ => rfl)

/-- The even and the odd line, the sign group acting by different characters on them. -/
def unbalanced : GradedTwistedBundle pointTwist (.trivial _) :=
  .ofGradation (pointGradation 2 diagSign diagSign_sq diagSign diagSign_sq fun _ => rfl)

/-- The swap of the coordinates. -/
def swap : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap 0 1)

theorem swap_apply (v : Fin 2 → ℂ) : swap v = ![v 1, v 0] := by
  ext i; fin_cases i <;> simp [swap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]

theorem swap_swap (v : Fin 2 → ℂ) : swap (swap v) = v := by
  ext i; fin_cases i <;> simp [swap_apply]

/-- A single even line. -/
def evenLine : GradedTwistedBundle pointTwist (.trivial _) :=
  .ofGradation
    (pointGradation 1 LinearMap.id (fun _ => rfl) LinearMap.id (fun _ => rfl) fun _ => rfl)

/-- One line, graded first even and then odd. -/
def lineTriple : GradationTriple pointTwist :=
  ⟨pointBundle 1 LinearMap.id fun _ => rfl,
    pointGradation 1 LinearMap.id (fun _ => rfl) LinearMap.id (fun _ => rfl) fun _ => rfl,
    pointGradation 1 LinearMap.id (fun _ => rfl) (-LinearMap.id) (fun v => neg_neg v) fun _ => rfl⟩

/-- Gradations with both signs on two lines. -/
def sumTriple : GradationTriple pointTwist :=
  ⟨pointBundle 2 LinearMap.id fun _ => rfl,
    pointGradation 2 LinearMap.id (fun _ => rfl) LinearMap.id (fun _ => rfl) fun _ => rfl,
    pointGradation 2 LinearMap.id (fun _ => rfl) (-LinearMap.id) (fun v => neg_neg v) fun _ => rfl⟩

/-- `ℂ² = ℂ × ℂ`. -/
def splitPair : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) × (Fin 1 → ℂ) where
  toFun v := (fun _ => v 0, fun _ => v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ![p.1 0, p.2 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv p := by ext i <;> fin_cases i <;> simp

theorem pointOp_sum (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (v : Fin 2 → ℂ) :
    splitPair (pointOp LinearMap.id e v) =
      (pointOp LinearMap.id e (splitPair v).1, pointOp LinearMap.id e (splitPair v).2) := by
  simp [pointOp]
  rfl

theorem swap_diagSign (v : Fin 2 → ℂ) : swap (diagSign v) = -diagSign (swap v) := by
  ext i; fin_cases i <;> simp [swap_apply, diagSign_apply]

/-- An even and an odd line, exchanged by the odd element. -/
def exchanged : GradedTwistedBundle oddPointTwist (.trivial _) :=
  .ofGradation (oddPointGradation 2 swap.toLinearMap swap_swap diagSign diagSign_sq swap_diagSign)

/-! ### A normal subgroup acting by phases -/

/-- The group of order two, all of it acting on a point by the phases `1` and `-1`. -/
abbrev phaseTwist : EquivariantTwist where
  space := PUnit.{1}
  sym := ℤˣ
  antilinearSign := 1
  paritySign := 1
  extension := splitExtension 1
  act _ := ContinuousMap.id _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  kernel := ⊤
  act_kernel _ _ _ := rfl
  lift := SemidirectProduct.inr.comp (⊤ : Subgroup ℤˣ).subtype
  rightHom_lift _ := rfl
  scalar n := ContinuousMap.const _ (signCircle n)
  scalar_mul m n _ := map_mul signCircle _ _
  normal := inferInstance
  antilinearSign_kernel _ _ := rfl
  paritySign_kernel _ _ := rfl
  conj_lift e n := by
    have hc : ∀ a b : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ, a * b = b * a := fun a b =>
      SemidirectProduct.ext (by simp [signAut_one_apply, mul_comm]) (mul_comm a.right b.right)
    refine (congrArg (· * e⁻¹) (hc e _)).trans ((mul_inv_cancel_right _ e).trans ?_)
    congr 1
    exact Subtype.ext (by rw [mul_comm _ (n : ℤˣ), mul_inv_cancel_right])
  scalar_conj g n x := by
    show signCircle (g * n * g⁻¹) = signAct 1 (signCircle n)
    rw [mul_comm g, mul_inv_cancel_right]
    simp [signAct]

theorem pointOp_neg (n : ℤˣ) (v : Fin 1 → ℂ) :
    pointOp (-LinearMap.id) (SemidirectProduct.inr n) v = ((signCircle n : Circle) : ℂ) • v := by
  rcases Int.units_eq_one_or n with hn | hn <;> simp [pointOp, signCircle, hn]

/-- The line on which the group of order two acts by its phases. -/
def phaseLine : TwistedBundle phaseTwist :=
  operatorBundle (n := 1) (fun e _ => pointOp (-LinearMap.id) e)
    (fun e _ => map_add (pointOp (-LinearMap.id) e))
    (fun e _ => map_smul (pointOp (-LinearMap.id) e))
    (fun e e' _ => pointOp_mul (-LinearMap.id) (fun v => neg_neg v) e e')
    (fun z _ => pointOp_inl (-LinearMap.id) z) (fun n _ => pointOp_neg n)
    fun e => (LinearMap.continuous_of_finiteDimensional
      (pointOp (-LinearMap.id) e)).comp continuous_snd

/-! ### The trivial group -/

/-- The point with the trivial group. -/
abbrev trivialTwist : EquivariantTwist :=
  splitTwist PUnit.{1} (1 : PUnit.{1} →* ℤˣ) 1 (fun _ => ContinuousMap.id _) (fun _ => rfl)
    fun _ _ _ => rfl

/-- The extended trivial group is the circle. -/
theorem trivial_inl (e : trivialTwist.extension.carrier) :
    e = trivialTwist.extension.ext.inl e.left :=
  SemidirectProduct.ext rfl (Subsingleton.elim (α := PUnit.{1}) _ _)

/-- It acts on every twisted bundle by scalars. -/
theorem trivial_op (E : TwistedBundle trivialTwist) (e : trivialTwist.extension.carrier)
    {x : trivialTwist.space}
    (h : x = trivialTwist.act (trivialTwist.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    E.op e h v = ((e.left : Circle) : ℂ) • v := by
  have key : ∀ (g : trivialTwist.extension.carrier) (z : Circle)
      (hg : g = trivialTwist.extension.ext.inl z)
      (hx : x = trivialTwist.act (trivialTwist.extension.ext.rightHom g) x),
      E.op g hx v = (z : ℂ) • v := by
    rintro _ z rfl hx
    exact E.op_inl z hx v
  exact key e e.left (trivial_inl e) h

/-- The circle coordinate of the extended trivial group acts multiplicatively. -/
theorem trivial_left_smul {n : ℕ} (a b : Circle ⋊[signAut (1 : PUnit.{1} →* ℤˣ)] PUnit.{1})
    (v : Fin n → ℂ) : ((a * b).left : ℂ) • v = (a.left : ℂ) • (b.left : ℂ) • v := by
  simp [signAut_one_apply, mul_smul]

/-- `ℂ^n` with the circle acting by scalars. -/
def scalarBundle (n : ℕ) : TwistedBundle trivialTwist :=
  operatorBundle (n := n) (fun e _ v => ((e.left : Circle) : ℂ) • v) (fun _ _ => smul_add _)
    (fun _ _ a v => smul_comm _ a v) (fun e e' _ v => trivial_left_smul e e' v)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun e => (continuous_const_smul ((e.left : Circle) : ℂ)).comp continuous_snd

/-- A linear involution of `ℂ^n` as a gradation. -/
def scalarGradation {n : ℕ} (η : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hη : ∀ v, η (η v) = v) :
    (scalarBundle n).Gradation where
  toFun _ := η
  toFun_toFun _ := hη
  continuous_toFun := continuous_pointMap η
  op_toFun e {x y} _ (v : Fin n → ℂ) := by
    show ((e.left : Circle) : ℂ) • η v = (((1 : ℤˣ) : ℤ) : ℂ) • η (((e.left : Circle) : ℂ) • v)
    simp

/-- Over a point a linear map out of a fibre is continuous on the total space. -/
theorem continuous_out (ξ : ComplexVectorBundle PUnit.{1}) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (x : PUnit.{1}) (f : ξ.E x →ₗ[ℂ] W) :
    Continuous fun p : TotalSpace ℂ ξ.E => f p.snd := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, -, hx, h₁, -, c, -⟩ := ξ.locallyTrivial x
  have hU : (TotalSpace.proj : TotalSpace ℂ ξ.E → PUnit.{1}) ⁻¹' U = Set.univ :=
    Set.eq_univ_of_forall fun _ => hx
  rw [hU, continuousOn_univ] at c
  refine ((LinearMap.continuous_of_finiteDimensional (f.comp (ψ x))).comp
    (continuous_snd.comp c)).congr fun p => ?_
  show f (ψ x (φ x p.snd)) = f p.snd
  rw [h₁ x hx]

/-- Over a point a linear map into a fibre is continuous into the total space. -/
theorem continuous_into (ξ : ComplexVectorBundle PUnit.{1}) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] (x : PUnit.{1}) (g : W →ₗ[ℂ] ξ.E x) :
    Continuous fun w : W => (⟨x, g w⟩ : TotalSpace ℂ ξ.E) := by
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, -, hx, h₁, -, -, c⟩ := ξ.locallyTrivial x
  refine (c.comp_continuous (continuous_const.prodMk (LinearMap.continuous_of_finiteDimensional
    ((φ x).comp g))) fun _ => ⟨hx, trivial⟩).congr fun w => ?_
  show (⟨x, ψ x (φ x (g w))⟩ : TotalSpace ℂ ξ.E) = ⟨x, g w⟩
  rw [h₁ x hx]

/-- Over the point any splitting of a fibre is a sum map. -/
theorem isSumMap_point (E : TwistedBundle trivialTwist) {m k : ℕ}
    (f : E.bundle.E PUnit.unit ≃ₗ[ℂ] (Fin m → ℂ) × (Fin k → ℂ)) :
    E.IsSumMap (scalarBundle m) (scalarBundle k) fun _ => f := by
  have hs := RealBundle.sum_isInducing (ComplexVectorBundle.trivial m : ComplexVectorBundle
    PUnit.{1}) (ComplexVectorBundle.trivial k)
  refine ⟨?_, ?_, fun e {x y} h v => ?_⟩
  · have hf := continuous_out E.bundle PUnit.unit f.toLinearMap
    have h₁ : Continuous fun p : TotalSpace ℂ E.bundle.E =>
        (⟨p.proj, (f p.snd).1⟩ : TotalSpace ℂ (scalarBundle m).bundle.E) :=
      (trivial_isInducing m).continuous_iff.2
        (E.bundle.continuous_proj.prodMk (continuous_fst.comp hf))
    have h₂ : Continuous fun p : TotalSpace ℂ E.bundle.E =>
        (⟨p.proj, (f p.snd).2⟩ : TotalSpace ℂ (scalarBundle k).bundle.E) :=
      (trivial_isInducing k).continuous_iff.2
        (E.bundle.continuous_proj.prodMk (continuous_snd.comp hf))
    exact hs.continuous_iff.2 (h₁.prodMk h₂)
  · exact (continuous_into E.bundle PUnit.unit f.symm.toLinearMap).comp
      (((continuous_snd.comp (trivial_isInducing m).continuous).comp
        (continuous_fst.comp hs.continuous)).prodMk
        ((continuous_snd.comp (trivial_isInducing k).continuous).comp
          (continuous_snd.comp hs.continuous)))
  · show f (E.op e h v) = _
    rw [show E.op e h v = ((e.left : Circle) : ℂ) • v from trivial_op E e h v, map_smul]
    rfl

/-- `diag (s 0, …)` on `ℂ^n`. -/
def signDiag {n : ℕ} (s : Fin n → ℤˣ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i => ((s i : ℤ) : ℂ) • LinearMap.proj i

theorem signDiag_apply {n : ℕ} (s : Fin n → ℤˣ) (v : Fin n → ℂ) (i : Fin n) :
    signDiag s v i = ((s i : ℤ) : ℂ) * v i := rfl

theorem signDiag_sq {n : ℕ} (s : Fin n → ℤˣ) (v : Fin n → ℂ) : signDiag s (signDiag s v) = v := by
  ext i
  rw [signDiag_apply, signDiag_apply, ← mul_assoc]
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

theorem trace_signDiag {n : ℕ} (s : Fin n → ℤˣ) :
    LinearMap.trace ℂ (Fin n → ℂ) (signDiag s) = ∑ i, ((s i : ℤ) : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), Matrix.trace]
  simp [signDiag_apply]

/-- Every linear involution has the diagonal `(1, …, 1, -1, …, -1)` in some basis. -/
theorem exists_standard {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : V →ₗ[ℂ] V) (h : ∀ v, η (η v) = v) :
    ∃ (k l : ℕ) (f : V ≃ₗ[ℂ] (Fin (k + l) → ℂ)), ∀ v,
      f (η v) = signDiag (Fin.append (fun _ => 1) fun _ => -1) (f v) := by
  let p := LinearMap.ker (η - LinearMap.id)
  let q := LinearMap.ker (η + LinearMap.id)
  have hp : ∀ v : p, η v = v := fun v => sub_eq_zero.1 (LinearMap.mem_ker.1 v.2)
  have hq : ∀ v : q, η v = -(v : V) := fun v => add_eq_zero_iff_eq_neg.1 (LinearMap.mem_ker.1 v.2)
  have hpq : IsCompl p q := by
    refine ⟨Submodule.disjoint_def.2 fun v h1 h2 => ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
    · have e : v = -v := (hp ⟨v, h1⟩).symm.trans (hq ⟨v, h2⟩)
      have e2 : (2 : ℂ) • v = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 e
      exact (smul_eq_zero.1 e2).resolve_left two_ne_zero
    · intro v _
      have hv : (2⁻¹ : ℂ) • (v + η v) + (2⁻¹ : ℂ) • (v - η v) = v := by module
      rw [← hv]
      refine Submodule.add_mem_sup (LinearMap.mem_ker.2 ?_) (LinearMap.mem_ker.2 ?_)
      · simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, h]
        module
      · simp only [LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, h]
        module
  let b := ((Module.finBasis ℂ p).prod (Module.finBasis ℂ q)).map
    (Submodule.prodEquivOfIsCompl p q hpq) |>.reindex finSumFinEquiv
  let S : Fin (Module.finrank ℂ p + Module.finrank ℂ q) → ℤˣ := Fin.append (fun _ => 1) fun _ => -1
  refine ⟨_, _, b.equivFun, fun v => ?_⟩
  refine LinearMap.congr_fun (f := b.equivFun.toLinearMap.comp η)
    (g := (signDiag _).comp b.equivFun.toLinearMap) (b.ext fun i => ?_) v
  ext j
  have hb : η (b i) = ((S i : ℤ) : ℂ) • b i := by
    induction i using Fin.addCases with
    | left i => simp [b, S, hp]
    | right i => simp [b, S, hq]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, signDiag_apply, hb, map_smul,
    Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self]
  split_ifs with hij <;> simp [hij, S]

/-- Every linear involution is diagonal with signs in some basis. -/
theorem exists_diagonal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : V →ₗ[ℂ] V) (h : ∀ v, η (η v) = v) :
    ∃ (n : ℕ) (s : Fin n → ℤˣ) (f : V ≃ₗ[ℂ] (Fin n → ℂ)), ∀ v, f (η v) = signDiag s (f v) :=
  have ⟨_, _, f, hf⟩ := exists_standard η h
  ⟨_, _, f, hf⟩

/-- Trivial lines with two signs. -/
def signTriple {n : ℕ} (s t : Fin n → ℤˣ) : GradationTriple trivialTwist :=
  ⟨scalarBundle n, scalarGradation (signDiag s) (signDiag_sq s),
    scalarGradation (signDiag t) (signDiag_sq t)⟩

/-- `ℂ^{n+1} = ℂ × ℂ^n`. -/
def splitFirst (n : ℕ) : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) × (Fin n → ℂ) where
  toFun v := (fun _ => v 0, Fin.tail v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.cons (p.1 0) p.2
  left_inv v := Fin.cons_self_tail v
  right_inv p := Prod.ext (funext fun i => by simp [Subsingleton.elim i 0])
    (funext fun i => by simp [Fin.tail])

theorem splitFirst_signDiag {n : ℕ} (s : Fin (n + 1) → ℤˣ) (v : Fin (n + 1) → ℂ) :
    splitFirst n (signDiag s v) = (signDiag (fun _ : Fin 1 => s 0) (splitFirst n v).1,
      signDiag (Fin.tail s) (splitFirst n v).2) :=
  rfl

theorem signTriple_isDirectSum {n : ℕ} (s t : Fin (n + 1) → ℤˣ) :
    (signTriple s t).IsDirectSum (signTriple (fun _ : Fin 1 => s 0) fun _ => t 0)
      (signTriple (Fin.tail s) (Fin.tail t)) :=
  ⟨_, isSumMap_point (scalarBundle (n + 1)) (splitFirst n), fun _ v => splitFirst_signDiag s v,
    fun _ v => splitFirst_signDiag t v⟩

/-- The rotation through involutions from `diag (1, -1)` to `diag (-1, 1)`. -/
def rotation (θ : ℝ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  (Real.cos θ : ℂ) • signDiag ![1, -1] + (Real.sin θ : ℂ) • swap.toLinearMap

theorem rotation_sq (θ : ℝ) (v : Fin 2 → ℂ) : rotation θ (rotation θ v) = v := by
  have h : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    exact_mod_cast (by linarith [this] : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  have key : ∀ w : Fin 2 → ℂ, rotation θ w =
      ![(Real.cos θ : ℂ) * w 0 + Real.sin θ * w 1, Real.sin θ * w 0 - Real.cos θ * w 1] := by
    intro w
    ext i
    fin_cases i
    · simp [rotation, signDiag_apply, swap_apply]
    · simp [rotation, signDiag_apply, swap_apply]
      ring
  rw [key, key]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination v 0 * h
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination v 1 * h

/-- A continuous family of involutions of `ℂ^n` is a continuous family of gradations. -/
theorem continuous_gradations {n : ℕ} (a : unitInterval → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (ha : ∀ t v, a t (a t v) = v)
    (hc : Continuous fun p : unitInterval × (Fin n → ℂ) => a p.1 p.2) :
    Continuous fun p : unitInterval × TotalSpace ℂ (scalarBundle n).bundle.E =>
      (⟨p.2.proj, (scalarGradation (a p.1) (ha p.1)).toFun p.2.proj p.2.snd⟩ :
        TotalSpace ℂ (scalarBundle n).bundle.E) :=
  (trivial_isInducing n).continuous_iff.2
    (((continuous_fst.comp (trivial_isInducing n).continuous).comp continuous_snd).prodMk
      (hc.comp (continuous_fst.prodMk
        ((continuous_snd.comp (trivial_isInducing n).continuous).comp continuous_snd))))

/-- The ends of a path of involutions of `ℂ^n` are homotopic gradations. -/
theorem homotopic_of_path {n : ℕ} (b : unitInterval → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hb : ∀ t v, b t (b t v) = v)
    (hc : Continuous fun p : unitInterval × (Fin n → ℂ) => b p.1 p.2) :
    GradationTriple.Homotopic
      ⟨scalarBundle n, scalarGradation (b 0) (hb 0), scalarGradation (b 1) (hb 1)⟩ :=
  ⟨fun t => scalarGradation (b t) (hb t), continuous_gradations b hb hc, rfl, rfl⟩

theorem scalarGradation_congr {n : ℕ} {η θ : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (hη : ∀ v, η (η v) = v) (hθ : ∀ v, θ (θ v) = v) (h : η = θ) :
    scalarGradation η hη = scalarGradation θ hθ := by
  subst h; rfl

open scoped Matrix in
/-- An invertible matrix is joined to the identity by invertible matrices. -/
theorem exists_matrix_path {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    ∃ N : unitInterval → Matrix (Fin n) (Fin n) ℂ,
      Continuous N ∧ N 0 = M ∧ N 1 = 1 ∧ ∀ t, (N t).det ≠ 0 := by
  let Q : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    (1 - Polynomial.X : Polynomial ℂ) • M.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • 1
  have hQ : ∀ z : ℂ, ((1 - z) • M + z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = Q.det.eval z := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Q, h]
  have hne : Q.det ≠ 0 := fun h0 => hM (by simpa [h0] using hQ 0)
  have hfin : {z : ℂ | Q.det.eval z = 0}.Countable := by
    refine (Q.det.finite_setOfPred_isRoot hne).countable.mono fun z hz => ?_
    exact hz
  have h01 : ∀ z : ℂ, ((1 - z) • M + z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 →
      z ∈ {z : ℂ | Q.det.eval z = 0}ᶜ := fun z hz h0 => hz ((hQ z).trans h0)
  obtain ⟨γ, hγ⟩ := (hfin.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).joinedIn 0 (h01 0 (by simpa using hM))
      1 (h01 1 (by simp))
  refine ⟨fun t => (1 - γ t) • M + γ t • 1, by fun_prop, by simp [γ.source], by simp [γ.target],
    fun t h0 => hγ t ((hQ (γ t)).symm.trans h0)⟩

open scoped Matrix in
/-- Conjugate involutions of `ℂ^n` are homotopic gradations. -/
theorem homotopic_of_conj {n : ℕ} {b D : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)} (hb : ∀ v, b (b v) = v)
    (hD : ∀ v, D (D v) = v) (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (hg : ∀ v, g (b v) = D (g v)) :
    GradationTriple.Homotopic ⟨scalarBundle n, scalarGradation b hb, scalarGradation D hD⟩ := by
  let G := LinearMap.toMatrix' g.symm.toLinearMap
  have hGi : G * LinearMap.toMatrix' g.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, show g.symm.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => g.symm_apply_apply v, LinearMap.toMatrix'_id]
  have hG : G.det ≠ 0 := fun h0 => by
    simpa [h0] using congrArg Matrix.det hGi
  obtain ⟨N, hN, hN0, hN1, hNd⟩ := exists_matrix_path G hG
  let E := LinearMap.toMatrix' D
  have hE : E * E = 1 := by
    rw [← LinearMap.toMatrix'_comp, show D ∘ₗ D = LinearMap.id from LinearMap.ext hD,
      LinearMap.toMatrix'_id]
  let c := fun u => Matrix.toLin' ((N u).det⁻¹ • (N u * E * (N u).adjugate))
  have hc : ∀ u v, c u (c u v) = v := fun u v => by
    have hinv : (N u).det⁻¹ • (N u * E * (N u).adjugate) *
        ((N u).det⁻¹ • (N u * E * (N u).adjugate)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show N u * E * (N u).adjugate * (N u * E * (N u).adjugate) =
          N u * E * ((N u).adjugate * N u) * E * (N u).adjugate by simp only [mul_assoc],
        Matrix.adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one,
        mul_assoc (N u) E E, hE, mul_one, Matrix.mul_adjugate, smul_smul, smul_smul]
      rw [show ((N u).det⁻¹ * (N u).det⁻¹ * (N u).det * (N u).det : ℂ) = 1 by
        field_simp [hNd u], one_smul]
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hinv, Matrix.toLin'_one, LinearMap.id_apply]
  have hcc : Continuous fun p : unitInterval × (Fin n → ℂ) => c p.1 p.2 := by
    simp only [c, Matrix.toLin'_apply]
    have hd : Continuous fun u => (N u).det⁻¹ := hN.matrix_det.inv₀ hNd
    exact Continuous.matrix_mulVec (((hd.smul ((hN.matrix_mul continuous_const).matrix_mul
      hN.matrix_adjugate))).comp continuous_fst) continuous_snd
  have h0 : c 0 = b := by
    have hinv : G.det⁻¹ • G.adjugate = LinearMap.toMatrix' g.toLinearMap := by
      calc G.det⁻¹ • G.adjugate
          = (G.det⁻¹ • G.adjugate) * (G * LinearMap.toMatrix' g.toLinearMap) := by
            rw [hGi, mul_one]
        _ = _ := by
            rw [← mul_assoc, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hG,
              one_smul, one_mul]
    simp only [c, hN0]
    rw [← Matrix.mul_smul, hinv, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp,
      Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => (congrArg g.symm (hg v).symm).trans (g.symm_apply_apply _)
  have h1 : c 1 = D := by simp [c, hN1, E]
  have hh := homotopic_of_path c hc hcc
  rwa [scalarGradation_congr _ hb h0, scalarGradation_congr _ hD h1] at hh

/-- Over the point a basis of the fibre is an isomorphism with a trivial bundle. -/
theorem isIsoMap_point (E : TwistedBundle trivialTwist) {n : ℕ}
    (f : E.bundle.E PUnit.unit ≃ₗ[ℂ] (Fin n → ℂ)) : E.IsIsoMap (scalarBundle n) fun _ => f where
  continuous := (trivial_isInducing n).continuous_iff.2
    (E.bundle.continuous_proj.prodMk (continuous_out E.bundle PUnit.unit f.toLinearMap))
  continuous_symm := (continuous_into E.bundle PUnit.unit f.symm.toLinearMap).comp
    (continuous_snd.comp (trivial_isInducing n).continuous)
  map_op e {x y} h v := by
    show f (E.op e h v) = _
    rw [show E.op e h v = ((e.left : Circle) : ℂ) • v from trivial_op E e h v, map_smul]
    rfl

/-- A triple over the point is one of involutions of `ℂ^n`. -/
theorem exists_iso_point (P : GradationTriple trivialTwist) {n : ℕ}
    (f : P.toTwistedBundle.bundle.E PUnit.unit ≃ₗ[ℂ] (Fin n → ℂ))
    {D : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)} (hD : ∀ v, D (D v) = v)
    (hf : ∀ v, f (P.first.toFun PUnit.unit v) = D (f v)) :
    ∃ (b : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hb : ∀ v, b (b v) = v),
      (∀ v, b (f v) = f (P.second.toFun PUnit.unit v)) ∧
        P.Iso ⟨scalarBundle n, scalarGradation D hD, scalarGradation b hb⟩ := by
  refine ⟨f.toLinearMap ∘ₗ P.second.toFun PUnit.unit ∘ₗ f.symm.toLinearMap, fun v => ?_,
    fun v => ?_, _, isIsoMap_point _ f, fun _ v => hf v, fun _ v => ?_⟩
  · show f (P.second.toFun _ (f.symm (f (P.second.toFun _ (f.symm v))))) = v
    rw [f.symm_apply_apply, P.second.toFun_toFun, f.apply_symm_apply]
  · exact congrArg (fun w => f (P.second.toFun PUnit.unit w)) (f.symm_apply_apply v)
  · exact congrArg (fun w => f (P.second.toFun PUnit.unit w)) (f.symm_apply_apply v).symm

end KTheory.TwistedSanity

end
