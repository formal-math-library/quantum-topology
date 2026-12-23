/-
Tests for the loop modules of a homotopy quantum field theory in dimension 1 + 1.
-/
import Canon.AlgebraicTopology.HQFT.LoopModule
import Canon.AlgebraicTopology.HQFT.Basic.Sanity
import Canon.Lemmas.HQFT.Loop.Independence
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.HQFT.Loop.WindCirc
import Canon.Lemmas.HQFT.Cover.Double

/-!
# Tests for loop modules

The circle `ℝ/ℤ` with a map `g` to the target is a loop of the class of `s ↦ g s` and of no other
class; every class is the class of a loop; the circle with the reversed orientation has the
inverse class; for the target `ℝ/ℤ` the circle wound `n` times has the class of degree `n`. For a
theory `H` the module of a loop of class `α` is a loop module `L_α`, and loop modules for one class
are isomorphic: the loop modules of the class of a circle are the modules isomorphic to the module
of that circle. For the scalar theories `L_α` is `K`, for the theory that vanishes on non-empty
manifolds it is zero, and for the theory of the double cover of `ℝ/ℤ` it is zero for the classes
of odd degree and `ℚ²` for those of even degree; in that theory an annulus between two circles
with the constant map exchanges the two lifts, so its homomorphism is not the identity.
-/

noncomputable section

namespace HQFT.LoopModuleSanity

open Set FundamentalGroup HQFT.Model HQFT.BasicSanity Canon.Models.Annulus Bordism.HQFTBridge
open scoped Manifold ContDiff TensorProduct

universe u v w

variable {X : Type v} [TopologicalSpace X] {x : X}

/-! ### Loops -/

/-- Example: the circle `ℝ/ℤ` with the map `g` is a loop of the class of `s ↦ g s`. -/
theorem isLoop_circleX (g : C(Circ, X)) (hg : g 0 = x) :
    (circleX g hg).IsLoop (Concat.mk (stdLoop g hg)) :=
  ⟨stdParam g hg, loopClass_stdParam g hg⟩

/-- Value: the circle `ℝ/ℤ` with the map `g` is a loop of one class only, that of `s ↦ g s`,
whatever the parametrisation. -/
theorem isLoop_circleX_iff (g : C(Circ, X)) (hg : g 0 = x) (α : Concat X x) :
    (circleX g hg).IsLoop α ↔ α = Concat.mk (stdLoop g hg) :=
  ⟨fun ⟨c, hc⟩ => hc.symm.trans (loopClass_eq_of_circleX g hg c),
    fun h => h ▸ isLoop_circleX g hg⟩

/-- Property: the class of a loop is determined by the X-manifold. -/
theorem IsLoop.eq {M : XManifold.{0} X x 1} {α β : Concat X x} (hα : M.IsLoop α)
    (hβ : M.IsLoop β) : α = β := by
  obtain ⟨c, rfl⟩ := hα
  obtain ⟨c', rfl⟩ := hβ
  exact loopClass_eq_loopClass c c'

/-- Property: every class in `π₁(X, x)` is the class of a loop. -/
theorem exists_isLoop (α : Concat X x) : ∃ M : XManifold.{0} X x 1, M.IsLoop α := by
  obtain ⟨M, c, hc⟩ := exists_circleParam_loopClass_eq α
  exact ⟨M, c, hc⟩

/-- Property: an X-manifold that is X-homeomorphic to a loop of class `α` is a loop of class
`α`. -/
theorem IsLoop.of_xHomeomorph {M N : XManifold.{u} X x 1} (e : M.XHomeomorph N)
    {α : Concat X x} (h : N.IsLoop α) : M.IsLoop α := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨c, hc⟩ := exists_circleParam_comp e d
  exact ⟨c, congrArg Concat.mk (Path.ext (funext fun s =>
    ((e.charMap_comp (c.toFun s)).symm.trans (congrArg N.charMap (hc s)))))⟩

/-- Property: a loop is connected. -/
theorem IsLoop.connectedSpace {M : XManifold.{u} X x 1} {α : Concat X x} (h : M.IsLoop α) :
    ConnectedSpace M.M := by
  obtain ⟨c, -⟩ := h
  exact c.surjective.connectedSpace c.contMDiff.continuous

/-- Non-example: the empty X-manifold is not a loop, of any class. -/
theorem not_isLoop_emptyX :
    ∀ (Y : Type) [TopologicalSpace Y] (y : Y) (α : Concat Y y), ¬ (emptyX Y y 1).IsLoop α :=
  fun _ _ _ _ ⟨c, _⟩ => (c.toFun 0).elim

/-- Non-example: two circles are not a loop. -/
theorem not_isLoop_twoCirclesX (g₁ g₂ : C(Circ, X)) (h₁ : g₁ 0 = x) (h₂ : g₂ 0 = x)
    (α : Concat X x) : ¬ (twoCirclesX g₁ g₂ h₁ h₂).IsLoop α := fun h => by
  have hc : ConnectedSpace (Circ ⊕ Circ) := IsLoop.connectedSpace h
  have := isLeft_eq_of_continuous (A := Circ) (B := Circ) (T := Circ ⊕ Circ) continuous_id
    (Sum.inl 0) (Sum.inr 0)
  exact Bool.noConfusion this

/-- The parametrisation `t ↦ -t` of the circle `ℝ/ℤ` with the reversed orientation. -/
def barParam (g : C(Circ, X)) (hg : g 0 = x) : (circleBarX g hg).CircleParam where
  toFun t := ((-t : ℝ) : Circ)
  contMDiff := fun t => (param_affine (-t)).1.comp t (contDiff_neg.contMDiff t)
  periodic t := by
    show ((-(t + 1) : ℝ) : Circ) = ((-t : ℝ) : Circ)
    rw [show (-(t + 1) : ℝ) = -t - 1 by ring, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  injOn := fun s hs t ht h => by
    have h' : ((s : ℝ) : Circ) = ((t : ℝ) : Circ) := by
      have h2 : ((-s : ℝ) : Circ) = ((-t : ℝ) : Circ) := h
      rwa [AddCircle.coe_neg, AddCircle.coe_neg, neg_inj] at h2
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨one_pos⟩) (a := 0) (by simpa using hs)
      (by simpa using ht)).1 h'
  surjective := fun θ => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨-r, congrArg (fun u : ℝ => (u : Circ)) (neg_neg r)⟩
  basepoint_mem := by
    show ((-0 : ℝ) : Circ) = 0
    rw [neg_zero, coe_zero_circ]
  orientation t := by
    show 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ((fun r : ℝ => (r : Circ)) ∘ fun r : ℝ => -r) t) 1 0
    have hneg : fderiv ℝ (fun r : ℝ => -r) t = -ContinuousLinearMap.id ℝ ℝ :=
      (hasFDerivAt_id t).neg.fderiv
    rw [mfderiv_comp t ((param_affine (-t)).1.mdifferentiableAt (by simp))
      (((contDiff_neg (n := ∞)).contMDiff t).mdifferentiableAt (by simp)),
      (param_affine (-t)).2, mfderiv_eq_fderiv, hneg]
    show 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * ((ContinuousLinearMap.toSpanSingleton ℝ
      (WithLp.toLp 2 fun _ => (1 : ℝ) : EuclideanSpace ℝ (Fin 1))).comp
        (-ContinuousLinearMap.id ℝ ℝ) 1) 0
    simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- Value: the circle with the reversed orientation is a loop of the inverse class. -/
theorem isLoop_circleBarX (g : C(Circ, X)) (hg : g 0 = x) :
    (circleBarX g hg).IsLoop (Concat.mk (stdLoop g hg))⁻¹ :=
  ⟨barParam g hg, loopClass_eq_mk (barParam g hg) (stdLoop g hg).symm fun s => by
    show g ((-(s : ℝ) : ℝ) : Circ) = g (((unitInterval.symm s : unitInterval) : ℝ) : Circ)
    rw [unitInterval.coe_symm_eq, sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_period,
      zero_add]⟩

/-- Value (the source's target `K(π, 1)`, here `ℝ/ℤ` with `π = ℤ`): the circle wound `n` times
around the target is a loop of the class of degree `n` and of no other class. -/
theorem isLoop_windCirc_iff :
    ∀ (n : ℤ) (α : Concat Circ 0), (circleX (windCirc n) (windCirc_zero n)).IsLoop α ↔
      windDegree α = n := fun n α => by
  rw [isLoop_circleX_iff, ← windDegree_stdLoop_windCirc n]
  exact ⟨fun h => congrArg windDegree h, fun h => windDegree_injective h⟩

/-- Non-example: for the target `ℝ/ℤ`, the circle wound once around the target is not a loop of
the trivial class, nor of the class of the circle wound twice. -/
theorem not_isLoop_windCirc_one :
    ¬ (circleX (windCirc 1) (windCirc_zero 1)).IsLoop 1 ∧
      ¬ (circleX (windCirc 1) (windCirc_zero 1)).IsLoop
        (Concat.mk (stdLoop (windCirc 2) (windCirc_zero 2))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (isLoop_windCirc_iff 1 1).1 h
    rw [windDegree_one] at this
    norm_num at this
  · have := (isLoop_windCirc_iff 1 _).1 h
    rw [windDegree_stdLoop_windCirc] at this
    norm_num at this

/-! ### Loop modules -/

variable {K : Type w} [CommRing K]

/-- Example: for every theory, the module of a loop of class `α` is a loop module `L_α`; so the
modules of the loops of one class are isomorphic. -/
theorem isLoopModule_space (H : HQFT.{0} X x 1 K) {M : XManifold.{0} X x 1} {α : Concat X x}
    (hM : M.IsLoop α) : IsLoopModule H α (H.space M) := by
  obtain ⟨c, rfl⟩ := hM
  rintro N ⟨d, hd⟩
  exact nonempty_linearEquiv_of_loopClass_eq H d c hd

/-- Characterisation: `L` is a loop module `L_α` exactly when it is isomorphic to the module of
one loop of class `α`, whichever loop is taken. -/
theorem isLoopModule_iff (H : HQFT.{0} X x 1 K) {M : XManifold.{0} X x 1} {α : Concat X x}
    (hM : M.IsLoop α) (L : Type*) [AddCommGroup L] [Module K L] :
    IsLoopModule H α L ↔ Nonempty (H.space M ≃ₗ[K] L) :=
  ⟨fun h => h M hM, fun ⟨e⟩ N hN => (isLoopModule_space H hM N hN).map fun i => i.trans e⟩

/-- Value: the circle `ℝ/ℤ` with the map `g` is a loop of the class of `s ↦ g s` only, and the
loop modules of that class are the modules isomorphic to the module of this circle. -/
theorem isLoopModule_circleX_iff (H : HQFT.{0} X x 1 K) (g : C(Circ, X)) (hg : g 0 = x) :
    (∀ α : Concat X x, (circleX g hg).IsLoop α ↔ α = Concat.mk (stdLoop g hg)) ∧
      ∀ (L : Type) [AddCommGroup L] [Module K L], IsLoopModule H (Concat.mk (stdLoop g hg)) L ↔
        Nonempty (H.space (circleX g hg) ≃ₗ[K] L) :=
  ⟨isLoop_circleX_iff g hg, fun L _ _ => isLoopModule_iff H (isLoop_circleX g hg) L⟩

/-- Value (the source's target `K(π, 1)`, here `ℝ/ℤ` with `π = ℤ`): the circle wound `n` times
around the target is a loop of the class of degree `n` only, and the loop modules of that class
are the modules isomorphic to the module of this circle. -/
theorem isLoopModule_windCirc_iff :
    ∀ (K : Type) [CommRing K] (H : HQFT.{0} Circ 0 1 K) (n : ℤ) (α : Concat Circ 0),
      ((circleX (windCirc n) (windCirc_zero n)).IsLoop α ↔ windDegree α = n) ∧
        (windDegree α = n → ∀ (L : Type) [AddCommGroup L] [Module K L], IsLoopModule H α L ↔
          Nonempty (H.space (circleX (windCirc n) (windCirc_zero n)) ≃ₗ[K] L)) :=
  fun _ _ H n α => ⟨isLoop_windCirc_iff n α, fun hα L _ _ =>
    isLoopModule_iff H ((isLoop_windCirc_iff n α).2 hα) L⟩

/-- Value: the circle with the reversed orientation is a loop of the inverse class, and the loop
modules of the inverse class are the modules isomorphic to the module of this circle. -/
theorem isLoopModule_circleBarX_iff (H : HQFT.{0} X x 1 K) (g : C(Circ, X)) (hg : g 0 = x) :
    (circleBarX g hg).IsLoop (Concat.mk (stdLoop g hg))⁻¹ ∧
      ∀ (L : Type) [AddCommGroup L] [Module K L], IsLoopModule H (Concat.mk (stdLoop g hg))⁻¹ L ↔
        Nonempty (H.space (circleBarX g hg) ≃ₗ[K] L) :=
  ⟨isLoop_circleBarX g hg, fun L _ _ => isLoopModule_iff H (isLoop_circleBarX g hg) L⟩

/-- Property: every theory has a loop module for every class. -/
theorem exists_isLoopModule (H : HQFT.{0} X x 1 K) (α : Concat X x) :
    ∃ L : ModuleCat.{w} K, IsLoopModule H α L := by
  obtain ⟨M, hM⟩ := exists_isLoop α
  exact ⟨H.space M, isLoopModule_space H hM⟩

/-- Property: two loop modules of a theory for one class are isomorphic. -/
theorem IsLoopModule.nonempty_linearEquiv {H : HQFT.{0} X x 1 K} {α : Concat X x}
    {L L' : Type*} [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    (h : IsLoopModule H α L) (h' : IsLoopModule H α L') : Nonempty (L ≃ₗ[K] L') := by
  obtain ⟨M, hM⟩ := exists_isLoop α
  obtain ⟨e⟩ := h M hM
  obtain ⟨e'⟩ := h' M hM
  exact ⟨e.symm.trans e'⟩

/-- Property: a module isomorphic to a loop module is a loop module. -/
theorem IsLoopModule.of_linearEquiv {H : HQFT.{u} X x 1 K} {α : Concat X x} {L L' : Type*}
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L'] (h : IsLoopModule H α L)
    (e : L ≃ₗ[K] L') : IsLoopModule H α L' :=
  fun M hM => (h M hM).map fun i => i.trans e

/-- Value: the loop modules of the scalar theory `S(c)` are `K`. -/
theorem isLoopModule_scalarHQFT (c : Kˣ) (α : Concat X x) :
    IsLoopModule (scalarHQFT X x 1 K c) α K :=
  fun _ _ => ⟨LinearEquiv.refl K K⟩

/-- Non-example: `ℚ × ℚ` is not a loop module of a scalar theory over `ℚ`. -/
theorem not_isLoopModule_scalarHQFT_prod :
    ∀ (c : ℚˣ) (α : Concat Circ 0), ¬ IsLoopModule (scalarHQFT Circ 0 1 ℚ c) α (ℚ × ℚ) :=
  fun c α h => by
    obtain ⟨M, hM⟩ := exists_isLoop α
    obtain ⟨e⟩ := h M hM
    have h2 : Module.finrank ℚ ℚ = Module.finrank ℚ (ℚ × ℚ) := LinearEquiv.finrank_eq e
    rw [Module.finrank_prod, Module.finrank_self] at h2
    norm_num at h2

/-- Non-example: the zero module is not a loop module of a scalar theory over `ℚ`. -/
theorem not_isLoopModule_scalarHQFT_punit :
    ∀ (c : ℚˣ) (α : Concat Circ 0), ¬ IsLoopModule (scalarHQFT Circ 0 1 ℚ c) α PUnit.{1} :=
  fun c α h => by
    obtain ⟨M, hM⟩ := exists_isLoop α
    obtain ⟨e⟩ := h M hM
    have e' : ℚ ≃ₗ[ℚ] PUnit.{1} := e
    exact one_ne_zero (e'.injective (Subsingleton.elim (e' 1) (e' 0)))

/-- Value: the loop modules of the theory that vanishes on non-empty X-manifolds are zero. -/
theorem isLoopModule_vacuumHQFT (α : Concat X x) :
    IsLoopModule (vacuumHQFT X x 1 K) α PUnit.{1} := by
  rintro M ⟨c, -⟩
  have hn : Nonempty M.M := ⟨c.toFun 0⟩
  have hs := subsingleton_space_vacuumHQFT X x 1 K M
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value: over `ℚ` and for the target `ℝ/ℤ`, the zero module is a loop module of the theory
that vanishes on non-empty X-manifolds, for every class. -/
theorem isLoopModule_vacuumHQFT_rat :
    ∀ α : Concat Circ 0, IsLoopModule (vacuumHQFT Circ 0 1 ℚ) α PUnit.{1} :=
  fun α => isLoopModule_vacuumHQFT α

/-- Non-example: over `ℚ` and for the target `ℝ/ℤ`, the module `ℚ` is not a loop module of the
theory that vanishes on non-empty X-manifolds, although it is the module of the empty
X-manifold. -/
theorem not_isLoopModule_vacuumHQFT_rat :
    ∀ α : Concat Circ 0, ¬ IsLoopModule (vacuumHQFT Circ 0 1 ℚ) α ℚ := fun α h => by
  obtain ⟨e⟩ := IsLoopModule.nonempty_linearEquiv h (isLoopModule_vacuumHQFT α)
  exact one_ne_zero (e.injective (Subsingleton.elim (e 1) (e 0)))

/-- Property (`A_M = ⊗ L_{α_i}`): the module of the disjoint union of a loop of class `α` and a
loop of class `β` is the tensor product of loop modules `L_α ⊗ L_β`. -/
theorem IsLoopModule.nonempty_linearEquiv_tensor {H : HQFT.{u} X x 1 K} {α β : Concat X x}
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
    (h₁ : IsLoopModule H α L₁) (h₂ : IsLoopModule H β L₂) {M N P : XManifold.{u} X x 1}
    (hM : M.IsLoop α) (hN : N.IsLoop β) (D : M.DisjointUnion N P) :
    Nonempty (H.space P ≃ₗ[K] L₁ ⊗[K] L₂) := by
  obtain ⟨e₁⟩ := h₁ M hM
  obtain ⟨e₂⟩ := h₂ N hN
  exact ⟨(H.tensorIso D).trans (TensorProduct.congr e₁ e₂)⟩

/-- Example: the module of two circles with the maps `g₁` and `g₂` is the tensor product of
loop modules for the classes of `g₁` and of `g₂`. -/
theorem nonempty_linearEquiv_twoCirclesX (H : HQFT.{0} X x 1 K) (g₁ g₂ : C(Circ, X))
    (h₁ : g₁ 0 = x) (h₂ : g₂ 0 = x) {L₁ L₂ : Type*} [AddCommGroup L₁] [Module K L₁]
    [AddCommGroup L₂] [Module K L₂] (hL₁ : IsLoopModule H (Concat.mk (stdLoop g₁ h₁)) L₁)
    (hL₂ : IsLoopModule H (Concat.mk (stdLoop g₂ h₂)) L₂) :
    Nonempty (H.space (twoCirclesX g₁ g₂ h₁ h₂) ≃ₗ[K] L₁ ⊗[K] L₂) :=
  IsLoopModule.nonempty_linearEquiv_tensor hL₁ hL₂ (isLoop_circleX g₁ h₁) (isLoop_circleX g₂ h₂)
    (circleDisjointUnionCircle g₁ g₂ h₁ h₂)

/-- Property (`A_M = ⊗ L_{α_i}`, three components): the module of the disjoint union of three
loops of classes `α`, `β`, `γ` is the tensor product `(L_α ⊗ L_β) ⊗ L_γ` of loop modules. -/
theorem IsLoopModule.nonempty_linearEquiv_tensor_tensor {H : HQFT.{u} X x 1 K}
    {α β γ : Concat X x} {L₁ L₂ L₃ : Type*} [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂]
    [Module K L₂] [AddCommGroup L₃] [Module K L₃] (h₁ : IsLoopModule H α L₁)
    (h₂ : IsLoopModule H β L₂) (h₃ : IsLoopModule H γ L₃) {M N P Q R : XManifold.{u} X x 1}
    (hM : M.IsLoop α) (hN : N.IsLoop β) (hP : P.IsLoop γ) (D : M.DisjointUnion N Q)
    (D' : Q.DisjointUnion P R) : Nonempty (H.space R ≃ₗ[K] (L₁ ⊗[K] L₂) ⊗[K] L₃) := by
  obtain ⟨e⟩ := IsLoopModule.nonempty_linearEquiv_tensor h₁ h₂ hM hN D
  obtain ⟨e₃⟩ := h₃ P hP
  exact ⟨(H.tensorIso D').trans (TensorProduct.congr e e₃)⟩

/-- Property (cylinders): read in a loop module `L_α`, the homomorphism of a cylinder over a loop
of class `α` is the identity. -/
theorem IsLoopModule.exists_linearEquiv_τ_cylinder {H : HQFT.{u} X x 1 K} {α : Concat X x}
    {L : Type*} [AddCommGroup L] [Module K L] (hL : IsLoopModule H α L)
    {M : XManifold.{u} X x 1} (hM : M.IsLoop α) {W : XCobordism.{u} X x 1} (C : M.Cylinder W) :
    ∃ i : H.space M ≃ₗ[K] L, ∀ v : L,
      i ((H.act C.base₁).symm (H.τ W (H.act C.base₀ (i.symm v)))) = v := by
  obtain ⟨i⟩ := hL M hM
  refine ⟨i, fun v => ?_⟩
  have h := LinearMap.congr_fun (H.τ_cylinder C) (i.symm v)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- Property (annuli): the homomorphism of an annulus whose map is constant over the base
point, a homotopy between the loops of its two ends, is an isomorphism between the modules of the
ends, both loop modules for one class. -/
theorem bijective_τ_annulusX (H : HQFT.{0} X x 1 K) (F : C(Ann, X)) (kb : ∀ t, F (0, t) = x)
    {α : Concat X x} (hα : (annulusX F (kb 0) (kb 1)).xBase₀.IsLoop α) :
    Function.Bijective (H.τ (annulusX F (kb 0) (kb 1))) ∧
      IsLoopModule H α (H.space (annulusX F (kb 0) (kb 1)).xBase₁) := by
  let g₀ : C(Circ, X) := F.comp ⟨fun θ => (θ, 0), by fun_prop⟩
  let g₁ : C(Circ, X) := F.comp ⟨fun θ => (θ, 1), by fun_prop⟩
  let F' : C(Ann, X) := F.comp ⟨fun p => (p.1, unitInterval.symm p.2), by fun_prop⟩
  have kb' : ∀ t, F' (0, t) = x := fun t => kb _
  have k₀' : ∀ θ, F' (θ, 0) = g₁ θ := fun θ => by
    show F (θ, unitInterval.symm 0) = F (θ, 1)
    rw [unitInterval.symm_zero]
  have k₁' : ∀ θ, F' (θ, 1) = g₀ θ := fun θ => by
    show F (θ, unitInterval.symm 1) = F (θ, 0)
    rw [unitInterval.symm_one]
  have hb : Function.Bijective (H.τ (annulusX F (kb 0) (kb 1))) :=
    ⟨(injective_surjective_τ_annulusX H (g₀ := g₀) (g₁ := g₁) (kb 0) F F' (fun _ => rfl)
        (fun _ => rfl) kb k₀' k₁' kb').1,
      (injective_surjective_τ_annulusX H (g₀ := g₁) (g₁ := g₀) (kb 1) F' F k₀' k₁' kb'
        (fun _ => rfl) (fun _ => rfl) kb).2⟩
  exact ⟨hb, IsLoopModule.of_linearEquiv (isLoopModule_space H hα) (LinearEquiv.ofBijective _ hb)⟩

/-! ### A theory whose loop modules depend on the class -/

/-- Value (the module depends on the class): in the theory of the double cover of the target
`ℝ/ℤ`, which counts the lifts of a loop, the loop modules of a class of odd degree are zero. -/
theorem isLoopModule_dblHQFT_of_odd :
    ∀ (m : ℤ) (α : Concat Circ 0), windDegree α = m → Odd m →
      IsLoopModule (dblHQFT ℚ) α PUnit.{1} := fun m α hα hm => by
  have := subsingleton_space_dblHQFT ℚ hm
  exact (((isLoopModule_windCirc_iff ℚ (dblHQFT ℚ) m α).2 hα) PUnit.{1}).2
    ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Value (the module depends on the class): in the theory of the double cover of the target
`ℝ/ℤ`, the loop modules of a class of even degree are `ℚ²`. -/
theorem isLoopModule_dblHQFT_of_even :
    ∀ (m : ℤ) (α : Concat Circ 0), windDegree α = m → Even m →
      IsLoopModule (dblHQFT ℚ) α (Fin 2 → ℚ) := fun m α hα hm =>
  (((isLoopModule_windCirc_iff ℚ (dblHQFT ℚ) m α).2 hα) (Fin 2 → ℚ)).2
    (nonempty_linearEquiv_space_dblHQFT ℚ hm)

/-- Non-example: in the theory of the double cover of the target `ℝ/ℤ`, the zero module is not a
loop module of the trivial class, and `ℚ²` is not a loop module of the class of the circle wound
once around the target. -/
theorem not_isLoopModule_dblHQFT :
    ¬ IsLoopModule (dblHQFT ℚ) 1 PUnit.{1} ∧
      ¬ IsLoopModule (dblHQFT ℚ) (Concat.mk (stdLoop (windCirc 1) (windCirc_zero 1)))
        (Fin 2 → ℚ) := by
  have h0 : windDegree (1 : Concat Circ 0) = ((0 : ℤ) : ℝ) := by rw [windDegree_one]; norm_num
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := IsLoopModule.nonempty_linearEquiv
      (isLoopModule_dblHQFT_of_even 0 1 h0 ⟨0, rfl⟩) h
    exact one_ne_zero (e.injective (Subsingleton.elim (e 1) (e 0)))
  · obtain ⟨e⟩ := IsLoopModule.nonempty_linearEquiv h
      (isLoopModule_dblHQFT_of_odd 1 _ (windDegree_stdLoop_windCirc 1) odd_one)
    exact one_ne_zero (e.injective (Subsingleton.elim (e 1) (e 0)))

/-- Property (annuli other than cylinders): in the theory of the double cover of the target
`ℝ/ℤ`, the circle with the constant map is a loop of the trivial class, with loop module `ℚ²`,
and the homomorphism of the annulus from this circle to itself whose segment over the base point
goes once around the target is not the identity of its module. -/
theorem τ_annulusX_heightMap_ne :
    (circleX (ContinuousMap.const Circ (0 : Circ)) rfl).IsLoop 1 ∧
      IsLoopModule (dblHQFT ℚ) 1 (Fin 2 → ℚ) ∧
        (dblHQFT ℚ).τ (annulusX heightMap (heightMap_bot 0) (heightMap_top 0)) ∘ₗ
            ((dblHQFT ℚ).act (circleToBase₀ (g := ContinuousMap.const Circ (0 : Circ))
              (hg := rfl) heightMap_bot)).toLinearMap ≠
          ((dblHQFT ℚ).act (circleToBase₁ (g := ContinuousMap.const Circ (0 : Circ))
            (hg := rfl) heightMap_top)).toLinearMap := by
  have h0 : windDegree (1 : Concat Circ 0) = ((0 : ℤ) : ℝ) := by rw [windDegree_one]; norm_num
  have key : ∀ (g : C(Circ, Circ)) (hg : g 0 = 0), g = windCirc 0 → (circleX g hg).IsLoop 1 := by
    rintro g hg rfl
    exact (isLoop_windCirc_iff 0 1).2 h0
  exact ⟨key _ rfl (ContinuousMap.ext fun θ => (zero_smul ℤ θ).symm),
    isLoopModule_dblHQFT_of_even 0 1 h0 ⟨0, rfl⟩, τ_dblHQFT_heightMap_ne ℚ⟩

end HQFT.LoopModuleSanity

end
