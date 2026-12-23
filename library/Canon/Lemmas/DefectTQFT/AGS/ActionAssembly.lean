import Canon.Lemmas.DefectTQFT.AGS.CurveTwistOperator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# From implemented twists to an action of the mapping class group

Let a projective representation of the mapping class group be given on a space identified with
the invariant vectors of a handle family, such that the classes with a twist about a loop or over
a gap between neighbouring handles as lift go to the twist elements.  If every automorphism
fixing the word around the cilium is a product of these twists and the lift of exactly one class,
the conjugations of the moduli algebra by the transported representation are the action of the
mapping class group.

## Main results

* `DefectTQFT.exists_implementer_class`: the implementers give the representation.
* `DefectTQFT.IsCompatibleAction`: the lifts act through the classes.
* `DefectTQFT.exists_isCompatibleAction`: the action.
* `DefectTQFT.mk_eq_mk_coordinateAut`: the class of an implementer of a lift.
* `DefectTQFT.exists_twistElement_class`: the classes of Dehn twists.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat MonObj
  _root_.AGS
open scoped Manifold ContDiff

universe w v u v' v''

namespace DefectTQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsModular k θ) {F : CoendAlgebra C} {W : C} {g : ℕ}
  {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
  {e : C(GluingPattern.Carrier.{0} (AGS.standardPattern g), S)}
  {U : Type v''} [AddCommGroup U] [Module k U] {L : (𝟙_ C ⟶ W) ≃ₗ[k] U}
  {r' : Surface.Mod o (∅ : Set S) →* (U ≃ₗ[k] U) ⧸ Subgroup.center (U ≃ₗ[k] U)}

/-- The property of a projective representation that it implements the twists about the loops of
the handles and the twists over the gaps by their elements; the twist over a gap is the twist
about the joining loop conjugated by `twistA * twistB * twistA` of the second handle. -/
def ImplementsTwists (e : C(GluingPattern.Carrier.{0}
      (AGS.standardPattern g), S)) (L : (𝟙_ C ⟶ W) ≃ₗ[k] U)
    (r' : Surface.Mod o (∅ : Set S) →* (U ≃ₗ[k] U) ⧸ Subgroup.center (U ≃ₗ[k] U)) : Prop :=
  ∀ (τ : MulAut (FreeGroup (Fin (2 * g)))) (K : Aut W),
    ((∃ i : Fin g, τ = twistA i ∧ K = twistAut hθ F (hφ.action (2 * i) (by omega))) ∨
      (∃ i : Fin g, τ = twistB i ∧ K = twistAut hθ F (hφ.action (2 * i + 1) (by omega))) ∨
      ∃ (i i' : Fin g) (h : i ≠ i') (h' : (i : ℕ) < i'), (i' : ℕ) = i + 1 ∧
        τ = twistA i' * twistB i' * twistA i' * twistChain h *
            (twistA i' * twistB i' * twistA i')⁻¹ ∧
        K = twistAut hθ F (hφ.action (2 * i') (by omega)) *
              twistAut hθ F (hφ.action (2 * i' + 1) (by omega)) *
              twistAut hθ F (hφ.action (2 * i') (by omega)) *
            twistAut hθ F (isActionFamily_chain hφ h') *
            (twistAut hθ F (hφ.action (2 * i') (by omega)) *
              twistAut hθ F (hφ.action (2 * i' + 1) (by omega)) *
              twistAut hθ F (hφ.action (2 * i') (by omega)))⁻¹) →
    ∀ f : Surface.diffeoGroup o (∅ : Set S), AGS.IsLiftAlong g e (f : S ≃ₜ S) τ →
      ∃ (h : U ≃ₗ[k] U) (c : k), c ≠ 0 ∧ r' (QuotientGroup.mk f) = QuotientGroup.mk h ∧
        ∀ v, h (L v) = c • L (v ≫ K.hom)

omit [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C] in
/-- Whenever an automorphism lifts a diffeomorphism along `e` and induces the endomorphism `φ` of
the loop algebra, the class of the diffeomorphism carries `π x` to `π (φ x)`. -/
def IsCompatibleAction (θ : 𝟭 C ≅ 𝟭 C) (F : CoendAlgebra C) {g : ℕ}
    (o : Manifold.Orientation (𝓡 2) S)
    (e : C(GluingPattern.Carrier.{0} (AGS.standardPattern g), S))
    {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    (π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[k] 𝔸)
    (α : Surface.Mod o (∅ : Set S) →* (𝔸 ≃ₐ[k] 𝔸)) : Prop :=
  ∀ (f : Surface.diffeoGroup o (∅ : Set S)) (ρ : MulAut (FreeGroup (Fin (2 * g))))
    (Φ : graphAlgebra F g ⟶ graphAlgebra F g),
    AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ →
    AGS.IsInducedEndomorphism θ (AGS.standardPattern g) F ρ.toMonoidHom Φ →
    ∀ x, α (QuotientGroup.mk f) (π x) = π (x ≫ Φ.hom)

section Representation

variable
  (hmul : ∀ {f f' : Surface.diffeoGroup o (∅ : Set S)} {ρ ρ' : MulAut (FreeGroup (Fin (2 * g)))},
    AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ → AGS.IsLiftAlong g e (f' : S ≃ₜ S) ρ' →
      AGS.IsLiftAlong g e ((f * f' : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) (ρ * ρ'))
  (hreal : 1 ≤ g → ∀ ρ ∈ twistGroup g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
    AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ)
  (huniq : 1 ≤ g → ∀ (f f' : Surface.diffeoGroup o (∅ : Set S))
    (ρ : MulAut (FreeGroup (Fin (2 * g)))), AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ →
      AGS.IsLiftAlong g e (f' : S ≃ₜ S) ρ →
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f')
  (hr : ImplementsTwists hθ hφ e L r')

include hmul hreal huniq hr

/-- **The implementers give the representation.** -/
theorem exists_implementer_class (hg : 1 ≤ g) {ρ : MulAut (FreeGroup (Fin (2 * g)))}
    (hρ : ρ ∈ twistGroup g) :
    ∃ K, Implements (handleLoopHom hφ) (strandTwist θ W)
        (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K ∧
      ∀ f : Surface.diffeoGroup o (∅ : Set S), AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ →
        r' (QuotientGroup.mk f) = QuotientGroup.mk (coordinateAut L K) := by
  have hc : ∀ K : Aut W, Commute (operatorLift W K) (strandTwist θ W) :=
    commute_operatorLift_strandTwist θ
  have hgen : ∀ (K : Aut W) (h : U ≃ₗ[k] U) (c : k),
      (∀ v, h (L v) = c • L (v ≫ K.hom)) →
      (QuotientGroup.mk h : (U ≃ₗ[k] U) ⧸ Subgroup.center (U ≃ₗ[k] U)) =
        QuotientGroup.mk (coordinateAut L K) := fun K h c e => by
    refine (mk_eq_mk_of_smul (a := c) fun u => ?_).symm
    obtain ⟨v, rfl⟩ := L.surjective u
    rw [e, coordinateAut_apply]
  let P : MulAut (FreeGroup (Fin (2 * g))) → Aut W → Prop := fun ρ K =>
    Implements (handleLoopHom hφ) (strandTwist θ W)
        (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K ∧
      ∀ f : Surface.diffeoGroup o (∅ : Set S), AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ →
        r' (QuotientGroup.mk f) = QuotientGroup.mk (coordinateAut L K)
  have hPmul : ∀ {ρ₁ ρ₂ K₁ K₂}, ρ₁ ∈ twistGroup g → ρ₂ ∈ twistGroup g → P ρ₁ K₁ → P ρ₂ K₂ →
      P (ρ₁ * ρ₂) (K₁ * K₂) := by
    rintro ρ₁ ρ₂ K₁ K₂ h₁ h₂ ⟨hK₁, hr₁⟩ ⟨hK₂, hr₂⟩
    obtain ⟨f₁, hf₁⟩ := hreal hg ρ₁ h₁
    obtain ⟨f₂, hf₂⟩ := hreal hg ρ₂ h₂
    refine ⟨hK₁.mul hK₂ hc, fun f hf => ?_⟩
    rw [huniq hg _ _ _ hf (hmul hf₁ hf₂), QuotientGroup.mk_mul, _root_.map_mul, hr₁ f₁ hf₁,
      hr₂ f₂ hf₂, _root_.map_mul, QuotientGroup.mk_mul]
  have hPinv : ∀ {ρ₁ K}, ρ₁ ∈ twistGroup g → P ρ₁ K → P ρ₁⁻¹ K⁻¹ := by
    rintro ρ₁ K h₁ ⟨hK, hr₁⟩
    obtain ⟨f₁, hf₁⟩ := hreal hg ρ₁ h₁
    refine ⟨hK.inv hc, fun f hf => ?_⟩
    have h := hmul hf₁ hf
    rw [mul_inv_cancel] at h
    have h' := huniq hg _ _ _ (hmul h h) (by rwa [_root_.mul_one])
    rw [QuotientGroup.mk_mul _ (f₁ * f), mul_eq_left, QuotientGroup.mk_mul] at h'
    have h'' := congrArg r' h'
    rw [_root_.map_mul, _root_.map_one, hr₁ f₁ hf₁] at h''
    rw [_root_.map_inv, QuotientGroup.mk_inv]
    exact (inv_eq_of_mul_eq_one_right h'').symm
  induction hρ using Subgroup.closure_induction with
  | mem τ hτ =>
    have hA : ∀ i : Fin g, P (twistA i) (twistAut hθ F (hφ.action (2 * i) (by omega))) :=
      fun i => ⟨implements_twistA hφ hθ hg i, fun f hf => by
        obtain ⟨h, c, -, hm, hv⟩ := hr _ _ (.inl ⟨i, rfl, rfl⟩) f hf
        exact hm.trans (hgen _ h c hv)⟩
    have hB : ∀ i : Fin g, P (twistB i) (twistAut hθ F (hφ.action (2 * i + 1) (by omega))) :=
      fun i => ⟨implements_twistB hφ hθ hg i, fun f hf => by
        obtain ⟨h, c, -, hm, hv⟩ := hr _ _ (.inr (.inl ⟨i, rfl, rfl⟩)) f hf
        exact hm.trans (hgen _ h c hv)⟩
    rcases hτ with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, i', hne, he, rfl⟩
    · exact ⟨_, hA i⟩
    · exact ⟨_, hB i⟩
    · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := ⟨⟨(i : ℕ), by omega⟩, Fin.ext rfl⟩
      obtain rfl : i' = j.succ := Fin.ext he
      have hA' : twistA j.succ ∈ twistGroup (n + 1) :=
        Subgroup.subset_closure (.inl (.inl ⟨_, rfl⟩))
      have hB' : twistB j.succ ∈ twistGroup (n + 1) :=
        Subgroup.subset_closure (.inl (.inr ⟨_, rfl⟩))
      have hC' : twistChain hne ∈ twistGroup (n + 1) :=
        Subgroup.subset_closure (.inr ⟨_, _, hne, he, rfl⟩)
      have hσ := hPmul (mul_mem hA' hB') hA' (hPmul hA' hB' (hA j.succ) (hB j.succ)) (hA j.succ)
      have hm := mul_mem (mul_mem hA' hB') hA'
      set σ := twistA j.succ * twistB j.succ * twistA j.succ with hσdef
      set Kσ := twistAut hθ F (hφ.action (2 * j.succ) (by omega)) *
        twistAut hθ F (hφ.action (2 * j.succ + 1) (by omega)) *
        twistAut hθ F (hφ.action (2 * j.succ) (by omega)) with hKσdef
      have hlt : (j.castSucc : ℕ) < j.succ := by simp
      have hgap : P (σ * twistChain hne * σ⁻¹)
          (Kσ * twistAut hθ F (isActionFamily_chain hφ hlt) * Kσ⁻¹) :=
        ⟨(hσ.1.mul (implements_twistChain hθ hφ j hne) hc).mul (hσ.1.inv hc) hc, fun f hf => by
          obtain ⟨h, c, -, hm, hv⟩ :=
            hr _ _ (.inr (.inr ⟨_, _, hne, hlt, he, rfl, rfl⟩)) f hf
          exact hm.trans (hgen _ h c hv)⟩
      have hmgap := mul_mem (mul_mem hm hC') (inv_mem hm)
      have h := hPmul (mul_mem (inv_mem hm) hmgap) hm
        (hPmul (inv_mem hm) hmgap (hPinv hm hσ) hgap) hσ
      refine ⟨Kσ⁻¹ * (Kσ * twistAut hθ F (isActionFamily_chain hφ hlt) * Kσ⁻¹) * Kσ, ?_⟩
      rwa [show σ⁻¹ * (σ * twistChain hne * σ⁻¹) * σ = twistChain hne by group] at h
  | one =>
    refine ⟨1, implements_one, fun f hf => ?_⟩
    have h := hmul hf hf
    rw [_root_.mul_one] at h
    have h' := huniq hg _ _ _ h hf
    rw [QuotientGroup.mk_mul, mul_eq_left] at h'
    rw [h', _root_.map_one, _root_.map_one, QuotientGroup.mk_one]
  | mul ρ₁ ρ₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨K₁, hP₁⟩ := ih₁
    obtain ⟨K₂, hP₂⟩ := ih₂
    exact ⟨_, hPmul h₁ h₂ hP₁ hP₂⟩
  | inv ρ₁ h₁ ih =>
    obtain ⟨K, hP₁⟩ := ih
    exact ⟨_, hPinv h₁ hP₁⟩

variable {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]
  {π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[k] Module.End k 𝕍}
  {act : (graphAlgebra F g).X ⊗ W ⟶ W} {ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍}

/-- **The action.** -/
theorem exists_isCompatibleAction (hψ : IsLoopCoordinates F g φ π act ψ)
    (hstab : ∀ ρ : MulAut (FreeGroup (Fin (2 * g))),
      ρ (AGS.boundaryWord g) = AGS.boundaryWord g → ρ ∈ twistGroup g)
    (hzero : g = 0 → Module.finrank k 𝕍 = 1) :
    ∃ L' : 𝕍 ≃ₗ[k] U, IsCompatibleAction θ F o e π
      ((projectiveConj k 𝕍).comp ((projectiveCongr L').symm.toMonoidHom.comp r')) := by
  refine ⟨ψ.symm ≪≫ₗ L, fun f ρ Φ hf hΦ x => ?_⟩
  rcases Nat.eq_zero_or_pos g with hg | hg
  · -- without handles the space is a line
    have : Subsingleton ((𝕍 ≃ₗ[k] 𝕍) ⧸ Subgroup.center (𝕍 ≃ₗ[k] 𝕍)) :=
      subsingleton_of_forall_eq 1 fun q => by
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨v₀, hv₀, hv⟩ := finrank_eq_one_iff'.1 (hzero hg)
        obtain ⟨a, ha⟩ := hv (h v₀)
        rw [← QuotientGroup.mk_one]
        refine (mk_eq_mk_of_smul (a := a) fun v => ?_).symm
        obtain ⟨b, rfl⟩ := hv v
        rw [map_smul, ← ha]
        exact smul_comm b a v₀
    rw [MonoidHom.comp_apply, Subsingleton.elim ((((projectiveCongr (ψ.symm ≪≫ₗ L)).symm
      ).toMonoidHom.comp r') (QuotientGroup.mk f)) (QuotientGroup.mk (coordinateAut ψ 1)),
      projectiveConj_mk]
    exact (hψ.induced_eq_conj hφ (implements_of_zero hφ hg ρ 1) hΦ x).symm
  · obtain ⟨K, hK, hcl⟩ :=
      exists_implementer_class hθ hφ hmul hreal huniq hr hg (hstab ρ hf.1)
    have he : projectiveCongr (ψ.symm ≪≫ₗ L) (QuotientGroup.mk (coordinateAut ψ K)) =
        r' (QuotientGroup.mk f) := by
      rw [hcl f hf, projectiveCongr_mk]
      refine congrArg _ (LinearEquiv.ext fun u => ?_)
      obtain ⟨v, rfl⟩ := L.surjective u
      simp [coordinateAut_apply]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← he, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, projectiveConj_mk]
    exact (hψ.induced_eq_conj hφ hK hΦ x).symm

end Representation

section Consequences

variable {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]
  {π : (𝟙_ C ⟶ (graphAlgebra F g).X) →ₗ[k] Module.End k 𝕍} (hπ : Function.Surjective π)
  {act : (graphAlgebra F g).X ⊗ W ⟶ W} {ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍}
  (hψ : IsLoopCoordinates F g φ π act ψ)
  {r : Surface.Mod o (∅ : Set S) →* (𝕍 ≃ₗ[k] 𝕍) ⧸ Subgroup.center (𝕍 ≃ₗ[k] 𝕍)}
  (hr : IsCompatibleAction θ F o e π ((projectiveConj k 𝕍).comp r))

omit [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C] in
include hπ hψ hr in
/-- The class of an implementer of a lift. -/
theorem mk_eq_mk_coordinateAut {f : Surface.diffeoGroup o (∅ : Set S)}
    {ρ : MulAut (FreeGroup (Fin (2 * g)))} (hf : AGS.IsLiftAlong g e (f : S ≃ₜ S) ρ) {K : Aut W}
    (hK : Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W) ρ K) :
    r (QuotientGroup.mk f) = QuotientGroup.mk (coordinateAut ψ K) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (r (QuotientGroup.mk f))
  rw [← hh, mk_eq_mk_iff_conj]
  refine LinearEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hπ y
  obtain ⟨Φ, hΦ⟩ := hψ.exists_induced hφ hK
  rw [← hψ.induced_eq_conj hφ hK hΦ, ← hr f ρ Φ hf hΦ x, MonoidHom.comp_apply, ← hh,
    projectiveConj_mk]

include hθ hπ hψ hr hφ in
/-- **The class of a Dehn twist is that of its element.** -/
theorem exists_twistElement_class {σ τ : MulAut (FreeGroup (Fin (2 * g)))}
    {w w₀ : FreeGroup (Fin (2 * g))} (hσ : σ ∈ twistGroup g)
    (h : (∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ τ = (twistA i)⁻¹) ∨
      ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ τ = (twistSeparating h)⁻¹)
    (hw : w = σ w₀ ∨ w = (σ w₀)⁻¹) {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : AGS.IsLiftAlong g e (f : S ≃ₜ S) (σ * τ * σ⁻¹)) :
    ∃ Mw, ∃ h : 𝕍 ≃ₗ[k] 𝕍, AGS.IsCurveMonodromy θ (AGS.standardPattern g) F w Mw ∧
      h.toLinearMap = π (dehnTwistElement k θ Mw) ∧
      r (QuotientGroup.mk f) = QuotientGroup.mk h := by
  obtain ⟨M, hM, K, c, hc, hK, hπM⟩ := exists_twistImplementer hφ hθ hψ hσ h hw
  refine ⟨M, coordinateAut ψ K ≪≫ₗ LinearEquiv.smulOfUnit (Units.mk0 c hc), hM, ?_, ?_⟩
  · rw [hπM]
    exact LinearMap.ext fun v => rfl
  · rw [mk_eq_mk_coordinateAut hφ hπ hψ hr hf hK]
    exact mk_eq_mk_of_smul (a := c) fun v => rfl

end Consequences

end DefectTQFT
