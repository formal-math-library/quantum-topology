import Canon.AlgebraicTopology.KTheory.Graded

open CategoryTheory Bundle Bundle.ComplexVectorBundle TensorProduct OnePoint PointedTopCat

universe u

namespace HT.Witnesses.AlgebraicTopology.KTheory.Graded

open Bundle.ComplexKTheory

section Pullback

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (g : M →+ G) (v : M) :
    Algebra.GrothendieckAddGroup.lift g (Algebra.GrothendieckAddGroup.of v) = g v := by
  have := congrArg (fun F => F v) (Algebra.GrothendieckAddGroup.lift.symm_apply_apply g)
  simp only [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact this

theorem kpullback_of (f : C(X, Y)) (ξ : ComplexVectorBundle Y) :
    ComplexKTheory.pullback f (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) =
      Algebra.GrothendieckAddGroup.of (Vect.mk (ξ.pullback f)) :=
  lift_of _ _

theorem khom_ext {F G : ComplexKTheory X →+ ComplexKTheory Y}
    (h : ∀ ξ : ComplexVectorBundle X, F (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) =
      G (Algebra.GrothendieckAddGroup.of (Vect.mk ξ))) : F = G := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  ext v
  induction v using Quotient.inductionOn with
  | h ξ => exact h ξ

theorem pullback_comp_iso (f : C(Y, Z)) (g : C(X, Y)) (ξ : ComplexVectorBundle Z) :
    ((ξ.pullback f).pullback g).Isomorphic (ξ.pullback (f.comp g)) := by
  let _ := ξ.totalSpace
  let _ := (ξ.pullback f).totalSpace
  let _ := ((ξ.pullback f).pullback g).totalSpace
  let _ := (ξ.pullback (f.comp g)).totalSpace
  have i1 : Continuous (fun p : TotalSpace ℂ ((ξ.pullback f).pullback g).E =>
      (⟨g p.proj, p.snd⟩ : TotalSpace ℂ (ξ.pullback f).E)) :=
    continuous_snd.comp (continuous_induced_dom (f := fun p :
      TotalSpace ℂ ((ξ.pullback f).pullback g).E =>
        (p.proj, (⟨g p.proj, p.snd⟩ : TotalSpace ℂ (ξ.pullback f).E))))
  have i2 : Continuous (fun p : TotalSpace ℂ (ξ.pullback f).E =>
      (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)) :=
    continuous_snd.comp (continuous_induced_dom (f := fun p :
      TotalSpace ℂ (ξ.pullback f).E => (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E))))
  have i3 : Continuous (fun p : TotalSpace ℂ (ξ.pullback (f.comp g)).E =>
      (⟨f (g p.proj), p.snd⟩ : TotalSpace ℂ ξ.E)) :=
    continuous_snd.comp (continuous_induced_dom (f := fun p :
      TotalSpace ℂ (ξ.pullback (f.comp g)).E =>
        (p.proj, (⟨f (g p.proj), p.snd⟩ : TotalSpace ℂ ξ.E))))
  refine ⟨fun x => LinearEquiv.refl ℂ _, ?_, ?_⟩
  · exact (continuous_induced_rng (f := fun p : TotalSpace ℂ (ξ.pullback (f.comp g)).E =>
      (p.proj, (⟨f (g p.proj), p.snd⟩ : TotalSpace ℂ ξ.E)))).2
      (((ξ.pullback f).pullback g).continuous_proj.prodMk (i2.comp i1))
  · refine (continuous_induced_rng (f := fun p : TotalSpace ℂ ((ξ.pullback f).pullback g).E =>
      (p.proj, (⟨g p.proj, p.snd⟩ : TotalSpace ℂ (ξ.pullback f).E)))).2
      ((ξ.pullback (f.comp g)).continuous_proj.prodMk ?_)
    exact (continuous_induced_rng (f := fun p : TotalSpace ℂ (ξ.pullback f).E =>
      (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)))).2
      ((g.continuous.comp (ξ.pullback (f.comp g)).continuous_proj).prodMk i3)

theorem pullback_id_iso (ξ : ComplexVectorBundle X) :
    (ξ.pullback (ContinuousMap.id X)).Isomorphic ξ := by
  let _ := ξ.totalSpace
  refine ⟨fun x => LinearEquiv.refl ℂ _, ?_, ?_⟩
  · exact continuous_snd.comp (continuous_induced_dom (f := fun p :
      TotalSpace ℂ (ξ.pullback (ContinuousMap.id X)).E =>
        (p.proj, (⟨p.proj, p.snd⟩ : TotalSpace ℂ ξ.E))))
  · exact (continuous_induced_rng (f := fun p :
      TotalSpace ℂ (ξ.pullback (ContinuousMap.id X)).E =>
        (p.proj, (⟨p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)))).2
      (ξ.continuous_proj.prodMk continuous_id)

theorem kpullback_id (a : ComplexKTheory X) :
    ComplexKTheory.pullback (ContinuousMap.id X) a = a := by
  suffices h : ComplexKTheory.pullback (ContinuousMap.id X) = AddMonoidHom.id _ by rw [h]; rfl
  refine khom_ext fun ξ => ?_
  rw [kpullback_of]
  exact congrArg _ (Quotient.sound (pullback_id_iso ξ))

theorem kpullback_comp (f : C(Y, Z)) (g : C(X, Y)) (a : ComplexKTheory Z) :
    ComplexKTheory.pullback g (ComplexKTheory.pullback f a) =
      ComplexKTheory.pullback (f.comp g) a := by
  suffices h : (ComplexKTheory.pullback g).comp (ComplexKTheory.pullback f) =
      ComplexKTheory.pullback (f.comp g) by rw [← h]; rfl
  refine khom_ext fun ξ => ?_
  rw [AddMonoidHom.comp_apply, kpullback_of, kpullback_of, kpullback_of]
  exact congrArg _ (Quotient.sound (pullback_comp_iso f g ξ))

/-- A based map pulls `K̃` back into `K̃`. -/
theorem pullback_mem_reduced (f : C(X, Y)) (x₀ : X) (a : reduced (f x₀)) :
    ComplexKTheory.pullback f (a : ComplexKTheory Y) ∈ reduced x₀ := by
  show ComplexKTheory.pullback (ContinuousMap.const Unit x₀) _ = 0
  rw [kpullback_comp]
  exact a.2

/-- `f^* : K̃(Y) → K̃(X)` for a based map `f`. -/
noncomputable def reducedPullback (f : C(X, Y)) (x₀ : X) (y₀ : Y) (h : f x₀ = y₀) :
    reduced y₀ →ₗ[ℤ] reduced x₀ :=
  (((ComplexKTheory.pullback f).comp (reduced y₀).subtype).codRestrict (reduced x₀)
    fun a => by subst h; exact pullback_mem_reduced f x₀ a).toIntLinearMap

/-- `K̃` of a one-point space vanishes. -/
theorem reduced_coe_eq_zero [Subsingleton X] (x₀ : X) (a : reduced x₀) :
    (a : ComplexKTheory X) = 0 := by
  have e : ContinuousMap.id X = (ContinuousMap.const Unit x₀).comp (ContinuousMap.const X ()) :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rw [← kpullback_id (a : ComplexKTheory X), e, ← kpullback_comp]
  exact (congrArg _ a.2).trans (map_zero _)

theorem reduced_eq_zero [Subsingleton X] (x₀ : X) (a : reduced x₀) : a = 0 :=
  Subtype.ext (reduced_coe_eq_zero x₀ a)

end Pullback

section PointTensor

variable {B : Type*} [TopologicalSpace B]

theorem finite_fibre (ξ : ComplexVectorBundle B) (x : B) : Module.Finite ℂ (ξ.E x) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, -⟩ := ξ.locallyTrivial x
  exact Module.Finite.equiv (LinearEquiv.ofLinearMap (φ x) (ψ x) (LinearMap.ext (h₂ x hx))
    (LinearMap.ext (h₁ x hx))).symm

theorem finrank_trivial (n : ℕ) (x : B) :
    Module.finrank ℂ ((trivial n : ComplexVectorBundle B).E x) = n :=
  Module.finrank_fin_fun ℂ

theorem finrank_whitneySum (ξ η : ComplexVectorBundle B) (x : B) :
    Module.finrank ℂ ((ξ.whitneySum η).E x) =
      Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x) :=
  haveI := finite_fibre ξ x
  haveI := finite_fibre η x
  Module.finrank_prod

theorem isInducing_trivial (n : ℕ) :
    Topology.IsInducing fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle B).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
  (Trivial.isInducing_toProd B (Fin n → ℂ)).comp (Topology.IsInducing.induced
    fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle B).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial B (Fin n → ℂ))))

/-- Over a discrete base, a map out of a total space is continuous once it is continuous on each
fibre, read through any linear identification of the fibre with a finite-dimensional space. -/
theorem continuous_of_fibre [DiscreteTopology B] (ξ : ComplexVectorBundle B) {Z : Type*}
    [TopologicalSpace Z] (f : TotalSpace ℂ ξ.E → Z)
    (hf : ∀ (x : B) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (L : ξ.E x ≃ₗ[ℂ] F), Continuous fun w => f ⟨x, L.symm w⟩) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, c, -⟩ := ξ.locallyTrivial p.proj
  let L : ξ.E p.proj ≃ₗ[ℂ] F := LinearEquiv.ofLinearMap (φ p.proj) (ψ p.proj)
    (LinearMap.ext (h₂ p.proj hx)) (LinearMap.ext (h₁ p.proj hx))
  have hS : IsOpen (TotalSpace.proj ⁻¹' {p.proj} : Set (TotalSpace ℂ ξ.E)) :=
    (isOpen_discrete _).preimage ξ.continuous_proj
  have hsub : (TotalSpace.proj ⁻¹' {p.proj} : Set (TotalSpace ℂ ξ.E)) ⊆
      TotalSpace.proj ⁻¹' U := fun q hq => by
    rw [Set.mem_preimage, Set.mem_singleton_iff.1 hq]; exact hx
  have hc : ContinuousOn (fun q : TotalSpace ℂ ξ.E => (fun w => f ⟨p.proj, L.symm w⟩)
      (φ q.proj q.snd)) (TotalSpace.proj ⁻¹' {p.proj}) :=
    (hf p.proj F L).comp_continuousOn (continuous_snd.comp_continuousOn (c.mono hsub))
  refine (hc.congr fun q hq => ?_).continuousAt (hS.mem_nhds rfl)
  obtain ⟨y, v⟩ := q
  obtain rfl : y = p.proj := hq
  show f ⟨p.proj, v⟩ = f ⟨p.proj, ψ p.proj (φ p.proj v)⟩
  rw [h₁ _ hx v]

/-- A map into a single fibre of a total space is continuous once it is continuous read through
every linear identification of the fibre with a finite-dimensional space. -/
theorem continuous_into_fibre (η : ComplexVectorBundle B) (x : B) {Z : Type*}
    [TopologicalSpace Z] (g : Z → η.E x)
    (hg : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (L : η.E x ≃ₗ[ℂ] F), Continuous fun z => L (g z)) :
    Continuous fun z => (⟨x, g z⟩ : TotalSpace ℂ η.E) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, c'⟩ := η.locallyTrivial x
  let L : η.E x ≃ₗ[ℂ] F := LinearEquiv.ofLinearMap (φ x) (ψ x)
    (LinearMap.ext (h₂ x hx)) (LinearMap.ext (h₁ x hx))
  refine (c'.comp_continuous (continuous_const.prodMk (hg F L)) fun _ => ⟨hx, trivial⟩).congr
    fun z => ?_
  show (⟨x, ψ x (φ x (g z))⟩ : TotalSpace ℂ η.E) = ⟨x, g z⟩
  rw [h₁ x hx]

/-- Over a discrete base, bundles with the same rank at every point are isomorphic. -/
theorem isomorphic_of_finrank_eq [DiscreteTopology B] (ξ η : ComplexVectorBundle B)
    (h : ∀ x, Module.finrank ℂ (ξ.E x) = Module.finrank ℂ (η.E x)) : ξ.Isomorphic η := by
  have := finite_fibre ξ
  have := finite_fibre η
  let e : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x := fun x => LinearEquiv.ofFinrankEq _ _ (h x)
  refine ⟨e, ?_, ?_⟩
  · refine continuous_of_fibre ξ _ fun x F _ _ _ L => continuous_into_fibre η x _
      fun F' _ _ _ L' => ?_
    exact (L'.toLinearMap ∘ₗ (e x).toLinearMap ∘ₗ
      L.symm.toLinearMap).continuous_of_finiteDimensional
  · refine continuous_of_fibre η _ fun x F _ _ _ L => continuous_into_fibre ξ x _
      fun F' _ _ _ L' => ?_
    exact (L'.toLinearMap ∘ₗ (e x).symm.toLinearMap ∘ₗ
      L.symm.toLinearMap).continuous_of_finiteDimensional

variable [Subsingleton B] (b₀ : B)

/-- Over a one-point base `{b₀}`, `ξ ⊗ η` is the trivial bundle of rank `rank ξ · rank η`. -/
noncomputable def ptTensor (ξ η : ComplexVectorBundle B) : ComplexVectorBundle B :=
  trivial (Module.finrank ℂ (ξ.E b₀) * Module.finrank ℂ (η.E b₀))

theorem finrank_ptTensor (ξ η : ComplexVectorBundle B) (x : B) :
    Module.finrank ℂ ((ptTensor b₀ ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) := by
  obtain rfl := Subsingleton.elim x b₀
  exact finrank_trivial _ _

/-- The fibre of `ξ ⊗ η` over `x` is `ξ_x ⊗ η_x`. -/
noncomputable def ptFiberEquiv (ξ η : ComplexVectorBundle B) (x : B) :
    (ptTensor b₀ ξ η).E x ≃ₗ[ℂ] ξ.E x ⊗[ℂ] η.E x :=
  haveI := finite_fibre ξ x
  haveI := finite_fibre η x
  haveI := finite_fibre (ptTensor b₀ ξ η) x
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_ptTensor, Module.finrank_tensorProduct])

/-- `(v, w) ↦ v ⊗ w` is continuous from `ξ ⊕ η` to `ξ ⊗ η`. -/
theorem ptContinuous_tmul (ξ η : ComplexVectorBundle B) :
    Continuous fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
      (⟨p.proj, (ptFiberEquiv b₀ ξ η p.proj).symm (p.snd.1 ⊗ₜ p.snd.2)⟩ :
        TotalSpace ℂ (ptTensor b₀ ξ η).E) := by
  have := Subsingleton.discreteTopology (α := B)
  refine (isInducing_trivial _).continuous_iff.2 ?_
  refine continuous_of_fibre (ξ.whitneySum η) _ fun x F _ _ _ L => ?_
  refine continuous_const.prodMk ?_
  let β : ξ.E x →ₗ[ℂ] η.E x →ₗ[ℂ]
      (Fin (Module.finrank ℂ (ξ.E b₀) * Module.finrank ℂ (η.E b₀)) → ℂ) :=
    (TensorProduct.mk ℂ _ _).compr₂ (ptFiberEquiv b₀ ξ η x).symm.toLinearMap
  let γ : F →ₗ[ℂ] F →ₗ[ℂ] (Fin (Module.finrank ℂ (ξ.E b₀) * Module.finrank ℂ (η.E b₀)) → ℂ) :=
    (β ∘ₗ (LinearMap.fst ℂ _ _ ∘ₗ L.symm.toLinearMap)).compl₂
      (LinearMap.snd ℂ _ _ ∘ₗ L.symm.toLinearMap)
  let Γ : F →ₗ[ℂ] F →L[ℂ] (Fin (Module.finrank ℂ (ξ.E b₀) * Module.finrank ℂ (η.E b₀)) → ℂ) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ γ
  exact (Γ.continuous_of_finiteDimensional.clm_apply continuous_id).congr fun w => rfl

/-- The tensor product of complex vector bundles over a one-point space, with its laws. -/
noncomputable def ptTensorProductData : TensorProductData B :=
  haveI := Subsingleton.discreteTopology (α := B)
  { tensor := ptTensor b₀
    fiberEquiv := ptFiberEquiv b₀
    continuous_tmul := ptContinuous_tmul b₀
    congr := fun ⟨h, _, _⟩ ⟨k, _, _⟩ => isomorphic_of_finrank_eq _ _ fun x => by
      rw [finrank_ptTensor, finrank_ptTensor, (h x).finrank_eq, (k x).finrank_eq]
    assoc := fun ξ η ζ => isomorphic_of_finrank_eq _ _ fun x => by
      simp only [finrank_ptTensor, mul_assoc]
    comm := fun ξ η => isomorphic_of_finrank_eq _ _ fun x => by
      simp only [finrank_ptTensor, mul_comm]
    one_tensor := fun ξ => isomorphic_of_finrank_eq _ _ fun x => by
      rw [finrank_ptTensor, finrank_trivial, one_mul]
    zero_tensor := fun ξ => isomorphic_of_finrank_eq _ _ fun x => by
      rw [finrank_ptTensor, finrank_trivial, zero_mul]
    tensor_whitneySum := fun ξ η ζ => isomorphic_of_finrank_eq _ _ fun x => by
      rw [finrank_ptTensor, finrank_whitneySum, finrank_whitneySum, finrank_ptTensor,
        finrank_ptTensor, mul_add] }

end PointTensor

/-- Any graded external product `P` induces the product along `f : W → X ∧ Y`: `f^*` in degree
`0` and `(Σf)^*` in degree `1` of `P.totalMul`. -/
noncomputable def inducedProductOfGraded {X Y W : PointedTopCat.{u}}
    (P : GradedExternalProduct X Y) (f : W ⟶ smashProduct X Y) : InducedProduct P f where
  mul := LinearMap.prodMap
      (reducedPullback f.right.hom W.pt (smashProduct X Y).pt (congrArg (·.hom PUnit.unit) f.w))
      (reducedPullback (suspension.map f).right.hom (suspension.obj W).pt
        (suspension.obj (smashProduct X Y)).pt
        (congrArg (·.hom PUnit.unit) (suspension.map f).w)) ∘ₗ P.totalMul
  mul_fst _ _ := rfl
  mul_snd _ _ := rfl

/-- The one-point based space `∗`. -/
def point : PointedTopCat.{u} := PointedTopCat.of PUnit.{u + 1} PUnit.unit

instance : Subsingleton point.{u}.right := inferInstanceAs (Subsingleton PUnit)

theorem subsingleton_suspension (X : PointedTopCat.{u}) [Subsingleton X.right] :
    Subsingleton (suspension.obj X).right := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact Quot.sound ⟨Or.inl (Subsingleton.elim _ _), Or.inl (Subsingleton.elim _ _)⟩

instance subsingleton_iteratedSuspension (n : ℕ) :
    Subsingleton ((iteratedSuspension n).obj point.{u}).right := by
  induction n with
  | zero => exact inferInstanceAs (Subsingleton point.right)
  | succ n ih => exact subsingleton_suspension ((iteratedSuspension n).obj point)

theorem subsingleton_smash {A B : Type*} (a₀ : A) (b₀ : B) [Subsingleton B] :
    Subsingleton (SmashProduct a₀ b₀) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact Quot.sound ⟨Or.inr (Subsingleton.elim _ _), Or.inr (Subsingleton.elim _ _)⟩

instance subsingleton_smashProduct : Subsingleton (smashProduct point.{u} point.{u}).right :=
  subsingleton_smash _ _

/-- The zero reduced external product into `K̃` of a smash with a point (`K̃(∗) = 0`). -/
noncomputable def zeroExternal {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Subsingleton B] (T : TensorProductData (A × B)) (a₀ : A) (b₀ : B) :
    ReducedExternalProduct T a₀ b₀ where
  toLinearMap := 0
  pullback_quotient a b := by
    rw [reduced_coe_eq_zero b₀ b, TensorProduct.tmul_zero, map_zero]
    exact map_zero _

/-- Every field of a graded external product at `X = Y = ∗`, given the tensor structures `T` on
`Σᵐ∗ × Σⁿ∗` and `S` on `S² × (∗ ∧ ∗)`: all products and `β⁻¹` are zero, `K̃` of every space
involved being zero. -/
noncomputable def pointProduct
    (T : ∀ m n : ℕ, TensorProductData (((iteratedSuspension m).obj point.{u}).right ×
      ((iteratedSuspension n).obj point.{u}).right))
    (S : TensorProductData (OnePoint ℂ × (smashProduct point.{u} point.{u}).right)) :
    GradedExternalProduct point.{u} point.{u} :=
  { tensor := T
    external m n := zeroExternal (T m n) _ _
    shuffle _ _ := ContinuousMap.const _ (SmashProduct.base _ _)
    shuffle_mk _ _ _ _ _ := (subsingleton_smash _ _).elim _ _
    mul _ _ := 0
    mul_tmul _ _ _ _ := (map_zero (ComplexKTheory.pullback _)).symm
    sphereTensor := S
    sphereExternal := zeroExternal S _ _
    sphere := ContinuousMap.const _ (SmashProduct.base _ _)
    sphere_mk _ _ := (subsingleton_smash _ _).elim _ _
    unbott := 0
    unbott_bott a _ := (reduced_eq_zero _ a).symm }

instance subsingleton_suspensionProd (m n : ℕ) :
    Subsingleton (((iteratedSuspension m).obj point.{u}).right ×
      ((iteratedSuspension n).obj point.{u}).right) :=
  inferInstance

/-- The tensor structure on `Σᵐ∗ × Σⁿ∗`, a one-point space. -/
noncomputable def suspensionTensor (m n : ℕ) :
    TensorProductData (((iteratedSuspension m).obj point.{u}).right ×
      ((iteratedSuspension n).obj point.{u}).right) :=
  ptTensorProductData (((iteratedSuspension m).obj point).pt, ((iteratedSuspension n).obj point).pt)

/-- A graded external product at `X = Y = ∗` from a tensor structure on `S² × (∗ ∧ ∗)` alone:
that structure (a tensor product of complex vector bundles over `S²`) is the one missing field. -/
noncomputable def pointProductOfSphereTensor
    (S : TensorProductData (OnePoint ℂ × (smashProduct point.{u} point.{u}).right)) :
    GradedExternalProduct point.{u} point.{u} :=
  pointProduct suspensionTensor S

end HT.Witnesses.AlgebraicTopology.KTheory.Graded
