/-
The cotangent bundle is a right identity for composition.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitLeft

/-!
# The right unit law

For a trivialisation of `T = T*G` the zero fibre of the moment map of the middle copy of `G` on
`X × T` is `X × G`: at `(x, g)` the fibre coordinate is minus the moment of `g x` in the
left-invariant trivialisation.  A function on it invariant under `G` is determined by its
restriction to the unit, and every function on `X` occurs.

## Main results

* `HamiltonianAlgebra.isComposite_cotangent_right`: `X` is the composite of `X` and `T*G`.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule WithConv ComplexAlgebraicGroup

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup} {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

/-- An algebra map out of the product of `X` with a trivialised cotangent bundle is determined
on `X`, base and fibre. -/
theorem productCotangent_algHom_ext (e : G.CotangentFunctions ≃ₐ[ℂ] A)
    {F F' : B ⊗[ℂ] A →ₐ[ℂ] C}
    (hf : ∀ f, F (1 ⊗ₜ e (baseFunction f)) = F' (1 ⊗ₜ e (baseFunction f)))
    (hη : ∀ η, F (1 ⊗ₜ e (fibreFunction η)) = F' (1 ⊗ₜ e (fibreFunction η)))
    (hx : ∀ x, F (x ⊗ₜ 1) = F' (x ⊗ₜ 1)) : F = F' := by
  have h := cotangentProduct_algHom_ext e
    (F := F.comp (Algebra.TensorProduct.comm ℂ A B).toAlgHom)
    (F' := F'.comp (Algebra.TensorProduct.comm ℂ A B).toAlgHom)
    (fun f ↦ by simpa using hf f) (fun η ↦ by simpa using hη η) (fun x ↦ by simpa using hx x)
  refine AlgHom.ext fun z ↦ ?_
  simpa using DFunLike.congr_fun h ((Algebra.TensorProduct.comm ℂ A B).symm z)

/-- Restriction to `X × G` along `(x, g) ↦ (x, (g, ν))`, the fibre coordinates being given by
`ν : 𝔤 → ℂ[X] ⊗ ℂ[G]`. -/
def toGraphRight (e : G.CotangentFunctions ≃ₐ[ℂ] A) (ν : G.LieAlg →ₗ[ℂ] B ⊗[ℂ] G.functions) :
    B ⊗[ℂ] A →ₐ[ℂ] B ⊗[ℂ] G.functions :=
  Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.productMap Algebra.TensorProduct.includeRight
      (SymmetricAlgebra.lift ν)).comp e.symm.toAlgHom)

variable (e : G.CotangentFunctions ≃ₐ[ℂ] A) (ν : G.LieAlg →ₗ[ℂ] B ⊗[ℂ] G.functions)

/-- The restriction of a function on the group. -/
@[simp]
theorem toGraphRight_base (f : G.functions) :
    toGraphRight e ν (1 ⊗ₜ e (baseFunction f)) = 1 ⊗ₜ f := by
  simp [toGraphRight]

/-- The restriction of a fibre coordinate. -/
@[simp]
theorem toGraphRight_fibre (η : G.LieAlg) :
    toGraphRight e ν (1 ⊗ₜ e (fibreFunction η)) = ν η := by
  simp [toGraphRight, ← Algebra.TensorProduct.one_def]

/-- The restriction of a function on `X`. -/
@[simp]
theorem toGraphRight_tmul_one (x : B) : toGraphRight e ν (x ⊗ₜ 1) = x ⊗ₜ 1 := by
  simp [toGraphRight]

/-- The restriction, evaluated at a point. -/
theorem evalPoint_toGraphRight (g : G.Point) (c : G.CotangentFunctions) :
    evalPoint B g (toGraphRight e ν (1 ⊗ₜ e c)) =
      SymmetricAlgebra.lift ((evalPoint B g).toLinearMap ∘ₗ ν) (restrictFibre g c) := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := ((evalPoint B g).comp (toGraphRight e ν)).comp
      (Algebra.TensorProduct.includeRight.comp e.toAlgHom))
    (F' := (SymmetricAlgebra.lift ((evalPoint B g).toLinearMap ∘ₗ ν)).comp (restrictFibre g))
    (fun f ↦ ?_) fun η ↦ ?_) c
  · simp [restrictFibre]
  · simp [restrictFibre]

/-- A base function times an element, summed along a tensor, restricts fibrewise. -/
theorem restrictFibre_lift_base_mul (L : G.LieAlg →ₗ[ℂ] G.CotangentFunctions)
    (hL : ∀ (g : G.Point) ξ, restrictFibre g (L ξ) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ))
    (g : G.Point) (γ : G.functions ⊗[ℂ] G.LieAlg) :
    restrictFibre g (LinearMap.mul' ℂ G.CotangentFunctions
        (TensorProduct.map (Algebra.TensorProduct.includeLeft :
          G.functions →ₐ[ℂ] G.CotangentFunctions).toLinearMap L γ)) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g)
        (TensorProduct.lid ℂ G.LieAlg (g.toLinearMap.rTensor G.LieAlg γ))) := by
  induction γ using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul f ξ =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul, hL, AlgHom.toLinearMap_apply]
    simp [restrictFibre, Algebra.smul_def]

end ComplexAlgebraicGroup

namespace HamiltonianAlgebra

variable {G G₁ : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- The fibre coordinate congruent to minus the moment of `g x`. -/
theorem fibre_add_mem_zeroFibreIdeal {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] {P : PoissonAlgebra ℂ B} {Q : PoissonAlgebra ℂ A}
    (a : HamiltonianAction P G) (t : HamiltonianAction Q G)
    (e : G.CotangentFunctions ≃ₐ[ℂ] A)
    (ht : ∀ (g : G.Point) ξ, restrictFibre g (e.symm (t.comoment ξ)) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ))
    (η : G.LieAlg) :
    Algebra.TensorProduct.map (AlgHom.id ℂ B)
        (e.toAlgHom.comp Algebra.TensorProduct.includeLeft) (a.coaction.coact (a.comoment η)) +
      1 ⊗ₜ e (fibreFunction η) ∈ (a.tensor t).zeroFibreIdeal := by
  let L : G.LieAlg →ₗ[ℂ] G.CotangentFunctions := e.symm.toLinearMap ∘ₗ t.comoment
  obtain ⟨γ, hγ⟩ := exists_adjoint_element L ht η
  have h₁ : TensorProduct.map a.comoment LinearMap.id (TensorProduct.comm ℂ _ _ γ) =
      a.coaction.coact (a.comoment η) := evalPoint_ext fun g ↦ by
    rw [a.evalPoint_coact, a.act_comoment_adjoint, ← hγ g]
    clear hγ
    induction γ using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul f ξ => simp
  have h₂ : LinearMap.mul' ℂ G.CotangentFunctions
      (TensorProduct.map (Algebra.TensorProduct.includeLeft :
        G.functions →ₐ[ℂ] G.CotangentFunctions).toLinearMap L γ) = fibreFunction η :=
    restrictFibre_ext fun g ↦ by
      rw [restrictFibre_lift_base_mul L ht, hγ, adjoint_pointInv_adjoint]
      simp [restrictFibre]
  rw [← h₁, ← h₂]
  clear h₁ h₂ hγ
  induction γ using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, tmul_add]
    rw [add_add_add_comm]
    exact add_mem hu hv
  | tmul f ξ =>
    have h : ((1 : B) ⊗ₜ[ℂ] e (baseFunction f)) * (a.tensor t).comoment ξ ∈
        (a.tensor t).zeroFibreIdeal :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ξ, rfl⟩)
    simpa [mul_add, L] using h

/-- The restriction to `X × G` vanishes exactly on the ideal of the zero fibre: the zero fibre
of `X × T*G` is `X × G`. -/
theorem toGraphRight_eq_zero_iff
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G)))
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (he : T.IsCotangentTrivialization e)
    (z : X.carrier ⊗[ℂ] T.carrier) :
    toGraphRight e (-((X.action (.inr ())).coaction.coact ∘ₗ (X.action (.inr ())).comoment)) z = 0 ↔
      z ∈ momentIdeal X T := by
  let tL : HamiltonianAction T.poisson G := T.action (.inl ())
  let a : HamiltonianAction X.poisson G := X.action (.inr ())
  let d := a.tensor tL
  have hI : momentIdeal X T = d.zeroFibreIdeal :=
    congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  let ν : G.LieAlg →ₗ[ℂ] X.carrier ⊗[ℂ] G.functions := -(a.coaction.coact ∘ₗ a.comoment)
  have hν : ∀ h η, evalPoint _ h (ν η) = -a.act h (a.comoment η) := fun h η ↦ by
    simp [ν, a.evalPoint_coact]
  let Ψ := toGraphRight e ν
  let s : X.carrier ⊗[ℂ] G.functions →ₐ[ℂ] X.carrier ⊗[ℂ] T.carrier :=
    Algebra.TensorProduct.map (AlgHom.id ℂ _) (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  have hs : ∀ x f, s (x ⊗ₜ f) = x ⊗ₜ e (baseFunction f) := fun x f ↦ rfl
  have hsec : ∀ z, z - s (Ψ z) ∈ d.zeroFibreIdeal := fun z ↦ by
    rw [← Ideal.Quotient.eq]
    refine (DFunLike.congr_fun (productCotangent_algHom_ext e
      (F := ((Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal).comp s).comp Ψ)
      (F' := Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal)
      (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z).symm
    · simp [Ψ, hs]
    · simp only [AlgHom.comp_apply, Ψ, toGraphRight_fibre, Ideal.Quotient.mkₐ_eq_mk]
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_mem_iff]
      convert fibre_add_mem_zeroFibreIdeal a tL e he.comoment_left η using 1
      simp [ν, s, add_comm]
    · simp only [AlgHom.comp_apply, Ψ, toGraphRight_tmul_one, hs, Ideal.Quotient.mkₐ_eq_mk]
      rw [show baseFunction (1 : G.functions) = 1 from rfl, map_one]
  show Ψ z = 0 ↔ _
  rw [hI]
  refine ⟨fun h ↦ by simpa [h] using hsec z, fun h ↦ ?_⟩
  refine (Ideal.span_le.mpr ?_ : d.zeroFibreIdeal ≤ RingHom.ker Ψ) h
  rintro _ ⟨ξ, rfl⟩
  refine evalPoint_ext fun h ↦ ?_
  show evalPoint _ h (Ψ (a.comoment ξ ⊗ₜ 1 + 1 ⊗ₜ tL.comoment ξ)) = evalPoint _ h 0
  rw [← e.apply_symm_apply (tL.comoment ξ), map_add, map_add, evalPoint_toGraphRight,
    show restrictFibre h (e.symm (tL.comoment ξ)) = _ from he.comoment_left h ξ,
    SymmetricAlgebra.lift_ι_apply, toGraphRight_tmul_one, evalPoint_tmul, map_one, one_smul,
    map_zero, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hν,
    ← a.act_comoment_adjoint (pointInv h) ξ, a.act_act_pointInv, add_neg_cancel]

/-- The cotangent bundle is a right identity for composition. -/
theorem isComposite_cotangent_right
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G)))
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
    (hT : T.IsCotangent) : IsComposite X T X := by
  obtain ⟨e, he⟩ := hT
  let tL : HamiltonianAction T.poisson G := T.action (.inl ())
  let tR : HamiltonianAction T.poisson G := T.action (.inr ())
  let a : HamiltonianAction X.poisson G := X.action (.inr ())
  let x₁ : HamiltonianAction X.poisson G₁ := X.action (.inl ())
  have xc : ∀ g h u, a.act g (x₁.act h u) = x₁.act h (a.act g u) :=
    fun g h u ↦ X.act_comm (.inr ()) (.inl ()) (by simp) g h u
  let d := a.tensor tL
  have hI : momentIdeal X T = d.zeroFibreIdeal :=
    congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  have hd : ∀ g, diagonalAct X T () g = d.act g := fun g ↦ (a.tensor_act tL g).symm
  let ν : G.LieAlg →ₗ[ℂ] X.carrier ⊗[ℂ] G.functions := -(a.coaction.coact ∘ₗ a.comoment)
  have hν : ∀ h η, evalPoint _ h (ν η) = -a.act h (a.comoment η) := fun h η ↦ by
    simp [ν, a.evalPoint_coact]
  let Ψ := toGraphRight e ν
  let s : X.carrier ⊗[ℂ] G.functions →ₐ[ℂ] X.carrier ⊗[ℂ] T.carrier :=
    Algebra.TensorProduct.map (AlgHom.id ℂ _) (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  have hs : ∀ x f, s (x ⊗ₜ f) = x ⊗ₜ e (baseFunction f) := fun x f ↦ rfl
  have hΨs : ∀ u, Ψ (s u) = u := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x f =>
      rw [hs, ← mul_one x, ← one_mul (e (baseFunction f)), ← Algebra.TensorProduct.tmul_mul_tmul,
        map_mul, toGraphRight_base, toGraphRight_tmul_one, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
  have hΨI : ∀ z, Ψ z = 0 ↔ z ∈ momentIdeal X T := toGraphRight_eq_zero_iff X he
  have hsec : ∀ z, z - s (Ψ z) ∈ d.zeroFibreIdeal := fun z ↦ by
    rw [← hI, ← hΨI, map_sub, hΨs, sub_self]
  have hcomp : ∀ g h : G.Point,
      toConv (h.comp (leftShift (pointInv g))) = (toConv g)⁻¹ * toConv h := fun g h ↦
    WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_leftShift_pointInv g h f)
  have hact : ∀ g z, Ψ (d.act g z) =
      Algebra.TensorProduct.map (a.act g) (leftShift (pointInv g)) (Ψ z) := fun g z ↦ by
    refine DFunLike.congr_fun (productCotangent_algHom_ext e (F := Ψ.comp (d.act g))
      (F' := (Algebra.TensorProduct.map (a.act g) (leftShift (pointInv g))).comp Ψ)
      (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
    · simp only [AlgHom.comp_apply, d, HamiltonianAction.tensor_act,
        Algebra.TensorProduct.map_tmul, map_one,
        show tL.act g (e (baseFunction f)) = _ from he.act_left_base g f, Ψ, toGraphRight_base]
    · simp only [AlgHom.comp_apply, d, HamiltonianAction.tensor_act,
        Algebra.TensorProduct.map_tmul, map_one,
        show tL.act g (e (fibreFunction η)) = _ from he.act_left_fibre g η, Ψ, toGraphRight_fibre]
      refine evalPoint_ext fun h ↦ ?_
      rw [evalPoint_map, hν, hν, map_neg, a.act_act]
      refine congrArg (fun p ↦ -a.act p _) (congrArg ofConv ?_)
      rw [hcomp, mul_inv_cancel_left]
    · simp only [AlgHom.comp_apply, d, HamiltonianAction.tensor_act,
        Algebra.TensorProduct.map_tmul, map_one, Ψ, toGraphRight_tmul_one]
  let ev := evalPoint X.carrier (unitPoint (G := G))
  let π : invariantsModulo X T (momentIdeal X T) →ₐ[ℂ] X.carrier :=
    (ev.comp Ψ).comp (Subalgebra.val _)
  have hfix : ∀ (z : invariantsModulo X T (momentIdeal X T)) h,
      evalPoint _ h (Ψ z.1) = a.act h (π z) := fun z h ↦ by
    have h0 : Ψ (d.act h z.1) = Ψ z.1 := by
      rw [← sub_eq_zero, ← map_sub, hΨI, ← hd]
      exact z.2 () h
    conv_lhs => rw [← h0, hact, evalPoint_map]
    refine congrArg (fun p ↦ a.act h (evalPoint _ p (Ψ z.1))) ?_
    refine WithConv.toConv_injective ?_
    rw [hcomp, inv_mul_cancel]
    rfl
  have key : ∀ w x, (∀ h, evalPoint _ h (Ψ w) = a.act h x) →
      ∃ r : invariantsModulo X T (momentIdeal X T), r.1 = w ∧ π r = x := fun w x hw ↦ by
    refine ⟨⟨w, fun k g ↦ ?_⟩, rfl, ?_⟩
    · rw [← hΨI, map_sub, sub_eq_zero, show diagonalAct X T k g = d.act g from hd g, hact]
      refine evalPoint_ext fun h ↦ ?_
      rw [evalPoint_map, hw, hw, a.act_act]
      refine congrArg (fun p ↦ a.act p x) (congrArg ofConv ?_)
      rw [hcomp, mul_inv_cancel_left]
    · exact (hw _).trans (a.act_unitPoint x)
  have hcl : ∀ z : invariantsModulo X T (momentIdeal X T),
      Ideal.Quotient.mk d.zeroFibreIdeal z.1 ∈ d.reducedAlgebra := fun z ↦
    d.mk_mem_reducedAlgebra.mpr fun g ↦ by rw [← hd, ← hI]; exact z.2 () g
  have hev : ∀ u v, ev (Ψ ((X.poisson.tensorProduct T.poisson).bracket (s u) (s v))) =
      X.poisson.bracket (ev u) (ev v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul x f =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul x' f' =>
        simp only [hs, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
          he.bracket_base, tmul_zero, add_zero]
        rw [show e (baseFunction f) * e (baseFunction f') = e (baseFunction (f * f')) by
          simp [← map_mul], ← hs, hΨs]
        simp [ev, smul_smul, mul_comm]
  have hleft : ∀ (g : G₁.Point) (z : invariantsModulo X T (momentIdeal X T)),
      ∃ r : invariantsModulo X T (momentIdeal X T),
        r.1 = Algebra.TensorProduct.map (x₁.act g) (AlgHom.id ℂ _) z.1 ∧
          π r = x₁.act g (π z) := fun g z ↦ by
    refine key _ _ fun h ↦ ?_
    have hF : Ψ (Algebra.TensorProduct.map (x₁.act g) (AlgHom.id ℂ _) z.1) =
        Algebra.TensorProduct.map (x₁.act g) (AlgHom.id ℂ _) (Ψ z.1) := by
      refine DFunLike.congr_fun (productCotangent_algHom_ext e
        (F := Ψ.comp (Algebra.TensorProduct.map (x₁.act g) (AlgHom.id ℂ _)))
        (F' := (Algebra.TensorProduct.map (x₁.act g) (AlgHom.id ℂ _)).comp Ψ)
        (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z.1
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          Ψ, toGraphRight_base]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          Ψ, toGraphRight_fibre]
        refine evalPoint_ext fun h ↦ ?_
        rw [evalPoint_map, AlgHom.comp_id, hν, map_neg, ← xc,
          show x₁.act g (a.comoment η) = a.comoment η from
            X.act_comoment (.inl ()) (.inr ()) (by simp) g η]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, Ψ,
          toGraphRight_tmul_one]
    refine (congrArg (evalPoint _ h) hF).trans ?_
    rw [evalPoint_map, AlgHom.comp_id, hfix]
    exact (xc _ _ _).symm
  have hright : ∀ (g : G.Point) (z : invariantsModulo X T (momentIdeal X T)),
      ∃ r : invariantsModulo X T (momentIdeal X T),
        r.1 = Algebra.TensorProduct.map (AlgHom.id ℂ _) (tR.act g) z.1 ∧
          π r = a.act g (π z) := fun g z ↦ by
    refine key _ _ fun h ↦ ?_
    have hr : toConv (h.comp (rightShift g)) = toConv h * toConv g :=
      WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_rightShift g h f)
    have hF : Ψ (Algebra.TensorProduct.map (AlgHom.id ℂ _) (tR.act g) z.1) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) (rightShift g) (Ψ z.1) := by
      refine DFunLike.congr_fun (productCotangent_algHom_ext e
        (F := Ψ.comp (Algebra.TensorProduct.map (AlgHom.id ℂ _) (tR.act g)))
        (F' := (Algebra.TensorProduct.map (AlgHom.id ℂ _) (rightShift g)).comp Ψ)
        (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z.1
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
          show tR.act g (e (baseFunction f)) = _ from he.act_right_base g f, Ψ,
          toGraphRight_base]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
          show tR.act g (e (fibreFunction η)) = _ from he.act_right_fibre g η, Ψ,
          toGraphRight_fibre]
        refine evalPoint_ext fun k ↦ ?_
        rw [evalPoint_map, AlgHom.id_apply, hν, hν, ← a.act_comoment_adjoint, a.act_act]
        refine congrArg (fun p ↦ -a.act p _) (congrArg ofConv ?_)
        exact (WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_rightShift g k f)).symm
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          Ψ, toGraphRight_tmul_one]
    refine (congrArg (evalPoint _ h) hF).trans ?_
    rw [evalPoint_map, AlgHom.id_apply, hfix]
    refine Eq.trans ?_ (a.act_act h g (π z)).symm
    exact congrArg (fun p ↦ a.act p (π z)) (congrArg ofConv hr)
  have hmr : ∀ ξ : G.LieAlg, ∃ r : invariantsModulo X T (momentIdeal X T),
      r.1 = 1 ⊗ₜ tR.comoment ξ ∧ π r = a.comoment ξ := fun ξ ↦ key _ _ fun h ↦ by
    rw [show tR.comoment ξ = -e (fibreFunction ξ) from he.comoment_right ξ, tmul_neg, map_neg,
      map_neg]
    simp only [Ψ, toGraphRight_fibre, hν, neg_neg]
  refine ⟨π, fun x ↦ ?_, fun z ↦ ?_, fun z w ↦ ?_, fun _ g z ↦ hleft g z,
    fun _ g z ↦ hright g z, fun i ξ ↦ ?_, fun _ ξ ↦ hmr ξ⟩
  · obtain ⟨r, -, hr⟩ := key (s (a.coaction.coact x)) x fun h ↦ by
      rw [hΨs]
      exact a.evalPoint_coact h x
    exact ⟨r, hr⟩
  · rw [← hΨI]
    exact ⟨fun h ↦ evalPoint_ext fun g ↦ by rw [hfix, h, map_zero, map_zero],
      fun h ↦ show ev (Ψ z.1) = 0 by rw [h, map_zero]⟩
  · have hb := d.mk_bracket_congr (hcl z) (hcl w)
      (Ideal.Quotient.eq.mpr (hsec z.1)) (Ideal.Quotient.eq.mpr (hsec w.1))
    refine ⟨⟨_, fun k g ↦ ?_⟩, rfl, ?_⟩
    · rw [show diagonalAct X T k g = d.act g from hd g]
      refine (SetLike.ext_iff.mp hI _).mpr ?_
      exact d.mk_mem_reducedAlgebra.mp (d.mk_bracket_mem (hcl z) (hcl w)) g
    · rw [Ideal.Quotient.eq, ← hI, ← hΨI, map_sub, sub_eq_zero] at hb
      exact (congrArg ev hb).trans (hev _ _)
  · refine key _ _ fun h ↦ ?_
    show evalPoint _ h (Ψ (x₁.comoment ξ ⊗ₜ 1)) = a.act h (x₁.comoment ξ)
    rw [toGraphRight_tmul_one, evalPoint_tmul, map_one, one_smul]
    exact (X.act_comoment (.inr ()) (.inl ()) (by simp) h ξ).symm

end HamiltonianAlgebra
