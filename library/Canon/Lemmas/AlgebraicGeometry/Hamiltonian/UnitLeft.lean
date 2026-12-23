/-
The cotangent bundle is a left identity for composition.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.FurtherNotions.Hamiltonian.Outer

/-!
# The left unit law

For a trivialisation of `T = T*G` the zero fibre of the moment map of the middle copy of `G` on
`T × X` is `X × G`, through `(g, x) ↦ ((g, μ x), x)`.  A function on it invariant under `G` is
determined by its restriction to the unit, and every function on `X` occurs.

## Main results

* `HamiltonianAlgebra.isSubquotient_cotangent_left`: `X` is a quotient of the functions on the
  product, by restriction to the unit.
* `HamiltonianAlgebra.isComposite_cotangent_left`: `X` is the composite of `T*G` and `X`.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule WithConv ComplexAlgebraicGroup

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup} {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

/-- An algebra map out of the product of a trivialised cotangent bundle with `X` is determined
on base, fibre and `X`. -/
theorem cotangentProduct_algHom_ext (e : G.CotangentFunctions ≃ₐ[ℂ] A)
    {F F' : A ⊗[ℂ] B →ₐ[ℂ] C}
    (hf : ∀ f, F (e (baseFunction f) ⊗ₜ 1) = F' (e (baseFunction f) ⊗ₜ 1))
    (hη : ∀ η, F (e (fibreFunction η) ⊗ₜ 1) = F' (e (fibreFunction η) ⊗ₜ 1))
    (hx : ∀ x, F (1 ⊗ₜ x) = F' (1 ⊗ₜ x)) : F = F' := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun t ↦ ?_) (AlgHom.ext hx)
  have := cotangentFunctions_algHom_ext
    (F := (F.comp Algebra.TensorProduct.includeLeft).comp e.toAlgHom)
    (F' := (F'.comp Algebra.TensorProduct.includeLeft).comp e.toAlgHom) hf hη
  simpa using DFunLike.congr_fun this (e.symm t)

/-- Restriction to `X × G` along `(g, x) ↦ ((g, μ x), x)`, where `φ` is the comoment map. -/
def toGraph (e : G.CotangentFunctions ≃ₐ[ℂ] A) (φ : G.LieAlg →ₗ[ℂ] B) :
    A ⊗[ℂ] B →ₐ[ℂ] B ⊗[ℂ] G.functions :=
  Algebra.TensorProduct.productMap
    ((Algebra.TensorProduct.productMap Algebra.TensorProduct.includeRight
      (SymmetricAlgebra.lift
        ((Algebra.TensorProduct.includeLeft : B →ₐ[ℂ] B ⊗[ℂ] G.functions).toLinearMap ∘ₗ
          φ))).comp e.symm.toAlgHom)
    Algebra.TensorProduct.includeLeft

variable (e : G.CotangentFunctions ≃ₐ[ℂ] A) (φ : G.LieAlg →ₗ[ℂ] B)

/-- The restriction of a function on the group. -/
@[simp]
theorem toGraph_base (f : G.functions) : toGraph e φ (e (baseFunction f) ⊗ₜ 1) = 1 ⊗ₜ f := by
  simp [toGraph]

/-- The restriction of a fibre coordinate. -/
@[simp]
theorem toGraph_fibre (η : G.LieAlg) : toGraph e φ (e (fibreFunction η) ⊗ₜ 1) = φ η ⊗ₜ 1 := by
  simp [toGraph]

/-- The restriction of a function on `X`. -/
@[simp]
theorem toGraph_one_tmul (x : B) : toGraph e φ (1 ⊗ₜ x) = x ⊗ₜ 1 := by
  simp [toGraph]

/-- The restriction, evaluated at a point. -/
theorem evalPoint_toGraph (g : G.Point) (c : G.CotangentFunctions) :
    evalPoint B g (toGraph e φ (e c ⊗ₜ 1)) = SymmetricAlgebra.lift φ (restrictFibre g c) := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := ((evalPoint B g).comp (toGraph e φ)).comp
      (Algebra.TensorProduct.includeLeft.comp e.toAlgHom))
    (F' := (SymmetricAlgebra.lift φ).comp (restrictFibre g)) (fun f ↦ ?_) fun η ↦ ?_) c
  · simp [restrictFibre]
  · simp [restrictFibre]

end ComplexAlgebraicGroup

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
  {μ : Type} {c : μ → ComplexAlgebraicGroup}

omit [Algebra.Smooth ℂ G.functions] in
/-- The restriction to `X × G` vanishes exactly on the ideal of the zero fibre: the zero fibre
of `T*G × X` is `X × G`. -/
theorem toGraph_eq_zero_iff
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (he : T.IsCotangentTrivialization e)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c))
    (z : T.carrier ⊗[ℂ] X.carrier) :
    toGraph e (X.action (.inl ())).comoment z = 0 ↔ z ∈ momentIdeal T X := by
  let tR : HamiltonianAction T.poisson G := T.action (.inr ())
  let a : HamiltonianAction X.poisson G := X.action (.inl ())
  let d := tR.tensor a
  have hI : momentIdeal T X = d.zeroFibreIdeal :=
    congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  let Ψ := toGraph e a.comoment
  let s : X.carrier ⊗[ℂ] G.functions →ₐ[ℂ] T.carrier ⊗[ℂ] X.carrier :=
    (Algebra.TensorProduct.map (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
      (AlgHom.id ℂ _)).comp (Algebra.TensorProduct.comm ℂ _ _).toAlgHom
  have hs : ∀ x f, s (x ⊗ₜ f) = e (baseFunction f) ⊗ₜ x := fun x f ↦ rfl
  have hgen : ∀ η, e (fibreFunction η) ⊗ₜ 1 - 1 ⊗ₜ a.comoment η ∈ d.zeroFibreIdeal := fun η ↦ by
    have h : d.comoment η ∈ d.zeroFibreIdeal := Ideal.subset_span ⟨η, rfl⟩
    rw [HamiltonianAction.tensor_comoment, show tR.comoment η = -e (fibreFunction η) from
      he.comoment_right η, neg_tmul, ← neg_mem_iff] at h
    simpa [sub_eq_add_neg, add_comm] using h
  have hsec : ∀ z, z - s (Ψ z) ∈ d.zeroFibreIdeal := fun z ↦ by
    rw [← Ideal.Quotient.eq]
    refine (DFunLike.congr_fun (cotangentProduct_algHom_ext e
      (F := ((Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal).comp s).comp Ψ)
      (F' := Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal)
      (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z).symm
    · simp [Ψ, hs]
    · simp only [AlgHom.comp_apply, Ψ, toGraph_fibre, hs, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.mpr ?_).symm
      rw [show baseFunction (1 : G.functions) = 1 from rfl, map_one]
      exact hgen η
    · simp only [AlgHom.comp_apply, Ψ, toGraph_one_tmul, hs, Ideal.Quotient.mkₐ_eq_mk]
      rw [show baseFunction (1 : G.functions) = 1 from rfl, map_one]
  show Ψ z = 0 ↔ _
  rw [hI]
  refine ⟨fun h ↦ by simpa [h] using hsec z, fun h ↦ ?_⟩
  refine (Ideal.span_le.mpr ?_ : d.zeroFibreIdeal ≤ RingHom.ker Ψ) h
  rintro _ ⟨η, rfl⟩
  show Ψ _ = 0
  rw [HamiltonianAction.tensor_comoment, show tR.comoment η = -e (fibreFunction η) from
    he.comoment_right η, neg_tmul, map_add, map_neg, toGraph_fibre, toGraph_one_tmul,
    neg_add_cancel]

open FurtherNotions.Hamiltonian in
/-- For a trivialised cotangent bundle `T*G`, restriction to the unit of `G` makes `X` a quotient of
the functions on the product that are invariant on the zero fibre. -/
theorem isSubquotient_cotangent_left
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (he : T.IsCotangentTrivialization e)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c)) :
    IsSubquotient (outer T X) X (momentIdeal T X) (invariantsModulo T X (momentIdeal T X))
      (((evalPoint X.carrier (unitPoint (G := G))).comp
        (toGraph e (X.action (.inl ())).comoment)).comp
          (invariantsModulo T X (momentIdeal T X)).val) := by
  let tL : HamiltonianAction T.poisson G := T.action (.inl ())
  let tR : HamiltonianAction T.poisson G := T.action (.inr ())
  let a : HamiltonianAction X.poisson G := X.action (.inl ())
  let x₂ : ∀ m, HamiltonianAction X.poisson (c m) := fun m ↦ X.action (.inr m)
  have xc : ∀ m g h u, a.act g ((x₂ m).act h u) = (x₂ m).act h (a.act g u) :=
    fun m g h u ↦ X.act_comm (.inl ()) (.inr m) Sum.inl_ne_inr g h u
  let d := tR.tensor a
  have hI : momentIdeal T X = d.zeroFibreIdeal :=
    congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  have hd : ∀ g, diagonalAct T X () g = d.act g := fun g ↦ (tR.tensor_act a g).symm
  let Ψ := toGraph e a.comoment
  let s : X.carrier ⊗[ℂ] G.functions →ₐ[ℂ] T.carrier ⊗[ℂ] X.carrier :=
    (Algebra.TensorProduct.map (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
      (AlgHom.id ℂ _)).comp (Algebra.TensorProduct.comm ℂ _ _).toAlgHom
  have hs : ∀ x f, s (x ⊗ₜ f) = e (baseFunction f) ⊗ₜ x := fun x f ↦ rfl
  have hΨs : ∀ u, Ψ (s u) = u := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x f =>
      rw [hs, ← mul_one (e (baseFunction f)), ← one_mul x, ← Algebra.TensorProduct.tmul_mul_tmul,
        map_mul, toGraph_base, toGraph_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]
  have hΨI : ∀ z, Ψ z = 0 ↔ z ∈ momentIdeal T X := toGraph_eq_zero_iff he X
  have hsec : ∀ z, z - s (Ψ z) ∈ d.zeroFibreIdeal := fun z ↦ by
    rw [← hI, ← hΨI, map_sub, hΨs, sub_self]
  have hact : ∀ g z, Ψ (d.act g z) =
      Algebra.TensorProduct.map (a.act g) (rightShift g) (Ψ z) := fun g z ↦ by
    refine DFunLike.congr_fun (cotangentProduct_algHom_ext e (F := Ψ.comp (d.act g))
      (F' := (Algebra.TensorProduct.map (a.act g) (rightShift g)).comp Ψ)
      (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
    · simp only [AlgHom.comp_apply, d, HamiltonianAction.tensor_act,
        Algebra.TensorProduct.map_tmul, map_one,
        show tR.act g (e (baseFunction f)) = _ from he.act_right_base g f, Ψ, toGraph_base]
    · simp only [AlgHom.comp_apply, d, HamiltonianAction.tensor_act,
        Algebra.TensorProduct.map_tmul, map_one,
        show tR.act g (e (fibreFunction η)) = _ from he.act_right_fibre g η, Ψ, toGraph_fibre,
        HamiltonianAction.act_comoment_adjoint]
    · simp only [AlgHom.comp_apply, d, HamiltonianAction.tensor_act,
        Algebra.TensorProduct.map_tmul, map_one, Ψ, toGraph_one_tmul]
  let ev := evalPoint X.carrier (unitPoint (G := G))
  let π : invariantsModulo T X (momentIdeal T X) →ₐ[ℂ] X.carrier :=
    (ev.comp Ψ).comp (Subalgebra.val _)
  have hfix : ∀ (z : invariantsModulo T X (momentIdeal T X)) h,
      evalPoint _ h (Ψ z.1) = a.act (pointInv h) (π z) := fun z h ↦ by
    have h0 : Ψ (d.act (pointInv h) z.1) = Ψ z.1 := by
      rw [← sub_eq_zero, ← map_sub, hΨI, ← hd]
      exact z.2 () (pointInv h)
    conv_lhs => rw [← h0, hact, evalPoint_map]
    refine congrArg (fun p ↦ a.act (pointInv h) (evalPoint _ p (Ψ z.1))) ?_
    refine AlgHom.ext fun f ↦ ?_
    rw [AlgHom.comp_apply, apply_rightShift, toConv_pointInv, mul_inv_cancel]
    rfl
  have key : ∀ w x, (∀ h, evalPoint _ h (Ψ w) = a.act (pointInv h) x) →
      ∃ r : invariantsModulo T X (momentIdeal T X), r.1 = w ∧ π r = x := fun w x hw ↦ by
    refine ⟨⟨w, fun k g ↦ ?_⟩, rfl, ?_⟩
    · rw [← hΨI, map_sub, sub_eq_zero, show diagonalAct T X k g = d.act g from hd g, hact]
      refine evalPoint_ext fun h ↦ ?_
      rw [evalPoint_map, hw, hw, HamiltonianAction.act_act]
      refine congrArg (fun p ↦ a.act p x) ?_
      have : toConv (h.comp (rightShift g)) = toConv h * toConv g :=
        WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_rightShift g h f)
      refine congrArg ofConv ?_
      show toConv g * (toConv (h.comp (rightShift g)))⁻¹ = (toConv h)⁻¹
      rw [this, mul_inv_rev, mul_inv_cancel_left]
    · show ev (Ψ w) = x
      rw [show ev (Ψ w) = a.act (pointInv unitPoint) x from hw _,
        show pointInv (unitPoint (G := G)) = unitPoint from congrArg ofConv (inv_one)]
      exact a.act_unitPoint x
  have hcl : ∀ z : invariantsModulo T X (momentIdeal T X),
      Ideal.Quotient.mk d.zeroFibreIdeal z.1 ∈ d.reducedAlgebra := fun z ↦
    d.mk_mem_reducedAlgebra.mpr fun g ↦ by rw [← hd, ← hI]; exact z.2 () g
  have hev : ∀ u v, ev (Ψ ((T.poisson.tensorProduct X.poisson).bracket (s u) (s v))) =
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
          he.bracket_base, zero_tmul, zero_add]
        rw [show e (baseFunction f) * e (baseFunction f') = e (baseFunction (f * f')) by
          simp [← map_mul], ← hs, hΨs]
        simp [ev, smul_smul, mul_comm]
  have hleft : ∀ (g : G.Point) (z : invariantsModulo T X (momentIdeal T X)),
      ∃ r : invariantsModulo T X (momentIdeal T X),
        r.1 = Algebra.TensorProduct.map (tL.act g) (AlgHom.id ℂ _) z.1 ∧
          π r = a.act g (π z) := fun g z ↦ by
    refine key _ _ fun h ↦ ?_
    have hF : Ψ (Algebra.TensorProduct.map (tL.act g) (AlgHom.id ℂ _) z.1) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) (leftShift (pointInv g)) (Ψ z.1) := by
      refine DFunLike.congr_fun (cotangentProduct_algHom_ext e
        (F := Ψ.comp (Algebra.TensorProduct.map (tL.act g) (AlgHom.id ℂ _)))
        (F' := (Algebra.TensorProduct.map (AlgHom.id ℂ _) (leftShift (pointInv g))).comp Ψ)
        (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z.1
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
          show tL.act g (e (baseFunction f)) = _ from he.act_left_base g f, Ψ, toGraph_base]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          show tL.act g (e (fibreFunction η)) = _ from he.act_left_fibre g η, Ψ, toGraph_fibre]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          Ψ, toGraph_one_tmul]
    refine (congrArg (evalPoint _ h) hF).trans ?_
    rw [evalPoint_map, AlgHom.id_apply, hfix]
    refine Eq.trans ?_ (a.act_act (pointInv h) g (π z)).symm
    refine congrArg (fun p ↦ a.act p (π z)) (congrArg ofConv ?_)
    have : toConv (h.comp (leftShift (pointInv g))) = (toConv g)⁻¹ * toConv h :=
      WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_leftShift_pointInv g h f)
    show (toConv (h.comp (leftShift (pointInv g))))⁻¹ = (toConv h)⁻¹ * toConv g
    rw [this, mul_inv_rev, inv_inv]
  have hright : ∀ m (g : (c m).Point) (z : invariantsModulo T X (momentIdeal T X)),
      ∃ r : invariantsModulo T X (momentIdeal T X),
        r.1 = Algebra.TensorProduct.map (AlgHom.id ℂ _) ((x₂ m).act g) z.1 ∧
          π r = (x₂ m).act g (π z) := fun m g z ↦ by
    refine key _ _ fun h ↦ ?_
    have hF : Ψ (Algebra.TensorProduct.map (AlgHom.id ℂ _) ((x₂ m).act g) z.1) =
        Algebra.TensorProduct.map ((x₂ m).act g) (AlgHom.id ℂ _) (Ψ z.1) := by
      refine DFunLike.congr_fun (cotangentProduct_algHom_ext e
        (F := Ψ.comp (Algebra.TensorProduct.map (AlgHom.id ℂ _) ((x₂ m).act g)))
        (F' := (Algebra.TensorProduct.map ((x₂ m).act g) (AlgHom.id ℂ _)).comp Ψ)
        (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z.1
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          Ψ, toGraph_base]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
          Ψ, toGraph_fibre]
        rw [show (x₂ m).act g (a.comoment η) = a.comoment η from
          X.act_comoment (.inr m) (.inl ()) Sum.inr_ne_inl g η]
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
          Ψ, toGraph_one_tmul]
    refine (congrArg (evalPoint _ h) hF).trans ?_
    rw [evalPoint_map, AlgHom.comp_id, hfix]
    exact (xc _ _ _ _).symm
  refine isSubquotient_outer_iff.2 ⟨fun x ↦ ?_, fun z ↦ ?_, fun z w _ _ ↦ ?_,
    fun _ g z ↦ hleft g z, hright, fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩
  · obtain ⟨r, -, hr⟩ := key (s (Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (antipodeAlgHom ℂ G.functions) (a.coaction.coact x))) x fun h ↦ by
        rw [hΨs, evalPoint_map, AlgHom.id_apply]
        exact a.evalPoint_coact _ x
    exact ⟨r, r.2, hr⟩
  · rw [← hΨI]
    exact ⟨fun h ↦ evalPoint_ext fun g ↦ by rw [hfix, h, map_zero, map_zero],
      fun h ↦ show ev (Ψ z.1) = 0 by rw [h, map_zero]⟩
  · have hb := d.mk_bracket_congr (hcl z) (hcl w)
      (Ideal.Quotient.eq.mpr (hsec z.1)) (Ideal.Quotient.eq.mpr (hsec w.1))
    refine ⟨⟨_, fun k g ↦ ?_⟩, rfl, ?_⟩
    · rw [show diagonalAct T X k g = d.act g from hd g]
      refine (SetLike.ext_iff.mp hI _).mpr ?_
      exact d.mk_mem_reducedAlgebra.mp (d.mk_bracket_mem (hcl z) (hcl w)) g
    · rw [Ideal.Quotient.eq, ← hI, ← hΨI, map_sub, sub_eq_zero] at hb
      exact (congrArg ev hb).trans (hev _ _)
  · refine key _ _ fun h ↦ ?_
    show evalPoint _ h (Ψ (tL.comoment ξ ⊗ₜ 1)) = a.act (pointInv h) (a.comoment ξ)
    rw [← e.apply_symm_apply (tL.comoment ξ), evalPoint_toGraph,
      show restrictFibre h (e.symm (tL.comoment ξ)) = _ from he.comoment_left h ξ,
      SymmetricAlgebra.lift_ι_apply]
    exact (a.act_comoment_adjoint (pointInv h) ξ).symm
  · refine key _ _ fun h ↦ ?_
    show evalPoint _ h (Ψ (1 ⊗ₜ (x₂ m).comoment ξ)) = a.act (pointInv h) ((x₂ m).comoment ξ)
    rw [toGraph_one_tmul, evalPoint_tmul, map_one, one_smul]
    exact (X.act_comoment (.inl ()) (.inr m) Sum.inl_ne_inr _ ξ).symm

/-- The cotangent bundle is a left identity for composition. -/
theorem isComposite_cotangent_left
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
    (hT : T.IsCotangent)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c)) :
    IsComposite T X X :=
  hT.elim fun _ he ↦ FurtherNotions.Hamiltonian.isComposite_iff.2 ⟨_, isSubquotient_cotangent_left he X⟩

end HamiltonianAlgebra
