/-
Affine Hamiltonian schemes of two groups and of their product.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.FurtherTheorems.MooreTachikawa.Action

/-!
# Affine Hamiltonian schemes of a product of two groups

A Hamiltonian algebra for two groups has two commuting Hamiltonian actions, each of which fixes the
comoment map of the other.  This is the same as one Hamiltonian action of the product group.

## Main definitions

* `HamiltonianAlgebra.productAction`: the action of the product of the two groups.

## Main results

* `HamiltonianAlgebra.bijective_productAction`: Hamiltonian algebras for two groups are the Poisson
  algebras with a Hamiltonian action of the product group.
* `HamiltonianAlgebra.isomorphic_iff_productAction`: isomorphisms are those of the product group.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv

namespace FurtherTheorems.MooreTachikawa

variable {G H : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
  {P : PoissonAlgebra ℂ A}

/-- The inclusion of the first factor of a product of groups, on functions. -/
def inl (G H : ComplexAlgebraicGroup) : (prodGroup G H).functions →ₐc[ℂ] G.functions :=
  (Bialgebra.TensorProduct.rid ℂ ℂ G.functions : _ →ₐc[ℂ] G.functions).comp
    (Bialgebra.TensorProduct.map (BialgHom.id ℂ G.functions)
      (Bialgebra.counitBialgHom ℂ H.functions))

/-- The inclusion of the second factor of a product of groups, on functions. -/
def inr (G H : ComplexAlgebraicGroup) : (prodGroup G H).functions →ₐc[ℂ] H.functions :=
  (Bialgebra.TensorProduct.lid ℂ H.functions : _ →ₐc[ℂ] H.functions).comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom ℂ G.functions)
      (BialgHom.id ℂ H.functions))

@[simp]
theorem inl_fst (f : G.functions) : inl G H (fst G H f) = f :=
  (congrArg (inl G H) (fst_apply f)).trans <|
    (congrArg (Bialgebra.TensorProduct.rid ℂ ℂ G.functions)
      ((Bialgebra.TensorProduct.map_tmul _ _ f (1 : H.functions)).trans
        (congrArg (f ⊗ₜ[ℂ] ·) (map_one (Bialgebra.counitBialgHom ℂ H.functions))))).trans <|
      (TensorProduct.rid_tmul f (1 : ℂ)).trans (one_smul ℂ f)

@[simp]
theorem inl_snd (f : H.functions) :
    inl G H (snd G H f) = algebraMap ℂ G.functions (Coalgebra.counit f) :=
  (congrArg (inl G H) (snd_apply f)).trans <|
    (congrArg (Bialgebra.TensorProduct.rid ℂ ℂ G.functions)
      ((Bialgebra.TensorProduct.map_tmul _ _ (1 : G.functions) f))).trans <|
      (TensorProduct.rid_tmul (1 : G.functions) (Coalgebra.counit (R := ℂ) f)).trans
        (Algebra.algebraMap_eq_smul_one _).symm

@[simp]
theorem inr_snd (f : H.functions) : inr G H (snd G H f) = f :=
  (congrArg (inr G H) (snd_apply f)).trans <|
    (congrArg (Bialgebra.TensorProduct.lid ℂ H.functions)
      ((Bialgebra.TensorProduct.map_tmul _ _ (1 : G.functions) f).trans
        (congrArg (· ⊗ₜ[ℂ] f) (map_one (Bialgebra.counitBialgHom ℂ G.functions))))).trans <|
      (TensorProduct.lid_tmul f (1 : ℂ)).trans (one_smul ℂ f)

@[simp]
theorem inr_fst (f : G.functions) :
    inr G H (fst G H f) = algebraMap ℂ H.functions (Coalgebra.counit f) :=
  (congrArg (inr G H) (fst_apply f)).trans <|
    (congrArg (Bialgebra.TensorProduct.lid ℂ H.functions)
      ((Bialgebra.TensorProduct.map_tmul _ _ f (1 : H.functions)))).trans <|
      (TensorProduct.lid_tmul (1 : H.functions) (Coalgebra.counit (R := ℂ) f)).trans
        (Algebra.algebraMap_eq_smul_one _).symm

theorem pullPoint_inl (g : G.Point) : pullPoint (inl G H) g = pointMk g unitPoint :=
  prodGroup_algHom_ext (fun f ↦ (congrArg g (inl_fst f)).trans (prodGroupLift_fst _ _ f).symm)
    fun f ↦ (congrArg g (inl_snd f)).trans
      ((g.commutes _).trans (prodGroupLift_snd g (unitPoint : H.Point) f).symm)

theorem pullPoint_inr (h : H.Point) : pullPoint (inr G H) h = pointMk unitPoint h :=
  prodGroup_algHom_ext
    (fun f ↦ (congrArg h (inr_fst f)).trans
      ((h.commutes _).trans (prodGroupLift_fst (unitPoint : G.Point) h f).symm))
    fun f ↦ (congrArg h (inr_snd f)).trans (prodGroupLift_snd _ _ f).symm

theorem pointMk_fst_snd (p : (prodGroup G H).Point) : pointMk (pointFst p) (pointSnd p) = p :=
  prodGroup_algHom_ext (prodGroupLift_fst _ _) (prodGroupLift_snd _ _)

/-- The points of a product multiply componentwise. -/
theorem pointMk_mul (g g' : G.Point) (h h' : H.Point) :
    (toConv (pointMk g h) * toConv (pointMk g' h')).ofConv =
      pointMk (toConv g * toConv g').ofConv (toConv h * toConv h').ofConv := by
  refine (pointMk_fst_snd _).symm.trans (congrArg₂ pointMk ?_ ?_)
  · exact (AlgHom.convMul_comp_bialgHom_distrib _ _ (fst G H)).trans
      (congrArg₂ (fun x y : G.Point ↦ (toConv x * toConv y).ofConv) (pointFst_pointMk g h)
        (pointFst_pointMk g' h'))
  · exact (AlgHom.convMul_comp_bialgHom_distrib _ _ (snd G H)).trans
      (congrArg₂ (fun x y : H.Point ↦ (toConv x * toConv y).ofConv) (pointSnd_pointMk g h)
        (pointSnd_pointMk g' h'))

/-- A tangent vector of a product is determined by its components. -/
theorem lieAlg_ext {ζ ζ' : (prodGroup G H).LieAlg}
    (h : PointDerivation.map (fst G H) ζ = PointDerivation.map (fst G H) ζ')
    (h' : PointDerivation.map (snd G H) ζ = PointDerivation.map (snd G H) ζ') : ζ = ζ' := by
  refine PointDerivation.ext fun u ↦ ?_
  induction u using prodGroup_induction with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul f f' => rw [toForm_fst_mul_snd, toForm_fst_mul_snd, h, h']

theorem map_fst_map_inl (ξ : G.LieAlg) :
    PointDerivation.map (fst G H) (PointDerivation.map (inl G H) ξ) = ξ :=
  PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (inl_fst f)

theorem map_snd_map_inl (ξ : G.LieAlg) :
    PointDerivation.map (snd G H) (PointDerivation.map (inl G H) ξ) = 0 :=
  PointDerivation.ext fun f ↦
    (congrArg (PointDerivation.toForm ℂ G.functions ξ) (inl_snd f)).trans (by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
      rfl)

theorem map_snd_map_inr (η : H.LieAlg) :
    PointDerivation.map (snd G H) (PointDerivation.map (inr G H) η) = η :=
  PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ H.functions η) (inr_snd f)

theorem map_fst_map_inr (η : H.LieAlg) :
    PointDerivation.map (fst G H) (PointDerivation.map (inr G H) η) = 0 :=
  PointDerivation.ext fun f ↦
    (congrArg (PointDerivation.toForm ℂ H.functions η) (inr_fst f)).trans (by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
      rfl)

/-- A tangent vector of a product is the sum of its components. -/
theorem map_inl_add_map_inr (ζ : (prodGroup G H).LieAlg) :
    PointDerivation.map (inl G H) (PointDerivation.map (fst G H) ζ) +
      PointDerivation.map (inr G H) (PointDerivation.map (snd G H) ζ) = ζ :=
  lieAlg_ext (by rw [map_add, map_fst_map_inl, map_fst_map_inr, add_zero])
    (by rw [map_add, map_snd_map_inl, map_snd_map_inr, zero_add])

/-- The restrictions of a Hamiltonian action of a product to the two factors commute. -/
theorem commutingActions_pullAction (c : HamiltonianAction P (prodGroup G H)) :
    CommutingActions (pullAction (inl G H) c) (pullAction (inr G H) c) := by
  refine ⟨fun g h x ↦ ?_, fun g η ↦ ?_, fun h ξ ↦ ?_⟩
  · rw [pullAction_act, pullAction_act, pullPoint_inl, pullPoint_inr, c.act_act, c.act_act,
      pointMk_mul, pointMk_mul, toConv_unitPoint, toConv_unitPoint, mul_one, one_mul, mul_one,
      one_mul]
  · rw [pullAction_act, pullAction_comoment, c.act_comoment_adjoint]
    refine congrArg c.comoment (lieAlg_ext ?_ ?_)
    · rw [map_adjoint, map_fst_map_inr, map_zero]
    · rw [map_adjoint, map_snd_map_inr, pullPoint_inl, show pullPoint (snd G H) _ = unitPoint from
        pointSnd_pointMk g unitPoint]
      exact PointDerivation.adjoint_one η
  · rw [pullAction_act, pullAction_comoment, c.act_comoment_adjoint]
    refine congrArg c.comoment (lieAlg_ext ?_ ?_)
    · rw [map_adjoint, map_fst_map_inl, pullPoint_inr, show pullPoint (fst G H) _ = unitPoint from
        pointFst_pointMk unitPoint h]
      exact PointDerivation.adjoint_one ξ
    · rw [map_adjoint, map_snd_map_inl, map_zero]

/-- Hamiltonian actions with the same points and the same comoment map are equal. -/
theorem hamiltonianAction_ext {a b : HamiltonianAction P G} (h : ∀ g x, a.act g x = b.act g x)
    (h' : ∀ ξ, a.comoment ξ = b.comoment ξ) : a = b := by
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  have hc : a.coaction.coact = b.coaction.coact := LinearMap.ext fun x ↦ evalPoint_ext fun g ↦ by
    rw [a.evalPoint_coact, b.evalPoint_coact, h]
  obtain ⟨⟨ρ, _, _⟩, _, _, _, μ, _, _, _⟩ := a
  obtain ⟨⟨ρ', _, _⟩, _, _, _, μ', _, _, _⟩ := b
  obtain rfl : ρ = ρ' := hc
  obtain rfl : μ = μ' := LinearMap.ext h'
  rfl

/-- A Hamiltonian action of a product is that of its restrictions to the factors. -/
theorem prodAction_pullAction (c : HamiltonianAction P (prodGroup G H)) :
    prodAction (pullAction (inl G H) c) (pullAction (inr G H) c) (commutingActions_pullAction c) =
      c :=
  hamiltonianAction_ext (fun p x ↦ by
    rw [prodAction_act, pullAction_act, pullAction_act, pullPoint_inl, pullPoint_inr, c.act_act,
      pointMk_mul, toConv_unitPoint, toConv_unitPoint, mul_one, one_mul]
    exact congrArg (c.act · x) (pointMk_fst_snd p)) fun ζ ↦ by
    rw [prodAction_comoment, pullAction_comoment, pullAction_comoment, ← map_add,
      map_inl_add_map_inr]

/-- The restriction of the action of a product to the first factor. -/
theorem pullAction_inl_prodAction {a : HamiltonianAction P G} {b : HamiltonianAction P H}
    (hab : CommutingActions a b) : pullAction (inl G H) (prodAction a b hab) = a :=
  hamiltonianAction_ext (fun g x ↦ by
    rw [pullAction_act, prodAction_act, pullPoint_inl, pointFst_pointMk, pointSnd_pointMk,
      b.act_unitPoint]) fun ξ ↦ by
    rw [pullAction_comoment, prodAction_comoment, map_fst_map_inl, map_snd_map_inl, map_zero,
      add_zero]

/-- The restriction of the action of a product to the second factor. -/
theorem pullAction_inr_prodAction {a : HamiltonianAction P G} {b : HamiltonianAction P H}
    (hab : CommutingActions a b) : pullAction (inr G H) (prodAction a b hab) = b :=
  hamiltonianAction_ext (fun g x ↦ by
    rw [pullAction_act, prodAction_act, pullPoint_inr, pointFst_pointMk, pointSnd_pointMk,
      a.act_unitPoint]) fun ξ ↦ by
    rw [pullAction_comoment, prodAction_comoment, map_fst_map_inr, map_snd_map_inr, map_zero,
      zero_add]

end FurtherTheorems.MooreTachikawa

namespace HamiltonianAlgebra

open FurtherTheorems.MooreTachikawa

variable {G₁ G₂ : ComplexAlgebraicGroup}
  (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂))

/-- The Hamiltonian action of the product of the two groups of a Hamiltonian algebra: the points
`(g, h)` act by `g` after `h`, and the comoment map is the sum of the two comoment maps. -/
abbrev productAction : HamiltonianAction X.poisson (prodGroup G₁ G₂) :=
  prodAction (G := G₁) (H := G₂) (X.action (.inl ())) (X.action (.inr ()))
    ⟨X.act_comm (.inl ()) (.inr ()) (by simp), X.act_comoment (.inl ()) (.inr ()) (by simp),
      X.act_comoment (.inr ()) (.inl ()) (by simp)⟩

/-- A point of the product acts by its two components. -/
theorem productAction_act (p : (prodGroup G₁ G₂).Point) (x : X.carrier) :
    X.productAction.act p x =
      (X.action (.inl ())).act (pointFst p) ((X.action (.inr ())).act (pointSnd p) x) :=
  prodAction_act _ _ _ p x

/-- The restriction of the action of the product to the first group. -/
theorem pullAction_inl_productAction :
    pullAction (inl G₁ G₂) X.productAction = X.action (.inl ()) :=
  pullAction_inl_prodAction _

/-- The restriction of the action of the product to the second group. -/
theorem pullAction_inr_productAction :
    pullAction (inr G₁ G₂) X.productAction = X.action (.inr ()) :=
  pullAction_inr_prodAction _

/-- The points of the first group, as points of the product. -/
theorem act_inl (g : G₁.Point) (x : X.carrier) :
    (X.action (.inl ())).act g x = X.productAction.act (pullPoint (inl G₁ G₂) g) x :=
  (congrArg (fun c : HamiltonianAction X.poisson G₁ ↦ c.act g x)
    X.pullAction_inl_productAction).symm.trans (AlgHom.congr_fun (pullAction_act _ _ g) x)

/-- The points of the second group, as points of the product. -/
theorem act_inr (g : G₂.Point) (x : X.carrier) :
    (X.action (.inr ())).act g x = X.productAction.act (pullPoint (inr G₁ G₂) g) x :=
  (congrArg (fun c : HamiltonianAction X.poisson G₂ ↦ c.act g x)
    X.pullAction_inr_productAction).symm.trans (AlgHom.congr_fun (pullAction_act _ _ g) x)

/-- The comoment map of the first group. -/
theorem comoment_inl (ξ : G₁.LieAlg) : (X.action (.inl ())).comoment ξ =
    X.productAction.comoment (PointDerivation.map (inl G₁ G₂) ξ) :=
  (congrArg (fun c : HamiltonianAction X.poisson G₁ ↦ c.comoment ξ)
    X.pullAction_inl_productAction).symm

/-- The comoment map of the second group. -/
theorem comoment_inr (ξ : G₂.LieAlg) : (X.action (.inr ())).comoment ξ =
    X.productAction.comoment (PointDerivation.map (inr G₁ G₂) ξ) :=
  (congrArg (fun c : HamiltonianAction X.poisson G₂ ↦ c.comoment ξ)
    X.pullAction_inr_productAction).symm

/-- **Affine Hamiltonian schemes of a product of two groups.**  A Hamiltonian algebra for the
groups `G₁` and `G₂` is the same as a commutative Poisson algebra with a Hamiltonian action of the
group `G₁ × G₂`, by `HamiltonianAlgebra.productAction`. -/
theorem bijective_productAction : Function.Bijective
    fun X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂) ↦
      (⟨X.carrier, X.commRing, X.algebra, X.poisson, X.productAction⟩ :
        Σ' (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (P : PoissonAlgebra ℂ A),
          HamiltonianAction P (prodGroup G₁ G₂)) := by
  constructor
  · intro X Y h
    have hXl := X.pullAction_inl_productAction
    have hXr := X.pullAction_inr_productAction
    have hYl := Y.pullAction_inl_productAction
    have hYr := Y.pullAction_inr_productAction
    obtain ⟨A, P, α, _, _, _, σ, _, _⟩ := X
    obtain ⟨A', P', α', _, _, _, σ', _, _⟩ := Y
    simp only [PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, PSigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    replace h := eq_of_heq h
    obtain rfl : σ = σ' := funext fun h ↦ h.elim
    obtain rfl : α = α' := funext fun
      | .inl () => hXl.symm.trans ((congrArg (pullAction (inl G₁ G₂)) h).trans hYl)
      | .inr () => hXr.symm.trans ((congrArg (pullAction (inr G₁ G₂)) h).trans hYr)
    rfl
  · rintro ⟨A, i, j, P, c⟩
    have hc := commutingActions_pullAction c
    refine ⟨⟨A, P, fun
      | .inl () => pullAction (inl G₁ G₂) c
      | .inr () => pullAction (inr G₁ G₂) c, ?_, ?_, False.elim, False.elim, fun h ↦ h.elim,
        fun h ↦ h.elim⟩, ?_⟩
    · rintro (_ | _) (_ | _) h g g' x
      exacts [(h rfl).elim, hc.act g g' x, (hc.act g' g x).symm, (h rfl).elim]
    · rintro (_ | _) (_ | _) h g ξ
      exacts [(h rfl).elim, hc.act_comoment g ξ, hc.comoment_act g ξ, (h rfl).elim]
    · exact congrArg (fun c ↦ (⟨A, i, j, P, c⟩ :
        Σ' (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (P : PoissonAlgebra ℂ A),
          HamiltonianAction P (prodGroup G₁ G₂))) (prodAction_pullAction c)

/-- Isomorphisms of affine Hamiltonian schemes of two groups are the Poisson isomorphisms that are
equivariant for the product group and intertwine the comoment maps. -/
theorem isomorphic_iff_productAction
    {X Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂)} :
    X.Isomorphic Y ↔ ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ p a, e (X.productAction.act p a) = Y.productAction.act p (e a)) ∧
      ∀ ζ, e (X.productAction.comoment ζ) = Y.productAction.comoment ζ := by
  rw [isomorphic_iff]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ⟨fun ⟨h, h'⟩ ↦ ⟨fun p a ↦ ?_, fun ζ ↦ ?_⟩,
    fun ⟨h, h'⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [productAction_act, productAction_act]
    exact (h (.inl ()) _ _).trans (congrArg _ (h (.inr ()) _ _))
  · exact (map_add e _ _).trans (congrArg₂ (· + ·) (h' (.inl ()) _) (h' (.inr ()) _))
  · rintro (_ | _) g a
    exacts [(congrArg e (X.act_inl g a)).trans ((h _ a).trans (Y.act_inl g _).symm),
      (congrArg e (X.act_inr g a)).trans ((h _ a).trans (Y.act_inr g _).symm)]
  · rintro (_ | _) ξ
    exacts [(congrArg e (X.comoment_inl ξ)).trans ((h' _).trans (Y.comoment_inl ξ).symm),
      (congrArg e (X.comoment_inr ξ)).trans ((h' _).trans (Y.comoment_inr ξ).symm)]

end HamiltonianAlgebra

end
