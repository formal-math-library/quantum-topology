/-
Opers for tori.
-/
import Canon.Lemmas.ComplementaryLemmas.SplitOper
import Canon.Lemmas.MainEquivalence.Torus.Pinning

/-!
# Opers for tori

For a torus the Borel subgroup is the whole group and there are no roots, so every connection on the
trivial torsor is an oper (`exists_torusOper`).  A map `u` from the curve to the torus gives an
automorphism of the trivial torsor (`gaugeEquiv`).  Inversion of the torus is an automorphism of its
scheme over the curve, but not of the torsor; it changes the sign of the connection form
(`invert_field`).
-/

noncomputable section

open TensorProduct HopfAlgebra RootPairing Coalgebra

universe u v w

namespace ComplementaryLemmas.OperIsomorphism

open TrivialTorsor SplitOper

/-- The derivative of a character of the group along a symmetry of the trivial torsor. -/
theorem field_character {k A H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing H]
    [HopfAlgebra k H] {g : H} (hg : IsGroupLikeElem k g) (x : A ⊗[k] PointDerivation k H)
    (d : Derivation k A A) (a : A) :
    field (x, d) (a ⊗ₜ g) = (d a - a * form x g) ⊗ₜ[k] g := by
  rw [field_apply, Derivation.sub_apply, horizontal_tmul, vertical_apply, translate_tmul,
    hg.comul_eq_tmul_self, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul, sub_tmul]

section Gauge

variable {k : Type u} [Field k] {Z : Type u} {A : Type w} [CommRing A] [Algebra k A]

/-- Linear maps on the functions on the trivial torsor that agree on the characters are equal. -/
theorem ext_character {M : Type*} [AddCommGroup M] [Module k M]
    {f g : A ⊗[k] AddMonoidAlgebra k Z →ₗ[k] M}
    (h : ∀ (a : A) (z : Z), f (a ⊗ₜ AddMonoidAlgebra.single z 1) =
      g (a ⊗ₜ AddMonoidAlgebra.single z 1)) : f = g := by
  refine TensorProduct.ext' fun a p => ?_
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp only [tmul_zero, map_zero]
  | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  | single z c =>
    have h4 : a ⊗ₜ[k] AddMonoidAlgebra.single z c = (c • a) ⊗ₜ AddMonoidAlgebra.single z 1 := by
      rw [smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h4, h]

variable [AddCommGroup Z]

variable (k) in
/-- The gauge transformation by a map from the curve to the torus: it multiplies the character `z`
by the function `u z`. -/
def gaugeHom (u : Multiplicative Z →* Aˣ) :
    A ⊗[k] AddMonoidAlgebra k Z →ₐ[A] A ⊗[k] AddMonoidAlgebra k Z :=
  Algebra.TensorProduct.lift (Algebra.ofId A _)
    (AddMonoidAlgebra.lift k (A ⊗[k] AddMonoidAlgebra k Z) Z
      { toFun z := (u z : A) ⊗ₜ[k] AddMonoidAlgebra.single z.toAdd 1
        map_one' := by rw [map_one]; rfl
        map_mul' y z := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, map_mul, AddMonoidAlgebra.single_mul_single,
            mul_one, toAdd_mul, Units.val_mul] }) fun _ _ => .all _ _

theorem gaugeHom_tmul (u : Multiplicative Z →* Aˣ) (a : A) (z : Z) :
    gaugeHom k u (a ⊗ₜ AddMonoidAlgebra.single z 1) =
      (a * u (.ofAdd z)) ⊗ₜ AddMonoidAlgebra.single z 1 := by
  rw [gaugeHom, Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.lift_single, one_smul]
  change (a ⊗ₜ[k] (1 : AddMonoidAlgebra k Z)) * (_ ⊗ₜ[k] _) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

theorem gaugeHom_gaugeHom {u v : Multiplicative Z →* Aˣ} (h : ∀ z, v z * u z = 1)
    (p : A ⊗[k] AddMonoidAlgebra k Z) : gaugeHom k u (gaugeHom k v p) = p := by
  refine LinearMap.congr_fun (g := LinearMap.id) (f := ((gaugeHom k u).comp
    (gaugeHom k v)).toLinearMap.restrictScalars k) (ext_character fun a z => ?_) p
  change gaugeHom k u (gaugeHom k v _) = _
  rw [gaugeHom_tmul, gaugeHom_tmul, mul_assoc, ← Units.val_mul, h, Units.val_one, mul_one]
  rfl

variable (k) in
/-- The gauge transformation as an automorphism. -/
def gaugeEquiv (u : Multiplicative Z →* Aˣ) :
    A ⊗[k] AddMonoidAlgebra k Z ≃ₐ[A] A ⊗[k] AddMonoidAlgebra k Z :=
  .ofAlgHom (gaugeHom k u) (gaugeHom k u⁻¹)
    (AlgHom.ext (gaugeHom_gaugeHom fun z => inv_mul_cancel (u z)))
    (AlgHom.ext (gaugeHom_gaugeHom fun z => mul_inv_cancel (u z)))

variable (k A Z) in
/-- Inversion of the torus, on the functions on the trivial torsor. -/
def invert : A ⊗[k] AddMonoidAlgebra k Z ≃ₐ[A] A ⊗[k] AddMonoidAlgebra k Z :=
  Algebra.TensorProduct.congr AlgEquiv.refl (AddMonoidAlgebra.domCongr k k (AddEquiv.neg Z))

/-- Inversion of the torus changes the sign of the connection form. -/
theorem invert_field (x : A ⊗[k] PointDerivation k (AddMonoidAlgebra k Z)) (d : Derivation k A A)
    (p : A ⊗[k] AddMonoidAlgebra k Z) :
    invert k Z A (field (x, d) p) = field (-x, d) (invert k Z A p) := by
  have hg (z : Z) : IsGroupLikeElem k (AddMonoidAlgebra.single z (1 : k)) :=
    AddMonoidAlgebra.isGroupLikeElem_single_one z
  have h1 (z : Z) : form x (AddMonoidAlgebra.single (-z) 1) =
      -form x (AddMonoidAlgebra.single z 1) := by
    have h := form_mul x (AddMonoidAlgebra.single z (1 : k)) (AddMonoidAlgebra.single (-z) 1)
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def,
      form_one, (hg z).counit_eq_one, one_smul, (hg (-z)).counit_eq_one, one_smul] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have h2 (a : A) (z : Z) : invert k Z A (a ⊗ₜ AddMonoidAlgebra.single z 1) =
      a ⊗ₜ AddMonoidAlgebra.single (-z) 1 :=
    congrArg (a ⊗ₜ[k] ·) (AddMonoidAlgebra.domCongr_single (R := k) (AddEquiv.neg Z) z (1 : k))
  let φ := (invert k Z A).toLinearMap.restrictScalars k
  have h3 : φ ∘ₗ (field (x, d)).toLinearMap = (field (-x, d)).toLinearMap ∘ₗ φ :=
    ext_character fun a z => by
      change invert k Z A (field _ _) = field _ (invert k Z A _)
      rw [field_character (hg z), h2, h2, field_character (hg (-z)), map_neg, LinearMap.neg_apply,
        h1, neg_neg]
  exact LinearMap.congr_fun h3 p

end Gauge

section Torus

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (Z : Type u) [AddCommGroup Z]
  [Module.Free ℤ Z] [Module.Finite ℤ Z]

/-- The root decomposition of a torus. -/
def torusDecomposition :
    RootDecomposition (BialgHom.id k (AddMonoidAlgebra k Z)) (MainEquivalence.torusDatum Z) where
  rootVec := PEmpty.elim
  surjective := Function.surjective_id
  rootVec_ne_zero i := i.elim
  lie_torus _ i := i.elim
  lie_neg i := i.elim
  span_eq_top := eq_top_iff.2 fun ξ _ => Submodule.mem_sup_left <|
    (range_torusLieHom (BialgHom.id k (AddMonoidAlgebra k Z))).symm ▸
      ⟨ξ, PointDerivation.ext fun a => PointDerivation.toForm_map _ ξ a⟩

attribute [local instance] faithfullyFlat

/-- The trivial torsor of a torus: the Borel subgroup is the torus. -/
def torusStructure (A : Type w) [CommRing A] [Algebra k A] :
    OperStructure (torsor k A (AddMonoidAlgebra k Z))
      ((torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z)) PEmpty.{1} :=
  have := finiteType_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k Z
  have : (MainEquivalence.torusDatum Z).IsReduced := ⟨fun i => i.elim⟩
  operStructure _ _ A ((torusDecomposition k Z).isReductive (MainEquivalence.torusBase Z))
    (.equivOfIsEmpty _ _)

/-- Every connection on the trivial torsor of a torus is an oper. -/
theorem exists_torusOper {A : Type w} [CommRing A] [Algebra k A]
    [Module.Invertible A (Derivation k A A)]
    (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k (AddMonoidAlgebra k Z)) :
    ∃ O : Oper (torsor k A (AddMonoidAlgebra k Z))
      ((torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z)) PEmpty.{1},
      O.toHConnection = connection 1 s ∧ O.bBundle = torusStructure k Z A := by
  have := finiteType_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k Z
  have : (MainEquivalence.torusDatum Z).IsReduced := ⟨fun i => i.elim⟩
  exact (exists_hOper_iff _ _ _ _ 1 s).2 ⟨fun ξ ↦ Coefficients.mem_baseChange_iff.2 fun j ↦
    (RootFiltration.mem_torusRootSpan_iff _).2 fun i ↦ i.elim, fun i ↦ i.elim⟩

/-- The reduction of the trivial torsor of a torus to the torus itself is the whole torsor. -/
theorem ideal_torusStructure (A : Type w) [CommRing A] [Algebra k A] :
    (torusStructure k Z A).ideal = ⊥ := by
  have := finiteType_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k Z
  have : (MainEquivalence.torusDatum Z).IsReduced := ⟨fun i => i.elim⟩
  have h : (torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z) = ⊥ := by
    refine le_bot_iff.1 (((torusDecomposition k Z).borelIdeal_le_ker
      (torusDecomposition k Z).minimal_isTorus_ker.prop _).trans_eq ?_)
    exact (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id
  refine (RingHom.injective_iff_ker_eq_bot _).1 (Module.Flat.lTensor_preserves_injective_linearMap
    (M := A) (Submodule.mkQ ((torusDecomposition k Z).borelIdeal
      (MainEquivalence.torusBase Z)) |>.restrictScalars k) ?_)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_restrictScalars, Submodule.ker_mkQ, h]
  rfl

end Torus

end ComplementaryLemmas.OperIsomorphism
