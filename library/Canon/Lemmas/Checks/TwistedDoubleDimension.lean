import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.TensorCat.ComponentFPdimBound
import Canon.Lemmas.TensorCat.Equivalence.SameModularData
import Canon.Lemmas.TensorCat.MignardSchauenburg.OrderFiftyFive
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.Lemmas.TwistedQuantumDouble.CenterEquivalence

/-!
# The representations of a twisted quantum double are an integral modular category

* `Checks.TwistedDouble.finrank_eq_FPdim`: the Frobenius–Perron dimension of a representation of
  `D^ω G` is the dimension of its vector space.
* `Checks.TwistedDouble.exists_isModularTensorCategory`: the representations of `D^ω G` are a
  modular category in which the quantum dimension of an object is the dimension of its vector space,
  so an integer.
-/

universe u

namespace Checks.TwistedDouble

open CategoryTheory MonoidalCategory groupCohomology TensorCat TwistedQuantumDouble

section Dimension

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

/-- The dimension of a direct sum of representations is the sum of the dimensions. -/
theorem finrank_decomposition {I : Type*} {X : I → Rep ω hω} {Z : Rep ω hω}
    (D : Semisimple.Decomposition X Z) :
    Module.finrank k Z.carrier = ∑ j, Module.finrank k (X (D.idx j)).carrier := by
  classical
  have h (i j : Fin D.n) (v : (X (D.idx i)).carrier) :
      (D.π j).1 ((D.ι i).1 v) = if hij : i = j then hij ▸ v else 0 := by
    split_ifs with hij
    · subst hij
      exact LinearMap.congr_fun (congrArg Subtype.val (D.ι_π i)) v
    · exact LinearMap.congr_fun (congrArg Subtype.val (D.ι_π_ne i j hij)) v
  let e : Z.carrier ≃ₗ[k] ∀ j, (X (D.idx j)).carrier :=
    { toLinearMap := LinearMap.pi fun j => (D.π j).1
      invFun := fun f => ∑ j, (D.ι j).1 (f j)
      left_inv := fun v => by
        have ht := congrArg (fun f => (RepObj.intertwiners Z Z).subtype f v) D.total
        simp only [map_sum, LinearMap.sum_apply] at ht
        exact ht
      right_inv := fun f => funext fun j => by
        change (D.π j).1 (∑ i, (D.ι i).1 (f i)) = f j
        rw [map_sum, Fintype.sum_eq_single j fun i hij => by rw [h, dif_neg hij], h, dif_pos rfl] }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

variable [IsAlgClosed k] [IsFusion k (Rep ω hω)]

/-- The dimension of a representation is the sum of those of its simple parts, each counted with its
multiplicity. -/
theorem finrank_eq_sum [Fintype (TensorCat.SimpleClass (Rep ω hω))] (X : Rep ω hω) :
    Module.finrank k X.carrier = ∑ a : TensorCat.SimpleClass (Rep ω hω),
      Module.finrank k (a.out ⟶ X) * Module.finrank k a.out.carrier := by
  classical
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := k)
    (fun a : TensorCat.SimpleClass (Rep ω hω) => a.out) SimpleClass.exists_nonempty_iso_out X
  have := IsLocallyFinite.hasKernels k (Rep ω hω)
  rw [finrank_decomposition D]
  exact D.sum_idx (k := k) SimpleClass.homOrthogonal_out
    (fun a f => FSymbol.exists_eq_smul_id_of_simple a.out f) (fun a => id_nonzero a.out)
    fun a => Module.finrank k a.out.carrier

/-- The Frobenius–Perron dimension of a representation is the dimension of its vector space. -/
theorem finrank_eq_FPdim (X : Rep ω hω) : (Module.finrank k X.carrier : ℝ) = FPdim X := by
  classical
  have : Finite (TensorCat.SimpleClass (Rep ω hω)) := SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (TensorCat.SimpleClass (Rep ω hω))
  refine eq_FPdim_of_pos_of_mul k (fun X : Rep ω hω => (Module.finrank k X.carrier : ℝ))
    (fun {X Y} e => ?_) (fun X => ?_) (fun X Y => ?_) ?_ (fun a => ?_) X
  · let i : X.carrier ≃ₗ[k] Y.carrier :=
      LinearEquiv.ofLinearMap e.hom.1 e.inv.1 (congrArg Subtype.val e.inv_hom_id)
        (congrArg Subtype.val e.hom_inv_id)
    exact congrArg Nat.cast i.finrank_eq
  · rw [finrank_eq_sum X]
    push_cast
    rfl
  · exact (congrArg Nat.cast (Module.finrank_tensorProduct (R := k) (M := X.carrier)
      (M' := Y.carrier))).trans (Nat.cast_mul _ _)
  · exact (congrArg Nat.cast (Module.finrank_self k)).trans Nat.cast_one
  · refine Nat.cast_pos.2 (Module.finrank_pos_iff.2 ?_)
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact id_nonzero a.out (Subtype.ext (LinearMap.ext fun v => Subsingleton.elim _ _))

end Dimension

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (ω : mulCocycles₃ G ℂˣ)
  (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The representations of `D^ω G` are a modular tensor category in which the quantum dimension of
each object is the dimension of its vector space. -/
theorem exists_isModularTensorCategory :
    ∃ (_ : RightRigidCategory (Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω))
      (θ : 𝟭 (Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω) ≅ 𝟭 (Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)),
      IsModularTensorCategory ℂ θ ∧ ∀ X : Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω,
        ribbonScalarDim ℂ θ X = Module.finrank ℂ X.carrier := by
  obtain ⟨i, θ, hm, hp, -, -⟩ := exists_twist_of_isBraidedEquivalent
    (isBraidedEquivalent_rep_drinfeldCenter hω) (VecG.isModularTensorCategory_centerTwist ω)
    (VecG.isPositiveTwist_centerTwist ω)
  have := hm.1.1
  refine ⟨i, θ, hm, fun X => ?_⟩
  have : Finite (TensorCat.SimpleClass (Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  have := Fintype.ofFinite (TensorCat.SimpleClass (Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω))
  rw [ribbonScalarDim_eq_sum, finrank_eq_sum X, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := hp.map_ribbonScalarDim_eq_FPdim a
  rw [RingHom.id_apply, ← finrank_eq_FPdim] at h
  rw [h, Complex.ofReal_natCast, Nat.cast_mul]

end Checks.TwistedDouble
