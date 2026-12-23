/-
Existence of the composite of two Hamiltonian algebras of reductive groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Reduction
import Mathlib.RingTheory.FiniteStability

/-!
# Existence of the composite

For Hamiltonian algebras `X` of `G₁ × G₂` and `Y` of `G₂ × G₃` the reduction of `X ⊗ Y` at zero
by the diagonal action of `G₂` carries the residual actions of `G₁` and `G₃`; it is of finite
type when `X` and `Y` are and `G₂` has a normalised integral.

## Main results

* `HamiltonianAlgebra.exists_isComposite`: the composite exists and is of finite type.
-/

noncomputable section

open TensorProduct RightComodule

namespace HamiltonianAlgebra

variable {G₁ G₂ G₃ : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G₁.functions]
  [Algebra.Smooth ℂ G₂.functions] [Algebra.Smooth ℂ G₃.functions]

/-- The composite exists and is of finite type. -/
theorem exists_isComposite
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂)))
    (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₃)))
    [Algebra.FiniteType ℂ X.carrier] [Algebra.FiniteType ℂ Y.carrier]
    {μ : G₂.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ) :
    ∃ Z, Algebra.FiniteType ℂ Z.carrier ∧ IsComposite X Y Z := by
  let x₁ : HamiltonianAction X.poisson G₁ := X.action (.inl ())
  let x₂ : HamiltonianAction X.poisson G₂ := X.action (.inr ())
  let y₂ : HamiltonianAction Y.poisson G₂ := Y.action (.inl ())
  let y₃ : HamiltonianAction Y.poisson G₃ := Y.action (.inr ())
  let d := x₂.tensor y₂
  let b₁ := x₁.tensor (HamiltonianAction.trivial Y.poisson G₁)
  let b₃ := (HamiltonianAction.trivial X.poisson G₃).tensor y₃
  have hb₁ : ∀ g, b₁.act g = Algebra.TensorProduct.map (x₁.act g) (AlgHom.id ℂ Y.carrier) :=
    fun g ↦ (x₁.tensor_act _ g).trans <| by
      rw [show (HamiltonianAction.trivial Y.poisson G₁).act g = AlgHom.id ℂ _ from
        AlgHom.ext (HamiltonianAction.trivial_act g)]
  have hb₃ : ∀ g, b₃.act g = Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) (y₃.act g) :=
    fun g ↦ ((HamiltonianAction.trivial X.poisson G₃).tensor_act y₃ g).trans <| by
      rw [show (HamiltonianAction.trivial X.poisson G₃).act g = AlgHom.id ℂ _ from
        AlgHom.ext (HamiltonianAction.trivial_act g)]
  have hd : ∀ k g, diagonalAct X Y k g = d.act g := fun k g ↦ (x₂.tensor_act y₂ g).symm
  have hxc : ∀ g h u, x₂.act g (x₁.act h u) = x₁.act h (x₂.act g u) :=
    fun g h u ↦ X.act_comm (.inr ()) (.inl ()) (by simp) g h u
  have hyc : ∀ g h u, y₂.act g (y₃.act h u) = y₃.act h (y₂.act g u) :=
    fun g h u ↦ Y.act_comm (.inl ()) (.inr ()) (by simp) g h u
  obtain ⟨Q, hQ⟩ := d.exists_reducedBracket
  obtain ⟨c₁, hc₁, hn₁⟩ := d.exists_residual b₁
    (fun g g' z ↦ by
      simp only [d, hb₁, HamiltonianAction.tensor_act]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul u v => simp [hxc])
    (fun g ξ ↦ by
      simp only [d, hb₁, HamiltonianAction.tensor_comoment, map_add,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      rw [show x₁.act g (x₂.comoment ξ) = x₂.comoment ξ from
        X.act_comoment (.inl ()) (.inr ()) (by simp) g ξ])
    (fun g η ↦ by
      simp only [d, b₁, HamiltonianAction.tensor_comoment, HamiltonianAction.trivial_comoment,
        tmul_zero, add_zero, HamiltonianAction.tensor_act, Algebra.TensorProduct.map_tmul, map_one]
      rw [show x₂.act g (x₁.comoment η) = x₁.comoment η from
        X.act_comoment (.inr ()) (.inl ()) (by simp) g η]) hQ
  obtain ⟨c₃, hc₃, hn₃⟩ := d.exists_residual b₃
    (fun g g' z ↦ by
      simp only [d, hb₃, HamiltonianAction.tensor_act]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul u v => simp [hyc])
    (fun g ξ ↦ by
      simp only [d, hb₃, HamiltonianAction.tensor_comoment, map_add,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      rw [show y₃.act g (y₂.comoment ξ) = y₂.comoment ξ from
        Y.act_comoment (.inr ()) (.inl ()) (by simp) g ξ])
    (fun g η ↦ by
      simp only [d, b₃, HamiltonianAction.tensor_comoment, HamiltonianAction.trivial_comoment,
        zero_tmul, zero_add, HamiltonianAction.tensor_act, Algebra.TensorProduct.map_tmul, map_one]
      rw [show y₂.act g (y₃.comoment η) = y₃.comoment η from
        Y.act_comoment (.inl ()) (.inr ()) (by simp) g η]) hQ
  have hlift : ∀ x : d.reducedAlgebra, ∃ z, Ideal.Quotient.mk d.zeroFibreIdeal z = x :=
    fun x ↦ Ideal.Quotient.mk_surjective x.1
  have hcc : ∀ g h x, c₁.act g (c₃.act h x) = c₃.act h (c₁.act g x) := fun g h x ↦ by
    obtain ⟨z, hz⟩ := hlift x
    refine Subtype.ext ?_
    rw [hc₁ g _ _ (hc₃ h x z hz).symm, hc₃ h _ _ (hc₁ g x z hz).symm, hb₁, hb₃]
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map (x₁.act g) _),
      ← Algebra.TensorProduct.map_comp, ← AlgHom.comp_apply _
        (Algebra.TensorProduct.map (x₁.act g) _), ← Algebra.TensorProduct.map_comp]
    simp
  have h13 : ∀ g ξ, c₁.act g (c₃.comoment ξ) = c₃.comoment ξ := fun g ξ ↦ by
    refine Subtype.ext ?_
    rw [hc₁ g _ _ (hn₃ ξ).symm, hn₃, hb₁]
    simp [b₃]
  have h31 : ∀ g ξ, c₃.act g (c₁.comoment ξ) = c₁.comoment ξ := fun g ξ ↦ by
    refine Subtype.ext ?_
    rw [hc₃ g _ _ (hn₁ ξ).symm, hn₁, hb₃]
    simp [b₁]
  let Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₃)) :=
    { carrier := d.reducedAlgebra
      poisson := Q
      action := fun
        | .inl _ => c₁
        | .inr _ => c₃
      act_comm := by
        rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hij g h x
        · exact (hij rfl).elim
        · exact hcc g h x
        · exact (hcc h g x).symm
        · exact (hij rfl).elim
      act_comoment := by
        rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hij g ξ
        · exact (hij rfl).elim
        · exact h13 g ξ
        · exact h31 g ξ
        · exact (hij rfl).elim }
  have hI : momentIdeal X Y = d.zeroFibreIdeal :=
    congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  have hS : ∀ z, z ∈ invariantsModulo X Y (momentIdeal X Y) ↔
      Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra := fun z ↦ by
    rw [d.mk_mem_reducedAlgebra]
    refine ⟨fun h g ↦ ?_, fun h k g ↦ ?_⟩
    · rw [← hd () g, ← hI]; exact h () g
    · rw [hd, hI]; exact h g
  let π : invariantsModulo X Y (momentIdeal X Y) →ₐ[ℂ] d.reducedAlgebra :=
    ((Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal).comp (Subalgebra.val _)).codRestrict _
      fun z ↦ (hS z.1).mp z.2
  have hπ : ∀ z, Ideal.Quotient.mk d.zeroFibreIdeal z.1 = (π z : _ ⧸ d.zeroFibreIdeal) :=
    fun z ↦ rfl
  have key : ∀ (w : X.carrier ⊗[ℂ] Y.carrier) (x : d.reducedAlgebra),
      (x : _ ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ w →
        ∃ r : invariantsModulo X Y (momentIdeal X Y), r.1 = w ∧ π r = x := fun w x h ↦
    ⟨⟨w, (hS w).mpr (h ▸ x.2)⟩, rfl, Subtype.ext h.symm⟩
  have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance
  refine ⟨Z, d.finiteType_reducedAlgebra hμ, π, fun x ↦ ?_, fun z ↦ ?_, fun z w ↦ ?_,
    fun i g z ↦ ?_, fun m g z ↦ ?_, fun i ξ ↦ ?_, fun m ξ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hlift x
    obtain ⟨r, -, hr⟩ := key z x hz.symm
    exact ⟨r, hr⟩
  · refine Iff.trans ?_ (SetLike.ext_iff.mp hI.symm z.1)
    rw [← Ideal.Quotient.eq_zero_iff_mem, hπ]
    exact ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
  · exact key _ _ (hQ _ _ _ _ (hπ z) (hπ w))
  · exact key _ _ ((hc₁ g _ _ (hπ z)).trans (congrArg _ (DFunLike.congr_fun (hb₁ g) z.1)))
  · exact key _ _ ((hc₃ g _ _ (hπ z)).trans (congrArg _ (DFunLike.congr_fun (hb₃ g) z.1)))
  · exact key _ _ ((hn₁ ξ).trans (congrArg _ ((congrArg (_ + ·) (tmul_zero _ _)).trans (add_zero _))))
  · exact key _ _ ((hn₃ ξ).trans (congrArg _ ((congrArg (· + _) (zero_tmul _ _)).trans (zero_add _))))

end HamiltonianAlgebra
