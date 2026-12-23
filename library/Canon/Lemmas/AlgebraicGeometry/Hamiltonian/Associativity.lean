/-
Associativity of composition of Hamiltonian algebras.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeQuotient
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.StageOperations

/-!
# Associativity of composition

Both ways of composing three Hamiltonian algebras are quotients of the functions on the triple
product invariant under both middle groups by the ideal of both moment maps.

## Main definitions

* `HamiltonianAlgebra.IsTripleQuotient X Y W P σ`: `σ` presents `P` as that quotient.

## Main results

* `HamiltonianAlgebra.IsComposite.isomorphic_assoc`: composition is associative up to
  isomorphism.
-/

noncomputable section

open TensorProduct RightComodule

namespace PoissonAlgebra

/-- The braiding respects the bracket of a tensor product. -/
theorem comm_tensorProduct_bracket {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B) (z w : A ⊗[ℂ] B) :
    Algebra.TensorProduct.comm ℂ A B ((P.tensorProduct Q).bracket z w) =
      (Q.tensorProduct P).bracket (Algebra.TensorProduct.comm ℂ A B z)
        (Algebra.TensorProduct.comm ℂ A B w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | tmul u v =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul u' v' => simp [tensorProduct, tensorProductBracket_tmul, add_comm]

end PoissonAlgebra

namespace HamiltonianAlgebra

open HamiltonianAction

variable {G₁ G₂ G₃ G₄ : ComplexAlgebraicGroup}
  (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂)))
  (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₃)))
  (W : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₃) (fun _ : Unit ↦ G₄)))

/-- The diagonal action of the second group on a triple product. -/
def middleLeft :
    HamiltonianAction ((X.poisson.tensorProduct Y.poisson).tensorProduct W.poisson) G₂ :=
  (HamiltonianAction.tensor (X.action (.inr ())) (Y.action (.inl ()))).tensor
    (trivial W.poisson G₂)

/-- The diagonal action of the third group on a triple product. -/
def middleRight :
    HamiltonianAction ((X.poisson.tensorProduct Y.poisson).tensorProduct W.poisson) G₃ :=
  ((trivial X.poisson G₃).tensor (Y.action (.inr ()))).tensor (W.action (.inl ()))

variable {X Y W} in
/-- The diagonal action of a point of the second group. -/
theorem middleLeft_act (g : G₂.Point) :
    (middleLeft X Y W).act g = Algebra.TensorProduct.map
      (Algebra.TensorProduct.map ((X.action (.inr ())).act g) ((Y.action (.inl ())).act g))
      (AlgHom.id ℂ W.carrier) :=
  (tensor_act _ _ g).trans (congrArg₂ Algebra.TensorProduct.map
    (tensor_act (G := G₂) _ _ g) (trivial_act_eq_id (G := G₂) g))

variable {X Y W} in
/-- The diagonal action of a point of the third group. -/
theorem middleRight_act (g : G₃.Point) :
    (middleRight X Y W).act g = Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inr ())).act g))
      ((W.action (.inl ())).act g) :=
  (tensor_act _ _ g).trans (congrArg (Algebra.TensorProduct.map · _)
    ((tensor_act (G := G₃) _ _ g).trans
      (congrArg (Algebra.TensorProduct.map · _) (trivial_act_eq_id (G := G₃) g))))

variable {X Y W} in
/-- The comoment map of the diagonal action of the second group. -/
theorem middleLeft_comoment (ξ : G₂.LieAlg) :
    (middleLeft X Y W).comoment ξ =
      ((X.action (.inr ())).comoment ξ ⊗ₜ 1 + 1 ⊗ₜ (Y.action (.inl ())).comoment ξ) ⊗ₜ 1 :=
  (congrArg (_ + ·) (tmul_zero W.carrier (1 : X.carrier ⊗[ℂ] Y.carrier))).trans (add_zero _)

variable {X Y W} in
/-- The comoment map of the diagonal action of the third group. -/
theorem middleRight_comoment (ξ : G₃.LieAlg) :
    (middleRight X Y W).comoment ξ = ((1 : X.carrier) ⊗ₜ (Y.action (.inr ())).comoment ξ) ⊗ₜ 1 +
      ((1 : X.carrier) ⊗ₜ (1 : Y.carrier)) ⊗ₜ (W.action (.inl ())).comoment ξ :=
  congrArg₂ (fun s t ↦ s ⊗ₜ[ℂ] (1 : W.carrier) + t)
    ((congrArg (· + _) (zero_tmul X.carrier (1 : Y.carrier))).trans (zero_add _)) rfl

/-- The functions on the triple product invariant under both middle groups. -/
def tripleInvariants : Subalgebra ℂ ((X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) :=
  (middleLeft X Y W).isAlgebraCoaction.invariantSubalgebra ⊓
    (middleRight X Y W).isAlgebraCoaction.invariantSubalgebra

/-- The map `σ` presents `P` as the quotient of the invariants of both middle groups by the
ideal of both moment maps, with its bracket, outer actions and comoment maps. -/
structure IsTripleQuotient [Algebra.Smooth ℂ G₂.functions] [Algebra.Smooth ℂ G₃.functions]
    (P : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₄)))
    (σ : tripleInvariants X Y W →ₐ[ℂ] P.carrier) : Prop where
  /-- The quotient map. -/
  isInvariantQuotient : IsInvariantQuotient (tripleInvariants X Y W)
    ((middleLeft X Y W).zeroFibreIdeal ⊔ (middleRight X Y W).zeroFibreIdeal) σ
  /-- The bracket. -/
  apply_bracket : ∀ x x' x'' : tripleInvariants X Y W, (x'' : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ]
      W.carrier) = ((X.poisson.tensorProduct Y.poisson).tensorProduct W.poisson).bracket x.1 x'.1 →
    σ x'' = P.poisson.bracket (σ x) (σ x')
  /-- The first outer action. -/
  apply_left : ∀ g (x x' : tripleInvariants X Y W), (x' : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ]
      W.carrier) = Algebra.TensorProduct.map (Algebra.TensorProduct.map
        ((X.action (.inl ())).act g) (AlgHom.id ℂ _)) (AlgHom.id ℂ _) x.1 →
    σ x' = (P.action (.inl ())).act g (σ x)
  /-- The second outer action. -/
  apply_right : ∀ g (x x' : tripleInvariants X Y W), (x' : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ]
      W.carrier) = Algebra.TensorProduct.map (AlgHom.id ℂ _) ((W.action (.inr ())).act g) x.1 →
    σ x' = (P.action (.inr ())).act g (σ x)
  /-- The first outer comoment map. -/
  apply_comoment_left : ∀ ξ (x : tripleInvariants X Y W),
    (x : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) =
      ((X.action (.inl ())).comoment ξ ⊗ₜ 1) ⊗ₜ 1 → σ x = (P.action (.inl ())).comoment ξ
  /-- The second outer comoment map. -/
  apply_comoment_right : ∀ ξ (x : tripleInvariants X Y W),
    (x : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier) =
      (1 ⊗ₜ 1) ⊗ₜ (W.action (.inr ())).comoment ξ → σ x = (P.action (.inr ())).comoment ξ

variable {X Y W} [Algebra.Smooth ℂ G₂.functions] [Algebra.Smooth ℂ G₃.functions]
  {μ : G₂.functions →ₗ[ℂ] ℂ} {ν : G₃.functions →ₗ[ℂ] ℂ}

/-- The bracketing from the left gives a quotient of the triple invariants. -/
theorem exists_isTripleQuotient_left
    {U : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₃))}
    {P : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₄))}
    (hU : IsComposite X Y U) (hP : IsComposite U W P)
    (hμ : IsNormalizedIntegral μ) (hν : IsNormalizedIntegral ν) :
    ∃ σ, IsTripleQuotient X Y W P σ := by
  let x₁ : HamiltonianAction X.poisson G₁ := X.action (.inl ())
  let x₂ : HamiltonianAction X.poisson G₂ := X.action (.inr ())
  let y₂ : HamiltonianAction Y.poisson G₂ := Y.action (.inl ())
  let y₃ : HamiltonianAction Y.poisson G₃ := Y.action (.inr ())
  let w₃ : HamiltonianAction W.poisson G₃ := W.action (.inl ())
  let w₄ : HamiltonianAction W.poisson G₄ := W.action (.inr ())
  let u₁ : HamiltonianAction U.poisson G₁ := U.action (.inl ())
  let u₃ : HamiltonianAction U.poisson G₃ := U.action (.inr ())
  let p₁ : HamiltonianAction P.poisson G₁ := P.action (.inl ())
  let p₄ : HamiltonianAction P.poisson G₄ := P.action (.inr ())
  have yc : ∀ g h u, y₂.act g (y₃.act h u) = y₃.act h (y₂.act g u) :=
    fun g h u ↦ Y.act_comm (.inl ()) (.inr ()) (by simp) g h u
  let d₂ := x₂.tensor y₂
  let e₃ := (trivial X.poisson G₃).tensor y₃
  obtain ⟨πU, hπU, bU, lU, rU, mlU, mrU⟩ := hU.exists_quotient hμ (d := d₂) rfl
    (b₁ := x₁) rfl (b₃ := y₃) rfl (c₁ := u₁) rfl (c₃ := u₃) rfl
  obtain ⟨ρP, hρP, bP, lP, rP, mlP, mrP⟩ := hP.exists_quotient hν (d := u₃.tensor w₃) rfl
    (b₁ := u₁) rfl (b₃ := w₄) rfl (c₁ := p₁) rfl (c₃ := p₄) rfl
  have he₃ : ∀ g, e₃.act g = Algebra.TensorProduct.map (AlgHom.id ℂ _) (y₃.act g) :=
    fun g ↦ by rw [tensor_act, trivial_act_eq_id]
  have hn₃ : ∀ ξ, e₃.comoment ξ = 1 ⊗ₜ y₃.comoment ξ := fun ξ ↦
    (congrArg (· + _) (zero_tmul X.carrier (1 : Y.carrier))).trans (zero_add _)
  obtain ⟨σ, hσ, hσf⟩ := exists_stage d₂ e₃ w₃ u₃ hμ hν
    (fun g g' z ↦ by
      simp only [d₂, he₃, tensor_act]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul u v => simp [yc])
    hπU (fun g s ↦ he₃ g ▸ rU g s) (fun ξ ↦ hn₃ ξ ▸ mrU ξ) hρP
  have hσm : IsStageMap d₂.isAlgebraCoaction.invariantSubalgebra.val πU ρP σ := hσf
  refine ⟨σ, hσ, fun x x' x'' h ↦ ?_, fun g x x' h ↦ ?_, fun g x x' h ↦ ?_, fun ξ x h ↦ ?_,
    fun ξ x h ↦ ?_⟩
  · exact hσm.apply_bracket W.poisson (b := fun a c ↦ P.poisson.bracket a c) bU bP x x' x'' h
  · exact hσm.apply_map (lU g) (AlgHom.id ℂ _) (k := p₁.act g) (lP g) x x' h
  · exact hσm.apply_map (f := AlgHom.id ℂ _) (f' := AlgHom.id ℂ _) (fun s ↦ ⟨s, rfl, rfl⟩)
      (w₄.act g) (k := p₄.act g) (rP g) x x' h
  · obtain ⟨rU₁, hrU, hπr⟩ := mlU ξ
    obtain ⟨rP₁, hrP, hρr⟩ := mlP ξ
    refine (hσm.apply_eq x (rU₁ ⊗ₜ 1) rP₁ ?_ ?_).trans hρr
    · exact (congrArg (· ⊗ₜ[ℂ] (1 : W.carrier)) hrU).trans h.symm
    · exact hrP.trans (congrArg (· ⊗ₜ[ℂ] (1 : W.carrier)) hπr.symm)
  · obtain ⟨rP₁, hrP, hρr⟩ := mrP ξ
    refine (hσm.apply_eq x (1 ⊗ₜ w₄.comoment ξ) rP₁ ?_ ?_).trans hρr
    · rw [Algebra.TensorProduct.map_tmul, map_one]
      exact h.symm
    · rw [hrP, Algebra.TensorProduct.map_tmul, map_one]
      rfl

/-- Rebracketing carries the triple invariants and the two moment ideals to those of the
bracketing from the right. -/
theorem exists_rotateInvariants :
    ∃ φ : tripleInvariants X Y W ≃ₐ[ℂ]
      ((((HamiltonianAction.tensor (Y.action (.inr ())) (W.action (.inl ()))).tensor
          (trivial X.poisson G₃) : HamiltonianAction _ G₃)).isAlgebraCoaction.invariantSubalgebra ⊓
        (((HamiltonianAction.tensor (Y.action (.inl ())) (trivial W.poisson G₂)).tensor
          (X.action (.inr ())) : HamiltonianAction _ G₂)).isAlgebraCoaction.invariantSubalgebra :
            Subalgebra ℂ ((Y.carrier ⊗[ℂ] W.carrier) ⊗[ℂ] X.carrier)),
      (∀ x, (φ x).1 = TensorProduct.rotate X.carrier Y.carrier W.carrier x.1) ∧
      ∀ x, (φ x).1 ∈ (((HamiltonianAction.tensor (Y.action (.inr ())) (W.action (.inl ()))).tensor
          (trivial X.poisson G₃) : HamiltonianAction _ G₃)).zeroFibreIdeal ⊔
        (((HamiltonianAction.tensor (Y.action (.inl ())) (trivial W.poisson G₂)).tensor
          (X.action (.inr ())) : HamiltonianAction _ G₂)).zeroFibreIdeal ↔
        x.1 ∈ (middleLeft X Y W).zeroFibreIdeal ⊔ (middleRight X Y W).zeroFibreIdeal := by
  let x₂ : HamiltonianAction X.poisson G₂ := X.action (.inr ())
  let y₂ : HamiltonianAction Y.poisson G₂ := Y.action (.inl ())
  let y₃ : HamiltonianAction Y.poisson G₃ := Y.action (.inr ())
  let w₃ : HamiltonianAction W.poisson G₃ := W.action (.inl ())
  let d₃ := y₃.tensor w₃
  let e₂ := y₂.tensor (trivial W.poisson G₂)
  let ε := TensorProduct.rotate X.carrier Y.carrier W.carrier
  let E₃ := d₃.tensor (trivial X.poisson G₃)
  let E₂ := e₂.tensor x₂
  have h₂ : ∀ g z, ε ((middleLeft X Y W).act g z) = E₂.act g (ε z) := fun g z ↦ by
    rw [middleLeft_act]
    simp only [E₂, e₂, tensor_act, trivial_act_eq_id]
    exact TensorProduct.rotate_map _ _ _ z
  have h₃ : ∀ g z, ε ((middleRight X Y W).act g z) = E₃.act g (ε z) := fun g z ↦ by
    rw [middleRight_act]
    simp only [E₃, d₃, tensor_act, trivial_act_eq_id]
    exact TensorProduct.rotate_map _ _ _ z
  let S' := E₃.isAlgebraCoaction.invariantSubalgebra ⊓ E₂.isAlgebraCoaction.invariantSubalgebra
  have hmem : ∀ z, ε z ∈ S' ↔ z ∈ tripleInvariants X Y W := fun z ↦
    ⟨fun h ↦ ⟨(middleLeft X Y W).mem_invariants fun g ↦
        ε.injective (by rw [h₂, E₂.act_of_mem_invariants g h.2]),
      (middleRight X Y W).mem_invariants fun g ↦
        ε.injective (by rw [h₃, E₃.act_of_mem_invariants g h.1])⟩,
    fun h ↦ ⟨E₃.mem_invariants fun g ↦ by
        rw [← h₃, (middleRight X Y W).act_of_mem_invariants g h.2],
      E₂.mem_invariants fun g ↦ by
        rw [← h₂, (middleLeft X Y W).act_of_mem_invariants g h.1]⟩⟩
  have hJ : ((middleLeft X Y W).zeroFibreIdeal ⊔ (middleRight X Y W).zeroFibreIdeal).map
      ε.toRingEquiv.toRingHom = E₃.zeroFibreIdeal ⊔ E₂.zeroFibreIdeal := by
    rw [Ideal.map_sup, sup_comm]
    congr 1 <;> rw [zeroFibreIdeal, Ideal.map_span, ← Set.range_comp] <;>
      refine congrArg (Ideal.span ∘ Set.range) (funext fun ξ ↦ ?_)
    · simp [middleRight_comoment, E₃, d₃, ε, add_tmul, Algebra.TensorProduct.one_def]
      rfl
    · simp [middleLeft_comoment, E₂, e₂, ε, add_tmul, Algebra.TensorProduct.one_def, add_comm]
      rfl
  let φ : tripleInvariants X Y W ≃ₐ[ℂ] S' := AlgEquiv.ofBijective
    ((ε.toAlgHom.comp (tripleInvariants X Y W).val).codRestrict S' fun z ↦ (hmem z.1).mpr z.2)
    ⟨fun x y h ↦ Subtype.ext (ε.injective (congrArg Subtype.val h)),
      fun w ↦ ⟨⟨ε.symm w.1, (hmem _).mp (by rw [ε.apply_symm_apply]; exact w.2)⟩,
        Subtype.ext (ε.apply_symm_apply _)⟩⟩
  refine ⟨φ, fun x ↦ rfl, fun x ↦ ?_⟩
  show ε x.1 ∈ E₃.zeroFibreIdeal ⊔ E₂.zeroFibreIdeal ↔ _
  rw [← hJ]
  exact Ideal.apply_mem_of_equiv_iff (f := ε.toRingEquiv)

/-- Every element of a reduction of `A ⊗ B` comes from one of the swapped reduction. -/
theorem exists_back {A B Z : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing Z] [Algebra ℂ Z] {PA : PoissonAlgebra ℂ A} {PB : PoissonAlgebra ℂ B}
    (a : HamiltonianAction PA G₂) (b : HamiltonianAction PB G₂)
    {ρ : (a.tensor b).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z}
    {ρ' : (b.tensor a).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z}
    (h : ∀ z, ∃ w : (a.tensor b).isAlgebraCoaction.invariantSubalgebra,
      (w : A ⊗[ℂ] B) = Algebra.TensorProduct.comm ℂ B A z.1 ∧ ρ' z = ρ w)
    (r₀ : (a.tensor b).isAlgebraCoaction.invariantSubalgebra) :
    ∃ r : (b.tensor a).isAlgebraCoaction.invariantSubalgebra,
      (r : B ⊗[ℂ] A) = (Algebra.TensorProduct.comm ℂ _ _).symm r₀.1 ∧ ρ' r = ρ r₀ := by
  refine ⟨⟨(Algebra.TensorProduct.comm ℂ _ _).symm r₀.1,
    (b.tensor a).mem_invariants fun g ↦ ?_⟩, rfl, ?_⟩
  · conv_rhs => rw [← (a.tensor b).act_of_mem_invariants g r₀.2]
    simp only [tensor_act]
    induction r₀.1 using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul u v => simp
  · obtain ⟨w, hw, hρw⟩ := h _
    exact hρw.trans (congrArg ρ (Subtype.ext (hw.trans (AlgEquiv.apply_symm_apply _ _))))

/-- A composite as a quotient of the invariants of the product in the opposite order. -/
theorem IsComposite.exists_quotient_swap
    {X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂))}
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₄))}
    {Q : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₄))}
    (hQ : IsComposite X V Q) (hμ : IsNormalizedIntegral μ)
    {x₁ : HamiltonianAction X.poisson G₁} (hx₁ : x₁ = X.action (.inl ()))
    {x₂ : HamiltonianAction X.poisson G₂} (hx₂ : x₂ = X.action (.inr ()))
    {v₂ : HamiltonianAction V.poisson G₂} (hv₂ : v₂ = V.action (.inl ()))
    {v₄ : HamiltonianAction V.poisson G₄} (hv₄ : v₄ = V.action (.inr ()))
    {q₁ : HamiltonianAction Q.poisson G₁} (hq₁ : q₁ = Q.action (.inl ()))
    {q₄ : HamiltonianAction Q.poisson G₄} (hq₄ : q₄ = Q.action (.inr ())) :
    ∃ ρ : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Q.carrier,
      IsInvariantQuotient (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra
        (v₂.tensor x₂).zeroFibreIdeal ρ ∧
      (∀ z z' : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra,
        ∃ r : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra,
          (r : V.carrier ⊗[ℂ] X.carrier) = (V.poisson.tensorProduct X.poisson).bracket z.1 z'.1 ∧
          ρ r = Q.poisson.bracket (ρ z) (ρ z')) ∧
      (∀ g (z : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra),
        ∃ r : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra,
          (r : V.carrier ⊗[ℂ] X.carrier) =
            Algebra.TensorProduct.map (AlgHom.id ℂ V.carrier) (x₁.act g) z.1 ∧
          ρ r = q₁.act g (ρ z)) ∧
      (∀ g (z : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra),
        ∃ r : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra,
          (r : V.carrier ⊗[ℂ] X.carrier) =
            Algebra.TensorProduct.map (v₄.act g) (AlgHom.id ℂ X.carrier) z.1 ∧
          ρ r = q₄.act g (ρ z)) ∧
      (∀ ξ, ∃ r : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra,
        (r : V.carrier ⊗[ℂ] X.carrier) = 1 ⊗ₜ x₁.comoment ξ ∧ ρ r = q₁.comoment ξ) ∧
      ∀ ξ, ∃ r : (v₂.tensor x₂).isAlgebraCoaction.invariantSubalgebra,
        (r : V.carrier ⊗[ℂ] X.carrier) = v₄.comoment ξ ⊗ₜ 1 ∧ ρ r = q₄.comoment ξ := by
  obtain ⟨ρQ, hρQ, bQ, lQ, rQ, mlQ, mrQ⟩ := hQ.exists_quotient hμ (d := x₂.tensor v₂)
    (by subst hx₂ hv₂; rfl) hx₁ hv₄ hq₁ hq₄
  obtain ⟨ρ', hρ', hρQ'⟩ := x₂.exists_swap v₂ hρQ
  have back := exists_back x₂ v₂ hρQ'
  refine ⟨ρ', hρ', fun z z' ↦ ?_, fun g z ↦ ?_, fun g z ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨w, hw, hρw⟩ := hρQ' z
    obtain ⟨w', hw', hρw'⟩ := hρQ' z'
    obtain ⟨r₀, hr₀, hρr₀⟩ := bQ w w'
    obtain ⟨r, hr, hρr⟩ := back r₀
    refine ⟨r, ?_, hρr.trans (hρr₀.trans (by rw [hρw, hρw']))⟩
    rw [hr, AlgEquiv.symm_apply_eq, PoissonAlgebra.comm_tensorProduct_bracket, hr₀, hw, hw']
  · obtain ⟨w, hw, hρw⟩ := hρQ' z
    obtain ⟨r₀, hr₀, hρr₀⟩ := lQ g w
    obtain ⟨r, hr, hρr⟩ := back r₀
    refine ⟨r, ?_, hρr.trans (hρr₀.trans (by rw [hρw]))⟩
    rw [hr, AlgEquiv.symm_apply_eq, hr₀, hw]
    induction z.1 using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  · obtain ⟨w, hw, hρw⟩ := hρQ' z
    obtain ⟨r₀, hr₀, hρr₀⟩ := rQ g w
    obtain ⟨r, hr, hρr⟩ := back r₀
    refine ⟨r, ?_, hρr.trans (hρr₀.trans (by rw [hρw]))⟩
    rw [hr, AlgEquiv.symm_apply_eq, hr₀, hw]
    induction z.1 using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  · obtain ⟨r₀, hr₀, hρr₀⟩ := mlQ ξ
    obtain ⟨r, hr, hρr⟩ := back r₀
    exact ⟨r, by rw [hr, hr₀]; simp, hρr.trans hρr₀⟩
  · obtain ⟨r₀, hr₀, hρr₀⟩ := mrQ ξ
    obtain ⟨r, hr, hρr⟩ := back r₀
    exact ⟨r, by rw [hr, hr₀]; simp, hρr.trans hρr₀⟩

/-- The bracketing from the right gives a quotient of the triple invariants. -/
theorem exists_isTripleQuotient_right
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₄))}
    {Q : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₄))}
    (hV : IsComposite Y W V) (hQ : IsComposite X V Q)
    (hμ : IsNormalizedIntegral μ) (hν : IsNormalizedIntegral ν) :
    ∃ σ, IsTripleQuotient X Y W Q σ := by
  let x₁ : HamiltonianAction X.poisson G₁ := X.action (.inl ())
  let x₂ : HamiltonianAction X.poisson G₂ := X.action (.inr ())
  let y₂ : HamiltonianAction Y.poisson G₂ := Y.action (.inl ())
  let y₃ : HamiltonianAction Y.poisson G₃ := Y.action (.inr ())
  let w₃ : HamiltonianAction W.poisson G₃ := W.action (.inl ())
  let w₄ : HamiltonianAction W.poisson G₄ := W.action (.inr ())
  let v₂ : HamiltonianAction V.poisson G₂ := V.action (.inl ())
  let v₄ : HamiltonianAction V.poisson G₄ := V.action (.inr ())
  let q₁ : HamiltonianAction Q.poisson G₁ := Q.action (.inl ())
  let q₄ : HamiltonianAction Q.poisson G₄ := Q.action (.inr ())
  have yc : ∀ g h u, y₂.act g (y₃.act h u) = y₃.act h (y₂.act g u) :=
    fun g h u ↦ Y.act_comm (.inl ()) (.inr ()) (by simp) g h u
  let d₃ := y₃.tensor w₃
  let e₂ := y₂.tensor (trivial W.poisson G₂)
  obtain ⟨πV, hπV, bV, lV, rV, mlV, mrV⟩ := hV.exists_quotient hν (d := d₃) rfl
    (b₁ := y₂) rfl (b₃ := w₄) rfl (c₁ := v₂) rfl (c₃ := v₄) rfl
  obtain ⟨ρ', hρ', bQ, lQ, rQ, mlQ, mrQ⟩ := hQ.exists_quotient_swap hμ (x₁ := x₁) rfl
    (x₂ := x₂) rfl (v₂ := v₂) rfl (v₄ := v₄) rfl (q₁ := q₁) rfl (q₄ := q₄) rfl
  have he₂ : ∀ g, e₂.act g = Algebra.TensorProduct.map (y₂.act g) (AlgHom.id ℂ _) :=
    fun g ↦ by rw [tensor_act, trivial_act_eq_id]
  have hn₂ : ∀ ξ, e₂.comoment ξ = y₂.comoment ξ ⊗ₜ 1 := fun ξ ↦
    (congrArg (_ + ·) (tmul_zero W.carrier (1 : Y.carrier))).trans (add_zero _)
  obtain ⟨σ, hσ, hσf⟩ := exists_stage d₃ e₂ x₂ v₂ hν hμ
    (fun g g' z ↦ by
      simp only [d₃, he₂, tensor_act]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul u v => simp [yc])
    hπV (fun g s ↦ he₂ g ▸ lV g s) (fun ξ ↦ hn₂ ξ ▸ mlV ξ) hρ'
  have hσm : IsStageMap d₃.isAlgebraCoaction.invariantSubalgebra.val πV ρ' σ := hσf
  obtain ⟨φ, hφ, hφJ⟩ := exists_rotateInvariants (X := X) (Y := Y) (W := W)
  refine ⟨σ.comp φ.toAlgHom, hσ.comp φ fun x ↦ ?_, fun x x' x'' h ↦ ?_, fun g x x' h ↦ ?_,
    fun g x x' h ↦ ?_, fun ξ x h ↦ ?_, fun ξ x h ↦ ?_⟩
  · exact hφJ x
  · refine hσm.apply_bracket X.poisson (b := fun a c ↦ Q.poisson.bracket a c) bV bQ
      (φ x) (φ x') (φ x'') ?_
    rw [hφ, hφ, hφ, h]
    exact TensorProduct.rotate_bracket _ _ _ _ _
  · refine hσm.apply_map (f := AlgHom.id ℂ _) (f' := AlgHom.id ℂ _) (fun s ↦ ⟨s, rfl, rfl⟩)
      (x₁.act g) (k := q₁.act g) (lQ g) (φ x) (φ x') ?_
    rw [hφ, hφ, h]
    refine (TensorProduct.rotate_map _ _ _ x.1).trans ?_
    rw [Algebra.TensorProduct.map_id]
    rfl
  · refine hσm.apply_map (rV g) (AlgHom.id ℂ _) (k := q₄.act g) (rQ g) (φ x) (φ x') ?_
    rw [hφ, hφ, h]
    refine (congrArg (TensorProduct.rotate X.carrier Y.carrier W.carrier) ?_).trans
      (TensorProduct.rotate_map _ _ _ x.1)
    rw [Algebra.TensorProduct.map_id]
    rfl
  · obtain ⟨r, hr, hρr⟩ := mlQ ξ
    refine (hσm.apply_eq (φ x) (1 ⊗ₜ x₁.comoment ξ) r ?_ ?_).trans hρr
    · rw [hφ, h, TensorProduct.rotate_tmul, Algebra.TensorProduct.map_tmul, map_one]
      rfl
    · rw [hr, Algebra.TensorProduct.map_tmul, map_one]
      rfl
  · obtain ⟨rV₁, hrV, hπr⟩ := mrV ξ
    obtain ⟨r, hr, hρr⟩ := mrQ ξ
    refine (hσm.apply_eq (φ x) (rV₁ ⊗ₜ 1) r ?_ ?_).trans hρr
    · rw [hφ, h, TensorProduct.rotate_tmul, Algebra.TensorProduct.map_tmul, map_one]
      exact congrArg (· ⊗ₜ[ℂ] (1 : X.carrier)) hrV
    · rw [hr, Algebra.TensorProduct.map_tmul, map_one, hπr]

/-- Two quotients of the triple invariants are isomorphic. -/
theorem IsTripleQuotient.isomorphic
    {P Q : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₄))}
    {σ : tripleInvariants X Y W →ₐ[ℂ] P.carrier} (hσ : IsTripleQuotient X Y W P σ)
    {τ : tripleInvariants X Y W →ₐ[ℂ] Q.carrier} (hτ : IsTripleQuotient X Y W Q τ) :
    P.Isomorphic Q := by
  obtain ⟨e, he⟩ := hσ.isInvariantQuotient.exists_algEquiv hτ.isInvariantQuotient
  refine isomorphic_iff.2 ⟨e, fun p p' ↦ ?_, fun i g p ↦ ?_, fun i ξ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hσ.isInvariantQuotient.1 p
    obtain ⟨x', rfl⟩ := hσ.isInvariantQuotient.1 p'
    let x'' : tripleInvariants X Y W :=
      ⟨((X.poisson.tensorProduct Y.poisson).tensorProduct W.poisson).bracket x.1 x'.1,
        (middleLeft X Y W).mem_invariants fun g ↦ by
          rw [act_bracket_apply, act_of_mem_invariants _ g x.2.1,
            act_of_mem_invariants _ g x'.2.1],
        (middleRight X Y W).mem_invariants fun g ↦ by
          rw [act_bracket_apply, act_of_mem_invariants _ g x.2.2,
            act_of_mem_invariants _ g x'.2.2]⟩
    rw [he, he, ← hσ.apply_bracket x x' x'' rfl, he, hτ.apply_bracket x x' x'' rfl]
  · obtain ⟨x, rfl⟩ := hσ.isInvariantQuotient.1 p
    rw [he]
    rcases i with ⟨⟩ | ⟨⟩
    · let x' : tripleInvariants X Y W := ⟨Algebra.TensorProduct.map (Algebra.TensorProduct.map
          ((X.action (.inl ())).act g) (AlgHom.id ℂ _)) (AlgHom.id ℂ _) x.1,
        (middleLeft X Y W).mem_invariants fun h ↦ by
          conv_rhs => rw [← act_of_mem_invariants _ h x.2.1]
          rw [middleLeft_act]
          induction x.1 using TensorProduct.induction_on with
          | zero => simp
          | add z z' hz hz' => simp only [map_add, hz, hz']
          | tmul z c =>
            induction z using TensorProduct.induction_on with
            | zero => simp
            | add z z' hz hz' => simp only [add_tmul, map_add, hz, hz']
            | tmul u v =>
              exact congrArg (fun t ↦ (t ⊗ₜ[ℂ] _) ⊗ₜ[ℂ] c)
                (X.act_comm (.inr ()) (.inl ()) (by simp) h g u),
        (middleRight X Y W).mem_invariants fun h ↦ by
          conv_rhs => rw [← act_of_mem_invariants _ h x.2.2]
          rw [middleRight_act]
          induction x.1 using TensorProduct.induction_on with
          | zero => simp
          | add z z' hz hz' => simp only [map_add, hz, hz']
          | tmul z c =>
            induction z using TensorProduct.induction_on with
            | zero => simp
            | add z z' hz hz' => simp only [add_tmul, map_add, hz, hz']
            | tmul u v => rfl⟩
      exact (congrArg e (hσ.apply_left g x x' rfl).symm).trans
        ((he x').trans (hτ.apply_left g x x' rfl))
    · let x' : tripleInvariants X Y W := ⟨Algebra.TensorProduct.map (AlgHom.id ℂ _)
          ((W.action (.inr ())).act g) x.1,
        (middleLeft X Y W).mem_invariants fun h ↦ by
          conv_rhs => rw [← act_of_mem_invariants _ h x.2.1]
          rw [middleLeft_act]
          induction x.1 using TensorProduct.induction_on with
          | zero => simp
          | add z z' hz hz' => simp only [map_add, hz, hz']
          | tmul z c => rfl,
        (middleRight X Y W).mem_invariants fun h ↦ by
          conv_rhs => rw [← act_of_mem_invariants _ h x.2.2]
          rw [middleRight_act]
          induction x.1 using TensorProduct.induction_on with
          | zero => simp
          | add z z' hz hz' => simp only [map_add, hz, hz']
          | tmul z c =>
            exact congrArg (_ ⊗ₜ[ℂ] ·) (W.act_comm (.inl ()) (.inr ()) (by simp) h g c)⟩
      exact (congrArg e (hσ.apply_right g x x' rfl).symm).trans
        ((he x').trans (hτ.apply_right g x x' rfl))
  · rcases i with ⟨⟩ | ⟨⟩
    · let x : tripleInvariants X Y W := ⟨((X.action (.inl ())).comoment ξ ⊗ₜ 1) ⊗ₜ 1,
        (middleLeft X Y W).mem_invariants fun h ↦ by
          rw [middleLeft_act]
          exact congrArg₂ (fun s t ↦ (s ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] (1 : W.carrier))
            (X.act_comoment (.inr ()) (.inl ()) (by simp) h ξ)
            (map_one ((Y.action (.inl ())).act h)),
        (middleRight X Y W).mem_invariants fun h ↦ by
          rw [middleRight_act]
          exact congrArg₂ (fun s t ↦ (((X.action (.inl ())).comoment ξ) ⊗ₜ[ℂ] s) ⊗ₜ[ℂ] t)
            (map_one ((Y.action (.inr ())).act h)) (map_one ((W.action (.inl ())).act h))⟩
      exact (congrArg e (hσ.apply_comoment_left ξ x rfl).symm).trans
        ((he x).trans (hτ.apply_comoment_left ξ x rfl))
    · let x : tripleInvariants X Y W := ⟨(1 ⊗ₜ 1) ⊗ₜ (W.action (.inr ())).comoment ξ,
        (middleLeft X Y W).mem_invariants fun h ↦ by
          rw [middleLeft_act]
          exact congrArg₂ (fun s t ↦ (s ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] _)
            (map_one ((X.action (.inr ())).act h)) (map_one ((Y.action (.inl ())).act h)),
        (middleRight X Y W).mem_invariants fun h ↦ by
          rw [middleRight_act]
          exact congrArg₂ (fun s t ↦ ((1 : X.carrier) ⊗ₜ[ℂ] s) ⊗ₜ[ℂ] t)
            (map_one ((Y.action (.inr ())).act h))
            (W.act_comoment (.inl ()) (.inr ()) (by simp) h ξ)⟩
      exact (congrArg e (hσ.apply_comoment_right ξ x rfl).symm).trans
        ((he x).trans (hτ.apply_comoment_right ξ x rfl))

/-- Composition is associative up to isomorphism. -/
theorem IsComposite.isomorphic_assoc
    {U : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₃))}
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₄))}
    {P Q : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₄))}
    (hU : IsComposite X Y U) (hV : IsComposite Y W V) (hP : IsComposite U W P)
    (hQ : IsComposite X V Q) (hμ : IsNormalizedIntegral μ) (hν : IsNormalizedIntegral ν) :
    P.Isomorphic Q := by
  obtain ⟨σ, hσ⟩ := exists_isTripleQuotient_left hU hP hμ hν
  obtain ⟨τ, hτ⟩ := exists_isTripleQuotient_right hV hQ hμ hν
  exact hσ.isomorphic hτ

end HamiltonianAlgebra
