/-
A composite as a quotient of the invariants of the middle group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Stages

/-!
# The composite through true invariants

When the middle group has a normalised integral every class invariant on the zero fibre has an
invariant representative, so a composite is a quotient of the algebra of invariants, and this
quotient respects the bracket, the outer actions and their comoment maps.

## Main results

* `HamiltonianAlgebra.IsComposite.exists_quotient`: the quotient map.
-/

noncomputable section

open TensorProduct RightComodule

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

omit [Algebra.Smooth ℂ G.functions] in
/-- A point fixes the invariants. -/
theorem act_of_mem_invariants (a : HamiltonianAction P G) (g : G.Point) {x : A}
    (hx : x ∈ a.isAlgebraCoaction.invariantSubalgebra) : a.act g x = x := by
  rw [act_eq_reynolds, reynolds_point_of_mem_invariants a.coaction g hx]

omit [Algebra.Smooth ℂ G.functions] in
/-- The trivial action is by the identity maps. -/
theorem trivial_act_eq_id (g : G.Point) : (trivial P G).act g = AlgHom.id ℂ A :=
  AlgHom.ext (trivial_act g)

end HamiltonianAction

namespace HamiltonianAlgebra

variable {G₁ G₂ G₃ : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G₂.functions]

/-- A composite as a quotient of the invariants. -/
theorem IsComposite.exists_quotient
    {X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂))}
    {Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₃))}
    {Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₃))}
    (h : IsComposite X Y Z) {μ : G₂.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {d : HamiltonianAction (X.poisson.tensorProduct Y.poisson) G₂}
    (hd : d = HamiltonianAction.tensor (X.action (.inr ())) (Y.action (.inl ())))
    {b₁ : HamiltonianAction X.poisson G₁} (hb₁ : b₁ = X.action (.inl ()))
    {b₃ : HamiltonianAction Y.poisson G₃} (hb₃ : b₃ = Y.action (.inr ()))
    {c₁ : HamiltonianAction Z.poisson G₁} (hc₁ : c₁ = Z.action (.inl ()))
    {c₃ : HamiltonianAction Z.poisson G₃} (hc₃ : c₃ = Z.action (.inr ())) :
    ∃ π : d.isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z.carrier,
      IsInvariantQuotient d.isAlgebraCoaction.invariantSubalgebra d.zeroFibreIdeal π ∧
      (∀ s s' : d.isAlgebraCoaction.invariantSubalgebra,
        ∃ r : d.isAlgebraCoaction.invariantSubalgebra, (r : X.carrier ⊗[ℂ] Y.carrier) =
          (X.poisson.tensorProduct Y.poisson).bracket s.1 s'.1 ∧
          π r = Z.poisson.bracket (π s) (π s')) ∧
      (∀ g (s : d.isAlgebraCoaction.invariantSubalgebra),
        ∃ r : d.isAlgebraCoaction.invariantSubalgebra, (r : X.carrier ⊗[ℂ] Y.carrier) =
          Algebra.TensorProduct.map (b₁.act g) (AlgHom.id ℂ Y.carrier) s.1 ∧
          π r = c₁.act g (π s)) ∧
      (∀ g (s : d.isAlgebraCoaction.invariantSubalgebra),
        ∃ r : d.isAlgebraCoaction.invariantSubalgebra, (r : X.carrier ⊗[ℂ] Y.carrier) =
          Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) (b₃.act g) s.1 ∧
          π r = c₃.act g (π s)) ∧
      (∀ ξ, ∃ r : d.isAlgebraCoaction.invariantSubalgebra,
        (r : X.carrier ⊗[ℂ] Y.carrier) = b₁.comoment ξ ⊗ₜ 1 ∧ π r = c₁.comoment ξ) ∧
      ∀ ξ, ∃ r : d.isAlgebraCoaction.invariantSubalgebra,
        (r : X.carrier ⊗[ℂ] Y.carrier) = 1 ⊗ₜ b₃.comoment ξ ∧ π r = c₃.comoment ξ := by
  subst hb₁ hb₃ hc₁ hc₃
  obtain ⟨π', hπ', hker, hbr, hl, hr, hml, hmr⟩ := h
  have hI : momentIdeal X Y = d.zeroFibreIdeal := by
    subst hd
    exact congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)
  have hact : ∀ g, diagonalAct X Y () g = d.act g := fun g ↦ by
    subst hd
    exact (HamiltonianAction.tensor_act _ _ g).symm
  obtain ⟨π, hπ, htr⟩ := d.exists_surjective_restrict hμ hI
    (S := invariantsModulo X Y (momentIdeal X Y))
    (fun z ↦ ⟨fun hz g ↦ hact g ▸ hz () g, fun hz k g ↦ (hact g).symm ▸ hz g⟩) hπ' hker
  have transfer : ∀ (s : d.isAlgebraCoaction.invariantSubalgebra)
      (r : invariantsModulo X Y (momentIdeal X Y)), (r : X.carrier ⊗[ℂ] Y.carrier) = s →
        π s = π' r := fun s r hsr ↦ by
    obtain ⟨z, hz, hπz⟩ := htr s
    rw [hπz, show z = r from Subtype.ext (hz.trans hsr.symm)]
  refine ⟨π, hπ, fun s s' ↦ ?_, fun g s ↦ ?_, fun g s ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨z, hz, hπz⟩ := htr s
    obtain ⟨z', hz', hπz'⟩ := htr s'
    obtain ⟨r, hr₁, hr₂⟩ := hbr z z'
    refine ⟨⟨_, d.mem_invariants fun g ↦ ?_⟩, rfl, ?_⟩
    · rw [d.act_bracket_apply, d.act_of_mem_invariants g s.2, d.act_of_mem_invariants g s'.2]
    · rw [hπz, hπz', ← hr₂]
      exact transfer _ r (hr₁.trans (by rw [hz, hz']))
  · obtain ⟨z, hz, hπz⟩ := htr s
    obtain ⟨r, hr₁, hr₂⟩ := hl () g z
    refine ⟨⟨Algebra.TensorProduct.map ((X.action (.inl ())).act g) (AlgHom.id ℂ Y.carrier) s.1,
      d.mem_invariants fun g' ↦ ?_⟩, rfl, ?_⟩
    · conv_rhs => rw [← d.act_of_mem_invariants g' s.2]
      rw [← hact]
      induction s.1 using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v =>
        exact congrArg (· ⊗ₜ[ℂ] _) (X.act_comm (.inr ()) (.inl ()) (by simp) g' g u)
    · exact (transfer _ r (hr₁.trans (congrArg _ hz))).trans (hr₂.trans (congrArg _ hπz.symm))
  · obtain ⟨z, hz, hπz⟩ := htr s
    obtain ⟨r, hr₁, hr₂⟩ := hr () g z
    refine ⟨⟨Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inr ())).act g) s.1,
      d.mem_invariants fun g' ↦ ?_⟩, rfl, ?_⟩
    · conv_rhs => rw [← d.act_of_mem_invariants g' s.2]
      rw [← hact]
      induction s.1 using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v =>
        exact congrArg (_ ⊗ₜ[ℂ] ·) (Y.act_comm (.inl ()) (.inr ()) (by simp) g' g v)
    · exact (transfer _ r (hr₁.trans (congrArg _ hz))).trans (hr₂.trans (congrArg _ hπz.symm))
  · obtain ⟨r, hr₁, hr₂⟩ := hml () ξ
    refine ⟨⟨_, d.mem_invariants fun g ↦ ?_⟩, rfl, (transfer _ r hr₁).trans hr₂⟩
    rw [← hact]
    exact congrArg₂ (· ⊗ₜ[ℂ] ·) (X.act_comoment (.inr ()) (.inl ()) (by simp) g ξ)
      (map_one ((Y.action (.inl ())).act g))
  · obtain ⟨r, hr₁, hr₂⟩ := hmr () ξ
    refine ⟨⟨_, d.mem_invariants fun g ↦ ?_⟩, rfl, (transfer _ r hr₁).trans hr₂⟩
    rw [← hact]
    exact congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one ((X.action (.inr ())).act g))
      (Y.act_comoment (.inl ()) (.inr ()) (by simp) g ξ)

end HamiltonianAlgebra
