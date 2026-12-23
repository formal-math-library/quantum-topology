import Canon.Bridge.Proofs.DrinfeldCategory.GroupMatch
import Canon.Other.Proofs.Lemmas.Algebra.Lie.CompleteReducibility
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.RationalSplitting
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction

/-!
# A weight representation at one as a module of the Lie algebra of the group

For a root datum of a reductive group, the homomorphism of Serre's Lie algebra into the Lie
algebra of the group is injective, and the latter is spanned by its image and the Lie algebra of
the torus, which meet in the span of the coroots.  So a weight representation at one is a module
of the Lie algebra of the group, with the torus acting by the weights.

## Main results

* `Bridge.FormalRep.IsGroupMatch.injective_hom`: the homomorphism is injective.
* `Bridge.FormalRep.IsGroupMatch.exists_extension`: the module.
-/

noncomputable section

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Bridge.FormalRep

open Canon.SerreAlgebra (genE genF genH)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsGroupMatch

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [DecidableEq I]
  {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G} (h : IsGroupMatch G T κ R B φ Ψ)

include h

/-- The images of the coroots are linearly independent. -/
theorem eq_zero_of_map_sum_genH [Fintype I] {c : I → ℂ}
    (hc : Ψ (∑ i, c i • genH ℂ (Matrix.of D.a) i) = 0) : c = 0 := by
  funext l
  obtain ⟨u, hu⟩ := Canon.SerreAlgebra.exists_mulVec_cartan (K := ℂ) h.reductive.finiteType
    (Pi.single l 1)
  have h0 : ∀ μ, ∑ i, c i * (R.coroot i μ : ℂ) = 0 := fun μ => by
    have e : ∑ i, c i • (⟨_, h.genH_mem i⟩ : lieSubalgebra G T) = 0 := Subtype.ext (by
      simpa [map_sum, map_smul] using hc)
    have := congrArg (φ μ) e
    rw [map_sum, map_zero] at this
    simpa only [map_smul, h.apply_genH, smul_eq_mul] using this
  have key : ∑ j, (∑ i, c i * (D.a i j : ℂ)) * u j = c l := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hu]
    rw [Finset.sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun hl => absurd (Finset.mem_univ l) hl), Pi.single_eq_same, mul_one]
  rw [← key]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := h0 (R.root j)
  simp only [R.coroot_root] at this
  rw [this, zero_mul]

/-- An element of Serre's algebra that goes into the Lie algebra of the torus commutes with the
coroots in the image. -/
theorem map_lie_genH_eq_zero {a : D.lieAlgebra ℂ} (ha : Ψ a ∈ lieSubalgebra G T) (i : I) :
    Ψ ⁅genH ℂ (Matrix.of D.a) i, a⁆ = 0 := by
  rw [LieHom.map_lie]
  exact h.abelian ⟨_, h.genH_mem i⟩ ⟨_, ha⟩

/-- **Serre's Lie algebra embeds in that of the group.** -/
theorem injective_hom : Function.Injective Ψ := by
  classical
  have hD := h.reductive.finiteType
  have := hD.1
  cases nonempty_fintype I
  have := Canon.SerreAlgebra.finiteDimensional (k := ℂ) hD
  have := Canon.SerreAlgebra.isKilling (k := ℂ) hD
  have hgen := Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)
  let N : Submodule ℂ (D.lieAlgebra ℂ) :=
    LinearMap.ker (Ψ : D.lieAlgebra ℂ →ₗ[ℂ] lieAlgebra G)
  have hN : ∀ x, ∀ v ∈ N, LieAlgebra.ad ℂ (D.lieAlgebra ℂ) x v ∈ N := fun x v hv => by
    simp only [N, LinearMap.mem_ker, LieHom.coe_toLinearMap] at hv ⊢
    rw [LieAlgebra.ad_apply, LieHom.map_lie, hv, lie_zero]
  obtain ⟨J, hJ, hJi⟩ := Canon.Whitehead.exists_isCompl_invariant
    (LieAlgebra.ad ℂ (D.lieAlgebra ℂ)) N hN
  have hH : ∀ l, genH ℂ (Matrix.of D.a) l ∈ J := by
    intro l
    obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.1
      (hJ.sup_eq_top.symm ▸ Submodule.mem_top : genH ℂ (Matrix.of D.a) l ∈ N ⊔ J)
    have hz : ∀ m, ⁅genH ℂ (Matrix.of D.a) m, c⁆ = 0 := fun m => by
      refine (Submodule.mem_bot ℂ).1
        (hJ.inf_eq_bot ▸ ⟨hN (genH ℂ (Matrix.of D.a) m) c hc, ?_⟩)
      have e : ⁅genH ℂ (Matrix.of D.a) m, c⁆ = -⁅genH ℂ (Matrix.of D.a) m, d⁆ := by
        rw [eq_neg_iff_add_eq_zero, ← lie_add, hcd, hgen.lie_H_H]
      rw [e]
      exact J.neg_mem (hJi (genH ℂ (Matrix.of D.a) m) d hd)
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (Canon.SerreAlgebra.mem_span_genH_of_lie_eq_zero hD hz)
    have hu0 : u = 0 := h.eq_zero_of_map_sum_genH (by rw [hu]; exact hc)
    have hc0 : c = 0 := by rw [← hu, hu0]; simp
    rw [← hcd, hc0, zero_add]
    exact hd
  let S : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
    { J with lie_mem' := fun {x y} _ hy => hJi x y hy }
  have hE : ∀ i, genE ℂ (Matrix.of D.a) i ∈ S := fun i => by
    have := hJi (genE ℂ (Matrix.of D.a) i) _ (hH i)
    rw [LieAlgebra.ad_apply, ← lie_skew, hgen.lie_H_E, Matrix.of_apply, D.a_self,
      ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul] at this
    exact (Submodule.smul_mem_iff J (by norm_num : (-((2 : ℤ) : ℂ)) ≠ 0)).1 this
  have hF : ∀ i, genF ℂ (Matrix.of D.a) i ∈ S := fun i => by
    have := hJi (genF ℂ (Matrix.of D.a) i) _ (hH i)
    rw [LieAlgebra.ad_apply, ← lie_skew, hgen.lie_H_F, neg_neg, Matrix.of_apply, D.a_self,
      ← Int.cast_smul_eq_zsmul ℂ] at this
    exact (Submodule.smul_mem_iff J (by norm_num : ((2 : ℤ) : ℂ) ≠ 0)).1 this
  refine (injective_iff_map_eq_zero Ψ).2 fun x hx => ?_
  exact (Submodule.mem_bot ℂ).1 (hJ.inf_eq_bot ▸
    ⟨hx, Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) S hE hF x⟩)

/-- **A weight representation at one is a module of the Lie algebra of the group**, in which the
images of the generators act by its operators and the torus by the weights. -/
theorem exists_extension (W : Canon.WeightRepresentation R (1 : ℂˣ)) :
    ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ W.space,
      (∀ i, σ (Ψ (genE ℂ (Matrix.of D.a) i)) = W.E i) ∧
      (∀ i, σ (Ψ (genF ℂ (Matrix.of D.a) i)) = W.F i) ∧
      ∀ (x : lieSubalgebra G T) μ, ∀ v ∈ W.weightSpace μ,
        σ (x : lieAlgebra G) v = φ μ x • v := by
  classical
  have hD := h.reductive.finiteType
  have := hD.1
  cases nonempty_fintype I
  let π : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ W.space :=
    Canon.SerreAlgebra.lift (Canon.WeightRepresentation.isSerreFamily W)
  have hπ : ∀ i, π (genH ℂ (Matrix.of D.a) i) =
        W.weightScalar (fun μ => (R.coroot i μ : ℂ)) ∧
      π (genE ℂ (Matrix.of D.a) i) = W.E i ∧ π (genF ℂ (Matrix.of D.a) i) = W.F i :=
    fun i => Canon.SerreAlgebra.lift_gen (k := ℂ)
      (Canon.WeightRepresentation.isSerreFamily W) i
  let τ : lieSubalgebra G T →ₗ[ℂ] Module.End ℂ W.space :=
    { toFun := fun x => W.weightScalar fun μ => φ μ x
      map_add' := fun x y => W.ext_weight fun μ v hv => by
        simp [W.weightScalar_apply _ hv, add_smul]
      map_smul' := fun c x => W.ext_weight fun μ v hv => by
        simp [W.weightScalar_apply _ hv, smul_smul] }
  have hτ : ∀ x μ, ∀ v ∈ W.weightSpace μ, τ x v = φ μ x • v := fun x μ v hv =>
    W.weightScalar_apply _ hv
  let P : D.lieAlgebra ℂ × lieSubalgebra G T →ₗ[ℂ] lieAlgebra G :=
    (Ψ : D.lieAlgebra ℂ →ₗ[ℂ] lieAlgebra G).coprod
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
  have hP : ∀ p, P p = Ψ p.1 + (p.2 : lieAlgebra G) := fun p => rfl
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun A => by
    obtain ⟨a, x, e⟩ := h.exists_add A
    exact ⟨(a, x), e⟩)
  let Q : D.lieAlgebra ℂ × lieSubalgebra G T →ₗ[ℂ] Module.End ℂ W.space :=
    (π : D.lieAlgebra ℂ →ₗ[ℂ] Module.End ℂ W.space).coprod τ
  have hker : ∀ p, P p = 0 → Q p = 0 := by
    rintro ⟨a, x⟩ hp
    rw [hP] at hp
    have ha : Ψ a ∈ lieSubalgebra G T := by
      rw [eq_neg_of_add_eq_zero_left hp]
      exact neg_mem x.2
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (Canon.SerreAlgebra.mem_span_genH_of_lie_eq_zero hD fun i =>
        h.injective_hom (by rw [h.map_lie_genH_eq_zero ha i, map_zero]))
    have hx : x = -∑ i, u i • (⟨_, h.genH_mem i⟩ : lieSubalgebra G T) := Subtype.ext (by
      rw [eq_neg_of_add_eq_zero_right hp, ← hu]
      simp [map_sum, map_smul])
    show π a + τ x = 0
    refine W.ext_weight fun μ v hv => ?_
    rw [hx, ← hu]
    simp only [map_neg, map_sum, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, (hπ _).1, W.weightScalar_apply _ hv,
      hτ _ μ v hv, h.apply_genH]
    simp
  let σ₀ : lieAlgebra G →ₗ[ℂ] Module.End ℂ W.space := Q ∘ₗ s
  have hσ : ∀ (a : D.lieAlgebra ℂ) (x : lieSubalgebra G T),
      σ₀ (Ψ a + (x : lieAlgebra G)) = π a + τ x := fun a x => by
    have e : P (s (Ψ a + (x : lieAlgebra G)) - (a, x)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    have := hker _ e
    rwa [map_sub, sub_eq_zero] at this
  have hσΨ : ∀ a, σ₀ (Ψ a) = π a := fun a => by simpa using hσ a 0
  have hσT : ∀ x : lieSubalgebra G T, σ₀ (x : lieAlgebra G) = τ x := fun x => by
    simpa using hσ 0 x
  let C : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
    { carrier := {a | ∀ x : lieSubalgebra G T, ∃ b, Ψ b = ⁅(x : lieAlgebra G), Ψ a⁆ ∧
        π b = ⁅τ x, π a⁆}
      add_mem' := fun {a a'} ha ha' x => by
        obtain ⟨b, e₁, e₂⟩ := ha x
        obtain ⟨b', e₁', e₂'⟩ := ha' x
        exact ⟨b + b', by rw [map_add, map_add, lie_add, e₁, e₁'],
          by rw [map_add, map_add, lie_add, e₂, e₂']⟩
      zero_mem' := fun x => ⟨0, by simp, by simp⟩
      smul_mem' := fun c a ha x => by
        obtain ⟨b, e₁, e₂⟩ := ha x
        exact ⟨c • b, by rw [map_smul, map_smul, lie_smul, e₁],
          by rw [map_smul, map_smul, lie_smul, e₂]⟩
      lie_mem' := fun {a a'} ha ha' x => by
        obtain ⟨b, e₁, e₂⟩ := ha x
        obtain ⟨b', e₁', e₂'⟩ := ha' x
        exact ⟨⁅b, a'⁆ + ⁅a, b'⁆,
          by rw [map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, e₁, e₁',
            ← leibniz_lie],
          by rw [map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, e₂, e₂',
            ← leibniz_lie]⟩ }
  have hC : ∀ a, a ∈ C := Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) C
    (fun i x => ⟨φ (R.root i) x • genE ℂ (Matrix.of D.a) i,
      by rw [map_smul, h.lie_genE],
      W.ext_weight fun μ v hv => by
        simp [(hπ i).2.1, LieRing.of_associative_ring_bracket, hτ _ μ v hv,
          hτ _ _ _ (W.E_mem i μ v hv), add_smul]⟩)
    (fun i x => ⟨-(φ (R.root i) x • genF ℂ (Matrix.of D.a) i),
      by rw [map_neg, map_smul, h.lie_genF],
      W.ext_weight fun μ v hv => by
        simp [(hπ i).2.2, LieRing.of_associative_ring_bracket, hτ _ μ v hv,
          hτ _ _ _ (W.F_mem i μ v hv), sub_smul]⟩)
  have hmix : ∀ (x : lieSubalgebra G T) a,
      σ₀ ⁅(x : lieAlgebra G), Ψ a⁆ = ⁅τ x, π a⁆ := fun x a => by
    obtain ⟨b, e₁, e₂⟩ := hC a x
    rw [← e₁, hσΨ, e₂]
  refine ⟨{ σ₀ with map_lie' := fun {A A'} => ?_ }, fun i => (hσΨ _).trans (hπ i).2.1,
    fun i => (hσΨ _).trans (hπ i).2.2,
    fun x μ v hv => (LinearMap.congr_fun (hσT x) v).trans (hτ x μ v hv)⟩
  obtain ⟨a, x, rfl⟩ := h.exists_add A
  obtain ⟨b, y, rfl⟩ := h.exists_add A'
  show σ₀ _ = ⁅σ₀ _, σ₀ _⁆
  rw [hσ, hσ, add_lie, lie_add, lie_add, ← LieHom.map_lie, map_add, map_add, map_add, hσΨ,
    h.abelian x y, ← lie_skew (Ψ a) (y : lieAlgebra G), map_neg, hmix, hmix, map_zero, add_lie,
    lie_add, lie_add, LieHom.map_lie, ← lie_skew (π a) (τ y)]
  have hcomm : ⁅τ x, τ y⁆ = 0 := W.ext_weight fun μ v hv => by
    simp [LieRing.of_associative_ring_bracket, hτ _ μ v hv, smul_smul, mul_comm]
  rw [hcomm]

end IsGroupMatch

end Bridge.FormalRep

end
