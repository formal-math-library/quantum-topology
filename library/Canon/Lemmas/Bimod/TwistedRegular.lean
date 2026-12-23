import Canon.BraidRep.Basic
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.Twisted

/-!
# Twisted regular bimodules

For an endomorphism `σ` of an algebra `A`, the regular bimodule twisted by `σ` is `A` with the
left action `a · x = σ(a) x`.

* `TensorCat.BimodCatB.nonempty_twisted_unit_tensor_iso`: tensoring with the twisted regular
  bimodule twists the left action of a bimodule;
* `TensorCat.BimodCatB.nonempty_tensorPow_twisted_iso`: the tensor powers of a twisted regular
  bimodule are twisted regular bimodules;
* `TensorCat.BimodCatB.twisted_unit_hom_eq_zero`: over a connected algebra there is no non-zero
  morphism between the regular bimodules twisted by two different endomorphisms.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

section Twist

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : Mon C}

/-- A morphism out of the tensor product of the twisted regular bimodule with `N` that is the
left action of `N` on the tensor product of the underlying objects carries the left action of
the tensor product to the twisted left action of `N`. -/
theorem BimodCatB.twisted_unit_tensor_actLeft_comp (σ : A.X ⟶ A.X) [IsMonHom σ] (N : BimodCatB A)
    (l : (BimodCatB.twisted σ (𝟙_ (BimodCatB A)) ⊗ N : BimodCatB A).X ⟶ N.X)
    (hl : BimodCatB.π (BimodCatB.twisted σ (𝟙_ (BimodCatB A))) N ≫ l = N.actLeft) :
    (BimodCatB.twisted σ (𝟙_ (BimodCatB A)) ⊗ N : BimodCatB A).actLeft ≫ l =
      A.X ◁ l ≫ σ ▷ N.X ≫ N.actLeft := by
  rw [← cancel_epi (A.X ◁ BimodCatB.π (BimodCatB.twisted σ (𝟙_ (BimodCatB A))) N),
    BimodCatB.whiskerLeft_π_actLeft_assoc, hl, ← MonoidalCategory.whiskerLeft_comp_assoc, hl]
  change (α_ A.X A.X N.X).inv ≫ (σ ▷ A.X ≫ μ[A.X]) ▷ N.X ≫ N.actLeft = _
  rw [comp_whiskerRight_assoc, BimodCatB.left_assoc, associator_naturality_left_assoc,
    Iso.inv_hom_id_assoc]
  exact (whisker_exchange_assoc σ N.actLeft N.actLeft).symm

/-- Tensoring with the twisted regular bimodule twists the left action. -/
theorem BimodCatB.nonempty_twisted_unit_tensor_iso (σ : A.X ⟶ A.X) [IsMonHom σ]
    (N : BimodCatB A) :
    Nonempty (BimodCatB.twisted σ (𝟙_ (BimodCatB A)) ⊗ N ≅ BimodCatB.twisted σ N) := by
  have hhi : (λ_ N).hom.hom ≫ (λ_ N).inv.hom = 𝟙 _ := congrArg Bimod.Hom.hom (λ_ N).hom_inv_id
  have hih : (λ_ N).inv.hom ≫ (λ_ N).hom.hom = 𝟙 _ := congrArg Bimod.Hom.hom (λ_ N).inv_hom_id
  let e : (BimodCatB.twisted σ (𝟙_ (BimodCatB A)) ⊗ N : BimodCatB A).X ≅ N.X :=
    ⟨(λ_ N).hom.hom, (λ_ N).inv.hom, hhi, hih⟩
  exact ⟨Bimod.isoOfIso e
    (BimodCatB.twisted_unit_tensor_actLeft_comp σ N e.hom (BimodCatB.πUnitLeft_leftUnitor N))
    (Bimod.Hom.right_act_hom (λ_ N).hom)⟩

/-- The powers of a twisted regular bimodule are twisted regular bimodules. -/
theorem BimodCatB.nonempty_tensorPow_twisted_iso (τ : ℕ → (A.X ⟶ A.X)) [∀ n, IsMonHom (τ n)]
    (h0 : τ 0 = 𝟙 A.X) (hs : ∀ n, τ (n + 1) = τ 1 ≫ τ n) (n : ℕ) :
    Nonempty (BraidRep.tensorPow (BimodCatB.twisted (τ 1) (𝟙_ (BimodCatB A))) n ≅
      BimodCatB.twisted (τ n) (𝟙_ (BimodCatB A))) := by
  induction n with
  | zero =>
    exact ⟨(BimodCatB.twistedIdIso (𝟙_ (BimodCatB A))).symm ≪≫ BimodCatB.twistedCongr h0.symm _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := BimodCatB.nonempty_twisted_unit_tensor_iso (τ 1)
      (BimodCatB.twisted (τ n) (𝟙_ (BimodCatB A)))
    exact ⟨whiskerLeftIso _ e ≪≫ e' ≪≫ eqToIso (BimodCatB.twisted_twisted (τ 1) (τ n) _) ≪≫
      BimodCatB.twistedCongr (hs n).symm _⟩

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- An endomorphism `g` of the underlying object of a connected algebra with
`g (σ(a) b) = σ'(a) g(b)` and `g (b a) = g(b) a`, for two different endomorphisms `σ`, `σ'` of
the object, is zero. -/
theorem eq_zero_of_twisted_mul_comp (hconn : ∀ f : 𝟙_ C ⟶ A.X, ∃ t : k, f = t • η[A.X])
    {σ σ' : A.X ⟶ A.X} (hne : σ ≠ σ') {g : A.X ⟶ A.X}
    (hl : (σ ▷ A.X ≫ μ[A.X]) ≫ g = A.X ◁ g ≫ σ' ▷ A.X ≫ μ[A.X])
    (hr : g ▷ A.X ≫ μ[A.X] = μ[A.X] ≫ g) : g = 0 := by
  obtain ⟨t, rfl⟩ := exists_eq_smul_id_of_comp_mul hconn hr
  have key : ∀ ρ : A.X ⟶ A.X, (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ ρ ▷ A.X ≫ μ[A.X] = ρ := by
    intro ρ
    rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h1 : t • σ = t • σ' := by
    have h2 := congrArg (fun g => (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ g) hl
    simp only [Linear.comp_smul, Category.comp_id, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp, key] at h2
    exact h2
  have ht0 : t = 0 := by
    by_contra h0
    exact hne (smul_right_injective _ h0 h1)
  rw [ht0, zero_smul]

/-- Over a connected algebra there is no non-zero morphism between the regular
bimodules twisted by two different endomorphisms. -/
theorem BimodCatB.twisted_unit_hom_eq_zero
    (hconn : ∀ f : 𝟙_ C ⟶ A.X, ∃ t : k, f = t • η[A.X]) (σ σ' : A.X ⟶ A.X) [IsMonHom σ]
    [IsMonHom σ'] (hne : σ ≠ σ')
    (f : BimodCatB.twisted σ (𝟙_ (BimodCatB A)) ⟶ BimodCatB.twisted σ' (𝟙_ (BimodCatB A))) :
    f = 0 :=
  Bimod.hom_ext _ _ (eq_zero_of_twisted_mul_comp hconn hne (Bimod.Hom.left_act_hom f)
    (Bimod.Hom.right_act_hom f).symm)

end Twist

end TensorCat
