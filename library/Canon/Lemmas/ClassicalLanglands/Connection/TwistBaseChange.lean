import Canon.ClassicalLanglands.ConnectionModuli
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative

/-!
# Base change of the twists of the trivial family

The pullback of the family `(O, d + θ)` along a map `g : T' ⟶ T` of the bases is `(O, d + g^* θ)`.

## Main results

* `ClassicalLanglands.ConnectionLineBundle.IsTwistOfTrivial.pullForm`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Scheme.Modules
  DerivedGeometry TensorProduct

namespace ClassicalLanglands.ConnectionLineBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

/-- Two additive maps out of tensor products agree along a change of the first factor if they do on
pure tensors. -/
private theorem apply_rTensor {k R R' M X : Type u} [CommSemiring k] [AddCommMonoid R]
    [AddCommMonoid R'] [AddCommMonoid M] [AddCommMonoid X] [Module k R] [Module k R'] [Module k M]
    (φ : R →ₗ[k] R') (α : R ⊗[k] M →+ X) (β : R' ⊗[k] M →+ X)
    (h : ∀ r m, α (r ⊗ₜ m) = β (φ r ⊗ₜ m)) (θ : R ⊗[k] M) : α θ = β (φ.rTensor M θ) := by
  induction θ using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => exact h r m
  | add x y hx hy => simp [hx, hy]

/-- A function pulled back twice is pulled back along the composite. -/
private theorem appLE_appLE_of_comp {X Y Z : Scheme.{u}} {a : Z ⟶ Y} {b : Y ⟶ X} {c : Z ⟶ X}
    (e : a ≫ b = c) {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (h₁ : V ≤ b ⁻¹ᵁ U) (h₂ : W ≤ a ⁻¹ᵁ V)
    (h : W ≤ c ⁻¹ᵁ U) (r : Γ(X, U)) : a.appLE V W h₂ (b.appLE U V h₁ r) = c.appLE U W h r := by
  subst e
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- A map to a direct image carries a multiple of the restriction of a global section to the
multiple by the pulled back function. -/
private theorem res_pushApp_smul {X X' : Scheme.{u}} (g : X' ⟶ X) {N : X.Modules} {N' : X'.Modules}
    (φ : N ⟶ (pushforward g).obj N') (s : Γ(N, ⊤)) {V : X.Opens} {W : X'.Opens} (h : W ≤ g ⁻¹ᵁ V)
    (r : Γ(X, V)) : N'.res h (pushApp g φ V (r • N.res le_top s)) =
      g.appLE V W h r • N'.res (le_top : W ≤ g ⁻¹ᵁ ⊤) (pushApp g φ ⊤ s) := by
  rw [app_smul_pushforward, res_smul, ← res_app_pushforward, res_res]
  rfl

variable {k : Type u} [Field k] {A T T' : Over (Spec (CommRingCat.of k))}

/-- The pullback along `g : T' ⟶ T` of a one-form on `A` with coefficients on `T`. -/
def pullForm (g : T' ⟶ T) (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A) :
    Γ(T'.left, ⊤) ⊗[k] globalOneForms A :=
  pullForms A g θ

/-- The values of a pulled back one-form are the pullbacks of its values. -/
private theorem appLE_formValue (g : T' ⟶ T) {U : A.left.Opens} {V : (A ⊗ T).left.Opens}
    {W : (A ⊗ T').left.Opens} (hV : V ≤ (fst A T).left ⁻¹ᵁ U) (hW : W ≤ (fst A T').left ⁻¹ᵁ U)
    (i : W ≤ (A ◁ g).left ⁻¹ᵁ V) (P : vectorFields A U)
    (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A) :
    (A ◁ g).left.appLE V W i (formValue hV P θ) = formValue hW P (pullForm g θ) := by
  let G : Γ((A ⊗ T).left, V) →+* Γ((A ⊗ T').left, W) := ((A ◁ g).left.appLE V W i).hom
  have hf : (A ◁ g).left ≫ (fst A T).left = (fst A T').left :=
    congrArg CommaMorphism.left (whiskerLeft_fst A g)
  have hs : (A ◁ g).left ≫ (snd A T).left = (snd A T').left ≫ g.left :=
    congrArg CommaMorphism.left (whiskerLeft_snd A g)
  refine apply_rTensor _ (G.toAddMonoidHom.comp (formValue hV P)) (formValue hW P) (fun r ω => ?_) θ
  have h₁ : G (pullGlobal V r) =
      pullGlobal W (pullSection g (U := ⊤) (V := ⊤) (fun _ _ => trivial) r) :=
    (appLE_appLE_of_comp hs (U := ⊤) _ i (fun _ _ => trivial) r).trans
      (appLE_appLE_of_comp rfl _ _ _ r).symm
  have h₂ : ∀ a : Γ(A.left, U), G (pullSection (fst A T) hV a) = pullSection (fst A T') hW a :=
    appLE_appLE_of_comp hf hV i hW
  exact (map_mul G _ _).trans (congrArg₂ (· * ·) h₁ (h₂ _))

variable [GrpObj A] {g : T' ⟶ T} {L : ConnectionLineBundle A T} {M : ConnectionLineBundle A T'}
  {θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A}

/-- **The pullback of the family** `(O, d + θ)` along `g` is `(O, d + g^* θ)`. -/
theorem IsTwistOfTrivial.pullForm (h : L.IsTwistOfTrivial θ) (f : Hom g L M) :
    M.IsTwistOfTrivial (pullForm g θ) := by
  obtain ⟨s, hs, h₀, hd⟩ := h
  let G := (A ◁ g).left
  have := f.isIso_map
  have hs' : IsGenerator M.obj (pushApp G f.map ⊤ s) :=
    isGenerator_app_of_adjoint_isIso G f.map L.isInvertible hs
  refine ⟨pushApp G f.map ⊤ s, hs', ?_, fun U W hW P => ?_⟩
  · exact (f.map_atZero ⊤ s).trans ((congrArg _ h₀).trans (map_one _))
  · have hf : G ≫ (fst A T).left = (fst A T').left :=
      congrArg CommaMorphism.left (whiskerLeft_fst A g)
    let V := (fst A T).left ⁻¹ᵁ U
    have hV : W ≤ G ⁻¹ᵁ V := (congrArg (fun p => W ≤ p ⁻¹ᵁ U) hf).mpr hW
    let l : Γ(L.obj, V) := L.obj.res le_top s
    let φ : Γ(L.obj, V) →+ Γ(M.obj, W) :=
      (AddMonoidHom.mk' (M.obj.res hV) (res_add hV)).comp (pushApp G f.map V)
    have hφ : ∀ r : Γ((A ⊗ T).left, V), φ (r • l) =
        G.appLE V W hV r • M.obj.res le_top (pushApp G f.map ⊤ s) :=
      res_pushApp_smul G f.map s hV
    have h₁ : φ l = M.obj.res le_top (pushApp G f.map ⊤ s) :=
      (congrArg φ (one_smul _ l).symm).trans ((hφ 1).trans
        ((congrArg (· • M.obj.res le_top (pushApp G f.map ⊤ s))
          (map_one (G.appLE V W hV).hom)).trans (one_smul _ _)))
    have h₂ : φ (L.connection.act le_rfl P l) = M.connection.act hW P (φ l) :=
      (congrArg (M.obj.res hV) (f.isHorizontal.2 U V le_rfl P l)).trans
        (M.connection.act_map _ hV P _)
    have h₃ : L.connection.act le_rfl P l = formValue le_rfl P θ • l := hd U V le_rfl P
    exact (congrArg (M.connection.act hW P) h₁.symm).trans (h₂.symm.trans ((congrArg φ h₃).trans
      ((hφ _).trans (congrArg (· • M.obj.res le_top (pushApp G f.map ⊤ s))
        (appLE_formValue g le_rfl hW hV P θ)))))

end ClassicalLanglands.ConnectionLineBundle

end
