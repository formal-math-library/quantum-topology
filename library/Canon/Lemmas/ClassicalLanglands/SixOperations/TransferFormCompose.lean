import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompose

/-!
# Composition of differential operators on top forms along maps

For maps `f : X ⟶ Y` and `g : Y ⟶ Z`, differential operators `f⁻¹ω_Y → ω_X` on `U` and
`g⁻¹ω_Z → ω_Y` on an open `V₀` containing the image of `U` compose to differential operators
`(f ≫ g)⁻¹ω_Z → ω_X` on `U`.  Composition commutes with restriction and, through the transposes,
with the operators of `X` and of `Z`, and is balanced over the operators of `Y`.

## Main definitions

* `ClassicalLanglands.composeFormOperators`: the composite.

## Main results

* `ClassicalLanglands.composeFormOperators_formPrecompose`: balance over `D_Y`.
* `ClassicalLanglands.formPostcompose_composeFormOperators`,
  `ClassicalLanglands.formPrecompose_composeFormOperators`: linearity on both sides.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

section Families

variable {A B C : TopCat.{u}} {f : A ⟶ B} {g : B ⟶ C} {k : Type u} [CommRing k] {U : Opens A}
  {V₀ : Opens B} {P : Opens C → Type u} [∀ S, AddCommGroup (P S)] [∀ S, Module k (P S)]
  {Q : Opens B → Type u} [∀ V, AddCommGroup (Q V)] [∀ V, Module k (Q V)]
  {R : Opens A → Type u} [∀ W, AddCommGroup (R W)] [∀ W, Module k (R W)]
  {φ : ∀ p : OperatorIndex f U, Q p.1.1 →ₗ[k] R p.1.2}
  {ψ : ∀ p : OperatorIndex g V₀, P p.1.1 →ₗ[k] Q p.1.2}
  (resP : ∀ {S S' : Opens C}, S' ≤ S → P S →ₗ[k] P S')
  (resQ : ∀ {V V' : Opens B}, V' ≤ V → Q V →ₗ[k] Q V')
  (resR : ∀ {W W' : Opens A}, W' ≤ W → R W →ₗ[k] R W')
  (hφ : ∀ (p q : OperatorIndex f U) (hV : q.1.1 ≤ p.1.1) (hW : q.1.2 ≤ p.1.2) (m : Q p.1.1),
    resR hW (φ p m) = φ q (resQ hV m))
  (hψ : ∀ (p q : OperatorIndex g V₀) (hS : q.1.1 ≤ p.1.1) (hV : q.1.2 ≤ p.1.2) (m : P p.1.1),
    resQ hV (ψ p m) = ψ q (resP hS m))
  {S S' : Opens C} {V V' : Opens B} {W W' : Opens A} {h : W ≤ U ∧ W ≤ (Opens.map f).obj V}
  {i : V ≤ V₀ ∧ V ≤ (Opens.map g).obj S}

include hφ hψ in
/-- The composite of two families commutes with restriction if they do. -/
private lemma restrict_comp {h' : W' ≤ U ∧ W' ≤ (Opens.map f).obj V'}
    {i' : V' ≤ V₀ ∧ V' ≤ (Opens.map g).obj S'} {χ : P S →ₗ[k] R W} {χ' : P S' →ₗ[k] R W'}
    (hχ : χ = φ ⟨(V, W), h⟩ ∘ₗ ψ ⟨(S, V), i⟩) (hχ' : χ' = φ ⟨(V', W'), h'⟩ ∘ₗ ψ ⟨(S', V'), i'⟩)
    (hS : S' ≤ S) (hV : V' ≤ V) (hW : W' ≤ W) (m : P S) : resR hW (χ m) = χ' (resP hS m) := by
  subst hχ hχ'
  exact (hφ ⟨(V, W), h⟩ ⟨(V', W'), h'⟩ hV hW _).trans
    (congrArg (φ ⟨(V', W'), h'⟩) (hψ ⟨(S, V), i⟩ ⟨(S', V'), i'⟩ hS hV m))

include hφ hψ in
/-- The composite may be taken through a smaller open of the middle. -/
private lemma comp_apply_of_le {h' : W ≤ U ∧ W ≤ (Opens.map f).obj V'}
    {i' : V' ≤ V₀ ∧ V' ≤ (Opens.map g).obj S} {χ : P S →ₗ[k] R W}
    (hχ : χ = φ ⟨(V, W), h⟩ ∘ₗ ψ ⟨(S, V), i⟩) (hV : V' ≤ V) (hP : ∀ m : P S, resP le_rfl m = m)
    (hR : ∀ n : R W, resR le_rfl n = n) (m : P S) :
    χ m = φ ⟨(V', W), h'⟩ (ψ ⟨(S, V'), i'⟩ m) :=
  (hR _).symm.trans ((restrict_comp resP resQ resR hφ hψ hχ rfl le_rfl hV le_rfl m).trans
    (congrArg (φ ⟨(V', W), h'⟩ ∘ₗ ψ ⟨(S, V'), i'⟩) (hP m)))

include hφ hψ in
/-- The composite with an operator of the source may be taken through a larger open of the
middle. -/
private lemma comp_source {S₀ : Opens C} {D : ∀ T : {T : Opens C // T ≤ S₀}, Module.End k (P T.1)}
    {h' : W ≤ U ∧ W ≤ (Opens.map f).obj V'} {i : V ≤ V₀ ∧ V ≤ (Opens.map g).obj (S ⊓ S₀)}
    {i' : V' ≤ V₀ ∧ V' ≤ (Opens.map g).obj (S ⊓ S₀)} {χ χ' : P S →ₗ[k] R W}
    (hχ : χ = (φ ⟨(V', W), h'⟩ ∘ₗ ψ ⟨(S ⊓ S₀, V'), i'⟩) ∘ₗ D ⟨S ⊓ S₀, inf_le_right⟩ ∘ₗ
      resP inf_le_left)
    (hχ' : χ' = φ ⟨(V, W), h⟩ ∘ₗ ψ ⟨(S ⊓ S₀, V), i⟩ ∘ₗ D ⟨S ⊓ S₀, inf_le_right⟩ ∘ₗ
      resP inf_le_left) (hV : V' ≤ V) (hP : ∀ m : P (S ⊓ S₀), resP le_rfl m = m)
    (hR : ∀ n : R W, resR le_rfl n = n) (m : P S) : χ m = χ' m := by
  subst hχ hχ'
  exact (comp_apply_of_le resP resQ resR hφ hψ rfl hV hP hR _).symm

include hφ in
/-- An operator of the middle that commutes with restriction may be applied on a smaller open. -/
private lemma comp_middle {D : ∀ T : {T : Opens B // T ≤ V₀}, Module.End k (Q T.1)}
    (hD : ∀ (T T' : {T : Opens B // T ≤ V₀}) (hT : T'.1 ≤ T.1) (m : Q T.1),
      resQ hT (D T m) = D T' (resQ hT m)) {h' : W ≤ U ∧ W ≤ (Opens.map f).obj (V ⊓ V₀)}
    {hV : V ≤ V₀} {η : P S →ₗ[k] Q V} {χ χ' : P S →ₗ[k] R W}
    (hχ : χ = (φ ⟨(V ⊓ V₀, W), h'⟩ ∘ₗ D ⟨V ⊓ V₀, inf_le_right⟩ ∘ₗ resQ inf_le_left) ∘ₗ η)
    (hχ' : χ' = φ ⟨(V, W), h⟩ ∘ₗ D ⟨V, hV⟩ ∘ₗ η) (hR : ∀ n : R W, resR le_rfl n = n) (m : P S) :
    χ m = χ' m := by
  subst hχ hχ'
  exact (congrArg (φ ⟨(V ⊓ V₀, W), h'⟩)
    (hD ⟨V, hV⟩ ⟨V ⊓ V₀, inf_le_right⟩ inf_le_left _).symm).trans
      ((hφ ⟨(V, W), h⟩ ⟨(V ⊓ V₀, W), h'⟩ inf_le_left le_rfl _).symm.trans (hR _))

end Families

/-- Composition of differential operators for two algebras, of which one acts through the other. -/
private lemma isOrderLE_comp {k A B M N L : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup L] [Module k L] {qM : A →ₐ[k] Module.End k M} {qN : A →ₐ[k] Module.End k N}
    {qL : A →ₐ[k] Module.End k L} {rN : B →ₐ[k] Module.End k N} {rL : B →ₐ[k] Module.End k L}
    (ρ : A → B) (hN : ∀ a, qN a = rN (ρ a)) (hL : ∀ a, qL a = rL (ρ a)) {m n : ℕ} {φ : N →ₗ[k] L}
    {ψ : M →ₗ[k] N} (hφ : IsOrderLE rN rL m φ) (hψ : IsOrderLE qM qN n ψ) :
    IsOrderLE qM qL (m + n) (φ ∘ₗ ψ) :=
  (IsOrderLE.change ρ hN hL hφ).comp hψ

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] {X Y Z : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y} {g : Y ⟶ Z}
  {U : X.left.Opens} {V₀ : Y.left.Opens}

/-- The composite of two families on forms. -/
abbrev composeFormFamily (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (formSetting f).Family U)
    (ψ : (formSetting g).Family V₀) : (formSetting (f ≫ g)).Family U := fun p =>
  φ (middleLeft h p) ∘ₗ ψ (middleRight p)

/-- The composite may be taken through any open of `V₀` between. -/
lemma composeFormFamily_apply_of_le (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (formSetting f).operators U)
    (ψ : (formSetting g).operators V₀) (p : OperatorIndex (f ≫ g).left.base U)
    {V : Y.left.Opens} (hV : V ≤ V₀) (hVS : V ≤ g.left ⁻¹ᵁ p.1.1) (hWV : p.1.2 ≤ f.left ⁻¹ᵁ V)
    (η : TopForm Z p.1.1) :
    composeFormFamily h φ.1 ψ.1 p η =
      φ.1 ⟨(V, p.1.2), p.2.1, hWV⟩ (ψ.1 ⟨(p.1.1, V), hV, hVS⟩ η) :=
  comp_apply_of_le (formSetting (f ≫ g)).resM (formSetting f).resM (formSetting (f ≫ g)).resN φ.2.1
    ψ.2.1 (S := p.1.1) (V := V₀ ⊓ g.left ⁻¹ᵁ p.1.1) (W := p.1.2) (h := (middleLeft h p).2)
    (i := (middleRight p).2) (χ := composeFormFamily h φ.1 ψ.1 p) rfl (le_inf hV hVS)
    (fun _ => rfl) (fun _ => rfl) η

/-- The composite of two operators on forms is an operator. -/
lemma composeFormFamily_mem (h : U ≤ f.left ⁻¹ᵁ V₀) (φ : (formSetting f).operators U)
    (ψ : (formSetting g).operators V₀) :
    composeFormFamily h φ.1 ψ.1 ∈ (formSetting (f ≫ g)).operators U := by
  refine ⟨fun p q hS hW η => ?_, fun x hx => ?_⟩
  · have hle : V₀ ⊓ g.left ⁻¹ᵁ q.1.1 ≤ V₀ ⊓ g.left ⁻¹ᵁ p.1.1 :=
      inf_le_inf_left V₀ fun _ hy => hS hy
    exact restrict_comp (formSetting (f ≫ g)).resM (formSetting f).resM (formSetting (f ≫ g)).resN
      φ.2.1 ψ.2.1 (S := p.1.1) (S' := q.1.1) (V := V₀ ⊓ g.left ⁻¹ᵁ p.1.1)
      (V' := V₀ ⊓ g.left ⁻¹ᵁ q.1.1) (W := p.1.2) (W' := q.1.2) (h := (middleLeft h p).2)
      (h' := (middleLeft h q).2) (i := (middleRight p).2) (i' := (middleRight q).2)
      (χ := composeFormFamily h φ.1 ψ.1 p) (χ' := composeFormFamily h φ.1 ψ.1 q) rfl rfl hS hle hW η
  · obtain ⟨W, hxW, a, ha⟩ := φ.2.2 x hx
    obtain ⟨V', hxV', b, hb⟩ := ψ.2.2 (f.left x) (h hx)
    refine ⟨W ⊓ f.left ⁻¹ᵁ V', ⟨hxW, hxV'⟩, a + b, fun p hp => ?_⟩
    let T : Y.left.Opens := V₀ ⊓ g.left ⁻¹ᵁ p.1.1 ⊓ V'
    have hWT : p.1.2 ≤ f.left ⁻¹ᵁ T := fun y hy =>
      ⟨⟨h (p.2.1 hy), p.2.2 hy⟩, (hp hy).2⟩
    have hTS : T ≤ g.left ⁻¹ᵁ p.1.1 := inf_le_left.trans inf_le_right
    have e : composeFormFamily h φ.1 ψ.1 p = φ.1 ⟨(T, p.1.2), p.2.1, hWT⟩ ∘ₗ
        ψ.1 ⟨(p.1.1, T), inf_le_left.trans inf_le_left, hTS⟩ :=
      LinearMap.ext fun η => composeFormFamily_apply_of_le h φ ψ p
        (inf_le_left.trans inf_le_left) hTS hWT η
    rw [e]
    exact isOrderLE_comp (pullbackSections g hTS) (fun _ => rfl)
      (fun c => congrArg (formMulHom X p.1.2) (pullbackSections_comp hWT hTS p.2.2 c))
      (ha ⟨(T, p.1.2), p.2.1, hWT⟩ (hp.trans inf_le_left))
      (hb ⟨(p.1.1, T), inf_le_left.trans inf_le_left, hTS⟩ inf_le_right)

/-- **Composition of differential operators on forms along `f` and along `g`.** -/
def composeFormOperators (h : U ≤ f.left ⁻¹ᵁ V₀) :
    (formSetting f).operators U →+ (formSetting g).operators V₀ →+
      (formSetting (f ≫ g)).operators U :=
  AddMonoidHom.mk' (fun φ => AddMonoidHom.mk'
    (fun ψ => ⟨composeFormFamily h φ.1 ψ.1, composeFormFamily_mem h φ ψ⟩)
    fun _ _ => Subtype.ext (funext fun _ => LinearMap.comp_add _ _ _))
    fun _ _ => AddMonoidHom.ext fun _ => Subtype.ext (funext fun _ => LinearMap.add_comp _ _ _)

/-- The composite through any open of `V₀` between. -/
lemma composeFormOperators_apply_of_le (h : U ≤ f.left ⁻¹ᵁ V₀)
    (φ : (formSetting f).operators U) (ψ : (formSetting g).operators V₀)
    (p : OperatorIndex (f ≫ g).left.base U) {V : Y.left.Opens} (hV : V ≤ V₀)
    (hVS : V ≤ g.left ⁻¹ᵁ p.1.1) (hWV : p.1.2 ≤ f.left ⁻¹ᵁ V) (η : TopForm Z p.1.1) :
    (composeFormOperators h φ ψ).1 p η =
      φ.1 ⟨(V, p.1.2), p.2.1, hWV⟩ (ψ.1 ⟨(p.1.1, V), hV, hVS⟩ η) :=
  composeFormFamily_apply_of_le h φ ψ p hV hVS hWV η

/-- Composition commutes with restriction on the source. -/
lemma restrict_composeFormOperators {U' : X.left.Opens} (hU : U' ≤ U) (h : U ≤ f.left ⁻¹ᵁ V₀)
    (φ : (formSetting f).operators U) (ψ : (formSetting g).operators V₀) :
    (formSetting (f ≫ g)).restrict hU (composeFormOperators h φ ψ) =
      composeFormOperators (hU.trans h) ((formSetting f).restrict hU φ) ψ :=
  rfl

/-- Composition with a restricted operator of the second map. -/
lemma composeFormOperators_restrict {V₁ : Y.left.Opens} (hV : V₁ ≤ V₀) (h : U ≤ f.left ⁻¹ᵁ V₁)
    (h' : U ≤ f.left ⁻¹ᵁ V₀) (φ : (formSetting f).operators U)
    (ψ : (formSetting g).operators V₀) :
    composeFormOperators h φ ((formSetting g).restrict hV ψ) = composeFormOperators h' φ ψ :=
  OperatorSetting.operators_ext fun p η => (composeFormOperators_apply_of_le h' φ ψ p
    (inf_le_left.trans hV) inf_le_right (middleLeft h p).2.2 η).symm

end Ring

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] {f : X ⟶ Y} {g : Y ⟶ Z} {U : X.left.Opens}
  {V₀ : Y.left.Opens}

omit [Smooth Y.hom] [Smooth Z.hom] in
/-- Composition is linear over `D_X`. -/
lemma formPostcompose_composeFormOperators {U' : X.left.Opens} (hU : U ≤ U')
    (h : U ≤ f.left ⁻¹ᵁ V₀) (Q : differentialOperatorsOn X U')
    (φ : (formSetting f).operators U) (ψ : (formSetting g).operators V₀) :
    formPostcompose (f ≫ g) (transposeOn hU Q) (composeFormOperators h φ ψ) =
      composeFormOperators h (formPostcompose f (transposeOn hU Q) φ) ψ :=
  OperatorSetting.operators_ext fun _ _ => rfl

omit [Smooth X.hom] [Smooth Y.hom] in
/-- Composition is linear over `D_Z`. -/
lemma formPrecompose_composeFormOperators {S₀ : Z.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (hS : V₀ ≤ g.left ⁻¹ᵁ S₀) (hUS : U ≤ (f ≫ g).left ⁻¹ᵁ S₀)
    (P : differentialOperatorsOn Z S₀) (φ : (formSetting f).operators U)
    (ψ : (formSetting g).operators V₀) :
    formPrecompose (f ≫ g) hUS P (composeFormOperators h φ ψ) =
      composeFormOperators h φ (formPrecompose g hS P ψ) := by
  refine OperatorSetting.operators_ext fun p η => ?_
  exact comp_source (formSetting (f ≫ g)).resM (formSetting f).resM (formSetting (f ≫ g)).resN φ.2.1
    ψ.2.1 (S := p.1.1) (V := V₀ ⊓ g.left ⁻¹ᵁ p.1.1) (V' := V₀ ⊓ g.left ⁻¹ᵁ (p.1.1 ⊓ S₀))
    (W := p.1.2) (h := (middleLeft h p).2) (h' := (middleLeft h (OperatorSetting.shrink hUS p)).2)
    (i := (OperatorSetting.shrink hS (middleRight p)).2)
    (i' := (middleRight (OperatorSetting.shrink hUS p)).2)
    (D := fun T => (transpose Z S₀ P).unop.1 T)
    (χ := (formPrecompose (f ≫ g) hUS P (composeFormOperators h φ ψ)).1 p)
    (χ' := (composeFormOperators h φ (formPrecompose g hS P ψ)).1 p) rfl rfl
    (inf_le_inf_left V₀ fun _ hy => hy.1) (fun _ => rfl) (fun _ => rfl) η

omit [Smooth X.hom] [Smooth Z.hom] in
/-- Composition is balanced over `D_Y`. -/
theorem composeFormOperators_formPrecompose (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y V₀) (φ : (formSetting f).operators U)
    (ψ : (formSetting g).operators V₀) :
    composeFormOperators h (formPrecompose f h P φ) ψ =
      composeFormOperators h φ (formPostcompose g (transposeOn le_rfl P) ψ) := by
  refine OperatorSetting.operators_ext fun p η => ?_
  exact comp_middle (formSetting f).resM (formSetting (f ≫ g)).resN φ.2.1 (S := p.1.1)
    (V := V₀ ⊓ g.left ⁻¹ᵁ p.1.1) (W := p.1.2) (D := fun T => (transpose Y V₀ P).unop.1 T)
    (OperatorSetting.resM_apply (formOperators_restrict (transpose Y V₀ P).unop))
    (h := (middleLeft h p).2) (h' := (OperatorSetting.shrink h (middleLeft h p)).2)
    (hV := inf_le_left) (η := ψ.1 (middleRight p))
    (χ := (composeFormOperators h (formPrecompose f h P φ) ψ).1 p)
    (χ' := (composeFormOperators h φ (formPostcompose g (transposeOn le_rfl P) ψ)).1 p) rfl rfl
    (fun _ => rfl) η

end ClassicalLanglands
