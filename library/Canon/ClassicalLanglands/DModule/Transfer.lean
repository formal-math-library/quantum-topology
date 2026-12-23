import Canon.ClassicalLanglands.DModule.GermAction
import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.ClassicalLanglands.DModule.RelativeTensor
import Mathlib.Algebra.Category.ModuleCat.Presheaf

/-!
# The transfer bimodules of a morphism

For a morphism `f : Y ⟶ Y'` of schemes smooth over a field of characteristic zero, `D_{Y→Y'}` is
the sheaf of differential operators `f⁻¹O_{Y'} → O_Y`, on which `D_Y` acts by composition on the
left and `D_{Y'}` on the right, and `D_{Y'←Y}` is the sheaf of differential operators
`f⁻¹ω_{Y'} → ω_Y`, on which `f⁻¹D_{Y'}` acts on the left and `D_Y` on the right through the
transposes. In coordinates these are `O_Y ⊗ f⁻¹D_{Y'}` and `ω_Y ⊗ f⁻¹(D_{Y'} ⊗ ω_{Y'}⁻¹)`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry MulOpposite

namespace ClassicalLanglands

namespace OperatorSetting

variable {X Z : TopCat.{u}} {g : X ⟶ Z} {k : Type u} [CommRing k] {S : OperatorSetting g k}
  {U : Opens X} {V₀ V₁ : Opens Z} {h₀ : U ≤ (Opens.map g).obj V₀} {h₁ : U ≤ (Opens.map g).obj V₁}
  {A B C : ∀ V : {V : Opens Z // V ≤ V₀}, Module.End k (S.M V.1)}
  {D : ∀ V : {V : Opens Z // V ≤ V₁}, Module.End k (S.M V.1)}

lemma resM_apply (hA : ∀ {V V' : Opens Z} (hV : V ≤ V₀) (hV' : V' ≤ V₀) (h : V' ≤ V) (m : S.M V),
      S.resM h (A ⟨V, hV⟩ m) = A ⟨V', hV'⟩ (S.resM h m))
    (V V' : {V : Opens Z // V ≤ V₀}) (h : V'.1 ≤ V.1) (m : S.M V.1) :
    S.resM h (A V m) = A V' (S.resM h m) :=
  hA V.2 V'.2 h m

lemma resN_apply {Q : ∀ U' : {U' : Opens X // U' ≤ U}, Module.End k (S.N U'.1)}
    (hQ : ∀ {T T' : Opens X} (hT : T ≤ U) (hT' : T' ≤ U) (h : T' ≤ T) (n : S.N T),
      S.resN h (Q ⟨T, hT⟩ n) = Q ⟨T', hT'⟩ (S.resN h n))
    (T T' : {U' : Opens X // U' ≤ U}) (h : T'.1 ≤ T.1) (n : S.N T.1) :
    S.resN h (Q T n) = Q T' (S.resN h n) :=
  hQ T.2 T'.2 h n

lemma precompose_one {hA hA' hres hres'} (e : ∀ V m, A V m = m) (φ : S.operators U) :
    S.precompose h₀ A hA hA' hres hres' φ = φ :=
  operators_ext fun p m =>
    (congrArg (φ.1 (shrink h₀ p)) (e _ _)).trans (apply_shrink φ h₀ p m hres')

lemma precompose_mul {hA hA' hB hB' hC hC' hres hres'} (e : ∀ V m, C V m = A V (B V m))
    (φ : S.operators U) : S.precompose h₀ C hC hC' hres hres' φ =
      S.precompose h₀ B hB hB' hres hres' (S.precompose h₀ A hA hA' hres hres' φ) :=
  operators_ext fun p _ => ((congrArg (φ.1 (shrink h₀ p)) (e _ _)).trans
    (apply_shrink φ h₀ (shrink h₀ p) _ hres').symm).trans
      (congrArg (φ.1 (shrink h₀ (shrink h₀ p)))
        (hA ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ⟨p.1.1 ⊓ V₀ ⊓ V₀, inf_le_right⟩ inf_le_left _))

lemma precompose_zero {hA hA' hres hres'} (e : ∀ V m, A V m = 0) (φ : S.operators U) :
    S.precompose h₀ A hA hA' hres hres' φ = 0 :=
  operators_ext fun p _ =>
    (congrArg (φ.1 (shrink h₀ p)) (e _ _)).trans (φ.1 (shrink h₀ p)).map_zero

lemma precompose_add {hA hA' hB hB' hC hC' hres hres'} (e : ∀ V m, C V m = A V m + B V m)
    (φ : S.operators U) : S.precompose h₀ C hC hC' hres hres' φ =
      S.precompose h₀ A hA hA' hres hres' φ + S.precompose h₀ B hB hB' hres hres' φ :=
  operators_ext fun p _ =>
    (congrArg (φ.1 (shrink h₀ p)) (e _ _)).trans ((φ.1 (shrink h₀ p)).map_add _ _)

lemma precompose_map {hA hA' hD hD' hres hres'} (hV : V₁ ≤ V₀)
    (e : ∀ V m, D V m = A ⟨V.1, V.2.trans hV⟩ m) (φ : S.operators U) :
    S.precompose h₁ D hD hD' hres hres' φ = S.precompose h₀ A hA hA' hres hres' φ :=
  operators_ext fun p m => by
    refine (congrArg (φ.1 (shrink h₁ p)) ((e _ _).trans ?_)).trans
      ((φ.2.1 (shrink h₀ p) (shrink h₁ p) (inf_le_inf_left _ hV) le_rfl
        (A ⟨p.1.1 ⊓ V₀, inf_le_right⟩ (S.resM inf_le_left m))).symm.trans (hres' _))
    exact (congrArg (A _) (hres inf_le_left (inf_le_inf_left _ hV) m).symm).trans
      (hA ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ⟨p.1.1 ⊓ V₁, inf_le_right.trans hV⟩ (inf_le_inf_left _ hV)
        (S.resM inf_le_left m)).symm

section End

variable {T : (Opens X)ᵒᵖ} {a b c : S.operators T.unop →+ S.operators T.unop}

lemma end_eq_one (h : ∀ φ, a φ = φ) : @Eq (AddMonoid.End (S.presheaf.obj T)) a 1 :=
  DFunLike.ext _ _ h

lemma end_eq_mul (h : ∀ φ, a φ = b (c φ)) : @Eq (AddMonoid.End (S.presheaf.obj T)) a
    (HMul.hMul (α := AddMonoid.End (S.presheaf.obj T)) (β := AddMonoid.End (S.presheaf.obj T))
      b c) :=
  DFunLike.ext _ _ h

lemma end_eq_zero (h : ∀ φ, a φ = 0) : @Eq (AddMonoid.End (S.presheaf.obj T)) a 0 :=
  DFunLike.ext _ _ h

lemma end_eq_add (h : ∀ φ, a φ = b φ + c φ) : @Eq (AddMonoid.End (S.presheaf.obj T)) a
    (HAdd.hAdd (α := AddMonoid.End (S.presheaf.obj T)) (β := AddMonoid.End (S.presheaf.obj T))
      b c) :=
  DFunLike.ext _ _ h

end End

section Postcompose

variable {P Q R : ∀ U' : {U' : Opens X // U' ≤ U}, Module.End k (S.N U'.1)}

lemma postcompose_one {hP hP'} (e : ∀ T n, P T n = n) (φ : S.operators U) :
    S.postcompose P hP hP' φ = φ :=
  operators_ext fun _ _ => e _ _

lemma postcompose_mul {hP hP' hQ hQ' hR hR'} (e : ∀ T n, R T n = P T (Q T n))
    (φ : S.operators U) :
    S.postcompose R hR hR' φ = S.postcompose P hP hP' (S.postcompose Q hQ hQ' φ) :=
  operators_ext fun _ _ => e _ _

lemma postcompose_zero {hP hP'} (e : ∀ T n, P T n = 0) (φ : S.operators U) :
    S.postcompose P hP hP' φ = 0 :=
  operators_ext fun _ _ => e _ _

lemma postcompose_add {hP hP' hQ hQ' hR hR'} (e : ∀ T n, R T n = P T n + Q T n)
    (φ : S.operators U) :
    S.postcompose R hR hR' φ = S.postcompose P hP hP' φ + S.postcompose Q hQ hQ' φ :=
  operators_ext fun _ _ => e _ _

end Postcompose

lemma restrict_precompose {U' : Opens X} {hA hA' hres hres'} (h : U' ≤ U) (φ : S.operators U) :
    S.restrict h (S.precompose h₀ A hA hA' hres hres' φ) =
      S.precompose (h.trans h₀) A hA hA' hres hres' (S.restrict h φ) :=
  operators_ext fun _ _ => rfl

end OperatorSetting

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))}

section Functions

variable (f : Y ⟶ Y')

/-- An operator of `Y` composed with a family of operators `f⁻¹O → O`. -/
def transferPostcompose {U : Y.left.Opens} (Q : differentialOperatorsOn Y U) :
    (functionSetting f).operators U →+ (functionSetting f).operators U :=
  (functionSetting f).postcompose (fun V => Q.1 V) (fun V V' h s => Q.2.1 V V' h s) fun x hx => by
    obtain ⟨W, hW, n, hn⟩ := exists_order_operator Q x hx
    exact ⟨W, hW, n, fun p hp => IsOrderLE.change (pullbackSections f p.2.2) (fun _ => rfl)
      (fun _ => rfl) (hn ⟨p.1.2, p.2.1⟩ hp)⟩

/-- The left action of the operators of `Y`. -/
def transferLeftAction (U : Y.left.Opens) :
    differentialOperatorsOn Y U →+* AddMonoid.End ((functionSetting f).operators U) where
  toFun Q := transferPostcompose f Q
  map_one' := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl
  map_mul' _ _ := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl
  map_zero' := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl
  map_add' _ _ := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl

/-- The sections of `D_{Y→Y'}` are modules over the operators of `Y`. -/
@[implicit_reducible]
def transferModule (U : (TopologicalSpace.Opens Y.left.toTopCat)ᵒᵖ) :
    Module ((differentialOperatorSheaf Y).obj.obj U) ((functionSetting f).presheaf.obj U) :=
  Module.compHom ((functionSetting f).operators U.unop) (transferLeftAction f U.unop)

/-- A family of operators `f⁻¹O → O` composed with an operator of `Y'`. -/
def transferPrecompose {U : Y.left.Opens} {V₀ : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y' V₀) :
    (functionSetting f).operators U →+ (functionSetting f).operators U :=
  (functionSetting f).precompose h (fun V => P.1 V) (fun V V' h s => P.2.1 V V' h s)
    (exists_order_operator P)
    (fun h h' m => restrictSections_restrictSections Y' h h' m)
    (fun n => restrictSections_self Y _ n)

lemma transferPrecompose_apply {U : Y.left.Opens} {V₀ : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y' V₀) (φ : (functionSetting f).operators U)
    (p : OperatorIndex f.left.base U) (m : Γ(Y'.left, p.1.1)) :
    (transferPrecompose f h P φ).1 p m = φ.1 (OperatorSetting.shrink h p)
      (P.1 ⟨p.1.1 ⊓ V₀, inf_le_right⟩ (restrictSections Y' inf_le_left m)) := rfl

/-- The right action of the operators of `Y'` commutes with the left one. -/
def transferRightEnd {U : Y.left.Opens} {V₀ : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y' V₀) :
    letI := transferModule f (.op U)
    Module.End ((differentialOperatorSheaf Y).obj.obj (.op U))
      ((functionSetting f).presheaf.obj (.op U)) :=
  letI := transferModule f (.op U)
  { toFun := fun φ => transferPrecompose f h P φ
    map_add' := fun φ ψ => map_add (transferPrecompose f h P) φ ψ
    map_smul' := fun _ _ => OperatorSetting.operators_ext fun _ _ => rfl }

section Right

variable {U : Y.left.Opens} {V₀ : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)

lemma transferRightEnd_one : transferRightEnd f h 1 = 1 :=
  letI := transferModule f (.op U)
  LinearMap.ext fun φ => by
    change transferPrecompose f h 1 φ = φ
    unfold transferPrecompose
    exact OperatorSetting.precompose_one (fun _ _ => rfl) φ

lemma transferRightEnd_mul (P P' : (differentialOperatorsOn Y' V₀)ᵐᵒᵖ) :
    transferRightEnd f h (P * P').unop =
      transferRightEnd f h P.unop * transferRightEnd f h P'.unop :=
  letI := transferModule f (.op U)
  LinearMap.ext fun φ => by
    change transferPrecompose f h (P'.unop * P.unop) φ =
      transferPrecompose f h P.unop (transferPrecompose f h P'.unop φ)
    unfold transferPrecompose
    exact OperatorSetting.precompose_mul (fun _ _ => rfl) φ

lemma transferRightEnd_zero : transferRightEnd f h 0 = 0 :=
  letI := transferModule f (.op U)
  LinearMap.ext fun φ => by
    change transferPrecompose f h 0 φ = 0
    unfold transferPrecompose
    exact OperatorSetting.precompose_zero (fun _ _ => rfl) φ

lemma transferRightEnd_add (P P' : (differentialOperatorsOn Y' V₀)ᵐᵒᵖ) :
    transferRightEnd f h (P + P').unop =
      transferRightEnd f h P.unop + transferRightEnd f h P'.unop :=
  letI := transferModule f (.op U)
  LinearMap.ext fun φ => by
    change transferPrecompose f h (P.unop + P'.unop) φ =
      transferPrecompose f h P.unop φ + transferPrecompose f h P'.unop φ
    unfold transferPrecompose
    exact OperatorSetting.precompose_add (fun _ _ => rfl) φ

lemma restrict_transferPrecompose {U' : Y.left.Opens} (i : U' ≤ U)
    (P : differentialOperatorsOn Y' V₀) (φ : (functionSetting f).operators U) :
    (functionSetting f).restrict i (transferPrecompose f h P φ) =
      transferPrecompose f (i.trans h) P ((functionSetting f).restrict i φ) := by
  unfold transferPrecompose
  exact OperatorSetting.restrict_precompose i φ

lemma transferPrecompose_map {V₁ : Y'.left.Opens} (hV : V₀ ≤ V₁)
    (P : differentialOperatorsOn Y' V₁) (φ : (functionSetting f).operators U) :
    transferPrecompose f h (restrictOperators Y' hV P) φ =
      transferPrecompose f (h.trans ((Opens.map f.left.base).map (homOfLE hV)).le) P φ := by
  unfold transferPrecompose
  exact OperatorSetting.precompose_map hV (fun _ _ => rfl) φ

end Right

/-- The transfer bimodule `D_{Y→Y'}`: on an open `U` of `Y`, the families of `k`-linear maps from
functions on the opens `V` of `Y'` to functions on the opens inside `U ∩ f⁻¹V`, compatible with
restriction and of bounded order near every point, with `D_Y` acting on the left and `D_{Y'}` on
the right by composition. For smooth `Y` and `Y'` it is `O_Y ⊗_{f⁻¹O} f⁻¹D_{Y'}`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules, §2.2; Mustaţă, D-modules and singularities; Schnell,
Algebraic D-modules
Convention: `f^*D_{Y'} = O_Y ⊗_{f⁻¹O} f⁻¹D_{Y'}` in its equivalent form as differential operators `f⁻¹O_{Y'} → O_Y`, where `a ⊗ P` is `P`, then the pullback of functions, times `a`; isomorphic for smooth `Y'` in characteristic zero, elsewhere a default outside the usual setting. -/
def transferBimodule : RelativeBimodule f.left.base (differentialOperatorSheaf Y).obj
    (differentialOperatorSheaf Y').obj where
  carrier := @PresheafOfModules.ofPresheaf _ _ (differentialOperatorSheaf Y).obj
    (functionSetting f).presheaf (transferModule f)
    fun _ _ _ _ _ => OperatorSetting.operators_ext fun _ _ => rfl
  act {U V₀} h :=
    letI := transferModule f (.op U)
    { toFun := fun P => transferRightEnd f h P.unop
      map_one' := transferRightEnd_one f h
      map_mul' := transferRightEnd_mul f h
      map_zero' := transferRightEnd_zero f h
      map_add' := transferRightEnd_add f h }
  act_map_left i h P φ := restrict_transferPrecompose f h i.le P φ
  act_map_right j h P φ := transferPrecompose_map f h j.le P φ

end Functions

section Forms

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] (f : Y ⟶ Y')

omit [Smooth Y.hom] [Smooth Y'.hom] in
lemma transpose_restrict_apply {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {V V' : X.left.Opens} (hV : V' ≤ V) (P : differentialOperatorsOn X V)
    (W : {W : X.left.Opens // W ≤ V'}) :
    (transpose X V' (restrictOperators X hV P)).unop.1 W =
      (transpose X V P).unop.1 ⟨W.1, W.2.trans hV⟩ :=
  congrArg (fun ψ => (MulOpposite.unop ψ).1 W) (transpose_restrictOperators hV P)

omit [CharZero k] [Smooth Y.hom] [Smooth Y'.hom] in
lemma formOperators_restrict {X : Over (Spec (CommRingCat.of k))} {V₀ : X.left.Opens}
    (ψ : formOperatorsOn X V₀) {V V' : X.left.Opens} (hV : V ≤ V₀) (hV' : V' ≤ V₀) (h : V' ≤ V)
    (η : TopForm X V) :
    TopForm.restrict h (ψ.1 ⟨V, hV⟩ η) = ψ.1 ⟨V', hV'⟩ (TopForm.restrict h η) :=
  ψ.2 ⟨V, hV⟩ ⟨V', hV'⟩ h η

section Apply

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {V : X.left.Opens}
  (W : {W : X.left.Opens // W ≤ V})

lemma transpose_apply_one : (transpose X V 1).unop.1 W = 1 :=
  congrArg (fun ψ => (MulOpposite.unop ψ).1 W) (map_one (transpose X V))

lemma transpose_apply_zero : (transpose X V 0).unop.1 W = 0 :=
  congrArg (fun ψ => (MulOpposite.unop ψ).1 W) (map_zero (transpose X V))

lemma transpose_apply_mul (P Q : differentialOperatorsOn X V) :
    (transpose X V (P * Q)).unop.1 W =
      (transpose X V Q).unop.1 W * (transpose X V P).unop.1 W :=
  congrArg (fun ψ => (MulOpposite.unop ψ).1 W) (map_mul (transpose X V) P Q)

lemma transpose_apply_add (P Q : differentialOperatorsOn X V) :
    (transpose X V (P + Q)).unop.1 W =
      (transpose X V P).unop.1 W + (transpose X V Q).unop.1 W :=
  congrArg (fun ψ => (MulOpposite.unop ψ).1 W) (map_add (transpose X V) P Q)

end Apply

/-- A family of operators `f⁻¹ω → ω` composed with the transpose of an operator of `Y'`. -/
def formPrecompose {U : Y.left.Opens} {V₀ : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y' V₀) :
    (formSetting f).operators U →+ (formSetting f).operators U :=
  (formSetting f).precompose h (fun V => (transpose Y' V₀ P).unop.1 V)
    (OperatorSetting.resM_apply (formOperators_restrict (transpose Y' V₀ P).unop))
    (exists_order_transpose P) (fun _ _ _ => rfl) (fun _ => rfl)

omit [Smooth Y.hom] in
lemma formPrecompose_mul {U : Y.left.Opens} {V₀ : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P P' : differentialOperatorsOn Y' V₀) (φ : (formSetting f).operators U) :
    formPrecompose f h (P * P') φ = formPrecompose f h P (formPrecompose f h P' φ) := by
  unfold formPrecompose
  exact OperatorSetting.precompose_mul
    (fun V η => LinearMap.congr_fun (transpose_apply_mul V P P') η) φ

lemma formPrecompose_map {U : Y.left.Opens} {V V' : Y'.left.Opens} (hV : V' ≤ V)
    (h : U ≤ f.left ⁻¹ᵁ V') (P : differentialOperatorsOn Y' V)
    (φ : (formSetting f).operators U) :
    formPrecompose f h (restrictOperators Y' hV P) φ =
      formPrecompose f (h.trans ((Opens.map f.left.base).map (homOfLE hV)).le) P φ := by
  unfold formPrecompose
  exact OperatorSetting.precompose_map hV
    (fun W η => LinearMap.congr_fun (transpose_restrict_apply hV P W) η) φ

omit [Smooth Y.hom] in
lemma restrict_formPrecompose {U U' : Y.left.Opens} {V₀ : Y'.left.Opens} (i : U' ≤ U)
    (h : U ≤ f.left ⁻¹ᵁ V₀) (P : differentialOperatorsOn Y' V₀)
    (φ : (formSetting f).operators U) :
    (formSetting f).restrict i (formPrecompose f h P φ) =
      formPrecompose f (i.trans h) P ((formSetting f).restrict i φ) := by
  unfold formPrecompose
  exact OperatorSetting.restrict_precompose i φ

section Action

variable {U : (TopologicalSpace.Opens Y.left.toTopCat)ᵒᵖ} {V₀ : Y'.left.Opens}
  (h : U.unop ≤ f.left ⁻¹ᵁ V₀)

omit [Smooth Y.hom] in
lemma formAction_one : @Eq (AddMonoid.End ((formSetting f).presheaf.obj U))
    (formPrecompose f h (1 : (differentialOperatorSheaf Y').obj.obj (.op V₀))) 1 := by
  unfold formPrecompose
  exact OperatorSetting.end_eq_one (OperatorSetting.precompose_one
    fun V η => LinearMap.congr_fun (transpose_apply_one V) η)

omit [Smooth Y.hom] in
lemma formAction_mul (P P' : (differentialOperatorSheaf Y').obj.obj (.op V₀)) :
    @Eq (AddMonoid.End ((formSetting f).presheaf.obj U)) (formPrecompose f h (P * P'))
      (HMul.hMul (α := AddMonoid.End ((formSetting f).presheaf.obj U))
        (β := AddMonoid.End ((formSetting f).presheaf.obj U))
        (formPrecompose f h P) (formPrecompose f h P')) := by
  unfold formPrecompose
  exact OperatorSetting.end_eq_mul (OperatorSetting.precompose_mul
    fun V η => LinearMap.congr_fun (transpose_apply_mul V P P') η)

omit [Smooth Y.hom] in
lemma formAction_zero : @Eq (AddMonoid.End ((formSetting f).presheaf.obj U))
    (formPrecompose f h (0 : (differentialOperatorSheaf Y').obj.obj (.op V₀))) 0 := by
  unfold formPrecompose
  exact OperatorSetting.end_eq_zero (OperatorSetting.precompose_zero
    fun V η => LinearMap.congr_fun (transpose_apply_zero V) η)

omit [Smooth Y.hom] in
lemma formAction_add (P P' : (differentialOperatorSheaf Y').obj.obj (.op V₀)) :
    @Eq (AddMonoid.End ((formSetting f).presheaf.obj U)) (formPrecompose f h (P + P'))
      (HAdd.hAdd (α := AddMonoid.End ((formSetting f).presheaf.obj U))
        (β := AddMonoid.End ((formSetting f).presheaf.obj U))
        (formPrecompose f h P) (formPrecompose f h P')) := by
  unfold formPrecompose
  exact OperatorSetting.end_eq_add (OperatorSetting.precompose_add
    fun V η => LinearMap.congr_fun (transpose_apply_add V P P') η)

end Action

/-- The sheaf on `Y` underlying `D_{Y'←Y}`, the operators from top forms of `Y'` to top forms of
`Y`, with the left action of `D_{Y'}`: an operator acts by composing with its transpose first.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules, §2.2; Schnell, Algebraic D-modules -/
def formRelativeAction :
    RelativeAction f.left.base (differentialOperatorSheaf Y').obj where
  carrier := (formSetting f).presheaf
  isSheaf := (formSetting f).isSheaf (fun T hT hcover x hx => by
      obtain ⟨y, hy⟩ := TopForm.exists_gluing T hT hcover x hx
      exact ⟨y, hy, fun z hz => TopForm.ext_nhds fun a ha => by
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcover ha)
        exact ⟨T i, hT i, hi, (hz i).trans (hy i).symm⟩⟩)
    (fun _ _ _ => rfl) (fun _ => rfl)
  act {U V₀} h :=
    { toFun := fun P => formPrecompose f h P
      map_one' := formAction_one f (U := .op U) h
      map_mul' := formAction_mul f (U := .op U) h
      map_zero' := formAction_zero f (U := .op U) h
      map_add' := formAction_add f (U := .op U) h }
  act_res i h P φ := restrict_formPrecompose f i.le h P φ
  act_map j h P φ := formPrecompose_map f j.le h P φ

/-- The operators on forms over the opens inside `U` whose order is bounded near every point. -/
abbrev BoundedFormOperator (U : Y.left.Opens) : Type u :=
  {ψ : formOperatorsOn Y U // ∀ x ∈ U, ∃ W : Y.left.Opens, x ∈ W ∧ ∃ n,
    ∀ V : {V : Y.left.Opens // V ≤ U}, V.1 ≤ W →
      IsOrderLE (formMulHom Y V.1) (formMulHom Y V.1) n (ψ.1 V)}

/-- The transpose of an operator on `V`, on the forms of the opens inside `U ⊆ V`. -/
def transposeOn {U V : Y.left.Opens} (h : U ≤ V) (Q : differentialOperatorsOn Y V) :
    BoundedFormOperator (Y := Y) U :=
  ⟨restrictFormOperators Y h (transpose Y V Q).unop, fun x hx => by
    obtain ⟨W, hW, n, hn⟩ := exists_order_transpose Q x (h hx)
    exact ⟨W, hW, n, fun V' hV' => hn ⟨V'.1, V'.2.trans h⟩ hV'⟩⟩

/-- A family of operators `f⁻¹ω → ω` composed with an operator on forms of `Y`. -/
def formPostcompose {U : Y.left.Opens} (ψ : BoundedFormOperator (Y := Y) U) :
    (formSetting f).operators U →+ (formSetting f).operators U :=
  (formSetting f).postcompose (fun U' => ψ.1.1 U')
    (OperatorSetting.resN_apply (formOperators_restrict ψ.1))
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := ψ.2 x hx
      exact ⟨W, hW, n, fun p hp => IsOrderLE.change (pullbackSections f p.2.2) (fun _ => rfl)
        (fun _ => rfl) (hn ⟨p.1.2, p.2.1⟩ hp)⟩

lemma transposeOn_map {U V V' : Y.left.Opens} (hV : V' ≤ V) (h : U ≤ V') (h' : U ≤ V)
    (Q : differentialOperatorsOn Y V) :
    transposeOn h (restrictOperators Y hV Q) = transposeOn h' Q :=
  Subtype.ext (by
    change restrictFormOperators Y h (transpose Y V' (restrictOperators Y hV Q)).unop =
      restrictFormOperators Y h' (transpose Y V Q).unop
    rw [transpose_restrictOperators]
    rfl)

section Post

variable {U V : Y.left.Opens} (h : U ≤ V)

lemma formPostcompose_one (φ : (formSetting f).operators U) :
    formPostcompose f (transposeOn h 1) φ = φ := by
  unfold formPostcompose
  exact OperatorSetting.postcompose_one
    (fun T η => LinearMap.congr_fun (transpose_apply_one (X := Y) ⟨T.1, T.2.trans h⟩) η) φ

lemma formPostcompose_mul (Q Q' : differentialOperatorsOn Y V) (φ : (formSetting f).operators U) :
    formPostcompose f (transposeOn h (Q' * Q)) φ =
      formPostcompose f (transposeOn h Q) (formPostcompose f (transposeOn h Q') φ) := by
  unfold formPostcompose
  exact OperatorSetting.postcompose_mul
    (fun T η => LinearMap.congr_fun (transpose_apply_mul (X := Y) ⟨T.1, T.2.trans h⟩ Q' Q) η) φ

lemma formPostcompose_zero (φ : (formSetting f).operators U) :
    formPostcompose f (transposeOn h 0) φ = 0 := by
  unfold formPostcompose
  exact OperatorSetting.postcompose_zero
    (fun T η => LinearMap.congr_fun (transpose_apply_zero (X := Y) ⟨T.1, T.2.trans h⟩) η) φ

lemma formPostcompose_add (Q Q' : differentialOperatorsOn Y V) (φ : (formSetting f).operators U) :
    formPostcompose f (transposeOn h (Q + Q')) φ =
      formPostcompose f (transposeOn h Q) φ + formPostcompose f (transposeOn h Q') φ := by
  unfold formPostcompose
  exact OperatorSetting.postcompose_add
    (fun T η => LinearMap.congr_fun (transpose_apply_add (X := Y) ⟨T.1, T.2.trans h⟩ Q Q') η) φ

end Post

/-- The right action of `D_Y` on `D_{Y'←Y}`: an operator of `Y` acts on the operators between top
forms by composing with its transpose afterwards.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules, §2.2; Schnell, Algebraic D-modules -/
def formRightAction {U V : TopologicalSpace.Opens Y.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 Y.left.toTopCat)).obj V) :
    ((differentialOperatorSheaf Y).obj.obj (.op V))ᵐᵒᵖ →+*
      AddMonoid.End ((formRelativeAction f).carrier.obj (.op U)) where
  toFun Q := formPostcompose f (transposeOn h Q.unop)
  map_one' := DFunLike.ext _ _ fun φ => formPostcompose_one f h φ
  map_mul' Q Q' := DFunLike.ext _ _ fun φ => formPostcompose_mul f h Q.unop Q'.unop φ
  map_zero' := DFunLike.ext _ _ fun φ => formPostcompose_zero f h φ
  map_add' Q Q' := DFunLike.ext _ _ fun φ => formPostcompose_add f h Q.unop Q'.unop φ

/-- The product `φ Q` of a section of `D_{Y'←Y}` with an operator of `Y`. -/
def formRightMul {U V : Y.left.Opens} (h : U ≤ V) (Q : differentialOperatorsOn Y V)
    (φ : (formRelativeAction f).carrier.obj (.op U)) : (formRelativeAction f).carrier.obj (.op U) :=
  formRightAction f (U := U) (V := V) h (op Q) φ

lemma formRightAction_res {U U' V : TopologicalSpace.Opens Y.left.toTopCat} (i : U' ⟶ U)
    (h : U ≤ (Opens.map (𝟙 Y.left.toTopCat)).obj V)
    (Q : (differentialOperatorSheaf Y).obj.obj (.op V))
    (φ : (formRelativeAction f).carrier.obj (.op U)) :
    (formRelativeAction f).carrier.map i.op (formRightAction f h (op Q) φ) =
      formRightAction f (i.le.trans h) (op Q) ((formRelativeAction f).carrier.map i.op φ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

lemma formRightAction_act {W V : TopologicalSpace.Opens Y.left.toTopCat}
    {V₀ : TopologicalSpace.Opens Y'.left.toTopCat}
    (h : W ≤ (Opens.map (𝟙 Y.left.toTopCat)).obj V) (h₀ : W ≤ (Opens.map f.left.base).obj V₀)
    (Q : ((differentialOperatorSheaf Y).obj.obj (.op V))ᵐᵒᵖ)
    (r : (differentialOperatorSheaf Y').obj.obj (.op V₀))
    (φ : (formRelativeAction f).carrier.obj (.op W)) :
    formRightAction f h Q ((formRelativeAction f).act h₀ r φ) =
      (formRelativeAction f).act h₀ r (formRightAction f h Q φ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

/-- The right action of `D_Y` commutes with that of `f⁻¹D_{Y'}`. -/
lemma formRightAction_smul {U V : TopologicalSpace.Opens Y.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 Y.left.toTopCat)).obj V)
    (Q : ((differentialOperatorSheaf Y).obj.obj (.op V))ᵐᵒᵖ)
    (s : germSubring f.left.base (differentialOperatorSheaf Y').obj U)
    (φ : (formRelativeAction f).carrier.obj (.op U)) :
    formRightAction f h Q ((formRelativeAction f).smul s φ) =
      (formRelativeAction f).smul s (formRightAction f h Q φ) := by
  refine (formRelativeAction f).ext_nhds fun x hx => ?_
  obtain ⟨W, V₀, r, hxW, hr⟩ := s.2 x hx
  refine ⟨W, homOfLE hr.1, hxW, ?_⟩
  refine (formRightAction_res f (homOfLE hr.1) h Q.unop _).trans ?_
  refine Eq.trans ?_ ((formRelativeAction f).res_smul s _ r _ hr.2.1 hr).symm
  refine (congrArg (formRightAction f _ (op Q.unop))
    ((formRelativeAction f).res_smul s φ r _ hr.2.1 hr)).trans ?_
  exact (formRightAction_act f _ hr.2.1 _ r _).trans
    (congrArg _ (formRightAction_res f (homOfLE hr.1) h Q.unop φ).symm)

lemma formRightAction_map {U V V' : TopologicalSpace.Opens Y.left.toTopCat} (j : V' ⟶ V)
    (h : U ≤ (Opens.map (𝟙 Y.left.toTopCat)).obj V')
    (Q : (differentialOperatorSheaf Y).obj.obj (.op V))
    (φ : (formRelativeAction f).carrier.obj (.op U)) :
    formRightAction f h (op ((differentialOperatorSheaf Y).obj.map j.op Q)) φ =
      formRightAction f (h.trans ((Opens.map (𝟙 Y.left.toTopCat)).map j).le) (op Q) φ :=
  congrArg (fun ψ => formPostcompose f ψ φ) (transposeOn_map j.le h _ Q)

/-- The transfer bimodule `D_{Y'←Y}`. For `Y` and `Y'` smooth over a field of characteristic zero it
is isomorphic, as an `(f⁻¹D_{Y'}, D_Y)`-bimodule, to
`ω_Y ⊗_{O_Y} (O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}) ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹` with the usual actions
(`ClassicalLanglands.nonempty_sideChangedTransfer_isoOn`).

On an open `U` of `Y` it consists of the families of `k`-linear maps from top forms on the opens `V`
of `Y'` to top forms on the opens inside `U ∩ f⁻¹V`, compatible with restriction and of bounded
order near every point, with `f⁻¹D_{Y'}` acting on the left and `D_Y` on the right through the
transposes.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules, §2.2; Mustaţă, D-modules and singularities; Schnell,
Algebraic D-modules -/
def transferBimoduleLeft : RelativeBimodule (𝟙 (Y.left.toTopCat))
    (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj
    (differentialOperatorSheaf Y).obj :=
  (formRelativeAction f).toRelativeBimodule (𝟙 Y.left.toTopCat) (differentialOperatorSheaf Y).obj
    (formRightAction f) (formRightAction_smul f) (formRightAction_res f)
    (formRightAction_map f)

end Forms

end ClassicalLanglands
