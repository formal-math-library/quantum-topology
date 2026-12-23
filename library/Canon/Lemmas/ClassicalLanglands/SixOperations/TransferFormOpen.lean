import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenImmersionForms
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame
import Canon.Lemmas.ClassicalLanglands.TopForm.TransposeLocal

/-!
# The left transfer bimodule of an open immersion

For an open immersion `f : X ⟶ Y` of smooth schemes over a field of characteristic zero the
pullback of top forms carries the transpose of an operator moved to the image to the transpose of
the operator.  Hence the differential operators `f⁻¹ω_Y → ω_X` are free over `D_X` on the
pullback of forms, and the two actions on it agree under `D_X = D_Y|_X`.

## Main results

* `ClassicalLanglands.openFormPull_transpose`.
* `ClassicalLanglands.existsUnique_formPostcompose_openFormPullback_eq`.
* `ClassicalLanglands.formPrecompose_openFormPullback`: the two actions agree.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

/-- An operator commutes with restriction of its values. -/
lemma OperatorSetting.resN_apply_eq {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
    {S : OperatorSetting f k} {U : Opens X} (φ : S.operators U) {V V' : Opens Y} {W W' : Opens X}
    (h : W ≤ U ∧ W ≤ (Opens.map f).obj V) (h' : W' ≤ U ∧ W' ≤ (Opens.map f).obj V') (hV : V' ≤ V)
    (hW : W' ≤ W) (m : S.M V) :
    S.resN hW (φ.1 ⟨(V, W), h⟩ m) = φ.1 ⟨(V', W'), h'⟩ (S.resM hV m) :=
  φ.2.1 ⟨(V, W), h⟩ ⟨(V', W'), h'⟩ hV hW m

/-- The value of an operator does not change under restriction of the argument. -/
lemma OperatorSetting.apply_resM {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
    {S : OperatorSetting f k} {U : Opens X} (φ : S.operators U) {V V' : Opens Y} {W : Opens X}
    (h : W ≤ U ∧ W ≤ (Opens.map f).obj V) (h' : W ≤ U ∧ W ≤ (Opens.map f).obj V') (hV : V' ≤ V)
    (m : S.M V) : φ.1 ⟨(V', W), h'⟩ (S.resM hV m) = φ.1 ⟨(V, W), h⟩ m :=
  (OperatorSetting.resN_apply_eq φ h h' hV le_rfl m).symm.trans (S.resN_id _)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsOpenImmersion f.left]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The pullback of forms is linear over the base. -/
lemma openFormPull_base_smul {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (r : k)
    (η : TopForm Y V) : openFormPull f h (r • η) = r • openFormPull f h η :=
  (openFormPull_smul f h (algebraMap k _ r) η).trans
    (congrArg (· • openFormPull f h η) ((pullbackSections f h).commutes r))

/-- The statement that an operator on forms of the source corresponds, under the pullback, to the
transpose of the operator moved to the image. -/
abbrev PullsBack {W : X.left.Opens}
    (p : differentialOperatorsOn X W × (formOperatorsOn X W)ᵐᵒᵖ) : Prop :=
  ∀ (V : {V : Y.left.Opens // V ≤ f.left ''ᵁ W}) (W' : {W' : X.left.Opens // W' ≤ W})
    (h : W'.1 ≤ f.left ⁻¹ᵁ V.1) (η : TopForm Y V.1),
    openFormPull f h ((transpose Y (f.left ''ᵁ W) (imageOperators f W p.1)).unop.1 V η) =
      p.2.unop.1 W' (openFormPull f h η)

omit [Smooth X.hom] in
/-- The pair of a constant pulls back. -/
lemma pullsBack_algebraMap {W : X.left.Opens} (r : k) :
    PullsBack f (algebraMap k (differentialOperatorsOn X W × (formOperatorsOn X W)ᵐᵒᵖ) r) := by
  intro V W' h η
  have e₁ : imageOperators f W (algebraMap k (differentialOperatorsOn X W) r) =
      algebraMap k (differentialOperatorsOn Y (f.left ''ᵁ W)) r :=
    ((congrArg (imageOperators f W)
      (congrArg Prod.fst ((mulPair X W).commutes r)).symm).trans
        (imageOperators_mulOn f (algebraMap k Γ(X.left, W) r))).trans
      ((congrArg (mulOn Y (f.left ''ᵁ W)) ((imageFunctions f W).commutes r)).trans
        (congrArg Prod.fst ((mulPair Y (f.left ''ᵁ W)).commutes r)))
  have e₂ := congrArg (transpose Y (f.left ''ᵁ W)) e₁
  rw [AlgHom.commutes] at e₂
  refine (congrArg (fun ψ : (formOperatorsOn Y (f.left ''ᵁ W))ᵐᵒᵖ =>
    openFormPull f h (ψ.unop.1 V η)) e₂).trans ?_
  exact openFormPull_base_smul f h r η

omit [Smooth X.hom] in
/-- Pairs that pull back add. -/
lemma PullsBack.add {W : X.left.Opens}
    {p q : differentialOperatorsOn X W × (formOperatorsOn X W)ᵐᵒᵖ} (hp : PullsBack f p)
    (hq : PullsBack f q) : PullsBack f (p + q) := by
  intro V W' h η
  have e : transpose Y (f.left ''ᵁ W) (imageOperators f W (p + q).1) =
      transpose Y _ (imageOperators f W p.1) + transpose Y _ (imageOperators f W q.1) :=
    (congrArg (transpose Y (f.left ''ᵁ W)) (map_add (imageOperators f W) p.1 q.1)).trans
      (map_add _ _ _)
  refine (congrArg (fun ψ : (formOperatorsOn Y (f.left ''ᵁ W))ᵐᵒᵖ =>
    openFormPull f h (ψ.unop.1 V η)) e).trans ?_
  refine (map_add (openFormPull f h) _ _).trans ?_
  exact congrArg₂ (· + ·) (hp V W' h η) (hq V W' h η)

omit [Smooth X.hom] in
/-- Pairs that pull back multiply. -/
lemma PullsBack.mul {W : X.left.Opens}
    {p q : differentialOperatorsOn X W × (formOperatorsOn X W)ᵐᵒᵖ} (hp : PullsBack f p)
    (hq : PullsBack f q) : PullsBack f (p * q) := by
  intro V W' h η
  have e : transpose Y (f.left ''ᵁ W) (imageOperators f W (p * q).1) =
      transpose Y _ (imageOperators f W p.1) * transpose Y _ (imageOperators f W q.1) :=
    (congrArg (transpose Y (f.left ''ᵁ W)) (map_mul (imageOperators f W) p.1 q.1)).trans
      (map_mul _ _ _)
  refine (congrArg (fun ψ : (formOperatorsOn Y (f.left ''ᵁ W))ᵐᵒᵖ =>
    openFormPull f h (ψ.unop.1 V η)) e).trans ?_
  exact (hq V W' h _).trans (congrArg (q.2.unop.1 W') (hp V W' h η))

omit [Smooth X.hom] in
/-- The pair of a function pulls back. -/
lemma pullsBack_mulOn {W : X.left.Opens} (a : Γ(X.left, W)) :
    PullsBack f (mulOn X W a, MulOpposite.op (formMulOn X W a)) := by
  intro V W' h η
  have e₁ := (congrArg (transpose Y (f.left ''ᵁ W)) (imageOperators_mulOn f a)).trans
    (transpose_mulOn (imageFunctions f W a))
  refine (congrArg (fun ψ : (formOperatorsOn Y (f.left ''ᵁ W))ᵐᵒᵖ =>
    openFormPull f h (ψ.unop.1 V η)) e₁).trans ?_
  refine (openFormPull_smul f h _ η).trans (congrArg (· • openFormPull f h η) ?_)
  have e := restrictSections_pullbackSections f (le_preimage_image f W) h W'.2 V.2 (imageFunctions f W a)
  rw [pullbackSections_imageFunctions] at e
  exact e.symm

omit [Smooth X.hom] in
/-- The pair of a vector field pulls back. -/
lemma pullsBack_vectorField {W : X.left.Opens} (θ : vectorFields X W) :
    PullsBack f (θ.1, MulOpposite.op (-formLieOn X θ)) := by
  intro V W' h η
  have e₁ := (congrArg (transpose Y (f.left ''ᵁ W)) (coe_openVectorField f θ).symm).trans
    (transpose_vectorField (openVectorField f W θ))
  refine (congrArg (fun ψ : (formOperatorsOn Y (f.left ''ᵁ W))ᵐᵒᵖ =>
    openFormPull f h (ψ.unop.1 V η)) e₁).trans ?_
  refine (map_neg (openFormPull f h) _).trans (congrArg Neg.neg ?_)
  exact openFormPull_lieDerivative f h (restrictVectorField W'.2 θ)
    (restrictVectorField V.2 (openVectorField f W θ))
    ((restrictVectorField_trans _ _ _).trans (openVectorField_restrict f W'.2 θ)) η

omit [Smooth X.hom] in
/-- The pairs generated by functions and vector fields pull back. -/
lemma pullsBack_of_mem {W : X.left.Opens}
    {p : differentialOperatorsOn X W × (formOperatorsOn X W)ᵐᵒᵖ}
    (hp : p ∈ transposePairs X W) : PullsBack f p := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨θ, rfl⟩
    · exact pullsBack_mulOn f a
    · exact pullsBack_vectorField f θ
  | algebraMap r => exact pullsBack_algebraMap f r
  | add p q _ _ hp hq => exact hp.add f hq
  | mul p q _ _ hp hq => exact hp.mul f hq

/-- Families of maps that correspond under pullbacks over smaller elements agree there. -/
lemma restrict_pull_eq {A B : Type*} [Preorder A] [Preorder B] {N : A → Type*} {M : B → Type*}
    {R : A → B → Prop} (rN : ∀ {a a' : A}, a' ≤ a → N a → N a')
    (rM : ∀ {b b' : B}, b' ≤ b → M b → M b') (p : ∀ {a : A} {b : B}, R a b → M b → N a)
    (hp : ∀ {a a' : A} {b b' : B} (h : R a b) (h' : R a' b') (ha : a' ≤ a) (hb : b' ≤ b) (m : M b),
      rN ha (p h m) = p h' (rM hb m)) {a₀ a₁ : A} {b₀ b₁ : B}
    {F : ∀ b : {b // b ≤ b₀}, M b.1 → M b.1} {G : ∀ a : {a // a ≤ a₀}, N a.1 → N a.1}
    (hF : ∀ (b b' : {b // b ≤ b₀}) (h : b'.1 ≤ b.1) (m : M b.1), rM h (F b m) = F b' (rM h m))
    (hG : ∀ (a a' : {a // a ≤ a₀}) (h : a'.1 ≤ a.1) (n : N a.1), rN h (G a n) = G a' (rN h n))
    (ha₀ : a₁ ≤ a₀) (hb₀ : b₁ ≤ b₀)
    (loc : ∀ (b : {b // b ≤ b₁}) (a : {a // a ≤ a₁}) (h : R a.1 b.1) (m : M b.1),
      p h (F ⟨b.1, b.2.trans hb₀⟩ m) = G ⟨a.1, a.2.trans ha₀⟩ (p h m))
    (b : {b // b ≤ b₀}) (a : {a // a ≤ a₀}) (h : R a.1 b.1) (m : M b.1) {a' : A} {b' : B}
    (h' : R a' b') (ha : a' ≤ a.1) (hb : b' ≤ b.1) (ha' : a' ≤ a₁) (hb' : b' ≤ b₁) :
    rN ha (p h (F b m)) = rN ha (G a (p h m)) := by
  rw [hp h h' ha hb, hF b ⟨b', hb'.trans hb₀⟩ hb, hG a ⟨a', ha'.trans ha₀⟩ ha, hp h h' ha hb]
  exact loc ⟨b', hb'⟩ ⟨a', ha'⟩ h' (rM hb m)

/-- **The pullback of forms carries the transpose of an operator moved to the image to the
transpose of the operator.** -/
theorem openFormPull_transpose {W : X.left.Opens} (P : differentialOperatorsOn X W)
    (V : {V : Y.left.Opens // V ≤ f.left ''ᵁ W}) (W' : {W' : X.left.Opens // W' ≤ W})
    (h : W'.1 ≤ f.left ⁻¹ᵁ V.1) (η : TopForm Y V.1) :
    openFormPull f h ((transpose Y (f.left ''ᵁ W) (imageOperators f W P)).unop.1 V η) =
      (transpose X W P).unop.1 W' (openFormPull f h η) := by
  refine TopForm.ext_nhds fun x hx => ?_
  obtain ⟨W₁, hW₁, hxW₁, hp⟩ := (mem_transposeGraph X).1 (prod_transpose_mem X P) x (W'.2 hx)
  have eY := transpose_restrictOperators (X := Y) (Scheme.Hom.image_mono f.left hW₁)
    (imageOperators f W P)
  rw [imageOperators_restrictOperators f hW₁ P] at eY
  refine ⟨W'.1 ⊓ W₁, inf_le_left, ⟨hx, hxW₁⟩, restrict_pull_eq (fun hW => TopForm.restrict hW)
    (fun hV => TopForm.restrict hV) (fun h => openFormPull f h) (openFormPull_restrict f)
    (transpose Y (f.left ''ᵁ W) (imageOperators f W P)).unop.2 (transpose X W P).unop.2 hW₁
    (Scheme.Hom.image_mono f.left hW₁) (fun V₁ W₂ h₁ η₁ => ?_) V W' h η
    (a' := W'.1 ⊓ W₁) (b' := V.1 ⊓ f.left ''ᵁ W₁) (fun y hy => ⟨h hy.1, ⟨y, hy.2, rfl⟩⟩)
    inf_le_left inf_le_left inf_le_right inf_le_right⟩
  exact (congrArg (fun ψ : (formOperatorsOn Y (f.left ''ᵁ W₁))ᵐᵒᵖ =>
    openFormPull f h₁ (ψ.unop.1 V₁ η₁)) eY).symm.trans (pullsBack_of_mem f hp V₁ W₂ h₁ η₁)

/-- The pullback of top forms as a map linear over the base. -/
def openFormPullLinear {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) :
    TopForm Y V →ₗ[k] TopForm X W where
  toFun := pulledForm f h
  map_add' := map_add (openFormPull f h)
  map_smul' := openFormPull_base_smul f h

/-- The pullback of top forms, as a differential operator `f⁻¹ω_Y → ω_X`. -/
def openFormPullback (U : X.left.Opens) : (formSetting f).operators U :=
  ⟨fun p => openFormPullLinear f p.2.2,
    fun p q hV hU η => openFormPull_restrict f p.2.2 q.2.2 hU hV η,
    fun _ _ => ⟨⊤, trivial, 0, fun p _ => isOrderLE_zero_iff.2 fun a η =>
      openFormPull_smul f p.2.2 a η⟩⟩

/-- Forms on an open and on its image. -/
def openFormPullEquiv (W : X.left.Opens) : TopForm Y (f.left ''ᵁ W) ≃ₗ[k] TopForm X W :=
  LinearEquiv.ofBijective (openFormPullLinear f (le_preimage_image f W))
    (openFormPull_bijective f W)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The identification of forms commutes with restriction. -/
lemma openFormPullEquiv_restrict {W W' : X.left.Opens} (h : W' ≤ W)
    (η : TopForm Y (f.left ''ᵁ W)) :
    TopForm.restrict h (openFormPullEquiv f W η) =
      openFormPullEquiv f W' (TopForm.restrict (Scheme.Hom.image_mono f.left h) η) :=
  openFormPull_restrict f (le_preimage_image f W) (le_preimage_image f W') h
    (Scheme.Hom.image_mono f.left h) η

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The inverse of the identification of forms is linear over the functions. -/
lemma openFormPullEquiv_symm_smul (W : X.left.Opens) (a : Γ(X.left, W)) (m : TopForm X W) :
    (openFormPullEquiv f W).symm (a • m) =
      imageFunctions f W a • (openFormPullEquiv f W).symm m := by
  apply (openFormPullEquiv f W).injective
  refine ((openFormPullEquiv f W).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (openFormPull_smul f (le_preimage_image f W) (imageFunctions f W a)
    ((openFormPullEquiv f W).symm m)).symm
  exact (congrArg (a • ·) ((openFormPullEquiv f W).apply_symm_apply m).symm).trans
    (congrArg (fun b : Γ(X.left, W) => (b • openFormPullEquiv f W
      ((openFormPullEquiv f W).symm m) : TopForm X W))
      (pullbackSections_imageFunctions f W a).symm)

/-- The endomorphism of the forms on an open given by an operator `f⁻¹ω_Y → ω_X`. -/
abbrev openFormFamily {U : X.left.Opens} (φ : (formSetting f).operators U) : FormEnd X U :=
  fun W => φ.1 ⟨(f.left ''ᵁ W.1, W.1), W.2, le_preimage_image f W.1⟩ ∘ₗ
    (openFormPullEquiv f W.1).symm.toLinearMap

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
lemma openFormFamily_apply {U : X.left.Opens} (φ : (formSetting f).operators U)
    (W : {W : X.left.Opens // W ≤ U}) (η : TopForm Y (f.left ''ᵁ W.1)) :
    openFormFamily f φ W (openFormPullEquiv f W.1 η) =
      φ.1 ⟨(f.left ''ᵁ W.1, W.1), W.2, le_preimage_image f W.1⟩ η :=
  congrArg (φ.1 ⟨(f.left ''ᵁ W.1, W.1), W.2, le_preimage_image f W.1⟩)
    ((openFormPullEquiv f W.1).symm_apply_apply η)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The endomorphisms obtained commute with restriction. -/
lemma openFormFamily_mem {U : X.left.Opens} (φ : (formSetting f).operators U) :
    openFormFamily f φ ∈ formOperatorsOn X U := fun W W' hW η => by
  obtain ⟨ζ, rfl⟩ := (openFormPullEquiv f W.1).surjective η
  rw [openFormFamily_apply, openFormPullEquiv_restrict f hW, openFormFamily_apply]
  exact OperatorSetting.resN_apply_eq φ ⟨W.2, le_preimage_image f W.1⟩
    ⟨W'.2, le_preimage_image f W'.1⟩ (Scheme.Hom.image_mono f.left hW) hW ζ

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The endomorphisms obtained have bounded order near every point. -/
lemma openFormFamily_order {U : X.left.Opens} (φ : (formSetting f).operators U) :
    ∀ x ∈ U, ∃ W : X.left.Opens, x ∈ W ∧ ∃ n, ∀ V : {V : X.left.Opens // V ≤ U}, V.1 ≤ W →
      IsOrderLE (formMulHom X V.1) (formMulHom X V.1) n (openFormFamily f φ V) := fun x hx => by
  obtain ⟨W, hW, n, hn⟩ := φ.2.2 x hx
  refine ⟨W, hW, n, fun V hV => ?_⟩
  exact IsOrderLE.conj (imageFunctions f V.1) (openFormPullEquiv f V.1).symm.toLinearMap
    LinearMap.id (fun r m => openFormPullEquiv_symm_smul f V.1 r m)
    (fun r x => congrArg (fun b : Γ(X.left, V.1) => (b • x : TopForm X V.1))
      (pullbackSections_imageFunctions f V.1 r))
    (hn ⟨(f.left ''ᵁ V.1, V.1), V.2, le_preimage_image f V.1⟩ hV)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
lemma formPostcompose_openFormPullback_apply {U : X.left.Opens} {F : FormEnd X U}
    (hF : F ∈ formOperatorsOn X U)
    (hO : ∀ x ∈ U, ∃ W : X.left.Opens, x ∈ W ∧ ∃ n, ∀ V : {V : X.left.Opens // V ≤ U}, V.1 ≤ W →
      IsOrderLE (formMulHom X V.1) (formMulHom X V.1) n (F V))
    (p : OperatorIndex f.left.base U) (η : TopForm Y p.1.1) :
    (formPostcompose f ⟨⟨F, hF⟩, hO⟩ (openFormPullback f U)).1 p η =
      F ⟨p.1.2, p.2.1⟩ (openFormPull f p.2.2 η) :=
  rfl

omit [Smooth Y.hom] in
/-- **The left transfer bimodule of an open immersion is free over `D_X` on the pullback of
forms.** -/
theorem existsUnique_formPostcompose_openFormPullback_eq {U : X.left.Opens}
    (φ : (formSetting f).operators U) :
    ∃! P, formPostcompose f (transposeOn le_rfl P) (openFormPullback f U) = φ := by
  obtain ⟨P, hP, hPu⟩ := existsUnique_transposeOn_eq
    ⟨⟨openFormFamily f φ, openFormFamily_mem f φ⟩, openFormFamily_order f φ⟩
  refine ⟨P, ?_, fun Q hQ => hPu Q
    (Subtype.ext (Subtype.ext (funext fun W => LinearMap.ext fun η => ?_)))⟩
  · refine (congrArg (fun E => formPostcompose f E (openFormPullback f U)) hP).trans
      (OperatorSetting.operators_ext fun p η => ?_)
    have hle := image_le_of_le_preimage f p.2.2
    have e : openFormPull f p.2.2 η = openFormPullEquiv f p.1.2 (TopForm.restrict hle η) :=
      (openFormPull_restrict_target f p.2.2 (le_preimage_image f p.1.2) hle η).symm
    refine (formPostcompose_openFormPullback_apply f (openFormFamily_mem f φ)
      (openFormFamily_order f φ) p η).trans ?_
    refine (congrArg (openFormFamily f φ ⟨p.1.2, p.2.1⟩) e).trans
      ((openFormFamily_apply f φ ⟨p.1.2, p.2.1⟩ _).trans ?_)
    exact OperatorSetting.apply_resM φ p.2 ⟨p.2.1, le_preimage_image f p.1.2⟩ hle η
  · obtain ⟨ζ, rfl⟩ := (openFormPullEquiv f W.1).surjective η
    refine Eq.trans ?_ (openFormFamily_apply f φ W ζ).symm
    rw [← hQ]
    rfl

omit [Smooth X.hom] [IsOpenImmersion f.left] in
lemma formPrecompose_apply {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P : differentialOperatorsOn Y V) (φ : (formSetting f).operators U)
    (p : OperatorIndex f.left.base U) (η : TopForm Y p.1.1) :
    (formPrecompose f h P φ).1 p η = φ.1 (OperatorSetting.shrink h p)
      ((transpose Y V P).unop.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (TopForm.restrict inf_le_left η)) :=
  rfl

/-- **The two actions on the pullback of forms agree under the identification of operators on an
open with those on its image.** -/
theorem formPrecompose_openFormPullback {U : X.left.Opens} (P : differentialOperatorsOn X U) :
    formPrecompose f (le_preimage_image f U) (imageOperators f U P) (openFormPullback f U) =
      formPostcompose f (transposeOn le_rfl P) (openFormPullback f U) := by
  refine OperatorSetting.operators_ext fun p η => ?_
  refine (formPrecompose_apply f _ _ _ p η).trans ?_
  refine (openFormPull_transpose f P ⟨p.1.1 ⊓ f.left ''ᵁ U, inf_le_right⟩ ⟨p.1.2, p.2.1⟩
    (OperatorSetting.shrink (le_preimage_image f U) p).2.2
    (TopForm.restrict inf_le_left η)).trans ?_
  exact congrArg ((transpose X U P).unop.1 ⟨p.1.2, p.2.1⟩)
    (openFormPull_restrict_target f p.2.2 (OperatorSetting.shrink (le_preimage_image f U) p).2.2
      inf_le_left η)

end ClassicalLanglands
