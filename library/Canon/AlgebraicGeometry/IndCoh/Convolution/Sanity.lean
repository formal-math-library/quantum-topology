import Canon.AlgebraicGeometry.IndCoh.Convolution
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.PointGeometry
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Pointwise ZeroObject

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]
  (F : C ⥤ 𝒟) [d : ∀ X, ExactPairing (F.obj X) (F.obj X)]

/-- Characterisation: `f^!` is the transpose of `f_*`, `⟨f^! φ, x⟩ = ⟨φ, f_* x⟩`. -/
theorem shriekViaDuality_map_evaluation {X Y : C} (f : X ⟶ Y) :
    ((F.shriekViaDuality d).map f.op ▷ F.obj X) ≫ ε_ (F.obj X) (F.obj X) =
      (F.obj Y ◁ F.map f) ≫ ε_ (F.obj Y) (F.obj Y) :=
  letI (X : C) : HasRightDual (F.obj X) := { rightDual := F.obj X, exact := d X }
  rightAdjointMate_comp_evaluation (F.map f)

/-- Characterisation, coevaluation form: `(id ⊗ f^!) η_Y = (f_* ⊗ id) η_X`. -/
theorem coevaluation_shriekViaDuality_map {X Y : C} (f : X ⟶ Y) :
    η_ (F.obj Y) (F.obj Y) ≫ F.obj Y ◁ (F.shriekViaDuality d).map f.op =
      η_ (F.obj X) (F.obj X) ≫ F.map f ▷ F.obj X :=
  letI (X : C) : HasRightDual (F.obj X) := { rightDual := F.obj X, exact := d X }
  coevaluation_comp_rightAdjointMate (F.map f)

/-- Degenerate case: for a constant `F`, `f^!` is the identity. -/
theorem shriekViaDuality_const_map {C : Type u} [Category.{v} C] {𝒟 : Type u₂}
    [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] (V : 𝒟) (p : ExactPairing V V) {X Y : C}
    (f : X ⟶ Y) :
    (((Functor.const C).obj V).shriekViaDuality fun _ => p).map f.op = 𝟙 V := by
  let (X : C) : HasRightDual (((Functor.const C).obj V).obj X) := { rightDual := V, exact := p }
  exact rightAdjointMate_id

end CategoryTheory.Functor

namespace IndCohConvolutionSanity

/-- `ℚⁿ`. -/
abbrev qVec (n : ℕ) : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin n → ℚ)

/-- The category of the `ℚⁿ`, linear maps between them. -/
abbrev QVecCat : Type := InducedCategory (FGModuleCat ℚ) qVec

/-- The standard self-duality of `ℚⁿ`, `⟨x, y⟩ = ∑ xᵢ yᵢ`. -/
@[instance_reducible]
noncomputable def dotPairing (n : ℕ) : ExactPairing (qVec n) (qVec n) :=
  letI := FGModuleCat.exactPairing ℚ (qVec n)
  exactPairingCongrRight (show qVec n ≅ FGModuleCat.FGModuleCatDual ℚ (qVec n) from
    (Pi.basisFun ℚ (Fin n)).toDualEquiv.toFGModuleCatIso)

/-- The standard self-duality is the dot product. -/
theorem toDual_apply (n : ℕ) (φ w : Fin n → ℚ) :
    (Pi.basisFun ℚ (Fin n)).toDual φ w = ∑ i, φ i * w i := by
  conv_lhs => rw [← (Pi.basisFun ℚ (Fin n)).sum_repr w]
  simp only [map_sum, map_smul, Module.Basis.toDual_apply_left,
    Pi.basisFun_repr, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The evaluation of the standard self-duality, `⟨φ, w⟩ = ∑ φᵢ wᵢ`. -/
theorem dotPairing_evaluation (n : ℕ) (φ w : Fin n → ℚ) :
    (@ExactPairing.evaluation _ _ _ _ _ (dotPairing n)).hom.hom (φ ⊗ₜ[ℚ] w) =
      ∑ i, φ i * w i := by
  rw [← toDual_apply]
  rfl

/-- `⟨g φ, w⟩`. -/
theorem whisker_evaluation {k n : ℕ} (g : qVec k ⟶ qVec n) (φ : Fin k → ℚ) (w : Fin n → ℚ) :
    ((g ▷ qVec n) ≫ @ExactPairing.evaluation _ _ _ _ _ (dotPairing n)).hom.hom (φ ⊗ₜ[ℚ] w) =
      ∑ i, g.hom.hom φ i * w i :=
  dotPairing_evaluation n _ _

/-- `⟨φ, g w⟩`. -/
theorem evaluation_whisker {k n : ℕ} (g : qVec k ⟶ qVec n) (φ : Fin n → ℚ) (w : Fin k → ℚ) :
    ((qVec n ◁ g) ≫ @ExactPairing.evaluation _ _ _ _ _ (dotPairing n)).hom.hom (φ ⊗ₜ[ℚ] w) =
      ∑ i, φ i * g.hom.hom w i :=
  dotPairing_evaluation n _ _

end IndCohConvolutionSanity

open IndCohConvolutionSanity in
/-- Concrete instance: on finite-dimensional `ℚ`-vector spaces `ℚⁿ` with the standard
self-duality, `f^!` is the transpose matrix. -/
theorem CategoryTheory.Functor.shriekViaDuality_dotPairing {m n : QVecCat} (f : m ⟶ n)
    (φ : Fin n → ℚ) :
    @Eq (Fin m → ℚ) ((((inducedFunctor qVec).shriekViaDuality dotPairing).map f.op).hom.hom φ)
      ((LinearMap.toMatrix' f.hom.hom.hom).transpose.mulVec φ) := by
  funext j
  let g : qVec n ⟶ qVec m := ((inducedFunctor qVec).shriekViaDuality dotPairing).map f.op
  have h : ((g ▷ qVec m) ≫ @ExactPairing.evaluation _ _ _ _ _ (dotPairing m)).hom.hom
      (φ ⊗ₜ[ℚ] (Pi.single j 1 : Fin m → ℚ)) =
      ((qVec n ◁ f.hom) ≫ @ExactPairing.evaluation _ _ _ _ _ (dotPairing n)).hom.hom
      (φ ⊗ₜ[ℚ] (Pi.single j 1 : Fin m → ℚ)) :=
    congrArg (fun k => k.hom.hom (φ ⊗ₜ[ℚ] (Pi.single j 1 : Fin m → ℚ)))
      (@CategoryTheory.Functor.shriekViaDuality_map_evaluation _ _ _ _ _ (inducedFunctor qVec)
        dotPairing _ _ f)
  rw [whisker_evaluation, evaluation_whisker] at h
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  refine Eq.trans h ?_
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

namespace ComplementaryLemmas.IndCohPullPushSanity

open AlgebraicGeometry Functor.LaxMonoidal

section Laws

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {𝒟 : Type u₂}
  [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] {W : MorphismProperty C} (P : IndCohPullPush C 𝒟 W)

/-- The direct image along an isomorphism is the pullback along its inverse. -/
theorem push_of_isIso [W.ContainsIdentities] {X Y : C} (e : X ⟶ Y) [IsIso e] (he : W e) :
    P.push e he = P.shriek.map (inv e).op := by
  simpa [P.push_id] using P.baseChange (P.isCartesian_of_isIso (g' := inv e) (f' := 𝟙 Y) (f := e)
    (g := 𝟙 Y) (by simp)) he (W.id_mem Y)

/-- `f_*(F) ⊠ G = (f × id)_*(F ⊠ G)`. -/
theorem push_whiskerRight [W.ContainsIdentities] {X Y : C} (f : X ⟶ Y) (hf : W f) (Z : C)
    (h : W (f ▷ Z)) :
    P.push f hf ▷ P.shriek.obj (op Z) ≫ μ P.shriek (op Y) (op Z) =
      μ P.shriek (op X) (op Z) ≫ P.push (f ▷ Z) h := by
  have := P.tensor_push f (𝟙 Z) hf (W.id_mem Z) (by rwa [tensorHom_id])
  simpa only [P.push_id, tensorHom_id] using this

/-- `F ⊠ f_*(G) = (id × f)_*(F ⊠ G)`. -/
theorem push_whiskerLeft [W.ContainsIdentities] {X Y : C} (f : X ⟶ Y) (hf : W f) (Z : C)
    (h : W (Z ◁ f)) :
    P.shriek.obj (op Z) ◁ P.push f hf ≫ μ P.shriek (op Z) (op Y) =
      μ P.shriek (op Z) (op X) ≫ P.push (Z ◁ f) h := by
  have := P.tensor_push (𝟙 Z) f (W.id_mem Z) hf (by rwa [id_tensorHom])
  simpa only [P.push_id, id_tensorHom] using this

section Group

variable [W.IsMultiplicative] (G : C) [MonObj G] (hm : W (MonObj.mul : G ⊗ G ⟶ G))

/-- **The convolution on a group is associative.** -/
theorem groupConvolution_assoc (h₁ : W (MonObj.mul ▷ G : (G ⊗ G) ⊗ G ⟶ G ⊗ G))
    (h₂ : W (G ◁ MonObj.mul : G ⊗ G ⊗ G ⟶ G ⊗ G)) (hα : W (α_ G G G).hom) :
    P.groupConvolution G hm ▷ _ ≫ P.groupConvolution G hm =
      (α_ _ _ _).hom ≫ _ ◁ P.groupConvolution G hm ≫ P.groupConvolution G hm := by
  have hlax := associativity P.shriek (op G) (op G) (op G)
  have key : P.push _ h₁ ≫ P.push _ hm =
      P.shriek.map (α_ (op G) (op G) (op G)).hom ≫ P.push _ h₂ ≫ P.push _ hm := by
    have : P.push _ hα = P.shriek.map (α_ (op G) (op G) (op G)).hom := by
      rw [push_of_isIso]
      congr 1
      rw [IsIso.Iso.inv_hom]
      rfl
    rw [← this, ← P.push_comp _ _ h₁ hm (W.comp_mem _ _ h₁ hm),
      ← P.push_comp _ _ h₂ hm (W.comp_mem _ _ h₂ hm),
      ← P.push_comp _ _ hα _ (W.comp_mem _ _ hα (W.comp_mem _ _ h₂ hm))]
    congr 1
    exact MonObj.mul_assoc G
  unfold IndCohPullPush.groupConvolution
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% push_whiskerRight P _ hm G h₁, reassoc_of% push_whiskerLeft P _ hm G h₂, key]
  erw [reassoc_of% hlax]
  rfl

/-- **The delta sheaf at the unit is a left unit of the convolution on a group.** -/
theorem groupConvolutionUnit_groupConvolution (ho : W (MonObj.one : 𝟙_ C ⟶ G))
    (h₁ : W (MonObj.one ▷ G : 𝟙_ C ⊗ G ⟶ G ⊗ G)) (hl : W (λ_ G).hom) :
    P.groupConvolutionUnit G ho ▷ _ ≫ P.groupConvolution G hm = (λ_ _).hom := by
  have key : P.push _ h₁ ≫ P.push _ hm = P.shriek.map (λ_ (op G)).hom := by
    rw [← P.push_comp _ _ h₁ hm (W.comp_mem _ _ h₁ hm)]
    have : P.push _ hl = P.shriek.map (λ_ (op G)).hom := by
      rw [push_of_isIso]
      congr 1
      rw [IsIso.Iso.inv_hom]
      rfl
    rw [← this]
    congr 1
    exact MonObj.one_mul G
  unfold IndCohPullPush.groupConvolution IndCohPullPush.groupConvolutionUnit
  simp only [comp_whiskerRight, Category.assoc]
  erw [reassoc_of% push_whiskerRight P _ ho G h₁, key, left_unitality]
  rfl

/-- **The delta sheaf at the unit is a right unit of the convolution on a group.** -/
theorem groupConvolution_groupConvolutionUnit (ho : W (MonObj.one : 𝟙_ C ⟶ G))
    (h₁ : W (G ◁ MonObj.one : G ⊗ 𝟙_ C ⟶ G ⊗ G)) (hr : W (ρ_ G).hom) :
    _ ◁ P.groupConvolutionUnit G ho ≫ P.groupConvolution G hm = (ρ_ _).hom := by
  have key : P.push _ h₁ ≫ P.push _ hm = P.shriek.map (ρ_ (op G)).hom := by
    rw [← P.push_comp _ _ h₁ hm (W.comp_mem _ _ h₁ hm)]
    have : P.push _ hr = P.shriek.map (ρ_ (op G)).hom := by
      rw [push_of_isIso]
      congr 1
      rw [IsIso.Iso.inv_hom]
      rfl
    rw [← this]
    congr 1
    exact MonObj.mul_one G
  unfold IndCohPullPush.groupConvolution IndCohPullPush.groupConvolutionUnit
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% push_whiskerLeft P _ ho G h₁, key, right_unitality]
  rfl

end Group

section Segal

variable [W.IsMultiplicative] (X : SimplicialObject C) (h : W (X.δ (n := 1) 1))

/-- **The convolution of a Segal object is associative.**  For a Segal object `X₃` is the fibre
product of two copies of `X₂` over `X₁`, on either side. -/
theorem convolution_assoc (h₁ : W (X.δ (n := 1) 1 ▷ X _⦋1⦌)) (h₂ : W (X _⦋1⦌ ◁ X.δ (n := 1) 1))
    (h₃ : W (X.δ (n := 2) 1)) (h₄ : W (X.δ (n := 2) 2))
    (hX : P.IsCartesian (lift (X.δ (n := 2) 3) (X.δ 0 ≫ X.δ 0)) (X.δ 1) (X.δ (n := 1) 1 ▷ X _⦋1⦌)
      (lift (X.δ 2) (X.δ 0)))
    (hX' : P.IsCartesian (lift (X.δ (n := 2) 3 ≫ X.δ 2) (X.δ 0)) (X.δ 2)
      (X _⦋1⦌ ◁ X.δ (n := 1) 1) (lift (X.δ 2) (X.δ 0))) :
    P.convolution X h ▷ _ ≫ P.convolution X h =
      (α_ _ _ _).hom ≫ _ ◁ P.convolution X h ≫ P.convolution X h := by
  have hlax := associativity P.shriek (op (X _⦋1⦌)) (op (X _⦋1⦌)) (op (X _⦋1⦌))
  have hnat := μ_natural_left P.shriek (lift (X.δ (n := 1) 2) (X.δ 0)).op (op (X _⦋1⦌))
  have hnat' := μ_natural_right P.shriek (op (X _⦋1⦌)) (lift (X.δ (n := 1) 2) (X.δ 0)).op
  have hd : P.push _ h₃ ≫ P.push _ h = P.push _ h₄ ≫ P.push _ h := by
    rw [← P.push_comp _ _ h₃ h (W.comp_mem _ _ h₃ h), ← P.push_comp _ _ h₄ h (W.comp_mem _ _ h₄ h)]
    congr 1
    exact (X.δ_comp_δ (n := 1) (i := 1) (j := 1) le_rfl).symm
  have hs : (lift (X.δ (n := 1) 2) (X.δ 0)).op ▷ op (X _⦋1⦌) ≫
      (lift (X.δ (n := 2) 3) (X.δ 0 ≫ X.δ 0)).op =
      (α_ (op (X _⦋1⦌)) (op (X _⦋1⦌)) (op (X _⦋1⦌))).hom ≫
        op (X _⦋1⦌) ◁ (lift (X.δ (n := 1) 2) (X.δ 0)).op ≫
          (lift (X.δ (n := 2) 3 ≫ X.δ 2) (X.δ 0)).op := by
    refine Quiver.Hom.unop_inj ?_
    change lift (X.δ (n := 2) 3) (X.δ 0 ≫ X.δ 0) ≫ lift (X.δ (n := 1) 2) (X.δ 0) ▷ X _⦋1⦌ =
      (lift (X.δ (n := 2) 3 ≫ X.δ 2) (X.δ 0) ≫ X _⦋1⦌ ◁ lift (X.δ (n := 1) 2) (X.δ 0)) ≫
        (α_ (X _⦋1⦌) (X _⦋1⦌) (X _⦋1⦌)).inv
    have : X.δ (n := 2) 3 ≫ X.δ (n := 1) 0 = X.δ 0 ≫ X.δ 2 :=
      X.δ_comp_δ (n := 1) (i := 0) (j := 2) (by decide)
    ext <;> simp [this]
  unfold IndCohPullPush.convolution
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hl : P.shriek.map (lift (X.δ (n := 1) 2) (X.δ 0)).op ▷ P.shriek.obj (op (X _⦋1⦌)) ≫
      P.push _ h ▷ _ ≫ μ P.shriek (op (X _⦋1⦌)) (op (X _⦋1⦌)) ≫
        P.shriek.map (lift (X.δ (n := 1) 2) (X.δ 0)).op =
      μ P.shriek (op (X _⦋1⦌) ⊗ op (X _⦋1⦌)) (op (X _⦋1⦌)) ≫
        P.shriek.map ((lift (X.δ (n := 1) 2) (X.δ 0)).op ▷ op (X _⦋1⦌) ≫
          (lift (X.δ (n := 2) 3) (X.δ 0 ≫ X.δ 0)).op) ≫ P.push _ h₃ := by
    rw [reassoc_of% push_whiskerRight P _ h _ h₁, P.baseChange hX h₁ h₃, P.shriek.map_comp]
    simp only [Category.assoc]
    exact (reassoc_of% hnat) _
  have hr : P.shriek.obj (op (X _⦋1⦌)) ◁ P.shriek.map (lift (X.δ (n := 1) 2) (X.δ 0)).op ≫
      _ ◁ P.push _ h ≫ μ P.shriek (op (X _⦋1⦌)) (op (X _⦋1⦌)) ≫
        P.shriek.map (lift (X.δ (n := 1) 2) (X.δ 0)).op =
      μ P.shriek (op (X _⦋1⦌)) (op (X _⦋1⦌) ⊗ op (X _⦋1⦌)) ≫
        P.shriek.map (op (X _⦋1⦌) ◁ (lift (X.δ (n := 1) 2) (X.δ 0)).op ≫
          (lift (X.δ (n := 2) 3 ≫ X.δ 2) (X.δ 0)).op) ≫ P.push _ h₄ := by
    rw [reassoc_of% push_whiskerLeft P _ h _ h₂, P.baseChange hX' h₂ h₄, P.shriek.map_comp]
    simp only [Category.assoc]
    exact (reassoc_of% hnat') _
  erw [reassoc_of% hl, reassoc_of% hr, hs, P.shriek.map_comp, Category.assoc, hd, reassoc_of% hlax]

end Segal

end Laws

section Types

variable {X Y X' Y' : Type u} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The fibres of a base change of `f` are those of `f`. -/
theorem bijOn_fibre (h : IsPullback g' f' f g) (y : Y') :
    Set.BijOn g' {x | f' x = y} {x | f x = g y} := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_⟩
  · exact (ConcreteCategory.congr_hom h.w x).trans (congrArg (fun z => g z) hx)
  · exact Types.ext_of_isPullback h e (Eq.trans hx (Eq.symm hx'))
  · obtain ⟨x', h₁, h₂⟩ := Types.exists_of_isPullback h x y hx
    exact ⟨x', h₂, h₁⟩

theorem isPullback_fst (f : X ⟶ Y) (Z : Type u) :
    IsPullback (fst X Z) (f ▷ Z) f (fst Y Z) :=
  (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun _ _ h => Prod.ext h.1
    (congrArg (Prod.snd : Y × Z → Z) h.2), fun x y h => ⟨(x, y.2), rfl, Prod.ext h rfl⟩⟩

end Types

/-- Maps of sets with finite fibres. -/
def finiteFibres : MorphismProperty (Type u) := fun _ _ f => ∀ y, {x | f x = y}.Finite

variable (k : Type u) [CommSemiring k]

/-- The functions on sets with their pullbacks. -/
@[simps]
def functions : (Type u)ᵒᵖ ⥤ Type u where
  obj X := X.unop → k
  map f := TypeCat.ofHom fun φ x => φ (f.unop x)

/-- The external product of functions. -/
instance : (functions k).LaxMonoidal where
  ε := TypeCat.ofHom fun _ _ => 1
  μ X Y := TypeCat.ofHom fun (p : (X.unop → k) × (Y.unop → k)) (q : X.unop × Y.unop) =>
    p.1 q.1 * p.2 q.2
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := by ext ⟨⟨_, _⟩, _⟩; exact funext fun _ => mul_assoc _ _ _
  left_unitality _ := by ext ⟨_, φ⟩; exact funext fun _ => (one_mul _).symm
  right_unitality _ := by ext ⟨φ, _⟩; exact funext fun _ => (mul_one _).symm

/-- Functions on sets, with sums along the fibres as direct images.  With values in `ℕ` these are
the dimensions of the stalks of finite-dimensional sheaves on sets of points. -/
noncomputable def functionModel : IndCohPullPush (Type u) (Type u) finiteFibres where
  shriek := functions k
  push f hf := TypeCat.ofHom fun φ y => ∑ x ∈ (hf y).toFinset, φ x
  push_id X h := by
    ext φ
    refine funext fun y => ?_
    have : (h y).toFinset = {y} := by ext; simp
    exact (congrArg (fun s => ∑ x ∈ s, φ x) this).trans (Finset.sum_singleton _ _)
  push_comp f g hf hg hfg := by
    ext φ
    refine funext fun z => ?_
    refine Eq.trans ?_ (Finset.sum_sigma' _ _ _).symm
    refine Finset.sum_nbij' (fun x => ⟨f x, x⟩) Sigma.snd (by simp) ?_ (by simp) ?_ (by simp)
    all_goals
      rintro ⟨y, x⟩ h
      obtain ⟨rfl, rfl⟩ : g y = z ∧ f x = y := by simpa using h
      simp
  tensor_push f g hf hg hfg := by
    ext ⟨φ, ψ⟩
    refine funext fun z => ?_
    refine (Finset.sum_mul_sum _ _ _ _).trans ((Finset.sum_product' _ _ _).symm.trans ?_)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨x, y⟩
    refine (by simp : _ ↔ f x = z.1 ∧ g y = z.2).trans
      ((Set.Finite.mem_toFinset _).trans ?_).symm
    exact Prod.ext_iff (x := (f x, g y)) (y := z)
  IsCartesian g' f' f g := IsPullback g' f' f g
  comm_of_isCartesian h := h.w
  exists_isCartesian f hf g := ⟨_, _, _, fun y => by
    have := bijOn_fibre (IsPullback.of_hasPullback f g) y
    exact (Set.BijOn.finite_iff_finite this).2 (hf _), IsPullback.of_hasPullback f g⟩
  isCartesian_of_isIso h := IsPullback.of_horiz_isIso ⟨h⟩
  isCartesian_fst f Z := isPullback_fst f Z
  baseChange {_ _ _ _ f g f' g'} h hf hf' := by
    ext φ
    refine funext fun y => ?_
    have := bijOn_fibre h y
    exact (Finset.sum_nbij (fun x => g' x)
      (fun x hx => by simpa using this.mapsTo (by simpa using hx)) (by simpa using this.injOn)
      (by simpa using this.surjOn) fun _ _ => rfl).symm

/-- **The convolution of functions on a monoid is the product of its algebra.** -/
theorem groupConvolution_functionModel (G : Type u) [MonObj G]
    (h : finiteFibres (MonObj.mul : G ⊗ G ⟶ G)) (φ ψ : MonoidAlgebra k G) :
    (functionModel k).groupConvolution G h ((φ.coeff : G → k), (ψ.coeff : G → k)) =
      ((φ * ψ).coeff : G → k) :=
  funext fun x => (MonoidAlgebra.coeff_mul_antidiag φ ψ x (h x).toFinset
    (Set.Finite.mem_toFinset _)).symm

end ComplementaryLemmas.IndCohPullPushSanity

namespace AlgebraicGeometry.IndCohPullPush

/-- `X ↦ Set X`, `f ↦ f⁻¹`, the `!`-pullback of the subset model. -/
@[simps]
def setShriek : (Type u)ᵒᵖ ⥤ Type u where
  obj X := Set X.unop
  map f := TypeCat.ofHom fun s => f.unop ⁻¹' s

/-- `⊠` of the subset model, the product of subsets, with unit `univ`. -/
instance : setShriek.{u}.LaxMonoidal where
  ε := TypeCat.ofHom fun _ => Set.univ
  μ X Y := TypeCat.ofHom fun (p : Set X.unop × Set Y.unop) => (p.1 ×ˢ p.2 : Set (X.unop × Y.unop))
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := by ext ⟨⟨s, t⟩, u⟩; exact Set.ext fun _ => and_assoc
  left_unitality _ := by
    ext ⟨_, s⟩; exact Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  right_unitality _ := by
    ext ⟨s, _⟩; exact Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- The subset model of `IndCoh` with `(*, !)`: `IndCoh^!(X) = Set X`, `f^!` the preimage,
`f_*` the image, `⊠` the product of subsets; the cartesian squares are the pullbacks of types
(`IsCartesian := IsPullback`), along which `g⁻¹(f(S)) = f'(g'⁻¹(S))`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §5.2.1–5.2.2 (the
convolution of a Segal object, read on its sets of points). -/
def setModel : IndCohPullPush (Type u) (Type u) ⊤ where
  shriek := setShriek
  push f _ := TypeCat.ofHom fun s => f '' s
  push_id _ _ := by ext s; exact Set.image_id s
  push_comp f g _ _ _ := by ext s; exact Set.image_comp g f s
  tensor_push f g _ _ _ := by
    ext ⟨s, t⟩
    exact (Set.prodMap_image_prod (fun x => f x) (fun x => g x) s t).symm
  IsCartesian g' f' f g := IsPullback g' f' f g
  comm_of_isCartesian h := h.w
  exists_isCartesian f _ g := ⟨_, _, _, trivial, IsPullback.of_hasPullback f g⟩
  isCartesian_of_isIso h := IsPullback.of_horiz_isIso ⟨h⟩
  isCartesian_fst f Z := ComplementaryLemmas.IndCohPullPushSanity.isPullback_fst f Z
  baseChange {_ _ _ _ f g f' g'} h _ _ := by
    ext s
    refine Set.ext fun y => ?_
    change y ∈ g ⁻¹' (f '' s) ↔ y ∈ f' '' (g' ⁻¹' s)
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨x₁, h₁, h₂⟩ := Types.exists_of_isPullback h x y hxy
      refine ⟨x₁, ?_, h₂⟩
      subst h₁
      exact hx
    · rintro ⟨x₁, hx₁, rfl⟩
      exact ⟨g' x₁, hx₁, ConcreteCategory.congr_hom h.w x₁⟩

/-- Characterisation (subset model): base change along a recorded cartesian square (a pullback
of types) is `g⁻¹(f(S)) = f'(g'⁻¹(S))`. -/
theorem baseChange_setModel {X Y X' Y' : Type u} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (h : setModel.IsCartesian g' f' f g) (S : Set X) :
    g ⁻¹' (f '' S) = f' '' (g' ⁻¹' S) :=
  ConcreteCategory.congr_hom (setModel.baseChange h trivial trivial) S

/-- Non-instance (subset model): the commutative square `∅ → pt ⇉ pt → pt` is not a recorded
cartesian square, and base change fails along it; the law holds only for cartesian squares. -/
theorem not_baseChange_of_comm_setModel :
    ∃ (f g : PUnit.{u + 1} ⟶ PUnit.{u + 1}) (f' g' : PEmpty.{u + 1} ⟶ PUnit.{u + 1}),
      g' ≫ f = f' ≫ g ∧ ¬ setModel.IsCartesian g' f' f g ∧
        setModel.push f trivial ≫ setModel.shriek.map g.op ≠
          setModel.shriek.map g'.op ≫ setModel.push f' trivial := by
  refine ⟨𝟙 _, 𝟙 _, TypeCat.ofHom PEmpty.elim, TypeCat.ofHom PEmpty.elim, rfl, fun hc => ?_,
    fun h => ?_⟩
  · obtain ⟨e, -, -⟩ := Types.exists_of_isPullback hc PUnit.unit PUnit.unit rfl
    exact e.elim
  · obtain ⟨e, _, _⟩ := (congrArg (fun S : Set PUnit.{u + 1} => PUnit.unit ∈ S)
      (ConcreteCategory.congr_hom h (Set.univ : Set PUnit))).mp ⟨PUnit.unit, Set.mem_univ _, rfl⟩
    exact e.elim

variable (X : SimplicialObject (Type u))

/-- Test (subset model): `F ⋆ G = {d₁ σ | d₂ σ ∈ F, d₀ σ ∈ G}`, the composites of an arrow of `F`
with one of `G`. -/
theorem convolution_setModel (s t : Set (X _⦋1⦌)) :
    setModel.convolution X trivial (s, t) = X.δ 1 '' {σ | X.δ 2 σ ∈ s ∧ X.δ 0 σ ∈ t} :=
  rfl

/-- Test (subset model): the unit `(s₀)_* ω_{X₀}` is the set of degenerate (identity) arrows. -/
theorem convolutionUnit_setModel :
    @Eq (Set (X _⦋1⦌)) (setModel.convolutionUnit X trivial PUnit.unit) (Set.range (X.σ 0)) := by
  ext y
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩⟩

/-- Degenerate case (subset model): on a constant simplicial set every face is the identity, so
`F ⋆ G = F ∩ G`. -/
theorem convolution_setModel_const (A : Type u) (s t : Set A) :
    @Eq (Set A) (setModel.convolution ((Functor.const SimplexCategoryᵒᵖ).obj A) trivial (s, t))
      (s ∩ t) := by
  ext x
  exact ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- Characterisation (subset model, any simplicial set): the unit is a left unit up to inclusion,
`G ⊆ 1 ⋆ G`, through the degenerate 2-simplices `s₀ σ` (`d₂ s₀ σ = s₀ d₁ σ`, `d₀ s₀ σ = σ`,
`d₁ s₀ σ = σ`). -/
theorem subset_convolution_convolutionUnit (t : Set (X _⦋1⦌)) :
    Set.Subset (α := X _⦋1⦌) t
      (setModel.convolution X trivial (setModel.convolutionUnit X trivial PUnit.unit, t)) := by
  intro σ hσ
  have e₂ := ConcreteCategory.congr_hom
    (X.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) σ
  have e₀ := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 1) (i := 0)) σ
  have e₁ := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 1) (i := 0)) σ
  simp only [types_comp_apply, types_id_apply] at e₂ e₀ e₁
  refine ⟨X.σ 0 σ, ⟨⟨X.δ 1 σ, trivial, e₂.symm⟩, ?_⟩, e₁⟩
  show X.δ 0 (X.σ 0 σ) ∈ t
  rw [show X.δ 0 (X.σ 0 σ) = σ from e₀]
  exact hσ

/-- Test (subset model): `M · F = {d₀ r | r ∈ F, d₁ r ∈ M}`, the targets of the arrows of `F`
with source in `M`. -/
theorem convolutionAction_setModel (m : Set (X _⦋0⦌)) (s : Set (X _⦋1⦌)) :
    setModel.convolutionAction X trivial (m, s) = X.δ 0 '' {r | X.δ 1 r ∈ m ∧ r ∈ s} :=
  rfl

/-- Characterisation (subset model, any simplicial set): the action is a right action up to
inclusion, `M · (F ⋆ G) ⊆ (M · F) · G` (equality for Segal `X`). -/
theorem convolutionAction_convolution_subset (m : Set (X _⦋0⦌)) (s t : Set (X _⦋1⦌)) :
    Set.Subset (α := X _⦋0⦌)
      (setModel.convolutionAction X trivial (m, setModel.convolution X trivial (s, t)))
      (setModel.convolutionAction X trivial (setModel.convolutionAction X trivial (m, s), t)) := by
  rintro _ ⟨_, ⟨hm, ⟨σ, ⟨hs, ht⟩, rfl⟩⟩, rfl⟩
  have e₁ : X.δ 2 ≫ X.δ 1 = X.δ 1 ≫ X.δ 1 := X.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl
  have e₂ : X.δ 2 ≫ X.δ 0 = X.δ 0 ≫ X.δ 1 := X.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)
  have e₃ : X.δ 1 ≫ X.δ 0 = X.δ 0 ≫ X.δ 0 := X.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl
  refine ⟨X.δ 0 σ, ⟨⟨X.δ 2 σ, ⟨?_, hs⟩, ?_⟩, ht⟩, ?_⟩
  · have := ConcreteCategory.congr_hom e₁ σ
    simp only [types_comp_apply] at this
    show X.δ 1 (X.δ 2 σ) ∈ m
    rw [this]
    exact hm
  · have := ConcreteCategory.congr_hom e₂ σ
    simp only [types_comp_apply] at this
    exact this
  · have := ConcreteCategory.congr_hom e₃ σ
    simp only [types_comp_apply] at this
    exact this.symm

variable (G : Type u) [MonObj G]

/-- Test (subset model): on a monoid, `{x} ⋆ {y} = {x * y}` (the order of the factors is kept). -/
theorem groupConvolution_setModel_singleton (x y : G) :
    @Eq (Set G) (setModel.groupConvolution G trivial (({x} : Set G), ({y} : Set G))) {x * y} := by
  ext z
  exact ⟨fun ⟨⟨a, b⟩, ⟨h₁, h₂⟩, hz⟩ => by
    rw [← hz, show a = x from h₁, show b = y from h₂]; rfl,
    fun hz => ⟨(x, y), ⟨rfl, rfl⟩, hz.symm⟩⟩

/-- Test (subset model): the unit of the convolution on a monoid is the delta at `1`. -/
theorem groupConvolutionUnit_setModel :
    @Eq (Set G) (setModel.groupConvolutionUnit G trivial PUnit.unit) {1} := by
  ext z
  exact ⟨fun ⟨_, _, hz⟩ => hz.symm, fun hz => ⟨PUnit.unit, trivial, hz.symm⟩⟩

/-- Degenerate case (subset model): on the trivial monoid `𝟙_ (Type u)`, `F ⋆ G = F ∩ G`. -/
theorem groupConvolution_setModel_tensorUnit (s t : Set (𝟙_ (Type u))) :
    @Eq (Set (𝟙_ (Type u))) (setModel.groupConvolution (𝟙_ (Type u)) trivial (s, t)) (s ∩ t) := by
  ext z
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, -⟩
    have hz : ∀ w : 𝟙_ (Type u), w = z := fun w => Subsingleton.elim (α := PUnit) w z
    exact ⟨hz a ▸ ha, hz b ▸ hb⟩
  · rintro ⟨hs, ht⟩
    exact ⟨(z, z), ⟨hs, ht⟩, Subsingleton.elim (α := PUnit) _ _⟩

end AlgebraicGeometry.IndCohPullPush

namespace AlgebraicGeometry.DerivedGeometry

variable {C : Type u} [Category.{v} C] (G : DerivedGeometry.{v, u, v₂, u₂} C) {X S : C}
  (f : X ⟶ S)

/-- The convolution of coherent complexes is the convolution of complexes with quasi-coherent
cohomology. -/
theorem dgCohConvolution_ι (h) :
    Nonempty (G.dgCohConvolution f h ⋙ (Functor.whiskeringRight _ _ _).obj (G.isCoh _).ι ≅
      (G.isCoh _).ι ⋙ G.selfIntersectionConvolution f ⋙
        (Functor.whiskeringLeft _ _ _).obj (G.isCoh _).ι) :=
  ⟨NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by simp [dgCohConvolution, Functor.curryObj, ObjectProperty.lift]))
    (fun _ => by ext; simp [dgCohConvolution, Functor.curryObj, ObjectProperty.lift])⟩

/-- The action on coherent complexes is the action on complexes with quasi-coherent cohomology. -/
theorem dgCohAction_ι (h) :
    Nonempty (G.dgCohAction f h ⋙ (Functor.whiskeringRight _ _ _).obj (G.isCoh _).ι ≅
      (G.isCoh _).ι ⋙ G.selfIntersectionAction f ⋙
        (Functor.whiskeringLeft _ _ _).obj (G.isCoh _).ι) :=
  ⟨NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by simp [dgCohAction, Functor.curryObj, ObjectProperty.lift]))
    (fun _ => by ext; simp [dgCohAction, Functor.curryObj, ObjectProperty.lift])⟩

section Point

open ComplementaryLemmas TensorComplexes

attribute [local instance] derivedMonoidal derivedSymmetric

variable (k : Type u) [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)]

/-- On `Spec k` the convolution of two coherent complexes is coherent: it is their derived tensor
product. -/
theorem isCoh_convolution_pointOfField (F₁ F₂) (h₁ : (pointOfField k).isCoh _ F₁)
    (h₂ : (pointOfField k).isCoh _ F₂) : (pointOfField k).isCoh _
      ((((pointOfField k).selfIntersectionConvolution (𝟙 PUnit.unit)).obj F₁).obj F₂) :=
  letI P := isBoundedPseudoCoherent.{u} (DerivedCategory (ModuleCat.{u} k))
  ObjectProperty.prop_tensor (P₁ := P) (P₂ := P) (Q := P) h₁ h₂

/-- The derived category of coherent complexes on `Spec k` with its convolution. -/
theorem dgCohConvolution_pointOfField_obj (F₁ F₂ : (pointOfField k).DGCoh _) :
    ((((pointOfField k).dgCohConvolution (𝟙 PUnit.unit)
      (isCoh_convolution_pointOfField k)).obj F₁).obj F₂).obj =
        (F₁.obj ⊗ F₂.obj : DerivedCategory (ModuleCat.{u} k)) :=
  rfl

end Point

end AlgebraicGeometry.DerivedGeometry
