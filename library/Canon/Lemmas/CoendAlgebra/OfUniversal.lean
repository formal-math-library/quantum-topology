import Canon.Lemmas.CoendAlgebra.Closed

/-!
# The algebra structure on a coend

In a braided category in which tensoring with each object is a left adjoint, the coend
`F = ∫^V V* ⊗ V` carries the structure of a coend algebra: the product of two legs is dinatural
in both of them, so it descends to `F ⊗ F`; the unit is the leg at the unit object; the laws hold
on the legs because the braid of four strands is compatible with a third pair and with the unit.

## Main statements

* `CategoryTheory.BraidedCategory.CoendAlgebra.nonempty_of_universal`
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The braid of the product is natural in its four strands. -/
theorem coendBraid_naturality {P P' Q Q' R R' S S' : C} (p : P ⟶ P') (q : Q ⟶ Q') (r : R ⟶ R')
    (s : S ⟶ S') :
    ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ s)) ≫ coendBraid P' Q' R' S' =
      coendBraid P Q R S ≫ ((r ⊗ₘ p) ⊗ₘ (q ⊗ₘ s)) := by
  simp only [coendBraid, Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, associator_naturality,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]

/-- A third object crosses two pairs which are joined as it crosses them one after the other. -/
theorem coendBraid_assoc (P Q R S T Z : C) :
    coendBraid P Q R S ▷ (T ⊗ Z) ≫ coendBraid (R ⊗ P) (Q ⊗ S) T Z ≫
        (α_ T R P).inv ▷ ((Q ⊗ S) ⊗ Z) ≫ _ ◁ (α_ Q S Z).hom =
      (α_ _ _ _).hom ≫ (P ⊗ Q) ◁ coendBraid R S T Z ≫ coendBraid P Q (T ⊗ R) (S ⊗ Z) := by
  trans 𝟙 _ ⊗≫ ((P ⊗ Q) ◁ (β_ (R ⊗ S) T).hom) ▷ Z ⊗≫ (β_ (P ⊗ Q) T).hom ▷ (R ⊗ S) ▷ Z ⊗≫
    T ◁ (β_ (P ⊗ Q) R).hom ▷ S ▷ Z ⊗≫ 𝟙 _
  · calc _ = 𝟙 _ ⊗≫ (coendBraid P Q R S ▷ T ≫
          (β_ ((R ⊗ P) ⊗ (Q ⊗ S)) T).hom) ▷ Z ⊗≫ 𝟙 _ := by
          simp only [coendBraid]; monoidal
      _ = _ := by
        rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        simp only [coendBraid]; monoidal
  · calc _ = 𝟙 _ ⊗≫ ((P ⊗ Q) ◁ (β_ (R ⊗ S) T).hom) ▷ Z ⊗≫
          (β_ (P ⊗ Q) (T ⊗ R)).hom ▷ (S ⊗ Z) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = _ := by simp only [coendBraid]; monoidal

/-- The pair at the unit object crosses `R ⊗ S` trivially from the left. -/
theorem unit_coendBraid (R S : C) :
    (λ_ (𝟙_ C)).inv ▷ (R ⊗ S) ≫ coendBraid (𝟙_ C) (𝟙_ C) R S =
      (λ_ (R ⊗ S)).hom ≫ R ◁ (λ_ S).inv ≫ (ρ_ R).inv ▷ (𝟙_ C ⊗ S) := by
  simp only [coendBraid, BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left]
  monoidal

/-- The pair `P ⊗ Q` crosses the unit object trivially. -/
theorem coendBraid_unit (P Q : C) :
    (P ⊗ Q) ◁ (λ_ (𝟙_ C)).inv ≫ coendBraid P Q (𝟙_ C) (𝟙_ C) =
      (ρ_ (P ⊗ Q)).hom ≫ P ◁ (ρ_ Q).inv ≫ (λ_ P).inv ▷ (Q ⊗ 𝟙_ C) := by
  simp only [coendBraid, braiding_tensorUnit_right]
  monoidal

omit [BraidedCategory C] in
/-- Maps adjoint under two evaluations tensor to maps adjoint under the evaluation of the tensor
product. -/
theorem tensor_adjoint_evaluation {V V₁ W W₁ V' V₁' W' W₁' : C} [ExactPairing V V']
    [ExactPairing V₁ V₁'] [ExactPairing W W'] [ExactPairing W₁ W₁'] (f : V ⟶ V₁) (g : W ⟶ W₁)
    (f' : V₁' ⟶ V') (g' : W₁' ⟶ W') (hf : f' ▷ V ≫ ε_ V V' = V₁' ◁ f ≫ ε_ V₁ V₁')
    (hg : g' ▷ W ≫ ε_ W W' = W₁' ◁ g ≫ ε_ W₁ W₁') :
    (g' ⊗ₘ f') ▷ (V ⊗ W) ≫ @ExactPairing.evaluation C _ _ (V ⊗ W) (W' ⊗ V') ExactPairing.tensor =
      (W₁' ⊗ V₁') ◁ (f ⊗ₘ g) ≫
        @ExactPairing.evaluation C _ _ (V₁ ⊗ W₁) (W₁' ⊗ V₁') ExactPairing.tensor := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ W₁' ◁ (f' ▷ V ≫ ε_ V V') ▷ W ⊗≫ g' ▷ W ≫ ε_ W W' := by
        rw [tensorHom_def', comp_whiskerRight, Category.assoc]
        calc _ = 𝟙 _ ⊗≫ W₁' ◁ f' ▷ V ▷ W ⊗≫
              (g' ▷ ((V' ⊗ V) ⊗ W) ≫ W' ◁ (ε_ V V' ▷ W)) ⊗≫ ε_ W W' := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W₁' ◁ V₁' ◁ f ▷ W ⊗≫ W₁' ◁ (ε_ V₁ V₁' ▷ W ≫ 𝟙_ C ◁ g) ⊗≫ ε_ W₁ W₁' := by
      rw [hf, hg]; monoidal
    _ = _ := by rw [← whisker_exchange, tensorHom_def f g]; monoidal

omit [BraidedCategory C] in
/-- The evaluations of the two bracketings of a triple tensor product agree. -/
theorem associator_evaluation (U U' V V' W W' : C) [ExactPairing U U'] [ExactPairing V V']
    [ExactPairing W W'] :
    letI : ExactPairing (U ⊗ V) (V' ⊗ U') := ExactPairing.tensor
    letI : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
    (α_ W' V' U').hom ▷ ((U ⊗ V) ⊗ W) ≫
        @ExactPairing.evaluation C _ _ ((U ⊗ V) ⊗ W) (W' ⊗ V' ⊗ U') ExactPairing.tensor =
      ((W' ⊗ V') ⊗ U') ◁ (α_ U V W).hom ≫
        @ExactPairing.evaluation C _ _ (U ⊗ V ⊗ W) ((W' ⊗ V') ⊗ U') ExactPairing.tensor := by
  simp only [ExactPairing.tensor_evaluation]
  monoidal

namespace CoendAlgebra

/-- A universal dinatural family of maps out of the objects `V* ⊗ V` carries the structure of a
coend algebra, if tensoring with each object is a left adjoint. -/
theorem nonempty_of_universal [∀ Y : C, (tensorLeft Y).IsLeftAdjoint] {X : C}
    (ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W) :
    Nonempty (CoendAlgebra C) := by
  -- the leg at a chosen dual, and its dinaturality for adjoint maps
  let leg : ∀ (V V' : C) [ExactPairing V V'], V' ⊗ V ⟶ X := fun V V' _ => @ι V ⟨V'⟩
  have hleg : ∀ {V V' W W' : C} [ExactPairing V V'] [ExactPairing W W'] (f : V ⟶ W)
      (h : W' ⟶ V'), h ▷ V ≫ ε_ V V' = W' ◁ f ≫ ε_ W W' →
      W' ◁ f ≫ leg W W' = h ▷ V ≫ leg V V' := by
    intro V V' W W' _ _ f h he
    let _ : HasRightDual V := ⟨V'⟩
    let _ : HasRightDual W := ⟨W'⟩
    have hh : h = fᘁ := by
      rw [← cancel_mono (λ_ (Vᘁ : C)).inv]
      refine (tensorRightHomEquiv (Wᘁ : C) V (Vᘁ : C) (𝟙_ C)).symm.injective ?_
      have key : ∀ a : (Wᘁ : C) ⟶ (Vᘁ : C),
          (tensorRightHomEquiv (Wᘁ : C) V (Vᘁ : C) (𝟙_ C)).symm (a ≫ (λ_ _).inv) =
            a ▷ V ≫ ε_ V (Vᘁ : C) := fun a => by
        simp [tensorRightHomEquiv, ← unitors_equal]
      rw [key, key]
      exact he.trans (rightAdjointMate_comp_evaluation f).symm
    rw [hh]
    exact (hdin V W f).symm
  -- maps out of `X`, of `Y ⊗ X` and of `X ⊗ Y` are fixed on the legs
  have h₁ : ∀ {N : C} {a b : X ⟶ N},
      (∀ (V : C) [HasRightDual V], ι V ≫ a = ι V ≫ b) → a = b :=
    fun {N a b} hab => (huniv N (fun V _ => ι V ≫ a) fun V W _ _ u => by
      rw [← Category.assoc, hdin, Category.assoc]).unique (fun _ _ => rfl) fun V _ => (hab V).symm
  have hl : ∀ (Y : C) {N : C} {a b : Y ⊗ X ⟶ N},
      (∀ (V : C) [HasRightDual V], Y ◁ ι V ≫ a = Y ◁ ι V ≫ b) → a = b := fun Y N a b hab => by
    let adj := Adjunction.ofIsLeftAdjoint (tensorLeft Y)
    apply (adj.homEquiv X N).injective
    refine h₁ fun V _ => ?_
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    exact congrArg (adj.homEquiv _ N) (hab V)
  have hr : ∀ (Y : C) {N : C} {a b : X ⊗ Y ⟶ N},
      (∀ (V : C) [HasRightDual V], ι V ▷ Y ≫ a = ι V ▷ Y ≫ b) → a = b := fun Y N a b hab => by
    rw [← cancel_epi (β_ Y X).hom]
    refine hl Y fun V _ => ?_
    rw [braiding_naturality_right_assoc, braiding_naturality_right_assoc, hab V]
  have hext : ∀ {M : C} {f g : X ⊗ X ⟶ M}, (∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (ι V ⊗ₘ ι W) ≫ f = (ι V ⊗ₘ ι W) ≫ g) → f = g :=
    fun {M f g} h => tensor_ext_of_universal ι huniv hdin h
  -- dinatural families descend to `Y ⊗ X` and to `X ⊗ Y`
  have dl : ∀ (Y : C) {M : C} (g : ∀ (V : C) [HasRightDual V], Y ⊗ (Vᘁ ⊗ V) ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        Y ◁ (rightAdjointMate f ▷ V) ≫ g V = Y ◁ (Wᘁ ◁ f) ≫ g W) →
      ∃ h : Y ⊗ X ⟶ M, ∀ (V : C) [HasRightDual V], Y ◁ ι V ≫ h = g V := fun Y M g hg => by
    let adj := Adjunction.ofIsLeftAdjoint (tensorLeft Y)
    obtain ⟨h, hh, -⟩ := huniv _ (fun V _ => adj.homEquiv _ M (g V)) (fun V W _ _ f => by
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
      exact congrArg (adj.homEquiv _ M) (hg V W f))
    refine ⟨(adj.homEquiv _ M).symm h, fun V _ => ?_⟩
    exact ((adj.homEquiv_naturality_left_symm (ι V) h).symm.trans
      (congrArg (adj.homEquiv _ M).symm (hh V))).trans ((adj.homEquiv _ M).symm_apply_apply (g V))
  -- the product of two legs is dinatural in both
  let prod : ∀ (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'],
      (V' ⊗ V) ⊗ (W' ⊗ W) ⟶ X := fun V V' W W' _ _ =>
    coendBraid V' V W' W ≫ @leg (V ⊗ W) (W' ⊗ V') ExactPairing.tensor
  have hprod : ∀ {V V₁ W W₁ V' V₁' W' W₁' : C} [ExactPairing V V'] [ExactPairing V₁ V₁']
      [ExactPairing W W'] [ExactPairing W₁ W₁'] (f : V ⟶ V₁) (g : W ⟶ W₁) (f' : V₁' ⟶ V')
      (g' : W₁' ⟶ W'), f' ▷ V ≫ ε_ V V' = V₁' ◁ f ≫ ε_ V₁ V₁' →
      g' ▷ W ≫ ε_ W W' = W₁' ◁ g ≫ ε_ W₁ W₁' →
      ((V₁' ◁ f) ⊗ₘ (W₁' ◁ g)) ≫ prod V₁ V₁' W₁ W₁' =
        ((f' ▷ V) ⊗ₘ (g' ▷ W)) ≫ prod V V' W W' := by
    intro V V₁ W W₁ V' V₁' W' W₁' _ _ _ _ f g f' g' hf hg
    let _ : ExactPairing (V ⊗ W) (W' ⊗ V') := ExactPairing.tensor
    let _ : ExactPairing (V₁ ⊗ W₁) (W₁' ⊗ V₁') := ExactPairing.tensor
    simp only [prod, ← id_tensorHom V₁' f, ← id_tensorHom W₁' g, ← tensorHom_id f' V,
      ← tensorHom_id g' W]
    rw [reassoc_of% (coendBraid_naturality (𝟙 V₁') f (𝟙 W₁') g),
      reassoc_of% (coendBraid_naturality f' (𝟙 V) g' (𝟙 W))]
    simp only [id_tensorHom_id]
    rw [id_tensorHom, tensorHom_id,
      hleg (f ⊗ₘ g) (g' ⊗ₘ f') (tensor_adjoint_evaluation f g f' g' hf hg)]
  -- hence the product
  have key : ∀ (V : C) [HasRightDual V], ∃ n : ((Vᘁ : C) ⊗ V) ⊗ X ⟶ X,
      ∀ (W : C) [HasRightDual W], ((Vᘁ : C) ⊗ V) ◁ ι W ≫ n = prod V (Vᘁ : C) W (Wᘁ : C) :=
    fun V _ => dl _ (fun W _ => prod V (Vᘁ : C) W (Wᘁ : C)) fun W W' _ _ f => by
      simpa [id_tensorHom] using (hprod (𝟙 V) f (𝟙 (Vᘁ : C)) (fᘁ) (by simp)
        (rightAdjointMate_comp_evaluation f)).symm
  choose n hn using key
  obtain ⟨k', hk'⟩ := dl X (fun V _ => (β_ ((Vᘁ : C) ⊗ V) X).inv ≫ n V) fun V W _ _ f => by
    rw [braiding_inv_naturality_right_assoc, braiding_inv_naturality_right_assoc]
    congr 1
    refine hl _ fun Z _ => ?_
    rw [whisker_exchange_assoc, whisker_exchange_assoc, hn, hn]
    simpa [tensorHom_id] using (hprod f (𝟙 Z) (fᘁ) (𝟙 (Zᘁ : C))
      (rightAdjointMate_comp_evaluation f) (by simp)).symm
  let m : X ⊗ X ⟶ X := (β_ X X).hom ≫ k'
  have hm : ∀ (V : C) [HasRightDual V], ι V ▷ X ≫ m = n V := fun V _ => by
    rw [braiding_naturality_left_assoc, hk', Iso.hom_inv_id_assoc]
  have hmul : ∀ (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'],
      (leg V V' ⊗ₘ leg W W') ≫ m = prod V V' W W' := by
    intro V V' W W' _ _
    rw [tensorHom_def', Category.assoc]
    show _ ◁ @ι W ⟨W'⟩ ≫ @ι V ⟨V'⟩ ▷ X ≫ m = _
    rw [@hm V ⟨V'⟩]
    exact @hn V ⟨V'⟩ W ⟨W'⟩
  -- maps out of the cube are fixed on triples of legs
  have h₃ : ∀ {M : C} {f g : (X ⊗ X) ⊗ X ⟶ M},
      (∀ (U V W : C) [HasRightDual U] [HasRightDual V] [HasRightDual W],
        ((ι U ⊗ₘ ι V) ⊗ₘ ι W) ≫ f = ((ι U ⊗ₘ ι V) ⊗ₘ ι W) ≫ g) → f = g := fun {M f g} h => by
    refine hl _ fun W _ => ?_
    rw [← cancel_epi (β_ ((Wᘁ : C) ⊗ W) (X ⊗ X)).hom]
    let adj := Adjunction.ofIsLeftAdjoint (tensorLeft ((Wᘁ : C) ⊗ W))
    refine (adj.homEquiv _ _).injective (hext fun U V _ _ => ?_)
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    congr 1
    simp only [curriedTensor_obj_map]
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    congr 1
    simpa [tensorHom_def (ι U ⊗ₘ ι V)] using h U V W
  have hu : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  refine ⟨{
    X := X
    ι := ι
    universal := huniv
    dinatural := hdin
    mul := m
    tensor_ext := hext
    mul_ι := fun V W _ _ => hmul V (Vᘁ : C) W (Wᘁ : C)
    one := (λ_ (𝟙_ C)).inv ≫ leg (𝟙_ C) (𝟙_ C)
    one_eq := rfl
    one_mul := hl _ fun W _ => ?_
    mul_one := hr _ fun V _ => ?_
    mul_assoc := h₃ fun U V W _ _ _ => ?_ }⟩
  · let _ : ExactPairing (𝟙_ C ⊗ W) ((Wᘁ : C) ⊗ 𝟙_ C) := ExactPairing.tensor
    have hd := hleg (λ_ W).hom (ρ_ (Wᘁ : C)).inv (by
      show _ ≫ @ExactPairing.evaluation C _ _ (𝟙_ C ⊗ W) _ ExactPairing.tensor = _
      rw [ExactPairing.tensor_evaluation, hu]
      monoidal)
    change 𝟙_ C ◁ leg W (Wᘁ : C) ≫ _ ≫ m = 𝟙_ C ◁ leg W (Wᘁ : C) ≫ _
    rw [whisker_exchange_assoc, comp_whiskerRight_assoc, ← tensorHom_def_assoc, hmul,
      leftUnitor_naturality]
    simp only [prod]
    rw [reassoc_of% (unit_coendBraid (Wᘁ : C) W), ← hd,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · let _ : ExactPairing (V ⊗ 𝟙_ C) (𝟙_ C ⊗ (Vᘁ : C)) := ExactPairing.tensor
    have hd := hleg (ρ_ V).hom (λ_ (Vᘁ : C)).inv (by
      show _ ≫ @ExactPairing.evaluation C _ _ (V ⊗ 𝟙_ C) _ ExactPairing.tensor = _
      rw [ExactPairing.tensor_evaluation, hu]
      monoidal)
    change leg V (Vᘁ : C) ▷ 𝟙_ C ≫ _ ≫ m = leg V (Vᘁ : C) ▷ 𝟙_ C ≫ _
    rw [← whisker_exchange_assoc, whiskerLeft_comp_assoc, ← tensorHom_def'_assoc, hmul,
      rightUnitor_naturality]
    simp only [prod]
    rw [reassoc_of% (coendBraid_unit (Vᘁ : C) V), ← hd,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · let _ : ExactPairing (U ⊗ V) ((Vᘁ : C) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    let _ : ExactPairing (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) := ExactPairing.tensor
    let _ : ExactPairing (U ⊗ V ⊗ W) (((Wᘁ : C) ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    let _ : ExactPairing ((U ⊗ V) ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    have hd := hleg (α_ U V W).hom (α_ (Wᘁ : C) (Vᘁ : C) (Uᘁ : C)).hom
      (associator_evaluation U (Uᘁ : C) V (Vᘁ : C) W (Wᘁ : C))
    change ((leg U (Uᘁ : C) ⊗ₘ leg V (Vᘁ : C)) ⊗ₘ leg W (Wᘁ : C)) ≫ m ▷ _ ≫ m =
      ((leg U (Uᘁ : C) ⊗ₘ leg V (Vᘁ : C)) ⊗ₘ leg W (Wᘁ : C)) ≫ _ ≫ _ ◁ m ≫ m
    rw [tensorHom_comp_whiskerRight_assoc, hmul, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, hmul]
    simp only [prod]
    rw [← whiskerRight_comp_tensorHom_assoc,
      ← whiskerLeft_comp_tensorHom_assoc, hmul, hmul]
    simp only [prod]
    rw [← reassoc_of% (coendBraid_assoc (Uᘁ : C) U (Vᘁ : C) V (Wᘁ : C) W), hd,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end CoendAlgebra

end CategoryTheory.BraidedCategory
