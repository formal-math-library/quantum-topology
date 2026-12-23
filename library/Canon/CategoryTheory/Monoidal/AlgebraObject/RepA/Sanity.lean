import Canon.CategoryTheory.Monoidal.AlgebraObject.RepA

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorProduct

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A]

/-- The unit of `A`, passed across `V*` and acting on `V`, is the unitor. -/
theorem RepASanity.unit_braid_smul (M : Mod C A) :
    (η[A] ▷ M.Xᘁ) ▷ M.X ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫
      M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) = (λ_ M.Xᘁ).hom ▷ M.X := by
  have h1 : η[A] ▷ M.X ≫ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) = (λ_ M.X).hom := by
    simp only [ModObj.one_smul_self]
  rw [← comp_whiskerRight_assoc, braiding_naturality_left, braiding_tensorUnit_left,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, h1]
  monoidal

/-- `⟨a · φ, v⟩ = ⟨φ, a · v⟩`: pairing the dual action with `V` is `ev_V` after `a` passes `V*`
by `R_{A,V*}` and acts on `V`. -/
theorem dualSmul_whiskerRight_ev (M : Mod C A) :
    dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ = (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫
      M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫ ε_ M.X M.Xᘁ := by
  apply (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, dualSmul, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The unit of `A` acts trivially on `V*`: `μ_{V*} ∘ (ι_A ⊗ id) = id`. -/
theorem unit_whiskerRight_dualSmul (M : Mod C A) :
    η[A] ▷ M.Xᘁ ≫ dualSmul M = (λ_ M.Xᘁ).hom := by
  have ext : ∀ {Y : C} {f g : Y ⟶ M.Xᘁ},
      f ▷ M.X ≫ ε_ M.X M.Xᘁ = g ▷ M.X ≫ ε_ M.X M.Xᘁ → f = g := fun h => by
    have h' := congrArg (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)) h
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
    exact (cancel_mono _).1 h'
  apply ext
  rw [comp_whiskerRight_assoc, dualSmul_whiskerRight_ev,
    reassoc_of% (CategoryTheory.Mod.RepASanity.unit_braid_smul M)]

omit [RightRigidCategory C] in
/-- Yang–Baxter: `X` passing `Y ⊗ Z`, then `Y` passing `Z`, is `X ⊗ Y` passing `Z`, then `X`
passing `Y`. -/
theorem RepASanity.braid_three (X Y Z : C) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom, ← cancel_epi (α_ X Y Z).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact yang_baxter X Y Z

/-- For commutative `A` (`μ ∘ R_{A,A} = μ`) the dual action is associative,
`μ_{V*} ∘ (μ ⊗ id_{V*}) = μ_{V*} ∘ (id_A ⊗ μ_{V*})`, for every `(V, μ_V) ∈ Rep A`. -/
theorem mul_whiskerRight_dualSmul [IsCommMonObj A] (M : Mod C A) :
    μ[A] ▷ M.Xᘁ ≫ dualSmul M = (α_ A A M.Xᘁ).hom ≫ A ◁ dualSmul M ≫ dualSmul M := by
  have ext : ∀ {Y : C} {f g : Y ⟶ M.Xᘁ},
      f ▷ M.X ≫ ε_ M.X M.Xᘁ = g ▷ M.X ≫ ε_ M.X M.Xᘁ → f = g := fun h => by
    have h' := congrArg (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)) h
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
    exact (cancel_mono _).1 h'
  apply ext
  set s : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)
  have hs : μ[A] ▷ M.X ≫ s = (α_ A A M.X).hom ≫ A ◁ s ≫ s := ModObj.mul_smul (M := A) M.X
  rw [comp_whiskerRight_assoc, dualSmul_whiskerRight_ev, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, dualSmul_whiskerRight_ev]
  have hl : (μ[A] ▷ M.Xᘁ) ▷ M.X ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ s =
      (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (M.Xᘁ ◁ (β_ A A).hom) ▷ M.X ≫
        (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom ≫ M.Xᘁ ◁ (A ◁ s) ≫ M.Xᘁ ◁ s := by
    rw [← IsCommMonObj.mul_comm A, comp_whiskerRight, comp_whiskerRight, Category.assoc,
      ← comp_whiskerRight_assoc (μ[A] ▷ M.Xᘁ), braiding_naturality_left,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, hs,
      ← comp_whiskerRight_assoc, braiding_naturality_left, comp_whiskerRight_assoc]
    simp only [whiskerLeft_comp]
  have hr : (α_ A A M.Xᘁ).hom ▷ M.X ≫ (A ◁ dualSmul M) ▷ M.X ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ s ≫ ε_ M.X M.Xᘁ =
      (α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫ (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫
        (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫ (α_ M.Xᘁ A (A ⊗ M.X)).hom ≫ M.Xᘁ ◁ A ◁ s ≫
          M.Xᘁ ◁ s ≫ ε_ M.X M.Xᘁ := by
    rw [← comp_whiskerRight_assoc (A ◁ dualSmul M), braiding_naturality_right,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      dualSmul_whiskerRight_ev, whisker_exchange_assoc, associator_naturality_right_assoc]
  have hc : (α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫
      (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫ (α_ M.Xᘁ A (A ⊗ M.X)).hom =
      (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (M.Xᘁ ◁ (β_ A A).hom) ▷ M.X ≫
        (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom := by
    rw [← comp_whiskerRight_assoc (β_ (A ⊗ A) M.Xᘁ).hom,
      ← CategoryTheory.Mod.RepASanity.braid_three]
    monoidal
  rw [reassoc_of% hl, hr, reassoc_of% hc]

/-- For `V = A` with its regular action and `A` commutative, `A*` with the induced action
`μ_{A*}` is an object of `Rep A`: a module structure on `A*` whose action is `dualSmul`. -/
theorem nonempty_modObj_dual_regular [IsCommMonObj A] :
    Nonempty {N : ModObj A Aᘁ // N.smul = dualSmul (Mod.regular A)} :=
  ⟨⟨{ smul := dualSmul (Mod.regular A)
      one_smul := unit_whiskerRight_dualSmul (Mod.regular A)
      mul_smul := mul_whiskerRight_dualSmul (Mod.regular A) }, rfl⟩⟩

omit [MonObj A] in
/-- Degenerate case: over the trivial algebra `A = 𝟙` (whose unit law forces `μ_V = λ_V`), the
dual action is the unitor, `μ_{V*} = λ_{V*}`. -/
theorem dualSmul_tensorUnit (M : Mod C (𝟙_ C)) : dualSmul M = (λ_ M.Xᘁ).hom := by
  simpa using unit_whiskerRight_dualSmul M

/-- `Mod.dual` of the regular module is `A*` with the action `⟨a · φ, b⟩ = ⟨φ, a b⟩`, `a` passing
`A*` by `R_{A,A*}`, as an object of `Rep A`. -/
theorem dual_regular [IsCommMonObj A] :
    (dual (regular A)).X = Aᘁ ∧
      (ModObj.smul (M := A) (X := (dual (regular A)).X) : A ⊗ Aᘁ ⟶ Aᘁ) ▷ A ≫ ε_ A Aᘁ =
        (β_ A Aᘁ).hom ▷ A ≫ (α_ Aᘁ A A).hom ≫ Aᘁ ◁ μ[A] ≫ ε_ A Aᘁ :=
  ⟨rfl, dualSmul_whiskerRight_ev (regular A)⟩

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The free module `F(V) = A ⊗ V`, `μ_{F(V)} = μ ⊗ id_V`, is an object of `Rep A`: the
hypothesis of `free_braiding_comp_dualSmul` is met for every `V ∈ C`. -/
theorem exists_modObj_free (V : C) :
    ∃ N : ModObj A (A ⊗ V), N.smul = (α_ A A V).inv ≫ μ[A] ▷ V :=
  ⟨{ smul := (α_ A A V).inv ≫ μ[A] ▷ V
     one_smul := by
       show η[A] ▷ (A ⊗ V) ≫ (α_ A A V).inv ≫ μ[A] ▷ V = (λ_ (A ⊗ V)).hom
       rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
       monoidal
     mul_smul := by
       show μ[A] ▷ (A ⊗ V) ≫ (α_ A A V).inv ≫ μ[A] ▷ V = (α_ A A (A ⊗ V)).hom ≫
         A ◁ ((α_ A A V).inv ≫ μ[A] ▷ V) ≫ (α_ A A V).inv ≫ μ[A] ▷ V
       rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
         MonoidalCategory.whiskerLeft_comp, Category.assoc,
         associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_assoc_flip]
       monoidal }, rfl⟩

/-- The crossing of Figure 9 as a dictionary, KO Lemma 1.16(2): for commutative `A`, the map
`F(V*) = A ⊗ V* → F(V)* = (A ⊗ V)*` that is `R_{A,V*} = (β_ A Vᘁ).hom` followed by the
identification `V* ⊗ A → V* ⊗ A* = (A ⊗ V)*` through the pairing `e_A` is `A`-linear, from the
free module on `V*` to `Mod.dual` of the free module on `V`. Not claimed: that the map is an
isomorphism (it is one when `e_A` is non-degenerate). -/
theorem free_braiding_comp_dualSmul [IsCommMonObj A] [Limits.HasZeroMorphisms C] (V : C)
    [N : ModObj A (A ⊗ V)] (hN : N.smul = (α_ A A V).inv ≫ μ[A] ▷ V) :
    (α_ A A Vᘁ).inv ≫ μ[A] ▷ Vᘁ ≫
        (tensorRightHomEquiv (A ⊗ Vᘁ) (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)
          ((β_ A Vᘁ).hom ▷ (A ⊗ V) ≫ (α_ Vᘁ A (A ⊗ V)).hom ≫
            Vᘁ ◁ ((α_ A A V).inv ≫ pairing A ▷ V ≫ (λ_ V).hom) ≫ ε_ V Vᘁ) ≫ (λ_ _).hom) =
      A ◁ (tensorRightHomEquiv (A ⊗ Vᘁ) (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)
          ((β_ A Vᘁ).hom ▷ (A ⊗ V) ≫ (α_ Vᘁ A (A ⊗ V)).hom ≫
            Vᘁ ◁ ((α_ A A V).inv ≫ pairing A ▷ V ≫ (λ_ V).hom) ≫ ε_ V Vᘁ) ≫ (λ_ _).hom) ≫
        dualSmul (Mod.mk (A := A) (A ⊗ V)) := by
  set F : Mod C A := Mod.mk (A := A) (A ⊗ V)
  set t := tensorRightHomEquiv (A ⊗ Vᘁ) (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)
    ((β_ A Vᘁ).hom ▷ (A ⊗ V) ≫ (α_ Vᘁ A (A ⊗ V)).hom ≫
      Vᘁ ◁ ((α_ A A V).inv ≫ pairing A ▷ V ≫ (λ_ V).hom) ≫ ε_ V Vᘁ) ≫ (λ_ _).hom with ht0
  set j := tensorRightHomEquiv Vᘁ (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)
    (Vᘁ ◁ (augmentation A ▷ V ≫ (λ_ V).hom) ≫ ε_ V Vᘁ) ≫ (λ_ _).hom with hj0
  have ext : ∀ {Y : C} {f g : Y ⟶ (A ⊗ V)ᘁ},
      f ▷ (A ⊗ V) ≫ ε_ (A ⊗ V) (A ⊗ V)ᘁ = g ▷ (A ⊗ V) ≫ ε_ (A ⊗ V) (A ⊗ V)ᘁ → f = g :=
    fun h => by
      have h' := congrArg (tensorRightHomEquiv _ (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)) h
      rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
        tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
      exact (cancel_mono _).1 h'
  have ht : t ▷ (A ⊗ V) ≫ ε_ (A ⊗ V) (A ⊗ V)ᘁ = (β_ A Vᘁ).hom ▷ (A ⊗ V) ≫
      (α_ Vᘁ A (A ⊗ V)).hom ≫ Vᘁ ◁ ((α_ A A V).inv ≫ pairing A ▷ V ≫ (λ_ V).hom) ≫
        ε_ V Vᘁ := by
    apply (tensorRightHomEquiv _ (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, ht0, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hj : j ▷ (A ⊗ V) ≫ ε_ (A ⊗ V) (A ⊗ V)ᘁ =
      Vᘁ ◁ (augmentation A ▷ V ≫ (λ_ V).hom) ≫ ε_ V Vᘁ := by
    apply (tensorRightHomEquiv _ (A ⊗ V) (A ⊗ V)ᘁ (𝟙_ C)).injective
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, hj0, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hd : dualSmul F ▷ (A ⊗ V) ≫ ε_ (A ⊗ V) (A ⊗ V)ᘁ = (β_ A (A ⊗ V)ᘁ).hom ▷ (A ⊗ V) ≫
      (α_ (A ⊗ V)ᘁ A (A ⊗ V)).hom ≫ (A ⊗ V)ᘁ ◁ ((α_ A A V).inv ≫ μ[A] ▷ V) ≫
        ε_ (A ⊗ V) (A ⊗ V)ᘁ := by
    rw [← hN]
    exact dualSmul_whiskerRight_ev F
  have htj : t = A ◁ j ≫ dualSmul F := by
    apply ext
    rw [ht, comp_whiskerRight_assoc, hd, ← comp_whiskerRight_assoc,
      braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, hj, pairing]
    monoidal
  have hmul := mul_whiskerRight_dualSmul F
  show (α_ A A Vᘁ).inv ≫ μ[A] ▷ Vᘁ ≫ t = A ◁ t ≫ dualSmul F
  clear_value t j
  rw [htj, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← Iso.inv_hom_id_assoc (α_ A A (A ⊗ V)ᘁ) (A ◁ dualSmul F ≫ dualSmul F), ← hmul,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]

section Bimodule

omit [RightRigidCategory C]

/-- Crossing `a` over `V` by `R_{A,V}` and then acting from the right is acting from the left. -/
theorem braiding_comp_toBimodBraided_actRight [IsCommMonObj A] (M : Mod C A) :
    (β_ A M.X).hom ≫ (toBimodBraided M).actRight = (toBimodBraided M).actLeft :=
  Iso.hom_inv_id_assoc (β_ A M.X) (ModObj.smul (M := A) (X := M.X))

/-- Precomposed with `R_{A,V} ⊗ id_W`, the two maps whose coequalizer is the relative tensor
product of the bimodules of `V` and `W` are KO's `μ₁ = μ_V ⊗ id_W` and
`μ₂ = (id_V ⊗ μ_W) R_{A,V}` (proof of Theorem 1.5). -/
theorem toBimodBraided_mu_pair [IsCommMonObj A] (V W : Mod C A) :
    (β_ A V.X).hom ▷ W.X ≫ (toBimodBraided V).actRight ▷ W.X =
        (ModObj.smul (M := A) (X := V.X) : A ⊗ V.X ⟶ V.X) ▷ W.X ∧
      (β_ A V.X).hom ▷ W.X ≫ (α_ V.X A W.X).hom ≫ V.X ◁ (toBimodBraided W).actLeft =
        (β_ A V.X).hom ▷ W.X ≫ (α_ V.X A W.X).hom ≫
          V.X ◁ (ModObj.smul (M := A) (X := W.X) : A ⊗ W.X ⟶ W.X) :=
  ⟨(comp_whiskerRight (C := C) _ _ W.X).symm.trans
      (congrArg (· ▷ W.X) (braiding_comp_toBimodBraided_actRight V)), rfl⟩

/-- On the regular module of a commutative algebra the right action is the multiplication. -/
theorem toBimodBraided_regular_actRight [IsCommMonObj A] :
    (toBimodBraided (Mod.regular A)).actRight = μ[A] := by
  show (β_ A A).inv ≫ μ[A] = μ[A]
  rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]

/-- Over `A = 𝟙` the right action is the right unitor. -/
theorem toBimodBraided_unit_actRight (M : Mod C (𝟙_ C)) :
    (toBimodBraided M).actRight = (ρ_ M.X).hom := by
  have h := (toBimodBraided M).actRight_one
  have e : M.X ◁ η[𝟙_ C] = 𝟙 (M.X ⊗ 𝟙_ C) := MonoidalCategory.whiskerLeft_id _ _
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) e.symm)).trans h

end Bimodule

section Coev

variable (k : Type w) [Field k] [RibbonCategory C] [Preadditive C] [Linear k C]
  [IsAbsolutelySimple k (𝟙_ C)]

/-- `ĩ_V ∘ ι_A = coev_V / dim A`: `ĩ_V` extends the scaled coevaluation of `V` in `C`. -/
theorem unit_comp_rigidityCoev (M : Mod C A) :
    η[A] ≫ rigidityCoev k M = (RibbonCategory.qdim k A)⁻¹ • η_ M.X M.Xᘁ := by
  have h1 : η[A] ▷ M.X ≫ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) = (λ_ M.X).hom := by
    simp only [ModObj.one_smul_self]
  rw [rigidityCoev, Linear.comp_smul]
  congr 1
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, h1]
  monoidal

/-- Degenerate case: if `dim A = 0` (excluded by rigidity), `ĩ_V = 0`. -/
theorem rigidityCoev_of_qdim_eq_zero (M : Mod C A) (h : RibbonCategory.qdim k A = 0) :
    rigidityCoev k M = 0 := by
  rw [rigidityCoev, h, inv_zero, zero_smul]

end Coev

section Ev

variable [RibbonCategory C] [Preadditive C]

/-- `e_A(b, ẽ_V(φ ⊗ v)) = ⟨φ, b · v⟩`, `b` passing `V*` by `R_{A,V*}`: `ẽ_V` corresponds to
`ev_V` under the cap `e_A`. -/
theorem whiskerLeft_rigidityEv_pairing (h : IsRigid A) (M : Mod C A) :
    A ◁ rigidityEv h M ≫ pairing A = (α_ A M.Xᘁ M.X).inv ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫
        ε_ M.X M.Xᘁ := by
  let _ : ExactPairing A A := h.exactPairing
  have hev : ε_ A A = pairing A := Classical.choose_spec h.1
  rw [← hev]
  calc A ◁ rigidityEv h M ≫ ε_ A A
      = (tensorLeftHomEquiv (M.Xᘁ ⊗ M.X) A A (𝟙_ C)).symm (rigidityEv h M ≫ (ρ_ A).inv) := by
        simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
        monoidal
    _ = _ := by
        rw [Equiv.symm_apply_eq]
        simp only [rigidityEv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
        rfl

/-- `ε_A ∘ ẽ_V = ev_V`: the counit of `A` recovers the evaluation of `V` in `C` (no `1/dim A`). -/
theorem rigidityEv_augmentation (h : IsRigid A) (M : Mod C A) :
    rigidityEv h M ≫ augmentation A = ε_ M.X M.Xᘁ := by
  have e := (λ_ (M.Xᘁ ⊗ M.X)).inv ≫= (η[A] ▷ (M.Xᘁ ⊗ M.X)) ≫=
    whiskerLeft_rigidityEv_pairing h M
  rw [pairing, ← whisker_exchange_assoc, reassoc_of% (MonObj.one_mul A),
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, associator_inv_naturality_left_assoc,
    reassoc_of% (CategoryTheory.Mod.RepASanity.unit_braid_smul M)] at e
  rw [e]
  monoidal

/-- Descent of `ẽ_V` to `V* ⊗_A V`: for commutative `A`, `ẽ_V` coequalises the two maps
`(V* ⊗ A) ⊗ V ⇉ V* ⊗ V` defining `V* ⊗_A V`, the right action on `V*` being `a` passing back
across `V*` by `R_{A,V*}⁻¹` and then acting (KO Theorem 1.5): `ẽ_V(φ · a ⊗ v) = ẽ_V(φ ⊗ a · v)`. -/
theorem rigidityEv_descends [IsCommMonObj A] (h : IsRigid A) (M : Mod C A) :
    ((β_ A M.Xᘁ).inv ≫ dualSmul M) ▷ M.X ≫ rigidityEv h M =
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫
        rigidityEv h M := by
  let _ : ExactPairing A A := h.exactPairing
  have hev : ε_ A A = pairing A := Classical.choose_spec h.1
  have key : ∀ {X : C} (f : X ⟶ A),
      A ◁ f ≫ ε_ A A = (tensorLeftHomEquiv X A A (𝟙_ C)).symm (f ≫ (ρ_ A).inv) := by
    intro X f
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  have inj : ∀ {X : C} {f g : X ⟶ A}, A ◁ f ≫ pairing A = A ◁ g ≫ pairing A → f = g := by
    intro X f g hfg
    rw [← hev, key, key] at hfg
    exact (cancel_mono (ρ_ A).inv).1 ((tensorLeftHomEquiv _ _ _ _).symm.injective hfg)
  have hp : A ◁ rigidityEv h M ≫ pairing A =
      (α_ A M.Xᘁ M.X).inv ≫ dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ := by
    rw [whiskerLeft_rigidityEv_pairing, dualSmul_whiskerRight_ev]
  set s : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)
  have hs : μ[A] ▷ M.X ≫ s = (α_ A A M.X).hom ≫ A ◁ s ≫ s := ModObj.mul_smul (M := A) M.X
  have hm : A ◁ dualSmul M ≫ dualSmul M =
      (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ dualSmul M := by
    rw [mul_whiskerRight_dualSmul, Iso.inv_hom_id_assoc]
  have hb : A ◁ (β_ A M.Xᘁ).inv ≫ (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ (β_ A M.Xᘁ).hom =
      (α_ A M.Xᘁ A).inv ≫ (β_ A M.Xᘁ).hom ▷ A ≫ (α_ M.Xᘁ A A).hom ≫ M.Xᘁ ◁ μ[A] := by
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hL : A ◁ (((β_ A M.Xᘁ).inv ≫ dualSmul M) ▷ M.X) ≫ (α_ A M.Xᘁ M.X).inv ≫
      dualSmul M ▷ M.X = (α_ A (M.Xᘁ ⊗ A) M.X).inv ≫
        (A ◁ (β_ A M.Xᘁ).inv ≫ A ◁ dualSmul M ≫ dualSmul M) ▷ M.X := by
    monoidal
  apply inj
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hp]
  rw [reassoc_of% hL, hm, dualSmul_whiskerRight_ev, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  have hL2 : (A ◁ (β_ A M.Xᘁ).inv ≫ (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ dualSmul M) ▷ M.X ≫
      ε_ M.X M.Xᘁ = ((α_ A M.Xᘁ A).inv ≫ (β_ A M.Xᘁ).hom ▷ A ≫ (α_ M.Xᘁ A A).hom) ▷ M.X ≫
        (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom ≫ M.Xᘁ ◁ A ◁ s ≫ M.Xᘁ ◁ s ≫
          ε_ M.X M.Xᘁ := by
    have hb' := congrArg (· ▷ M.X) hb
    simp only [comp_whiskerRight] at hb'
    simp only [comp_whiskerRight, Category.assoc]
    rw [dualSmul_whiskerRight_ev, reassoc_of% hb', associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hs]
    monoidal
  rw [hL2]
  monoidal

end Ev

section RelTensor

open Limits

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable (k : Type w) [Field k] [RibbonCategory C] [Preadditive C] [Linear k C]
  [IsAbsolutelySimple k (𝟙_ C)]

/-- `ĩ_V` is `A`-linear: a morphism of `Rep A` from the regular module `A` to `V ⊗_A V*`, acted
on through `V` (for `⊗` bilinear over `k`, as in KO's `k`-linear `C`). -/
theorem mul_comp_rigidityCoevRel [MonoidalPreadditive C] [MonoidalLinear k C] (M : Mod C A) :
    μ[A] ≫ rigidityCoevRel k M =
      A ◁ rigidityCoevRel k M ≫
        ((toBimodBraided M).tensorBimod (toBimodBraided (dual M))).actLeft := by
  have hs : μ[A] ▷ M.X ≫ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) =
      (α_ A A M.X).hom ≫ A ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫
        (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) := ModObj.mul_smul (M := A) M.X
  have hC : μ[A] ≫ rigidityCoev k M = A ◁ rigidityCoev k M ≫ (α_ A M.X M.Xᘁ).inv ≫
      (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ▷ M.Xᘁ := by
    simp only [rigidityCoev, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp]
    congr 1
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hs]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
    monoidal
  refine ((reassoc_of% hC) (coequalizer.π _ _)).trans ?_
  erw [MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (A ◁ rigidityCoev k M ≫ ·)
    (Bimod.TensorBimod.whiskerLeft_π_actLeft (toBimodBraided M) (toBimodBraided (dual M))).symm

variable {k}

/-- `ẽ_V` is `A`-linear: a morphism of `Rep A` from `V* ⊗_A V`, acted on through `V*`, to the
regular module `A`. -/
theorem actLeft_comp_rigidityEvRel (h : IsRigid A) (M : Mod C A) :
    ((toBimodBraided (dual M)).tensorBimod (toBimodBraided M)).actLeft ≫ rigidityEvRel h M =
      A ◁ rigidityEvRel h M ≫ μ[A] := by
  let _ : ExactPairing A A := h.exactPairing
  have hev : ε_ A A = pairing A := Classical.choose_spec h.1
  have key : ∀ {X : C} (f : X ⟶ A),
      A ◁ f ≫ ε_ A A = (tensorLeftHomEquiv X A A (𝟙_ C)).symm (f ≫ (ρ_ A).inv) := by
    intro X f
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  have inj : ∀ {X : C} {f g : X ⟶ A}, A ◁ f ≫ pairing A = A ◁ g ≫ pairing A → f = g := by
    intro X f g hfg
    rw [← hev, key, key] at hfg
    exact (cancel_mono (ρ_ A).inv).1 ((tensorLeftHomEquiv _ _ _ _).symm.injective hfg)
  have hp : A ◁ rigidityEv h M ≫ pairing A =
      (α_ A M.Xᘁ M.X).inv ≫ dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ := by
    rw [whiskerLeft_rigidityEv_pairing, dualSmul_whiskerRight_ev]
  have hpa : A ◁ μ[A] ≫ pairing A = (α_ A A A).inv ≫ μ[A] ▷ A ≫ pairing A := by
    rw [pairing, MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc]
  have hE : (α_ A M.Xᘁ M.X).inv ≫ dualSmul M ▷ M.X ≫ rigidityEv h M =
      A ◁ rigidityEv h M ≫ μ[A] := by
    apply inj
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hp, hpa]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, hp,
      associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, mul_whiskerRight_dualSmul]
    monoidal
  have hd : coequalizer.π _ _ ≫ rigidityEvRel h M = rigidityEv h M := coequalizer.π_desc _ _
  have h1 := Bimod.TensorBimod.whiskerLeft_π_actLeft (toBimodBraided (dual M)) (toBimodBraided M)
  have hl : A ◁ coequalizer.π _ _ ≫
      ((toBimodBraided (dual M)).tensorBimod (toBimodBraided M)).actLeft ≫ rigidityEvRel h M =
        (α_ A M.Xᘁ M.X).inv ≫ dualSmul M ▷ M.X ≫ rigidityEv h M :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rigidityEvRel h M) h1).trans
      ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ hd)))))
  have hr : A ◁ coequalizer.π _ _ ≫ A ◁ rigidityEvRel h M ≫ μ[A] = A ◁ rigidityEv h M ≫ μ[A] :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ[A])
      ((MonoidalCategory.whiskerLeft_comp A _ _).symm.trans (congrArg (A ◁ ·) hd)))
  exact (cancel_epi ((tensorLeft A).map (coequalizer.π _ _))).1 ((hl.trans hE).trans hr.symm)

/-- `ε_A ∘ ẽ_V ∘ π = ev_V`: through the projection `V* ⊗ V ↠ V* ⊗_A V`, the counit of `A` after
`ẽ_V` is the evaluation of `V` in `C` (no `1/dim A`). -/
theorem π_rigidityEvRel_augmentation (h : IsRigid A) (M : Mod C A) :
    coequalizer.π _ _ ≫ rigidityEvRel h M ≫ augmentation A = ε_ M.X M.Xᘁ := by
  have hd : coequalizer.π _ _ ≫ rigidityEvRel h M = rigidityEv h M := coequalizer.π_desc _ _
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ augmentation A) hd)).trans
    (rigidityEv_augmentation h M)

end RelTensor

end CategoryTheory.Mod

namespace CategoryTheory.FusionAlgebra

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]

open scoped Classical in
/-- If every simple module is local (`Π₀ = Π`), `P` fixes every simple class `[X_π]`. -/
theorem projection_top_tmul_cls (i : SimpleClass D) :
    projection (⊤ : ObjectProperty D) ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out) =
      ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out : FusionAlgebra D) := by
  have mem : ∀ X : D, ObjectProperty.isoClosure (⊤ : ObjectProperty D) X :=
    fun X => ⟨X, trivial, ⟨Iso.refl X⟩⟩
  have hex : ∃ p : Module.End ℂ (FusionAlgebra D), ∀ j : SimpleClass D,
      p ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out) =
        if ObjectProperty.isoClosure (⊤ : ObjectProperty D) j.1.out then
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D) else 0 :=
    ⟨LinearMap.id, fun j => by rw [if_pos (mem _)]; rfl⟩
  have := Classical.epsilon_spec hex i
  rw [if_pos (mem _)] at this
  exact this

open scoped Classical in
/-- If no module is local (`Π₀ = ∅`), `P` kills every simple class `[X_π]`. -/
theorem projection_bot_tmul_cls (i : SimpleClass D) :
    projection (⊥ : ObjectProperty D) ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out) =
      0 := by
  have nmem : ∀ X : D, ¬ ObjectProperty.isoClosure (⊥ : ObjectProperty D) X :=
    fun _ ⟨_, h, _⟩ => h
  have hex : ∃ p : Module.End ℂ (FusionAlgebra D), ∀ j : SimpleClass D,
      p ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out) =
        if ObjectProperty.isoClosure (⊥ : ObjectProperty D) j.1.out then
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D) else 0 :=
    ⟨0, fun j => by rw [if_neg (nmem _)]; rfl⟩
  have := Classical.epsilon_spec hex i
  rw [if_neg (nmem _)] at this
  exact this

open scoped Classical in
/-- Whenever an operator with the prescribed values exists, `P` fixes `[X_π]` for `X_π` in `P`
(up to isomorphism) and kills `[X_π]` otherwise, for an arbitrary property `P`. -/
theorem projection_tmul_cls (P : ObjectProperty D)
    (hex : ∃ p : Module.End ℂ (FusionAlgebra D), ∀ j : SimpleClass D,
      p ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out) =
        if P.isoClosure j.1.out then ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D)
        else 0)
    (i : SimpleClass D) :
    (P.isoClosure i.1.out →
      projection P ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out) =
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out : FusionAlgebra D)) ∧
    (¬ P.isoClosure i.1.out → projection P ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out) = 0) := by
  have := Classical.epsilon_spec hex i
  exact ⟨fun h => this.trans (if_pos h), fun h => this.trans (if_neg h)⟩

end CategoryTheory.FusionAlgebra

namespace CategoryTheory.RibbonCategory

variable (D : Type u) [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] [Preadditive D] [Linear ℂ D]
  [IsAbsolutelySimple ℂ (𝟙_ D)]

/-- Whenever an operator with the values of Figure 15 exists, `s̃_A[X] = ∑_π s̃_{X,X_π} [X_π]`
with `s̃_{X,Y} = tr(c_{Y,X*} c_{X*,Y})`, unnormalised (no `D⁻¹`). -/
theorem sTildeOperator_tmul_cls
    (hs : ∃ s : Module.End ℂ (FusionAlgebra D), ∀ V : D,
      s ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = ∑ᶠ j : SimpleClass D,
        qtrace ((β_ Vᘁ j.1.out).hom ≫ (β_ j.1.out Vᘁ).hom) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D)) (V : D) :
    sTildeOperator D ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = ∑ᶠ j : SimpleClass D,
      qtrace ((β_ Vᘁ j.1.out).hom ≫ (β_ j.1.out Vᘁ).hom) •
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D) := by
  obtain ⟨s, hs⟩ := hs
  have key := Classical.epsilon_spec (α := Module.End ℂ (FusionAlgebra D))
    (p := fun s => ∀ V : D, s ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = (1 : ℂ)⁻¹ •
      ∑ᶠ j : SimpleClass D, qtrace ((β_ Vᘁ j.1.out).hom ≫ (β_ j.1.out Vᘁ).hom) •
        ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D))
    ⟨s, fun V => by rw [inv_one, one_smul, hs]⟩ V
  exact key.trans (by rw [inv_one, one_smul])

omit [Preadditive D] [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)] in
variable {D} in
/-- The canonical pivotal structure is natural, `a ≫ p_Y = p_X ≫ a**`. -/
theorem RepASanity.canonicalPivotal_naturality {X Y : D} (a : X ⟶ Y) :
    a ≫ canonicalPivotal Y = canonicalPivotal X ≫ (aᘁ)ᘁ := by
  have ht := BalancedCategory.twist_naturality a
  simp only [canonicalPivotal, Category.assoc, reassoc_of% ht]
  congr 1
  have h1 : ε_ X Xᘁ ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom ≫ (aᘁ)ᘁ =
      (Xᘁ ⊗ X) ◁ (aᘁ)ᘁ ≫ ε_ X Xᘁ ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  have h2 : X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ (β_ X Xᘁ).hom ▷ (Xᘁ)ᘁ ≫
      (Xᘁ ⊗ X) ◁ (aᘁ)ᘁ =
      X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫ (X ◁ aᘁ ≫ (β_ X Xᘁ).hom) ▷ (Yᘁ)ᘁ := by
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, coevaluation_comp_rightAdjointMate (aᘁ : Yᘁ ⟶ Xᘁ),
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      comp_whiskerRight]
  have h3 : (X ◁ aᘁ ≫ (β_ X Xᘁ).hom) ≫ ε_ X Xᘁ = (a ▷ Yᘁ ≫ (β_ Y Yᘁ).hom) ≫ ε_ Y Yᘁ := by
    rw [BraidedCategory.braiding_naturality_right, Category.assoc,
      rightAdjointMate_comp_evaluation, ← BraidedCategory.braiding_naturality_left_assoc,
      Category.assoc]
  have h4 : (ρ_ X).inv ≫ X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫ (a ▷ Yᘁ) ▷ (Yᘁ)ᘁ =
      a ≫ (ρ_ Y).inv ≫ Y ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ Y Yᘁ (Yᘁ)ᘁ).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  symm
  calc _ = (ρ_ X).inv ≫ (X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ (β_ X Xᘁ).hom ▷ (Xᘁ)ᘁ ≫
        (Xᘁ ⊗ X) ◁ (aᘁ)ᘁ) ≫ ε_ X Xᘁ ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
        rw [h1]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫
        ((X ◁ aᘁ ≫ (β_ X Xᘁ).hom) ≫ ε_ X Xᘁ) ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
        rw [h2]; simp only [Category.assoc, comp_whiskerRight]
    _ = ((ρ_ X).inv ≫ X ◁ η_ Yᘁ (Yᘁ)ᘁ ≫ (α_ X Yᘁ (Yᘁ)ᘁ).inv ≫ (a ▷ Yᘁ) ▷ (Yᘁ)ᘁ) ≫
        (β_ Y Yᘁ).hom ▷ (Yᘁ)ᘁ ≫ ε_ Y Yᘁ ▷ (Yᘁ)ᘁ ≫ (λ_ (Yᘁ)ᘁ).hom := by
        rw [h3]; simp only [Category.assoc, comp_whiskerRight]
    _ = _ := by rw [h4]; simp only [Category.assoc]

variable {D} in
/-- The quantum trace is cyclic, `tr(a ≫ b) = tr(b ≫ a)`. -/
theorem RepASanity.qtrace_comm {X Y : D} (a : X ⟶ Y) (b : Y ⟶ X) :
    qtrace (a ≫ b) = qtrace (b ≫ a) := by
  simp only [qtrace]
  congr 1
  calc η_ X Xᘁ ≫ ((a ≫ b) ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ
      = (η_ X Xᘁ ≫ a ▷ Xᘁ) ≫ (b ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        simp only [Category.assoc, comp_whiskerRight]
    _ = η_ Y Yᘁ ≫ (Y ◁ aᘁ ≫ (b ≫ canonicalPivotal X) ▷ Xᘁ) ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        rw [← coevaluation_comp_rightAdjointMate a]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ (b ≫ canonicalPivotal X) ▷ Yᘁ ≫ ((Xᘁ)ᘁ ◁ aᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ) := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = η_ Y Yᘁ ≫ ((b ≫ a) ≫ canonicalPivotal Y) ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ := by
        rw [← rightAdjointMate_comp_evaluation (aᘁ : Yᘁ ⟶ Xᘁ), ← comp_whiskerRight_assoc,
          Category.assoc, ← CategoryTheory.RibbonCategory.RepASanity.canonicalPivotal_naturality,
          Category.assoc]

variable {D} in
/-- `tr(𝟙_X) = d_Y` for `X ≅ Y`. -/
theorem RepASanity.qtrace_id_of_iso {X Y : D} (e : X ≅ Y) : qtrace (𝟙 X) = qdim ℂ Y := by
  rw [← e.hom_inv_id, CategoryTheory.RibbonCategory.RepASanity.qtrace_comm, e.inv_hom_id]
  simp only [qtrace, Category.id_comp, qdim, dim]

omit [Preadditive D] [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)] [RightRigidCategory D]
  [RibbonCategory D] in
variable {D} in
/-- The double braiding with an object isomorphic to the unit is trivial. -/
theorem RepASanity.monodromy_of_iso_unit {U : D} (e : U ≅ 𝟙_ D) (Y : D) :
    ((β_ U Y).hom ≫ (β_ Y U).hom) = 𝟙 _ := by
  rw [← cancel_mono (e.hom ▷ Y), Category.assoc,
    ← BraidedCategory.braiding_naturality_right, ← BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
    Category.id_comp]

/-- The unit row `s̃_{𝟙,X} = d_X`: whenever an operator with the values of Figure 15 exists,
`s̃_A[𝟙] = ∑_π d_{X_π} [X_π]` (unnormalised, no `D⁻¹`). -/
theorem sTildeOperator_tmul_cls_unit
    (hs : ∃ s : Module.End ℂ (FusionAlgebra D), ∀ V : D,
      s ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = ∑ᶠ j : SimpleClass D,
        qtrace ((β_ Vᘁ j.1.out).hom ≫ (β_ j.1.out Vᘁ).hom) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D)) :
    sTildeOperator D ((1 : ℂ) ⊗ₜ GrothendieckRing.cls (𝟙_ D)) = ∑ᶠ j : SimpleClass D,
      qdim ℂ j.1.out • ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D) := by
  have h : ∀ V X : D, (V ≅ 𝟙_ D) → qtrace ((β_ Vᘁ X).hom ≫ (β_ X Vᘁ).hom) = qdim ℂ X :=
    fun V X f => by
      let e : Vᘁ ≅ 𝟙_ D :=
        rightDualIso (inferInstance : ExactPairing V Vᘁ) (exactPairingCongrLeft f)
      rw [CategoryTheory.RibbonCategory.RepASanity.monodromy_of_iso_unit e,
        CategoryTheory.RibbonCategory.RepASanity.qtrace_id_of_iso (whiskerRightIso e X ≪≫ λ_ X)]
  exact (sTildeOperator_tmul_cls D hs (𝟙_ D)).trans <| finsum_congr fun j =>
    congrArg (· • ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D))
      (h (𝟙_ D) j.1.out (Iso.refl _))

omit [Preadditive D] [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)] in
/-- The twist of the unit is trivial, `θ_𝟙 = 𝟙`. -/
theorem RepASanity.twist_tensorUnit : (BalancedCategory.twist (𝟙_ D)).hom = 𝟙 _ := by
  have key : (BalancedCategory.twist (𝟙_ D)).hom ≫ (BalancedCategory.twist (𝟙_ D)).hom =
      (BalancedCategory.twist (𝟙_ D)).hom := by
    have h1 := BalancedCategory.twist_naturality (λ_ (𝟙_ D)).hom
    rw [BalancedCategory.twist_tensor, braiding_tensorUnit_left] at h1
    simp only [MonoidalCategory.tensorHom_def, id_whiskerLeft, whiskerRight_id, unitors_equal,
      unitors_inv_equal, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left] at h1
    exact h1.symm
  rw [← cancel_epi (BalancedCategory.twist (𝟙_ D)).hom, Category.comp_id]
  exact key

omit [Preadditive D] [Linear ℂ D] [IsAbsolutelySimple ℂ (𝟙_ D)] [RightRigidCategory D]
  [RibbonCategory D] in
/-- The loop of `dim 𝟙` with trivial twist is the identity, for any duals `Y` of `𝟙` and `Z`
of `Y`. -/
theorem RepASanity.dim_tensorUnit_aux {Y Z : D} (P₁ : ExactPairing (𝟙_ D) Y)
    (P₂ : ExactPairing Y Z) :
    η_ (𝟙_ D) Y ≫ ((ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ η_ Y Z ≫ (α_ (𝟙_ D) Y Z).inv ≫
      (β_ (𝟙_ D) Y).hom ▷ Z ≫ ε_ (𝟙_ D) Y ▷ Z ≫ (λ_ Z).hom) ▷ Y ≫ ε_ Y Z = 𝟙 _ := by
  have hp : (ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ η_ Y Z ≫ (α_ (𝟙_ D) Y Z).inv ≫
      (β_ (𝟙_ D) Y).hom ▷ Z ≫ ε_ (𝟙_ D) Y ▷ Z ≫ (λ_ Z).hom =
      η_ Y Z ≫ ((ρ_ Y).inv ≫ ε_ (𝟙_ D) Y) ▷ Z ≫ (λ_ Z).hom := by
    rw [braiding_tensorUnit_left]
    monoidal
  rw [hp]
  have s1 : ∀ q : 𝟙_ D ⟶ Z, η_ (𝟙_ D) Y ≫ q ▷ Y ≫ ε_ Y Z =
      q ≫ (ρ_ Z).inv ≫ Z ◁ (η_ (𝟙_ D) Y ≫ (λ_ Y).hom) ≫ ε_ Y Z := by
    intro q
    have : η_ (𝟙_ D) Y = (η_ (𝟙_ D) Y ≫ (λ_ Y).hom) ≫ (λ_ Y).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    conv_lhs => rw [this, Category.assoc, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
  rw [s1]
  have s2 : ∀ w : Z ⟶ 𝟙_ D, (η_ Y Z ≫ ((ρ_ Y).inv ≫ ε_ (𝟙_ D) Y) ▷ Z ≫ (λ_ Z).hom) ≫ w =
      η_ Y Z ≫ Y ◁ w ≫ (ρ_ Y).hom ≫ (ρ_ Y).inv ≫ ε_ (𝟙_ D) Y := by
    intro w
    simp only [Category.assoc]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
      rightUnitor_naturality]
  rw [s2]
  have s3 : ∀ u : 𝟙_ D ⟶ Y, η_ Y Z ≫ Y ◁ ((ρ_ Z).inv ≫ Z ◁ u ≫ ε_ Y Z) = u ≫ (ρ_ Y).inv := by
    intro u
    have h1 : η_ Y Z ≫ Y ◁ (ρ_ Z).inv ≫ Y ◁ Z ◁ u =
        (λ_ (𝟙_ D)).inv ≫ η_ Y Z ▷ 𝟙_ D ≫ (Y ⊗ Z) ◁ u ≫ (α_ Y Z Y).hom := by
      monoidal
    have h2 : (λ_ (𝟙_ D)).inv ≫ η_ Y Z ▷ 𝟙_ D ≫ (Y ⊗ Z) ◁ u =
        u ≫ (λ_ Y).inv ≫ η_ Y Z ▷ Y := by
      rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc (Y ◁ (ρ_ Z).inv), ← Category.assoc (η_ Y Z), h1]
    simp only [Category.assoc]
    rw [reassoc_of% h2]
    simp only [ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (η_ Y Z), s3]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have s4 : η_ (𝟙_ D) Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ ε_ (𝟙_ D) Y =
      (λ_ (𝟙_ D)).inv ≫ (η_ (𝟙_ D) Y ▷ 𝟙_ D ≫ (α_ _ _ _).hom ≫ 𝟙_ D ◁ ε_ (𝟙_ D) Y) ≫
        (λ_ (𝟙_ D)).hom := by
    monoidal
  rw [s4, ExactPairing.evaluation_coevaluation]
  monoidal

/-- `d_𝟙 = 1`. -/
theorem RepASanity.qdim_tensorUnit : qdim ℂ (𝟙_ D) = 1 := by
  have hd : dim (𝟙_ D) = 𝟙 _ := by
    simp only [dim, canonicalPivotal, CategoryTheory.RibbonCategory.RepASanity.twist_tensorUnit,
      Category.id_comp]
    exact CategoryTheory.RibbonCategory.RepASanity.dim_tensorUnit_aux D _ _
  have : Nontrivial (End (𝟙_ D)) := ⟨⟨𝟙 _, 0, id_nonzero _⟩⟩
  rw [qdim, hd]
  apply (algebraMap ℂ (End (𝟙_ D))).injective
  rw [map_one]
  unfold IsAbsolutelySimple.scalar
  exact Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (𝟙 (𝟙_ D)))

/-- Degenerate case: if `𝟙` is the only simple class, then whenever an operator with the values
of Figure 15 exists, `s̃_A[𝟙] = [𝟙]` (the single entry is `s̃_{𝟙,𝟙} = d_𝟙 = 1`). -/
theorem sTildeOperator_tmul_cls_unit_of_subsingleton [Subsingleton (SimpleClass D)]
    (hs : ∃ s : Module.End ℂ (FusionAlgebra D), ∀ V : D,
      s ((1 : ℂ) ⊗ₜ GrothendieckRing.cls V) = ∑ᶠ j : SimpleClass D,
        qtrace ((β_ Vᘁ j.1.out).hom ≫ (β_ j.1.out Vᘁ).hom) •
          ((1 : ℂ) ⊗ₜ GrothendieckRing.cls j.1.out : FusionAlgebra D)) :
    sTildeOperator D ((1 : ℂ) ⊗ₜ GrothendieckRing.cls (𝟙_ D)) =
      ((1 : ℂ) ⊗ₜ GrothendieckRing.cls (𝟙_ D) : FusionAlgebra D) := by
  have e : (_root_.Quotient.mk (isIsomorphicSetoid D) (𝟙_ D)).out ≅ 𝟙_ D :=
    (_root_.Quotient.mk_out (s := isIsomorphicSetoid D) (𝟙_ D)).some
  let i : SimpleClass D := ⟨_root_.Quotient.mk _ (𝟙_ D), Simple.of_iso e⟩
  have : Unique (SimpleClass D) := uniqueOfSubsingleton i
  have e' : (default : SimpleClass D).1.out ≅ 𝟙_ D := Subsingleton.elim i default ▸ e
  rw [sTildeOperator_tmul_cls_unit D hs, finsum_unique,
    (CategoryTheory.RibbonCategory.RepASanity.qtrace_id_of_iso (Iso.refl _)).symm.trans
      (CategoryTheory.RibbonCategory.RepASanity.qtrace_id_of_iso e'),
    CategoryTheory.RibbonCategory.RepASanity.qdim_tensorUnit, one_smul]
  unfold GrothendieckRing.cls
  rw [congr_toSkeleton_of_iso e']

end CategoryTheory.RibbonCategory

namespace AbstractLabeledGraph

/-- In `T_2` the vertex away from the loop is an end vertex. -/
theorem isEndVertex_tadpole_two_one : IsEndVertex (tadpole 2) (1 : Fin 2) := by
  refine ⟨⟨(0 : Fin 2), by decide, fun w hw => ?_⟩, by decide⟩
  revert w hw
  decide

/-- The loop vertex of `T_2` is not an end vertex, although it has exactly one other neighbour. -/
theorem not_isEndVertex_tadpole_two_zero : ¬ IsEndVertex (tadpole 2) (0 : Fin 2) :=
  fun h => h.2 ((0 : Fin 2), true) (by decide) (by decide)

/-- The middle vertex of `T_3` (two other neighbours) is not an end vertex. -/
theorem not_isEndVertex_tadpole_three_one : ¬ IsEndVertex (tadpole 3) (1 : Fin 3) :=
  fun ⟨⟨_, _, hu⟩, _⟩ =>
    absurd ((hu (0 : Fin 3) (by decide)).trans (hu (2 : Fin 3) (by decide)).symm) (by decide)

/-- `T_n` (`n ≥ 1`) carries a loop at the vertex `0`. -/
theorem tadpole_loop (n : ℕ) (hn : 0 < n) :
    ∃ e, (tadpole n).tail e = ⟨0, hn⟩ ∧ (tadpole n).head e = ⟨0, hn⟩ :=
  ⟨(⟨0, hn⟩, true), rfl, rfl⟩

/-- Degenerate case: `T_0` is the empty diagram, with no vertices. -/
theorem isEmpty_tadpole_zero : IsEmpty (tadpole 0).V :=
  inferInstanceAs (IsEmpty (Fin 0))

end AbstractLabeledGraph

namespace CartanMatrix

/-- The Coxeter number of `T_1` is `3`: its Cartan matrix is `2 - 2 cos(π/3)`, i.e. its
adjacency eigenvalue is `2 cos(π/h)` with `h = 3`. -/
theorem T_one_eq_coxeter :
    (T 1).map (Int.cast : ℤ → ℝ) =
      (2 - 2 * Real.cos (Real.pi / 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Real.cos_pi_div_three]
  ext i j
  fin_cases i; fin_cases j
  norm_num [T, A]

/-- `T_2` has Cartan matrix `[[1, -1], [-1, 2]]`: only the loop vertex has diagonal entry `1`. -/
theorem T_two : T 2 = !![1, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [T, A, Fin.val_eq_zero_iff, Fin.isValue, Int.reduceNeg, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, and_self, and_false, and_true,
      ↓reduceIte, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Nat.mod_succ, Nat.reduceAdd,
      OfNat.ofNat_ne_zero, or_false, or_true, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Degenerate case: the Cartan matrix of the empty diagram `T_0` is the empty `0 × 0` matrix. -/
theorem T_zero : T 0 = !![] :=
  Matrix.ext fun i => i.elim0

end CartanMatrix
