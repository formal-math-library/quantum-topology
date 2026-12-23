import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

namespace AugmentedAlgebrasOffOperads

variable {C : SSet.{u}}

lemma mem_fullSubcomplex_zero {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S x := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  simpa using h

lemma mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {v : X _⦋0⦌} (h : R v) :
    v ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  refine (le_sSup (show Subcomplex.ofSimplex v ∈
    Set.ofPred (fun A : X.Subcomplex => ∀ s ∈ A.obj (op ⦋0⦌), R s) from fun s hs => ?_) : _ ≤ _) _
    (Subcomplex.mem_ofSimplex_obj v)
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rwa [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]

theorem stdSimplex_δ_one_comp_const_zero :
    SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
      SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id, CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext i : 3
  fin_cases i; rfl

def hornTwoZeroOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    stdSimplex_δ_one_comp_const_zero

theorem not_exists_fill_hornTwoZeroOne :
    ¬ ∃ σ : Δ[2] ⟶ (Δ[1] : SSet.{u}), hornTwoZeroOne = Λ[2, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.map_surjective σ
  have h₁ := horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  have h₂ := horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  rw [← hornTwoZeroOne, hσ, horn.ι_ι_assoc, CosimplicialObject.δ] at h₁ h₂
  erw [← Functor.map_comp] at h₁ h₂
  rw [← SSet.stdSimplex.map_id] at h₁
  have e₁ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₁)
  have e₂ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₂)
  have hm := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp at e₁ e₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at e₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

theorem not_isCocartesianEdge_fst_diagonal :
    ¬ IsCocartesianEdge (fst (Δ[1] : SSet.{u}) Δ[1])
      (yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]))) := by
  intro hc
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) =
      SSet.stdSimplex.δ 1 ≫
        lift (𝟙 Δ[1]) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
    rw [comp_lift, comp_lift, stdSimplex_δ_one_comp_const_zero]
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _)
      (SSet.stdSimplex.map (SimplexCategory.σ 1)) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, lift_fst, CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, lift_fst, CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]) sq
  refine not_exists_fill_hornTwoZeroOne ⟨l ≫ snd _ _, ?_⟩
  rw [← Category.assoc, hl]
  apply horn₂₀.isPushout.hom_ext
  · rw [horn₂₀.isPushout.inl_desc_assoc, hornTwoZeroOne, horn₂₀.isPushout.inl_desc, lift_snd]
  · rw [horn₂₀.isPushout.inr_desc_assoc, hornTwoZeroOne, horn₂₀.isPushout.inr_desc, lift_snd]

def vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

lemma toHom_vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

def zeroOverDeltaOne : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} := const (finStarVertex 0)

lemma isCocartesianEdge_diagonal {e : (Δ[1] : SSet.{u}) _⦋1⦌}
    (he : IsCocartesianEdge zeroOverDeltaOne.{u} e) :
    IsCocartesianEdge (fst (Δ[1] : SSet.{u}) Δ[1] ≫ zeroOverDeltaOne)
      ((lift (𝟙 Δ[1]) (𝟙 Δ[1])).app _ e) := by
  intro n σ τ hσ sq
  have hσ₁ := congrArg Prod.fst hσ
  have hσ₂ := congrArg Prod.snd hσ
  have w₁ : (σ ≫ fst _ _) ≫ zeroOverDeltaOne = Λ[n + 2, 0].ι ≫ τ := by
    rw [Category.assoc, sq.w]
  have w₂ : (σ ≫ snd _ _) ≫ zeroOverDeltaOne = Λ[n + 2, 0].ι ≫ τ := by
    rw [← w₁, zeroOverDeltaOne, comp_const, comp_const]
  obtain ⟨⟨l₁, hl₁, hr₁⟩⟩ := he n (σ ≫ fst _ _) τ hσ₁ ⟨w₁⟩
  obtain ⟨⟨l₂, hl₂, -⟩⟩ := he n (σ ≫ snd _ _) τ hσ₂ ⟨w₂⟩
  exact ⟨⟨{ l := lift l₁ l₂
            fac_left := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, lift_fst, hl₁]
              · rw [Category.assoc, lift_snd, hl₂]
            fac_right := by rw [lift_fst_assoc, hr₁] }⟩⟩

def diagonalAlgebra :
    (algebraObjects (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (lift (𝟙 Δ[1]) (𝟙 Δ[1])) (lift_fst _ _), mem_largestWith_zero fun e he => by
    rw [toHom_vertexOfHom]
    refine ⟨?_, isCocartesianEdge_diagonal he.2⟩
    rw [← NatTrans.comp_app_apply, lift_fst_assoc, Category.id_comp]
    exact he.1⟩

theorem not_isTrivialAlgebra_diagonalAlgebra :
    ¬ IsTrivialAlgebra (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne
      (relativeFunctorSpace.toHom diagonalAlgebra.1) := by
  intro h
  have hc := h (yonedaEquiv (𝟙 Δ[1])) (by rw [zeroOverDeltaOne, const_app]; rfl)
  rw [diagonalAlgebra, toHom_vertexOfHom, ← yonedaEquiv_comp, Category.id_comp] at hc
  exact not_isCocartesianEdge_fst_diagonal hc

theorem exists_not_mem_augmentedAlgebras :
    ∃ f : ((ihom Δ[1]).obj (algebraObjects (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne :
        SSet.{u})) _⦋0⦌, (evalArrow _ 1).app _ f = diagonalAlgebra ∧
      f ∉ (augmentedAlgebras (fst (Δ[1] : SSet.{u}) Δ[1]) zeroOverDeltaOne).obj (op ⦋0⦌) := by
  have hw : ∀ {Y : SSet.{u}} (c : Δ[0] ⟶ Y), lift (const (stdSimplex.obj₀Equiv.symm 1)) c =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ ((Δ[1] : SSet.{u}) ◁ c) := fun c => by
    rw [lift_whiskerLeft, Category.id_comp]
  have hev : (evalArrow _ 1).app _
      (yonedaEquiv (curry (snd Δ[1] Δ[0] ≫ yonedaEquiv.symm diagonalAlgebra))) =
      diagonalAlgebra := by
    rw [← yonedaEquiv_comp, evalArrow, ← Category.assoc, comp_lift, Category.comp_id, comp_const,
      hw, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd_assoc,
      Category.id_comp,
      Equiv.apply_symm_apply]
  refine ⟨_, hev, fun hf => ?_⟩
  rw [augmentedAlgebras, mem_fullSubcomplex_zero, hev] at hf
  exact not_isTrivialAlgebra_diagonalAlgebra hf

theorem boundary_one_apply {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
  have hs := s.2
  change ¬ Function.Surjective (stdSimplex.asOrderHom s.1) at hs
  simp only [Function.Surjective, not_forall, not_exists] at hs
  obtain ⟨j, hj⟩ := hs
  have h1 := hj i
  have h2 := hj 0
  have := (stdSimplex.asOrderHom s.1 i).isLt
  have := (stdSimplex.asOrderHom s.1 0).isLt
  have := j.isLt
  rw [Fin.ext_iff] at h1 h2
  exact Fin.ext (by omega)

def boundaryOneSwap : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun s => stdSimplex.const 1 (Fin.rev (stdSimplex.asOrderHom s.1 0)) m
  naturality m m' φ := by
    ext s
    apply stdSimplex.objEquiv.injective
    ext i
    change (Fin.rev (stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map φ s).1 0) : ℕ) =
      (Fin.rev (stdSimplex.asOrderHom s.1 0) : ℕ)
    rw [← boundary_one_apply s (φ.unop.toOrderHom 0)]
    rfl

theorem not_exists_extension_boundaryOneSwap :
    ¬ ∃ ω : Δ[1] ⟶ (Δ[1] : SSet.{u}), ∂Δ[1].ι ≫ ω = boundaryOneSwap := by
  rintro ⟨ω, hω⟩
  obtain ⟨g, rfl⟩ := stdSimplex.map_surjective ω
  have e0 := congrArg (fun f => stdSimplex.obj₀Equiv (f.app _
    (⟨stdSimplex.obj₀Equiv.symm 0, by simp [boundary_obj_eq_univ]⟩ :
      (∂Δ[1] : SSet.{u}) _⦋0⦌))) hω
  have e1 := congrArg (fun f => stdSimplex.obj₀Equiv (f.app _
    (⟨stdSimplex.obj₀Equiv.symm 1, by simp [boundary_obj_eq_univ]⟩ :
      (∂Δ[1] : SSet.{u}) _⦋0⦌))) hω
  change g.toOrderHom 0 = 1 at e0
  change g.toOrderHom 1 = 0 at e1
  have hm := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e0, e1] at hm
  exact absurd hm (by decide)

theorem not_isInfinityOperad_zeroOverDeltaOne : ¬ IsInfinityOperad zeroOverDeltaOne.{u} := by
  rintro ⟨-, -, h₂, -⟩
  have hl := h₂ 0 (stdSimplex.obj₀Equiv.symm 0) Fin.elim0
    (by rw [zeroOverDeltaOne, const_app]; rfl) (fun i => i.elim0)
  obtain ⟨ω, hω, -⟩ := hl 0 boundaryOneSwap (fun i => i.elim0) (const (finStarVertex 0))
    (fun i => i.elim0)
    (fun v hv => by
      obtain ⟨w, hw⟩ := v
      change w = _ at hv
      subst hv
      rfl)
    (fun i => i.elim0) (fun i => i.elim0)
    (by rw [zeroOverDeltaOne, comp_const, comp_const])
    (fun i => i.elim0) (fun i => i.elim0)
  exact not_exists_extension_boundaryOneSwap ⟨ω, hω⟩

end AugmentedAlgebrasOffOperads

end SSet
