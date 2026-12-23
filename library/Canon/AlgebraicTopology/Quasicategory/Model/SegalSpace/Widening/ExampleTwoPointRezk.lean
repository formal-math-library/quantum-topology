import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace

open CategoryTheory Limits Opposite Simplicial

namespace SegalSpaceTwoPointExample

open SSet

theorem app_eq_yonedaEquiv {S : Type} {m : ℕ}
    (σ : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) {k : SimplexCategoryᵒᵖ}
    (y : Δ[m].obj k) : σ.app k y = yonedaEquiv σ := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
  rfl

theorem hom_ext_of_app_eq {S : Type} {m : ℕ}
    {σ τ : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S} {k : SimplexCategoryᵒᵖ}
    (y : Δ[m].obj k) (h : σ.app k y = τ.app k y) : σ = τ :=
  yonedaEquiv.injective (by rw [← app_eq_yonedaEquiv σ y, ← app_eq_yonedaEquiv τ y, h])

theorem kanComplex_constSet (S : Type) :
    KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  let s : S := yonedaEquiv (f j₀ hj₀)
  refine ⟨yonedaEquiv.symm s, fun j hj ↦ ?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, app_eq_yonedaEquiv, Equiv.apply_symm_apply]
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    rcases lt_trichotomy j₀ j with h | h | h
    · have := congrArg yonedaEquiv (hf j₀ j hj₀ hj h)
      rw [yonedaEquiv_comp, yonedaEquiv_comp, app_eq_yonedaEquiv, app_eq_yonedaEquiv] at this
      exact this
    · subst h; rfl
    · have := congrArg yonedaEquiv (hf j j₀ hj hj₀ h)
      rw [yonedaEquiv_comp, yonedaEquiv_comp, app_eq_yonedaEquiv, app_eq_yonedaEquiv] at this
      exact this.symm

theorem exists_eq_of_horn {S : Type} {n : ℕ} {i : Fin (n + 2)}
    (φ : (Λ[n + 1, i] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    ∃ s : S, ∀ k (y : (Λ[n + 1, i] : SSet.{0}).obj k), φ.app k y = s := by
  have := kanComplex_constSet S
  obtain ⟨ψ, hψ⟩ := KanComplex.hornFilling φ
  subst hψ
  exact ⟨yonedaEquiv ψ, fun k y ↦ app_eq_yonedaEquiv ψ _⟩

theorem coherentIso_vertex (v : coherentIso.{0} _⦋0⦌) :
    v = coherentIso.x₀ ∨ v = coherentIso.x₁ := by
  rcases h : v.obj' 0 with ⟨⟨b⟩⟩
  cases b
  · exact Or.inl (ComposableArrows.ext₀ h)
  · exact Or.inr (ComposableArrows.ext₀ h)

theorem exists_eq_of_coherentIso {S : Type}
    (φ : coherentIso.{0} ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    ∃ s : S, ∀ k (y : coherentIso.{0}.obj k), φ.app k y = s := by
  let e : coherentIso.{0} _⦋1⦌ := coherentIso.hom.edge
  have h₀ : coherentIso.{0}.map (SimplexCategory.δ 1).op e = coherentIso.x₀ :=
    ComposableArrows.ext₀ rfl
  have h₁ : coherentIso.{0}.map (SimplexCategory.δ 0).op e = coherentIso.x₁ :=
    ComposableArrows.ext₀ rfl
  have hv : ∀ v : coherentIso.{0} _⦋0⦌, φ.app _ v = φ.app _ e := by
    intro v
    rcases coherentIso_vertex v with rfl | rfl
    · rw [← h₀, NatTrans.naturality_apply]
      rfl
    · rw [← h₁, NatTrans.naturality_apply]
      rfl
  refine ⟨φ.app _ e, fun k y ↦ ?_⟩
  rw [← hv (coherentIso.{0}.map (SimplexCategory.const ⦋0⦌ k.unop 0).op y),
    NatTrans.naturality_apply]
  rfl

abbrev cc (S : Type) : SimplicialObject SSet.{0} :=
  (SimplicialObject.const _).obj ((SimplicialObject.const Type).obj S)

variable {S : Type}

noncomputable def piMap (W : SSet.{0}) [HasWeightedLimit W (cc S)] :
    W ⟶ (Functor.const SimplexCategoryᵒᵖ).obj
      (W.weightedLimObjObj (cc S) ⟶ (SimplicialObject.const Type).obj S) where
  app _ := TypeCat.ofHom fun x ↦ W.weightedLimObjObjπ (cc S) x
  naturality _ _ g := by
    ext x
    exact ((W.weightedLimObjObj_w (cc S) x g).symm.trans (Category.comp_id _))

theorem hom_ext_weightedLim {W : SSet.{0}} [HasWeightedLimit W (cc S)] {m : ℕ}
    {σ τ : Δ[m] ⟶ W.weightedLimObjObj (cc S)} {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k)
    (h : σ.app k y = τ.app k y) : σ = τ :=
  Functor.weightedLimObjObj.hom_ext fun x ↦ hom_ext_of_app_eq y (by
    change (W.weightedLimObjObjπ (cc S) x).app k (σ.app k y) = _
    rw [h]
    rfl)

theorem rlp_J_weightedLim {W B : SSet.{0}} [HasWeightedLimit W (cc S)]
    (f : W.weightedLimObjObj (cc S) ⟶ B)
    (hB : ∀ {m : ℕ} (σ τ : Δ[m] ⟶ B) (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k),
      σ.app k y = τ.app k y → σ = τ) :
    SSet.modelCategoryQuillen.J.rlp f := by
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hc : ∀ {j : SimplexCategoryᵒᵖ} (x : W.obj j), ∃ s : S, ∀ k' y,
      (t ≫ W.weightedLimObjObjπ (cc S) x).app k' y = s := fun x ↦ exists_eq_of_horn (S := S) _
  let y₀ := horn.face k (k.succAbove 0) (Fin.succAbove_ne _ _)
  let σ : Δ[n + 1] ⟶ W.weightedLimObjObj (cc S) :=
    (W.isLimitWeightedLimCone (cc S)).lift (fun _ x ↦ SSet.const (hc x).choose) (by
      intro _ _ x g
      refine (Category.comp_id _).trans ?_
      congr 1
      rw [← (hc x).choose_spec _ y₀, ← (hc (W.map g x)).choose_spec _ y₀]
      exact congrArg (fun p ↦ (t ≫ p).app _ y₀)
        ((Category.comp_id _).symm.trans (W.weightedLimObjObj_w (cc S) x g)))
  have hσ : ∀ {j : SimplexCategoryᵒᵖ} (x : W.obj j),
      σ ≫ W.weightedLimObjObjπ (cc S) x = SSet.const (hc x).choose :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have hl : Λ[n + 1, k].ι ≫ σ = t := Functor.weightedLimObjObj.hom_ext fun x ↦ by
    rw [Category.assoc, hσ]
    ext _ y
    exact ((hc x).choose_spec _ y).symm
  refine ⟨⟨{ l := σ, fac_left := hl, fac_right := ?_ }⟩⟩
  refine hB _ _ _ (Λ[n + 1, k].ι.app _ y₀) ?_
  change f.app _ ((Λ[n + 1, k].ι ≫ σ).app _ y₀) = (Λ[n + 1, k].ι ≫ b).app _ y₀
  rw [hl, ← sq.w]
  rfl

theorem isIso_weightedLimFlipObjMap_horn {n : ℕ} {i : Fin (n + 2)} :
    IsIso (Functor.weightedLimFlipObjMap Λ[n + 1, i].ι (cc S)) := by
  obtain ⟨s, hs⟩ := exists_eq_of_horn (piMap (S := S) (Λ[n + 1, i] : SSet.{0}))
  let g : (Λ[n + 1, i] : SSet.{0}).weightedLimObjObj (cc S) ⟶
      (Δ[n + 1] : SSet.{0}).weightedLimObjObj (cc S) :=
    ((Δ[n + 1] : SSet.{0}).isLimitWeightedLimCone (cc S)).lift (fun _ _ ↦ s)
      (fun _ _ _ _ ↦ Category.comp_id _)
  have hg : ∀ {j : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{0}).obj j),
      g ≫ (Δ[n + 1] : SSet.{0}).weightedLimObjObjπ (cc S) x = s :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have hΔ : ∀ {j j' : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{0}).obj j)
      (x' : (Δ[n + 1] : SSet.{0}).obj j'),
      (Δ[n + 1] : SSet.{0}).weightedLimObjObjπ (cc S) x =
        (Δ[n + 1] : SSet.{0}).weightedLimObjObjπ (cc S) x' := fun x x' ↦
    (app_eq_yonedaEquiv (piMap (S := S) Δ[n + 1]) x).trans
      (app_eq_yonedaEquiv (piMap (S := S) Δ[n + 1]) x').symm
  let y₀ := horn.face i (i.succAbove 0) (Fin.succAbove_ne _ _)
  refine ⟨⟨g, Functor.weightedLimObjObj.hom_ext fun x ↦ ?_,
    Functor.weightedLimObjObj.hom_ext fun y ↦ ?_⟩⟩
  · rw [Category.assoc, hg, Category.id_comp, ← hs _ y₀]
    exact (Functor.weightedLimObjObjMap_π _ _ y₀).trans (hΔ _ _)
  · rw [Category.assoc, Functor.weightedLimObjObjMap_π, hg, Category.id_comp]
    exact (hs _ y).symm

theorem isIso_weightedLimFlipObjMap_x₀ :
    IsIso (Functor.weightedLimFlipObjMap (SSet.yonedaEquiv.symm coherentIso.x₀) (cc S)) := by
  obtain ⟨s, hs⟩ := exists_eq_of_coherentIso (piMap (S := S) coherentIso.{0})
  have hs' : ∀ {j : SimplexCategoryᵒᵖ} (x : coherentIso.{0}.obj j),
      coherentIso.{0}.weightedLimObjObjπ (cc S) x = s := fun x ↦ hs _ x
  let t := yonedaEquiv (piMap (S := S) (Δ[0] : SSet.{0}))
  let g : (Δ[0] : SSet.{0}).weightedLimObjObj (cc S) ⟶ coherentIso.{0}.weightedLimObjObj (cc S) :=
    (coherentIso.{0}.isLimitWeightedLimCone (cc S)).lift (fun _ _ ↦ t)
      (fun _ _ _ _ ↦ Category.comp_id _)
  have hg : ∀ {j : SimplexCategoryᵒᵖ} (x : coherentIso.{0}.obj j),
      g ≫ coherentIso.{0}.weightedLimObjObjπ (cc S) x = t :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have hΔ : ∀ {j : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{0}).obj j),
      (Δ[0] : SSet.{0}).weightedLimObjObjπ (cc S) x = t := fun x ↦
    app_eq_yonedaEquiv (piMap (S := S) Δ[0]) x
  refine ⟨⟨g, Functor.weightedLimObjObj.hom_ext fun x ↦ ?_,
    Functor.weightedLimObjObj.hom_ext fun y ↦ ?_⟩⟩
  · rw [Category.assoc, hg, Category.id_comp,
      ← hΔ (yonedaEquiv (𝟙 (Δ[0] : SSet.{0})))]
    refine (Functor.weightedLimObjObjMap_π _ _ _).trans ?_
    exact (hs' _).trans (hs' x).symm
  · rw [Category.assoc, Functor.weightedLimObjObjMap_π, hg, Category.id_comp]
    exact (hΔ y).symm

theorem isRezkObject_cc (S : Type) :
    (cc S).IsRezkObjectFor SSet.modelCategoryQuillen.J.rlp SSet.trivialFibrations := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ _ _ ⟨m⟩
    exact ⟨inferInstance, inferInstance, rlp_J_weightedLim (S := S) _
      fun _ _ _ y h ↦ hom_ext_weightedLim y h⟩
  · rintro _ _ _ ⟨i, -, -⟩
    have := isIso_weightedLimFlipObjMap_horn (S := S) (i := i)
    exact ⟨inferInstance, inferInstance, MorphismProperty.rlp_of_isIso _ _⟩
  · rintro _ _ _ ⟨⟩
    have := isIso_weightedLimFlipObjMap_x₀ (S := S)
    exact ⟨inferInstance, inferInstance, MorphismProperty.rlp_of_isIso _ _⟩

theorem isRezkObject_twoPoint :
    (cc Bool).IsRezkObjectFor SSet.modelCategoryQuillen.J.rlp SSet.trivialFibrations :=
  isRezkObject_cc Bool

theorem isEmpty_boundary_zero (j : SimplexCategoryᵒᵖ) :
    IsEmpty ((SSet.boundary.{0} 0 : SSet.{0}).obj j) :=
  ⟨fun x ↦ by
    have h := x.2
    simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.bot_eq_empty,
      Set.mem_empty_iff_false] at h⟩

theorem not_isIso_matchingMap_zero_twoPoint :
    ¬ IsIso (Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι (cc Bool)) := by
  intro hiso
  let g : Bool → ((Δ[0] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}).weightedLimObjObj (cc Bool)) := fun b ↦
    ((Δ[0] : SSet.{0}).isLimitWeightedLimCone (cc Bool)).lift (fun _ _ ↦ SSet.const b)
      (fun _ _ _ _ ↦ Category.comp_id _)
  have hT : g false ≫ Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι (cc Bool) =
      g true ≫ Functor.weightedLimFlipObjMap (SSet.boundary.{0} 0).ι (cc Bool) :=
    Functor.weightedLimObjObj.hom_ext fun x ↦ (isEmpty_boundary_zero _).elim x
  have e : ∀ b, g b ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ (cc Bool)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = SSet.const b :=
    fun _ ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ _
  have h2 := congrArg (· ≫ (Δ[0] : SSet.{0}).weightedLimObjObjπ (cc Bool)
    (SSet.stdSimplex.obj₀Equiv.symm 0)) ((cancel_mono _).1 hT)
  simp only [e] at h2
  have h3 := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ (cc Bool).obj (op ⦋0⦌) ↦
    φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h2
  change false = true at h3
  exact Bool.false_ne_true h3

end SegalSpaceTwoPointExample
