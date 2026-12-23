import Canon.CategoryTheory.Triangulated.SpectralObject

universe w v u v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite Pretriangulated CochainComplex

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace CochainComplex.Filtered.SpectralObjectSanity

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The first term `ω₁` of the spectral object of `(K, F)` is the functor of quotients
`F^i/F^j` of `(K, F)` viewed in `DFA`. -/
theorem spectralObject_ω₁_eq (X : Filtered C) :
    (spectralObject X).ω₁ =
      (FilteredDerivedCategory.subquotientFunctor C).obj ((Filtered.quasiIso C).Q.obj X) :=
  rfl

/-- `F^i/F^{+∞} ≅ F^i` in `DA`: the filtration is finite, so `F^{+∞} = 0`. -/
theorem spectralObject_ω₁_top (X : Filtered C) (i : ℤ∞) :
    Nonempty ((spectralObject X).ω₁.obj (ComposableArrows.mk₁ (homOfLE (le_top : i ≤ ⊤)).op) ≅
      DerivedCategory.Q.obj (X.obj.obj (op i))) := by
  let φ := X.obj.map (homOfLE (le_top : i ≤ ⊤)).op
  have hT := DerivedCategory.Qh.map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  have h0 : IsZero (X.obj.obj (op ⊤)) := by
    obtain ⟨-, -, b, -, hb⟩ := X.2
    exact hb _ le_top
  have hz : IsZero ((DerivedCategory.Qh.mapTriangle.obj (mappingCone.triangleh φ)).obj₁) :=
    Functor.map_isZero DerivedCategory.Qh
      (Functor.map_isZero (HomotopyCategory.quotient C (ComplexShape.up ℤ)) h0)
  have := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hz
  exact ⟨(asIso (DerivedCategory.Qh.mapTriangle.obj (mappingCone.triangleh φ)).mor₂).symm ≪≫
    (DerivedCategory.quotientCompQhIso C).app (X.obj.obj (op i))⟩

/-- The descended `F^i/F^j` of `(K, F)` is the quotient complex `F^i K / F^j K` in `DA`. -/
theorem subquotientFunctor_obj_iso (X : Filtered C) {i j : ℤ∞} (h : i ≤ j) :
    Nonempty ((((FilteredDerivedCategory.subquotientFunctor C).obj
      ((Filtered.quasiIso C).Q.obj X)).obj (ComposableArrows.mk₁ (homOfLE h).op)) ≅
        DerivedCategory.Q.obj ((CochainComplex.subquotient h).obj X.obj)) := by
  rw [← spectralObject_ω₁_eq]
  let S : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk (X.obj.map (homOfLE h).op) (cokernel.π _) (cokernel.condition _)
  have hS : S.ShortExact := by
    have := X.2.1 h
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance
  exact ⟨(DerivedCategory.quotientCompQhIso C).app (mappingCone (X.obj.map (homOfLE h).op)) ≪≫
    (Triangle.π₃.mapIso (DerivedCategory.triangleOfSESIso hS)).symm⟩

/-- Degenerate case: `F^i/F^i = 0`. -/
theorem subquotientFunctor_obj_id_isZero (X : Filtered C) (i : ℤ∞) :
    IsZero (((FilteredDerivedCategory.subquotientFunctor C).obj
      ((Filtered.quasiIso C).Q.obj X)).obj (ComposableArrows.mk₁ (𝟙 (op i)))) := by
  rw [← spectralObject_ω₁_eq]
  let φ := X.obj.map (𝟙 (op i))
  have hT := DerivedCategory.Qh.map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  have : IsIso φ := by
    change IsIso (X.obj.map (𝟙 (op i)))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).2 (by
    change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map φ))
    infer_instance)

variable (C) in
/-- The spectral object functor on `DFA`, evaluated at the class `Q X` of a filtered complex, is
the spectral object of `X`. -/
theorem spectralObjectFunctor_obj_Q (X : Filtered C) :
    (FilteredDerivedCategory.spectralObjectFunctor C).obj ((Filtered.quasiIso C).Q.obj X) =
      spectralObject X :=
  rfl

variable (C) in
/-- The first term `ω₁` of the spectral object functor on `DFA` is `subquotientFunctor`, on
objects and on morphisms. -/
theorem spectralObjectFunctor_ω₁ :
    (∀ K, ((FilteredDerivedCategory.spectralObjectFunctor C).obj K).ω₁ =
      (FilteredDerivedCategory.subquotientFunctor C).obj K) ∧
      ∀ {K L : FilteredDerivedCategory C} (φ : K ⟶ L),
        ((FilteredDerivedCategory.spectralObjectFunctor C).map φ).hom =
          (FilteredDerivedCategory.subquotientFunctor C).map φ := by
  let ω₁F : Triangulated.SpectralObject (DerivedCategory C) ℤ∞ᵒᵖ ⥤
      ComposableArrows ℤ∞ᵒᵖ 1 ⥤ DerivedCategory C :=
    { obj E := E.ω₁
      map α := Triangulated.SpectralObject.Hom.hom α }
  have h : FilteredDerivedCategory.spectralObjectFunctor C ⋙ ω₁F =
      FilteredDerivedCategory.subquotientFunctor C := by
    refine Localization.Construction.uniq _ _ ?_
    have h₁ : (Filtered.quasiIso C).Q ⋙ FilteredDerivedCategory.spectralObjectFunctor C =
        Filtered.spectralObjectFunctor C := Localization.Construction.fac _ _
    have h₂ : (Filtered.quasiIso C).Q ⋙ FilteredDerivedCategory.subquotientFunctor C =
        (IsFiniteFiltration C).ι ⋙ Functor.whiskeringRight _ _ _ ⋙
          (Functor.whiskeringRight _ _ _).obj (HomotopyCategory.composableArrowsFunctor C ⋙
            HomotopyCategory.quotient C _ ⋙ DerivedCategory.Qh) :=
      Localization.Construction.fac _ _
    rw [← Functor.assoc, h₁, h₂]
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun X Y f ↦ heq_of_eq ?_)
    exact NatTrans.ext (funext fun _ ↦ DerivedCategory.Qh.congr_map
      ((HomotopyCategory.spectralObjectMappingCone C).ω₁.congr_map
        (ComposableArrows.hom_ext₁ rfl rfl)))
  exact ⟨fun _ ↦ rfl, fun φ ↦ eq_of_heq (Functor.hcongr_hom h φ)⟩

end CochainComplex.Filtered.SpectralObjectSanity

namespace CategoryTheory.Triangulated.SpectralObjectSanity

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (e : D ≌ D') [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.IsTriangulated]

/-- `c₋ = e.inverse` is t-exact from `(D', t')` to `(D, t'.transport e)`: `c₋ Y ≤ n` iff `Y ≤ n`. -/
theorem transport_le_inverse_iff (t' : TStructure D') (n : ℤ) (Y : D') :
    (t'.transport e).le n (e.inverse.obj Y) ↔ t'.le n Y :=
  ⟨fun h ↦ (t'.le n).prop_of_iso (e.counitIso.app Y) h,
    fun h ↦ (t'.le n).prop_of_iso (e.counitIso.app Y).symm h⟩

/-- The transport of a non-degenerate t-structure is non-degenerate. -/
theorem transport_isNonDegenerate (t' : TStructure D') [t'.IsNonDegenerate] :
    (t'.transport e).IsNonDegenerate :=
  ⟨fun X hX ↦ IsZero.of_iso (Functor.map_isZero e.inverse
      (TStructure.IsNonDegenerate.isZero_of_forall_le (t := t') (e.functor.obj X) hX))
      (e.unitIso.app X),
    fun X hX ↦ IsZero.of_iso (Functor.map_isZero e.inverse
      (TStructure.IsNonDegenerate.isZero_of_forall_ge (t := t') (e.functor.obj X) hX))
      (e.unitIso.app X)⟩

/-- The second t-structure of `D sec` is `t₋` seen through `c₋`: `c₋ Y ≤ n` iff `Y ≤ n` for `t₋`. -/
theorem pairOfEquivalence_snd_le_iff (tPlus : TStructure D) (tMinus : TStructure D') (n : ℤ)
    (Y : D') :
    (TStructure.pairOfEquivalence e tPlus tMinus).2.le n (e.inverse.obj Y) ↔ tMinus.le n Y :=
  transport_le_inverse_iff e tMinus n Y

/-- The first t-structure of `D sec` is that of `D sec+`: its core is `sec+`. -/
theorem pairOfEquivalence_fst_heart_iff (tPlus : TStructure D) (tMinus : TStructure D')
    (X : D) : (TStructure.pairOfEquivalence e tPlus tMinus).1.heart X ↔ tPlus.heart X :=
  Iff.rfl

/-- Degenerate case: `D sec+ = D sec-` through the identity, with `t₊ = t₋ = t`, carries the pair
`(t, t)`; in particular transport along the identity changes nothing. -/
theorem pairOfEquivalence_refl (t : TStructure D) :
    TStructure.pairOfEquivalence (Equivalence.refl (C := D)) t t = (t, t) :=
  rfl

variable (P : ObjectProperty D) [P.IsTriangulated] (t₁ t₂ : TStructure D)

/-- The core `Mtot` of `Dtot` is the intersection of the two cores: an object of `P` lies in the
heart of the common t-structure iff it lies in both `t₁.heart` and `t₂.heart`. -/
theorem commonTStructure_heart_iff (h : P.HasCommonInducedTStructure t₁ t₂)
    (X : P.FullSubcategory) :
    (P.commonTStructure t₁ t₂ h).heart X ↔ t₁.heart X.obj ∧ t₂.heart X.obj := by
  have h₁ := h.le_iff 0 X.obj X.property
  have h₂ := h.ge_iff 0 X.obj X.property
  show (t₁.le 0 X.obj ∧ t₁.ge 0 X.obj) ↔
    (t₁.le 0 X.obj ∧ t₁.ge 0 X.obj) ∧ (t₂.le 0 X.obj ∧ t₂.ge 0 X.obj)
  exact ⟨fun hX ↦ ⟨hX, h₁.1 hX.1, h₂.1 hX.2⟩, fun hX ↦ hX.1⟩

/-- `H₊ = H₋` on `Dtot`: the second t-structure `t₂` also induces a t-structure on `P`, and it
is the t-structure of `Dtot`. -/
theorem commonTStructure_eq_tStructure_snd (h : P.HasCommonInducedTStructure t₁ t₂) :
    ∃ h₂ : P.HasInducedTStructure t₂,
      (letI := h₂; P.tStructure t₂) = P.commonTStructure t₁ t₂ h := by
  have h₂ : P.HasInducedTStructure t₂ := ⟨fun A hA ↦ by
    obtain ⟨X, Y, hX, hY, f, g, k, hT, ⟨X', hX', ⟨eX⟩⟩, ⟨Y', hY', ⟨eY⟩⟩⟩ :=
      h.hasInduced.exists_triangle_zero_one A hA
    refine ⟨X, Y, ⟨?_⟩, ⟨?_⟩, f, g, k, hT, ⟨X', hX', ⟨eX⟩⟩, ⟨Y', hY', ⟨eY⟩⟩⟩
    · exact (t₂.le 0).prop_of_iso eX.symm
        ((h.le_iff 0 X' hX').1 ((t₁.le 0).prop_of_iso eX hX.le))
    · exact (t₂.ge 1).prop_of_iso eY.symm
        ((h.ge_iff 1 Y' hY').1 ((t₁.ge 1).prop_of_iso eY hY.ge))⟩
  refine ⟨h₂, ?_⟩
  have key : ∀ s s' : TStructure P.FullSubcategory, s.le = s'.le → s.ge = s'.ge → s = s' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  exact key _ _ (funext fun n ↦ funext fun X ↦ propext (h.le_iff n X.obj X.property).symm)
    (funext fun n ↦ funext fun X ↦ propext (h.ge_iff n X.obj X.property).symm)

/-- Exclusion: if `t₁` and `t₂` disagree on an object of `P` (`X ≤ n` for `t₁` but not for `t₂`),
there is no common induced t-structure. -/
theorem not_hasCommonInducedTStructure_of_le_not_le (n : ℤ) (X : D) (hX : P X)
    (h₁ : t₁.le n X) (h₂ : ¬ t₂.le n X) : ¬ P.HasCommonInducedTStructure t₁ t₂ :=
  fun h ↦ h₂ ((h.le_iff n X hX).1 h₁)

/-- Degenerate case `t₁ = t₂ = t`: the condition is exactly that `t` induces a non-degenerate
t-structure on `P`. -/
theorem hasCommonInducedTStructure_self_iff (t : TStructure D) :
    P.HasCommonInducedTStructure t t ↔
      ∃ h : P.HasInducedTStructure t, (letI := h; P.tStructure t).IsNonDegenerate :=
  ⟨fun h ↦ ⟨h.hasInduced, h.isNonDegenerate⟩, fun ⟨hi, hnd⟩ ↦
    { hasInduced := hi
      le_iff := fun _ _ _ ↦ Iff.rfl
      ge_iff := fun _ _ _ ↦ Iff.rfl
      isNonDegenerate := hnd }⟩

end CategoryTheory.Triangulated.SpectralObjectSanity

