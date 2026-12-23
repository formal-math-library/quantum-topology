import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.ObjectProperty.Local

universe w w' v u

open CategoryTheory Limits HomotopicalAlgebra

namespace HomotopicalAlgebra.BousfieldSanity

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Degenerate case: the weak equivalences `H` of `C` form a subcategory of weak equivalences
containing `H`.
Catalogue: ht-def-w-acyclic-map. -/
theorem isAcyclicClass_weakEquivalences : IsAcyclicClass (weakEquivalences C) where
  weakEquivalences_le := le_rfl

/-- Degenerate case: the class of all maps is a subcategory of weak equivalences containing `H`.
Catalogue: ht-def-w-acyclic-map. -/
theorem isAcyclicClass_top : IsAcyclicClass (⊤ : MorphismProperty C) := by
  have : (⊤ : MorphismProperty C).IsStableUnderRetracts := ⟨fun _ _ ↦ trivial⟩
  exact { weakEquivalences_le := le_top }

/-- Non-instance: the empty class is not a subcategory of weak equivalences (it misses the
identity of the initial object).
Catalogue: ht-def-w-acyclic-map. -/
theorem not_isAcyclicClass_bot : ¬ IsAcyclicClass (⊥ : MorphismProperty C) := fun _ ↦
  (show False from MorphismProperty.id_mem (⊥ : MorphismProperty C) (⊥_ C)).elim

section Local

variable {D : Type w} [Category.{w'} D] (γ : C ⥤ D) [γ.IsLocalization (weakEquivalences C)]

/-- Degenerate case `W = H`: an object is `H`-colocal iff it is cofibrant.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem isColocalObject_weakEquivalences_iff (A : C) :
    IsColocalObject (weakEquivalences C) γ A ↔ IsCofibrant A := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun X Y f hf ↦ ?_⟩⟩
  have := Localization.inverts γ (weakEquivalences C) f hf
  exact ⟨fun a b hab ↦ (cancel_mono (γ.map f)).1 hab,
    fun b ↦ ⟨b ≫ inv (γ.map f), by
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

/-- Agreement with Mathlib: the bijection clause of `IsColocalObject W γ A` is Mathlib's
`MorphismProperty.isColocal` for the image class `W.map γ` of `W` in `HoM`, at `γ.obj A`.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem isColocalObject_iff_isColocal (W : MorphismProperty C) (A : C) :
    IsColocalObject W γ A ↔ IsCofibrant A ∧ (W.map γ).isColocal (γ.obj A) := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h X Y f hf ↦ h _ (W.map_mem_map γ f hf)⟩
  rintro h X' Y' g ⟨X, Y, f, hf, ⟨e⟩⟩
  have hg : g = e.inv.left ≫ γ.map f ≫ e.hom.right := by
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Arrow.w_mk_right_assoc,
      Arrow.inv_hom_id_right, Category.comp_id]
  rw [hg]
  have hl : Function.Bijective (fun a : γ.obj A ⟶ X' ↦ a ≫ e.inv.left) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun a : γ.obj A ⟶ γ.obj X ↦ a ≫ e.hom.left, fun a ↦ ?_, fun a ↦ ?_⟩
    · simp only [Arrow.mk_left, Category.assoc, Arrow.inv_hom_id_left, Category.comp_id]
    · simp only [Arrow.mk_left, Category.assoc, Arrow.hom_inv_id_left, Category.comp_id]
  have hr : Function.Bijective (fun a : γ.obj A ⟶ γ.obj Y ↦ a ≫ e.hom.right) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun a : γ.obj A ⟶ Y' ↦ a ≫ e.inv.right, fun a ↦ ?_, fun a ↦ ?_⟩
    · simp only [Arrow.mk_right, Category.assoc, Arrow.hom_inv_id_right, Category.comp_id]
    · simp only [Arrow.mk_right, Category.assoc, Arrow.inv_hom_id_right, Category.comp_id]
  convert! hr.comp ((h f hf).comp hl) using 1
  funext a
  simp only [Function.comp_apply, Category.assoc]

/-- Every `W`-colocal object is `H`-colocal, when `W` contains `H`.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem isColocalObject_weakEquivalences_of_isAcyclicClass (W : MorphismProperty C)
    [IsAcyclicClass W] {A : C} (h : IsColocalObject W γ A) :
    IsColocalObject (weakEquivalences C) γ A :=
  ⟨h.1, fun _ _ f hf ↦ h.2 f (IsAcyclicClass.weakEquivalences_le f hf)⟩

/-- Degenerate case `W = ⊤`: a `⊤`-colocal object `A` is a retract in `HoM` of the initial
object, through `γ (∅ ⟶ A)`.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem IsColocalObject.top_retract {A : C} (h : IsColocalObject ⊤ γ A) :
    ∃ s : γ.obj A ⟶ γ.obj (⊥_ C), s ≫ γ.map (initial.to A) = 𝟙 _ :=
  (h.2 (initial.to A) trivial).2 (𝟙 _)

/-- Universal property of a colocalization `r : A ⟶ X`: every map `D ⟶ X` of `HoM` from a
`W`-colocal object lifts uniquely through `γ r`.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem IsColocalizationMap.existsUnique_lift (W : MorphismProperty C) {A X B : C} {r : A ⟶ X}
    (hr : IsColocalizationMap W γ r) (hB : IsColocalObject W γ B) (g : γ.obj B ⟶ γ.obj X) :
    ∃! g' : γ.obj B ⟶ γ.obj A, g' ≫ γ.map r = g :=
  (hB.2 r hr.1).existsUnique g

/-- A colocalization of `X` is unique up to isomorphism in `HoM` over `X`.
Catalogue: ht-def-colocal-object-and-colocalization. -/
theorem IsColocalizationMap.uniqueUpToIso (W : MorphismProperty C) {A A' X : C} {r : A ⟶ X}
    {r' : A' ⟶ X} (hr : IsColocalizationMap W γ r) (hr' : IsColocalizationMap W γ r') :
    ∃ e : γ.obj A ≅ γ.obj A', e.hom ≫ γ.map r' = γ.map r := by
  obtain ⟨u, hu⟩ := (hr.2.2 r' hr'.1).2 (γ.map r)
  obtain ⟨v, hv⟩ := (hr'.2.2 r hr.1).2 (γ.map r')
  dsimp only at hu hv
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · exact (hr.2.2 r hr.1).1 (by simp only [Category.assoc, hv, hu, Category.id_comp])
  · exact (hr'.2.2 r' hr'.1).1 (by simp only [Category.assoc, hu, hv, Category.id_comp])

/-- Degenerate case `W = H`: an object is `H`-local iff it is fibrant.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem isLocalObject_weakEquivalences_iff (Z : C) :
    IsLocalObject (weakEquivalences C) γ Z ↔ IsFibrant Z := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun X Y ξ hξ ↦ ?_⟩⟩
  have := Localization.inverts γ (weakEquivalences C) ξ hξ
  exact ⟨fun a b hab ↦ (cancel_epi (γ.map ξ)).1 hab,
    fun b ↦ ⟨inv (γ.map ξ) ≫ b, by simp only [IsIso.hom_inv_id_assoc]⟩⟩

/-- Agreement with Mathlib: the bijection clause of `IsLocalObject W γ Z` is Mathlib's
`MorphismProperty.isLocal` for the image class `W.map γ` of `W` in `HoM`, at `γ.obj Z`.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem isLocalObject_iff_isLocal (W : MorphismProperty C) (Z : C) :
    IsLocalObject W γ Z ↔ IsFibrant Z ∧ (W.map γ).isLocal (γ.obj Z) := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h X Y ξ hξ ↦ h _ (W.map_mem_map γ ξ hξ)⟩
  rintro h X' Y' g ⟨X, Y, ξ, hξ, ⟨e⟩⟩
  have hg : g = e.inv.left ≫ γ.map ξ ≫ e.hom.right := by
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Arrow.w_mk_right_assoc,
      Arrow.inv_hom_id_right, Category.comp_id]
  rw [hg]
  have hl : Function.Bijective (fun a : γ.obj X ⟶ γ.obj Z ↦ e.inv.left ≫ a) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun a : X' ⟶ γ.obj Z ↦ e.hom.left ≫ a, fun a ↦ ?_, fun a ↦ ?_⟩
    · simp only [Arrow.mk_left, Arrow.hom_inv_id_left_assoc]
    · simp only [Arrow.mk_left, Arrow.inv_hom_id_left_assoc]
  have hr : Function.Bijective (fun a : Y' ⟶ γ.obj Z ↦ e.hom.right ≫ a) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun a : γ.obj Y ⟶ γ.obj Z ↦ e.inv.right ≫ a, fun a ↦ ?_, fun a ↦ ?_⟩
    · simp only [Arrow.mk_right, Arrow.inv_hom_id_right_assoc]
    · simp only [Arrow.mk_right, Arrow.hom_inv_id_right_assoc]
  convert! hl.comp ((h ξ hξ).comp hr) using 1
  funext a
  simp only [Function.comp_apply, Category.assoc]

/-- Every `W`-local object is `H`-local, when `W` contains `H`.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem isLocalObject_weakEquivalences_of_isAcyclicClass (W : MorphismProperty C)
    [IsAcyclicClass W] {Z : C} (h : IsLocalObject W γ Z) :
    IsLocalObject (weakEquivalences C) γ Z :=
  ⟨h.1, fun _ _ ξ hξ ↦ h.2 ξ (IsAcyclicClass.weakEquivalences_le ξ hξ)⟩

/-- Degenerate case `W = ⊤`: a `⊤`-local object `Z` is a retract in `HoM` of the terminal
object, through `γ (Z ⟶ ∗)`.
Catalogue: ht-def-local-object-and-localization-bousfield-localization. -/
theorem IsLocalObject.top_retract {Z : C} (h : IsLocalObject ⊤ γ Z) :
    ∃ s : γ.obj (⊤_ C) ⟶ γ.obj Z, γ.map (terminal.from Z) ≫ s = 𝟙 _ :=
  (h.2 (terminal.from Z) trivial).2 (𝟙 _)

end Local

/-- For `W = H` the `W`-fibrations are the fibrations, `F_H = F`.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem localFibrations_weakEquivalences :
    localFibrations (weakEquivalences C) = fibrations C := by
  show (weakEquivalences C ⊓ cofibrations C).rlp = _
  rw [inf_comm]
  exact trivialCofibrations_rlp C

/-- Degenerate case `W = ⊤`: the `⊤`-fibrations are the acyclic fibrations.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem localFibrations_top :
    localFibrations (⊤ : MorphismProperty C) = trivialFibrations C := by
  show ((⊤ : MorphismProperty C) ⊓ cofibrations C).rlp = _
  rw [top_inf_eq]
  exact cofibrations_rlp C

/-- For `W = H` an object is `W`-fibrant iff it is fibrant.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem isLocalFibrant_weakEquivalences_iff (Z : C) :
    IsLocalFibrant (weakEquivalences C) Z ↔ IsFibrant Z := by
  show localFibrations _ (terminal.from Z) ↔ _
  rw [localFibrations_weakEquivalences, isFibrant_iff, fibration_iff]

/-- Degenerate case `W = ⊤`: an object is `⊤`-fibrant iff `Z ⟶ ∗` is an acyclic fibration.
Catalogue: ht-def-l-fibration-and-l-fibrant-object. -/
theorem isLocalFibrant_top_iff (Z : C) :
    IsLocalFibrant (⊤ : MorphismProperty C) Z ↔ trivialFibrations C (terminal.from Z) := by
  show localFibrations _ (terminal.from Z) ↔ _
  rw [localFibrations_top]

/-- Near miss: the empty class is not a subcategory of weak equivalences (it misses the
identity of the initial object), so it does not have good spools, though the spool condition
holds for it vacuously.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem not_hasGoodSpools_bot : ¬ HasGoodSpools (⊥ : MorphismProperty C) := fun h ↦ by
  have := h.1
  exact (show False from MorphismProperty.id_mem (⊥ : MorphismProperty C) (⊥_ C)).elim

/-- The cylinder `Cyl X` of a good spool is automatically good: `i₀ + i₁ : X ⊔ X ⟶ Cyl X`
factors as the cofibration `X ⊔ X ⟶ Spl i` followed by the cofibration `k`.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem HasGoodSpools.exists_isGood {W : MorphismProperty C} (h : HasGoodSpools W) {A X : C}
    (i : A ⟶ X) (hi : W i) [Cofibration i] [IsCofibrant A] [IsCofibrant X] :
    ∃ (Q : Cylinder A) (_ : Q.IsGood) (P : Cylinder X) (_ : P.IsGood) (c : Q.I ⟶ P.I)
      (hc : Q.i ≫ c = coprod.map i i ≫ P.i), W (Q.spoolComparison P i c hc) := by
  obtain ⟨Q, hQ, P, c, hc, -, hW, hk⟩ := h.2 i hi inferInstance inferInstance inferInstance
  have e : P.i = pushout.inl _ _ ≫ Q.spoolComparison P i c hc :=
    (pushout.inl_desc _ _ _).symm
  exact ⟨Q, hQ, P, ⟨by rw [e]; infer_instance⟩, c, hc, hW⟩

/-- The class of all maps has good spools: factor `Spl i ⟶ X` as a cofibration `k` followed
by an acyclic fibration and take `Cyl X` to be the middle object.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem hasGoodSpools_top : HasGoodSpools (⊤ : MorphismProperty C) := by
  refine ⟨isAcyclicClass_top.toIsWeakEquivalenceClass, ?_⟩
  intro A X i _ _ _ _
  obtain ⟨Q, hQ⟩ := Cylinder.exists_very_good A
  let s : pushout (coprod.map i i) Q.i ⟶ X := pushout.desc (codiag X) (Q.π ≫ i) (by
    ext <;> simp only [coprod.map_desc, Category.comp_id, coprod.inl_desc, coprod.inr_desc,
      Precylinder.inl_i_assoc, Precylinder.inr_i_assoc, Precylinder.i₀_π_assoc,
      Precylinder.i₁_π_assoc])
  let h := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) s
  let P : Cylinder X :=
    { I := h.Z
      i₀ := coprod.inl ≫ pushout.inl _ _ ≫ h.i
      i₁ := coprod.inr ≫ pushout.inl _ _ ≫ h.i
      π := h.p
      i₀_π := by
        simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac,
          pushout.inl_desc, coprod.inl_desc, s]
      i₁_π := by
        simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac,
          pushout.inl_desc, coprod.inr_desc, s] }
  have hPi : P.i = pushout.inl _ _ ≫ h.i := by
    ext <;> simp only [P, Precylinder.i, coprod.inl_desc, coprod.inr_desc]
  have hc : Q.i ≫ pushout.inr _ _ ≫ h.i = coprod.map i i ≫ P.i := by
    rw [hPi, pushout.condition_assoc]
  refine ⟨Q, inferInstance, P, pushout.inr _ _ ≫ h.i, hc, by
    simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac, pushout.inr_desc, P, s],
    trivial, ?_⟩
  have hk : Q.spoolComparison P i _ hc = h.i := by
    ext <;> simp only [Cylinder.spoolComparison, hPi, pushout.inl_desc, pushout.inr_desc]
  rw [hk]
  infer_instance

/-- The weak equivalences `H` have good spools: for an acyclic cofibration `i`, factor
`Spl i ⟶ X` as a cofibration `k` followed by an acyclic fibration. Then `k` is acyclic, since
`Q.I ⟶ Spl i`, a cobase change of the acyclic cofibration `i ⊔ i`, is acyclic.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem hasGoodSpools_weakEquivalences : HasGoodSpools (weakEquivalences C) := by
  refine ⟨isAcyclicClass_weakEquivalences.toIsWeakEquivalenceClass, ?_⟩
  intro A X i hi _ _ _
  have : WeakEquivalence i := (weakEquivalence_iff i).2 hi
  obtain ⟨Q, hQ⟩ := Cylinder.exists_very_good A
  let s : pushout (coprod.map i i) Q.i ⟶ X := pushout.desc (codiag X) (Q.π ≫ i) (by
    ext <;> simp only [coprod.map_desc, Category.comp_id, coprod.inl_desc, coprod.inr_desc,
      Precylinder.inl_i_assoc, Precylinder.inr_i_assoc, Precylinder.i₀_π_assoc,
      Precylinder.i₁_π_assoc])
  let h := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) s
  let P : Cylinder X :=
    { I := h.Z
      i₀ := coprod.inl ≫ pushout.inl _ _ ≫ h.i
      i₁ := coprod.inr ≫ pushout.inl _ _ ≫ h.i
      π := h.p
      i₀_π := by
        simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac,
          pushout.inl_desc, coprod.inl_desc, s]
      i₁_π := by
        simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac,
          pushout.inl_desc, coprod.inr_desc, s] }
  have hPi : P.i = pushout.inl _ _ ≫ h.i := by
    ext <;> simp only [P, Precylinder.i, coprod.inl_desc, coprod.inr_desc]
  have hc : Q.i ≫ pushout.inr _ _ ≫ h.i = coprod.map i i ≫ P.i := by
    rw [hPi, pushout.condition_assoc]
  refine ⟨Q, inferInstance, P, pushout.inr _ _ ≫ h.i, hc, by
    simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac, pushout.inr_desc, P, s],
    ?_, ?_⟩
  all_goals
    have hk : Q.spoolComparison P i _ hc = h.i := by
      ext <;> simp only [Cylinder.spoolComparison, hPi, pushout.inl_desc, pushout.inr_desc]
    rw [hk]
  · have hii : trivialCofibrations C (coprod.map i i) := by
      apply MorphismProperty.colimMap
      rintro (_ | _) <;> exact mem_trivialCofibrations i
    have : Cofibration (coprod.map i i) := (mem_trivialCofibrations_iff _).1 hii |>.1
    have : WeakEquivalence (coprod.map i i) := (mem_trivialCofibrations_iff _).1 hii |>.2
    have : WeakEquivalence s :=
      weakEquivalence_of_precomp_of_fac (f := pushout.inr (coprod.map i i) Q.i)
        (pushout.inr_desc _ _ _)
    have : WeakEquivalence h.i := weakEquivalence_of_postcomp_of_fac h.fac
    exact (weakEquivalence_iff _).1 this
  · infer_instance

/-- Agreement with the source's very good `Cyl X` (15.5.9): when `W` contains the weak
equivalences, `W` has good spools iff the cylinder `P` for `X` can moreover be taken very good.
(Factor `P.π = j ≫ q` with `j` a cofibration and `q` an acyclic fibration, and replace `P` by
`(P.i ≫ j, q)`, `c` by `c ≫ j` and `k` by `k ≫ j`.)
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem hasGoodSpools_iff_isVeryGood (W : MorphismProperty C) [IsAcyclicClass W] :
    HasGoodSpools W ↔
      ∀ ⦃A X : C⦄ (i : A ⟶ X), W i → Cofibration i → IsCofibrant A → IsCofibrant X →
        ∃ (Q : Cylinder A) (_ : Q.IsGood) (P : Cylinder X) (_ : P.IsVeryGood)
          (c : Q.I ⟶ P.I) (hc : Q.i ≫ c = coprod.map i i ≫ P.i), c ≫ P.π = Q.π ≫ i ∧
          W (Q.spoolComparison P i c hc) ∧ Cofibration (Q.spoolComparison P i c hc) := by
  refine ⟨fun h A X i hi _ _ _ ↦ ?_, fun h ↦ ⟨inferInstance, fun A X i hi h₁ h₂ h₃ ↦ ?_⟩⟩
  · obtain ⟨Q, hQ, P, c, hc, hπ, hW, hk⟩ :=
      h.2 i hi inferInstance inferInstance inferInstance
    let F := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) P.π
    let P' : Cylinder X :=
      { I := F.Z
        i₀ := P.i₀ ≫ F.i
        i₁ := P.i₁ ≫ F.i
        π := F.p
        i₀_π := by
          simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac,
            Precylinder.i₀_π]
        i₁_π := by
          simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac,
            Precylinder.i₁_π] }
    have hP'i : P'.i = P.i ≫ F.i := by
      ext <;> simp only [P', Precylinder.i, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc]
    have hc' : Q.i ≫ c ≫ F.i = coprod.map i i ≫ P'.i := by
      rw [hP'i, reassoc_of% hc]
    have hk' : Q.spoolComparison P' i (c ≫ F.i) hc' = Q.spoolComparison P i c hc ≫ F.i := by
      ext <;> simp only [Cylinder.spoolComparison, hP'i, pushout.inl_desc, pushout.inr_desc,
        pushout.inl_desc_assoc, pushout.inr_desc_assoc]
    have e : P.i = pushout.inl _ _ ≫ Q.spoolComparison P i c hc :=
      (pushout.inl_desc _ _ _).symm
    have hj : WeakEquivalence F.i := weakEquivalence_of_postcomp_of_fac F.fac
    have hP' : P'.IsVeryGood :=
      { cofibration_i := by rw [hP'i, e, Category.assoc]; infer_instance
        fibration_π := by dsimp only [P']; infer_instance }
    refine ⟨Q, hQ, P', hP', c ≫ F.i, hc', ?_, ?_, ?_⟩
    · simp only [P', Category.assoc, MorphismProperty.MapFactorizationData.fac, hπ]
    · rw [hk']
      exact W.comp_mem _ _ hW
        (IsAcyclicClass.weakEquivalences_le _ ((weakEquivalence_iff _).1 hj))
    · rw [hk']
      infer_instance
  · obtain ⟨Q, hQ, P, -, c, hc, hπ, hW, hk⟩ := h i hi h₁ h₂ h₃
    exact ⟨Q, hQ, P, c, hc, hπ, hW, hk⟩

end HomotopicalAlgebra.BousfieldSanity

namespace HomotopicalAlgebra.BousfieldSanity

namespace TruncModel

open MorphismProperty

/-- The weak equivalences of `isoModelCategory`, the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- The fibrations of `isoModelCategory`, all maps. -/
abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

/-- The cofibrations of `isoModelCategory`, all maps. -/
abbrev topCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The model structure on `Type` whose weak equivalences are the isomorphisms and whose
fibrations and cofibrations are all maps. -/
abbrev isoModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

attribute [local instance] isoModelCategory

/-- The weak equivalences of `isoModelCategory` are the isomorphisms. -/
theorem iso_weakEquivalences_iff {X Y : Type} (f : X ⟶ Y) :
    weakEquivalences Type f ↔ IsIso f := Iff.rfl

/-- The `(−1)`-truncation equivalences: the maps `f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
def truncEquivalences : MorphismProperty Type := fun X Y _ ↦ (Nonempty X ↔ Nonempty Y)

/-- The `(−1)`-truncation equivalences satisfy two-out-of-three. -/
instance truncEquivalences_twoOutOfThree : truncEquivalences.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Iff.trans hf hg
  of_postcomp _ _ hg hfg := Iff.trans hfg (Iff.symm hg)
  of_precomp _ _ hf hfg := Iff.trans (Iff.symm hf) hfg

/-- The `(−1)`-truncation equivalences contain the identities. -/
instance truncEquivalences_containsIdentities : truncEquivalences.ContainsIdentities :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- The `(−1)`-truncation equivalences are stable under retracts. -/
instance truncEquivalences_retracts : truncEquivalences.IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} h hg =>
    ⟨fun ⟨x⟩ => ⟨h.r.right ((hg.1 ⟨h.i.left x⟩).some)⟩,
      fun ⟨y⟩ => ⟨h.r.left ((hg.2 ⟨h.i.right y⟩).some)⟩⟩⟩

/-- `Bool ⟶ Unit` is a `(−1)`-truncation equivalence but not a weak equivalence. -/
theorem truncEquivalences_boolToUnit :
    truncEquivalences (TypeCat.ofHom fun _ : Bool ↦ ()) ∧
      ¬ weakEquivalences Type (TypeCat.ofHom fun _ : Bool ↦ ()) := by
  refine ⟨⟨fun _ ↦ ⟨()⟩, fun _ ↦ ⟨true⟩⟩, fun h ↦ ?_⟩
  have hinj : Function.Injective (TypeCat.ofHom fun _ : Bool ↦ ()) :=
    (mono_iff_injective _).1 (by rw [iso_weakEquivalences_iff] at h; infer_instance)
  exact Bool.noConfusion (hinj (a₁ := true) (a₂ := false) rfl)

/-- `Empty ⟶ Unit` is not a `(−1)`-truncation equivalence. -/
theorem not_truncEquivalences_emptyToUnit :
    ¬ truncEquivalences (TypeCat.ofHom fun e : Empty ↦ e.elim : Empty ⟶ Unit) :=
  fun h ↦ (h.2 ⟨()⟩).elim fun e ↦ e.elim

end TruncModel

section TruncWitness

open TruncModel

attribute [local instance] isoModelCategory

/-- The `(−1)`-truncation equivalences form a subcategory of weak equivalences of the minimal
model structure on `Type` containing its weak equivalences `H` (the bijections): the
`W`-acyclic maps for the `(−1)`-truncation localization of sets. Non-degenerate: `W` is
neither `H` nor `⊤` (`trunc_prepWitness_ne`).
Catalogue: ht-def-w-acyclic-map. -/
theorem trunc_prepWitness : IsAcyclicClass truncEquivalences where
  weakEquivalences_le X Y f hf := by
    have : IsIso f := (iso_weakEquivalences_iff f).1 hf
    exact ⟨fun ⟨x⟩ ↦ ⟨f x⟩, fun ⟨y⟩ ↦ ⟨inv f y⟩⟩

/-- Non-degeneracy of `trunc_prepWitness`: the `(−1)`-truncation equivalences are a
subcategory of weak equivalences containing `H` that is neither `H` (`Bool ⟶ Unit` lies in it)
nor the class of all maps (`Empty ⟶ Unit` does not).
Catalogue: ht-def-w-acyclic-map. -/
theorem trunc_prepWitness_ne :
    IsAcyclicClass truncEquivalences ∧ truncEquivalences ≠ weakEquivalences Type ∧
      truncEquivalences ≠ ⊤ := by
  refine ⟨trunc_prepWitness, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb := truncEquivalences_boolToUnit
    rw [h] at hb
    exact hb.2 hb.1
  · apply not_truncEquivalences_emptyToUnit
    rw [h]
    trivial

/-- There is a model category, sets with the bijections as weak equivalences, in which the
empty class of maps does not have good spools: it is not a subcategory of weak equivalences.
Catalogue: ht-def-good-spools-for-a-subcategory-of-weak-equivalences. -/
theorem exists_not_hasGoodSpools_bot :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : ModelCategory C),
      ¬ HasGoodSpools (⊥ : MorphismProperty C) :=
  ⟨Type, inferInstance, isoModelCategory, not_hasGoodSpools_bot⟩

end TruncWitness

end HomotopicalAlgebra.BousfieldSanity

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic

/-- The weak equivalences of `isoModelCategory`, the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- The fibrations of `isoModelCategory`, all maps. -/
abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

/-- The cofibrations of `isoModelCategory`, all maps. -/
abbrev topCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The model structure on `Type` whose weak equivalences are the isomorphisms and whose
fibrations and cofibrations are all maps. -/
abbrev isoModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

attribute [local instance] isoModelCategory

/-- The weak equivalences of `isoModelCategory` are the isomorphisms. -/
theorem iso_weakEquivalences_iff {X Y : Type} (f : X ⟶ Y) :
    weakEquivalences Type f ↔ IsIso f := Iff.rfl

/-- The `(−1)`-truncation equivalences: the maps `f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
def truncEquivalences : MorphismProperty Type := fun X Y _ ↦ (Nonempty X ↔ Nonempty Y)

/-- The `(−1)`-truncation equivalences satisfy two-out-of-three. -/
instance truncEquivalences_twoOutOfThree : truncEquivalences.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Iff.trans hf hg
  of_postcomp _ _ hg hfg := Iff.trans hfg (Iff.symm hg)
  of_precomp _ _ hf hfg := Iff.trans (Iff.symm hf) hfg

/-- The `(−1)`-truncation equivalences contain the identities. -/
instance truncEquivalences_containsIdentities : truncEquivalences.ContainsIdentities :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- The `(−1)`-truncation equivalences are stable under retracts. -/
instance truncEquivalences_retracts : truncEquivalences.IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} h hg =>
    ⟨fun ⟨x⟩ => ⟨h.r.right ((hg.1 ⟨h.i.left x⟩).some)⟩,
      fun ⟨y⟩ => ⟨h.r.left ((hg.2 ⟨h.i.right y⟩).some)⟩⟩⟩

/-- The `(−1)`-truncation equivalences form a subcategory of weak equivalences of the minimal
model structure on `Type` containing its weak equivalences `H` (the bijections): the
`W`-acyclic maps for the `(−1)`-truncation localization of sets.
Catalogue: ht-def-w-acyclic-map. -/
theorem isAcyclicClass_trunc :
    @IsAcyclicClass Type _ isoModelCategory truncEquivalences where
  weakEquivalences_le X Y f hf := by
    have : IsIso f := hf
    exact ⟨fun ⟨x⟩ ↦ ⟨f x⟩, fun ⟨y⟩ ↦ ⟨inv f y⟩⟩

/-- Non-degeneracy: `Bool ⟶ Unit` is `W`-acyclic but not a weak equivalence, so `W ≠ H`. -/
theorem truncEquivalences_boolToUnit :
    truncEquivalences (TypeCat.ofHom fun _ : Bool ↦ ()) ∧
      ¬ weakEquivalences Type (TypeCat.ofHom fun _ : Bool ↦ ()) := by
  refine ⟨⟨fun _ ↦ ⟨()⟩, fun _ ↦ ⟨true⟩⟩, fun h ↦ ?_⟩
  have hinj : Function.Injective (TypeCat.ofHom fun _ : Bool ↦ ()) :=
    (mono_iff_injective _).1 (by rw [iso_weakEquivalences_iff] at h; infer_instance)
  exact absurd (hinj (a₁ := true) (a₂ := false) rfl) (by decide)

/-- Non-degeneracy: `Empty ⟶ Unit` is not `W`-acyclic, so `W ≠ ⊤`. -/
theorem not_truncEquivalences_emptyToUnit :
    ¬ truncEquivalences (TypeCat.ofHom fun e : Empty ↦ e.elim : Empty ⟶ Unit) :=
  fun h ↦ (h.2 ⟨()⟩).elim fun e ↦ e.elim

end HT.Witnesses.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
