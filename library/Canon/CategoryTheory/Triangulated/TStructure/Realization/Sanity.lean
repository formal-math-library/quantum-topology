import Canon.CategoryTheory.Triangulated.TStructure.Realization

universe w v u v' u'

open CategoryTheory Limits Opposite ZeroObject

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace FilteredDerivedCategory.GrSanity

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The index of the two-step filtration: `0` for `i ≤ 0`, `1` for `i > 0`. -/
def stepIdx : ℤ∞ →o Fin 2 where
  toFun i := if i ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then 0 else 1
  monotone' i j h := by
    dsimp only
    split_ifs with hi hj hj
    exacts [le_rfl, by decide, absurd (h.trans hj) hi, le_rfl]

private lemma stepIdx_of_le {i : ℤ∞} (h : i ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞)) : stepIdx i = 0 :=
  if_pos h

private lemma stepIdx_of_ge {i : ℤ∞} (h : (((1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ i) : stepIdx i = 1 :=
  if_neg fun h' ↦ absurd (h.trans h') (by decide)

variable (K : CochainComplex C ℤ)

/-- The diagram `K ← 0` on `(Fin 2)ᵒᵖ`: `K` at `0`, the zero complex at `1`. -/
noncomputable abbrev stepFun : (Fin 2)ᵒᵖ ⥤ CochainComplex C ℤ :=
  (ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K).op).leftOp

private lemma stepFun_map_eq {a b : (Fin 2)ᵒᵖ} (p q : a ⟶ b) :
    (stepFun K).map p = (stepFun K).map q :=
  congrArg _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private lemma isIso_stepFun_map {a b : (Fin 2)ᵒᵖ} (p : a ⟶ b) (h : a = b) :
    IsIso ((stepFun K).map p) := by
  subst h
  rw [stepFun_map_eq K p (𝟙 a), (stepFun K).map_id]
  infer_instance

private lemma isZero_stepFun_obj (a : (Fin 2)ᵒᵖ) (h : unop a = 1) :
    IsZero ((stepFun K).obj a) := by
  induction a with | op a => ?_
  obtain rfl : a = 1 := h
  exact isZero_zero _

private lemma mono_stepFun_map {a b : (Fin 2)ᵒᵖ} (p : a ⟶ b) : Mono ((stepFun K).map p) := by
  by_cases ha : unop a = 1
  · exact mono_of_source_iso_zero _ (isZero_stepFun_obj K a ha).isoZero
  · have : IsIso ((stepFun K).map p) := isIso_stepFun_map K p (Opposite.unop_injective (by
      have hle : unop b ≤ unop a := leOfHom p.unop
      revert ha hle
      generalize unop a = x
      generalize unop b = y
      revert x y
      decide))
    infer_instance

private lemma isZero_cokernel_stepFun_map {a b : (Fin 2)ᵒᵖ} (p : a ⟶ b)
    (h : unop b = 1 ∨ unop a = unop b) : IsZero (cokernel ((stepFun K).map p)) := by
  rcases h with h | h
  · have := epi_of_target_iso_zero ((stepFun K).map p) (isZero_stepFun_obj K b h).isoZero
    exact isZero_cokernel_of_epi _
  · have := isIso_stepFun_map K p (Opposite.unop_injective h)
    exact isZero_cokernel_of_epi _

/-- The two-step filtration of `K`: `F^i = K` for `i ≤ 0` and `F^i = 0` for `i > 0`. -/
noncomputable abbrev twoStep : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ :=
  stepIdx.monotone.functor.op ⋙ stepFun K

private lemma isFiniteFiltration_twoStep : CochainComplex.IsFiniteFiltration C (twoStep K) :=
  ⟨fun _ _ _ ↦ mono_stepFun_map K _, 0, 1,
    fun i hi ↦ isIso_stepFun_map K _ (by
      dsimp only [Functor.op_obj, Monotone.functor_obj]
      rw [stepIdx_of_le hi, stepIdx_of_le bot_le]),
    fun i hi ↦ isZero_stepFun_obj K _ (stepIdx_of_ge hi)⟩

/-- `K` with its two-step filtration, as an object of `DFA`. -/
noncomputable abbrev twoStepDF : FilteredDerivedCategory C :=
  (CochainComplex.Filtered.quasiIso C).Q.obj ⟨twoStep K, isFiniteFiltration_twoStep K⟩

variable [HasDerivedCategory.{w} C]

/-- `Gr^0_F` of `K` with the two-step filtration `F^0 = K ⊋ F^1 = 0` is `K`.
Catalogue: rt-con-associated-graded-functor. -/
theorem nonempty_gr_zero_twoStep_iso :
    Nonempty ((gr 0).obj (twoStepDF K) ≅ DerivedCategory.Q.obj K) := by
  have key : ∀ {a b : ℤ∞ᵒᵖ} (g : a ⟶ b), IsZero ((twoStep K).obj a) →
      (twoStep K).obj b = K → Nonempty (cokernel ((twoStep K).map g) ≅ K) :=
    fun g ha hb ↦ ⟨cokernelIsoOfEq (ha.eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget ≪≫ eqToIso hb⟩
  have hz : IsZero ((twoStep K).obj (op (((0 + 1 : ℤ) : WithTop ℤ) : ℤ∞))) :=
    isZero_stepFun_obj K _ (stepIdx_of_ge (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 le_rfl)))
  have hb : (twoStep K).obj (op (((0 : ℤ) : WithTop ℤ) : ℤ∞)) = K := by
    change (stepFun K).obj (op (stepIdx _)) = K
    rw [stepIdx_of_le le_rfl]
    rfl
  obtain ⟨e⟩ : Nonempty ((CochainComplex.gr 0).obj (twoStep K) ≅ K) := key _ hz hb
  exact ⟨DerivedCategory.Q.mapIso e⟩

/-- `Gr^p_F` of `K` with the two-step filtration vanishes for `p ≠ 0`: `F^p / F^{p+1}` is
`K / K` for `p < 0` and `0 / 0` for `p > 0`.
Catalogue: rt-con-associated-graded-functor. -/
theorem isZero_gr_twoStep {p : ℤ} (hp : p ≠ 0) : IsZero ((gr p).obj (twoStepDF K)) := by
  change IsZero (DerivedCategory.Q.obj ((CochainComplex.gr p).obj (twoStep K)))
  refine Functor.map_isZero _ (isZero_cokernel_stepFun_map K _ ?_)
  change stepIdx _ = 1 ∨ stepIdx _ = stepIdx _
  rcases lt_or_gt_of_ne hp with h | h
  · refine Or.inr ?_
    rw [stepIdx_of_le (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))),
      stepIdx_of_le (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))]
  · exact Or.inl (stepIdx_of_ge (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))))

end FilteredDerivedCategory.GrSanity

namespace CategoryTheory.Triangulated.TStructure.RealizationSanity

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {t : TStructure D} {H : Type u'} [Category.{v'} H] [Abelian H] [t.Heart H]
  [HasDerivedCategory.{w} H] {real : DerivedCategory.Bounded H ⥤ D} [real.CommShift ℤ]

/-- `^pH^n (real (A[-n])) ≅ A` for `A` in the heart placed in degree `n`
(`^pH^n X = τ≥0 τ≤0 (X[n])`).
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
theorem nonempty_iso_single (c : t.RealizationCohomologyIso H real) (n : ℤ) (A : H) :
    Nonempty ((t.truncGELE 0 0).obj ((shiftFunctor D n).obj
      (real.obj ((DerivedCategory.Bounded.singleFunctor H n).obj A))) ≅ t.ιHeart.obj A) :=
  ⟨(c.iso n).app _ ≪≫
    t.ιHeart.mapIso ((DerivedCategory.singleFunctorCompHomologyFunctorIso H n).app A)⟩

/-- `^pH^i (real (A[-n])) = 0` for `i ≠ n`.
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
theorem isZero_single_of_ne (c : t.RealizationCohomologyIso H real) {n i : ℤ} (h : i ≠ n)
    (A : H) :
    IsZero ((t.truncGELE 0 0).obj ((shiftFunctor D i).obj
      (real.obj ((DerivedCategory.Bounded.singleFunctor H n).obj A)))) := by
  refine IsZero.of_iso (t.ιHeart.map_isZero ?_) ((c.iso i).app _)
  rcases lt_or_gt_of_ne h with h | h
  · exact (DerivedCategory.isGE_iff ((DerivedCategory.singleFunctor H n).obj A) n).1
      inferInstance i h
  · exact (DerivedCategory.isLE_iff ((DerivedCategory.singleFunctor H n).obj A) n).1
      inferInstance i h

section Zigzag

variable {C E : Type*} [Category C] [Category E] {F G : C ⥤ E}

/-- Two natural isomorphisms `F ≅ G` agreeing at `Y` agree at `X` if `f : X ⟶ Y` has
`G.map f` invertible. -/
private lemma hom_app_eq_of_hom (α β : F ≅ G) {X Y : C} (f : X ⟶ Y) [IsIso (G.map f)]
    (h : α.hom.app Y = β.hom.app Y) : α.hom.app X = β.hom.app X := by
  rw [← cancel_mono (G.map f), ← α.hom.naturality, ← β.hom.naturality, h]

/-- Two natural isomorphisms `F ≅ G` agreeing at `Y` agree at `X` if `f : Y ⟶ X` has
`G.map f` invertible. -/
private lemma hom_app_eq_of_hom' (α β : F ≅ G) {X Y : C} (f : Y ⟶ X) [IsIso (G.map f)]
    (h : α.hom.app Y = β.hom.app Y) : α.hom.app X = β.hom.app X := by
  have : IsIso (F.map f) := (NatIso.isIso_map_iff α f).2 inferInstance
  rw [← cancel_epi (F.map f), α.hom.naturality, β.hom.naturality, h]

end Zigzag

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
private lemma isIso_homologyFunctor_map_Q_map {K L : CochainComplex H ℤ} (φ : K ⟶ L) (i : ℤ)
    [QuasiIsoAt φ i] :
    IsIso ((DerivedCategory.homologyFunctor H i).map (DerivedCategory.Q.map φ)) :=
  (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors H i) φ).2
    ((quasiIsoAt_iff_isIso_homologyMap φ i).1 inferInstance)

/-- Uniqueness in every degree: two structures with the same `real(A[0]) ≅ A` have the same
isomorphisms `^pH^i (real K) ≅ H^i(K)` for every `i`.
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
theorem iso_eq_of_heartIso_eq [IsTriangulated D] (c c' : t.RealizationCohomologyIso H real)
    (h : c.heartIso = c'.heartIso) (n : ℤ) : c.iso n = c'.iso n := by
  have hsingle (A : H) : (c.iso n).hom.app ((shiftFunctor _ (-n)).obj
      ((DerivedCategory.Bounded.singleFunctor H 0).obj A)) =
      (c'.iso n).hom.app ((shiftFunctor _ (-n)).obj
        ((DerivedCategory.Bounded.singleFunctor H 0).obj A)) := by
    have h₁ := c.iso_single n A
    have h₂ := c'.iso_single n A
    rw [← h] at h₂
    have : t.IsGE ((t.truncLE 0).obj (t.ιHeart.obj A)) 0 := inferInstance
    exact (cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1 (h₁.trans h₂.symm)))
  ext X
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
  let K := DerivedCategory.Q.objPreimage X.obj
  let eK : DerivedCategory.Q.obj K ≅ X.obj := DerivedCategory.Q.objObjPreimageIso X.obj
  let L := K.truncGE n
  let M := L.truncLE n
  have hL : (DerivedCategory.Q.obj L).IsGE n := inferInstance
  have hZ : (DerivedCategory.Q.obj L).IsLE b := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    by_cases hni : n ≤ i
    · have := K.quasiIsoAt_πTruncGE n i hni
      have := isIso_homologyFunctor_map_Q_map (K.πTruncGE n) i
      refine IsZero.of_iso ?_ (asIso ((DerivedCategory.homologyFunctor H i).map
        (DerivedCategory.Q.map (K.πTruncGE n)))).symm
      exact IsZero.of_iso (DerivedCategory.isZero_of_isLE X.obj b i hi)
        ((DerivedCategory.homologyFunctor H i).mapIso eK)
    · exact DerivedCategory.isZero_of_isGE _ n i (by omega)
  have hW : (DerivedCategory.Q.obj M).IsGE n := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have := L.quasiIsoAt_ιTruncLE n i (by omega)
    have := isIso_homologyFunctor_map_Q_map (L.ιTruncLE n) i
    exact IsZero.of_iso (DerivedCategory.isZero_of_isGE _ n i hi)
      (asIso ((DerivedCategory.homologyFunctor H i).map (DerivedCategory.Q.map (L.ιTruncLE n))))
  let Z : DerivedCategory.Bounded H := ⟨DerivedCategory.Q.obj L, ⟨n, hL⟩, ⟨b, hZ⟩⟩
  let W : DerivedCategory.Bounded H := ⟨DerivedCategory.Q.obj M, ⟨n, hW⟩, ⟨n, inferInstance⟩⟩
  let f : X ⟶ Z := ObjectProperty.homMk (eK.inv ≫ DerivedCategory.Q.map (K.πTruncGE n))
  let g : W ⟶ Z := ObjectProperty.homMk (DerivedCategory.Q.map (L.ιTruncLE n))
  obtain ⟨A, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj M) n
  let e' : W ≅ (shiftFunctor _ (-n)).obj ((DerivedCategory.Bounded.singleFunctor H 0).obj A) :=
    ObjectProperty.isoMk _ (e ≪≫
      ((DerivedCategory.singleFunctors H).shiftIso (-n) n 0 (neg_add_cancel n)).symm.app A ≪≫
      (DerivedCategory.Bounded.ι.commShiftIso (-n)).symm.app
        ((DerivedCategory.Bounded.singleFunctor H 0).obj A))
  have : IsIso ((DerivedCategory.Bounded.ι ⋙ DerivedCategory.homologyFunctor H n ⋙
      t.ιHeart).map f) := by
    have := K.quasiIsoAt_πTruncGE n n le_rfl
    have := isIso_homologyFunctor_map_Q_map (K.πTruncGE n) n
    dsimp [f]
    rw [Functor.map_comp]
    infer_instance
  have : IsIso ((DerivedCategory.Bounded.ι ⋙ DerivedCategory.homologyFunctor H n ⋙
      t.ιHeart).map g) := by
    have := L.quasiIsoAt_ιTruncLE n n le_rfl
    have := isIso_homologyFunctor_map_Q_map (L.ιTruncLE n) n
    dsimp [g]
    infer_instance
  refine hom_app_eq_of_hom _ _ f (hom_app_eq_of_hom' _ _ g ?_)
  exact hom_app_eq_of_hom _ _ e'.hom (hsingle A)

/-- The degree-`0` isomorphism on `A[0]` is determined by `real(A[0]) ≅ A`: the case `i = 0`,
`K = A[0]` of `iso_eq_of_heartIso_eq`.
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
theorem iso_zero_hom_app_single_eq [IsTriangulated D] (c c' : t.RealizationCohomologyIso H real)
    (h : c.heartIso = c'.heartIso) (A : H) :
    (c.iso 0).hom.app ((DerivedCategory.Bounded.singleFunctor H 0).obj A) =
      (c'.iso 0).hom.app ((DerivedCategory.Bounded.singleFunctor H 0).obj A) := by
  rw [iso_eq_of_heartIso_eq c c' h 0]

/-- The zero functor is not a realization functor unless the heart is zero.
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
theorem isZero_of_isZero_real (c : t.RealizationCohomologyIso H real)
    (hreal : ∀ K, IsZero (real.obj K)) (A : H) : IsZero A := by
  have hA : IsZero (t.ιHeart.obj A) := (hreal _).of_iso (c.heartIso.app A).symm
  rw [IsZero.iff_id_eq_zero]
  apply t.ιHeart.map_injective
  rw [Functor.map_id, Functor.map_zero]
  exact hA.eq_of_src _ _

end CategoryTheory.Triangulated.TStructure.RealizationSanity
