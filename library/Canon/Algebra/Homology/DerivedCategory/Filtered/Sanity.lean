import Canon.Algebra.Homology.DerivedCategory.Filtered

universe v u

open CategoryTheory Limits Opposite CochainComplex ZeroObject

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace FilteredDerivedCategory.Sanity

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A constant diagram `F^i = K` (no `F^{+∞} = 0`) is a finite filtration only when `K = 0`.
Catalogue: rt-def-filtered-derived-category-2. -/
theorem isZero_of_const_isFiniteFiltration (K : CochainComplex C ℤ)
    (h : IsFiniteFiltration C ((Functor.const (WithBot (WithTop ℤ))ᵒᵖ).obj K)) : IsZero K := by
  obtain ⟨_, _, b, _, hb⟩ := h
  exact hb ⊤ le_top

/-- `Gr^p` of the constant diagram vanishes: `Gr^p` is the quotient `F^p / F^{p+1}`.
Catalogue: rt-def-filtered-derived-category-2. -/
theorem isZero_gr_const (K : CochainComplex C ℤ) (p : ℤ) :
    IsZero ((gr p).obj ((Functor.const (WithBot (WithTop ℤ))ᵒᵖ).obj K)) := by
  dsimp [gr, subquotient]
  exact isZero_cokernel_of_epi (𝟙 K)

/-- A zero complex with its constant (zero) filtration is finitely filtered.
Catalogue: rt-def-filtered-derived-category-2. -/
theorem isFiniteFiltration_const_of_isZero (Z : CochainComplex C ℤ) (hZ : IsZero Z) :
    IsFiniteFiltration C ((Functor.const (WithBot (WithTop ℤ))ᵒᵖ).obj Z) :=
  ⟨fun _ _ _ ↦ by dsimp; infer_instance, 0, 0, fun _ _ ↦ by dsimp; infer_instance,
    fun _ _ ↦ hZ⟩

/-- A constant bifunctor at `K` is a finite bifiltration only when `K = 0`.
Catalogue: rt-def-filtered-derived-category-2. -/
theorem isZero_of_const_isFiniteBifiltration (K : CochainComplex C ℤ)
    (h : IsFiniteBifiltration C ((Functor.const (WithBot (WithTop ℤ))ᵒᵖ).obj
      ((Functor.const (WithBot (WithTop ℤ))ᵒᵖ).obj K))) : IsZero K := by
  obtain ⟨_, _, _, _, b, _, _, hb⟩ := h
  exact hb ⊤ ⊤ (Or.inl le_top)

/-- The identity of `ℤ̄` is increasing and continuous, so `[id]` is defined.
Catalogue: rt-con-reindexing-functor-phi-dfa. -/
theorem exists_reindexing_id : ∃ φ : Reindexing, φ.toOrderHom = OrderHom.id :=
  ⟨{ toOrderHom := OrderHom.id
     continuous_bot := fun c hc ↦ by
      induction c using WithBot.recBotCoe with
      | bot => exact (lt_irrefl _ hc).elim
      | coe c =>
        induction c using WithTop.recTopCoe with
        | top => exact ⟨0, WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)⟩
        | coe k => exact ⟨k - 1, WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (by omega))⟩
     continuous_top := fun c hc ↦ by
      induction c using WithBot.recBotCoe with
      | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
      | coe c =>
        induction c using WithTop.recTopCoe with
        | top => exact (lt_irrefl _ hc).elim
        | coe k => exact ⟨k + 1, WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (by omega))⟩ }, rfl⟩

/-- A map with `φ(-∞) = -∞` and `φ(n) = 0` on `ℤ` is not continuous, hence not a reindexing.
Catalogue: rt-con-reindexing-functor-phi-dfa. -/
theorem not_reindexing_bot_zero :
    ¬ ∃ φ : Reindexing, φ.toOrderHom ⊥ = ⊥ ∧
      ∀ n : ℤ, φ.toOrderHom ((n : WithTop ℤ) : WithBot (WithTop ℤ)) = 0 := by
  rintro ⟨φ, h0, h1⟩
  obtain ⟨n, hn⟩ := φ.continuous_bot 0 (by rw [h0]; exact WithBot.bot_lt_coe _)
  rw [h1] at hn
  exact lt_irrefl _ hn

/-- The reindexed filtration vanishes at `+∞`: `([φ]X)(+∞) = F^{φ(+∞)} / F^{φ(+∞)} = 0`.
Catalogue: rt-con-reindexing-functor-phi-dfa. -/
theorem isZero_reindexDiagram_obj_top (φ : Reindexing)
    (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) :
    IsZero (((reindexDiagram φ).obj X).obj (op ⊤)) := by
  refine IsZero.of_iso ?_ (PreservesCokernel.iso ((evaluation _ _).obj (op ⊤)) _)
  dsimp
  have : Epi (X.map (𝟙 (op (φ.toOrderHom ⊤)))) := by rw [X.map_id]; infer_instance
  exact isZero_cokernel_of_epi _

/-- Filtered homotopy is reflexive.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
theorem filteredHomotopic_refl {X Y : Filtered C} (f : X ⟶ Y) : Filtered.Homotopic C f f :=
  ⟨fun _ ↦ Homotopy.refl _, fun _ _ _ _ _ ↦ by
    simp only [homOfLE_leOfHom, Homotopy.refl_hom, comp_zero, zero_comp]⟩

/-- Filtered homotopy is symmetric: `-H` is again compatible with the inclusions.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
theorem filteredHomotopic_symm {X Y : Filtered C} {f g : X ⟶ Y}
    (h : Filtered.Homotopic C f g) : Filtered.Homotopic C g f := by
  obtain ⟨H, hH⟩ := h
  exact ⟨fun i ↦ (H i).symm, fun i j hij p q ↦ by
    simp only [Homotopy.symm_hom, Preadditive.comp_neg, Preadditive.neg_comp,
      hH hij p q]⟩

/-- Bifiltered homotopy is reflexive.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
theorem bifilteredHomotopic_refl {X Y : Bifiltered C} (f : X ⟶ Y) :
    Bifiltered.Homotopic C f f :=
  ⟨fun _ _ ↦ Homotopy.refl _,
    fun _ _ _ _ _ _ ↦ by simp only [homOfLE_leOfHom, Homotopy.refl_hom, comp_zero, zero_comp],
    fun _ _ _ _ _ _ ↦ by simp only [homOfLE_leOfHom, Homotopy.refl_hom, comp_zero, zero_comp]⟩

/-- Bifiltered homotopy is symmetric: `-H` is again compatible with both families of
inclusions.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
theorem bifilteredHomotopic_symm {X Y : Bifiltered C} {f g : X ⟶ Y}
    (h : Bifiltered.Homotopic C f g) : Bifiltered.Homotopic C g f := by
  obtain ⟨H, hH₁, hH₂⟩ := h
  exact ⟨fun i j ↦ (H i j).symm,
    fun i i' hi j p q ↦ by
      simp only [Homotopy.symm_hom, Preadditive.comp_neg, Preadditive.neg_comp, hH₁ hi j p q],
    fun i j j' hj p q ↦ by
      simp only [Homotopy.symm_hom, Preadditive.comp_neg, Preadditive.neg_comp, hH₂ i hj p q]⟩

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

private lemma stepFun_map_cases {a b : (Fin 2)ᵒᵖ} (p : a ⟶ b) :
    IsIso ((stepFun K).map p) ∨ IsZero ((stepFun K).obj a) := by
  by_cases ha : unop a = 1
  · exact Or.inr (isZero_stepFun_obj K a ha)
  · refine Or.inl (isIso_stepFun_map K p (Opposite.unop_injective ?_))
    have hle : unop b ≤ unop a := leOfHom p.unop
    revert ha hle
    generalize unop a = x
    generalize unop b = y
    revert x y
    decide

private lemma mono_stepFun_map {a b : (Fin 2)ᵒᵖ} (p : a ⟶ b) : Mono ((stepFun K).map p) := by
  rcases stepFun_map_cases K p with h | h
  · infer_instance
  · exact mono_of_source_iso_zero _ h.isoZero

private lemma isSplitMono_stepFun_map_f {a b : (Fin 2)ᵒᵖ} (p : a ⟶ b) (n : ℤ) :
    IsSplitMono (((stepFun K).map p).f n) := by
  rcases stepFun_map_cases K p with h | h
  · exact inferInstanceAs (IsSplitMono ((HomologicalComplex.eval _ _ n).map _))
  · exact IsSplitMono.mk'
      { retraction := 0, id := ((HomologicalComplex.eval _ _ n).map_isZero h).eq_of_src _ _ }

private lemma injective_stepFun_obj (hK : ∀ n, Injective (K.X n)) (a : (Fin 2)ᵒᵖ) (n : ℤ) :
    Injective (((stepFun K).obj a).X n) := by
  by_cases ha : unop a = 1
  · exact ((HomologicalComplex.eval _ _ n).map_isZero (isZero_stepFun_obj K a ha)).injective
  · induction a with | op a => ?_
    obtain rfl : a = 0 := by revert ha; generalize a = x; revert x; decide
    exact hK n

/-- The two-step filtration of `K`: `F^i = K` for `i ≤ 0` and `F^i = 0` for `i > 0`. -/
noncomputable abbrev twoStep : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ :=
  stepIdx.monotone.functor.op ⋙ stepFun K

private lemma isFiniteFiltration_twoStep : IsFiniteFiltration C (twoStep K) :=
  ⟨fun _ _ _ ↦ mono_stepFun_map K _, 0, 1,
    fun i hi ↦ isIso_stepFun_map K _ (by
      dsimp only [Functor.op_obj, Monotone.functor_obj]
      rw [stepIdx_of_le hi, stepIdx_of_le bot_le]),
    fun i hi ↦ isZero_stepFun_obj K _ (stepIdx_of_ge hi)⟩

private lemma twoStep_obj_bot : (twoStep K).obj (op ⊥) = K := by
  change (stepFun K).obj (op (stepIdx ⊥)) = K
  rw [stepIdx_of_le bot_le]
  rfl

/-- The two-step filtration `F^i = K` (`i ≤ 0`), `F^i = 0` (`i > 0`) is an injective filtered
model exactly when `K` is bounded below with injective components. This gives an instance
(`K` a bounded below complex of injectives, the transition `0 ⟶ K` being degreewise split) and
an exclusion (any `K` with a non-injective component, read off the step `F^0 = K`).
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
theorem filtered_injectiveModel_twoStep_iff :
    Filtered.injectiveModel C ⟨⟨twoStep K, isFiniteFiltration_twoStep K⟩⟩ ↔
      CochainComplex.plus C K ∧ ∀ n, Injective (K.X n) := by
  constructor
  · rintro ⟨hp, hinj, -⟩
    refine ⟨(twoStep_obj_bot K).symm ▸ hp, fun n ↦ ?_⟩
    have := hinj (op ⊥) n
    rwa [twoStep_obj_bot] at this
  · rintro ⟨hp, hinj⟩
    exact ⟨(twoStep_obj_bot K) ▸ hp, fun i n ↦ injective_stepFun_obj K hinj _ n,
      fun _ _ _ n ↦ isSplitMono_stepFun_map_f K _ n⟩

/-- The bifiltration `X(i, j) = F^{max(i, j)}` of `K`, the two-step filtration in both
variables (so `X(i, j) = F^i ∩ F^j`). -/
noncomputable def twoStepBi : ℤ∞ᵒᵖ ⥤ ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ where
  obj i :=
    { obj := fun j ↦ (stepFun K).obj (op (stepIdx (max (unop i) (unop j))))
      map := fun g ↦
        (stepFun K).map (homOfLE (stepIdx.monotone (max_le_max le_rfl (leOfHom g.unop)))).op
      map_id := fun _ ↦ by rw [← (stepFun K).map_id]; exact stepFun_map_eq K _ _
      map_comp := fun _ _ ↦ by rw [← (stepFun K).map_comp]; exact stepFun_map_eq K _ _ }
  map f :=
    { app := fun j ↦
        (stepFun K).map (homOfLE (stepIdx.monotone (max_le_max (leOfHom f.unop) le_rfl))).op
      naturality := fun _ _ _ ↦ by
        dsimp only
        rw [← (stepFun K).map_comp, ← (stepFun K).map_comp]
        exact stepFun_map_eq K _ _ }
  map_id _ := NatTrans.ext (funext fun _ ↦ by
    dsimp only [NatTrans.id_app]
    rw [← (stepFun K).map_id]
    exact stepFun_map_eq K _ _)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ by
    dsimp only [NatTrans.comp_app]
    rw [← (stepFun K).map_comp]
    exact stepFun_map_eq K _ _)

private lemma isPullback_stepFun {a b c d : (Fin 2)ᵒᵖ} (fst : a ⟶ c) (snd : a ⟶ b)
    (f : c ⟶ d) (g : b ⟶ d) (h : unop a = max (unop b) (unop c)) :
    IsPullback ((stepFun K).map fst) ((stepFun K).map snd) ((stepFun K).map f)
      ((stepFun K).map g) := by
  have sq : CommSq ((stepFun K).map fst) ((stepFun K).map snd) ((stepFun K).map f)
      ((stepFun K).map g) :=
    ⟨by rw [← (stepFun K).map_comp, ← (stepFun K).map_comp]; exact stepFun_map_eq K _ _⟩
  by_cases hac : a = c
  · have := isIso_stepFun_map K fst hac
    have := mono_stepFun_map K g
    exact IsPullback.of_horiz_isIso_mono sq
  · have hca : unop c ≤ unop a := leOfHom fst.unop
    have hdc : unop d ≤ unop c := leOfHom f.unop
    have key : unop a = unop b ∧ unop c = unop d := by
      have hac' : unop a ≠ unop c := fun e ↦ hac (Opposite.unop_injective e)
      revert hca hdc h hac'
      generalize unop a = x; generalize unop b = y; generalize unop c = z
      generalize unop d = w
      revert x y z w
      decide
    have := isIso_stepFun_map K snd (Opposite.unop_injective key.1)
    have := isIso_stepFun_map K f (Opposite.unop_injective key.2)
    exact IsPullback.of_vert_isIso sq

private lemma stepIdx_max_bot (i j : ℤ∞) (hi : i ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞)) :
    stepIdx (max ⊥ j) = stepIdx (max i j) := by
  rw [stepIdx.monotone.map_max, stepIdx.monotone.map_max, stepIdx_of_le hi,
    stepIdx_of_le bot_le]

private lemma isFiniteBifiltration_twoStepBi : IsFiniteBifiltration C (twoStepBi K) := by
  refine ⟨fun _ _ _ _ ↦ mono_stepFun_map K _, fun _ _ _ _ ↦ mono_stepFun_map K _,
    fun i i' h j j' h' ↦ isPullback_stepFun K _ _ _ _ ?_, 0, 1, fun i j hi ↦ ?_,
    fun i j hj ↦ ?_, fun i j hij ↦ isZero_stepFun_obj K _ ?_⟩
  · change stepIdx (max i' j') = max (stepIdx (max i' j)) (stepIdx (max i j'))
    rw [← stepIdx.monotone.map_max, max_max_max_comm, max_eq_left h, max_eq_right h']
  · exact isIso_stepFun_map K _ (congrArg op (stepIdx_max_bot i j hi).symm)
  · refine isIso_stepFun_map K _ (congrArg op ?_)
    change stepIdx (max i j) = stepIdx (max i ⊥)
    rw [max_comm i ⊥, max_comm i j]
    exact (stepIdx_max_bot j i hj).symm
  · exact stepIdx_of_ge (hij.elim (le_max_of_le_left ·) (le_max_of_le_right ·))

private lemma twoStepBi_obj_bot : ((twoStepBi K).obj (op ⊥)).obj (op ⊥) = K := by
  change (stepFun K).obj (op (stepIdx (max ⊥ ⊥))) = K
  rw [max_self, stepIdx_of_le bot_le]
  rfl

/-- The bifiltration `X(i, j) = F^{max(i, j)}` of `K` by its two-step filtration is an injective
bifiltered model exactly when `K` is bounded below with injective components: an instance
(`K` a bounded below complex of injectives, both families of transitions degreewise split) and
an exclusion (any `K` with a non-injective component).
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
theorem bifiltered_injectiveModel_twoStepBi_iff :
    Bifiltered.injectiveModel C ⟨⟨twoStepBi K, isFiniteBifiltration_twoStepBi K⟩⟩ ↔
      CochainComplex.plus C K ∧ ∀ n, Injective (K.X n) := by
  constructor
  · rintro ⟨hp, hinj, -, -⟩
    refine ⟨(twoStepBi_obj_bot K).symm ▸ hp, fun n ↦ ?_⟩
    have := hinj (op ⊥) (op ⊥) n
    rwa [twoStepBi_obj_bot] at this
  · rintro ⟨hp, hinj⟩
    exact ⟨(twoStepBi_obj_bot K) ▸ hp, fun _ _ n ↦ injective_stepFun_obj K hinj _ n,
      fun _ _ _ _ n ↦ isSplitMono_stepFun_map_f K _ n,
      fun _ _ _ _ n ↦ isSplitMono_stepFun_map_f K _ n⟩

end FilteredDerivedCategory.Sanity
