import Canon.AlgebraicTopology.Spectrum.Tame

open CategoryTheory CoordinateFree
open OnePoint Filter Topology

noncomputable section

namespace TameWidening.OfIsometry

section Smash

variable {P Q R : Type*}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

def smashExt (m : P × Q → R)
    (w : OnePoint P × OnePoint Q) : OnePoint R :=
  w.1.elim ∞ fun x =>
    w.2.elim ∞ fun y => (m (x, y) : OnePoint R)

theorem continuous_smashExt
    {m : P × Q → R} (hm : Continuous m)
    (box : ∀ S : Set R, IsClosed S → IsCompact S →
      ∃ (L : Set P) (M : Set Q), IsClosed L ∧ IsCompact L ∧
        IsClosed M ∧ IsCompact M ∧ m ⁻¹' S ⊆ L ×ˢ M) :
    Continuous (smashExt m) := by
  -- At a point with an infinite coordinate the map tends to infinity.
  have away : ∀ w : OnePoint P × OnePoint Q, (w.1 = ∞ ∨ w.2 = ∞) →
      Tendsto (smashExt m) (𝓝 w) (𝓝 ∞) := by
    intro w hw
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro S ⟨clS, cpS⟩
    obtain ⟨L, M, clL, cpL, clM, cpM, sub⟩ := box S clS cpS
    have closedL : IsClosed (OnePoint.some '' L : Set (OnePoint P)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨clL, cpL⟩)
    have closedM : IsClosed (OnePoint.some '' M : Set (OnePoint Q)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨clM, cpM⟩)
    have out : w ∉ (OnePoint.some '' L : Set (OnePoint P)) ×ˢ
        (OnePoint.some '' M : Set (OnePoint Q)) := by
      rintro ⟨⟨x, -, hx⟩, ⟨y, -, hy⟩⟩
      rcases hw with e | e
      · exact OnePoint.coe_ne_infty x (hx.trans e)
      · exact OnePoint.coe_ne_infty y (hy.trans e)
    filter_upwards [(closedL.prod closedM).isOpen_compl.mem_nhds out] with ⟨i, j⟩ hij
    induction i using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      induction j using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨m (x, y), fun hS => ?_, rfl⟩
        have both := sub hS
        exact hij (Set.mk_mem_prod ⟨x, both.1, rfl⟩ ⟨y, both.2, rfl⟩)
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨i, j⟩ := w
  induction i using OnePoint.rec with
  | infty => exact away (∞, j) (Or.inl rfl)
  | coe x =>
    induction j using OnePoint.rec with
    | infty => exact away ((x : OnePoint P), ∞) (Or.inr rfl)
    | coe y =>
      have finite := (continuous_coe.comp hm).tendsto (x, y)
      rw [nhds_prod_eq] at finite
      unfold ContinuousAt
      rw [nhds_prod_eq, nhds_coe_eq, nhds_coe_eq, prod_map_map_eq]
      exact tendsto_map'_iff.2 finite

omit [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R] in
theorem factorsThrough_smashExt
    {m : P × Q → R} (inj : Function.Injective m)
    {S : Type*} (g : OnePoint P × OnePoint Q → S) (c : S)
    (edge : ∀ w, (w.1 = ∞ ∨ w.2 = ∞) → g w = c) :
    Function.FactorsThrough g
      (smashExt m) := by
  have atInf : ∀ w, smashExt m w = ∞ → g w = c := by
    rintro ⟨i, j⟩ e
    refine edge _ ?_
    induction i using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe x =>
      induction j using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y => exact (OnePoint.coe_ne_infty (m (x, y)) e).elim
  have atFin : ∀ (w : OnePoint P × OnePoint Q) (z : R), smashExt m w = (z : OnePoint R) →
      ∃ (x : P) (y : Q), w = ((x : OnePoint P), (y : OnePoint Q)) ∧ m (x, y) = z := by
    rintro ⟨i, j⟩ z e
    induction i using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty z e.symm).elim
    | coe x =>
      induction j using OnePoint.rec with
      | infty => exact (OnePoint.coe_ne_infty z e.symm).elim
      | coe y =>
        have lifted : (m (x, y) : OnePoint R) = (z : OnePoint R) := e
        exact ⟨x, y, rfl, OnePoint.coe_injective lifted⟩
  intro v w e
  obtain ⟨z, hz⟩ : ∃ z, smashExt m w = z := ⟨_, rfl⟩
  rw [hz] at e
  induction z using OnePoint.rec with
  | infty => exact (atInf v e).trans (atInf w hz).symm
  | coe r =>
    obtain ⟨x, y, rfl, h₁⟩ := atFin v r e
    obtain ⟨x', y', rfl, h₂⟩ := atFin w r hz
    have same : (x, y) = (x', y') := inj (h₁.trans h₂.symm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rfl

end Smash

section Family

variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (A B : (IndexingSet.univ : IndexingSet E)) (hAB : A.1 ≤ B.1)

def addMap : ↥(B.1ᗮ) × ↥(B.1 ⊓ A.1ᗮ) → ↥(A.1ᗮ) := fun w =>
  ⟨w.2 + w.1,
    add_mem w.2.2.2 (Submodule.orthogonal_le hAB w.1.2)⟩

omit [FiniteDimensional ℝ E] in
theorem continuous_addMap : Continuous (addMap A B hAB) := by
  have sumCts : Continuous
      fun w : ↥(B.1ᗮ) × ↥(B.1 ⊓ A.1ᗮ) => (w.2 : E) + (w.1 : E) := by
    refine Continuous.add ?_ ?_
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_subtype_val.comp continuous_fst
  exact Continuous.subtype_mk sumCts _

omit [FiniteDimensional ℝ E] in
theorem injective_addMap : Function.Injective (addMap A B hAB) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ e
  have sums : (q : E) + p = q' + p' := congrArg Subtype.val e
  have moved : (p' : E) - p = q - q' :=
    sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans sums.symm)
  have inPerp : (p' : E) - p ∈ B.1ᗮ := sub_mem p'.2 p.2
  have inB : (p' : E) - p ∈ B.1 := by
    rw [moved]
    exact sub_mem q.2.1 q'.2.1
  have vanish : (p' : E) - p = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal inB inPerp)
  have hp : p = p' := Subtype.ext (sub_eq_zero.1 vanish).symm
  subst hp
  have hq : q = q' := Subtype.ext (add_right_cancel sums)
  rw [hq]

theorem addMap_proper (S : Set ↥(A.1ᗮ))
    (_clS : IsClosed S) (cpS : IsCompact S) :
    ∃ (L : Set ↥(B.1ᗮ)) (M : Set ↥(B.1 ⊓ A.1ᗮ)), IsClosed L ∧
      IsCompact L ∧ IsClosed M ∧ IsCompact M ∧
      addMap A B hAB ⁻¹' S ⊆ L ×ˢ M := by
  obtain ⟨rad, hrad⟩ := cpS.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 rad, Metric.closedBall 0 rad,
    Metric.isClosed_closedBall, isCompact_closedBall _ _,
    Metric.isClosed_closedBall, isCompact_closedBall _ _, fun w hw => ?_⟩
  obtain ⟨p, q⟩ := w
  have bound : ‖(q : E) + p‖ ≤ rad := by
    have inBall := hrad hw
    rw [mem_closedBall_zero_iff] at inBall
    exact inBall
  -- A leg of a right triangle is no longer than the hypotenuse.
  have leg : ∀ x y s : ℝ, s * s = x * x + y * y → 0 ≤ x → 0 ≤ s → x ≤ s :=
    fun x y s e hx hs =>
      (mul_self_le_mul_self_iff hx hs).2 (by linarith [mul_self_nonneg y])
  have pyth : ‖(q : E) + p‖ * ‖(q : E) + p‖
      = ‖(q : E)‖ * ‖(q : E)‖ + ‖(p : E)‖ * ‖(p : E)‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real <|
      Submodule.inner_right_of_mem_orthogonal q.2.1 p.2
  have hq : ‖(q : E)‖ ≤ rad :=
    (leg _ _ _ pyth (norm_nonneg _) (norm_nonneg _)).trans bound
  have hp : ‖(p : E)‖ ≤ rad :=
    (leg _ _ _ (pyth.trans (add_comm _ _)) (norm_nonneg _) (norm_nonneg _)).trans bound
  refine Set.mk_mem_prod ?_ ?_
  · rw [mem_closedBall_zero_iff]
    exact hp
  · rw [mem_closedBall_zero_iff]
    exact hq

def sphereAdd :
    C(OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ),
      OnePoint ↥(A.1ᗮ)) where
  toFun := smashExt (addMap A B hAB)
  continuous_toFun :=
    continuous_smashExt (continuous_addMap A B hAB) (addMap_proper A B hAB)

theorem surjective_sphereAdd : Function.Surjective (sphereAdd A B hAB) := by
  intro c
  induction c using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe x =>
    obtain ⟨y, yB, z, zB, hx⟩ := B.1.exists_add_mem_mem_orthogonal (x : E)
    have yA : y ∈ A.1ᗮ := by
      have diff : (x : E) - z ∈ A.1ᗮ :=
        sub_mem x.2 (Submodule.orthogonal_le hAB zB)
      rwa [hx, add_sub_cancel_right] at diff
    refine ⟨(OnePoint.some ⟨z, zB⟩, OnePoint.some ⟨y, yB, yA⟩), ?_⟩
    exact congrArg OnePoint.some (Subtype.ext hx.symm)

theorem isQuotientMap_sphereAdd : IsQuotientMap (sphereAdd A B hAB) := by
  have cts := (sphereAdd A B hAB).continuous
  refine IsClosedMap.isQuotientMap ?_ cts ?_
  · exact cts.isClosedMap
  · exact surjective_sphereAdd A B hAB

end Family

section Cofree

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

def topIdx :
    (IndexingSet.univ : IndexingSet U) :=
  ⟨⊤,
    show FiniteDimensional ℝ (⊤ : Submodule ℝ U) from
      inferInstance⟩

theorem le_topIdx
    (A : (IndexingSet.univ : IndexingSet U)) : A.1 ≤ (topIdx (U := U)).1 := le_top

instance subsingleton_topIdx_orthogonal : Subsingleton ↥((topIdx (U := U)).1ᗮ) := by
  have vanish : ∀ c : U, c ∈ (⊤ : Submodule ℝ U)ᗮ → c = 0 := by
    intro c hc
    rwa [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hc
  refine ⟨fun p q => Subtype.ext ?_⟩
  exact (vanish p p.2).trans (vanish q q.2).symm

instance discrete_topIdx_sphere : DiscreteTopology
    (OnePoint ↥((topIdx (U := U)).1ᗮ)) := by
  haveI : Finite (OnePoint ↥((topIdx (U := U)).1ᗮ)) := by
    change Finite (Option _)
    infer_instance
  infer_instance

theorem sphereAdd_infty_right
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1) (c : OnePoint ↥(B.1ᗮ)) :
    sphereAdd A B hAB (c, ∞) = ∞ := by
  induction c using OnePoint.rec <;> rfl

variable {T : Type} [TopologicalSpace T]
variable (t₀ : T)

def cofreeAux
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(A.1ᗮ)) t₀ ×
        OnePoint ↥(B.1 ⊓ A.1ᗮ)) × OnePoint ↥(B.1ᗮ), T) where
  toFun w := w.1.1.1 (sphereAdd A B hAB (w.2, w.1.2))
  continuous_toFun := continuous_eval.comp <|
    (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)).prodMk <|
        (sphereAdd A B hAB).continuous.comp <|
          continuous_snd.prodMk (continuous_snd.comp continuous_fst)

variable (U) in
def cofreePre :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U) where
  space A :=
    ContinuousMap.BasedMap (∞ : OnePoint ↥(A.1ᗮ)) t₀
  base _ :=
    ⟨ContinuousMap.const _ t₀, rfl⟩
  structureMap A B hAB :=
    { toFun := fun w => ⟨(cofreeAux t₀ A B hAB).curry w, w.1.2⟩
      continuous_toFun :=
        Continuous.subtype_mk (cofreeAux t₀ A B hAB).curry.continuous _ }
  structureMap_base _ _ _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => rfl
  structureMap_infty A B hAB f := by
    refine Subtype.ext (ContinuousMap.ext fun c => ?_)
    have step : f.1 (sphereAdd A B hAB (c, ∞)) = t₀ := by
      rw [sphereAdd_infty_right]
      exact f.2
    exact step
  structureMap_self A f := by
    have unit : ∀ c : OnePoint ↥(A.1ᗮ),
        sphereAdd A A le_rfl (c, OnePoint.some 0) = c := by
      intro c
      induction c using OnePoint.rec with
      | infty => rfl
      | coe x => exact congrArg OnePoint.some (Subtype.ext (zero_add (x : U)))
    refine Subtype.ext (ContinuousMap.ext fun c => ?_)
    have step : f.1 (sphereAdd A A le_rfl (c, OnePoint.some 0)) = f.1 c :=
      congrArg f.1 (unit c)
    exact step
  structureMap_trans _ _ _ _ _ f p q := by
    refine Subtype.ext (ContinuousMap.ext fun c => ?_)
    induction c using OnePoint.rec with
    | infty => rfl
    | coe x =>
      exact congrArg f.1 <| congrArg OnePoint.some <|
        Subtype.ext (add_assoc (p : U) q x).symm

def cofreeInvAux
    (A B : (IndexingSet.univ : IndexingSet U))
    (_hAB : A.1 ≤ B.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      ((cofreePre U t₀).base B)) :
    C(OnePoint ↥(B.1ᗮ) ×
      OnePoint ↥(B.1 ⊓ A.1ᗮ), T) where
  toFun w := (k.1 w.2).1 w.1
  continuous_toFun := continuous_eval.comp <|
    (continuous_subtype_val.comp
      (k.1.continuous.comp continuous_snd)).prodMk continuous_fst

theorem cofreeInvAux_factors
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      ((cofreePre U t₀).base B)) :
    Function.FactorsThrough
      (cofreeInvAux t₀ A B hAB k) (sphereAdd A B hAB) := by
  have edge : ∀ w : OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ),
      (w.1 = ∞ ∨ w.2 = ∞) → cofreeInvAux t₀ A B hAB k w = t₀ := by
    rintro ⟨c, d⟩ (hc | hd)
    · obtain rfl : c = ∞ := hc
      exact (k.1 d).2
    · obtain rfl : d = ∞ := hd
      have based := congrArg (fun r : (cofreePre U t₀).space B => r.1 c) k.2
      exact based
  exact factorsThrough_smashExt (injective_addMap A B hAB)
    (fun w => cofreeInvAux t₀ A B hAB k w) t₀ edge

def cofreeInv
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      ((cofreePre U t₀).base B)) :
    (cofreePre U t₀).space A :=
  ⟨(isQuotientMap_sphereAdd A B hAB).lift _
      (cofreeInvAux_factors t₀ A B hAB k),
    (DFunLike.congr_fun
      ((isQuotientMap_sphereAdd A B hAB).lift_comp _
        (cofreeInvAux_factors t₀ A B hAB k))
      (∞, ∞)).trans (k.1 ∞).2⟩

theorem cofreeInv_apply
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      ((cofreePre U t₀).base B))
    (w : OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ)) :
    (cofreeInv t₀ A B hAB k).1 (sphereAdd A B hAB w) = (k.1 w.2).1 w.1 := by
  have descends :=
    (isQuotientMap_sphereAdd A B hAB).lift_comp _
      (cofreeInvAux_factors t₀ A B hAB k)
  have pointwise := DFunLike.congr_fun descends w
  exact pointwise

theorem continuous_cofreeInv
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1) : Continuous (cofreeInv t₀ A B hAB) := by
  -- Properness of `sphereAdd` makes its product with an identity map a quotient map.
  have quot : IsQuotientMap (Prod.map
      (id : ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
        ((cofreePre U t₀).base B) → _)
      ⇑(sphereAdd A B hAB)) := by
    have cts := (sphereAdd A B hAB).continuous
    refine IsClosedMap.isQuotientMap ?_ ?_ ?_
    · exact (isProperMap_id.prodMap cts.isProperMap).isClosedMap
    · exact continuous_id.prodMap cts
    · exact Function.surjective_id.prodMap (surjective_sphereAdd A B hAB)
  have inner : Continuous fun w :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
        ((cofreePre U t₀).base B) ×
      (OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ)) => w.1.1 w.2.2 :=
    continuous_eval.comp <|
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)
  have outer : Continuous fun w :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
        ((cofreePre U t₀).base B) ×
      (OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ)) => (w.1.1 w.2.2).1 w.2.1 :=
    continuous_eval.comp <|
      (continuous_subtype_val.comp inner).prodMk
        (continuous_fst.comp continuous_snd)
  refine Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  refine quot.continuous_iff.2 ?_
  exact outer.congr fun w => (cofreeInv_apply t₀ A B hAB w.1 w.2).symm

theorem cofreePre_isSpectrum :
    (cofreePre U t₀).IsSpectrum := by
  intro A B hAB
  have back : Function.LeftInverse (cofreeInv t₀ A B hAB)
      ((cofreePre U t₀).adjointStructureMap A B hAB) := by
    intro f
    refine Subtype.ext (ContinuousMap.ext fun c => ?_)
    obtain ⟨w, rfl⟩ := surjective_sphereAdd A B hAB c
    exact cofreeInv_apply t₀ A B hAB _ w
  have forth : Function.RightInverse (cofreeInv t₀ A B hAB)
      ((cofreePre U t₀).adjointStructureMap A B hAB) := by
    intro k
    exact Subtype.ext (ContinuousMap.ext fun d => Subtype.ext
      (ContinuousMap.ext fun c => cofreeInv_apply t₀ A B hAB k (c, d)))
  let e : (cofreePre U t₀).space A ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
        ((cofreePre U t₀).base B) :=
    { toFun :=
        (cofreePre U t₀).adjointStructureMap A B hAB
      invFun := cofreeInv t₀ A B hAB
      left_inv := back
      right_inv := forth
      continuous_toFun := Continuous.subtype_mk
        ((cofreePre U t₀).structureMap A B hAB).curry.continuous _
      continuous_invFun :=
        continuous_cofreeInv t₀ A B hAB }
  exact e.isHomeomorph

variable (U) in
def cofreeSpectrum :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U) :=
  ⟨cofreePre U t₀,
    cofreePre_isSpectrum t₀⟩

def ev0 :
    C((cofreePre U t₀).space topIdx, T) where
  toFun f := f.1 (OnePoint.some 0)
  continuous_toFun :=
    (continuous_eval_const _).comp continuous_subtype_val

variable (U) in
def topEmb :
    C(T, (cofreePre U t₀).space topIdx) where
  toFun x :=
    ⟨⟨fun i => i.elim t₀ fun _ => x, continuous_of_discreteTopology⟩, rfl⟩
  continuous_toFun := by
    let whole : C(T × OnePoint ↥((topIdx (U := U)).1ᗮ), T) :=
      { toFun := fun w => w.2.elim t₀ fun _ => w.1
        continuous_toFun := by
          refine continuous_prod_of_discrete_right.2 fun i => ?_
          induction i using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ => exact continuous_id }
    exact Continuous.subtype_mk whole.curry.continuous _

theorem topEmb_ev0 (f : (cofreePre U t₀).space topIdx) :
    topEmb U t₀ (ev0 t₀ f) = f := by
  refine Subtype.ext (ContinuousMap.ext fun i => ?_)
  induction i using OnePoint.rec with
  | infty => exact f.2.symm
  | coe q =>
    obtain rfl : q = 0 := Subsingleton.elim q 0
    rfl

end Cofree

section TopLift

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

variable {M : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
  {N : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}

theorem hom_ext_top {a b : M ⟶ N.obj}
    (agree : ∀ x, a.map topIdx x = b.map topIdx x) : a = b := by
  refine Prespectrum.Hom.ext <| funext fun A =>
    ContinuousMap.ext fun x => ?_
  have levels : ∀ i,
      N.obj.structureMap A topIdx (le_topIdx A) (a.map A x, i) =
        N.obj.structureMap A topIdx (le_topIdx A) (b.map A x, i) := by
    intro i
    have viaA := a.map_structureMap A topIdx (le_topIdx A) (x, i)
    have viaB := b.map_structureMap A topIdx (le_topIdx A) (x, i)
    exact viaA.symm.trans ((agree _).trans viaB)
  refine (N.property A topIdx (le_topIdx A)).injective <|
    Subtype.ext <| ContinuousMap.ext fun i => ?_
  exact levels i

variable (u : C(M.space topIdx, N.obj.space topIdx))
  (hu : u (M.base topIdx) = N.obj.base topIdx)

def topLiftMap (A : (IndexingSet.univ : IndexingSet U)) :
    C(M.space A, N.obj.space A) where
  toFun x := (N.property A topIdx (le_topIdx A)).homeomorph.symm
    ⟨u.comp (M.adjointStructureMap A topIdx (le_topIdx A) x).1,
      (congrArg u (M.structureMap_infty A topIdx (le_topIdx A) x)).trans hu⟩
  continuous_toFun := by
    have curried := (M.structureMap A topIdx (le_topIdx A)).curry.continuous
    have pushed := (ContinuousMap.continuous_postcomp u).comp curried
    exact (N.property A topIdx (le_topIdx A)).homeomorph.symm.continuous.comp
      (pushed.subtype_mk _)

theorem topLiftMap_spec (A : (IndexingSet.univ : IndexingSet U))
    (x : M.space A) (i) :
    N.obj.structureMap A topIdx (le_topIdx A) (topLiftMap u hu A x, i) =
      u (M.structureMap A topIdx (le_topIdx A) (x, i)) :=
  congrArg (fun r => r.1 i) <|
    (N.property A topIdx (le_topIdx A)).homeomorph.apply_symm_apply _

theorem topLiftMap_base (A : (IndexingSet.univ : IndexingSet U)) :
    topLiftMap u hu A (M.base A) = N.obj.base A := by
  have levels : ∀ i,
      N.obj.structureMap A topIdx (le_topIdx A) (topLiftMap u hu A (M.base A), i) =
        N.obj.structureMap A topIdx (le_topIdx A) (N.obj.base A, i) := by
    intro i
    calc
      _ = u (M.structureMap A topIdx (le_topIdx A) (M.base A, i)) :=
        topLiftMap_spec u hu A (M.base A) i
      _ = u (M.base topIdx) :=
        congrArg u (M.structureMap_base A topIdx (le_topIdx A) i)
      _ = N.obj.base topIdx := hu
      _ = _ := (N.obj.structureMap_base A topIdx (le_topIdx A) i).symm
  refine (N.property A topIdx (le_topIdx A)).injective <|
    Subtype.ext <| ContinuousMap.ext fun i => ?_
  exact levels i

def topLift : M ⟶ N.obj where
  map := topLiftMap u hu
  map_base := topLiftMap_base u hu
  map_structureMap A B hAB w := by
    obtain ⟨x, j⟩ := w
    have levels : ∀ i,
        N.obj.structureMap B topIdx (le_topIdx B)
            (topLiftMap u hu B (M.structureMap A B hAB (x, j)), i) =
          N.obj.structureMap B topIdx (le_topIdx B)
            (N.obj.structureMap A B hAB (topLiftMap u hu A x, j), i) := by
      intro i
      refine (topLiftMap_spec u hu B _ i).trans ?_
      induction j using OnePoint.rec with
      | infty =>
        rw [M.structureMap_infty, N.obj.structureMap_infty,
          M.structureMap_base, N.obj.structureMap_base]
        exact hu
      | coe p =>
        induction i using OnePoint.rec with
        | infty =>
          rw [M.structureMap_infty, N.obj.structureMap_infty]
          exact hu
        | coe q =>
          rw [M.structureMap_trans, N.obj.structureMap_trans]
          exact (topLiftMap_spec u hu A x _).symm
    refine (N.property B topIdx (le_topIdx B)).injective <|
      Subtype.ext <| ContinuousMap.ext fun i => ?_
    exact levels i

end TopLift

section ShiftDesuspension

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

instance discrete_sphereZero :
    DiscreteTopology (Sphere 0) := by
  haveI : Finite (Sphere 0) :=
    inferInstanceAs (Finite (Option _))
  infer_instance

def sdLevel
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1) :
    C(OnePoint ↥(B.1 ⊓ A.1ᗮ),
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space B) where
  toFun j :=
    ⟨((sphereAdd A B hAB).comp ContinuousMap.prodSwap).curry j, rfl⟩
  continuous_toFun := by
    have cts :=
      ((sphereAdd A B hAB).comp ContinuousMap.prodSwap).curry.continuous
    exact Continuous.subtype_mk cts _

theorem sdLevel_infty
    (A B : (IndexingSet.univ : IndexingSet U))
    (hAB : A.1 ≤ B.1) :
    sdLevel A B hAB ∞ =
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base B := by
  refine Subtype.ext (ContinuousMap.ext fun i => ?_)
  exact sphereAdd_infty_right A B hAB i

def sdUnit
    (A : (IndexingSet.univ : IndexingSet U)) :
    ShiftDesuspensionHom A (∞ : Sphere 0)
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))) where
  map B hAB :=
    { toFun := fun w =>
        w.2.elim ((cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base B)
          fun _ => sdLevel A B hAB w.1
      continuous_toFun := by
        refine continuous_prod_of_discrete_right.2 fun o => ?_
        induction o using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ => exact (sdLevel A B hAB).continuous }
  map_infty B hAB o := by
    induction o using OnePoint.rec with
    | infty => rfl
    | coe _ => exact sdLevel_infty A B hAB
  map_base _ _ _ := rfl
  map_structureMap B C hAB hBC p q o := by
    induction o using OnePoint.rec with
    | infty =>
      have fixed :=
        (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).structureMap_base B C hBC
      exact (fixed _).symm
    | coe _ =>
      refine Subtype.ext (ContinuousMap.ext fun i => ?_)
      induction i using OnePoint.rec with
      | infty => rfl
      | coe l =>
        exact congrArg OnePoint.some (Subtype.ext (add_assoc (p : U) q l))

def sZeroOne : Sphere 0 :=
  OnePoint.some 0

theorem sdUnit_universal
    (A : (IndexingSet.univ : IndexingSet U))
    (N : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))
    (θ : ShiftDesuspensionHom A (∞ : Sphere 0) N.obj) :
    ∃! ψ : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ N,
      ∀ B hAB,
        (ψ.hom.map B).comp ((sdUnit A).map B hAB) = θ.map B hAB := by
  -- The top level consists of its base point and the image of `sdLevel`.
  have cover : ∀ f : (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space topIdx,
      f = (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base topIdx ∨
        ∃ j, f = sdLevel A topIdx (le_topIdx A) j := by
    intro f
    obtain ⟨i, rfl⟩ : ∃ i, topEmb U (∞ : OnePoint ↥(A.1ᗮ)) i = f :=
      ⟨ev0 _ f, topEmb_ev0 _ f⟩
    induction i using OnePoint.rec with
    | infty =>
      left
      refine Subtype.ext (ContinuousMap.ext fun l => ?_)
      induction l using OnePoint.rec <;> rfl
    | coe p =>
      right
      refine ⟨OnePoint.some ⟨p, Submodule.mem_top, p.2⟩, ?_⟩
      refine Subtype.ext (ContinuousMap.ext fun l => ?_)
      induction l using OnePoint.rec with
      | infty => rfl
      | coe q =>
        obtain rfl : q = 0 := Subsingleton.elim q 0
        exact congrArg OnePoint.some (Subtype.ext (add_zero (p : U)).symm)
  -- Level `topIdx` of `θ`, extended by the base point, is constant on fibres of `sphereAdd`.
  let F : C(OnePoint ↥((topIdx (U := U)).1ᗮ) ×
      OnePoint ↥((topIdx (U := U)).1 ⊓ A.1ᗮ), N.obj.space topIdx) :=
    { toFun := fun w => w.1.elim (N.obj.base topIdx)
        fun _ => θ.map topIdx (le_topIdx A) (w.2, sZeroOne)
      continuous_toFun := by
        refine continuous_prod_of_discrete_left.2 fun i => ?_
        induction i using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ =>
          have slot : Continuous fun j : OnePoint ↥((topIdx (U := U)).1 ⊓ A.1ᗮ) =>
              (j, sZeroOne) := continuous_id.prodMk continuous_const
          exact (θ.map topIdx (le_topIdx A)).continuous.comp slot }
  have edge : ∀ w : OnePoint ↥((topIdx (U := U)).1ᗮ) ×
        OnePoint ↥((topIdx (U := U)).1 ⊓ A.1ᗮ),
      (w.1 = ∞ ∨ w.2 = ∞) → F w = N.obj.base topIdx := by
    rintro ⟨i, j⟩ (hi | hj)
    · obtain rfl : i = ∞ := hi
      rfl
    · obtain rfl : j = ∞ := hj
      induction i using OnePoint.rec with
      | infty => rfl
      | coe _ => exact θ.map_infty topIdx (le_topIdx A) sZeroOne
  have factors : Function.FactorsThrough F (sphereAdd A topIdx (le_topIdx A)) :=
    factorsThrough_smashExt (injective_addMap A topIdx (le_topIdx A))
      (fun w => F w) (N.obj.base topIdx) edge
  have quot := isQuotientMap_sphereAdd A topIdx (le_topIdx A)
  have onPairs : ∀ w,
      quot.lift F factors (sphereAdd A topIdx (le_topIdx A) w) = F w := by
    intro w
    exact DFunLike.congr_fun (quot.lift_comp F factors) w
  let u := (quot.lift F factors).comp
    (ev0 (U := U) (∞ : OnePoint ↥(A.1ᗮ)))
  have hu : u ((cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base topIdx) =
      N.obj.base topIdx := onPairs (∞, ∞)
  have factored : ∀ B hAB,
      ((ObjectProperty.homMk (topLift u hu) :
          cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ N).hom.map B).comp
        ((sdUnit A).map B hAB) = θ.map B hAB := by
    intro B hAB
    refine ContinuousMap.ext ?_
    rintro ⟨j, o⟩
    induction o using OnePoint.rec with
    | infty =>
      exact (topLiftMap_base u hu B).trans (θ.map_base B hAB j).symm
    | coe l =>
      obtain rfl : l = 0 := Subsingleton.elim l 0
      have levels : ∀ i,
          N.obj.structureMap B topIdx (le_topIdx B)
              (topLiftMap u hu B (sdLevel A B hAB j), i) =
            N.obj.structureMap B topIdx (le_topIdx B)
              (θ.map B hAB (j, sZeroOne), i) := by
        intro i
        refine (topLiftMap_spec u hu B (sdLevel A B hAB j) i).trans ?_
        induction j using OnePoint.rec with
        | infty =>
          rw [sdLevel_infty, θ.map_infty, N.obj.structureMap_base,
            (cofreePre U _).structureMap_base]
          exact hu
        | coe p =>
          induction i using OnePoint.rec with
          | infty =>
            rw [N.obj.structureMap_infty, (cofreePre U _).structureMap_infty]
            exact hu
          | coe q =>
            rw [← θ.map_structureMap]
            have total : (p : U) + ((q : U) + 0) = ((p : U) + (q : U)) + 0 := by
              simp only [add_zero]
            refine (congrArg (quot.lift F factors) ?_).trans
              (onPairs (OnePoint.some 0, OnePoint.some
                ⟨(p : U) + (q : U), Submodule.mem_top,
                  add_mem p.2.2 (Submodule.orthogonal_le hAB q.2.2)⟩))
            refine congrArg OnePoint.some (Subtype.ext ?_)
            exact total
      refine (N.property B topIdx (le_topIdx B)).injective <|
        Subtype.ext <| ContinuousMap.ext fun i => ?_
      exact levels i
  -- Any solution has prescribed values on the image of `sdLevel`.
  have onSphere : ∀ ψ : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ N,
      (∀ B hAB, (ψ.hom.map B).comp ((sdUnit A).map B hAB) = θ.map B hAB) →
      ∀ j, ψ.hom.map topIdx (sdLevel A topIdx (le_topIdx A) j) =
        θ.map topIdx (le_topIdx A) (j, sZeroOne) := by
    intro ψ hψ j
    exact DFunLike.congr_fun (hψ topIdx (le_topIdx A)) (j, sZeroOne)
  refine ⟨ObjectProperty.homMk (topLift u hu), factored, ?_⟩
  intro ψ hψ
  refine ObjectProperty.hom_ext _ (hom_ext_top ?_)
  intro f
  obtain rfl | ⟨j, rfl⟩ := cover f
  · exact (ψ.hom.map_base topIdx).trans (topLiftMap_base u hu topIdx).symm
  · exact (onSphere ψ hψ j).trans (onSphere _ factored j).symm

end ShiftDesuspension

section Smash2

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

variable {R S : Type} [TopologicalSpace R] [TopologicalSpace S]
  (r₀ : R) (s₀ : S)

variable {J : Type} [TopologicalSpace J]
  (act : C(R × OnePoint J, S))
  (hleft : ∀ j, act (r₀, j) = s₀)
  (hright : ∀ r, act (r, ∞) = s₀)

theorem topEmb_base :
    topEmb U r₀ r₀ = (cofreePre U r₀).base topIdx := by
  refine Subtype.ext (ContinuousMap.ext fun i => ?_)
  induction i using OnePoint.rec <;> rfl

def cofreeSmashAux
    (A : (IndexingSet.univ : IndexingSet U)) :
    C(((cofreePre U r₀).space A × OnePoint J) ×
      OnePoint ↥(A.1ᗮ), S) where
  toFun w := act (w.1.1.1 w.2, w.1.2)
  continuous_toFun := act.continuous.comp <|
    (continuous_eval.comp <|
      (continuous_subtype_val.comp <|
        continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk <|
      continuous_snd.comp continuous_fst

def cofreeSmash :
    SpacePairingHom (cofreePre U r₀)
      (∞ : OnePoint J) (cofreePre U s₀) where
  map A :=
    { toFun := fun w => ⟨(cofreeSmashAux r₀ act A).curry w,
        (congrArg (fun r => act (r, w.2)) w.1.2).trans (hleft _)⟩
      continuous_toFun := Continuous.subtype_mk
        (cofreeSmashAux r₀ act A).curry.continuous _ }
  map_base_left _ j :=
    Subtype.ext <| ContinuousMap.ext fun _ => hleft j
  map_base_right _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => hright _
  map_structureMap _ _ _ _ _ := rfl

theorem cofreeSmash_universal
    (quot : IsQuotientMap act)
    (desc : ∀ {V : Type} (G : R × OnePoint J → V) (v : V),
      (∀ w : R × OnePoint J, (w.1 = r₀ ∨ w.2 = ∞) → G w = v) →
        Function.FactorsThrough G act)
    (N : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))
    (θ : SpacePairingHom (cofreePre U r₀) (∞ : OnePoint J) N.obj) :
    ∃! ψ : cofreeSpectrum U s₀ ⟶ N,
      ∀ A, (ψ.hom.map A).comp
        ((cofreeSmash r₀ s₀ act hleft hright).map A) = θ.map A := by
  -- Restrict level `topIdx` of `θ` along `topEmb`; the result is constant on fibres of `act`.
  let F : C(R × OnePoint J, N.obj.space topIdx) :=
    (θ.map topIdx).comp <|
      (topEmb U r₀).prodMap <| ContinuousMap.id _
  have edge : ∀ w : R × OnePoint J,
      (w.1 = r₀ ∨ w.2 = ∞) → F w = N.obj.base topIdx := by
    rintro ⟨r, j⟩ (hr | hj)
    · have based : topEmb U r₀ r = (cofreePre U r₀).base topIdx :=
        (congrArg (topEmb U r₀) hr).trans (topEmb_base r₀)
      exact (congrArg (fun f => θ.map topIdx (f, j)) based).trans
        (θ.map_base_left topIdx j)
    · obtain rfl : j = ∞ := hj
      exact θ.map_base_right topIdx (topEmb U r₀ r)
  have factors : Function.FactorsThrough F act :=
    desc F (N.obj.base topIdx) edge
  have onPairs : ∀ w, quot.lift F factors (act w) = F w := by
    intro w
    exact DFunLike.congr_fun (quot.lift_comp F factors) w
  have atBase : quot.lift F factors s₀ = N.obj.base topIdx :=
    calc quot.lift F factors s₀
        = quot.lift F factors (act (r₀, ∞)) :=
          congrArg (quot.lift F factors) (hright r₀).symm
      _ = F (r₀, ∞) := onPairs (r₀, ∞)
      _ = N.obj.base topIdx := edge (r₀, ∞) (Or.inr rfl)
  let u := (quot.lift F factors).comp (ev0 (U := U) s₀)
  have hu : u ((cofreePre U s₀).base topIdx) =
      N.obj.base topIdx := atBase
  have factored : ∀ A,
      ((ObjectProperty.homMk (topLift u hu) :
          cofreeSpectrum U s₀ ⟶ N).hom.map A).comp
        ((cofreeSmash r₀ s₀ act hleft hright).map A) = θ.map A := by
    intro A
    refine ContinuousMap.ext ?_
    rintro ⟨f, j⟩
    refine (N.property A topIdx (le_topIdx A)).injective <|
      Subtype.ext <| ContinuousMap.ext fun i => ?_
    have restored := topEmb_ev0 r₀
      ((cofreePre U r₀).structureMap A topIdx (le_topIdx A) (f, i))
    refine Eq.trans ?_
      (θ.map_structureMap A topIdx (le_topIdx A) (f, i) j)
    refine (topLiftMap_spec u hu A _ i).trans ?_
    refine (onPairs (ev0 r₀
      ((cofreePre U r₀).structureMap A topIdx (le_topIdx A) (f, i)), j)).trans ?_
    exact congrArg (fun r => θ.map topIdx (r, j)) restored
  -- Since `act` is surjective, `cofreeSmash` covers the top level.
  have cover : ∀ f : (cofreePre U s₀).space topIdx, ∃ w : R × OnePoint J,
      f = (cofreeSmash r₀ s₀ act hleft hright).map topIdx
        (topEmb U r₀ w.1, w.2) := by
    intro f
    obtain ⟨w, hw⟩ := quot.surjective (ev0 s₀ f)
    refine ⟨w, Subtype.ext (ContinuousMap.ext fun i => ?_)⟩
    induction i using OnePoint.rec with
    | infty => exact f.2.trans (hleft w.2).symm
    | coe q =>
      obtain rfl : q = 0 := Subsingleton.elim q 0
      exact hw.symm
  refine ⟨ObjectProperty.homMk (topLift u hu), factored, ?_⟩
  intro ψ hψ
  refine ObjectProperty.hom_ext _ (hom_ext_top ?_)
  intro f
  obtain ⟨w, rfl⟩ := cover f
  have one := DFunLike.congr_fun (hψ topIdx) (topEmb U r₀ w.1, w.2)
  have two := DFunLike.congr_fun (factored topIdx) (topEmb U r₀ w.1, w.2)
  exact one.trans two.symm

end Smash2

section Models

variable {X : Type} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

variable {Y : Type} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (emb : X →ₗᵢ[ℝ] Y)

open IndexingSet (mapIsometry)

variable (A B : (IndexingSet.univ : IndexingSet X)) (hAB : A.1 ≤ B.1)

def isoAdd :
    C(OnePoint ↥((mapIsometry emb B).1ᗮ) ×
        OnePoint ↥(B.1 ⊓ A.1ᗮ),
      OnePoint ↥((mapIsometry emb A).1ᗮ)) :=
  ContinuousMap.comp
    (sphereAdd (mapIsometry emb A) (mapIsometry emb B)
      (Submodule.map_mono hAB))
    ((ContinuousMap.id _).prodMap
      ⟨sphereHomeomorph emb A B,
        (sphereHomeomorph emb A B).continuous⟩)

omit [FiniteDimensional ℝ X] in
theorem isoAdd_factors {T : Type}
    (G : OnePoint ↥((mapIsometry emb B).1ᗮ) ×
      OnePoint ↥(B.1 ⊓ A.1ᗮ) → T)
    (c : T)
    (edge : ∀ w : OnePoint ↥((mapIsometry emb B).1ᗮ) ×
        OnePoint ↥(B.1 ⊓ A.1ᗮ),
      (w.1 = ∞ ∨ w.2 = ∞) → G w = c) :
    Function.FactorsThrough G
      (isoAdd emb A B hAB) := by
  -- Move `G` across the homeomorphism of spheres, where `sphereAdd` is a smash extension.
  have moved := factorsThrough_smashExt
    (injective_addMap (mapIsometry emb A) (mapIsometry emb B)
      (Submodule.map_mono hAB))
    (fun w => G (w.1, (sphereHomeomorph emb A B).symm w.2)) c (by
      rintro ⟨i, j⟩ (hi | hj)
      · exact edge _ (Or.inl hi)
      · obtain rfl : j = ∞ := hj
        exact edge _ (Or.inr rfl))
  rintro ⟨i, j⟩ ⟨i', j'⟩ e
  have key : G (i, (sphereHomeomorph emb A B).symm (sphereHomeomorph emb A B j)) =
      G (i', (sphereHomeomorph emb A B).symm (sphereHomeomorph emb A B j')) :=
    moved (a := (i, sphereHomeomorph emb A B j))
      (b := (i', sphereHomeomorph emb A B j')) e
  rw [(sphereHomeomorph emb A B).symm_apply_apply j,
    (sphereHomeomorph emb A B).symm_apply_apply j'] at key
  exact key

omit [FiniteDimensional ℝ X] in
theorem isQuotientMap_isoAdd :
    IsQuotientMap (isoAdd emb A B hAB) := by
  refine (isoAdd emb A B hAB).continuous.isClosedMap.isQuotientMap
    (isoAdd emb A B hAB).continuous ?_
  exact (surjective_sphereAdd _ _ _).comp <|
    Function.surjective_id.prodMap (sphereHomeomorph emb A B).surjective

def ofIsometrySZero :
    SpectrumFamily.OfIsometry.{0, 0, 0} emb (∞ : Sphere 0) where
  spectrum K :=
    cofreeSpectrum Y (∞ : OnePoint ↥((mapIsometry emb K).1ᗮ))
  rho K L hKL :=
    cofreeSmash
      (∞ : OnePoint ↥((mapIsometry emb L).1ᗮ))
      (∞ : OnePoint ↥((mapIsometry emb K).1ᗮ))
      (isoAdd emb K L hKL)
      (fun _ => rfl)
      (fun i => sphereAdd_infty_right _ _ _ i)
  rho_universal K L hKL N θ :=
    cofreeSmash_universal _ _ _ _ _
      (isQuotientMap_isoAdd emb K L hKL)
      (fun G c edge => isoAdd_factors emb K L hKL G c edge) N θ
  rho_self K _ r := by
    have fixed : ∀ z : OnePoint ↥((mapIsometry emb K).1ᗮ),
        isoAdd emb K K le_rfl (z, OnePoint.some 0) = z := by
      intro z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe y =>
        have total : emb 0 + (y : Y) = (y : Y) := by
          rw [map_zero, zero_add]
        refine congrArg OnePoint.some <| Subtype.ext ?_
        exact total
    refine Subtype.ext <| ContinuousMap.ext fun i => ?_
    exact fixed (r.1 i)
  rho_trans K L M hKL hLM _ r a b := by
    have mem : (a : X) + (b : X) ∈ M.1 ⊓ K.1ᗮ :=
      ⟨add_mem (hLM a.2.1) b.2.1,
        add_mem a.2.2 (Submodule.orthogonal_le hKL b.2.2)⟩
    have assoc : ∀ z : OnePoint ↥((mapIsometry emb M).1ᗮ),
        isoAdd emb K L hKL
            (isoAdd emb L M hLM (z, OnePoint.some b), OnePoint.some a) =
          isoAdd emb K M (hKL.trans hLM)
            (z, OnePoint.some ⟨(a : X) + (b : X), mem⟩) := by
      intro z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe y =>
        have total : emb (a : X) + (emb (b : X) + (y : Y)) =
            emb ((a : X) + (b : X)) + (y : Y) := by
          rw [map_add emb, add_assoc]
        refine congrArg OnePoint.some <| Subtype.ext ?_
        exact total
    refine Subtype.ext <| ContinuousMap.ext fun i => ?_
    exact assoc (r.1 i)
  unit K := sdUnit (mapIsometry emb K)
  unit_universal K := sdUnit_universal (mapIsometry emb K)
  rho_unit _ _ _ _ _ p a q o hq := by
    induction o using OnePoint.rec with
    | infty =>
      refine Subtype.ext <| ContinuousMap.ext fun _ => ?_
      rfl
    | coe _ =>
      refine Subtype.ext <| ContinuousMap.ext fun i => ?_
      induction i using OnePoint.rec with
      | infty => rfl
      | coe y =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change emb (a : X) + ((p : Y) + (y : Y)) = (q : Y) + (y : Y)
        rw [hq]
        abel

end Models

theorem rank_real : Module.rank ℝ ℝ = 1 := by
  simp only [Module.rank_self]

theorem not_isUniverse_real : ¬ IsUniverse ℝ := fun big =>
  Cardinal.one_lt_aleph0.ne (rank_real.symm.trans big.rank_eq_aleph0)

theorem not_isUniverse_plane : ¬ IsUniverse (EuclideanSpace ℝ (Fin 2)) := fun big =>
  (Module.rank_lt_aleph0 (R := ℝ) (EuclideanSpace ℝ (Fin 2))).ne
    big.rank_eq_aleph0

def lineIsometry :
    ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    LinearMap.toSpanSingleton ℝ _
      (EuclideanSpace.single 0 1)
  norm_map' x := by
    rw [LinearMap.toSpanSingleton_apply, norm_smul]
    rw [PiLp.norm_single, norm_one, mul_one]

def lineIsoFamily :
    SpectrumFamily.OfIsometry.{0, 0, 0}
      lineIsometry (∞ : Sphere 0) :=
  ofIsometrySZero lineIsometry

theorem lineIsoFamily_unit_ne_base :
    (lineIsoFamily.unit topIdx).map topIdx
        (le_topIdx _) (OnePoint.some 0, sZeroOne) ≠
      (lineIsoFamily.spectrum topIdx).obj.base topIdx := by
  intro same
  exact OnePoint.coe_ne_infty _ <|
    congrArg (fun g => g.1 (OnePoint.some 0)) same

end TameWidening.OfIsometry
