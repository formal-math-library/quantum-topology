import Canon.AlgebraicTopology.Spectrum.Tame

open CategoryTheory CoordinateFree
open OnePoint Filter Topology

noncomputable section

namespace TameWidening.FamilyCategory

section Smash

variable {P Q R : Type*}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

def smashExt (f : P × Q → R) (w : OnePoint P × OnePoint Q) : OnePoint R :=
  w.1.elim ∞ fun x => w.2.elim ∞ fun y => (f (x, y) : OnePoint R)

theorem continuous_smashExt {f : P × Q → R} (cf : Continuous f)
    (proper : ∀ L : Set R, IsClosed L → IsCompact L →
      ∃ (M : Set P) (N : Set Q), IsClosed M ∧ IsCompact M ∧
        IsClosed N ∧ IsCompact N ∧ f ⁻¹' L ⊆ M ×ˢ N) :
    Continuous (smashExt f) := by
  -- The extended map tends to infinity at every point of the wedge.
  have far : ∀ w : OnePoint P × OnePoint Q, w.1 = ∞ ∨ w.2 = ∞ →
      Tendsto (smashExt f) (𝓝 w) (𝓝 (∞ : OnePoint R)) := by
    rintro ⟨u, v⟩ hw
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun L hL => ?_
    obtain ⟨M, N, hM, hM', hN, hN', hsub⟩ := proper L hL.1 hL.2
    have main : ∀ z : OnePoint P × OnePoint Q,
        (z.1 ∈ ((↑) '' M : Set (OnePoint P))ᶜ ∨ z.2 ∈ ((↑) '' N : Set (OnePoint Q))ᶜ) →
          smashExt f z ∈ (OnePoint.some '' Lᶜ ∪ {∞} : Set (OnePoint R)) := by
      rintro ⟨c, d⟩ hz
      induction c using OnePoint.rec with
      | infty => exact Set.mem_union_right _ rfl
      | coe x =>
        induction d using OnePoint.rec with
        | infty => exact Set.mem_union_right _ rfl
        | coe y =>
          refine Or.inl ⟨f (x, y), fun hin => ?_, rfl⟩
          have both : (x, y) ∈ M ×ˢ N := hsub hin
          exact hz.elim (fun k => k ⟨x, both.1, rfl⟩) (fun k => k ⟨y, both.2, rfl⟩)
    rcases hw with hw | hw
    · obtain rfl : u = ∞ := hw
      have near : ((↑) '' M : Set (OnePoint P))ᶜ ∈ 𝓝 (∞ : OnePoint P) :=
        (isOpen_compl_image_coe.2 ⟨hM, hM'⟩).mem_nhds infty_notMem_image_coe
      filter_upwards [prod_mem_nhds near univ_mem] with z hz
      exact main z (Or.inl hz.1)
    · obtain rfl : v = ∞ := hw
      have near : ((↑) '' N : Set (OnePoint Q))ᶜ ∈ 𝓝 (∞ : OnePoint Q) :=
        (isOpen_compl_image_coe.2 ⟨hN, hN'⟩).mem_nhds infty_notMem_image_coe
      filter_upwards [prod_mem_nhds univ_mem near] with z hz
      exact main z (Or.inr hz.2)
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨u, v⟩
  induction u using OnePoint.rec with
  | infty => exact far (∞, v) (Or.inl rfl)
  | coe x =>
    induction v using OnePoint.rec with
    | infty => exact far ((x : OnePoint P), ∞) (Or.inr rfl)
    | coe y =>
      rw [ContinuousAt, nhds_prod_eq]
      rw [nhds_coe_eq, nhds_coe_eq, prod_map_map_eq, tendsto_map'_iff]
      rw [← nhds_prod_eq]
      exact (continuous_coe.comp cf).tendsto (x, y)

omit [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] in
theorem factorsThrough_smashExt {f : P × Q → R} (inj : Function.Injective f)
    {S : Type*} (g : OnePoint P × OnePoint Q → S) (s : S)
    (hg : ∀ w : OnePoint P × OnePoint Q, (w.1 = ∞ ∨ w.2 = ∞) → g w = s) :
    Function.FactorsThrough g (smashExt f) := by
  -- Only the wedge is sent to infinity, and `g` is constant there.
  have wedge : ∀ w : OnePoint P × OnePoint Q, smashExt f w = ∞ → g w = s := by
    rintro ⟨u, v⟩ hw
    refine hg _ ?_
    induction u using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe x =>
      induction v using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y => exact absurd hw (OnePoint.coe_ne_infty (f (x, y)))
  have pair : ∀ w : OnePoint P × OnePoint Q, smashExt f w ≠ ∞ →
      ∃ q : P × Q, w = ((q.1 : OnePoint P), (q.2 : OnePoint Q)) := by
    rintro ⟨u, v⟩ hw
    induction u using OnePoint.rec with
    | infty => exact (hw rfl).elim
    | coe x =>
      induction v using OnePoint.rec with
      | infty => exact (hw rfl).elim
      | coe y => exact ⟨(x, y), rfl⟩
  intro v w e
  by_cases h : smashExt f v = ∞
  · exact (wedge v h).trans (wedge w (e.symm.trans h)).symm
  · obtain ⟨q, rfl⟩ := pair v h
    obtain ⟨q', rfl⟩ := pair w fun k => h (e.trans k)
    have values : (f q : OnePoint R) = (f q' : OnePoint R) := e
    obtain rfl : q = q' := inj (OnePoint.coe_injective values)
    rfl

end Smash

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (A B : (IndexingSet.univ : IndexingSet E)) (hAB : A.1 ≤ B.1)

def addMap : ↥(B.1ᗮ) × ↥(B.1 ⊓ A.1ᗮ) → ↥(A.1ᗮ) :=
  fun z => ⟨z.2 + z.1, add_mem z.2.2.2 (Submodule.orthogonal_le hAB z.1.2)⟩

omit [FiniteDimensional ℝ E] in
theorem continuous_addMap : Continuous (addMap A B hAB) := by
  have total : Continuous fun z : ↥(B.1ᗮ) × ↥(B.1 ⊓ A.1ᗮ) => (z.2 : E) + (z.1 : E) :=
    Continuous.add (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  exact total.subtype_mk _

omit [FiniteDimensional ℝ E] in
theorem injective_addMap : Function.Injective (addMap A B hAB) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ e
  have total : (q : E) + p = q' + p' := congrArg Subtype.val e
  have swap : (q : E) - q' = p' - p := by
    rw [sub_eq_sub_iff_add_eq_add, total, add_comm]
  have inB : (q : E) - q' ∈ B.1 := sub_mem q.2.1 q'.2.1
  have perpB : (q : E) - q' ∈ B.1ᗮ := by
    rw [swap]
    exact sub_mem p'.2 p.2
  have vanish : (q : E) - q' = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal inB perpB)
  obtain rfl : q = q' := Subtype.ext (sub_eq_zero.1 vanish)
  obtain rfl : p = p' := Subtype.ext (add_left_cancel total)
  rfl

theorem addMap_proper (L : Set ↥(A.1ᗮ)) (_ : IsClosed L) (hL : IsCompact L) :
    ∃ (M : Set ↥(B.1ᗮ)) (N : Set ↥(B.1 ⊓ A.1ᗮ)), IsClosed M ∧ IsCompact M ∧
      IsClosed N ∧ IsCompact N ∧ addMap A B hAB ⁻¹' L ⊆ M ×ˢ N := by
  obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 r, Metric.closedBall 0 r,
    Metric.isClosed_closedBall, isCompact_closedBall 0 r,
    Metric.isClosed_closedBall, isCompact_closedBall 0 r, ?_⟩
  rintro ⟨p, q⟩ hpq
  have small := hr hpq
  rw [mem_closedBall_zero_iff] at small
  have bound : ‖(q : E) + p‖ ≤ r := small
  have inB : (q : E) ∈ B.1 := q.2.1
  have perpB : (p : E) ∈ B.1ᗮ := p.2
  -- The two summands are orthogonal, so neither is longer than their sum.
  have squares : ‖(q : E) + p‖ * ‖(q : E) + p‖ =
      ‖(q : E)‖ * ‖(q : E)‖ + ‖(p : E)‖ * ‖(p : E)‖ := by
    apply norm_add_sq_eq_norm_sq_add_norm_sq_real
    exact Submodule.inner_right_of_mem_orthogonal inB perpB
  have left : ‖(p : E)‖ ≤ ‖(q : E) + p‖ := by
    nlinarith [norm_nonneg ((q : E) + p), norm_nonneg (p : E), mul_self_nonneg ‖(q : E)‖]
  have right : ‖(q : E)‖ ≤ ‖(q : E) + p‖ := by
    nlinarith [norm_nonneg ((q : E) + p), norm_nonneg (q : E), mul_self_nonneg ‖(p : E)‖]
  refine Set.mem_prod.2 ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Submodule.coe_norm]
    exact left.trans bound
  · rw [mem_closedBall_zero_iff, Submodule.coe_norm]
    exact right.trans bound

def sphereAdd : C(OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ), OnePoint ↥(A.1ᗮ)) where
  toFun := smashExt (addMap A B hAB)
  continuous_toFun :=
    continuous_smashExt (continuous_addMap A B hAB) (addMap_proper A B hAB)

theorem surjective_sphereAdd : Function.Surjective (sphereAdd A B hAB) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe v =>
    obtain ⟨m, hm, n, hn, split⟩ := B.1.exists_add_mem_mem_orthogonal (v : E)
    have mA : m ∈ A.1ᗮ := by
      have hmn : m = (v : E) - n := eq_sub_of_add_eq split.symm
      rw [hmn]
      exact sub_mem v.2 (Submodule.orthogonal_le hAB hn)
    refine ⟨(OnePoint.some (⟨n, hn⟩ : ↥(B.1ᗮ)),
      OnePoint.some (⟨m, hm, mA⟩ : ↥(B.1 ⊓ A.1ᗮ))), ?_⟩
    exact congrArg OnePoint.some (Subtype.ext split.symm)

theorem isQuotientMap_sphereAdd : IsQuotientMap (sphereAdd A B hAB) :=
  IsClosedMap.isQuotientMap (sphereAdd A B hAB).continuous.isClosedMap
    (sphereAdd A B hAB).continuous (surjective_sphereAdd A B hAB)

end Family

section Cofree

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

def topIdx :
    (IndexingSet.univ : IndexingSet U) :=
  ⟨⊤, (inferInstance : FiniteDimensional ℝ (⊤ : Submodule ℝ U))⟩

theorem le_topIdx (M : (IndexingSet.univ : IndexingSet U)) :
    M.1 ≤ (topIdx (U := U)).1 :=
  (le_top : M.1 ≤ (⊤ : Submodule ℝ U))

instance subsingleton_topIdx_orthogonal : Subsingleton ↥((topIdx (U := U)).1ᗮ) := by
  have vanish (x : ↥((topIdx (U := U)).1ᗮ)) : (x : U) = 0 := by
    have hx : (x : U) ∈ (⊤ : Submodule ℝ U)ᗮ := x.2
    rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx
    exact hx
  exact ⟨fun x y => Subtype.ext ((vanish x).trans (vanish y).symm)⟩

instance discrete_topIdx_sphere :
    DiscreteTopology (OnePoint ↥((topIdx (U := U)).1ᗮ)) := by
  have : Finite (OnePoint ↥((topIdx (U := U)).1ᗮ)) :=
    inferInstanceAs (Finite (Option ↥((topIdx (U := U)).1ᗮ)))
  infer_instance

theorem sphereAdd_infty_right (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1)
    (s : OnePoint ↥(N.1ᗮ)) : sphereAdd M N hMN (s, ∞) = ∞ := by
  induction s using OnePoint.rec <;> rfl

variable {T : Type} [TopologicalSpace T]
variable (t₀ : T)

def cofreeAux (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1ᗮ)) t₀ × OnePoint ↥(N.1 ⊓ M.1ᗮ)) ×
      OnePoint ↥(N.1ᗮ), T) where
  toFun w := w.1.1.1 (sphereAdd M N hMN (w.2, w.1.2))
  continuous_toFun :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((sphereAdd M N hMN).continuous.comp (continuous_snd.prodMk
          (continuous_snd.comp continuous_fst))))

variable (U) in
def cofreePre :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U) where
  space M := ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1ᗮ)) t₀
  base := fun _ => ⟨ContinuousMap.const _ t₀, rfl⟩
  structureMap M N hMN :=
    ⟨fun w => ⟨(cofreeAux t₀ M N hMN).curry w, w.1.2⟩,
      (cofreeAux t₀ M N hMN).curry.continuous.subtype_mk _⟩
  structureMap_base := fun _ _ _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)
  structureMap_infty M N hMN g := Subtype.ext (ContinuousMap.ext fun x => by
    change g.1 (sphereAdd M N hMN (x, ∞)) = t₀
    rw [sphereAdd_infty_right M N hMN x]
    exact g.2)
  structureMap_self M g := Subtype.ext (ContinuousMap.ext fun x => by
    change g.1 (sphereAdd M M le_rfl (x, OnePoint.some 0)) = g.1 x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe m => exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (zero_add (m : U)))))
  structureMap_trans _ _ _ _ _ g c d := Subtype.ext (ContinuousMap.ext fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe m =>
      exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (add_assoc (c : U) d m).symm)))

def cofreeInvAux (M N : (IndexingSet.univ : IndexingSet U)) (_hMN : M.1 ≤ N.1)
    (ψ : ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ)) ((cofreePre U t₀).base N)) :
    C(OnePoint ↥(N.1ᗮ) × OnePoint ↥(N.1 ⊓ M.1ᗮ), T) where
  toFun w := (ψ.1 w.2).1 w.1
  continuous_toFun := continuous_eval.comp
    ((continuous_subtype_val.comp (ψ.1.continuous.comp continuous_snd)).prodMk continuous_fst)

theorem cofreeInvAux_factors (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1)
    (ψ : ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ)) ((cofreePre U t₀).base N)) :
    Function.FactorsThrough (cofreeInvAux t₀ M N hMN ψ) (sphereAdd M N hMN) := by
  refine factorsThrough_smashExt (injective_addMap M N hMN)
    (fun w => cofreeInvAux t₀ M N hMN ψ w) t₀ ?_
  rintro ⟨x, y⟩ (hx | hy)
  · obtain rfl : x = ∞ := hx
    exact (ψ.1 y).2
  · obtain rfl : y = ∞ := hy
    exact congrArg (fun k : (cofreePre U t₀).space N => k.1 x) ψ.2

def cofreeInv (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1)
    (ψ : ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ)) ((cofreePre U t₀).base N)) :
    (cofreePre U t₀).space M :=
  ⟨(isQuotientMap_sphereAdd M N hMN).lift (cofreeInvAux t₀ M N hMN ψ)
      (cofreeInvAux_factors t₀ M N hMN ψ),
    (DFunLike.congr_fun
      ((isQuotientMap_sphereAdd M N hMN).lift_comp (cofreeInvAux t₀ M N hMN ψ)
        (cofreeInvAux_factors t₀ M N hMN ψ)) (∞, ∞)).trans (ψ.1 ∞).2⟩

theorem cofreeInv_apply (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1)
    (ψ : ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ)) ((cofreePre U t₀).base N)) (w) :
    (cofreeInv t₀ M N hMN ψ).1 (sphereAdd M N hMN w) = (ψ.1 w.2).1 w.1 := by
  have descends := (isQuotientMap_sphereAdd M N hMN).lift_comp
    (cofreeInvAux t₀ M N hMN ψ) (cofreeInvAux_factors t₀ M N hMN ψ)
  exact DFunLike.congr_fun descends w

theorem continuous_cofreeInv (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1) :
    Continuous (cofreeInv t₀ M N hMN) := by
  -- `sphereAdd` is proper and onto, so it stays a quotient map after taking a product.
  have quot : IsQuotientMap (Prod.map id (sphereAdd M N hMN) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ)) ((cofreePre U t₀).base N) ×
        (OnePoint ↥(N.1ᗮ) × OnePoint ↥(N.1 ⊓ M.1ᗮ)) → _ × OnePoint ↥(M.1ᗮ)) :=
    (isProperMap_id.prodMap (sphereAdd M N hMN).continuous.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap (sphereAdd M N hMN).continuous)
      (Function.surjective_id.prodMap (surjective_sphereAdd M N hMN))
  refine Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  rw [quot.continuous_iff]
  exact (continuous_eval.comp
    ((continuous_subtype_val.comp
      (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd))).congr
    fun w => (cofreeInv_apply t₀ M N hMN w.1 w.2).symm

theorem cofreePre_isSpectrum :
    (cofreePre U t₀).IsSpectrum := by
  intro M N hMN
  let e : (cofreePre U t₀).space M ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ)) ((cofreePre U t₀).base N) :=
    { toFun := (cofreePre U t₀).adjointStructureMap M N hMN
      invFun := cofreeInv t₀ M N hMN
      left_inv := fun g => by
        refine Subtype.ext (ContinuousMap.ext fun x => ?_)
        obtain ⟨w, rfl⟩ := surjective_sphereAdd M N hMN x
        exact cofreeInv_apply t₀ M N hMN _ w
      right_inv := fun ψ => by
        refine Subtype.ext (ContinuousMap.ext fun y => Subtype.ext (ContinuousMap.ext fun x => ?_))
        exact cofreeInv_apply t₀ M N hMN ψ (x, y)
      continuous_toFun :=
        ((cofreePre U t₀).structureMap M N hMN).curry.continuous.subtype_mk _
      continuous_invFun := continuous_cofreeInv t₀ M N hMN }
  exact e.isHomeomorph

variable (U) in
def cofreeSpectrum :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U) :=
  ⟨cofreePre U t₀, cofreePre_isSpectrum (U := U) t₀⟩

def ev0 : C((cofreePre U t₀).space topIdx, T) where
  toFun g := g.1 (OnePoint.some 0)
  continuous_toFun := (continuous_eval_const _).comp continuous_subtype_val

variable (U) in
def topEmb :
    C(T, (cofreePre U t₀).space topIdx) where
  toFun y := ⟨⟨fun s => s.elim t₀ fun _ => y, continuous_of_discreteTopology⟩, rfl⟩
  continuous_toFun :=
    (ContinuousMap.curry ⟨fun w : T × OnePoint ↥((topIdx (U := U)).1ᗮ) =>
        w.2.elim t₀ fun _ => w.1,
      continuous_prod_of_discrete_right.2 fun s => by
        induction s using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ => exact continuous_id⟩).continuous.subtype_mk _

theorem topEmb_ev0 (r : (cofreePre U t₀).space topIdx) : topEmb U t₀ (ev0 t₀ r) = r := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty => exact r.2.symm
  | coe v =>
    rw [Subsingleton.elim v 0]
    rfl

end Cofree

section TopLift

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {D : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
variable {E : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}

theorem hom_ext_top {a b : D ⟶ E.obj}
    (agree : ∀ p, a.map topIdx p = b.map topIdx p) : a = b := by
  refine Prespectrum.Hom.ext ?_
  funext M
  refine ContinuousMap.ext fun p => ?_
  refine (E.property M topIdx (le_topIdx M)).injective <| Subtype.ext <|
    ContinuousMap.ext fun s => ?_
  calc E.obj.structureMap M topIdx (le_topIdx M) (a.map M p, s)
    _ = a.map topIdx (D.structureMap M topIdx (le_topIdx M) (p, s)) :=
      (a.map_structureMap M topIdx (le_topIdx M) (p, s)).symm
    _ = b.map topIdx (D.structureMap M topIdx (le_topIdx M) (p, s)) := agree _
    _ = E.obj.structureMap M topIdx (le_topIdx M) (b.map M p, s) :=
      b.map_structureMap M topIdx (le_topIdx M) (p, s)

variable (f : C(D.space topIdx, E.obj.space topIdx))
variable (hf : f (D.base topIdx) = E.obj.base topIdx)

def topLiftMap (M : (IndexingSet.univ : IndexingSet U)) :
    C(D.space M, E.obj.space M) where
  toFun p := ((E.property M topIdx (le_topIdx M)).homeomorph).symm
    ⟨f.comp (D.adjointStructureMap M topIdx (le_topIdx M) p).1,
      (congrArg f (D.structureMap_infty M topIdx (le_topIdx M) p)).trans hf⟩
  continuous_toFun := by
    have post := (ContinuousMap.continuous_postcomp f).comp
      (D.structureMap M topIdx (le_topIdx M)).curry.continuous
    exact ((E.property M topIdx (le_topIdx M)).homeomorph).symm.continuous.comp
      (post.subtype_mk _)

theorem topLiftMap_spec (M : (IndexingSet.univ : IndexingSet U)) (p : D.space M) (s) :
    E.obj.structureMap M topIdx (le_topIdx M) (topLiftMap f hf M p, s) =
      f (D.structureMap M topIdx (le_topIdx M) (p, s)) :=
  congrArg (fun ψ => ψ.1 s)
    (((E.property M topIdx (le_topIdx M)).homeomorph).apply_symm_apply _)

theorem topLiftMap_base (M : (IndexingSet.univ : IndexingSet U)) :
    topLiftMap f hf M (D.base M) = E.obj.base M := by
  refine (E.property M topIdx (le_topIdx M)).injective <| Subtype.ext <|
    ContinuousMap.ext fun s => ?_
  calc E.obj.structureMap M topIdx (le_topIdx M) (topLiftMap f hf M (D.base M), s)
    _ = f (D.structureMap M topIdx (le_topIdx M) (D.base M, s)) :=
      topLiftMap_spec f hf M (D.base M) s
    _ = f (D.base topIdx) := congrArg f (D.structureMap_base M topIdx (le_topIdx M) s)
    _ = E.obj.base topIdx := hf
    _ = E.obj.structureMap M topIdx (le_topIdx M) (E.obj.base M, s) :=
      (E.obj.structureMap_base M topIdx (le_topIdx M) s).symm

def topLift : D ⟶ E.obj where
  map := topLiftMap f hf
  map_base := topLiftMap_base f hf
  map_structureMap M N hMN w := by
    obtain ⟨p, s⟩ := w
    refine (E.property N topIdx (le_topIdx N)).injective <| Subtype.ext <|
      ContinuousMap.ext fun t => ?_
    change E.obj.structureMap N topIdx (le_topIdx N)
        (topLiftMap f hf N (D.structureMap M N hMN (p, s)), t) =
      E.obj.structureMap N topIdx (le_topIdx N)
        (E.obj.structureMap M N hMN (topLiftMap f hf M p, s), t)
    refine (topLiftMap_spec f hf N _ t).trans ?_
    induction s using OnePoint.rec with
    | infty =>
      rw [D.structureMap_infty, D.structureMap_base, hf, E.obj.structureMap_infty,
        E.obj.structureMap_base]
    | coe s =>
      induction t using OnePoint.rec with
      | infty => rw [D.structureMap_infty, hf, E.obj.structureMap_infty]
      | coe t =>
        rw [D.structureMap_trans, E.obj.structureMap_trans]
        exact (topLiftMap_spec f hf M p _).symm

end TopLift

section ShiftDesuspension

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

instance discrete_sphereZero :
    DiscreteTopology (Sphere 0) := by
  have hfin : Finite (Sphere 0) := inferInstanceAs (Finite (Option _))
  infer_instance

def sdLevel (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1) :
    C(OnePoint ↥(N.1 ⊓ M.1ᗮ), (cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).space N) where
  toFun p := ⟨((sphereAdd M N hMN).comp ContinuousMap.prodSwap).curry p, rfl⟩
  continuous_toFun :=
    ((sphereAdd M N hMN).comp ContinuousMap.prodSwap).curry.continuous.subtype_mk _

theorem sdLevel_infty (M N : (IndexingSet.univ : IndexingSet U)) (hMN : M.1 ≤ N.1) :
    sdLevel M N hMN ∞ = (cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).base N := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  exact sphereAdd_infty_right M N hMN s

def sdUnit (M : (IndexingSet.univ : IndexingSet U)) :
    ShiftDesuspensionHom M (∞ : Sphere 0)
      (cofreePre U (∞ : OnePoint ↥(M.1ᗮ))) where
  map N hMN := ⟨fun w => w.2.elim ((cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).base N)
      fun _ => sdLevel M N hMN w.1,
    continuous_prod_of_discrete_right.2 fun e => by
      induction e using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact (sdLevel M N hMN).continuous⟩
  map_infty N hMN e := by
    induction e using OnePoint.rec with
    | infty => rfl
    | coe _ => exact sdLevel_infty M N hMN
  map_base _ _ _ := rfl
  map_structureMap N L hMN hNL v w e := by
    induction e using OnePoint.rec with
    | infty =>
      exact ((cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).structureMap_base N L hNL _).symm
    | coe _ =>
      refine Subtype.ext (ContinuousMap.ext fun s => ?_)
      induction s using OnePoint.rec with
      | infty => rfl
      | coe s => exact congrArg OnePoint.some (Subtype.ext (add_assoc (v : U) w s))

def sZeroOne :
    Sphere 0 :=
  OnePoint.some 0

theorem sdUnit_universal (M : (IndexingSet.univ : IndexingSet U))
    (E : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))
    (j : ShiftDesuspensionHom M (∞ : Sphere 0) E.obj) :
    ∃! θ : cofreeSpectrum U (∞ : OnePoint ↥(M.1ᗮ)) ⟶ E,
      ∀ N hMN, (θ.hom.map N).comp ((sdUnit M).map N hMN) = j.map N hMN := by
  -- At the top index every point is the base point or comes from `sdLevel`.
  have cover : ∀ r : (cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).space topIdx,
      r = (cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).base topIdx ∨
        ∃ p, r = sdLevel M topIdx (le_topIdx M) p := by
    intro r
    rw [← topEmb_ev0 _ r]
    generalize ev0 _ r = pt
    induction pt using OnePoint.rec with
    | infty =>
      left
      exact Subtype.ext (ContinuousMap.ext fun s => by
        induction s using OnePoint.rec <;> rfl)
    | coe v =>
      refine .inr ⟨OnePoint.some ⟨v, Submodule.mem_top, v.2⟩,
        Subtype.ext (ContinuousMap.ext fun s => ?_)⟩
      induction s using OnePoint.rec with
      | infty => rfl
      | coe s =>
        rw [Subsingleton.elim s 0]
        exact congrArg OnePoint.some (Subtype.ext (add_zero (v : U)).symm)
  let F : C(OnePoint ↥((topIdx (U := U)).1ᗮ) ×
      OnePoint ↥((topIdx (U := U)).1 ⊓ M.1ᗮ), E.obj.space topIdx) :=
    ⟨fun w => w.1.elim (E.obj.base topIdx) fun _ => j.map topIdx (le_topIdx M) (w.2, sZeroOne),
      continuous_prod_of_discrete_left.2 fun s => by
        induction s using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ =>
          exact (j.map topIdx (le_topIdx M)).continuous.comp <|
            continuous_id.prodMk continuous_const⟩
  have hF : Function.FactorsThrough F (sphereAdd M topIdx (le_topIdx M)) := by
    refine factorsThrough_smashExt (injective_addMap M topIdx (le_topIdx M))
      (fun w => F w) (E.obj.base topIdx) ?_
    rintro ⟨s, p⟩ (hs | hp)
    · obtain rfl : s = ∞ := hs
      rfl
    · obtain rfl : p = ∞ := hp
      induction s using OnePoint.rec with
      | infty => rfl
      | coe _ => exact j.map_infty topIdx (le_topIdx M) sZeroOne
  have hquot := isQuotientMap_sphereAdd M topIdx (le_topIdx M)
  have hdesc : ∀ w, hquot.lift F hF (sphereAdd M topIdx (le_topIdx M) w) = F w := fun w =>
    DFunLike.congr_fun (hquot.lift_comp F hF) w
  let k := (hquot.lift F hF).comp (ev0 (U := U) (∞ : OnePoint ↥(M.1ᗮ)))
  have kbase : k ((cofreePre U (∞ : OnePoint ↥(M.1ᗮ))).base topIdx) = E.obj.base topIdx :=
    hdesc (∞, ∞)
  have lifts : ∀ N hMN, ((ObjectProperty.homMk (topLift k kbase) :
      cofreeSpectrum U (∞ : OnePoint ↥(M.1ᗮ)) ⟶ E).hom.map N).comp ((sdUnit M).map N hMN) =
        j.map N hMN := by
    intro N hMN
    refine ContinuousMap.ext fun ⟨p, e⟩ => ?_
    induction e using OnePoint.rec with
    | infty =>
      exact (topLiftMap_base k kbase N).trans (j.map_base N hMN p).symm
    | coe e =>
      obtain rfl : e = 0 := Subsingleton.elim e 0
      refine (E.property N topIdx (le_topIdx N)).injective <| Subtype.ext <|
        ContinuousMap.ext fun s => ?_
      change E.obj.structureMap N topIdx (le_topIdx N)
          (topLiftMap k kbase N (sdLevel M N hMN p), s) =
        E.obj.structureMap N topIdx (le_topIdx N) (j.map N hMN (p, sZeroOne), s)
      rw [topLiftMap_spec]
      induction p using OnePoint.rec with
      | infty =>
        rw [sdLevel_infty, (cofreePre U _).structureMap_base, kbase, j.map_infty,
          E.obj.structureMap_base]
      | coe v =>
        induction s using OnePoint.rec with
        | infty => rw [(cofreePre U _).structureMap_infty, kbase, E.obj.structureMap_infty]
        | coe s =>
          rw [← j.map_structureMap]
          refine (congrArg (hquot.lift F hF) ?_).trans (hdesc (OnePoint.some 0, OnePoint.some
            ⟨(v : U) + s, add_mem ((le_topIdx N) v.2.1) s.2.1,
              add_mem v.2.2 (Submodule.orthogonal_le hMN s.2.2)⟩))
          refine congrArg OnePoint.some (Subtype.ext ?_)
          change (v : U) + ((s : U) + 0) = ((v : U) + s) + 0
          rw [add_zero, add_zero]
  have value : ∀ (ψ : cofreeSpectrum U (∞ : OnePoint ↥(M.1ᗮ)) ⟶ E),
      (∀ N hMN, (ψ.hom.map N).comp ((sdUnit M).map N hMN) = j.map N hMN) →
      ∀ p, ψ.hom.map topIdx (sdLevel M topIdx (le_topIdx M) p) =
        j.map topIdx (le_topIdx M) (p, sZeroOne) := by
    intro ψ hψ p
    exact DFunLike.congr_fun (hψ topIdx (le_topIdx M)) (p, sZeroOne)
  refine ⟨ObjectProperty.homMk (topLift k kbase), lifts, fun ψ hψ => ?_⟩
  refine ObjectProperty.hom_ext _ ?_
  refine hom_ext_top fun r => ?_
  rcases cover r with rfl | ⟨p, rfl⟩
  · exact (ψ.hom.map_base topIdx).trans (topLiftMap_base k kbase topIdx).symm
  · exact (value ψ hψ p).trans (value _ lifts p).symm

end ShiftDesuspension

section Smash2

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable (a₀ : A) (b₀ : B)
variable {L : Type} [TopologicalSpace L]
variable (act : C(A × OnePoint L, B))
variable (left₀ : ∀ s, act (a₀, s) = b₀) (right₀ : ∀ x, act (x, ∞) = b₀)

theorem topEmb_base : topEmb U a₀ a₀ = (cofreePre U a₀).base topIdx := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty => rfl
  | coe _ => rfl

def cofreeSmashAux (M : (IndexingSet.univ : IndexingSet U)) :
    C(((cofreePre U a₀).space M × OnePoint L) × OnePoint ↥(M.1ᗮ), B) where
  toFun w := act (w.1.1.1 w.2, w.1.2)
  continuous_toFun := act.continuous.comp
    ((continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))

def cofreeSmash :
    SpacePairingHom (cofreePre U a₀) (∞ : OnePoint L) (cofreePre U b₀) where
  map M := ⟨fun w => ⟨(cofreeSmashAux a₀ act M).curry w,
      (congrArg (fun x => act (x, w.2)) w.1.2).trans (left₀ _)⟩,
    (cofreeSmashAux a₀ act M).curry.continuous.subtype_mk _⟩
  map_base_left _ s := Subtype.ext (ContinuousMap.ext fun _ => left₀ s)
  map_base_right _ _ := Subtype.ext (ContinuousMap.ext fun _ => right₀ _)
  map_structureMap _ _ _ _ _ := rfl

theorem cofreeSmash_universal (quot : IsQuotientMap act)
    (factors : ∀ {C : Type} (G : A × OnePoint L → C) (c : C),
      (∀ w : A × OnePoint L, (w.1 = a₀ ∨ w.2 = ∞) → G w = c) → Function.FactorsThrough G act)
    (E : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))
    (j : SpacePairingHom (cofreePre U a₀) (∞ : OnePoint L) E.obj) :
    ∃! θ : cofreeSpectrum U b₀ ⟶ E,
      ∀ M, (θ.hom.map M).comp ((cofreeSmash a₀ b₀ act left₀ right₀).map M) = j.map M := by
  let F : C(A × OnePoint L, E.obj.space topIdx) :=
    (j.map topIdx).comp ((topEmb U a₀).prodMap (ContinuousMap.id _))
  have hF : Function.FactorsThrough F act := factors F (E.obj.base topIdx) (by
    rintro ⟨x, s⟩ (hx | hs)
    · have atBase := (congrArg (topEmb U a₀) hx).trans (topEmb_base a₀)
      exact (congrArg (fun r => j.map topIdx (r, s)) atBase).trans (j.map_base_left topIdx s)
    · exact (congrArg (fun s => j.map topIdx (topEmb U a₀ x, s)) hs).trans
        (j.map_base_right topIdx _))
  have hdesc : ∀ w, quot.lift F hF (act w) = F w := fun w =>
    DFunLike.congr_fun (quot.lift_comp F hF) w
  let k := (quot.lift F hF).comp (ev0 (U := U) b₀)
  have kbase : k ((cofreePre U b₀).base topIdx) = E.obj.base topIdx := by
    change quot.lift F hF b₀ = _
    rw [← right₀ a₀]
    exact (hdesc _).trans (j.map_base_right topIdx _)
  have lifts : ∀ M,
      ((ObjectProperty.homMk (topLift k kbase) : cofreeSpectrum U b₀ ⟶ E).hom.map M).comp
        ((cofreeSmash a₀ b₀ act left₀ right₀).map M) = j.map M := by
    intro M
    refine ContinuousMap.ext fun ⟨r, s⟩ => ?_
    refine (E.property M topIdx (le_topIdx M)).injective <| Subtype.ext <|
      ContinuousMap.ext fun t => ?_
    refine Eq.trans ?_ (j.map_structureMap M topIdx (le_topIdx _) (r, t) s)
    refine (topLiftMap_spec k kbase M _ t).trans ?_
    refine (hdesc (ev0 a₀ ((cofreePre U a₀).structureMap M topIdx (le_topIdx _) (r, t)),
      s)).trans ?_
    exact congrArg (fun u => j.map topIdx (u, s)) (topEmb_ev0 a₀ _)
  refine ⟨ObjectProperty.homMk (topLift k kbase), lifts, fun ψ hψ => ?_⟩
  refine ObjectProperty.hom_ext _ ?_
  refine hom_ext_top fun r => ?_
  obtain ⟨⟨x, s⟩, hxs⟩ := quot.surjective (ev0 b₀ r)
  have hr : r = (cofreeSmash a₀ b₀ act left₀ right₀).map topIdx (topEmb U a₀ x, s) := by
    refine (topEmb_ev0 b₀ r).symm.trans ?_
    rw [← hxs]
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    induction t using OnePoint.rec with
    | infty => exact (left₀ s).symm
    | coe _ => rfl
  rw [hr]
  exact (DFunLike.congr_fun (hψ topIdx) _).trans (DFunLike.congr_fun (lifts topIdx) _).symm

end Smash2

section Models

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

variable (U) in
def ofSpaceSZero :
    SpectrumFamily.OfSpace.{0, 0} (U := U) (∞ : Sphere 0) where
  spectrum K := cofreeSpectrum U (∞ : OnePoint ↥(K.1ᗮ))
  rho K L hKL :=
    cofreeSmash (∞ : OnePoint ↥(L.1ᗮ)) (∞ : OnePoint ↥(K.1ᗮ)) (sphereAdd K L hKL)
      (fun _ => rfl) (sphereAdd_infty_right K L hKL)
  rho_universal K L hKL E j :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_sphereAdd K L hKL)
      (fun G x hx => factorsThrough_smashExt (injective_addMap K L hKL) G x hx) E j
  rho_self K _ r := by
    have unital : ∀ ξ : OnePoint ↥(K.1ᗮ), sphereAdd K K le_rfl (ξ, OnePoint.some 0) = ξ := by
      intro ξ
      induction ξ using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (zero_add (v : U)))
    exact Subtype.ext (ContinuousMap.ext fun η => unital (r.1 η))
  rho_trans K L J hKL hLJ _ r s t := by
    have assoc : ∀ ξ : OnePoint ↥(J.1ᗮ),
        sphereAdd K L hKL (sphereAdd L J hLJ (ξ, OnePoint.some t), OnePoint.some s) =
          sphereAdd K J (hKL.trans hLJ) (ξ, OnePoint.some ⟨s + t,
            add_mem (hLJ s.2.1) t.2.1,
            add_mem s.2.2 (Submodule.orthogonal_le hKL t.2.2)⟩) := by
      intro ξ
      induction ξ using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc (s : U) t v).symm)
    exact Subtype.ext (ContinuousMap.ext fun η => assoc (r.1 η))
  unit K := sdUnit K
  unit_universal K := sdUnit_universal K
  rho_unit K L hKL J hLJ m s n ε hsum := by
    refine Subtype.ext <| ContinuousMap.ext fun η => ?_
    induction ε using OnePoint.rec with
    | infty => rfl
    | coe _ =>
      induction η using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change (s : U) + ((m : U) + v) = (n : U) + v
        rw [hsum]
        abel

variable {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (φ : U →ₗᵢ[ℝ] H)

open IndexingSet (mapIsometry)

def isoAdd (K L : (IndexingSet.univ : IndexingSet U)) (hKL : K.1 ≤ L.1) :
    C(OnePoint ↥((mapIsometry φ L).1ᗮ) × OnePoint ↥(L.1 ⊓ K.1ᗮ),
      OnePoint ↥((mapIsometry φ K).1ᗮ)) :=
  (sphereAdd (mapIsometry φ K) (mapIsometry φ L) (Submodule.map_mono hKL)).comp
    ((ContinuousMap.id _).prodMap
      ⟨sphereHomeomorph φ K L, (sphereHomeomorph φ K L).continuous⟩)

omit [FiniteDimensional ℝ U] in
theorem isoAdd_factors (K L : (IndexingSet.univ : IndexingSet U)) (hKL : K.1 ≤ L.1)
    {X : Type} (G : OnePoint ↥((mapIsometry φ L).1ᗮ) × OnePoint ↥(L.1 ⊓ K.1ᗮ) → X) (x : X)
    (hG : ∀ z : OnePoint ↥((mapIsometry φ L).1ᗮ) × OnePoint ↥(L.1 ⊓ K.1ᗮ),
      (z.1 = ∞ ∨ z.2 = ∞) → G z = x) :
    Function.FactorsThrough G (isoAdd φ K L hKL) := by
  intro z z' hz
  -- Carry `G` along the homeomorphism in the second variable.
  have moved := factorsThrough_smashExt
    (injective_addMap (mapIsometry φ K) (mapIsometry φ L) (Submodule.map_mono hKL))
    (fun q => G (q.1, (sphereHomeomorph φ K L).symm q.2)) x (by
      rintro ⟨ξ, η⟩ (hξ | hη)
      · exact hG _ (Or.inl hξ)
      · subst hη
        exact hG _ (Or.inr rfl))
  have same := moved (a := (z.1, sphereHomeomorph φ K L z.2))
    (b := (z'.1, sphereHomeomorph φ K L z'.2)) hz
  simpa only [Homeomorph.symm_apply_apply] using same

omit [FiniteDimensional ℝ U] in
theorem isQuotientMap_isoAdd (K L : (IndexingSet.univ : IndexingSet U)) (hKL : K.1 ≤ L.1) :
    IsQuotientMap (isoAdd φ K L hKL) := by
  have cont := (isoAdd φ K L hKL).continuous
  refine cont.isClosedMap.isQuotientMap cont ?_
  exact (surjective_sphereAdd _ _ _).comp
    (Function.surjective_id.prodMap (sphereHomeomorph φ K L).surjective)

def ofIsometrySZero :
    SpectrumFamily.OfIsometry.{0, 0, 0} φ (∞ : Sphere 0) where
  spectrum K := cofreeSpectrum H (∞ : OnePoint ↥((mapIsometry φ K).1ᗮ))
  rho K L hKL :=
    cofreeSmash (∞ : OnePoint ↥((mapIsometry φ L).1ᗮ))
      (∞ : OnePoint ↥((mapIsometry φ K).1ᗮ)) (isoAdd φ K L hKL) (fun _ => rfl)
      (fun ξ => sphereAdd_infty_right _ _ _ ξ)
  rho_universal K L hKL E j :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_isoAdd φ K L hKL)
      (fun G x hx => isoAdd_factors φ K L hKL G x hx) E j
  rho_self K _ r := by
    have unital : ∀ ξ : OnePoint ↥((mapIsometry φ K).1ᗮ),
        isoAdd φ K K le_rfl (ξ, OnePoint.some 0) = ξ := by
      intro ξ
      induction ξ using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change φ 0 + (v : H) = v
        rw [map_zero, zero_add]
    exact Subtype.ext (ContinuousMap.ext fun η => unital (r.1 η))
  rho_trans K L J hKL hLJ _ r s t := by
    have assoc : ∀ ξ : OnePoint ↥((mapIsometry φ J).1ᗮ),
        isoAdd φ K L hKL (isoAdd φ L J hLJ (ξ, OnePoint.some t), OnePoint.some s) =
          isoAdd φ K J (hKL.trans hLJ) (ξ, OnePoint.some ⟨s + t,
            add_mem (hLJ s.2.1) t.2.1,
            add_mem s.2.2 (Submodule.orthogonal_le hKL t.2.2)⟩) := by
      intro ξ
      induction ξ using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change φ (s : U) + (φ (t : U) + (v : H)) = φ ((s : U) + t) + v
        rw [map_add, add_assoc]
    exact Subtype.ext (ContinuousMap.ext fun η => assoc (r.1 η))
  unit K := sdUnit (mapIsometry φ K)
  unit_universal K := sdUnit_universal (mapIsometry φ K)
  rho_unit K L hKL J hLJ m s n ε hsum := by
    refine Subtype.ext <| ContinuousMap.ext fun η => ?_
    induction ε using OnePoint.rec with
    | infty => rfl
    | coe _ =>
      induction η using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change φ (s : U) + ((m : H) + v) = (n : H) + v
        rw [hsum]
        abel

end Models

theorem rank_real : Module.rank ℝ ℝ = 1 := by
  rw [Module.rank_self]

theorem not_isUniverse_real : ¬ IsUniverse ℝ := by
  intro isU
  have clash : (1 : Cardinal.{0}) = Cardinal.aleph0 :=
    rank_real.symm.trans isU.rank_eq_aleph0
  exact Cardinal.one_lt_aleph0.ne clash

def lineObj : SpectrumFamily.{0, 0, 0} ℝ ℝ := (ofSpaceSZero ℝ).toSpectrumFamily

def negIsometry : ℝ →ₗᵢ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toLinearIsometry

def lineNegObj : SpectrumFamily.{0, 0, 0} ℝ ℝ := (ofIsometrySZero negIsometry).toSpectrumFamily

def negOrth (K : (IndexingSet.univ : IndexingSet ℝ)) :
    ↥(K.1ᗮ) ≃ₜ ↥((IndexingSet.mapIsometry negIsometry K).1ᗮ) where
  toFun r := ⟨-(r : ℝ), (Submodule.mem_orthogonal _ _).2 (by
    rintro _ ⟨w, hw, rfl⟩
    change inner ℝ (-w) (-(r : ℝ)) = 0
    rw [inner_neg_neg]
    exact (Submodule.mem_orthogonal _ _).1 r.2 w hw)⟩
  invFun r := ⟨-(r : ℝ), (Submodule.mem_orthogonal _ _).2 (by
    intro w hw
    calc
      inner ℝ w (-(r : ℝ)) = inner ℝ (-w) (r : ℝ) := by
        rw [inner_neg_left, inner_neg_right]
      _ = 0 := (Submodule.mem_orthogonal _ _).1 r.2 (negIsometry w)
        (Submodule.mem_map_of_mem hw))⟩
  left_inv r := Subtype.ext (neg_neg (r : ℝ))
  right_inv r := Subtype.ext (neg_neg (r : ℝ))
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val.neg _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val.neg _

def negSphere (K : (IndexingSet.univ : IndexingSet ℝ)) :
    C(OnePoint ↥(K.1ᗮ), OnePoint ↥((IndexingSet.mapIsometry negIsometry K).1ᗮ)) where
  toFun := (negOrth K).onePointCongr
  continuous_toFun := (negOrth K).onePointCongr.continuous

def cofreePost {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (g : C(X, Y)) (hg : g x₀ = y₀) : cofreePre H x₀ ⟶ cofreePre H y₀ where
  map _ := ⟨fun r => ⟨g.comp r.1, (congrArg g r.2).trans hg⟩,
    (g.continuous_postcomp.comp continuous_subtype_val).subtype_mk _⟩
  map_base _ := Subtype.ext (ContinuousMap.ext fun _ => hg)
  map_structureMap _ _ _ _ := rfl

def lineNegHom :
    lineObj ⟶ lineNegObj where
  app K := ObjectProperty.homMk (cofreePost (negSphere K) rfl)
  app_rho K L hKL _ z := by
    have commutes : ∀ (ξ : OnePoint ↥(L.1ᗮ)) (η : OnePoint ↥(L.1 ⊓ K.1ᗮ)),
        negSphere K (sphereAdd K L hKL (ξ, η)) =
          isoAdd negIsometry K L hKL (negSphere L ξ, η) := by
      intro ξ η
      induction ξ using OnePoint.rec with
      | infty => induction η using OnePoint.rec <;> rfl
      | coe v =>
        induction η using OnePoint.rec with
        | infty => rfl
        | coe s =>
          refine congrArg OnePoint.some <| Subtype.ext ?_
          change -((s : ℝ) + v) = -(s : ℝ) + -(v : ℝ)
          exact neg_add (s : ℝ) (v : ℝ)
    obtain ⟨r, η⟩ := z
    exact Subtype.ext (ContinuousMap.ext fun ξ => commutes (r.1 ξ) η)

theorem lineNegHom_comp_app (K : (IndexingSet.univ : IndexingSet ℝ)) :
    SpectrumFamily.Hom.app (𝟙 lineObj ≫ lineNegHom ≫ 𝟙 lineNegObj) K =
      SpectrumFamily.Hom.app lineNegHom K := by
  have unital : 𝟙 lineObj ≫ lineNegHom ≫ 𝟙 lineNegObj = lineNegHom :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun ψ : lineObj ⟶ lineNegObj => SpectrumFamily.Hom.app ψ K) unital

theorem lineNegHom_app_ne_base :
    (SpectrumFamily.Hom.app lineNegHom topIdx).hom.map topIdx (((ofSpaceSZero ℝ).unit
        topIdx).map topIdx le_rfl (OnePoint.some 0, sZeroOne)) ≠
      (lineNegObj.spectrum topIdx).obj.base topIdx := by
  intro atBase
  exact OnePoint.coe_ne_infty _ (congrArg (fun r => r.1 (OnePoint.some 0)) atBase)

end TameWidening.FamilyCategory
