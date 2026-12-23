import Canon.AlgebraicTopology.Spectrum.Tame

open CategoryTheory CoordinateFree
open OnePoint Filter Topology

noncomputable section

namespace TameWidening.OfSpace

section Smash

variable {P Q R : Type*}
variable [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

def smashExt (m : P × Q → R) (z : OnePoint P × OnePoint Q) : OnePoint R :=
  z.1.elim ∞ fun a =>
    z.2.elim ∞ fun b => (m (a, b) : OnePoint R)

theorem continuous_smashExt {m : P × Q → R} (hm : Continuous m)
    (box : ∀ L : Set R, IsClosed L → IsCompact L →
      ∃ (S : Set P) (S' : Set Q), IsClosed S ∧ IsCompact S ∧
        IsClosed S' ∧ IsCompact S' ∧ m ⁻¹' L ⊆ S ×ˢ S') :
    Continuous (smashExt m) := by
  -- Near the wedge, the map tends to the point at infinity.
  have wedge : ∀ z : OnePoint P × OnePoint Q, z.1 = ∞ ∨ z.2 = ∞ →
      Tendsto (smashExt m) (𝓝 z) (𝓝 (∞ : OnePoint R)) := by
    intro z hz
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun L hL => ?_
    obtain ⟨S, S', hS, hSc, hS', hSc', hsub⟩ := box L hL.1 hL.2
    have clS : IsClosed ((↑) '' S : Set (OnePoint P)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨hS, hSc⟩)
    have clS' : IsClosed ((↑) '' S' : Set (OnePoint Q)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨hS', hSc'⟩)
    have avoid : z ∉ ((↑) '' S : Set (OnePoint P)) ×ˢ ((↑) '' S' : Set (OnePoint Q)) := by
      intro hmem
      have hmem' := Set.mem_prod.1 hmem
      rcases hz with e | e
      · rw [e] at hmem'
        exact infty_notMem_image_coe hmem'.1
      · rw [e] at hmem'
        exact infty_notMem_image_coe hmem'.2
    filter_upwards [(clS.prod clS').isOpen_compl.mem_nhds avoid] with ⟨u, v⟩ huv
    cases u using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe a =>
      cases v using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe b =>
        refine Or.inl ⟨m (a, b), fun hin => ?_, rfl⟩
        have hab : (a, b) ∈ S ×ˢ S' := hsub hin
        exact huv ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2, rfl⟩⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨u, v⟩
  cases u using OnePoint.rec with
  | infty => exact wedge _ (Or.inl rfl)
  | coe a =>
    cases v using OnePoint.rec with
    | infty => exact wedge _ (Or.inr rfl)
    | coe b =>
      have hnhds : 𝓝 ((a : OnePoint P), (b : OnePoint Q)) =
          Filter.map (fun w : P × Q => ((w.1 : OnePoint P), (w.2 : OnePoint Q)))
            (𝓝 (a, b)) := by
        rw [nhds_prod_eq, nhds_prod_eq, nhds_coe_eq, nhds_coe_eq, prod_map_map_eq]
      rw [ContinuousAt, hnhds]
      exact tendsto_map'_iff.2 (continuous_coe.comp hm).continuousAt

omit [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] in
theorem factorsThrough_smashExt {m : P × Q → R} (hm : Function.Injective m) {M : Type*}
    (k : OnePoint P × OnePoint Q → M) (c : M)
    (hk : ∀ z : OnePoint P × OnePoint Q, z.1 = ∞ ∨ z.2 = ∞ → k z = c) :
    Function.FactorsThrough k (smashExt m) := by
  have atWedge : ∀ z : OnePoint P × OnePoint Q, smashExt m z = ∞ → k z = c := by
    rintro ⟨u, v⟩ hz
    cases u using OnePoint.rec with
    | infty => exact hk _ (Or.inl rfl)
    | coe a =>
      cases v using OnePoint.rec with
      | infty => exact hk _ (Or.inr rfl)
      | coe b => exact (OnePoint.coe_ne_infty (m (a, b)) hz).elim
  have offWedge : ∀ z : OnePoint P × OnePoint Q, smashExt m z ≠ ∞ →
      ∃ (a : P) (b : Q), z = ((a : OnePoint P), (b : OnePoint Q)) := by
    rintro ⟨u, v⟩ hz
    cases u using OnePoint.rec with
    | infty => exact (hz rfl).elim
    | coe a =>
      cases v using OnePoint.rec with
      | infty => exact (hz rfl).elim
      | coe b => exact ⟨a, b, rfl⟩
  intro z w hzw
  by_cases hz : smashExt m z = ∞
  · exact (atWedge z hz).trans (atWedge w (hzw.symm.trans hz)).symm
  · obtain ⟨a, b, rfl⟩ := offWedge z hz
    obtain ⟨a', b', rfl⟩ := offWedge w fun hw => hz (hzw.trans hw)
    have e : m (a, b) = m (a', b') := OnePoint.coe_injective hzw
    cases hm e
    rfl

end Smash

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable (P Q : IndexingSet.univ (U := E)) (hPQ : P.1 ≤ Q.1)

def addMap : ↥(Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) → ↥(P.1ᗮ) :=
  fun z => ⟨z.2 + z.1,
    add_mem z.2.2.2 (Submodule.orthogonal_le hPQ z.1.2)⟩

omit [FiniteDimensional ℝ E] in
theorem continuous_addMap : Continuous (addMap P Q hPQ) := by
  have hE : Continuous fun z : ↥(Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) => (z.2 : E) + (z.1 : E) :=
    Continuous.add (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  exact Continuous.subtype_mk hE _

omit [FiniteDimensional ℝ E] in
theorem injective_addMap : Function.Injective (addMap P Q hPQ) := by
  rintro ⟨y, x⟩ ⟨y', x'⟩ hxy
  have hE : (x : E) + y = x' + y' := congrArg Subtype.val hxy
  have hswap : (x : E) - x' = y' - y := by
    calc (x : E) - x' = ((x : E) + y) - x' - y := by abel
      _ = ((x' : E) + y') - x' - y := by rw [hE]
      _ = (y' : E) - y := by abel
  -- `x - x'` is orthogonal to itself.
  have hzero : (x : E) - x' = 0 := by
    have hQ : (x : E) - x' ∈ Q.1 := sub_mem x.2.1 x'.2.1
    have hQ' : (x : E) - x' ∈ Q.1ᗮ := by
      rw [hswap]
      exact sub_mem y'.2 y.2
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hQ hQ')
  have hx : x = x' := Subtype.ext (sub_eq_zero.1 hzero)
  subst hx
  have hy : y = y' := Subtype.ext (add_left_cancel hE)
  rw [hy]

theorem addMap_proper (L : Set ↥(P.1ᗮ)) (_ : IsClosed L) (hL : IsCompact L) :
    ∃ (S : Set ↥(Q.1ᗮ)) (S' : Set ↥(Q.1 ⊓ P.1ᗮ)), IsClosed S ∧ IsCompact S ∧
      IsClosed S' ∧ IsCompact S' ∧ addMap P Q hPQ ⁻¹' L ⊆ S ×ˢ S' := by
  obtain ⟨ρ, hρ⟩ := hL.isBounded.subset_closedBall 0
  have hball : addMap P Q hPQ ⁻¹' L ⊆
      (Metric.closedBall (0 : ↥(Q.1ᗮ)) ρ) ×ˢ
        (Metric.closedBall (0 : ↥(Q.1 ⊓ P.1ᗮ)) ρ) := by
    rintro ⟨y, x⟩ hmem
    have hb := mem_closedBall_zero_iff.1 (hρ hmem)
    have hnorm : ‖(x : E) + y‖ ≤ ρ := hb
    have pyth : ‖(x : E) + y‖ * ‖(x : E) + y‖ =
        ‖(x : E)‖ * ‖(x : E)‖ + ‖(y : E)‖ * ‖(y : E)‖ := by
      apply norm_add_sq_eq_norm_sq_add_norm_sq_real
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_inf.1 x.2).1 y.2
    -- Neither summand is longer than the sum.
    have hx : ‖(x : E)‖ ≤ ‖(x : E) + y‖ := by
      nlinarith [norm_nonneg (x : E), norm_nonneg ((x : E) + y), mul_self_nonneg ‖(y : E)‖]
    have hy : ‖(y : E)‖ ≤ ‖(x : E) + y‖ := by
      nlinarith [norm_nonneg (y : E), norm_nonneg ((x : E) + y), mul_self_nonneg ‖(x : E)‖]
    have hxρ : ‖(x : E)‖ ≤ ρ := hx.trans hnorm
    have hyρ : ‖(y : E)‖ ≤ ρ := hy.trans hnorm
    refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · exact hyρ
    · exact hxρ
  have cQ := isCompact_closedBall (0 : ↥(Q.1ᗮ)) ρ
  have cPQ := isCompact_closedBall (0 : ↥(Q.1 ⊓ P.1ᗮ)) ρ
  exact ⟨_, _, cQ.isClosed, cQ, cPQ.isClosed, cPQ, hball⟩

def sphereAdd :
    C(OnePoint ↥(Q.1ᗮ) × OnePoint ↥(Q.1 ⊓ P.1ᗮ), OnePoint ↥(P.1ᗮ)) where
  toFun := smashExt (addMap P Q hPQ)
  continuous_toFun :=
    continuous_smashExt (continuous_addMap P Q hPQ) (addMap_proper P Q hPQ)

theorem surjective_sphereAdd : Function.Surjective (sphereAdd P Q hPQ) := by
  intro s
  cases s using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe v =>
    obtain ⟨x, hx, y, hy, hv⟩ := Q.1.exists_add_mem_mem_orthogonal (v : E)
    have hxP : (v : E) - y ∈ P.1ᗮ := sub_mem v.2 (Submodule.orthogonal_le hPQ hy)
    rw [hv, add_sub_cancel_right] at hxP
    refine ⟨(OnePoint.some (⟨y, hy⟩ : ↥(Q.1ᗮ)),
      OnePoint.some (⟨x, hx, hxP⟩ : ↥(Q.1 ⊓ P.1ᗮ))), ?_⟩
    exact congrArg OnePoint.some (Subtype.ext hv.symm)

theorem isQuotientMap_sphereAdd : IsQuotientMap (sphereAdd P Q hPQ) :=
  (sphereAdd P Q hPQ).continuous.isClosedMap.isQuotientMap
    (sphereAdd P Q hPQ).continuous (surjective_sphereAdd P Q hPQ)

end Family

section Cofree

variable {U : Type} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

def topIdx : IndexingSet.univ (U := U) :=
  ⟨⊤, (inferInstance : FiniteDimensional ℝ (⊤ : Submodule ℝ U))⟩

theorem le_topIdx (R : IndexingSet.univ (U := U)) : R.1 ≤ (topIdx (U := U)).1 :=
  le_top

instance subsingleton_topIdx_orthogonal : Subsingleton ↥((topIdx (U := U)).1ᗮ) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  have vanish : ∀ c : U, c ∈ (⊤ : Submodule ℝ U)ᗮ → c = 0 := fun c hc => by
    simpa only [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] using hc
  exact (vanish x x.2).trans (vanish y y.2).symm

instance discrete_topIdx_sphere :
    DiscreteTopology (OnePoint ↥((topIdx (U := U)).1ᗮ)) := by
  have hopt : Finite (Option ↥((topIdx (U := U)).1ᗮ)) := inferInstance
  have hone : Finite (OnePoint ↥((topIdx (U := U)).1ᗮ)) := hopt
  infer_instance

theorem sphereAdd_infty_right (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1)
    (s : OnePoint ↥(Q.1ᗮ)) : sphereAdd P Q hPQ (s, ∞) = ∞ := by
  cases s using OnePoint.rec <;> rfl

variable {T : Type} [TopologicalSpace T]
variable (t₀ : T)

def cofreeAux (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(P.1ᗮ)) t₀ ×
        OnePoint ↥(Q.1 ⊓ P.1ᗮ)) × OnePoint ↥(Q.1ᗮ), T) where
  toFun z := z.1.1.1 (sphereAdd P Q hPQ (z.2, z.1.2))
  continuous_toFun :=
    continuous_eval.comp
      ((continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)).prodMk
        ((sphereAdd P Q hPQ).continuous.comp
          (continuous_snd.prodMk
            (continuous_snd.comp continuous_fst))))

variable (U) in
def cofreePre :
    Prespectrum.{0, 0} (IndexingSet.univ (U := U)) where
  space P := ContinuousMap.BasedMap (∞ : OnePoint ↥(P.1ᗮ)) t₀
  base P := ⟨ContinuousMap.const (OnePoint ↥(P.1ᗮ)) t₀, rfl⟩
  structureMap P Q hPQ :=
    ⟨fun z => ⟨(cofreeAux t₀ P Q hPQ).curry z, z.1.2⟩,
      (cofreeAux t₀ P Q hPQ).curry.continuous.subtype_mk _⟩
  structureMap_base _ _ _ _ :=
    Subtype.ext (ContinuousMap.ext fun _ => rfl)
  structureMap_infty P Q hPQ k := Subtype.ext (ContinuousMap.ext fun s => by
    have e : k.1 (sphereAdd P Q hPQ (s, ∞)) = k.1 ∞ := by
      rw [sphereAdd_infty_right]
    exact e.trans k.2)
  structureMap_self P k := Subtype.ext (ContinuousMap.ext fun s => by
    have e : sphereAdd P P le_rfl (s, OnePoint.some 0) = s := by
      cases s using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (zero_add (v : U)))
    have hk := congrArg (fun r : OnePoint ↥(P.1ᗮ) => k.1 r) e
    exact hk)
  structureMap_trans _ _ _ _ _ k x y := Subtype.ext (ContinuousMap.ext fun s => by
    cases s using OnePoint.rec with
    | infty => rfl
    | coe v =>
      exact congrArg k.1
        (congrArg OnePoint.some (Subtype.ext (add_assoc (x : U) y v).symm)))

def cofreeInvAux (P Q : IndexingSet.univ (U := U)) (_hPQ : P.1 ≤ Q.1)
    (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) :
    C(OnePoint ↥(Q.1ᗮ) × OnePoint ↥(Q.1 ⊓ P.1ᗮ), T) where
  toFun z := (φ.1 z.2).1 z.1
  continuous_toFun :=
    continuous_eval.comp
      ((continuous_subtype_val.comp
        (φ.1.continuous.comp continuous_snd)).prodMk continuous_fst)

theorem cofreeInvAux_factors (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1)
    (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) :
    Function.FactorsThrough (cofreeInvAux t₀ P Q hPQ φ) (sphereAdd P Q hPQ) := by
  refine factorsThrough_smashExt (injective_addMap P Q hPQ)
    (fun z => cofreeInvAux t₀ P Q hPQ φ z) t₀ ?_
  rintro ⟨y, x⟩ (hy | hx)
  · obtain rfl : y = ∞ := hy
    exact (φ.1 x).2
  · obtain rfl : x = ∞ := hx
    have hbase := congrArg (fun k : (cofreePre U t₀).space Q => k.1 y) φ.2
    exact hbase

def cofreeInv (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1)
    (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) :
    (cofreePre U t₀).space P :=
  ⟨(isQuotientMap_sphereAdd P Q hPQ).lift _
      (cofreeInvAux_factors t₀ P Q hPQ φ),
    (DFunLike.congr_fun
      ((isQuotientMap_sphereAdd P Q hPQ).lift_comp _
        (cofreeInvAux_factors t₀ P Q hPQ φ)) (∞, ∞)).trans (φ.1 ∞).2⟩

theorem cofreeInv_apply (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1)
    (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) (z) :
    (cofreeInv t₀ P Q hPQ φ).1 (sphereAdd P Q hPQ z) = (φ.1 z.2).1 z.1 := by
  have hcomp :=
    (isQuotientMap_sphereAdd P Q hPQ).lift_comp _ (cofreeInvAux_factors t₀ P Q hPQ φ)
  exact DFunLike.congr_fun hcomp z

theorem continuous_cofreeInv (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1) :
    Continuous (cofreeInv t₀ P Q hPQ) := by
  -- The product of the identity with sphere addition is again a quotient map.
  have hq : IsQuotientMap (Prod.map id (sphereAdd P Q hPQ) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q) ×
          (OnePoint ↥(Q.1ᗮ) × OnePoint ↥(Q.1 ⊓ P.1ᗮ)) →
        _ × OnePoint ↥(P.1ᗮ)) := by
    refine IsClosedMap.isQuotientMap ?_ ?_ ?_
    · exact (isProperMap_id.prodMap (sphereAdd P Q hPQ).continuous.isProperMap).isClosedMap
    · exact continuous_id.prodMap (sphereAdd P Q hPQ).continuous
    · exact Function.surjective_id.prodMap (surjective_sphereAdd P Q hPQ)
  refine Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  refine hq.continuous_iff.2 ?_
  exact
    (continuous_eval.comp
      ((continuous_subtype_val.comp
          (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_fst.comp continuous_snd))).congr
      fun z => (cofreeInv_apply t₀ P Q hPQ z.1 z.2).symm

theorem cofreePre_isSpectrum :
    (cofreePre U t₀).IsSpectrum := by
  intro P Q hPQ
  have hleft : Function.LeftInverse (cofreeInv t₀ P Q hPQ)
      ((cofreePre U t₀).adjointStructureMap P Q hPQ) := by
    intro k
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    obtain ⟨z, rfl⟩ := surjective_sphereAdd P Q hPQ s
    exact cofreeInv_apply t₀ P Q hPQ _ z
  have hright : Function.RightInverse (cofreeInv t₀ P Q hPQ)
      ((cofreePre U t₀).adjointStructureMap P Q hPQ) := by
    intro φ
    refine Subtype.ext (ContinuousMap.ext fun s =>
      Subtype.ext (ContinuousMap.ext fun r => ?_))
    exact cofreeInv_apply t₀ P Q hPQ φ (r, s)
  let e : (cofreePre U t₀).space P ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q) :=
    { toFun := (cofreePre U t₀).adjointStructureMap P Q hPQ
      invFun := cofreeInv t₀ P Q hPQ
      left_inv := hleft
      right_inv := hright
      continuous_toFun :=
        ((cofreePre U t₀).structureMap P Q hPQ).curry.continuous.subtype_mk _
      continuous_invFun := continuous_cofreeInv t₀ P Q hPQ }
  exact e.isHomeomorph

variable (U) in
def cofreeSpectrum :
    Spectrum.{0, 0} (IndexingSet.univ (U := U)) :=
  ⟨cofreePre U t₀,
    cofreePre_isSpectrum t₀⟩

def ev0 :
    C((cofreePre U t₀).space topIdx, T) where
  toFun k := k.1 (OnePoint.some 0)
  continuous_toFun :=
    (continuous_eval_const _).comp continuous_subtype_val

variable (U) in
def topEmb :
    C(T, (cofreePre U t₀).space topIdx) :=
  ⟨fun b => ⟨⟨fun s => s.elim t₀ fun _ => b, continuous_of_discreteTopology⟩, rfl⟩,
    (ContinuousMap.curry
      ⟨fun z : T × OnePoint ↥((topIdx (U := U)).1ᗮ) => z.2.elim t₀ fun _ => z.1,
        continuous_prod_of_discrete_right.2 fun s => by
          induction s using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ =>
            exact continuous_id⟩).continuous.subtype_mk _⟩

theorem topEmb_ev0 (k : (cofreePre U t₀).space topIdx) :
    topEmb U t₀ (ev0 t₀ k) = k := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty => exact k.2.symm
  | coe v =>
    rw [Subsingleton.elim v 0]
    rfl

end Cofree

section TopLift

variable {U : Type} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {A : Prespectrum.{0, 0} (IndexingSet.univ (U := U))}
variable {B : Spectrum.{0, 0} (IndexingSet.univ (U := U))}

theorem hom_ext_top {α β : A ⟶ B.obj}
    (h : ∀ a, α.map topIdx a = β.map topIdx a) : α = β := by
  refine Prespectrum.Hom.ext (funext fun R => ?_)
  refine ContinuousMap.ext fun a => ?_
  -- The structure map to the top level does not tell the two values apart.
  have agree : ∀ s, B.obj.structureMap R topIdx (le_topIdx R) (α.map R a, s) =
      B.obj.structureMap R topIdx (le_topIdx R) (β.map R a, s) := fun s =>
    (α.map_structureMap R topIdx (le_topIdx R) (a, s)).symm.trans
      ((h _).trans (β.map_structureMap R topIdx (le_topIdx R) (a, s)))
  refine (B.property R topIdx (le_topIdx R)).injective (Subtype.ext ?_)
  exact ContinuousMap.ext fun s => agree s

variable (f : C(A.space topIdx, B.obj.space topIdx))
variable (hf : f (A.base topIdx) = B.obj.base topIdx)

def topLiftMap (R : IndexingSet.univ (U := U)) :
    C(A.space R, B.obj.space R) where
  toFun a := (B.property R topIdx (le_topIdx R)).homeomorph.symm
    ⟨f.comp (A.adjointStructureMap R topIdx (le_topIdx R) a).1,
      (congrArg f (A.structureMap_infty R topIdx (le_topIdx R) a)).trans hf⟩
  continuous_toFun := by
    have step := (ContinuousMap.continuous_postcomp f).comp
      (A.structureMap R topIdx (le_topIdx R)).curry.continuous
    exact (B.property R topIdx (le_topIdx R)).homeomorph.symm.continuous.comp
      (step.subtype_mk _)

theorem topLiftMap_spec (R : IndexingSet.univ (U := U)) (a : A.space R) (s) :
    B.obj.structureMap R topIdx (le_topIdx R) (topLiftMap f hf R a, s) =
      f (A.structureMap R topIdx (le_topIdx R) (a, s)) :=
  congrArg (fun r => r.1 s)
    ((B.property R topIdx (le_topIdx R)).homeomorph.apply_symm_apply _)

theorem topLiftMap_base (R : IndexingSet.univ (U := U)) :
    topLiftMap f hf R (A.base R) = B.obj.base R := by
  have agree : ∀ s,
      B.obj.structureMap R topIdx (le_topIdx R) (topLiftMap f hf R (A.base R), s) =
        B.obj.structureMap R topIdx (le_topIdx R) (B.obj.base R, s) := fun s =>
    (topLiftMap_spec f hf R _ s).trans
      ((congrArg f (A.structureMap_base R topIdx (le_topIdx R) s)).trans
        (hf.trans (B.obj.structureMap_base R topIdx (le_topIdx R) s).symm))
  refine (B.property R topIdx (le_topIdx R)).injective (Subtype.ext ?_)
  exact ContinuousMap.ext fun s => agree s

def topLift : A ⟶ B.obj where
  map := topLiftMap f hf
  map_base := topLiftMap_base f hf
  map_structureMap P Q hPQ := by
    rintro ⟨a, s⟩
    have agree : ∀ t, B.obj.structureMap Q topIdx (le_topIdx Q)
          (topLiftMap f hf Q (A.structureMap P Q hPQ (a, s)), t) =
        B.obj.structureMap Q topIdx (le_topIdx Q)
          (B.obj.structureMap P Q hPQ (topLiftMap f hf P a, s), t) := by
      intro t
      refine (topLiftMap_spec f hf Q _ t).trans ?_
      induction t using OnePoint.rec with
      | infty =>
        rw [A.structureMap_infty, hf, B.obj.structureMap_infty]
      | coe w =>
        induction s using OnePoint.rec with
        | infty =>
          rw [A.structureMap_infty, A.structureMap_base, hf,
            B.obj.structureMap_infty, B.obj.structureMap_base]
        | coe v =>
          rw [B.obj.structureMap_trans, A.structureMap_trans]
          exact (topLiftMap_spec f hf P a _).symm
    refine (B.property Q topIdx (le_topIdx Q)).injective (Subtype.ext ?_)
    exact ContinuousMap.ext fun t => agree t

end TopLift

section ShiftDesuspension

variable {U : Type} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

instance discrete_sphereZero :
    DiscreteTopology (Sphere 0) := by
  have hfin : Finite (Sphere 0) :=
    inferInstanceAs (Finite (Option _))
  infer_instance

def sdLevel (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1) :
    C(OnePoint ↥(Q.1 ⊓ P.1ᗮ), (cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).space Q) where
  toFun x := ⟨((sphereAdd P Q hPQ).comp ContinuousMap.prodSwap).curry x, rfl⟩
  continuous_toFun := by
    have swapped := ((sphereAdd P Q hPQ).comp ContinuousMap.prodSwap).curry.continuous
    exact swapped.subtype_mk _

theorem sdLevel_infty (P Q : IndexingSet.univ (U := U)) (hPQ : P.1 ≤ Q.1) :
    sdLevel P Q hPQ ∞ = (cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).base Q := by
  refine Subtype.ext (ContinuousMap.ext ?_)
  intro s
  exact sphereAdd_infty_right P Q hPQ s

def sdUnit (P : IndexingSet.univ (U := U)) :
    ShiftDesuspensionHom P (∞ : Sphere 0)
      (cofreePre U (∞ : OnePoint ↥(P.1ᗮ))) where
  map Q hPQ :=
    ⟨fun z => z.2.elim ((cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).base Q)
        fun _ => sdLevel P Q hPQ z.1,
      continuous_prod_of_discrete_right.2 fun e => by
        induction e using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ =>
          exact (sdLevel P Q hPQ).continuous⟩
  map_infty Q hPQ e := by
    induction e using OnePoint.rec with
    | infty => rfl
    | coe _ =>
      exact sdLevel_infty P Q hPQ
  map_base _ _ _ := rfl
  map_structureMap Q R hPQ hQR x y e := by
    induction e using OnePoint.rec with
    | infty =>
      have hb := (cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).structureMap_base Q R hQR
      exact (hb _).symm
    | coe _ =>
      refine Subtype.ext (ContinuousMap.ext fun t => ?_)
      induction t using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc (x : U) y v))

def sZeroOne : Sphere 0 :=
  OnePoint.some 0

theorem sdUnit_universal (P : IndexingSet.univ (U := U))
    (B : Spectrum.{0, 0} (IndexingSet.univ (U := U)))
    (γ : ShiftDesuspensionHom P (∞ : Sphere 0) B.obj) :
    ∃! θ : cofreeSpectrum U (∞ : OnePoint ↥(P.1ᗮ)) ⟶ B,
      ∀ Q hPQ, (θ.hom.map Q).comp ((sdUnit P).map Q hPQ) = γ.map Q hPQ := by
  -- Extend the top component of `γ` over the extra zero-dimensional sphere.
  let G : C(OnePoint ↥((topIdx (U := U)).1ᗮ) ×
      OnePoint ↥((topIdx (U := U)).1 ⊓ P.1ᗮ), B.obj.space topIdx) :=
    ⟨fun z => z.1.elim (B.obj.base topIdx) fun _ =>
        γ.map topIdx (le_topIdx P) (z.2, sZeroOne),
      continuous_prod_of_discrete_left.2 fun s => by
        induction s using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ =>
          have hγ := (γ.map topIdx (le_topIdx P)).continuous
          exact hγ.comp (continuous_id.prodMk continuous_const)⟩
  have hG : Function.FactorsThrough G (sphereAdd P topIdx (le_topIdx P)) := by
    refine factorsThrough_smashExt (injective_addMap P topIdx (le_topIdx P))
      (fun z => G z) (B.obj.base topIdx) ?_
    rintro ⟨s, t⟩ (hs | ht)
    · obtain rfl : s = ∞ := hs
      rfl
    · obtain rfl : t = ∞ := ht
      induction s using OnePoint.rec with
      | infty => rfl
      | coe _ =>
        exact γ.map_infty topIdx (le_topIdx P) sZeroOne
  have hsph := isQuotientMap_sphereAdd P topIdx (le_topIdx P)
  have hlift : ∀ z, hsph.lift G hG (sphereAdd P topIdx (le_topIdx P) z) = G z :=
    fun z => DFunLike.congr_fun (hsph.lift_comp G hG) z
  let f := (hsph.lift G hG).comp (ev0 (U := U) (∞ : OnePoint ↥(P.1ᗮ)))
  have hf :
      f ((cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).base topIdx) = B.obj.base topIdx :=
    hlift (∞, ∞)
  -- Every solution takes known values on the top level of the unit.
  have onUnit : ∀ θ : cofreeSpectrum U (∞ : OnePoint ↥(P.1ᗮ)) ⟶ B,
      (∀ Q hPQ, (θ.hom.map Q).comp ((sdUnit P).map Q hPQ) = γ.map Q hPQ) →
      ∀ t, θ.hom.map topIdx (sdLevel P topIdx (le_topIdx P) t) =
        γ.map topIdx (le_topIdx P) (t, sZeroOne) := fun θ hθ t =>
    DFunLike.congr_fun (hθ topIdx (le_topIdx P)) (t, sZeroOne)
  -- Apart from the base point, the unit reaches everything there.
  have cover : ∀ r : (cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).space topIdx,
      (∃ t, r = sdLevel P topIdx (le_topIdx P) t) ∨
        r = (cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).base topIdx := by
    intro r
    rw [← topEmb_ev0 _ r]
    generalize ev0 _ r = e
    induction e using OnePoint.rec with
    | infty =>
      refine Or.inr (Subtype.ext (ContinuousMap.ext fun s => ?_))
      induction s using OnePoint.rec <;> rfl
    | coe v =>
      refine Or.inl ⟨OnePoint.some ⟨v, Submodule.mem_top, v.2⟩,
        Subtype.ext (ContinuousMap.ext fun s => ?_)⟩
      induction s using OnePoint.rec with
      | infty => rfl
      | coe w =>
        rw [Subsingleton.elim w 0]
        exact congrArg OnePoint.some (Subtype.ext (add_zero (v : U)).symm)
  have solves : ∀ Q hPQ, ((ObjectProperty.homMk (topLift f hf) :
      cofreeSpectrum U (∞ : OnePoint ↥(P.1ᗮ)) ⟶ B).hom.map Q).comp
        ((sdUnit P).map Q hPQ) = γ.map Q hPQ := by
    intro Q hPQ
    refine ContinuousMap.ext fun ⟨t, e⟩ => ?_
    induction e using OnePoint.rec with
    | infty => exact (topLiftMap_base f hf Q).trans (γ.map_base Q hPQ t).symm
    | coe e =>
      obtain rfl : e = 0 := Subsingleton.elim e 0
      refine (B.property Q topIdx (le_topIdx Q)).injective (Subtype.ext ?_)
      refine ContinuousMap.ext fun s => ?_
      change B.obj.structureMap Q topIdx (le_topIdx Q)
          (topLiftMap f hf Q (sdLevel P Q hPQ t), s) =
        B.obj.structureMap Q topIdx (le_topIdx Q) (γ.map Q hPQ (t, sZeroOne), s)
      rw [topLiftMap_spec]
      induction t using OnePoint.rec with
      | infty =>
        rw [γ.map_infty, B.obj.structureMap_base, sdLevel_infty,
          (cofreePre U _).structureMap_base, hf]
      | coe v =>
        induction s using OnePoint.rec with
        | infty =>
          rw [B.obj.structureMap_infty, (cofreePre U _).structureMap_infty, hf]
        | coe w =>
          rw [← γ.map_structureMap]
          refine (congrArg (hsph.lift G hG) ?_).trans
            (hlift (OnePoint.some 0, OnePoint.some
              ⟨(v : U) + w, add_mem ((le_topIdx Q) v.2.1) w.2.1,
                add_mem v.2.2 (Submodule.orthogonal_le hPQ w.2.2)⟩))
          refine congrArg OnePoint.some ?_
          refine Subtype.ext ?_
          change (v : U) + ((w : U) + 0) = ((v : U) + w) + 0
          exact (add_assoc (v : U) w 0).symm
  refine ⟨ObjectProperty.homMk (topLift f hf), solves, fun θ hθ => ?_⟩
  refine ObjectProperty.hom_ext _ ?_
  refine hom_ext_top fun r => ?_
  obtain ⟨t, rfl⟩ | rfl := cover r
  · exact (onUnit θ hθ t).trans (onUnit _ solves t).symm
  · exact (θ.hom.map_base topIdx).trans (topLiftMap_base f hf topIdx).symm

end ShiftDesuspension

section Smash2

variable {U : Type} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
variable (s₀ : S) (t₀ : T)
variable {L : Type} [TopologicalSpace L]
variable (act : C(S × OnePoint L, T))
variable (hleft : ∀ x, act (s₀, x) = t₀)
variable (hright : ∀ x, act (x, ∞) = t₀)

theorem topEmb_base :
    topEmb U s₀ s₀ = (cofreePre U s₀).base topIdx := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec <;> rfl

def cofreeSmashAux (P : IndexingSet.univ (U := U)) :
    C(((cofreePre U s₀).space P × OnePoint L) × OnePoint ↥(P.1ᗮ), T) where
  toFun z := act (z.1.1.1 z.2, z.1.2)
  continuous_toFun :=
    act.continuous.comp
      ((continuous_eval.comp
          ((continuous_subtype_val.comp
            (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))

def cofreeSmash :
    SpacePairingHom (cofreePre U s₀) (∞ : OnePoint L) (cofreePre U t₀) where
  map P :=
    ⟨fun z => ⟨(cofreeSmashAux s₀ act P).curry z,
        (congrArg (fun x => act (x, z.2)) z.1.2).trans (hleft _)⟩,
      Continuous.subtype_mk (cofreeSmashAux s₀ act P).curry.continuous _⟩
  map_base_left _ x := Subtype.ext (ContinuousMap.ext fun _ => hleft x)
  map_base_right _ _ := Subtype.ext <| ContinuousMap.ext fun _ => hright _
  map_structureMap _ _ _ _ _ := rfl

theorem cofreeSmash_universal (hquot : IsQuotientMap act)
    (hfac : ∀ {M : Type} (k : S × OnePoint L → M) (c : M),
      (∀ z : S × OnePoint L, (z.1 = s₀ ∨ z.2 = ∞) → k z = c) →
        Function.FactorsThrough k act)
    (B : Spectrum.{0, 0} (IndexingSet.univ (U := U)))
    (γ : SpacePairingHom (cofreePre U s₀) (∞ : OnePoint L) B.obj) :
    ∃! θ : cofreeSpectrum U t₀ ⟶ B,
      ∀ P, (θ.hom.map P).comp
        ((cofreeSmash s₀ t₀ act hleft hright).map P) = γ.map P := by
  -- Read the top component of `γ` as a map out of `S × OnePoint L`.
  let G : C(S × OnePoint L, B.obj.space topIdx) :=
    (γ.map topIdx).comp
      ((topEmb U s₀).prodMap (ContinuousMap.id (OnePoint L)))
  have hG : Function.FactorsThrough G act := by
    refine hfac G (B.obj.base topIdx) ?_
    rintro ⟨x, t⟩ (hx | ht)
    · exact (congrArg (fun r => γ.map topIdx (r, t))
        ((congrArg (topEmb U s₀) hx).trans (topEmb_base s₀))).trans
          (γ.map_base_left topIdx t)
    · exact (congrArg (fun e => γ.map topIdx (topEmb U s₀ x, e)) ht).trans
        (γ.map_base_right topIdx _)
  have hlift : ∀ z, hquot.lift G hG (act z) = G z := fun z =>
    DFunLike.congr_fun (hquot.lift_comp G hG) z
  let f := (hquot.lift G hG).comp (ev0 (U := U) t₀)
  have hf : f ((cofreePre U t₀).base topIdx) = B.obj.base topIdx := by
    change hquot.lift G hG t₀ = _
    rw [← hright s₀]
    exact (hlift _).trans (γ.map_base_right topIdx _)
  have solves : ∀ P, ((ObjectProperty.homMk (topLift f hf) :
      cofreeSpectrum U t₀ ⟶ B).hom.map P).comp
        ((cofreeSmash s₀ t₀ act hleft hright).map P) = γ.map P := by
    intro P
    refine ContinuousMap.ext fun ⟨r, t⟩ => ?_
    refine (B.property P topIdx (le_topIdx P)).injective (Subtype.ext ?_)
    refine ContinuousMap.ext fun s => ?_
    refine Eq.trans ?_ (γ.map_structureMap P topIdx (le_topIdx P) (r, s) t)
    refine (topLiftMap_spec f hf P _ s).trans ?_
    refine (hlift
      (ev0 s₀ ((cofreePre U s₀).structureMap P topIdx (le_topIdx P) (r, s)), t)).trans ?_
    exact congrArg (fun k => γ.map topIdx (k, t)) (topEmb_ev0 s₀ _)
  refine ⟨ObjectProperty.homMk (topLift f hf), solves, fun θ hθ => ?_⟩
  refine ObjectProperty.hom_ext _ ?_
  refine hom_ext_top fun k => ?_
  -- Surjectivity of `act` puts every point of the top level in the image of the pairing.
  obtain ⟨⟨x, t⟩, hxt⟩ := hquot.surjective (ev0 t₀ k)
  have himage : k =
      (cofreeSmash s₀ t₀ act hleft hright).map topIdx (topEmb U s₀ x, t) := by
    refine Eq.trans (topEmb_ev0 t₀ k).symm ?_
    rw [← hxt]
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    induction s using OnePoint.rec with
    | infty => exact (hleft t).symm
    | coe _ => rfl
  rw [himage]
  exact (DFunLike.congr_fun (hθ topIdx) _).trans
    (DFunLike.congr_fun (solves topIdx) _).symm

end Smash2

section Models

variable {U : Type} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

variable (U) in
def ofSpaceSZero :
    SpectrumFamily.OfSpace.{0, 0} (U := U) (∞ : Sphere 0) where
  spectrum A := cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ))
  rho A B hAB := cofreeSmash (∞ : OnePoint ↥(B.1ᗮ)) (∞ : OnePoint ↥(A.1ᗮ)) (sphereAdd A B hAB)
    (fun _ => rfl) (sphereAdd_infty_right A B hAB)
  rho_universal A B hAB E f :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_sphereAdd A B hAB)
      (fun F t ht => factorsThrough_smashExt (injective_addMap A B hAB) F t ht) E f
  rho_self A Z s := by
    refine Subtype.ext <| ContinuousMap.ext fun pt => ?_
    change sphereAdd A A le_rfl (s.1 pt, OnePoint.some 0) = s.1 pt
    generalize s.1 pt = val
    induction val using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine congrArg OnePoint.some ?_
      exact Subtype.ext (zero_add (a : U))
  rho_trans A B C hAB hBC Z s u v := by
    refine Subtype.ext <| ContinuousMap.ext fun pt => ?_
    change sphereAdd A B hAB (sphereAdd B C hBC (s.1 pt, OnePoint.some v), OnePoint.some u) =
      sphereAdd A C (hAB.trans hBC) (s.1 pt, OnePoint.some ⟨u + v,
        add_mem (hBC u.2.1) v.2.1, add_mem u.2.2 (Submodule.orthogonal_le hAB v.2.2)⟩)
    generalize s.1 pt = val
    induction val using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine congrArg OnePoint.some ?_
      exact Subtype.ext (add_assoc (u : U) v a).symm
  unit A := sdUnit A
  unit_universal A := sdUnit_universal A
  rho_unit A B hAB Z hBZ v u w s hw := by
    induction s using OnePoint.rec with
    | infty =>
      exact Subtype.ext <| ContinuousMap.ext fun _ => rfl
    | coe _ =>
      refine Subtype.ext <| ContinuousMap.ext fun pt => ?_
      induction pt using OnePoint.rec with
      | infty => rfl
      | coe a =>
        refine congrArg OnePoint.some ?_
        refine Subtype.ext ?_
        change (u : U) + ((v : U) + a) = (w : U) + a
        rw [hw]
        abel

end Models

theorem rank_real : Module.rank ℝ ℝ = 1 := by
  rw [Module.rank_self]

theorem not_isUniverse_real : ¬ IsUniverse ℝ := by
  intro hU
  have hrank : Module.rank ℝ ℝ = Cardinal.aleph0 := hU.rank_eq_aleph0
  rw [rank_real] at hrank
  exact Cardinal.one_lt_aleph0.ne hrank

def lineSphereFamily :
    SpectrumFamily.OfSpace.{0, 0} (U := ℝ) (∞ : Sphere 0) :=
  ofSpaceSZero ℝ

theorem lineSphereFamily_unit_ne_base : (lineSphereFamily.unit topIdx).map topIdx le_rfl
    (OnePoint.some 0, sZeroOne) ≠ (lineSphereFamily.spectrum topIdx).obj.base topIdx := by
  intro heq
  exact OnePoint.coe_ne_infty _ (congrArg (fun s => s.1 (OnePoint.some 0)) heq)

end TameWidening.OfSpace
