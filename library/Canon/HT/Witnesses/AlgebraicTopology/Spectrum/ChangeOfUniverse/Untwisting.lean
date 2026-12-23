import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Untwisting
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Untwisting.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2

universe u u'

open CategoryTheory CoordinateFree
open OnePoint Filter Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.ChangeOfUniverse.Untwisting

section Smash

variable {M N P : Type*}

/-- The extension of `f : M × N → P` to one-point compactifications: it is `∞` on the wedge,
that is, whenever at least one coordinate is `∞`. -/
def smashExt (f : M × N → P)
    (r : OnePoint M × OnePoint N) : OnePoint P :=
  r.1.elim ∞ fun m =>
    r.2.elim ∞ fun n => (f (m, n) : OnePoint P)

/-- For injective `f`, a map that is constant on the wedge factors through `smashExt f`. -/
theorem factorsThrough_smashExt {f : M × N → P}
    (hf : Function.Injective f) {S : Type*}
    (k : OnePoint M × OnePoint N → S) (s : S)
    (hk : ∀ r : OnePoint M × OnePoint N, (r.1 = ∞ ∨ r.2 = ∞) → k r = s) :
    Function.FactorsThrough k (smashExt f) := by
  have onWedge : ∀ r : OnePoint M × OnePoint N, smashExt f r = ∞ → k r = s := by
    rintro ⟨a, b⟩
    induction a using OnePoint.rec
    case infty => exact fun _ => hk (∞, b) (Or.inl rfl)
    case coe m =>
      induction b using OnePoint.rec
      case infty => exact fun _ => hk ((m : OnePoint M), ∞) (Or.inr rfl)
      case coe n => exact fun h => absurd h (OnePoint.coe_ne_infty (f (m, n)))
  have offWedge : ∀ r : OnePoint M × OnePoint N, smashExt f r ≠ ∞ →
      ∃ (m : M) (n : N), r = ((m : OnePoint M), (n : OnePoint N)) := by
    rintro ⟨a, b⟩
    induction a using OnePoint.rec
    case infty => exact fun h => (h rfl).elim
    case coe m =>
      induction b using OnePoint.rec
      case infty => exact fun h => (h rfl).elim
      case coe n => exact fun _ => ⟨m, n, rfl⟩
  intro r r' e
  by_cases hw : smashExt f r = ∞
  · exact (onWedge r hw).trans (onWedge r' (e.symm.trans hw)).symm
  · obtain ⟨m, n, rfl⟩ := offWedge r hw
    obtain ⟨m', n', rfl⟩ := offWedge r' fun h => hw (e.trans h)
    have hcoe : (f (m, n) : OnePoint P) = (f (m', n') : OnePoint P) := e
    cases hf (OnePoint.coe_injective hcoe)
    rfl

variable [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P]

/-- Continuity of `smashExt f`, for `f` continuous and such that the preimage of every closed
compact set lies in a product of two closed compact sets. -/
theorem continuous_smashExt {f : M × N → P}
    (hf : Continuous f)
    (hprop : ∀ L : Set P, IsClosed L → IsCompact L →
      ∃ (L₁ : Set M) (L₂ : Set N), IsClosed L₁ ∧ IsCompact L₁ ∧
        IsClosed L₂ ∧ IsCompact L₂ ∧ f ⁻¹' L ⊆ L₁ ×ˢ L₂) :
    Continuous (smashExt f) := by
  -- On the wedge, remove a product of closed compacta to get a neighbourhood.
  have atWedge : ∀ r : OnePoint M × OnePoint N, (r.1 = ∞ ∨ r.2 = ∞) →
      Tendsto (smashExt f) (𝓝 r) (𝓝 (∞ : OnePoint P)) := by
    intro r hr
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    intro L hL
    rcases hprop L hL.1 hL.2 with ⟨L₁, L₂, cl₁, co₁, cl₂, co₂, hsub⟩
    have im₁ : IsClosed ((↑) '' L₁ : Set (OnePoint M)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨cl₁, co₁⟩)
    have im₂ : IsClosed ((↑) '' L₂ : Set (OnePoint N)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨cl₂, co₂⟩)
    have hr' : r ∉ ((↑) '' L₁ : Set (OnePoint M)) ×ˢ ((↑) '' L₂ : Set (OnePoint N)) := by
      intro hmem
      rcases hr with h | h
      · have hfst : r.1 ∈ ((↑) '' L₁ : Set (OnePoint M)) := hmem.1
        rw [h] at hfst
        exact infty_notMem_image_coe hfst
      · have hsnd : r.2 ∈ ((↑) '' L₂ : Set (OnePoint N)) := hmem.2
        rw [h] at hsnd
        exact infty_notMem_image_coe hsnd
    filter_upwards [(im₁.prod im₂).isOpen_compl.mem_nhds hr'] with ⟨a, b⟩ hout
    induction a using OnePoint.rec
    case infty => exact Or.inr rfl
    case coe m =>
      induction b using OnePoint.rec
      case infty => exact Or.inr rfl
      case coe n =>
        refine Or.inl ⟨f (m, n), fun hfL => ?_, rfl⟩
        have hmn := hsub hfL
        exact hout (Set.mk_mem_prod ⟨m, hmn.1, rfl⟩ ⟨n, hmn.2, rfl⟩)
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  induction a using OnePoint.rec
  case infty => exact atWedge (∞, b) (Or.inl rfl)
  case coe m =>
    induction b using OnePoint.rec
    case infty => exact atWedge ((m : OnePoint M), ∞) (Or.inr rfl)
    case coe n =>
      -- Off the wedge, one can compute with the neighbourhoods in `M × N`.
      rw [ContinuousAt, nhds_prod_eq]
      rw [nhds_coe_eq, nhds_coe_eq]
      rw [prod_map_map_eq, tendsto_map'_iff, ← nhds_prod_eq]
      exact (continuous_coe.comp hf).tendsto (m, n)

end Smash

section Sphere

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum map `Qᗮ × (Q - P) → Pᗮ`, `(b, a) ↦ a + b`, for `P ⊆ Q`. -/
def addMap (P Q : (IndexingSet.univ : IndexingSet E))
    (hPQ : P.1 ≤ Q.1) : ↥(Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) → ↥(P.1ᗮ) :=
  fun r =>
    ⟨r.2 + r.1, add_mem r.2.2.2 (Submodule.orthogonal_le hPQ r.1.2)⟩

theorem continuous_addMap (P Q : (IndexingSet.univ : IndexingSet E))
    (hPQ : P.1 ≤ Q.1) : Continuous (addMap P Q hPQ) := by
  have hadd : Continuous fun r : ↥(Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) => (r.2 : E) + (r.1 : E) :=
    Continuous.add (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  exact Continuous.subtype_mk hadd _

/-- Injectivity of `addMap`, which comes from `Q ∩ Qᗮ = 0`. -/
theorem injective_addMap (P Q : (IndexingSet.univ : IndexingSet E))
    (hPQ : P.1 ≤ Q.1) : Function.Injective (addMap P Q hPQ) := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ heq
  have hval : (a₁ : E) + b₁ = a₂ + b₂ :=
    congrArg (fun c : ↥(P.1ᗮ) => (c : E)) heq
  have key : (a₁ : E) - a₂ = b₂ - b₁ :=
    sub_eq_sub_iff_add_eq_add.2 (hval.trans (add_comm _ _))
  have inQ : (a₁ : E) - a₂ ∈ Q.1 := sub_mem a₁.2.1 a₂.2.1
  have inPerp : (a₁ : E) - a₂ ∈ Q.1ᗮ := by
    rw [key]
    exact sub_mem b₂.2 b₁.2
  have vanish : (a₁ : E) - a₂ = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal inQ inPerp)
  have hb : b₁ = b₂ := (Subtype.ext (sub_eq_zero.1 (key.symm.trans vanish))).symm
  have ha : a₁ = a₂ := Subtype.ext (sub_eq_zero.1 vanish)
  exact congrArg₂ Prod.mk hb ha

variable [FiniteDimensional ℝ E]

variable (P Q : (IndexingSet.univ : IndexingSet E)) (hPQ : P.1 ≤ Q.1)

/-- Compact sets pull back along `addMap` into products of closed balls, because `a ⊥ b` gives
`‖a‖ ≤ ‖a + b‖` and `‖b‖ ≤ ‖a + b‖`. -/
theorem addMap_proper (L : Set ↥(P.1ᗮ))
    (_ : IsClosed L) (hL : IsCompact L) :
    ∃ (L₁ : Set ↥(Q.1ᗮ)) (L₂ : Set ↥(Q.1 ⊓ P.1ᗮ)), IsClosed L₁ ∧ IsCompact L₁ ∧
      IsClosed L₂ ∧ IsCompact L₂ ∧ addMap P Q hPQ ⁻¹' L ⊆ L₁ ×ˢ L₂ := by
  rcases hL.isBounded.subset_closedBall 0 with ⟨ρ, hρ⟩
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall _ _,
    Metric.isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
  rintro ⟨b, a⟩ hr
  have hle : ‖(a : E) + b‖ ≤ ρ := by
    have hmem := hρ hr
    rwa [mem_closedBall_zero_iff] at hmem
  have pyth : ‖(a : E) + b‖ * ‖(a : E) + b‖
      = ‖(a : E)‖ * ‖(a : E)‖ + ‖(b : E)‖ * ‖(b : E)‖ := by
    refine norm_add_sq_eq_norm_sq_add_norm_sq_real ?_
    exact Submodule.inner_right_of_mem_orthogonal a.2.1 b.2
  have n₀ := norm_nonneg ((a : E) + b)
  have n₁ := norm_nonneg (a : E)
  have n₂ := norm_nonneg (b : E)
  have hboth : ‖(b : E)‖ ≤ ρ ∧ ‖(a : E)‖ ≤ ρ := ⟨by nlinarith, by nlinarith⟩
  refine Set.mk_mem_prod ?_ ?_
  · rw [mem_closedBall_zero_iff]
    exact hboth.1
  · rw [mem_closedBall_zero_iff]
    exact hboth.2

/-- The map `ρ_{P,Q} : S^{U-Q} ∧ S^{Q-P} → S^{U-P}`, `(b, a) ↦ a + b`, as a map on the product
of the two spheres. -/
def sphereAdd :
    C(OnePoint ↥(Q.1ᗮ) × OnePoint ↥(Q.1 ⊓ P.1ᗮ),
      OnePoint ↥(P.1ᗮ)) :=
  ⟨smashExt (addMap P Q hPQ),
    continuous_smashExt (continuous_addMap P Q hPQ)
      (addMap_proper P Q hPQ)⟩

/-- `ρ_{P,Q}` is surjective: split a vector into its components in `Q` and in `Qᗮ`. -/
theorem surjective_sphereAdd : Function.Surjective (sphereAdd P Q hPQ) := by
  intro d
  induction d using OnePoint.rec
  case infty => exact ⟨(∞, ∞), rfl⟩
  case coe v =>
    rcases Q.1.exists_add_mem_mem_orthogonal (v : E) with ⟨y, hy, z, hz, hyz⟩
    have hyP : y ∈ P.1ᗮ := by
      rw [eq_sub_of_add_eq hyz.symm]
      exact sub_mem v.2 (Submodule.orthogonal_le hPQ hz)
    refine ⟨((⟨z, hz⟩ : ↥(Q.1ᗮ)), (⟨y, hy, hyP⟩ : ↥(Q.1 ⊓ P.1ᗮ))), ?_⟩
    exact congrArg OnePoint.some (Subtype.ext hyz.symm)

/-- `ρ_{P,Q}` is a quotient map, being a continuous surjection from a compact space onto a
Hausdorff space. -/
theorem isQuotientMap_sphereAdd : IsQuotientMap (sphereAdd P Q hPQ) := by
  have hρ := (sphereAdd P Q hPQ).continuous
  exact hρ.isClosedMap.isQuotientMap hρ (surjective_sphereAdd P Q hPQ)

end Sphere

section Cofree

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The largest element of the indexing set of finite-dimensional subspaces of `U`, namely `U`
itself. -/
def topIdx :
    (IndexingSet.univ : IndexingSet U) :=
  ⟨⊤,
    show FiniteDimensional ℝ (⊤ : Submodule ℝ U) from
      inferInstance⟩

theorem le_topIdx
    (P : (IndexingSet.univ : IndexingSet U)) :
    P.1 ≤ (topIdx : IndexingSet.univ (U := U)).1 := by
  show P.1 ≤ (⊤ : Submodule ℝ U)
  exact le_top

instance subsingleton_topIdx_orthogonal :
    Subsingleton ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ) := by
  have vanish : ∀ v : ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ), (v : U) = 0 := by
    intro v
    have hv : (v : U) ∈ (⊤ : Submodule ℝ U)ᗮ := v.2
    rwa [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv
  exact ⟨fun v w => Subtype.ext ((vanish v).trans (vanish w).symm)⟩

instance discrete_topIdx_sphere : DiscreteTopology
    (OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ)) := by
  have hfinite : Finite (OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ)) := by
    change Finite (Option ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ))
    infer_instance
  infer_instance

theorem sphereAdd_infty_right (P Q : (IndexingSet.univ : IndexingSet U))
    (hPQ : P.1 ≤ Q.1) (d : OnePoint ↥(Q.1ᗮ)) :
    sphereAdd P Q hPQ (d, ∞) = ∞ := by
  induction d using OnePoint.rec
  all_goals rfl

variable {T : Type} [TopologicalSpace T]
variable (t₀ : T)

/-- The structure map in uncurried form, `((g, a), b) ↦ g(b + a)`, as a continuous map. -/
def cofreeAux (P Q : (IndexingSet.univ : IndexingSet U))
    (hPQ : P.1 ≤ Q.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(P.1ᗮ)) t₀ ×
      OnePoint ↥(Q.1 ⊓ P.1ᗮ)) × OnePoint ↥(Q.1ᗮ), T) :=
  ⟨fun r => r.1.1.1 (sphereAdd P Q hPQ (r.2, r.1.2)),
    continuous_eval.comp
      ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk
      ((sphereAdd P Q hPQ).continuous.comp (continuous_snd.prodMk
        (continuous_snd.comp continuous_fst))))⟩

variable (U) in
/-- The prespectrum with space `map_*(S^{U-P}, T)` at `P` and structure maps
`i_{P,Q}(g, a) = g(- + a)`. -/
def cofreePre :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U) where
  space P :=
    ContinuousMap.BasedMap (∞ : OnePoint ↥(P.1ᗮ)) t₀
  base _ :=
    ⟨ContinuousMap.const _ t₀, rfl⟩
  structureMap P Q hPQ :=
    ⟨fun r => ⟨(cofreeAux t₀ P Q hPQ).curry r, r.1.2⟩,
      Continuous.subtype_mk (cofreeAux t₀ P Q hPQ).curry.continuous _⟩
  structureMap_base _ _ _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => rfl
  structureMap_infty P Q hPQ g := Subtype.ext <| ContinuousMap.ext fun d => by
    show g.1 (sphereAdd P Q hPQ (d, ∞)) = t₀
    rw [sphereAdd_infty_right]
    exact g.2
  structureMap_self P g := Subtype.ext <| ContinuousMap.ext fun d => by
    show g.1 (sphereAdd P P le_rfl (d, OnePoint.some 0)) = g.1 d
    induction d using OnePoint.rec
    case infty => rfl
    case coe v =>
      exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (zero_add (v : U))))
  structureMap_trans _ _ _ _ _ g v w := Subtype.ext <| ContinuousMap.ext fun d => by
    induction d using OnePoint.rec
    case infty => rfl
    case coe x =>
      exact congrArg g.1
        (congrArg OnePoint.some (Subtype.ext (add_assoc (v : U) w x).symm))

/-- The uncurried form `(b, a) ↦ ψ(a)(b)` of `ψ`, as a continuous map. -/
def cofreeInvAux (P Q : (IndexingSet.univ : IndexingSet U))
    (_hPQ : P.1 ≤ Q.1) (ψ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) :
    C(OnePoint ↥(Q.1ᗮ) ×
      OnePoint ↥(Q.1 ⊓ P.1ᗮ), T) :=
  ⟨fun r => (ψ.1 r.2).1 r.1,
    continuous_eval.comp ((continuous_subtype_val.comp
      (ψ.1.continuous.comp continuous_snd)).prodMk
        continuous_fst)⟩

theorem cofreeInvAux_factors (P Q : (IndexingSet.univ : IndexingSet U))
    (hPQ : P.1 ≤ Q.1) (ψ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) :
    Function.FactorsThrough (cofreeInvAux t₀ P Q hPQ ψ) (sphereAdd P Q hPQ) := by
  refine factorsThrough_smashExt (injective_addMap P Q hPQ)
    (fun r => cofreeInvAux t₀ P Q hPQ ψ r) t₀ ?_
  rintro ⟨d, e⟩ (hd | he)
  · have hstep := congrArg (ψ.1 e).1 hd
    exact hstep.trans (ψ.1 e).2
  · exact (congrArg (fun c => (ψ.1 c).1 d) he).trans
      (congrArg (fun k : (cofreePre U t₀).space Q => k.1 d) ψ.2)

/-- The inverse of `î_{P,Q}`, sending `ψ` to the function `b + a ↦ ψ(a)(b)`. -/
def cofreeInv (P Q : (IndexingSet.univ : IndexingSet U))
    (hPQ : P.1 ≤ Q.1) (ψ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) :
    (cofreePre U t₀).space P :=
  ⟨(isQuotientMap_sphereAdd P Q hPQ).lift _
      (cofreeInvAux_factors t₀ P Q hPQ ψ),
    (DFunLike.congr_fun
      ((isQuotientMap_sphereAdd P Q hPQ).lift_comp _
        (cofreeInvAux_factors t₀ P Q hPQ ψ)) (∞, ∞)).trans
      (ψ.1 ∞).2⟩

theorem cofreeInv_apply (P Q : (IndexingSet.univ : IndexingSet U))
    (hPQ : P.1 ≤ Q.1) (ψ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q)) (r) :
    (cofreeInv t₀ P Q hPQ ψ).1 (sphereAdd P Q hPQ r) = (ψ.1 r.2).1 r.1 := by
  have hcomp := (isQuotientMap_sphereAdd P Q hPQ).lift_comp
    (cofreeInvAux t₀ P Q hPQ ψ) (cofreeInvAux_factors t₀ P Q hPQ ψ)
  exact DFunLike.congr_fun hcomp r

theorem continuous_cofreeInv (P Q : (IndexingSet.univ : IndexingSet U))
    (hPQ : P.1 ≤ Q.1) : Continuous (cofreeInv t₀ P Q hPQ) := by
  have hρ := (sphereAdd P Q hPQ).continuous
  -- Properness of `ρ_{P,Q}` keeps its product with an identity map a quotient map.
  have hprod : IsQuotientMap (Prod.map id (sphereAdd P Q hPQ) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ))
        ((cofreePre U t₀).base Q) × (OnePoint ↥(Q.1ᗮ) ×
          OnePoint ↥(Q.1 ⊓ P.1ᗮ)) → _ × OnePoint ↥(P.1ᗮ)) := by
    refine IsClosedMap.isQuotientMap ?_ (continuous_id.prodMap hρ)
      (Function.surjective_id.prodMap (surjective_sphereAdd P Q hPQ))
    exact (isProperMap_id.prodMap hρ.isProperMap).isClosedMap
  refine Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  rw [hprod.continuous_iff]
  exact (continuous_eval.comp
    ((continuous_subtype_val.comp
      (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd))).congr fun r =>
        (cofreeInv_apply t₀ P Q hPQ r.1 r.2).symm

theorem cofreePre_isSpectrum :
    (cofreePre U t₀).IsSpectrum := by
  intro P Q hPQ
  have invAdj : Function.LeftInverse (cofreeInv t₀ P Q hPQ)
      ((cofreePre U t₀).adjointStructureMap P Q hPQ) := by
    intro k
    refine Subtype.ext (ContinuousMap.ext fun d => ?_)
    rcases surjective_sphereAdd P Q hPQ d with ⟨r, rfl⟩
    exact cofreeInv_apply t₀ P Q hPQ _ r
  have adjInv : Function.RightInverse (cofreeInv t₀ P Q hPQ)
      ((cofreePre U t₀).adjointStructureMap P Q hPQ) := by
    intro ω
    refine Subtype.ext (ContinuousMap.ext fun e => ?_)
    refine Subtype.ext (ContinuousMap.ext fun d => ?_)
    exact cofreeInv_apply t₀ P Q hPQ ω (d, e)
  let adj : (cofreePre U t₀).space P ≃ₜ ContinuousMap.BasedMap
      (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreePre U t₀).base Q) :=
    { toFun := (cofreePre U t₀).adjointStructureMap P Q hPQ
      invFun := cofreeInv t₀ P Q hPQ
      left_inv := invAdj
      right_inv := adjInv
      continuous_toFun :=
        ((cofreePre U t₀).structureMap P Q hPQ).curry.continuous.subtype_mk _
      continuous_invFun := continuous_cofreeInv t₀ P Q hPQ }
  exact adj.isHomeomorph

variable (U) in
/-- The spectrum underlying `cofreePre`. At `P` it is `Ω^{U-P} T = map_*(S^{U-P}, T)`, so that
at `U` one finds a copy of `T`. -/
def cofreeSpectrum :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U) where
  obj := cofreePre U t₀
  property := cofreePre_isSpectrum t₀

/-- Evaluation `map_*(S^{U-U}, T) → T` at the point `0` of `S⁰`. -/
def ev0 :
    C((cofreePre U t₀).space topIdx, T) :=
  ⟨fun k => k.1 (OnePoint.some 0),
    (continuous_eval_const _).comp
      continuous_subtype_val⟩

variable (U) in
/-- The inverse `T → map_*(S^{U-U}, T)` of `ev0`, taking `t` to the based map whose value at `0`
is `t`. -/
def topEmb :
    C(T, (cofreePre U t₀).space topIdx) :=
  ⟨fun t => ⟨⟨fun d => d.elim t₀ fun _ => t,
      continuous_of_discreteTopology⟩, rfl⟩,
    (ContinuousMap.curry ⟨fun r : T ×
        OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ) =>
      r.2.elim t₀ fun _ => r.1, continuous_prod_of_discrete_right.2 fun d => by
        induction d using OnePoint.rec
        case infty => exact continuous_const
        case coe => exact continuous_id⟩).continuous.subtype_mk _⟩

theorem topEmb_ev0
    (k : (cofreePre U t₀).space topIdx) :
    topEmb U t₀ (ev0 t₀ k) = k := by
  refine Subtype.ext (ContinuousMap.ext fun d => ?_)
  induction d using OnePoint.rec
  case infty => exact k.2.symm
  case coe v =>
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    rfl

end Cofree

section TopLift

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {X : Prespectrum.{0, 0}
    (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{0, 0}
    (IndexingSet.univ : IndexingSet U)}

theorem hom_ext_top {φ₁ φ₂ : X ⟶ Y.obj}
    (htop : ∀ c, φ₁.map topIdx c = φ₂.map topIdx c) :
    φ₁ = φ₂ := by
  refine Prespectrum.Hom.ext (funext fun P => ContinuousMap.ext fun c => ?_)
  refine (Y.property P topIdx (le_topIdx _)).injective
    (Subtype.ext (ContinuousMap.ext fun d => ?_))
  calc Y.obj.structureMap P topIdx (le_topIdx _) (φ₁.map P c, d)
      = φ₁.map topIdx (X.structureMap P topIdx (le_topIdx _) (c, d)) :=
        (φ₁.map_structureMap P topIdx (le_topIdx _) (c, d)).symm
    _ = φ₂.map topIdx (X.structureMap P topIdx (le_topIdx _) (c, d)) := htop _
    _ = Y.obj.structureMap P topIdx (le_topIdx _) (φ₂.map P c, d) :=
        φ₂.map_structureMap P topIdx (le_topIdx _) (c, d)

variable (θ : C(X.space topIdx, Y.obj.space topIdx))
  (hθ : θ (X.base topIdx) = Y.obj.base topIdx)

/-- The level `P` of `topLift`, which is `î^X_{P,U}`, then composition with `θ`, then the
inverse of the homeomorphism `î^Y_{P,U}`. -/
def topLiftMap (P : (IndexingSet.univ : IndexingSet U)) :
    C(X.space P, Y.obj.space P) :=
  ⟨fun c => (Y.property P topIdx (le_topIdx _)).homeomorph.symm
      ⟨θ.comp (X.adjointStructureMap P topIdx (le_topIdx _) c).1,
        (congrArg θ (X.structureMap_infty P topIdx (le_topIdx _) c)).trans hθ⟩,
    (Y.property P topIdx (le_topIdx _)).homeomorph.symm.continuous.comp
      (((ContinuousMap.continuous_postcomp θ).comp
        (X.structureMap P topIdx (le_topIdx _)).curry.continuous).subtype_mk _)⟩

theorem topLiftMap_spec (P : (IndexingSet.univ : IndexingSet U))
    (c : X.space P) (d) :
    Y.obj.structureMap P topIdx (le_topIdx _)
        (topLiftMap θ hθ P c, d)
      = θ (X.structureMap P topIdx (le_topIdx _) (c, d)) :=
  congrArg (fun ω => ω.1 d)
    ((Y.property P topIdx (le_topIdx _)).homeomorph.apply_symm_apply _)

theorem topLiftMap_base (P : (IndexingSet.univ : IndexingSet U)) :
    topLiftMap θ hθ P (X.base P)
      = Y.obj.base P := by
  refine (Y.property P topIdx (le_topIdx _)).injective
    (Subtype.ext (ContinuousMap.ext fun d => ?_))
  calc Y.obj.structureMap P topIdx (le_topIdx _) (topLiftMap θ hθ P (X.base P), d)
      = θ (X.structureMap P topIdx (le_topIdx _) (X.base P, d)) :=
        topLiftMap_spec θ hθ P _ d
    _ = θ (X.base topIdx) := by rw [X.structureMap_base]
    _ = Y.obj.base topIdx := hθ
    _ = Y.obj.structureMap P topIdx (le_topIdx _) (Y.obj.base P, d) := by
        rw [Y.obj.structureMap_base]

/-- A based map `θ` between the top levels extends to a map of prespectra `X → Y`. -/
def topLift :
    X ⟶ Y.obj where
  map := topLiftMap θ hθ
  map_base := topLiftMap_base θ hθ
  map_structureMap P Q hPQ := by
    rintro ⟨c, d⟩
    refine (Y.property Q topIdx (le_topIdx _)).injective
      (Subtype.ext (ContinuousMap.ext fun e => ?_))
    refine (topLiftMap_spec θ hθ Q (X.structureMap P Q hPQ (c, d)) e).trans ?_
    change θ (X.structureMap Q topIdx (le_topIdx _) (X.structureMap P Q hPQ (c, d), e)) =
      Y.obj.structureMap Q topIdx (le_topIdx _)
        (Y.obj.structureMap P Q hPQ (topLiftMap θ hθ P c, d), e)
    induction d using OnePoint.rec
    case infty =>
      rw [Y.obj.structureMap_infty, Y.obj.structureMap_base,
        X.structureMap_infty, X.structureMap_base, hθ]
    case coe v =>
      induction e using OnePoint.rec
      case infty => rw [X.structureMap_infty, hθ, Y.obj.structureMap_infty]
      case coe w =>
        rw [X.structureMap_trans, Y.obj.structureMap_trans]
        exact (topLiftMap_spec θ hθ P c _).symm

theorem topLift_top (c : X.space topIdx) :
    (topLift θ hθ).map topIdx c = θ c := by
  refine (Y.obj.structureMap_self topIdx (topLiftMap θ hθ topIdx c)).symm.trans ?_
  refine (topLiftMap_spec θ hθ topIdx c _).trans ?_
  exact congrArg θ (X.structureMap_self topIdx c)

end TopLift

section Smash2

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {S T : Type} [TopologicalSpace S]
  [TopologicalSpace T]
variable (s₀ : S) (t₀ : T)
variable {J : Type} [TopologicalSpace J]
  (p : C(S × OnePoint J, T))
variable (hp₁ : ∀ c, p (s₀, c) = t₀)
  (hp₂ : ∀ s, p (s, ∞) = t₀)

theorem topEmb_base :
    topEmb U s₀ s₀ = (cofreePre U s₀).base topIdx := by
  refine Subtype.ext (ContinuousMap.ext fun d => ?_)
  induction d using OnePoint.rec
  all_goals rfl

/-- `cofreeSmash` before currying, that is, `((k, c), d) ↦ p(k(d), c)`. -/
def cofreeSmashAux (P : (IndexingSet.univ : IndexingSet U)) :
    C(((cofreePre U s₀).space P × OnePoint J) ×
      OnePoint ↥(P.1ᗮ), T) :=
  ⟨fun r => p (r.1.1.1 r.2, r.1.2),
    p.continuous.comp
      ((continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))⟩

/-- The pairing `(E' ∧ J⁺)_pre → E` that `p` induces: levelwise, `(k, c)` goes to the based map
`p(k(-), c)`. -/
def cofreeSmash :
    SpacePairingHom (cofreePre U s₀)
      (∞ : OnePoint J) (cofreePre U t₀) where
  map P :=
    ⟨fun r => ⟨(cofreeSmashAux s₀ p P).curry r,
        (congrArg (fun s => p (s, r.2)) r.1.2).trans (hp₁ _)⟩,
      (cofreeSmashAux s₀ p P).curry.continuous.subtype_mk _⟩
  map_base_left _ c :=
    Subtype.ext <| ContinuousMap.ext fun _ => hp₁ c
  map_base_right _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => hp₂ _
  map_structureMap := fun _ _ _ _ _ => rfl

theorem cofreeSmash_topEmb (s : S)
    (c : OnePoint J) :
    (cofreeSmash s₀ t₀ p hp₁ hp₂).map topIdx (topEmb U s₀ s, c)
      = topEmb U t₀ (p (s, c)) := by
  refine Subtype.ext (ContinuousMap.ext fun d => ?_)
  induction d using OnePoint.rec
  case infty => exact hp₁ c
  case coe => rfl

/-- Let `p : S × J⁺ → T` be a quotient map that identifies nothing beyond collapsing the wedge.
Then `cofreeSmash` exhibits the spectrum with top level `T` as the smash product of `J⁺` with the
spectrum with top level `S`. -/
theorem cofreeSmash_universal
    (hquot : IsQuotientMap p)
    (hcol : ∀ {Z : Type} (F : S × OnePoint J → Z) (z : Z),
      (∀ r : S × OnePoint J, (r.1 = s₀ ∨ r.2 = ∞) → F r = z) →
        Function.FactorsThrough F p)
    (Y : Spectrum.{0, 0}
      (IndexingSet.univ : IndexingSet U))
    (γ : SpacePairingHom (cofreePre U s₀)
      (∞ : OnePoint J) Y.obj) :
    ∃! f : cofreeSpectrum U t₀ ⟶ Y, ∀ P,
      (f.hom.map P).comp
        ((cofreeSmash s₀ t₀ p hp₁ hp₂).map P) = γ.map P := by
  -- Restrict `γ` to the top level and regard it as a map on `S × J⁺`; it factors through `p`.
  let F : C(S × OnePoint J, Y.obj.space topIdx) :=
    (γ.map topIdx).comp
      ((topEmb U s₀).prodMap (ContinuousMap.id (OnePoint J)))
  have hF : Function.FactorsThrough F p := by
    refine hcol F (Y.obj.base topIdx) ?_
    rintro ⟨s, c⟩ (hs | hc)
    · have hb := (congrArg (topEmb U s₀) hs).trans (topEmb_base s₀)
      exact (congrArg (fun k => γ.map topIdx (k, c)) hb).trans
        (γ.map_base_left topIdx c)
    · exact (congrArg (fun e => γ.map topIdx (topEmb U s₀ s, e)) hc).trans
        (γ.map_base_right topIdx _)
  have hlift : ∀ r, hquot.lift F hF (p r) = F r :=
    fun r => DFunLike.congr_fun (hquot.lift_comp F hF) r
  let θ : C((cofreePre U t₀).space topIdx, Y.obj.space topIdx) :=
    (hquot.lift F hF).comp (ev0 (U := U) t₀)
  have hbase : hquot.lift F hF t₀ = Y.obj.base topIdx := by
    calc hquot.lift F hF t₀
        = hquot.lift F hF (p (s₀, ∞)) := by rw [hp₂ s₀]
      _ = F (s₀, ∞) := hlift _
      _ = Y.obj.base topIdx := γ.map_base_right topIdx _
  have hθ : θ ((cofreePre U t₀).base topIdx)
      = Y.obj.base topIdx := hbase
  -- Extending `θ` to all levels gives back `γ`.
  have hext : ∀ P,
      ((ObjectProperty.homMk (topLift θ hθ) : cofreeSpectrum U t₀ ⟶ Y).hom.map P).comp
        ((cofreeSmash s₀ t₀ p hp₁ hp₂).map P) = γ.map P := by
    intro P
    refine ContinuousMap.ext ?_
    rintro ⟨k, c⟩
    refine (Y.property P topIdx (le_topIdx _)).injective
      (Subtype.ext (ContinuousMap.ext fun d => ?_))
    refine Eq.trans ?_ (γ.map_structureMap P topIdx (le_topIdx _) (k, d) c)
    refine (topLiftMap_spec θ hθ P _ d).trans ?_
    refine (hlift
      (ev0 s₀ ((cofreePre U s₀).structureMap P topIdx (le_topIdx _) (k, d)), c)).trans ?_
    exact congrArg (fun e => γ.map topIdx (e, c)) (topEmb_ev0 s₀ _)
  refine ⟨ObjectProperty.homMk (topLift θ hθ), hext, fun f hf => ?_⟩
  -- Two extensions agree, since the pairing hits every point of the top level.
  refine ObjectProperty.hom_ext _ (hom_ext_top fun k => ?_)
  rcases hquot.surjective (ev0 t₀ k) with ⟨⟨s, c⟩, hsc⟩
  have hk : (cofreeSmash s₀ t₀ p hp₁ hp₂).map topIdx (topEmb U s₀ s, c) = k :=
    (cofreeSmash_topEmb s₀ t₀ p hp₁ hp₂ s c).trans
      ((congrArg (topEmb U t₀) hsc).trans (topEmb_ev0 t₀ k))
  have hagree := (hf topIdx).trans (hext topIdx).symm
  have hpoint := DFunLike.congr_fun hagree (topEmb U s₀ s, c)
  rw [← hk]
  exact hpoint

end Smash2

section Spectrification

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable (X : Prespectrum.{0, 0}
  (IndexingSet.univ : IndexingSet U))

/-- The spectrification `L X`. As `U` belongs to the indexing set, the top level `X_U` determines
it: it is the spectrum `P ↦ map_*(S^{U-P}, X_U)`. -/
abbrev spectrification :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U) :=
  cofreeSpectrum U
    (X.base topIdx)

/-- The unit `X → L X`. On top levels it is the identification `X_U ≅ map_*(S⁰, X_U)`. -/
def spectrificationUnit :
    X ⟶ (spectrification X).obj :=
  topLift (Y := spectrification X)
    (topEmb U (X.base topIdx)) (topEmb_base _)

theorem spectrificationUnit_top
    (c : X.space topIdx) :
    (spectrificationUnit X).map topIdx c
      = topEmb U (X.base topIdx) c :=
  topLift_top (Y := spectrification X)
    (topEmb U (X.base topIdx)) (topEmb_base _) c

/-- The universal property of the unit: every map from `X` to a spectrum factors uniquely through
`X → L X`. -/
theorem spectrification_universal
    (Y : Spectrum.{0, 0}
      (IndexingSet.univ : IndexingSet U))
    (φ : X ⟶ Y.obj) :
    ∃! f : spectrification X ⟶ Y,
      spectrificationUnit X ≫ f.hom = φ := by
  let θ : C((cofreePre U (X.base topIdx)).space topIdx,
      Y.obj.space topIdx) :=
    (φ.map topIdx).comp
      (ev0 (U := U) (X.base topIdx))
  have hθ : θ ((cofreePre U (X.base topIdx)).base topIdx)
      = Y.obj.base topIdx := φ.map_base topIdx
  have hlift := topLift_top (X := (spectrification X).obj) (Y := Y) θ hθ
  refine ⟨ObjectProperty.homMk
    (topLift (X := (spectrification X).obj) θ hθ), ?_, ?_⟩
  · refine hom_ext_top fun c => ?_
    change (topLift (X := (spectrification X).obj) θ hθ).map topIdx
      ((spectrificationUnit X).map topIdx c) = φ.map topIdx c
    exact (congrArg _ (spectrificationUnit_top X c)).trans (hlift _)
  · intro f hf
    refine ObjectProperty.hom_ext _ (hom_ext_top fun k => ?_)
    have hk : k = (spectrificationUnit X).map topIdx
        (ev0 (U := U) (X.base topIdx) k) :=
      (topEmb_ev0 (U := U) (X.base topIdx) k).symm.trans
        (spectrificationUnit_top X _).symm
    calc f.hom.map topIdx k
        = f.hom.map topIdx ((spectrificationUnit X).map topIdx
            (ev0 (U := U) (X.base topIdx) k)) := congrArg (f.hom.map topIdx) hk
      _ = φ.map topIdx (ev0 (U := U) (X.base topIdx) k) :=
          congrArg (fun χ : X ⟶ Y.obj =>
            χ.map topIdx (ev0 (U := U) (X.base topIdx) k)) hf
      _ = (topLift (X := (spectrification X).obj) θ hθ).map topIdx k :=
          (hlift k).symm

end Spectrification

section Thom

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
variable {U' : Type} [NormedAddCommGroup U']
  [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U']
variable {B : Type} [TopologicalSpace B]
  (β : C(B, LinearIsometrySpace U U'))

/-- For finite-dimensional `U'`, the spectrum `Mβ_P`, constructed as the spectrification
`L(𝒯βP)`. -/
def isometryThomSpectrumOf
    (P : IndexingSet.univ (U := U)) :
    IsometryThomSpectrum β P where
  spectrum :=
    spectrification (isometryThomPrespectrum β P)
  unit :=
    spectrificationUnit _
  universal :=
    spectrification_universal _

/-- The spectra `Mβ_P` assembled into the family `Mβ`. The map
`ρ_{P,Q} = L(Σ^{Q-P}𝒯βQ → 𝒯βP)` is, at each level, composition with the top level of the
transitivity map. -/
def isometryThomFamilyOf :
    IsometryThomFamily β where
  spectrum P :=
    isometryThomSpectrumOf β P
  rho P Q hPQ :=
    cofreeSmash _ _
      ((isometryThomTransition β P Q hPQ).map topIdx)
      ((isometryThomTransition β P Q hPQ).map_base_left topIdx)
      ((isometryThomTransition β P Q hPQ).map_base_right topIdx)
  rho_unit P Q hPQ R c d := by
    let tr := isometryThomTransition β P Q hPQ
    let ηQ := spectrificationUnit (isometryThomPrespectrum β Q)
    let ηP := spectrificationUnit (isometryThomPrespectrum β P)
    refine (cofreePre_isSpectrum
      ((isometryThomPrespectrum β P).base topIdx) R topIdx
        (le_topIdx _)).injective (Subtype.ext (ContinuousMap.ext fun e => ?_))
    have hQ := (ηQ.map_structureMap R topIdx (le_topIdx _) (c, e)).symm.trans
      (spectrificationUnit_top (isometryThomPrespectrum β Q) _)
    have htr := tr.map_structureMap R topIdx (le_topIdx _) (c, e) d
    -- Move to the top level, where the pairing is the transitivity map itself.
    refine ((cofreeSmash (U := U') _ _ (tr.map topIdx) (tr.map_base_left topIdx)
      (tr.map_base_right topIdx)).map_structureMap R topIdx (le_topIdx _)
        (ηQ.map R c, e) d).symm.trans ?_
    refine (congrArg (fun k => (cofreeSmash (U := U') _ _ (tr.map topIdx)
      (tr.map_base_left topIdx) (tr.map_base_right topIdx)).map topIdx (k, d)) hQ).trans ?_
    refine (cofreeSmash_topEmb _ _ _ _ _ _ d).trans ?_
    refine (congrArg (topEmb U' _) htr).trans ?_
    exact (spectrificationUnit_top (isometryThomPrespectrum β P) _).symm.trans
      (ηP.map_structureMap R topIdx (le_topIdx _) (tr.map R (c, d), e))

end Thom

section SmashFamily

variable {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

variable (U) in
/-- The object `E(S⁰)` of `S(U; U)`. At `P` it has the spectrum `Σ^∞_P S⁰`, whose top level is
`S^{U-P}`. Its transition `ρ_{P,Q} : S^{U-Q} ∧ S^{Q-P} → S^{U-P}` is addition of vectors,
`(c, v) ↦ v + c`. -/
def sphereObj :
    SpectrumFamily.{0, 0, 0} U U where
  spectrum P :=
    cofreeSpectrum U (∞ : OnePoint ↥(P.1ᗮ))
  rho P Q hPQ :=
    cofreeSmash (∞ : OnePoint ↥(Q.1ᗮ))
      (∞ : OnePoint ↥(P.1ᗮ)) (sphereAdd P Q hPQ)
      (fun _ => rfl) (sphereAdd_infty_right P Q hPQ)
  rho_universal P Q hPQ Y γ :=
    cofreeSmash_universal _ _ _ _ _
      (isQuotientMap_sphereAdd P Q hPQ)
      (fun k s hs =>
        factorsThrough_smashExt (injective_addMap P Q hPQ) k s hs) Y γ
  rho_self P R k := by
    have zeroAdd : ∀ c : OnePoint ↥(P.1ᗮ),
        sphereAdd P P le_rfl (c, OnePoint.some 0) = c := by
      intro c
      induction c using OnePoint.rec
      case infty => rfl
      case coe p =>
        exact congrArg OnePoint.some (Subtype.ext (zero_add (p : U)))
    refine Subtype.ext (ContinuousMap.ext fun d => ?_)
    exact zeroAdd (k.1 d)
  rho_trans P Q R hPQ hQR Z k v w := by
    have hvw : (v : U) + w ∈ R.1 ⊓ P.1ᗮ :=
      Submodule.mem_inf.2
        ⟨add_mem (hQR v.2.1) w.2.1,
          add_mem v.2.2 (Submodule.orthogonal_le hPQ w.2.2)⟩
    have addAssoc : ∀ c : OnePoint ↥(R.1ᗮ),
        sphereAdd P Q hPQ
            (sphereAdd Q R hQR (c, OnePoint.some w), OnePoint.some v)
          = sphereAdd P R (hPQ.trans hQR)
              (c, OnePoint.some ⟨(v : U) + w, hvw⟩) := by
      intro c
      induction c using OnePoint.rec
      case infty => rfl
      case coe r =>
        exact congrArg OnePoint.some
          (Subtype.ext (add_assoc (v : U) w r).symm)
    refine Subtype.ext (ContinuousMap.ext fun d => ?_)
    exact addAssoc (k.1 d)

/-- The homeomorphism between `Pᗮ` and `U ⊓ Pᗮ`. -/
def orthTop
    (P : (IndexingSet.univ : IndexingSet U)) :
    ↥(P.1ᗮ) ≃ₜ
      ↥((topIdx : IndexingSet.univ (U := U)).1 ⊓ P.1ᗮ) where
  toFun p := ⟨p, Submodule.mem_top, p.2⟩
  invFun q := ⟨q, q.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun :=
    continuous_subtype_val.subtype_mk _
  continuous_invFun :=
    continuous_subtype_val.subtype_mk _

/-- The comparison of the two models of `S^{U-P}`, obtained from `Pᗮ ≅ U ⊓ Pᗮ` by one-point
compactification. -/
def topSphere
    (P : (IndexingSet.univ : IndexingSet U)) :
    C(OnePoint ↥(P.1ᗮ),
      OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1 ⊓ P.1ᗮ)) where
  toFun := (orthTop P).onePointCongr
  continuous_toFun := (orthTop P).onePointCongr.continuous

variable
  (D : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))

/-- The leg at `P` before currying, `((k, y), d) ↦ i_{P,U}(y, k(d))`. -/
def smashUnitAux
    (P R : (IndexingSet.univ : IndexingSet U)) :
    C(((cofreePre U (∞ : OnePoint ↥(P.1ᗮ))).space R × D.obj.space P) ×
        OnePoint ↥(R.1ᗮ),
      D.obj.space topIdx) where
  toFun r :=
    D.obj.structureMap P topIdx (le_topIdx P)
      (r.1.2, topSphere P (r.1.1.1 r.2))
  continuous_toFun :=
    (D.obj.structureMap P topIdx (le_topIdx P)).continuous.comp <|
      (continuous_snd.comp continuous_fst).prodMk <|
        (topSphere P).continuous.comp <|
          continuous_eval.comp <|
            (continuous_subtype_val.comp <|
              continuous_fst.comp continuous_fst).prodMk continuous_snd

/-- The map `E(S⁰)_P ∧ D_P → E(S⁰) ∧ D` out of the stage `P`. At every level it sends `(k, y)`
to `i_{P,U}(y, k(-))`. -/
def smashUnit
    (P : (IndexingSet.univ : IndexingSet U)) :
    SpacePairingHom ((sphereObj U).spectrum P).obj
      (D.obj.base P) (cofreePre U (D.obj.base topIdx)) where
  map R :=
    ⟨fun r => ⟨(smashUnitAux D P R).curry r,
        (congrArg (fun c => D.obj.structureMap P topIdx (le_topIdx P)
          (r.2, topSphere P c)) r.1.2).trans
            (D.obj.structureMap_infty _ _ _ _)⟩,
      (smashUnitAux D P R).curry.continuous.subtype_mk _⟩
  map_base_left _ y :=
    Subtype.ext <| ContinuousMap.ext fun _ =>
      D.obj.structureMap_infty _ _ _ y
  map_base_right _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ =>
      D.obj.structureMap_base _ _ _ _
  map_structureMap := fun _ _ _ _ _ => rfl

/-- The cocone formed by the legs `E(S⁰)_P ∧ D_P → E(S⁰) ∧ D`, which are compatible with the
transitions. -/
def smashCocone :
    SpectrumFamily.SpectrumSmashHom (sphereObj U) D
      (cofreeSpectrum U (D.obj.base topIdx)) where
  map := smashUnit D
  map_rho P Q hPQ R k b y := by
    have onSphere : ∀ c : OnePoint ↥(Q.1ᗮ),
        D.obj.structureMap P topIdx (le_topIdx P)
            (y, topSphere P (sphereAdd P Q hPQ (c, b)))
          = D.obj.structureMap Q topIdx (le_topIdx Q)
              (D.obj.structureMap P Q hPQ (y, b), topSphere Q c) := by
      intro c
      induction c using OnePoint.rec
      case infty =>
        refine (D.obj.structureMap_infty _ _ _ _).trans ?_
        exact (D.obj.structureMap_infty _ _ _ _).symm
      case coe q =>
        induction b using OnePoint.rec
        case infty =>
          refine (D.obj.structureMap_infty _ _ _ _).trans ?_
          rw [D.obj.structureMap_infty]
          exact (D.obj.structureMap_base _ _ _ _).symm
        case coe w =>
          exact (congrArg
            (fun v => D.obj.structureMap P topIdx (le_topIdx P)
              (y, OnePoint.some v)) (Subtype.ext rfl)).trans
            (D.obj.structureMap_trans P Q topIdx hPQ (le_topIdx Q) y w
              (orthTop Q q)).symm
    refine Subtype.ext (ContinuousMap.ext fun d => ?_)
    exact onSphere (k.1 d)

/-- The point of `map_*(S⁰, S⁰)`, level `U` of `E(S⁰)_U`, given by the identity of `S⁰`. This is
the point that is not the base point. -/
def sphereOne :
    (cofreePre U
      (∞ : OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ))).space topIdx :=
  ⟨ContinuousMap.id _, rfl⟩

theorem smashUnit_sphereOne
    (c : D.obj.space topIdx) :
    (smashUnit D topIdx).map topIdx (sphereOne, c)
      = topEmb U (D.obj.base topIdx) c := by
  refine Subtype.ext (ContinuousMap.ext fun d => ?_)
  induction d using OnePoint.rec
  case infty =>
    exact D.obj.structureMap_infty _ _ _ _
  case coe p =>
    obtain rfl : p = 0 := Subsingleton.elim p 0
    exact (congrArg
      (fun v => D.obj.structureMap topIdx topIdx _ (c, OnePoint.some v))
      (Subtype.ext rfl)).trans (D.obj.structureMap_self topIdx c)

theorem sphereOne_cases
    (k : (cofreePre U
      (∞ : OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ))).space topIdx) :
    k = (cofreePre U _).base topIdx ∨ k = sphereOne := by
  -- Based maps out of `S⁰` that agree at `0` are equal.
  have atZero : ∀ l : (cofreePre U
      (∞ : OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ))).space topIdx,
      k.1 (OnePoint.some 0) = l.1 (OnePoint.some 0) → k = l := by
    intro l hl
    refine Subtype.ext (ContinuousMap.ext fun d => ?_)
    induction d using OnePoint.rec
    case infty => exact k.2.trans l.2.symm
    case coe p =>
      obtain rfl : p = 0 := Subsingleton.elim p 0
      exact hl
  have byValue : ∀ c, k.1 (OnePoint.some 0) = c →
      (k = (cofreePre U _).base topIdx ∨ k = sphereOne) := by
    intro c
    induction c using OnePoint.rec
    case infty => exact fun hc => Or.inl (atZero _ hc)
    case coe p =>
      obtain rfl : p = 0 := Subsingleton.elim p 0
      exact fun hc => Or.inr (atZero _ hc)
  exact byValue _ rfl

/-- The composite of a pairing `X ∧ T → Y` with a map of prespectra `Y → Z`. -/
def smashComp
    {X Y Z : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
    {T : Type} [TopologicalSpace T] {t₀ : T}
    (γ : SpacePairingHom X t₀ Y) (χ : Y ⟶ Z) :
    SpacePairingHom X t₀ Z where
  map R := (χ.map R).comp (γ.map R)
  map_base_left R t :=
    (congrArg (χ.map R) (γ.map_base_left R t)).trans (χ.map_base R)
  map_base_right R c :=
    (congrArg (χ.map R) (γ.map_base_right R c)).trans (χ.map_base R)
  map_structureMap R R' hR c t :=
    (congrArg (χ.map R') (γ.map_structureMap R R' hR c t)).trans
      (χ.map_structureMap R R' hR _)

/-- The map of prespectra `X → Y` that a pairing `X ∧ T → Y` gives at a fixed point `t ∈ T`. -/
def smashSlice
    {X Y : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
    {T : Type} [TopologicalSpace T] {t₀ : T}
    (γ : SpacePairingHom X t₀ Y) (t : T) :
    X ⟶ Y where
  map R :=
    (γ.map R).comp ⟨fun c => (c, t), continuous_id.prodMk continuous_const⟩
  map_base R := γ.map_base_left R t
  map_structureMap R R' hR c := γ.map_structureMap R R' hR c t

/-- A pairing `X ∧ T → Y` into a spectrum is determined by its top level. -/
theorem smashHom_ext_top
    {X : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
    {T : Type} [TopologicalSpace T] {t₀ : T}
    {Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
    (γ δ : SpacePairingHom X t₀ Y.obj)
    (htop : ∀ r, γ.map topIdx r = δ.map topIdx r)
    (R) (r) : γ.map R r = δ.map R r := by
  obtain ⟨c, t⟩ := r
  refine (Y.property R topIdx (le_topIdx _)).injective
    (Subtype.ext (ContinuousMap.ext fun d => ?_))
  refine Eq.trans ?_ (δ.map_structureMap R topIdx (le_topIdx _) (c, d) t)
  refine Eq.trans ?_ (htop _)
  exact (γ.map_structureMap R topIdx (le_topIdx _) (c, d) t).symm

/-- The pairing `(k, b) ↦ γ_U(k, i_{P,U}(y, b))` belonging to a fixed `y ∈ D_P`. -/
def smashRhoSide
    {Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U)}
    (γ : SpectrumFamily.SpectrumSmashHom (sphereObj U) D Y)
    (P : (IndexingSet.univ : IndexingSet U))
    (y : D.obj.space P) :
    SpacePairingHom
      ((sphereObj U).spectrum topIdx).obj
      (∞ : OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1 ⊓ P.1ᗮ))
      Y.obj where
  map R :=
    ⟨fun r => (γ.map topIdx).map R
        (r.1, D.obj.structureMap P topIdx (le_topIdx P) (y, r.2)),
      ((γ.map topIdx).map R).continuous.comp <|
        continuous_fst.prodMk <|
          (D.obj.structureMap P topIdx (le_topIdx P)).continuous.comp <|
            continuous_const.prodMk continuous_snd⟩
  map_base_left R _ :=
    (γ.map topIdx).map_base_left R _
  map_base_right R k := by
    have hy : D.obj.structureMap P topIdx (le_topIdx P) (y, ∞)
        = D.obj.base topIdx := D.obj.structureMap_infty _ _ _ _
    change (γ.map topIdx).map R
      (k, D.obj.structureMap P topIdx (le_topIdx P) (y, ∞)) = _
    exact (congrArg (fun z => (γ.map topIdx).map R (k, z)) hy).trans
      ((γ.map topIdx).map_base_right R k)
  map_structureMap R R' hR r _ :=
    (γ.map topIdx).map_structureMap R R' hR r _

/-- The universal property of `E(S⁰) ∧ D` holds for the spectrum with top level `D_U`. -/
theorem smash_universal
    (Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))
    (γ : SpectrumFamily.SpectrumSmashHom (sphereObj U) D Y) :
    ∃! f : cofreeSpectrum U (D.obj.base topIdx) ⟶ Y, ∀ P R,
      (f.hom.map R).comp (((smashCocone D).map P).map R)
        = (γ.map P).map R := by
  -- On top levels the induced map has to be `γ_U(1, -)`.
  let atOne : C(D.obj.space topIdx, Y.obj.space topIdx) :=
    ((γ.map topIdx).map topIdx).comp
      ⟨fun y => (sphereOne, y), continuous_const.prodMk continuous_id⟩
  let θ : C((cofreePre U (D.obj.base topIdx)).space topIdx,
      Y.obj.space topIdx) :=
    atOne.comp (ev0 (U := U) (D.obj.base topIdx))
  have hθ : θ ((cofreePre U (D.obj.base topIdx)).base topIdx)
      = Y.obj.base topIdx :=
    (γ.map topIdx).map_base_right topIdx _
  let f :
      cofreeSpectrum U (D.obj.base topIdx) ⟶ Y :=
    ObjectProperty.homMk
      (topLift (X := (cofreeSpectrum U (D.obj.base topIdx)).obj) θ hθ)
  -- First the leg at `U`.
  have atTop : ∀ R r,
      f.hom.map R ((smashUnit D topIdx).map R r) = (γ.map topIdx).map R r := by
    refine smashHom_ext_top
      (smashComp (smashUnit D topIdx) f.hom) (γ.map topIdx) ?_
    rintro ⟨k, y⟩
    obtain rfl | rfl := sphereOne_cases k
    · refine Eq.trans ?_ ((γ.map topIdx).map_base_left topIdx y).symm
      exact (smashComp (smashUnit D topIdx) f.hom).map_base_left topIdx y
    · refine (congrArg (f.hom.map topIdx) (smashUnit_sphereOne D y)).trans ?_
      exact topLift_top (X := (cofreeSpectrum U (D.obj.base topIdx)).obj)
        (Y := Y) θ hθ _
  -- The universal property of `ρ_{P,U}` then gives the leg at `P`.
  have atLeg : ∀ P R,
      (f.hom.map R).comp (((smashCocone D).map P).map R)
        = (γ.map P).map R := by
    intro P R
    refine ContinuousMap.ext ?_
    rintro ⟨k, y⟩
    have hslice := ((sphereObj U).rho_universal P topIdx (le_topIdx P) Y
      (smashRhoSide D γ P y)).unique
      (y₁ := ObjectProperty.homMk
        (smashSlice (smashComp (smashUnit D P) f.hom) y))
      (y₂ := ObjectProperty.homMk
        (smashSlice (γ.map P) y))
      (fun R' => ContinuousMap.ext fun ⟨l, b⟩ =>
        (congrArg (f.hom.map R')
          ((smashCocone D).map_rho P topIdx (le_topIdx P) R' l b y)).trans
            (atTop R' _))
      (fun R' => ContinuousMap.ext fun ⟨l, b⟩ =>
        γ.map_rho P topIdx (le_topIdx P) R' l b y)
    exact congrArg
      (fun χ : (sphereObj U).spectrum P ⟶ Y => χ.hom.map R k) hslice
  refine ⟨f, atLeg, fun f' hf' => ?_⟩
  refine ObjectProperty.hom_ext _ (hom_ext_top fun c => ?_)
  have hc : (smashUnit D topIdx).map topIdx
      (sphereOne, ev0 (U := U) (D.obj.base topIdx) c) = c :=
    (smashUnit_sphereOne D _).trans
      (topEmb_ev0 (U := U) (D.obj.base topIdx) c)
  rw [← hc]
  refine (DFunLike.congr_fun (hf' topIdx topIdx) _).trans ?_
  exact (DFunLike.congr_fun (atLeg topIdx topIdx) _).symm

/-- The spectrum with top level `D_U` as the smash product `E(S⁰) ∧ D`. -/
def smashSphere :
    SpectrumFamily.SpectrumSmash (sphereObj U) D :=
  ⟨cofreeSpectrum U (D.obj.base topIdx),
    smashCocone D, smash_universal D⟩

end SmashFamily

section TwistedFunction

open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
variable {U' : Type u'} [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

/-- For a single isometry `j`, the pullback `j*Z` serves as the twisted function spectrum
`F[{j}, Z)`; the identity gives the counit `{j} ⋉ j*Z → Z`. -/
def twistedFunctionPoint (j : U →ₗᵢ[ℝ] U')
    (Z : Spectrum.{u', 0} (IndexingSet.univ (U := U'))) :
    TwistedFunction
      (ContinuousMap.const Unit (⟨j⟩ : LinearIsometrySpace U U')) Z where
  spectrum :=
    (Spectrum.pullback j).obj Z
  counit := ⟨fun _ => 𝟙 _, by
    intro K hK P Q hPQ
    by_cases hpt : () ∈ K
    · -- The Thom space is the sphere `S^{Q-jP}`.
      let θ : {r : Unit × Q.1 // r.1 ∈ K ∧
            (r.2 : U') ∈ (mapIsometry j P).1ᗮ} ≃ₜ
          ↥(Q.1 ⊓ (mapIsometry j P).1ᗮ) :=
        { toFun := fun r => ⟨(r.1.2 : U'), r.1.2.2, r.2.2⟩
          invFun := fun q => ⟨((), ⟨q.1, q.2.1⟩), hpt, q.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun :=
            ((continuous_subtype_val.comp continuous_snd).comp
              continuous_subtype_val).subtype_mk _
          continuous_invFun :=
            (continuous_const.prodMk
              (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
      refine ((Z.obj.structureMap _ Q (hPQ () hpt)).continuous.comp
        (continuous_snd.prodMk
          ((Homeomorph.onePointCongr θ).continuous.comp
            continuous_fst))).congr ?_
      rintro ⟨c, z⟩
      induction c using OnePoint.rec
      case infty => exact Z.obj.structureMap_infty _ _ _ z
      case coe r => rfl
    · -- `K` is empty, so the Thom space has only the point `∞`.
      have hall : ∀ c : OnePoint {r : Unit × Q.1 // r.1 ∈ K ∧
          (r.2 : U') ∈ (mapIsometry j P).1ᗮ}, c = ∞ := by
        intro c
        induction c using OnePoint.rec
        case infty => rfl
        case coe r => exact absurd r.2.1 hpt
      exact (continuous_const (y := Z.obj.base Q)).congr fun r => by
        rw [hall r.1]
        rfl⟩
  universal X γ :=
    ⟨ObjectProperty.homMk (γ.hom ()),
      fun _ => Category.comp_id _,
      fun χ hχ => ObjectProperty.hom_ext _
        ((Category.comp_id _).symm.trans (hχ ()))⟩

end TwistedFunction

/-- The linear isometry `ℝ → ℝ²`, `r ↦ (r, 0)`, onto the first axis. -/
def lineIsometry :
    ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single 0 1)
  norm_map' r := by simp [norm_smul]

/-- The space `J(ℝ, ℝ²)` of linear isometries `ℝ → ℝ²`, regarded as a space over itself through
its identity map `α = id`. -/
def planeIsometries :
    ContinuousMap (LinearIsometrySpace ℝ (EuclideanSpace ℝ (Fin 2)))
      (LinearIsometrySpace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ContinuousMap.id _

/-- The whole line `V = ℝ`, as an element of the indexing set of the universe `ℝ`. -/
def lineIdx : IndexingSet.univ (U := ℝ) := topIdx

/-- The spectrum `Mα_ℝ` when `α` is the identity of `J(ℝ, ℝ²)`. It is the spectrification of a
prespectrum `𝒯αℝ`: over `A_{ℝ,V'} = {a | a(ℝ) ⊆ V'}` one has the bundle
`η_{ℝ,V'} = {(a, v') | v' ∈ V' ⊖ a(ℝ)}`, and its Thom space is the level at `V'`. For `V' = ℝ²`
this is the Thom space of the normal line bundle over all of `J(ℝ, ℝ²)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. I, Definitions 6.9, 6.15 and
Lemma 6.16.
Catalogue: ht-con-the-spectra-m-v-and-the-object-m. -/
def planeThomSpectrum :
    IsometryThomSpectrum planeIsometries lineIdx :=
  isometryThomSpectrumOf _ _

/-- The object `Mα` when `α` is the identity of `J(ℝ, ℝ²)`. It consists of the spectra `Mα_0` and
`Mα_ℝ` together with `ρ_{0,ℝ} : Σ^{ℝ} Mα_ℝ → Mα_0`, the image under `L` of the transitivity map
that takes `((a, v), x)` to `(a, v + a(x))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Ch. I, Definitions 6.9, 6.15 and
Lemma 6.16.
Catalogue: ht-con-the-spectra-m-v-and-the-object-m. -/
def planeThomFamily :
    IsometryThomFamily planeIsometries :=
  isometryThomFamilyOf _

/-- The sphere spectrum over the universe `ℝ`, namely `S = Σ^∞_0 S⁰ = E(S⁰)_0`. Its level at `ℝ`
is `S¹` and its level at `0` is `ΩS¹`. -/
def lineSphere :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet ℝ) :=
  (sphereObj ℝ).spectrum
    (UntwistingSanity.botIdx (U := ℝ))

/-- The smash product `E(S⁰) ∧ S` for `E(S⁰)` in `S(ℝ; ℝ)` and `S = Σ^∞_0 S⁰`. It is realised by
the spectrum whose top level is `S¹`; the leg `E(S⁰)_V ∧ S_V → E(S⁰) ∧ S` takes `(ω, x)` to
`i_{V,ℝ}(x, ω(-))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition A.3.5.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-of-a-twisted-object-with-a-spectrum-e. -/
def lineSphereSmash :
    SpectrumFamily.SpectrumSmash (sphereObj ℝ) lineSphere :=
  smashSphere _

/-- The legs `E(S⁰)_V ∧ S_V → E(S⁰) ∧ S` over the universe `ℝ`, assembled into the cocone that
exhibits `E(S⁰) ∧ S` as a colimit.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition A.3.5.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-of-a-twisted-object-with-a-spectrum-e. -/
def lineSphereSmashCocone :
    SpectrumFamily.SpectrumSmashHom (sphereObj ℝ) lineSphere
      lineSphereSmash.spectrum :=
  lineSphereSmash.unit

/-- The sphere spectrum over the universe `ℝ²`, whose level at `Z` is the space of based maps
`map_*(S^{ℝ²-Z}, S²)`. -/
def planeSphere :
    Spectrum.{0, 0} (IndexingSet.univ (U := EuclideanSpace ℝ (Fin 2))) :=
  cofreeSpectrum _
    (∞ : OnePoint (EuclideanSpace ℝ (Fin 2)))

/-- The twisted function spectrum `F[{f}, S) = f*S`, where `f : ℝ → ℝ²` is `t ↦ (t, 0)` and `S` is
the sphere spectrum over `ℝ²`. Here `A = {f}` is a single point, and the counit is the identity.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Proposition 2.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §2, before
Proposition 2.1; §4, before Theorem 4.5.
Catalogue: ht-def-twisted-function-spectrum. -/
def lineTwistedFunction :
    TwistedFunction
      (ContinuousMap.const Unit
        (⟨lineIsometry⟩ : LinearIsometrySpace ℝ (EuclideanSpace ℝ (Fin 2))))
      planeSphere :=
  twistedFunctionPoint _ _

end Untwisting

end HT.Witnesses.AlgebraicTopology.Spectrum.ChangeOfUniverse
