import Canon.CobordismProgram.CobordismCategory.Embedded
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Lines
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.SmoothFamilies
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Curves as morphisms of the cobordism category

For `d = 1` the graph of a smooth function `u` on `[0, 1]` that vanishes near `0` and `1` is a
cobordism between two points.  Its structure is its tangent vector `(1, u')`, a lift of the tangent
line through the map that takes a non-zero vector of the plane to the line through it.

## Main definitions

* `ComparisonTheorems.CobordismCategory.Profile`: the functions.
* `ComparisonTheorems.CobordismCategory.Profile.curve`, `ComparisonTheorems.CobordismCategory.Profile.arrow`:
  the curve as a cobordism and as a morphism.
* `ComparisonTheorems.CobordismCategory.Profile.embedding`, `ComparisonTheorems.CobordismCategory.Profile.lift`:
  the curve as an embedding of `[0, 1]`, with its tangent vectors.

## Main results

* `ComparisonTheorems.CobordismCategory.Profile.continuous_embedding`,
  `ComparisonTheorems.CobordismCategory.Profile.continuous_lift`: smooth families are continuous.
-/

open CategoryTheory HigherBord Manifold Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- The vector `(1, s)` of the plane. -/
def slopeVector (s : ℝ) : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} :=
  ⟨!₂[1, s], fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩

/-- The vector `(1, s)` depends continuously on `s`. -/
theorem continuous_slopeVector : Continuous slopeVector :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (by fun_prop)) _

/-- A point of the plane as a point of `ℝ^∞`. -/
theorem finiteCoordinates_two (t y : ℝ) :
    TopCat.finiteCoordinates 2 !₂[t, y] = atTime t (Finsupp.single 0 y) := by
  ext i
  rw [TopCat.finiteCoordinates_apply]
  match i with
  | 0 => simp [atTime_zero]
  | 1 => simp [atTime_succ]
  | i + 2 => simp [atTime_succ]

/-- The point `0` at the time `a`, with the vector `(1, 0)` as structure. -/
def pointAt (a : ℝ) : Obj (lineThrough 2) where
  time := a
  graph := {(atTime a 0, slopeVector 0)}
  exists_lift := by
    refine ⟨0, univ, ⟨fun _ ↦ slopeVector 0, continuous_const⟩, isCompact_univ, ?_, by simp, ?_, ?_⟩
    · exact fun p _ ↦ ⟨0, 0, by simp, contDiff_const, fun y ↦ ⟨0, Subsingleton.elim _ _⟩, univ,
        isOpen_univ, trivial, by ext; simp⟩
    · intro p
      have h : TopCat.finiteCoordinates 2 !₂[1, 0] = Finsupp.single 0 1 := by
        simp [finiteCoordinates_two, atTime]
      refine (congrArg (fun v ↦ Submodule.span ℝ {v}) h).trans (sup_eq_left.2 ?_).symm
      rintro _ ⟨v, -, rfl⟩
      rw [Subsingleton.elim v 0, map_zero]
      exact zero_mem _
    · ext q
      simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]

/-- A smooth function on the line that vanishes outside of a compact part of `(0, 1)`. -/
structure Profile where
  /-- The function. -/
  toFun : ℝ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  exists_eq_zero : ∃ ε > 0, ∀ t ∉ Icc ε (1 - ε), toFun t = 0

namespace Profile

variable (u : Profile)

/-- A profile vanishes outside of `(0, 1)`. -/
theorem eq_zero {t : ℝ} (ht : t ∉ Ioo 0 1) : u.toFun t = 0 := by
  obtain ⟨ε, hε, h⟩ := u.exists_eq_zero
  exact h t fun h' ↦ ht ⟨hε.trans_le h'.1, h'.2.trans_lt (by linarith)⟩

/-- The derivative of a profile vanishes outside of `(0, 1)`. -/
theorem deriv_eq_zero {t : ℝ} (ht : t ∉ Ioo 0 1) : deriv u.toFun t = 0 := by
  obtain ⟨ε, hε, h⟩ := u.exists_eq_zero
  have h' : u.toFun =ᶠ[nhds t] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show t ∈ (Icc ε (1 - ε))ᶜ from
      fun h' ↦ ht ⟨hε.trans_le h'.1, h'.2.trans_lt (by linarith)⟩)] with s hs using h s hs
  rw [h'.deriv_eq]
  exact deriv_const t 0

/-- The curve with the tangent vectors. -/
def graph : Set ((ℕ →₀ ℝ) × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
  range fun t : Icc (0 : ℝ) 1 ↦
    (atTime t (Finsupp.single 0 (u.toFun t)), slopeVector (deriv u.toFun t))

/-- The points of the curve are the values of the function at the times in `[0, 1]`. -/
theorem mem_image_graph_iff {t : ℝ} {v : ℕ →₀ ℝ} :
    atTime t v ∈ Prod.fst '' u.graph ↔ t ∈ Icc (0 : ℝ) 1 ∧ v = Finsupp.single 0 (u.toFun t) := by
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, h⟩
    obtain rfl : (s : ℝ) = t := by simpa only [atTime_zero] using DFunLike.congr_fun h 0
    exact ⟨s.2, (atTime_injective _ h).symm⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩

/-- At the walls the curve is the point `0` with the vector `(1, 0)`. -/
theorem graph_inter_eq {a : ℝ} (h₀ : a ∈ Icc (0 : ℝ) 1) (h₁ : a ∉ Ioo (0 : ℝ) 1) :
    u.graph ∩ {q | q.1 0 = a} = {(atTime a 0, slopeVector 0)} := by
  have h : (atTime a 0, slopeVector 0) =
      (atTime a (Finsupp.single 0 (u.toFun a)), slopeVector (deriv u.toFun a)) := by
    rw [u.eq_zero h₁, u.deriv_eq_zero h₁, Finsupp.single_zero]
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨⟨a, h₀⟩, h.symm⟩, atTime_zero _ _⟩)
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  obtain rfl : (t : ℝ) = a := (atTime_zero _ _).symm.trans ht
  exact h.symm

/-- Where the function vanishes near the walls, the curve is a product. -/
theorem hasCollars {ε : ℝ} (hε : ε ≤ 1) (h : ∀ t ∉ Icc ε (1 - ε), u.toFun t = 0) :
    HasCollars 0 1 ε (Prod.fst '' u.graph) := by
  have h' {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : u.toFun s = u.toFun t) v :
      atTime s v ∈ Prod.fst '' u.graph ↔ atTime t v ∈ Prod.fst '' u.graph := by
    simp only [mem_image_graph_iff, hs, ht, hst]
  have h₀ : u.toFun 0 = 0 := u.eq_zero fun h ↦ h.1.ne rfl
  have h₁ : u.toFun 1 = 0 := u.eq_zero fun h ↦ h.2.ne rfl
  refine fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht' : t < ε := ht.2.trans_eq (zero_add _)
    exact h' ⟨ht.1, (ht'.trans_le hε).le⟩ (left_mem_Icc.2 zero_le_one)
      ((h t fun h ↦ h.1.not_gt ht').trans h₀.symm) v
  · exact h' ⟨by linarith [ht.1], ht.2⟩ (right_mem_Icc.2 zero_le_one)
      ((h t fun h ↦ h.2.not_gt ht.1).trans h₁.symm) v

/-- **The curve `(t, u t)`**, `0 ≤ t ≤ 1`, with its tangent vectors `(1, u' t)`, as a cobordism. -/
def curve : Cobordism (pointAt 0) (pointAt 1) where
  graph := u.graph
  time_lt := one_pos
  exists_lift := by
    have hu : Continuous u.toFun := u.contDiff.continuous
    have hu' : Continuous (deriv u.toFun) := u.contDiff.continuous_deriv (by simp)
    let W : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc 0 1 ∧ p 1 = u.toFun (p 0)}
    let l : C(W, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
      ⟨fun p ↦ slopeVector (deriv u.toFun (p.1 0)),
        continuous_slopeVector.comp (hu'.comp (by fun_prop))⟩
    have hW : W = (fun t ↦ !₂[t, u.toFun t]) '' Icc 0 1 := by
      ext p
      constructor
      · rintro ⟨h₀, h₁⟩
        exact ⟨p 0, h₀, by ext i; fin_cases i <;> simp [h₁]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, rfl⟩
    have hO : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage (by fun_prop)
    have key := (isSubmanifold_and_tangentSpace_iff (d := 1) (V := fun p ↦ (lineThrough 2 (l p)).1)
      hO).2 fun p hp ↦ by
        have hd : HasFDerivAt (fun (q : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦
            q 1 - u.toFun (q 0)) (ContinuousLinearMap.pi fun _ : Fin 1 ↦
              EuclideanSpace.proj (1 : Fin 2) -
                deriv u.toFun (p.1 0) • EuclideanSpace.proj (0 : Fin 2)) p.1 :=
          hasFDerivAt_pi.2 fun _ ↦ (EuclideanSpace.proj 1).hasFDerivAt.sub
            ((u.contDiff.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p.1
              (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt)
        refine ⟨p.2, 1, fun q _ ↦ q 1 - u.toFun (q 0), by simp, ⟨?_, fun y ↦ ?_, _, hO, hp, ?_⟩,
          fun e he ↦ ?_, fun w hw ↦ ?_⟩
        · have h₀ : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 := by fun_prop
          have h₁ : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 := by fun_prop
          exact contDiff_pi.2 fun _ ↦ h₁.sub (u.contDiff.comp h₀)
        · rw [hd.fderiv]
          exact ⟨!₂[0, y 0], by ext i; fin_cases i; simp⟩
        · refine Set.ext fun q ↦ and_congr_left fun hq ↦ ?_
          refine (and_iff_right (Ioo_subset_Icc_self hq)).trans (sub_eq_zero.symm.trans ?_)
          exact ⟨fun h ↦ funext fun _ ↦ h, fun h ↦ congrFun h 0⟩
        · rw [hd.fderiv] at he
          have he' : e 1 = deriv u.toFun (p.1 0) * e 0 := sub_eq_zero.1 (congrFun he 0)
          refine Submodule.mem_span_singleton.2 ⟨e 0, ?_⟩
          rw [← map_smul]
          congr 1
          ext i
          fin_cases i
          · simp [l, slopeVector]
          · simp [l, slopeVector, he', mul_comm]
        · rw [hd.fderiv]
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
          refine ⟨c • (l p).1, ?_, map_smul _ _ _⟩
          ext i
          simp [l, slopeVector, mul_comm]
    refine ⟨1, W, l, hW ▸ isCompact_Icc.image ?_, fun p hp ↦ hp.1, key.1, key.2, ?_⟩
    · exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    · ext q
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨⟨!₂[t, u.toFun t], t.2, rfl⟩, Prod.ext (finiteCoordinates_two _ _) rfl⟩
      · rintro ⟨⟨p, h₀, h₁⟩, rfl⟩
        refine ⟨⟨p 0, h₀⟩, Prod.ext ((finiteCoordinates_two _ _).symm.trans (congrArg _ ?_)) rfl⟩
        ext i
        fin_cases i
        · rfl
        · exact h₁.symm
  graph_source := u.graph_inter_eq (left_mem_Icc.2 zero_le_one) fun h ↦ h.1.ne rfl
  graph_target := u.graph_inter_eq (right_mem_Icc.2 zero_le_one) fun h ↦ h.2.ne rfl
  exists_collars := by
    obtain ⟨ε, hε, h⟩ := u.exists_eq_zero
    exact ⟨min ε 1, lt_min hε one_pos, u.hasCollars (min_le_right ε 1) fun t ht ↦ h t fun h' ↦
      ht ⟨(min_le_left ε 1).trans h'.1, h'.2.trans (sub_le_sub_left (min_le_left ε 1) 1)⟩⟩

/-- The curve as a morphism. -/
def arrow : Arrow (Obj (lineThrough 2)) :=
  Arrow.mk (Hom.cobordism u.curve : pointAt 0 ⟶ pointAt 1)

/-- The curve as an embedding of `[0, 1]`. -/
def embedding : Emb (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 1) (Icc (0 : ℝ) 1) := by
  have hc : ContDiff ℝ ∞ fun t ↦ !₂[t, u.toFun t] := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_id
    · exact u.contDiff
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun t : Icc (0 : ℝ) 1 ↦ !₂[(t : ℝ), u.toFun t] := hc.contMDiff.comp contMDiff_subtypeVal_Icc
  refine ⟨⟨_, hs⟩, HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hs (fun s t h ↦
    Subtype.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)) fun t ↦ ?_⟩
  have h := (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).isImmersion
    |>.isImmersionAt t |>.mfderiv_injective (by simp)
  have h' := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasMFDerivAt.comp t
    (hs.mdifferentiable (by simp) t).hasMFDerivAt).mfderiv
  refine Function.Injective.of_comp (f := ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) ?_
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ Function.Injective L) h').mp h

/-- The tangent vectors of the curve. -/
def lift : C(Icc (0 : ℝ) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
  ⟨fun t ↦ slopeVector (deriv u.toFun t), continuous_slopeVector.comp
    ((u.contDiff.continuous_deriv (by simp)).comp continuous_subtype_val)⟩

/-- The points of the embedding with their tangent vectors are those of the curve. -/
theorem range_embedding : (range fun t ↦
    (TopCat.finiteCoordinates 2 (u.embedding.1 t), u.lift t)) = u.graph :=
  congrArg range (funext fun _ ↦ Prod.ext (finiteCoordinates_two _ _) rfl)

/-- A smooth family of profiles gives a continuous family of embeddings. -/
theorem continuous_embedding {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace S] {U : P × ℝ → ℝ} (hU : ContDiff ℝ ∞ U) {σ : S → P} (hσ : Continuous σ)
    {u : S → Profile} (hu : ∀ s t, (u s).toFun t = U (σ s, t)) :
    Continuous fun s ↦ (u s).embedding := by
  have h : ContDiff ℝ ∞ fun q : P × ℝ ↦ !₂[q.2, U q] := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_snd
    · exact hU
  refine continuous_emb_of_contMDiff (U := fun q : P × Icc (0 : ℝ) 1 ↦ !₂[(q.2 : ℝ), U (q.1, q.2)])
    (h.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))) hσ fun s t ↦ ?_
  exact congrArg (fun y ↦ !₂[(t : ℝ), y]) (hu s t)

/-- A smooth family of profiles gives a continuous family of tangent vectors. -/
theorem continuous_lift {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace S] {U : P × ℝ → ℝ} (hU : ContDiff ℝ ∞ U) {σ : S → P} (hσ : Continuous σ)
    {u : S → Profile} (hu : ∀ s t, (u s).toFun t = U (σ s, t)) :
    Continuous fun s ↦ (u s).lift := by
  have h : Continuous fun q : P × ℝ ↦ deriv (fun t ↦ U (q.1, t)) q.2 := by
    refine ((hU.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0 : P), (1 : ℝ)))))
      |>.congr fun q ↦ ?_
    exact ((hU.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv.symm
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_slopeVector.comp ?_)
  refine (h.comp (f := fun q : S × Icc (0 : ℝ) 1 ↦ (σ q.1, (q.2 : ℝ))) (by fun_prop)).congr
    fun q ↦ ?_
  exact congrArg (deriv · (q.2 : ℝ)) (funext fun t ↦ (hu q.1 t).symm)

end Profile

end ComparisonTheorems.CobordismCategory
