/-
States on finitely many points.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheoryResults.BVBFV.PointFunctionals
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# States on finitely many points

On a finite manifold of dimension zero the product of the values of fields at given points is an
integral over configurations, with a kernel supported on one configuration.  Hence the states
without residual coordinates are all formal functionals symmetric in the letters.

## Main results

* `FieldTheoryResults.BVBFV.isConfigurationSum_tupleValue`: the values at a tuple of points are regular.
* `FieldTheoryResults.BVBFV.mem_stateSpace_iff_of_dim_zero`: the space of states of finitely many points.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV PointFunctional

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {N : Type} [TopologicalSpace N] [DiscreteTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {aPart : Set N} {k : ℕ}

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- A field of positive degree on points vanishes. -/
theorem sideForms_succ_eq_zero {s : Set N} {q : ℕ} (α : sideForms 0 N s (q + 1)) : α = 0 :=
  Subtype.ext (funext fun z => ContinuousAlternatingMap.ext fun _ =>
    (α.1 z).map_coord_zero (0 : Fin (q + 1))
      (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))

open scoped Classical in
omit [IsManifold (𝓡 0) ∞ N] [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- An indicator of one configuration is smooth on the compactified configurations: along an
embedding a polynomial takes the value one there and zero at the other configurations. -/
theorem isSmoothOnCompactification_indicator [Finite N] {m : ℕ} (u : Fin m → N) :
    IsSmoothOnCompactification (n := 0) fun x : Fin m → N =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector 0 m) (Fin 0)
        (if ∀ v, x v = u v then (1 : ℝ) else 0) := by
  have := Fintype.ofFinite N
  intro D ε _ hε _
  let θ : BlowupSpace D m → ℝ := fun x =>
    ∏ v, ∏ w ∈ Finset.univ.erase (u v), ‖x.1 v - ε w‖ ^ 2 / ‖ε (u v) - ε w‖ ^ 2
  have hsm : ContDiff ℝ ∞ θ :=
    contDiff_prod fun v _ => contDiff_prod fun w _ =>
      ((((contDiff_apply ℝ _ v).comp contDiff_fst).sub contDiff_const).norm_sq ℝ).div_const _
  refine ⟨fun x => θ x • ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
    hsm.smul contDiff_const, fun x _ w => ?_⟩
  have hθ : θ (blowupMap (ε ∘ x)) = if ∀ v, x v = u v then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun w hw => ?_
      have hne : ε (u v) - ε w ≠ 0 :=
        sub_ne_zero.2 fun e => (Finset.mem_erase.1 hw).1 (hε.injective e).symm
      simp [blowupMap, h v, div_self, hne]
    · push Not at h
      obtain ⟨v, hv⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ v)
        (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hv, Finset.mem_univ (x v)⟩) ?_)
      simp [blowupMap]
  simp only [blowupPullback, hθ]
  exact (mul_one _).symm

open scoped Classical in
/-- The term that evaluates `k` fields at the points of the tuple `y`, times `z`: one point of a
configuration for each point of the tuple, with the indicator of that configuration as kernel. -/
def tupleTerm [Fintype N] (oN : Manifold.Orientation (𝓡 0) N) (y : Fin k → N) (z : ℂ) :
    ConfigurationTerm 0 N k :=
  let e := (Finset.univ.image y).equivFin
  { weight := z * ((∏ v, pointSign oN (e.symm v).1 : ℝ) : ℂ)
    points := (Finset.univ.image y).card
    place := fun a => e ⟨y a, Finset.mem_image_of_mem y (Finset.mem_univ a)⟩
    degree := 0
    kernel := fun u => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
      (if ∀ v, u v = (e.symm v).1 then 1 else 0)
    isSmooth := isSmoothOnCompactification_indicator fun v => (e.symm v).1 }

open scoped Classical in
omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- The kernel of the term. -/
theorem kernel_tupleTerm [Fintype N] (oN : Manifold.Orientation (𝓡 0) N) (y : Fin k → N) (z : ℂ)
    (u : Fin (tupleTerm oN y z).points → N)
    (w : Fin (tupleTerm oN y z).degree → PowerVector 0 (tupleTerm oN y z).points) :
    (tupleTerm oN y z).kernel u w =
      if ∀ v : Fin (tupleTerm oN y z).points, u v = ((Finset.univ.image y).equivFin.symm v).1
      then 1 else 0 :=
  rfl

open scoped Classical in
omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- The integrand of the term. -/
theorem integrand_tupleTerm [Fintype N] (oN : Manifold.Orientation (𝓡 0) N) (y : Fin k → N) (z : ℂ)
    (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms 0 N aPart ((c a).inDegree (q a))) (x : Fin 0 → Empty)
    (u : Fin (tupleTerm oN y z).points → N)
    (w : Fin (0 * (0 + 1) + (tupleTerm oN y z).points * 0) →
      ConfigurationVector 0 0 (tupleTerm oN y z).points) :
    (tupleTerm oN y z).integrand (fun a => (c a).inDegree (q a)) β x u w =
      (((if ∀ v : Fin (tupleTerm oN y z).points,
          u v = ((Finset.univ.image y).equivFin.symm v).1 then 1 else 0) *
        ∏ a, (β a).1 (u ((tupleTerm oN y z).place a)) fun _ => 0 : ℝ) : ℂ) := by
  have scalars : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
      (f : ∀ a, V [⋀^Fin (q a)]→L[ℝ] ℝ) (v : Fin m → V), m = 0 →
      wedgeValue (List.ofFn fun a => (⟨q a, f a⟩ : HomForm V)) v = ∏ a, f a fun _ => 0 := by
    intro V _ _ m f v hm
    subst hm
    rw [← List.append_nil (List.ofFn _), wedgeValue_ofFn_append, wedgeValue_nil_no_vectors, mul_one]
  simp only [ConfigurationTerm.integrand]
  refine congrArg (fun r : ℝ => (r : ℂ)) ?_
  refine (wedgeValue_cons_no_vectors
    (V := Fin (tupleTerm oN y z).points → EuclideanSpace ℝ (Fin 0))
    (p := (tupleTerm oN y z).degree) _ _ _).trans (congrArg₂ (· * ·) rfl ?_)
  exact scalars (V := Fin (tupleTerm oN y z).points → EuclideanSpace ℝ (Fin 0)) _ _ rfl

omit [DiscreteTopology N] in
/-- The value of the term. -/
theorem value_tupleTerm [Fintype N] (oN : Manifold.Orientation (𝓡 0) N) (y : Fin k → N) (z : ℂ)
    (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms 0 N aPart ((c a).inDegree (q a))) :
    (tupleTerm oN y z).value oN c q β = z * ((∏ a, (β a).1 (y a) fun _ => 0 : ℝ) : ℂ) := by
  classical
  simp only [ConfigurationTerm.value, configurationIntegral_eq_sum_injective, integrand_tupleTerm]
  by_cases hq : ∀ a, q a = 0
  swap
  · obtain ⟨a, ha⟩ := not_forall.1 hq
    have h0 : ∀ u : N, (β a).1 u (fun _ => 0) = 0 := fun u =>
      ((β a).1 u).map_coord_zero (⟨0, Nat.pos_of_ne_zero ha⟩ : Fin _) rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (h0 _), Finset.sum_eq_zero fun u _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (h0 _)]
      simp]
    simp
  set e := (Finset.univ.image y).equivFin with he
  have hinj : Function.Injective fun v : Fin (tupleTerm oN y z).points => (e.symm v).1 :=
    Subtype.val_injective.comp e.symm.injective
  rw [Fintype.sum_eq_single (fun v : Fin (tupleTerm oN y z).points => (e.symm v).1)
    fun u hu => ?_, if_pos hinj, if_pos fun _ => rfl, one_mul,
    show (tupleTerm oN y z).parameterExponent c q = 0 by
      simp [ConfigurationTerm.parameterExponent, tupleTerm, hq]]
  · have hs : (∏ v, pointSign oN (e.symm v).1) * (∏ v, pointSign oN (e.symm v).1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun v _ => ?_
      unfold pointSign Manifold.frameSign
      split_ifs <;> norm_num
    have hv : ∀ a, (e.symm ((tupleTerm oN y z).place a)).1 = y a := fun a =>
      congrArg Subtype.val (e.symm_apply_apply _)
    simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, mul_one]
    show z * ((∏ v, pointSign oN (e.symm v).1 : ℝ) : ℂ) * (_ * _) = _
    rw [mul_assoc z, ← mul_assoc (((∏ v, pointSign oN (e.symm v).1 : ℝ) : ℂ))]
    erw [← Complex.ofReal_mul, hs, Complex.ofReal_one, one_mul]
    congr 2
    exact Finset.prod_congr rfl fun a _ => congrArg (fun p => (β a).1 p fun _ => 0) (hv a)
  · split_ifs with h1 h2
    · exact absurd (funext h2) hu
    all_goals simp

omit [DiscreteTopology N] in
/-- **The product of the values at the points of a tuple is regular.** -/
theorem isConfigurationSum_tupleValue [Fintype N] (oN : Manifold.Orientation (𝓡 0) N)
    (c : Fin k → WordKind ι) (y : Fin k → N) (z : ℂ) :
    IsConfigurationSum (aPart := aPart) oN c fun _ β =>
      z * ((∏ a, (β a).1 (y a) fun _ => 0 : ℝ) : ℂ) := by
  exact ⟨[tupleTerm oN y z], fun q β => by simp [value_tupleTerm oN y z c q β]⟩

variable {F : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ}

omit [T2Space N] [CompactSpace N] in
/-- A formal functional on fields of degree zero is the combination of its values on point
fields. -/
theorem map_wordFields [Fintype N]
    (hF : F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (pre : List (boundarySpace 0 N ι aPart).Point) (c : Fin k → WordKind ι)
    (β : ∀ a, KindForms 0 N aPart ((c a).inDegree 0)) :
    F (pre ++ List.ofFn fun a => ⟨Sum.inr ((c a).inDegree 0), β a⟩) =
      ∑ y : Fin k → N, algebraMap ℝ (LaurentSeries ℂ) (∏ a, pointValue (y a) (β a)) *
        F (pre ++ List.ofFn fun a =>
          ⟨Sum.inr ((c a).inDegree 0), pointField (bif (c a).1 then aPart else aPartᶜ) (y a)⟩) := by
  induction k generalizing pre with
  | zero => simp
  | succ m ih =>
    let s : KindForms 0 N aPart ((c 0).inDegree 0) →+ LaurentSeries ℂ :=
      AddMonoidHom.mk' (fun v => F (pre ++ ⟨Sum.inr ((c 0).inDegree 0), v⟩ ::
        List.ofFn fun a => ⟨Sum.inr ((c a.succ).inDegree 0), β a.succ⟩))
        fun v v' => hF.1 pre _ (Sum.inr ((c 0).inDegree 0)) v v'
    rw [List.ofFn_succ]
    calc _ = ∑ z, algebraMap ℝ (LaurentSeries ℂ) (pointValue z (β 0)) *
          s (pointField (bif (c 0).1 then aPart else aPartᶜ) z) := by
          show s (β 0) = _
          conv_lhs => rw [sum_pointField (β 0)]
          exact (map_sum s _ _).trans (Finset.sum_congr rfl fun z _ =>
            (hF.2.1 pre _ (Sum.inr _) _ _).trans (Algebra.smul_def _ _))
      _ = ∑ z, ∑ y : Fin m → N,
            algebraMap ℝ (LaurentSeries ℂ)
              (∏ a, pointValue ((Fin.cons z y : Fin (m + 1) → N) a) (β a)) *
            F (pre ++ List.ofFn fun a => ⟨Sum.inr ((c a).inDegree 0),
              pointField (bif (c a).1 then aPart else aPartᶜ)
                ((Fin.cons z y : Fin (m + 1) → N) a)⟩) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have h := ih (pre ++ [⟨Sum.inr ((c 0).inDegree 0),
            pointField (bif (c 0).1 then aPart else aPartᶜ) z⟩]) (fun a => c a.succ)
            fun a => β a.succ
          simp only [List.append_assoc, List.singleton_append] at h
          refine (congrArg (algebraMap ℝ (LaurentSeries ℂ) (pointValue z (β 0)) * ·) h).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← mul_assoc, ← map_mul, Fin.prod_univ_succ, List.ofFn_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
      _ = _ := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ => N) _ _ fun p => rfl

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- A formal functional vanishes where a field vanishes. -/
theorem map_zero_field (hF : F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (pre post : List (boundarySpace 0 N ι aPart).Point) (c : FieldKind ι) :
    F (pre ++ ⟨Sum.inr c, (0 : KindForms 0 N aPart c)⟩ :: post) = 0 :=
  (AddMonoidHom.mk' (fun v : KindForms 0 N aPart c => F (pre ++ ⟨Sum.inr c, v⟩ :: post))
    fun v v' => hF.1 pre post (Sum.inr c) v v').map_zero

/-- **On finitely many points the states are the formal functionals symmetric in the letters.** -/
theorem mem_stateSpace_iff_of_dim_zero [Finite N] (oN : Manifold.Orientation (𝓡 0) N) :
    F ∈ stateSpace ι aPart Empty Empty.elim oN ↔
      F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ) ∧
        IsLetterSymmetric F := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun r k c => ?_⟩⟩
  classical
  have := Fintype.ofFinite N
  obtain rfl : r = [] := by
    rcases r with _ | ⟨⟨⟨_, _, z⟩, _⟩, _⟩
    · rfl
    · exact z.elim
  let W : (Fin k → N) → LaurentSeries ℂ := fun y => F (List.ofFn fun a =>
    ⟨Sum.inr ((c a).inDegree 0), pointField (bif (c a).1 then aPart else aPartᶜ) (y a)⟩)
  have hexp : ∀ (e : ℤ) q (β : ∀ a, KindForms 0 N aPart ((c a).inDegree (q a))),
      orderCoefficient F [] c e q β =
        ∑ y, (W y).coeff e * ((∏ a, (β a).1 (y a) fun _ => 0 : ℝ) : ℂ) := by
    intro e q β
    by_cases hq : ∀ a, q a = 0
    · obtain rfl : q = fun _ => 0 := funext hq
      refine (congrArg (fun x : LaurentSeries ℂ => x.coeff e)
        (map_wordFields h.1 [] c β)).trans ?_
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact (coeff_algebraMap_mul _ _ e).trans (mul_comm _ _)
    · obtain ⟨a, ha⟩ := not_forall.1 hq
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero ha
      have h0 : β a = 0 := by
        generalize β a = γ
        revert γ
        rw [hp]
        exact sideForms_succ_eq_zero
      obtain ⟨pre, post, hl⟩ := List.append_of_mem
        (l := List.ofFn fun a => (⟨Sum.inr ((c a).inDegree (q a)), β a⟩ :
          (boundarySpace 0 N ι aPart).Point)) ((List.mem_ofFn' ..).2 ⟨a, rfl⟩)
      rw [Finset.sum_eq_zero fun y _ => by
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h0]; rfl), Complex.ofReal_zero,
          mul_zero]]
      show (F (variableList [] _ β)).coeff e = 0
      rw [variableList, List.map_nil, List.nil_append, hl]
      dsimp only
      rw [h0]
      erw [map_zero_field h.1]
      rfl
  obtain ⟨e₀, he₀⟩ := Finite.exists_le (fun y => -(W y).order)
  refine ⟨⟨-e₀, fun e he q β => ?_⟩, fun e => ?_⟩
  · rw [hexp]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith [he₀ y]), zero_mul]
  · convert isConfigurationSum_finsetSum Finset.univ fun y _ =>
      isConfigurationSum_tupleValue (aPart := aPart) oN c y ((W y).coeff e) using 1
    funext q β
    rw [hexp]

end FieldTheoryResults.BVBFV

end
