import Canon.Lemmas.CobordismGeneral.Rotation.ArcOperations
import Canon.Lemmas.CobordismGeneral.Rotation.Weights
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Straight arcs

An arc is straight when its first box coordinate increases with positive derivative over all
reals from minus to plus infinity. Straight arcs form a convex set: a family of them over the
vertices of an extended simplex extends, by the weights of the vertices, to a family of arcs over
the simplex, for any intervals that stay in a bounded range, and this family restricts to the
faces as the vertices do.

## Main definitions

* `CobordismGeneral.Rotation.StraightArc r`: straight arcs in `ℝ^r × ℝ` with angles along them.
* `CobordismGeneral.Rotation.StraightArc.line p hα β θ`: the line of slope `α` over `p`.
* `CobordismGeneral.Rotation.HasBoundedCuts I`: the intervals of the first direction stay bounded.
* `CobordismGeneral.Rotation.straightFamily D I h`: the family mixing the straight arcs `D`.
* `CobordismGeneral.Rotation.straightTuple D J`: its tuple, over the mixed intervals `J`.

## Main results

* `CobordismGeneral.Rotation.straightTuple_spatial`, `straightTuple_reindex`: the faces.
* `CobordismGeneral.Rotation.straightTuple_const`: equal vertices give a degenerate simplex.
-/

open HigherBord Filter

open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l m : ℕ} {k : Fin (n + 2) → ℕ}

/-- A straight arc with an angle along it: the first box coordinate increases with positive
derivative from minus to plus infinity. -/
structure StraightArc (r : ℕ) where
  /-- The position in `ℝ^r`. -/
  pos : ℝ → Fin r → ℝ
  /-- The first box coordinate. -/
  height : ℝ → ℝ
  /-- The angle by which the frame is turned. -/
  angle : C(ℝ, ℝ)
  contDiff_pos : ContDiff ℝ ∞ pos
  contDiff_height : ContDiff ℝ ∞ height
  deriv_height_pos : ∀ a, 0 < deriv height a
  tendsto_atTop : Tendsto height atTop atTop
  tendsto_atBot : Tendsto height atBot atBot

/-- The intervals of the first direction stay in a bounded range. -/
def HasBoundedCuts (I : ∀ i, IntSimplex (k i) l) : Prop :=
  ∃ C : ℝ, ∀ j s, |(I 0).a j s| ≤ C ∧ |(I 0).b j s| ≤ C

/-- Over the point the intervals are bounded. -/
theorem hasBoundedCuts_zero (I : ∀ i, IntSimplex (k i) 0) : HasBoundedCuts I := by
  refine ⟨∑ j, (|(I 0).a j (ExtSimplex.vertex 0)| + |(I 0).b j (ExtSimplex.vertex 0)|),
    fun j s => ?_⟩
  rw [Subsingleton.elim s (ExtSimplex.vertex 0)]
  have h := Finset.single_le_sum
    (f := fun j => |(I 0).a j (ExtSimplex.vertex 0)| + |(I 0).b j (ExtSimplex.vertex 0)|)
    (fun _ _ => by positivity) (Finset.mem_univ j)
  constructor <;>
    linarith [abs_nonneg ((I 0).a j (ExtSimplex.vertex 0)),
      abs_nonneg ((I 0).b j (ExtSimplex.vertex 0))]

/-- The absolute value of a mean is at most a bound of the values. -/
theorem abs_mix_le (s : ExtSimplex l) {c : Fin (l + 1) → ℝ} {C : ℝ} (h : ∀ i, |c i| ≤ C) :
    |mix s.1 c| ≤ C := by
  have h1 := mix_mono s.1 fun i => (abs_le.1 (h i)).1
  have h2 := mix_mono s.1 fun i => (abs_le.1 (h i)).2
  rw [mix_const] at h1 h2
  exact abs_le.2 ⟨h1, h2⟩

/-- Mixed intervals are bounded. -/
theorem hasBoundedCuts_mix (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0) :
    HasBoundedCuts fun d => mixIntervals fun i => J i d := by
  choose C hC using fun i => hasBoundedCuts_zero (J i)
  have hle : ∀ i, C i ≤ ∑ i, |C i| := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact ⟨∑ i, |C i|, fun j s => ⟨abs_mix_le s fun i => ((hC i j _).1).trans (hle i),
    abs_mix_le s fun i => ((hC i j _).2).trans (hle i)⟩⟩

/-- Pulled back along a map of vertices bounded intervals are bounded. -/
theorem HasBoundedCuts.spatial {I : ∀ i, IntSimplex (k i) l} (h : HasBoundedCuts I)
    (f : Fin (m + 1) → Fin (l + 1)) : HasBoundedCuts fun d => (I d).spatial f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun j s => by
    rw [IntSimplex.spatial_a, IntSimplex.spatial_b]
    exact hC j _⟩

/-- Some of bounded intervals are bounded. -/
theorem HasBoundedCuts.reindex {I : ∀ i, IntSimplex (k i) l} (h : HasBoundedCuts I)
    {k' : Fin (n + 2) → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    HasBoundedCuts fun d => (I d).reindex (g d) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun j s => by
    rw [IntSimplex.reindex_a, IntSimplex.reindex_b]
    exact hC _ s⟩

namespace StraightArc

/-- The straight arc at a constant position with an affine height of positive slope `α`. -/
def line (p : Fin r → ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) (θ : C(ℝ, ℝ)) : StraightArc r where
  pos _ := p
  height a := α * a + β
  angle := θ
  contDiff_pos := contDiff_const
  contDiff_height := (contDiff_const.mul contDiff_id).add contDiff_const
  deriv_height_pos a := by
    have h : HasDerivAt (fun x => α * x + β) α a := by
      simpa using ((hasDerivAt_id a).const_mul α).add_const β
    rwa [h.deriv]
  tendsto_atTop := tendsto_atTop_add_const_right _ β (tendsto_id.const_mul_atTop hα)
  tendsto_atBot := tendsto_atBot_add_const_right _ β (tendsto_id.const_mul_atBot hα)

/-- The arcs mixed with the weights have positive derivative of the height. -/
theorem hasDerivAt_mix_height (D : Fin (l + 1) → StraightArc r) (x : Fin (l + 1) → ℝ) (a : ℝ) :
    HasDerivAt (fun b => mix x fun i => (D i).height b)
      (mix x fun i => deriv (D i).height a) a :=
  HasDerivAt.fun_sum fun i _ =>
    ((((D i).contDiff_height.differentiable (by simp)) a).hasDerivAt).const_mul _

/-- The mixed heights increase with positive derivative. -/
theorem deriv_mix_height_pos (D : Fin (l + 1) → StraightArc r) (s : ExtSimplex l) (a : ℝ) :
    0 < deriv (fun b => mix s.1 fun i => (D i).height b) a := by
  rw [(hasDerivAt_mix_height D s.1 a).deriv]
  exact mix_pos s fun i => (D i).deriv_height_pos a

/-- Parameters at which mixed heights are in a bounded range are bounded. -/
theorem exists_bound (D : Fin (l + 1) → StraightArc r) (R : ℝ) :
    ∃ C : ℝ, ∀ (s : ExtSimplex l) (a : ℝ), |mix s.1 (fun i => (D i).height a)| ≤ R → |a| ≤ C := by
  have htop : ∀ i, ∀ᶠ a in atTop, R < (D i).height a := fun i =>
    (D i).tendsto_atTop.eventually_gt_atTop R
  have hbot : ∀ i, ∀ᶠ a in atBot, (D i).height a < -R := fun i =>
    (D i).tendsto_atBot.eventually_lt_atBot (-R)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_all.2 htop)
  obtain ⟨B, hB⟩ := eventually_atBot.1 (eventually_all.2 hbot)
  refine ⟨|A| + |B|, fun s a ha => abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra! h
    obtain ⟨i, hi⟩ := exists_le_of_le_mix s (abs_le.1 ha).1
    exact absurd (hB a (by linarith [neg_abs_le B, abs_nonneg A]) i) (by linarith)
  · by_contra! h
    obtain ⟨i, hi⟩ := exists_le_of_mix_le s (abs_le.1 ha).2
    exact absurd (hA a (by linarith [le_abs_self A, abs_nonneg B]) i) (by linarith)

/-- Parameters over bounded intervals are bounded. -/
theorem exists_bound_of_hasBoundedCuts (D : Fin (l + 1) → StraightArc r)
    {I : ∀ i, IntSimplex (k i) l} (h : HasBoundedCuts I) :
    ∃ C : ℝ, ∀ (s : ExtSimplex l) (a : ℝ),
      (∃ t, t 0 = mix s.1 (fun i => (D i).height a) ∧ (t, s) ∈ boxFamily I) → |a| ≤ C := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨C, hC⟩ := exists_bound D R
  refine ⟨C, fun s a ⟨t, ht, hbox⟩ => hC s a ?_⟩
  rw [← ht, abs_le]
  obtain ⟨h1, h2⟩ := hbox 0
  exact ⟨((abs_le.1 (hR _ s).1).1).trans h1.le, h2.le.trans (abs_le.1 (hR _ s).2).2⟩

end StraightArc

open StraightArc in
/-- The family which mixes the straight arcs `D` given at the vertices, over bounded
intervals `I`. -/
def straightFamily (D : Fin (l + 1) → StraightArc r) (I : ∀ i, IntSimplex (k i) l)
    (h : HasBoundedCuts I) : ArcFamily I r where
  window := Set.univ
  pos p c := mix p.2 fun i => (D i).pos p.1 c
  height p := mix p.2 fun i => (D i).height p.1
  angle := ⟨fun p => mix p.2.1 fun i => (D i).angle p.1, by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((contDiff_weight i).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      ((D i).angle.continuous.comp continuous_fst)⟩
  isOpen_window := isOpen_univ
  contDiff_pos := contDiff_pi.2 fun c => contDiff_mix contDiff_snd fun i =>
    ((contDiff_pi.1 (D i).contDiff_pos) c).comp contDiff_fst
  contDiff_height := contDiff_mix contDiff_snd fun i => (D i).contDiff_height.comp contDiff_fst
  bounded_pos := by
    obtain ⟨C, hC⟩ := exists_bound_of_hasBoundedCuts D h
    choose P hP using fun i => isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-C) C) ((D i).contDiff_pos.continuous.continuousOn)
    refine ⟨∑ i, |P i|, fun a _ s hs c => abs_mix_le s fun i => ?_⟩
    calc |(D i).pos a c| ≤ ‖(D i).pos a‖ := norm_le_pi_norm ((D i).pos a) c
      _ ≤ P i := hP i a (abs_le.1 (hC s a hs))
      _ ≤ |P i| := le_abs_self _
      _ ≤ ∑ i, |P i| :=
        Finset.single_le_sum (f := fun i => |P i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  bounded_parameter _ := (exists_bound_of_hasBoundedCuts D h).imp fun _ hC a _ s _ hs =>
    hC s a hs
  mem_window a _ _ _ := Set.mem_univ a
  injOn _ _ _ _ s _ hh :=
    (strictMono_of_deriv_pos (deriv_mix_height_pos D s)).injective hh
  immersion a _ s h0 := (deriv_mix_height_pos D s a).ne' (congrArg Prod.snd h0)
  cut _ a _ s _ _ := (deriv_mix_height_pos D s a).ne'

/-- The family pulled back to a face is the family of the vertices of the face. -/
theorem straightFamily_graph_spatial (D : Fin (l + 1) → StraightArc r)
    (I : ∀ i, IntSimplex (k i) l) (h : HasBoundedCuts I) {f : Fin (m + 1) → Fin (l + 1)}
    (hf : Function.Injective f) :
    ((straightFamily D I h).spatial f).graph =
      (straightFamily (fun i => D (f i)) _ (h.spatial f)).graph := by
  refine ArcFamily.graph_eq_of_translation 0 (fun a s _ => Iff.rfl) fun a _ _ s => ?_
  simp only [add_zero]
  exact ⟨Eventually.of_forall fun b => funext fun c => mix_map hf s fun i => (D i).pos b c,
    Eventually.of_forall fun b => mix_map hf s fun i => (D i).height b,
    congrArg (planeRotation n) (mix_map hf s fun i => (D i).angle a)⟩

/-- A family of equal vertices is the constant family. -/
theorem straightFamily_graph_const (S : StraightArc r) (I₀ : ∀ i, IntSimplex (k i) 0) :
    ((straightFamily (fun _ => S) I₀ (hasBoundedCuts_zero I₀)).spatial
        (fun _ : Fin (l + 1) => 0)).graph =
      (straightFamily (fun _ => S) _
        ((hasBoundedCuts_zero I₀).spatial fun _ : Fin (l + 1) => 0)).graph := by
  refine ArcFamily.graph_eq_of_translation 0 (fun a s _ => Iff.rfl) fun a _ _ s => ?_
  have h : ∀ c : ℝ, mix (ExtSimplex.map (fun _ : Fin (l + 1) => (0 : Fin 1)) s).1 (fun _ => c) =
      mix s.1 (fun _ => c) := fun c => (mix_const _ c).trans (mix_const s c).symm
  simp only [add_zero]
  exact ⟨Eventually.of_forall fun b => funext fun c => h (S.pos b c),
    Eventually.of_forall fun b => h (S.height b), congrArg (planeRotation n) (h (S.angle a))⟩

/-- The simplex of bordisms mixing straight arcs and intervals given at the vertices. -/
def straightTuple (D : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 k l :=
  ArcFamily.tuple (fun _ => straightFamily D _ (hasBoundedCuts_mix J))
    (ArcFamily.areDisjoint_of_subsingleton _)

/-- Straight families over equal intervals give the same tuple. -/
theorem tuple_straightFamily_congr (D : Fin (l + 1) → StraightArc r)
    {I I' : ∀ i, IntSimplex (k i) l} (e : I = I') (h : HasBoundedCuts I)
    (h' : HasBoundedCuts I') :
    ArcFamily.tuple (fun _ : Fin 1 => straightFamily D I h)
        (ArcFamily.areDisjoint_of_subsingleton _) =
      ArcFamily.tuple (fun _ => straightFamily D I' h')
        (ArcFamily.areDisjoint_of_subsingleton _) := by
  subst e; rfl

/-- The face of a simplex of straight arcs is the simplex of its vertices. -/
theorem straightTuple_spatial (D : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0)
    {f : Fin (m + 1) → Fin (l + 1)} (hf : Function.Injective f) :
    (straightTuple D J).spatial f = straightTuple (fun i => D (f i)) fun i => J (f i) := by
  refine (ArcFamily.spatial_tuple _ f).trans ?_
  refine (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
    straightFamily_graph_spatial D _ _ hf).trans ?_
  exact tuple_straightFamily_congr _ (funext fun d => mixIntervals_spatial hf fun i => J i d) _ _

/-- A simplex of straight arcs cut down to selected intervals. -/
theorem straightTuple_reindex (D : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0) {k' : Fin (n + 2) → ℕ}
    (g : ∀ d, Fin (k' d + 1) →o Fin (k d + 1)) :
    (straightTuple D J).reindex g = straightTuple D fun i d => (J i d).reindex (g d) :=
  (ArcFamily.reindex_tuple _ g).trans
    (tuple_straightFamily_congr D (funext fun d => mixIntervals_reindex (g d) fun i => J i d)
      ((hasBoundedCuts_mix J).reindex g) _)

/-- Equal vertices give the degenerate simplex on their vertex. -/
theorem straightTuple_const (S : StraightArc r) (J₀ : ∀ d : Fin (n + 2), IntSimplex (k d) 0) :
    (straightTuple (fun _ : Fin 1 => S) fun _ => J₀).spatial (fun _ : Fin (l + 1) => 0) =
      straightTuple (fun _ => S) fun _ => J₀ := by
  have e : (fun d => mixIntervals fun _ : Fin 1 => J₀ d) = J₀ :=
    funext fun d => mixIntervals_zero _
  have h₀ : straightTuple (fun _ : Fin 1 => S) (fun _ => J₀) =
      ArcFamily.tuple (fun _ : Fin 1 => straightFamily (fun _ => S) J₀ (hasBoundedCuts_zero J₀))
        (ArcFamily.areDisjoint_of_subsingleton _) := tuple_straightFamily_congr _ e _ _
  rw [h₀, ArcFamily.spatial_tuple]
  refine (ArcFamily.tuple_congr _ (ArcFamily.areDisjoint_of_subsingleton _) fun _ =>
    straightFamily_graph_const S J₀).trans (tuple_straightFamily_congr _ ?_ _ _)
  funext d
  refine IntSimplex.ext ?_ ?_ <;> funext j s
  · rw [IntSimplex.spatial_a, Subsingleton.elim (ExtSimplex.map _ s) (ExtSimplex.vertex 0)]
    exact (mix_const s _).symm
  · rw [IntSimplex.spatial_b, Subsingleton.elim (ExtSimplex.map _ s) (ExtSimplex.vertex 0)]
    exact (mix_const s _).symm

end CobordismGeneral.Rotation

end
