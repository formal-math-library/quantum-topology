/-
Two opposite resolutions of curves with double points in diagrams that differ at the double points.
-/
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Vassiliev.Pushoff
import Canon.Lemmas.Vassiliev.RegularDir

/-!
# Opposite resolutions in one diagram

Closed curves in `ℝ³` with finitely many transversal double points are opened in two opposite ways.
The two links have diagrams with the same curves in the plane, and these differ only at crossings
that come from the double points: the curves are projected along a direction that is regular for
the curves with their double points.

## Main results

* `Checks.SplittingNumber.exists_regular_direction`: regular directions of curves with double
  points.
* `Checks.SplittingNumber.exists_diagram_of_height`: the diagram along a regular direction.
* `Checks.SplittingNumber.exists_switch_of_family`: opposite resolutions in one diagram.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Diagram Knot Knot.RegularProjection

namespace Checks.SplittingNumber

variable {n k : ℕ} {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {br : Fin k → Bool → Fin n × ℝ}

/-- Periodic curves have one value at two parameters that are the same point of the circles. -/
theorem apply_eq_of_sameParam {E : Type*} {Z : Fin n → ℝ → E}
    (hper : ∀ i, Function.Periodic (Z i) (2 * Real.pi)) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : Z i s = Z j t := by
  obtain ⟨rfl, m, hm⟩ := h
  rw [sub_eq_iff_eq_add'.1 hm]
  exact (hper i).int_mul m t

/-- Periodic curves have one velocity at two parameters that are the same point of the circles. -/
theorem deriv_eq_of_sameParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Fin n → ℝ → E} (hper : ∀ i, Function.Periodic (Z i) (2 * Real.pi)) {i j : Fin n}
    {s t : ℝ} (h : SameParam i j s t) : deriv (Z i) s = deriv (Z j) t := by
  refine apply_eq_of_sameParam (Z := fun i => deriv (Z i)) (fun i t => ?_) h
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext (hper i))

/-- **Regular directions of curves with double points.**  For almost every direction `v` the
projection along `v` of finitely many closed curves in `ℝ³` with transversal double points is an
immersion with transversal double points only, the double points of the curves among them. -/
theorem exists_regular_direction (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (h0 : ∀ i t, deriv (Z i) t ≠ 0)
    (hper : ∀ i, Function.Periodic (Z i) (2 * Real.pi))
    (hcoin : ∀ i j s t, Z i s = Z j t → SameParam i j s t ∨
      ∃ l b, SameParam i (br l b).1 s (br l b).2 ∧ SameParam j (br l !b).1 t (br l !b).2)
    (hdist : ∀ l b l' b', SameParam (br l b).1 (br l' b').1 (br l b).2 (br l' b').2 →
      l = l' ∧ b = b')
    (hbr : ∀ l, Z (br l true).1 (br l true).2 = Z (br l false).1 (br l false).2)
    (hli : ∀ l, LinearIndependent ℝ ![deriv (Z (br l true).1) (br l true).2,
      deriv (Z (br l false).1) (br l false).2]) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v 2 ≠ 0 ∧
      (∀ i t, deriv (Z i) t ∉ Submodule.span ℝ {v}) ∧
      (∀ i j s t, ∀ r : ℝ, ¬ SameParam i j s t → Z i s - Z j t = r • v →
        LinearIndependent ℝ ![deriv (Z i) s, deriv (Z j) t, v]) ∧
      ∀ i j m s t u, ∀ a b : ℝ, Z i s - Z j t = a • v → Z j t - Z m u = b • v →
        SameParam i j s t ∨ SameParam j m t u ∨ SameParam i m s u := by
  have h1 : ∀ i, ContDiff ℝ 1 (Z i) := fun i => (hZ i).of_le (by simp)
  have hline : ∀ w : EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 fun t : ℝ => t • w := fun w =>
    contDiff_id.smul contDiff_const
  have hvol : volume (badDirections Z ∪
      (⋃ i, ⋃ l, secantCritical (Z i) fun _ => Z (br l true).1 (br l true).2) ∪
      ⋃ l, secantCritical (fun t : ℝ => t • deriv (Z (br l true).1) (br l true).2)
        fun t : ℝ => t • deriv (Z (br l false).1) (br l false).2) = 0 := by
    refine measure_union_null (measure_union_null (volume_badDirections fun i =>
      (hZ i).of_le (WithTop.coe_le_coe.2 le_top)) ?_) ?_
    · exact measure_iUnion_null fun i => measure_iUnion_null fun l =>
        volume_secantCritical (h1 i) contDiff_const
    · exact measure_iUnion_null fun l => volume_secantCritical (hline _) (hline _)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0} :=
    isOpen_ne_fun (coord 2).continuous continuous_const
  obtain ⟨v, hvbad, hv⟩ := (interior_eq_empty_iff_dense_compl.1
    (Measure.interior_eq_empty_of_null hvol)).exists_mem_open hopen
      ⟨EuclideanSpace.single 2 1, by simp⟩
  simp only [badDirections, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or,
    not_exists] at hvbad
  obtain ⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩ := hvbad
  -- the two branches of a double point
  have hdouble : ∀ l, LinearIndependent ℝ ![deriv (Z (br l true).1) (br l true).2,
      deriv (Z (br l false).1) (br l false).2, v] := by
    intro l
    by_contra hcon
    obtain ⟨α, β, hαβ⟩ := Vassiliev.exists_eq_add_of_not_linearIndependent (hli l) hcon
    have hd : ∀ (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ), deriv (fun t : ℝ => t • w) x = w :=
      fun w x => by simpa using ((hasDerivAt_id x).smul_const w).deriv
    have h2 := linearIndependent_of_notMem_secantCritical (hv5 l) (s := α) (t := -β)
      one_ne_zero (by simp [hαβ])
    rw [hd, hd] at h2
    exact hcon h2
  have hval : ∀ l b, Z (br l b).1 (br l b).2 = Z (br l true).1 (br l true).2 := by
    intro l b
    cases b
    · exact (hbr l).symm
    · rfl
  -- no third point on the line through a double point
  have hthird : ∀ i j m s t u, ∀ c : ℝ, ¬ SameParam i j s t → ¬ SameParam m i u s →
      ¬ SameParam m j u t → Z i s = Z j t → Z m u - Z i s = c • v → False := by
    intro i j m s t u c hst hus hut hZst hc
    obtain ⟨l, b, hl1, hl2⟩ := (hcoin i j s t hZst).resolve_left hst
    rw [apply_eq_of_sameParam hper hl1, hval l b] at hc
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_smul, sub_eq_zero, ← hval l b] at hc
      rcases hcoin _ _ _ _ hc with h3 | ⟨l', b', h3, h4⟩
      · exact hus (h3.trans hl1.symm)
      · obtain ⟨rfl, h5⟩ := hdist _ _ _ _ h4
        have h6 : b' = !b := by rw [h5, Bool.not_not]
        subst h6
        exact hut (h3.trans hl2.symm)
    · have h3 := linearIndependent_of_notMem_secantCritical (hv4 m l)
        (c₂ := fun _ => Z (br l true).1 (br l true).2) (t := 0) hc0 hc
      simpa using h3.ne_zero 1
  refine ⟨v, hv, fun i t => notMem_span_of_notMem_range_tangentCone (hv1 i) (h0 i t),
    fun i j s t r hst hr => ?_, fun i j m s t u a b ha hb => ?_⟩
  · rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_smul, sub_eq_zero] at hr
      obtain ⟨l, b, hl1, hl2⟩ := (hcoin i j s t hr).resolve_left hst
      rw [deriv_eq_of_sameParam hper hl1, deriv_eq_of_sameParam hper hl2]
      cases b
      · have h3 := (hdouble l).comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
        convert h3 using 1
        funext i
        fin_cases i <;> rfl
      · exact hdouble l
    · exact linearIndependent_of_notMem_secantCritical (hv2 i j) hr0 hr
  · by_contra hcon
    push Not at hcon
    obtain ⟨hst, htu, hsu⟩ := hcon
    have hab : Z i s - Z m u = (a + b) • v := by
      rw [add_smul, ← ha, ← hb]
      abel
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_smul, sub_eq_zero] at ha
      refine hthird i j m s t u (-b) hst (fun h => hsu h.symm) (fun h => htu h.symm) ha ?_
      rw [ha, neg_smul, ← hb, neg_sub]
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [zero_smul, sub_eq_zero] at hb
      exact hthird j m i t u s a htu hst hsu hb ha
    rcases eq_or_ne (a + b) 0 with h2 | h2
    · rw [h2, zero_smul, sub_eq_zero] at hab
      refine hthird i m j s u t (-a) hsu (fun h => hst h.symm) htu hab ?_
      rw [neg_smul, ← ha, neg_sub]
    · exact not_collinear_of_notMem (hv2 i m) (hv3 i j m) ha0 hb0 h2 ha hb

/-- The shear that makes `v` vertical, followed by the vertical projection, forgets multiples of
`v`. -/
theorem vertProj_shear_add_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (x + r • v)) =
      vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 x) := by
  simp only [shear_apply, vertProj]
  ext i
  fin_cases i
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

/-- **A diagram along a regular direction.**  Let a link arise from curves with double points by
moving every point by a multiple `h i t` of a regular direction `v`.  It has a diagram whose
curves depend only on the projection of the given curves along `v`, and in which the branch
farther along `v` (with the sign of the third coordinate of `v`) passes over. -/
theorem exists_diagram_of_height {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0)
    (hv1 : ∀ i t, deriv (Z i) t ∉ Submodule.span ℝ {v})
    (hv2 : ∀ i j s t, ∀ r : ℝ, ¬ SameParam i j s t → Z i s - Z j t = r • v →
      LinearIndependent ℝ ![deriv (Z i) s, deriv (Z j) t, v])
    (hv3 : ∀ i j m s t u, ∀ a b : ℝ, Z i s - Z j t = a • v → Z j t - Z m u = b • v →
      SameParam i j s t ∨ SameParam j m t u ∨ SameParam i m s u)
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) {h : Fin n → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t = Z i t + h i t • v) :
    ∃ D : PlaneDiagram n, D.IsDiagramOf L ∧
      (∀ i t, D i t = vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (Z i t))) ∧
      ∀ i j s t, ∀ r : ℝ, ¬ SameParam i j s t → Z i s - Z j t = r • v →
        (D.IsOver i s ↔ 0 < (r + h i s - h j t) * v 2) := by
  have hv0 : v ≠ 0 := fun h0 => hv (by simp [h0])
  have hderiv : ∀ i t, deriv (L i) t = deriv (Z i) t + deriv (h i) t • v := by
    intro i t
    have h1 : L i = fun t => Z i t + h i t • v := funext (hL i)
    rw [h1]
    exact ((((hZ i).differentiable (by simp)) t).hasDerivAt.add
      ((((hh i).differentiable (by simp)) t).hasDerivAt.smul_const v)).deriv
  have hsub : ∀ i j s t, ∀ r : ℝ, L i s - L j t = r • v →
      Z i s - Z j t = (r - h i s + h j t) • v := by
    intro i j s t r hr
    rw [add_smul, sub_smul, ← hr, hL, hL]
    abel
  have hne : ∀ i j s t, ∀ r : ℝ, r ≠ 0 → L i s - L j t = r • v → ¬ SameParam i j s t := by
    intro i j s t r hr h1 h2
    rw [PlaneDiagram.link_apply_eq_of_sameParam L h2, sub_self] at h1
    exact (smul_ne_zero hr hv0) h1.symm
  have hr1 : ∀ i t, deriv (L i) t ≠ 0 → deriv (L i) t ∉ Submodule.span ℝ {v} := by
    intro i t _ hmem
    refine hv1 i t ?_
    have h4 : deriv (Z i) t = deriv (L i) t - deriv (h i) t • v := by
      rw [hderiv, add_sub_cancel_right]
    rw [h4]
    exact Submodule.sub_mem _ hmem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have hr2 : ∀ i j s t, ∀ r : ℝ, r ≠ 0 → L i s - L j t = r • v →
      LinearIndependent ℝ ![deriv (L i) s, deriv (L j) t, v] := by
    intro i j s t r hr h4
    rw [hderiv, hderiv]
    refine Vassiliev.linearIndependent_of_tripleProduct_ne_zero ?_
    rw [Vassiliev.tripleProduct_add_smul_add_smul]
    exact Vassiliev.tripleProduct_ne_zero_of_linearIndependent
      (hv2 i j s t _ (hne i j s t r hr h4) (hsub i j s t r h4))
  have hr3 : ∀ i j m s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → L i s - L j t = a • v →
      L j t - L m u ≠ b • v := by
    intro i j m s t u a b ha hb hab h4 h4'
    rcases hv3 i j m s t u _ _ (hsub i j s t a h4) (hsub j m t u b h4') with h5 | h5 | h5
    · exact hne i j s t a ha h4 h5
    · exact hne j m t u b hb h4' h5
    · refine hne i m s u (a + b) hab ?_ h5
      rw [add_smul, ← h4, ← h4']
      abel
  obtain ⟨L', hiso, happ, h1, h2, h3⟩ := exists_isotopic_shear_regular L hv hr1 hr2 hr3
  have hD : ∀ i t, vertProj (L' i t) =
      vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (Z i t)) := fun i t => by
    rw [happ, hL, vertProj_shear_add_smul hv]
  refine ⟨PlaneDiagram.ofLink L' h1 h2 h3, ⟨L', hiso, PlaneDiagram.isProjectionOf_ofLink _ _ _ _⟩,
    hD, fun i j s t r hst hr => ?_⟩
  have h4 : L i s - L j t = (r + h i s - h j t) • v := by
    rw [sub_smul, add_smul, ← hr, hL, hL]
    abel
  have h5 : (L' i s) 2 - (L' j t) 2 = (r + h i s - h j t) * v 2 := by
    have h6 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h4
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h6
    rw [← h6, happ, happ]
    simp [shear_apply]
  rw [(PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3).2 i j s t ?_ hst, ← sub_pos, h5]
  show vertProj (L' i s) = vertProj (L' j t)
  rw [hD, hD, ← sub_add_cancel (Z i s) (Z j t), hr, add_comm, vertProj_shear_add_smul hv]

/-- **Opposite resolutions in one diagram.**  Let `A u` be a smooth family of closed curves in
`ℝ³` whose member `A 0` has the transversal double points `br l` and no others, the `l`-th of
which persists while `u l = 0` and opens with nonzero velocity as `u l` passes zero.  For every
small `u` without zero coordinate the links `A u` and `A (-u)` have diagrams that differ only at
crossings which come from the double points. -/
theorem exists_switch_of_family {A : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => A x.1 i x.2)
    (hper : ∀ u i, Function.Periodic (A u i) (2 * Real.pi)) (h0 : ∀ i t, deriv (A 0 i) t ≠ 0)
    (hcoin : ∀ i j s t, A 0 i s = A 0 j t → SameParam i j s t ∨
      ∃ l b, SameParam i (br l b).1 s (br l b).2 ∧ SameParam j (br l !b).1 t (br l !b).2)
    (hdist : ∀ l b l' b', SameParam (br l b).1 (br l' b').1 (br l b).2 (br l' b').2 →
      l = l' ∧ b = b')
    (hwall : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ l, u l = 0 →
      A u (br l true).1 (br l true).2 = A u (br l false).1 (br l false).2)
    (hind : ∀ l, LinearIndependent ℝ ![deriv (A 0 (br l true).1) (br l true).2,
      deriv (A 0 (br l false).1) (br l false).2,
      deriv (fun x => A (Function.update 0 l x) (br l true).1 (br l true).2) 0 -
        deriv (fun x => A (Function.update 0 l x) (br l false).1 (br l false).2) 0]) :
    ∃ δ > 0, ∀ u : Fin k → ℝ, (∀ l, u l ≠ 0) → (∀ l, |u l| ≤ δ) →
      ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i t, L i t = A u i t) → (∀ i t, L' i t = A (-u) i t) →
        ∃ (D : PlaneDiagram n) (X : Set (EuclideanSpace ℝ (Fin 2))), D.IsDiagramOf L ∧
          (D.switch X).IsDiagramOf L' ∧ ∀ x ∈ X, ∃ l, D (br l true).1 (br l true).2 = x ∧
            D (br l false).1 (br l false).2 = x := by
  have hZ : ∀ i, ContDiff ℝ ∞ (A 0 i) := fun i =>
    (hA i).comp (contDiff_const.prodMk contDiff_id)
  have hwall0 : ∀ l, A 0 (br l true).1 (br l true).2 = A 0 (br l false).1 (br l false).2 :=
    fun l => hwall.self_of_nhds l rfl
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := exists_regular_direction hZ h0 (hper 0) hcoin hdist hwall0
    fun l => Vassiliev.linearIndependent_pair_of_tripleProduct_ne_zero
      (Vassiliev.tripleProduct_ne_zero_of_linearIndependent (hind l))
  have hv0 : v ≠ 0 := fun h => hv (by simp [h])
  -- the direction in which the double points are opened
  set d : Fin k → EuclideanSpace ℝ (Fin 3) := fun l =>
    deriv (fun x => A (Function.update 0 l x) (br l true).1 (br l true).2) 0 -
      deriv (fun x => A (Function.update 0 l x) (br l false).1 (br l false).2) 0 with hd
  set σ : Fin k → ℝ := fun l =>
    tripleProduct (deriv (A 0 (br l true).1) (br l true).2)
      (deriv (A 0 (br l false).1) (br l false).2) (d l) *
    tripleProduct (deriv (A 0 (br l true).1) (br l true).2)
      (deriv (A 0 (br l false).1) (br l false).2) v with hσ
  have hTv : ∀ l, tripleProduct (deriv (A 0 (br l true).1) (br l true).2)
      (deriv (A 0 (br l false).1) (br l false).2) v ≠ 0 := fun l =>
    Vassiliev.tripleProduct_ne_zero_of_linearIndependent
      (hv2 _ _ _ _ 0 (fun h => Bool.noConfusion (hdist l true l false h).2)
        (by rw [hwall0 l, sub_self, zero_smul]))
  have hσ0 : ∀ l, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (A 0 (br l true).1) (br l true).2,
        deriv (A 0 (br l false).1) (br l false).2, (1 - τ) • d l + τ • (σ l • v)] := by
    intro l τ hτ
    refine Vassiliev.linearIndependent_of_tripleProduct_ne_zero ?_
    rw [Vassiliev.tripleProduct_add_right, Vassiliev.tripleProduct_smul_right,
      Vassiliev.tripleProduct_smul_right, Vassiliev.tripleProduct_smul_right]
    have h1 := Vassiliev.tripleProduct_ne_zero_of_linearIndependent (hind l)
    have h2 := hTv l
    change tripleProduct _ _ (d l) ≠ 0 at h1
    have h3 : 0 < (1 - τ) + τ * (tripleProduct (deriv (A 0 (br l true).1) (br l true).2)
        (deriv (A 0 (br l false).1) (br l false).2) v) ^ 2 := by
      have h4 := sq_pos_of_ne_zero h2
      rcases eq_or_lt_of_le hτ.2 with rfl | h5
      · simpa using h4
      · have := mul_nonneg hτ.1 h4.le
        linarith
    rw [hσ]
    intro h4
    refine mul_ne_zero h1 h3.ne' ?_
    rw [← h4]
    ring
  -- the opening along `v`
  obtain ⟨r4, hr4, hsep4⟩ := Vassiliev.Pushoff.exists_pos_separation
    (fun x : Fin k × Bool => br x.1 x.2)
    fun x y h => Prod.ext (hdist x.1 x.2 y.1 y.2 h).1 (hdist x.1 x.2 y.1 y.2 h).2
  have hr : 0 < r4 / 4 := by positivity
  have hsep : ∀ x y : Fin k × Bool, x ≠ y → (br x.1 x.2).1 = (br y.1 y.2).1 →
      ∀ m : ℤ, 4 * (r4 / 4) ≤ |(br x.1 x.2).2 - (br y.1 y.2).2 - m * (2 * Real.pi)| := by
    intro x y hxy hc m
    have := hsep4 x y hxy hc m
    linarith
  set B : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Vassiliev.Pushoff.pushoff (A 0) (fun l => br l true) (fun l => σ l • v) (r4 / 4) with hB
  have hBs : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => B x.1 i x.2 := fun i =>
    Vassiliev.Pushoff.contDiff_pushoff hZ _ _ _ i
  have hBp : ∀ u i, Function.Periodic (B u i) (2 * Real.pi) := fun u i t =>
    Vassiliev.Pushoff.pushoff_add_two_pi (hper 0) _ _ _ u i t
  have hB0 : B 0 = A 0 := Vassiliev.Pushoff.pushoff_zero _ _ _ _
  have hBbr : ∀ (u : Fin k → ℝ) (l : Fin k) (b : Bool), B u (br l b).1 (br l b).2 =
      A 0 (br l b).1 (br l b).2 + (if b then u l else 0) • σ l • v :=
    Vassiliev.Pushoff.pushoff_branch hr hsep _
  have hX : ∀ i, ContDiff ℝ ∞ fun w : ℝ × (Fin k → ℝ) × ℝ =>
      (1 - w.1) • A w.2.1 i w.2.2 + w.1 • B w.2.1 i w.2.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hA i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hBs i).comp contDiff_snd))
  have hX0 : ∀ (τ : ℝ) i, (fun t => (1 - τ) • A 0 i t + τ • B 0 i t) = A 0 i := by
    intro τ i
    funext t
    rw [hB0, ← add_smul, sub_add_cancel, one_smul]
  have hdA : ∀ l i t, DifferentiableAt ℝ (fun x : ℝ => A (Function.update 0 l x) i t) 0 :=
    fun l i t => (((hA i).comp (((contDiff_update ∞ (0 : Fin k → ℝ) l)).prodMk
      (contDiff_const (c := t)))).differentiable (by simp)) 0
  have hdB : ∀ l b, HasDerivAt (fun x : ℝ => B (Function.update 0 l x) (br l b).1 (br l b).2)
      (if b then σ l • v else 0) 0 := by
    intro l b
    have h1 : (fun x : ℝ => B (Function.update 0 l x) (br l b).1 (br l b).2) =
        fun x => A 0 (br l b).1 (br l b).2 + (if b then x else 0) • σ l • v := by
      funext x
      rw [hBbr, Function.update_self]
    rw [h1]
    cases b
    · simpa using hasDerivAt_const (0 : ℝ) (A 0 (br l false).1 (br l false).2)
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (σ l • v)).const_add
        (A 0 (br l true).1 (br l true).2)
  obtain ⟨δ, hδ, H⟩ := Vassiliev.Perturbation.exists_pos_forall_abs_le
    (X := fun (τ : ℝ) u i t => (1 - τ) • A u i t + τ • B u i t) (T := Set.Icc 0 1) (br := br)
    (fun i => (hX i).of_le (by simp)) (fun τ u i t => by rw [hper u i t, hBp u i t])
    isCompact_Icc (fun τ _ i t => by rw [hX0]; exact h0 i t)
    (fun τ _ p q h => hcoin _ _ _ _
      ((congrFun (hX0 τ p.1) p.2).symm.trans (h.trans (congrFun (hX0 τ q.1) q.2))))
    (by
      filter_upwards [hwall] with u hu τ _ l hl
      rw [hu l hl, hBbr, hBbr, hl, hwall0 l]
      simp)
    (fun τ hτ l => by
      rw [hX0, hX0]
      have h1 : ∀ b, deriv (fun x => (1 - τ) • A (Function.update 0 l x) (br l b).1 (br l b).2 +
          τ • B (Function.update 0 l x) (br l b).1 (br l b).2) 0 =
          (1 - τ) • deriv (fun x => A (Function.update 0 l x) (br l b).1 (br l b).2) 0 +
            τ • if b then σ l • v else 0 := fun b =>
        (((hdA l _ _).hasDerivAt.const_smul (1 - τ)).add ((hdB l b).const_smul τ)).deriv
      have h2 : ∀ x y z : EuclideanSpace ℝ (Fin 3), (1 - τ) • x + τ • (if true then z else 0) -
          ((1 - τ) • y + τ • if false then z else 0) = (1 - τ) • (x - y) + τ • z := fun x y z => by
        simp only [if_true, Bool.false_eq_true, if_false, smul_zero, add_zero, smul_sub]
        abel
      rw [h1, h1, h2]
      exact hσ0 l τ hτ)
  have hemb : ∀ w : Fin k → ℝ, (∀ l, w l ≠ 0) → (∀ l, |w l| ≤ δ) → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ i j s t, (1 - τ) • A w i s + τ • B w i s = (1 - τ) • A w j t + τ • B w j t →
        SameParam i j s t := by
    intro w hw0 hw τ hτ i j s t h1
    rcases ((H w hw τ hτ).2.1 (i, s) (j, t)).1 h1 with h2 | ⟨l, b, h2, -⟩
    · exact h2
    · exact absurd h2 (hw0 l)
  -- the heights of the opened curves
  set h : (Fin k → ℝ) → Fin n → ℝ → ℝ := fun u i t =>
    ∑ l, (if (br l true).1 = i then u l * Vassiliev.Pushoff.bump (r4 / 4) (br l true).2 t else 0) *
      σ l with hh
  have hBh : ∀ u i t, B u i t = A 0 i t + h u i t • v := by
    intro u i t
    simp only [hB, Vassiliev.Pushoff.pushoff, hh, Finset.sum_smul, smul_smul]
  have hhs : ∀ u i, ContDiff ℝ ∞ (h u i) := by
    intro u i
    refine ContDiff.sum fun l _ => ContDiff.mul ?_ contDiff_const
    split_ifs
    · exact contDiff_const.mul (Vassiliev.Pushoff.contDiff_bump _ _)
    · exact contDiff_const
  have hhl : ∀ (c : ℝ) u i t, h (c • u) i t = c * h u i t := by
    intro c u i t
    simp only [hh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  have hlink : ∀ w : Fin k → ℝ, (∀ l, w l ≠ 0) → (∀ l, |w l| ≤ δ) →
      ∀ M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i t, M i t = A w i t) → ∃ D : PlaneDiagram n, D.IsDiagramOf M ∧
          (∀ i t, D i t = vertProj (shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (A 0 i t))) ∧
          ∀ i j s t, ∀ r : ℝ, ¬ SameParam i j s t → A 0 i s - A 0 j t = r • v →
            (D.IsOver i s ↔ 0 < (r + h w i s - h w j t) * v 2) := by
    intro w hw0 hw M hM
    have h1 : ∀ i, (fun t => (1 - (1 : ℝ)) • A w i t + (1 : ℝ) • B w i t) = B w i := fun i => by
      simp
    let N : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
      Link.ofContDiff (B w) (fun i => (hBs i).comp (contDiff_const.prodMk contDiff_id)) (hBp w)
        (fun i t => by
          have h2 := (H w hw 1 (by simp)).1 i t
          rwa [h1] at h2)
        fun i j s t h2 => hemb w hw0 hw 1 (by simp) i j s t (by simpa using h2)
    have hMN : M.IsotopicB N := by
      refine Link.isotopic_of_curveFamily M N (fun τ i t => (1 - τ) • A w i t + τ • B w i t)
        (fun i => (hX i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
        (fun τ _ i t => by simp only [hper w i t, hBp w i t]) (fun τ hτ i t => (H w hw τ hτ).1 i t)
        (fun τ hτ i j s t => hemb w hw0 hw τ hτ i j s t) (fun i t => by simp [hM]) fun i t => ?_
      show (1 - (1 : ℝ)) • A w i t + (1 : ℝ) • B w i t = B w i t
      simp
    obtain ⟨D, ⟨N', hN', hD⟩, h2, h3⟩ := exists_diagram_of_height hv hv1 hv2 hv3 hZ (hhs w) N
      fun i t => hBh w i t
    exact ⟨D, ⟨N', hMN.trans hN', hD⟩, h2, h3⟩
  refine ⟨δ, hδ, fun u hu0 hu L L' hL hL' => ?_⟩
  obtain ⟨D, hD1, hD2, hD3⟩ := hlink u hu0 hu L hL
  obtain ⟨D', hD'1, hD'2, hD'3⟩ := hlink (-u) (fun l => neg_ne_zero.2 (hu0 l))
    (fun l => by rw [Pi.neg_apply, abs_neg]; exact hu l) L' hL'
  refine ⟨D, {p | ∃ i s, D i s = p ∧ D.IsOver i s ∧ ¬ D'.IsOver i s}, hD1, ?_, ?_⟩
  · rw [PlaneDiagram.switch_setOf_eq fun i t => (hD'2 i t).trans (hD2 i t).symm]
    exact hD'1
  rintro _ ⟨i, s, rfl, h1, h2⟩
  obtain ⟨j, t, h3, hst⟩ := D.isOver_crossing h1
  have h4 := sub_eq_smul_of_vertProj_shear_eq hv ((hD2 i s).symm.trans (h3.trans (hD2 j t)))
  set r := (A 0 i s 2 - A 0 j t 2) / v 2
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0, zero_smul, sub_eq_zero] at h4
    obtain ⟨l, b, h5, h6⟩ := (hcoin i j s t h4).resolve_left hst
    refine ⟨l, ?_⟩
    cases b
    · exact ⟨(D.apply_eq_of_sameParam h6).symm.trans h3.symm, (D.apply_eq_of_sameParam h5).symm⟩
    · exact ⟨(D.apply_eq_of_sameParam h5).symm, (D.apply_eq_of_sameParam h6).symm.trans h3.symm⟩
  -- at the other crossings the same branch stays on top
  · exfalso
    rw [hD3 i j s t r hst h4] at h1
    rw [hD'3 i j s t r hst h4, ← neg_one_smul ℝ u, hhl, hhl] at h2
    set c := h u i s - h u j t with hc
    have h5 : r ^ 2 ≤ c ^ 2 := by
      have h6 : 0 < (r + c) * v 2 := by rwa [hc, ← add_sub_assoc]
      have h7 : (r - c) * v 2 ≤ 0 := by
        rw [hc]
        rw [not_lt] at h2
        linarith
      have h8 := mul_nonpos_of_nonneg_of_nonpos h6.le h7
      have h9 : 0 < v 2 ^ 2 := sq_pos_of_ne_zero hv
      have h10 : (r ^ 2 - c ^ 2) * v 2 ^ 2 ≤ 0 := by linarith
      have := nonpos_of_mul_nonpos_left h10 h9
      linarith
    have hc0 : c ≠ 0 := by
      intro h6
      rw [h6] at h5
      exact hr0 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h5) (sq_nonneg r)))
    have hq : |-(r / c)| ≤ 1 := by
      rw [abs_neg, abs_div, div_le_one (abs_pos.2 hc0)]
      exact sq_le_sq.1 h5
    refine hst (hemb (-(r / c) • u)
      (fun l => mul_ne_zero (neg_ne_zero.2 (div_ne_zero hr0 hc0)) (hu0 l)) (fun l => ?_) 1
      (by simp) i j s t ?_)
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans (hu l)
    · simp only [sub_self, zero_smul, zero_add, one_smul]
      rw [← sub_eq_zero, hBh, hBh, hhl, hhl, add_sub_add_comm, h4, ← sub_smul, ← add_smul,
        ← mul_sub, ← hc]
      have : r + -(r / c) * c = 0 := by field_simp; ring
      rw [this, zero_smul]

end Checks.SplittingNumber
