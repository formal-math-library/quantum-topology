import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Cone
import Canon.Lemmas.FurtherTheory.StolzTeichner.StableClass

/-!
# Homotopy groups of the space of linear combinations of points of a sphere

The linear combinations of points of the `n`-sphere with coefficients in `A` form an
Eilenberg–MacLane space. Its homotopy groups vanish in all dimensions but `n`. In dimension `n`
every class contains a loop `u ↦ a u`, with `a ∈ A`, and this class is trivial only for `a = 0`.

## Main definitions and results

* `ComplementaryLemmas.LinearSphere.Loop`: the loops.
* `ComplementaryLemmas.LinearSphere.multipleLoop`: the loops `u ↦ a u`.
* `ComplementaryLemmas.LinearSphere.homotopic_const`: the groups that vanish.
* `ComplementaryLemmas.LinearSphere.exists_homotopic_multipleLoop`,
  `ComplementaryLemmas.LinearSphere.eq_zero_of_homotopic`: the remaining group.
-/

open FurtherTheory FurtherTheory.StableConjugation OrthogonalSpectrum OnePoint
open ComplementaryLemmas.MultiCocycle
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.LinearSphere

variable {A : Type} [AddCommGroup A] {m n : ℕ}

variable (A m n) in
/-- The based maps of the `m`-cube, modulo its boundary, to the linear combinations of points of the
`n`-sphere. -/
abbrev Loop : Type :=
  GenLoop (Fin m) (LinearSphere A n) ((reducedLinearization A).base n)

theorem homotopic_stabilize {p q : Loop A m n} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (stabilize (reducedLinearization A) p)
      (stabilize (reducedLinearization A) q) :=
  Quotient.exact (congrArg (stabMap (X := reducedLinearization A)) (Quotient.sound h))

theorem stabilize_const :
    stabilize (reducedLinearization A) (GenLoop.const : Loop A m n) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => (reducedLinearization A).σ_base _ _ _ rfl _

/-- Every loop is homotopic to a suspension. -/
theorem exists_homotopic_stabilize (p : Loop A (m + 1) (n + 1)) :
    ∃ q : Loop A m n, GenLoop.Homotopic p (stabilize (reducedLinearization A) q) := by
  obtain ⟨q, hq⟩ := (coneFibration A n).exists_homotopic (familyProj_incl _) p
  exact ⟨q, hq _ fun t => (suspension_coneFibration _ _).symm⟩

/-- If the suspension of a loop is homotopic to a constant loop, so is the loop itself. -/
theorem homotopic_const_of_stabilize (q : Loop A m n)
    (h : GenLoop.Homotopic (stabilize (reducedLinearization A) q) GenLoop.const) :
    GenLoop.Homotopic q GenLoop.const :=
  (coneFibration A n).homotopic_const (familyProj_incl _) q _
    (fun _ => (suspension_coneFibration _ _).symm) h

theorem cubeCollapse_eq_infty {u : Fin n → I} {i : Fin n} (hi : u i = 0 ∨ u i = 1) :
    cubeCollapse u = ∞ := by
  induction h : cubeCollapse u using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have h' := (cubeCollapse_eq_coe_iff u x).1 h i
    rcases hi with hi | hi
    · exact absurd (h'.symm.trans hi) (place_ne_zero _)
    · exact absurd (h'.symm.trans hi) (place_ne_one _)

theorem combination_infty {ι : Type} [Fintype ι] (a : ι → A) :
    combination a (fun _ => ∞) = (reducedLinearization A).base n := by
  classical
  refine ext fun x => (coeff_combination _ _ x).trans (Finset.sum_eq_zero fun i _ => ?_)
  exact if_neg (infty_ne_coe x)

/-- The linear combinations of points of a sphere of positive dimension form a connected space. -/
theorem homotopic_const_zero (p : Loop A 0 (n + 1)) : GenLoop.Homotopic p GenLoop.const := by
  obtain ⟨j, a, x, hx⟩ := exists_combination_coe_eq (p default)
  refine ⟨{
    toFun := fun z => combination a fun i =>
      cubeCollapse fun l => unitInterval.symm z.1 * place (x i l)
    continuous_toFun := (continuous_combination a).comp (continuous_pi fun i =>
      continuous_cubeCollapse.comp (continuous_pi fun l =>
        (unitInterval.continuous_symm.comp continuous_fst).mul continuous_const))
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun _ _ h => h.elim fun i _ => i.elim0 }⟩
  · rw [Subsingleton.elim t default]
    refine Eq.trans (congrArg _ (funext fun i => ?_)) hx
    exact (cubeCollapse_eq_coe_iff _ _).2 fun l => by simp
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (combination_infty a)
    exact cubeCollapse_eq_infty (i := 0) (Or.inl (by simp))

instance : DiscreteTopology (LinearSphere A 0) := by
  refine discreteTopology_iff_forall_isOpen.2 fun s => isOpen_iff_continuous_mem.2 ?_
  have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  exact LinearSphere.continuous_iff.2 fun _ _ => continuous_of_discreteTopology

/-- The homotopy groups of the space of linear combinations of points of the `n`-sphere vanish in
all dimensions but `n`. -/
theorem homotopic_const (h : m ≠ n) (p : Loop A m n) : GenLoop.Homotopic p GenLoop.const := by
  induction n generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hp : p = GenLoop.const := GenLoop.ext _ _ fun t =>
      (PreconnectedSpace.constant inferInstance p.1.continuous).trans (p.2 0 ⟨0, Or.inl rfl⟩)
    rw [hp]
  | succ n ih =>
    cases m with
    | zero => exact homotopic_const_zero p
    | succ m =>
      obtain ⟨q, hq⟩ := exists_homotopic_stabilize p
      refine hq.trans ((homotopic_stabilize (ih (by omega) q)).trans ?_)
      rw [stabilize_const]

/-- The loop that sends a point of the cube to a multiple of its image in the sphere. -/
def multipleLoop (a : A) (n : ℕ) : Loop A n n :=
  ⟨⟨fun u => combination (fun _ : Unit => a) fun _ => cubeCollapse u,
    (continuous_combination _).comp (continuous_pi fun _ => continuous_cubeCollapse)⟩,
    fun _ ⟨_, hi⟩ => (congrArg _ (funext fun _ => cubeCollapse_eq_infty hi)).trans
      (combination_infty _)⟩

open Classical in
theorem coeff_multipleLoop (a : A) (u : Fin n → I) (x : Fin n → ℝ) :
    coeff (multipleLoop a n u) x = if ∀ i, u i = place (x i) then a else 0 := by
  refine (coeff_combination _ _ x).trans ?_
  rw [Fintype.sum_unique]
  exact if_congr (cubeCollapse_eq_coe_iff u x) rfl rfl

theorem stabilize_multipleLoop (a : A) (n : ℕ) :
    stabilize (reducedLinearization A) (multipleLoop a n) = multipleLoop a (n + 1) := by
  classical
  refine GenLoop.ext _ _ fun t => ext fun x => ?_
  refine (LinearSphereRing.value_σ rfl (multipleLoop a n (Fin.init t)) _ x).trans ?_
  have hc : LinearSphereRing.value (multipleLoop a n (Fin.init t))
      (LinearSphereRing.left rfl x : Fin n → ℝ) = _ :=
    coeff_multipleLoop a (Fin.init t) (Fin.init x)
  have hr : (LinearSphereRing.right rfl x : Fin 1 → ℝ) = fun _ => x (Fin.last n) :=
    funext fun i => congrArg x (by rw [Subsingleton.elim i 0]; rfl)
  have hx : (∀ i, t i = place (x i)) ↔ t (Fin.last n) = place (x (Fin.last n)) ∧
      ∀ i, Fin.init t i = place (Fin.init x i) :=
    ⟨fun h => ⟨h _, fun i => h _⟩, fun h => Fin.lastCases h.1 h.2⟩
  rw [hc, hr, circleCoord_eq_iff, coeff_multipleLoop]
  simp only [hx]
  split_ifs <;> tauto

/-- Every loop in the dimension of the sphere is homotopic to such a loop. -/
theorem exists_homotopic_multipleLoop (p : Loop A n n) :
    ∃ a, GenLoop.Homotopic p (multipleLoop a n) := by
  induction n with
  | zero =>
    refine ⟨coeff (p default) default, ?_⟩
    have hp : p = multipleLoop (coeff (p default) default) 0 := GenLoop.ext _ _ fun t =>
      ext fun x => by
        classical
        rw [coeff_multipleLoop, if_pos fun i => i.elim0, Subsingleton.elim t default,
          Subsingleton.elim x default]
    rw [← hp]
  | succ n ih =>
    obtain ⟨q, hq⟩ := exists_homotopic_stabilize p
    obtain ⟨a, ha⟩ := ih q
    exact ⟨a, hq.trans (stabilize_multipleLoop a n ▸ homotopic_stabilize ha)⟩

/-- Such a loop is homotopic to a constant loop only if the coefficient is zero. -/
theorem eq_zero_of_homotopic {a : A} (h : GenLoop.Homotopic (multipleLoop a n) GenLoop.const) :
    a = 0 := by
  induction n with
  | zero =>
    obtain ⟨H⟩ := h
    have h' := (PreconnectedSpace.constant inferInstance (H.continuous.comp
      (continuous_id.prodMk continuous_const)) (x := 0) (y := 1) : H (0, default) = H (1, default))
    classical
    have h0 := (coeff_multipleLoop a default (default : Fin 0 → ℝ)).symm
    rw [if_pos fun i => i.elim0] at h0
    exact h0.trans (congrArg (coeff · default) ((H.map_zero_left _).symm.trans
      (h'.trans (H.map_one_left _))))
  | succ n ih => exact ih (homotopic_const_of_stabilize _ (by rwa [stabilize_multipleLoop]))

end ComplementaryLemmas.LinearSphere
