import Canon.Lemmas.Checks.PointedMorita.Cells
import Canon.Lemmas.Checks.PointedMorita.LineBimodules
import Canon.Lemmas.Checks.PointedMorita.Morphisms
import Canon.Lemmas.Checks.PointedMorita.Objects
import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.Checks.Proofs.PointedMorita.HyperplaneBoxes
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport

/-!
# Constructible factorization algebras are 1-morphisms of the pointed Morita category

The pointed Morita category of a symmetric monoidal `(∞, 1 + m)`-category `S` has algebras with `n`
compatible multiplications as objects and pointed bimodules, with `n - 1` compatible
multiplications, as 1-morphisms.  For `n ≥ 1` every factorization algebra on `ℝⁿ` that is
constructible for the hyperplane on which the first coordinate is zero gives a 1-morphism: its
values on the boxes on the two sides of the hyperplane are the algebras, and its values on the boxes
that meet the hyperplane are the bimodule.

## Main definitions and results

* `HigherCat.PointedPresentation.IsMorphism`: a 1-morphism is given by a factorization algebra.
* `HigherCat.PointedPresentation.exists_isMorphism`
* `HigherCat.IsPointedMoritaGamma.exists_isMorphism`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits Topology
open InfinityCat FactorizationHomology Checks.PointedMorita
open ComparisonTheorems.TCPresentation (IsAlgRowsEmbedding)

namespace InfinityCat

/-- The stratification of Euclidean space by the hyperplane on which the first coordinate is zero:
each point is sent to the dimension of its stratum. -/
noncomputable def hyperplaneStrata (k : ℕ) (x : ULift.{u} (Fin (k + 1) → ℝ)) : ℕ :=
  open Classical in if x.down 0 = 0 then k else k + 1

/-- The lower bounds of the walls of the grids of boxes around the marked hyperplane. -/
def arrowLower (k : ℕ) (i : Fin (k + 1)) (j : Fin ((chainIndex 1 (k + 1) i).len + 1)) : ℝ :=
  (j : ℕ) - 1

/-- The upper bounds of the walls of the grids of boxes around the marked hyperplane. -/
def arrowUpper (k : ℕ) (i : Fin (k + 1)) (j : Fin ((chainIndex 1 (k + 1) i).len + 1)) : ℝ :=
  (j : ℕ)

theorem arrowLower_lt_arrowUpper (k : ℕ) (i : Fin (k + 1))
    (j : Fin ((chainIndex 1 (k + 1) i).len + 1)) : arrowLower k i j < arrowUpper k i j :=
  sub_one_lt _

theorem monotone_arrowLower (k : ℕ) (i : Fin (k + 1)) : Monotone (arrowLower k i) :=
  fun _ _ h => sub_le_sub_right (Nat.cast_le.2 h) 1

theorem monotone_arrowUpper (k : ℕ) (i : Fin (k + 1)) : Monotone (arrowUpper k i) :=
  fun _ _ h => Nat.cast_le.2 h

/-- The grids of boxes around the marked hyperplane. -/
abbrev ArrowGrid (k : ℕ) := Grid (chainIndex 1 (k + 1)) (arrowLower k) (arrowUpper k)

/-- The shapes of the grids of boxes around the marked hyperplane. -/
noncomputable def arrowShapes (k : ℕ) :
    nerve (ArrowGrid k) ⟶ NDelta.over.{u} (chainIndex 1 (k + 1)) :=
  nerveMap Grid.toOver

/-- The boxes of the grids around the marked hyperplane. -/
noncomputable def arrowOpens (k : ℕ) :
    nerve (ArrowGrid k) ⟶ nerve (OpenFam (ULift.{u} (Fin (k + 1) → ℝ))) :=
  nerveMap Grid.toFam

/-- An open interval is homeomorphic to the line, with any given point sent to zero. -/
private theorem exists_homeomorph_Ioo {a b c : ℝ} (hc : c ∈ Set.Ioo a b) :
    ∃ e : Set.Ioo a b ≃ₜ ℝ, e ⟨c, hc⟩ = 0 := by
  have hab : 0 < b - a := sub_pos.2 (hc.1.trans hc.2)
  have h₁ : ∀ s : ℝ, 0 < 1 + Real.exp s := fun s => add_pos one_pos (Real.exp_pos s)
  have hl : ∀ s : ℝ, (a + b * Real.exp s) / (1 + Real.exp s) - a =
      Real.exp s * ((b - a) / (1 + Real.exp s)) := fun s => by
    rw [← mul_div_assoc, eq_div_iff (h₁ s).ne', sub_mul, div_mul_cancel₀ _ (h₁ s).ne']
    ring
  have hr : ∀ s : ℝ, b - (a + b * Real.exp s) / (1 + Real.exp s) =
      (b - a) / (1 + Real.exp s) := fun s => by
    rw [eq_div_iff (h₁ s).ne', sub_mul, div_mul_cancel₀ _ (h₁ s).ne']
    ring
  let e : Set.Ioo a b ≃ₜ ℝ :=
    { toFun := fun t => Real.log ((t.1 - a) / (b - t.1))
      invFun := fun s => ⟨(a + b * Real.exp s) / (1 + Real.exp s),
        sub_pos.1 (by rw [hl]; exact mul_pos (Real.exp_pos s) (div_pos hab (h₁ s))),
        sub_pos.1 (by rw [hr]; exact div_pos hab (h₁ s))⟩
      left_inv := fun t => Subtype.ext (by
        have h := div_pos (sub_pos.2 t.2.1) (sub_pos.2 t.2.2)
        have h' := div_mul_cancel₀ (t.1 - a) (sub_pos.2 t.2.2).ne'
        change (a + b * Real.exp (Real.log ((t.1 - a) / (b - t.1)))) /
          (1 + Real.exp (Real.log ((t.1 - a) / (b - t.1)))) = t.1
        rw [Real.exp_log h, div_eq_iff (add_pos one_pos h).ne']
        linear_combination h')
      right_inv := fun s => by
        change Real.log (((a + b * Real.exp s) / (1 + Real.exp s) - a) /
          (b - (a + b * Real.exp s) / (1 + Real.exp s))) = s
        rw [hl, hr, mul_div_cancel_right₀ _ (div_pos hab (h₁ s)).ne', Real.log_exp]
      continuous_toFun :=
        ((continuous_subtype_val.sub continuous_const).div
          (continuous_const.sub continuous_subtype_val) fun t => (sub_pos.2 t.2.2).ne').log
          fun t => (div_pos (sub_pos.2 t.2.1) (sub_pos.2 t.2.2)).ne'
      continuous_invFun :=
        ((continuous_const.add (continuous_const.mul Real.continuous_exp)).div
          (continuous_const.add Real.continuous_exp) fun s => (h₁ s).ne').subtype_mk _ }
  exact ⟨e.trans (Homeomorph.addRight (-(e ⟨c, hc⟩))), add_neg_cancel (e ⟨c, hc⟩)⟩

/-- The line is the open cone on two points. -/
private theorem exists_homeomorph_openCone : ∃ e : ℝ ≃ₜ OpenCone (ULift.{u} Bool),
    e 0 = (Quotient.mk _ (Sum.inl PUnit.unit) : OpenCone (ULift.{u} Bool)) ∧
      ∀ t, t ≠ 0 → ∃ (r : NNReal) (l : ULift.{u} Bool), r ≠ 0 ∧
        e t = (Quotient.mk _ (Sum.inr (r, l)) : OpenCone (ULift.{u} Bool)) := by
  let mk : PUnit ⊕ NNReal × ULift.{u} Bool → OpenCone (ULift.{u} Bool) := Quotient.mk _
  have h₀ : ∀ l, mk (Sum.inr (0, l)) = mk (Sum.inl PUnit.unit) := fun l =>
    Quotient.sound (by (conv => whnf) <;> simp)
  let κ : ℝ → OpenCone (ULift.{u} Bool) := fun t =>
    if 0 ≤ t then mk (Sum.inr (t.toNNReal, ⟨true⟩)) else mk (Sum.inr ((-t).toNNReal, ⟨false⟩))
  let inv : OpenCone (ULift.{u} Bool) → ℝ := Quotient.lift
    (Sum.elim (fun _ => (0 : ℝ)) fun z => (z.1 : ℝ) * cond z.2.down 1 (-1)) (by
      clear h₀
      rintro (⟨⟩ | ⟨r, l⟩) (⟨⟩ | ⟨r', l'⟩) h <;> (conv at h => whnf) <;> simp_all <;> aesop)
  have hκ₀ : κ 0 = mk (Sum.inl PUnit.unit) := by
    refine (if_pos le_rfl).trans ?_
    rw [Real.toNNReal_zero]
    exact h₀ _
  have hκ : ∀ (r : NNReal) (l : ULift.{u} Bool),
      κ ((r : ℝ) * cond l.down 1 (-1)) = mk (Sum.inr (r, l)) := by
    rintro r ⟨_ | _⟩
    · change κ ((r : ℝ) * (-1)) = _
      rcases eq_or_ne r 0 with rfl | hr
      · rw [NNReal.coe_zero, zero_mul]
        exact hκ₀.trans (h₀ _).symm
      · have hr' : 0 < (r : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
        rw [mul_neg_one]
        refine (if_neg (by linarith)).trans ?_
        rw [neg_neg, Real.toNNReal_coe]
    · change κ ((r : ℝ) * 1) = _
      rw [mul_one]
      refine (if_pos r.2).trans ?_
      rw [Real.toNNReal_coe]
  refine ⟨{ toFun := κ
            invFun := inv
            left_inv := fun t => ?_
            right_inv := fun z => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, hκ₀, fun t ht => ?_⟩
  · change inv (κ t) = t
    by_cases h : 0 ≤ t
    · have e : κ t = mk (Sum.inr (t.toNNReal, ⟨true⟩)) := if_pos h
      rw [e]
      change (t.toNNReal : ℝ) * 1 = t
      rw [mul_one, Real.coe_toNNReal t h]
    · have e : κ t = mk (Sum.inr ((-t).toNNReal, ⟨false⟩)) := if_neg h
      rw [e]
      change ((-t).toNNReal : ℝ) * (-1) = t
      rw [Real.coe_toNNReal _ (by linarith)]
      ring
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    rcases w with ⟨⟩ | ⟨r, l⟩
    · exact hκ₀
    · exact hκ r l
  · refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun t ht => ?_
    · exact continuous_quotient_mk'.comp
        (continuous_inr.comp (continuous_real_toNNReal.prodMk continuous_const))
    · exact continuous_quotient_mk'.comp (continuous_inr.comp
        ((continuous_real_toNNReal.comp continuous_neg).prodMk continuous_const))
    · obtain rfl : 0 = t := ht
      rw [neg_zero, Real.toNNReal_zero]
      exact (h₀ _).trans (h₀ _).symm
  · refine Continuous.quotient_lift (continuous_sumElim.2 ⟨continuous_const, ?_⟩) _
    exact (NNReal.continuous_coe.comp continuous_fst).mul
      ((continuous_of_discreteTopology (f := fun b : Bool => cond b (1 : ℝ) (-1))).comp
        (continuous_uliftDown.comp continuous_snd))
  · by_cases h : 0 ≤ t
    · exact ⟨t.toNNReal, ⟨true⟩, (Real.toNNReal_pos.2 (lt_of_le_of_ne h ht.symm)).ne', if_pos h⟩
    · exact ⟨(-t).toNNReal, ⟨false⟩, (Real.toNNReal_pos.2 (by linarith)).ne', if_neg h⟩

/-- A Euclidean space is its product with the open cone on the empty space. -/
private theorem exists_homeomorph_openCone_pempty {X : Type u} [TopologicalSpace X] {n : ℕ}
    (E : X ≃ₜ (Fin n → ℝ)) :
    ∃ c : X ≃ₜ EuclideanSpace ℝ (Fin n) × OpenCone PEmpty.{u + 1},
      (∀ x, E x = 0 →
        c x = (0, (Quotient.mk _ (Sum.inl PUnit.unit) : OpenCone PEmpty.{u + 1}))) ∧
        ∀ y, (c y).2 = (Quotient.mk _ (Sum.inl PUnit.unit) : OpenCone PEmpty.{u + 1}) := by
  have h₀ := map_zero (EuclideanSpace.equiv (Fin n) ℝ).symm
  obtain ⟨E', hE'⟩ : ∃ E' : X ≃ₜ EuclideanSpace ℝ (Fin n), ∀ x, E x = 0 → E' x = 0 :=
    ⟨E.trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph, fun x hx =>
      (congrArg (EuclideanSpace.equiv (Fin n) ℝ).symm hx).trans h₀⟩
  refine ⟨{ toFun := fun y => (E' y, Quotient.mk _ (Sum.inl PUnit.unit))
            invFun := fun z => E'.symm z.1
            left_inv := fun y => E'.symm_apply_apply y
            right_inv := fun z => Prod.ext (E'.apply_symm_apply z.1) ?_
            continuous_toFun := E'.continuous.prodMk continuous_const
            continuous_invFun := E'.symm.continuous.comp continuous_fst },
    fun x hx => Prod.ext (hE' x hx) rfl, fun _ => rfl⟩
  obtain ⟨z, w⟩ := z
  obtain ⟨w, rfl⟩ := Quotient.exists_rep w
  rcases w with ⟨⟩ | ⟨_, l⟩
  · rfl
  · exact l.elim

/-- A discrete space is a manifold of dimension zero, and of each dimension if it is empty. -/
private theorem nonempty_chartedSpace {M : Type u} [TopologicalSpace M] [DiscreteTopology M]
    {p : ℕ} (h : p ≠ 0 → IsEmpty M) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin p)) M) := by
  rcases eq_or_ne p 0 with rfl | hp
  · let _ : Unique (EuclideanSpace ℝ (Fin 0)) :=
      (EuclideanSpace.equiv (Fin 0) ℝ).toHomeomorph.toEquiv.unique
    exact ⟨by apply ChartedSpace.of_discreteTopology⟩
  · exact ⟨{  atlas := ∅
              chartAt := fun x => ((h hp).false x).elim
              mem_chart_source := fun x => ((h hp).false x).elim
              chart_mem_atlas := fun x => ((h hp).false x).elim }⟩

private theorem isFilteredStratification_pempty :
    IsFilteredStratification 0 PEmpty.{u + 1} fun z => z.elim := by
  rw [IsFilteredStratification]
  simp
  and_intros
  all_goals first
    | infer_instance
    | exact fun _ => nonempty_chartedSpace fun _ => ⟨fun x => x.1.elim⟩

/-- Each point of the space with two points has a chart in each of its neighbourhoods. -/
private theorem exists_pointChart {b : ULift.{u} Bool} {V : Set (ULift.{u} Bool)} (hV : b ∈ V) :
    ∃ (U : TopologicalSpace.Opens (ULift.{u} Bool)) (hb : b ∈ U)
      (c : U ≃ₜ EuclideanSpace ℝ (Fin 0) × OpenCone PEmpty.{u + 1}), (U : Set _) ⊆ V ∧
        c ⟨b, hb⟩ = (0, (Quotient.mk _ (Sum.inl PUnit.unit) : OpenCone PEmpty.{u + 1})) ∧
          ∀ y, (c y).2 = (Quotient.mk _ (Sum.inl PUnit.unit) : OpenCone PEmpty.{u + 1}) := by
  let U : TopologicalSpace.Opens (ULift.{u} Bool) := ⟨{b}, isOpen_discrete _⟩
  have hU : ∀ y ∈ U, y = b := fun _ h => h
  have hb : b ∈ U := Set.mem_singleton b
  let E : U ≃ₜ (Fin 0 → ℝ) :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨b, hb⟩
      left_inv := fun y => Subtype.ext (hU y.1 y.2).symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  obtain ⟨c, hc₀, hc⟩ := exists_homeomorph_openCone_pempty E
  exact ⟨U, hb, c, fun y hy => by rw [hU y hy]; exact hV, hc₀ _ (Subsingleton.elim _ _), hc⟩

private theorem isFilteredStratification_bool :
    IsFilteredStratification 1 (ULift.{u} Bool) fun _ => 0 := by
  rw [IsFilteredStratification]
  simp
  refine ⟨inferInstance, inferInstance,
    fun p => nonempty_chartedSpace fun hp => ⟨fun x => hp x.2.symm⟩, ?_, ?_⟩
  all_goals
    intro V hV
    obtain ⟨U, hb, c, hUV, hc₀, hc⟩ := exists_pointChart hV
    refine ⟨U, hUV, ?_⟩
    unfold IsBasicNbhd
    refine ⟨hb, PEmpty.{u + 1}, inferInstance, inferInstance, fun z => z.elim, c,
      ⟨rfl, isFilteredStratification_pempty⟩, fun y => ?_, hc₀⟩
    rw [hc] <;> rfl

/-- A box is a basic neighbourhood of each of its points on the marked hyperplane, and of all of its
points if it does not meet the hyperplane. -/
private theorem isStratifiedBasicNbhd_hyperplaneStrata {k : ℕ}
    {V : TopologicalSpace.Opens (ULift.{u} (Fin (k + 1) → ℝ))} {a b : Fin (k + 1) → ℝ}
    (hV : ∀ y, y ∈ V ↔ ∀ i, y.down i ∈ Set.Ioo (a i) (b i))
    {x : ULift.{u} (Fin (k + 1) → ℝ)} (hx : x ∈ V)
    (h : x.down 0 = 0 ∨ ∀ y ∈ V, y.down 0 ≠ 0) :
    IsStratifiedBasicNbhd (k + 2) (hyperplaneStrata k) V x := by
  choose e he using fun i => exists_homeomorph_Ioo ((hV x).1 hx i)
  let E : V ≃ₜ (Fin (k + 1) → ℝ) :=
    { toFun := fun y i => e i ⟨y.1.down i, (hV _).1 y.2 i⟩
      invFun := fun z => ⟨⟨fun i => ((e i).symm (z i)).1⟩, (hV _).2 fun i => ((e i).symm (z i)).2⟩
      left_inv := fun y => Subtype.ext (ULift.down_injective (funext fun i =>
        congrArg Subtype.val ((e i).symm_apply_apply ⟨y.1.down i, (hV _).1 y.2 i⟩)))
      right_inv := fun z => funext fun i => (e i).apply_symm_apply (z i)
      continuous_toFun := continuous_pi fun i => (e i).continuous.comp
        (((continuous_apply i).comp
          (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)
      continuous_invFun := (continuous_uliftUp.comp (continuous_pi fun i =>
        continuous_subtype_val.comp
          ((e i).symm.continuous.comp (continuous_apply i)))).subtype_mk _ }
  have hE : E ⟨x, hx⟩ = 0 := funext he
  rcases h with h | h
  · have hs : hyperplaneStrata k x = k := if_pos h
    have hE₀ : ∀ y : V, y.1.down 0 = 0 ↔ E y 0 = 0 := fun y =>
      ⟨fun hy => (congrArg (e 0) (Subtype.ext (hy.trans h.symm))).trans (he 0), fun hy =>
        (congrArg Subtype.val ((e 0).injective (hy.trans (he 0).symm))).trans h⟩
    obtain ⟨κ, hκ₀, hκ⟩ := exists_homeomorph_openCone.{u}
    obtain ⟨c, hc₀, hc⟩ : ∃ c : V ≃ₜ (Fin k → ℝ) × OpenCone (ULift.{u} Bool),
        c ⟨x, hx⟩ = (0, κ 0) ∧ ∀ y, (c y).2 = κ (E y 0) := by
      refine ⟨{ toFun := fun y => (fun i => E y i.succ, κ (E y 0))
                invFun := fun z => E.symm (Fin.cons (κ.symm z.2) z.1 : Fin (k + 1) → ℝ)
                left_inv := fun y => ?_
                right_inv := fun z => ?_
                continuous_toFun := ?_
                continuous_invFun := ?_ }, ?_, fun _ => rfl⟩
      · refine E.injective ((E.apply_symm_apply _).trans (funext fun i => ?_))
        refine Fin.cases ?_ (fun _ => ?_) i
        · exact κ.symm_apply_apply _
        · rfl
      · refine Prod.ext (funext fun i => ?_) ?_
        · change E (E.symm (Fin.cons (κ.symm z.2) z.1 : Fin (k + 1) → ℝ)) i.succ = z.1 i
          rw [E.apply_symm_apply]
          rfl
        · change κ (E (E.symm (Fin.cons (κ.symm z.2) z.1 : Fin (k + 1) → ℝ)) 0) = z.2
          rw [E.apply_symm_apply]
          exact κ.apply_symm_apply z.2
      · have h₁ : Continuous fun (y : V) (i : Fin k) => E y i.succ :=
          continuous_pi fun i => (continuous_apply i.succ).comp E.continuous
        exact h₁.prodMk
          (κ.continuous.comp ((continuous_apply (0 : Fin (k + 1))).comp E.continuous))
      · refine E.symm.continuous.comp (continuous_pi fun i => ?_)
        refine Fin.cases ?_ (fun j => ?_) i
        · exact κ.symm.continuous.comp continuous_snd
        · exact (continuous_apply j).comp continuous_fst
      · exact Prod.ext (funext fun i => congrFun hE i.succ) (congrArg κ (congrFun hE 0))
    have h₀ := map_zero (EuclideanSpace.equiv (Fin k) ℝ).symm
    obtain ⟨c, hc₀, hc⟩ : ∃ c' : V ≃ₜ EuclideanSpace ℝ (Fin k) × OpenCone (ULift.{u} Bool),
        c' ⟨x, hx⟩ = (0, κ 0) ∧ ∀ y, (c' y).2 = κ (E y 0) :=
      ⟨c.trans ((EuclideanSpace.equiv (Fin k) ℝ).symm.toHomeomorph.prodCongr (Homeomorph.refl _)),
        Prod.ext ((congrArg (EuclideanSpace.equiv (Fin k) ℝ).symm
          (congrArg Prod.fst hc₀)).trans h₀) (congrArg Prod.snd hc₀ :), hc⟩
    unfold IsStratifiedBasicNbhd
    try unfold IsBasicNbhd
    rw [hs]
    refine ⟨hx, ULift.{u} Bool, inferInstance, inferInstance, fun _ => 0, c, ?_, fun y => ?_, ?_⟩
    · beta_reduce
      rw [show k + 2 - (k + 1) = 1 by omega]
      first
        | exact isFilteredStratification_bool
        | exact ⟨by omega, isFilteredStratification_bool⟩
    · by_cases hy : y.1.down 0 = 0
      · rw [hc, (hE₀ y).1 hy, hκ₀]
        exact if_pos hy
      · obtain ⟨r, l, hr, h'⟩ := hκ _ (mt (hE₀ y).2 hy)
        rw [hc, h']
        exact (if_neg hy).trans (if_neg hr).symm
    · exact hc₀.trans (Prod.ext rfl hκ₀)
  · have hs : hyperplaneStrata k x = k + 1 := if_neg (h x hx)
    obtain ⟨c, hc₀, hc⟩ := exists_homeomorph_openCone_pempty E
    unfold IsStratifiedBasicNbhd
    try unfold IsBasicNbhd
    rw [hs]
    refine ⟨hx, PEmpty.{u + 1}, inferInstance, inferInstance, fun z => z.elim, c, ?_,
      fun y => ?_, hc₀ _ hE⟩
    · beta_reduce
      rw [show k + 2 - (k + 1 + 1) = 0 by omega]
      first
        | exact isFilteredStratification_pempty
        | exact ⟨by omega, isFilteredStratification_pempty⟩
    · rw [hc]
      exact if_neg (h y.1 y.2)

/-- Two boxes, one in the other, that lie in the same way to the marked hyperplane are basic
neighbourhoods of a common point. -/
private theorem exists_isStratifiedBasicNbhd_hyperplaneStrata {k : ℕ}
    {V W : TopologicalSpace.Opens (ULift.{u} (Fin (k + 1) → ℝ))} {a b a' b' : Fin (k + 1) → ℝ}
    (hV : ∀ y, y ∈ V ↔ ∀ i, y.down i ∈ Set.Ioo (a i) (b i))
    (hW : ∀ y, y ∈ W ↔ ∀ i, y.down i ∈ Set.Ioo (a' i) (b' i)) (hVW : V ≤ W)
    (hab : ∀ i, a i < b i) (h : (a 0 < 0 ∧ 0 < b 0) ∨ 0 ≤ a' 0 ∨ b' 0 ≤ 0) :
    ∃ x, IsStratifiedBasicNbhd (k + 2) (hyperplaneStrata k) V x ∧
      IsStratifiedBasicNbhd (k + 2) (hyperplaneStrata k) W x := by
  have hm : ∀ i, (a i + b i) / 2 ∈ Set.Ioo (a i) (b i) := fun i =>
    ⟨by linarith [hab i], by linarith [hab i]⟩
  rcases h with h | h
  · have hx : (⟨Function.update (fun i => (a i + b i) / 2) 0 0⟩ :
        ULift.{u} (Fin (k + 1) → ℝ)) ∈ V := (hV _).2 fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · simpa using h
      · simpa [Function.update_of_ne hi] using hm i
    exact ⟨_, isStratifiedBasicNbhd_hyperplaneStrata hV hx (.inl (by simp)),
      isStratifiedBasicNbhd_hyperplaneStrata hW (hVW hx) (.inl (by simp))⟩
  · have hx : (⟨fun i => (a i + b i) / 2⟩ : ULift.{u} (Fin (k + 1) → ℝ)) ∈ V := (hV _).2 hm
    have h₀ : ∀ y ∈ W, y.down 0 ≠ 0 := fun y hy hy₀ => by
      have h₁ := ((hW y).1 hy 0).1
      have h₂ := ((hW y).1 hy 0).2
      rcases h with h | h <;> linarith
    exact ⟨_, isStratifiedBasicNbhd_hyperplaneStrata hV hx (.inr fun y hy => h₀ y (hVW hy)),
      isStratifiedBasicNbhd_hyperplaneStrata hW (hVW hx) (.inr h₀)⟩

private theorem hyperplane_cases (p q : ℕ) {a b a' b' : ℝ} (h₁ : a < p) (h₂ : (q : ℝ) - 1 < b)
    (h₃ : (p : ℝ) - 1 < a') (h₄ : b' < q) : (a < 0 ∧ 0 < b) ∨ 0 ≤ a' ∨ b' ≤ 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact .inr (.inr (by simpa using h₄.le))
    · have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
      exact .inl ⟨by simpa using h₁, by linarith⟩
  · have hp' : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
    exact .inr (.inl (by linarith))

/-- A constructible factorization algebra inverts the maps of grids that enlarge the boxes. -/
theorem ArrowGrid.isInvertibleEdge_toFam {k : ℕ} {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin (k + 1) → ℝ))) ⟶ C.total}
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (hyperplaneStrata k) C F)
    {g g' : ArrowGrid k} (f : g ⟶ g') (hf : Grid.Enlarges f) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ (Grid.toFam.map f)))) := by
  obtain ⟨⟨X, U⟩, hU⟩ := g
  obtain ⟨⟨Y, U'⟩, hU'⟩ := g'
  obtain ⟨h, hf⟩ := hf
  obtain rfl : Y = X := h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 Y := hf
  have key : ∀ {V W : TopologicalSpace.Opens (ULift.{u} (Fin (k + 1) → ℝ))} (hVW : V ≤ W),
      (V ≤ W → ∃ x, IsStratifiedBasicNbhd (k + 2) (hyperplaneStrata k) V x ∧
        IsStratifiedBasicNbhd (k + 2) (hyperplaneStrata k) W x) →
      IsInvertibleEdge (Edge.mk' (F.app _
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hVW))))) := fun hVW h => by
    obtain ⟨x, hx, hx'⟩ := h hVW
    exact hF.2.2.2.2 x x _ _ hVW rfl hx hx'
  refine isInvertibleEdge_app_of_members hF.2.1 _ (Equiv.refl _)
    (fun a => congrFun ((DeltaN.cut (k + 1)).map_id (op Y.left)) a) fun a => ?_
  refine key _ fun hVW => ?_
  clear key hF hfU
  refine exists_isStratifiedBasicNbhd_hyperplaneStrata (a := ?a) (b := ?b) (a' := ?a') (b' := ?b')
    ?hV ?hW hVW ?hab ?h
  case hV =>
    intro y
    dsimp only [Grid.toFam]
    exact Iff.rfl
  case hW =>
    intro y
    dsimp only [Grid.toFam]
    exact Iff.rfl
  case hab => exact fun i => (hU.1 i _).2.2.2.2
  case h =>
    exact hyperplane_cases _ _ (hU.1 0 _).2.1 (hU.1 0 _).2.2.1 (hU'.1 0 _).1 (hU'.1 0 _).2.2.2.1

variable {k : ℕ} {V V' C : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}
  {p : C ⟶ NDelta.{u} (k + 1)} {t : C ⟶ V'}

/-- **Constructible factorization algebras are pointed bimodules**: a factorization algebra on
Euclidean space that is constructible for a marked hyperplane has, on the grids of boxes, the values
of a bimodule in the pointed objects. -/
theorem IsPointedObjects.exists_isDeltaAlg_of_isConstructible (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) (ht : IsCutPullback q' p t)
    {F : nerve (OpenFam (ULift.{u} (Fin (k + 1) → ℝ))) ⟶ V}
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (hyperplaneStrata k) ⟨V, q, hq⟩ F) :
    ∃ M : NDelta.over.{u} (chainIndex 1 (k + 1)) ⟶ C, IsDeltaAlg (NDelta.overProj _) p M ∧
      AreNaturallyEquivalentOver q (arrowShapes k ≫ (M ≫ t) ≫ U)
        (arrowOpens k ≫ F) := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  obtain ⟨F', hF', e, -⟩ := h.exists_isOperadMap_lift hq hF.2.1
  obtain ⟨M, hM, hE⟩ := Grid.exists_isDeltaAlg (arrowLower_lt_arrowUpper k) (monotone_arrowLower k)
    (monotone_arrowUpper k) h.1.isCoCartesianFibration ht hF' fun g g' f hf => by
      refine h.isInvertibleEdge_of_app hq ?_
      have h₃ := (ArrowGrid.isInvertibleEdge_toFam hF f hf).nonempty_invStruct
      rwa [← e] at h₃
  refine ⟨M, hM, ?_⟩
  simpa only [Category.assoc, e, arrowShapes, arrowOpens] using
    hE.comp_of_comm (q := q) U (𝟙 _) (h.2.1.1.trans (Category.comp_id _).symm)

end InfinityCat

namespace HigherCat

variable {m k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + 1 + 1 + m)}

/-- The 1-morphism `f` of the pointed Morita category `B` of `S` *is the factorization algebra* `F`
on Euclidean space, with the marked hyperplane on which the first coordinate is zero, if `f` is
given by a bimodule `M` in the pointed objects of `S` that has, once its pointing is forgotten, the
same values as `F` on all grids of boxes, naturally in the grid. -/
def PointedPresentation.IsMorphism (P : PointedPresentation S (k + 1) B)
    (F : nerve (OpenFam (ULift.{u} (Fin (k + 1) → ℝ))) ⟶ P.values.total)
    (f : ((B.obj (1 : ℕ)).obj (op (chainIndex 1 (k + 1 + 1 + m)))) _⦋0⦌) : Prop :=
  ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + 1 + 1 + m))
    (ι : Y ⟶ rowsAmbient P.pointedRows (k + 1))
    (i : Y ⋙ underlyingSegal (k + 1 + 1 + m) ⟶ B),
    IsAlgRowsEmbedding P.pointedProj ι ∧ (∀ j, IsCompletion (i.app j)) ∧
      ∃ M : NDelta.over.{u} (chainIndex 1 (k + 1)) ⟶ P.pointedRows.obj (op (zeroIndex m)),
        IsCellOf (K := chainIndex 1 (k + 1 + 1 + m)) ι i M f ∧
          AreNaturallyEquivalentOver P.values.proj
            (arrowShapes k ≫ M ≫ P.forget.app (op (zeroIndex m))) (arrowOpens k ≫ F)

/-- Every factorization algebra on Euclidean space that is constructible for the marked hyperplane
is a 1-morphism of the pointed Morita category. -/
theorem PointedPresentation.exists_isMorphism (P : PointedPresentation S (k + 1) B)
    {F : nerve (OpenFam (ULift.{u} (Fin (k + 1) → ℝ))) ⟶ P.values.total}
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (hyperplaneStrata k) P.values F) :
    ∃ f, P.IsMorphism F f := by
  have h := P.isPointedMoritaRows
  have ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) _ _ :=
    IsPullback.of_hasPullback (C := SSet.{u}) (Z := NFin.{u}) _ (NDelta.cut (k + 1))
  obtain ⟨M, hM, hE⟩ := (h.1 _).exists_isDeltaAlg_of_isConstructible
    P.values.isSymmetricMonoidal ht hF
  obtain ⟨X, hX, hXM⟩ := exists_isComposite_of_le_one (h.1 _).1 h.2.1 ht
    (fun i => by unfold chainIndex; split_ifs <;> simp) hM
  obtain ⟨h₁, h₂, Q, i, ⟨ι, hι⟩, hi⟩ := h
  have hE' : ∀ N : NDelta.over.{u} (chainIndex 1 (k + 1)) ⟶ P.pointedRows.obj (op (zeroIndex m)),
      N = M ≫ pullback.fst _ _ → AreNaturallyEquivalentOver P.values.proj
        (arrowShapes k ≫ N ≫ P.forget.app (op (zeroIndex m))) (arrowOpens k ≫ F) := by
    rintro _ rfl
    exact hE
  have hz : ∀ {a b : SimplexCategory}, b = ⦋0⦌ → ∀ s t : a ⟶ b, s = t := by
    rintro a _ rfl s t
    exact SimplexCategory.isTerminalZero.hom_ext s t
  -- Only the first entry of `chainIndex 1 (k + 1)` is not `⦋0⦌`, so `Globular` identifies no maps.
  have hq : ∀ p : Globular.{u} (chainIndex 1 (k + 1)),
      Function.Injective fun f => (Quotient.mk _ f : type_of% p.2) := by
    intro p f g h
    have hr := Quotient.exact h
    conv at hr => whnf
    refine funext fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · rcases hr with rfl | ⟨d, hd, -⟩
      · rfl
      · exact hd 0 (Fin.zero_le d)
    · exact hz (b := chainIndex 1 (k + 1) j.succ)
        (by unfold chainIndex; exact if_neg (by simp)) _ _
  obtain ⟨G, hG⟩ : ∃ G, toGlobular.{u} (chainIndex 1 (k + 1)) ⋙ G = 𝟭 _ :=
    ⟨{  obj := fun p => op (Over.mk (Quotient.lift (fun f => f)
          (fun _ _ h => hq p (Quotient.sound h)) p.2))
        map := fun {p q} φ => (Over.homMk φ.1.unop (by
          have hq' := hq q
          obtain ⟨_, ⟨_⟩⟩ := p
          obtain ⟨_, ⟨_⟩⟩ := q
          exact hq' φ.2)).op
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }, rfl⟩
  obtain ⟨X', rfl⟩ : ∃ X' : nerve (Globular.{u} (chainIndex 1 (k + 1))) ⟶
      (deltaPower (P.pointedProj.app (op (zeroIndex m))) (k + 1) (1 : ℕ) : SSet.{u}),
      X = nerveMap (toGlobular _) ≫ X' := by
    have e : nerveMap (toGlobular.{u} (chainIndex 1 (k + 1))) ≫ nerveMap G = 𝟙 _ :=
      (congrArg nerveMap hG :)
    exact ⟨nerveMap G ≫ X, ((Category.assoc (nerveMap (toGlobular.{u} (chainIndex 1 (k + 1))))
      (nerveMap G) X).symm.trans ((congrArg (· ≫ X) e).trans (Category.id_comp X))).symm⟩
  obtain ⟨f, hf⟩ := exists_isCellOf (K := chainIndex 1 (k + 1 + 1 + m)) (X := X') hι i
    (fun j hj => by unfold chainIndex; exact if_neg (by omega)) hX
  exact ⟨f, Q, ι, i, hι, hi, _, hf, hE' _ hXM⟩

/-- **For `n ≥ 1` the factorization algebras on `ℝⁿ` that are constructible for a hyperplane are
1-morphisms of the pointed Morita category of `S`.** -/
theorem IsPointedMoritaGamma.exists_isMorphism (h : IsPointedMoritaGamma S (k + 1) B) :
    ∃ P : PointedPresentation S (k + 1) B, ∀ F, IsConstructibleFactorizationAlgebra (k + 2)
      (hyperplaneStrata k) P.values F → ∃ f, P.IsMorphism F f := by
  obtain ⟨P⟩ : Nonempty (PointedPresentation S (k + 1) B) := by
    obtain ⟨R, R', π, π', U, h₁, h₂⟩ := h
    obtain ⟨-, -, Q, i, ⟨ι, hι⟩, hi⟩ := id h₂
    exact ⟨{  rows := R
              pointedRows := R'
              proj := π
              pointedProj := π'
              forget := U
              algebras := Q
              embedding := ι
              completion := i
              isRowPresentation := h₁
              isPointedMoritaRows := h₂
              isAlgRowsEmbedding := hι
              isCompletion := hi }⟩
  exact ⟨P, fun _ => P.exists_isMorphism⟩

end HigherCat
