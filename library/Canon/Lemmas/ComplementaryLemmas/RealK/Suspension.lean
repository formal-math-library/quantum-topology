import Canon.AlgebraicTopology.KTheory.Graded
import Canon.Lemmas.FreeFermion.BallCube
import Canon.Lemmas.KTheory.Collapse
import Canon.Lemmas.Topology.CollapseSuspend

/-!
# Relative K-theory in negative degrees by suspensions

The space `(X × B^q)/(X × S^{q-1} ∪ Y × B^q)` is the `q`-fold reduced suspension of `X/Y`. So the
group `K^{-q}(X, Y)` that is made from balls is the reduced K-theory of this suspension.

## Main results

* `ComplementaryLemmas.RelativeSuspension.exists_homeomorph`: the homeomorphism.
-/

universe u

open CategoryTheory KTheory PointedTopCat Topology unitInterval

noncomputable section

namespace ComplementaryLemmas.RelativeSuspension

/-- The cube `[0, 1]^q` and the ball `B^q`. -/
def cubeBall (q : ℕ) : (Fin q → I) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
  (Homeomorph.piCongrRight fun _ => (iccHomeoI (-1) 1 (by norm_num)).symm).trans
    { toFun := FreeFermion.cubeToBall
      invFun := FreeFermion.ballToCube
      left_inv := FreeFermion.ballToCube_cubeToBall
      right_inv := FreeFermion.cubeToBall_ballToCube }

/-- The boundary of the cube goes to the sphere. -/
theorem norm_cubeBall {q : ℕ} (s : Fin q → I) :
    ‖(cubeBall q s).1‖ = 1 ↔ ∃ i, s i = 0 ∨ s i = 1 := by
  let t (i : Fin q) := (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm (s i)
  have h : FreeFermion.ballToCube (cubeBall q s) = t := FreeFermion.ballToCube_cubeToBall t
  rw [← FreeFermion.exists_abs_ballToCube, h]
  refine exists_congr fun i => ?_
  rw [show ((t i : ℝ)) = 2 * (s i : ℝ) - 1 from by
    simp only [t, iccHomeoI_symm_apply_coe]; ring, ← Subtype.coe_inj, ← Subtype.coe_inj,
    abs_eq zero_le_one]
  refine ⟨fun h => h.symm.imp (fun h => ?_) fun h => ?_, fun h => h.symm.imp (fun h => ?_)
    fun h => ?_⟩ <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h ⊢ <;> linarith

variable (P : PointedTopCat.{u})

/-- The points of `P × [0, 1]^q` that the `q`-fold suspension takes to the base point. -/
def boundary (q : ℕ) : Set (P.right × (Fin q → I)) :=
  {z | z.1 = P.pt ∨ ∃ i, z.2 i = 0 ∨ z.2 i = 1}

/-- The last coordinate of the cube, apart from the others. -/
def splitLast (q : ℕ) : P.right × (Fin (q + 1) → I) ≃ₜ (P.right × (Fin q → I)) × I where
  toFun z := ((z.1, Fin.init z.2), z.2 (Fin.last q))
  invFun w := (w.1.1, Fin.snoc w.1.2 w.2)
  left_inv z := Prod.ext rfl (Fin.snoc_init_self z.2)
  right_inv w := Prod.ext (Prod.ext rfl (Fin.init_snoc (α := fun _ => I) w.2 w.1.2))
    (Fin.snoc_last (α := fun _ => I) w.2 w.1.2)
  continuous_toFun := (continuous_fst.prodMk continuous_snd.finInit).prodMk
    ((continuous_apply _).comp continuous_snd)
  continuous_invFun := (continuous_fst.comp continuous_fst).prodMk
    (Continuous.finSnoc (A := fun _ => I) (continuous_snd.comp continuous_fst) continuous_snd)

/-- The `q`-fold suspension of `P` is `P × [0, 1]^q` with `pt × [0, 1]^q` and the boundary of the
cube collapsed to the base point. -/
theorem isCollapse_suspensionMk (q : ℕ) :
    IsCollapse (boundary P q) (fun z => suspensionMk P q z.1 z.2) ∧
      ∀ z ∈ boundary P q, suspensionMk P q z.1 z.2 = ((iteratedSuspension q).obj P).pt := by
  induction q with
  | zero =>
    refine ⟨⟨(Homeomorph.prodUnique P.right (Fin 0 → I)).isQuotientMap, fun z w => ?_⟩,
      fun z hz => hz.elim id fun ⟨i, _⟩ => i.elim0⟩
    refine ⟨fun h => Or.inl (Prod.ext h (Subsingleton.elim _ _)), fun h => ?_⟩
    rcases h with rfl | ⟨hz | ⟨i, -⟩, hw | ⟨j, -⟩⟩
    · rfl
    · exact hz.trans hw.symm
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  | succ q ih =>
    obtain ⟨hq, hb⟩ := ih
    have hr := isCollapse_suspension_mk ((iteratedSuspension q).obj P)
    let m (z : P.right × (Fin (q + 1) → I)) : ((iteratedSuspension q).obj P).right × I :=
      (suspensionMk P q z.1 (Fin.init z.2), z.2 (Fin.last q))
    have hm (z) : z ∈ boundary P (q + 1) ↔
        SuspensionCollapsed ((iteratedSuspension q).obj P).pt (m z) := by
      refine ⟨?_, fun h => ?_⟩
      · rintro (h | ⟨i, hi⟩)
        · exact Or.inl (hb (z.1, Fin.init z.2) (Or.inl h))
        · induction i using Fin.lastCases with
          | last => exact Or.inr hi
          | cast j => exact Or.inl (hb (z.1, Fin.init z.2) (Or.inr ⟨j, hi⟩))
      · have h' : (z.1, Fin.init z.2) ∈ boundary P q → z ∈ boundary P (q + 1) := fun h =>
          h.imp id fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩
        rcases h with h | h
        · rcases (hq.2 (z.1, Fin.init z.2) (P.pt, Fin.init z.2)).1
            (h.trans (hb _ (Or.inl rfl)).symm) with e | ⟨e, -⟩
          · exact Or.inl (congrArg Prod.fst e)
          · exact h' e
        · exact Or.inr ⟨Fin.last q, h⟩
    refine ⟨⟨hr.1.comp ((isQuotientMap_prodMap_id hq.1 I).comp (splitLast P q).isQuotientMap),
      fun z w => ((hr.2 (m z) (m w)).trans ?_)⟩, fun z hz => ?_⟩
    · refine (or_congr_right (and_congr (hm z).symm (hm w).symm)).trans
        (or_congr_left' fun hn => ⟨fun e => ?_, congrArg m⟩)
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      rcases (hq.2 (z.1, Fin.init z.2) (w.1, Fin.init w.2)).1 e₁ with e₁ | ⟨h, h'⟩
      · exact (splitLast P q).injective (Prod.ext e₁ e₂)
      · exact (hn ⟨h.imp id fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩,
          h'.imp id fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩⟩).elim
    · exact Quot.sound ⟨(hm z).1 hz, Or.inl rfl⟩

/-- **The suspension of a quotient.** The space `(X × B^q)/(X × S^{q-1} ∪ Y × B^q)` is the `q`-fold
reduced suspension of `X/Y`. -/
theorem exists_homeomorph (X : Type) [TopologicalSpace X] (Y : Set X) (q : ℕ) :
    ∃ e : Collapse (X × Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)
        {z | ‖(z.2 : EuclideanSpace ℝ (Fin q))‖ = 1 ∨ z.1 ∈ Y} ≃ₜ
          ((iteratedSuspension q).obj (quotientPair (TopCat.of X) Y)).right,
      e (collapseBase _ _ PUnit.unit) =
          ((iteratedSuspension q).obj (quotientPair (TopCat.of X) Y)).pt ∧
        ∀ x s, e (Quot.mk _ (Sum.inl (x, cubeBall q s))) =
          suspensionMk (quotientPair (TopCat.of X) Y) q (PointedQuotient.mk Y x) s := by
  let P := quotientPair (TopCat.of X) Y
  let S : Set (X × Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    {z | ‖(z.2 : EuclideanSpace ℝ (Fin q))‖ = 1 ∨ z.1 ∈ Y}
  obtain ⟨hq, hb⟩ := isCollapse_suspensionMk P q
  -- the map from the quotient to the suspension
  have hm : Continuous fun z : P.right × (Fin q → I) => suspensionMk P q z.1 z.2 := hq.continuous
  let f : C(X × Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      ((iteratedSuspension q).obj P).right) :=
    ⟨fun z => suspensionMk P q (PointedQuotient.mk Y z.1) ((cubeBall q).symm z.2),
      hm.comp (((PointedQuotient.mk Y).continuous.comp continuous_fst).prodMk
        ((cubeBall q).symm.continuous.comp continuous_snd))⟩
  have hf : ∀ z ∈ S, f z = ((iteratedSuspension q).obj P).pt := by
    rintro z (h | h)
    · refine hb (_, _) (Or.inr ((norm_cubeBall _).1 ?_))
      rwa [Homeomorph.apply_symm_apply]
    · exact hb (_, _) (Or.inl (Quot.sound ⟨h, trivial⟩))
  let F := collapseLift f _ hf
  -- the map from the suspension to the quotient
  let G : C((Fin q → I) × (X ⊕ PUnit.{1}), Collapse _ S) :=
    ⟨fun z => Quot.mk _ (z.2.map (fun x => (x, cubeBall q z.1)) id), continuous_quot_mk.comp
      (((((continuous_snd.prodMk ((cubeBall q).continuous.comp continuous_fst)).sumMap
        continuous_snd).comp Homeomorph.prodSumDistrib.continuous)).congr fun ⟨_, a⟩ => by
          rcases a with x | u <;> rfl)⟩
  have hG (s) (a : X ⊕ PUnit.{1}) (ha : Sum.elim (fun x => x ∈ Y) (fun _ => True) a) :
      G (s, a) = collapsePoint S := by
    rcases a with x | u
    · exact collapseIncl_of_mem (Or.inr ha)
    · rfl
  have hmk : IsCollapse {a : X ⊕ PUnit.{1} | Sum.elim (fun x => x ∈ Y) (fun _ => True) a}
      (Quot.mk (collapseRel X Y)) := ⟨isQuotientMap_quot_mk, collapse_mk_eq_iff⟩
  obtain ⟨g, hg⟩ := hmk.exists_lift_prod G fun s a ha b hb => (hG s a ha).trans (hG s b hb).symm
  let k : C(P.right × (Fin q → I), Collapse _ S) :=
    ⟨fun z => g (z.2, z.1), g.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have hk : ∀ z ∈ boundary P q, k z = collapsePoint S := by
    rintro ⟨p, s⟩ (h | h)
    · exact (congrArg (fun p => k (p, s)) h).trans (hg s (Sum.inr PUnit.unit))
    · induction p using Quot.ind with
      | mk a =>
        refine (hg s a).trans ?_
        rcases a with x | u
        · exact collapseIncl_of_mem (Or.inl ((norm_cubeBall s).2 h))
        · rfl
  obtain ⟨K, hK⟩ := hq.exists_lift k fun z hz w hw => (hk z hz).trans (hk w hw).symm
  have hF (x s) : F (collapseIncl S (x, cubeBall q s)) =
      suspensionMk P q (PointedQuotient.mk Y x) s :=
    congrArg (suspensionMk P q (PointedQuotient.mk Y x)) ((cubeBall q).symm_apply_apply s)
  have hKm (x s) : K (suspensionMk P q (PointedQuotient.mk Y x) s) =
      collapseIncl S (x, cubeBall q s) := (hK (PointedQuotient.mk Y x, s)).trans (hg s (Sum.inl x))
  have hKb : K ((iteratedSuspension q).obj P).pt = collapsePoint S :=
    (congrArg K (hb (P.pt, 0) (Or.inl rfl))).symm.trans ((hK (P.pt, 0)).trans (hk _ (Or.inl rfl)))
  refine ⟨⟨⟨F, K, ?_, ?_⟩, continuous_collapseLift _ hf f.continuous, K.continuous⟩, rfl, hF⟩
  · refine collapse_cases (fun ⟨x, b⟩ => ?_) hKb
    obtain ⟨s, rfl⟩ := (cubeBall q).surjective b
    exact (congrArg K (hF x s)).trans (hKm x s)
  · intro y
    obtain ⟨⟨p, s⟩, rfl⟩ := hq.1.surjective y
    induction p using Quot.ind with
    | mk a =>
      rcases a with x | u
      · exact (congrArg F (hKm x s)).trans (hF x s)
      · exact (congrArg F ((hK (P.pt, s)).trans (hk _ (Or.inl rfl)))).trans
          (hb (P.pt, s) (Or.inl rfl)).symm

end ComplementaryLemmas.RelativeSuspension
