/-
Integral classes of a listed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListedPresentation
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedKernel
import Canon.Lemmas.Topology.CircleClass

/-!
# Integral classes of a listed complex

An integral cocycle on the pairs of labels of the members gives a map to the circle that is affine
on every member; a loop in a sublist winds as often as the cocycle sums to along a walk of the
sublist.  Every homomorphism of the group to the integers is the winding of such a map, a cocycle
that sums to zero along the closed walks of a sublist has a potential there, and cocycles outside a
subspace of cochains may be taken bounded, vanishing on a sublist.

## Main results

* `LowDimensionalTopology.Tower.exists_cocycle_of_hom`: every class comes from a cocycle.
* `LowDimensionalTopology.Tower.exists_affine_circleMap`: the map of a cocycle.
* `LowDimensionalTopology.Tower.exists_walk_winding`: loops of a sublist wind as walks sum.
* `LowDimensionalTopology.Tower.exists_bounded_cocycle_vanishing`: Cramer's bound.
-/

open Set Real
open scoped unitInterval
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (wordGroup walkVal relatorSet labelPoint faceSet mem_faceSet
  mem_tetrahedraSpace)
open LowDimensionalTopology.ListedGroup
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)} {z : ℕ → ℕ → ℤ} {a b : ℕ}

/-- An integral cocycle on the pairs of labels of the members. -/
def IsListCocycle (c : ℕ × List (List ℕ)) (z : ℕ → ℕ → ℤ) : Prop :=
  ∀ m ∈ c.2, ∀ x ∈ m, ∀ y ∈ m, ∀ w ∈ m, x ≤ c.1 → y ≤ c.1 → w ≤ c.1 →
    z x y + z y w = z x w

theorem IsListCocycle.self_eq_zero (hz : IsListCocycle c z) (ha : SameMember c a a) :
    z a a = 0 := by
  obtain ⟨h, -, m, hm, ham, -⟩ := ha
  have := hz m hm a ham a ham a ham h h h
  omega

/-- The values of a cocycle on the numbered pairs. -/
def pairValue (z : ℕ → ℕ → ℤ) (k : ℕ) : Multiplicative ℤ :=
  Multiplicative.ofAdd (z k.unpair.1 k.unpair.2)

theorem lift_pairValue_relator (hz : IsListCocycle c z) :
    ∀ r ∈ relatorSet (faceWords c), FreeGroup.lift (pairValue z) r = 1 := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  obtain ⟨m, hm, x, hx, y, hy, e, he, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hw
  rw [faceWord, FreeGroup.lift_mk]
  have := hz m hm x hx y hy e he h1 h2 h3
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
    mul_one, pairValue, Nat.unpair_pair]
  refine Multiplicative.toAdd.injective ?_
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one]
  omega

/-- The class of a cocycle on the group of the face words. -/
def cocycleHom (hz : IsListCocycle c z) : wordGroup (faceWords c) →* Multiplicative ℤ :=
  PresentedGroup.toGroup (lift_pairValue_relator hz)

theorem cocycleHom_stepVal (hz : IsListCocycle c z) (x y : ℕ) :
    cocycleHom hz (stepVal c x y) = Multiplicative.ofAdd (z x y) :=
  (PresentedGroup.toGroup.of (lift_pairValue_relator hz)).trans (by simp [pairValue])

/-- The sum of a cochain along a list of labels. -/
def cocycleWalkSum {A : Type*} [AddGroup A] (z : ℕ → ℕ → A) : List ℕ → A
  | x :: y :: r => z x y + cocycleWalkSum z (y :: r)
  | _ => 0

theorem cocycleHom_walkVal (hz : IsListCocycle c z) :
    ∀ l : List ℕ, cocycleHom hz (walkVal (stepVal c) l) = Multiplicative.ofAdd (cocycleWalkSum z l)
  | [] => by simp [walkVal, cocycleWalkSum]
  | [x] => by simp [walkVal, cocycleWalkSum]
  | x :: y :: r => by
    simp only [walkVal, cocycleWalkSum, map_mul, cocycleHom_stepVal, cocycleHom_walkVal hz (y :: r),
      ofAdd_add]

theorem walkSum_linear (p q : ℤ) (z₁ z₂ : ℕ → ℕ → ℤ) :
    ∀ l : List ℕ, cocycleWalkSum (fun x y => p * z₁ x y + q * z₂ x y) l =
      p * cocycleWalkSum z₁ l + q * cocycleWalkSum z₂ l
  | [] => by simp [cocycleWalkSum]
  | [x] => by simp [cocycleWalkSum]
  | x :: y :: r => by
    simp only [cocycleWalkSum, walkSum_linear p q z₁ z₂ (y :: r)]
    ring

/-- A walk sum is at most the length times the bound of the cochain. -/
theorem natAbs_walkSum_le {M : ℕ} (hM : ∀ x y, (z x y).natAbs ≤ M) :
    ∀ l : List ℕ, (cocycleWalkSum z l).natAbs ≤ l.length * M
  | [] => by simp [cocycleWalkSum]
  | [x] => by simp [cocycleWalkSum]
  | x :: y :: r => by
    simp only [cocycleWalkSum, List.length_cons]
    refine (Int.natAbs_add_le _ _).trans ?_
    have := natAbs_walkSum_le hM (y :: r)
    have := hM x y
    rw [List.length_cons] at *
    linarith [add_mul (r.length + 1) 1 M]

/-- A cochain that is a difference on the pairs of a list sums to the difference of the ends. -/
theorem walkSum_eq_sub {A : Type*} [AddCommGroup A] {y : ℕ → ℕ → A} {f : ℕ → A}
    (hf : ∀ u v, SameMember c u v → y u v = f v - f u) {l : List ℕ} (hl : isWalk c a b l) :
    cocycleWalkSum y l = f b - f a := by
  induction hl using walk_induction with
  | base hb => simp [cocycleWalkSum]
  | step u x r _ hux _ ih =>
    rw [cocycleWalkSum, ih, hf u x hux]
    abel

/-- **A potential**: a cocycle that sums to zero along the closed walks of a sublist is a
difference there. -/
theorem exists_potential {L : List (List ℕ)} (hsub : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    (hz : IsListCocycle c z) (h : ∀ u l, isWalk (c.1, L) u u l → cocycleWalkSum z l = 0) :
    ∃ f : ℕ → ℤ, ∀ u v, SameMember (c.1, L) u v → z u v = f v - f u := by
  classical
  have hzL : IsListCocycle (c.1, L) z := fun m hm x hx y hy w hw h1 h2 h3 => by
    obtain ⟨M, hM, hsub⟩ := hsub m hm
    exact hz M hM x (hsub hx) y (hsub hy) w (hsub hw) h1 h2 h3
  let base : ℕ → ℕ := fun v =>
    if hv : ∃ u, ∃ l, isWalk (c.1, L) u v l then Nat.find hv else v
  have hcongr : ∀ {u v}, SameMember (c.1, L) u v → base u = base v := fun {u v} huv => by
    have hu : ∃ w, ∃ l, isWalk (c.1, L) w u l :=
      ⟨u, [u], isWalk_singleton.2 ⟨rfl, rfl, huv.left⟩⟩
    have hv : ∃ w, ∃ l, isWalk (c.1, L) w v l :=
      ⟨v, [v], isWalk_singleton.2 ⟨rfl, rfl, huv.right⟩⟩
    simp only [base, dif_pos hu, dif_pos hv]
    refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ ?_)
    · obtain ⟨l, hl⟩ := Nat.find_spec hv
      exact ⟨_, (isWalk_concat hl huv.symm).1⟩
    · obtain ⟨l, hl⟩ := Nat.find_spec hu
      exact ⟨_, (isWalk_concat hl huv).1⟩
  have hwalk : ∀ v, SameMember (c.1, L) v v → ∃ l, isWalk (c.1, L) (base v) v l := fun v hv => by
    have he : ∃ w, ∃ l, isWalk (c.1, L) w v l := ⟨v, [v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩
    simp only [base, dif_pos he]
    exact Nat.find_spec he
  choose w hw using hwalk
  refine ⟨fun v => if hv : SameMember (c.1, L) v v then cocycleWalkSum z (w v hv) else 0,
    fun u v huv => ?_⟩
  simp only [dif_pos huv.left, dif_pos huv.right]
  have hu := hw u huv.left
  have hv := hw v huv.right
  rw [← hcongr huv] at hv
  obtain ⟨h1, v1⟩ := isWalk_concat hu huv
  obtain ⟨h2, v2⟩ := isWalk_reverse hv
  obtain ⟨h3, v3⟩ := isWalk_append h1 h2
  have h0 : cocycleHom hzL (walkVal (stepVal (c.1, L)) _) = _ := congrArg (cocycleHom hzL) v3
  rw [cocycleHom_walkVal hzL, h _ _ h3, map_mul, v1, v2, map_mul, map_inv,
    cocycleHom_walkVal hzL, cocycleHom_walkVal hzL, cocycleHom_stepVal] at h0
  have := congrArg Multiplicative.toAdd h0
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at this
  omega

/-! ### The map to the circle -/

/-- A map to the circle that is affine on every member with the turns of a cochain. -/
def IsCocycleMap (c : ℕ × List (List ℕ)) (z : ℕ → ℕ → ℤ) (G : C(tetrahedraSpace c, Circle)) :
    Prop :=
  ∀ m ∈ c.2, ∀ o : Fin (c.1 + 1), (o : ℕ) ∈ m → ∀ x : tetrahedraSpace c,
    (∀ i : Fin (c.1 + 1), (i : ℕ) ∉ m → x.1 i = 0) →
    G x = Circle.exp (2 * π * ∑ v : Fin (c.1 + 1), x.1 v * z o v)

/-- **The map of a cocycle.** -/
theorem exists_affine_circleMap (hz : IsListCocycle c z) :
    ∃ G : C(tetrahedraSpace c, Circle), IsCocycleMap c z G := by
  classical
  let G : tetrahedraSpace c → Circle := fun x =>
    if h : ∃ o, x.1 o ≠ 0 then
      Circle.exp (2 * π * ∑ v : Fin (c.1 + 1), x.1 v * z h.choose v) else 1
  have hG : ∀ m ∈ c.2, ∀ o : Fin (c.1 + 1), (o : ℕ) ∈ m → ∀ x : tetrahedraSpace c,
      (∀ i : Fin (c.1 + 1), (i : ℕ) ∉ m → x.1 i = 0) →
      G x = Circle.exp (2 * π * ∑ v : Fin (c.1 + 1), x.1 v * z o v) := by
    intro m hm o ho x hx
    obtain ⟨m', -, hs, -⟩ := mem_tetrahedraSpace.1 x.2
    have h : ∃ o, x.1 o ≠ 0 := by
      by_contra! h
      simpa [h] using hs.2
    have hc : (h.choose : ℕ) ∈ m := by_contra fun hn => h.choose_spec (hx _ hn)
    have hsum : ∑ v : Fin (c.1 + 1), x.1 v * (z h.choose v : ℝ) =
        ∑ v : Fin (c.1 + 1), x.1 v * (z o v : ℝ) + z h.choose o := by
      conv_rhs => rw [show (z h.choose o : ℝ) = ∑ v : Fin (c.1 + 1), x.1 v * z h.choose o by
        rw [← Finset.sum_mul, hs.2, one_mul], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : (v : ℕ) ∈ m
      · rw [← hz m hm _ hc _ ho _ hv (Nat.lt_succ_iff.1 h.choose.isLt) (Nat.lt_succ_iff.1 o.isLt)
          (Nat.lt_succ_iff.1 v.isLt)]
        push_cast
        ring
      · simp [hx v hv]
    simp only [G, dif_pos h, hsum, mul_add, Circle.exp_add]
    rw [mul_comm (2 * π) ((z h.choose o : ℤ) : ℝ), Circle.exp_int_mul_two_pi, mul_one]
  refine ⟨⟨G, ?_⟩, hG⟩
  let F : {m // m ∈ c.2} → Set (tetrahedraSpace c) := fun m =>
    {x | ∀ i : Fin (c.1 + 1), (i : ℕ) ∉ m.1 → x.1 i = 0}
  have hcov : ⋃ m, F m = univ := eq_univ_of_forall fun x => by
    obtain ⟨m, hm, -, h0⟩ := mem_tetrahedraSpace.1 x.2
    exact mem_iUnion.2 ⟨⟨m, hm⟩, h0⟩
  have hcl : ∀ m, IsClosed (F m) := fun m => by
    rw [show F m = ⋂ (i : Fin (c.1 + 1)) (_ : (i : ℕ) ∉ m.1), {x | x.1 i = 0} by
      ext x; simp [F]]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  refine (locallyFinite_of_finite F).continuous hcov hcl fun m x hx => ?_
  obtain ⟨-, -, hs, -⟩ := mem_tetrahedraSpace.1 x.2
  obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m.1 := by
    by_contra! h
    simpa [fun i => hx i (h i)] using hs.2
  have hlin : Continuous fun x : tetrahedraSpace c =>
      2 * π * ∑ v : Fin (c.1 + 1), x.1 v * (z o v : ℝ) :=
    continuous_const.mul (continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).mul continuous_const)
  exact ((Circle.exp.continuous.comp hlin).continuousOn.congr
    fun y hy => hG m.1 m.2 o ho y hy) x hx

/-- The turn of a map to the circle along paths, read in the reals. -/
theorem exists_turnTransport {X : Type*} [TopologicalSpace X] (G : C(X, Circle)) :
    ∃ τ : PathTransport X (Multiplicative ℝ), ∀ {x y : X} (γ : Path x y) (Γ : C(I, ℝ)),
      (∀ t, Circle.exp (Γ t) = G (γ t)) → τ.toFun γ = Multiplicative.ofAdd (Γ 1 - Γ 0) := by
  have hcov : IsCoveringMap Circle.exp := Circle.isCoveringMap_exp
  have h0 : ∀ {x y : X} (γ : Path x y),
      ((γ.map G.continuous).toContinuousMap : C(I, Circle)) 0 =
        Circle.exp (Complex.arg (G x)) := fun γ => by simp [Circle.exp_arg]
  let L : ∀ {x y : X} (γ : Path x y), C(I, ℝ) := fun γ => hcov.liftPath _ _ (h0 γ)
  have hL : ∀ {x y : X} (γ : Path x y) t, Circle.exp (L γ t) = G (γ t) := fun γ t =>
    congrFun (hcov.liftPath_lifts _ _ (h0 γ)) t
  have huniq : ∀ {x y : X} (γ : Path x y) (Γ : C(I, ℝ)), (∀ t, Circle.exp (Γ t) = G (γ t)) →
      L γ 1 - L γ 0 = Γ 1 - Γ 0 := fun γ Γ hΓ => by
    have hconn : IsPreconnected (univ : Set I) := isPreconnected_univ
    have heq := hcov.eqOn_of_comp_eqOn hconn (L γ).continuous.continuousOn
      (g₂ := fun t => Γ t + (L γ 0 - Γ 0)) (by fun_prop) (fun t _ => by
        have h1 : Circle.exp (L γ 0 - Γ 0) = 1 := by rw [Circle.exp_sub, hL, hΓ, div_self']
        simp [Circle.exp_add, h1, hL, hΓ]) (mem_univ 0) (by ring) (mem_univ 1)
    simp only at heq
    linarith
  refine ⟨{
    toFun := fun γ => Multiplicative.ofAdd (L γ 1 - L γ 0)
    map_trans := fun {x y w} γ γ' => ?_
    map_homotopic := fun {x y γ γ'} h => ?_ }, fun γ Γ hΓ =>
      congrArg Multiplicative.ofAdd (huniq γ Γ hΓ)⟩
  · let p : Path (L γ 0) (L γ 1) := ⟨L γ, rfl, rfl⟩
    let q : Path (L γ 1) (L γ' 1 + (L γ 1 - L γ' 0)) :=
      ⟨⟨fun t => L γ' t + (L γ 1 - L γ' 0), by fun_prop⟩, by simp, rfl⟩
    have hq : ∀ t, Circle.exp (q t) = G (γ' t) := fun t => by
      show Circle.exp (L γ' t + (L γ 1 - L γ' 0)) = _
      rw [Circle.exp_add, Circle.exp_sub, hL, hL, hL, γ.target, γ'.source, div_self', mul_one]
    have h := huniq (γ.trans γ') (p.trans q).toContinuousMap fun t => by
      show Circle.exp ((p.trans q) t) = G ((γ.trans γ') t)
      simp only [Path.trans_apply]
      split_ifs
      · exact hL γ _
      · exact hq _
    rw [h, ← ofAdd_add]
    refine congrArg _ ?_
    show (p.trans q) 1 - (p.trans q) 0 = _
    simp
    ring
  · have h01 : L γ 0 = L γ' 0 :=
      (hcov.liftPath_zero _ _ (h0 γ)).trans (hcov.liftPath_zero _ _ (h0 γ')).symm
    rw [h01, show L γ 1 = L γ' 1 from
      hcov.liftPath_apply_one_eq_of_homotopicRel (h.map G) _ _ _]

/-- **Loops of a sublist wind as walks sum**: one walk gives the winding of all affine maps. -/
theorem exists_walk_winding {L : List (List ℕ)} (hsub : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    (ha : SameMember (c.1, L) a a) (γ : Path (labelVertex ha) (labelVertex ha)) :
    ∃ l, isWalk (c.1, L) a a l ∧ (labelTransport (c.1, L)).toFun γ =
      walkVal (stepVal (c.1, L)) l ∧ ∀ (z : ℕ → ℕ → ℤ) (G : C(tetrahedraSpace c, Circle)),
      IsListCocycle c z → IsCocycleMap c z G → Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        (G.comp ⟨inclusion (tetrahedraSpace_subset (c := c) (L := L) hsub),
          continuous_inclusion _⟩) (labelVertex ha)
          (fromPath (qmk γ))) = Multiplicative.ofAdd (cocycleWalkSum z l) := by
  obtain ⟨l, hl, hlv⟩ := exists_walk_of_path γ
  obtain ⟨δ, hδ⟩ := exists_walkPath hl
  have hδv : (labelTransport (c.1, L)).toFun δ = walkVal (stepVal (c.1, L)) l :=
    hδ _ _ fun _ _ h => labelTransport_stepPath h
  have hγδ : γ.Homotopic δ := homotopic_iff_labelTransport.2 (hlv.trans hδv.symm)
  refine ⟨l, hl, hlv, fun z G hz hG => ?_⟩
  set i : C(tetrahedraSpace (c.1, L), tetrahedraSpace c) :=
    ⟨inclusion (tetrahedraSpace_subset (c := c) (L := L) hsub), continuous_inclusion _⟩
  obtain ⟨τ, hτ⟩ := exists_turnTransport (G.comp i)
  let turn : ℕ → ℕ → Multiplicative ℝ := fun x y => Multiplicative.ofAdd (2 * π * z x y)
  have hstep : ∀ x y (h : SameMember (c.1, L) x y), τ.toFun (stepPath h) = turn x y := by
    intro x y h
    obtain ⟨hx, hy, m, hm, hxm, hym⟩ := h
    obtain ⟨M, hM, hmM⟩ := hsub m hm
    have hlp : ∀ w, w ≤ c.1 → ∀ u : Fin (c.1 + 1), (u : ℕ) ∉ M → w ∈ M →
        labelPoint c.1 w u = 0 := fun w _ u hu hw => by
      simp [labelPoint, show (u : ℕ) ≠ w from fun e => hu (e ▸ hw)]
    rw [hτ _ ⟨fun t => 2 * π * ∑ v : Fin (c.1 + 1),
        ((1 - (t : ℝ)) * labelPoint c.1 x v + (t : ℝ) * labelPoint c.1 y v) * z x v,
      by fun_prop⟩ fun t => ?_]
    · refine congrArg Multiplicative.ofAdd ?_
      simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, sub_self, sub_zero, zero_mul,
        one_mul, zero_add, add_zero]
      rw [Finset.sum_eq_single ⟨y, Nat.lt_succ_of_le hy⟩
          (fun v _ hv => by simp [labelPoint, show (v : ℕ) ≠ y from fun e => hv (Fin.ext e)])
          (by simp),
        Finset.sum_eq_single ⟨x, Nat.lt_succ_of_le hx⟩
          (fun v _ hv => by simp [labelPoint, show (v : ℕ) ≠ x from fun e => hv (Fin.ext e)])
          (by simp)]
      simp [labelPoint, hz.self_eq_zero ⟨hx, hx, M, hM, hmM hxm, hmM hxm⟩]
    · show Circle.exp _ = G (i (stepPath _ t))
      rw [hG M hM ⟨x, Nat.lt_succ_of_le hx⟩ (hmM hxm) _ fun u hu => ?_]
      · rfl
      · show (1 - (t : ℝ)) * labelPoint c.1 x u + (t : ℝ) * labelPoint c.1 y u = 0
        rw [hlp x hx u hu (hmM hxm), hlp y hy u hu (hmM hym)]
        simp
  have hsum : ∀ l' : List ℕ,
      walkVal turn l' = Multiplicative.ofAdd (2 * π * ((cocycleWalkSum z l' : ℤ) : ℝ)) :=
      fun l' => by
    induction l' with
    | nil => simp [walkVal, cocycleWalkSum]
    | cons x t ih =>
      cases t with
      | nil => simp [walkVal, cocycleWalkSum]
      | cons y r =>
        rw [walkVal, ih, cocycleWalkSum, Int.cast_add, mul_add, ofAdd_add]
  obtain ⟨Γ, hΓ⟩ := Circle.exists_lift_exp (δ.map (G.comp i).continuous)
  have he := (hτ δ Γ fun t => (hΓ t)).symm.trans ((hδ τ turn hstep).trans (hsum l))
  have hd := congrArg Multiplicative.toAdd he
  simp only [toAdd_ofAdd] at hd
  rw [show (qmk γ : Path.Homotopic.Quotient _ _) = qmk δ from Quotient.sound hγδ]
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff (δ.map (G.comp i).continuous) Γ hΓ _).2
    (by linarith)

/-- **Every class comes from a cocycle.** -/
theorem exists_cocycle_of_hom (ha : SameMember c a a)
    (ψ : FundamentalGroup (tetrahedraSpace c) (labelVertex ha) →* Multiplicative ℤ) :
    ∃ z, IsListCocycle c z ∧ ∀ G : C(tetrahedraSpace c, Circle), IsCocycleMap c z G →
      ∀ p, Circle.fundamentalGroupEquiv _ (FundamentalGroup.map G _ p) = ψ p := by
  obtain ⟨r, hr⟩ := exists_loopValue_retraction ha
  -- the value of a loop is that of the inverse class
  let z : ℕ → ℕ → ℤ := fun x y => -(ψ (r (stepVal c x y))).toAdd
  have hz : IsListCocycle c z := fun m hm x hx y hy w hw h1 h2 h3 => by
    simp only [z, ← stepVal_mul hm hx hy hw h1 h2 h3, map_mul, toAdd_mul, neg_add]
  refine ⟨z, hz, fun G hG p => ?_⟩
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨l, -, hlv, hlG⟩ := exists_walk_winding (c := c) (L := c.2)
    (fun m hm => ⟨m, hm, List.Subset.refl m⟩) ha γ
  have hψ : cocycleHom hz = (ψ.comp r)⁻¹ := by
    refine PresentedGroup.ext fun k => ?_
    rw [show (PresentedGroup.of k : wordGroup (faceWords c)) = stepVal c k.unpair.1 k.unpair.2 by
      rw [stepVal, Nat.pair_unpair], cocycleHom_stepVal]
    simp [z]
  have h := DFunLike.congr_fun hψ (walkVal (stepVal c) l)
  rw [cocycleHom_walkVal hz, MonoidHom.inv_apply, MonoidHom.comp_apply] at h
  refine (hlG z G hz hG).trans (h.trans ?_)
  rw [← map_inv, ← map_inv]
  refine (congrArg (fun q => ψ (r q)) ?_).trans (congrArg ψ (hr (fromPath (qmk γ))))
  rw [loopValue_mk, ← hlv]

/-- **A bounded cocycle outside a subspace, zero on a sublist.** -/
theorem exists_bounded_cocycle_vanishing (L : List (List ℕ))
    (U : Submodule ℚ (ℕ → ℕ → ℚ)) (hU : ∀ y y' : ℕ → ℕ → ℚ, y ∈ U →
      (∀ u v, u ≤ c.1 → v ≤ c.1 → y u v = y' u v) → y' ∈ U)
    (h : ∃ z, IsListCocycle c z ∧ (∀ u v, SameMember (c.1, L) u v → z u v = 0) ∧
      (fun u v => (z u v : ℚ)) ∉ U) :
    ∃ z, IsListCocycle c z ∧ (∀ u v, SameMember (c.1, L) u v → z u v = 0) ∧
      (fun u v => (z u v : ℚ)) ∉ U ∧
      ∀ u v, (z u v).natAbs ≤ cramerBound ((c.1 + 1) * (c.1 + 1)) 3 := by
  classical
  set n := c.1
  set q := (Fintype.equivFinOfCardEq (α := Fin (n + 1) × Fin (n + 1))
    (n := (n + 1) * (n + 1)) (by simp)).symm
  let E : (Fin ((n + 1) * (n + 1)) → ℚ) →ₗ[ℚ] (ℕ → ℕ → ℚ) :=
    { toFun := fun w u v =>
        if huv : u < n + 1 ∧ v < n + 1 then w (q.symm (⟨u, huv.1⟩, ⟨v, huv.2⟩)) else 0
      map_add' := fun w w' => by funext u v; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r w => by
        funext u v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let fill : (Fin ((n + 1) * (n + 1)) → ℤ) → ℕ → ℕ → ℤ := fun w u v =>
    if huv : u < n + 1 ∧ v < n + 1 then w (q.symm (⟨u, huv.1⟩, ⟨v, huv.2⟩)) else 0
  have hfill : ∀ w, E (fun k => (w k : ℚ)) = fun u v => (fill w u v : ℚ) := fun w => by
    funext u v
    simp only [E, fill, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  -- the equations: the triangles and the pairs of the sublist
  let δ : Fin (n + 1) × Fin (n + 1) → Fin ((n + 1) * (n + 1)) → ℤ := fun p k =>
    if k = q.symm p then 1 else 0
  let A : (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (n + 1)) →
      Fin ((n + 1) * (n + 1)) → ℤ := fun r k => match r with
    | .inl (x, y, w) => if ∃ m ∈ c.2, (x : ℕ) ∈ m ∧ (y : ℕ) ∈ m ∧ (w : ℕ) ∈ m
        then δ (x, y) k + δ (y, w) k - δ (x, w) k else 0
    | .inr (u, v) => if SameMember (n, L) u v then δ (u, v) k else 0
  have hA : ∀ r k, |A r k| ≤ (3 : ℕ) := fun r k => by
    rcases r with ⟨x, y, w⟩ | ⟨u, v⟩ <;> simp only [A, δ] <;> split_ifs <;> norm_num
  have hAl : ∀ (y : Fin ((n + 1) * (n + 1)) → ℚ) (x v w : Fin (n + 1)),
      (∃ m ∈ c.2, (x : ℕ) ∈ m ∧ (v : ℕ) ∈ m ∧ (w : ℕ) ∈ m) →
      ∑ k, (A (.inl (x, v, w)) k : ℚ) * y k =
        y (q.symm (x, v)) + y (q.symm (v, w)) - y (q.symm (x, w)) := fun y x v w hm => by
    simp only [A, if_pos hm, δ]
    simp [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul]
  have hAr : ∀ (y : Fin ((n + 1) * (n + 1)) → ℚ) (u v : Fin (n + 1)), SameMember (n, L) u v →
      ∑ k, (A (.inr (u, v)) k : ℚ) * y k = y (q.symm (u, v)) := fun y u v hm => by
    simp only [A, if_pos hm, δ]
    simp [ite_mul]
  obtain ⟨z, hz, hzL, hzU⟩ := h
  let z' : Fin ((n + 1) * (n + 1)) → ℚ := fun k => (z (q k).1 (q k).2 : ℚ)
  have hz' : ∀ r, ∑ k, (A r k : ℚ) * z' k = 0 := fun r => by
    rcases r with ⟨x, y, e⟩ | ⟨u, v⟩
    · by_cases hm : ∃ m ∈ c.2, (x : ℕ) ∈ m ∧ (y : ℕ) ∈ m ∧ (e : ℕ) ∈ m
      · rw [hAl _ _ _ _ hm]
        obtain ⟨m, hm, hx, hy, he⟩ := hm
        simp only [z', Equiv.apply_symm_apply, ← hz m hm x hx y hy e he
          (Nat.lt_succ_iff.1 x.isLt) (Nat.lt_succ_iff.1 y.isLt) (Nat.lt_succ_iff.1 e.isLt)]
        push_cast
        ring
      · simp [A, hm]
    · by_cases hm : SameMember (n, L) u v
      · rw [hAr _ _ _ hm]
        simp [z', hzL _ _ hm]
      · simp [A, hm]
  obtain ⟨w, hw, hwU, hwb⟩ := exists_bounded_solution A hA (U.comap E) ⟨z', hz', fun hmem =>
    hzU (hU _ _ hmem fun u v hu hv => by
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, z',
        dif_pos (show u < n + 1 ∧ v < n + 1 by omega), Equiv.apply_symm_apply])⟩
  refine ⟨fill w, fun m hm x hx y hy e he h1 h2 h3 => ?_, fun u v huv => ?_, fun hmem => hwU ?_,
    fun u v => ?_⟩
  · have h0 := congrArg (Int.cast : ℤ → ℚ)
      (hw (.inl (⟨x, by omega⟩, ⟨y, by omega⟩, ⟨e, by omega⟩)))
    push_cast at h0
    rw [hAl _ _ _ _ ⟨m, hm, hx, hy, he⟩] at h0
    simp only [fill, dif_pos (show x < n + 1 ∧ y < n + 1 by omega),
      dif_pos (show y < n + 1 ∧ e < n + 1 by omega),
      dif_pos (show x < n + 1 ∧ e < n + 1 by omega)]
    have h0' := sub_eq_zero.1 h0
    exact_mod_cast h0'
  · have hlt : u < n + 1 ∧ v < n + 1 := ⟨Nat.lt_succ_of_le huv.1, Nat.lt_succ_of_le huv.2.1⟩
    have h0 := congrArg (Int.cast : ℤ → ℚ) (hw (.inr (⟨u, hlt.1⟩, ⟨v, hlt.2⟩)))
    push_cast at h0
    rw [hAr _ _ _ huv] at h0
    simp only [fill, dif_pos hlt]
    exact_mod_cast h0
  · rw [Submodule.mem_comap, hfill]
    exact hmem
  · simp only [fill]
    split_ifs
    · have := hwb (q.symm (⟨u, by omega⟩, ⟨v, by omega⟩))
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · simp

end LowDimensionalTopology.Tower
