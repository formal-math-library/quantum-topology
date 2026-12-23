/-
The first homology of the exterior of a bottom-top tangle in a homology cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.SingularHomology.ComplementPeripheralSpan
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.HomologyOfPoint

/-!
# The meridians are a basis

In a homology cube the punctured tubes carry the first homology of the complement of the cores,
by the Mayer–Vietoris sequence of this complement and of the open tubes, and the complement
retracts onto the exterior; each punctured tube has the homology of the circle around it.  So the
first homology of the exterior of a bottom-top tangle is free on the meridians and the tangle has
exactly one linking matrix.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.meridians_independent`
* `FiniteTypeFoundations.BottomTopTangle.exists_sum_meridians`
* `FiniteTypeFoundations.BottomTopTangle.existsUnique_isLinkingMatrix`
-/

open Set Topology TopManifold Metric AlgebraicTopology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- A loop with its base point written otherwise has the same class. -/
theorem loopClassInt_cast {X : Type} [TopologicalSpace X] {x y : X} (γ : Path x x) (h : y = x) :
    loopClassInt (γ.cast h h) = loopClassInt γ := by
  subst h
  rfl

/-- Every class of the circle is a multiple of that of the loop which runs once. -/
theorem exists_eq_zsmul_circleLoop (x : firstHomology Circle) :
    ∃ k : ℤ, x = k • loopClassInt (Circle.loop 0 1) := by
  refine ⟨Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x, ?_⟩
  rw [← loopClassInt_circleLoop]
  apply (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).injective
  erw [Hurewicz.circleHomologyOneEquiv_loop]
  simp

namespace BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f)

/-- The circle of disc modulus `1` around the final point of a component. -/
def endMap (a : ArcIndex g f) : C(Circle, T.exterior) where
  toFun z := ⟨T.tube a (TubeDomain.of 1 z (by rw [Circle.norm_coe]; norm_num)),
    T.tube_mem_exterior a _ (Circle.norm_coe _).ge⟩
  continuous_toFun := ((T.tube a).continuous.comp
    (Continuous.prodMk continuous_const (Continuous.subtype_mk continuous_subtype_val _))).subtype_mk _

theorem tube_exp_congr (a : ArcIndex g f) {θ θ' : ℝ} (h : θ = θ') :
    T.tube a (TubeDomain.of 1 (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num)) =
      T.tube a (TubeDomain.of 1 (Circle.exp θ') (by rw [Circle.norm_coe]; norm_num)) := by
  subst h
  rfl

theorem endMap_base (a : ArcIndex g f) : T.endFront a true = T.endMap a (Circle.exp 0) := by
  rw [← (T.endCircle a).source]
  refine Subtype.ext ?_
  exact T.tube_exp_congr a (by simp)

/-- The class of the meridian is that of the circle around the final point. -/
theorem exteriorClass_meridian_eq (a : ArcIndex g f) :
    T.exteriorClass (T.meridian a) =
      firstHomologyMap (T.endMap a) (loopClassInt (Circle.loop 0 1)) := by
  refine (loopClassInt_conj _ _).trans ?_
  rw [firstHomologyMap_loopClassInt, ← loopClassInt_cast _ (T.endMap_base a)]
  congr 1
  refine Path.ext (funext fun t => Subtype.ext ?_)
  exact T.tube_exp_congr a (θ := 2 * Real.pi * t)
    (θ' := 0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi)) (by simp; ring)

/-- The core of a component. -/
def core (a : ArcIndex g f) : Set T.carrier :=
  T.tube a '' {p | (p.2 : ℂ) = 0}

/-- The open cylinder of radius `2` around a component. -/
def marginSet (a : ArcIndex g f) : Set T.carrier :=
  range (T.tube a ∘ margin)

/-- The complement of all cores. -/
def coreCompl : Set T.carrier :=
  (⋃ a, T.core a)ᶜ

theorem isClosed_core (a : ArcIndex g f) : IsClosed (T.core a) :=
  ((isClosed_eq (by fun_prop) continuous_const).isCompact.image (T.tube a).continuous).isClosed

theorem isOpenEmbedding_margin (a : ArcIndex g f) : IsOpenEmbedding (T.tube a ∘ margin) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap ((T.tube a).continuous.comp continuous_margin)
    (fun p q e => by
      obtain ⟨-, h⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a, margin p))
        (a₂ := (a, margin q)) e)
      exact Prod.ext (congrArg Prod.fst h :)
        (Subtype.ext (congrArg (fun r : TubeDomain => (r.2 : ℂ)) h :)))
    (T.isOpenMap_margin a)

theorem core_subset_marginSet (a : ArcIndex g f) : T.core a ⊆ T.marginSet a := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(p.1, ⟨p.2, ?_⟩), rfl⟩
  rw [mem_ball_zero_iff, show (p.2 : ℂ) = 0 from hp, norm_zero]
  norm_num

theorem pairwise_disjoint_marginSet : Pairwise (Function.onFun Disjoint T.marginSet) := by
  intro a b hab
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact hab (Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a, margin p))
    (a₂ := (b, margin q)) hq.symm)).1

/-- A point of a cylinder lies on a core only as a point of its own core. -/
theorem tube_mem_core {a b : ArcIndex g f} {p : TubeDomain} (h : T.tube a p ∈ T.core b) :
    a = b ∧ (p.2 : ℂ) = 0 := by
  obtain ⟨q, hq, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (b, q)) (a₂ := (a, p)) e)
  exact ⟨rfl, hq⟩

theorem marginSet_sdiff_core_subset (a : ArcIndex g f) :
    T.marginSet a \ T.core a ⊆ T.coreCompl := by
  rintro _ ⟨⟨p, rfl⟩, hp⟩ h
  obtain ⟨b, hb⟩ := mem_iUnion.1 h
  obtain ⟨rfl, h0⟩ := T.tube_mem_core hb
  exact hp ⟨_, h0, rfl⟩

theorem exterior_subset_coreCompl : T.exterior ⊆ T.coreCompl := by
  intro x hx h
  obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 h
  have hlt : ‖(p.2 : ℂ)‖ < 1 := by
    rw [show (p.2 : ℂ) = 0 from hp, norm_zero]
    exact one_pos
  exact hx (mem_iUnion.2 ⟨a, p, hlt, rfl⟩)

/-- The circle around the final point, in the punctured cylinder. -/
def puncturedCircle (a : ArcIndex g f) : C(Circle, ↥(T.marginSet a \ T.core a)) where
  toFun z := ⟨(T.endMap a z).1,
    ⟨((1 : I), ⟨z, by rw [mem_ball_zero_iff, Circle.norm_coe]; norm_num⟩), rfl⟩,
    fun h => Circle.coe_ne_zero z (T.tube_mem_core h).2⟩
  continuous_toFun := (continuous_subtype_val.comp (T.endMap a).continuous).subtype_mk _

/-- The parameters of a point of a punctured cylinder. -/
def puncturedParam (a : ArcIndex g f) : C(↥(T.marginSet a \ T.core a), I × ball (0 : ℂ) 2) :=
  ⟨fun y => (T.isOpenEmbedding_margin a).isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩,
    (T.isOpenEmbedding_margin a).isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩

theorem tube_puncturedParam (a : ArcIndex g f) (y : ↥(T.marginSet a \ T.core a)) :
    T.tube a (margin (T.puncturedParam a y)) = y.1 :=
  congrArg Subtype.val ((T.isOpenEmbedding_margin a).isEmbedding.toHomeomorph.apply_symm_apply _)

theorem puncturedParam_ne_zero (a : ArcIndex g f) (y : ↥(T.marginSet a \ T.core a)) :
    ((T.puncturedParam a y).2 : ℂ) ≠ 0 :=
  fun h => y.2.2 ⟨_, h, T.tube_puncturedParam a y⟩

/-- The angle in a punctured cylinder. -/
def puncturedAngle (a : ArcIndex g f) : C(↥(T.marginSet a \ T.core a), Circle) :=
  ⟨fun y => ⟨((T.puncturedParam a y).2 : ℂ) / ‖((T.puncturedParam a y).2 : ℂ)‖, by
      simp [Submonoid.unitSphere, T.puncturedParam_ne_zero a y]⟩, by
    have h : Continuous fun y => ((T.puncturedParam a y).2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp (T.puncturedParam a).continuous)
    exact (h.div (Complex.continuous_ofReal.comp h.norm)
      fun y => by simp [T.puncturedParam_ne_zero a y]).subtype_mk _⟩

theorem puncturedAngle_comp (a : ArcIndex g f) :
    (T.puncturedAngle a).comp (T.puncturedCircle a) = ContinuousMap.id Circle := by
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  have h : T.puncturedParam a (T.puncturedCircle a z) =
      ((1 : I), ⟨z, by rw [mem_ball_zero_iff, Circle.norm_coe]; norm_num⟩) :=
    (T.isOpenEmbedding_margin a).injective (T.tube_puncturedParam a _)
  show ((T.puncturedParam a (T.puncturedCircle a z)).2 : ℂ) /
    (‖((T.puncturedParam a (T.puncturedCircle a z)).2 : ℂ)‖ : ℂ) = z
  rw [h]
  simp [Circle.norm_coe]

/-- A punctured cylinder deforms into the circle around the final point. -/
theorem puncturedCircle_comp_homotopic (a : ArcIndex g f) :
    ((T.puncturedCircle a).comp (T.puncturedAngle a)).Homotopic (ContinuousMap.id _) := by
  set P := T.puncturedParam a
  have hP := T.puncturedParam_ne_zero a
  let w : ↥(T.marginSet a \ T.core a) → ℂ := fun y => ((P y).2 : ℂ)
  have hw : Continuous w := continuous_subtype_val.comp (continuous_snd.comp P.continuous)
  -- the modulus and the parameter along the component move linearly
  let c : I × ↥(T.marginSet a \ T.core a) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * ‖w q.2‖⁻¹ + (q.1 : ℝ)
  have hc : Continuous c :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((hw.norm.comp continuous_snd).inv₀ fun q => norm_ne_zero_iff.2 (hP q.2))).add
      (continuous_subtype_val.comp continuous_fst))
  have hcpos : ∀ q, 0 < c q := fun q => by
    have := inv_pos.2 (norm_pos_iff.2 (hP q.2))
    rcases q.1.2.2.lt_or_eq with ht | ht
    · simp only [c, w]
      nlinarith [q.1.2.1]
    · simp only [c, w]
      rw [ht]
      linarith
  have hlt : ∀ q, ‖(c q : ℂ) * w q.2‖ < 2 := fun q => by
    have h2 : ‖w q.2‖ < 2 := mem_ball_zero_iff.1 (P q.2).2.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos q)]
    have e : c q * ‖w q.2‖ = (1 - (q.1 : ℝ)) + q.1 * ‖w q.2‖ := by
      simp only [c]
      rw [add_mul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hP q.2)), mul_one]
    rw [e]
    rcases q.1.2.2.lt_or_eq with ht | ht
    · nlinarith [q.1.2.1, q.1.2.2]
    · rw [ht]; linarith
  let s : I × ↥(T.marginSet a \ T.core a) → I := fun q =>
    ⟨(1 - (q.1 : ℝ)) + q.1 * ((P q.2).1 : ℝ), by
      constructor <;> nlinarith [q.1.2.1, q.1.2.2, (P q.2).1.2.1, (P q.2).1.2.2]⟩
  have hs : Continuous s := Continuous.subtype_mk ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp (P.continuous.comp continuous_snd))))) _
  let Q : C(I × ↥(T.marginSet a \ T.core a), I × ball (0 : ℂ) 2) :=
    ⟨fun q => (s q, ⟨(c q : ℂ) * w q.2, mem_ball_zero_iff.2 (hlt q)⟩),
      hs.prodMk (((Complex.continuous_ofReal.comp hc).mul (hw.comp continuous_snd)).subtype_mk _)⟩
  have hQ : ∀ q, T.tube a (margin (Q q)) ∈ T.marginSet a \ T.core a := fun q =>
    ⟨⟨Q q, rfl⟩, fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (hcpos q).ne') (hP q.2)
      (T.tube_mem_core h).2⟩
  refine ⟨⟨⟨fun q => ⟨T.tube a (margin (Q q)), hQ q⟩,
    (((T.tube a).continuous.comp (continuous_margin.comp Q.continuous))).subtype_mk _⟩,
      fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩⟩
  · show T.tube a (margin (Q (0, y))) = (T.endMap a (T.puncturedAngle a y)).1
    refine congrArg (T.tube a) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simp [Q, s, margin, TubeDomain.of]
    · simp [Q, c, w, margin, TubeDomain.of, puncturedAngle, div_eq_inv_mul, P]
      rfl
  · show T.tube a (margin (Q (1, y))) = y.1
    rw [show Q (1, y) = P y from Prod.ext (Subtype.ext (by simp [Q, s]))
      (Subtype.ext (by simp [Q, c, w]))]
    exact T.tube_puncturedParam a y

/-- The inclusion of the exterior in the complement of one core. -/
def toCoreCompl (b : ArcIndex g f) : C(T.exterior, ↥(T.core b)ᶜ) :=
  ⟨fun x => ⟨x.1, fun hx => T.exterior_subset_coreCompl x.2 (mem_iUnion.2 ⟨b, hx⟩)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The coefficient of a meridian is detected in the complement of the core of its component,
when the cobordism has no second homology. -/
theorem eq_zero_of_map_toCoreCompl
    (hB : Subsingleton (singularHomology ℤ 2 T.carrier)) (n : ArcIndex g f → ℤ) (b : ArcIndex g f)
    (h : firstHomologyMap (T.toCoreCompl b) (∑ a, n a • T.exteriorClass (T.meridian a)) = 0) :
    n b = 0 := by
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  let one := loopClassInt (Circle.loop 0 1)
  let K := T.core b
  let V := T.marginSet b
  let ι : C(T.exterior, ↥Kᶜ) := T.toCoreCompl b
  -- the other meridians bound discs off the core
  have hother : ∀ a, a ≠ b → firstHomologyMap (ι.comp (T.endMap a)) one = 0 := fun a hab => by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    let d : C(closedBall (0 : ℂ) 1, ↥Kᶜ) :=
      ⟨fun w => ⟨T.tube a (TubeDomain.of 1 w (by linarith [mem_closedBall_zero_iff.1 w.2])),
        fun hx => hab (T.tube_mem_core hx).1⟩,
        ((T.tube a).continuous.comp (Continuous.prodMk continuous_const
          (Continuous.subtype_mk continuous_subtype_val _))).subtype_mk _⟩
    have hz : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]
    let c : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => ⟨z, hz z⟩, continuous_subtype_val.subtype_mk hz⟩
    rw [show ι.comp (T.endMap a) = d.comp c from rfl, firstHomologyMap_loopClassInt]
    exact loopClassInt_eq_zero_of_simplyConnected d _ rfl ((Circle.loop 0 1).map c.continuous)
      fun _ => rfl
  have hn : firstHomologyMap (ι.comp (T.endMap b)) (n b • one) = 0 := by
    have h' := h
    rw [map_sum] at h'
    rw [← h', Finset.sum_eq_single b]
    · rw [exteriorClass_meridian_eq, map_zsmul, map_zsmul]
      exact congrArg _ (integralH1.map_comp_apply ι (T.endMap b) one)
    · intro a _ hab
      rw [exteriorClass_meridian_eq, map_zsmul]
      erw [← integralH1.map_comp_apply ι (T.endMap a) one]
      erw [hother a hab]
      exact zsmul_zero _
    · exact fun hb => absurd (Finset.mem_univ b) hb
  have hsq : IsCoverSquare (V \ K) Kᶜ V univ :=
    ⟨(T.isClosed_core b).isOpen_compl, (T.isOpenEmbedding_margin b).isOpen_range,
      by rw [inter_comm]; rfl,
      eq_univ_of_forall fun y => (em (y ∈ K)).elim
        (fun hy => Or.inr (T.core_subset_marginSet b hy)) Or.inl⟩
  let z : subspaceHomology M (V \ K) 1 := integralH1.map (T.puncturedCircle b) (n b • one)
  have hA : subspaceHomologyIncl M hsq.subset_left 1 z = 0 :=
    (integralH1.map_comp_apply (restrictPair (ContinuousMap.id T.carrier) hsq.subset_left)
      (T.puncturedCircle b) (n b • one)).symm.trans hn
  have hBz : subspaceHomologyIncl M hsq.subset_right 1 z = 0 := by
    have : ContractibleSpace (ball (0 : ℂ) 2) :=
      (convex_ball 0 2).contractibleSpace ⟨0, by simp⟩
    let d : C(ball (0 : ℂ) 2, ↥V) :=
      ⟨fun w => ⟨T.tube b (margin (1, w)), _, rfl⟩,
        ((T.tube b).continuous.comp (continuous_margin.comp (by fun_prop))).subtype_mk _⟩
    have hz : ∀ z : Circle, (z : ℂ) ∈ ball (0 : ℂ) 2 := fun z => by
      rw [mem_ball_zero_iff, Circle.norm_coe]; norm_num
    let c : C(Circle, ball (0 : ℂ) 2) :=
      ⟨fun z => ⟨z, hz z⟩, continuous_subtype_val.subtype_mk hz⟩
    refine (integralH1.map_comp_apply (restrictPair (ContinuousMap.id T.carrier) hsq.subset_right)
      (T.puncturedCircle b) (n b • one)).symm.trans ?_
    show firstHomologyMap (d.comp c) (n b • one) = 0
    rw [map_zsmul, firstHomologyMap_loopClassInt]
    erw [loopClassInt_eq_zero_of_simplyConnected d _ rfl ((Circle.loop 0 1).map c.continuous)
      fun _ => rfl]
    exact zsmul_zero _
  obtain ⟨y, hy⟩ := (hsq.exists_bd_eq_iff M 1 z).2 ⟨hA, hBz⟩
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M).obj
      (TopCat.of T.carrier)) := hB
  have : Subsingleton (subspaceHomology M (univ : Set T.carrier) 2) :=
    (univHomologyEquiv M 2).toEquiv.subsingleton
  rw [Subsingleton.elim y 0, map_zero] at hy
  suffices n b • one = 0 by
    simpa using mul_eq_zero_of_smul_loopClassInt_eq_zero (ContinuousMap.id Circle) (Circle.loop 0 1)
      rfl (fun _ => rfl) this
  have h1 := integralH1.map_comp_apply (T.puncturedAngle b) (T.puncturedCircle b) (n b • one)
  rw [T.puncturedAngle_comp b, integralH1.map_id] at h1
  exact h1.trans ((congrArg (integralH1.map (T.puncturedAngle b)) hy.symm).trans (map_zero _))

/-- **The meridians are independent** when the cobordism has no second homology. -/
theorem meridians_independent
    (hB : Subsingleton (singularHomology ℤ 2 T.carrier)) (n : ArcIndex g f → ℤ)
    (h : ∑ a, n a • T.exteriorClass (T.meridian a) = 0) (b : ArcIndex g f) : n b = 0 :=
  T.eq_zero_of_map_toCoreCompl hB n b (by rw [h, map_zero])

/-- Pushing a disc coordinate out to modulus at least `1`. -/
def pushOut (w : ℂ) : ℂ :=
  ((max 1 ‖w‖ / ‖w‖ : ℝ) : ℂ) * w

theorem norm_pushOut {w : ℂ} (hw : w ≠ 0) : ‖pushOut w‖ = max 1 ‖w‖ := by
  rw [pushOut, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_max_of_le_left zero_le_one) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

theorem norm_pushOut_le {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖pushOut w‖ ≤ 2 := by
  by_cases h : w = 0
  · simp [pushOut, h]
  · rw [norm_pushOut h]
    exact max_le one_le_two hw

theorem pushOut_of_one_le {w : ℂ} (hw : 1 ≤ ‖w‖) : pushOut w = w := by
  rw [pushOut, max_eq_right hw, div_self (by linarith : ‖w‖ ≠ 0), Complex.ofReal_one, one_mul]

/-- **The complement of the cores retracts onto the exterior.** -/
theorem exists_retraction :
    ∃ r : C(T.coreCompl, T.exterior),
      ∀ x : T.exterior, r ⟨x.1, T.exterior_subset_coreCompl x.2⟩ = x := by
  classical
  let S := T.coreCompl
  let e : C(ArcIndex g f × TubeDomain, T.carrier) :=
    ⟨fun p => T.tube p.1 p.2, T.isEmbedding_tube.continuous⟩
  have he : IsClosedEmbedding e := e.continuous.isClosedEmbedding T.isEmbedding_tube.injective
  let push : ArcIndex g f × TubeDomain → T.carrier := fun p =>
    T.tube p.1 (TubeDomain.of p.2.1 (pushOut p.2.2)
      (norm_pushOut_le (mem_closedBall_zero_iff.1 p.2.2.2)))
  let R : T.carrier → T.carrier := Function.extend e push id
  have hRe : ∀ p, R (e p) = push p := he.injective.extend_apply push id
  have hRE : ∀ x ∈ T.exterior, R x = x := fun x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨⟨a, p⟩, rfl⟩ := h
      rw [hRe]
      have hp : 1 ≤ ‖(p.2 : ℂ)‖ := by
        by_contra hlt
        exact hx (mem_iUnion.2 ⟨a, p, not_le.1 hlt, rfl⟩)
      show T.tube a (TubeDomain.of p.1 _ _) = T.tube a p
      refine congrArg (T.tube a) (Prod.ext rfl (Subtype.ext ?_))
      exact pushOut_of_one_le hp
    · exact Function.extend_apply' push id x h
  have hcov : ∀ x, x ∈ range e ∨ x ∈ T.exterior := fun x => by
    by_cases h : x ∈ T.exterior
    · exact Or.inr h
    · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 (not_not.1 h)
      exact Or.inl ⟨(a, p), rfl⟩
  have hne : ∀ p, e p ∈ S → (p.2.2 : ℂ) ≠ 0 := fun p hp h0 =>
    hp (mem_iUnion.2 ⟨p.1, p.2, h0, rfl⟩)
  have hR : ∀ x ∈ S, R x ∈ T.exterior := fun x hx => by
    rcases hcov x with ⟨p, rfl⟩ | h
    · rw [hRe]
      exact T.tube_mem_exterior _ _ ((le_max_left _ _).trans (norm_pushOut (hne p hx)).ge)
    · rwa [hRE x h]
  have hcont : ContinuousOn R (S ∩ range e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let u : ↥(S ∩ range e) → ArcIndex g f × TubeDomain := fun x =>
      he.isEmbedding.toHomeomorph.symm ⟨x.1, x.2.2⟩
    have hu : Continuous u := he.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)
    have heu : ∀ x : ↥(S ∩ range e), e (u x) = x.1 := fun x =>
      congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hw : Continuous fun x => ((u x).2.2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hu))
    have hu0 : ∀ x, ((u x).2.2 : ℂ) ≠ 0 := fun x => hne _ (by rw [heu]; exact x.2.1)
    have hp : Continuous fun x => pushOut ((u x).2.2 : ℂ) :=
      (Complex.continuous_ofReal.comp ((continuous_const.max hw.norm).div hw.norm
        fun x => norm_ne_zero_iff.2 (hu0 x))).mul hw
    have h2 : Continuous fun x => push (u x) :=
      T.isEmbedding_tube.continuous.comp ((continuous_fst.comp hu).prodMk
        ((continuous_fst.comp (continuous_snd.comp hu)).prodMk (hp.subtype_mk _)))
    exact h2.congr fun x => ((congrArg R (heu x).symm).trans (hRe _)).symm
  have hSR : Continuous fun x : S => R x.1 := by
    rw [← continuousOn_univ]
    have hc1 : ContinuousOn (fun x : S => R x.1) (Subtype.val ⁻¹' range e) :=
      hcont.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩
    have hc2 : ContinuousOn (fun x : S => R x.1) (Subtype.val ⁻¹' T.exterior) :=
      continuous_subtype_val.continuousOn.congr fun x hx => hRE x.1 hx
    refine (hc1.union_of_isClosed hc2 (he.isClosed_range.preimage continuous_subtype_val)
      (T.isClosed_exterior.preimage continuous_subtype_val)).mono fun x _ => ?_
    exact hcov x.1
  exact ⟨⟨fun x => ⟨R x.1, hR _ x.2⟩, hSR.subtype_mk _⟩, fun x => Subtype.ext (hRE _ x.2)⟩

/-- **The meridians span** when the cobordism has no first homology. -/
theorem exists_sum_meridians (hB : Subsingleton (singularHomology ℤ 1 T.carrier))
    (x : firstHomology T.exterior) :
    ∃ n : ArcIndex g f → ℤ, x = ∑ a, n a • T.exteriorClass (T.meridian a) := by
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  let one := loopClassInt (Circle.loop 0 1)
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj
      (TopCat.of T.carrier)) := hB
  have key := iSup_range_subspaceHomologyIncl_sdiff_eq_top T.core T.marginSet T.isClosed_core
    (fun a => (T.isOpenEmbedding_margin a).isOpen_range) T.core_subset_marginSet
    T.pairwise_disjoint_marginSet T.marginSet_sdiff_core_subset 1
  obtain ⟨r, hr⟩ := T.exists_retraction
  let i : C(T.exterior, T.coreCompl) :=
    ⟨fun y => ⟨y.1, T.exterior_subset_coreCompl y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hri : r.comp i = ContinuousMap.id _ := ContinuousMap.ext hr
  let W : Submodule ℤ (firstHomology T.exterior) :=
    Submodule.span ℤ (range fun a => T.exteriorClass (T.meridian a))
  have hW : ∀ y : subspaceHomology M T.coreCompl 1, integralH1.map r y ∈ W := by
    intro y
    have hy := key.ge (Submodule.mem_top (x := y))
    induction hy using Submodule.iSup_induction' with
    | mem a y hy =>
      obtain ⟨u, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id
        (T.puncturedCircle_comp_homotopic a) u
      obtain ⟨k, rfl⟩ := exists_eq_zsmul_circleLoop v
      have hre : r.comp (i.comp (T.endMap a)) = T.endMap a := by
        rw [← ContinuousMap.comp_assoc, hri, ContinuousMap.id_comp]
      have e : firstHomologyMap (r.comp (i.comp (T.endMap a))) (k • one) =
          k • T.exteriorClass (T.meridian a) := by
        rw [hre, map_zsmul, exteriorClass_meridian_eq]
      refine Eq.subst (motive := fun z => z ∈ W)
        (((congrArg (integralH1.map r) (integralH1.map_comp_apply
          (restrictPair (ContinuousMap.id T.carrier) (T.marginSet_sdiff_core_subset a))
          (T.puncturedCircle a) (k • one)).symm).trans
          ((integralH1.map_comp_apply r _ (k • one)).symm.trans e)).symm) ?_
      have hmem : T.exteriorClass (T.meridian a) ∈ W :=
        Submodule.subset_span (mem_range_self (f := fun a => T.exteriorClass (T.meridian a)) a)
      exact zsmul_mem hmem k
    | zero => rw [map_zero]; exact W.zero_mem
    | add y y' _ _ hy hy' => rw [map_add]; exact W.add_mem hy hy'
  have hx : x ∈ W := by
    have e : integralH1.map r (integralH1.map i x) = x :=
      (integralH1.map_comp_apply r i x).symm.trans (by rw [hri, integralH1.map_id]; rfl)
    exact Eq.subst (motive := fun z => z ∈ W) e (hW (integralH1.map i x))
  obtain ⟨n, hn⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hx
  exact ⟨n, hn.symm.trans (Finset.sum_congr rfl fun a _ => int_smul_eq_zsmul _ _ _)⟩

/-- In a homology cube the positive degrees of homology vanish. -/
theorem subsingleton_of_isHomologyCube {B : Cobordism 0 0} (h : B.IsHomologyCube) {i : ℕ}
    (hi : i ≠ 0) : Subsingleton (singularHomology ℤ i B.carrier) :=
  have : Subsingleton (singularHomology ℤ i Unit) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ)) hi Unit
  (h i).some.toEquiv.subsingleton

/-- **In a homology cube a bottom-top tangle has exactly one linking matrix.** -/
theorem existsUnique_isLinkingMatrix (h : T.toCobordism.IsHomologyCube) :
    ∃! L, T.IsLinkingMatrix L := by
  choose n hn using fun b => T.exists_sum_meridians (subsingleton_of_isHomologyCube h one_ne_zero)
    (T.exteriorClass (T.longitude b))
  refine ⟨fun a b => n b a, hn, fun L hL => ?_⟩
  ext a b
  have := T.meridians_independent (subsingleton_of_isHomologyCube h two_ne_zero)
    (fun c => L c b - n b c) (by
      rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (L c b) (n b c), Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      exact add_neg_eq_zero.2 ((hL b).symm.trans (hn b))) a
  exact sub_eq_zero.1 this

end BottomTopTangle

end FiniteTypeFoundations
