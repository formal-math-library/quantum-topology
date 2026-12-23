/-
The loops whose weights are counted in the union of the copies.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyRims
import Canon.Lemmas.DiscEmbedding.Good.LoopWeight
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Circles

/-!
# The loops of the copies

The circles of the copies of caps and of children and the circles round the small punctures, as
loops in the union of the copies.

## Main definitions

* `DiscEmbedding.CopyRoutes.IsCapRim`, `IsStageRim`: the circles of the copies.
* `DiscEmbedding.CopyRoutes.smallLoops`: the circles round small punctures of one colour.
* `DiscEmbedding.CopyInput.RimInLines`: in each child less part of its collar the circle has
  weight one in the lines along the first curves.

## Main results

* `DiscEmbedding.CopyRoutes.exists_isCapRim`, `exists_isStageRim`.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

theorem collarPoint_eq_mul (y ρ : ℝ) :
    collarPoint y ρ = ((1 - ρ : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * y) : ℂ) := by
  rw [collarPoint, Circle.coe_exp]

theorem continuous_torusPoint (h : Bool) (x : ℝ) : Continuous fun y => torusPoint h y x := by
  cases h
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem mem_nearCurves_torusPoint (h : Bool) {x δ : ℝ} (hx : |x| < δ) (y : ℝ) :
    ∃ l ∈ gaussLattice, torusPoint h y x - l ∈ nearCurves δ :=
  ⟨0, zero_mem _, by cases h <;> simp [torusPoint, nearCurves, hx]⟩

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}

namespace CopyInput

variable (A)

/-- What a child keeps when it is cut at the depth `a` of its collar. -/
def rimDomain (c : A.ι × Bool) (a : ℝ) : Set (A.Ω₁ c) :=
  {ω | ∀ s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), ∀ ρ ∈ Ico 0 A.δ, ω = A.rim c s ρ → a ≤ ρ}

/-- The lines along the first curves at the distance `a` in a child cut at the depth `a`. -/
def lineLoops (c : A.ι × Bool) (a : ℝ) : Set C(Circle, A.rimDomain c a) :=
  {l | ∃ j, ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
    (l (Circle.exp (2 * Real.pi * y)) : A.Ω₁ c) = A.τ c j (torusPoint false y a)}

/-- **The circle of a child lies in the normal closure of its first lines**: in the child cut at
any small depth it has weight one in the lines along the first curves. -/
def RimInLines : Prop :=
  ∀ c, ∀ a ∈ Ioo 0 A.δ, ∀ γ : C(Circle, A.rimDomain c a),
    (∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
      (γ (Circle.exp (2 * Real.pi * y)) : A.Ω₁ c) = A.rim c y a) →
    LoopWeight (A.lineLoops c a) 1 γ

variable {A}

/-- The circles at positive depth close up. -/
theorem rim_neg_half [T2Space E] (c : A.ι × Bool) {a : ℝ} (ha : a ∈ Ioo 0 A.δ) :
    A.rim c (-(1 / 2)) a = A.rim c (1 / 2) a := by
  have hd : squareNorm (diagPoint a) < A.δ := by rw [squareNorm_diagPoint ha.1.le]; exact ha.2
  set f : ℝ → E := fun y => A.φ₁ c (A.rim c y a, diagPoint a) with hf
  set g : ℝ → E := fun y => A.φ₀ (A.σ c.1 (torusPoint c.2 y a), sideFlip c.2 (diagPoint a))
    with hg
  have hfc : ContinuousOn f (Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    (A.continuous_φ₁ c).comp (((A.continuous_rim c).comp (f := fun y : ℝ => (y, a))
      (by fun_prop) fun y _ => ⟨trivial, ha.1.le, ha.2.le⟩).prodMk continuousOn_const)
      fun _ _ => hd
  have hgc : Continuous g :=
    A.continuous_φ₀.comp_continuous (((A.continuous_σ c.1).comp_continuous
      (continuous_torusPoint c.2 a) (mem_nearCurves_torusPoint c.2 (by
        rw [abs_of_pos ha.1]; exact ha.2))).prodMk continuous_const)
      fun _ => (squareNorm_sideFlip _ _).trans_lt hd
  have heq : EqOn f g (Ioc (-(1 / 2 : ℝ)) (1 / 2)) := fun y hy => by
    have h := A.glue_child c (torusPoint c.2 y a) a a
      (torusPoint_mem hy ⟨by linarith [ha.1], by linarith [ha.2, A.δ_pos.2]⟩)
      (by rw [acrossCoord_torusPoint, abs_of_pos ha.1]; exact ha.2) ⟨ha.1.le, ha.2⟩
      (by rw [abs_of_pos ha.1]; exact ha.2)
    rw [alongCoord_torusPoint, acrossCoord_torusPoint] at h
    exact h
  have heq' := heq.of_subset_closure hfc hgc.continuousOn Ioc_subset_Icc_self
    (by rw [closure_Ioc (by norm_num)])
  have hper : g (-(1 / 2)) = g (1 / 2) := by
    have hl : torusPoint c.2 (1 / 2) a - torusPoint c.2 (-(1 / 2)) a ∈ gaussLattice := by
      refine mem_gaussLattice.2 ?_
      cases c.2
      · exact ⟨⟨1, by norm_num [torusPoint]⟩, 0, by simp [torusPoint]⟩
      · exact ⟨⟨0, by simp [torusPoint]⟩, 1, by norm_num [torusPoint]⟩
    show A.φ₀ _ = A.φ₀ _
    rw [← A.σ_periodic _ (torusPoint c.2 (-(1 / 2)) a) _ hl, add_sub_cancel]
  have h : A.φ₁ c (A.rim c (-(1 / 2)) a, diagPoint a) =
      (1 : G) • A.φ₁ c (A.rim c (1 / 2) a, diagPoint a) := by
    rw [one_smul]
    exact (heq' (left_mem_Icc.2 (by norm_num))).trans
      (hper.trans (heq (right_mem_Ioc.2 (by norm_num))).symm)
  rcases (A.eq_child_child 1 c c _ _ hd hd h).2 with ⟨h', he⟩ | ⟨hne, -⟩
  · exact congrArg Prod.fst he
  · exact absurd (congrArg Prod.snd hne) (by simp)

/-- The circle of a child cut at the depth `a`, as a loop there. -/
theorem exists_rimLoop [T2Space E] (c : A.ι × Bool) {a : ℝ} (ha : a ∈ Ioo 0 A.δ) :
    ∃ γ : C(Circle, A.rimDomain c a), ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
      (γ (Circle.exp (2 * Real.pi * y)) : A.Ω₁ c) = A.rim c y a := by
  obtain ⟨γ, hγ⟩ := exists_circle_map_of_eq (f := fun y => A.rim c y a)
    ((A.continuous_rim c).comp (f := fun y : ℝ => (y, a)) (by fun_prop)
      fun y _ => ⟨trivial, ha.1.le, ha.2.le⟩) (rim_neg_half c ha)
  have hmem : ∀ z, γ z ∈ A.rimDomain c a := fun z => by
    obtain ⟨y, hy, rfl⟩ := exists_angle z
    intro s hs ρ hρ he
    rw [hγ y (Ioc_subset_Icc_self hy)] at he
    exact (A.rim_inj c y s a ρ hy hs ⟨ha.1.le, ha.2⟩ hρ he).2.le
  exact ⟨⟨fun z => ⟨γ z, hmem z⟩, γ.continuous.subtype_mk hmem⟩,
    fun y hy => hγ y (Ioc_subset_Icc_self hy)⟩

end CopyInput

namespace CopyRoutes

variable {P : PlumbingList A} (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The circle of a copy of a cap. -/
def IsCapRim (i : (R.layout k).CapCopy) (γ : C(Circle, (R.layout k).support)) : Prop :=
  ∀ y : ℝ, (γ (Circle.exp (2 * Real.pi * y)) : E) = (R.layout k).capPos i •
    A.φ₂ ((R.layout k).cap i)
      (collarPoint y ((R.layout k).capVal i), diagPoint ((R.layout k).capVal i))

/-- The circle of a copy of a child. -/
def IsStageRim (i : (R.layout k).StageCopy) (γ : C(Circle, (R.layout k).support)) : Prop :=
  ∀ y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), (γ (Circle.exp (2 * Real.pi * y)) : E) =
    (R.layout k).stagePos i • A.φ₁ ((R.layout k).stage i)
      (A.rim ((R.layout k).stage i) y ((R.layout k).stageVal i),
        diagPoint ((R.layout k).stageVal i))

/-- The circles round the small punctures of the colour `g`. -/
def smallLoops (g : G) : Set C(Circle, (R.layout k).support) :=
  {γ | ∃ i s j, (R.layout k).Small i s j ∧
    (R.layout k).capPos i * s.2.2.2.2.1 * ((R.layout k).capPos j)⁻¹ = g ∧
    ∀ z, (γ z : E) = (R.layout k).capPos i • A.φ₂ ((R.layout k).cap i)
      (s.2.1 + sheetFlip s.2.2.2.2.2 (diagPoint ((R.layout k).capVal j)) +
        squareCircle (R.layout k).ε z, diagPoint ((R.layout k).capVal i))}

variable {R k}

variable (R k)

/-- The continuous map into the union of a copy of a cap. -/
theorem continuous_capPoint [ContinuousConstSMul G E] (i : (R.layout k).CapCopy) :
    Continuous fun x : (R.layout k).sheetDomain i => (⟨_, R.capPoint_mem k i x.2⟩ :
      (R.layout k).support) := by
  have ha := (R.isValid_layout k).capVal_mem i
  exact Continuous.subtype_mk ((((A.continuous_φ₂ _).comp_continuous
    (continuous_subtype_val.prodMk continuous_const) fun x =>
      ⟨by linarith [x.2.1, ha.1], by rw [squareNorm_diagPoint ha.1.le]; exact ha.2⟩)).const_smul _) _

/-- Every copy of a cap has its circle. -/
theorem exists_isCapRim [ContinuousConstSMul G E] (i : (R.layout k).CapCopy) :
    ∃ γ, R.IsCapRim k i γ := by
  have hmem : ∀ z : Circle, ((1 - (R.layout k).capVal i : ℝ) : ℂ) * z ∈
      (R.layout k).sheetDomain i := fun z => by
    obtain ⟨y, -, rfl⟩ := exists_angle z
    rw [← collarPoint_eq_mul]
    exact R.collarPoint_mem_sheetDomain k i y
  refine ⟨⟨fun z => _, (R.continuous_capPoint k i).comp
    ((continuous_const.mul continuous_subtype_val).subtype_mk hmem)⟩, fun y => ?_⟩
  show _ • A.φ₂ _ (((1 - (R.layout k).capVal i : ℝ) : ℂ) *
    (Circle.exp (2 * Real.pi * y) : ℂ), _) = _
  rw [← collarPoint_eq_mul]

/-- The continuous map into the union of a copy of a child. -/
theorem continuous_stagePoint [ContinuousConstSMul G E] (i : (R.layout k).StageCopy) :
    Continuous fun ω : A.rimDomain ((R.layout k).stage i) ((R.layout k).stageVal i) =>
      (⟨_, R.stagePoint_mem k i ω.2⟩ : (R.layout k).support) := by
  have ha := (R.isValid_layout k).stageVal_mem i
  exact Continuous.subtype_mk ((((A.continuous_φ₁ _).comp_continuous
    (continuous_subtype_val.prodMk continuous_const) fun ω => by
      show squareNorm (diagPoint _) < A.δ
      rw [squareNorm_diagPoint ha.1.le]; exact ha.2)).const_smul _) _

/-- Every copy of a child has its circle. -/
theorem exists_isStageRim [T2Space E] [ContinuousConstSMul G E] (i : (R.layout k).StageCopy) :
    ∃ γ, R.IsStageRim k i γ := by
  obtain ⟨γ, hγ⟩ := A.exists_rimLoop ((R.layout k).stage i) ((R.isValid_layout k).stageVal_mem i)
  refine ⟨⟨fun z => _, (R.continuous_stagePoint k i).comp γ.continuous⟩, fun y hy => ?_⟩
  show _ • A.φ₁ _ ((γ (Circle.exp (2 * Real.pi * y))).1, _) = _
  rw [hγ y hy]

include R in
/-- The offsets stay a unit below the size. -/
theorem capOffset_add_le (i : CapIndex P k) : capOffset k i.1 + unit P k ≤ A.δ := by
  have hi := ((R.isValid_layout k).capVal_mem i).2
  change capOffset k i.1 < A.δ at hi
  obtain ⟨n, f, hv⟩ := exists_capOffset_eq k i
  rw [hv, copyValue] at hi ⊢
  exact unit_mul_add_le k hi

/-- Different offsets differ at least by the unit. -/
theorem unit_le_abs_capOffset_sub {i j : CapIndex P k} (h : capOffset k i.1 ≠ capOffset k j.1) :
    unit P k ≤ |capOffset k i.1 - capOffset k j.1| := by
  obtain ⟨n, f, hv⟩ := exists_capOffset_eq k i
  obtain ⟨n', f', hv'⟩ := exists_capOffset_eq k j
  rw [hv, hv', copyValue, copyValue] at h ⊢
  have hne : ∀ a b : ℕ, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - b| := fun a b hab => by
    rcases hab.lt_or_gt with hlt | hlt
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      exact le_trans (by linarith) (le_abs_self _)
  rw [← mul_sub, abs_mul, abs_of_pos (unit_pos k)]
  exact le_mul_of_one_le_right (unit_pos k).le (hne _ _ fun he => h (by rw [he]))

/-- The centre of a small puncture. -/
noncomputable def smallCentre (s : (Σ c, A.J c × Bool) × ℂ × (Σ c, A.J c × Bool) × ℂ × G × Bool)
    (j : (R.layout k).CapCopy) : ℂ :=
  s.2.1 + sheetFlip s.2.2.2.2.2 (diagPoint ((R.layout k).capVal j))

/-- The centres of the small punctures of a copy are far from its circle. -/
theorem norm_smallCentre_add_le {i j : (R.layout k).CapCopy} {s}
    (h : (R.layout k).Small i s j) :
    ‖R.smallCentre k s j‖ + 2 * (R.layout k).ε + (R.layout k).capVal i < 1 := by
  obtain ⟨-, e, rfl, -⟩ := h
  have hj := (R.isValid_layout k).capVal_mem j
  have hi := (R.isValid_layout k).capVal_mem i
  have h1 : ‖(P.site e).2.1‖ + 2 * A.δ < 1 - A.δ := A.pairs_norm _ _ _ _ _ _ (P.site_mem e)
  have h2 := (norm_le_two_mul_squareNorm (sheetFlip (P.site e).2.2.2.2.2
    (diagPoint ((R.layout k).capVal j)))).trans_eq
      (by rw [squareNorm_sheetFlip, squareNorm_diagPoint hj.1.le])
  have h3 : (R.layout k).capVal j + 4 * (R.layout k).ε ≤ A.δ := by
    refine le_of_eq_of_le ?_ (R.capOffset_add_le k j)
    show capOffset k j.1 + 4 * (unit P k / 4) = _
    ring
  have h4 : ‖R.smallCentre k (P.site e) j‖ ≤ ‖(P.site e).2.1‖ +
      ‖sheetFlip (P.site e).2.2.2.2.2 (diagPoint ((R.layout k).capVal j))‖ := norm_add_le _ _
  linarith [(R.isValid_layout k).ε_pos, hi.2, hj.1, A.δ_pos.1]

/-- **Two centres of small punctures of one copy are equal or far apart.** -/
theorem smallCentre_eq_or_le {i j j' : (R.layout k).CapCopy} {s s'}
    (h : (R.layout k).Small i s j) (h' : (R.layout k).Small i s' j') :
    R.smallCentre k s j = R.smallCentre k s' j' ∨
      4 * (R.layout k).ε ≤ squareNorm (R.smallCentre k s j - R.smallCentre k s' j') := by
  have hu : 4 * (R.layout k).ε = unit P k := by show 4 * (unit P k / 4) = _; ring
  obtain ⟨-, e, rfl, he, -⟩ := h
  obtain ⟨-, e', rfl, he', -⟩ := h'
  have hj := (R.isValid_layout k).capVal_mem j
  have hj' := (R.isValid_layout k).capVal_mem j'
  rcases eq_or_ne e e' with rfl | hne
  · rcases eq_or_ne (capOffset k j.1) (capOffset k j'.1) with heq | hne
    · exact Or.inl (by rw [smallCentre, smallCentre,
        show (R.layout k).capVal j = (R.layout k).capVal j' from heq])
    · refine Or.inr ?_
      rw [hu, smallCentre, smallCentre, add_sub_add_left_eq_sub]
      have hflip : ∀ (b : Bool) (u v : ℂ),
          sheetFlip b u - sheetFlip b v = sheetFlip b (u - v) := fun b u v => by
        cases b <;> simp [sheetFlip]
      rw [hflip, squareNorm_sheetFlip]
      exact (unit_le_abs_capOffset_sub k hne).trans
        ((le_of_eq (by simp [diagPoint]; rfl)).trans (le_max_left _ _))
  · refine Or.inr ?_
    have hsep := R.sep e e' (he.trans he'.symm) hne
    have h1 := R.capOffset_add_le k j
    have h2 := R.capOffset_add_le k j'
    have hc : ∀ (e : Fin P.n) (j : (R.layout k).CapCopy),
        squareNorm ((P.site e).2.1 - R.smallCentre k (P.site e) j) ≤ (R.layout k).capVal j :=
      fun e j => by
        rw [squareNorm_sub_comm, smallCentre, add_sub_cancel_left, squareNorm_sheetFlip,
          squareNorm_diagPoint ((R.isValid_layout k).capVal_mem j).1.le]
    have h3 := squareNorm_sub_le (P.site e).2.1 (R.smallCentre k (P.site e) j) (P.site e').2.1
    have h4 := squareNorm_sub_le (R.smallCentre k (P.site e) j) (R.smallCentre k (P.site e') j')
      (P.site e').2.1
    have h5 := hc e j
    have h6 := hc e' j'
    rw [squareNorm_sub_comm] at h6
    rw [hu]
    have h7 : (R.layout k).capVal j = capOffset k j.1 := rfl
    have h8 : (R.layout k).capVal j' = capOffset k j'.1 := rfl
    linarith [unit_pos (P := P) k]

end CopyRoutes

end DiscEmbedding
