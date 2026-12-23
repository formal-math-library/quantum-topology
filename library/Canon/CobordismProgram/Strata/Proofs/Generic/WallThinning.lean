import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismProgram.Strata.Proofs.Generic.WallPosition

/-!
# Deforming families to generic position along a wall

The wall of a member of a family of bordisms is its part where the first coordinate `x₀` of `ℝ^∞`
vanishes.  A member is thin along the wall over a window when on every line in a direction `i`
the times of the wall at which `x₀` and the times from `i` on are critical together have empty
interior.  A family is deformed, keeping an open property and constantly over the boundary, to one
with a given open property which holds of the members that are thin and thin along the wall.

## Main definitions

* `CobordismProgram.Strata.IsWallThinOver`.

## Main results

* `CobordismProgram.Strata.exists_wallThinning_of_keep`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Generic (memberOver IsThinOver IsChartBound Move atParam)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismProgram.Strata

open DimensionOne (pullFamily pullField pullField_pullField)

variable {n m N K : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- The first coordinate of `ℝ^∞` and the times from a direction on are jointly regular on a space
of tangent vectors. -/
def SurjectsOntoWallTimesFrom (V : Submodule ℝ (Bordism.Ambient n)) (i : Fin n) : Prop :=
  ∀ (c : ℝ) (w : Fin n → ℝ), ∃ v ∈ V, v.1 0 = c ∧ ∀ j, i ≤ j → v.2 j = w j

/-- The member at a parameter is thin along the wall over a closed box: on each line the times of
critical points of the wall have empty interior. -/
def IsWallThinOver (θ : BordismFamily n m k a.len) (s : TopologicalSimplex a.len)
    (lo hi : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (y : Fin n → ℝ), interior ((fun e : Bordism.Ambient n => e.2 i) ''
    {e | e ∈ memberOver θ s lo hi ∧ e.1 0 = 0 ∧ (∀ j, i < j → e.2 j = y j) ∧
      ¬ SurjectsOntoWallTimesFrom (verticalTangent θ.total (e, s)) i}) = ∅

/-- Thinness along the wall over a box gives it over a smaller one. -/
theorem IsWallThinOver.mono {θ : BordismFamily n m k a.len} {s : TopologicalSimplex a.len}
    {lo hi lo' hi' : Fin n → ℝ} (h : IsWallThinOver θ s lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    IsWallThinOver θ s lo' hi' := fun i y => subset_empty_iff.1 <| by
  rw [← h i y]
  exact interior_mono (image_mono fun e he =>
    ⟨⟨he.1.1, hlo.trans he.1.2.1, he.1.2.2.trans hhi⟩, he.2⟩)

/-- A member thin along the wall stays so when it is trimmed. -/
theorem IsWallThinOver.trim {y : StructuredFamily (fieldStructure D) m k a}
    (r : Tower.Scale a.len) {s : TopologicalSimplex a.len} {lo hi : Fin n → ℝ}
    (h : IsWallThinOver y.family s lo hi) :
    IsWallThinOver (Tower.trim r y).family s lo hi := fun i v => subset_empty_iff.1 <| by
  rw [← h i v]
  refine interior_mono (image_mono ?_)
  rintro e ⟨he, h0, hev, hns⟩
  refine ⟨⟨(Tower.isPiece_trim r y).mem_total _ he.1, he.2⟩, h0, hev, fun hsur => hns ?_⟩
  rwa [(Tower.isPiece_trim r y).verticalTangent_eq he.1]

/-- Some positive number of coordinates suffices. -/
theorem exists_isChartBound_succ (θ : BordismFamily n m k a.len) :
    ∃ N, IsChartBound θ (N + 1) := by
  obtain ⟨N, hN⟩ := θ.isBordismFamily_total.exists_chart_le
  choose M hM using fun β => (θ.isBordismFamily β).exists_chart_le
  have h : N ≤ N + Finset.univ.sup M + 1 := by omega
  exact ⟨N + Finset.univ.sup M, (hN _ h).1, fun β => ((hM β) _ (by
    have : M β ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ β)
    omega)).2, (hN _ h).2⟩

/-- A moved member is thin along the wall over a window where the move is a perturbation which
makes it so. -/
theorem isWallThinOver_moveFamily {θ : BordismFamily n m k b.len}
    {F : Move n (N + 1) (TopologicalSimplex b.len)} (h : F.Fits θ) (s : TopologicalSimplex b.len)
    {lo hi : Fin n → ℝ}
    {f : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) → (Fin (N + 1) → ℝ) × (Fin n → ℝ)}
    (hwin : ∀ x, inclPoint (N + 1) (x, s) ∈ θ.total → (x + F.change (x, s)).2 ∈ Icc lo hi →
      ∀ᶠ y in 𝓝 x, F.change (y, s) = f y)
    (hthin : Generic.IsWallThinImage {x | inclPoint (N + 1) (x, s) ∈ θ.total} f) :
    IsWallThinOver h.moveFamily s lo hi := fun i y => subset_empty_iff.1 <| by
  have hfst : ∀ v : (Fin (N + 1) → ℝ) × (Fin n → ℝ),
      (inclLinear n (N + 1) v).1 0 = v.1 0 := fun v => by simp [inclLinear]
  refine (interior_mono ?_).trans (hthin i y).subset
  rintro _ ⟨e, ⟨⟨he, hwe⟩, h0, hey, hcrit⟩, rfl⟩
  rw [h.total_moveFamily] at he
  obtain ⟨p, hp, hpe⟩ := he
  obtain ⟨⟨x, s'⟩, rfl⟩ := exists_inclPoint (h.chart.zero p hp)
  have hpe' := hpe
  rw [F.apply_inclPoint, inclPoint_eq] at hpe'
  have h1 : inclLinear n (N + 1) (F.chartMap (x, s')) = e := congrArg Prod.fst hpe'
  have h2 : s' = s := congrArg Prod.snd hpe'
  subst h2
  have hev : (fun y => F.change (y, s')) =ᶠ[𝓝 x] f :=
    hwin x hp (by rw [← h1] at hwe; exact hwe)
  have hx : F.chartMap (x, s') = x + f x := congrArg (x + ·) hev.self_of_nhds
  have hder : fibreDeriv F.change (x, s') = fderiv ℝ f x := hev.fderiv_eq
  rw [hx] at h1
  subst h1
  refine ⟨x, ⟨hp, (hfst _).symm.trans h0, hey, ?_⟩, rfl⟩
  by_contra hall
  push Not at hall
  refine hcrit fun c w => ?_
  obtain ⟨v, hv, hvc, hvw⟩ := hall c w
  refine ⟨inclLinear n (N + 1) (v + fderiv ℝ f x v), ?_, (hfst _).trans hvc, hvw⟩
  rw [h.total_moveFamily, ← hpe, ← F.map_verticalTangent h.chart.zero h.chart.total hp,
    verticalTangent_inclPoint h.chart.zero, ← hder, ← F.tangentMap_inclLinear (x, s') v]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)

/-- **Deformation to generic position along a wall inside an open property.** A family is
deformed, constantly over the boundary, to one with a given property at every parameter, keeping
another one all the time.  Both are properties of families at single parameters, open in the
parameter for all families.  The first is true over the boundary, and true of a family at a
parameter whenever this has the second and is thin and thin along the wall over the window. -/
theorem exists_wallThinning_of_keep (x : StructuredFamily (fieldStructure D) m k b)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hlo : ∀ s i, (x.1.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (x.1.intervals i).hi (Fin.last _) s)
    (P Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (hPopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | P (atParam y t)})
    (hP : ∀ s, P (atParam x s))
    (hopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | Q (atParam y t)})
    (hthin : ∀ (s : TopologicalSimplex b.len) (y : StructuredFamily (fieldStructure D) m k ⦋0⦌),
      y.1.intervals = (atParam x s).1.intervals → P y →
      (∀ t, IsThinOver y.1 t (lo s) (hi s)) → (∀ t, IsWallThinOver y.1 t (lo s) (hi s)) → Q y)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → Q (atParam x s)) :
    ∃ G : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
        C(TopologicalSimplex a.len, unitInterval) → StructuredFamily (fieldStructure D) m k a,
      (∀ {a c : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval))
        (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
          pullField v (G a u r) = G c (u.comp v) (r.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 0 ∨ ∃ i, u t i = 0) → G a u r = pullField u x) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)) (t), P (atParam (G a u r) t)) ∧
      ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 1) → ∀ t, Q (atParam (G a u r) t) := by
  obtain ⟨N, hN⟩ := exists_isChartBound_succ x.1
  obtain ⟨K, ev, hev, hgen⟩ := Generic.exists_dense_isThinImage_wall N n b.len
  obtain ⟨ε₀, hε₀, F, hF0, hfit, hwin, -⟩ :=
    CobordismLow.Generic.exists_bumpMove x.1 hN ev hev lo hi hlo hhi
  let base : C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len) :=
    ⟨Prod.fst, continuous_fst⟩
  let fam : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ)) → StructuredFamily (fieldStructure D) m k a :=
    fun a w => Move.moveField (pullField (base.comp w) x) (hfit a w)
  have hnat : ∀ {a c : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)))
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
      pullField v (fam a w) = fam c (w.comp v) := fun w v =>
    CobordismLow.Generic.pullField_moveField _ (hfit _ w) v
  have hzero : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ))), (∀ t, (w t).2 = 0) →
      fam a w = pullField (base.comp w) x := fun a w hw =>
    CobordismLow.Generic.moveField_eq_self _ _ fun q => by
      show F.change (q.1, w q.2) = 0
      rw [show w q.2 = ((w q.2).1, 0) from Prod.ext rfl (hw _)]
      exact hF0 _ _
  let pt : TopologicalSimplex b.len × (Fin K → ℝ) →
      C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, TopologicalSimplex b.len × (Fin K → ℝ)) :=
    fun p => ContinuousMap.const _ p
  -- for small enough parameters the kept property holds
  obtain ⟨ε, hε, hεε₀, hkeep⟩ :
      ∃ ε > 0, ε ≤ ε₀ ∧ ∀ s c, ‖c‖ < ε → P (fam ⦋0⦌ (pt (s, c))) := by
    obtain ⟨U, V, -, hV, hsU, h0V, hUV⟩ := generalized_tube_lemma
      (isCompact_univ (X := TopologicalSimplex b.len)) (isCompact_singleton (x := (0 : Fin K → ℝ)))
      (CobordismLow.Generic.isOpen_smallParameters fam hnat P hPopen hε₀) (by
        rintro ⟨s, c⟩ ⟨-, rfl : c = 0⟩
        exact ⟨by simpa using hε₀, by rw [hzero _ _ fun _ => rfl]; exact hP s⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    exact ⟨min δ ε₀, lt_min hδ hε₀, min_le_right _ _, fun s c hc => (hUV (show (s, c) ∈ U ×ˢ V from
      ⟨hsU trivial, hball (mem_ball_zero_iff.2 (hc.trans_le (min_le_left _ _)))⟩)).2⟩
  let Good : Set (TopologicalSimplex b.len × (Fin K → ℝ)) :=
    {p | ‖p.2‖ < ε ∧ Q (fam ⦋0⦌ (pt p))}
  have hGood : IsOpen Good :=
    CobordismLow.Generic.isOpen_smallParameters fam hnat Q (fun y => hopen y) hε
  -- extensions over cubes at one parameter: cones with generic apex
  have hcube : ∀ (s : TopologicalSimplex b.len) (J : Type) [Fintype J],
      Fintype.card J ≤ b.len → CubeExtends Good (ContinuousMap.const (I^J) s) := fun s J _ hJ => by
    let X : Set ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) := {v | inclPoint (N + 1) (v, s) ∈ x.1.total}
    refine cubeExtends_const_of_dense hGood hε (fun c hc => hc.1)
      (T := {c | IsThinImage X (ev c) ∧ Generic.IsWallThinImage X (ev c)})
      (fun c hc hcε => ⟨hcε, ?_⟩) J fun g hg =>
        hgen X (hN.total.isSubmanifold_fibre s) J hJ g hg
    have hset : ∀ t, {v | inclPoint (N + 1) (v, t) ∈
        (pullFamily (base.comp (pt (s, c))) x.1).total} = X := fun t => by
      ext v
      exact Set.ext_iff.1 (DimensionOne.fibre_total_pullFamily _ x.1 t)
        (inclPoint (N + 1) (v, t)).1
    refine hthin s _ rfl (hkeep s c hcε) (fun t => ?_) fun t => ?_
    · exact CobordismLow.Generic.isThinOver_moveFamily (hfit ⦋0⦌ (pt (s, c))) t (f := ev c)
        (fun v hv hw => hwin s c v (hcε.le.trans hεε₀) ((hset t).subset hv) hw)
        (by rw [hset t]; exact hc.1)
    · exact isWallThinOver_moveFamily (hfit ⦋0⦌ (pt (s, c))) t (f := ev c)
        (fun v hv hw => hwin s c v (hcε.le.trans hεε₀) ((hset t).subset hv) hw)
        (by rw [hset t]; exact hc.2)
  have h0 : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → (s, 0) ∈ Good := fun s hs =>
    ⟨by simpa using hε, by rw [hzero _ _ fun _ => rfl]; exact hbd s hs⟩
  obtain ⟨c, hc0, hc⟩ := exists_extension_stdSimplex hGood hcube h0
  let w : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
      C(TopologicalSimplex a.len, unitInterval) →
      C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)) := fun a u r =>
    ⟨fun t => (u t, (r t : ℝ) • c (u t)), by fun_prop⟩
  refine ⟨fun a u r => fam a (w a u r), fun u r v => hnat _ v, fun {a} u r hr => ?_,
    fun {a} u r t => ?_, fun {a} u r hr t => ?_⟩
  · refine hzero a _ fun t => ?_
    rcases hr t with h | h
    · show (r t : ℝ) • c (u t) = 0
      rw [h]
      exact zero_smul ℝ _
    · show (r t : ℝ) • c (u t) = 0
      rw [hc0 _ h]
      exact smul_zero _
  · show P (pullField _ (fam a (w a u r)))
    rw [hnat]
    refine hkeep (u t) ((r t : ℝ) • c (u t)) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (r t).2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r t).2.2).trans_lt (hc (u t)).1
  · show Q (pullField _ (fam a (w a u r)))
    rw [hnat]
    have e : (w a u r).comp (ContinuousMap.const _ t) = pt (u t, c (u t)) :=
      ContinuousMap.ext fun _ => Prod.ext rfl (by
        show (r t : ℝ) • c (u t) = c (u t)
        rw [hr t]
        exact one_smul ℝ _)
    rw [e]
    exact (hc (u t)).2

end CobordismProgram.Strata
