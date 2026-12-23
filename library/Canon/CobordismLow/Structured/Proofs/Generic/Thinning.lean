import Canon.CobordismLow.Structured.Proofs.Generic.Bump
import Canon.CobordismLow.Structured.Proofs.Generic.Incidence
import Canon.CobordismLow.Structured.Proofs.Generic.Thin
import Canon.Lemmas.CobordismLow.Generic.Cone
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold

/-!
# Deforming families to generic position

A family of bordisms with fields over a simplex is moved, keeping it where it is over the
boundary, until at every parameter its member has a given property, provided the property is open
in the parameter for all families, holds over the boundary and holds for members that are thin
over a window inside the box.  Small perturbations with generic parameters give thin members, and
the open set of good parameters has highly connected slices, so a choice of parameters exists.

## Main results

* `CobordismLow.Generic.exists_thinning_of_keep`: the same inside an open property.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismLow.Generic

open DimensionOne (pullFamily pullField pullField_pullField)

variable {n m N K : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}

/-- The positive and negative parts of the coordinates of a point of a cube, scaled by the size
of the cube, sum to at most one half. -/
theorem sum_parts_le_half {K : ℕ} {ε : ℝ} (hε : 0 < ε) {c : Fin K → ℝ} (hc : ‖c‖ ≤ ε) :
    ∑ q : Fin K × Bool, max (if q.2 then c q.1 else -c q.1) 0 / (ε * (2 * K)) ≤ 1 / 2 := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun _ : Fin K => (1 : ℝ) / (2 * K)) fun j _ => ?_).trans ?_
  · have hK : (0 : ℝ) < K := by exact_mod_cast j.pos
    have hcj : |c j| ≤ ε := (norm_le_pi_norm c j).trans hc
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← add_div,
      max_zero_add_max_neg_zero_eq_abs_self]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases K.eq_zero_or_pos with h | h
    · subst h; norm_num
    · have : (0 : ℝ) < K := by exact_mod_cast h
      exact le_of_eq (by field_simp)

/-- A simplex maps onto the product of a simplex and a cube. -/
theorem exists_surjective_simplex_prod (l K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (u : C(TopologicalSimplex L, TopologicalSimplex l × (Fin K → ℝ))),
      (∀ t, ‖(u t).2‖ ≤ ε) ∧ ∀ s c, ‖c‖ ≤ ε → ∃ t, u t = (s, c) := by
  let V := Fin (l + 1) ⊕ Option (Fin K × Bool)
  let L := Fintype.card V - 1
  have hL : L + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
  let e : V ≃ Fin (L + 1) := (Fintype.equivFin V).trans (finCongr hL.symm)
  let P : TopologicalSimplex L → ℝ := fun t => ∑ i : Fin (l + 1), t (e (.inl i))
  have hP : Continuous P := continuous_finsetSum _ fun i _ =>
    (continuous_apply _).comp continuous_subtype_val
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.sum_nonneg fun i _ => t.2.1 _
  let u₁ : TopologicalSimplex L → Fin (l + 1) → ℝ := fun t i =>
    (t (e (.inl i)) + (if i = 0 then max (1 / 2 - P t) 0 else 0)) / max (P t) (1 / 2)
  have hden : ∀ t, 0 < max (P t) (1 / 2) := fun t => lt_max_of_lt_right (by norm_num)
  have hu₁ : ∀ t, u₁ t ∈ stdSimplex ℝ (Fin (l + 1)) := fun t => by
    refine ⟨fun i => div_nonneg (add_nonneg (t.2.1 _) ?_) (hden t).le, ?_⟩
    · split_ifs
      exacts [le_max_right _ _, le_rfl]
    · simp only [u₁, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [div_eq_one_iff_eq (hden t).ne']
      rcases le_total (P t) (1 / 2) with h | h
      · rw [max_eq_left (sub_nonneg.2 h), max_eq_right h]; simp [P]
      · rw [max_eq_right (sub_nonpos.2 h), max_eq_left h]; simp [P]
  have hu₁c : Continuous u₁ := continuous_pi fun i => by
    refine Continuous.div₀ ?_ (hP.max continuous_const) fun t => (hden t).ne'
    refine ((continuous_apply _).comp continuous_subtype_val).add ?_
    by_cases h : i = 0 <;> simp only [h, if_true, if_false] <;> fun_prop
  let u₂ : TopologicalSimplex L → Fin K → ℝ := fun t j => ε * max (-1)
    (min 1 (2 * K * (t (e (.inr (some (j, true)))) - t (e (.inr (some (j, false)))))))
  refine ⟨L, ⟨fun t => (⟨u₁ t, hu₁ t⟩, u₂ t), (hu₁c.subtype_mk _).prodMk
    (continuous_pi fun j => ?_)⟩, fun t => ?_, fun s c hc => ?_⟩
  · exact continuous_const.mul (continuous_const.max (continuous_const.min (continuous_const.mul
      (((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val)))))
  · refine (pi_norm_le_iff_of_nonneg hε.le).2 fun j => ?_
    show abs (ε * max (-1) _) ≤ ε
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩)
  · let pos : Fin K × Bool → ℝ := fun q =>
      max (if q.2 then c q.1 else -c q.1) 0 / (ε * (2 * K))
    have hpos : ∀ q, 0 ≤ pos q := fun q => div_nonneg (le_max_right _ _) (by positivity)
    have hR : ∑ q, pos q ≤ 1 / 2 := sum_parts_le_half hε hc
    let T : V → ℝ := Sum.elim (fun i => s i / 2)
      (fun o => Option.elim o (1 / 2 - ∑ q, pos q) pos)
    have hT : (fun i => T (e.symm i)) ∈ stdSimplex ℝ (Fin (L + 1)) := by
      refine ⟨fun i => ?_, ?_⟩
      · show 0 ≤ T (e.symm i)
        rcases e.symm i with i | _ | q
        exacts [div_nonneg (s.2.1 i) two_pos.le, sub_nonneg.2 hR, hpos q]
      · rw [e.symm.sum_comp T, Fintype.sum_sum_type, Fintype.sum_option]
        have := s.2.2
        simp only [T, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
          ← Finset.sum_div]
        linarith [show (∑ i, s i) / 2 = 1 / 2 by rw [show ∑ i, s i = 1 from this]]
    have hTe : ∀ v, (⟨_, hT⟩ : TopologicalSimplex L) (e v) = T v := fun v =>
      congrArg T (e.symm_apply_apply v)
    have hPt : P ⟨_, hT⟩ = 1 / 2 := by
      have := s.2.2
      simp only [P, hTe, T, Sum.elim_inl, ← Finset.sum_div]
      rw [show ∑ i, s i = 1 from this]
    refine ⟨⟨_, hT⟩, Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun j => ?_)⟩
    · show u₁ ⟨_, hT⟩ i = s i
      simp only [u₁, hPt, hTe, T, Sum.elim_inl]
      norm_num
      ring
    · show u₂ ⟨_, hT⟩ j = c j
      have hK : (0 : ℝ) < K := by exact_mod_cast j.pos
      simp only [u₂, hTe, T, Sum.elim_inr, Option.elim_some, pos, if_true,
        Bool.false_eq_true, if_false, ← sub_div, max_zero_sub_max_neg_zero_eq_self]
      have e2 : 2 * (K : ℝ) * (c j / (ε * (2 * K))) = c j / ε := by field_simp
      have := abs_le.1 ((norm_le_pi_norm c j).trans hc)
      rw [e2, min_eq_right ((div_le_one hε).2 this.2),
        max_eq_right ((le_div_iff₀ hε).2 (by linarith))]
      field_simp

/-- A moved member is thin over a window where the move is a generic perturbation. -/
theorem isThinOver_moveFamily {θ : BordismFamily n m k b.len}
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits θ) (s : TopologicalSimplex b.len)
    {lo hi : Fin n → ℝ} {f : ((Fin N → ℝ) × (Fin n → ℝ)) → (Fin N → ℝ) × (Fin n → ℝ)}
    (hwin : ∀ x, inclPoint N (x, s) ∈ θ.total → (x + F.change (x, s)).2 ∈ Icc lo hi →
      ∀ᶠ y in 𝓝 x, F.change (y, s) = f y)
    (hthin : IsThinImage {x | inclPoint N (x, s) ∈ θ.total} f) :
    IsThinOver h.moveFamily s lo hi := by
  have hmem : ∀ e ∈ memberOver h.moveFamily s lo hi, ∃ x, inclPoint N (x, s) ∈ θ.total ∧
      inclLinear n N (x + f x) = e ∧ fibreDeriv F.change (x, s) = fderiv ℝ f x ∧
      F.apply (inclPoint N (x, s)) = (e, s) := by
    rintro e ⟨he, hwe⟩
    rw [h.total_moveFamily] at he
    obtain ⟨p, hp, hpe⟩ := he
    obtain ⟨⟨x, s'⟩, rfl⟩ := exists_inclPoint (h.chart.zero p hp)
    have hpe' := hpe
    rw [F.apply_inclPoint, inclPoint_eq] at hpe'
    have h1 : inclLinear n N (F.chartMap (x, s')) = e := congrArg Prod.fst hpe'
    have h2 : s' = s := congrArg Prod.snd hpe'
    subst h2
    have hev : (fun y => F.change (y, s')) =ᶠ[𝓝 x] f :=
      hwin x hp (by rw [← h1] at hwe; exact hwe)
    refine ⟨x, hp, ?_, hev.fderiv_eq, hpe⟩
    rw [← h1]
    exact congrArg (fun v => inclLinear n N (x + v)) hev.self_of_nhds.symm
  refine ⟨fun y t ht htc a ha a' ha' => ?_, fun i y => subset_empty_iff.1 ?_⟩
  · -- the first coordinates embed a part of a fibre into a fibre of the thin image
    have hsub : projLinear n N '' t ⊆ {e | e ∈ (fun x => x + f x) ''
        {x | inclPoint N (x, s) ∈ θ.total} ∧ e.2 = y} := by
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨x, hx, rfl, -, -⟩ := hmem e (ht he).1
      exact ⟨⟨x, hx, (projLinear_inclLinear _).symm⟩, (ht he).2⟩
    have hincl : ∀ e ∈ t, inclLinear n N (projLinear n N e) = e := fun e he => by
      obtain ⟨x, -, rfl, -, -⟩ := hmem e (ht he).1
      rw [projLinear_inclLinear]
    rw [← hincl a ha, ← hincl a' ha']
    exact congrArg _ (hthin.isTotallyDisconnected y _ hsub
      (htc.image _ (projLinear n N).continuous.continuousOn) (mem_image_of_mem _ ha)
      (mem_image_of_mem _ ha'))
  · refine (interior_mono ?_).trans (hthin.interior_critical i y).le
    rintro _ ⟨e, ⟨he, hey, hcrit⟩, rfl⟩
    obtain ⟨x, hx, rfl, hder, happ⟩ := hmem e he
    refine ⟨x, ⟨hx, hey, ?_⟩, rfl⟩
    by_contra hall
    push Not at hall
    refine hcrit fun w => ?_
    obtain ⟨v, hv, hvw⟩ := hall w
    refine ⟨inclLinear n N (v + fderiv ℝ f x v), ?_, hvw⟩
    rw [h.total_moveFamily, ← happ, ← F.map_verticalTangent h.chart.zero h.chart.total hx,
      verticalTangent_inclPoint h.chart.zero, ← hder, ← F.tangentMap_inclLinear (x, s) v]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)

/-- A family at a single parameter. -/
def atParam (x : StructuredFamily (fieldStructure D) m k b) (s : TopologicalSimplex b.len) :
    StructuredFamily (fieldStructure D) m k ⦋0⦌ :=
  pullField (ContinuousMap.const _ s) x

/-- For a natural family over the maps into a simplex with a parameter space, the small parameters
at which a property open for all families holds are open: a simplex maps onto all small ones. -/
theorem isOpen_smallParameters {l : ℕ} (fam : ∀ a : SimplexCategory,
      C(TopologicalSimplex a.len, TopologicalSimplex l × (Fin K → ℝ)) →
        StructuredFamily (fieldStructure D) m k a)
    (hnat : ∀ {a c : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex l × (Fin K → ℝ)))
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
        pullField v (fam a w) = fam c (w.comp v))
    (R : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (hR : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | R (atParam y t)}) {ε : ℝ} (hε : 0 < ε) :
    IsOpen {p | ‖(p : TopologicalSimplex l × (Fin K → ℝ)).2‖ < ε ∧
      R (fam ⦋0⦌ (ContinuousMap.const _ p))} := by
  obtain ⟨L, u, hu, husurj⟩ := exists_surjective_simplex_prod l K hε
  have hball : IsOpen {p | ‖(p : TopologicalSimplex l × (Fin K → ℝ)).2‖ < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have he : {p | ‖(p : TopologicalSimplex l × (Fin K → ℝ)).2‖ < ε ∧
      R (fam ⦋0⦌ (ContinuousMap.const _ p))} =
      {p | ‖p.2‖ < ε} \ u '' {t | R (atParam (fam ⦋L⦌ u) t)}ᶜ := by
    ext p
    refine ⟨fun ⟨hp, hQ⟩ => ⟨hp, ?_⟩, fun ⟨hp, hn⟩ => ⟨hp, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      refine ht ?_
      change R (pullField _ (fam ⦋L⦌ u))
      rw [hnat]
      exact hQ
    · obtain ⟨t, ht⟩ := husurj p.1 p.2 (le_of_lt hp)
      by_contra hQ
      refine hn ⟨t, fun hq => hQ ?_, ht⟩
      have hq' : R (pullField _ (fam ⦋L⦌ u)) := hq
      rw [hnat] at hq'
      rw [show p = u t from ht.symm]
      exact hq'
  rw [he]
  exact hball.sdiff (((hR _).isClosed_compl.isCompact.image u.continuous).isClosed)

/-- **Deformation to generic position inside an open property.** A family is deformed, constantly
over the boundary, to one with a given property at every parameter, keeping another one all the
time.  Both are properties of families at single parameters, open in the parameter for all
families.  The first is true over the boundary, and true of a family at a parameter whenever this
has the second and is thin over the window; the family has the second at every parameter. -/
theorem exists_thinning_of_keep (x : StructuredFamily (fieldStructure D) m k b)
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
      (∀ t, IsThinOver y.1 t (lo s) (hi s)) → Q y)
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
  obtain ⟨N, hN⟩ := exists_isChartBound x.1
  obtain ⟨K, ev, hev, hgen⟩ := exists_dense_isThinImage N n b.len
  obtain ⟨ε₀, hε₀, F, hF0, hfit, hwin, -⟩ := exists_bumpMove x.1 hN ev hev lo hi hlo hhi
  let base : C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len) :=
    ⟨Prod.fst, continuous_fst⟩
  let fam : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ)) → StructuredFamily (fieldStructure D) m k a :=
    fun a w => Move.moveField (pullField (base.comp w) x) (hfit a w)
  have hnat : ∀ {a c : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)))
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
      pullField v (fam a w) = fam c (w.comp v) := fun w v =>
    pullField_moveField _ (hfit _ w) v
  have hzero : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ))), (∀ t, (w t).2 = 0) →
      fam a w = pullField (base.comp w) x := fun a w hw =>
    moveField_eq_self _ _ fun q => by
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
      (isOpen_smallParameters fam hnat P hPopen hε₀) (by
        rintro ⟨s, c⟩ ⟨-, rfl : c = 0⟩
        exact ⟨by simpa using hε₀, by rw [hzero _ _ fun _ => rfl]; exact hP s⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    exact ⟨min δ ε₀, lt_min hδ hε₀, min_le_right _ _, fun s c hc => (hUV (show (s, c) ∈ U ×ˢ V from
      ⟨hsU trivial, hball (mem_ball_zero_iff.2 (hc.trans_le (min_le_left _ _)))⟩)).2⟩
  let Good : Set (TopologicalSimplex b.len × (Fin K → ℝ)) :=
    {p | ‖p.2‖ < ε ∧ Q (fam ⦋0⦌ (pt p))}
  have hGood : IsOpen Good := isOpen_smallParameters fam hnat Q (fun y => hopen y) hε
  -- extensions over cubes at one parameter: cones with generic apex
  have hcube : ∀ (s : TopologicalSimplex b.len) (J : Type) [Fintype J],
      Fintype.card J ≤ b.len → CubeExtends Good (ContinuousMap.const (I^J) s) := fun s J _ hJ => by
    let X : Set ((Fin N → ℝ) × (Fin n → ℝ)) := {v | inclPoint N (v, s) ∈ x.1.total}
    refine cubeExtends_const_of_dense hGood hε (fun c hc => hc.1)
      (T := {c | IsThinImage X (ev c)}) (fun c hc hcε => ⟨hcε, ?_⟩) J fun g hg =>
        hgen X (hN.total.isSubmanifold_fibre s) J hJ g hg
    refine hthin s _ rfl (hkeep s c hcε) fun t => ?_
    have hset : {v | inclPoint N (v, t) ∈
        (pullFamily (base.comp (pt (s, c))) x.1).total} = X := by
      ext v
      exact Set.ext_iff.1 (DimensionOne.fibre_total_pullFamily _ x.1 t) (inclPoint N (v, t)).1
    exact isThinOver_moveFamily (hfit ⦋0⦌ (pt (s, c))) t (f := ev c)
      (fun v hv hw => hwin s c v (hcε.le.trans hεε₀) (hset.subset hv) hw) (by rw [hset]; exact hc)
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

end CobordismLow.Generic
