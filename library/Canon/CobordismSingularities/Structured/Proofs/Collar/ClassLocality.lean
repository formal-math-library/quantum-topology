import Canon.CobordismSingularities.Proofs.Excision.BandLocality
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassBeyond
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassModels

/-!
# Features to deform class configurations by

The adapted coordinates with squared radials, with one width below those of the collars over the
compact window, are a feature to deform a class configuration by: moves by it keep class
configurations and the base, linked points have one feature, and points with the time and feature
of a point lie over its point of the base, so in one of two open sets covering the base in view.
So the classes over two open sets include locally in those over their union.

## Main results

* `CobordismSingularities.Collar.hasThinningFeature_classConfigSub`,
  `hasThinningFeature_classLowerSub`: the features.
* `CobordismSingularities.Collar.isLocal_classConfigSub_union`, `isLocal_classLowerSub_union`:
  excision over the base.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (pullField pullPoint)
open CobordismLow.Generic (Move atParam IsChartBound)
open CobordismSingularities.Excision
open CobordismSingularities.Generic (IsFeatureMove adapted)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- Moving a class keeps its codimension. -/
theorem classCodim_classMovedValue {N l : ℕ} (F : Move n N (Canon.TopologicalSimplex l))
    (p : Point n l) (w : (classType X P).Value) :
    classCodim (classMovedValue F p w) = classCodim w :=
  Quotient.inductionOn w fun _ ↦ rfl

variable {B : Type} [TopologicalSpace B] (π : C(P, B))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)

/-- Moving a class keeps its point of the base. -/
theorem classPointBase_classMovedValue {N l : ℕ} (F : Move n N (Canon.TopologicalSimplex l))
    (p : Point n l) (w : (classType X P).Value) :
    classPointBase π hπ (classMovedValue F p w) = classPointBase π hπ w :=
  Quotient.inductionOn w fun _ ↦ rfl

variable [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- The value at a point of a moved family is that of the old point moved. -/
theorem value_moveClass {m N : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (classType X P)) m K a}
    {F : Move n N (Canon.TopologicalSimplex a.len)} (h : F.Fits σ.1)
    (p : (moveClass σ h).family.total) :
    value (moveClass σ h) p = classMovedValue F (h.oldPoint p).1 (value σ (h.oldPoint p)) :=
  rfl

omit [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] in
/-- Points moved to one time with the same feature come from one time. -/
theorem time_eq_of_apply {m M l : ℕ} {K : Fin n → ℕ} {σ : BordismFamily n m K l} {E : Type}
    {Φ : (Fin M → ℝ) → E} {F : Move n M (Canon.TopologicalSimplex l)}
    (hN : IsChartBound σ M) (hF : IsFeatureMove (a := .mk l) Φ σ F) {p q : Point n l}
    (hp : p ∈ σ.total) (hq : q ∈ σ.total) (hs : p.2 = q.2)
    (hΦ : Φ (restrictCoords M p.1.1) = Φ (restrictCoords M q.1.1))
    (ht : (F.apply p).1.2 = (F.apply q).1.2) : p.1.2 = q.1.2 := by
  obtain ⟨R, hbound, hR⟩ := exists_bound (a := .mk l) hF hN
  let p' : Point n l := ((p.1.1, q.1.2), p.2)
  have hchange : timeChange F p' = timeChange F q := by
    show (F.change ((restrictCoords M p.1.1, q.1.2), p.2)).2 = _
    rw [hs, hR _ _ q.1.2 q.2 (hbound p.1.1 p.1.2 p.2 hp) (hbound q.1.1 q.1.2 q.2 hq) hΦ]
    rfl
  have htime : ∀ z : Point n l, (F.apply z).1.2 = z.1.2 + timeChange F z := fun z ↦
    congrArg (fun w : Point n l ↦ w.1.2) (apply_eq (a := .mk l) hF z)
  have e : F.apply p' = F.apply p := by
    refine ((apply_eq (a := .mk l) hF p').trans ?_).trans (apply_eq (a := .mk l) hF p).symm
    refine Prod.ext (Prod.ext rfl ?_) rfl
    rw [htime, htime] at ht
    show q.1.2 + timeChange F p' = p.1.2 + timeChange F p
    rw [hchange]
    exact ht.symm
  exact (congrArg (fun z : Point n l ↦ z.1.2) (F.homeo.injective e)).symm

/-- **The feature of a class configuration.** In a class of class configurations cut out by a
condition on values which moves keep and which puts the base into two open sets, each member has
a feature to deform it by into parts over one of them. -/
theorem hasThinningFeature_of_mem_iff (hk : k + 1 ≤ n) {U V : Set B} (hU : IsOpen U)
    (hV : IsOpen V) {Q : (classType X P).Value → Prop}
    (hQ : ∀ {N l : ℕ} (F : Move n N (Canon.TopologicalSimplex l)) p w,
      Q w → Q (classMovedValue F p w))
    (hQUV : ∀ w, Q w → classPointBase π hπ w ∈ U ∪ V)
    (Z : Local.Sub (fieldBord (classType X P)))
    (hZ : ∀ {d : Local.Index n} {l : ℕ} (z : ((fieldBord (classType X P)).obj d) _⦋l⦌),
      Z.Mem z ↔ IsClassConfig (z : StructuredFamily (fieldStructure (classType X P)) _ _ _) ∧
        ∀ p, Q (value (z : StructuredFamily (fieldStructure (classType X P)) _ _ _) p))
    {d : Local.Index n} {l : ℕ} (x : ((fieldBord (classType X P)).obj d) _⦋l⦌) (hx : Z.Mem x) :
    HasThinningFeature (baseParts (classPointBase π hπ) U V)
      (positionLinkage (classType X P) (k + 1)) Z x := by
  let xs : StructuredFamily (fieldStructure (classType X P)) _ _ ⦋l⦌ := x
  obtain ⟨hσ, hxQ⟩ := (hZ x).1 hx
  obtain ⟨M, hkM, hN⟩ : ∃ M, k + 1 ≤ M ∧ IsChartBound xs.family (n + 2 + M) := by
    obtain ⟨N, hN₀, hN⟩ := exists_isChartBound_ge xs.family (n + 2 + (k + 1))
    obtain ⟨M, rfl⟩ : ∃ M, N = n + 2 + M := ⟨N - (n + 2), by omega⟩
    exact ⟨M, by omega, hN⟩
  obtain ⟨Kt, hKt, hKbox, hmid⟩ := Generic.exists_isCompact_midWindow xs.1 (halfLo xs.1)
    (halfHi xs.1) (lt_halfLo xs.1) (halfHi_lt xs.1)
  -- the widths
  obtain ⟨c₁, hc₁, hmodel⟩ := IsClassConfig.exists_models hk (σ := xs) hσ hkM hN hKt hKbox
  choose cw hcw hcol using fun ib : Fin (k + 1) × Fin d.1 ↦
    IsClassConfigPart.exists_collarWidth (σ := xs) (hσ ib.2) ib.1 hKt hKbox
  obtain ⟨c₀, hc₀, hc₀₁, hle⟩ : ∃ c₀, 0 < c₀ ∧ c₀ ≤ c₁ ∧ ∀ ib, c₀ ≤ cw ib := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty
      (fun o : Option (Fin (k + 1) × Fin d.1) ↦ o.elim c₁ cw),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec hc₁ hcw,
      Finset.inf'_le (fun o : Option (Fin (k + 1) × Fin d.1) ↦ o.elim c₁ cw)
        (Finset.mem_univ none), fun ib ↦ ?_⟩
    exact Finset.inf'_le (fun o : Option (Fin (k + 1) × Fin d.1) ↦ o.elim c₁ cw)
      (Finset.mem_univ (some ib))
  let w : ℕ → ℝ := fun _ ↦ c₀ ^ 2 / 2
  have hw : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < w i ∧ w i < c₀ ^ 2 := fun _ _ ↦
    ⟨by positivity, half_lt_self (by positivity)⟩
  have hw₀ : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < w i := fun i hi ↦ (hw i hi).1
  have hΦ := isConfigFeature_configFeature (n := n) (M := M) hw₀ fun i _ ↦ le_refl (w i)
  refine ⟨n + 2 + M, M, configFeature (k + 1) w w n M, hN,
    contDiff_configFeature hw₀ hw₀, fun s ↦ ?_,
    fun u F h _ ↦ moveClass (pullField u xs) h, fun u F h _ v ↦ pullField_moveClass _ h v,
    fun u F h _ hF ↦ moveClass_eq_self _ h hF, fun u F h hF ↦ ?_, fun s F h hF hwin ↦ ?_⟩
  · exact hmodel w w (fun i hi ↦ ⟨hw₀ i hi, le_rfl,
      (hw i hi).2.trans_le (pow_le_pow_left₀ hc₀.le hc₀₁ 2)⟩) s _
      (Generic.isOpen_midWindow _ _ _ _) fun t ht ↦ hmid s t ht
  · refine (hZ _).2 ⟨IsClassConfig.moveClass hk
      ((isExcisionClass_classConfigSub X P).pull u (x := x) hσ) hΦ hF h, fun p ↦ ?_⟩
    rw [value_moveClass]
    exact hQ F _ _ (hxQ _)
  -- the member moved at one parameter
  let y := moveClass (atParam xs s) h
  have hys : IsClassConfig (atParam xs s) :=
    (isExcisionClass_classConfigSub X P).pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s)
      (x := x) hσ
  have hy : IsClassConfig y := IsClassConfig.moveClass hk hys hΦ hF h
  have hzero : ∀ u ∈ halfMember y, ∀ q, n + 2 + M ≤ q → u.1 q = 0 := fun u hu q hq ↦
    F.zero_image h.chart.zero (u, stdSimplex.vertex 0)
      (h.total_moveFamily ▸ hu.1) q hq
  have hfeat : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y,
      (configFeature (k + 1) w w n M (projLinear n (n + 2 + M) u).1 =
          configFeature (k + 1) w w n M (projLinear n (n + 2 + M) u').1 ↔
        adapted (k + 1) w w (squareCoord n (k + 1) u.1) =
          adapted (k + 1) w w (squareCoord n (k + 1) u'.1)) := fun u hu u' hu' ↦
    configFeature_eq_iff (hzero u hu) (hzero u' hu')
  refine ⟨rfl, fun u u' hu hu' _ hR ↦ (hfeat u hu u' hu').2 (hy.adapted_eq_of_linked hw₀
    (fun i _ ↦ le_refl (w i)) (p := ⟨_, hu.1⟩) (q := ⟨_, hu'.1⟩) hR), fun e he ↦ ?_⟩
  -- each point of the moved member comes from one over the compact times
  have hold : ∀ u : Ambient n, ∀ hu : u ∈ halfMember y,
      ∃ p : (atParam xs s).family.total, F.apply p.1 = (u, stdSimplex.vertex 0) ∧
        (p.1.1.2, s) ∈ Kt ∧ classPointBase π hπ (value y ⟨_, hu.1⟩) =
          classPointBase π hπ (value (atParam xs s) p) := fun u hu ↦ by
    let p := h.oldPoint ⟨(u, stdSimplex.vertex 0), hu.1⟩
    have hap : F.apply p.1 = (u, stdSimplex.vertex 0) :=
      F.homeo.apply_symm_apply (u, stdSimplex.vertex 0)
    refine ⟨p, hap, hmid s _ ?_,
      (congrArg _ (value_moveClass h _)).trans (classPointBase_classMovedValue π hπ F _ _)⟩
    obtain ⟨⟨v, t⟩, hvt⟩ := exists_inclPoint (h.chart.zero p.1 p.2)
    have hmem : inclPoint (n + 2 + M) (v, t) ∈ (atParam xs s).1.total := by
      rw [hvt]
      exact p.2
    have hp1 : p.1.1.2 = v.2 := by rw [← hvt, inclPoint_eq]; rfl
    have hproj : (projLinear n (n + 2 + M) p.1.1, p.1.2) = (v, t) := by
      rw [← hvt, inclPoint_eq]
      exact Prod.ext (projLinear_inclLinear v) rfl
    have htime : (v + F.change (v, t)).2 = (F.apply p.1).1.2 := by
      rw [F.time_apply, hproj, hp1]
      rfl
    exact hp1 ▸ hwin v t hmem (by rw [htime, hap]; exact hu.2)
  have hbase : ∀ u, ∀ hu : u ∈ halfMember y, ∀ hu₀ : e ∈ halfMember y, u.2 = e.2 →
      configFeature (k + 1) w w n M (projLinear n (n + 2 + M) u).1 =
        configFeature (k + 1) w w n M (projLinear n (n + 2 + M) e).1 →
      classPointBase π hπ (value y ⟨_, hu.1⟩) = classPointBase π hπ (value y ⟨_, hu₀.1⟩) := by
    intro u hu hu₀ ht hΦu
    obtain ⟨p, hp, hpT, hpb⟩ := hold u hu
    obtain ⟨q, hq, hqT, hqb⟩ := hold e hu₀
    have hpy : p.1.1.1 = u.1 := by
      have := congrArg (fun z : Point n 0 ↦ z.1.1) hp
      rwa [apply_eq (a := ⦋0⦌) hF] at this
    have hqy : q.1.1.1 = e.1 := by
      have := congrArg (fun z : Point n 0 ↦ z.1.1) hq
      rwa [apply_eq (a := ⦋0⦌) hF] at this
    have : Subsingleton (Canon.TopologicalSimplex 0) :=
      inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    have htime : p.1.1.2 = q.1.1.2 := time_eq_of_apply h.chart hF p.2 q.2
      (Subsingleton.elim _ _)
      (by rw [hpy, hqy]; exact hΦu) (by rw [hp, hq]; exact ht)
    rw [hpb, hqb]
    refine IsClassConfig.base_eq_of_adapted_eq π hπ (σ := xs) hσ hc₀
      (fun i β z hz hi hr ↦ hcol (i, β) z hz hi (hr.trans_le (hle _))) hw
      (p := pullPoint (ContinuousMap.const _ s) xs.family p)
      (q := pullPoint (ContinuousMap.const _ s) xs.family q) hpT
      (Prod.ext htime rfl) ?_
    show adapted (k + 1) w w (squareCoord n (k + 1) p.1.1.1) =
      adapted (k + 1) w w (squareCoord n (k + 1) q.1.1.1)
    rw [hpy, hqy]
    exact (hfeat u hu e hu₀).1 hΦu
  have hmem : classPointBase π hπ (value y ⟨_, he.1⟩) ∈ U ∪ V := by
    obtain ⟨p, -, -, hpb⟩ := hold e he
    rw [hpb]
    exact hQUV _ (hxQ _)
  obtain ⟨b, hb⟩ : ∃ b : Bool, classPointBase π hπ (value y ⟨_, he.1⟩) ∈ bif b then U else V :=
    hmem.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 ((isPointProperty_valuePoint
    (((b.rec hV hU : IsOpen (bif b then U else V)).preimage
      ((classPointBase π hπ).continuous.comp continuous_snd)))).isOpen y)
  refine ⟨W, hW, Or.inr ⟨b, fun p hp ↦ (Set.ext_iff.1 hWe p).1 hp⟩, fun u hu ht hΦu ↦ ?_⟩
  exact (Set.ext_iff.1 hWe ⟨(u, stdSimplex.vertex 0), hu.1⟩).2
    (show classPointBase π hπ (value y ⟨_, hu.1⟩) ∈ bif b then U else V from
      (hbase u hu he ht hΦu).symm ▸ hb)

variable {U V : Set B}

/-- **The classes over a subset have features.** -/
theorem hasThinningFeature_classConfigSub (hk : k + 1 ≤ n) (hU : IsOpen U) (hV : IsOpen V)
    {T : Set B} (hT : T ⊆ U ∪ V) {d : Local.Index n} {l : ℕ}
    (x : ((fieldBord (classType X P)).obj d) _⦋l⦌)
    (hx : (overBase (classPointBase π hπ) (classConfigSub X P) T).Mem x) :
    HasThinningFeature (baseParts (classPointBase π hπ) U V)
      (positionLinkage (classType X P) (k + 1))
      (overBase (classPointBase π hπ) (classConfigSub X P) T) x :=
  hasThinningFeature_of_mem_iff π hπ hk hU hV (Q := fun w ↦ classPointBase π hπ w ∈ T)
    (fun F p w hw ↦ (classPointBase_classMovedValue π hπ F p w).symm ▸ hw) (fun _ hw ↦ hT hw) _
    (fun _ ↦ Iff.rfl) x hx

/-- **The classes without wall over a subset have features.** -/
theorem hasThinningFeature_classLowerSub (hk : k + 1 ≤ n) (hU : IsOpen U) (hV : IsOpen V)
    {T : Set B} (hT : T ⊆ U ∪ V) {d : Local.Index n} {l : ℕ}
    (x : ((fieldBord (classType X P)).obj d) _⦋l⦌)
    (hx : (overBase (classPointBase π hπ) (classLowerSub X P) T).Mem x) :
    HasThinningFeature (baseParts (classPointBase π hπ) U V)
      (positionLinkage (classType X P) (k + 1))
      (overBase (classPointBase π hπ) (classLowerSub X P) T) x :=
  hasThinningFeature_of_mem_iff π hπ hk hU hV
    (Q := fun w ↦ classCodim w ≤ k ∧ classPointBase π hπ w ∈ T)
    (fun F p w hw ↦ ⟨(classCodim_classMovedValue F p w).trans_le hw.1,
      (classPointBase_classMovedValue π hπ F p w).symm ▸ hw.2⟩) (fun _ hw ↦ hT hw.2)
    (overBase (classPointBase π hπ) (classLowerSub X P) T)
    (fun _ ↦ ⟨fun h ↦ ⟨h.1.1, fun p ↦ ⟨h.1.2 p, h.2 p⟩⟩,
      fun h ↦ ⟨⟨h.1, fun p ↦ (h.2 p).1⟩, fun p ↦ (h.2 p).2⟩⟩) x hx

/-- **Excision over the base.** The classes over two open sets include locally in those over a
subset of their union. -/
theorem isLocal_classConfigSub_union (hk : k + 1 ≤ n) (hU : IsOpen U) (hV : IsOpen V) {T : Set B}
    (hT : T ⊆ U ∪ V) :
    Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase π hπ) (classConfigSub X P) U V T)) :=
  isLocal_classConfigSub_cover π hπ hk hU hV
    fun x hx ↦ hasThinningFeature_classConfigSub π hπ hk hU hV hT x hx

/-- **Excision over the base without wall.** -/
theorem isLocal_classLowerSub_union (hk : k + 1 ≤ n) (hU : IsOpen U) (hV : IsOpen V) {T : Set B}
    (hT : T ⊆ U ∪ V) :
    Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase π hπ) (classLowerSub X P) U V T)) :=
  isLocal_classLowerSub_cover π hπ hk hU hV
    fun x hx ↦ hasThinningFeature_classLowerSub π hπ hk hU hV hT x hx

end CobordismSingularities.Collar
