import Canon.CobordismLow.DimensionOne.Proofs.Open.BallGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Parametrised arcs cut by intervals

Finitely many parametrised arcs in `ℝ^N × ℝ`, smooth along the line and continuous in a
parameter, are cut by intervals of one radius about moving centres when they are injective
immersions with ends outside the box and regular over the intervals.  The points of the arcs over
the box then form families of bordisms, with the tangent lines of the arcs.

## Main definitions

* `CobordismLow.DimensionOne.Arcs`: labelled parametrised arcs with speeds.
* `CobordismLow.DimensionOne.Arcs.IsCut`: arcs cut by intervals.
* `CobordismLow.DimensionOne.Arcs.piece`: the points of some of the arcs over the box.
-/

open CategoryTheory Set Filter Topology Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

/-- Finitely many labelled parametrised arcs over a space of parameters, with positive speeds. -/
structure Arcs (P : Type*) [TopologicalSpace P] (m : ℕ) where
  /-- The number of arcs. -/
  num : ℕ
  /-- The number of coordinates of `ℝ^∞` used. -/
  coords : ℕ
  /-- The label of an arc. -/
  label : Fin num → Fin m
  /-- The last value of the parameter on an arc; the first is zero. -/
  stop : Fin num → ℝ
  /-- The parametrisation of an arc. -/
  curve : Fin num → ℝ × P → (Fin coords → ℝ) × (Fin 1 → ℝ)
  smooth : ∀ i, IsSmoothAlongFibres (curve i) univ
  /-- The framing over the velocity. -/
  speed : Fin num → C(ℝ × P, ℝ)
  speed_pos : ∀ i q, 0 < speed i q

namespace Arcs

variable {P : Type*} [TopologicalSpace P] {m : ℕ} (A : Arcs P m)

/-- The point of an arc in the ambient space. -/
noncomputable def point (i : Fin A.num) (q : ℝ × P) : Ambient 1 :=
  inclLinear 1 A.coords (A.curve i q)

/-- The velocity of an arc. -/
noncomputable def velocity (i : Fin A.num) (q : ℝ × P) : (Fin A.coords → ℝ) × (Fin 1 → ℝ) :=
  fibreDeriv (A.curve i) q 1

/-- The time of an arc. -/
def time (i : Fin A.num) (q : ℝ × P) : ℝ := (A.curve i q).2 0

/-- The time of a point of an arc. -/
theorem point_time (i : Fin A.num) (q : ℝ × P) : (A.point i q).2 0 = A.time i q := rfl

/-- The parametrisations are continuous. -/
theorem continuous_curve (i : Fin A.num) : Continuous (A.curve i) :=
  continuousOn_univ.1 (A.smooth i).continuousOn

/-- The times are continuous. -/
theorem continuous_time (i : Fin A.num) : Continuous (A.time i) :=
  (continuous_apply 0).comp (continuous_snd.comp (A.continuous_curve i))

/-- The velocities are continuous. -/
theorem continuous_velocity (i : Fin A.num) : Continuous (A.velocity i) :=
  (continuousOn_univ.1 ((A.smooth i).fibreDeriv isOpen_univ).continuousOn).clm_apply
    continuous_const

/-- The velocity is the derivative along the line. -/
theorem hasDerivAt_curve (i : Fin A.num) (u : ℝ) (s : P) :
    HasDerivAt (fun x ↦ A.curve i (x, s)) (A.velocity i (u, s)) u :=
  ((A.smooth i).hasFDerivAt (q := (u, s)) (mem_univ _)).hasDerivAt

/-- The arcs are cut by intervals: injective immersions with ends outside the box, regular over
the intervals. -/
structure IsCut {k : ℕ} (D : IntervalData P k) : Prop where
  inj : ∀ {s : P} {i i' : Fin A.num} {u u' : ℝ}, u ∈ Icc 0 (A.stop i) → u' ∈ Icc 0 (A.stop i') →
    A.curve i (u, s) = A.curve i' (u', s) → i = i' ∧ u = u'
  velocity_ne_zero : ∀ {i u s}, u ∈ Icc 0 (A.stop i) → A.velocity i (u, s) ≠ 0
  start_notMem : ∀ i s, A.time i (0, s) ∉
    Icc (D.centre 0 s - D.radius s) (D.centre (Fin.last k) s + D.radius s)
  stop_notMem : ∀ i s, A.time i (A.stop i, s) ∉
    Icc (D.centre 0 s - D.radius s) (D.centre (Fin.last k) s + D.radius s)
  regular : ∀ {i u s}, u ∈ Icc 0 (A.stop i) → ∀ j, |A.time i (u, s) - D.centre j s| ≤ D.radius s →
    (A.velocity i (u, s)).2 0 ≠ 0

variable {l : ℕ} (g : C(Canon.TopologicalSimplex l, P))

/-- The parameters of the points of arcs over a simplex: an arc, its parameter, a point of the
simplex. -/
abbrev Param (l : ℕ) : Type :=
  {x : Fin A.num × ℝ × Canon.TopologicalSimplex l // x.2.1 ∈ Icc 0 (A.stop x.1)}

/-- The parameters of the points of arcs form a compact space. -/
instance compactSpace_param : CompactSpace (A.Param l) := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  refine isCompact_iff_compactSpace.1 ?_
  have h : {x : Fin A.num × ℝ × Canon.TopologicalSimplex l | x.2.1 ∈ Icc 0 (A.stop x.1)} =
      ⋃ i, ({i} : Set (Fin A.num)) ×ˢ (Icc 0 (A.stop i) ×ˢ univ) := by
    ext ⟨i, u, s⟩
    simp
  change IsCompact {x : Fin A.num × ℝ × Canon.TopologicalSimplex l | x.2.1 ∈ Icc 0 (A.stop x.1)}
  rw [h]
  exact isCompact_iUnion fun i ↦ isCompact_singleton.prod (isCompact_Icc.prod isCompact_univ)

/-- The point of `ℝ^N × ℝ` with parameters under given parameters of arcs. -/
def traceMap (x : A.Param l) :
    ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l :=
  (A.curve x.1.1 (x.1.2.1, g x.1.2.2), x.1.2.2)

/-- The map to the points is continuous. -/
theorem continuous_traceMap : Continuous (A.traceMap g) := by
  have h : Continuous fun x : Fin A.num × ℝ × Canon.TopologicalSimplex l ↦
      A.curve x.1 (x.2.1, g x.2.2) :=
    continuous_prod_of_discrete_left.2 fun i ↦ (A.continuous_curve i).comp
      (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  exact (h.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

/-- The point with parameters under given parameters of arcs. -/
noncomputable def pointMap (x : A.Param l) : Point 1 l :=
  inclPoint A.coords (A.traceMap g x)

/-- The map to the points in `ℝ^∞` is continuous. -/
theorem continuous_pointMap : Continuous (A.pointMap g) :=
  (continuous_inclPoint _).comp (A.continuous_traceMap g)

/-- Distinct parameters give distinct points. -/
theorem traceMap_injective {k : ℕ} {D : IntervalData P k} (h : A.IsCut D) :
    Function.Injective (A.traceMap g) := by
  rintro ⟨⟨i, u, s⟩, hu⟩ ⟨⟨i', u', s'⟩, hu'⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  obtain rfl : s = s' := e₂
  obtain ⟨rfl, rfl⟩ := h.inj hu hu' e₁
  rfl

variable {k : Fin 1 → ℕ} (D : IntervalData P (k 0))

/-- The points over the box of some of the arcs. -/
def piece (Q : Fin A.num → Prop) : Set (Point 1 l) :=
  {p | timeParam p ∈ (D.grid (k := k) g).box ∧
    ∃ i u, Q i ∧ u ∈ Icc 0 (A.stop i) ∧ A.point i (u, g p.2) = p.1}

/-- A point over the box belongs to a piece exactly when it is under parameters of its arcs. -/
theorem mem_piece_iff (Q : Fin A.num → Prop) (p : Point 1 l) :
    p ∈ A.piece g D Q ↔
      timeParam p ∈ (D.grid (k := k) g).box ∧ p ∈ A.pointMap g '' {x | Q x.1.1} := by
  constructor
  · rintro ⟨hbox, i, u, hQ, hu, he⟩
    refine ⟨hbox, ⟨(i, u, p.2), hu⟩, hQ, ?_⟩
    rw [pointMap, traceMap, inclPoint_eq]
    exact Prod.ext he rfl
  · rintro ⟨hbox, ⟨⟨i, u, s⟩, hu⟩, hQ, rfl⟩
    refine ⟨hbox, i, u, hQ, hu, ?_⟩
    simp [pointMap, traceMap, inclPoint_eq, point]

/-- The points of some of the arcs form a compact set. -/
theorem isCompact_image_pointMap (Q : Fin A.num → Prop) :
    IsCompact (A.pointMap g '' {x | Q x.1.1}) :=
  ((isClosed_discrete {i | Q i}).preimage
    (continuous_fst.comp continuous_subtype_val)).isCompact.image (A.continuous_pointMap g)

/-- Points of a piece have no coordinates beyond those used. -/
theorem apply_eq_zero_of_mem_piece {Q : Fin A.num → Prop} {p : Point 1 l}
    (hp : p ∈ A.piece g D Q) (j : ℕ) (hj : A.coords ≤ j) : p.1.1 j = 0 := by
  obtain ⟨-, i, u, -, -, he⟩ := hp
  rw [← he]
  simp [point, inclLinear, not_lt.2 hj]

/-- A point of `ℝ^N × ℝ` is in a piece exactly when it is a point of an arc over the box. -/
theorem inclPoint_mem_piece_iff (Q : Fin A.num → Prop)
    (q : ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l) :
    inclPoint A.coords q ∈ A.piece g D Q ↔ (q.1.2, q.2) ∈ (D.grid (k := k) g).box ∧
      ∃ i u, Q i ∧ u ∈ Icc 0 (A.stop i) ∧ A.curve i (u, g q.2) = q.1 := by
  rw [inclPoint_eq]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ exists_congr fun u ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (Function.LeftInverse.injective projLinear_inclLinear).eq_iff

variable {A D} (hA : A.IsCut D)
include hA

/-- A point of an arc over the box is not an end of the arc. -/
theorem IsCut.mem_Ioo {i : Fin A.num} {u : ℝ} (hu : u ∈ Icc 0 (A.stop i))
    {s : Canon.TopologicalSimplex l}
    (hbox : ((A.curve i (u, g s)).2, s) ∈ (D.grid (k := k) g).box) :
    u ∈ Ioo 0 (A.stop i) := by
  have h := Ioo_subset_Icc_self ((IntervalData.mem_box_grid D g).1 hbox)
  exact ⟨hu.1.lt_of_ne fun e ↦ hA.start_notMem i (g s) (by subst e; exact h),
    hu.2.lt_of_ne fun e ↦ hA.stop_notMem i (g s) (by subst e; exact h)⟩

/-- The points of the arcs over the box form a fibrewise submanifold. -/
theorem IsCut.isFibrewiseSubmanifold (Q : Fin A.num → Prop) :
    IsFibrewiseSubmanifold 1 (inclPoint A.coords ⁻¹' A.piece g D Q) := by
  rintro ⟨e₀, s₀⟩ hp
  obtain ⟨hbox, i, u₀, hQ, hu, he⟩ := (inclPoint_mem_piece_iff A g D Q _).1 hp
  obtain rfl : A.curve i (u₀, g s₀) = e₀ := he
  set v₀ := A.velocity i (u₀, g s₀) with hv₀
  have hne : v₀ ≠ 0 := hA.velocity_ne_zero hu
  -- a form which is one on the velocity
  obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton ℝ _ v₀).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (smul_left_injective ℝ hne))
  set φ := f.toContinuousLinearMap
  have hφ : φ v₀ = 1 := by simpa [φ] using LinearMap.congr_fun hf 1
  let T : Submodule ℝ ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) := Submodule.span ℝ {v₀}
  let π := φ.smulRight (⟨v₀, Submodule.mem_span_singleton_self v₀⟩ : T)
  have hπ : ∀ x : T, π x = x := fun x ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.2
    exact Subtype.ext (by simp [π, ← hc, hφ])
  -- the parameter as a function of the value of the form
  set h : ℝ × Canon.TopologicalSimplex l → ℝ := fun q ↦ φ (A.curve i (q.1, g q.2))
  have hcg : IsSmoothAlongFibres (fun q : ℝ × Canon.TopologicalSimplex l ↦
      A.curve i (q.1, g q.2)) univ :=
    ((A.smooth i).pullback g.continuous).mono fun _ _ ↦ mem_univ _
  have hh : IsSmoothAlongFibres h univ := hcg.comp_left φ
  set U : Set (ℝ × Canon.TopologicalSimplex l) := Ioo 0 (A.stop i) ×ˢ univ
  have hd : fibreDeriv h (u₀, s₀) = ContinuousLinearMap.id ℝ ℝ := by
    refine (φ.hasFDerivAt.comp u₀
      ((A.smooth i).hasFDerivAt (q := (u₀, g s₀)) (mem_univ _))).fderiv.trans ?_
    refine ContinuousLinearMap.ext_ring ?_
    simpa [hv₀, velocity] using hφ
  obtain ⟨G, hG₀, hGU, hGf, hGs⟩ := (hh.mono (subset_univ U)).exists_openPartialHomeomorph
    (isOpen_Ioo.prod isOpen_univ) (show (u₀, s₀) ∈ U from ⟨hA.mem_Ioo g hu hbox, trivial⟩)
    (ContinuousLinearEquiv.refl ℝ ℝ) (by rw [hd]; rfl)
  set c := φ.comp T.subtypeL
  set σ : T × Canon.TopologicalSimplex l → (Fin A.coords → ℝ) × (Fin 1 → ℝ) := fun x ↦
    A.curve i ((G.symm (c x.1, x.2)).1, g x.2)
  set O₁ : Set (T × Canon.TopologicalSimplex l) := {x | (c x.1, x.2) ∈ G.target}
  have hO₁ : IsOpen O₁ := G.open_target.preimage (by fun_prop)
  have hσ₁ : IsSmoothAlongFibres σ O₁ :=
    hcg.comp (hGs.comp_right G.open_target c) hO₁ isOpen_univ fun _ _ ↦ mem_univ _
  set box : Set (((Fin A.coords → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l) :=
    {q | (q.1.2, q.2) ∈ (D.grid (k := k) g).box}
  have hboxo : IsOpen box := (IntervalGrid.isOpen_box _).preimage (by fun_prop)
  set O := O₁ ∩ (fun x ↦ (σ x, x.2)) ⁻¹' box
  have hO : IsOpen O :=
    (hσ₁.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage hO₁ hboxo
  have hσ := hσ₁.mono (inter_subset_left : O ⊆ O₁)
  have hsymm : ∀ y ∈ G.target, G.symm y = ((G.symm y).1, y.2) ∧
      φ (A.curve i ((G.symm y).1, g y.2)) = y.1 := fun y hy ↦ by
    have e := (hGf _ (G.map_target hy)).symm.trans (G.right_inv hy)
    have e₂ : (G.symm y).2 = y.2 := (Prod.ext_iff.1 e).2
    exact ⟨Prod.ext rfl e₂, e₂ ▸ (Prod.ext_iff.1 e).1⟩
  have hsec : ∀ x ∈ O, π (σ x) = x.1 := fun x hx ↦ by
    conv_rhs => rw [← hπ x.1]
    have e : φ (σ x) = φ x.1 := (hsymm _ hx.1).2
    simp [π, e]
  -- the other parameters of arcs stay away
  set good : Set (A.Param l) := {x | x.1.1 = i ∧ (x.1.2.1, x.1.2.2) ∈ G.source}
  have hgood : IsOpen good :=
    ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_subtype_val)).inter
      (G.open_source.preimage (by fun_prop))
  set bad := A.traceMap g '' goodᶜ
  have hbad : IsClosed bad :=
    (hgood.isClosed_compl.isCompact.image (A.continuous_traceMap g)).isClosed
  set W := box ∩ {q | (φ q.1, q.2) ∈ G.target} ∩ badᶜ
  have hW : IsOpen W :=
    (hboxo.inter (G.open_target.preimage (by fun_prop))).inter hbad.isOpen_compl
  have hcπ : ∀ e, c (π e) = φ e := fun e ↦ by simp [c, π, hφ]
  have hback : ∀ u (s : Canon.TopologicalSimplex l), (u, s) ∈ G.source →
      (φ (A.curve i (u, g s)), s) ∈ G.target ∧
        (G.symm (φ (A.curve i (u, g s)), s)).1 = u := fun u s hs ↦ by
    have e : G (u, s) = (φ (A.curve i (u, g s)), s) := hGf _ hs
    exact ⟨e ▸ G.map_source hs, by rw [← e, G.left_inv hs]⟩
  have huniq : ∀ q ∈ W, q ∈ inclPoint A.coords ⁻¹' A.piece g D Q →
      (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1 := by
    rintro q hq hqS
    obtain ⟨-, i', u, -, hu', he'⟩ := (inclPoint_mem_piece_iff A g D Q q).1 hqS
    have hx : (⟨(i', u, q.2), hu'⟩ : A.Param l) ∈ good := by
      by_contra hn
      exact hq.2 ⟨_, hn, Prod.ext he' rfl⟩
    obtain ⟨rfl, hsrc⟩ := hx
    have hσq : σ (π q.1, q.2) = q.1 := by
      change A.curve i' ((G.symm (c (π q.1), q.2)).1, g q.2) = q.1
      rw [hcπ, ← he', (hback u q.2 hsrc).2]
    refine ⟨⟨?_, ?_⟩, hσq⟩
    · change (c (π q.1), q.2) ∈ G.target
      rw [hcπ]
      exact hq.1.2
    · change (σ (π q.1, q.2), q.2) ∈ box
      rw [hσq]
      exact hq.1.1
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ) (hO := hO) (hσ := hσ)
    (hsec := hsec)
  have hp₁ : ((A.curve i (u₀, g s₀), s₀) : _ × _) ∈ W := by
    refine ⟨⟨hbox, (hback u₀ s₀ hG₀).1⟩, ?_⟩
    rintro ⟨x, hx, hxe⟩
    refine hx ?_
    rw [traceMap_injective A g hA (a₂ := ⟨(i, u₀, s₀), hu⟩) hxe]
    exact ⟨rfl, hG₀⟩
  refine ⟨(graphChart T π hπ O hO σ hσ hsec).restrOpen W hW, T, ⟨(huniq _ hp₁ hp).1, hp₁⟩,
    finrank_span_singleton hne, fun q _ ↦ rfl, hs.mono inter_subset_left,
    hs'.mono inter_subset_left, fun q hq ↦ ?_⟩
  refine Iff.trans ⟨fun hqS ↦ (huniq q hq.2 hqS).2, fun hq' ↦ ?_⟩
    (graphChart_mem_iff (hπ := hπ) (hO := hO) (hσ := hσ) (hsec := hsec) hq.1).symm
  refine (inclPoint_mem_piece_iff A g D Q q).2 ⟨hq.2.1.1,
    i, (G.symm (c (π q.1), q.2)).1, hQ, ?_, hq'⟩
  have hqt : (c (π q.1), q.2) ∈ G.target := hq.1.1
  exact Ioo_subset_Icc_self (hGU (G.map_target hqt)).1

/-- The tangent line at a point of a piece is spanned by the velocity of its arc. -/
theorem IsCut.verticalTangent_piece (Q : Fin A.num → Prop) {p : Point 1 l} {i : Fin A.num}
    {u : ℝ} (hQ : Q i) (hu : u ∈ Icc 0 (A.stop i)) (he : A.point i (u, g p.2) = p.1)
    (hbox : timeParam p ∈ (D.grid (k := k) g).box) :
    verticalTangent (A.piece g D Q) p =
      Submodule.span ℝ {inclLinear 1 A.coords (A.velocity i (u, g p.2))} := by
  have hp : p = inclPoint A.coords (A.curve i (u, g p.2), p.2) := by
    rw [inclPoint_eq]
    exact Prod.ext he.symm rfl
  set q : ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l :=
    (A.curve i (u, g p.2), p.2)
  have hbox' : (q.1.2, q.2) ∈ (D.grid (k := k) g).box := by
    have : p.1.2 = q.1.2 := by rw [← he]; rfl
    exact this ▸ hbox
  rw [hp, verticalTangent_inclPoint fun x hx j hj ↦ apply_eq_zero_of_mem_piece A g D hx j hj]
  have hqS : q ∈ inclPoint A.coords ⁻¹' A.piece g D Q :=
    (inclPoint_mem_piece_iff A g D Q q).2 ⟨hbox', i, u, hQ, hu, rfl⟩
  set S : Set ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) :=
    {e | (e, q.2) ∈ inclPoint A.coords ⁻¹' A.piece g D Q}
  set U : Set ℝ :=
    Ioo 0 (A.stop i) ∩ {x | ((A.curve i (x, g p.2)).2, p.2) ∈ (D.grid (k := k) g).box}
  have hU : U ∈ 𝓝 u := (isOpen_Ioo.inter ((IntervalGrid.isOpen_box _).preimage
    ((continuous_snd.comp ((A.continuous_curve i).comp (Continuous.prodMk_left (g p.2)))).prodMk
      continuous_const))).mem_nhds ⟨hA.mem_Ioo g hu hbox', hbox'⟩
  have hmem : A.velocity i (u, g p.2) ∈ tangentConeAt ℝ S q.1 := by
    have h₁ : (1 : ℝ) ∈ tangentConeAt ℝ U u := by
      rw [← univ_inter U, tangentConeAt_inter_nhds hU, tangentConeAt_univ]
      trivial
    refine tangentConeAt_mono (image_subset_iff.2 fun x hx ↦ ?_)
      (((A.smooth i).hasFDerivAt (q := (u, g p.2))
          (mem_univ _)).hasFDerivWithinAt.mapsTo_tangent_cone
        h₁)
    exact (inclPoint_mem_piece_iff A g D Q _).2
      ⟨hx.2, i, x, hQ, Ioo_subset_Icc_self hx.1, rfl⟩
  have heq : Submodule.span ℝ (tangentConeAt ℝ S q.1) =
      Submodule.span ℝ {A.velocity i (u, g p.2)} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (singleton_subset_iff.2 hmem))
      ((finrank_span_singleton (hA.velocity_ne_zero hu)).trans
        ((hA.isFibrewiseSubmanifold g Q).finrank_span_tangentConeAt hqS).symm)).symm
  rw [heq, Submodule.map_span, image_singleton]
  rfl

/-- The points of some of the arcs over the box form a family of bordisms. -/
theorem IsCut.isBordismFamily_piece (Q : Fin A.num → Prop) :
    IsBordismFamily (D.grid (k := k) g) (A.piece g D Q) where
  mem_box _ hp := hp.1
  exists_chart := ⟨A.coords, fun _ hp j hj ↦ apply_eq_zero_of_mem_piece A g D hp j hj,
    hA.isFibrewiseSubmanifold g Q⟩
  isClosed p hp hbox := (mem_piece_iff A g D Q p).2 ⟨hbox,
    closure_minimal (fun x hx ↦ ((mem_piece_iff A g D Q x).1 hx).2)
      (isCompact_image_pointMap A g Q).isClosed hp⟩
  proper K hK hKbox := by
    have h : A.piece g D Q ∩ timeParam ⁻¹' K =
        A.pointMap g '' {x | Q x.1.1} ∩ timeParam ⁻¹' K := by
      ext p
      exact and_congr_left fun hp ↦
        (mem_piece_iff A g D Q p).trans (and_iff_right (hKbox hp))
    exact h ▸ (isCompact_image_pointMap A g Q).inter_right
        (hK.isClosed.preimage continuous_timeParam)
  bounded := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    refine (((isCompact_image_pointMap A g Q).image
      ((continuous_apply j).comp (continuous_fst.comp continuous_fst))).isBounded).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, ((mem_piece_iff A g D Q p).1 hp).2, rfl⟩
  submersive p hp i j hij w := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain ⟨hbox, i₀, u, hQ, hu, he⟩ := hp
    rw [hA.verticalTangent_piece g Q hQ hu he hbox]
    have ht : p.1.2 0 = A.time i₀ (u, g p.2) := by rw [← he]; rfl
    rw [IntervalData.grid_lo, IntervalData.grid_hi, ht] at hij
    have hne := hA.regular hu j (abs_sub_le_iff.2 ⟨by linarith [hij.2], by linarith [hij.1]⟩)
    refine ⟨_, Submodule.smul_mem _ (w 0 / (A.velocity i₀ (u, g p.2)).2 0)
      (Submodule.mem_span_singleton_self _), fun j' _ ↦ ?_⟩
    obtain rfl : j' = 0 := Fin.fin_one_eq_zero j'
    change _ * (A.velocity i₀ (u, g p.2)).2 0 = _
    field_simp

end Arcs

end CobordismLow.DimensionOne
