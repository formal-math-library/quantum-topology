import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.CobordismProgram.LongManifold.Graph

/-!
# Structured families that are cylinders near a level

A structured family is a cylinder near a level `a` when near that level membership of a triple of
the graph does not change as it is moved to the level.  Such a level is regular, the pullback of
the graph along the constant height `a` is the cylinder on the level, and pullbacks along maps of
heights that agree, with equal derivatives, move triples to the same places.

## Main definitions

* `CobordismProgram.LongManifold.setTime c z`: the triple moved to the height `c`.
* `CobordismProgram.LongManifold.IsCylindricalAt G a`: the graph is a cylinder near the level `a`.

## Main results

* `CobordismProgram.LongManifold.isRegularLevel_of_isCylindricalAt`,
  `CobordismProgram.LongManifold.graphMove_const`, `CobordismProgram.LongManifold.graphMove_id`,
  `CobordismProgram.LongManifold.mem_graphMove_congr`,
  `CobordismProgram.LongManifold.preimage_graphMove`.
-/

open Bundle HigherBord Module Set

open scoped Topology

namespace CobordismProgram.LongManifold

variable {X : Type} {F : Type} {E : X → Type} {r d l m : ℕ}

/-- The triple moved to the height `c`: the vector and its image stay. -/
def setTime (c : ℝ) (z : GraphInf F E 1 l) : GraphInf F E 1 l :=
  (((z.1.1.1, (fun _ => c), z.1.1.2.2), z.1.2), z.2)

/-- The time after setting it. -/
@[simp] theorem graphTime_setTime (c : ℝ) (z : GraphInf F E 1 l) :
    graphTime (setTime c z) = c := rfl

/-- Setting the time keeps the parameter. -/
@[simp] theorem graphParam_setTime (c : ℝ) (z : GraphInf F E 1 l) :
    graphParam (setTime c z) = graphParam z := rfl

/-- Setting the time twice is setting it last. -/
@[simp] theorem setTime_setTime (c c' : ℝ) (z : GraphInf F E 1 l) :
    setTime c (setTime c' z) = setTime c z := rfl

/-- Moving a triple to its own height changes nothing. -/
theorem setTime_self (z : GraphInf F E 1 l) : setTime (graphTime z) z = z := by
  have h : (fun _ : Fin 1 => graphTime z) = z.1.1.2.1 := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext h rfl)) rfl) rfl

/-- Moving to a height is a translation. -/
theorem graphTranslate_eq_setTime (c : ℝ) (z : GraphInf F E 1 l) :
    graphTranslate c z = setTime (graphTime z + c) z := by
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)) rfl) rfl
  rw [Subsingleton.elim i 0]
  rfl

/-- A set invariant under translations is invariant under moves to other heights. -/
theorem mem_iff_setTime_mem {S : Set (GraphInf F E 1 l)}
    (h : ∀ c, ∀ z ∈ S, graphTranslate c z ∈ S) (c : ℝ) (z : GraphInf F E 1 l) :
    z ∈ S ↔ setTime c z ∈ S := by
  constructor
  · intro hz
    have h' := h (c - graphTime z) z hz
    rwa [graphTranslate_eq_setTime, add_sub_cancel] at h'
  · intro hz
    have h' := h (graphTime z - c) _ hz
    rwa [graphTranslate_eq_setTime, graphTime_setTime, add_sub_cancel, setTime_setTime,
      setTime_self] at h'

/-- Near the level `a` membership of the graph does not change as a triple is moved to the
level. -/
def IsCylindricalAt (G : Set (GraphInf F E 1 l)) (a : ExtSimplex l → ℝ) : Prop :=
  ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧ ∀ z : GraphInf F E 1 l,
    |graphTime z - a (graphParam z)| < ε (graphParam z) →
      (z ∈ G ↔ setTime (a (graphParam z)) z ∈ G)

/-- Two maps of heights that move a triple to the same place with the same derivative agree on
whether it is in the pullback. -/
theorem mem_graphMove_congr {φ φ' ψ ψ' : ℝ → (Fin (l + 1) → ℝ) → ℝ}
    {G G' : Set (GraphInf F E 1 l)} {z z' : GraphInf F E 1 l}
    (hpt : movePoint φ z.1.1 = movePoint ψ z'.1.1) (hvec : z.1.2 = z'.1.2) (hval : z.2 = z'.2)
    (hslope : φ' (graphTime z) (graphParam z).1 = ψ' (graphTime z') (graphParam z').1)
    (hG : ∀ w : GraphInf F E 1 l, w.1.1.2 = moveBase φ z.1.1.2 → (w ∈ G ↔ w ∈ G')) :
    z ∈ graphMove φ φ' G ↔ z' ∈ graphMove ψ ψ' G' := by
  have hb : ∀ {w : GraphInf F E 1 l}, w.1.1 = movePoint φ z.1.1 → (w ∈ G ↔ w ∈ G') :=
    fun {w} hw => hG w (congrArg Prod.snd hw)
  constructor
  · rintro ⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩
    refine ⟨w, (hb e).1 hw, w₁, (hb e₁).1 hw₁, e.trans hpt, e₁.trans hpt, ?_, hl.trans hval,
      fun w₂ hw₂ e₂ => ?_⟩
    · rw [hv, hvec]
      exact congrArg (fun t : ℝ => (z'.1.2.1, t • z'.1.2.2)) hslope
    · rw [← hvec]
      exact horth w₂ ((hb (e₂.trans hpt.symm)).2 hw₂) (e₂.trans hpt.symm)
  · rintro ⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩
    refine ⟨w, (hb (e.trans hpt.symm)).2 hw, w₁, (hb (e₁.trans hpt.symm)).2 hw₁,
      e.trans hpt.symm, e₁.trans hpt.symm, ?_, hl.trans hval.symm, fun w₂ hw₂ e₂ => ?_⟩
    · rw [hv, hvec]
      exact congrArg (fun t : ℝ => (z'.1.2.1, t • z'.1.2.2)) hslope.symm
    · rw [hvec]
      exact horth w₂ ((hb e₂).1 hw₂) (e₂.trans hpt)

/-- Pullback along maps of extended simplices commutes with pullback along maps of heights. -/
theorem preimage_graphMove (f : Fin (m + 1) → Fin (l + 1))
    {φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ} {ψ ψ' : ℝ → (Fin (m + 1) → ℝ) → ℝ}
    (hφ : ∀ u (s : ExtSimplex m), φ u (ExtSimplex.map f s).1 = ψ u s.1)
    (hφ' : ∀ u (s : ExtSimplex m), φ' u (ExtSimplex.map f s).1 = ψ' u s.1)
    (G : Set (GraphInf F E 1 l)) :
    GraphInf.map f ⁻¹' graphMove φ φ' G = graphMove ψ ψ' (GraphInf.map f ⁻¹' G) := by
  ext z
  have hpt : TotalInf.map f (movePoint ψ z.1.1) = movePoint φ (TotalInf.map f z.1.1) :=
    Prod.ext rfl (Prod.ext (funext fun _ => (hφ _ z.1.1.2.2).symm) rfl)
  constructor
  · rintro ⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩
    refine ⟨((movePoint ψ z.1.1, w.1.2), w.2), ?_, ((movePoint ψ z.1.1, w₁.1.2), w₁.2), ?_, rfl,
      rfl, ?_, hl, fun w₂ hw₂ e₂ => horth (GraphInf.map f w₂) hw₂ ?_⟩
    · have he : GraphInf.map f (((movePoint ψ z.1.1, w.1.2), w.2) : GraphInf F E 1 m) = w :=
        Prod.ext (Prod.ext (hpt.trans e.symm) rfl) rfl
      rw [mem_preimage, he]
      exact hw
    · have he : GraphInf.map f (((movePoint ψ z.1.1, w₁.1.2), w₁.2) : GraphInf F E 1 m) = w₁ :=
        Prod.ext (Prod.ext (hpt.trans e₁.symm) rfl) rfl
      rw [mem_preimage, he]
      exact hw₁
    · exact hv.trans (congrArg (fun t : ℝ => (z.1.2.1, t • z.1.2.2)) (hφ' _ z.1.1.2.2))
    · exact (congrArg (TotalInf.map f) e₂).trans hpt
  · rintro ⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩
    refine ⟨GraphInf.map f w, hw, GraphInf.map f w₁, hw₁, (congrArg (TotalInf.map f) e).trans hpt,
      (congrArg (TotalInf.map f) e₁).trans hpt, ?_, hl, fun w₂ hw₂ e₂ => ?_⟩
    · exact hv.trans (congrArg (fun t : ℝ => (z.1.2.1, t • z.1.2.2)) (hφ' _ z.1.1.2.2).symm)
    · refine horth ((movePoint ψ z.1.1, w₂.1.2), w₂.2) ?_ rfl
      have he : GraphInf.map f (((movePoint ψ z.1.1, w₂.1.2), w₂.2) : GraphInf F E 1 m) = w₂ :=
        Prod.ext (Prod.ext (hpt.trans e₂.symm) rfl) rfl
      rw [mem_preimage, he]
      exact hw₂

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
variable {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E 1 l)}

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- Where a graph is locally invariant under change of height, the vertical line is tangent. -/
theorem upright_mem_verticalSpace {a : ExtSimplex l → ℝ} {M : Set (Total r 1 l)}
    {f : verticalBundle M → TotalSpace F E} (h : IsCylindricalAt (bundleGraph f) a)
    {x : Total r 1 l} (hx : x ∈ M) (hxa : x.2.1 0 = a x.2.2) :
    ((0, 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace M x := by
  obtain ⟨ε, -, hpos, hε⟩ := h
  rw [mem_verticalSpace_iff]
  refine mem_tangentSpace_of_hasDerivAt
    (γ := fun t : ℝ => ((x.1, fun i => x.2.1 i + t, x.2.2.1) : Ambient r 1 l)) ?_ ?_ ?_
  · exact (hasDerivAt_const (0 : ℝ) x.1).prodMk
      ((hasDerivAt_pi.2 fun i => (hasDerivAt_id (0 : ℝ)).const_add (x.2.1 i)).prodMk
        (hasDerivAt_const (0 : ℝ) x.2.2.1))
  · simp [Total.toAmbient]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (hpos x.2.2)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    let z : GraphInf F E 1 l :=
      ((x.toInf, (extendZero r (0 : Fin r → ℝ), (0 : Fin 1 → ℝ))),
        f ⟨(x, 0), hx, Submodule.zero_mem _⟩)
    have hz : z ∈ bundleGraph f := ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
    let zt := setTime (a x.2.2 + t) z
    have hzt : zt ∈ bundleGraph f := by
      rw [hε zt (by change |a x.2.2 + t - a x.2.2| < ε x.2.2; rwa [add_sub_cancel_left]),
        setTime_setTime]
      have he : setTime (a (graphParam zt)) z = z := by
        conv_rhs => rw [← setTime_self z]
        exact congrArg (setTime · z) hxa.symm
      rwa [he]
    obtain ⟨q, hq⟩ := hzt
    have hq' : q.1.1 = (x.1, (fun _ => a x.2.2 + t), x.2.2) :=
      Total.toInf_injective (congrArg (fun y => y.1.1) hq)
    refine ⟨q.1.1, q.2.1, ?_⟩
    rw [hq']
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    change a x.2.2 + t = x.2.1 i + t
    rw [Subsingleton.elim i 0, hxa]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- A cylinder stays one on the part over some of the parameters. -/
theorem IsCylindricalAt.inter {a : ExtSimplex l → ℝ} (h : IsCylindricalAt G a)
    (U : Set (ExtSimplex l)) : IsCylindricalAt (G ∩ {z | z.1.1.2.2 ∈ U}) a := by
  obtain ⟨ε, hε, hpos, hiff⟩ := h
  exact ⟨ε, hε, hpos, fun z hz =>
    ⟨fun hG => ⟨(hiff z hz).1 hG.1, hG.2⟩, fun hG => ⟨(hiff z hz).2 hG.1, hG.2⟩⟩⟩

/-- A level near which the family is a cylinder is regular. -/
theorem isRegularLevel_of_isCylindricalAt (hG : IsStructuredFamily F E d Ω G)
    {a : ExtSimplex l → ℝ} (h : IsCylindricalAt G a) (s : ExtSimplex l) :
    IsRegularLevel G ((fun _ => a s), s) := by
  obtain ⟨U, -, hsU, r, M, f, hM, -, hfG⟩ := hG.exists_local s
  intro z hzG hz
  obtain ⟨q, rfl⟩ : z ∈ bundleGraph f := hfG ▸ ⟨hzG, show z.1.1.2.2 ∈ U from
    (congrArg Prod.snd hz).symm ▸ hsU⟩
  have hxa : q.1.1.2.1 0 = a q.1.1.2.2 := by
    rw [show q.1.1.2 = ((fun _ => a s), s) from hz]
  have hv := upright_mem_verticalSpace (f := f) (hfG ▸ h.inter U) q.2.1 hxa
  have hw := (Set.ext_iff.1 hfG _).1
    ⟨(⟨(q.1.1, (0, 1)), q.2.1, hv⟩ : verticalBundle M), rfl⟩
  exact ⟨_, hw.1, rfl, one_ne_zero⟩

/-- The pullback of a cylinder near `a` along the constant height `a` is the product of the line
with the level. -/
theorem graphMove_const (hG : IsStructuredFamily F E d Ω G) {φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ}
    {a : ExtSimplex l → ℝ} (hφ : ∀ u (s : ExtSimplex l), φ u s.1 = a s)
    (hφ' : ∀ u (s : ExtSimplex l), φ' u s.1 = 0) (h : IsCylindricalAt G a) :
    graphMove φ φ' G = {z | setTime (a (graphParam z)) z ∈ G} := by
  ext z₀
  obtain ⟨U, -, hsU, r, M, f, hM, -, hfG⟩ := hG.exists_local z₀.1.1.2.2
  suffices hcore : graphMove φ φ' (bundleGraph f) =
      {z | setTime (a (graphParam z)) z ∈ bundleGraph f} by
    rw [hfG, graphMove_inter] at hcore
    exact ⟨fun hz => ((Set.ext_iff.1 hcore z₀).1 ⟨hz, hsU⟩).1,
      fun hz => ((Set.ext_iff.1 hcore z₀).2 ⟨hz, hsU⟩).1⟩
  replace h : IsCylindricalAt (bundleGraph f) a := hfG ▸ h.inter U
  clear hfG
  ext z
  have hpt : movePoint φ z.1.1 = (setTime (a (graphParam z)) z).1.1 :=
    Prod.ext rfl (Prod.ext (funext fun _ => hφ _ z.1.1.2.2) rfl)
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨q₁, rfl⟩, e, e₁, hv, hl, horth⟩
    have hqq : q₁.1.1 = q.1.1 := Total.toInf_injective (e₁.trans e.symm)
    have hxa : q.1.1.2.1 0 = a q.1.1.2.2 := by
      have h2 : q.1.1.2 = moveBase φ z.1.1.2 := congrArg Prod.snd e
      rw [h2]
      exact hφ _ z.1.1.2.2
    let v : (Fin r → ℝ) × (Fin 1 → ℝ) := (q₁.1.2.1, z.1.2.2)
    have hv1 : extendZero r q₁.1.2.1 = z.1.2.1 := congrArg Prod.fst hv
    have hv2 : q₁.1.2.2 = 0 := by
      have h2 : q₁.1.2.2 = φ' (z.1.1.2.1 0) z.1.1.2.2.1 • z.1.2.2 := congrArg Prod.snd hv
      rw [h2, hφ', zero_smul]
    have hvmem : v ∈ verticalSpace M q.1.1 := by
      have he : v = q₁.1.2 + z.1.2.2 0 • ((0, 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) := by
        refine Prod.ext (by simp [v]) (funext fun i => ?_)
        simp [v, hv2, Subsingleton.elim i 0]
      rw [he]
      exact Submodule.add_mem _ (hqq ▸ q₁.2.2)
        (Submodule.smul_mem _ _ (upright_mem_verticalSpace h q.2.1 hxa))
    have h1 : v = q.1.2 := by
      have h0 := horth _ ⟨⟨(q.1.1, v - q.1.2), q.2.1, Submodule.sub_mem _ hvmem q.2.2⟩, rfl⟩ e
      simp only [← hv1, extendZero_sub, dotInf_extendZero] at h0
      change ∑ i, (v.1 i - q.1.2.1 i) * (v.1 i - q.1.2.1 i) +
        (v.2 0 - q.1.2.2 0) * (v.2 0 - q.1.2.2 0) = 0 at h0
      have ha : 0 ≤ ∑ i, (v.1 i - q.1.2.1 i) * (v.1 i - q.1.2.1 i) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hb := mul_self_nonneg (v.2 0 - q.1.2.2 0)
      refine Prod.ext (funext fun i => sub_eq_zero.1 (mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1
          (le_antisymm (by linarith) ha) i (Finset.mem_univ i)))) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm (by linarith) hb))
    refine ⟨q, Prod.ext (Prod.ext (e.trans hpt) ?_) hl⟩
    change (extendZero r q.1.2.1, q.1.2.2) = z.1.2
    rw [← h1]
    exact Prod.ext hv1 rfl
  · rintro ⟨q, hq⟩
    have hq1 : q.1.1.toInf = (setTime (a (graphParam z)) z).1.1 := congrArg (fun y => y.1.1) hq
    have hq2 : (extendZero r q.1.2.1, q.1.2.2) = z.1.2 := congrArg (fun y => y.1.2) hq
    have hq3 : f q = z.2 := congrArg Prod.snd hq
    have hxa : q.1.1.2.1 0 = a q.1.1.2.2 := by
      have h2 : q.1.1.2 = (setTime (a (graphParam z)) z).1.1.2 := congrArg Prod.snd hq1
      rw [h2]
      rfl
    have hvert : (q.1.2.1, (0 : Fin 1 → ℝ)) ∈ verticalSpace M q.1.1 := by
      have he : (q.1.2.1, (0 : Fin 1 → ℝ)) =
          q.1.2 - q.1.2.2 0 • ((0, 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) := by
        refine Prod.ext (by simp) (funext fun i => ?_)
        simp [Subsingleton.elim i 0]
      rw [he]
      exact Submodule.sub_mem _ q.2.2
        (Submodule.smul_mem _ _ (upright_mem_verticalSpace h q.2.1 hxa))
    refine ⟨_, ⟨q, rfl⟩, _, ⟨⟨(q.1.1, (q.1.2.1, 0)), q.2.1, hvert⟩, rfl⟩, hq1.trans hpt.symm,
      hq1.trans hpt.symm, ?_, hq3, fun w₂ _ _ => ?_⟩
    · rw [hφ', zero_smul]
      exact Prod.ext (congrArg Prod.fst hq2 :) rfl
    · have e1 : z.1.2.1 = extendZero r q.1.2.1 := (congrArg Prod.fst hq2).symm
      have e2 : z.1.2.2 = q.1.2.2 := (congrArg Prod.snd hq2).symm
      simp [dotInf, e1, e2]

/-- The pullback along the identity of heights changes nothing. -/
theorem graphMove_id (hG : IsStructuredFamily F E d Ω G) {φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ}
    (hφ : ∀ u (s : ExtSimplex l), φ u s.1 = u) (hφ' : ∀ u (s : ExtSimplex l), φ' u s.1 = 1) :
    graphMove φ φ' G = G := by
  ext z₀
  obtain ⟨U, -, hsU, r, M, f, hM, -, hfG⟩ := hG.exists_local z₀.1.1.2.2
  suffices hcore : graphMove φ φ' (bundleGraph f) = bundleGraph f by
    rw [hfG, graphMove_inter] at hcore
    exact ⟨fun hz => ((Set.ext_iff.1 hcore z₀).1 ⟨hz, hsU⟩).1,
      fun hz => ((Set.ext_iff.1 hcore z₀).2 ⟨hz, hsU⟩).1⟩
  clear hfG
  ext z
  have hpt : movePoint φ z.1.1 = z.1.1 :=
    Prod.ext rfl (Prod.ext (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact hφ _ z.1.1.2.2) rfl)
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨q₁, rfl⟩, e, e₁, hv, hl, horth⟩
    have hqq : q₁.1.1 = q.1.1 := Total.toInf_injective (e₁.trans e.symm)
    have hv1 : extendZero r q₁.1.2.1 = z.1.2.1 := congrArg Prod.fst hv
    have hv2 : q₁.1.2.2 = z.1.2.2 := by
      have h2 : q₁.1.2.2 = φ' (z.1.1.2.1 0) z.1.1.2.2.1 • z.1.2.2 := congrArg Prod.snd hv
      rw [h2, hφ', one_smul]
    have h1 : q₁.1.2 = q.1.2 := by
      have h0 := horth _ ⟨⟨(q.1.1, q₁.1.2 - q.1.2), q.2.1,
        Submodule.sub_mem _ (hqq ▸ q₁.2.2) q.2.2⟩, rfl⟩ e
      simp only [← hv1, ← hv2, extendZero_sub, dotInf_extendZero] at h0
      change ∑ i, (q₁.1.2.1 i - q.1.2.1 i) * (q₁.1.2.1 i - q.1.2.1 i) +
        (q₁.1.2.2 0 - q.1.2.2 0) * (q₁.1.2.2 0 - q.1.2.2 0) = 0 at h0
      have ha : 0 ≤ ∑ i, (q₁.1.2.1 i - q.1.2.1 i) * (q₁.1.2.1 i - q.1.2.1 i) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hb := mul_self_nonneg (q₁.1.2.2 0 - q.1.2.2 0)
      refine Prod.ext (funext fun i => sub_eq_zero.1 (mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1
          (le_antisymm (by linarith) ha) i (Finset.mem_univ i)))) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm (by linarith) hb))
    refine ⟨q, Prod.ext (Prod.ext (e.trans hpt) ?_) hl⟩
    change (extendZero r q.1.2.1, q.1.2.2) = z.1.2
    rw [← h1]
    exact Prod.ext hv1 hv2
  · intro hz
    refine ⟨z, hz, z, hz, hpt.symm, hpt.symm, ?_, rfl, fun w₂ _ _ => by simp [dotInf]⟩
    rw [hφ', one_smul]

end CobordismProgram.LongManifold
