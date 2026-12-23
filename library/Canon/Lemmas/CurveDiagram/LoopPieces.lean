/-
Loops cut into pieces, and homotopies inside a subset.
-/
import Canon.Lemmas.CurveDiagram.ChainExamples
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Loops cut into pieces

Tools to compare two loops which are run piece by piece, for the loops of a chain of a curve
diagram.

## Main results

* `unitInterval.exists_fin_add_div`: every point of the unit interval lies in one of its `k`
  equal parts.
* `Path.exists_homotopy_forall_mem_iff`: a homotopy with fixed ends inside a subset is a
  homotopy of the paths of the subspace.
* `Path.exists_homotopy_of_eq_comp`: two paths which are read along a continuous map of the line
  from two paths of the line with the same ends are homotopic inside the image of any convex
  set which holds the two paths of the line.
* `CurveDiagram.IsClosedDisc.exists_homotopy`: in a closed disc two paths with the same ends
  are homotopic inside the disc.
* `Path.Homotopic.refl_iff_of_trans`: two loops which are conjugate by a path are null-homotopic
  together.
* `Path.homotopic_refl_iff_of_pieces`: two loops which run through `k` pieces each in equal
  times, the pieces being conjugate by paths which match cyclically, are null-homotopic
  together.
-/

open Set Topology unitInterval

/-- The point at time `t` of the straight run from `a` to `b` lies between `a` and `b`. -/
theorem Set.add_mul_sub_mem_uIcc (a b : ℝ) (t : I) : a + t * (b - a) ∈ uIcc a b := by
  have h := convex_uIcc a b left_mem_uIcc right_mem_uIcc (sub_nonneg.2 t.2.2) t.2.1
    (sub_add_cancel 1 (t : ℝ))
  have e : (1 - (t : ℝ)) • a + (t : ℝ) • b = a + t * (b - a) := by
    simp only [smul_eq_mul]
    ring
  rwa [e] at h

/-- Every point of the unit interval lies in one of its `k` equal parts: it is `(i + t) / k`
for an index `i < k` and a point `t` of the unit interval. -/
theorem unitInterval.exists_fin_add_div {k : ℕ} (hk : k ≠ 0) (s : I) :
    ∃ (i : Fin k) (t : I), (s : ℝ) = (i + t) / k := by
  have hk' : (0 : ℝ) < k := by positivity
  by_cases hs : (s : ℝ) * k < k
  · have h0 : 0 ≤ (s : ℝ) * k := mul_nonneg s.2.1 hk'.le
    refine ⟨⟨⌊(s : ℝ) * k⌋₊, (Nat.floor_lt h0).2 hs⟩,
      ⟨(s : ℝ) * k - ⌊(s : ℝ) * k⌋₊, sub_nonneg.2 (Nat.floor_le h0), ?_⟩, ?_⟩
    · have h1 := Nat.lt_floor_add_one ((s : ℝ) * k)
      linarith
    · simp only
      field_simp
      ring
  · have hs1 : (s : ℝ) = 1 := by
      refine le_antisymm s.2.2 ?_
      by_contra hlt
      exact hs (by nlinarith [not_le.1 hlt])
    refine ⟨⟨k - 1, by omega⟩, 1, ?_⟩
    rw [hs1]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk)]
    field_simp
    simp

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy with fixed ends between two paths which stays inside the subset `s` is the same
as a homotopy between the two paths of the subspace `s`. -/
theorem exists_homotopy_forall_mem_iff {s : Set X} {a b : X} (p q : Path a b)
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) :
    (∃ F : Path.Homotopy p q, ∀ z, F z ∈ s) ↔ (p.subtypeMk hp).Homotopic (q.subtypeMk hq) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨{  toFun := fun z ↦ ⟨F z, hF z⟩
              continuous_toFun := F.continuous.subtype_mk hF
              map_zero_left := fun t ↦ Subtype.ext (F.apply_zero t)
              map_one_left := fun t ↦ Subtype.ext (F.apply_one t)
              prop' := fun u t ht ↦ Subtype.ext (F.prop' u t ht) }⟩
  · rintro ⟨G⟩
    exact ⟨(G.map ⟨Subtype.val, continuous_subtype_val⟩).cast (Path.ext rfl) (Path.ext rfl),
      fun z ↦ (G z).2⟩

/-- Two paths which are read along a continuous map `f` of the line from two paths of the line
with the same ends are homotopic, with fixed ends, inside the image of any convex set which
holds the two paths of the line. -/
theorem exists_homotopy_of_eq_comp {f : ℝ → X} (hf : Continuous f) {A : Set ℝ}
    (hA : Convex ℝ A) {r r' : ℝ} (p₀ q₀ : Path r r') (hp₀ : ∀ t, p₀ t ∈ A) (hq₀ : ∀ t, q₀ t ∈ A)
    {x y : X} (p q : Path x y) (hp : ∀ t, p t = f (p₀ t)) (hq : ∀ t, q t = f (q₀ t)) :
    ∃ F : Path.Homotopy p q, ∀ z, F z ∈ f '' A := by
  obtain ⟨F₀, hF₀⟩ := CurveDiagram.exists_homotopy_of_convex hA p₀ q₀ hp₀ hq₀
  have hx : x = f r := by rw [← p.source, hp 0, p₀.source]
  have hy : y = f r' := by rw [← p.target, hp 1, p₀.target]
  subst hx hy
  exact ⟨(F₀.map ⟨f, hf⟩).cast (Path.ext (funext fun t ↦ (hp t).symm))
    (Path.ext (funext fun t ↦ (hq t).symm)), fun z ↦ ⟨F₀ z, hF₀ z, rfl⟩⟩

/-- The points of a concatenation of two paths are given by the points of the two paths. -/
private theorem trans_apply_of_forall_eq {a b c a' b' c' : X} {p : Path a b} {q : Path b c}
    {p' : Path a' b'} {q' : Path b' c'} (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (t : I) :
    p.trans q t = p'.trans q' t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- Two loops which are conjugate by a path are null-homotopic together. -/
theorem Homotopic.refl_iff_of_trans {x x' : X} {γ : Path x x} {γ' : Path x' x'} {V : Path x x'}
    (h : (γ.trans V).Homotopic (V.trans γ')) :
    γ.Homotopic (Path.refl x) ↔ γ'.Homotopic (Path.refl x') := by
  constructor
  · intro h0
    have h1 : γ'.Homotopic ((V.symm.trans V).trans γ') :=
      (Homotopic.symm ⟨Homotopy.reflTrans γ'⟩).trans
        (Homotopic.hcomp ⟨Homotopy.reflSymmTrans V⟩ (Homotopic.refl γ'))
    have h2 : ((V.symm.trans V).trans γ').Homotopic (V.symm.trans (γ.trans V)) :=
      Homotopic.trans ⟨Homotopy.transAssoc V.symm V γ'⟩
        (Homotopic.hcomp (Homotopic.refl _) h.symm)
    have h3 : (V.symm.trans (γ.trans V)).Homotopic (V.symm.trans V) :=
      Homotopic.hcomp (Homotopic.refl _)
        ((Homotopic.hcomp h0 (Homotopic.refl V)).trans ⟨Homotopy.reflTrans V⟩)
    exact ((h1.trans h2).trans h3).trans (Homotopic.symm ⟨Homotopy.reflSymmTrans V⟩)
  · intro h0
    have h1 : γ.Homotopic (γ.trans (V.trans V.symm)) :=
      (Homotopic.symm ⟨Homotopy.transRefl γ⟩).trans
        (Homotopic.hcomp (Homotopic.refl γ) ⟨Homotopy.reflTransSymm V⟩)
    have h2 : (γ.trans (V.trans V.symm)).Homotopic ((V.trans γ').trans V.symm) :=
      (Homotopic.symm ⟨Homotopy.transAssoc γ V V.symm⟩).trans
        (Homotopic.hcomp h (Homotopic.refl _))
    have h3 : ((V.trans γ').trans V.symm).Homotopic (V.trans V.symm) :=
      Homotopic.hcomp ((Homotopic.hcomp (Homotopic.refl V) h0).trans ⟨Homotopy.transRefl V⟩)
        (Homotopic.refl _)
    exact ((h1.trans h2).trans h3).trans (Homotopic.symm ⟨Homotopy.reflTransSymm V⟩)

/-- **Loops run piece by piece.**  Let the loops `γ` and `γ'` each run through `k ≥ 1` paths
`g i` and `g' i` in equal times, and let paths `v i` from the start of `g i` to the start of
`g' i` and `w i` from the end of `g i` to the end of `g' i` be given, such that `g i` followed
by `w i` is homotopic to `v i` followed by `g' i`, and such that `w i` is the path `v` of the
next index, cyclically.  Then `γ` is null-homotopic exactly when `γ'` is. -/
theorem homotopic_refl_iff_of_pieces {k : ℕ} (hk : k ≠ 0) {x x' : X} (γ : Path x x)
    (γ' : Path x' x') {a a' b b' : Fin k → X} (g : ∀ i, Path (a i) (b i))
    (g' : ∀ i, Path (a' i) (b' i)) (v : ∀ i, Path (a i) (a' i)) (w : ∀ i, Path (b i) (b' i))
    (hγ : ∀ (i : Fin k) (t s : I), (s : ℝ) = (i + t) / k → γ s = g i t)
    (hγ' : ∀ (i : Fin k) (t s : I), (s : ℝ) = (i + t) / k → γ' s = g' i t)
    (hnat : ∀ i, ((g i).trans (w i)).Homotopic ((v i).trans (g' i)))
    (hwv : ∀ i t, w i t = v (finRotate k i) t) :
    γ.Homotopic (Path.refl x) ↔ γ'.Homotopic (Path.refl x') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  -- the division points of the unit interval
  let τ : ℕ → I := fun m ↦ projIcc 0 1 zero_le_one ((m : ℝ) / (n + 1 : ℕ))
  have hτ : ∀ m ≤ n + 1, (τ m : ℝ) = m / (n + 1 : ℕ) := by
    intro m hm
    have h1 : (m : ℝ) / (n + 1 : ℕ) ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hm)
    have h0 : (0 : ℝ) ≤ (m : ℝ) / (n + 1 : ℕ) := by positivity
    simp only [τ, coe_projIcc, min_eq_right h1, max_eq_right h0]
  have hτ0 : τ 0 = 0 := Subtype.ext (by rw [hτ 0 (Nat.zero_le _)]; simp)
  have hτ1 : τ (n + 1) = 1 := Subtype.ext (by rw [hτ (n + 1) le_rfl, div_self hn.ne']; rfl)
  -- the pieces of the two loops
  have hsub : ∀ (m : ℕ) (hm : m < n + 1) (t : I),
      γ.subpath (τ m) (τ (m + 1)) t = g ⟨m, hm⟩ t := by
    intro m hm t
    refine hγ ⟨m, hm⟩ t _ ?_
    rw [Icc.coe_convexComb, hτ m hm.le, hτ (m + 1) hm]
    push_cast
    field_simp
    ring
  have hsub' : ∀ (m : ℕ) (hm : m < n + 1) (t : I),
      γ'.subpath (τ m) (τ (m + 1)) t = g' ⟨m, hm⟩ t := by
    intro m hm t
    refine hγ' ⟨m, hm⟩ t _ ?_
    rw [Icc.coe_convexComb, hτ m hm.le, hτ (m + 1) hm]
    push_cast
    field_simp
    ring
  have hstart : ∀ (m : ℕ) (hm : m < n + 1), γ (τ m) = a ⟨m, hm⟩ := fun m hm ↦ by
    rw [← (γ.subpath (τ m) (τ (m + 1))).source, hsub m hm 0, (g ⟨m, hm⟩).source]
  have hstart' : ∀ (m : ℕ) (hm : m < n + 1), γ' (τ m) = a' ⟨m, hm⟩ := fun m hm ↦ by
    rw [← (γ'.subpath (τ m) (τ (m + 1))).source, hsub' m hm 0, (g' ⟨m, hm⟩).source]
  have hend : ∀ (m : ℕ) (hm : m < n + 1), γ (τ (m + 1)) = b ⟨m, hm⟩ := fun m hm ↦ by
    rw [← (γ.subpath (τ m) (τ (m + 1))).target, hsub m hm 1, (g ⟨m, hm⟩).target]
  have hend' : ∀ (m : ℕ) (hm : m < n + 1), γ' (τ (m + 1)) = b' ⟨m, hm⟩ := fun m hm ↦ by
    rw [← (γ'.subpath (τ m) (τ (m + 1))).target, hsub' m hm 1, (g' ⟨m, hm⟩).target]
  -- one piece
  have hstep : ∀ (m : ℕ) (hm : m < n + 1) (Wl : Path (γ (τ m)) (γ' (τ m)))
      (Wr : Path (γ (τ (m + 1))) (γ' (τ (m + 1)))), (∀ t, Wl t = v ⟨m, hm⟩ t) →
      (∀ t, Wr t = w ⟨m, hm⟩ t) → ((γ.subpath (τ m) (τ (m + 1))).trans Wr).Homotopic
        (Wl.trans (γ'.subpath (τ m) (τ (m + 1)))) := fun m hm Wl Wr hl hr ↦
    Homotopic.of_forall_eq (trans_apply_of_forall_eq (hsub m hm) hr)
      (trans_apply_of_forall_eq hl (hsub' m hm)) (hnat ⟨m, hm⟩)
  -- the first pieces, by induction
  have hind : ∀ (m : ℕ) (hm : m < n + 1) (V0 : Path (γ (τ 0)) (γ' (τ 0)))
      (Wr : Path (γ (τ (m + 1))) (γ' (τ (m + 1)))), (∀ t, V0 t = v ⟨0, n.succ_pos⟩ t) →
      (∀ t, Wr t = w ⟨m, hm⟩ t) → ((γ.subpath (τ 0) (τ (m + 1))).trans Wr).Homotopic
        (V0.trans (γ'.subpath (τ 0) (τ (m + 1)))) := by
    intro m
    induction m with
    | zero => exact fun hm V0 Wr h0 hr ↦ hstep 0 hm V0 Wr h0 hr
    | succ m ih =>
      intro hm V0 Wr h0 hr
      have hm' : m < n + 1 := by omega
      let Wm : Path (γ (τ (m + 1))) (γ' (τ (m + 1))) :=
        (v ⟨m + 1, hm⟩).cast (hstart (m + 1) hm) (hstart' (m + 1) hm)
      have hWm : ∀ t, Wm t = w ⟨m, hm'⟩ t := fun t ↦ by
        rw [hwv ⟨m, hm'⟩ t, finRotate_of_lt (Nat.lt_of_succ_lt_succ hm)]
        rfl
      have h2 := ih hm' V0 Wm h0 hWm
      have h3 := hstep (m + 1) hm Wm Wr (fun t ↦ rfl) hr
      have e1 : ((γ.subpath (τ 0) (τ (m + 1 + 1))).trans Wr).Homotopic
          ((γ.subpath (τ 0) (τ (m + 1))).trans ((γ.subpath (τ (m + 1)) (τ (m + 1 + 1))).trans
            Wr)) :=
        (Homotopic.hcomp (Homotopic.symm ⟨Homotopy.subpathTransSubpath γ _ _ _⟩)
          (Homotopic.refl Wr)).trans ⟨Homotopy.transAssoc _ _ _⟩
      have e2 : ((γ.subpath (τ 0) (τ (m + 1))).trans (Wm.trans
          (γ'.subpath (τ (m + 1)) (τ (m + 1 + 1))))).Homotopic ((V0.trans
            (γ'.subpath (τ 0) (τ (m + 1)))).trans (γ'.subpath (τ (m + 1)) (τ (m + 1 + 1)))) :=
        (Homotopic.symm ⟨Homotopy.transAssoc _ _ _⟩).trans (Homotopic.hcomp h2 (Homotopic.refl _))
      have e3 : ((V0.trans (γ'.subpath (τ 0) (τ (m + 1)))).trans
          (γ'.subpath (τ (m + 1)) (τ (m + 1 + 1)))).Homotopic
            (V0.trans (γ'.subpath (τ 0) (τ (m + 1 + 1)))) :=
        Homotopic.trans ⟨Homotopy.transAssoc _ _ _⟩
          (Homotopic.hcomp (Homotopic.refl V0) ⟨Homotopy.subpathTransSubpath γ' _ _ _⟩)
      exact ((e1.trans (Homotopic.hcomp (Homotopic.refl _) h3)).trans e2).trans e3
  -- the whole loops
  have hx : x = a ⟨0, n.succ_pos⟩ := by rw [← hstart 0 n.succ_pos, hτ0, γ.source]
  have hx' : x' = a' ⟨0, n.succ_pos⟩ := by rw [← hstart' 0 n.succ_pos, hτ0, γ'.source]
  have hlast : ∀ t, w ⟨n, n.lt_succ_self⟩ t = v ⟨0, n.succ_pos⟩ t := fun t ↦ by
    rw [hwv ⟨n, n.lt_succ_self⟩ t, finRotate_last']
  have hfull : ∀ (δ : Path x x) (t : I), δ.subpath (τ 0) (τ (n + 1)) t = δ t := fun δ t ↦ by
    show δ (Icc.convexComb (τ 0) (τ (n + 1)) t) = δ t
    rw [hτ0, hτ1, Icc.convexComb_zero_one]
  have hfull' : ∀ (δ : Path x' x') (t : I), δ.subpath (τ 0) (τ (n + 1)) t = δ t := fun δ t ↦ by
    show δ (Icc.convexComb (τ 0) (τ (n + 1)) t) = δ t
    rw [hτ0, hτ1, Icc.convexComb_zero_one]
  have hconj : (γ.trans ((v ⟨0, n.succ_pos⟩).cast hx hx')).Homotopic
      (((v ⟨0, n.succ_pos⟩).cast hx hx').trans γ') := by
    refine Homotopic.of_forall_eq ?_ ?_ (hind n n.lt_succ_self
      ((v ⟨0, n.succ_pos⟩).cast (hstart 0 n.succ_pos) (hstart' 0 n.succ_pos))
      ((w ⟨n, n.lt_succ_self⟩).cast (hend n n.lt_succ_self) (hend' n n.lt_succ_self))
      (fun t ↦ rfl) fun t ↦ rfl)
    · exact trans_apply_of_forall_eq (fun t ↦ (hfull γ t).symm) fun t ↦ (hlast t).symm
    · exact trans_apply_of_forall_eq (fun t ↦ rfl) fun t ↦ (hfull' γ' t).symm
  exact Homotopic.refl_iff_of_trans hconj

end Path

/-- In a closed disc two paths with the same ends are homotopic, with fixed ends, inside the
disc. -/
theorem CurveDiagram.IsClosedDisc.exists_homotopy {S : Type*} [TopologicalSpace S] {K : Set S}
    (hK : CurveDiagram.IsClosedDisc S K) {x y : S} (p q : Path x y) (hp : ∀ t, p t ∈ K)
    (hq : ∀ t, q t ∈ K) : ∃ F : Path.Homotopy p q, ∀ z, F z ∈ K := by
  obtain ⟨e, he, rfl⟩ := hK
  -- pull the two paths back to the unit disc of the plane
  let g : range e ≃ₜ Metric.closedBall (0 : ℂ) 1 := he.toHomeomorph.symm
  have hge : ∀ w : range e, e (g w) = w := fun w ↦
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply w)
  let p₀ : Path (g ⟨x, p.source ▸ hp 0⟩ : ℂ) (g ⟨y, p.target ▸ hp 1⟩) :=
    { toFun := fun t ↦ g ⟨p t, hp t⟩
      continuous_toFun := continuous_subtype_val.comp
        (g.continuous.comp (p.continuous.subtype_mk hp))
      source' := by simp only [p.source]
      target' := by simp only [p.target] }
  let q₀ : Path (g ⟨x, p.source ▸ hp 0⟩ : ℂ) (g ⟨y, p.target ▸ hp 1⟩) :=
    { toFun := fun t ↦ g ⟨q t, hq t⟩
      continuous_toFun := continuous_subtype_val.comp
        (g.continuous.comp (q.continuous.subtype_mk hq))
      source' := by simp only [q.source]
      target' := by simp only [q.target] }
  obtain ⟨F₀, hF₀⟩ := CurveDiagram.exists_homotopy_of_convex (convex_closedBall (0 : ℂ) 1) p₀ q₀
    (fun t ↦ (g ⟨p t, hp t⟩).2) fun t ↦ (g ⟨q t, hq t⟩).2
  refine ⟨{ toFun := fun z ↦ e ⟨F₀ z, hF₀ z⟩
            continuous_toFun := he.continuous.comp (F₀.continuous.subtype_mk hF₀)
            map_zero_left := fun t ↦ ?_
            map_one_left := fun t ↦ ?_
            prop' := fun u t ht ↦ ?_ }, fun z ↦ mem_range_self _⟩
  · exact (congrArg e (Subtype.ext (F₀.apply_zero t))).trans (hge ⟨p t, hp t⟩)
  · exact (congrArg e (Subtype.ext (F₀.apply_one t))).trans (hge ⟨q t, hq t⟩)
  · exact (congrArg e (Subtype.ext (F₀.prop' u t ht))).trans (hge ⟨p t, hp t⟩)
