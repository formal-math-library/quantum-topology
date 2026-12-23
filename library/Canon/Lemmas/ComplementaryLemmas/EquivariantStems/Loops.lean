import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FiniteMaps
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.FixedHomotopy
import Canon.Lemmas.FurtherTheory.StolzTeichner.CubeToSphere

/-!
# Loops of cubes as stable maps

A loop `Iᵈ → Sᵉ` in the sense of cubes gives a stable map that acts on coordinates with trivial
action only. Homotopic loops give homotopic stable maps, and the concatenation of loops gives the
sum.
-/

open Topology OnePoint Set SymmetricSpectrum FurtherTheory.StableConjugation
open scoped unitInterval

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e : ℕ}

/-- Splitting off the first `p` coordinates with trivial action. -/
def lead (p : ℕ) : (Fin p → ℝ) × Coordinates ≃ₜ Coordinates :=
  ((Homeomorph.prodUnique (Fin p → ℝ) (Fin 0 → ℝ)).symm.prodCongr (.refl _)).trans (front p 0)

lemma shift_lead (p : ℕ) (K : BasedMap Coordinates Coordinates) :
    shift (lead p) K = tail (p, 0) K := by
  rw [← shift_front]
  refine ext_along (lead p) fun a x => ?_
  obtain h | ⟨y, h⟩ := K.eq_infty_or x
  · rw [shift_infty h]
    exact (shift_infty (c := front p 0) h (a, default)).symm
  · rw [shift_coe h]
    exact (shift_coe (c := front p 0) h (a, default)).symm

/-- A loop as a based map of the coordinates. -/
noncomputable def ofLoop (p : GenLoop (Fin (d + 1)) (sphere e) ∞) :
    BasedMap (Fin (d + 1) → ℝ) (Fin e → ℝ) :=
  ⟨fun a => p (Function.surjInv (isQuotientMap_cubeToSphere d).surjective (a : sphere (d + 1)))⟩

lemma extend_ofLoop (p : GenLoop (Fin (d + 1)) (sphere e) ∞) (u : Fin (d + 1) → I) :
    (ofLoop p).extend (cubeToSphere d u) = p u := by
  generalize h : cubeToSphere d u = a
  induction a using OnePoint.rec with
  | infty => exact (p.2 u ((cubeToSphere_eq_infty_iff d u).1 h)).symm
  | coe a =>
    have h1 := Function.surjInv_eq (isQuotientMap_cubeToSphere d).surjective (a : sphere (d + 1))
    rw [extend_coe]
    rcases eq_or_mem_boundary (h1.trans h.symm) with h2 | ⟨h2, h3⟩
    · exact congrArg p h2
    · exact (p.2 _ h2).trans (p.2 _ h3).symm

lemma isFamily_ofLoop {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {p : T → GenLoop (Fin (d + 1)) (sphere e) ∞}
    (hp : Continuous fun q : T × (Fin (d + 1) → I) => p q.1 q.2) : IsFamily fun t => ofLoop (p t) :=
  (isQuotientMap_cubeToSphere d).continuous_lift_prod_right
    (g := fun q : T × sphere (d + 1) => (ofLoop (p q.1)).extend q.2)
    (hp.congr fun q => (extend_ofLoop (p q.1) q.2).symm)

/-- A loop as a stable map. -/
noncomputable def stableLoop (p : GenLoop (Fin (d + 1)) (sphere e) ∞) :
    BasedMap Coordinates Coordinates :=
  act (lead (d + 1)) (lead e) (ofLoop p)

lemma isLevel_stableLoop (p : GenLoop (Fin (d + 1)) (sphere e) ∞) :
    IsLevel (d + 1, 0) (e, 0) (stableLoop p) := fun K => by
  rw [← shift_lead, ← shift_lead]
  exact act_mul_shift _ K

lemma isStable_stableLoop {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {p : T → GenLoop (Fin (d + 1)) (sphere e) ∞} {k : ℤ} (hk : ((d + 1 : ℕ) : ℤ) = e + k)
    (hp : Continuous fun q : T × (Fin (d + 1) → I) => p q.1 q.2) :
    IsStable g (k, 0) fun t => stableLoop (p t) where
  family := IsFamily.act _ _ (isFamily_ofLoop hp)
  level := ⟨_, _, ⟨hk, by simp⟩, fun t => isLevel_stableLoop (p t)⟩
  equivariant _ t := (isLevel_stableLoop (p t)).flip_mul

/-! ### Concatenation -/

/-- The homotopy `t` of the map `u ↦ 2 u - c` of the interval, cut off at the ends, to the
identity. -/
noncomputable def bend (c : ℝ) (t u : I) : I :=
  projIcc 0 1 zero_le_one ((1 - t) * (2 * u - c) + t * u)

lemma bend_zero {c : ℝ} (hc : c ∈ I) (t : I) : bend c t 0 = 0 := projIcc_of_le_left _ (by
  have := mul_nonneg (sub_nonneg.2 t.2.2) hc.1
  simp only [Icc.coe_zero]
  linarith)

lemma bend_one {c : ℝ} (hc : c ∈ I) (t : I) : bend c t 1 = 1 := projIcc_of_right_le _ (by
  have := mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hc.2)
  simp only [Icc.coe_one]
  linarith)

/-- The collapse of the cube after the map `bend` of the first coordinate. -/
noncomputable def bendLoop (d : ℕ) {c : ℝ} (hc : c ∈ I) (t : I) :
    GenLoop (Fin (d + 1)) (sphere (d + 1)) ∞ :=
  ⟨⟨fun u => cubeToSphere d (Function.update u 0 (bend c t (u 0))), by
    unfold bend
    fun_prop⟩, fun u ⟨i, hi⟩ => (cubeToSphere_eq_infty_iff d _).2 ⟨i, by
      obtain rfl | h := eq_or_ne i 0
      · rw [Function.update_self]
        rcases hi with hi | hi <;> rw [hi]
        exacts [Or.inl (bend_zero hc t), Or.inr (bend_one hc t)]
      · rwa [Function.update_of_ne h]⟩⟩

lemma continuous_bendLoop {c : ℝ} (hc : c ∈ I) :
    Continuous fun q : I × (Fin (d + 1) → I) => bendLoop d hc q.1 q.2 := by
  refine (cubeToSphere d).continuous.comp (continuous_snd.update 0 ?_)
  unfold bend
  exact continuous_projIcc.comp (by fun_prop)

lemma ofLoop_eq_one {p : GenLoop (Fin (d + 1)) (sphere (d + 1)) ∞}
    (h : ∀ u, p u = cubeToSphere d u) : stableLoop p = 1 := by
  refine ext_along (lead (d + 1)) fun a x => ?_
  obtain ⟨u, hu⟩ := (isQuotientMap_cubeToSphere d).surjective (a : sphere (d + 1))
  have h1 := extend_ofLoop p u
  rw [hu, extend_coe, h, hu] at h1
  exact act_coe h1 x

lemma htp_bendLoop (d : ℕ) {c : ℝ} (hc : c ∈ I) : Htp g 0 (stableLoop (bendLoop d hc 0)) 1 := by
  refine ⟨fun t => stableLoop (bendLoop d hc t),
    isStable_stableLoop (by simp) (continuous_bendLoop hc), rfl, ofLoop_eq_one fun u => ?_⟩
  refine congrArg (cubeToSphere d) ?_
  have : bend c 1 (u 0) = u 0 := by simp [bend]
  rw [this, Function.update_eq_self]

lemma zero_mem_interval : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩

lemma one_mem_interval : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

lemma ofLoop_cube {f : ℕ} (p : GenLoop (Fin (d + 1)) (sphere e) ∞)
    (q : GenLoop (Fin (f + 1)) (sphere (d + 1)) ∞) {u : Fin (f + 1) → I} {v : Fin (d + 1) → I}
    (h : q u = cubeToSphere d v) :
    ((ofLoop p).comp (ofLoop q)).extend (cubeToSphere f u) = p v := by
  rw [extend_comp, extend_ofLoop, h, extend_ofLoop]

lemma update_bend_zero {u : Fin (d + 1) → I} (h : (1 / 2 : ℝ) ≤ u 0) :
    Function.update u 0 (bend 0 0 (u 0)) ∈ Cube.boundary (Fin (d + 1)) := ⟨0, Or.inr (by
  rw [Function.update_self]
  exact projIcc_of_right_le _ (by simp only [Icc.coe_zero]; linarith))⟩

lemma update_bend_one {u : Fin (d + 1) → I} (h : u 0 ≤ (1 / 2 : ℝ)) :
    Function.update u 0 (bend 1 0 (u 0)) ∈ Cube.boundary (Fin (d + 1)) := ⟨0, Or.inl (by
  rw [Function.update_self]
  exact projIcc_of_le_left _ (by simp only [Icc.coe_zero]; linarith))⟩

lemma act_union {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    (c : A × E ≃ₜ E) (c' : B × E ≃ₜ E) {k k' : BasedMap A B} (h : Disj k k') :
    act c c' (k.union k') = (act c c' k).union (act c c' k') := by
  refine BasedMap.ext fun x => ?_
  obtain ⟨⟨a, x⟩, rfl⟩ := c.surjective x
  have key {k k' : BasedMap A B} (h : k a = k' a) :
      act c c' k (c (a, x)) = act c c' k' (c (a, x)) := by
    obtain h' | ⟨b, h'⟩ := k'.eq_infty_or a
    · rw [act_infty h', act_infty (h.trans h')]
    · rw [act_coe h', act_coe (h.trans h')]
  rcases h a with h | h
  · rw [union_of_left (act_infty h x)]
    exact key (union_of_left h)
  · rw [union_of_right (act_infty h x)]
    exact key (union_of_right h)

lemma disj_bendLoop (d : ℕ) : Disj (ofLoop (bendLoop d zero_mem_interval 0))
    (ofLoop (bendLoop d one_mem_interval 0)) := fun a => by
  obtain ⟨u, hu⟩ := (isQuotientMap_cubeToSphere d).surjective (a : sphere (d + 1))
  have h (p : GenLoop (Fin (d + 1)) (sphere (d + 1)) ∞) : ofLoop p a = p u := by
    rw [← extend_ofLoop p u, hu, extend_coe]
  rw [h, h]
  rcases le_total (u 0 : ℝ) (1 / 2) with h1 | h1
  · exact Or.inr ((cubeToSphere_eq_infty_iff d _).2 (update_bend_one h1))
  · exact Or.inl ((cubeToSphere_eq_infty_iff d _).2 (update_bend_zero h1))

lemma ofLoop_transAt (p q : GenLoop (Fin (d + 1)) (sphere e) ∞) : ofLoop (GenLoop.transAt 0 p q) =
    ((ofLoop p).comp (ofLoop (bendLoop d zero_mem_interval 0))).union
      ((ofLoop q).comp (ofLoop (bendLoop d one_mem_interval 0))) := by
  refine BasedMap.ext fun a => ?_
  obtain ⟨u, hu⟩ := (isQuotientMap_cubeToSphere d).surjective (a : sphere (d + 1))
  have h (k : BasedMap (Fin (d + 1) → ℝ) (Fin e → ℝ)) : k a = k.extend (cubeToSphere d u) := by
    rw [hu, extend_coe]
  have h0 := (h _).trans (ofLoop_cube p (bendLoop d zero_mem_interval 0) (u := u) rfl)
  have h1 := (h _).trans (ofLoop_cube q (bendLoop d one_mem_interval 0) (u := u) rfl)
  rw [h, extend_ofLoop, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with hu'
  · rw [union_of_right (h1.trans (q.2 _ (update_bend_one hu'))), h0]
    congr 3
    simp
  · rw [union_of_left (h0.trans (p.2 _ (update_bend_zero (not_le.1 hu').le))), h1]
    congr 3
    simp

lemma stableLoop_transAt (p q : GenLoop (Fin (d + 1)) (sphere e) ∞) :
    stableLoop (GenLoop.transAt 0 p q) =
      sumAlong (stableLoop (bendLoop d zero_mem_interval 0))
        (stableLoop (bendLoop d one_mem_interval 0)) (stableLoop p) (stableLoop q) := by
  rw [stableLoop, ofLoop_transAt, act_union _ _ ((disj_bendLoop d).comp_left _ _), sumAlong]
  congr 1
  exacts [(act_mul_act _ _).symm, (act_mul_act _ _).symm]

lemma act_disj {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    (c : A × E ≃ₜ E) (c' : B × E ≃ₜ E) {k k' : BasedMap A B} (h : Disj k k') :
    Disj (act c c' k) (act c c' k') := fun x => by
  obtain ⟨⟨a, x⟩, rfl⟩ := c.surjective x
  exact (h a).imp (fun h => act_infty h x) fun h => act_infty h x

lemma tail_disj {p q : BasedMap Coordinates Coordinates} (h : Disj p q) (n : ℕ) :
    Disj (tail (n, 0) p) (tail (n, 0) q) := by
  rw [← shift_lead, ← shift_lead]
  intro x
  obtain ⟨⟨a, x⟩, rfl⟩ := (lead n).surjective x
  exact (h x).imp (fun h => shift_infty h a) fun h => shift_infty h a

namespace Stem

/-- The class of a loop. -/
noncomputable def ofLoop {k : ℤ} (hk : ((d + 1 : ℕ) : ℤ) = e + k)
    (p : GenLoop (Fin (d + 1)) (sphere e) ∞) : Stem false (k, 0) :=
  mk (stableLoop p) (isStable_stableLoop (p := fun _ => p) hk (p.1.continuous.comp continuous_snd))

theorem ofLoop_transAt {k : ℤ} (hk : ((d + 1 : ℕ) : ℤ) = e + k)
    (p q : GenLoop (Fin (d + 1)) (sphere e) ∞) :
    ofLoop hk (GenLoop.transAt 0 p q) = ofLoop hk p + ofLoop hk q := by
  have h1 := htp_bendLoop (g := false) d zero_mem_interval
  have h2 := htp_bendLoop (g := false) d one_mem_interval
  have h3 : Htp false 0 (tail (d + 1, 0) pinch₁) 1 := by
    simpa using htp_pinch₁.tail (d + 1, 0)
  have h4 : Htp false 0 (tail (d + 1, 0) pinch₂) 1 := by
    simpa using htp_pinch₂.tail (d + 1, 0)
  have hc (k : BasedMap ℝ ℝ) (G : BasedMap Coordinates Coordinates) :
      first trivDir k * tail (d + 1, 0) G = tail (d + 1, 0) G * first trivDir k := by
    have : tail (d + 1, 0) G = shift trivDir (tail (d, 0) G) := by
      rw [add_comm d 1]
      exact (tail_add (1, 0) (d, 0) G).trans (tail_triv _)
    rw [this]
    exact first_comm_shift trivDir _ k
  have e1 := addAlong_eq (d := (k, 0)) h1 h2 (act_disj _ _ (disj_bendLoop d)) h3 h4
    (tail_disj pinch_disj' (d + 1)) (isLevel_stableLoop _ _) (isLevel_stableLoop _ _)
    (isLevel_stableLoop _ _) (isLevel_stableLoop _ _) (ofLoop hk p) (ofLoop hk q)
  have e2 := addAlong_eq (d := (k, 0)) htp_pinch₁ htp_pinch₂ pinch_disj' h3 h4
    (tail_disj pinch_disj' (d + 1)) (hc _ _) (hc _ _) (hc _ _) (hc _ _) (ofLoop hk p) (ofLoop hk q)
  refine Eq.trans ?_ (e1.trans e2.symm)
  exact mk_congr (stableLoop_transAt p q)

end Stem

/-! ### Stabilization -/

lemma lead_append (p : ℕ) (b : Fin p → ℝ) (s : ℝ) (x : Coordinates) :
    lead (p + 1) (Fin.append b fun _ : Fin 1 => s, x) = lead p (b, trivDir (s, x)) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (if h : i < p + 1 then Fin.append b (fun _ : Fin 1 => s) ⟨i, h⟩ else x.1 (i - (p + 1))) =
    if h : i < p then b ⟨i, h⟩ else cons (s, x.1) (i - p)
  rcases lt_trichotomy i p with h | rfl | h
  · rw [dif_pos h, dif_pos (by omega)]
    exact Fin.append_left b _ ⟨i, h⟩
  · rw [dif_neg (lt_irrefl i), dif_pos (by omega), Nat.sub_self]
    exact Fin.append_right b (fun _ : Fin 1 => s) 0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [dif_neg h.not_gt, dif_neg (by omega), Nat.add_sub_add_right, Nat.add_sub_cancel_left,
      add_assoc, Nat.add_sub_cancel_left]
    rfl

/-- The stabilization of a loop: one more coordinate, on which it is the identity. -/
noncomputable def stabilizeLoop (p : GenLoop (Fin d) (sphere e) ∞) :
    GenLoop (Fin (d + 1)) (sphere (e + 1)) ∞ :=
  stabilizationLoop (Y := sphere) (fun _ => ∞) (fun n x t => sphereSmash n 1 (x, t))
    (fun n => Continuous.continuousGeneratedBy (sphereSmash n 1).continuous) (fun _ _ => rfl)
    (fun _ x => by cases x <;> rfl) p

/-- The stable map of a loop does not change if the loop is stabilized. -/
lemma stableLoop_stabilizeLoop (p : GenLoop (Fin (d + 1)) (sphere e) ∞) :
    stableLoop (stabilizeLoop p) = stableLoop p := by
  refine ext_along (lead (d + 1 + 1)) fun a x => ?_
  obtain ⟨u, hu⟩ := (isQuotientMap_cubeToSphere (d + 1)).surjective (a : sphere (d + 1 + 1))
  have h1 := (cubeToSphere_eq_coe_iff (d + 1) u a).1 hu
  have h2 : cubeToSphere d (Fin.init u) = ((Fin.init a : Fin (d + 1) → ℝ) : sphere (d + 1)) :=
    (cubeToSphere_eq_coe_iff d _ _).2 fun i => h1 i.castSucc
  have h3 : stabilizeLoop p u =
      sphereSmash e 1 (p (Fin.init u), circleCoord.1 (u (Fin.last (d + 1)))) := rfl
  have h4 := extend_ofLoop p (Fin.init u)
  have h5 := extend_ofLoop (stabilizeLoop p) u
  have h6 : a = Fin.append (Fin.init a) fun _ : Fin 1 => a (Fin.last (d + 1)) := by
    rw [Fin.append_right_eq_snoc, Fin.snoc_init_self]
  rw [h2, extend_coe] at h4
  rw [hu, extend_coe, h3, h1] at h5
  have h7 : lead (d + 1 + 1) (a, x) =
      lead (d + 1) (Fin.init a, trivDir (a (Fin.last (d + 1)), x)) := by
    conv_lhs => rw [h6]
    exact lead_append (d + 1) _ _ x
  obtain h | ⟨b, h⟩ := (ofLoop p).eq_infty_or (Fin.init a)
  · rw [← h4, h] at h5
    rw [h7, stableLoop, stableLoop, act_infty h, ← h7]
    exact act_infty h5 x
  · rw [← h4, h] at h5
    rw [h7, stableLoop, stableLoop, act_coe h, ← h7, act_coe h5]
    exact congrArg OnePoint.some (lead_append e b _ x)

end ComplementaryLemmas.EquivariantStems
