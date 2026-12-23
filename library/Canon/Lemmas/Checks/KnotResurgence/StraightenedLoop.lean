/-
Simple normal curves on the cusps are straightened in every truncation triangle.
-/
import Canon.Lemmas.Checks.KnotResurgence.CuspLoop
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.KnotResurgence.JoinedChords
import Canon.Lemmas.Manifold3.EquivariantSphere.TriangleStraighten
import Canon.Lemmas.Topology.CyclicConcat

/-!
# Simple normal curves made straight

The simple curves of a normal loop are taken straight in every truncation triangle.  This is no
restriction: a simple closed curve that cuts off the corners of the loop crosses every triangle in
disjoint arcs, and the chords of disjoint arcs are disjoint, because a homeomorphism of the triangle
that fixes its sides makes the arcs straight.  The arcs move straight to their chords, so the two
curves are homotopic on the cusps.

## Main results

* `Checks.KnotResurgence.exists_isSimpleRealization_homotopy`: the simple curve made straight.
* `Checks.KnotResurgence.exists_isSimpleRealization_iff`: the loops of simple normal curves.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set
open scoped unitInterval

namespace Checks.KnotResurgence

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The points of a chord on the sides of its triangle are its ends. -/
theorem chordPoint_eq_zero_iff (π : Equiv.Perm (Fin 4)) (a b : Ioo (0 : ℝ) 1) (s : I) (c : Fin 4) :
    chordPoint π a b s c = 0 ↔ s = 0 ∧ c = π 2 ∨ s = 1 ∧ c = π 3 := by
  obtain ⟨j, rfl⟩ := π.surjective c
  have h1 : 1 - (1 - (s : ℝ)) * a - s * b ≠ 0 := by
    have h := (convex_Ioo (0 : ℝ) 1 a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)).2
    simp only [smul_eq_mul] at h
    linarith
  fin_cases j <;> simp [chordPoint, h1, a.2.1.ne', b.2.1.ne', sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- A simple curve of a normal loop cuts off the corners of the loop. -/
theorem cutsOff_of_isSimpleRealization {L : T.CuspLoop} {x : M} {γ : Path x x}
    (h : L.IsSimpleRealization γ) : CutsOff T γ L.n L.step := by
  obtain ⟨-, a, b, hγ⟩ := h
  refine ⟨fun i => ⟨fun s => ⟨chordPoint (L.step i).2 (a i) (b i) s, chordPoint_mem _ _ _ s _⟩, ?_⟩,
    hγ, fun i => ⟨L.ideal_step i, fun s => (chordPoint_apply _ _ _ s _).1.2 rfl, fun s =>
      chordPoint_eq_zero_iff _ _ _ s, fun e => ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
    obtain ⟨j, rfl⟩ := (L.step i).2.surjective c
    fin_cases j <;> simp [chordPoint] <;> fun_prop
  · have e' := Prod.ext_iff.1 (congrArg (fun p => (p.1, (p.2 : Fin 4 → ℝ))) e)
    have e2 := (chordPoint_eq_zero_iff _ _ _ 1 ((L.step (i + 1)).2 2)).1
      ((congrFun e'.2 _).symm.trans ((chordPoint_eq_zero_iff _ _ _ 0 _).2 (.inl ⟨rfl, rfl⟩)))
    exact T.neighbourSide_ne (L.step i).1 ((L.step i).2 3) ((L.tet_step_succ i).symm.trans
      (Prod.ext e'.1 (e2.elim (fun h => absurd h.1 one_ne_zero) And.right)))

/-- **Chords of disjoint arcs.** Two arcs in a truncation triangle which do not meet, each from the
inside of one side to the inside of another one, have chords that do not meet. -/
theorem disjoint_segment_of_arcs {J : Fin 4 → Prop} {a : Fin 4}
    {f : Bool → C(I, truncatedTetrahedron J)} (hinj : ∀ i, Function.Injective (f i))
    (ha : ∀ i s, (f i s : Fin 4 → ℝ) a = 2 / 3)
    (hz : ∀ i s, (∃ c, (f i s : Fin 4 → ℝ) c = 0) ↔ s = 0 ∨ s = 1)
    (hret : ∀ i c, (f i 0 : Fin 4 → ℝ) c = 0 → (f i 1 : Fin 4 → ℝ) c ≠ 0)
    (hdisj : ∀ s s', f false s ≠ f true s') :
    Disjoint (segment ℝ (f false 0 : Fin 4 → ℝ) (f false 1))
      (segment ℝ (f true 0 : Fin 4 → ℝ) (f true 1)) := by
  -- the barycentric coordinates of the triangle
  let τ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    { toFun := fun v c => if c = a then 0 else 3 * v c
      map_add' := fun v w => funext fun c => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r v => funext fun c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hτ (v : Fin 4 → ℝ) {c : Fin 4} (hc : c ≠ a) : τ v c = 3 * v c := if_neg hc
  have hτa (v : Fin 4 → ℝ) : τ v a = 0 := if_pos rfl
  have hne (i s) {c : Fin 4} (h : (f i s : Fin 4 → ℝ) c = 0) : c ≠ a := by
    rintro rfl
    rw [ha] at h
    norm_num at h
  have hcell (i s) : τ (f i s) ∈ EquivariantSphere.cell (Finset.univ.erase a) := by
    refine ⟨fun c hc => ?_, fun c => ?_, ?_⟩
    · obtain rfl : c = a := by simpa using hc
      exact hτa _
    · by_cases h : c = a
      · rw [h, hτa]
      · rw [hτ _ h]
        exact mul_nonneg (by norm_num) ((f i s).2.1.1 c)
    · have h := (f i s).2.1.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha] at h
      rw [Finset.sum_congr rfl fun c hc => hτ _ (Finset.ne_of_mem_erase hc), ← Finset.mul_sum]
      linarith
  have hτinj {i j s s'} (h : τ (f i s) = τ (f j s')) : f i s = f j s' :=
    Subtype.ext (funext fun c => by
      by_cases hc : c = a
      · rw [hc, ha, ha]
      · have := congrFun h c
        rw [hτ _ hc, hτ _ hc] at this
        linarith)
  let γ : Bool → ℝ → Fin 4 → ℝ := fun i t => τ (f i (projIcc 0 1 zero_le_one t))
  have h0 (i) : γ i 0 = τ (f i 0) := by simp [γ]
  have h1 (i) : γ i 1 = τ (f i 1) := by simp [γ]
  obtain ⟨φ, hφ, -, -, hseg⟩ := EquivariantSphere.exists_triangle_straightening
    (F := Finset.univ.erase a) (by simp) (γ := γ)
    (fun i => by
      refine (Continuous.comp ?_ (continuous_subtype_val.comp
        ((f i).continuous.comp continuous_projIcc))).continuousOn
      exact τ.continuous_of_finiteDimensional)
    (fun i s hs t ht h => by
      have h := hinj i (hτinj h)
      rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht, Subtype.mk.injEq] at h)
    (fun i t _ => hcell i _)
    (fun i t ht => by
      have h : (∃ v ∈ Finset.univ.erase a, γ i t v = 0) ↔ t = 0 ∨ t = 1 := by
        have h := hz i ⟨t, ht⟩
        rw [Subtype.ext_iff, Subtype.ext_iff] at h
        refine Iff.trans ⟨fun ⟨v, hv, e⟩ => ⟨v, ?_⟩, fun ⟨v, e⟩ => ⟨v, ?_, ?_⟩⟩ h
        · have e : τ (f i (projIcc 0 1 zero_le_one t)) v = 0 := e
          rw [hτ _ (Finset.ne_of_mem_erase hv), projIcc_of_mem _ ht] at e
          linarith
        · exact Finset.mem_erase.2 ⟨hne _ _ e, Finset.mem_univ v⟩
        · show τ (f i (projIcc 0 1 zero_le_one t)) v = 0
          rw [hτ _ (hne _ _ e), projIcc_of_mem _ ht, e, mul_zero]
      exact ⟨fun hr => h.1 hr.2, fun hr => ⟨hcell i _, h.2 hr⟩⟩)
    (fun i v hv => by
      rw [h0, h1, hτ _ (Finset.ne_of_mem_erase hv), hτ _ (Finset.ne_of_mem_erase hv)]
      intro h h'
      exact hret i v (by linarith) (by linarith))
    (fun i j hij => disjoint_left.2 fun _ ⟨s, _, hs⟩ ⟨t, _, ht⟩ => by
      have h := hτinj (hs.trans ht.symm)
      cases i <;> cases j
      exacts [hij rfl, hdisj _ _ h, hdisj _ _ h.symm, hij rfl])
  have him (i : Bool) : τ '' segment ℝ (f i 0 : Fin 4 → ℝ) (f i 1) = φ '' (γ i '' Icc 0 1) := by
    rw [hseg, h0, h1]
    exact image_segment ℝ τ.toAffineMap _ _
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := him false ▸ mem_image_of_mem τ hy
  obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := him true ▸ mem_image_of_mem τ hy'
  exact hdisj _ _ (hτinj (hφ.injOn (hcell _ _) (hcell _ _) (e.trans e'.symm)))

/-- **A simple normal curve is made straight.** A simple closed curve that cuts off the corners of a
normal loop is freely homotopic to a simple curve of the loop, which is straight in every truncation
triangle: inside the triangles, off their corners and through the same points of the sides. -/
theorem exists_isSimpleRealization_homotopy {L : T.CuspLoop} {x : M} {γ : Path x x}
    (hinj : InjOn γ {s | (s : ℝ) < 1}) (h : CutsOff T γ L.n L.step) :
    ∃ (y : M) (δ : Path y y) (H : C(I × Circle, M)), L.IsSimpleRealization δ ∧
      (∀ s : I, H (0, Circle.exp (2 * Real.pi * s)) = γ s) ∧
      (∀ s : I, H (1, Circle.exp (2 * Real.pi * s)) = δ s) ∧
      (∀ (i : Fin (L.n + 1)) (u : I), H (u, Circle.exp (2 * Real.pi * time i 0)) = γ (time i 0)) ∧
      ∀ p, ∃ (t : T.Tet) (v : truncatedTetrahedron (T.ideal t)) (a b : Fin 4), T.ideal t a ∧
        v.1 a = 2 / 3 ∧ (∀ c, v.1 c = 0 → c = b) ∧ H p = T.homeo (Quot.mk _ ⟨t, v⟩) := by
  obtain ⟨arc, hγ, harc⟩ := h
  have hγ' (i : Fin (L.n + 1)) (s : I) :
      γ (time i s) = T.homeo (Quot.mk _ ⟨(L.step i).1, arc i s⟩) :=
    (Path.extend_apply γ (time i s).2).symm.trans (hγ i s)
  have hsum (i : Fin (L.n + 1)) (s : I) : (arc i s).1 ((L.step i).2 1) +
      (arc i s).1 ((L.step i).2 2) + (arc i s).1 ((L.step i).2 3) = 1 / 3 := by
    have h := (arc i s).2.1.2
    rw [← Equiv.sum_comp (L.step i).2, Fin.sum_univ_four, (harc i).2.1] at h
    linarith
  have hpos (i : Fin (L.n + 1)) (s : I) (j : Fin 4) (hj : ¬(s = 0 ∧ j = 2 ∨ s = 1 ∧ j = 3)) :
      0 < (arc i s).1 ((L.step i).2 j) := by
    refine ((arc i s).2.1.1 _).lt_of_ne fun e => hj ?_
    simpa using ((harc i).2.2.1 s _).1 e.symm
  have hzero (i : Fin (L.n + 1)) : (arc i 0).1 ((L.step i).2 2) = 0 ∧
      (arc i 1).1 ((L.step i).2 3) = 0 :=
    ⟨((harc i).2.2.1 0 _).2 (.inl ⟨rfl, rfl⟩), ((harc i).2.2.1 1 _).2 (.inr ⟨rfl, rfl⟩)⟩
  let a : Fin (L.n + 1) → Ioo (0 : ℝ) 1 := fun i => ⟨3 * (arc i 0).1 ((L.step i).2 3),
    mul_pos three_pos (hpos i 0 3 (by simp)), by
      linarith [hsum i 0, (hzero i).1, hpos i 0 1 (by simp)]⟩
  let b : Fin (L.n + 1) → Ioo (0 : ℝ) 1 := fun i => ⟨3 * (arc i 1).1 ((L.step i).2 2),
    mul_pos three_pos (hpos i 1 2 (by simp)), by
      linarith [hsum i 1, (hzero i).2, hpos i 1 1 (by simp)]⟩
  -- the chord is the segment between the ends of the arc
  have hchord (i : Fin (L.n + 1)) (s : I) : chordPoint (L.step i).2 (a i) (b i) s =
      (1 - (s : ℝ)) • (arc i 0).1 + (s : ℝ) • (arc i 1).1 := by
    funext c
    obtain ⟨j, rfl⟩ := (L.step i).2.surjective c
    have e0 := (harc i).2.1 0
    have e1 := (harc i).2.1 1
    have s0 := hsum i 0
    have s1 := hsum i 1
    obtain ⟨z0, z1⟩ := hzero i
    rw [z0] at s0
    rw [z1] at s1
    fin_cases j <;> simp [chordPoint, a, b, e0, e1, z0, z1]
    · ring
    · linear_combination (-(1 - (s : ℝ))) * s0 - (s : ℝ) * s1
    · ring
    · ring
  -- the curve returns only at its end
  have hend (i : Fin (L.n + 1)) : γ (time i 1) = γ (time (i + 1) 0) :=
    (Path.extend_apply γ (time i 1).2).symm.trans
      ((extend_end γ i).trans (Path.extend_apply γ (time (i + 1) 0).2))
  have hne : ∀ i j s s', i ≠ j → (⟨(L.step i).1, arc i s⟩ :
      Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) ≠ ⟨(L.step j).1, arc j s'⟩ := by
    intro i j s s' hij e
    have hnrm (i : Fin (L.n + 1)) (s : I) : ∃ (i' : Fin (L.n + 1)) (s' : I), (s' : ℝ) < 1 ∧
        γ (time i s) = γ (time i' s') ∧ (i' = i ∧ s' = s ∨ s = 1 ∧ i' = i + 1 ∧ s' = 0) := by
      rcases s.2.2.lt_or_eq with hs | hs
      · exact ⟨i, s, hs, rfl, .inl ⟨rfl, rfl⟩⟩
      · obtain rfl : s = 1 := Subtype.ext hs
        exact ⟨i + 1, 0, by simp, hend i, .inr ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨i', u, hu, hi, hi'⟩ := hnrm i s
    obtain ⟨j', v, hv, hj, hj'⟩ := hnrm j s'
    have e' : γ (time i s) = γ (time j s') :=
      (hγ' i s).trans ((congrArg (fun p => T.homeo (Quot.mk _ p)) e).trans (hγ' j s').symm)
    obtain ⟨rfl, rfl⟩ := time_inj hu hv
      (hinj (time_lt_one hu) (time_lt_one hv) (hi.symm.trans (e'.trans hj)))
    rcases hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hj' with ⟨rfl, hs⟩ | ⟨rfl, h, hs⟩
    · exact hij rfl
    · subst h hs
      exact (harc j).2.2.2 e
    · subst hs
      exact (harc i).2.2.2 e.symm
    · exact hij (add_right_cancel h)
  have harcinj (i : Fin (L.n + 1)) {s s' : I} (e : (arc i s).1 = (arc i s').1) : s = s' := by
    have key : ∀ {s s' : I}, (arc i s).1 = (arc i s').1 → s = 1 → s' = 1 := fun {s s'} e h =>
      (((harc i).2.2.1 s' _).1 (e ▸ ((harc i).2.2.1 s _).2 (.inr ⟨h, rfl⟩))).elim
        (fun h => absurd ((L.step i).2.injective h.2) (by decide)) And.left
    by_cases h : s = 1
    · rw [h, key e h]
    · have h' : s' ≠ 1 := fun h' => h (key e.symm h')
      refine (time_inj (i := i) (j := i) (unitInterval.lt_one_iff_ne_one.2 h)
        (unitInterval.lt_one_iff_ne_one.2 h') (hinj ?_ ?_ ?_)).2
      · exact time_lt_one (unitInterval.lt_one_iff_ne_one.2 h)
      · exact time_lt_one (unitInterval.lt_one_iff_ne_one.2 h')
      · rw [hγ', hγ', Subtype.ext e]
  have ext : ∀ p q : Σ t, truncatedTetrahedron (T.ideal t), p.1 = q.1 →
      (p.2 : Fin 4 → ℝ) = q.2 → p = q := by
    rintro ⟨t, p⟩ ⟨_, q⟩ rfl h
    exact congrArg _ (Subtype.ext h)
  -- the next arc begins across the side
  have hnext (i : Fin (L.n + 1)) : (arc (i + 1) 0).1 =
      (arc i 1).1 ∘ (T.gluingPerm (L.step i).1 ((L.step i).2 3)).symm := by
    have hd : ∀ c, (arc i 1).1 c = 0 → c = (L.step i).2 3 := fun c hc =>
      (((harc i).2.2.1 1 c).1 hc).elim (fun h => absurd h.1 one_ne_zero) And.right
    have e : Quot.mk (GlueStep T.side T.perm T.ideal) ⟨(L.step i).1, arc i 1⟩ =
        Quot.mk _ ⟨(L.step (i + 1)).1, arc (i + 1) 0⟩ :=
      T.homeo.injective ((hγ' i 1).symm.trans ((hend i).trans (hγ' (i + 1) 0)))
    rcases eq_or_eq_neighbour_of_mk_eq hd e with ⟨e1, e2⟩ | ⟨-, e2⟩
    · exact absurd (ext _ _ e1 e2) (harc i).2.2.2
    · exact e2
  have hjoin (i : Fin (L.n + 1)) : (a (i + 1) : ℝ) =
      if T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1
        then (b i : ℝ) else 1 - b i := by
    have h0 := L.vertex_step_succ i
    have h2 := L.gluingPerm_step_three i
    have e : (a (i + 1) : ℝ) = 3 * (arc i 1).1 ((T.gluingPerm (L.step i).1 ((L.step i).2 3)).symm
        ((L.step (i + 1)).2 3)) := congrArg (3 * ·) (congrFun (hnext i) _)
    have s1 := hsum i 1
    rw [(hzero i).2] at s1
    rw [e]
    generalize T.gluingPerm (L.step i).1 ((L.step i).2 3) = g at h0 h2 ⊢
    have hπ {j k : Fin 4} (h : j ≠ k) : (L.step (i + 1)).2 j ≠ (L.step (i + 1)).2 k :=
      (L.step (i + 1)).2.injective.ne h
    obtain ⟨k, hk⟩ := ((L.step i).2.trans g).surjective ((L.step (i + 1)).2 3)
    simp only [Equiv.trans_apply] at hk
    rw [← hk, g.symm_apply_apply]
    split_ifs with h1
    · fin_cases k
      · exact absurd (h0.trans hk) (hπ (by decide))
      · exact absurd (h1.symm.trans hk) (hπ (by decide))
      · rfl
      · exact absurd (h2.symm.trans hk) (hπ (by decide))
    · fin_cases k
      · exact absurd (h0.trans hk) (hπ (by decide))
      · show 3 * (arc i 1).1 ((L.step i).2 1) = 1 - 3 * (arc i 1).1 ((L.step i).2 2)
        linarith
      · obtain ⟨m, hm⟩ := (L.step (i + 1)).2.surjective (g ((L.step i).2 1))
        have hg {j k : Fin 4} (h : j ≠ k) : g ((L.step i).2 j) ≠ g ((L.step i).2 k) :=
          g.injective.ne ((L.step i).2.injective.ne h)
        fin_cases m
        · exact absurd (h0.symm.trans hm) (hg (by decide))
        · exact absurd hm.symm h1
        · exact absurd (h2.trans hm) (hg (by decide))
        · exact absurd (hk.trans hm) (hg (by decide))
      · exact absurd (h2.symm.trans hk) (hπ (by decide))
  have hdisj (i j s s') (ht : (L.step i).1 = (L.step j).1)
      (e : chordPoint (L.step i).2 (a i) (b i) s = chordPoint (L.step j).2 (a j) (b j) s') :
      i = j := by
    by_contra hij
    have h0 : (L.step i).2 0 = (L.step j).2 0 := (chordPoint_apply _ (a j) (b j) s' _).1.1
      (e ▸ (chordPoint_apply _ (a i) (b i) s _).1.2 rfl)
    have hJ : T.ideal (L.step j).1 = T.ideal (L.step i).1 := by rw [ht]
    let f : Bool → C(I, truncatedTetrahedron (T.ideal (L.step i).1)) := fun β =>
      if β then ⟨fun s => ⟨(arc j s).1, hJ ▸ (arc j s).2⟩, by fun_prop⟩ else arc i
    have hf (β : Bool) : ∃ k, (∀ s, (f β s).1 = (arc k s).1) ∧ (L.step k).2 0 = (L.step i).2 0 := by
      cases β
      exacts [⟨i, fun _ => rfl, rfl⟩, ⟨j, fun _ => rfl, h0.symm⟩]
    have hd := disjoint_segment_of_arcs (f := f) (a := (L.step i).2 0)
      (fun β s s' h => by
        obtain ⟨k, hk, -⟩ := hf β
        exact harcinj k ((hk s).symm.trans ((congrArg Subtype.val h).trans (hk s'))))
      (fun β s => by
        obtain ⟨k, hk, hk0⟩ := hf β
        rw [hk, ← hk0]
        exact (harc k).2.1 s)
      (fun β s => by
        obtain ⟨k, hk, -⟩ := hf β
        simp only [hk, (harc k).2.2.1]
        exact ⟨fun ⟨c, h⟩ => h.imp And.left And.left, fun h => h.elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩)
          fun h => ⟨_, .inr ⟨h, rfl⟩⟩⟩)
      (fun β c h h' => by
        obtain ⟨k, hk, -⟩ := hf β
        rw [hk, (harc k).2.2.1] at h h'
        have h2 : c = (L.step k).2 2 := h.elim And.right fun h => absurd h.1 zero_ne_one
        have h3 : c = (L.step k).2 3 := h'.elim (fun h => absurd h.1 one_ne_zero) And.right
        exact absurd ((L.step k).2.injective (h2.symm.trans h3)) (by decide))
      fun s s' h => hne i j s s' hij (ext _ _ ht (congrArg Subtype.val h))
    have m1 : chordPoint (L.step i).2 (a i) (b i) s ∈ segment ℝ (f false 0).1 (f false 1).1 :=
      ⟨1 - (s : ℝ), s, sub_nonneg.2 s.2.2, s.2.1, by ring, (hchord i s).symm⟩
    have m2 : chordPoint (L.step j).2 (a j) (b j) s' ∈ segment ℝ (f true 0).1 (f true 1).1 :=
      ⟨1 - (s' : ℝ), s', sub_nonneg.2 s'.2.2, s'.2.1, by ring, (hchord j s').symm⟩
    exact disjoint_left.1 hd m1 (e ▸ m2)
  obtain ⟨y, δ, hδ, hδ'⟩ := exists_injOn_of_chords L a b hjoin hdisj
  -- the arcs move straight to their chords
  have hmem (i : Fin (L.n + 1)) (q : I × I) : (1 - (q.1 : ℝ)) • (arc i q.2).1 + (q.1 : ℝ) •
      ((1 - (q.2 : ℝ)) • (arc i 0).1 + (q.2 : ℝ) • (arc i 1).1) ∈
        truncatedTetrahedron (T.ideal (L.step i).1) :=
    EdgeLoops.convex_truncatedTetrahedron _ (arc i q.2).2
      (hchord i q.2 ▸ chordPoint_mem _ _ _ _ _) (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  let f : Fin (L.n + 1) → C(I × I, M) := fun i =>
    ⟨fun q => T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨_, hmem i q⟩⟩),
      T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
        (Continuous.subtype_mk (by fun_prop) _)))⟩
  have hf0 (i : Fin (L.n + 1)) (u : I) : f i (u, 0) = γ (time i 0) := by
    rw [hγ']
    exact congrArg (fun v => T.homeo (Quot.mk _ ⟨(L.step i).1, v⟩))
      (Subtype.ext (by simp [← add_smul]))
  have hf1 (i : Fin (L.n + 1)) (u : I) : f i (u, 1) = γ (time i 1) := by
    rw [hγ']
    exact congrArg (fun v => T.homeo (Quot.mk _ ⟨(L.step i).1, v⟩))
      (Subtype.ext (by simp [← add_smul]))
  obtain ⟨H, hH⟩ := ComparisonTheorems.exists_cyclicConcat f fun i u => by rw [hf1, hend, hf0]
  refine ⟨y, δ, H, ⟨hδ, a, b, fun i s => (Path.extend_apply δ (time i s).2).trans (hδ' i s)⟩,
    fun s => ?_, fun s => ?_, fun i u => (hH i u 0).trans (hf0 i u), fun ⟨u, θ⟩ => ?_⟩
  · obtain ⟨i, s, rfl⟩ := exists_time_eq L s
    refine (hH i 0 s).trans (Eq.trans ?_ (hγ' i s).symm)
    exact congrArg (fun v => T.homeo (Quot.mk _ ⟨(L.step i).1, v⟩)) (Subtype.ext (by simp))
  · obtain ⟨i, s, rfl⟩ := exists_time_eq L s
    refine (hH i 1 s).trans (Eq.trans ?_ (hδ' i s).symm)
    exact congrArg (fun v => T.homeo (Quot.mk _ ⟨(L.step i).1, v⟩))
      (Subtype.ext (by simp [hchord]))
  · obtain ⟨s, -, rfl⟩ := Published3.exists_exp_eq θ
    obtain ⟨i, s, rfl⟩ := exists_time_eq L s
    refine ⟨(L.step i).1, ⟨_, hmem i (u, s)⟩, (L.step i).2 0, if s = 0 then (L.step i).2 2 else
      (L.step i).2 3, L.ideal_step i, ?_, fun c hc => ?_, hH i u s⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (harc i).2.1]
      ring
    · have h : s = 0 ∧ c = (L.step i).2 2 ∨ s = 1 ∧ c = (L.step i).2 3 := by
        dsimp only at hc
        rw [← hchord] at hc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
        have h1 := mul_nonneg (sub_nonneg.2 u.2.2) ((arc i s).2.1.1 c)
        have h2 := mul_nonneg u.2.1
          ((chordPoint_mem (L.step i).2 (a i) (b i) s (T.ideal (L.step i).1)).1.1 c)
        rcases mul_eq_zero.1 (le_antisymm (by linarith) h2) with h | h
        · rw [h] at hc
          exact ((harc i).2.2.1 s c).1 (by linarith)
        · exact (chordPoint_eq_zero_iff _ _ _ s c).1 h
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [if_pos h]
      · rw [if_neg (by rw [h]; exact one_ne_zero)]

/-- **The loops with a simple curve are those of the simple normal curves**, straight in the
triangles or not. -/
theorem exists_isSimpleRealization_iff (L : T.CuspLoop) :
    (∃ (x : M) (γ : Path x x), L.IsSimpleRealization γ) ↔
      ∃ (x : M) (γ : Path x x), InjOn γ {s | (s : ℝ) < 1} ∧ CutsOff T γ L.n L.step :=
  ⟨fun ⟨x, γ, h⟩ => ⟨x, γ, h.1, cutsOff_of_isSimpleRealization h⟩, fun ⟨_, _, hinj, h⟩ =>
    let ⟨y, δ, _, hδ, _⟩ := exists_isSimpleRealization_homotopy hinj h
    ⟨y, δ, hδ⟩⟩

end Checks.KnotResurgence

end
