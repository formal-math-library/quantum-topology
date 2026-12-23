/-
Normal loops on the cusps as closed curves cutting off corners.
-/
import Canon.Lemmas.KnotResurgence.SimpleLoops

/-!
# Normal loops are the closed curves that cut off one corner of each triangle

A closed curve on the cusps runs monotonically when it consists of arcs in truncation triangles,
each from the inside of one side to the inside of another and otherwise inside the triangle, and
passes from each triangle to the one on the other side.  The corners that such a curve cuts off
are exactly those of a normal loop (`Checks.KnotResurgence.exists_cutsOff_iff`): two consecutive
arcs lie in glued triangles because their common point, inside a side, lies in no third one.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace Checks.KnotResurgence

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The closed curve `γ` **cuts off the corners** `c`: on each of its equal time intervals it is an
arc in the truncation triangle at the vertex `π 0` of the tetrahedron `t`, where `c i = (t, π)`.
The arc runs from the side opposite to `π 2` to the side opposite to `π 3` and meets no side at any
other time, and its end is the beginning of the next arc on the other side of that side. -/
def CutsOff {x : M} (γ : Path x x) (n : ℕ) (c : Fin (n + 1) → T.Tet × Equiv.Perm (Fin 4)) : Prop :=
  ∃ arc : ∀ i, C(I, truncatedTetrahedron (T.ideal (c i).1)),
    (∀ (i : Fin (n + 1)) (s : I), γ.extend (((i : ℕ) + (s : ℝ)) / (n + 1)) =
      T.homeo (Quot.mk _ ⟨(c i).1, arc i s⟩)) ∧
    ∀ i, T.ideal (c i).1 ((c i).2 0) ∧
      (∀ s, (arc i s : Fin 4 → ℝ) ((c i).2 0) = 2 / 3) ∧
      (∀ s a, (arc i s : Fin 4 → ℝ) a = 0 ↔ s = 0 ∧ a = (c i).2 2 ∨ s = 1 ∧ a = (c i).2 3) ∧
      (⟨(c (i + 1)).1, arc (i + 1) 0⟩ : Σ t, truncatedTetrahedron (T.ideal t)) ≠
        ⟨(c i).1, arc i 1⟩

/-- At the end of an arc the curve is at the beginning of the next one. -/
theorem extend_end {x : M} (γ : Path x x) {n : ℕ} (i : Fin (n + 1)) :
    γ.extend (((i : ℕ) + ((1 : I) : ℝ)) / (n + 1)) =
      γ.extend ((((i + 1 : Fin (n + 1)) : ℕ) + ((0 : I) : ℝ)) / (n + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases eq_or_ne i (Fin.last n) with rfl | h
  · simp [hn]
  · simp [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)]

variable {T}

/-- **Normal loops are the closed curves of the source.** A sequence of corners `(t, π)` is that of
a normal loop exactly when a closed curve `γ` cuts off these corners: on each of its equal time
intervals it is an arc in the truncation triangle at the vertex `π 0` of `t`, from the side opposite
to `π 2` to the side opposite to `π 3` and otherwise inside the triangle, and the end of an arc is
the beginning of the next one on the other side of that side. -/
theorem exists_cutsOff_iff {n : ℕ} {c : Fin (n + 1) → T.Tet × Equiv.Perm (Fin 4)} :
    (∃ (x : M) (γ : Path x x) (arc : ∀ i, C(I, truncatedTetrahedron (T.ideal (c i).1))),
      (∀ (i : Fin (n + 1)) (s : I), γ.extend (((i : ℕ) + (s : ℝ)) / (n + 1)) =
        T.homeo (Quot.mk _ ⟨(c i).1, arc i s⟩)) ∧
      ∀ i, T.ideal (c i).1 ((c i).2 0) ∧
        (∀ s, (arc i s : Fin 4 → ℝ) ((c i).2 0) = 2 / 3) ∧
        (∀ s a, (arc i s : Fin 4 → ℝ) a = 0 ↔ s = 0 ∧ a = (c i).2 2 ∨ s = 1 ∧ a = (c i).2 3) ∧
        (⟨(c (i + 1)).1, arc (i + 1) 0⟩ : Σ t, truncatedTetrahedron (T.ideal t)) ≠
          ⟨(c i).1, arc i 1⟩) ↔
      ∃ L : T.CuspLoop, (⟨L.n, L.step⟩ : Σ n : ℕ, Fin (n + 1) → T.Tet × Equiv.Perm (Fin 4)) =
        ⟨n, c⟩ := by
  constructor
  · rintro ⟨x, γ, arc, hγ, h⟩
    have key : ∀ i, ((c (i + 1)).1, (c (i + 1)).2 2) = T.neighbourSide (c i).1 ((c i).2 3) ∧
        (c (i + 1)).2 0 = T.gluingPerm (c i).1 ((c i).2 3) ((c i).2 0) := by
      intro i
      obtain ⟨-, hv, h0, hne⟩ := h i
      obtain ⟨-, hv', h0', -⟩ := h (i + 1)
      have hd : ∀ a, (arc i 1 : Fin 4 → ℝ) a = 0 → a = (c i).2 3 := fun a ha =>
        ((h0 1 a).1 ha).elim (fun h => absurd h.1 one_ne_zero) And.right
      rcases eq_or_eq_neighbour_of_mk_eq hd
        (T.homeo.injective ((hγ i 1).symm.trans ((extend_end γ i).trans (hγ (i + 1) 0))))
        with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have ext : ∀ p q : Σ t, truncatedTetrahedron (T.ideal t), p.1 = q.1 →
            (p.2 : Fin 4 → ℝ) = q.2 → p = q := by
          rintro ⟨t, p⟩ ⟨_, q⟩ rfl h
          exact congrArg _ (Subtype.ext h)
        exact absurd (ext _ _ e1 e2) hne
      · have e3 : ∀ a, (arc (i + 1) 0 : Fin 4 → ℝ) a =
            (arc i 1 : Fin 4 → ℝ) ((T.gluingPerm (c i).1 ((c i).2 3)).symm a) := congrFun e2
        refine ⟨Prod.ext e1 ?_, ?_⟩
        · rw [← T.gluingPerm_apply_self, ← Equiv.symm_apply_eq]
          exact hd _ ((e3 _).symm.trans ((h0' 0 _).2 (.inl ⟨rfl, rfl⟩)))
        · rw [← Equiv.symm_apply_eq]
          by_contra hab
          have hs := Finset.add_le_sum (fun a _ => (arc i 1).2.1.1 a) (Finset.mem_univ _)
            (Finset.mem_univ _) hab
          rw [(arc i 1).2.1.2, ← e3, hv' 0, hv 1] at hs
          norm_num at hs
    exact ⟨⟨n, c, fun i => (h i).1, fun i => (key i).1, fun i => (key i).2⟩, rfl⟩
  · rintro ⟨L, hL⟩
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hL
    obtain rfl := eq_of_heq hc
    obtain ⟨x, γ, hγ⟩ := L.exists_isRealization
    have h0 : ∀ (π : Equiv.Perm (Fin 4)) (s : I) a, CuspLoop.segmentPoint π s a = 0 ↔
        s = 0 ∧ a = π 2 ∨ s = 1 ∧ a = π 3 := fun π s a => by
      obtain ⟨j, rfl⟩ := π.surjective a
      fin_cases j <;> simp [CuspLoop.segmentPoint, sub_eq_zero, eq_comm (a := (1 : ℝ))]
    refine ⟨x, γ, fun i => ⟨fun s => ⟨CuspLoop.segmentPoint (L.step i).2 s,
      CuspLoop.segmentPoint_mem _ _ _⟩, ?_⟩, hγ, fun i => ⟨L.ideal_step i, fun s => ?_,
        fun s => h0 _ s, fun e => ?_⟩⟩
    · refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
      obtain ⟨j, rfl⟩ := (L.step i).2.surjective a
      fin_cases j <;> simp [CuspLoop.segmentPoint] <;> fun_prop
    · simp [CuspLoop.segmentPoint]
    · have e' := Prod.ext_iff.1 (congrArg (fun p => (p.1, (p.2 : Fin 4 → ℝ))) e)
      have e2 := (h0 (L.step i).2 1 ((L.step (i + 1)).2 2)).1
        ((congrFun e'.2 _).symm.trans ((h0 _ 0 _).2 (.inl ⟨rfl, rfl⟩)))
      exact T.neighbourSide_ne (L.step i).1 ((L.step i).2 3) ((L.tet_step_succ i).symm.trans
        (Prod.ext e'.1 (e2.elim (fun h => absurd h.1 one_ne_zero) And.right)))

end Checks.KnotResurgence
