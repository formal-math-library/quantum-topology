import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.OneStar

/-!
# Coordinates with other numbers for the vertices

The barycentric coordinates of one `C¹` triangulation in two numberings of the vertices are linked
by deformations and exchanges: the vertices get new numbers one after the other, and a vertex with a
new number is a starring at this vertex.

## Main results

* `Manifold.AreLinked.of_append`: functions which vanish everywhere may be left out.
* `TriangulationB.IsOfClass.areLinked_of_renumbering`: the coordinates in two numberings are linked.
-/

open Set Filter Topology Module Manifold
open DefectTQFT (coordinates)
open scoped ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Set M}

theorem areJoined_comp_cast {N N' : ℕ} (h : N' = N) {F F' : M → Fin N → ℝ} :
    AreJoined I U (fun x => F x ∘ Fin.cast h) (fun x => F' x ∘ Fin.cast h) ↔
      AreJoined I U F F' := by
  subst h
  rfl

theorem append_append_zero {N m k : ℕ} (y : Fin N → ℝ) :
    Fin.append (Fin.append y (0 : Fin m → ℝ)) (0 : Fin k → ℝ) =
      Fin.append y (0 : Fin (m + k) → ℝ) ∘ Fin.cast (Nat.add_assoc N m k) := by
  rw [Fin.append_assoc]
  congr 2
  ext i
  induction i using Fin.addCases <;> simp

/-- Functions which vanish everywhere may be left out. -/
theorem AreLinked.of_append {N m : ℕ} {F F' : M → Fin N → ℝ}
    (h : AreLinked I U (fun x => Fin.append (F x) (0 : Fin m → ℝ)) fun x => Fin.append (F' x) 0) :
    AreLinked I U F F' := by
  obtain ⟨k₀, h⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨m + k₀, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le hk)
  simpa only [append_append_zero, areJoined_comp_cast] using h k (Nat.le_of_add_le_add_left hk)

end Manifold

namespace TriangulationB

section

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {N : ℕ}
  {e e' : Fin T.numVertices → Fin N}

theorem coordinatesIn_eq_sum (he : Function.Injective e) (y : M) :
    T.coordinatesIn e y = ∑ v, coordinates T y v • Pi.single (e v) 1 := by
  ext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ range e
  · obtain ⟨w, rfl⟩ := hi
    rw [coordinatesIn_apply he, Finset.sum_eq_single w] <;>
      simp +contextual [he.eq_iff, eq_comm]
  · rw [coordinatesIn_eq_zero hi, Finset.sum_eq_zero fun v _ => ?_]
    simp [show i ≠ e v from fun h => hi ⟨v, h.symm⟩]

theorem coordinatesIn_sub (he : Function.Injective e) (he' : Function.Injective e')
    {S : Finset (Fin T.numVertices)} (h : ∀ v ∉ S, e' v = e v) (y : M) :
    T.coordinatesIn e' y - T.coordinatesIn e y =
      ∑ v ∈ S, coordinates T y v • (Pi.single (e' v) 1 - Pi.single (e v) 1) := by
  rw [coordinatesIn_eq_sum he', coordinatesIn_eq_sum he, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (Finset.sum_subset S.subset_univ fun v _ hv => ?_).symm
  rw [h v hv, sub_self, smul_zero]

/-- The height over a vertex is the coordinate of this vertex. -/
theorem height_eq_coordinates {x : M} {v : Fin T.numVertices}
    (hx : coordinates T x = Pi.single v 1) (y : M) : height T x y = coordinates T y v := by
  refine eq_of_forall_le_iff fun t => le_height_iff.trans ?_
  rw [hx]
  refine ⟨fun h => by simpa using h v, fun h i => ?_⟩
  rcases eq_or_ne i v with rfl | hi
  · simpa using h
  · simpa [hi] using coordinates_nonneg y i

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {T : TriangulationB M} {N : ℕ}
  {e e' : Fin T.numVertices → Fin N} {U : Set M} {F : M → Fin N → ℝ}

/-- The vertex `v` gets a number that was not used before. -/
theorem IsOfClass.areLinked_of_eq (hT : T.IsOfClass I 1) (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (he : Function.Injective e) (he' : Function.Injective e') {v : Fin T.numVertices}
    (hv : e' v ∉ range e) (hne : ∀ w ≠ v, e' w = e w)
    (hvU : closure {y | 0 < coordinates T y v} ⊆ U) (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) :
    AreLinked I U F fun y =>
      F y + coordinates T y v • (Pi.single (e' v) 1 - Pi.single (e v) 1) := by
  obtain ⟨x, hx⟩ := exists_coordinates_eq (T.singleton_mem v) (y := Pi.single v 1)
    ⟨single_mem_stdSimplex ℝ v, fun w hw => Pi.single_eq_of_ne (by simpa using hw) 1⟩
  have hh := height_eq_coordinates hx
  have hex : T.coordinatesIn e x = Pi.single (e v) 1 := by
    rw [coordinatesIn_eq_sum he, hx, Finset.sum_eq_single v] <;> simp +contextual
  have h := hT.areLinked_of_star hT (x := x) (hUI (hvU (subset_closure (by simp [hx])))) he he' hv
    ?_ hU hUI (by simpa only [hh] using hvU) hF
  · simpa only [hh, hex, smul_sub, sub_add_eq_add_sub, add_sub_assoc] using h
  · intro y
    have := coordinatesIn_sub he he' (S := {v}) (fun w hw => hne w (by simpa using hw)) y
    rw [Finset.sum_singleton, sub_eq_iff_eq_add'] at this
    rw [this, hh, hex, smul_sub, sub_add_eq_add_sub, add_sub_assoc]

theorem castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (k : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n k :=
  Fin.ne_of_val_ne (i.2.trans_le (Nat.le_add_right n k)).ne

/-- Some vertices get new numbers, one after the other. -/
theorem IsOfClass.areLinked_append (hT : T.IsOfClass I 1) (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (he : Function.Injective e) (hF : ∀ y ∈ U, F y = T.coordinatesIn e y)
    (S : Finset (Fin T.numVertices)) (hS : ∀ v ∈ S, closure {y | 0 < coordinates T y v} ⊆ U) :
    AreLinked I U (fun y => Fin.append (F y) 0) fun y => Fin.append (F y) 0 +
      ∑ v ∈ S, coordinates T y v •
        (Pi.single (Fin.natAdd N v) 1 - Pi.single (Fin.castAdd T.numVertices (e v)) 1) := by
  induction S using Finset.induction_on with
  | empty => simpa using .refl _
  | insert v S hv ih =>
    refine (ih fun w hw => hS w (Finset.mem_insert_of_mem hw)).trans ?_
    have key (S : Finset (Fin T.numVertices)) : ∃ f : Fin T.numVertices → Fin (N + T.numVertices),
        Function.Injective f ∧ (∀ v ∈ S, f v = Fin.natAdd N v) ∧
          ∀ v ∉ S, f v = Fin.castAdd T.numVertices (e v) := by
      refine ⟨fun v => if v ∈ S then Fin.natAdd N v else Fin.castAdd T.numVertices (e v),
        fun v w h => ?_, fun v hv => if_pos hv, fun v hv => if_neg hv⟩
      dsimp only at h
      split_ifs at h
      · exact Fin.natAdd_injective _ _ h
      · exact absurd h.symm (castAdd_ne_natAdd _ _)
      · exact absurd h (castAdd_ne_natAdd _ _)
      · exact he (Fin.castAdd_injective _ _ h)
    obtain ⟨f, hf, hf1, hf2⟩ := key S
    obtain ⟨f', hf', hf1', hf2'⟩ := key (insert v S)
    have h := hT.areLinked_of_eq hU hUI hf hf' (v := v) ?_ (fun w hw => ?_)
      (hS v (Finset.mem_insert_self v S)) (F := fun y => Fin.append (F y) 0 +
        ∑ v ∈ S, coordinates T y v • (Pi.single (Fin.natAdd N v) 1 -
          Pi.single (Fin.castAdd T.numVertices (e v)) 1)) fun y hy => ?_
    · convert h using 2 with y
      rw [Finset.sum_insert hv, hf1' v (Finset.mem_insert_self v S), hf2 v hv, add_assoc,
        add_comm (Finset.sum _ _)]
    · rintro ⟨w, hw⟩
      rw [hf1' v (Finset.mem_insert_self v S)] at hw
      by_cases hwS : w ∈ S
      · rw [hf1 w hwS] at hw
        exact hv (Fin.natAdd_injective _ _ hw ▸ hwS)
      · exact castAdd_ne_natAdd _ _ ((hf2 w hwS).symm.trans hw)
    · by_cases hwS : w ∈ S
      · rw [hf1 w hwS, hf1' w (Finset.mem_insert_of_mem hwS)]
      · rw [hf2 w hwS, hf2' w (by simp [hw, hwS])]
    · rw [hF y hy, ← coordinatesIn_append he, eq_comm, ← sub_eq_iff_eq_add',
        coordinatesIn_sub ((Fin.castAdd_injective N _).comp he) hf hf2]
      exact Finset.sum_congr rfl fun v hv => by rw [hf1 v hv, Function.comp_apply]

/-- The coordinates of one triangulation in two numberings of the vertices are linked. -/
theorem IsOfClass.areLinked_of_renumbering (hT : T.IsOfClass I 1) (hU : IsOpen U)
    (hUI : U ⊆ I.interior M) (he : Function.Injective e) (he' : Function.Injective e')
    (h : ∀ v, e v ≠ e' v → closure {y | 0 < coordinates T y v} ⊆ U)
    (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) :
    AreLinked I U F fun y => F y - T.coordinatesIn e y + T.coordinatesIn e' y := by
  set S : Finset (Fin T.numVertices) := Finset.univ.filter fun v => e v ≠ e' v with hS
  have hSU (v) (hv : v ∈ S) := h v (Finset.mem_filter.1 hv).2
  refine .of_append ((hT.areLinked_append hU hUI he hF S hSU).trans ?_)
  have h := (hT.areLinked_append hU hUI he' (F := fun y => F y - T.coordinatesIn e y +
    T.coordinatesIn e' y) (fun y hy => by rw [hF y hy]; abel) S hSU).symm
  convert h using 2 with y
  rw [sub_add_eq_add_sub, add_sub_assoc,
    coordinatesIn_sub he he' (S := S) (fun v hv => by simpa [hS, eq_comm] using hv)]
  ext i
  induction i using Fin.addCases with
  | left i =>
    rw [Pi.add_apply, Pi.add_apply, Fin.append_left, Fin.append_left, Pi.add_apply, add_assoc,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    simp [Pi.single_apply, castAdd_ne_natAdd, mul_sub]
    ring
  | right i => simp [Pi.single_apply, (castAdd_ne_natAdd _ _).symm]

end TriangulationB
