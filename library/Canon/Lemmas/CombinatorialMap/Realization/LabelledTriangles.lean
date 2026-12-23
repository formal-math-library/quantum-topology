/-
The surface of a combinatorial map, glued from triangles with labelled sides.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Surface
import Canon.Surface.PuncturedTriangulation

/-!
# The surface of a combinatorial map as a surface glued from labelled triangles

The triangles of the barycentric subdivision of a combinatorial map have corners at a vertex, at the
middle of an edge and at the centre of a face. Counted in counterclockwise order they make a family
of triangles with labelled sides, and the space glued from these is the surface of the map.

## Main definitions and results

* `CombinatorialMapB.flagSide`: the labels of the sides.
* `CombinatorialMapB.closedRealizationHomeomorph`: the glued space is the surface of the map.
-/

open Surface

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- The corners of a triangle of the barycentric subdivision in counterclockwise order. -/
def flagCorner (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then 1 else Equiv.swap 0 1

theorem flagCorner_flagCorner : ∀ (b : Bool) (k : Fin 3), flagCorner b (flagCorner b k) = k := by
  decide

/-- The side opposite to a corner. -/
theorem flagCorner_add : ∀ (b : Bool) (i : Fin 3), flagCorner b (flagCorner b i + 1 + 2) = i := by
  decide

/-- Sides that lie opposite to the same corner are run through in opposite directions. -/
theorem flagCorner_eq : ∀ (b : Bool) (k l : Fin 3), flagCorner b (k + 2) = flagCorner (!b) (l + 2) →
    flagCorner b (k + 1) = flagCorner (!b) l ∧ flagCorner b k = flagCorner (!b) (l + 1) := by
  decide

/-- The label of a side of a triangle: the corner opposite to it and the dart of which the triangle
on the left is one of the two at the side. -/
def flagSide (x : D × Bool) (k : Fin 3) : Fin 3 × D :=
  (flagCorner x.2 (k + 2), if x.2 then x.1 else (M.flagChange (flagCorner x.2 (k + 2)) x).1)

variable {M}

theorem flagSide_flagChange {x : D × Bool} {i k l : Fin 3} (hk : flagCorner x.2 (k + 2) = i)
    (hl : flagCorner (!x.2) (l + 2) = i) : M.flagSide (M.flagChange i x) l = M.flagSide x k := by
  have h : (M.flagChange i x).2 = !x.2 := snd_flagChange i x
  obtain ⟨d, b⟩ := x
  simp only [flagSide, h, hk, hl]
  cases b
  · simp
  · simp [flagChange_flagChange]

/-- Two sides with the same label are one side or belong to neighbours. -/
theorem eq_or_eq_flagChange {x y : D × Bool} {k l : Fin 3} (h : M.flagSide x k = M.flagSide y l) :
    (x, k) = (y, l) ∨ y = M.flagChange (flagCorner x.2 (k + 2)) x ∧
      flagCorner x.2 (k + 2) = flagCorner (!x.2) (l + 2) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [← h1] at h2
  generalize hi : flagCorner x.2 (k + 2) = i at h1 h2
  have key : ∀ z : D × Bool, z.2 = false → ((M.flagChange i z).1, true) = M.flagChange i z :=
    fun z hz => Prod.ext rfl (by rw [snd_flagChange, hz]; rfl)
  obtain ⟨d, b⟩ := x
  obtain ⟨e, b'⟩ := y
  have hkl : b = b' → k = l := by
    rintro rfl
    exact add_right_cancel ((flagCorner b).injective (hi.trans h1))
  cases b <;> cases b'
  · left
    obtain rfl := hkl rfl
    have h3 : M.flagChange i (d, false) = M.flagChange i (e, false) :=
      (key _ rfl).symm.trans ((congrArg (·, true) h2).trans (key _ rfl))
    rw [(M.flagChange i).injective h3]
  · right
    refine ⟨?_, h1⟩
    rw [← key _ rfl]
    exact congrArg (·, true) h2.symm
  · right
    refine ⟨?_, h1⟩
    have h3 : (d, true) = M.flagChange i (e, false) := by
      rw [← key _ rfl]
      exact congrArg (·, true) h2
    rw [h3, flagChange_flagChange]
  · left
    obtain rfl := hkl rfl
    obtain rfl : d = e := h2
    rfl

/-- The barycentric coordinates in counterclockwise order. -/
def flagCoord (b : Bool) (s : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => s.1 (flagCorner b i), fun _ => s.2.1 _, (Equiv.sum_comp _ _).trans s.2.2⟩

theorem flagCoord_flagCoord (b : Bool) (s : stdSimplex ℝ (Fin 3)) :
    flagCoord b (flagCoord b s) = s :=
  Subtype.ext (funext fun i => congrArg s.1 (flagCorner_flagCorner b i))

theorem continuous_flagCoord (b : Bool) : Continuous (flagCoord b) := by
  have h : Continuous fun (s : stdSimplex ℝ (Fin 3)) (i : Fin 3) => s.1 (flagCorner b i) :=
    continuous_pi fun i => (continuous_apply (flagCorner b i)).comp continuous_subtype_val
  exact h.subtype_mk _

/-- Points of neighbours that are glued have the same coordinates. -/
theorem flagCoord_eq {b : Bool} {k l : Fin 3} (hc : flagCorner b (k + 2) = flagCorner (!b) (l + 2))
    {s s' : stdSimplex ℝ (Fin 3)} (h : s.1 (k + 2) = s'.1 (l + 2)) (h1 : s'.1 l = s.1 (k + 1))
    (h2 : s'.1 (l + 1) = s.1 k) : flagCoord b s = flagCoord (!b) s' := by
  obtain ⟨hk, hk'⟩ := flagCorner_eq b k l hc
  refine Subtype.ext (funext fun j => ?_)
  obtain ⟨m, rfl⟩ := (flagCorner b).surjective j
  have hm : ∀ k m : Fin 3, m = k + 2 ∨ m = k + 1 ∨ m = k := by decide
  show s.1 (flagCorner b (flagCorner b m)) = s'.1 (flagCorner (!b) (flagCorner b m))
  rcases hm k m with rfl | rfl | rfl
  · rw [hc, flagCorner_flagCorner, ← hc, flagCorner_flagCorner, h]
  · rw [hk, flagCorner_flagCorner, ← hk, flagCorner_flagCorner, h1]
  · rw [hk', flagCorner_flagCorner, ← hk', flagCorner_flagCorner, h2]

variable (M)

/-- The triangles of the barycentric subdivision, glued by the labels of their sides, make the
surface of the map. -/
noncomputable def closedRealizationHomeomorph :
    ClosedRealization M.flagSide ≃ₜ M.Realization where
  toFun := Quot.lift (fun p => FlagSpace.mk M.flagChange p.1 (flagCoord p.1.2 p.2)) (by
    rintro ⟨x, s⟩ ⟨y, s'⟩ ⟨k, l, hne, hl, h0, h0', h1, h2⟩
    rcases eq_or_eq_flagChange hl with h | ⟨rfl, hc⟩
    · exact absurd h hne
    · show FlagSpace.mk M.flagChange x (flagCoord x.2 s) = FlagSpace.mk _ _ (flagCoord _ s')
      rw [snd_flagChange, ← flagCoord_eq hc (h0.trans h0'.symm) h1 h2]
      refine (FlagSpace.mk_apply x ?_).symm
      show s.1 (flagCorner x.2 (flagCorner x.2 (k + 2))) = 0
      rw [flagCorner_flagCorner]
      exact h0)
  invFun := FlagSpace.desc (fun x t => ClosedRealization.mk M.flagSide x (flagCoord x.2 t)) (by
    intro i x t h
    obtain ⟨h1, h2⟩ := flagCorner_eq _ _ _ ((flagCorner_add x.2 i).trans (flagCorner_add _ i).symm)
    refine (Quot.sound ⟨flagCorner x.2 i + 1, flagCorner (!x.2) i + 1, fun h => ?_, ?_, ?_, ?_,
      ?_, ?_⟩).symm
    · have := congrArg (fun p => p.1.2) h
      rw [snd_flagChange] at this
      simp at this
    · exact (flagSide_flagChange (flagCorner_add _ _) (flagCorner_add _ _)).symm
    · show t.1 (flagCorner x.2 (flagCorner x.2 i + 1 + 2)) = 0
      rw [flagCorner_add, h]
    · show t.1 (flagCorner (M.flagChange i x).2 (flagCorner (!x.2) i + 1 + 2)) = 0
      rw [snd_flagChange, flagCorner_add, h]
    · show t.1 (flagCorner (M.flagChange i x).2 (flagCorner (!x.2) i + 1)) =
        t.1 (flagCorner x.2 (flagCorner x.2 i + 1 + 1))
      rw [snd_flagChange, h1]
    · show t.1 (flagCorner (M.flagChange i x).2 (flagCorner (!x.2) i + 1 + 1)) =
        t.1 (flagCorner x.2 (flagCorner x.2 i + 1))
      rw [snd_flagChange, h2])
  left_inv := by
    rintro ⟨x, s⟩
    exact congrArg (ClosedRealization.mk M.flagSide x) (flagCoord_flagCoord _ _)
  right_inv p := by
    obtain ⟨x, t, rfl⟩ := FlagSpace.exists_mk p
    exact congrArg (FlagSpace.mk M.flagChange x) (flagCoord_flagCoord _ _)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun x =>
    (FlagSpace.continuous_mk (σ := M.flagChange) x).comp (continuous_flagCoord x.2))
  continuous_invFun := FlagSpace.continuous_desc _ fun x =>
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_flagCoord x.2))

end CombinatorialMapB
