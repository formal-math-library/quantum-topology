import Canon.Lemmas.ComplementaryLemmas.SequentialTower.Pullback
import Canon.Lemmas.ComplementaryLemmas.TotTower.Face
import Canon.Lemmas.ComplementaryLemmas.TotTower.Retraction

/-!
# Restriction of maps from a simplex to its boundary

For a spectrum `B` the maps from a simplex to `B` form a spectrum, and so do the maps from its
boundary to `B`. Paths of maps on the boundary lift to paths of maps on the simplex.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.SimplexMaps

open SimplexFace SimplexCylinder SequentialTower

variable (m : ℕ) (B : SequentialSpectrum.{u})

/-- The spectrum of maps from the simplex `Δᵐ` to a spectrum `B`: its `n`-th space is the space of
maps from `Δᵐ` to `B_n`, based at the constant map. -/
abbrev simplexMaps : SequentialSpectrum.{u} where
  space n := C(stdSimplex ℝ (Fin (m + 1)), B.space n)
  base n := ContinuousMap.const _ (B.base n)
  structMap n := ContinuousMap.curry ((B.structMap n).comp
    ⟨fun q : (I × C(stdSimplex ℝ (Fin (m + 1)), B.space n)) × stdSimplex ℝ (Fin (m + 1)) =>
      (q.1.1, q.1.2 q.2), (continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩)
  structMap_zero n f := ContinuousMap.ext fun z => B.structMap_zero n (f z)
  structMap_one n f := ContinuousMap.ext fun z => B.structMap_one n (f z)
  structMap_base n t := ContinuousMap.ext fun _ => B.structMap_base n t

/-- The spectrum of maps from the boundary of the simplex `Δᵐ⁺¹` to a spectrum `B`: its `n`-th space
consists of the families of maps from the faces of `Δᵐ⁺¹` to `B_n` that agree where faces meet. -/
abbrev boundaryMaps : SequentialSpectrum.{u} where
  space n := {g : Fin (m + 2) → C(stdSimplex ℝ (Fin (m + 1)), B.space n) //
    ∀ i j y y', face i y = face j y' → g i y = g j y'}
  base n := ⟨fun _ => ContinuousMap.const _ (B.base n), fun _ _ _ _ _ => rfl⟩
  structMap n := ⟨fun q => ⟨fun i => (simplexMaps m B).structMap n (q.1, q.2.1 i),
      fun i j y y' h => congrArg (fun b => B.structMap n (q.1, b)) (q.2.2 i j y y' h)⟩,
    Continuous.subtype_mk (continuous_pi fun i => ((simplexMaps m B).structMap n).continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd)))) _⟩
  structMap_zero n g := Subtype.ext (funext fun i => (simplexMaps m B).structMap_zero n (g.1 i))
  structMap_one n g := Subtype.ext (funext fun i => (simplexMaps m B).structMap_one n (g.1 i))
  structMap_base n t := Subtype.ext (funext fun _ => (simplexMaps m B).structMap_base n t)

/-- The restriction of maps from the simplex `Δᵐ⁺¹` to its boundary. -/
def boundaryRestriction : simplexMaps (m + 1) B ⟶ boundaryMaps m B where
  app _ := ⟨fun f => ⟨fun i => f.comp (face i), fun _ _ _ _ h => congrArg f h⟩,
    Continuous.subtype_mk (continuous_pi fun i => ContinuousMap.continuous_precomp (face i)) _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

variable {m B}

/-- A vertex opposite to a face on which the retraction of the cylinder ends, if it ends on a
side. -/
def side (x : stdSimplex ℝ (Fin (m + 2)) × I) : Fin (m + 2) := (exists_eq_lowest (push x)).choose

/-- If the retraction ends on a side, then it ends on the chosen side. -/
theorem push_side {x : stdSimplex ℝ (Fin (m + 2)) × I} {i : Fin (m + 2)} (h : push x i = 0) :
    push x (side x) = 0 :=
  ((exists_eq_lowest (push x)).choose_spec.trans_le (h ▸ lowest_le (push x) i)).antisymm
    (stdSimplex.zero_le _ _)

variable {n : ℕ}

/-- The lifted path: for a map `f` on the simplex and a path of maps on its boundary that starts at
the restriction of `f`, the value at time `t` at a point `z`. -/
def fill (q : (fiber (boundaryRestriction m B)).space n) (x : stdSimplex ℝ (Fin (m + 2)) × I) :
    B.space n :=
  if height x = 0 then q.1.1 (push x)
  else (q.1.2 (height x)).1 (side x) (collapse (side x) (push x))

/-- Where the retraction ends on a face, the lifted path is given by the path on the boundary. -/
theorem fill_eq (q : (fiber (boundaryRestriction m B)).space n)
    {x : stdSimplex ℝ (Fin (m + 2)) × I} {i : Fin (m + 2)} (h : push x i = 0) :
    fill q x = (q.1.2 (height x)).1 i (collapse i (push x)) := by
  by_cases h₀ : height x = 0
  · rw [fill, if_pos h₀, h₀]
    exact (congrArg (fun z => q.1.1 z) (face_collapse h)).symm.trans (congrArg (fun g :
      (boundaryMaps m B).space n => g.1 i (collapse i (push x))) q.2.1).symm
  · rw [fill, if_neg h₀]
    exact (q.1.2 (height x)).2 _ _ _ _ ((face_collapse (push_side h)).trans (face_collapse h).symm)

/-- The lifted path is continuous in the map, the path, the time and the point. -/
theorem continuous_fill : Continuous fun x : ((fiber (boundaryRestriction m B)).space n × I) ×
    stdSimplex ℝ (Fin (m + 2)) => fill x.1.1 (x.2, x.1.2) := by
  let r : C(((fiber (boundaryRestriction m B)).space n × I) × stdSimplex ℝ (Fin (m + 2)),
      stdSimplex ℝ (Fin (m + 2)) × I) :=
    ⟨fun x => (x.2, x.1.2), continuous_snd.prodMk (continuous_snd.comp continuous_fst)⟩
  let A : Option (Fin (m + 2)) → Set (((fiber (boundaryRestriction m B)).space n × I) ×
      stdSimplex ℝ (Fin (m + 2))) := fun o => o.elim {x | height (r x) = 0} fun i =>
    {x | push (r x) i = 0}
  have hp : Continuous fun x => push (r x) := push.continuous.comp r.continuous
  have hh : Continuous fun x => height (r x) := height.continuous.comp r.continuous
  have hq : Continuous fun x : ((fiber (boundaryRestriction m B)).space n × I) ×
      stdSimplex ℝ (Fin (m + 2)) => x.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  refine (locallyFinite_of_finite A).continuous (Set.eq_univ_of_forall fun x => ?_) ?_ ?_
  · rcases height_eq_zero_or (r x) with h | ⟨i, h⟩
    · exact Set.mem_iUnion.2 ⟨none, h⟩
    · exact Set.mem_iUnion.2 ⟨some i, h⟩
  · rintro (_ | i)
    · exact isClosed_eq hh continuous_const
    · exact isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp hp))
        continuous_const
  · rintro (_ | i)
    · have h : Continuous fun x : ((fiber (boundaryRestriction m B)).space n × I) ×
          stdSimplex ℝ (Fin (m + 2)) => x.1.1.1.1 (push (r x)) :=
        continuous_eval.comp ((continuous_fst.comp hq).prodMk hp)
      exact h.continuousOn.congr fun x hx => if_pos (show height (r x) = 0 from hx)
    · have hg : Continuous fun x : ((fiber (boundaryRestriction m B)).space n × I) ×
          stdSimplex ℝ (Fin (m + 2)) => x.1.1.1.2 (height (r x)) :=
        continuous_eval.comp ((continuous_snd.comp hq).prodMk hh)
      have hi : Continuous fun g : (boundaryMaps m B).space n => g.1 i :=
        (continuous_apply i).comp continuous_subtype_val
      exact (continuous_eval.comp ((hi.comp hg).prodMk
        ((collapse i).continuous.comp hp))).continuousOn.congr fun x hx => fill_eq x.1.1 hx

variable (m B)

/-- Paths of maps on the boundary of a simplex lift to paths of maps on the simplex. -/
def boundaryLifting : PathLifting (boundaryRestriction m B) where
  lift n := ContinuousMap.curry ⟨_, continuous_fill (m := m) (B := B) (n := n)⟩
  lift_zero n q := ContinuousMap.ext fun z =>
    (if_pos (height_eq (scale_bottom z))).trans (congrArg q.1.1 (push_eq (scale_bottom z)))
  app_lift n q t := Subtype.ext (funext fun i => ContinuousMap.ext fun y => by
    have e := scale_side (face_apply_self i y) t
    have h : push (face i y, t) i = 0 := (congrArg (fun z => z i) (push_eq e)).trans
      (face_apply_self i y)
    refine (fill_eq q h).trans ?_
    rw [height_eq e, push_eq e, collapse_face])
  lift_base n t := ContinuousMap.ext fun z => ite_self _
  lift_structMap n s q t := ContinuousMap.ext fun z => by
    by_cases h : height (z, t) = 0
    · exact (if_pos h).trans (congrArg (fun b => B.structMap n (s, b)) (if_pos h)).symm
    · exact (if_neg h).trans (congrArg (fun b => B.structMap n (s, b)) (if_neg h)).symm

end ComplementaryLemmas.SimplexMaps
