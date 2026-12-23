/-
The chain maps of the third Reidemeister move do not lower the apex crossing.
-/
import Canon.Lemmas.BarNatan.ReducedMatrix
import Canon.Lemmas.BarNatan.TriangleConeIdent

/-!
# The apex crossing under the third Reidemeister move

A strand passes the crossing of two others, above both or below both of them.  In both directions
the chain map of the move has no entry from a state in which that crossing, the apex, is
`1`-smoothed to a state in which it is `0`-smoothed: the differentials only raise coordinates,
and the homotopy of the circle and the identification of the retained states keep this
coordinate.  So a filtration by the smoothing of a crossing that is carried past other strands is
respected, as in the proof of Grigsby, Licata and Wehrli that braids of parallels act on the
homology of cables through the symmetric groups.  In the layer without the circle the chain map
is only the identification of the smoothings, which exchanges the other two crossings.

## Main results

* `BarNatan.triangleEntry_eq_zero_of_apex`, `BarNatan.triangleEntryInv_eq_zero_of_apex`: the
  entries that would lower the apex crossing vanish.
* `BarNatan.triangleEntry_of_apex_ne`, `BarNatan.triangleEntryInv_of_apex_ne`: the entries
  inside the layer without the circle.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

section Raises

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The matrix between the cubes has no entry that lowers the coordinate `q`. -/
def Raises (q : ι) {X Y : (ι → Bool) → Smoothing k} (M : cubeSum X ⟶ cubeSum Y) : Prop :=
  ∀ a b : ι → Bool, a q = true → b q = false → M a b = 0

variable {q : ι} {X Y Z : (ι → Bool) → Smoothing k}

theorem Raises.id : Raises q (𝟙 (cubeSum X)) := fun a b ha hb =>
  Mat_.id_apply_of_ne (cubeSum X) a b fun (e : a = b) => by simp [e, hb] at ha

theorem Raises.comp {M : cubeSum X ⟶ cubeSum Y} {M' : cubeSum Y ⟶ cubeSum Z}
    (hM : Raises q M) (hM' : Raises q M') : Raises q (M ≫ M') := fun a b ha hb => by
  rw [Mat_.comp_apply]
  refine Finset.sum_eq_zero fun (u : ι → Bool) _ => ?_
  rcases hu : u q with _ | _
  · rw [hM a u ha hu, Limits.zero_comp]
  · rw [hM' u b hu hb, Limits.comp_zero]

theorem Raises.sub {M M' : cubeSum X ⟶ cubeSum Y} (hM : Raises q M) (hM' : Raises q M') :
    Raises q (M - M') := fun a b ha hb => by
  rw [Mat_.sub_apply', hM a b ha hb, hM' a b ha hb, sub_zero]

/-- The differential of a cube raises every coordinate. -/
theorem raises_cubeDiff (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s')) (lo : LinearOrder ι) :
    Raises q (cubeDiff e lo) := fun a b ha hb => by
  have hne : ¬ IsCubeEdge a b := fun h => by simp [h.1 q ha] at hb
  simp [cubeDiff, cubeEdge, hne]

/-- The homotopy of a circle keeps a coordinate in which the three contracted states agree. -/
theorem raises_circleHomotopy (lo : LinearOrder ι) {bot circ top : ι → Bool}
    (h₁ : bot q = circ q) (h₂ : top q = circ q) :
    Raises q (circleHomotopy X lo bot circ top) := fun a b ha hb => by
  refine if_neg ?_
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all

/-- An identification that keeps a coordinate raises it. -/
theorem raises_circleIdent {bot circ top : ι → Bool} {τ : (ι → Bool) → ι → Bool}
    {ε : (ι → Bool) → ℤ} (hτ : ∀ a, τ a q = a q) :
    Raises q (circleIdent X Y bot circ top τ ε) := fun a b ha hb => by
  refine if_neg ?_
  rintro ⟨-, rfl⟩
  simp [hτ, ha] at hb

/-- An identification that keeps a coordinate raises it read backwards too. -/
theorem raises_circleIdentInv {bot circ top : ι → Bool} {τ : (ι → Bool) → ι → Bool}
    {ε : (ι → Bool) → ℤ} (hτ : ∀ a, τ a q = a q) :
    Raises q (circleIdentInv Y X bot circ top τ ε) := fun a b ha hb => by
  refine if_neg ?_
  rintro ⟨-, rfl⟩
  simp [hτ, hb] at ha

/-- A reduced chain map raises a coordinate that its ingredients raise. -/
theorem Raises.reducedHom {D h : cubeSum X ⟶ cubeSum X} {D' h' : cubeSum Y ⟶ cubeSum Y}
    {i : cubeSum X ⟶ cubeSum Y} (hD : Raises q D) (hh : Raises q h) (hD' : Raises q D')
    (hh' : Raises q h') (hi : Raises q i) : Raises q (reducedHom D h D' h' i) :=
  (Raises.id.sub (hh.comp hD)).comp (hi.comp (Raises.id.sub (hD'.comp hh')))

omit [Fintype ι] [DecidableEq ι] in
/-- The homotopy of a circle has no entry out of or into a state outside the layer of the three
contracted states. -/
theorem circleHomotopy_eq_zero (lo : LinearOrder ι) [DecidableEq ι] [Fintype ι]
    {bot circ top : ι → Bool} (h₁ : bot q = circ q) (h₂ : top q = circ q) {a b : ι → Bool}
    (hab : a q ≠ circ q ∨ b q ≠ circ q) : circleHomotopy X lo bot circ top a b = 0 := by
  refine if_neg ?_
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all

/-- Outside that layer a reduced chain map is its identification. -/
theorem reducedHom_circle_of_ne (lo lo' : LinearOrder ι) (D : cubeSum X ⟶ cubeSum X)
    (D' : cubeSum Y ⟶ cubeSum Y) (i : cubeSum X ⟶ cubeSum Y) {bot circ top : ι → Bool}
    (h₁ : bot q = circ q) (h₂ : top q = circ q) {a b : ι → Bool} (ha : a q ≠ circ q)
    (hb : b q ≠ circ q) :
    BarNatan.reducedHom D (circleHomotopy X lo bot circ top) D'
      (circleHomotopy Y lo' bot circ top) i a b = i a b := by
  have row : ∀ u : ι → Bool, (circleHomotopy X lo bot circ top ≫ D) a u = 0 := fun u => by
    rw [Mat_.comp_apply]
    refine Finset.sum_eq_zero fun (v : ι → Bool) _ => ?_
    rw [circleHomotopy_eq_zero lo h₁ h₂ (Or.inl ha), Limits.zero_comp]
  have col : ∀ u : ι → Bool, (D' ≫ circleHomotopy Y lo' bot circ top) u b = 0 := fun u => by
    rw [Mat_.comp_apply]
    refine Finset.sum_eq_zero fun (v : ι → Bool) _ => ?_
    rw [circleHomotopy_eq_zero lo' h₁ h₂ (Or.inr hb), Limits.comp_zero]
  unfold BarNatan.reducedHom
  rw [Preadditive.sub_comp, Mat_.sub_apply', Category.id_comp, Preadditive.comp_sub,
    Mat_.sub_apply', Category.comp_id]
  have z : ∀ (M : cubeSum X ⟶ cubeSum Y) (N : cubeSum Y ⟶ cubeSum Y),
      (∀ u, N u b = 0) → (M ≫ N) a b = 0 := fun M N hN => by
    rw [Mat_.comp_apply]
    exact Finset.sum_eq_zero fun (v : ι → Bool) _ => by rw [hN v, Limits.comp_zero]
  rw [z i _ col, sub_zero]
  rw [show ((circleHomotopy X lo bot circ top ≫ D) ≫
      (i - i ≫ D' ≫ circleHomotopy Y lo' bot circ top)) a b = 0 from ?_, sub_zero]
  rw [Mat_.comp_apply]
  exact Finset.sum_eq_zero fun (v : ι → Bool) _ => by rw [row v, Limits.zero_comp]

end Raises

section Triangle

variable (o : Fin 3 → Bool)

theorem triangleEdge_apex (b : Bool) :
    triangleEdge o b (triangleApex o) = triangleCircle o (triangleApex o) :=
  if_pos rfl

theorem triangleIdent_apex (a : Fin 3 → Bool) :
    triangleIdent o a (triangleApex o) = a (triangleApex o) := by
  revert o a
  decide +kernel

variable (h : Equiv.Perm (Fin 3))

/-- **The third move does not lower the apex crossing**: the entries of its chain map from a
state in which that crossing is `1`-smoothed to one in which it is `0`-smoothed are zero. -/
theorem triangleEntry_eq_zero_of_apex {a : (triangle h).State} {b : (triangle' h).State}
    (ha : a (triangleApex (triangle h).oddOver) = true)
    (hb : b (triangleApex (triangle h).oddOver) = false) :
    triangleEntry h a b = 0 := by
  rw [triangleEntry_eq]
  exact Raises.reducedHom (raises_cubeDiff _ _)
    (raises_circleHomotopy _ (triangleEdge_apex _ _) (triangleEdge_apex _ _))
    (raises_cubeDiff _ _)
    (raises_circleHomotopy _ (triangleEdge_apex _ _) (triangleEdge_apex _ _))
    (raises_circleIdent (triangleIdent_apex _)) a b ha hb

/-- The same for the move backwards. -/
theorem triangleEntryInv_eq_zero_of_apex {a : (triangle' h).State} {b : (triangle h).State}
    (ha : a (triangleApex (triangle h).oddOver) = true)
    (hb : b (triangleApex (triangle h).oddOver) = false) :
    triangleEntryInv h a b = 0 :=
  Raises.reducedHom (raises_cubeDiff _ _)
    (raises_circleHomotopy _ (triangleEdge_apex _ _) (triangleEdge_apex _ _))
    (raises_cubeDiff _ _)
    (raises_circleHomotopy _ (triangleEdge_apex _ _) (triangleEdge_apex _ _))
    (raises_circleIdentInv (triangleIdent_apex _)) a b ha hb

/-- **The layer without the circle**: there the chain map of the third move is the identification
of the smoothings. -/
theorem triangleEntry_of_apex_ne {a : (triangle h).State} {b : (triangle' h).State}
    (ha : a (triangleApex (triangle h).oddOver) ≠
      triangleCircle (triangle h).oddOver (triangleApex (triangle h).oddOver))
    (hb : b (triangleApex (triangle h).oddOver) ≠
      triangleCircle (triangle h).oddOver (triangleApex (triangle h).oddOver)) :
    triangleEntry h a b = circleIdent (triangle h).smoothing (triangle' h).smoothing
      (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
      (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
      (triangleSign (triangle h).oddOver) a b := by
  rw [triangleEntry_eq]
  exact reducedHom_circle_of_ne _ _ _ _ _ (triangleEdge_apex _ _) (triangleEdge_apex _ _) ha hb

/-- The same for the move backwards. -/
theorem triangleEntryInv_of_apex_ne {a : (triangle' h).State} {b : (triangle h).State}
    (ha : a (triangleApex (triangle h).oddOver) ≠
      triangleCircle (triangle h).oddOver (triangleApex (triangle h).oddOver))
    (hb : b (triangleApex (triangle h).oddOver) ≠
      triangleCircle (triangle h).oddOver (triangleApex (triangle h).oddOver)) :
    triangleEntryInv h a b = circleIdentInv (triangle h).smoothing (triangle' h).smoothing
      (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
      (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
      (triangleSign (triangle h).oddOver) a b :=
  reducedHom_circle_of_ne _ _ _ _ _ (triangleEdge_apex _ _) (triangleEdge_apex _ _) ha hb

/-- When the strand `0` is above or below both others, the apex is the crossing of these two. -/
theorem triangleApex_eq_two (h : Equiv.Perm (Fin 3)) (h₀ : h 0 ≠ 1) :
    triangleApex (triangle h).oddOver = (2 : Fin 3) := by
  revert h
  decide +kernel

end Triangle

end BarNatan
