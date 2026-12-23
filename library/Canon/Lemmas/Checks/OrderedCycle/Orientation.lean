/-
Orientations of an ordered gluing are the signs that make its tetrahedra a cycle.
-/
import Canon.Lemmas.Triangulation.OrderedGluingCycle

/-!
# Orientations and the fundamental cycle of an ordered gluing

An orientation of an ordered gluing gives each tetrahedron the sign with which it counts in the
fundamental class of the glued space.  Signs are those of an orientation exactly when the singular
chain of the signed tetrahedra of the glued space is a cycle: two triangles of tetrahedra are one
singular simplex of the glued space only when they are equal or glued to each other.

## Main results

* `Checks.OrderedCycle.toSpace_face_eq_iff`: two triangles share an inner point of the glued space
  exactly when they are equal or glued.
* `Checks.OrderedCycle.isOrientation_iff_sbdry_eq_zero`: the characterisation of orientations.
-/

noncomputable section

open SingularSubdivision Finsupp OrderedGluing

namespace Checks.OrderedCycle

variable {K : OrderedGluing}

/-- A coordinate of a point of a face. -/
theorem face_succAbove (i : Fin 4) (u : Splx 2) (c : Fin 3) : face 2 i u (i.succAbove c) = u c :=
  stdSimplex.map_apply_of_injOn (s := Set.univ) Fin.succAbove_right_injective.injOn
    (Set.subset_univ _) (Set.mem_univ c)

/-- The coordinate of a point of a face at the opposite vertex vanishes. -/
theorem face_self (i : Fin 4) (u : Splx 2) : face 2 i u i = 0 := by
  by_contra h0
  obtain ⟨c, -, hc⟩ := (stdSimplex.support_map i.succAbove u).le h0
  exact Fin.succAbove_ne i c hc

/-- An inner point of a triangle has one vanishing coordinate. -/
theorem eq_of_face_eq_zero {i k : Fin 4} {u : Splx 2} (hu : ∀ c, u c ≠ 0)
    (h : face 2 i u k = 0) : k = i := by
  by_contra hk
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hk
  exact hu c (face_succAbove i u c ▸ h)

/-- Two triangles of tetrahedra have the same inner point, at the same coordinates, in the glued
space exactly when they are equal or glued to each other. -/
theorem toSpace_face_eq_iff {f g : Fin K.numTet × Fin 4} {u : Splx 2} (hu : ∀ c, u c ≠ 0) :
    K.toSpace f.1 (face 2 f.2 u) = K.toSpace g.1 (face 2 g.2 u) ↔ g = f ∨ g = K.partner f := by
  constructor
  · intro h
    have key : ∀ b, Relation.ReflTransGen K.GlueStep (f.1, face 2 f.2 u) b →
        ∃ e, (e = f ∨ e = K.partner f) ∧ b = (e.1, face 2 e.2 u) := by
      intro b hb
      induction hb with
      | refl => exact ⟨f, Or.inl rfl, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨e, he, rfl⟩ := ih
        obtain ⟨i, hi, h1, h2⟩ := hstep
        obtain rfl : i = e.2 := eq_of_face_eq_zero hu hi
        obtain ⟨φ, -, hφ⟩ := exists_isTransfer_side (K := K) e.1 e.2
        refine ⟨K.partner e, ?_, Prod.ext h1 ((hφ _ _ hi h2).trans (hφ _ _ hi fun k => ?_).symm)⟩
        · rcases he with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (K.partner_partner f)
        · rw [face_succAbove, face_succAbove]
    obtain ⟨e, he, h⟩ := key _ (toSpace_eq_toSpace_iff.1 h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : g = e := Prod.ext h1 (eq_of_face_eq_zero hu (h2 ▸ face_self g.2 u))
    exact he
  · rintro (rfl | rfl)
    · rfl
    · exact K.toSpace_face_partner f u

/-- The tetrahedron `t` as a singular simplex of the glued space. -/
def cell (K : OrderedGluing) (t : Fin K.numTet) : C(Splx 3, K.Space) :=
  ⟨K.toSpace t, continuous_quot_mk.comp (Continuous.prodMk_right t)⟩

/-- **The signs of an orientation are those of the fundamental cycle.**  Signs `ε` orient the gluing
exactly when they are `1` or `-1` and the chain of the tetrahedra with these signs is a cycle of
the glued space. -/
theorem isOrientation_iff_sbdry_eq_zero (ε : Fin K.numTet → ℤ) :
    K.IsOrientation ε ↔ (∀ t, ε t = 1 ∨ ε t = -1) ∧
      sbdry K.Space 2 (∑ t, single (cell K t) (ε t)) = 0 := by
  classical
  refine ⟨fun h => ⟨h.1, sbdry_sum_eq_zero h id (cell K) fun _ _ => rfl⟩, fun h => ⟨h.1, ?_⟩⟩
  intro f
  obtain ⟨u, hu⟩ : ∃ u : Splx 2, ∀ c, u c ≠ 0 :=
    ⟨⟨fun _ => 3⁻¹, fun _ => by positivity, by simp⟩, fun c => by
      show (3⁻¹ : ℝ) ≠ 0
      norm_num⟩
  have hface (g : Fin K.numTet × Fin 4) :
      (cell K g.1).comp (face 2 g.2) = (cell K f.1).comp (face 2 f.2) ↔
        g = f ∨ g = K.partner f := by
    refine ⟨fun e => (toSpace_face_eq_iff hu).1 (DFunLike.congr_fun e u).symm, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · exact ContinuousMap.ext fun v => (K.toSpace_face_partner f v).symm
  have e := DFunLike.congr_fun h.2 ((cell K f.1).comp (face 2 f.2))
  rw [map_sum, Finset.sum_congr rfl fun t _ => show sbdry K.Space 2 (single (cell K t) (ε t)) =
      ∑ i : Fin 4, single ((cell K t).comp (face 2 i)) (ε t * (-1) ^ (i : ℕ)) by
    rw [← smul_single_one, map_smul, sbdry_single, Finset.smul_sum]
    simp only [smul_single, smul_eq_mul, mul_one],
    ← Fintype.sum_prod_type' (f := fun t (i : Fin 4) =>
      single ((cell K t).comp (face 2 i)) (ε t * (-1) ^ (i : ℕ))), finsetSum_apply] at e
  simp only [single_apply, hface] at e
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, show (Finset.univ.filter fun g =>
    g = f ∨ g = K.partner f) = {f, K.partner f} by ext; simp,
    Finset.sum_pair (K.partner_ne f).symm] at e
  linarith [show (0 : SChain K.Space 2) ((cell K f.1).comp (face 2 f.2)) = 0 from rfl]

end Checks.OrderedCycle

end
