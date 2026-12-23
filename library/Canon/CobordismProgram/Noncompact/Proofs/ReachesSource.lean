import Canon.CobordismGeneral.Values.Proofs.Reverse.Family
import Canon.CobordismLow.Structured.Proofs.Continuous.Model
import Canon.CobordismProgram.Noncompact
import Canon.CobordismProgram.Noncompact.Proofs.Invariance

/-!
# Reaching the sources, for bordisms with any structure

The condition of the noncompact part only reads the surfaces under a tuple of structured bordisms.
Reflected in the last time and restricted along a map of parameters, these reach their sources
exactly when they meet their upper cuts, and the topological simplex decides all parameters.

## Main definitions

* `CobordismProgram.Noncompact.reflectedFamily q g`: a tuple along a map of parameters, reflected.

## Main results

* `CobordismProgram.Noncompact.isNoncompactTuple_iff_reflectedFamily`: the two conditions agree.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord CobordismLow
open CobordismGeneral.Values (reflectTimes reflectTimes_reflectTimes reverseFamily
  reverseIntervals reverseGrid_of_ne timeSign_of_ne)

noncomputable section

namespace CobordismProgram.Noncompact

variable {m l : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- A continuous involution carries the component of an image back into that of the point. -/
theorem apply_mem_connectedComponentIn {α : Type*} [TopologicalSpace α] {f : α → α}
    (hf : Continuous f) (hff : ∀ x, f (f x) = x) {S : Set α} {x y : α}
    (hy : y ∈ connectedComponentIn S (f x)) : f y ∈ connectedComponentIn (f ⁻¹' S) x := by
  have hx : f x ∈ S := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  have h := hf.continuousOn.mapsTo_connectedComponentIn hx hy
  rwa [show f '' S = f ⁻¹' S from
    congrFun (image_eq_preimage_of_inverse (f := f) hff hff) S, hff] at h

/-- The indices of the lower ends of a cell with the last direction read backwards. -/
def mirrorIndex (lo hi : ∀ i, Fin (k i + 1)) (i : Fin 2) : Fin (k i + 1) :=
  if i = 1 then (hi i).rev else lo i

/-- The ends of a mirrored cell are ordered. -/
theorem mirrorIndex_le {lo hi : ∀ i, Fin (k i + 1)} (h : ∀ i, lo i ≤ hi i) (i : Fin 2) :
    mirrorIndex lo hi i ≤ mirrorIndex hi lo i := by
  unfold mirrorIndex
  split_ifs
  exacts [Fin.rev_le_rev.2 (h i), h i]

/-- Mirroring the ends of a cell twice gives them back. -/
theorem mirrorIndex_mirrorIndex (lo hi : ∀ i, Fin (k i + 1)) :
    mirrorIndex (mirrorIndex lo hi) (mirrorIndex hi lo) = lo := by
  funext i
  unfold mirrorIndex
  split_ifs with h
  · exact Fin.rev_rev _
  · rfl

/-- A tuple of surfaces along a map of parameters, reflected in the last time. -/
def reflectedFamily (q : StablePBordTuple 2 2 m k l)
    (g : C(Canon.TopologicalSimplex a.len, ExtSimplex l)) : BordismFamily 2 m k a.len :=
  reverseFamily 1 (toBordismFamily (q.toFamily.pull g))

/-- The cell of a tuple at a parameter. -/
def tupleCell (q : StablePBordTuple 2 2 m k l) (β : Fin m) (t : ExtSimplex l)
    (lo hi : ∀ i, Fin (k i + 1)) : Set (Ambient 2) :=
  {x | (x.1, x.2, t) ∈ q.1.2 β ∧ ∀ i, x.2 i ∈ Ioo ((q.1.1 i).a (lo i) t) ((q.1.1 i).b (hi i) t)}

/-- The cells of the reflected family are the reflected cells of the tuple. -/
theorem cell_reflectedFamily (q : StablePBordTuple 2 2 m k l)
    (g : C(Canon.TopologicalSimplex a.len, ExtSimplex l)) (β : Fin m)
    (s : Canon.TopologicalSimplex a.len) (lo hi : ∀ i, Fin (k i + 1)) :
    cell (reflectedFamily q g) β s lo hi =
      reflectTimes 1 ⁻¹' tupleCell q β (g s) (mirrorIndex lo hi) (mirrorIndex hi lo) := by
  ext x
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have hlo : ∀ i j, ((toBordismFamily (q.toFamily.pull g)).intervals i).lo j s =
      (q.1.1 i).a j (g s) := fun _ _ ↦ rfl
  have hhi : ∀ i j, ((toBordismFamily (q.toFamily.pull g)).intervals i).hi j s =
      (q.1.1 i).b j (g s) := fun _ _ ↦ rfl
  rcases eq_or_ne i 1 with rfl | hi'
  · simp [reflectedFamily, reverseFamily, mirrorIndex, reverseIntervals, hlo, hhi, neg_lt, lt_neg,
      and_comm]
  · simp [reflectedFamily, reverseFamily, mirrorIndex, reverseGrid_of_ne 1 _ hi',
      timeSign_of_ne 1 hi', hi', hlo, hhi]

/-- The lower ends of the reflected last intervals. -/
theorem lo_reflectedFamily (q : StablePBordTuple 2 2 m k l)
    (g : C(Canon.TopologicalSimplex a.len, ExtSimplex l)) (j : Fin (k 1 + 1))
    (s : Canon.TopologicalSimplex a.len) :
    ((reflectedFamily q g).intervals 1).lo j s = -(q.1.1 1).b j.rev (g s) := by
  have h : ∀ j, ((toBordismFamily (q.toFamily.pull g)).intervals 1).hi j s =
      (q.1.1 1).b j (g s) := fun _ ↦ rfl
  simp [reflectedFamily, reverseFamily, reverseIntervals, h]

/-- All components of the cells of a part at a parameter reach their sources. -/
def ReachesSourceAt (q : StablePBordTuple 2 2 m k l) (β : Fin m) (t : ExtSimplex l) : Prop :=
  ∀ lo hi : ∀ i, Fin (k i + 1), (∀ i, lo i ≤ hi i) → ∀ x ∈ tupleCell q β t lo hi,
    ∃ y ∈ connectedComponentIn (tupleCell q β t lo hi) x, y.2 1 ≤ (q.1.1 1).b (lo 1) t

/-- **The reflected family meets its upper cuts over a parameter exactly when the tuple reaches
its sources over the image of the parameter.** -/
theorem forall_reaches_reflectedFamily_iff (q : StablePBordTuple 2 2 m k l)
    (g : C(Canon.TopologicalSimplex a.len, ExtSimplex l)) (β : Fin m)
    (s : Canon.TopologicalSimplex a.len) :
    (∀ lo hi : ∀ i, Fin (k i + 1), (∀ i, lo i ≤ hi i) →
      Reaches (reflectedFamily q g) β lo hi s) ↔ ReachesSourceAt q β (g s) := by
  have hR : ∀ y : Ambient 2, (reflectTimes 1 y).2 1 = -y.2 1 := fun y ↦ by simp
  constructor
  · intro h lo hi hle x hx
    have hcell := cell_reflectedFamily q g β s (mirrorIndex lo hi) (mirrorIndex hi lo)
    rw [mirrorIndex_mirrorIndex, mirrorIndex_mirrorIndex] at hcell
    obtain ⟨y, hy, hy'⟩ := h _ _ (mirrorIndex_le hle) (reflectTimes 1 x)
      (by rw [hcell, mem_preimage, reflectTimes_reflectTimes]; exact hx)
    have hy₁ := apply_mem_connectedComponentIn (reflectTimes 1).continuous
      (reflectTimes_reflectTimes 1) hy
    rw [hcell, ← preimage_comp, show reflectTimes (1 : Fin 2) ∘ reflectTimes 1 = id from
      funext (reflectTimes_reflectTimes 1), preimage_id] at hy₁
    refine ⟨_, hy₁, ?_⟩
    rw [lo_reflectedFamily, show mirrorIndex hi lo 1 = (lo 1).rev from rfl, Fin.rev_rev] at hy'
    rw [hR]
    linarith
  · intro h lo hi hle x hx
    rw [cell_reflectedFamily] at hx ⊢
    obtain ⟨y, hy, hy'⟩ := h _ _ (mirrorIndex_le hle) _ hx
    refine ⟨reflectTimes 1 y, apply_mem_connectedComponentIn (reflectTimes 1).continuous
      (reflectTimes_reflectTimes 1) hy, ?_⟩
    rw [show mirrorIndex lo hi 1 = (hi 1).rev from rfl] at hy'
    rw [lo_reflectedFamily, hR]
    linarith

/-- Reaching the sources does not depend on the parameter. -/
theorem ReachesSourceAt.of_point {q : StablePBordTuple 2 2 m k l} {β : Fin m} {t : ExtSimplex l}
    (h : ReachesSourceAt q β t) (t' : ExtSimplex l) : ReachesSourceAt q β t' := by
  have hsum : ∀ r : Canon.TopologicalSimplex 1, ∑ i, (r.1 0 * t.1 i + r.1 1 * t'.1 i) = 1 := by
    intro r
    have hr : r.1 0 + r.1 1 = 1 := (Fin.sum_univ_two r.1).symm.trans r.2.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ i, t.1 i = 1 from t.2, show ∑ i, t'.1 i = 1 from t'.2, mul_one, mul_one, hr]
  let γ : C(Canon.TopologicalSimplex 1, ExtSimplex l) :=
    ⟨fun r ↦ ⟨fun i ↦ r.1 0 * t.1 i + r.1 1 * t'.1 i, hsum r⟩, Continuous.subtype_mk
      (continuous_pi fun i ↦
        (((continuous_apply (A := fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val).mul
          (continuous_const (y := t.1 i))).add
          (((continuous_apply (A := fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val).mul
            (continuous_const (y := t'.1 i)))) hsum⟩
  have hv : ∀ j : Fin 2, (stdSimplex.vertex j : Canon.TopologicalSimplex 1).1 =
      Pi.single j 1 := fun j ↦ rfl
  have h0 : γ (stdSimplex.vertex 0) = t := Subtype.ext <| funext fun i ↦ by
    show (stdSimplex.vertex 0 : Canon.TopologicalSimplex 1).1 0 * _ +
      (stdSimplex.vertex 0 : Canon.TopologicalSimplex 1).1 1 * _ = t.1 i
    rw [hv]
    simp
  have h1 : γ (stdSimplex.vertex 1) = t' := Subtype.ext <| funext fun i ↦ by
    show (stdSimplex.vertex 1 : Canon.TopologicalSimplex 1).1 0 * _ +
      (stdSimplex.vertex 1 : Canon.TopologicalSimplex 1).1 1 * _ = t'.1 i
    rw [hv]
    simp
  rw [← h1]
  refine (forall_reaches_reflectedFamily_iff (a := ⦋1⦌) q γ β _).1 fun lo hi hle ↦ ?_
  have : PreconnectedSpace (Canon.TopologicalSimplex 1) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  exact eq_univ_iff_forall.1 ((isClopen_setOf_reaches (σ := reflectedFamily (a := ⦋1⦌) q γ)
    (β := β) (lo := lo) (hi := hi)).eq_univ ⟨stdSimplex.vertex 0,
      (forall_reaches_reflectedFamily_iff (a := ⦋1⦌) q γ β _).2 (by rw [h0]; exact h) lo hi hle⟩) _

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **A tuple with any structure is noncompact exactly when its surfaces, restricted to the
topological simplex and reflected in the last time, meet their upper cuts.** -/
theorem isNoncompactTuple_iff_reflectedFamily (p : StableStrTuple F E 2 2 m k a.len) :
    IsNoncompactTuple p ↔ IsUpper (reflectedFamily p.forget (stdIncl a.len)) := by
  have hq : ∀ β t, ReachesSourceAt p.forget β t ↔ ∀ lo hi, (∀ i, lo i ≤ hi i) →
      ∀ x ∈ cellFibre p.1.1 (p.1.2 β) t lo hi, ∃ y ∈ connectedComponentIn
        (cellFibre p.1.1 (p.1.2 β) t lo hi) x, y.2 1 ≤ (p.1.1 1).b (lo 1) t := fun _ _ ↦ Iff.rfl
  refine ⟨fun h β s lo hi hle ↦ (forall_reaches_reflectedFamily_iff p.forget (stdIncl a.len) β s).2
    ((hq β _).2 (h β (stdIncl a.len s))) lo hi hle, fun h β t ↦
    (hq β t).1 (((forall_reaches_reflectedFamily_iff p.forget (stdIncl a.len) β
      (stdSimplex.vertex 0)).1 fun lo hi hle ↦ h β _ lo hi hle).of_point t)⟩

end CobordismProgram.Noncompact
