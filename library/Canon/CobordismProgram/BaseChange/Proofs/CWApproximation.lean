import Canon.Bordism.Higher.StructureGroup.Proofs.Cells
import Canon.Bordism.Higher.StructureGroup.Proofs.Compression
import Canon.Bordism.Higher.StructureGroup.Proofs.WeaklyContractible
import Canon.CobordismProgram.BaseChange.Proofs.Sides
import Canon.Models.DiagramSpectra.LoopPostcomp

/-!
# CW approximation

The CW complex over a space in which every sphere in a skeleton bounds a disc over each disc
bounded by its image maps to the space by a weak homotopy equivalence: a map of the boundary of a
cube is homotopic to one that is a vertex outside the top face and lies in the skeleton of its
dimension, and whether maps of cubes fill depends on the boundary only up to homotopy.

## Main definitions

* `CobordismProgram.BaseChange.Fills f a`: maps of the cube over a map of its boundary fill.

## Main results

* `CobordismProgram.BaseChange.exists_cwComplex_isWeakHomotopyEquiv`: the approximation.
-/

open Set Metric Topology Topology.RelCWComplex CobordismGeneral.StructureGroup
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {k m : ℕ}

/-- The maps of a cube into the target with a homotopy over its boundary to a map `a` are
homotopic, compatibly with that homotopy, to maps that lift to maps extending `a`. -/
def Fills (f : C(X, Y)) (a : C(Cube.boundary (Fin k), X)) : Prop :=
  ∀ (b : C(Fin k → I, Y)) (h : C(Cube.boundary (Fin k) × I, Y)),
    (∀ z, h (z, 0) = f (a z)) → (∀ z : Cube.boundary (Fin k), h (z, 1) = b z) →
    ∃ (c : C(Fin k → I, X)) (Γ : C((Fin k → I) × I, Y)),
      (∀ z : Cube.boundary (Fin k), c z = a z) ∧ (∀ y, Γ (y, 0) = f (c y)) ∧
        (∀ y, Γ (y, 1) = b y) ∧ ∀ (z : Cube.boundary (Fin k)) t, Γ (z, t) = h (z, t)

/-- Whether maps of a cube fill depends on the map of the boundary up to homotopy. -/
theorem Fills.of_homotopic {a a' : C(Cube.boundary (Fin k), X)} (ha' : Fills f a')
    (H : a'.Homotopic a) : Fills f a := by
  classical
  obtain ⟨H⟩ := H
  intro b h hh₀ hh₁
  let H₁ : ContinuousMap.Homotopy (f.comp a') (f.comp a) :=
    { toFun := fun q => f (H q)
      continuous_toFun := f.continuous.comp H.continuous
      map_zero_left := fun z => congrArg f (H.apply_zero z)
      map_one_left := fun z => congrArg f (H.apply_one z) }
  let H₂ : ContinuousMap.Homotopy (f.comp a) (b.comp ⟨Subtype.val, continuous_subtype_val⟩) :=
    { toFun := fun q => h (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := hh₀
      map_one_left := hh₁ }
  let T := H₁.trans H₂
  obtain ⟨c', Γ', hc', hΓ'₀, hΓ'₁, hΓ'⟩ := ha' b
    ⟨fun q => T (q.2, q.1), by fun_prop⟩
    (fun z => T.apply_zero z) fun z => T.apply_one z
  obtain ⟨C, hC, hC₀⟩ := exists_extension_sides_bottom
    ⟨fun q : Cube.boundary (Fin k) × I => H (q.2, q.1), by fun_prop⟩ c' fun z =>
      (H.apply_zero z).trans (hc' z).symm
  -- the square of homotopies over the boundary
  let u : I → I → I := fun s t =>
    projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * ((s : ℝ) / 2) + t)
  let w : (Fin (k + 1) → I) × I → Y := fun p =>
    if hz : Fin.tail p.1 ∈ Cube.boundary (Fin k) then T (u p.2 (p.1 0), ⟨_, hz⟩)
    else if p.1 0 = 0 then f (C (Fin.tail p.1, p.2)) else b (Fin.tail p.1)
  let S₀ : Set ((Fin (k + 1) → I) × I) := {p | p.1 0 = 0}
  let S₁ : Set ((Fin (k + 1) → I) × I) := {p | p.1 0 = 1}
  let S : Set ((Fin (k + 1) → I) × I) := {p | Fin.tail p.1 ∈ Cube.boundary (Fin k)}
  have htail : Continuous fun p : (Fin (k + 1) → I) × I => Fin.tail p.1 :=
    WeakEquivalence.continuous_tail.comp continuous_fst
  have h₀ : ∀ p ∈ S₀, w p = f (C (Fin.tail p.1, p.2)) := fun p (hp : p.1 0 = 0) => by
    by_cases hz : Fin.tail p.1 ∈ Cube.boundary (Fin k)
    · have hs : (u p.2 (p.1 0) : ℝ) = (p.2 : ℝ) / 2 := by
        simp only [u, hp, Icc.coe_zero, sub_zero, one_mul, add_zero]
        rw [projIcc_of_mem _ ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩]
      simp only [w, dif_pos hz]
      rw [show T (u p.2 (p.1 0), ⟨_, hz⟩) = H₁ (p.2, ⟨_, hz⟩) by
        simp only [T, ContinuousMap.Homotopy.trans_apply]
        rw [dif_pos (by rw [hs]; linarith [p.2.2.2])]
        exact congrArg (fun t => H₁ (t, _)) (Subtype.ext (by simp [hs]; ring))]
      exact congrArg f (hC ⟨_, hz⟩ p.2).symm
    · simp [w, hz, hp]
  have h₁ : ∀ p ∈ S₁, w p = b (Fin.tail p.1) := fun p (hp : p.1 0 = 1) => by
    by_cases hz : Fin.tail p.1 ∈ Cube.boundary (Fin k)
    · have hs : u p.2 (p.1 0) = 1 := by
        simp [u, hp]
      simp only [w, dif_pos hz, hs]
      exact T.apply_one _
    · simp [w, hz, hp]
  have hS : ContinuousOn w S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : S => (u p.1.2 (p.1.1 0),
        (⟨Fin.tail p.1.1, p.2⟩ : Cube.boundary (Fin k))) :=
      (continuous_projIcc.comp (by fun_prop)).prodMk
        ((htail.comp continuous_subtype_val).subtype_mk _)
    exact (T.continuous.comp hc).congr fun p => by
      simp [w, domRestrict, show Fin.tail p.1.1 ∈ Cube.boundary (Fin k) from p.2]
  have hS₀ : ContinuousOn w S₀ := (f.continuous.comp (C.continuous.comp
    (htail.prodMk continuous_snd))).continuousOn.congr h₀
  have hS₁ : ContinuousOn w S₁ := (b.continuous.comp htail).continuousOn.congr h₁
  have hcl : ∀ t : I, IsClosed {p : (Fin (k + 1) → I) × I | p.1 0 = t} := fun t =>
    isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const
  have hw := (hS₀.union_of_isClosed hS₁ (hcl 0) (hcl 1)).union_of_isClosed hS
    ((hcl 0).union (hcl 1)) ((StableGluing.isClosed_cubeBoundary _).preimage htail)
  obtain ⟨W, hW, hW₀⟩ := exists_extension_sides_bottom
    (⟨fun q : Cube.boundary (Fin (k + 1)) × I => w (q.1.1, q.2),
      hw.comp_continuous (f := fun q : Cube.boundary (Fin (k + 1)) × I => (q.1.1, q.2))
        (by fun_prop) fun q => WeakEquivalence.mem_boundary_succ q.1.2⟩ :
      C(Cube.boundary (Fin (k + 1)) × I, Y))
    ⟨fun y => Γ' (Fin.tail y, y 0),
      Γ'.continuous.comp (WeakEquivalence.continuous_tail.prodMk (continuous_apply 0))⟩
    fun z => by
    change w (z.1, 0) = Γ' (Fin.tail z.1, z.1 0)
    rcases WeakEquivalence.mem_boundary_succ z.2 with (h' | h') | h'
    · rw [h₀ (z.1, 0) h', hC₀, h', hΓ'₀]
    · rw [h₁ (z.1, 0) h', h', hΓ'₁]
    · have hu : u 0 (z.1 0) = z.1 0 := by
        simp [u]
      simp only [w, dif_pos h', hu]
      exact (hΓ' ⟨_, h'⟩ _).symm
  refine ⟨⟨fun y => C (y, 1), by fun_prop⟩,
    ⟨fun q => W (Fin.cons q.2 q.1, 1), W.continuous.comp
      ((WeakEquivalence.continuous_cons.comp (continuous_snd.prodMk continuous_fst)).prodMk
        continuous_const)⟩, fun z => (hC z 1).trans (H.apply_one z), fun y => ?_, fun y => ?_,
    fun z t => ?_⟩
  · refine (hW ⟨_, WeakEquivalence.cons_mem_boundary_of_eq (Or.inl rfl) y⟩ 1).trans ?_
    exact (h₀ (Fin.cons 0 y, 1) rfl).trans (by simp)
  · refine (hW ⟨_, WeakEquivalence.cons_mem_boundary_of_eq (Or.inr rfl) y⟩ 1).trans ?_
    exact (h₁ (Fin.cons 1 y, 1) rfl).trans (by simp)
  · refine (hW ⟨_, WeakEquivalence.cons_mem_boundary_of_mem z.2 t⟩ 1).trans ?_
    have hu : (u 1 t : ℝ) = (1 + t) / 2 := by
      simp only [u, Icc.coe_one]
      rw [projIcc_of_mem _ ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩]
      ring
    simp only [ContinuousMap.coe_mk, w, Fin.tail_cons, Fin.cons_zero, dif_pos z.2]
    simp only [T, ContinuousMap.Homotopy.trans_apply]
    split_ifs with hle
    · have ht : t = 0 := Subtype.ext (le_antisymm
        (by rw [hu] at hle; show (t : ℝ) ≤ 0; linarith) t.2.1)
      subst ht
      refine ((congrArg (fun s => H₁ (s, z)) (Subtype.ext ?_ : _ = (1 : I))).trans
        (H₁.apply_one z)).trans (hh₀ z).symm
      simp [hu]
    · exact congrArg (fun s => h (z, s)) (Subtype.ext (by simp [hu]; ring))

/-- A homotopy given outside the top face extends to the boundary of the cube. -/
theorem exists_homotopic_extend (a : C(Cube.boundary (Fin (m + 1)), X))
    (g : C(I × (Fin (m + 1) → I), X))
    (hg : ∀ z : Cube.boundary (Fin (m + 1)), z.1 ∈ WeakEquivalence.cubeJ m → g (0, z) = a z) :
    ∃ a' : C(Cube.boundary (Fin (m + 1)), X), a'.Homotopic a ∧
      ∀ z : Cube.boundary (Fin (m + 1)), z.1 ∈ WeakEquivalence.cubeJ m → a' z = g (1, z) := by
  classical
  have hcons : Continuous fun s : Fin m → I => (Fin.cons 1 s : Fin (m + 1) → I) :=
    WeakEquivalence.continuous_cons.comp (continuous_const.prodMk continuous_id)
  obtain ⟨G, hG, hG₀⟩ := exists_extension_sides_bottom
    ⟨fun q : Cube.boundary (Fin m) × I => g (q.2, Fin.cons 1 q.1.1), g.continuous.comp
      (continuous_snd.prodMk (hcons.comp (continuous_subtype_val.comp continuous_fst)))⟩
    ⟨fun s => a ⟨_, WeakEquivalence.cons_mem_boundary_of_eq (Or.inr rfl) s⟩,
      a.continuous.comp (hcons.subtype_mk _)⟩ fun z =>
      hg ⟨_, WeakEquivalence.cons_mem_boundary_of_eq (Or.inr rfl) z.1⟩
        (Or.inr (z.2.imp fun j hj => by simpa using hj))
  let Φ : I × Cube.boundary (Fin (m + 1)) → X := fun q =>
    if q.2.1 0 = 1 then G (Fin.tail q.2.1, q.1) else g (q.1, q.2.1)
  have hJ : ∀ q : I × Cube.boundary (Fin (m + 1)), q.2.1 ∈ WeakEquivalence.cubeJ m →
      Φ q = g (q.1, q.2.1) := fun q hq => by
    by_cases h1 : q.2.1 0 = 1
    · have ht : Fin.tail q.2.1 ∈ Cube.boundary (Fin m) := hq.resolve_left (by simp [h1])
      simp only [Φ, if_pos h1]
      refine (hG ⟨_, ht⟩ q.1).trans ?_
      change g (q.1, Fin.cons 1 (Fin.tail q.2.1)) = _
      rw [← h1, Fin.cons_self_tail]
    · exact if_neg h1
  let S : Set (I × Cube.boundary (Fin (m + 1))) := {q | q.2.1 0 = 1}
  let S' : Set (I × Cube.boundary (Fin (m + 1))) := {q | q.2.1 ∈ WeakEquivalence.cubeJ m}
  have hclJ : IsClosed (WeakEquivalence.cubeJ m) := by
    convert isClosed_eq (WeakEquivalence.continuous_lensScale (n := m)) continuous_const using 1
    ext y
    exact WeakEquivalence.mem_cubeJ_iff y
  have hΦ : Continuous Φ := by
    rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed
      (((G.continuous.comp (((WeakEquivalence.continuous_tail.comp continuous_subtype_val).comp
        continuous_snd).prodMk continuous_fst))).continuousOn.congr (s := S) fun q hq => if_pos hq)
      ((g.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).continuousOn.congr (s := S') hJ)
      (isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
          continuous_const)
      (hclJ.preimage (continuous_subtype_val.comp continuous_snd))).mono fun q _ => ?_
    exact ((WeakEquivalence.mem_boundary_iff _).1 q.2.2).symm
  refine ⟨⟨fun z => Φ (1, z), by fun_prop⟩, ⟨ContinuousMap.Homotopy.symm
    { toFun := Φ
      continuous_toFun := hΦ
      map_zero_left := fun z => ?_
      map_one_left := fun z => rfl }⟩, fun z hz => hJ (1, z) hz⟩
  by_cases h1 : z.1 0 = 1
  · simp only [Φ, if_pos h1]
    refine (hG₀ _).trans (congrArg a (Subtype.ext ?_))
    change Fin.cons 1 (Fin.tail z.1) = z.1
    rw [← h1, Fin.cons_self_tail]
  · simp only [Φ, if_neg h1]
    exact hg z (((WeakEquivalence.mem_boundary_iff _).1 z.2).resolve_right h1)

/-- A map of the boundary of a cube is homotopic to one that is constant outside the top face. -/
theorem exists_homotopic_const_cubeJ (a : C(Cube.boundary (Fin (m + 1)), X)) :
    ∃ (x₁ : X) (a' : C(Cube.boundary (Fin (m + 1)), X)), a'.Homotopic a ∧
      ∀ z : Cube.boundary (Fin (m + 1)), z.1 ∈ WeakEquivalence.cubeJ m → a' z = x₁ := by
  have hmem : ∀ p : (Fin m → I) × I, p.1 ∈ Cube.boundary (Fin m) ∨ p.2 = 1 →
      (Fin.cons (unitInterval.symm p.2) p.1 : Fin (m + 1) → I) ∈ Cube.boundary (Fin (m + 1)) :=
    fun p hp => hp.elim (fun h => WeakEquivalence.cons_mem_boundary_of_mem h _)
      fun h => WeakEquivalence.cons_mem_boundary_of_eq (Or.inl (by simp [h])) _
  let seg : I × (Fin (m + 1) → I) → (Fin m → I) × I := fun q =>
    (fun i => unitInterval.symm q.1 * q.2 i.succ,
      unitInterval.symm (unitInterval.symm q.1 * q.2 0))
  let g : C(I × (Fin (m + 1) → I), X) :=
    ⟨fun q => a ⟨_, hmem _ (sidesRetract_mem (seg q))⟩, a.continuous.comp
      ((WeakEquivalence.continuous_cons.comp (((unitInterval.continuous_symm.comp continuous_snd)
        ).prodMk continuous_fst) |>.comp ((sidesRetract m).continuous.comp
          (by fun_prop : Continuous seg))).subtype_mk _)⟩
  obtain ⟨a', ha', hJ⟩ := exists_homotopic_extend a g fun z hz => by
    refine congrArg a (Subtype.ext ?_)
    have he : seg (0, z.1) = (Fin.tail z.1, unitInterval.symm (z.1 0)) := by
      simp [seg, Fin.tail_def]
    simp only [he]
    rw [sidesRetract_eq (hz.elim (fun h => Or.inr (by simp [h])) Or.inl)]
    simp [Fin.cons_self_tail]
  refine ⟨g (1, fun _ => 0), a', ha', fun z hz => (hJ z hz).trans (congrArg a (Subtype.ext ?_))⟩
  simp [seg]

/-- A map with cubes filling over every map of their boundaries is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_fills
    (h : ∀ (k : ℕ) (a : C(Cube.boundary (Fin k), X)), Fills f a) : f.IsWeakHomotopyEquiv :=
  DiagramSpectraModels.isWeakHomotopyEquiv_of_help fun k a b hab => by
    obtain ⟨c, Γ, hc, h₀, h₁, hΓ⟩ := h k a b ⟨fun q => b q.1, by fun_prop⟩
      (fun z => (hab z).symm) fun z => rfl
    exact ⟨c, hc, ⟨{ toFun := fun q => Γ (q.2, q.1)
                     continuous_toFun := by fun_prop
                     map_zero_left := h₀
                     map_one_left := h₁
                     prop' := fun t y hy => ((hΓ ⟨y, hy⟩ t).trans (hab ⟨y, hy⟩).symm).trans
                       (congrArg f (hc ⟨y, hy⟩)).symm }⟩⟩

/-- **CW approximation.** Every space receives a weak homotopy equivalence from a Hausdorff CW
complex. -/
theorem exists_cwComplex_isWeakHomotopyEquiv (B : Type) [TopologicalSpace B] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X))
      (f : C(X, B)), f.IsWeakHomotopyEquiv := by
  obtain ⟨X, _, _, _, f, hvert, hfill⟩ := exists_cwComplex_extensions B
  refine ⟨X, _, inferInstance, inferInstance, f, isWeakHomotopyEquiv_of_fills fun k => ?_⟩
  cases k with
  | zero =>
    intro a b h hh₀ hh₁
    have : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun z => z.2.elim fun i _ => i.elim0⟩
    obtain ⟨x, -, hx⟩ := hvert (b default)
    exact ⟨ContinuousMap.const _ x, ⟨fun q => b q.1, by fun_prop⟩, fun z => isEmptyElim z,
      fun y => (congrArg b (Subsingleton.elim y default)).trans hx.symm, fun y => rfl,
      fun z => isEmptyElim z⟩
  | succ m =>
    intro a
    -- deform onto a vertex outside the top face
    obtain ⟨x₁, a₁, ha₁, hJ₁⟩ := exists_homotopic_const_cubeJ a
    obtain ⟨p, hp, ⟨P⟩⟩ :=
      exists_homotopicRel_skeleton (ContinuousMap.const (Fin 0 → I) x₁)
    obtain ⟨a₂, ha₂, hJ₂⟩ := exists_homotopic_extend a₁
      ⟨fun q => P (q.1, default), by fun_prop⟩
      fun z hz => (P.apply_zero _).trans (hJ₁ z hz).symm
    have hx₀ : p default ∈ (skeleton (univ : Set X) (0 : ℕ) : Set X) := hp ⟨_, rfl⟩
    have hJ : ∀ z : Cube.boundary (Fin (m + 1)), z.1 ∈ WeakEquivalence.cubeJ m →
        a₂ z = p default := fun z hz => (hJ₂ z hz).trans (P.apply_one _)
    have hcons : Continuous fun s : Fin m → I => (Fin.cons 1 s : Fin (m + 1) → I) :=
      WeakEquivalence.continuous_cons.comp (continuous_const.prodMk continuous_id)
    -- compress the top face
    let v : C(Fin m → I, X) :=
      ⟨fun s => a₂ ⟨_, WeakEquivalence.cons_mem_boundary_of_eq (Or.inr rfl) s⟩,
        a₂.continuous.comp (hcons.subtype_mk _)⟩
    have hv : ∀ s ∈ Cube.boundary (Fin m), v s = p default := fun s hs =>
      hJ _ (Or.inr (hs.imp fun j hj => by simpa using hj))
    have hsk : (skeleton (univ : Set X) (0 : ℕ) : Set X) ⊆
        skeleton (univ : Set X) (m : ℕ∞) :=
      skeleton_mono (by simp)
    obtain ⟨v', hv', ⟨F⟩⟩ := exists_homotopicRel_skeleton v
    have hFb : ∀ t, ∀ s ∈ Cube.boundary (Fin m), F (t, s) = p default := fun t s hs =>
      (F.eq_fst t (show v s ∈ _ from (hv s hs).symm ▸ hsk hx₀)).trans (hv s hs)
    let Ψ : I × Cube.boundary (Fin (m + 1)) → X := fun q =>
      if q.2.1 0 = 1 then F (q.1, Fin.tail q.2.1) else p default
    have hΨJ : ∀ q : I × Cube.boundary (Fin (m + 1)), q.2.1 ∈ WeakEquivalence.cubeJ m →
        Ψ q = p default := fun q hq => by
      by_cases h1 : q.2.1 0 = 1
      · exact (if_pos h1).trans (hFb _ _ (hq.resolve_left (by simp [h1])))
      · exact if_neg h1
    have hΨ : Continuous Ψ := by
      rw [← continuousOn_univ]
      refine (ContinuousOn.union_of_isClosed
        ((F.continuous.comp (continuous_fst.prodMk ((WeakEquivalence.continuous_tail.comp
          continuous_subtype_val).comp continuous_snd))).continuousOn.congr
            (s := {q : I × Cube.boundary (Fin (m + 1)) | q.2.1 0 = 1}) fun q hq => if_pos hq)
        ((continuous_const (y := p default)).continuousOn.congr
          (s := {q : I × Cube.boundary (Fin (m + 1)) | WeakEquivalence.lensScale q.2.1 = 0})
            fun q hq =>
            hΨJ q ((WeakEquivalence.mem_cubeJ_iff _).2 hq))
        (isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
          continuous_const)
        (isClosed_eq (WeakEquivalence.continuous_lensScale.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).mono fun q _ => ?_
      exact ((WeakEquivalence.mem_boundary_iff _).1 q.2.2).symm.imp id
        (WeakEquivalence.mem_cubeJ_iff _).1
    let a₃ : C(Cube.boundary (Fin (m + 1)), X) := ⟨fun z => Ψ (1, z), by fun_prop⟩
    have ha₃ : a₃.Homotopic a₂ := ⟨ContinuousMap.Homotopy.symm
      { toFun := Ψ
        continuous_toFun := hΨ
        map_zero_left := fun z => by
          by_cases h1 : z.1 0 = 1
          · refine (if_pos h1).trans ((F.apply_zero _).trans (congrArg a₂ (Subtype.ext ?_)))
            change Fin.cons 1 (Fin.tail z.1) = z.1
            rw [← h1, Fin.cons_self_tail]
          · exact (if_neg h1).trans
              (hJ z (((WeakEquivalence.mem_boundary_iff _).1 z.2).resolve_right h1)).symm
        map_one_left := fun z => rfl }⟩
    refine ((Fills.of_homotopic ?_ ha₃).of_homotopic ha₂).of_homotopic ha₁
    -- fill over the skeleton
    intro b h hh₀ hh₁
    obtain ⟨G, hG, hG₁⟩ := exists_extension_sides_top h b hh₁
    have hdisc : Continuous fun y : Fin (m + 1) → ℝ =>
        (Fin.cons (discToCube y).1 (discToCube y).2 : Fin (m + 1) → I) :=
      WeakEquivalence.continuous_cons.comp continuous_discToCube
    let aS : C(sphere (0 : Fin (m + 1) → ℝ) 1, X) :=
      ⟨fun y => a₃ ⟨_, (discToCube_mem_boundary y).elim
        (fun e => WeakEquivalence.cons_mem_boundary_of_eq e _)
        fun e => WeakEquivalence.cons_mem_boundary_of_mem e _⟩,
        a₃.continuous.comp ((hdisc.comp continuous_subtype_val).subtype_mk _)⟩
    let bD : C(closedBall (0 : Fin (m + 1) → ℝ) 1, B) :=
      ⟨fun y => G (Fin.cons (discToCube y.1).1 (discToCube y.1).2, 0), G.continuous.comp
        ((hdisc.comp continuous_subtype_val).prodMk continuous_const)⟩
    obtain ⟨A, hA, hfA⟩ := hfill m aS bD (by
      rintro - ⟨y, rfl⟩
      simp only [aS, ContinuousMap.coe_mk, a₃, Ψ]
      split_ifs
      · rw [F.apply_one]
        exact hv' ⟨_, rfl⟩
      · exact hsk hx₀) fun y => ((hG _ 0).trans (hh₀ _)).symm
    let c : C(Fin (m + 1) → I, X) :=
      ⟨fun y => A ⟨cubeToDisc (y 0, Fin.tail y), cubeToDisc_mem_closedBall _⟩,
        A.continuous.comp ((continuous_cubeToDisc.comp ((continuous_apply 0).prodMk
          WeakEquivalence.continuous_tail)).subtype_mk _)⟩
    refine ⟨c, G, fun z => ?_, fun y => ?_, hG₁, hG⟩
    · refine (hA ⟨_, cubeToDisc_mem_sphere (WeakEquivalence.mem_boundary_succ z.2)⟩).trans ?_
      refine congrArg a₃ (Subtype.ext ?_)
      simp [discToCube_cubeToDisc, Fin.cons_self_tail]
    · refine Eq.symm ((hfA _).trans ?_)
      simp [bD, discToCube_cubeToDisc, Fin.cons_self_tail]

end CobordismProgram.BaseChange
