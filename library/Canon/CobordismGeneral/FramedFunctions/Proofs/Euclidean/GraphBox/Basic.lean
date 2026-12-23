import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphJets
import Canon.CobordismGeneral.FramedFunctions.Proofs.ImplicitGraph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Boxes in which the vanishing of the first partial derivatives is a graph

Where the Hessian of a family on `m + r` variables is nondegenerate on the first `m` coordinates,
the points at which the first `m` partial derivatives vanish form, in a box, the graph of a
section over the last `r` coordinates and the parameter.  The critical points of the family there
are those of its restriction to the section.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.tailCoord`, `padZero`: the last coordinates and
  their inclusion.
* `CobordismGeneral.FramedFunctions.Euclidean.IsGraphBox`: such a box with its section.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_isGraphBox`: boxes exist around a zero.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {m r l : ℕ}

/-- The last `r` of `m + r` coordinates. -/
def tailCoord (m r : ℕ) : (Fin (m + r) → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd m i)

/-- The first `m` of `m + r` coordinates. -/
def headCoord (m r : ℕ) : (Fin (m + r) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd r i)

/-- The last `r` coordinates as vectors with the first `m` coordinates zero. -/
def padZero (m r : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin (m + r) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.addCases (fun _ ↦ 0) (fun j ↦ ContinuousLinearMap.proj j) i

/-- The first `m` coordinates as vectors with the last `r` coordinates zero. -/
def padEnd (m r : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + r) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.addCases (fun j ↦ ContinuousLinearMap.proj j) (fun _ ↦ 0) i

/-- The last coordinates are read off. -/
@[simp]
theorem tailCoord_apply (x : Fin (m + r) → ℝ) (i : Fin r) :
    tailCoord m r x i = x (Fin.natAdd m i) := rfl

/-- The first coordinates are read off. -/
@[simp]
theorem headCoord_apply (x : Fin (m + r) → ℝ) (i : Fin m) :
    headCoord m r x i = x (Fin.castAdd r i) := rfl

/-- Padding with zeros keeps the last coordinates. -/
@[simp]
theorem padZero_natAdd (z : Fin r → ℝ) (i : Fin r) : padZero m r z (Fin.natAdd m i) = z i := by
  simp [padZero]

/-- Padding with zeros has first coordinates zero. -/
@[simp]
theorem padZero_castAdd (z : Fin r → ℝ) (i : Fin m) : padZero m r z (Fin.castAdd r i) = 0 := by
  simp [padZero]

/-- Padding at the end has last coordinates zero. -/
@[simp]
theorem padEnd_natAdd (y : Fin m → ℝ) (i : Fin r) : padEnd m r y (Fin.natAdd m i) = 0 := by
  simp [padEnd]

/-- Padding at the end keeps the first coordinates. -/
@[simp]
theorem padEnd_castAdd (y : Fin m → ℝ) (i : Fin m) : padEnd m r y (Fin.castAdd r i) = y i := by
  simp [padEnd]

/-- The last coordinates of a vector padded by zeros are the given ones. -/
@[simp]
theorem tailCoord_padZero (z : Fin r → ℝ) : tailCoord m r (padZero m r z) = z := by
  ext i; simp

/-- The first coordinates of a vector padded at the end are the given ones. -/
@[simp]
theorem headCoord_padEnd (y : Fin m → ℝ) : headCoord m r (padEnd m r y) = y := by
  ext i; simp

/-- A vector is the sum of its first and its last coordinates. -/
theorem padEnd_add_padZero (x : Fin (m + r) → ℝ) :
    padEnd m r (headCoord m r x) + padZero m r (tailCoord m r x) = x := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- Padding both and adding is Mathlib's `Fin.append`. -/
theorem padEnd_add_padZero_eq_append (y : Fin m → ℝ) (z : Fin r → ℝ) :
    padEnd m r y + padZero m r z = Fin.append y z := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- The level `m` of the flag consists of the vectors without last coordinates. -/
theorem mem_flag_iff_tailCoord {x : Fin (m + r) → ℝ} :
    x ∈ flag (m + r) m ↔ tailCoord m r x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ h _ (by simp), fun h i ↦ ?_⟩
  refine Fin.addCases (fun j hj ↦ ?_) (fun j _ ↦ congrFun h j) i
  exact absurd hj (by simp [j.2])

/-- The first coordinates span the level `m` of the flag. -/
theorem padEnd_mem_flag (y : Fin m → ℝ) : padEnd m r y ∈ flag (m + r) m :=
  mem_flag_iff_tailCoord.2 (by ext i; simp)

/-- The differential of a family on the first `m` coordinates. -/
def headDeriv (f : Point (m + r) l → ℝ) (q : Point (m + r) l) : (Fin m → ℝ) →L[ℝ] ℝ :=
  (fibreDeriv f q).comp (padEnd m r)

/-- It vanishes exactly when the differential vanishes on the level `m` of the flag. -/
theorem headDeriv_eq_zero_iff {f : Point (m + r) l → ℝ} {q : Point (m + r) l} :
    headDeriv f q = 0 ↔ ∀ u ∈ flag (m + r) m, fibreDeriv f q u = 0 := by
  refine ⟨fun h u hu ↦ ?_,
    fun h ↦ ContinuousLinearMap.ext fun y ↦ h _ (padEnd_mem_flag y)⟩
  have h' := padEnd_add_padZero u
  rw [mem_flag_iff_tailCoord.1 hu, map_zero, add_zero] at h'
  rw [← h']
  exact DFunLike.congr_fun h _

/-- A box in which the zeros of the first `m` partial derivatives form the graph of a section
over the last coordinates and the parameter, and in which the block of these coordinates is
nondegenerate. -/
structure IsGraphBox (f : Point (m + r) l → ℝ) (V : Set (Point (m + r) l))
    (D : Set (Point r l)) (σ : Point r l → Fin (m + r) → ℝ) : Prop where
  /-- The box is open. -/
  isOpen : IsOpen V
  /-- The domain of the section is open. -/
  isOpen_domain : IsOpen D
  /-- The family is smooth along the variables in the box. -/
  smooth : IsSmoothAlongFibres f V
  /-- The section is smooth along the variables. -/
  smooth_section : IsSmoothAlongFibres σ D
  /-- The section keeps the last coordinates. -/
  tail_section : ∀ v ∈ D, tailCoord m r (σ v) = v.1
  /-- The section stays in the box. -/
  section_mem : ∀ v ∈ D, (σ v, v.2) ∈ V
  /-- The zeros in the box are the graph. -/
  zero_iff : ∀ q ∈ V, (∀ u ∈ flag (m + r) m, fibreDeriv f q u = 0) ↔
    (tailCoord m r q.1, q.2) ∈ D ∧ q.1 = σ (tailCoord m r q.1, q.2)
  /-- The block is nondegenerate in the box. -/
  regular : ∀ q ∈ V, ∀ y ∈ flag (m + r) m,
    (∀ v ∈ flag (m + r) m, fibreDeriv (fibreDeriv f) q y v = 0) → y = 0

/-- The section of a graph box is a block graph. -/
theorem IsGraphBox.isBlockGraph {f : Point (m + r) l → ℝ} {V : Set (Point (m + r) l)}
    {D : Set (Point r l)} {σ : Point r l → Fin (m + r) → ℝ} (h : IsGraphBox f V D σ) :
    IsBlockGraph f V D σ where
  isOpen_domain := h.isOpen
  isOpen_base := h.isOpen_domain
  smooth := h.smooth
  smooth_graph := h.smooth_section
  mem_domain := h.section_mem
  apply_coord v hv i := congrFun (h.tail_section v hv) i
  fibreDeriv_apply_eq_zero v hv := by
    refine (h.zero_iff _ (h.section_mem v hv)).2 ?_
    simpa [h.tail_section v hv] using hv

/-- Joining first and last coordinates. -/
private def joinEquiv (m r : ℕ) : ((Fin m → ℝ) × (Fin r → ℝ)) ≃L[ℝ] (Fin (m + r) → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((padEnd m r).coprod (padZero m r)) ((headCoord m r).prod (tailCoord m r))
    (fun w ↦ Prod.ext (by ext i; simp) (by ext i; simp))
    fun x ↦ padEnd_add_padZero x

/-- Joining two blocks pads each and adds. -/
private theorem joinEquiv_apply (w : (Fin m → ℝ) × (Fin r → ℝ)) :
    joinEquiv m r w = padEnd m r w.1 + padZero m r w.2 := rfl

/-- In joined coordinates the block is nondegenerate exactly where the derivative in the first
coordinates of the differential on them is injective. -/
private theorem injective_firstDeriv_headDeriv_iff {f : Point (m + r) l → ℝ}
    {U : Set (Point (m + r) l)} (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (w : ((Fin m → ℝ) × (Fin r → ℝ)) × stdSimplex ℝ (Fin (l + 1)))
    (hw : (joinEquiv m r w.1, w.2) ∈ U) :
    (∀ y ∈ flag (m + r) m, (∀ v ∈ flag (m + r) m,
        fibreDeriv (fibreDeriv f) (joinEquiv m r w.1, w.2) y v = 0) → y = 0) ↔
      Function.Injective (firstDeriv (fun w ↦ headDeriv f (joinEquiv m r w.1, w.2)) w) := by
  let pre : ((Fin (m + r) → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.precomp ℝ (padEnd m r)
  have hfirst : ∀ y v, firstDeriv (fun w ↦ headDeriv f (joinEquiv m r w.1, w.2)) w y v =
      fibreDeriv (fibreDeriv f) (joinEquiv m r w.1, w.2) (padEnd m r y) (padEnd m r v) := by
    intro y v
    have hd : HasFDerivAt (fun e ↦ headDeriv f (joinEquiv m r e, w.2))
        ((pre.comp (fibreDeriv (fibreDeriv f) (joinEquiv m r w.1, w.2))).comp
          (joinEquiv m r : _ →L[ℝ] _)) w.1 :=
      (pre.hasFDerivAt.comp (joinEquiv m r w.1) ((hf.fibreDeriv hU).hasFDerivAt hw)).comp w.1
        (joinEquiv m r).hasFDerivAt
    change fibreDeriv (fun w ↦ headDeriv f (joinEquiv m r w.1, w.2)) w (y, 0) v = _
    rw [show fibreDeriv (fun w ↦ headDeriv f (joinEquiv m r w.1, w.2)) w = _ from hd.fderiv]
    simp [pre, joinEquiv_apply]
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h y hy
    have := h _ (padEnd_mem_flag (r := r) y) fun v hv ↦ by
      have hv' := padEnd_add_padZero v
      rw [mem_flag_iff_tailCoord.1 hv, map_zero, add_zero] at hv'
      rw [← hv', ← hfirst, hy]
      rfl
    simpa using congrArg (headCoord m r) this
  · intro h y hy hyv
    have hy' := padEnd_add_padZero y
    rw [mem_flag_iff_tailCoord.1 hy, map_zero, add_zero] at hy'
    rw [← hy', h (headCoord m r y) (ContinuousLinearMap.ext fun v ↦ ?_), map_zero]
    rw [hfirst, hy', hyv _ (padEnd_mem_flag v)]
    rfl

/-- **Boxes exist.** Around a point at which the first `m` partial derivatives vanish and their
block is nondegenerate there is a graph box inside any given open set around it. -/
theorem exists_isGraphBox {f : Point (m + r) l → ℝ} {U : Set (Point (m + r) l)} (hU : IsOpen U)
    (hf : IsSmoothAlongFibres f U) {q₀ : Point (m + r) l} (hq : q₀ ∈ U)
    (h₀ : ∀ u ∈ flag (m + r) m, fibreDeriv f q₀ u = 0)
    (hreg : ∀ y ∈ flag (m + r) m,
      (∀ v ∈ flag (m + r) m, fibreDeriv (fibreDeriv f) q₀ y v = 0) → y = 0) :
    ∃ V D σ, IsGraphBox f V D σ ∧ q₀ ∈ V ∧ V ⊆ U := by
  let J := joinEquiv m r
  let R : ((Fin m → ℝ) × (Fin r → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → Point (m + r) l :=
    fun w ↦ (J w.1, w.2)
  have hR : Continuous R := (J.continuous.comp continuous_fst).prodMk continuous_snd
  have hf' := hf.fibreDeriv hU
  let G : ((Fin m → ℝ) × (Fin r → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → (Fin m → ℝ) →L[ℝ] ℝ :=
    fun w ↦ headDeriv f (R w)
  have hG : IsSmoothAlongFibres G (R ⁻¹' U) :=
    (hf'.comp_left (ContinuousLinearMap.precomp ℝ (padEnd m r))).comp_right hU
      J.toContinuousLinearMap
  have hinj : ∀ w ∈ R ⁻¹' U, (∀ y ∈ flag (m + r) m,
      (∀ v ∈ flag (m + r) m, fibreDeriv (fibreDeriv f) (R w) y v = 0) → y = 0) ↔
      Function.Injective (firstDeriv G w) :=
    injective_firstDeriv_headDeriv_iff hU hf
  let w₀ : ((Fin m → ℝ) × (Fin r → ℝ)) × stdSimplex ℝ (Fin (l + 1)) :=
    ((headCoord m r q₀.1, tailCoord m r q₀.1), q₀.2)
  have hw₀ : R w₀ = q₀ := Prod.ext (padEnd_add_padZero q₀.1) rfl
  have hw₀U : w₀ ∈ R ⁻¹' U := by rwa [mem_preimage, hw₀]
  have hinj₀ : Function.Injective (firstDeriv G w₀) := (hinj w₀ hw₀U).1 (by rwa [hw₀])
  let A : (Fin m → ℝ) ≃L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
    (LinearMap.linearEquivOfInjective (firstDeriv G w₀).toLinearMap hinj₀ (by
      rw [← LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap]
      simp)).toContinuousLinearEquiv
  obtain ⟨B, W, η, hB, hW, hyB, hvW, -, hη, hηB, hbox, hiff⟩ :=
    exists_implicitGraph (hU.preimage hR) hG (v₀ := (w₀.1.2, w₀.2)) hw₀U
      (show headDeriv f (R w₀) = 0 by rw [hw₀]; exact headDeriv_eq_zero_iff.2 h₀) A
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  let split : Point (m + r) l → (Fin m → ℝ) × Point r l :=
    fun q ↦ (headCoord m r q.1, (tailCoord m r q.1, q.2))
  have hsplit : Continuous split := by fun_prop
  let σ : Point r l → Fin (m + r) → ℝ := fun v ↦ padEnd m r (η v) + padZero m r v.1
  have hσs : IsSmoothAlongFibres σ W :=
    (hη.comp_left (padEnd m r)).add
      ((IsSmoothAlongFibres.of_contDiff (padZero m r).contDiff).mono (subset_univ W))
  have hsplitσ : ∀ v ∈ W, split (σ v, v.2) = (η v, v) := fun v _ ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl) <;> simp [split, σ]
  have hR' : ∀ q : Point (m + r) l, R (((split q).1, (split q).2.1), (split q).2.2) = q :=
    fun q ↦ Prod.ext (padEnd_add_padZero q.1) rfl
  refine ⟨split ⁻¹' (B ×ˢ W), W, σ, ?_, ⟨hyB, hvW⟩, fun q hq ↦ ?_⟩
  · refine ⟨(hB.prod hW).preimage hsplit, hW, hf.mono fun q hq ↦ ?_, hσs, fun v hv ↦ ?_,
      fun v hv ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · simpa [hR'] using (hbox _ hq.1 _ hq.2).1
    · exact congrArg (fun p ↦ p.2.1) (hsplitσ v hv)
    · rw [mem_preimage, hsplitσ v hv]
      exact ⟨hηB hv, hv⟩
    · rw [← headDeriv_eq_zero_iff]
      have h := hiff _ hq.1 _ hq.2
      simp only [G, hR'] at h
      rw [h]
      refine ⟨fun he ↦ ⟨hq.2, ?_⟩, fun he ↦ ?_⟩
      · conv_lhs => rw [← padEnd_add_padZero q.1,
          show headCoord m r q.1 = η (tailCoord m r q.1, q.2) from he]
      · change headCoord m r q.1 = η (tailCoord m r q.1, q.2)
        conv_lhs => rw [he.2]
        ext i
        simp [σ]
    · have hw : (((split q).1, (split q).2.1), (split q).2.2) ∈ R ⁻¹' U := (hbox _ hq.1 _ hq.2).1
      obtain ⟨A', hA'⟩ := (hbox _ hq.1 _ hq.2).2
      have := (hinj _ hw).2 (by rw [← hA']; exact A'.injective)
      rwa [hR'] at this
  · simpa [hR'] using (hbox _ hq.1 _ hq.2).1

end CobordismGeneral.FramedFunctions.Euclidean
