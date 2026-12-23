/-
Lemmas only: the edge maps of a cube with free vertex homology over points and their gauge.
-/
import Canon.Lemmas.FloerApplications.CharTwoKhovanov.CircleChain
import Canon.Lemmas.FloerApplications.KhovanovRank.CirclePoints
import Canon.Lemmas.FloerApplications.KhovanovRank.CliffordKoszul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Edge matrices of a cube over two elements and their gauge

A `PointCube` is a square-zero matrix over a ring `R` that raises the states of a diagram, whose
homology at every state is free over the functions at the points of the circles and whose edge
cones are killed, over `R` and over `R / t`, by the elements equal to `T` where the two circles at
the crossing agree.  The constant part of the matrix of a merge and the linear part of that of a
split are then matrices over `ZMod 2`; they are invertible and commute around the squares, so a
change of the generators makes all of them the identity.

## Main results

* `FarFloer.KhovanovRank.exists_potential`: commuting invertible edges are a coboundary.
* `FarFloer.KhovanovRank.PointCube.exists_gauged`: the generators with Khovanov's edge maps.
-/

open MvPolynomial Function KhovanovB Diagram Dowlin Matrix Finset

namespace FarFloer.KhovanovRank

/-- **Commuting invertible edges of a cube are a coboundary.** -/
theorem exists_potential {n : ℕ} {G : Type*} [Group G] (ρ : (Fin n → Bool) → Fin n → G)
    (hcomm : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ρ s c * ρ (update s c true) c' = ρ s c' * ρ (update s c' true) c) :
    ∃ η : (Fin n → Bool) → G, ∀ s c, s c = false → η (update s c true) = η s * ρ s c := by
  suffices h : ∀ S : Finset (Fin n), ∃ η : (Fin n → Bool) → G, ∀ s : Fin n → Bool,
      (∀ j, s j = true → j ∈ S) → ∀ c ∈ S, s c = false → η (update s c true) = η s * ρ s c by
    obtain ⟨η, hη⟩ := h univ
    exact ⟨η, fun s c hc => hη s (fun j _ => mem_univ j) c (mem_univ c) hc⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ _ c hc => absurd hc (notMem_empty c)⟩
  | insert d S _ ih =>
    obtain ⟨η, hη⟩ := ih
    refine ⟨fun s => if s d then η (update s d false) * ρ (update s d false) d else η s,
      fun s hs c hc hsc => ?_⟩
    rcases eq_or_ne c d with rfl | hcd
    · have h1 : update (update s c true) c false = s := by rw [update_idem, ← hsc, update_eq_self]
      simp [hsc, h1]
    have hcS : c ∈ S := (mem_insert.1 hc).resolve_left hcd
    have hs' : ∀ j, update s d false j = true → j ∈ S := fun j hj => by
      rcases eq_or_ne j d with rfl | hjd
      · simp at hj
      · rw [update_of_ne hjd] at hj
        exact (mem_insert.1 (hs j hj)).resolve_left hjd
    have hsc' : update s d false c = false := by rwa [update_of_ne hcd]
    have h3 := hη _ hs' c hcS hsc'
    cases hsd : s d with
    | false =>
      rw [← hsd, update_eq_self] at h3
      simpa [update_of_ne (Ne.symm hcd), hsd] using h3
    | true =>
      have h4 := hcomm _ c d hcd hsc' (update_self ..)
      have h5 : update (update s d false) d true = s := by rw [update_idem, ← hsd, update_eq_self]
      rw [h5] at h4
      simp only [update_of_ne (Ne.symm hcd), hsd, if_true, update_comm hcd]
      rw [h3, mul_assoc, mul_assoc, h4]

/-- **Free homology in another basis.** -/
theorem HasFreeHomology.changeBasis {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Fintype ι] [DecidableEq ι] {d : M →ₗ[A] M} {P : Ideal A} {g : ι → M}
    (h : HasFreeHomology d P g) {U V : Matrix ι ι A} (hVU : V * U = 1) (hUV : U * V = 1) :
    HasFreeHomology d P fun i => ∑ j, U i j • g j := by
  have hcomb : ∀ r : ι → A, ∑ i, r i • ∑ j, U i j • g j = ∑ j, (r ᵥ* U) j • g j := fun r => by
    simp only [smul_sum, smul_smul, Matrix.vecMul, dotProduct, sum_smul]
    exact sum_comm
  refine ⟨fun i => by simp [h.cycle], fun v hv => ?_, fun r => ?_⟩
  · obtain ⟨r, hr⟩ := h.gen v hv
    refine ⟨r ᵥ* V, ?_⟩
    rwa [hcomb, Matrix.vecMul_vecMul, hVU, Matrix.vecMul_one]
  · rw [hcomb, h.boundary_iff]
    refine ⟨fun hr i => ?_, fun hr j => Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hr i)⟩
    rw [← Matrix.vecMul_one r, ← hUV, ← Matrix.vecMul_vecMul]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hr j)

variable {D : PD} {R : Type} [CommRing R] [Algebra (ZMod 2) R]

/-- The value of a ring element at a set of circles of a state. -/
noncomputable def point (arcs : R →ₐ[ZMod 2] MvPolynomial D.Edge (Polynomial (ZMod 2)))
    (s : D.State) (ν : D.Circle s → Bool) : R →+* Polynomial (ZMod 2) :=
  ((pointEval ν).comp (rename (D.circleOf s)).toRingHom).comp arcs.toRingHom

/-- The elements that vanish at the points missing the marked circle. -/
noncomputable def pointIdeal (arcs : R →ₐ[ZMod 2] MvPolynomial D.Edge (Polynomial (ZMod 2)))
    (pt : D.Edge) (s : D.State) : Ideal R :=
  ⨅ ν : {ν : D.Circle s → Bool // ν (D.circleOf s pt) = false},
    RingHom.ker (point arcs s ν.1)

/-- Membership in `pointIdeal`. -/
theorem mem_pointIdeal {arcs : R →ₐ[ZMod 2] MvPolynomial D.Edge (Polynomial (ZMod 2))}
    {pt : D.Edge} {s : D.State} {r : R} :
    r ∈ pointIdeal arcs pt s ↔
      ∀ ν : D.Circle s → Bool, ν (D.circleOf s pt) = false → point arcs s ν r = 0 := by
  simp [pointIdeal, RingHom.mem_ker, Subtype.forall]

/-- The value off all circles does not depend on the state. -/
theorem point_bot (arcs : R →ₐ[ZMod 2] MvPolynomial D.Edge (Polynomial (ZMod 2))) (s : D.State)
    (r : R) : point arcs s (fun _ => false) r = pointEval (fun _ => false) (arcs r) :=
  pointEval_rename (D.circleOf s) _ (arcs r)

variable {σ : Type}

/-- The block of a matrix between the indices over two states. -/
def stateBlock {A : Type*} (v : σ → D.State) (M : Matrix σ σ A) (s t : D.State) :
    Matrix {x // v x = s} {x // v x = t} A :=
  M.submatrix Subtype.val Subtype.val

/-- The products of the blocks through the states between two states add up to zero. -/
theorem sum_stateBlock_mul_eq_zero [Fintype σ] {A : Type*} [CommRing A] {v : σ → D.State}
    {M : Matrix σ σ A} (hM : M * M = 0) (hle : ∀ x y, M x y ≠ 0 → v x ≤ v y) (s t : D.State)
    (S : Finset D.State) (hS : ∀ u, s ≤ u → u ≤ t → u ∈ S) :
    ∑ u ∈ S, stateBlock v M s u * stateBlock v M u t = 0 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.zero_apply, ← Matrix.zero_apply (α := A) x.1 y.1, ← hM,
    Matrix.mul_apply]
  rw [← sum_filter_of_ne (p := fun z => v z ∈ S) (fun z _ hz => hS _
    (x.2 ▸ hle _ _ (left_ne_zero_of_mul hz)) (y.2 ▸ hle _ _ (right_ne_zero_of_mul hz)))]
  rw [← sum_fiberwise_of_maps_to (g := v) (t := S) fun z hz => (mem_filter.1 hz).2]
  refine sum_congr rfl fun u hu => ?_
  have hfil : ((univ.filter fun z => v z ∈ S).filter fun z => v z = u) =
      univ.filter fun z => v z = u := by
    ext z
    simpa using fun h : v z = u => h ▸ hu
  rw [Matrix.mul_apply, hfil]
  exact (sum_subtype (univ.filter fun z => v z = u) (fun z => by simp)
    fun z => M x.1 z * M z y.1).symm

variable [Fintype σ]

/-- The element `z` kills the homology of the cone of a block. -/
def KillsCone {I J A : Type*} [CommRing A] [Fintype I] [Fintype J] (d : Matrix I I A)
    (d' : Matrix J J A) (f : Matrix I J A) (z : A) : Prop :=
  ∀ (v : I → A) (w : J → A), v ᵥ* d = 0 → v ᵥ* f + w ᵥ* d' = 0 →
    ∃ v' w', v' ᵥ* d = z • v ∧ v' ᵥ* f + w' ᵥ* d' = z • w

/-- A cube over the ring `R` with free homology over the points of the circles at its vertices
and killed edge cones, together with the reduction of `R` modulo `t`. -/
structure PointCube (D : PD) (pt : D.Edge) (R R₀ : Type) [CommRing R] [Algebra (ZMod 2) R]
    [CommRing R₀] [Algebra (ZMod 2) R₀] (σ : Type) [Fintype σ] (m : ℕ) where
  /-- The ring as polynomials in the arcs. -/
  arcs : R →ₐ[ZMod 2] MvPolynomial D.Edge (Polynomial (ZMod 2))
  /-- The variable of every arc is attained at all points. -/
  lift : ∀ e : D.Edge, ∃ r, ∀ (s : D.State) (ν : D.Circle s → Bool),
    ν (D.circleOf s pt) = false →
      point arcs s ν r = if ν (D.circleOf s e) then Polynomial.X else 0
  /-- The parameter. -/
  t : R
  arcs_t : arcs t = MvPolynomial.C Polynomial.X
  t_regular : ∀ r : R, t * r = 0 → r = 0
  /-- The reduction at `t = 0`. -/
  red : R →ₐ[ZMod 2] R₀
  red_surjective : Surjective red
  red_eq_zero : ∀ r : R, red r = 0 ↔ t ∣ r
  /-- The state of a generator. -/
  vertex : σ → D.State
  /-- The differential. -/
  matrix : Matrix σ σ R
  matrix_mul_self : matrix * matrix = 0
  vertex_le : ∀ x y, matrix x y ≠ 0 → vertex x ≤ vertex y
  /-- The generators of the homology of a state. -/
  gen : ∀ s, Fin m → ({x // vertex x = s} → R)
  free : ∀ s, HasFreeHomology (Matrix.vecMulLinear (stateBlock vertex matrix s s))
    (pointIdeal arcs pt s) (gen s)
  killer : ∀ (s : D.State) (c : D.Crossing), s c = false → ∃ z : R,
    (∀ (u : D.State) (ν : D.Circle u → Bool), ν (D.circleOf u pt) = false →
      point arcs u ν z = if ν (D.circleOf u (D.edgeOf (c, 0))) = ν (D.circleOf u (D.edgeOf (c, 2)))
        then Polynomial.X else 0) ∧
    KillsCone (stateBlock vertex matrix s s)
      (stateBlock vertex matrix (update s c true) (update s c true))
      (stateBlock vertex matrix s (update s c true)) z ∧
    KillsCone (stateBlock vertex (matrix.map red) s s)
      (stateBlock vertex (matrix.map red) (update s c true) (update s c true))
      (stateBlock vertex (matrix.map red) s (update s c true)) (red z)

namespace PointCube

variable {pt : D.Edge} {R₀ : Type} [CommRing R₀] [Algebra (ZMod 2) R₀] {m : ℕ}
  (Q : PointCube D pt R R₀ σ m)

/-- The differential of a state. -/
noncomputable abbrev diff (s : D.State) :
    ({x // Q.vertex x = s} → R) →ₗ[R] ({x // Q.vertex x = s} → R) :=
  Matrix.vecMulLinear (stateBlock Q.vertex Q.matrix s s)

/-- The map of a block. -/
noncomputable abbrev edge (s t : D.State) :
    ({x // Q.vertex x = s} → R) →ₗ[R] ({x // Q.vertex x = t} → R) :=
  Matrix.vecMulLinear (stateBlock Q.vertex Q.matrix s t)

/-- The polynomial in the arcs at `t = 0`. -/
noncomputable def squareFree : R →ₐ[ZMod 2] MvPolynomial D.Edge (ZMod 2) :=
  { (MvPolynomial.map (Polynomial.constantCoeff (R := ZMod 2))).comp Q.arcs.toRingHom with
    commutes' := fun a => RingHom.congr_fun (RingHom.ext_zmod
      (((MvPolynomial.map (Polynomial.constantCoeff (R := ZMod 2))).comp Q.arcs.toRingHom).comp
        (algebraMap (ZMod 2) R)) (algebraMap (ZMod 2) _)) a }

/-- The value of `squareFree`. -/
theorem squareFree_apply (r : R) :
    Q.squareFree r = MvPolynomial.map Polynomial.constantCoeff (Q.arcs r) :=
  rfl

/-- The value of `squareFree` in the circles of a state. -/
theorem rename_squareFree (s : D.State) (r : R) :
    rename (D.circleOf s) (Q.squareFree r) =
      MvPolynomial.map Polynomial.constantCoeff (rename (D.circleOf s) (Q.arcs r)) := by
  rw [Q.squareFree_apply, MvPolynomial.map_rename]

/-- The parameter at a point. -/
theorem point_t (s : D.State) (ν : D.Circle s → Bool) : point Q.arcs s ν Q.t = Polynomial.X := by
  simp [point, Q.arcs_t]

/-- Every polynomial in the arcs has its values attained by the ring. -/
theorem exists_point_eq (q : MvPolynomial D.Edge (Polynomial (ZMod 2))) :
    ∃ r, ∀ (s : D.State) (ν : D.Circle s → Bool), ν (D.circleOf s pt) = false →
      point Q.arcs s ν r = pointEval ν (rename (D.circleOf s) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.aeval Q.t a, fun s ν _ => ?_⟩
    have h : (point Q.arcs s ν).comp (Polynomial.aeval Q.t : Polynomial (ZMod 2) →ₐ[ZMod 2] R) =
        RingHom.id _ :=
      Polynomial.ringHom_ext' (RingHom.ext_zmod _ _) (by simp [Q.point_t])
    rw [rename_C, pointEval_C]
    exact RingHom.congr_fun h a
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    exact ⟨r + r', fun s ν hν => by simp [hr s ν hν, hr' s ν hν]⟩
  | mul_X p e hp =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := Q.lift e
    exact ⟨r * r', fun s ν hν => by simp [hr s ν hν, hr' s ν hν]⟩

/-- The kernel of the points is killed at `t = 0`. -/
theorem squareFree_mem {s : D.State} {r : R} (h : r ∈ pointIdeal Q.arcs pt s) :
    rename (D.circleOf s) (Q.squareFree r) ∈
      squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := by
  rw [rename_squareFree]
  exact map_mem_of_forall_pointEval_eq_zero fun ν hν => mem_pointIdeal.1 h ν hν

/-- Equal values give equal classes at `t = 0`. -/
theorem squareFree_sub_mem {s : D.State} {r : R} {q : MvPolynomial D.Edge (Polynomial (ZMod 2))}
    (h : ∀ ν : D.Circle s → Bool, ν (D.circleOf s pt) = false →
      point Q.arcs s ν r = pointEval ν (rename (D.circleOf s) q)) :
    rename (D.circleOf s) (Q.squareFree r) -
        MvPolynomial.map Polynomial.constantCoeff (rename (D.circleOf s) q) ∈
      squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := by
  rw [rename_squareFree, ← map_sub]
  refine map_mem_of_forall_pointEval_eq_zero fun ν hν => ?_
  rw [map_sub, ← h ν hν]
  exact sub_self _

/-- An element killed at `t = 0` is a multiple of `t` up to the kernel of the points. -/
theorem exists_sub_mem {s : D.State} {r : R}
    (h : rename (D.circleOf s) (Q.squareFree r) ∈
      squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)}) :
    ∃ r', r - Q.t * r' ∈ pointIdeal Q.arcs pt s := by
  rw [rename_squareFree] at h
  obtain ⟨q', hq'⟩ := exists_pointEval_eq_X_mul h
  obtain ⟨q, rfl⟩ := rename_surjective _ (D.circleOf_surjective s) q'
  obtain ⟨r', hr'⟩ := Q.exists_point_eq q
  refine ⟨r', mem_pointIdeal.2 fun ν hν => ?_⟩
  rw [map_sub, map_mul, Q.point_t, hr' s ν hν, ← hq' ν hν]
  exact sub_self _

/-- The differential of a state squares to zero. -/
theorem diff_diff (s : D.State) (v : {x // Q.vertex x = s} → R) : Q.diff s (Q.diff s v) = 0 := by
  have h := sum_stateBlock_mul_eq_zero Q.matrix_mul_self Q.vertex_le s s {s}
    fun u h1 h2 => mem_singleton.2 (le_antisymm h2 h1)
  rw [sum_singleton] at h
  simp only [diff, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, h, Matrix.vecMul_zero]

/-- The states between the ends of an edge. -/
theorem eq_or_eq_of_le {s : D.State} {c : D.Crossing} (hc : s c = false) {u : D.State}
    (h1 : s ≤ u) (h2 : u ≤ update s c true) : u = s ∨ u = update s c true := by
  have hout : ∀ j, j ≠ c → u j = s j := fun j hj =>
    le_antisymm (by simpa [update_of_ne hj] using h2 j) (h1 j)
  cases huc : u c with
  | false =>
    refine Or.inl (funext fun j => ?_)
    rcases eq_or_ne j c with rfl | hj
    exacts [huc.trans hc.symm, hout j hj]
  | true =>
    refine Or.inr (funext fun j => ?_)
    rcases eq_or_ne j c with rfl | hj
    · rw [update_self, huc]
    · rw [update_of_ne hj, hout j hj]

/-- An edge anticommutes with the differentials. -/
theorem diff_edge {s : D.State} {c : D.Crossing} (hc : s c = false)
    (v : {x // Q.vertex x = s} → R) :
    Q.diff (update s c true) (Q.edge s (update s c true) v) +
      Q.edge s (update s c true) (Q.diff s v) = 0 := by
  have hne : update s c true ≠ s := fun h => by simpa [hc] using congrFun h c
  have h := sum_stateBlock_mul_eq_zero Q.matrix_mul_self Q.vertex_le s (update s c true)
    {update s c true, s} fun u h1 h2 => by
      rcases eq_or_eq_of_le hc h1 h2 with rfl | rfl <;> simp
  rw [sum_pair hne] at h
  simp only [diff, edge, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← Matrix.vecMul_add, h,
    Matrix.vecMul_zero]

/-- An edge carries boundaries to boundaries. -/
theorem edge_mem_range {s : D.State} {c : D.Crossing} (hc : s c = false)
    {v : {x // Q.vertex x = s} → R} (hv : v ∈ LinearMap.range (Q.diff s)) :
    Q.edge s (update s c true) v ∈ LinearMap.range (Q.diff (update s c true)) := by
  obtain ⟨b, rfl⟩ := hv
  exact ⟨-Q.edge s (update s c true) b, by
    rw [map_neg, neg_eq_iff_add_eq_zero, Q.diff_edge hc b]⟩

/-- The two ways around a square agree on cycles up to boundaries. -/
theorem edge_edge {s : D.State} {c c' : D.Crossing} (hne : c ≠ c') (hc : s c = false)
    (hc' : s c' = false) {v : {x // Q.vertex x = s} → R} (hv : Q.diff s v = 0) :
    Q.edge (update s c true) (update (update s c true) c' true) (Q.edge s (update s c true) v) +
        Q.edge (update s c' true) (update (update s c true) c' true)
          (Q.edge s (update s c' true) v) ∈
      LinearMap.range (Q.diff (update (update s c true) c' true)) := by
  set t₁ := update s c true with ht₁
  set t₂ := update s c' true with ht₂
  set u := update t₁ c' true with hu
  have hu' : u = update t₂ c true := (update_comm hne true true s)
  have hval : ∀ w, s ≤ w → w ≤ u → w = s ∨ w = u ∨ w = t₁ ∨ w = t₂ := by
    intro w h1 h2
    cases hwc : w c' with
    | false =>
      have hle : w ≤ t₁ := fun j => by
        rcases eq_or_ne j c' with rfl | hj
        · simp [hwc]
        · simpa [hu, update_of_ne hj] using h2 j
      rcases eq_or_eq_of_le hc h1 hle with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    | true =>
      have hle : t₂ ≤ w := fun j => by
        rcases eq_or_ne j c' with rfl | hj
        · simp [hwc]
        · simpa [ht₂, update_of_ne hj] using h1 j
      rcases eq_or_eq_of_le (by simpa [ht₂, update_of_ne hne] using hc) hle (hu' ▸ h2) with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (h.trans hu'.symm))
  have h := sum_stateBlock_mul_eq_zero Q.matrix_mul_self Q.vertex_le s u {s, u, t₁, t₂}
    fun w h1 h2 => by rcases hval w h1 h2 with rfl | rfl | rfl | rfl <;> simp
  have e1 : t₁ c' = false := by rw [ht₁, update_of_ne hne.symm, hc']
  have d1 : s ≠ u := fun h => by simpa [hu, hc'] using congrFun h c'
  have d2 : s ≠ t₁ := fun h => by simpa [ht₁, hc] using congrFun h c
  have d3 : s ≠ t₂ := fun h => by simpa [ht₂, hc'] using congrFun h c'
  have d4 : u ≠ t₁ := fun h => by simpa [hu, e1] using congrFun h c'
  have d5 : u ≠ t₂ := fun h => by simpa [hu', ht₂, update_of_ne hne, hc] using congrFun h c
  have d6 : t₁ ≠ t₂ := fun h => by simpa [ht₂, e1] using congrFun h c'
  rw [sum_insert (by simp [d1, d2, d3]), sum_insert (by simp [d4, d5]), sum_pair d6] at h
  refine ⟨-Q.edge s u v, ?_⟩
  have h' := congrArg (Matrix.vecMul v) h
  simp only [Matrix.vecMul_add, Matrix.vecMul_zero, ← Matrix.vecMul_vecMul] at h'
  simp only [diff, Matrix.vecMulLinear_apply] at hv
  rw [hv, Matrix.zero_vecMul, zero_add] at h'
  simp only [diff, edge, Matrix.vecMulLinear_apply, Matrix.neg_vecMul]
  exact neg_eq_of_add_eq_zero_right h'

/-- Coefficients of the images of the generators. -/
theorem exists_rep : ∃ ρ : D.State → D.Crossing → Matrix (Fin m) (Fin m) R,
    ∀ s c, s c = false → ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ s c i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)) := by
  classical
  have h : ∀ s c i, ∃ r : Fin m → R, s c = false → Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, r k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)) := by
    intro s c i
    by_cases hc : s c = false
    · have h0 := Q.diff_edge hc (Q.gen s i)
      rw [(Q.free s).cycle, map_zero, add_zero] at h0
      exact ((Q.free _).gen _ h0).imp fun r hr _ => hr
    · exact ⟨0, fun h => absurd h hc⟩
  choose r hr using h
  exact ⟨fun s c => Matrix.of (r s c), fun s c hc i => hr s c i hc⟩

/-- The image of a combination of generators. -/
theorem edge_sum_smul_sub {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (r : Fin m → R) {v : {x // Q.vertex x = s} → R}
    (hv : v - ∑ i, r i • Q.gen s i ∈ LinearMap.range (Q.diff s)) :
    Q.edge s (update s c true) v - ∑ k, (r ᵥ* ρ) k • Q.gen (update s c true) k ∈
      LinearMap.range (Q.diff (update s c true)) := by
  have h1 := Q.edge_mem_range hc hv
  have h2 := Submodule.sum_mem _ fun i (_ : i ∈ univ) =>
    Submodule.smul_mem _ (r i) (hρ i)
  convert add_mem h1 h2 using 1
  simp only [map_sub, map_sum, map_smul, smul_sub, sum_sub_distrib, smul_sum, smul_smul,
    Matrix.vecMul, dotProduct, sum_smul]
  rw [sum_comm]
  abel

/-- An element of the kernel of the source carries the coefficients into that of the target. -/
theorem mul_rep_mem {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    {w : R} (hw : w ∈ pointIdeal Q.arcs pt s) (i k : Fin m) :
    w * ρ i k ∈ pointIdeal Q.arcs pt (update s c true) := by
  classical
  have hbd : ∑ j, (Pi.single i w : Fin m → R) j • Q.gen s j ∈ LinearMap.range (Q.diff s) :=
    ((Q.free s).boundary_iff _).2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hw
      · simp [hj]
  have h := Q.edge_sum_smul_sub hc hρ (Pi.single i w) (v := 0)
    (by rw [zero_sub]; exact neg_mem hbd)
  rw [map_zero, zero_sub, Submodule.neg_mem_iff] at h
  have := ((Q.free _).boundary_iff _).1 h k
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul] using this

/-- Whether the edge in the direction `c` out of `s` is a split. -/
abbrev IsSplit (s : D.State) (c : D.Crossing) : Prop :=
  D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2))

/-- At a split the coefficients vanish where the new circles have different values. -/
theorem point_rep_eq_zero {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (hsp : IsSplit s c) (i k : Fin m) {ν : D.Circle (update s c true) → Bool}
    (hν : ν (D.circleOf (update s c true) pt) = false)
    (hne : ν (D.circleOf (update s c true) (D.edgeOf (c, 0))) ≠
      ν (D.circleOf (update s c true) (D.edgeOf (c, 2)))) :
    point Q.arcs (update s c true) ν (ρ i k) = 0 := by
  obtain ⟨z, hz, -, -⟩ := Q.killer s c hc
  have hw : z + Q.t ∈ pointIdeal Q.arcs pt s := mem_pointIdeal.2 fun ν' hν' => by
    rw [map_add, hz s ν' hν', Q.point_t, if_pos (congrArg ν' hsp), CharTwo.add_self_eq_zero]
  have h := mem_pointIdeal.1 (Q.mul_rep_mem hc hρ hw i k) ν hν
  rw [map_mul, map_add, hz _ ν hν, if_neg hne, zero_add, Q.point_t, mul_eq_zero] at h
  exact h.resolve_left Polynomial.X_ne_zero

/-- The leading part of the matrix of an edge: the constant part at a merge, the linear part at a
split, of the values off all circles. -/
noncomputable def leading (s : D.State) (c : D.Crossing) :
    Matrix (Fin m) (Fin m) R → Matrix (Fin m) (Fin m) (ZMod 2) := fun ρ =>
  ρ.map fun r => (pointEval (fun _ => false) (Q.arcs r)).coeff (if IsSplit s c then 1 else 0)

/-- A split has no constant part. -/
theorem coeff_zero_rep {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (hsp : IsSplit s c) (i k : Fin m) :
    (pointEval (fun _ => false) (Q.arcs (ρ i k))).coeff 0 = 0 := by
  classical
  obtain ⟨hab, -⟩ := (CharTwoKhovanov.mergeOrSplit s c hc).split hsp
  rw [← point_bot Q.arcs (update s c true)]
  by_cases hbp : D.circleOf (update s c true) (D.edgeOf (c, 2)) = D.circleOf (update s c true) pt
  · exact (coeff_map_eq_of_split hab.symm (fun h => hab (h.trans hbp.symm))
      fun ν hν hne => Q.point_rep_eq_zero hc hρ hsp i k hν hne.symm).1
  · exact (coeff_map_eq_of_split hab hbp
      fun ν hν hne => Q.point_rep_eq_zero hc hρ hsp i k hν hne).1

/-- The two lowest coefficients at `t = 0` of the matrix of an edge are those of its leading part
times Khovanov's element. -/
theorem coeff_squareFree_rep {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (i k : Fin m) (ℓ : D.Circle (update s c true) → Bool)
    (hℓ : ℓ (D.circleOf (update s c true) pt) = false)
    (hdeg : ∑ a, (ℓ a).toNat ≤ if IsSplit s c then 1 else 0) :
    coeff (labelExp ℓ) (rename (D.circleOf (update s c true)) (Q.squareFree (ρ i k))) =
      Q.leading s c ρ i k * coeff (labelExp ℓ) (rename (D.circleOf (update s c true))
        (edgeFactor (D.circleOf s) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)))) := by
  classical
  rw [rename_squareFree, leading, Matrix.map_apply, edgeFactor]
  by_cases hsp : IsSplit s c
  · obtain ⟨hab, -⟩ := (CharTwoKhovanov.mergeOrSplit s c hc).split hsp
    rw [if_pos hsp] at hdeg
    simp only [if_pos hsp]
    rw [map_add, rename_X, rename_X, coeff_add]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0 | h1
    · have hℓ0 : ℓ = fun _ => false := funext fun a => by
        have := (sum_eq_zero_iff.1 h0) a (mem_univ a)
        cases hla : ℓ a
        · rfl
        · simp [hla] at this
      have hX : ∀ a,
          coeff (labelExp ℓ) (X a : MvPolynomial (D.Circle (update s c true)) (ZMod 2)) = 0 :=
        fun a => coeff_labelExp_eq_zero (isHomogeneous_X _ a) (by omega)
      rw [hX, hX, add_zero, mul_zero, hℓ0, coeff_map_labelExp_bot,
        ← Q.coeff_zero_rep hc hρ hsp i k, ← point_bot Q.arcs (update s c true)]
      rfl
    · obtain ⟨x, hx⟩ : ∃ x, ℓ x = true := by
        by_contra h
        push Not at h
        simp [funext fun a => Bool.eq_false_iff.2 (h a)] at h1
      have hℓx : ℓ = fun y => decide (y = x) := funext fun y => by
        rcases eq_or_ne y x with rfl | hy
        · simp [hx]
        · have hle : (ℓ x).toNat + (ℓ y).toNat ≤ ∑ a, (ℓ a).toNat := by
            rw [← sum_pair hy.symm (f := fun a => (ℓ a).toNat)]
            exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          cases hly : ℓ y
          · simp [hy]
          · rw [hx, hly] at hle; simp at hle; omega
      have hxp : x ≠ D.circleOf (update s c true) pt := fun h => by
        rw [← h, hx] at hℓ; exact Bool.noConfusion hℓ
      have hX : ∀ a, coeff (labelExp ℓ) (X a : MvPolynomial (D.Circle (update s c true)) (ZMod 2)) =
          if x = a then 1 else 0 := fun a => by
        rw [coeff_X]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · have h' := DFunLike.congr_fun h x
          rcases eq_or_ne x a with rfl | hxa
          · rfl
          · simp [hx, Finsupp.single_eq_of_ne hxa] at h'
        · ext y
          rw [hℓx, labelExp_apply, ← h, Finsupp.single_apply]
          rcases eq_or_ne x y with rfl | hy
          · simp
          · simp [hy, hy.symm]
      rw [hX, hX, ← point_bot Q.arcs (update s c true), hℓx]
      by_cases hbp : D.circleOf (update s c true) (D.edgeOf (c, 2)) =
          D.circleOf (update s c true) pt
      · have h := (coeff_map_eq_of_split hab.symm (fun h => hab (h.trans hbp.symm))
          fun ν hν hne => Q.point_rep_eq_zero hc hρ hsp i k hν hne.symm).2 x hxp
        refine h.trans ?_
        by_cases ha : x = D.circleOf (update s c true) (D.edgeOf (c, 0))
        · rw [if_pos (Or.inr ha), if_pos ha, if_neg (by rw [ha]; exact hab), add_zero, mul_one]
          rfl
        · have hb : x ≠ D.circleOf (update s c true) (D.edgeOf (c, 2)) := hbp ▸ hxp
          rw [if_neg (by tauto), if_neg ha, if_neg hb, add_zero, mul_zero]
      · have h := (coeff_map_eq_of_split hab hbp
          fun ν hν hne => Q.point_rep_eq_zero hc hρ hsp i k hν hne).2 x hxp
        refine h.trans ?_
        by_cases ha : x = D.circleOf (update s c true) (D.edgeOf (c, 0))
        · rw [if_pos (Or.inl ha), if_pos ha, if_neg (by rw [ha]; exact hab), add_zero, mul_one]
          rfl
        · by_cases hb : x = D.circleOf (update s c true) (D.edgeOf (c, 2))
          · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb, zero_add, mul_one]
            rfl
          · rw [if_neg (by tauto), if_neg ha, if_neg hb, add_zero, mul_zero]
  · rw [if_neg hsp] at hdeg
    simp only [if_neg hsp]
    have hℓ0 : ℓ = fun _ => false := funext fun a => by
      have := (sum_eq_zero_iff.1 (Nat.le_zero.1 hdeg)) a (mem_univ a)
      cases hla : ℓ a
      · rfl
      · simp [hla] at this
    rw [hℓ0, coeff_map_labelExp_bot, ← point_bot Q.arcs (update s c true), map_one,
      show labelExp (fun _ => false : D.Circle (update s c true) → Bool) = 0 by ext; simp,
      coeff_zero_one, mul_one]
    rfl

/-- The value off all circles. -/
noncomputable def base : R →ₐ[ZMod 2] Polynomial (ZMod 2) :=
  { (pointEval (fun _ : D.Edge => false)).comp Q.arcs.toRingHom with
    commutes' := fun a => RingHom.congr_fun (RingHom.ext_zmod
      (((pointEval (fun _ : D.Edge => false)).comp Q.arcs.toRingHom).comp
        (algebraMap (ZMod 2) R)) (algebraMap (ZMod 2) _)) a }

/-- The leading part as the coefficient of the value off all circles. -/
theorem leading_apply (s : D.State) (c : D.Crossing) (ρ : Matrix (Fin m) (Fin m) R) :
    Q.leading s c ρ = ρ.map fun r => (Q.base r).coeff (if IsSplit s c then 1 else 0) :=
  rfl

/-- The values off all circles of the matrix of an edge start at the leading part. -/
theorem dvd_base_rep {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (i k : Fin m) : Polynomial.X ^ (if IsSplit s c then 1 else 0 : ℕ) ∣ Q.base (ρ i k) := by
  split_ifs with hsp
  · rw [pow_one, Polynomial.X_dvd_iff]
    exact Q.coeff_zero_rep hc hρ hsp i k
  · rw [pow_zero]
    exact one_dvd _

/-- The leading parts multiply. -/
theorem coeff_mul_of_dvd {p q : Polynomial (ZMod 2)} {a b : ℕ} (hp : Polynomial.X ^ a ∣ p)
    (hq : Polynomial.X ^ b ∣ q) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  rw [mul_mul_mul_comm, ← pow_add, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

/-- The number of circles after an edge. -/
theorem card_update {s : D.State} {c : D.Crossing} (hc : s c = false) :
    Fintype.card (D.Circle (update s c true)) + 1 =
      Fintype.card (D.Circle s) + 2 * (if IsSplit s c then 1 else 0) := by
  rcases PlanarCube.card_circle_update D.isPlanar s c hc with ⟨he, h⟩ | ⟨he, h⟩
  · rw [if_neg he, h, mul_zero, add_zero]
  · rw [if_pos he, h]

/-- **The leading parts commute around the squares.** -/
theorem leading_comm {ρ : D.State → D.Crossing → Matrix (Fin m) (Fin m) R}
    (hρ : ∀ s c, s c = false → ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ s c i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    {s : D.State} {c c' : D.Crossing} (hne : c ≠ c') (hc : s c = false) (hc' : s c' = false) :
    Q.leading s c (ρ s c) * Q.leading (update s c true) c' (ρ (update s c true) c') =
      Q.leading s c' (ρ s c') * Q.leading (update s c' true) c (ρ (update s c' true) c) := by
  have hc₁ : update s c true c' = false := by rw [update_of_ne hne.symm, hc']
  have hc₂ : update s c' true c = false := by rw [update_of_ne hne, hc]
  have hu : update (update s c' true) c true = update (update s c true) c' true :=
    (update_comm hne true true s).symm
  set u := update (update s c true) c' true
  -- the sum of the two products has coefficients in the kernel of the points
  have key : ∀ i k, (ρ s c * ρ (update s c true) c') i k +
      (ρ s c' * ρ (update s c' true) c) i k ∈ pointIdeal Q.arcs pt u := by
    intro i
    have h1 := Q.edge_sum_smul_sub hc₁ (hρ _ c' hc₁) (ρ s c i) (hρ s c hc i)
    have h2 := Q.edge_sum_smul_sub hc₂ (hρ _ c hc₂) (ρ s c' i) (hρ s c' hc' i)
    rw [hu] at h2
    have h3 := Q.edge_edge hne hc hc' ((Q.free s).cycle i)
    refine ((Q.free u).boundary_iff
      (fun k => (ρ s c * ρ (update s c true) c') i k + (ρ s c' * ρ (update s c' true) c) i k)).1 ?_
    convert sub_mem h3 (add_mem h1 h2) using 1
    simp only [Matrix.mul_apply_eq_vecMul, add_smul, sum_add_distrib]
    abel
  ext i k
  have hk := mem_pointIdeal.1 (key i k) (fun _ => false) rfl
  rw [point_bot] at hk
  change Q.base _ = 0 at hk
  rw [map_add, CharTwo.add_eq_zero, Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum] at hk
  have hk' := congrArg (fun p : Polynomial (ZMod 2) => p.coeff
    ((if IsSplit s c then 1 else 0) + if IsSplit (update s c true) c' then 1 else 0)) hk
  have hn : ((if IsSplit s c then 1 else 0) + if IsSplit (update s c true) c' then 1 else 0 : ℕ) =
      (if IsSplit s c' then 1 else 0) + if IsSplit (update s c' true) c then 1 else 0 := by
    have e1 := card_update hc
    have e2 := card_update hc₁
    have e3 := card_update hc'
    have e4 := card_update hc₂
    rw [hu] at e4
    change Fintype.card (D.Circle u) + 1 = _ at e2
    generalize (if IsSplit s c then 1 else 0 : ℕ) = n1 at *
    generalize (if IsSplit (update s c true) c' then 1 else 0 : ℕ) = n2 at *
    generalize (if IsSplit s c' then 1 else 0 : ℕ) = n3 at *
    generalize (if IsSplit (update s c' true) c then 1 else 0 : ℕ) = n4 at *
    omega
  simp only [map_mul, Polynomial.finsetSum_coeff] at hk'
  simp only [Matrix.mul_apply, leading_apply, Matrix.map_apply]
  refine Eq.trans ?_ (hk'.trans ?_)
  · exact sum_congr rfl fun j _ => (coeff_mul_of_dvd (Q.dvd_base_rep hc (hρ s c hc) i j)
      (Q.dvd_base_rep hc₁ (hρ _ c' hc₁) j k)).symm
  · rw [hn]
    exact sum_congr rfl fun j _ => coeff_mul_of_dvd (Q.dvd_base_rep hc' (hρ s c' hc') i j)
      (Q.dvd_base_rep hc₂ (hρ _ c hc₂) j k)

/-- The reduction of a vector. -/
noncomputable abbrev redVec (s : D.State) :
    ({x // Q.vertex x = s} → R) →ₗ[ZMod 2] ({x // Q.vertex x = s} → R₀) :=
  Q.red.toLinearMap.compLeft _

/-- The reduction of a block. -/
theorem redVec_vecMul (s u : D.State) (v : {x // Q.vertex x = s} → R) :
    Q.redVec s v ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s u =
      Q.redVec u (v ᵥ* stateBlock Q.vertex Q.matrix s u) :=
  funext fun y => (RingHom.map_vecMul Q.red.toRingHom (stateBlock Q.vertex Q.matrix s u) v y).symm

/-- A vector killed by the reduction is a multiple of the parameter. -/
theorem exists_smul_of_redVec_eq_zero {s : D.State} {v : {x // Q.vertex x = s} → R}
    (h : Q.redVec s v = 0) : ∃ w, v = Q.t • w := by
  choose w hw using fun x => (Q.red_eq_zero (v x)).1 (congrFun h x)
  exact ⟨w, funext hw⟩

/-- The reduction kills the multiples of the parameter. -/
theorem redVec_smul_t {s : D.State} (w : {x // Q.vertex x = s} → R) :
    Q.redVec s (Q.t • w) = 0 :=
  funext fun x => show Q.red (Q.t * w x) = 0 by rw [map_mul, (Q.red_eq_zero _).2 dvd_rfl, zero_mul]

/-- The cycles at `t = 0` are combinations of the generators up to boundaries. -/
theorem exists_red_sub_mem {s : D.State} {v : {x // Q.vertex x = s} → R₀}
    (hv : v ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s s = 0) :
    ∃ r : Fin m → R, ∃ b, v - Q.redVec s (∑ i, r i • Q.gen s i) =
      b ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s s := by
  choose w hw using fun x => Q.red_surjective (v x)
  have hvw : v = Q.redVec s w := funext fun x => (hw x).symm
  rw [hvw, redVec_vecMul] at hv
  obtain ⟨y, hy⟩ := Q.exists_smul_of_redVec_eq_zero hv
  have hy0 : Q.diff s y = 0 := funext fun x => Q.t_regular _ (by
    have h := congrFun (congrArg (Q.diff s) hy) x
    rw [map_smul] at h
    exact h.symm.trans (congrFun (Q.diff_diff s w) x))
  obtain ⟨r', a, ha⟩ := (Q.free s).gen y hy0
  have hr' : ∀ i, Q.t * r' i ∈ pointIdeal Q.arcs pt s := by
    refine ((Q.free s).boundary_iff _).1 ⟨w - Q.t • a, ?_⟩
    rw [map_sub, map_smul, ha, show Q.diff s w = Q.t • y from hy, smul_sub, sub_sub_cancel,
      smul_sum]
    simp only [smul_smul]
  obtain ⟨b, hb⟩ : ∑ i, r' i • Q.gen s i ∈ LinearMap.range (Q.diff s) :=
    ((Q.free s).boundary_iff r').2 fun i => mem_pointIdeal.2 fun ν hν => by
      have h := mem_pointIdeal.1 (hr' i) ν hν
      rw [map_mul, Q.point_t, mul_eq_zero] at h
      exact h.resolve_left Polynomial.X_ne_zero
  obtain ⟨r, b', hr⟩ := (Q.free s).gen (w - Q.t • (a + b)) (by
    rw [map_sub, map_smul, map_add, ha, hb, sub_add_cancel, show Q.diff s w = Q.t • y from hy,
      sub_self])
  refine ⟨r, Q.redVec s b', ?_⟩
  rw [redVec_vecMul, show b' ᵥ* stateBlock Q.vertex Q.matrix s s =
    w - Q.t • (a + b) - ∑ i, r i • Q.gen s i from hr, hvw, map_sub, map_sub, redVec_smul_t,
    sub_zero]

/-- **The boundaries at `t = 0` among the combinations of the generators.** -/
theorem red_mem_iff {s : D.State} (r : Fin m → R) :
    (∃ b, b ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s s =
        Q.redVec s (∑ i, r i • Q.gen s i)) ↔
      ∀ i, rename (D.circleOf s) (Q.squareFree (r i)) ∈
        squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := by
  constructor
  · rintro ⟨b₀, hb₀⟩
    choose b hb using fun x => Q.red_surjective (b₀ x)
    have hbb : b₀ = Q.redVec s b := funext fun x => (hb x).symm
    rw [hbb, redVec_vecMul, ← sub_eq_zero, ← map_sub] at hb₀
    obtain ⟨y, hy⟩ := Q.exists_smul_of_redVec_eq_zero hb₀
    change Q.diff s b - _ = _ at hy
    have hy0 : Q.diff s y = 0 := funext fun x => Q.t_regular _ (by
      have h := congrFun (congrArg (Q.diff s) hy) x
      simp only [map_sub, map_sum, map_smul, Q.diff_diff, (Q.free s).cycle, smul_zero,
        sum_const_zero, sub_zero] at h
      exact h.symm)
    obtain ⟨r', a, ha⟩ := (Q.free s).gen y hy0
    have h := ((Q.free s).boundary_iff fun i => r i + Q.t * r' i).1 ⟨b - Q.t • a, by
      rw [map_sub, map_smul, ha, smul_sub, sub_eq_iff_eq_add.1 hy]
      simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
      abel⟩
    intro i
    have h' := Q.squareFree_mem (h i)
    rwa [map_add, map_mul, Q.squareFree_apply Q.t, Q.arcs_t, MvPolynomial.map_C,
      Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, map_zero, zero_mul, add_zero] at h'
  · intro h
    choose r' hr' using fun i => Q.exists_sub_mem (h i)
    obtain ⟨b, hb⟩ := ((Q.free s).boundary_iff _).2 hr'
    refine ⟨Q.redVec s b, ?_⟩
    rw [redVec_vecMul]
    change Q.redVec s (Q.diff s b) = _
    rw [hb]
    simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum]
    rw [map_sub, redVec_smul_t, sub_zero]

/-- At a split the leading part has a left inverse. -/
theorem isUnit_leading_of_isSplit {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (hsp : IsSplit s c) : IsUnit (Q.leading s c ρ) := by
  classical
  obtain ⟨z, hz, hk, -⟩ := Q.killer s c hc
  have hu : ∀ k, ∃ u : Fin m → R, ∀ l, (if l = k then z else 0) - (u ᵥ* ρ) l ∈
      pointIdeal Q.arcs pt (update s c true) := by
    intro k
    have hcyc : Q.diff (update s c true) (Q.gen (update s c true) k) = 0 := (Q.free _).cycle k
    obtain ⟨v', w', hv', hw'⟩ := hk 0 (Q.gen (update s c true) k) (Matrix.zero_vecMul _)
      (by rw [Matrix.zero_vecMul, zero_add]; exact hcyc)
    obtain ⟨u, hu⟩ := (Q.free s).gen v' (hv'.trans (smul_zero z))
    refine ⟨u, ((Q.free _).boundary_iff _).1 ?_⟩
    have h1 := Q.edge_sum_smul_sub hc hρ u hu
    have h2 : Q.diff (update s c true) w' ∈ LinearMap.range (Q.diff (update s c true)) := ⟨_, rfl⟩
    convert add_mem h1 h2 using 1
    simp only [sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
    rw [← hw']
    simp only [diff, edge, Matrix.vecMulLinear_apply]
    abel
  choose u hu using hu
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun k j => (Q.base (u k j)).coeff 0) (Matrix.ext fun k l => ?_))
  have h := mem_pointIdeal.1 (hu k l) (fun _ => false) rfl
  rw [point_bot] at h
  change Q.base _ = 0 at h
  have hz' : Q.base z = Polynomial.X := by
    have h' := hz s (fun _ => false) rfl
    rwa [point_bot, if_pos rfl] at h'
  rw [map_sub, sub_eq_zero] at h
  have h' := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
  simp only [apply_ite Q.base, map_zero, hz', Matrix.vecMul, dotProduct, map_sum, map_mul,
    Polynomial.finsetSum_coeff] at h'
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (h'.symm.trans ?_)
  · rw [leading_apply, Matrix.map_apply, if_pos hsp, Matrix.of_apply]
    exact (coeff_mul_of_dvd (a := 0) (b := 1) (by simp)
      (by simpa [if_pos hsp] using Q.dvd_base_rep hc hρ j l)).symm
  · rcases eq_or_ne l k with rfl | hlk
    · simp
    · simp [hlk, hlk.symm]

/-- At a merge the leading part is injective. -/
theorem isUnit_leading_of_not_isSplit {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (hsp : ¬ IsSplit s c) : IsUnit (Q.leading s c ρ) := by
  classical
  obtain ⟨z, hz, -, hk⟩ := Q.killer s c hc
  obtain ⟨hab, hab', -⟩ := (CharTwoKhovanov.mergeOrSplit s c hc).merge hsp
  have R' := (CharTwoKhovanov.mergeOrSplit s c hc).merge hsp
  rw [← Matrix.vecMul_injective_iff_isUnit, ← Matrix.coe_vecMulLinear,
    injective_iff_map_eq_zero]
  intro v hv
  change v ᵥ* Q.leading s c ρ = 0 at hv
  set a := D.circleOf s (D.edgeOf (c, 0)) with ha
  set b := D.circleOf s (D.edgeOf (c, 2)) with hb
  set p := D.circleOf s pt with hp
  -- one of the two circles is left out of the monomial
  obtain ⟨x, y, hxy, hxp⟩ : ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ x ≠ p := by
    by_cases h : a = p
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
  have hyx : y ≠ x := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [hab.symm, hab]
  set S := (univ.erase p).erase x with hS
  obtain ⟨e, he⟩ := (D.circleOf_surjective s).hasRightInverse
  set q : MvPolynomial D.Edge (Polynomial (ZMod 2)) := ∏ C ∈ S, X (e C) with hq
  obtain ⟨r, hr⟩ := Q.exists_point_eq q
  set t := update s c true with ht
  set I := fun u : D.State =>
    squareIdeal (ZMod 2) (D.Circle u) ⊔ Ideal.span {X (D.circleOf u pt)} with hI
  have hsq : ∀ (u : D.State) (C : D.Circle u) (w : MvPolynomial (D.Circle u) (ZMod 2)),
      X C ∣ w → X C * w ∈ I u := by
    rintro u C _ ⟨w, rfl⟩
    have h : (X C * X C : MvPolynomial (D.Circle u) (ZMod 2)) =
        (X C ^ 2 - X (D.circleOf u pt) ^ 2) +
          X (D.circleOf u pt) * X (D.circleOf u pt) := by ring
    rw [← mul_assoc]
    refine Ideal.mul_mem_right _ _ ?_
    rw [h]
    exact add_mem (Ideal.mem_sup_left (sq_sub_sq_mem _ _))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  have hp' : ∀ (u : D.State) (w : MvPolynomial (D.Circle u) (ZMod 2)),
      X (D.circleOf u pt) * w ∈ I u := fun u w =>
    Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hrq : ∀ u, rename (D.circleOf u) (Q.squareFree r) -
      ∏ C ∈ S, X (D.circleOf u (e C)) ∈ I u := fun u => by
    have h := Q.squareFree_sub_mem (s := u) (r := r) (q := q) (hr u)
    simpa [hq, map_prod] using h
  -- the monomial kills the image
  set V : Fin m → R := fun i => algebraMap (ZMod 2) R (v i) * r with hV
  have himg : ∀ k, rename (D.circleOf t) (Q.squareFree ((V ᵥ* ρ) k)) ∈ I t := by
    intro k
    set f := rename (D.circleOf t)
      (Q.squareFree (∑ i, algebraMap (ZMod 2) R (v i) * ρ i k)) with hf
    have hsum : (V ᵥ* ρ) k = r * ∑ i, algebraMap (ZMod 2) R (v i) * ρ i k := by
      simp only [Matrix.vecMul, dotProduct, hV, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hsum, map_mul, map_mul, ← hf]
    suffices hprod : (∏ C ∈ S, X (D.circleOf t (e C))) * f ∈ I t by
      have h := add_mem (Ideal.mul_mem_right f _ (hrq t)) hprod
      rwa [sub_mul, sub_add_cancel] at h
    have hf0 : coeff 0 f = 0 := by
      rw [show (0 : D.Circle t →₀ ℕ) = labelExp fun _ => false by ext; simp, hf,
        rename_squareFree, coeff_map_labelExp_bot]
      change (point Q.arcs t (fun _ => false) _).coeff 0 = 0
      rw [point_bot]
      change (Q.base _).coeff 0 = 0
      simp only [map_sum, map_mul, AlgHom.commutes, Polynomial.finsetSum_coeff,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
      have h := congrFun hv k
      simp only [Matrix.vecMul, dotProduct, leading_apply, Matrix.map_apply, if_neg hsp] at h
      exact h
    rw [f.as_sum, mul_sum]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨C, hC⟩ : ∃ C, n C ≠ 0 := by
      by_contra h
      push Not at h
      rw [show n = 0 from Finsupp.ext h, mem_support_iff] at hn
      exact hn hf0
    obtain ⟨n', rfl⟩ := le_iff_exists_add.1
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hC) : Finsupp.single C 1 ≤ n)
    rw [← one_mul (coeff _ f), ← monomial_mul, ← mul_assoc]
    refine Ideal.mul_mem_right _ _ ?_
    rw [mul_comm, ← X]
    obtain ⟨w, hw⟩ := D.circleOf_surjective t C
    by_cases hCp : C = D.circleOf t pt
    · exact hCp ▸ hp' t _
    refine hsq t C _ ?_
    -- every unmarked circle of the target contains one of the monomial
    obtain ⟨w', hw', hw'S⟩ : ∃ w', D.circleOf t w' = C ∧ D.circleOf s w' ∈ S := by
      have hne : ∀ w', D.circleOf t w' = C → D.circleOf s w' ≠ p := fun w' h h' =>
        hCp (h.symm.trans ((R'.2.2 w' pt).2 (Or.inl h')))
      by_cases hwx : D.circleOf s w = x
      · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 : D.circleOf t (D.edgeOf (c, 2)) = C :=
            hw ▸ (R'.2.2 _ w).2 (Or.inr ⟨Or.inr rfl, Or.inl (hwx.trans h1)⟩)
          exact ⟨_, h3, mem_erase.2 ⟨fun h => hyx (h2.trans h),
            mem_erase.2 ⟨hne _ h3, mem_univ _⟩⟩⟩
        · have h3 : D.circleOf t (D.edgeOf (c, 0)) = C :=
            hw ▸ (R'.2.2 _ w).2 (Or.inr ⟨Or.inl rfl, Or.inr (hwx.trans h1)⟩)
          exact ⟨_, h3, mem_erase.2 ⟨fun h => hyx (h2.trans h),
            mem_erase.2 ⟨hne _ h3, mem_univ _⟩⟩⟩
      · exact ⟨w, hw, mem_erase.2 ⟨hwx, mem_erase.2 ⟨hne w hw, mem_univ _⟩⟩⟩
    have he' : D.circleOf t (e (D.circleOf s w')) = C :=
      hw' ▸ (R'.2.2 _ w').2 (Or.inl (he _))
    rw [← he']
    exact Finset.dvd_prod_of_mem (fun C => X (D.circleOf t (e C))) hw'S
  -- so the killer kills the combination
  have hcyc : Q.redVec s (∑ i, V i • Q.gen s i) ᵥ*
      stateBlock Q.vertex (Q.matrix.map Q.red) s s = 0 := by
    rw [redVec_vecMul]
    change Q.redVec s (Q.diff s _) = 0
    simp [(Q.free s).cycle]
  obtain ⟨w, hw⟩ := (Q.red_mem_iff (s := t) (V ᵥ* ρ)).2 himg
  obtain ⟨d', hd'⟩ := Q.edge_sum_smul_sub hc hρ V (v := ∑ i, V i • Q.gen s i)
    (by rw [sub_self]; exact zero_mem _)
  obtain ⟨v', -, hv', -⟩ := hk (Q.redVec s (∑ i, V i • Q.gen s i)) (-(w + Q.redVec t d')) hcyc (by
    rw [redVec_vecMul, Matrix.neg_vecMul, Matrix.add_vecMul, redVec_vecMul, hw, ← map_add,
      ← sub_eq_add_neg, ← map_sub]
    change Q.redVec t (Q.edge s t _ - (_ + Q.diff t d')) = 0
    change Q.diff t d' = Q.edge s t (∑ i, V i • Q.gen s i) - ∑ k, (V ᵥ* ρ) k • Q.gen t k at hd'
    rw [hd', add_sub_cancel, sub_self, map_zero])
  have hmem := (Q.red_mem_iff fun i => z * V i).1 ⟨v', by
    rw [hv']
    simp only [mul_smul, ← smul_sum]
    funext i
    show Q.red z * Q.red _ = Q.red (z * _)
    rw [map_mul]⟩
  funext i
  have hz' : rename (D.circleOf s) (Q.squareFree z) - (X a + X b) ∈ I s := by
    have h := Q.squareFree_sub_mem (s := s) (r := z)
      (q := MvPolynomial.C Polynomial.X + X (D.edgeOf (c, 0)) + X (D.edgeOf (c, 2)))
      fun ν hν => by
        rw [hz s ν hν]
        simp only [map_add, rename_C, rename_X, pointEval_C, pointEval_X]
        cases ν (D.circleOf s (D.edgeOf (c, 0))) <;> cases ν (D.circleOf s (D.edgeOf (c, 2))) <;>
          simp [CharTwo.add_self_eq_zero]
    simpa [add_assoc] using h
  have hi := hmem i
  rw [hV, map_mul, map_mul, map_mul, map_mul, AlgHom.commutes, MvPolynomial.algebraMap_eq,
    rename_C, ← mul_assoc,
    mul_comm _ (MvPolynomial.C (v i)), mul_assoc] at hi
  set M := ∏ C ∈ S, (X (D.circleOf s (e C)) : MvPolynomial (D.Circle s) (ZMod 2)) with hM
  have hzr : rename (D.circleOf s) (Q.squareFree z) * rename (D.circleOf s) (Q.squareFree r) -
      (X a + X b) * M ∈ I s := by
    convert add_mem (Ideal.mul_mem_right (rename (D.circleOf s) (Q.squareFree r)) _ hz')
      (Ideal.mul_mem_left _ (X a + X b) (hrq s)) using 1
    ring
  have hyM : X y * M ∈ I s := by
    by_cases hyp : y = p
    · exact hyp ▸ hp' s M
    refine hsq s y M ?_
    have hyS : y ∈ S := mem_erase.2 ⟨hyx, mem_erase.2 ⟨hyp, mem_univ y⟩⟩
    exact (dvd_of_eq (congrArg X (he y)).symm).trans
      (Finset.dvd_prod_of_mem (fun C => X (D.circleOf s (e C))) hyS)
  have htop : MvPolynomial.C (v i) * (X x * M) ∈ I s := by
    have h1 := sub_mem hi (Ideal.mul_mem_left _ (MvPolynomial.C (v i)) hzr)
    have h2 := sub_mem h1 (Ideal.mul_mem_left _ (MvPolynomial.C (v i)) hyM)
    convert h2 using 1
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have hMx : X x * M = monomial (labelExp fun C => decide (C ≠ p)) 1 := by
    rw [monomial_labelExp, hM, prod_congr rfl fun C _ => by rw [he C],
      mul_prod_erase (univ.erase p) (fun C => (X C : MvPolynomial (D.Circle s) (ZMod 2)))
        (mem_erase.2 ⟨hxp, mem_univ x⟩), ← prod_filter_ne_one (s := univ.erase p)]
    rw [prod_filter_ne_one, ← filter_ne', prod_filter]
    exact prod_congr rfl fun C _ => by by_cases hC : C = p <;> simp [hC]
  have := (mem_sup_span_X_iff p _).1 htop (fun C => decide (C ≠ p)) (by simp)
  rw [hMx, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, if_pos rfl] at this
  exact this

/-- The leading part of an edge is invertible. -/
theorem isUnit_leading {s : D.State} {c : D.Crossing} (hc : s c = false)
    {ρ : Matrix (Fin m) (Fin m) R}
    (hρ : ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true))) :
    IsUnit (Q.leading s c ρ) := by
  by_cases hsp : IsSplit s c
  exacts [Q.isUnit_leading_of_isSplit hc hρ hsp, Q.isUnit_leading_of_not_isSplit hc hρ hsp]

/-- **The gauge.**  There are generators of the vertex homology in which the lowest coefficients
at `t = 0` of every edge are Khovanov's. -/
theorem exists_gauged : ∃ g : ∀ s, Fin m → ({x // Q.vertex x = s} → R),
    (∀ s, HasFreeHomology (Q.diff s) (pointIdeal Q.arcs pt s) (g s)) ∧
      ∃ ρ : D.State → D.Crossing → Matrix (Fin m) (Fin m) R, ∀ s c, s c = false → ∀ i,
        Q.edge s (update s c true) (g s i) - ∑ k, ρ s c i k • g (update s c true) k ∈
          LinearMap.range (Q.diff (update s c true)) ∧
        ∀ k (ℓ : D.Circle (update s c true) → Bool),
          ℓ (D.circleOf (update s c true) pt) = false →
          ∑ a, (ℓ a).toNat ≤ (if IsSplit s c then 1 else 0) →
          coeff (labelExp ℓ) (rename (D.circleOf (update s c true)) (Q.squareFree (ρ s c i k))) =
            if i = k then coeff (labelExp ℓ) (rename (D.circleOf (update s c true))
              (edgeFactor (D.circleOf s) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)))) else 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := Q.exists_rep
  let Φ : D.State → D.Crossing → (Matrix (Fin m) (Fin m) (ZMod 2))ˣ := fun s c =>
    if hc : s c = false then (Q.isUnit_leading hc (hρ s c hc)).unit else 1
  obtain ⟨η, hη⟩ := exists_potential Φ fun s c c' hne hc hc' => by
    have hc₁ : update s c true c' = false := by rw [update_of_ne hne.symm, hc']
    have hc₂ : update s c' true c = false := by rw [update_of_ne hne, hc]
    apply Units.ext
    simp only [Φ, dif_pos hc, dif_pos hc', dif_pos hc₁, dif_pos hc₂, Units.val_mul,
      IsUnit.unit_spec]
    exact Q.leading_comm hρ hne hc hc'
  let up : Matrix (Fin m) (Fin m) (ZMod 2) →+* Matrix (Fin m) (Fin m) R :=
    (algebraMap (ZMod 2) R).mapMatrix
  let U : D.State → Matrix (Fin m) (Fin m) R := fun s => up (η s).val
  let V : D.State → Matrix (Fin m) (Fin m) R := fun s => up ((η s)⁻¹).val
  have hUV : ∀ s, U s * V s = 1 := fun s => by
    rw [← map_mul, Units.mul_inv, map_one]
  have hVU : ∀ s, V s * U s = 1 := fun s => by
    rw [← map_mul, Units.inv_mul, map_one]
  let g : ∀ s, Fin m → ({x // Q.vertex x = s} → R) := fun s i => ∑ j, U s i j • Q.gen s j
  have hg : ∀ s, HasFreeHomology (Q.diff s) (pointIdeal Q.arcs pt s) (g s) := fun s =>
    (Q.free s).changeBasis (hVU s) (hUV s)
  refine ⟨g, hg, fun s c => U s * ρ s c * V (update s c true), fun s c hc i => ?_⟩
  have hrep : ∀ j, Q.edge s (update s c true) (g s j) -
      ∑ k, (U s * ρ s c * V (update s c true)) j k • g (update s c true) k ∈
        LinearMap.range (Q.diff (update s c true)) := fun j => by
    have h := Q.edge_sum_smul_sub hc (hρ s c hc) (U s j) (v := g s j)
      (by rw [sub_self]; exact zero_mem _)
    convert h using 2
    rw [show U s j ᵥ* ρ s c = (U s * ρ s c) j from rfl]
    simp only [g, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ?_
    rw [← Matrix.mul_apply, Matrix.mul_assoc, hVU, Matrix.mul_one]
  refine ⟨hrep i, fun k ℓ hℓ hdeg => ?_⟩
  have hlead : Q.leading s c (U s * ρ s c * V (update s c true)) = 1 := by
    have h : (η s).val * Q.leading s c (ρ s c) * ((η (update s c true))⁻¹).val = 1 := by
      rw [hη s c hc, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (Q.leading s c _),
        show Q.leading s c (ρ s c) = (Φ s c).val by simp [Φ, hc], Units.mul_inv, Matrix.mul_one,
        Units.mul_inv]
    rw [← h]
    ext a b
    simp only [leading_apply, Matrix.map_apply, Matrix.mul_apply, U, V, up,
      RingHom.mapMatrix_apply, map_sum, map_mul, AlgHom.commutes, Polynomial.finsetSum_coeff,
      Polynomial.algebraMap_eq, sum_mul, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
  let Q' : PointCube D pt R R₀ σ m := { Q with gen := g, free := hg }
  have hcoeff := Q'.coeff_squareFree_rep hc hrep i k ℓ hℓ hdeg
  refine hcoeff.trans ?_
  change Q.leading s c _ i k * _ = _
  rw [hlead, Matrix.one_apply, ite_mul, one_mul, zero_mul]

end PointCube

end FarFloer.KhovanovRank
