/-
The cone torsion of a subdivision with twisted and with trivial coefficients.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Carried
import Canon.Lemmas.SpineCalculus.Torsion.PrefixBlocks
import Canon.Lemmas.SpineCalculus.Torsion.QuasiIso
import Canon.Triangulation.Torsion

/-!
# Subdivisions do not change the ratio of torsions

Let `A` subdivide `T` linearly and let chain maps between the twisted complexes carry each simplex
into its closed simplex and each vertex to itself.  If they are quasi-isomorphisms on the
subcomplexes for the trivial coefficients, such a map is unique, and on every simplex of `T` it is
the map of the trivial coefficients moved by the transports of that simplex.  For unimodular
coefficients the torsion of its cone is therefore that of the trivial coefficients.

## Main definitions

* `SpineCalculus.blockAt`, `SpineCalculus.simplexDiag`, `SpineCalculus.incidence`
* `SpineCalculus.IsSubdivisionMap`, `SpineCalculus.HasAcyclicRestrictions`

## Main results

* `SpineCalculus.IsSubdivisionMap.blockAt_eq_transport`
* `SpineCalculus.matTorsion_coneMat_eq_trivial_of_subdivision`
-/

noncomputable section

open Matrix

namespace SpineCalculus

open SpineCalculus.Torsion Singular AbstractSimplicialComplex

section Blocks

variable {F : Type*} [Field F] {r : ℕ} {α β δ : Type*}

/-- The block of a pair of indices. -/
def blockAt (M : Matrix (α × Fin r) (β × Fin r) F) (a : α) (b : β) : Matrix (Fin r) (Fin r) F :=
  M.submatrix (Prod.mk a) (Prod.mk b)

/-- A matrix is zero when its blocks are. -/
theorem eq_zero_of_blockAt {M : Matrix (α × Fin r) (β × Fin r) F}
    (h : ∀ a b, blockAt M a b = 0) : M = 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  exact congrFun (congrFun (h a b) i) j

/-- The blocks of a product. -/
theorem blockAt_mul [Fintype β] (M : Matrix (α × Fin r) (β × Fin r) F)
    (N : Matrix (β × Fin r) (δ × Fin r) F) (a : α) (c : δ) :
    blockAt (M * N) a c = ∑ b, blockAt M a b * blockAt N b c := by
  ext i k
  simp [blockAt, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The blocks of a vector under a matrix. -/
theorem mulVec_apply_block [Fintype β] (M : Matrix (α × Fin r) (β × Fin r) F) (x : β × Fin r → F)
    (a : α) (i : Fin r) : (M *ᵥ x) (a, i) = (∑ b, blockAt M a b *ᵥ fun l => x (b, l)) i := by
  simp [blockAt, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

variable [DecidableEq α]

/-- The matrix with the given blocks on the diagonal. -/
def simplexDiag (G : α → Matrix (Fin r) (Fin r) F) : Matrix (α × Fin r) (α × Fin r) F :=
  (blockDiagonal G).submatrix Prod.swap Prod.swap

/-- The blocks of a block diagonal matrix. -/
theorem blockAt_simplexDiag (G : α → Matrix (Fin r) (Fin r) F) (a b : α) :
    blockAt (simplexDiag G) a b = if a = b then G a else 0 := by
  ext i j
  by_cases h : a = b <;> simp [blockAt, simplexDiag, blockDiagonal_apply, h]

/-- The blocks of a block diagonal matrix times a matrix. -/
theorem blockAt_simplexDiag_mul [Fintype α] (G : α → Matrix (Fin r) (Fin r) F)
    (M : Matrix (α × Fin r) (β × Fin r) F) (a : α) (b : β) :
    blockAt (simplexDiag G * M) a b = G a * blockAt M a b := by
  simp [blockAt_mul, blockAt_simplexDiag]

/-- The blocks of a matrix times a block diagonal matrix. -/
theorem blockAt_mul_simplexDiag [Fintype α] (G : α → Matrix (Fin r) (Fin r) F)
    (M : Matrix (β × Fin r) (α × Fin r) F) (b : β) (a : α) :
    blockAt (M * simplexDiag G) b a = blockAt M b a * G a := by
  simp [blockAt_mul, blockAt_simplexDiag]

/-- The determinant of a block diagonal matrix. -/
theorem det_simplexDiag [Fintype α] (G : α → Matrix (Fin r) (Fin r) F) :
    (simplexDiag G).det = ∏ a, (G a).det :=
  (det_submatrix_equiv_self (Equiv.prodComm α (Fin r)) (blockDiagonal G)).trans
    (det_blockDiagonal G)

end Blocks

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ}
  {T A : TriangulationB X}

/-- The sign of a face in the boundary of a simplex, `0` for the other simplices. -/
def incidence (T : TriangulationB X) {n : ℕ} (p : T.Simplex n) (q : T.Simplex (n + 1)) : F :=
  ∑ v ∈ q.1, if q.1.erase v = p.1 then (-1) ^ (q.1.filter (· < v)).card else 0

/-- Only the faces of a simplex have an incidence with it. -/
theorem subset_of_incidence_ne_zero {n : ℕ} {p : T.Simplex n} {q : T.Simplex (n + 1)}
    (h : (incidence T p q : F) ≠ 0) : p.1 ⊆ q.1 := by
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ne_eq, ite_eq_right_iff, not_forall] at hv
  exact hv.1 ▸ Finset.erase_subset v q.1

/-- The first face of a simplex has an incidence with it. -/
theorem incidence_face_ne_zero {n : ℕ} (q : T.Simplex (n + 1)) :
    (incidence T (q.face 0) q : F) ≠ 0 := by
  rw [incidence, Finset.sum_eq_single (q.vertex 0)]
  · rw [if_pos (show q.1.erase (q.vertex 0) = (q.face 0).1 from rfl)]
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  · intro v hv hne
    rw [if_neg]
    intro he
    have : q.vertex 0 ∈ q.1.erase v :=
      Finset.mem_erase.2 ⟨Ne.symm hne, q.vertex_mem 0⟩
    rw [he] at this
    exact Finset.notMem_erase _ _ this
  · exact fun h => absurd (q.vertex_mem 0) h

variable (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- The blocks of the twisted boundary. -/
theorem blockAt_twistedBoundary (T : TriangulationB X) {n : ℕ} (p : T.Simplex n)
    (q : T.Simplex (n + 1)) :
    blockAt (T.twistedBoundary ρ γ n) p q = (incidence T p q : F) •
      (ρ (T.edgeLoop γ (q.vertex 0) (p.vertex 0)) : Matrix (Fin r) (Fin r) F) := by
  ext i j
  simp only [blockAt, Matrix.submatrix_apply, TriangulationB.twistedBoundary, incidence,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, ite_mul, zero_mul]

/-- The blocks of the boundary with trivial coefficients. -/
theorem blockAt_twistedBoundary_one (T : TriangulationB X) {n : ℕ} (p : T.Simplex n)
    (q : T.Simplex (n + 1)) :
    blockAt (T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ n) p q =
      (incidence T p q : F) • (1 : Matrix (Fin r) (Fin r) F) := by
  rw [blockAt_twistedBoundary, MonoidHom.one_apply, Units.val_one]

variable (T A) in
/-- A chain map from `T` to a subdivision that carries each simplex into itself and each vertex
to itself. -/
structure IsSubdivisionMap
    (P : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F) : Prop where
  /-- It commutes with the boundaries. -/
  chain : ∀ k, A.twistedBoundary ρ γ k * P (k + 1) = P k * T.twistedBoundary ρ γ k
  /-- The image of a simplex is carried by the simplex. -/
  carried : ∀ k (s : A.Simplex k) (t : T.Simplex k),
    ¬ carrierFace T A s.1 ⊆ t.1 → blockAt (P k) s t = 0
  /-- A vertex goes to itself. -/
  vertex : ∀ (s : A.Simplex 0) (v : T.Simplex 0), blockAt (P 0) s v =
    open Classical in if A.vertex (s.vertex 0) = T.vertex (v.vertex 0) then 1 else 0

variable (T A) in
/-- With trivial coefficients the map has an acyclic cone on every subcomplex. -/
def HasAcyclicRestrictions (P : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F) :
    Prop :=
  ∀ S : Finset (Finset (Fin T.numVertices)), (∀ t ∈ S, ∀ u ⊆ t, u ∈ S) →
    matTorsion (coneMat
      (restrictMat (fun n (p : A.Simplex n × Fin r) => carrierFace T A p.1.1 ∈ S)
        (fun n (p : A.Simplex n × Fin r) => carrierFace T A p.1.1 ∈ S) (d := fun n => n + 1)
        (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ))
      (restrictMat (fun n (q : T.Simplex n × Fin r) => q.1.1 ∈ S)
        (fun n (q : T.Simplex n × Fin r) => q.1.1 ∈ S) (d := fun n => n + 1)
        (T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ))
      (restrictMat (fun n (p : A.Simplex n × Fin r) => carrierFace T A p.1.1 ∈ S)
        (fun n (q : T.Simplex n × Fin r) => q.1.1 ∈ S) (d := id) P)) ≠ 0

/-- The transport in a closed simplex as a matrix. -/
def transportMat (t : T.faces) (x y : X) : Matrix (Fin r) (Fin r) F :=
  (faceTransport ρ γ t x y : Matrix.GeneralLinearGroup (Fin r) F)

/-- Transport matrices compose. -/
theorem transportMat_trans (t : T.faces) {x y z : X} (hx : coords T x ∈ closedFace t.1)
    (hy : coords T y ∈ closedFace t.1) (hz : coords T z ∈ closedFace t.1) :
    transportMat γ ρ t y z * transportMat γ ρ t x y = transportMat γ ρ t x z := by
  rw [transportMat, transportMat, ← Units.val_mul, faceTransport_trans ρ γ t hx hy hz]
  rfl

/-- A triangulation subdivides itself linearly. -/
theorem isLinearSubdivision_self (T : TriangulationB X) : IsLinearSubdivision T T := fun y => by
  rw [coords_toHomeomorph]
  funext v
  simp [TriangulationB.vertex, coords_toHomeomorph, coe_vertex, Finset.sum_apply, Pi.single_apply]

/-- The carrier of a set of vertices of a triangulation in itself is the set. -/
theorem carrierFace_self_subset (T : TriangulationB X) (s : Finset (Fin T.numVertices)) :
    carrierFace T T s ⊆ s :=
  carrierFace_subset_iff.2 fun i hi => by
    rw [TriangulationB.vertex, coords_toHomeomorph, coe_vertex]
    exact single_mem_closedFace hi

/-- A vertex of a simplex has its coordinates in the closed face of the simplex. -/
theorem coords_vertex_self {t : Finset (Fin T.numVertices)} {v : Fin T.numVertices} (hv : v ∈ t) :
    coords T (T.vertex v) ∈ closedFace t :=
  carrierFace_subset_iff.1 (carrierFace_self_subset T t) v hv

namespace IsLinearSubdivision

variable (h : IsLinearSubdivision T A)
include h

/-- A cycle with trivial coefficients carried by a simplex of its own positive dimension is
zero. -/
theorem eq_zero_of_cycle {P : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP : HasAcyclicRestrictions T A γ P) {k : ℕ} (t : T.Simplex (k + 1))
    (x : A.Simplex (k + 1) × Fin r → F) (hx : ∀ p, x p ≠ 0 → carrierFace T A p.1.1 ⊆ t.1)
    (hx0 : A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ k *ᵥ x = 0) :
    x = 0 := by
  classical
  have hne := hP t.1.powerset fun u hu w hw =>
    Finset.mem_powerset.2 (hw.trans (Finset.mem_powerset.1 hu))
  have hz := mul_eq_zero_of_matTorsion_ne_zero hne
  have hbound : ∀ i, max A.numVertices T.numVertices + 1 < i → IsEmpty
      ({p : A.Simplex i × Fin r // carrierFace T A p.1.1 ∈ t.1.powerset} ⊕
        shiftIdx (fun n => {q : T.Simplex n × Fin r // q.1.1 ∈ t.1.powerset}) i) :=
    isEmpty_sum_shiftIdx
      (fun i hi => ⟨fun p => (A.isEmpty_simplex_of_numVertices_le (i := i) (by omega)).false p.1.1⟩)
      fun i hi => ⟨fun p => (T.isEmpty_simplex_of_numVertices_le (i := i) (by omega)).false p.1.1⟩
  have hac := ((_root_.Torsion.acyclic_matrixComplex_iff_forall_exists _ hz).1
    ((matTorsion_ne_zero_iff hz hbound).1 hne)).2 k
  let x' : {p : A.Simplex (k + 1) × Fin r // carrierFace T A p.1.1 ∈ t.1.powerset} → F :=
    fun p => x p.1
  obtain ⟨y, hy⟩ := hac (Sum.elim x' 0) <| by
    rw [coneMat_mulVec_sumElim]
    have h0 : restrictMat (fun n (p : A.Simplex n × Fin r) =>
        carrierFace T A p.1.1 ∈ t.1.powerset)
        (fun n (p : A.Simplex n × Fin r) => carrierFace T A p.1.1 ∈ t.1.powerset)
        (d := fun n => n + 1)
        (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ) k *ᵥ x' = 0 := by
      funext p
      refine Eq.trans ?_ (congrFun hx0 p.1)
      simp only [mulVec, dotProduct, restrictMat, submatrix_apply, x']
      rw [← Finset.sum_subtype (Finset.univ.filter fun q : A.Simplex (k + 1) × Fin r =>
        carrierFace T A q.1.1 ∈ t.1.powerset) (by simp)
        fun q => A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ k p.1 q * x q]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
      by_cases hxq : x q = 0
      · rw [hxq, mul_zero]
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ q, Finset.mem_powerset.2 (hx q hxq)⟩) hq
    simp [h0]
  have hy' : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := (Sum.elim_comp_inl_inr y).symm
  rw [hy', coneMat_mulVec_sumElim] at hy
  -- there are no fine simplices of higher dimension in `t`
  have hy0 : y ∘ Sum.inl = 0 := funext fun p => by
    have h1 := h.card_le p.1.1.2.1 (Finset.mem_powerset.1 p.2)
    rw [p.1.1.2.2, t.2.2] at h1
    omega
  have hr := congrArg (· ∘ Sum.inr) hy
  simp only [Sum.elim_comp_inr] at hr
  have hz0 : y ∘ Sum.inr = 0 := funext fun q => by
    obtain ⟨⟨u, j⟩, hu⟩ := q
    obtain rfl : u = t := Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 hu)
      (by rw [u.2.2, t.2.2]))
    have h1 := congrFun hr (⟨(u.face 0, j), Finset.mem_powerset.2 (Finset.erase_subset _ _)⟩ :
      {q : T.Simplex k × Fin r // q.1.1 ∈ u.1.powerset})
    simp only [shiftMat, mulVec, dotProduct, restrictMat, submatrix_apply, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single (⟨(u, j), hu⟩ : {q : T.Simplex (k + 1) × Fin r //
      q.1.1 ∈ u.1.powerset})] at h1
    · have he : T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ k (u.face 0, j)
          (u, j) = (incidence T (u.face 0) u : F) := by
        have := congrFun (congrFun (blockAt_twistedBoundary_one (r := r) (F := F) γ T (u.face 0) u)
          j) j
        simpa [blockAt] using this
      rw [he] at h1
      exact (mul_eq_zero.1 h1).resolve_left (incidence_face_ne_zero u)
    · rintro ⟨⟨w, l⟩, hw⟩ - hne'
      obtain rfl : w = u := Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 hw)
        (by rw [w.2.2, u.2.2]))
      have hlj : l ≠ j := fun e => hne' (Subtype.ext (Prod.ext rfl e))
      have := congrFun (congrFun (blockAt_twistedBoundary_one (r := r) (F := F) γ T (w.face 0) w)
        j) l
      simp only [blockAt, submatrix_apply, Matrix.smul_apply, one_apply_ne (Ne.symm hlj),
        smul_zero] at this
      rw [this, zero_mul]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  rw [hy0, hz0] at hy
  funext p
  by_contra hp
  refine hp ?_
  have h1 := congrFun hy (Sum.inl ⟨p, Finset.mem_powerset.2 (hx p hp)⟩)
  simp only [Sum.elim_inl, mulVec_zero, smul_zero, add_zero, Pi.zero_apply] at h1
  exact h1.symm

/-- **Uniqueness.**  A chain map that carries simplices into themselves and vanishes on the
vertices vanishes. -/
theorem eq_zero_of_carried {P : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP : HasAcyclicRestrictions T A γ P)
    {D : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F} (hD0 : D 0 = 0)
    (hD : ∀ k, A.twistedBoundary ρ γ k * D (k + 1) = D k * T.twistedBoundary ρ γ k)
    (hcar : ∀ k (s : A.Simplex k) (t : T.Simplex k),
      ¬ carrierFace T A s.1 ⊆ t.1 → blockAt (D k) s t = 0) : ∀ k, D k = 0 := by
  classical
  intro k
  induction k with
  | zero => exact hD0
  | succ k ih =>
    ext ⟨s, i⟩ ⟨t, j⟩
    let x : A.Simplex (k + 1) × Fin r → F := fun p => D (k + 1) p (t, j)
    let tf : T.faces := ⟨t.1, t.2.1⟩
    let b := T.vertex (t.vertex 0)
    have hb : coords T b ∈ closedFace tf.1 := coords_vertex_self (t.vertex_mem 0)
    have hx : ∀ p, x p ≠ 0 → carrierFace T A p.1.1 ⊆ t.1 := fun p hp => by_contra fun hn =>
      hp (congrFun (congrFun (hcar (k + 1) p.1 t hn) p.2) j)
    let y : A.Simplex (k + 1) × Fin r → F := fun p =>
      (transportMat γ ρ tf (A.vertex (p.1.vertex 0)) b *ᵥ fun l => x (p.1, l)) p.2
    have hzero : A.twistedBoundary ρ γ k *ᵥ x = 0 := by
      funext p
      have := congrFun (congrFun (hD k) p) (t, j)
      rw [ih, Matrix.zero_mul] at this
      exact this
    have hycyc : A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ k *ᵥ y = 0 := by
      funext ⟨p, l⟩
      have key : ∀ s' : A.Simplex (k + 1),
          blockAt (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ k) p s' *ᵥ
            (fun m => y (s', m)) = transportMat γ ρ tf (A.vertex (p.vertex 0)) b *ᵥ
              (blockAt (A.twistedBoundary ρ γ k) p s' *ᵥ fun m => x (s', m)) := by
        intro s'
        by_cases hxs : (fun m => x (s', m)) = 0
        · have : (fun m => y (s', m)) = 0 := by
            funext m
            simp only [y, hxs, mulVec_zero, Pi.zero_apply]
          rw [this, hxs, mulVec_zero, mulVec_zero, mulVec_zero]
        obtain ⟨m, hm⟩ := Function.ne_iff.1 hxs
        have hst : carrierFace T A s'.1 ⊆ t.1 := hx (s', m) hm
        rw [blockAt_twistedBoundary_one, blockAt_twistedBoundary]
        by_cases hinc : (incidence A p s' : F) = 0
        · simp [hinc]
        have hps := subset_of_incidence_ne_zero hinc
        rw [h.edgeLoop_eq ρ γ tf s'.2.1 hst (s'.vertex_mem 0) (hps (p.vertex_mem 0))]
        show ((incidence A p s' : F) • (1 : Matrix (Fin r) (Fin r) F)) *ᵥ
          (transportMat γ ρ tf (A.vertex (s'.vertex 0)) b *ᵥ fun m => x (s', m)) = _
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul]
        show _ = ((incidence A p s' : F) • (transportMat γ ρ tf (A.vertex (p.vertex 0)) b *
          transportMat γ ρ tf (A.vertex (s'.vertex 0)) (A.vertex (p.vertex 0)))) *ᵥ _
        rw [transportMat_trans γ ρ tf
            (carrierFace_subset_iff.1 hst _ (s'.vertex_mem 0))
            (carrierFace_subset_iff.1 hst _ (hps (p.vertex_mem 0))) hb]
      rw [mulVec_apply_block, Finset.sum_congr rfl fun s' _ => key s', ← Matrix.mulVec_sum]
      have hrow : ∑ s', blockAt (A.twistedBoundary ρ γ k) p s' *ᵥ (fun m => x (s', m)) = 0 :=
        funext fun m => (mulVec_apply_block _ x p m).symm.trans (congrFun hzero (p, m))
      rw [hrow, mulVec_zero]
      rfl
    have hy := h.eq_zero_of_cycle γ hP t y (fun p hp => by
      obtain ⟨m, hm⟩ := Function.ne_iff.1 (show (fun l => x (p.1, l)) ≠ 0 from fun e => hp (by
        simp only [y, e, mulVec_zero, Pi.zero_apply]))
      exact hx (p.1, m) hm) hycyc
    have h1 : (fun l => x (s, l)) = 0 :=
      Matrix.mulVec_injective_of_isUnit
        (Units.isUnit (faceTransport ρ γ tf (A.vertex (s.vertex 0)) b))
        ((funext fun l => congrFun hy (s, l)).trans (mulVec_zero _).symm)
    exact congrFun h1 i

end IsLinearSubdivision

/-- The map with trivial coefficients commutes with constants. -/
theorem IsSubdivisionMap.blockAt_comm (h : IsLinearSubdivision T A)
    {P : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP : HasAcyclicRestrictions T A γ P) (hM : IsSubdivisionMap T A γ 1 P)
    (C : Matrix (Fin r) (Fin r) F) (k : ℕ) (s : A.Simplex k) (t : T.Simplex k) :
    blockAt (P k) s t * C = C * blockAt (P k) s t := by
  classical
  have hcomm : ∀ (U : TriangulationB X) (n : ℕ),
      U.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ n *
          simplexDiag (fun _ => C) =
        simplexDiag (fun _ => C) *
          U.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ n := fun U n => by
    refine sub_eq_zero.1 (eq_zero_of_blockAt fun p q => ?_)
    rw [blockAt, submatrix_sub, Pi.sub_apply, Pi.sub_apply]
    show blockAt _ p q - blockAt _ p q = 0
    rw [blockAt_mul_simplexDiag, blockAt_simplexDiag_mul, blockAt_twistedBoundary_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
  let D : ∀ n, Matrix (A.Simplex n × Fin r) (T.Simplex n × Fin r) F := fun n =>
    P n * simplexDiag (fun _ => C) - simplexDiag (fun _ => C) * P n
  have hDblock : ∀ n s t, blockAt (D n) s t = blockAt (P n) s t * C - C * blockAt (P n) s t :=
    fun n s t => by
      show blockAt (P n * simplexDiag (fun _ => C)) s t -
        blockAt (simplexDiag (fun _ => C) * P n) s t = _
      rw [blockAt_mul_simplexDiag, blockAt_simplexDiag_mul]
  have := h.eq_zero_of_carried γ 1 hP (D := D) (eq_zero_of_blockAt fun s v => by
      rw [hDblock, hM.vertex]
      split_ifs <;> simp)
    (fun n => by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
      rw [hM.chain n, hcomm A n, Matrix.mul_assoc, hcomm T n, ← Matrix.mul_assoc,
        Matrix.mul_assoc (simplexDiag _) _ (P (n + 1)), hM.chain n, ← Matrix.mul_assoc])
    (fun n s t hn => by rw [hDblock, hM.carried n s t hn, Matrix.zero_mul, Matrix.mul_zero,
      sub_self])
    k
  have h1 := hDblock k s t
  rw [this] at h1
  exact sub_eq_zero.1 h1.symm

/-- **On every simplex the map is the trivial one moved by the transports.** -/
theorem IsSubdivisionMap.blockAt_eq_transport (h : IsLinearSubdivision T A)
    {P P₁ : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP₁ : HasAcyclicRestrictions T A γ P₁) (hM₁ : IsSubdivisionMap T A γ 1 P₁)
    (hM : IsSubdivisionMap T A γ ρ P) {k : ℕ} (s : A.Simplex k) (t : T.Simplex k) :
    blockAt (P k) s t =
      transportMat γ ρ ⟨t.1, t.2.1⟩ (T.vertex (t.vertex 0)) (A.vertex (s.vertex 0)) *
        blockAt (P₁ k) s t := by
  classical
  let Q : ∀ n, Matrix (A.Simplex n × Fin r) (T.Simplex n × Fin r) F := fun n => Matrix.of fun p q =>
    (transportMat γ ρ ⟨q.1.1, q.1.2.1⟩ (T.vertex (q.1.vertex 0)) (A.vertex (p.1.vertex 0)) *
      blockAt (P₁ n) p.1 q.1) p.2 q.2
  have hQ : ∀ n (s : A.Simplex n) (t : T.Simplex n), blockAt (Q n) s t =
      transportMat γ ρ ⟨t.1, t.2.1⟩ (T.vertex (t.vertex 0)) (A.vertex (s.vertex 0)) *
        blockAt (P₁ n) s t :=
    fun n s t => rfl
  have hchain : ∀ n, A.twistedBoundary ρ γ n * Q (n + 1) = Q n * T.twistedBoundary ρ γ n := by
    intro n
    refine sub_eq_zero.1 (eq_zero_of_blockAt fun p t => ?_)
    show blockAt (A.twistedBoundary ρ γ n * Q (n + 1)) p t -
      blockAt (Q n * T.twistedBoundary ρ γ n) p t = 0
    let tf : T.faces := ⟨t.1, t.2.1⟩
    have hb : coords T (T.vertex (t.vertex 0)) ∈ closedFace tf.1 :=
      coords_vertex_self (t.vertex_mem 0)
    have hA : ∀ s' : A.Simplex (n + 1),
        blockAt (A.twistedBoundary ρ γ n) p s' * blockAt (Q (n + 1)) s' t =
          transportMat γ ρ tf (T.vertex (t.vertex 0)) (A.vertex (p.vertex 0)) *
            (blockAt (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ n) p s' *
              blockAt (P₁ (n + 1)) s' t) := by
      intro s'
      rw [hQ, blockAt_twistedBoundary, blockAt_twistedBoundary_one]
      by_cases hc : carrierFace T A s'.1 ⊆ t.1
      swap
      · simp [hM₁.carried _ _ _ hc]
      by_cases hinc : (incidence A p s' : F) = 0
      · simp [hinc]
      have hps := subset_of_incidence_ne_zero hinc
      rw [h.edgeLoop_eq ρ γ tf s'.2.1 hc (s'.vertex_mem 0) (hps (p.vertex_mem 0))]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← Matrix.mul_assoc]
      show (incidence A p s' : F) • (transportMat γ ρ tf _ _ * transportMat γ ρ tf _ _ * _) = _
      rw [transportMat_trans γ ρ tf hb
        (carrierFace_subset_iff.1 hc _ (s'.vertex_mem 0))
        (carrierFace_subset_iff.1 hc _ (hps (p.vertex_mem 0)))]
    have hT : ∀ u : T.Simplex n,
        blockAt (Q n) p u * blockAt (T.twistedBoundary ρ γ n) u t =
          transportMat γ ρ tf (T.vertex (t.vertex 0)) (A.vertex (p.vertex 0)) *
            (blockAt (P₁ n) p u * blockAt
              (T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ n) u t) := by
      intro u
      rw [hQ, blockAt_twistedBoundary, blockAt_twistedBoundary_one]
      by_cases hc : carrierFace T A p.1 ⊆ u.1
      swap
      · simp [hM₁.carried _ _ _ hc]
      by_cases hinc : (incidence T u t : F) = 0
      · simp [hinc]
      have hut := subset_of_incidence_ne_zero hinc
      have hpu := carrierFace_subset_iff.1 hc _ (p.vertex_mem 0)
      rw [transportMat, faceTransport_congr ρ γ tf ⟨u.1, u.2.1⟩ hut
          (coords_vertex_self (u.vertex_mem 0)) hpu,
        (isLinearSubdivision_self T).edgeLoop_eq ρ γ tf t.2.1 (carrierFace_self_subset T t.1)
          (t.vertex_mem 0) (hut (u.vertex_mem 0))]
      simp only [Matrix.mul_smul, Matrix.mul_one]
      congr 1
      show transportMat γ ρ tf _ _ * blockAt (P₁ n) p u * transportMat γ ρ tf _ _ = _
      rw [Matrix.mul_assoc, hM₁.blockAt_comm γ h hP₁, ← Matrix.mul_assoc,
        transportMat_trans γ ρ tf hb (coords_vertex_self (hut (u.vertex_mem 0)))
          (closedFace_mono hut hpu)]
    rw [blockAt_mul, blockAt_mul, Finset.sum_congr rfl fun s' _ => hA s',
      Finset.sum_congr rfl fun u _ => hT u, ← Finset.mul_sum, ← Finset.mul_sum, ← blockAt_mul,
      ← blockAt_mul, hM₁.chain, sub_self]
  let D : ∀ n, Matrix (A.Simplex n × Fin r) (T.Simplex n × Fin r) F := fun n => P n - Q n
  have hD0 : D 0 = 0 := eq_zero_of_blockAt fun s v => by
    show blockAt (P 0) s v - blockAt (Q 0) s v = 0
    rw [hQ, hM.vertex, hM₁.vertex]
    split_ifs with he
    · rw [transportMat, he, faceTransport_self ρ γ _ (coords_vertex_self (v.vertex_mem 0)),
        Units.val_one,
        Matrix.one_mul, sub_self]
    · rw [Matrix.mul_zero, sub_self]
  have := h.eq_zero_of_carried γ ρ hP₁ (D := D) hD0 (fun n => by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, hM.chain, hchain])
    (fun n s t hn => by
      show blockAt (P n) s t - blockAt (Q n) s t = 0
      rw [hQ, hM.carried n s t hn, hM₁.carried n s t hn, Matrix.mul_zero, sub_self]) k
  rw [← hQ]
  have h1 : P k = Q k := sub_eq_zero.1 this
  rw [h1]

/-- **A subdivision with unimodular coefficients.**  The torsion of the cone is the torsion with
trivial coefficients. -/
theorem matTorsion_coneMat_eq_trivial_of_subdivision (h : IsLinearSubdivision T A)
    (hdet : ∀ g, (ρ g : Matrix (Fin r) (Fin r) F).det = 1)
    {P P₁ : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP₁ : HasAcyclicRestrictions T A γ P₁) (hM₁ : IsSubdivisionMap T A γ 1 P₁)
    (hM : IsSubdivisionMap T A γ ρ P) :
    matTorsion (coneMat (A.twistedBoundary ρ γ) (T.twistedBoundary ρ γ) P) =
      matTorsion (coneMat (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ)
        (T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ) P₁) := by
  classical
  -- an order of the simplices of `T` that extends inclusion
  let N := Fintype.card (Finset (Fin T.numVertices))
  let lab : Finset (Fin T.numVertices) → ℕ := fun u => u.card * N + Fintype.equivFin _ u
  have hlt : ∀ u w : Finset (Fin T.numVertices), u.card < w.card → lab u < lab w :=
      fun u w huw => by
    have h1 : (u.card + 1) * N ≤ w.card * N := Nat.mul_le_mul_right N huw
    have h2 := (Fintype.equivFin (Finset (Fin T.numVertices)) u).2
    simp only [lab]
    nlinarith
  have hinj : ∀ u w, lab u = lab w → u = w := fun u w e => by
    rcases lt_trichotomy u.card w.card with hc | hc | hc
    · exact absurd e (hlt u w hc).ne
    · simp only [lab, hc] at e
      exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel e))
    · exact absurd e (hlt w u hc).ne'
  have hmono : ∀ u w : Finset (Fin T.numVertices), u ⊆ w → lab u ≤ lab w := fun u w huw => by
    rcases (Finset.card_le_card huw).eq_or_lt with hc | hc
    · rw [Finset.eq_of_subset_of_card_le huw hc.ge]
    · exact (hlt u w hc).le
  let K := (T.numVertices + 1) * N
  have hK : ∀ u, lab u < K := fun u => by
    have h1 : u.card ≤ T.numVertices := (Finset.card_le_univ u).trans (Fintype.card_fin _).le
    have h2 := (Fintype.equivFin (Finset (Fin T.numVertices)) u).2
    simp only [lab, K]
    nlinarith [Nat.mul_le_mul_right N h1]
  let m := max A.numVertices T.numVertices
  have hιA : ∀ i, m < i → IsEmpty (A.Simplex i × Fin r) := fun i hi =>
    ⟨fun p => (A.isEmpty_simplex_of_numVertices_le (i := i) (by omega)).false p.1⟩
  have hιT : ∀ i, m < i → IsEmpty (T.Simplex i × Fin r) := fun i hi =>
    ⟨fun p => (T.isEmpty_simplex_of_numVertices_le (i := i) (by omega)).false p.1⟩
  let bA : ∀ n, A.Simplex n × Fin r → ℕ := fun _ p => lab (carrierFace T A p.1.1)
  let bT : ∀ n, T.Simplex n × Fin r → ℕ := fun _ q => lab q.1.1
  have tA : ∀ (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) n x y,
      bA (n + 1) y < bA n x → A.twistedBoundary ρ' γ n x y = 0 := fun ρ' n x y hxy => by
    have := congrFun (congrFun (blockAt_twistedBoundary γ ρ' A x.1 y.1) x.2) y.2
    refine this.trans ?_
    have : (incidence A x.1 y.1 : F) = 0 := by_contra fun hne =>
      hxy.not_ge (hmono _ _ (carrierFace_mono T A (subset_of_incidence_ne_zero hne)))
    simp [this]
  have tT : ∀ (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) n x y,
      bT (n + 1) y < bT n x → T.twistedBoundary ρ' γ n x y = 0 := fun ρ' n x y hxy => by
    have := congrFun (congrFun (blockAt_twistedBoundary γ ρ' T x.1 y.1) x.2) y.2
    refine this.trans ?_
    have : (incidence T x.1 y.1 : F) = 0 := by_contra fun hne =>
      hxy.not_ge (hmono _ _ (subset_of_incidence_ne_zero hne))
    simp [this]
  have tP : ∀ {ρ'} {P' : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F},
      IsSubdivisionMap T A γ ρ' P' → ∀ n x y, bT n y < bA n x → P' n x y = 0 :=
    fun hM' n x y hxy => congrFun (congrFun (hM'.carried n x.1 y.1
      fun hc => hxy.not_ge (hmono _ _ hc)) x.2) y.2
  have hAz := fun ρ' n => A.twistedBoundary_mul_twistedBoundary (F := F) (k := r) ρ' γ n
  have hTz := fun ρ' n => T.twistedBoundary_mul_twistedBoundary (F := F) (k := r) ρ' γ n
  -- the blocks of the trivial coefficients are acyclic
  have hblock : ∀ j < K, matTorsion (coneMat
      (diagBlock bA bA j (p := fun n => n + 1) (A.twistedBoundary 1 γ))
      (diagBlock bT bT j (p := fun n => n + 1) (T.twistedBoundary 1 γ))
      (diagBlock bA bT j (p := id) P₁)) ≠ 0 := by
    intro j _
    refine matTorsion_diagBlock_ne_zero hιA hιT bA bT j _ _ P₁ (hAz 1) (hTz 1) hM₁.chain (tA 1)
      (tT 1) (tP hM₁) ?_ ?_
    all_goals
      set i := (_ : ℕ) with hi
      let S : Finset (Finset (Fin T.numVertices)) := Finset.univ.filter fun u => lab u < i
      have hS := hP₁ S fun u hu w hw => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hmono w u hw).trans_lt (Finset.mem_filter.1 hu).2⟩
      obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_submatrix (F := F)
        (fun n => Equiv.subtypeEquivRight (p := fun p : A.Simplex n × Fin r => bA n p < i)
          (q := fun p => carrierFace T A p.1.1 ∈ S) fun p => by simp [S, bA])
        (fun n => Equiv.subtypeEquivRight (p := fun q : T.Simplex n × Fin r => bT n q < i)
          (q := fun q => q.1.1 ∈ S) fun q => by simp [S, bT])
        (fun l hl => ⟨fun p => (hιA l hl).false p.1⟩) (fun l hl => ⟨fun p => (hιT l hl).false p.1⟩)
      intro h0
      refine hS (mul_left_cancel₀ (intUnit_cast_ne_zero (F := F) s) ?_)
      rw [mul_zero, ← hs]
      exact h0
  -- the change of bases on the fine simplices
  let G : ∀ n, A.Simplex n → Matrix (Fin r) (Fin r) F := fun n s =>
    if hc : carrierFace T A s.1 ∈ T.faces then
      transportMat γ ρ ⟨_, hc⟩ (T.vertex ((carrierFace T A s.1).min' (T.nonempty_of_mem _ hc)))
        (A.vertex (s.vertex 0))
    else 1
  have hG : ∀ {n} (s : A.Simplex n) {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces),
      carrierFace T A s.1 = t → G n s = transportMat γ ρ ⟨t, ht⟩
        (T.vertex (t.min' (T.nonempty_of_mem t ht))) (A.vertex (s.vertex 0)) := by
    intro n s t ht e
    subst e
    simp only [G, dif_pos ht]
  have hGdet : ∀ n s, (G n s).det = 1 := fun n s => by
    simp only [G]
    split_ifs
    · unfold transportMat faceTransport
      split_ifs
      · exact hdet _
      · simp
    · simp
  let D : ∀ n, Matrix (A.Simplex n × Fin r) (A.Simplex n × Fin r) F := fun n => simplexDiag (G n)
  have hDdet : ∀ n, (D n).det = 1 := fun n => by
    simp only [D, det_simplexDiag, hGdet, Finset.prod_const_one]
  have hDu : ∀ n, IsUnit (D n).det := fun n => by rw [hDdet]; exact isUnit_one
  let M₂ : ∀ n, Matrix (A.Simplex n × Fin r) (A.Simplex (n + 1) × Fin r) F := fun n =>
    (D n)⁻¹ * (A.twistedBoundary ρ γ n * D (n + 1))
  let f₂ : ∀ n, Matrix (A.Simplex n × Fin r) (T.Simplex n × Fin r) F := fun n => (D n)⁻¹ * P n
  have hM₂ : ∀ n, D n * M₂ n = A.twistedBoundary ρ γ n * D (n + 1) := fun n =>
    Matrix.mul_nonsing_inv_cancel_left _ _ (hDu n)
  have hf₂ : ∀ n, D n * f₂ n = P n := fun n => Matrix.mul_nonsing_inv_cancel_left _ _ (hDu n)
  have hconj := matTorsion_coneMat_conj (M := A.twistedBoundary ρ γ) (M₂ := M₂)
    (M' := T.twistedBoundary ρ γ) (M'₂ := T.twistedBoundary ρ γ) (f := P) (f₂ := f₂) (D := D)
    (D' := fun _ => 1) hDu (fun n => by rw [det_one]; exact isUnit_one) hM₂
    (fun n => by rw [Matrix.one_mul, Matrix.mul_one]) (fun n => by rw [Matrix.mul_one, hf₂])
    hιA hιT
  simp only [hDdet, det_one, _root_.one_zpow, Finset.prod_const_one, one_mul] at hconj
  -- the blocks of the changed map
  have hM₂b : ∀ n p s, G n p * blockAt (M₂ n) p s =
      (incidence A p s : F) •
        ((ρ (A.edgeLoop γ (s.vertex 0) (p.vertex 0)) : Matrix (Fin r) (Fin r) F) * G (n + 1) s) :=
    fun n p s => by
      rw [← blockAt_simplexDiag_mul, hM₂, blockAt_mul_simplexDiag, blockAt_twistedBoundary,
        Matrix.smul_mul]
  have hGu : ∀ n s, IsUnit (G n s) := fun n s =>
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hGdet]; exact isUnit_one)
  have eM : ∀ j, diagBlock bA bA j (p := fun n => n + 1) M₂ =
      diagBlock bA bA j (p := fun n => n + 1) (A.twistedBoundary 1 γ) := by
    intro j
    funext n
    ext ⟨⟨p, i⟩, hp⟩ ⟨⟨s, l⟩, hs⟩
    show blockAt (M₂ n) p s i l = blockAt (A.twistedBoundary 1 γ n) p s i l
    have e : carrierFace T A p.1 = carrierFace T A s.1 := hinj _ _ (hp.trans hs.symm)
    have ht := h.carrierFace_mem s.2.1
    refine congrFun (congrFun ((hGu n p).mul_left_cancel ?_) i) l
    rw [hM₂b, blockAt_twistedBoundary_one, Matrix.mul_smul, Matrix.mul_one, hG p ht e, hG s ht rfl]
    by_cases hinc : (incidence A p s : F) = 0
    · simp [hinc]
    congr 1
    have hps := subset_of_incidence_ne_zero hinc
    rw [h.edgeLoop_eq ρ γ ⟨_, ht⟩ s.2.1 subset_rfl (s.vertex_mem 0) (hps (p.vertex_mem 0))]
    show transportMat γ ρ ⟨_, ht⟩ _ _ * transportMat γ ρ ⟨_, ht⟩ _ _ = _
    rw [transportMat_trans γ ρ ⟨_, ht⟩
      (coords_vertex_self (Finset.min'_mem _ _)) (coords_vertex_mem_closedFace (s.vertex_mem 0))
      (coords_vertex_mem_closedFace (hps (p.vertex_mem 0)))]
  have ef : ∀ j, diagBlock bA bT j (p := id) f₂ = diagBlock bA bT j (p := id) P₁ := by
    intro j
    funext n
    ext ⟨⟨s, i⟩, hs⟩ ⟨⟨t, l⟩, ht⟩
    show blockAt (f₂ n) s t i l = blockAt (P₁ n) s t i l
    have e : carrierFace T A s.1 = t.1 := hinj _ _ (hs.trans ht.symm)
    refine congrFun (congrFun ((hGu n s).mul_left_cancel ?_) i) l
    rw [← blockAt_simplexDiag_mul, hf₂,
      IsSubdivisionMap.blockAt_eq_transport γ ρ h hP₁ hM₁ hM s t, hG s t.2.1 e]
    have hv : T.vertex (t.vertex 0) = T.vertex (t.1.min' (T.nonempty_of_mem t.1 t.2.1)) :=
      congrArg T.vertex (Finset.orderEmbOfFin_zero t.2.2 (Nat.succ_pos n))
    rw [hv]
  have eT : ∀ j, diagBlock bT bT j (p := fun n => n + 1) (T.twistedBoundary ρ γ) =
      diagBlock bT bT j (p := fun n => n + 1) (T.twistedBoundary 1 γ) := by
    intro j
    funext n
    ext ⟨⟨u, i⟩, hu⟩ ⟨⟨t, l⟩, ht⟩
    have e : u.1 = t.1 := hinj _ _ (hu.trans ht.symm)
    have := congrArg Finset.card e
    rw [u.2.2, t.2.2] at this
    omega
  have hM₂z : ∀ n, M₂ n * M₂ (n + 1) = 0 := fun n => by
    have h0 : D n * (M₂ n * M₂ (n + 1)) = 0 := by
      rw [← Matrix.mul_assoc, hM₂, Matrix.mul_assoc, hM₂, ← Matrix.mul_assoc, hAz ρ,
        Matrix.zero_mul]
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (M₂ n * M₂ (n + 1)) (hDu n), h0, Matrix.mul_zero]
  have hf₂c : ∀ n, M₂ n * f₂ (n + 1) = f₂ n * T.twistedBoundary ρ γ n := fun n => by
    simp only [M₂, f₂]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (hDu (n + 1)),
      hM.chain, Matrix.mul_assoc]
  have tM₂ : ∀ n x y, bA (n + 1) y < bA n x → M₂ n x y = 0 := fun n x y hxy => by
    have hinc : (incidence A x.1 y.1 : F) = 0 := by_contra fun hne =>
      hxy.not_ge (hmono _ _ (carrierFace_mono T A (subset_of_incidence_ne_zero hne)))
    have h1 : blockAt (M₂ n) x.1 y.1 = 0 := (hGu n x.1).mul_left_cancel (by
      rw [hM₂b, hinc, zero_smul, Matrix.mul_zero])
    exact congrFun (congrFun h1 x.2) y.2
  have tf₂ : ∀ n x y, bT n y < bA n x → f₂ n x y = 0 := fun n x y hxy => by
    have h1 : blockAt (f₂ n) x.1 y.1 = 0 := (hGu n x.1).mul_left_cancel (by
      rw [← blockAt_simplexDiag_mul, hf₂, hM.carried n x.1 y.1
        (fun hc => hxy.not_ge (hmono _ _ hc)), Matrix.mul_zero])
    exact congrFun (congrFun h1 x.2) y.2
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_blockTriangular (F := F) (m := m) K bA bT
    (fun n x => hK _) (fun n x => hK _) hιA hιT
  rw [← hconj, hs M₂ _ f₂ hM₂z (hTz ρ) hf₂c tM₂ (tT ρ) tf₂ (fun j hj => by
      rw [eM, eT, ef]
      exact hblock j hj),
    hs _ _ P₁ (hAz 1) (hTz 1) hM₁.chain (tA 1) (tT 1) (tP hM₁) hblock]
  exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [eM, eT, ef])

end SpineCalculus

end
