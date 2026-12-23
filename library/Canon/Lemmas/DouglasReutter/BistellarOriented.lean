/-
Oriented bistellar equivalence implies orientation-preserving piecewise linear homeomorphism.
-/
import Canon.Lemmas.DouglasReutter.OrientedPLHomeomorphic
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap

/-!
# Oriented bistellar moves are oriented piecewise linear homeomorphisms

Both sides of a bistellar move are starred at the barycentres of the faces that they exchange.
On a piece with the new vertex the cycle condition of the two orientations, read on the face
opposite to the new vertex, says that the piece keeps its orientation.

## Main results

* `AbstractSimplicialComplex.isOrientationPreservingPL_of_cover`: orientations may be tested on
  pieces that cover the polyhedron.
* `TriangulationB.IsOrientedBistellarEquivalent.isOrientedPLHomeomorphic`: bistellar equivalence
  implies oriented piecewise linear homeomorphism, for complexes without faces of more than five
  vertices.
-/

open Geometry.SimplicialComplex Matrix PreAbstractSimplicialComplex

noncomputable section

namespace AbstractSimplicialComplex

variable {n m : ℕ} {K : AbstractSimplicialComplex (Fin n)} {L : AbstractSimplicialComplex (Fin m)}

/-- Orientations may be tested on pieces that cover the polyhedron. -/
theorem isOrientationPreservingPL_of_cover {ι : Type*} [Finite ι]
    {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (c : ι → Fin 5 → K.toPreAbstractSimplicialComplex.realization.space)
    (hcover : ∀ x : K.toPreAbstractSimplicialComplex.realization.space, ∃ i,
      ∃ w ∈ _root_.stdSimplex ℝ (Fin 5), (x : Fin n →₀ ℝ) = ∑ k, w k • (c i k : Fin n →₀ ℝ))
    (haff : ∀ i, ∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
      ∀ x : K.toPreAbstractSimplicialComplex.realization.space,
        (x : Fin n →₀ ℝ) = ∑ k, w k • (c i k : Fin n →₀ ℝ) →
          (e.toEquiv x : Fin m →₀ ℝ) = ∑ k, w k • (e.toEquiv (c i k) : Fin m →₀ ℝ))
    (hgood : ∀ i (s : K.stdTriangulation.Simplex 4) (t : L.stdTriangulation.Simplex 4),
      (∀ k, ∀ v ∉ s.1, (c i k : Fin n →₀ ℝ) v = 0) →
      (∀ k, ∀ v ∉ t.1, (e.toEquiv (c i k) : Fin m →₀ ℝ) v = 0) →
      0 ≤ ((o.sign s : ℤ) : ℝ) *
          (Matrix.of fun k j => (c i k : Fin n →₀ ℝ) (s.vertex j)).det *
        (((o'.sign t : ℤ) : ℝ) *
          (Matrix.of fun k j => (e.toEquiv (c i k) : Fin m →₀ ℝ) (t.vertex j)).det)) :
    IsOrientationPreservingPL e o o' := by
  intro s t p hp ht hlin
  by_cases hdet : (Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j)).det = 0
  · simp [hdet]
  obtain ⟨v, hv, hvdet⟩ := exists_seq_mem_stdSimplex_det_ne_zero 4
  let x : ℕ → K.toPreAbstractSimplicialComplex.realization.space := fun l =>
    ⟨_, sum_smul_mem_space_realization s.2.1 hp (hv l)⟩
  choose piece V hV hxV using fun l => hcover (x l)
  obtain ⟨i, hinf⟩ := Finite.exists_infinite_fiber piece
  let ν := Infinite.natEmbedding (piece ⁻¹' {i})
  let a : Fin 5 → ℕ := fun k => (ν k.1).1
  have ha : ∀ k, piece (a k) = i := fun k => (ν k.1).2
  let W : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k l => v (a k) l
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k l => V (a k) l
  have hW : W.det ≠ 0 := hvdet a fun k k' h => Fin.ext (ν.injective (Subtype.ext h))
  have hx : ∀ k, (x (a k) : Fin n →₀ ℝ) = ∑ l, U k l • (c i l : Fin n →₀ ℝ) := fun k => by
    have h := hxV (a k)
    rw [ha k] at h
    exact h
  have hex : ∀ k, (∑ l, U k l • (e.toEquiv (c i l) : Fin m →₀ ℝ)) =
      ∑ l, W k l • (e.toEquiv (p l) : Fin m →₀ ℝ) := fun k =>
    (haff i _ (hV (a k)) _ (hx k)).symm.trans (hlin _ (hv (a k)) _ rfl)
  have hsrc : U * Matrix.of (fun l j => (c i l : Fin n →₀ ℝ) (s.vertex j)) =
      W * Matrix.of (fun l j => (p l : Fin n →₀ ℝ) (s.vertex j)) := by
    ext k j
    have h := congrArg (fun z : Fin n →₀ ℝ => z (s.vertex j)) (hx k)
    simp only [x, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    simpa [Matrix.mul_apply, W] using h.symm
  have htgt : U * Matrix.of (fun l j => (e.toEquiv (c i l) : Fin m →₀ ℝ) (t.vertex j)) =
      W * Matrix.of (fun l j => (e.toEquiv (p l) : Fin m →₀ ℝ) (t.vertex j)) := by
    ext k j
    simpa [Matrix.mul_apply] using congrArg (fun z : Fin m →₀ ℝ => z (t.vertex j)) (hex k)
  have hUdet : U.det ≠ 0 := fun h => mul_ne_zero hW hdet (by
    rw [← Matrix.det_mul, ← hsrc, Matrix.det_mul, h, zero_mul])
  have hsupp : ∀ {d : ℕ} (q : Fin 5 → Fin d →₀ ℝ) (r : Finset (Fin d)),
      (∀ k, ∀ u ∉ r, (∑ l, U k l • q l) u = 0) → ∀ l, ∀ u ∉ r, q l u = 0 := by
    intro d q r h l u hu
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero (v := fun l => q l u) hUdet
      (funext fun k => ?_)) l
    simpa [Matrix.mulVec, dotProduct] using h k u hu
  have h := hgood i s t (hsupp _ s.1 fun k u hu => by rw [← hx]; simp [x, hp _ u hu])
    (hsupp _ t.1 fun k u hu => by rw [hex]; simp [ht _ u hu])
  have h1 := congrArg Matrix.det hsrc
  have h2 := congrArg Matrix.det htgt
  rw [Matrix.det_mul, Matrix.det_mul] at h1 h2
  refine nonneg_of_mul_nonneg_left (le_of_le_of_eq
    (mul_nonneg (mul_self_nonneg U.det) h) ?_) (mul_self_pos.2 hW)
  linear_combination ((o'.sign t : ℤ) : ℝ) * ((o.sign s : ℤ) : ℝ) *
    (U.det * (Matrix.of fun l j => (e.toEquiv (c i l) : Fin m →₀ ℝ) (t.vertex j)).det) * h1 +
    ((o'.sign t : ℤ) : ℝ) * ((o.sign s : ℤ) : ℝ) *
      (W.det * (Matrix.of fun l j => (p l : Fin n →₀ ℝ) (s.vertex j)).det) * h2

/-- The determinant of a row of ones above four rows that mark vertices by their names. -/
def markedDet (φ : Fin n ↪ ℕ) (w : Fin 4 → ℕ) (s : K.stdTriangulation.Simplex 4) : ℝ :=
  (Matrix.of (Fin.cons (fun _ => (1 : ℝ))
    fun r j => if w r = φ (s.vertex j) then (1 : ℝ) else 0) :
      Matrix (Fin 5) (Fin 5) ℝ).det

/-- The marked vertices of a simplex with a nonzero marked determinant are distinct vertices of
it. -/
theorem injective_of_markedDet_ne_zero {φ : Fin n ↪ ℕ} {w : Fin 4 → ℕ}
    {s : K.stdTriangulation.Simplex 4} (h : markedDet φ w s ≠ 0) :
    Function.Injective w ∧ ∀ r, w r ∈ s.1.image φ := by
  refine ⟨fun r r' hr => by_contra fun hne => h ?_, fun r => by_contra fun hr => h ?_⟩
  · exact Matrix.det_zero_of_row_eq (fun h' => hne (Fin.succ_injective 4 h'))
      (by ext j; simp [hr])
  · refine Matrix.det_eq_zero_of_row_eq_zero r.succ fun j => ?_
    simp only [Matrix.of_apply, Fin.cons_succ]
    exact if_neg fun hw =>
      hr (Finset.mem_image.2 ⟨_, s.1.orderEmbOfFin_mem s.2.2 j, hw.symm⟩)

/-- The cycle condition in marked determinants. -/
theorem sum_sign_mul_markedDet (o : K.stdTriangulation.Orientation 4) (φ : Fin n ↪ ℕ)
    (w : Fin 4 → ℕ) : ∑ᶠ s, ((o.sign s : ℤ) : ℝ) * markedDet φ w s = 0 := by
  classical
  have := Fintype.ofFinite (K.stdTriangulation.Simplex 4)
  rw [finsum_eq_sum_of_fintype]
  by_cases hw : ∀ s, markedDet (K := K) φ w s = 0
  · simp [hw]
  push Not at hw
  obtain ⟨s₀, hs₀⟩ := hw
  obtain ⟨hinj, hmem⟩ := injective_of_markedDet_ne_zero hs₀
  choose u hu huw using fun r => Finset.mem_image.1 (hmem r)
  have huinj : Function.Injective u := fun r r' h => hinj (by rw [← huw r, ← huw r', h])
  let F : Finset (Fin n) := Finset.univ.image u
  have hFcard : F.card = 4 := by simp [F, Finset.card_image_of_injective _ huinj]
  have hF : F ∈ K.faces := (K.isRelLowerSet_faces s₀.2.1).2
    (Finset.image_subset_iff.2 fun r _ => hu r) (Finset.card_pos.1 (by omega))
  let f := F.orderEmbOfFin hFcard
  have hρ : ∀ r, ∃ c, f c = u r := fun r => by
    have h : u r ∈ (F : Set (Fin n)) :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem u (Finset.mem_univ r))
    rw [← Finset.range_orderEmbOfFin F hFcard] at h
    exact h
  choose ρ hρu using hρ
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1
    fun r r' h => huinj (by rw [← hρu r, ← hρu r', h]))
  have hminor : ∀ (s : K.stdTriangulation.Simplex 4) (i : Fin 5),
      (Matrix.of fun r c => if w r = φ (s.vertex (i.succAbove c)) then (1 : ℝ) else 0).det =
        if s.1.erase (s.vertex i) = F then ((Equiv.Perm.sign π : ℤ) : ℝ) else 0 := by
    intro s i
    split_ifs with hF'
    · have hv : ∀ c, s.vertex (i.succAbove c) = f c := fun c => by
        refine congrFun (Finset.orderEmbOfFin_unique hFcard (fun c => ?_)
          (s.vertex.strictMono.comp (Fin.strictMono_succAbove i))) c
        rw [← hF']
        exact Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne i c (s.vertex.injective h),
          s.1.orderEmbOfFin_mem s.2.2 _⟩
      have h : (Matrix.of fun r c => if w r = φ (s.vertex (i.succAbove c)) then (1 : ℝ) else 0) =
          (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix π id := by
        ext r c
        simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id, hv, ← huw r,
          ← hρu r, φ.injective.eq_iff, f.injective.eq_iff]
        rfl
      rw [h, Matrix.det_permute, Matrix.det_one, mul_one]
    · obtain ⟨r, hr⟩ : ∃ r, ∀ c, w r ≠ φ (s.vertex (i.succAbove c)) := by
        by_contra hcon
        push Not at hcon
        choose γ hγ using hcon
        refine hF' (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
          (((Finset.card_erase_of_mem (s.1.orderEmbOfFin_mem s.2.2 i)).trans
            (congrArg (· - 1) s.2.2)).trans hFcard.symm).le).symm
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
        rw [φ.injective ((huw r).trans (hγ r))]
        exact Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne i _ (s.vertex.injective h),
          s.1.orderEmbOfFin_mem s.2.2 _⟩
      exact Matrix.det_eq_zero_of_row_eq_zero r fun c => if_neg (hr c)
  have h0 := o.boundary_eq_zero F hF
  rw [finsum_eq_sum_of_fintype] at h0
  have h1 := congrArg (fun z : ℤ => ((Equiv.Perm.sign π : ℤ) : ℝ) * (z : ℝ)) h0
  simp only [Int.cast_zero, mul_zero, Int.cast_sum, Finset.mul_sum] at h1
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1
  rw [markedDet, Matrix.det_succ_row_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((Matrix.of (Fin.cons (fun _ => (1 : ℝ))
      fun r j => if w r = φ (s.vertex j) then (1 : ℝ) else 0)).submatrix Fin.succ i.succAbove :
        Matrix (Fin 4) (Fin 4) ℝ) =
      Matrix.of fun r c => if w r = φ (s.vertex (i.succAbove c)) then (1 : ℝ) else 0 from
    Matrix.ext fun r c => by simp, hminor]
  simp only [Matrix.of_apply, Fin.cons_zero, mul_one]
  split_ifs <;> push_cast <;> ring

/-- The coordinates by names of a row that is nonzero only on the marked vertices and on `a`
give the marked determinant times the coordinate at `a`. -/
theorem det_cons_eq_mul_markedDet (φ : Fin n ↪ ℕ) (w : Fin 4 → ℕ)
    (s : K.stdTriangulation.Simplex 4) {i : Fin 5} (hi : ∀ r, w r ≠ φ (s.vertex i))
    (z : Fin 5 → ℝ) :
    (Matrix.of (Fin.cons z fun r j => if w r = φ (s.vertex j) then (1 : ℝ) else 0) :
      Matrix (Fin 5) (Fin 5) ℝ).det = z i * markedDet φ w s := by
  rw [markedDet, Matrix.det_succ_column _ i, Matrix.det_succ_column _ i,
    Fin.sum_univ_succ (n := 4), Fin.sum_univ_succ (n := 4)]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, if_neg (hi _), mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, mul_one]
  rw [show ((Matrix.of (Fin.cons z
      fun r j => if w r = φ (s.vertex j) then (1 : ℝ) else 0)).submatrix (Fin.succAbove 0)
        i.succAbove : Matrix (Fin 4) (Fin 4) ℝ) =
      (Matrix.of (Fin.cons (fun _ => (1 : ℝ))
        fun r j => if w r = φ (s.vertex j) then (1 : ℝ) else 0)).submatrix (Fin.succAbove 0)
        i.succAbove from Matrix.ext fun r c => by simp [Fin.succAbove_zero]]
  ring

/-- Simplices with the same names have the same signed marked determinant. -/
theorem sign_mul_det_eq_of_image_eq {φ : Fin n ↪ ℕ} {ψ : Fin m ↪ ℕ}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (hagree : AgreeUnderRenaming φ ψ o o') {s : K.stdTriangulation.Simplex 4}
    {t : L.stdTriangulation.Simplex 4} (hst : s.1.image φ = t.1.image ψ)
    (R : Fin 5 → ℕ → ℝ) :
    ((o'.sign t : ℤ) : ℝ) * (Matrix.of fun i j => R i (ψ (t.vertex j))).det =
      ((o.sign s : ℤ) : ℝ) * (Matrix.of fun i j => R i (φ (s.vertex j))).det := by
  have hπ : ∀ j, ∃ l, φ (s.vertex l) = ψ (t.vertex j) := fun j => by
    have h : ψ (t.vertex j) ∈ t.1.image ψ :=
      Finset.mem_image_of_mem ψ (t.1.orderEmbOfFin_mem t.2.2 j)
    rw [← hst] at h
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
    rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_map] at hx
    obtain ⟨l, -, rfl⟩ := hx
    exact ⟨l, hxe⟩
  choose f hf using hπ
  let π : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.1
    fun j j' h => t.vertex.injective (ψ.injective (by rw [← hf j, ← hf j', h])))
  rw [hagree s t π fun i => (hf i).symm,
    show (Matrix.of fun i j => R i (ψ (t.vertex j))) =
      (Matrix.of fun i j => R i (φ (s.vertex j))).submatrix id π from
      Matrix.ext fun i j => by
        show R i (ψ (t.vertex j)) = R i (φ (s.vertex (f j)))
        rw [hf], Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> push_cast <;> ring

/-- A point of the convex hull of finitely many points is a convex combination of them. -/
theorem exists_weights_of_mem_convexHull_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Fin 5 → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w ∈ _root_.stdSimplex ℝ (Fin 5), x = ∑ k, w k • p k := by
  obtain ⟨w, hw, rfl⟩ := convexHull_min (𝕜 := ℝ) (t := Fintype.linearCombination ℝ p ''
      _root_.stdSimplex ℝ (Fin 5)) (by
        rintro _ ⟨k, rfl⟩
        exact ⟨Pi.single k 1, single_mem_stdSimplex ℝ k, by simp [Fintype.linearCombination_apply]⟩)
    ((convex_stdSimplex ℝ (Fin 5)).linear_image _) hx
  exact ⟨w, hw, rfl⟩

/-- A linear map that keeps names reads coordinates by names. -/
theorem lmapDomain_apply_name (φ : Fin n ↪ ℕ) (x : Fin n →₀ ℝ) (v : Fin n) :
    Finsupp.lmapDomain ℝ ℝ φ x (φ v) = x v :=
  Finsupp.mapDomain_apply φ.injective x v

/-- Naming the vertices carries a polyhedron onto that of the complex of the names. -/
theorem bijOn_lmapDomain_names (φ : Fin n ↪ ℕ) (K : AbstractSimplicialComplex (Fin n)) :
    Set.BijOn (Finsupp.lmapDomain ℝ ℝ φ) K.toPreAbstractSimplicialComplex.realization.space
      (onFinsupp (𝕜 := ℝ) (K.toPreAbstractSimplicialComplex.map φ)).space :=
  ⟨fun _ hx => image_lmapDomain_space_onFinsupp K.toPreAbstractSimplicialComplex φ ▸
      Set.mem_image_of_mem _ hx,
    (Finsupp.mapDomain_injective φ.injective).injOn,
    (image_lmapDomain_space_onFinsupp K.toPreAbstractSimplicialComplex φ).ge⟩

/-- A complex and the complex of its names have linearly homeomorphic realisations. -/
def namesPL (φ : Fin n ↪ ℕ) {K : AbstractSimplicialComplex (Fin n)}
    {P : PreAbstractSimplicialComplex ℕ} (h : K.toPreAbstractSimplicialComplex.map φ = P) :
    PLEquiv K.toPreAbstractSimplicialComplex.realization (onFinsupp (𝕜 := ℝ) P) :=
  PLEquiv.ofLinearBijOn (finite_faces_realisation (Set.toFinite _))
    (finite_faces_realisation (h ▸ (Set.toFinite _).image _)) (Finsupp.lmapDomain ℝ ℝ φ)
    (h ▸ bijOn_lmapDomain_names φ K)

theorem namesPL_apply (φ : Fin n ↪ ℕ) {P : PreAbstractSimplicialComplex ℕ}
    (h : K.toPreAbstractSimplicialComplex.map φ = P)
    (x : K.toPreAbstractSimplicialComplex.realization.space) :
    ((namesPL φ h).toEquiv x : ℕ →₀ ℝ) = Finsupp.lmapDomain ℝ ℝ φ x :=
  rfl

/-- The names of the nonzero coordinates of a point of a face are names of its vertices. -/
theorem mem_image_of_lmapDomain_ne_zero {φ : Fin n ↪ ℕ} {s : Finset (Fin n)} {x : Fin n →₀ ℝ}
    (hx : ∀ v ∉ s, x v = 0) {v : ℕ} (hv : Finsupp.lmapDomain ℝ ℝ φ x v ≠ 0) : v ∈ s.image φ := by
  by_cases hr : ∃ y, φ y = v
  · obtain ⟨y, rfl⟩ := hr
    rw [lmapDomain_apply_name] at hv
    exact Finset.mem_image_of_mem φ (by_contra fun hy => hv (hx y hy))
  · exact absurd (Finsupp.mapDomain_of_notMem_range _ _ fun h => hr h) hv

/-- A non-empty set of at most five elements is listed by five of its elements, with repetition. -/
theorem exists_listing_five {α : Type*} [DecidableEq α] {u : Finset α} (hne : u.Nonempty)
    (h : u.card ≤ 5) : ∃ l : Fin 5 → α, (∀ i, l i ∈ u) ∧ u ⊆ Finset.univ.image l := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨fun i => if hi : (i : ℕ) < u.card then (u.equivFin.symm ⟨i, hi⟩).1 else a, fun i => ?_,
    fun x hx => ?_⟩
  · dsimp only
    split_ifs
    · exact Subtype.prop _
    · exact ha
  · refine Finset.mem_image.2 ⟨⟨u.equivFin ⟨x, hx⟩, (u.equivFin ⟨x, hx⟩).2.trans_le h⟩,
      Finset.mem_univ _, ?_⟩
    simp

/-- Renaming that agrees with the orientations is an oriented homeomorphism. -/
theorem exists_isOrientationPreservingPL_of_map_eq (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
    (φ : Fin n ↪ ℕ) (ψ : Fin m ↪ ℕ)
    (hmap : K.toPreAbstractSimplicialComplex.map φ = L.toPreAbstractSimplicialComplex.map ψ)
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (hagree : AgreeUnderRenaming φ ψ o o') :
    ∃ e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization, IsOrientationPreservingPL e o o' := by
  classical
  let b := namesPL (K := K) φ rfl
  let b' := namesPL (K := L) ψ hmap.symm
  have hb' := namesPL_apply (K := L) ψ hmap.symm
  let e := b.trans b'.symm
  have hval : ∀ x, Finsupp.lmapDomain ℝ ℝ ψ (e.toEquiv x : Fin m →₀ ℝ) =
      Finsupp.lmapDomain ℝ ℝ φ (x : Fin n →₀ ℝ) := fun x => by
    refine (hb' (e.toEquiv x)).symm.trans ?_
    exact congrArg Subtype.val (b'.toEquiv.apply_symm_apply (b.toEquiv x))
  refine ⟨e, ?_⟩
  choose l hl hlu using fun u : K.faces =>
    exists_listing_five (K.isRelLowerSet_faces u.2).1 (hdim _ u.2)
  let δ : Fin 5 → _root_.stdSimplex ℝ (Fin 5) := fun k =>
    ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩
  refine isOrientationPreservingPL_of_cover
    (fun (u : K.faces) k => facePoint u.2 (l u) (hl u) (δ k)) (fun x => ?_) (fun u w hw x hx => ?_)
    fun u s t hs ht => ?_
  · obtain ⟨u, hu, hx0, hx1, hxu⟩ := (mem_space_onFinsupp _ _).1 x.2
    have hx : (x : Fin n →₀ ℝ) ∈ convexHull ℝ
        ((fun k => Finsupp.single (l ⟨u, hu⟩ k) (1 : ℝ)) '' Set.univ) := by
      refine convexHull_mono ?_ ((mem_convexHull_image_single u _).2 ⟨hx0, hx1, hxu⟩)
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hlu ⟨u, hu⟩ hv)
      exact ⟨k, trivial, rfl⟩
    rw [Set.image_univ] at hx
    obtain ⟨w, hw, hwx⟩ := exists_weights_of_mem_convexHull_range hx
    exact ⟨⟨u, hu⟩, w, hw, by
      rw [hwx]
      simp [facePoint, δ, Pi.single_apply]⟩
  · refine Finsupp.mapDomain_injective ψ.injective ?_
    show Finsupp.lmapDomain ℝ ℝ ψ _ = Finsupp.lmapDomain ℝ ℝ ψ _
    simp only [map_sum, map_smul, hval, hx]
  · have key : ∀ k j, (e.toEquiv (facePoint u.2 (l u) (hl u) (δ k)) : Fin m →₀ ℝ) (t.vertex j) =
        Finsupp.lmapDomain ℝ ℝ φ (facePoint u.2 (l u) (hl u) (δ k) : Fin n →₀ ℝ)
          (ψ (t.vertex j)) := fun k j => by
      rw [← hval, lmapDomain_apply_name]
    by_cases hdet : (Matrix.of fun k j =>
        (facePoint u.2 (l u) (hl u) (δ k) : Fin n →₀ ℝ) (s.vertex j)).det = 0
    · simp [hdet]
    have hst : s.1.image φ = t.1.image ψ := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
        rw [Finset.card_image_of_injective _ φ.injective,
          Finset.card_image_of_injective _ ψ.injective, s.2.2, t.2.2])
      rw [Finset.mem_image] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      obtain ⟨k, hk⟩ : ∃ k, (facePoint u.2 (l u) (hl u) (δ k) : Fin n →₀ ℝ) (s.vertex j) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hdet (Matrix.det_eq_zero_of_column_eq_zero j hcon)
      exact mem_image_of_lmapDomain_ne_zero (ht k) (by rwa [hval, lmapDomain_apply_name])
    have h := sign_mul_det_eq_of_image_eq hagree hst fun k v =>
      Finsupp.lmapDomain ℝ ℝ φ (facePoint u.2 (l u) (hl u) (δ k) : Fin n →₀ ℝ) v
    simp only [← key, lmapDomain_apply_name] at h
    rw [h]
    exact mul_self_nonneg _

/-- An orientation agrees with itself under one naming. -/
theorem agreeUnderRenaming_self (o : K.stdTriangulation.Orientation 4) :
    AgreeUnderRenaming Fin.valEmbedding Fin.valEmbedding o o := by
  intro s t π h
  have hv : ∀ i, t.vertex i = s.vertex (π i) := fun i => Fin.val_injective (h i)
  have hπ : StrictMono π := fun i j hij =>
    s.vertex.lt_iff_lt.1 (hv i ▸ hv j ▸ t.vertex.strictMono hij)
  obtain rfl : π = 1 := Equiv.ext fun i =>
    congrFun ((StrictMono.range_inj hπ strictMono_id).1 (by simp)) i
  obtain rfl : s = t := by
    refine Subtype.ext ?_
    rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, ← Finset.map_orderEmbOfFin_univ t.1 t.2.2]
    exact congrArg (Finset.map · Finset.univ) (Function.Embedding.ext fun i => (hv i).symm)
  simp

/-- An old simplex is a simplex with the same names on the other side of a move. -/
theorem mem_bistellarFlip_iff_of_not_subset {P : PreAbstractSimplicialComplex ℕ} {A B : Finset ℕ}
    (h : P.IsBistellarPair A B) (u : Finset ℕ) :
    u ∈ P.faces ∧ ¬A ⊆ u ↔ u ∈ (P.bistellarFlip A B).faces ∧ ¬B ⊆ u := by
  refine ⟨fun ⟨hu, hA⟩ => ⟨Or.inl ⟨hu, hA⟩, fun hB =>
    h.2.2.2.1 ((P.isRelLowerSet_faces hu).2 hB h.2.1)⟩, fun ⟨hu, hB⟩ => ?_⟩
  have hsome : ∀ s t : Finset ℕ, s.image some ⊆ t.image some ↔ s ⊆ t := fun s t =>
    Finset.image_subset_image_iff (Option.some_injective ℕ)
  have hmem : u.image some ∈ ((P.map some).stellarSubdivision (A.image some) none).faces := by
    rw [h.stellarSubdivision_eq]
    exact Or.inl ⟨⟨u, hu, rfl⟩, mt (hsome B u).1 hB⟩
  rcases hmem with ⟨⟨v, hv, hvu⟩, hA⟩ | ⟨v, -, hv⟩
  · obtain rfl := Finset.image_injective (Option.some_injective ℕ) hvu
    exact ⟨hv, mt (hsome A v).2 hA⟩
  · exact absurd (hv ▸ Finset.mem_insert_self none v) (by simp)

/-- Across a move the signed marked determinants of the old and of the new simplex at a face
that omits `a` and `b` are equal, by the cycle condition. -/
theorem sign_mul_markedDet_eq {φ : Fin n ↪ ℕ} {ψ : Fin m ↪ ℕ}
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (hagree : AgreeUnderRenaming φ ψ o o') {A B : Finset ℕ}
    (hpair : (K.toPreAbstractSimplicialComplex.map φ).IsBistellarPair A B)
    (hflip : L.toPreAbstractSimplicialComplex.map ψ =
      (K.toPreAbstractSimplicialComplex.map φ).bistellarFlip A B)
    {w : Fin 4 → ℕ} (hw : Function.Injective w) {a b : ℕ} (ha : a ∈ A) (haw : ∀ r, w r ≠ a)
    (hb : b ∈ B) (hbw : ∀ r, w r ≠ b) {s : K.stdTriangulation.Simplex 4}
    {t : L.stdTriangulation.Simplex 4} (hAs : A ⊆ s.1.image φ)
    (hws : ∀ r, w r ∈ s.1.image φ) (hBt : B ⊆ t.1.image ψ) (hwt : ∀ r, w r ∈ t.1.image ψ) :
    ((o.sign s : ℤ) : ℝ) * markedDet φ w s = ((o'.sign t : ℤ) : ℝ) * markedDet ψ w t := by
  classical
  have := Fintype.ofFinite (K.stdTriangulation.Simplex 4)
  have := Fintype.ofFinite (L.stdTriangulation.Simplex 4)
  have hkey : ∀ {N : ℕ} (f : Fin N ↪ ℕ) (c : ℕ), (∀ r, w r ≠ c) → ∀ x y : Finset (Fin N),
      x.card = 4 + 1 → y.card = 4 + 1 → c ∈ x.image f → (∀ r, w r ∈ x.image f) →
      c ∈ y.image f → (∀ r, w r ∈ y.image f) → x = y := by
    intro N f c hc x y hx hy hcx hwx hcy hwy
    refine Finset.image_injective f.injective ?_
    have hfull : ∀ z : Finset (Fin N), z.card = 4 + 1 → c ∈ z.image f → (∀ r, w r ∈ z.image f) →
        insert c (Finset.univ.image w) = z.image f := fun z hz hcz hwz =>
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hcz
        (Finset.image_subset_iff.2 fun r _ => hwz r)) (by
          rw [Finset.card_image_of_injective _ f.injective, hz,
            Finset.card_insert_of_notMem (by simpa using hc),
            Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin])
    exact (hfull x hx hcx hwx).symm.trans (hfull y hy hcy hwy)
  have hK := sum_sign_mul_markedDet o φ w
  have hL := sum_sign_mul_markedDet o' ψ w
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_add_sum_filter_not _ (fun x => A ⊆ x.1.image φ)] at hK
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_add_sum_filter_not _ (fun x => B ⊆ x.1.image ψ)] at hL
  rw [Finset.sum_eq_single s (fun x hx hne => by
    by_contra h0
    exact hne (Subtype.ext (hkey φ a haw _ _ x.2.2 s.2.2 ((Finset.mem_filter.1 hx).2 ha)
      (injective_of_markedDet_ne_zero (right_ne_zero_of_mul h0)).2 (hAs ha) hws)))
    (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ s, hAs⟩) h)] at hK
  rw [Finset.sum_eq_single t (fun x hx hne => by
    by_contra h0
    exact hne (Subtype.ext (hkey ψ b hbw _ _ x.2.2 t.2.2 ((Finset.mem_filter.1 hx).2 hb)
      (injective_of_markedDet_ne_zero (right_ne_zero_of_mul h0)).2 (hBt hb) hwt)))
    (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ t, hBt⟩) h)] at hL
  have hpartner : ∀ x : K.stdTriangulation.Simplex 4, ¬A ⊆ x.1.image φ →
      ∃ y : L.stdTriangulation.Simplex 4, y.1.image ψ = x.1.image φ := fun x hx => by
    have h := ((mem_bistellarFlip_iff_of_not_subset hpair _).1 ⟨⟨x.1, x.2.1, rfl⟩, hx⟩).1
    rw [← hflip] at h
    obtain ⟨y, hy, hxy⟩ := h
    exact ⟨⟨y, hy, by
      rw [← Finset.card_image_of_injective y ψ.injective]
      exact (congrArg Finset.card hxy).trans
        ((Finset.card_image_of_injective x.1 φ.injective).trans x.2.2)⟩, hxy⟩
  choose g hg using hpartner
  have hcommon : ∑ x ∈ Finset.univ.filter (fun x : K.stdTriangulation.Simplex 4 =>
        ¬A ⊆ x.1.image φ), ((o.sign x : ℤ) : ℝ) * markedDet φ w x =
      ∑ y ∈ Finset.univ.filter (fun y : L.stdTriangulation.Simplex 4 => ¬B ⊆ y.1.image ψ),
        ((o'.sign y : ℤ) : ℝ) * markedDet ψ w y := by
    refine Finset.sum_bij (fun x hx => g x (Finset.mem_filter.1 hx).2) (fun x hx => ?_)
      (fun x hx y hy h => ?_) (fun y hy => ?_) (fun x hx => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hg]
      exact ((mem_bistellarFlip_iff_of_not_subset hpair _).1
        ⟨⟨x.1, x.2.1, rfl⟩, (Finset.mem_filter.1 hx).2⟩).2
    · exact Subtype.ext (Finset.image_injective φ.injective (by
        rw [← hg x (Finset.mem_filter.1 hx).2, ← hg y (Finset.mem_filter.1 hy).2, h]))
    · have h := (mem_bistellarFlip_iff_of_not_subset hpair (y.1.image ψ)).2
        ⟨hflip ▸ ⟨y.1, y.2.1, rfl⟩, (Finset.mem_filter.1 hy).2⟩
      obtain ⟨x, hx, hxy⟩ := h.1
      have hx5 : x.card = 4 + 1 := by
        rw [← Finset.card_image_of_injective x φ.injective]
        exact (congrArg Finset.card hxy).trans
          ((Finset.card_image_of_injective y.1 ψ.injective).trans y.2.2)
      have hxA : ¬A ⊆ x.image φ := fun hA => h.2 (hA.trans_eq hxy)
      refine ⟨⟨x, hx, hx5⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxA⟩, ?_⟩
      exact Subtype.ext (Finset.image_injective ψ.injective ((hg _ hxA).trans hxy))
    · have h := sign_mul_det_eq_of_image_eq hagree (hg x (Finset.mem_filter.1 hx).2).symm
        (Fin.cons (fun _ => (1 : ℝ)) fun r v => if w r = v then (1 : ℝ) else 0)
      have hrow : ∀ {N : ℕ} {K' : AbstractSimplicialComplex (Fin N)} (f : Fin N ↪ ℕ)
          (z : K'.stdTriangulation.Simplex 4), markedDet f w z = (Matrix.of fun i j =>
            (Fin.cons (fun _ => (1 : ℝ)) fun r v => if w r = v then (1 : ℝ) else 0 :
              Fin 5 → ℕ → ℝ) i (f (z.vertex j))).det := fun f z =>
        congrArg Matrix.det (Matrix.ext fun i j => by
          refine Fin.cases ?_ (fun r => ?_) i <;> simp)
      rw [hrow, hrow]
      exact h.symm
  linarith

/-- A bistellar move that agrees with the orientations is an oriented homeomorphism. -/
theorem exists_isOrientationPreservingPL_of_flip (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
    (φ : Fin n ↪ ℕ) (ψ : Fin m ↪ ℕ) {A B : Finset ℕ}
    (hpair : (K.toPreAbstractSimplicialComplex.map φ).IsBistellarPair A B)
    (hflip : L.toPreAbstractSimplicialComplex.map ψ =
      (K.toPreAbstractSimplicialComplex.map φ).bistellarFlip A B)
    {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
    (hagree : AgreeUnderRenaming φ ψ o o') :
    ∃ e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization, IsOrientationPreservingPL e o o' := by
  classical
  set P := K.toPreAbstractSimplicialComplex.map φ with hP
  have hPfin : P.faces.Finite := (Set.toFinite _).image _
  set M := (P.map some).stellarSubdivision (A.image some) none with hM
  have hMfin : M.faces.Finite := finite_faces_stellarSubdivision hPfin A
  let ΦA := Finsupp.linearCombination ℝ fun i : Option ℕ =>
    i.elim (∑ v ∈ A, (A.card : ℝ)⁻¹ • Finsupp.single v (1 : ℝ)) (Finsupp.single · 1)
  let ΦB := Finsupp.linearCombination ℝ fun i : Option ℕ =>
    i.elim (∑ v ∈ B, (B.card : ℝ)⁻¹ • Finsupp.single v (1 : ℝ)) (Finsupp.single · 1)
  have hBbij : Set.BijOn ΦB (onFinsupp (𝕜 := ℝ) M).space
      (onFinsupp (𝕜 := ℝ) (P.bistellarFlip A B)).space := by
    rw [hM, hpair.stellarSubdivision_eq]
    exact bijOn_stellarSubdivision hpair.mem_bistellarFlip
  let b := namesPL (K := K) φ hP.symm
  let b' := namesPL (K := L) ψ hflip
  let e₁ := PLEquiv.ofLinearBijOn (finite_faces_realisation hMfin)
    (finite_faces_realisation hPfin) ΦA (bijOn_stellarSubdivision hpair.1)
  let e₂ := PLEquiv.ofLinearBijOn (finite_faces_realisation hMfin)
    (finite_faces_realisation (finite_faces_bistellarFlip hPfin A B)) ΦB hBbij
  let e := b.trans (e₁.symm.trans (e₂.trans b'.symm))
  have hval : ∀ (x : K.toPreAbstractSimplicialComplex.realization.space)
      (z : (onFinsupp (𝕜 := ℝ) M).space), ΦA z = Finsupp.lmapDomain ℝ ℝ φ (x : Fin n →₀ ℝ) →
      Finsupp.lmapDomain ℝ ℝ ψ (e.toEquiv x : Fin m →₀ ℝ) = ΦB z := fun x z hz => by
    have h1 : e₁.symm.toEquiv (b.toEquiv x) = z := e₁.toEquiv.symm_apply_eq.2
      (Subtype.ext hz.symm)
    have h2 : b'.toEquiv (e.toEquiv x) = e₂.toEquiv (e₁.symm.toEquiv (b.toEquiv x)) :=
      b'.toEquiv.apply_symm_apply _
    rw [h1] at h2
    exact congrArg Subtype.val h2
  have hsub : ∀ u : M.faces, none ∈ u.1 →
      ∃ v : Finset ℕ, u.1 = insert none (v.image some) ∧ A ∪ v ∈ P.faces ∧ ¬A ⊆ v := by
    intro u hnone
    rcases u.2 with ⟨⟨t, -, htu⟩, -⟩ | ⟨t, ⟨ht, hAt⟩, htu⟩
    · rw [← htu] at hnone
      exact absurd hnone (by simp)
    · obtain ⟨q, hq, hqt⟩ := ht
      obtain ⟨v, -, rfl⟩ : ∃ v ⊆ q, v.image some = t :=
        Finset.subset_image_iff.1 (Finset.subset_union_right.trans hqt.symm.subset)
      rw [← Finset.image_union] at hqt
      obtain rfl := Finset.image_injective (Option.some_injective ℕ) hqt
      exact ⟨v, htu.symm, hq, fun h => hAt (Finset.image_subset_image h)⟩
  have hP5 : ∀ u ∈ P.faces, u.card ≤ 5 := by
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (hdim s hs)
  have hsurj : ∀ u : M.faces, ∃ l : Fin 5 → Option ℕ, (∀ i, l i ∈ u.1) ∧
      u.1 ⊆ Finset.univ.image l := by
    intro u
    have hcard : u.1.card ≤ 5 := by
      by_cases hnone : none ∈ u.1
      · obtain ⟨v, hv, hAv, hA⟩ := hsub u hnone
        rw [hv]
        have h1 : v.card < (A ∪ v).card := Finset.card_lt_card
          ⟨Finset.subset_union_right, fun h => hA (Finset.subset_union_left.trans h)⟩
        have h2 := hP5 _ hAv
        have h3 := (Finset.card_insert_le none (v.image some)).trans
          (Nat.add_le_add_right Finset.card_image_le 1)
        omega
      · rcases u.2 with ⟨⟨t, ht, htu⟩, -⟩ | ⟨t, -, htu⟩
        · rw [← htu]
          exact Finset.card_image_le.trans (hP5 t ht)
        · exact absurd (htu ▸ Finset.mem_insert_self none t) hnone
    exact exists_listing_five (M.isRelLowerSet_faces u.2).1 hcard
  choose l hl hlu using hsurj
  let q : M.faces → Fin 5 → (onFinsupp (𝕜 := ℝ) M).space := fun u k =>
    ⟨Finsupp.single (l u k) 1, (onFinsupp (𝕜 := ℝ) M).subset_space
      ((image_single_mem_faces_onFinsupp _ u.1).2 u.2)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hl u k)))⟩
  let c := fun u k => b.symm.toEquiv (e₁.toEquiv (q u k))
  have hc : ∀ u k, Finsupp.lmapDomain ℝ ℝ φ (c u k : Fin n →₀ ℝ) = ΦA (q u k) := fun u k =>
    congrArg Subtype.val (b.toEquiv.apply_symm_apply (e₁.toEquiv (q u k)))
  have hec : ∀ u k, Finsupp.lmapDomain ℝ ℝ ψ (e.toEquiv (c u k) : Fin m →₀ ℝ) = ΦB (q u k) :=
    fun u k => hval _ _ (hc u k).symm
  have := hMfin.to_subtype
  refine ⟨e, isOrientationPreservingPL_of_cover c (fun x => ?_)
    (fun u w hw x hx => ?_) fun u s t hs ht => ?_⟩
  · let z := e₁.symm.toEquiv (b.toEquiv x)
    have hz : ΦA z = Finsupp.lmapDomain ℝ ℝ φ (x : Fin n →₀ ℝ) :=
      congrArg Subtype.val (e₁.toEquiv.apply_symm_apply (b.toEquiv x))
    obtain ⟨U, hU, hzU⟩ := mem_space_iff.1 z.2
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hU
    have hzr : (z : Option ℕ →₀ ℝ) ∈
        convexHull ℝ (Set.range fun k => Finsupp.single (l ⟨u, hu⟩ k) (1 : ℝ)) := by
      refine convexHull_mono (fun y hy => ?_) hzU
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hlu ⟨u, hu⟩ hv)
      exact ⟨k, rfl⟩
    obtain ⟨w, hw, hwz⟩ := exists_weights_of_mem_convexHull_range hzr
    refine ⟨⟨u, hu⟩, w, hw, Finsupp.mapDomain_injective φ.injective ?_⟩
    show Finsupp.lmapDomain ℝ ℝ φ _ = Finsupp.lmapDomain ℝ ℝ φ _
    rw [← hz, hwz]
    simp only [map_sum, map_smul, hc]
    rfl
  · have hmem : ∑ k, w k • (q u k : Option ℕ →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ) M).space := by
      refine mem_space_iff.2 ⟨_, (image_single_mem_faces_onFinsupp _ u.1).2 u.2,
        (convex_convexHull ℝ _).sum_mem (fun k _ => hw.1 k) hw.2 fun k _ =>
          subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hl u k)))⟩
    refine Finsupp.mapDomain_injective ψ.injective ?_
    show Finsupp.lmapDomain ℝ ℝ ψ _ = Finsupp.lmapDomain ℝ ℝ ψ _
    rw [hval x ⟨_, hmem⟩ (by simp only [hx, map_sum, map_smul, hc])]
    simp only [map_sum, map_smul, hec]
  by_cases hdet : (Matrix.of fun k j => (c u k : Fin n →₀ ℝ) (s.vertex j)).det = 0
  · simp [hdet]
  have hinj : Function.Injective (l u) := fun k k' h => by_contra fun hne => hdet
    (Matrix.det_zero_of_row_eq hne (funext fun j => by
      simp only [Matrix.of_apply]
      rw [show c u k = c u k' by simp [c, q, h]]))
  have hsA : ∀ k v, ΦA (q u k) v ≠ 0 → v ∈ s.1.image φ := fun k v hv =>
    mem_image_of_lmapDomain_ne_zero (hs k) (by rwa [hc])
  have htB : ∀ k v, ΦB (q u k) v ≠ 0 → v ∈ t.1.image ψ := fun k v hv =>
    mem_image_of_lmapDomain_ne_zero (ht k) (by rwa [hec])
  have hqA : ∀ k, ΦA (q u k) = (l u k).elim
      (∑ v ∈ A, (A.card : ℝ)⁻¹ • Finsupp.single v (1 : ℝ)) (Finsupp.single · 1) := fun k => by
    simp [ΦA, q]
  have hqB : ∀ k, ΦB (q u k) = (l u k).elim
      (∑ v ∈ B, (B.card : ℝ)⁻¹ • Finsupp.single v (1 : ℝ)) (Finsupp.single · 1) := fun k => by
    simp [ΦB, q]
  have hsrc : (Matrix.of fun k j => (c u k : Fin n →₀ ℝ) (s.vertex j)) =
      Matrix.of fun k j => ΦA (q u k) (φ (s.vertex j)) := Matrix.ext fun k j => by
    rw [Matrix.of_apply, Matrix.of_apply, ← hc, lmapDomain_apply_name]
  have htgt : (Matrix.of fun k j => (e.toEquiv (c u k) : Fin m →₀ ℝ) (t.vertex j)) =
      Matrix.of fun k j => ΦB (q u k) (ψ (t.vertex j)) := Matrix.ext fun k j => by
    rw [Matrix.of_apply, Matrix.of_apply, ← hec, lmapDomain_apply_name]
  rw [hsrc, htgt]
  by_cases hnone : ∃ k₀, l u k₀ = none
  · obtain ⟨k₀, hk₀⟩ := hnone
    let π : Equiv.Perm (Fin 5) := Equiv.swap 0 k₀
    have hπ0 : l u (π 0) = none := by simp [π, hk₀]
    have hrest : ∀ r : Fin 4, ∃ v, l u (π r.succ) = some v := fun r => by
      cases hv : l u (π r.succ) with
      | none => exact absurd (π.injective (hinj (hv.trans hπ0.symm))) (Fin.succ_ne_zero r)
      | some v => exact ⟨v, rfl⟩
    choose w hw using hrest
    have hwinj : Function.Injective w := fun r r' h => Fin.succ_injective 4
      (π.injective (hinj ((hw r).trans ((congrArg some h).trans (hw r').symm))))
    obtain ⟨v, huv, hAv, hA⟩ := hsub u (hk₀ ▸ hl u k₀)
    have hwv : ∀ r, w r ∈ v := fun r => by
      have h := hl u (π r.succ)
      rw [hw, huv] at h
      simpa using h
    have hwrange : ∀ x ∈ v, ∃ r, w r = x := fun x hx => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hlu u (huv ▸ Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem some hx)))
      obtain ⟨k, rfl⟩ := π.surjective k
      induction k using Fin.cases with
      | zero => exact absurd (hπ0.symm.trans hk) (by simp)
      | succ r => exact ⟨r, Option.some_injective ℕ ((hw r).symm.trans hk)⟩
    obtain ⟨a, ha, hav⟩ := Finset.not_subset.1 hA
    obtain ⟨b₀, hb₀, hbv⟩ := Finset.not_subset.1 fun hB : B ⊆ v => hpair.2.2.2.1
      ((P.isRelLowerSet_faces hAv).2 (hB.trans Finset.subset_union_right) hpair.2.1)
    have hbary : ∀ (C : Finset ℕ) {x : ℕ}, x ∈ C →
        (∑ v ∈ C, (C.card : ℝ)⁻¹ • Finsupp.single v (1 : ℝ)) x = (C.card : ℝ)⁻¹ := by
      intro C x hx
      simp [Finsupp.single_apply, hx]
    have hAc : (0 : ℝ) < (A.card : ℝ)⁻¹ := by
      have := Finset.card_pos.2 ⟨a, ha⟩
      positivity
    have hBc : (0 : ℝ) < (B.card : ℝ)⁻¹ := by
      have := Finset.card_pos.2 ⟨b₀, hb₀⟩
      positivity
    have hAs : A ⊆ s.1.image φ := fun x hx => hsA (π 0) x (by
      rw [hqA, hπ0]; simp only [Option.elim_none]; rw [hbary A hx]; exact hAc.ne')
    have hBt : B ⊆ t.1.image ψ := fun x hx => htB (π 0) x (by
      rw [hqB, hπ0]; simp only [Option.elim_none]; rw [hbary B hx]; exact hBc.ne')
    have hws : ∀ r, w r ∈ s.1.image φ := fun r => hsA (π r.succ) _ (by rw [hqA, hw]; simp)
    have hwt : ∀ r, w r ∈ t.1.image ψ := fun r => htB (π r.succ) _ (by rw [hqB, hw]; simp)
    obtain ⟨i, hi⟩ : ∃ i, φ (s.vertex i) = a := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hAs ha)
      rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2, Finset.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, ψ (t.vertex j) = b₀ := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hBt hb₀)
      rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2, Finset.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact ⟨j, rfl⟩
    have haw : ∀ r, w r ≠ a := fun r h => hav (h ▸ hwv r)
    have hbw : ∀ r, w r ≠ b₀ := fun r h => hbv (h ▸ hwv r)
    have hdA : (Matrix.of fun k j => ΦA (q u k) (φ (s.vertex j))).det =
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ((A.card : ℝ)⁻¹ * markedDet φ w s) := by
      rw [show (A.card : ℝ)⁻¹ = ΦA (q u (π 0)) (φ (s.vertex i)) by
        rw [hqA, hπ0, hi]; exact (hbary A ha).symm,
        ← det_cons_eq_mul_markedDet φ w s (fun r => hi ▸ haw r)
          (fun j => ΦA (q u (π 0)) (φ (s.vertex j)))]
      rw [← Matrix.det_permute π]
      congr 1
      ext k j
      obtain ⟨k, rfl⟩ := π.surjective k
      have hππ : π (π k) = k := Equiv.swap_apply_self 0 k₀ k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hππ, id]
      refine Fin.cases ?_ (fun r => ?_) k
      · simp
      · simp [hqA, hw, Finsupp.single_apply]
    have hdB : (Matrix.of fun k j => ΦB (q u k) (ψ (t.vertex j))).det =
        ((Equiv.Perm.sign π : ℤ) : ℝ) * ((B.card : ℝ)⁻¹ * markedDet ψ w t) := by
      rw [show (B.card : ℝ)⁻¹ = ΦB (q u (π 0)) (ψ (t.vertex j)) by
        rw [hqB, hπ0, hj]; exact (hbary B hb₀).symm,
        ← det_cons_eq_mul_markedDet ψ w t (fun r => hj ▸ hbw r)
          (fun j => ΦB (q u (π 0)) (ψ (t.vertex j)))]
      rw [← Matrix.det_permute π]
      congr 1
      ext k j
      obtain ⟨k, rfl⟩ := π.surjective k
      have hππ : π (π k) = k := Equiv.swap_apply_self 0 k₀ k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hππ, id]
      refine Fin.cases ?_ (fun r => ?_) k
      · simp
      · simp [hqB, hw, Finsupp.single_apply]
    have hbal := sign_mul_markedDet_eq hagree hpair hflip hwinj ha haw hb₀ hbw hAs hws hBt hwt
    rw [hdA, hdB]
    refine le_of_le_of_eq (mul_nonneg (mul_nonneg hAc.le hBc.le) (mul_self_nonneg
      (((o.sign s : ℤ) : ℝ) * markedDet φ w s * ((Equiv.Perm.sign π : ℤ) : ℝ)))) ?_
    linear_combination ((A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * ((o.sign s : ℤ) : ℝ) *
      markedDet φ w s * ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ)) * hbal
  · push Not at hnone
    choose v hv using fun k => Option.ne_none_iff_exists'.1 (hnone k)
    have hvinj : Function.Injective v := fun k k' h => hinj (by rw [hv k, hv k', h])
    have hrows : ∀ k, ΦB (q u k) = ΦA (q u k) := fun k => by rw [hqA, hqB, hv]; rfl
    have hall : ∀ {N : ℕ} (f : Fin N ↪ ℕ) (x : Finset (Fin N)), x.card = 4 + 1 →
        (∀ k, v k ∈ x.image f) → Finset.univ.image v = x.image f := fun f x hx h =>
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun k _ => h k) (by
        rw [Finset.card_image_of_injective _ f.injective, hx,
          Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin])
    have hst : s.1.image φ = t.1.image ψ :=
      (hall φ s.1 s.2.2 fun k => hsA k _ (by rw [hqA, hv]; simp)).symm.trans
        (hall ψ t.1 t.2.2 fun k => htB k _ (by rw [hqB, hv]; simp))
    simp only [hrows]
    rw [sign_mul_det_eq_of_image_eq hagree hst fun k x => ΦA (q u k) x]
    exact mul_self_nonneg _

end AbstractSimplicialComplex

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X}
  {T' : TriangulationB Y}

/-- One step of oriented bistellar equivalence keeps the dimension and the oriented piecewise
linear homeomorphism type. -/
theorem exists_isOrientationPreservingPL_of_isOrientedBistellarStep
    {x y : Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      K.stdTriangulation.Orientation 4}
    (h : AbstractSimplicialComplex.IsOrientedBistellarStep x y)
    (hdim : ∀ s ∈ x.2.1.faces, s.card ≤ 5) :
    (∀ s ∈ y.2.1.faces, s.card ≤ 5) ∧
      ∃ e : PLEquiv x.2.1.toPreAbstractSimplicialComplex.realization
        y.2.1.toPreAbstractSimplicialComplex.realization,
        AbstractSimplicialComplex.IsOrientationPreservingPL e x.2.2 y.2.2 := by
  obtain ⟨φ, ψ, hmove, hagree⟩ := h
  have hmap : ∀ s ∈ y.2.1.faces,
      s.image ψ ∈ (y.2.1.toPreAbstractSimplicialComplex.map ψ).faces := fun s hs => ⟨s, hs, rfl⟩
  rcases hmove with heq | hmove
  · refine ⟨fun s hs => ?_,
      AbstractSimplicialComplex.exists_isOrientationPreservingPL_of_map_eq hdim φ ψ heq hagree⟩
    obtain ⟨u, hu, hus⟩ := heq.symm ▸ hmap s hs
    rw [← Finset.card_image_of_injective s ψ.injective, ← hus]
    exact Finset.card_image_le.trans (hdim u hu)
  · rw [isBistellarMoveOfDim_iff] at hmove
    obtain ⟨A, B, hAB, hcard, hflip⟩ := hmove
    refine ⟨fun s hs => ?_,
      AbstractSimplicialComplex.exists_isOrientationPreservingPL_of_flip hdim φ ψ hAB hflip hagree⟩
    rw [← Finset.card_image_of_injective s ψ.injective]
    rcases hflip ▸ hmap s hs with ⟨⟨u, hu, hus⟩, -⟩ | ⟨-, hsub, hA⟩
    · rw [← hus]
      exact Finset.card_image_le.trans (hdim u hu)
    · have h1 := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hA (h ▸ Finset.subset_union_left)⟩)
      have h2 := Finset.card_union_le A B
      omega

/-- Bistellar equivalence of oriented complexes without faces of more than five vertices implies
oriented piecewise linear homeomorphism. -/
theorem IsOrientedBistellarEquivalent.isOrientedPLHomeomorphic {o : T.Orientation 4}
    {o' : T'.Orientation 4} (hdim : ∀ s ∈ T.complex.faces, s.card ≤ 5)
    (h : IsOrientedBistellarEquivalent o o') : IsOrientedPLHomeomorphic o o' := by
  suffices ∀ y : Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      K.stdTriangulation.Orientation 4,
      Relation.ReflTransGen AbstractSimplicialComplex.IsOrientedBistellarStep
        ⟨_, T.complex, o.onComplex⟩ y →
      (∀ s ∈ y.2.1.faces, s.card ≤ 5) ∧
        ∃ e : PLEquiv T.complex.toPreAbstractSimplicialComplex.realization
          y.2.1.toPreAbstractSimplicialComplex.realization,
          AbstractSimplicialComplex.IsOrientationPreservingPL e o.onComplex y.2.2 from (this _ h).2
  intro y hy
  induction hy with
  | refl =>
    exact ⟨hdim, AbstractSimplicialComplex.exists_isOrientationPreservingPL_of_map_eq hdim
      Fin.valEmbedding Fin.valEmbedding rfl
      (AbstractSimplicialComplex.agreeUnderRenaming_self o.onComplex)⟩
  | tail _ hstep ih =>
    obtain ⟨hd, e, he⟩ := ih
    obtain ⟨hd', e', he'⟩ := exists_isOrientationPreservingPL_of_isOrientedBistellarStep hstep hd
    exact ⟨hd', e.trans e', he.trans hd he'⟩

end TriangulationB

end
