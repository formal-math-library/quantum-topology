/-
Orientation-preserving piecewise linear homeomorphism is an equivalence relation, and bistellar
equivalence implies piecewise linear homeomorphism.
-/
import Canon.DouglasReutter.SingularManifold
import Canon.Lemmas.DouglasReutter.PLEquivPieces
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm
import Canon.Lemmas.SimplicialComplex.BistellarPL

/-!
# Oriented piecewise linear homeomorphisms compose and can be inverted

Orientations are compared on five points of a simplex whose images lie in one simplex and on whose
convex hull the homeomorphism is affine.  For a composite, five affinely independent such points
are found inside the hull on which the first map is affine with values in one face: the hull
contains a curve any five points of which are affinely independent, and only finitely many pairs
of a piece and a face occur.

## Main results

* `TriangulationB.IsOrientedPLHomeomorphic.symm`, `TriangulationB.IsOrientedPLHomeomorphic.trans`:
  the relation is symmetric, and transitive through complexes of dimension at most four.
* `AbstractSimplicialComplex.IsOrientationPreservingPL.sign_eq`: the orientation carried over by a
  piecewise linear homeomorphism is unique.
* `TriangulationB.IsOrientedBistellarEquivalent.nonempty_plEquiv`: bistellar equivalent complexes
  are piecewise linearly homeomorphic.
-/

open Geometry.SimplicialComplex Matrix

noncomputable section

namespace AbstractSimplicialComplex

variable {n m l : ℕ}

/-- A convex combination of points of a closed face lies in the polyhedron. -/
theorem sum_smul_mem_space_realization {K : AbstractSimplicialComplex (Fin n)}
    {s : Finset (Fin n)} (hs : s ∈ K.faces)
    {p : Fin 5 → K.toPreAbstractSimplicialComplex.realization.space}
    (hp : ∀ i, ∀ v ∉ s, (p i : Fin n →₀ ℝ) v = 0) {w : Fin 5 → ℝ}
    (hw : w ∈ _root_.stdSimplex ℝ (Fin 5)) :
    ∑ i, w i • (p i : Fin n →₀ ℝ) ∈ K.toPreAbstractSimplicialComplex.realization.space := by
  have hval : ∀ v, (∑ i, w i • (p i : Fin n →₀ ℝ)) v = ∑ i, w i * (p i : Fin n →₀ ℝ) v := by
    simp
  refine (mem_space_onFinsupp _ _).2 ⟨s, hs, fun v => ?_, ?_, fun v hv => ?_⟩
  · rw [hval]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw.1 i) ((sum_eq_one_of_mem_space_onFinsupp (p i).2).1 v)
  · have h1 : ∀ i, ∑ v ∈ s, (p i : Fin n →₀ ℝ) v = 1 := fun i =>
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hp i v hv).trans
        (sum_eq_one_of_mem_space_onFinsupp (p i).2).2
    simp only [hval]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one, hw.2]
  · rw [hval]
    exact Finset.sum_eq_zero fun i _ => by rw [hp i v hv, mul_zero]

variable {K : AbstractSimplicialComplex (Fin n)} {L : AbstractSimplicialComplex (Fin m)}
  {M : AbstractSimplicialComplex (Fin l)}
  {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
    L.toPreAbstractSimplicialComplex.realization}
  {o : K.stdTriangulation.Orientation 4} {o' : L.stdTriangulation.Orientation 4}
  {o'' : M.stdTriangulation.Orientation 4}

/-- The inverse of an orientation-preserving piecewise linear homeomorphism preserves the
orientations. -/
theorem IsOrientationPreservingPL.symm (he : IsOrientationPreservingPL e o o') :
    IsOrientationPreservingPL e.symm o' o := by
  intro t s q hq hp haff
  have key : e.symm.toEquiv = e.toEquiv.symm := rfl
  simp only [key] at hp haff ⊢
  have hback : ∀ i, e.toEquiv (e.toEquiv.symm (q i)) = q i := fun i => e.toEquiv.apply_symm_apply _
  have h := he s t (fun i => e.toEquiv.symm (q i)) hp (fun i v hv => by rw [hback]; exact hq i v hv)
    (fun w hw x hx => by
      simp only [hback]
      have hy := haff w hw ⟨_, sum_smul_mem_space_realization t.2.1 hq hw⟩ rfl
      have hxy : x = e.toEquiv.symm ⟨_, sum_smul_mem_space_realization t.2.1 hq hw⟩ :=
        Subtype.ext (hx.trans hy.symm)
      rw [hxy, e.toEquiv.apply_symm_apply])
  simp only [hback] at h
  rwa [mul_comm] at h

/-- Five points on which the first map is affine, with independent images in one simplex, are
found in every nondegenerate convex hull in a closed simplex: their coefficients form an
invertible matrix. -/
theorem exists_affine_piece (hdim : ∀ t ∈ L.faces, t.card ≤ 5)
    (e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization)
    (s : K.stdTriangulation.Simplex 4)
    {p : Fin 5 → K.toPreAbstractSimplicialComplex.realization.space}
    (hp : ∀ i, ∀ v ∉ s.1, (p i : Fin n →₀ ℝ) v = 0)
    (hdet : (Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j)).det ≠ 0) :
    ∃ (W : Matrix (Fin 5) (Fin 5) ℝ) (t : L.stdTriangulation.Simplex 4)
      (p' : Fin 5 → K.toPreAbstractSimplicialComplex.realization.space),
      W.det ≠ 0 ∧ (∀ k, W k ∈ _root_.stdSimplex ℝ (Fin 5)) ∧
      (∀ k, (p' k : Fin n →₀ ℝ) = ∑ i, W k i • (p i : Fin n →₀ ℝ)) ∧
      (∀ k, ∀ v ∉ t.1, (e.toEquiv (p' k) : Fin m →₀ ℝ) v = 0) ∧
      (∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
        ∀ x : K.toPreAbstractSimplicialComplex.realization.space,
          (x : Fin n →₀ ℝ) = ∑ k, w k • (p' k : Fin n →₀ ℝ) →
            (e.toEquiv x : Fin m →₀ ℝ) = ∑ k, w k • (e.toEquiv (p' k) : Fin m →₀ ℝ)) ∧
      (Matrix.of fun k j => (e.toEquiv (p' k) : Fin m →₀ ℝ) (t.vertex j)).det ≠ 0 := by
  classical
  obtain ⟨-, T, hTfin, hTK, hT⟩ := e.isPLMap_toFun
  -- points of the hull, any five of which are independent
  obtain ⟨v, hv, hvdet⟩ := exists_seq_mem_stdSimplex_det_ne_zero 4
  let x : ℕ → K.toPreAbstractSimplicialComplex.realization.space := fun k =>
    ⟨_, sum_smul_mem_space_realization s.2.1 hp (hv k)⟩
  have hpiece : ∀ k, ∃ σ : T.faces, (x k : Fin n →₀ ℝ) ∈ convexHull ℝ (σ.1 : Set (Fin n →₀ ℝ)) :=
    fun k => by
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 (hTK.symm ▸ (x k).2 : (x k : Fin n →₀ ℝ) ∈ T.space)
      exact ⟨⟨σ, hσ⟩, hxσ⟩
  choose σ hσ using hpiece
  have hface : ∀ k, ∃ F : L.faces, ∀ u ∉ F.1, (e.toEquiv (x k) : Fin m →₀ ℝ) u = 0 := fun k => by
    obtain ⟨F, hF, -, -, hF0⟩ := (mem_space_onFinsupp _ _).1 (e.toEquiv (x k)).2
    exact ⟨⟨F, hF⟩, hF0⟩
  choose F hF using hface
  have : Finite T.faces := hTfin.to_subtype
  obtain ⟨⟨σ₀, F₀⟩, hinf⟩ := Finite.exists_infinite_fiber fun k => (σ k, F k)
  let ι := Infinite.natEmbedding ((fun k => (σ k, F k)) ⁻¹' {(σ₀, F₀)})
  let a : Fin 5 → ℕ := fun k => (ι k.1).1
  have ha : ∀ k, σ (a k) = σ₀ ∧ F (a k) = F₀ := fun k => Prod.ext_iff.1 (ι k.1).2
  let W : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun k i => v (a k) i
  have hW : W.det ≠ 0 :=
    hvdet a fun k k' h => Fin.ext (ι.injective (Subtype.ext h))
  have hxσ : ∀ k, (x (a k) : Fin n →₀ ℝ) ∈ convexHull ℝ (σ₀.1 : Set (Fin n →₀ ℝ)) := fun k => by
    have h := hσ (a k)
    rwa [(ha k).1] at h
  have haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
      ∀ z : K.toPreAbstractSimplicialComplex.realization.space,
        (z : Fin n →₀ ℝ) = ∑ k, w k • (x (a k) : Fin n →₀ ℝ) →
          (e.toEquiv z : Fin m →₀ ℝ) = ∑ k, w k • (e.toEquiv (x (a k)) : Fin m →₀ ℝ) :=
    fun w hw z hz => e.image_sum_smul (hT σ₀.1 σ₀.2) hxσ hw hz
  have hy0 : ∀ k, ∀ u ∉ F₀.1, (e.toEquiv (x (a k)) : Fin m →₀ ℝ) u = 0 := fun k u hu => by
    have h := hF (a k) u
    rw [(ha k).2] at h
    exact h hu
  have hP' : (Matrix.of fun k j => (x (a k) : Fin n →₀ ℝ) (s.vertex j)).det ≠ 0 := by
    have : (Matrix.of fun k j => (x (a k) : Fin n →₀ ℝ) (s.vertex j)) =
        W * Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j) := by
      ext k j
      simp [W, x, Matrix.mul_apply]
    rw [this, Matrix.det_mul]
    exact mul_ne_zero hW hdet
  -- the images are independent, by injectivity
  have hindep : ∀ c : Fin 5 → ℝ, ∑ k, c k • (e.toEquiv (x (a k)) : Fin m →₀ ℝ) = 0 → c = 0 :=
    fun c => e.eq_zero_of_sum_smul_image_eq_zero s.2.1
      (fun k u hu => by simp [x, hp _ u hu]) haff
      fun c => PLEquiv.eq_zero_of_sum_smul_eq_zero_of_det hP'
  let t : L.stdTriangulation.Simplex 4 :=
    ⟨F₀.1, F₀.2, le_antisymm (hdim _ F₀.2) (PLEquiv.le_card_of_indep hy0 hindep)⟩
  refine ⟨W, t, fun k => x (a k), hW, fun k => hv _, fun k => rfl, hy0, haff,
    PLEquiv.det_ne_zero_of_indep (fun k u hu => hy0 k u fun huF => ?_) hindep⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_map.1 ((Finset.map_orderEmbOfFin_univ t.1 t.2.2).symm ▸ huF)
  exact hu j hj

/-- A composite of orientation-preserving piecewise linear homeomorphisms through a complex of
dimension at most four preserves the orientations. -/
theorem IsOrientationPreservingPL.trans (hdim : ∀ t ∈ L.faces, t.card ≤ 5)
    {e' : PLEquiv L.toPreAbstractSimplicialComplex.realization
      M.toPreAbstractSimplicialComplex.realization}
    (he : IsOrientationPreservingPL e o o') (he' : IsOrientationPreservingPL e' o' o'') :
    IsOrientationPreservingPL (e.trans e') o o'' := by
  intro s u p hp hu haff
  by_cases hdet : (Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j)).det = 0
  · simp [hdet]
  obtain ⟨W, t, p', hW, hW1, hp', ht, haff', hQ⟩ := exists_affine_piece hdim e s hp hdet
  have hval : ∀ k, (((e.trans e').toEquiv (p' k)) : Fin l →₀ ℝ) =
      ∑ i, W k i • ((e.trans e').toEquiv (p i) : Fin l →₀ ℝ) :=
    fun k => haff _ (hW1 k) _ (hp' k)
  have hp0 : ∀ k, ∀ v ∉ s.1, (p' k : Fin n →₀ ℝ) v = 0 := fun k v hv => by
    simp [hp', hp _ v hv]
  have hu0 : ∀ k, ∀ v ∉ u.1, (e'.toEquiv (e.toEquiv (p' k)) : Fin l →₀ ℝ) v = 0 := fun k v hv => by
    rw [show e'.toEquiv (e.toEquiv (p' k)) = (e.trans e').toEquiv (p' k) from rfl, hval]
    simp [hu _ v hv]
  have h1 := he s t p' hp0 ht haff'
  have h2 := he' t u (fun k => e.toEquiv (p' k)) ht hu0 (fun w hw y hy => by
    have hzy : e.toEquiv ⟨_, sum_smul_mem_space_realization s.2.1 hp0 hw⟩ = y :=
      Subtype.ext ((haff' w hw _ rfl).trans hy.symm)
    have hwW : vecMul w W ∈ _root_.stdSimplex ℝ (Fin 5) := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((hW1 k).1 i)
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hW1 _).2, mul_one, hw.2]
    have h := haff (vecMul w W) hwW ⟨_, sum_smul_mem_space_realization s.2.1 hp0 hw⟩ (by
      simp only [hp', Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm)
    rw [← hzy]
    refine h.trans ?_
    simp only [show ∀ k, e'.toEquiv (e.toEquiv (p' k)) = (e.trans e').toEquiv (p' k) from
      fun k => rfl, hval, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm)
  have hP : (Matrix.of fun k j => (p' k : Fin n →₀ ℝ) (s.vertex j)) =
      W * Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j) := by
    ext k j
    simp [hp', Matrix.mul_apply]
  have hE : (Matrix.of fun k j => (e'.toEquiv (e.toEquiv (p' k)) : Fin l →₀ ℝ) (u.vertex j)) =
      W * Matrix.of fun i j => ((e.trans e').toEquiv (p i) : Fin l →₀ ℝ) (u.vertex j) := by
    ext k j
    rw [Matrix.of_apply,
      show e'.toEquiv (e.toEquiv (p' k)) = (e.trans e').toEquiv (p' k) from rfl, hval]
    simp [Matrix.mul_apply]
  rw [hP, Matrix.det_mul] at h1
  rw [hE, Matrix.det_mul] at h2
  generalize (Matrix.of fun i j => (p i : Fin n →₀ ℝ) (s.vertex j)).det = a at h1 ⊢
  generalize (Matrix.of fun i j => ((e.trans e').toEquiv (p i) : Fin l →₀ ℝ) (u.vertex j)).det = c
    at h2 ⊢
  generalize hb : (Matrix.of fun k j => (e.toEquiv (p' k) : Fin m →₀ ℝ) (t.vertex j)).det = b
    at h1 h2 hQ
  have hb2 : 0 < ((o'.sign t : ℤ) : ℝ) * b * (((o'.sign t : ℤ) : ℝ) * b) :=
    mul_self_pos.2 (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hQ)
  have hW2 : 0 < W.det * W.det := mul_self_pos.2 hW
  have h3 := mul_nonneg h1 h2
  by_contra hneg
  nlinarith [mul_pos (mul_pos hb2 hW2) (neg_pos.2 (lt_of_not_ge hneg))]

/-- A piecewise linear homeomorphism of a complex without faces of more than five vertices
carries an orientation to one orientation only. -/
theorem IsOrientationPreservingPL.sign_eq (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
    {o₁ o₂ : L.stdTriangulation.Orientation 4} (h₁ : IsOrientationPreservingPL e o o₁)
    (h₂ : IsOrientationPreservingPL e o o₂) : o₁.sign = o₂.sign := by
  funext t
  let c : Fin 5 → L.toPreAbstractSimplicialComplex.realization.space := fun i =>
    ⟨Finsupp.single (t.vertex i) 1, L.toPreAbstractSimplicialComplex.realization.subset_space
      ((image_single_mem_faces_onFinsupp _ t.1).2 t.2.1)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (t.1.orderEmbOfFin_mem t.2.2 i)))⟩
  have hc : ∀ i, ∀ v ∉ t.1, (c i : Fin m →₀ ℝ) v = 0 := fun i v hv =>
    Finsupp.single_eq_of_ne fun h => hv (h ▸ t.1.orderEmbOfFin_mem t.2.2 i)
  have hone : (Matrix.of fun i j => (c i : Fin m →₀ ℝ) (t.vertex j)) = 1 := by
    ext i j
    simp [c, Matrix.one_apply, Finsupp.single_apply]
  obtain ⟨W, s, p, hW, -, hp, hs, haff, hQ⟩ :=
    exists_affine_piece hdim e.symm t hc (by rw [hone]; simp)
  have hp0 : ∀ k, ∀ v ∉ t.1, (p k : Fin m →₀ ℝ) v = 0 := fun k v hv => by
    simp [hp, hc _ v hv]
  have hP : (Matrix.of fun k j => (p k : Fin m →₀ ℝ) (t.vertex j)).det ≠ 0 := by
    have : (Matrix.of fun k j => (p k : Fin m →₀ ℝ) (t.vertex j)) =
        W * Matrix.of fun i j => (c i : Fin m →₀ ℝ) (t.vertex j) := by
      ext k j
      simp [hp, Matrix.mul_apply]
    rw [this, hone, mul_one]
    exact hW
  have h₁' := h₁.symm t s p hp0 hs haff
  have h₂' := h₂.symm t s p hp0 hs haff
  generalize hb : (Matrix.of fun k j => (e.symm.toEquiv (p k) : Fin n →₀ ℝ) (s.vertex j)).det = b
    at h₁' h₂' hQ
  generalize (Matrix.of fun k j => (p k : Fin m →₀ ℝ) (t.vertex j)).det = a at h₁' h₂' hP
  have hab : a * (((o.sign s : ℤ) : ℝ) * b) ≠ 0 :=
    mul_ne_zero hP (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hQ)
  rcases Int.units_eq_one_or (o₁.sign t) with e₁ | e₁ <;>
    rcases Int.units_eq_one_or (o₂.sign t) with e₂ | e₂ <;> rw [e₁, e₂] <;>
    rw [e₁] at h₁' <;> rw [e₂] at h₂' <;> simp at h₁' h₂' <;>
    exact absurd (le_antisymm (by linarith) (by linarith)) hab

end AbstractSimplicialComplex

namespace TriangulationB

open PreAbstractSimplicialComplex

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T : TriangulationB X} {T' : TriangulationB Y} {T'' : TriangulationB Z}

/-- Orientation-preserving piecewise linear homeomorphism is symmetric. -/
theorem IsOrientedPLHomeomorphic.symm {o : T.Orientation 4} {o' : T'.Orientation 4}
    (h : IsOrientedPLHomeomorphic o o') : IsOrientedPLHomeomorphic o' o := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, he.symm⟩

/-- Orientation-preserving piecewise linear homeomorphism is transitive through a complex without
faces of more than five vertices, as the singular combinatorial four-manifolds are. -/
theorem IsOrientedPLHomeomorphic.trans {o : T.Orientation 4} {o' : T'.Orientation 4}
    {o'' : T''.Orientation 4} (hdim : ∀ t ∈ T'.complex.faces, t.card ≤ 5)
    (h : IsOrientedPLHomeomorphic o o') (h' : IsOrientedPLHomeomorphic o' o'') :
    IsOrientedPLHomeomorphic o o'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', AbstractSimplicialComplex.IsOrientationPreservingPL.trans hdim he he'⟩

/-- One step of oriented bistellar equivalence keeps the piecewise linear homeomorphism type. -/
theorem nonempty_plEquiv_of_isOrientedBistellarStep
    {x y : Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      K.stdTriangulation.Orientation 4}
    (h : AbstractSimplicialComplex.IsOrientedBistellarStep x y) :
    Nonempty (PLEquiv x.2.1.toPreAbstractSimplicialComplex.realization
      y.2.1.toPreAbstractSimplicialComplex.realization) := by
  obtain ⟨φ, ψ, hmove, -⟩ := h
  have hx : (x.2.1.toPreAbstractSimplicialComplex.map φ).faces.Finite := (Set.toFinite _).image _
  obtain ⟨e₁⟩ := nonempty_plEquiv_of_injOn
    (Set.toFinite x.2.1.toPreAbstractSimplicialComplex.faces)
    (Q := x.2.1.toPreAbstractSimplicialComplex.map φ) (f := φ) φ.injective.injOn rfl
  obtain ⟨e₂⟩ := nonempty_plEquiv_of_injOn
    (Set.toFinite y.2.1.toPreAbstractSimplicialComplex.faces)
    (Q := y.2.1.toPreAbstractSimplicialComplex.map ψ) (f := ψ) ψ.injective.injOn rfl
  rcases hmove with heq | hmove
  · rw [← heq] at e₂
    exact ⟨e₁.trans e₂.symm⟩
  · rw [isBistellarMoveOfDim_iff] at hmove
    obtain ⟨A, B, hAB, -, hflip⟩ := hmove
    obtain ⟨e₃⟩ := hAB.nonempty_plEquiv hx
    rw [← hflip] at e₃
    exact ⟨(e₁.trans e₃).trans e₂.symm⟩

/-- Bistellar equivalent oriented complexes are piecewise linearly homeomorphic. -/
theorem IsOrientedBistellarEquivalent.nonempty_plEquiv {o : T.Orientation 4}
    {o' : T'.Orientation 4} (h : IsOrientedBistellarEquivalent o o') :
    Nonempty (PLEquiv T.complex.toPreAbstractSimplicialComplex.realization
      T'.complex.toPreAbstractSimplicialComplex.realization) := by
  suffices ∀ y : Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)),
      K.stdTriangulation.Orientation 4,
      Relation.ReflTransGen AbstractSimplicialComplex.IsOrientedBistellarStep
        ⟨_, T.complex, o.onComplex⟩ y →
      Nonempty (PLEquiv T.complex.toPreAbstractSimplicialComplex.realization
        y.2.1.toPreAbstractSimplicialComplex.realization) from this _ h
  intro y hy
  induction hy with
  | refl => exact nonempty_plEquiv_of_injOn (Set.toFinite _) (f := id) (Set.injOn_id _) (by simp)
  | tail _ hstep ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_plEquiv_of_isOrientedBistellarStep hstep
    exact ⟨e.trans e'⟩

end TriangulationB

end
