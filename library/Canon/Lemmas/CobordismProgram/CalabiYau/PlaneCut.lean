import Canon.Lemmas.CobordismProgram.CalabiYau.PlaneDisc

/-!
# Cuts into hemispheres along every vector

In the plane of an orthonormal pair `v` of `ℝ^∞` the disc tilted along `v 0` has times the inner
product with `v 0`, so the linear map of the first two coordinates onto the plane takes the cut of
the model circle to a cut of its circle into the hemispheres of `v 0`.

## Main results

* `CobordismProgram.exists_planeCut`: this disc with such a cut.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

include p e in
/-- For every orthonormal pair of `ℝ^∞` some round disc in its plane has its circle cut into the
hemispheres of the first vector: the points of the circle lie in the plane, their times in the
direction of composition are their inner products with that vector, and the sides of the cut split
them by the sign. -/
theorem exists_planeCut {v : Fin 2 → ℕ → ℝ} {N : ℕ} (hzero : ∀ i r, N ≤ r → v i r = 0)
    (horth : ∀ i j, ∑ r ∈ Finset.range N, v i r * v j r = if i = j then 1 else 0) :
    ∃ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut E k T ∧ ∀ q ∈ cutSide E T 1,
        q.2.1 0 = ∑ r ∈ Finset.range N, v 0 r * q.1 r ∧
          ∃ w : Fin 2 → ℝ, q.1 = w 0 • v 0 + w 1 • v 1 := by
  obtain ⟨k, hk⟩ := exists_roundDisc_plane p e ⟨N, hzero, horth⟩
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun u (i : Fin N) => u 0 * v 0 i + u 1 * v 1 i
      map_add' := fun u u' => funext fun i => by simp only [Pi.add_apply]; ring
      map_smul' := fun t u => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let P : (Fin N → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun y j => ∑ i : Fin N, v j i * y i
      map_add' := fun y y' => funext fun j => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t y => funext fun j => by simp [Finset.mul_sum, mul_left_comm] }
  have hsum : ∀ (u : Fin 2 → ℝ) (j : Fin 2),
      ∑ r ∈ Finset.range N, v j r * (u 0 * v 0 r + u 1 * v 1 r) = u j := fun u j => by
    calc ∑ r ∈ Finset.range N, v j r * (u 0 * v 0 r + u 1 * v 1 r)
        = u 0 * (∑ r ∈ Finset.range N, v j r * v 0 r) +
            u 1 * ∑ r ∈ Finset.range N, v j r * v 1 r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = u j := by
          rw [horth, horth]
          fin_cases j <;> simp
  have hPA : ∀ u, P (A u) = u := fun u => funext fun j =>
    (Fin.sum_univ_eq_sum_range (fun r => v j r * (u 0 * v 0 r + u 1 * v 1 r)) N).trans (hsum u j)
  have hA : ∀ u, extendZero N (A u) = u 0 • v 0 + u 1 • v 1 := fun u => funext fun r => by
    by_cases hr : r < N
    · simp [extendZero, hr, A]
    · simp [extendZero, hr, hzero _ r (not_lt.1 hr)]
  obtain ⟨τ, hI, hG⟩ := CobordismSingularities.exists_strSimplex_push A P hPA
    (StrSimplex.graphSurface cutIntervals tiltTimes isCutGraph_cut p e)
  have hmem : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0, z ∈ τ.graphInf ↔
      ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
        (tiltTimes w, s) ∈ boxFamily cutIntervals ∧ z = roundPoint E v ![1, 0] p e s w a := by
    have he : ∀ a : Fin 2 → ℝ, e.toBasis.equivFun.symm a = a 0 • e 0 + a 1 • e 1 := fun a => by
      simp [← e.sum_repr_symm, Fin.sum_univ_two]
    intro z
    rw [hG]
    constructor
    · rintro ⟨⟨⟨⟨w, t, s⟩, u⟩, ⟨ht, hb⟩, hu⟩, rfl⟩
      obtain rfl : t = tiltTimes w := ht
      refine ⟨s, w, u.1, hb, ?_⟩
      have hu2 : u.2 = fderiv ℝ tiltTimes w u.1 :=
        (isCutGraph_cut.mem_verticalSpace ⟨rfl, hb⟩ u).1 hu
      rw [fderiv_tiltTimes] at hu2
      exact Prod.ext (Prod.ext (Prod.ext (hA w) (Prod.ext (by simp [roundPoint, tiltTimes]) rfl))
        (Prod.ext (hA u.1) (hu2.trans (by simp [roundPoint]))))
        (congrArg (TotalSpace.mk' _ p) (he u.1))
    · rintro ⟨s, w, a, hb, rfl⟩
      refine ⟨⟨((w, tiltTimes w, s), (a, fderiv ℝ tiltTimes w a)), ⟨rfl, hb⟩,
        (isCutGraph_cut.mem_verticalSpace ⟨rfl, hb⟩ _).2 rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext (hA w) (Prod.ext (by simp [roundPoint, tiltTimes]) rfl))
        (Prod.ext (hA a) ((fderiv_tiltTimes w a).trans (by simp [roundPoint]))))
        (congrArg (TotalSpace.mk' _ p) (he a))
  let T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌ :=
    ⟨⟨(cutIntervals, fun _ : Fin 1 => τ.graphInf), ⟨N, fun _ => ⟨τ, hI, rfl⟩⟩,
      Subsingleton.pairwise⟩, isNoncompactTuple_of_eq_zero rfl _⟩
  have htime : ∀ (w : Fin 2 → ℝ) (s : ExtSimplex 0) (a : Fin 2 → ℝ),
      (roundPoint E v ![1, 0] p e s w a).1.1.2.1 = tiltTimes w := fun w s a => by
    simp [roundPoint, tiltTimes]
  refine ⟨k, T, ⟨?_, ?_⟩, ?_⟩
  · have hface : (discFace E 0).app ⟨(1, none), Or.inl rfl⟩ = (roundDiscs E).ι ≫
        (Functor.uncurry.obj (ncPart E)).map
          (topHom ((some 0 : Ends), (⟨(1, none), Or.inl rfl⟩ : UnitalArrowShape))) := by
      show (_ ≫ _) ≫ (Functor.uncurry.obj (ncPart E)).map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [hface]
    refine Subtype.ext (Subtype.ext (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      (funext fun (β : Fin 1) => Set.ext fun z => ?_)))
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · revert j
        exact Fin.forall_fin_two.2 ⟨(k.2.1 0 0 s).1.symm, (k.2.1 0 1 s).1.symm⟩
      · revert j
        exact Fin.forall_fin_two.2 ⟨(k.2.1 0 0 s).2.symm, (k.2.1 0 1 s).2.symm⟩
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (k.2.1 1 0 s).1.symm
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (k.2.1 1 0 s).2.symm
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    constructor
    · rintro ⟨hz, hbox⟩
      obtain ⟨s, w, a, hb, rfl⟩ := (hmem z).1 hz
      refine ⟨Set.mem_iUnion.2 ⟨(0 : Fin 1), Set.mem_iUnion.2 ⟨rfl,
        (hk _).2 ⟨s, w, a, ?_, rfl⟩⟩⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · have h : -4 < -(w 0 ^ 2 + w 1 ^ 2) := (hb 1).1
        linarith
      · exact ⟨(k.2.1 0 0 _).1.trans_lt (hbox 0).1,
          lt_of_lt_of_eq (b := (4 : ℝ)) (hbox 0).2 (k.2.1 0 1 _).2.symm⟩
      · exact ⟨(k.2.1 1 0 _).1.trans_lt (hbox 1).1,
          lt_of_lt_of_eq (b := (-2 : ℝ)) (hbox 1).2 (k.2.1 1 0 _).2.symm⟩
    · rintro ⟨hz, hbox⟩
      obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨s, w, a, -, rfl⟩ := (hk z).1 hz
      have hb₀ : (-4 : ℝ) < (roundPoint E v ![1, 0] p e s w a).1.1.2.1 0 ∧
          (roundPoint E v ![1, 0] p e s w a).1.1.2.1 0 < (4 : ℝ) :=
        ⟨(k.2.1 0 0 s).1.symm.trans_lt (hbox 0).1, (hbox 0).2.trans_eq (k.2.1 0 1 s).2⟩
      have hb₁ : (-4 : ℝ) < (roundPoint E v ![1, 0] p e s w a).1.1.2.1 1 ∧
          (roundPoint E v ![1, 0] p e s w a).1.1.2.1 1 < (-2 : ℝ) :=
        ⟨(k.2.1 1 0 s).1.symm.trans_lt (hbox 1).1, (hbox 1).2.trans_eq (k.2.1 1 0 s).2⟩
      exact ⟨(hmem _).2 ⟨s, w, a, (htime w s a) ▸ Fin.forall_fin_two.2 ⟨hb₀, hb₁⟩, rfl⟩,
        Fin.forall_fin_two.2 ⟨hb₀, hb₁⟩⟩
  · rintro _ ⟨g, ⟨hg, hbox⟩, rfl⟩
    refine ⟨fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨(hbox 0).1, ?_⟩, hbox 1⟩⟩, rfl⟩,
      fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨?_, (hbox 0).2⟩, hbox 1⟩⟩, rfl⟩⟩
    · show g.1.1.2.1 0 < (1 : ℝ)
      linarith
    · show (-1 : ℝ) < g.1.1.2.1 0
      linarith
  · rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
    obtain ⟨s, w, a, -, rfl⟩ := (hmem g).1 hg
    refine ⟨?_, w, rfl⟩
    refine Eq.trans ?_ ((hsum w 0).symm.trans (Finset.sum_congr rfl fun r _ => ?_))
    · simp [roundPoint]
    · simp [roundPoint]

end CobordismProgram
