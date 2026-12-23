/-
Shapes of a complete structure with a flat tetrahedron.
-/
import Canon.KnotResurgence.GeometricShape.Witnesses.IdealLifts
import Canon.Lemmas.FurtherTheory.ThreeDIndex.OctahedralFlat

/-!
# Shapes with a flat tetrahedron

The manifold of two regular ideal octahedra has a triangulation by eight tetrahedra, four around a
diagonal of each octahedron.  A 2–3 move on two neighbours among them puts a flat tetrahedron on a
square through two diagonals.  The nine shapes of the new triangulation are still those of the
complete hyperbolic structure, and the shape of the flat tetrahedron is real.

## Main results

* `TuraevViro.GluedTetrahedra.FlatTetrahedron.exists_holonomy_im_eq_zero`.
-/

noncomputable section

open Function Hyperbolic SpineCalculus TuraevViro.IdealDeveloping
open FurtherTheory FurtherTheory.OctahedralFlat FurtherTheory.OctahedralKnot
open FurtherProofs.StokesIntegrality
open TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid (IsOldPoint isOldPoint_unbend unbend)
open UpperHalfSpace (minkowskiPairing)
open scoped Manifold OnePoint MatrixGroups

namespace TuraevViro.GluedTetrahedra.FlatTetrahedron

/-! ### The cusp tori after a 2–3 move -/

/-- A 2–3 move keeps the cusp tori. -/
theorem iUnion_cuspTorus_subdivide {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (B : SpineCalculus.Bipyramid T) (hI : ∀ t a, T.ideal t a) :
    ⋃ h, (B.subdivide hI).cuspTorus h = ⋃ h, T.cuspTorus h := by
  set m := B.patternMove hI
  ext p
  obtain ⟨⟨t, x⟩, hx⟩ := Quot.exists_rep ((B.subdivide hI).homeo.symm p)
  obtain rfl : p = (B.subdivide hI).homeo (Quot.mk _ ⟨t, x⟩) := by
    rw [hx, Homeomorph.apply_symm_apply]
  rw [mk_mem_iUnion_cuspTorus_iff fun _ _ => trivial]
  set y : IdealPiece := ⟨x.1, x.2.1, fun a _ => x.2.2 a trivial⟩
  rw [show (B.subdivide hI).homeo (Quot.mk _ ⟨t, x⟩) = T.homeo (TwoThree.back m t y) from rfl]
  rcases t with s | k
  · rw [show TwoThree.back m (.inl s) y = _ from TwoThree.back_keep m s y]
    exact (mk_mem_iUnion_cuspTorus_iff hI s.1 ⟨y.1, y.2.1, fun a _ => y.2.2 a trivial⟩).symm
  have hy := TwoThree.isNewPoint_newWeight m k y
  set u : {v // IsOldPoint v} := ⟨unbend (TwoThree.newWeight m k y), isOldPoint_unbend hy⟩
  obtain ⟨j, hj⟩ := TwoThree.exists_missedOld u
  rw [show TwoThree.back m (.inr k) y = gluedPoint T (m.oldTet j) (TwoThree.oldPiece m j u hj) from
    (TwoThree.back_newTet m k y).trans (TwoThree.landOld_eq m u j hj)]
  refine Iff.trans ⟨?_, ?_⟩ (mk_mem_iUnion_cuspTorus_iff hI (m.oldTet j)
    ⟨(TwoThree.oldPiece m j u hj).1, (TwoThree.oldPiece m j u hj).2.1,
      fun a _ => (TwoThree.oldPiece m j u hj).2.2 a trivial⟩).symm
  · rintro ⟨a, ha⟩
    have hi : u.1 (m.newLabel k a) = 2 / 3 :=
      unbend_eq_two_thirds hy ((TwoThree.newWeight_newLabel m k y a).trans ha)
    obtain h | ⟨b, hb⟩ := TwoThree.eq_missedOld_or_exists_oldLabel m j (m.newLabel k a)
    · rw [h, hj] at hi
      norm_num at hi
    · exact ⟨b, (congrArg u.1 hb).symm.trans hi⟩
  · rintro ⟨a, ha⟩
    by_contra! hne
    refine (unbend_lt_two_thirds hy (fun i => ?_) (m.oldLabel j a)).ne ha
    obtain rfl | ⟨b, rfl⟩ := TwoThree.eq_missedNew_or_exists_newLabel m k i
    · rw [TwoThree.newWeight_missed]
      norm_num
    · rw [TwoThree.newWeight_newLabel]
      exact (x.2.2 b trivial).lt_of_ne (hne b)

/-! ### The corners of the octahedra -/

/-- The shape of four null vectors of the future has the sign opposite to their determinant. -/
theorem exists_im_shapeParameter_eq {v : Fin 4 → Fin 4 → ℝ}
    (h : ∀ a, minkowskiPairing (v a) (v a) = 0) (h0 : ∀ a, 0 < v a 0)
    (hi : Injective fun a => idealPoint (v a)) :
    ∃ c : ℝ, 0 < c ∧ (shapeParameter fun a => idealPoint (v a)).im = -(c * (Matrix.of v).det) := by
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one (fun a => idealPoint (v a)) (hi.ne (by decide))
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  set z := shapeParameter fun a => idealPoint (v a)
  choose κ hκ e using fun a => exists_eq_smul_nullVector (h a) (h0 a)
  choose μ hμ e' using fun a => exists_smul_nullVector g (idealPoint (v a))
  have hv : ∀ a, moebiusLinear g (v a) = (κ a * μ a) • nullVector (idealVertices z a) := fun a => by
    conv_lhs => rw [e a]
    rw [map_smul, e', smul_smul]
    exact congrArg (_ • nullVector ·) (congrFun hg a)
  have hdet : (Matrix.of fun a => moebiusLinear g (v a)).det = (∏ a, κ a * μ a) * (-z.im / 2) := by
    have e : (Matrix.of fun a => moebiusLinear g (v a)) = Matrix.diagonal (fun a => κ a * μ a) *
        Matrix.of fun a => nullVector (idealVertices z a) := by
      ext a i
      simp [hv, Matrix.diagonal_mul]
    rw [e, Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, idealVertices, nullVector_infty,
      nullVector_coe, Fin.succAbove]
    ring
  have hP : 0 < ∏ a, κ a * μ a := Finset.prod_pos fun a _ => mul_pos (hκ a) (hμ a)
  rw [det_of_map, det_moebiusLinear, one_mul] at hdet
  refine ⟨2 / ∏ a, κ a * μ a, by positivity, ?_⟩
  rw [show (Matrix.of v).det = _ from hdet]
  field_simp

variable {F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2}
  {G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {S₀ : CompleteStructure (InteriorSpace triangulation)} (hO : IsOctahedralPlacement F G S₀)

include hO

/-- The corners of an octahedron are different points at infinity. -/
theorem injective_idealPoint_corner (l : Bool) :
    Injective fun n => idealPoint (corner F G 1 l n) := fun _ _ h =>
  hO.injective_corner 1 l (hO.corner_eq_of_idealPoint_eq S₀.Γ.one_mem S₀.Γ.one_mem h)

/-- The shape of four corners of an octahedron has the sign of their integral determinant. -/
theorem exists_im_shapeParameter_corner (l : Bool) {n : Fin 4 → Fin 6} (hn : Injective n) :
    ∃ c : ℝ, 0 < c ∧ (shapeParameter fun a => idealPoint (corner F G 1 l (n a))).im =
      c * (Matrix.of fun a => intVertex (n a)).det := by
  set L := linearOf 1 ∘ₗ frame F G (l, 0)
  have hL : LinearMap.det L < 0 := by
    have h := hO.det_pos 1 S₀.Γ.one_mem (l, 0)
    rw [show (fun a => placed F G 1 (l, 0) a) =
      fun a => L (axisVector (label (l, 0) a)) from funext fun a => by
        rw [LinearMap.comp_apply, frame_axisVector, placed], det_of_map, det_axis_label] at h
    linarith
  have hp := hO.corner_null S₀.Γ.one_mem l
  obtain ⟨c, hc, h⟩ := exists_im_shapeParameter_eq (fun a => (hp (n a)).1) (fun a => (hp (n a)).2)
    ((injective_idealPoint_corner hO l).comp hn)
  refine ⟨c * -LinearMap.det L, mul_pos hc (neg_pos.2 hL), h.trans ?_⟩
  rw [show (fun a => corner F G 1 l (n a)) = fun a => L (axisVector (n a)) from rfl, det_of_map,
    show (Matrix.of fun a => axisVector (n a)).det = (Matrix.of fun a => intVertex (n a)).det from
      (Int.cast_det _).symm]
  ring

/-- Elements of the group that fix a corner of an octahedron are parabolic or trivial. -/
theorem trace_sq_eq_four {A : SL(2, ℂ)} (hA : moebius A ∈ S₀.Γ) {l : Bool} {n : Fin 6}
    (h : moebiusAtInfinity A (idealPoint (corner F G 1 l n)) = idealPoint (corner F G 1 l n)) :
    (A 0 0 + A 1 1) ^ 2 = 4 := by
  obtain ⟨hv, hv0⟩ := hO.corner_null S₀.Γ.one_mem l n
  obtain ⟨κ, hκ, e⟩ := exists_eq_smul_nullVector hv hv0
  have hc : corner F G (moebius A) l n = moebiusLinear A (corner F G 1 l n) := by
    rw [corner, corner, linearOf_moebius, linearOf_one, LinearMap.id_apply]
  set p := idealPoint (corner F G 1 l n)
  obtain ⟨μ, hμ, e'⟩ := exists_smul_nullVector A p
  have hAv : moebiusLinear A (corner F G 1 l n) = corner F G 1 l n := by
    rw [← hc]
    refine hO.corner_eq_of_idealPoint_eq hA S₀.Γ.one_mem
      (idealPoint_eq_of_smul (p := p) (mul_pos hκ hμ) ?_)
    rw [hc, e, map_smul, e', smul_smul, h]
  have hAp : moebiusLinear A (nullVector p) = nullVector p := by
    rw [e, map_smul] at hAv
    exact smul_right_injective _ hκ.ne' hAv
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq p
  obtain ⟨ν, hν, hgν⟩ := exists_smul_nullVector g ∞
  rw [hg] at hgν
  have hm : moebius (g⁻¹ * A * g) = (moebius g)⁻¹ * moebius A * moebius g := by
    rw [map_mul, map_mul, map_inv]
  obtain ⟨h10, h00⟩ := eq_one_of_fix_infty (C := g⁻¹ * A * g) (by
    rw [← linearOf_moebius, hm, linearOf_mul, linearOf_mul, LinearMap.comp_apply,
      LinearMap.comp_apply, linearOf_moebius, linearOf_moebius, hgν, map_smul, hAp, ← hgν,
      ← linearOf_moebius, ← LinearMap.comp_apply, ← linearOf_mul, inv_mul_cancel, linearOf_one,
      LinearMap.id_apply]) fun x hx => by
    rw [hm] at hx ⊢
    have := congrArg (moebius g) hx
    rw [S₀.free _ hA (moebius g x) (by simpa [IsometryEquiv.mul_apply] using this), mul_one,
      inv_mul_cancel]
  have hdet := (g⁻¹ * A * g).det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  rw [← trace_conj g A, h00]
  rw [h00] at hdet
  linear_combination 4 * hdet

omit hO in
/-- The determinants of the three new tetrahedra: the second one is flat. -/
theorem det_newName : ∀ k : Fin 3,
    (Matrix.of fun a => intVertex (axialCorner (Bipyramid.newName k a))).det = ![-2, 0, -2] k := by
  decide +kernel

omit hO in
/-- The new tetrahedra have different corners. -/
theorem injective_newName : ∀ k : Fin 3,
    Injective fun a => axialCorner (Bipyramid.newName k a) := by
  decide +kernel

omit hO in
/-- The old tetrahedra are positive and have different corners. -/
theorem det_label : ∀ t : Bool × Fin 4, (Matrix.of fun a => intVertex (label t a)).det = -2 ∧
    Injective (label t) := by
  decide +kernel

variable [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)]
  {S : CompleteStructure ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))}
  (hproj : ∀ p, (S.proj p : GluedSpace pairing glueMap fun _ _ => True) = (S₀.proj p).1)
  (hΓ : S.Γ = S₀.Γ)

include hproj hΓ

/-- After the move every tetrahedron has a lift with ideal vertices at corners of an octahedron, and
only the second new one is flat. -/
theorem exists_lift_corner (t : (axialBipyramid.subdivide isOrientedIdeal.1).Tet) :
    ∃ (L : (axialBipyramid.subdivide isOrientedIdeal.1).Lift S) (l : Bool) (n : Fin 4 → Fin 6),
      L.tet = t ∧ L.HasIdealVertices (fun a => idealPoint (corner F G 1 l (n a))) ∧ Injective n ∧
        (Matrix.of fun a => intVertex (n a)).det ≤ 0 ∧
        ((Matrix.of fun a => intVertex (n a)).det = 0 ↔ t = .inr 1) := by
  choose deck hdeck using fun L : triangulation.Lift S =>
    (existsUnique_deckMap (F := F) hO.isPlacement hproj L).exists
  rcases t with t | k
  · obtain ⟨L, ht, hL⟩ := exists_octLift hO hproj hΓ hdeck S₀.Γ.one_mem t.1.1 t.1.2
    refine ⟨⟨.inl t, L.map, fun x => ?_⟩, t.1.1, label t.1, rfl, fun a y hy hya => ?_,
      (det_label t.1).2, (det_label t.1).1.trans_le (by norm_num), by simp [(det_label t.1).1]⟩
    · rw [L.proj_map]
      refine Eq.trans ?_ (congrArg triangulation.homeo
        (TwoThree.back_keep (axialBipyramid.patternMove isOrientedIdeal.1) t (closedPoint x))).symm
      exact congrArg triangulation.homeo (congrArg (Quot.mk _) (Sigma.subtype_ext ht rfl))
    · show Filter.Tendsto L.map _
        (idealNhds (idealPoint (corner F G 1 t.1.1 (label (t.1.1, t.1.2) a))))
      rw [← hL]
      exact hasIdealVertices_of_deckMap (hdeck L) a y hy hya
  obtain ⟨LA, hA, hAv⟩ := exists_octLift hO hproj hΓ hdeck S₀.Γ.one_mem false 0
  obtain ⟨LB, hB, hBv⟩ := exists_octLift hO hproj hΓ hdeck S₀.Γ.one_mem false 1
  let P : Fin 2 → triangulation.Lift S := ![LA, LB]
  have hP : ∀ j, (P j).tet = axialBipyramid.tet j := Fin.forall_fin_two.2 ⟨hA, hB⟩
  have hPv : ∀ j a, placed F G (deck (P j)) (P j).tet a =
      corner F G 1 false (label (axialBipyramid.tet j) a) := Fin.forall_fin_two.2 ⟨hAv, hBv⟩
  have hglue : (P 0).IsGlued (axialBipyramid.vertex 0 0) (P 1) := by
    rcases eq_or_isGlued isOrientedIdeal.1 (hdeck (P 0)) (hdeck (P 1))
      (b := axialBipyramid.vertex 0 0) (σ := Equiv.swap 1 2)
      (fun a ha => (hPv 1 _).trans ((congrArg _ (label_swap a ha)).trans (hPv 0 a).symm)) with e | h
    · have := (hP 0).symm.trans ((congrArg GluedTetrahedra.Lift.tet e).trans (hP 1))
      exact absurd (axialBipyramid.tet_injective this) (by decide)
    · exact h.1
  obtain ⟨C, hC, hCv, -⟩ := exists_newLift (hI := isOrientedIdeal.1) axialBipyramid P hP hglue
    (w := fun i => idealPoint (corner F G 1 false (axialCorner i))) (fun j => by
      convert hasIdealVertices_of_deckMap (hdeck (P j)) using 1
      funext a
      rw [axialCorner_label]
      exact congrArg _ (hPv j a).symm) k
  refine ⟨C, false, _, hC, hCv, injective_newName k, ?_, Iff.trans ?_
    Sum.inr_injective.eq_iff.symm⟩ <;> rw [det_newName] <;> fin_cases k <;> simp

omit [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)]
  hO hproj hΓ in
/-- **Shapes of a complete structure with a flat tetrahedron**: nine tetrahedra in the manifold of
two regular ideal octahedra have shapes that solve all equations and develop with the holonomy of
the structure.  All have the same orientation but one, which is flat. -/
theorem exists_holonomy_im_eq_zero :
    ∃ (z : (axialBipyramid.subdivide isOrientedIdeal.1).Tet → ℂ)
      (S : CompleteStructure (InteriorSpace (axialBipyramid.subdivide isOrientedIdeal.1)))
      (x₀ : InteriorSpace (axialBipyramid.subdivide isOrientedIdeal.1))
      (ρ : FundamentalGroup (GluedSpace pairing glueMap fun _ _ => True) x₀ →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (axialBipyramid.subdivide isOrientedIdeal.1).IsCompleteShape z ∧ S.volume < ⊤ ∧
        S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        (axialBipyramid.subdivide isOrientedIdeal.1).HasDevelopingHolonomy z ρ ∧
        ∀ t, (z t).im ≤ 0 ∧ ((z t).im = 0 ↔ t = .inr 1) := by
  obtain ⟨F, S₀, G, hvol, hD, hp⟩ := exists_development
  obtain ⟨_, hint⟩ := exists_chartedSpace isOrientedIdeal.1 hD isOrientedIdeal
    (triangulation.cuspAt (false, 0) 0)
  obtain ⟨S', hΓ, hvol', hproj⟩ := exists_conjugate_structure S₀ reflection
  have hO := isOctahedralPlacement_reflected hD hp hΓ hproj
  choose L l n hL hv hn hneg hflat using
    exists_lift_corner hO (S := S'.transport (Homeomorph.setCongr hint)) (fun _ => rfl) rfl
  let S := S'.transport (Homeomorph.setCongr (congrArg compl
    (iUnion_cuspTorus_subdivide axialBipyramid isOrientedIdeal.1)))
  obtain ⟨hz, x₀, ρ, hρ, hdev⟩ := IdealLifts.exists_holonomy_of_tendsto (S := S)
    (hI := fun _ _ => trivial) (str := fun t => (L t).map)
    (axialBipyramid.isOrientedIdeal_subdivide isOrientedIdeal) hO.group_le
    (fun t => (L t).map.continuous)
    (fun t x => Subtype.ext (((L t).proj_map x).trans (congrArg _ (congrArg (Quot.mk _)
      (Sigma.subtype_ext (hL t) rfl)))))
    hv (fun t => (injective_idealPoint_corner hO (l t)).comp (hn t))
    fun A hA t a h => trace_sq_eq_four hO hA h
  refine ⟨_, S, x₀, ρ, hz, lt_of_eq_of_lt hvol' hvol, hρ, hdev, fun t => ?_⟩
  obtain ⟨c, hc, e⟩ := exists_im_shapeParameter_corner hO (l t) (hn t)
  rw [e, ← hflat t]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hc.le (Int.cast_nonpos.2 (hneg t)), by simp [hc.ne']⟩

end TuraevViro.GluedTetrahedra.FlatTetrahedron

end
