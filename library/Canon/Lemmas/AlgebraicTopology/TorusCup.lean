import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product

/-!
# A cup product on the torus that is not a coboundary

On the torus `T = ℝ/ℤ × ℝ/ℤ` the two projections to the circle give two homomorphisms from the
fundamental group to `ℤ`, the winding numbers in the two directions, and hence two singular
`1`-cocycles `a` and `b` with integer values.  The square `[0, 1] × [0, 1]`, cut along its
diagonal into two triangles and read in the torus, is a `2`-cycle, and the cup product `a ⌣ b`
takes the values `1` and `0` on the two triangles.  So no non-zero multiple of `a ⌣ b` is a
coboundary: the class of `a ⌣ b` in `H²(T; ℤ)` has infinite order.
-/

namespace AlgebraicTopology.TorusCup

open CategoryTheory Simplicial Opposite SingularSimplex SingularCochain

/-- The torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus : Type := UnitAddCircle × UnitAddCircle

/-- The base point of the torus. -/
def base : Torus := (0, 0)

/-- The covering map of the torus by the plane. -/
def cover : C(ℝ × ℝ, Torus) where
  toFun x := ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (AddCircle.continuous_mk' 1).comp continuous_fst
    · exact (AddCircle.continuous_mk' 1).comp continuous_snd

theorem cover_apply (u v : ℝ) : cover (u, v) = ((u : UnitAddCircle), (v : UnitAddCircle)) := rfl

/-- The winding number of a loop of the torus in the first direction, as a homomorphism on the
fundamental group. -/
noncomputable def windOne : Additive (FundamentalGroup Torus base) →+ ℤ :=
  MonoidHom.toAdditiveLeft
    ((AddCircle.fundamentalGroupEquiv 1 (0 : UnitAddCircle)).toMonoidHom.comp
      ((MonoidHom.fst _ _).comp
        (FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle)).toMonoidHom))

/-- The winding number of a loop of the torus in the second direction, as a homomorphism on the
fundamental group. -/
noncomputable def windTwo : Additive (FundamentalGroup Torus base) →+ ℤ :=
  MonoidHom.toAdditiveLeft
    ((AddCircle.fundamentalGroupEquiv 1 (0 : UnitAddCircle)).toMonoidHom.comp
      ((MonoidHom.snd _ _).comp
        (FundamentalGroup.prodMulEquiv (0 : UnitAddCircle) (0 : UnitAddCircle)).toMonoidHom))

/-- The loop of the torus read off a segment of the plane joining two points with integer
coordinates. -/
noncomputable def segLoop (P Q : ℝ × ℝ) (hP : cover P = base) (hQ : cover Q = base) :
    Path base base where
  toFun t := cover ((1 - (t : ℝ)) • P + (t : ℝ) • Q)
  continuous_toFun := cover.continuous.comp (by fun_prop)
  source' := by simp [hP]
  target' := by simp [hQ]

/-- The first winding number of the loop of a segment is the difference of the first
coordinates of its end points. -/
theorem windOne_segLoop (P Q : ℝ × ℝ) (hP : cover P = base) (hQ : cover Q = base) (k : ℤ)
    (hk : Q.1 = P.1 + k) :
    windOne (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (segLoop P Q hP hQ)))) = k := by
  have h := (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1
    ((segLoop P Q hP hQ).map continuous_fst)
    ⟨fun t => (1 - (t : ℝ)) * P.1 + (t : ℝ) * Q.1, by fun_prop⟩ (fun t => by
      simp [segLoop, cover]) k).2 (by simp [hk])
  exact congrArg Multiplicative.toAdd h

/-- The second winding number of the loop of a segment is the difference of the second
coordinates of its end points. -/
theorem windTwo_segLoop (P Q : ℝ × ℝ) (hP : cover P = base) (hQ : cover Q = base) (k : ℤ)
    (hk : Q.2 = P.2 + k) :
    windTwo (Additive.ofMul
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (segLoop P Q hP hQ)))) = k := by
  have h := (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1
    ((segLoop P Q hP hQ).map continuous_snd)
    ⟨fun t => (1 - (t : ℝ)) * P.2 + (t : ℝ) * Q.2, by fun_prop⟩ (fun t => by
      simp [segLoop, cover]) k).2 (by simp [hk])
  exact congrArg Multiplicative.toAdd h

/-- The torus is path-connected. -/
theorem pathConnectedSpace_torus : PathConnectedSpace Torus := inferInstance

/-- The singular `1`-cochain of the torus given by the winding number in the first direction. -/
noncomputable def windCochainOne : (TopCat.toSSet.obj (TopCat.of Torus)) _⦋1⦌ → ℤ :=
  homCochain base windOne

/-- The singular `1`-cochain of the torus given by the winding number in the second direction. -/
noncomputable def windCochainTwo : (TopCat.toSSet.obj (TopCat.of Torus)) _⦋1⦌ → ℤ :=
  homCochain base windTwo

/-- A cochain whose alternating sum over the faces of every `2`-simplex vanishes is a singular
cocycle. -/
theorem mem_singularCocycles_of_mem_oneCocycles {X : Type} [TopologicalSpace X]
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → ℤ} (h : φ ∈ oneCocycles X ℤ) :
    φ ∈ singularCocyclesB ℤ X ℤ 1 := by
  rw [mem_singularCocycles]
  funext σ
  rw [singularCoboundary_apply, Fin.sum_univ_three]
  have h' := mem_oneCocycles.1 h σ
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow, Pi.zero_apply]
  linarith

theorem windCochainOne_mem : windCochainOne ∈ singularCocyclesB ℤ Torus ℤ 1 :=
  mem_singularCocycles_of_mem_oneCocycles (homCochain_mem_oneCocycles base windOne)

theorem windCochainTwo_mem : windCochainTwo ∈ singularCocyclesB ℤ Torus ℤ 1 :=
  mem_singularCocycles_of_mem_oneCocycles (homCochain_mem_oneCocycles base windTwo)

/-- The segment of the plane between two points with integer coordinates, read in the torus, is
the simplex of the loop of the segment. -/
theorem seg_cover_eq (P Q : ℝ × ℝ) (hP : cover P = base) (hQ : cover Q = base) :
    seg cover P Q = ofPath (segLoop P Q hP hQ) :=
  seg_eq_ofPath cover P Q (segLoop P Q hP hQ) fun _ => rfl

/-- The first winding cochain on a segment between points with integer coordinates is the
difference of their first coordinates. -/
theorem windCochainOne_seg (P Q : ℝ × ℝ) (hP : cover P = base) (hQ : cover Q = base) (k : ℤ)
    (hk : Q.1 = P.1 + k) : windCochainOne (seg cover P Q) = k := by
  rw [seg_cover_eq P Q hP hQ, windCochainOne, homCochain_ofPath, conjValue_loop,
    windOne_segLoop P Q hP hQ k hk]

/-- The second winding cochain on a segment between points with integer coordinates is the
difference of their second coordinates. -/
theorem windCochainTwo_seg (P Q : ℝ × ℝ) (hP : cover P = base) (hQ : cover Q = base) (k : ℤ)
    (hk : Q.2 = P.2 + k) : windCochainTwo (seg cover P Q) = k := by
  rw [seg_cover_eq P Q hP hQ, windCochainTwo, homCochain_ofPath, conjValue_loop,
    windTwo_segLoop P Q hP hQ k hk]

/-- Two segments of the plane that differ by a translation by a vector with integer coordinates
give the same singular simplex of the torus. -/
theorem seg_cover_translate (P Q v : ℝ × ℝ) (hv : cover v = base) :
    seg cover (P + v) (Q + v) = seg cover P Q := by
  refine ext_toMap fun s => ?_
  rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
  change cover (affine ![P + v, Q + v] s) = cover (affine ![P, Q] s)
  rw [affine_pair, affine_pair]
  have hv1 : ((v.1 : ℝ) : UnitAddCircle) = 0 := congrArg Prod.fst hv
  have hv2 : ((v.2 : ℝ) : UnitAddCircle) = 0 := congrArg Prod.snd hv
  have e : (1 - s 1) • (P + v) + s 1 • (Q + v) = ((1 - s 1) • P + s 1 • Q) + v := by
    rw [smul_add, smul_add]
    have : (1 - s 1) • v + s 1 • v = v := by rw [← add_smul]; simp
    calc (1 - s 1) • P + (1 - s 1) • v + (s 1 • Q + s 1 • v)
        = ((1 - s 1) • P + s 1 • Q) + ((1 - s 1) • v + s 1 • v) := by abel
      _ = _ := by rw [this]
  rw [e]
  refine Prod.ext ?_ ?_
  · change (((((1 - s 1) • P + s 1 • Q) + v).1 : ℝ) : UnitAddCircle) = _
    rw [Prod.fst_add, AddCircle.coe_add, hv1, add_zero]
    rfl
  · change (((((1 - s 1) • P + s 1 • Q) + v).2 : ℝ) : UnitAddCircle) = _
    rw [Prod.snd_add, AddCircle.coe_add, hv2, add_zero]
    rfl

/-- Two points of the plane that differ by a vector with integer coordinates give the same
singular `0`-simplex of the torus. -/
theorem point_cover_translate (P v : ℝ × ℝ) (hv : cover v = base) :
    point cover (P + v) = point cover P := by
  refine ext_toMap fun s => ?_
  rw [point, affineSimplex, toMap_ofMap, point, affineSimplex, toMap_ofMap]
  change cover (affine ![P + v] s) = cover (affine ![P] s)
  have h1 : affine ![P + v] s = affine ![P] s + v := by
    simp [affine_apply, smul_add]
  rw [h1]
  have hv1 : ((v.1 : ℝ) : UnitAddCircle) = 0 := congrArg Prod.fst hv
  have hv2 : ((v.2 : ℝ) : UnitAddCircle) = 0 := congrArg Prod.snd hv
  refine Prod.ext ?_ ?_
  · change ((((affine ![P] s) + v).1 : ℝ) : UnitAddCircle) = _
    rw [Prod.fst_add, AddCircle.coe_add, hv1, add_zero]
    rfl
  · change ((((affine ![P] s) + v).2 : ℝ) : UnitAddCircle) = _
    rw [Prod.snd_add, AddCircle.coe_add, hv2, add_zero]
    rfl

theorem cover_zero : cover (0, 0) = base := by
  simp [cover, base]

theorem cover_one_zero : cover (1, 0) = base := by
  refine Prod.ext ?_ ?_
  · exact AddCircle.coe_period 1
  · exact QuotientAddGroup.mk_zero _

theorem cover_zero_one : cover (0, 1) = base := by
  refine Prod.ext ?_ ?_
  · exact QuotientAddGroup.mk_zero _
  · exact AddCircle.coe_period 1

theorem cover_one_one : cover (1, 1) = base := by
  refine Prod.ext ?_ ?_
  · exact AddCircle.coe_period 1
  · exact AddCircle.coe_period 1

/-- On a `2`-simplex the product of two `1`-cochains is the first on the face opposite to the
last vertex times the second on the face opposite to the first vertex. -/
theorem cochainCup_one_one_apply {S : SSet} {R A B C : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (m : A →ₗ[R] B →ₗ[R] C) (φ : S _⦋1⦌ → A) (ψ : S _⦋1⦌ → B) (s : S _⦋1 + 1⦌) :
    cochainCup m 1 1 φ ψ s = m (φ (S.δ 2 s)) (ψ (S.δ 0 s)) := by
  have h1 : frontFace 1 (1 + 1) = SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  have h2 : backFace 1 (1 + 1) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  show m (φ (S.map (frontFace 1 (1 + 1)).op s)) (ψ (S.map (backFace 1 (1 + 1)).op s)) = _
  rw [h1, h2]
  rfl

/-- The product of the two winding cochains takes the value `1` on the lower triangle of the
unit square, with vertices `(0, 0)`, `(1, 0)`, `(1, 1)`. -/
theorem cup_lowerTriangle :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainOne windCochainTwo
      (tri cover (0, 0) (1, 0) (1, 1)) = 1 := by
  rw [cochainCup_one_one_apply, δ_two_tri, δ_zero_tri,
    windCochainOne_seg (0, 0) (1, 0) cover_zero cover_one_zero 1 (by simp),
    windCochainTwo_seg (1, 0) (1, 1) cover_one_zero cover_one_one 1 (by simp)]
  simp

/-- The product of the two winding cochains vanishes on the upper triangle of the unit square,
with vertices `(0, 0)`, `(0, 1)`, `(1, 1)`. -/
theorem cup_upperTriangle :
    cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainOne windCochainTwo
      (tri cover (0, 0) (0, 1) (1, 1)) = 0 := by
  rw [cochainCup_one_one_apply, δ_two_tri, δ_zero_tri,
    windCochainOne_seg (0, 0) (0, 1) cover_zero cover_zero_one 0 (by simp),
    windCochainTwo_seg (0, 1) (1, 1) cover_zero_one cover_one_one 0 (by simp)]
  simp

/-- Every coboundary takes the same value on the two triangles of the unit square: read in the
torus they have the same three edges. -/
theorem singularCoboundary_lowerTriangle_eq (η : (TopCat.toSSet.obj (TopCat.of Torus)) _⦋1⦌ → ℤ) :
    singularCoboundary ℤ Torus ℤ 1 η (tri cover (0, 0) (1, 0) (1, 1)) =
      singularCoboundary ℤ Torus ℤ 1 η (tri cover (0, 0) (0, 1) (1, 1)) := by
  have e1 : seg cover ((1 : ℝ), (0 : ℝ)) (1, 1) = seg cover (0, 0) (0, 1) := by
    have h := seg_cover_translate (0, 0) (0, 1) (1, 0) cover_one_zero
    simpa using h
  have e2 : seg cover ((0 : ℝ), (1 : ℝ)) (1, 1) = seg cover (0, 0) (1, 0) := by
    have h := seg_cover_translate (0, 0) (1, 0) (0, 1) cover_zero_one
    simpa using h
  rw [singularCoboundary_apply, singularCoboundary_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    δ_zero_tri, δ_one_tri, δ_two_tri, δ_zero_tri, δ_one_tri, δ_two_tri, e1, e2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow]
  abel

/-- No non-zero multiple of the product of the two winding cocycles of the torus is a
coboundary: the cup product of the two classes has infinite order in `H²(T; ℤ)`. -/
theorem smul_cup_notMem_singularCoboundaries (k : ℤ) (hk : k ≠ 0) :
    k • cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainOne windCochainTwo ∉
      singularCoboundariesB ℤ Torus ℤ (1 + 1) := by
  intro h
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 h
  have h1 := congrFun hη (tri cover (0, 0) (1, 0) (1, 1))
  have h2 := congrFun hη (tri cover (0, 0) (0, 1) (1, 1))
  rw [singularCoboundary_lowerTriangle_eq, h2] at h1
  simp only [Pi.smul_apply, cup_lowerTriangle, cup_upperTriangle, smul_eq_mul, mul_one,
    mul_zero] at h1
  exact hk h1.symm

/-- No non-zero multiple of the first winding cocycle of the torus is a coboundary: its class
has infinite order in `H¹(T; ℤ)`. -/
theorem smul_windCochainOne_notMem_singularCoboundaries (k : ℤ) (hk : k ≠ 0) :
    k • windCochainOne ∉ singularCoboundariesB ℤ Torus ℤ (0 + 1) := by
  intro h
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 h
  have h1 := congrFun hη (seg cover (0, 0) (1, 0))
  have e : point cover ((1 : ℝ), (0 : ℝ)) = point cover (0, 0) := by
    have h := point_cover_translate (0, 0) (1, 0) cover_one_zero
    simpa using h
  rw [singularCoboundary_apply, Fin.sum_univ_two, δ_zero_seg, δ_one_seg, e] at h1
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Pi.smul_apply,
    windCochainOne_seg (0, 0) (1, 0) cover_zero cover_one_zero 1 (by simp), smul_eq_mul] at h1
  omega

end AlgebraicTopology.TorusCup
