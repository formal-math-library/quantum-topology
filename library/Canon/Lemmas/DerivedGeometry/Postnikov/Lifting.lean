import Canon.Lemmas.DerivedGeometry.Postnikov.Limit

/-!
# Lifting maps out of presentations along the Postnikov tower

Let `R` be semifree on generators of degree at most one, such as the Koszul algebra of equations
in variables. The base `E` of the square of a step of the Postnikov tower is concentrated in
degree zero and in a degree above one, so every map `R → E` factors through the zero section.
Hence the maps out of `R` into a stage lift to the next one, and all the way to the algebra.

* `DerivedGeometry.exists_bottom_eq`: the factorisation through the zero section.
* `DerivedGeometry.exists_postnikovStep_eq`: lifting along a step.
* `DerivedGeometry.exists_postnikovMap_eq`: lifting to the algebra.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum TensorProduct

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)
  {R : CommDGAlgCat.{u} k}

/-- Away from the degree of the kernel the base of a step is the zero section. -/
theorem bottom_baseRetraction_eq {n : ℕ} {j : ℤ} (hj : j ≠ n + 2)
    {p : (postnikovSquareZero hA n).base.obj.carrier}
    (hp : p ∈ (postnikovSquareZero hA n).base.obj.deg j) :
    (postnikovSquareZero hA n).bottom.hom.toAlgHom
      ((postnikovSquareZero hA n).baseRetraction.hom.toAlgHom p) = p := by
  obtain ⟨c, hc, rfl⟩ := exists_commQuotientMap_eq hp
  have hI : ((postnikovSquareZero hA n).coverVal c).snd ∈ homogeneousIdeal (topCycles hA n)
      (mul_mem_topCycles hA n) (mul_mem_topCycles' hA n) :=
    (postnikovSquareZero hA n).coverVal_snd_mem c
  have hb : ((postnikovSquareZero hA n).coverVal c).snd = 0 := by
    obtain h | ⟨h, -⟩ := mem_topCycles hA (mem_of_mem_homogeneousIdeal (topCycles_le hA n) hc.2 hI)
    · exact h
    · omega
  show (commQuotientMap (postnikovSquareZero hA n).isDGIdeal_coverAnn).hom.toAlgHom
      ((postnikovSquareZero hA n).incl.hom.toAlgHom ((postnikovSquareZero hA n).coverVal c).fst) =
    (commQuotientMap (postnikovSquareZero hA n).isDGIdeal_coverAnn).hom.toAlgHom c
  exact congrArg _ ((postnikovSquareZero hA n).cover_ext rfl hb.symm)

/-- A map into the base of a step out of a presentation factors through the zero section. -/
theorem exists_bottom_eq [Algebra ℚ k] (G : FreeGenerators R) (hG : ∀ i, G.degree i ≤ 1) (n : ℕ)
    (g : (mapsUnderForms R (postnikovSquareZero hA n).base : SSet.{u}).obj (op ⦋0⦌)) :
    ∃ q, (mapsPostcomp R (postnikovSquareZero hA n).bottom).app (op ⦋0⦌) q = g := by
  refine ⟨(mapsPostcomp R (postnikovSquareZero hA n).baseRetraction).app (op ⦋0⦌) g, ?_⟩
  apply (mapsUnderFormsEquiv R _ (op ⦋0⦌)).injective
  rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp]
  refine G.hom_ext fun i => ?_
  apply (formsCoefficients (postnikovSquareZero hA n).base 0).injective
  show formsCoefficients _ 0 (((tensorFormsHom (postnikovSquareZero hA n).bottom).app _).hom.toAlgHom
    (((tensorFormsHom (postnikovSquareZero hA n).baseRetraction).app _).hom.toAlgHom
      ((mapsUnderFormsEquiv R _ (op ⦋0⦌) g).hom.toAlgHom (G.gen i)))) = _
  rw [formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp,
    rTensor_eq_of_deg (g := LinearMap.id)
      (fun j hj a ha => bottom_baseRetraction_eq hA (by have := hG i; push_cast at hj; omega) ha)
      ((mapsUnderFormsEquiv R _ (op ⦋0⦌) g).hom.map_mem (G.gen_mem i)),
    LinearMap.rTensor_id, LinearMap.id_apply]

/-- The kernel of `P (n + 1) ⧸ I → P n` is acyclic, also for elements of mixed degree. -/
theorem exists_postnikovForget_primitive' {n : ℕ}
    {q : (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.carrier}
    (hq₀ : (postnikovForget hA n).hom.toAlgHom q = 0)
    (hdq : (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.d q = 0) :
    ∃ b, (postnikovForget hA n).hom.toAlgHom b = 0 ∧
      (commQuotient (postnikovSquareZero hA n).isDGIdeal_ker).obj.d b = q := by
  classical
  let Q := commQuotient (postnikovSquareZero hA n).isDGIdeal_ker
  have h : ∀ i, ∃ b, (postnikovForget hA n).hom.toAlgHom b = 0 ∧
      Q.obj.d b = (decompose Q.obj.deg q i : Q.obj.carrier) := fun i => by
    obtain ⟨b, -, hb₀, hb⟩ := exists_postnikovForget_primitive hA (decompose Q.obj.deg q i).2
      (by rw [CommDGAlgCat.map_decompose, hq₀, decompose_zero]; rfl)
      (by rw [CommDGAlgCat.d_decompose, hdq, decompose_zero]; rfl)
    exact ⟨b, hb₀, hb⟩
  choose b hb₀ hb using h
  refine ⟨∑ i ∈ (decompose Q.obj.deg q).support, b i, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hb₀ i
  · rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => hb i).trans (sum_support_decompose Q.obj.deg q)

/-- A vertex of the maps out of a presentation into a stage lifts to the next stage. -/
theorem exists_postnikovStep_eq [Algebra ℚ k] (hR : IsSemifree R) (G : FreeGenerators R)
    (hG : ∀ i, G.degree i ≤ 1) (n : ℕ)
    (x : (mapsUnderForms R (postnikov hA n) : SSet.{u}).obj (op ⦋0⦌)) :
    ∃ y, (mapsPostcomp R (postnikovStep hA n)).app (op ⦋0⦌) y = x := by
  let S := postnikovSquareZero hA n
  obtain ⟨z, hz⟩ := exists_vertex_lift (postnikovForget hA n) (postnikovForget_surjective hA n)
    (fun a ha hda => exists_postnikovForget_primitive' hA ha hda) hR
    (mapsUnderFormsEquiv R _ _ x)
  obtain ⟨c, hc⟩ := exists_vertex_lift S.toQuot S.toQuot_surjective
    (fun a ha hda => S.exists_toQuot_primitive' ha hda) hR z
  obtain ⟨q, hq⟩ := exists_bottom_eq hA G hG n
    ((mapsPostcomp R S.toBase).app (op ⦋0⦌) ((mapsUnderFormsEquiv R S.cover _).symm c))
  obtain ⟨y, hy, -⟩ := Limits.Types.exists_of_isPullback
    ((S.isPullback_mapsPostcomp (R := R)).app (op ⦋0⦌)) _ q hq.symm
  refine ⟨y, ?_⟩
  apply (mapsUnderFormsEquiv R _ (op ⦋0⦌)).injective
  have hy' := congrArg (mapsUnderFormsEquiv R S.cover (op ⦋0⦌)) hy
  rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply] at hy'
  rw [mapsUnderFormsEquiv_postcomp, ← commQuotientMap_postnikovForget, ← S.incl_toQuot,
    tensorFormsHom_comp, tensorFormsHom_comp, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc,
    ← Category.assoc, hy', hc, hz]

/-- A vertex of the maps out of a presentation into the stage zero lifts to the algebra. -/
theorem exists_postnikovMap_eq [Algebra ℚ k] (hR : IsSemifree R) (G : FreeGenerators R)
    (hG : ∀ i, G.degree i ≤ 1)
    (x : (mapsUnderForms R (postnikov hA 0) : SSet.{u}).obj (op ⦋0⦌)) :
    ∃ y, (mapsPostcomp R (postnikovMap hA 0)).app (op ⦋0⦌) y = x := by
  choose next hnext using exists_postnikovStep_eq hA hR G hG
  let φ : ∀ n, (mapsUnderForms R (postnikov hA n) : SSet.{u}).obj (op ⦋0⦌) := fun n =>
    Nat.rec x next n
  obtain ⟨y, hy, -⟩ := existsUnique_mapsPostcomp_postnikovMap hA (op ⦋0⦌) φ
    fun n => hnext n (φ n)
  exact ⟨y, hy 0⟩

end DerivedGeometry
