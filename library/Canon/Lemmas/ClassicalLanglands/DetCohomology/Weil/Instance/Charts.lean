import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Charts
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Chart
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.SideRatio
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# The charts of a product with an affine open

For two affine charts of the curve with inverse coordinates and an affine open `V` of `S`, the
functions on the two boxes over `V` form two charts of the functions on their overlap.

## Main statements

* `AlgebraicGeometry.DetCohomology.resFunBox_injective_and_exists_pow`.
* `AlgebraicGeometry.DetCohomology.exists_weilCharts`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Polynomial
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens} {U U' : X.Opens}

/-- Functions on a box whose base chart is finite over `k[t]` restrict injectively to the locus
where `t` is invertible and generate there after inverting `t`. -/
theorem resFunBox_injective_and_exists_pow [IsIntegral X] [Nonempty U] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {t : Γ(X, U)}
    (hfin : letI := (constants f U).toAlgebra
      (aeval t : k[X] →ₐ[k] Γ(X, U)).toRingHom.Finite)
    (ht : letI := (constants f U).toAlgebra
      Transcendental k t)
    (h : U' ≤ U) (hU' : X.basicOpen t = U') :
    Function.Injective (resFunBox (f := f) (S := S) (V := V) h) ∧
      ∀ p, ∃ (n : ℕ) (x : Γ(Total f S, box f S U V)), resFunBox h x =
        (resFunBox h (coordFun (f := f) t V)) ^ n * p := by
  let g := coordFun (f := f) t V
  have hle : box f S U' V ≤ box f S U V := box_mono h le_rfl
  let := ((Total f S).presheaf.map (homOfLE hle).op).hom.toAlgebra
  have := (isAffineOpen_box (f := f) hU hV).isLocalization_of_eq_basicOpen g (homOfLE hle)
    (by rw [basicOpen_coordFun, hU'])
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g)
      Γ(Total f S, box f S U' V) a).1 ha
    let alg := (chartHom (f := f) t V).toAlgebra
    obtain ⟨m, ⟨b⟩⟩ := exists_basis_box (f := f) hU hV hfin ht
    have hX : (Polynomial.X : Polynomial Γ(S.left, V)) ^ n • a = 0 := by
      rw [Algebra.smul_def, map_pow]
      refine Eq.trans ?_ hn
      show chartHom t V Polynomial.X ^ n * a = _
      rw [chartHom_X]
    refine b.ext_elem fun i => ?_
    have e := congrArg (fun x => b.repr x i) hX
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at e
    rw [map_zero, Finsupp.zero_apply]
    exact (Polynomial.monic_X_pow n).isRegular.left.mul_left_eq_zero_iff.1 e
  · intro p
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj g p
    exact ⟨n, x, hx.symm.trans (mul_comm _ _)⟩

/-- The coordinate on the overlap of the two charts, as an invertible function on the box. -/
def overlapCoord (C : TwoChartCover f) (S : Over (Spec (.of k))) (V : S.left.Opens) :
    Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V)ˣ :=
  Units.map ((pullback.fst f S.hom).appLE (C.U₀ ⊓ C.U₁) (box f S (C.U₀ ⊓ C.U₁) V)
      (box_le_preimage_fst _ V)).hom.toMonoidHom
    ⟨_, _, C.mul_eq_one, (mul_comm _ _).trans C.mul_eq_one⟩

/-- The functions on the boxes over an affine open form two charts of those on the overlap. -/
theorem exists_weilCharts [IsIntegral X] (C : TwoChartCover f) (hV : IsAffineOpen V) :
    ∃ Q : Weil.Charts Γ(S.left, V) Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V),
      Q.t = overlapCoord C S V ∧
      Q.zero.ring = (resFunBox (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)).range ∧
      Q.infty.ring = (resFunBox (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).range := by
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  obtain ⟨n₀, ⟨b₀⟩⟩ := exists_basis_box (f := f) C.isAffineOpen₀ hV C.finite₀ C.transcendental₀
  obtain ⟨n₁, ⟨b₁⟩⟩ := exists_basis_box (f := f) C.isAffineOpen₁ hV C.finite₁ C.transcendental₁
  obtain ⟨hi₀, hs₀⟩ := resFunBox_injective_and_exists_pow (f := f) C.isAffineOpen₀ hV C.finite₀
    C.transcendental₀ (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) C.basicOpen_t
  obtain ⟨hi₁, hs₁⟩ := resFunBox_injective_and_exists_pow (f := f) C.isAffineOpen₁ hV C.finite₁
    C.transcendental₁ (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) C.basicOpen_s
  have h₀ : resFunBox (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) (coordFun (f := f) C.t V) =
      (overlapCoord C S V : Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V)) :=
    resFunBox_appLE_fst inf_le_left C.t
  have h₁ : resFunBox (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) (coordFun (f := f) C.s V) =
      (((overlapCoord C S V)⁻¹ : Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V)ˣ) :
        Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V)) :=
    resFunBox_appLE_fst inf_le_right C.s
  rw [h₀] at hs₀
  rw [h₁] at hs₁
  obtain ⟨Z, hZ⟩ := Weil.exists_chart_of_basis _ h₀ b₀ hi₀ hs₀
  obtain ⟨I, hI⟩ := Weil.exists_chart_of_basis _ h₁ b₁ hi₁ hs₁
  exact ⟨⟨overlapCoord C S V, Z, I⟩, rfl, hZ, hI⟩

end AlgebraicGeometry.DetCohomology
