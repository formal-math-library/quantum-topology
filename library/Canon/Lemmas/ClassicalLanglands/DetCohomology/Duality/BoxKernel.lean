import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.DetKernel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.SheafDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect

/-!
# Determinant lines of modules that are dual on boxes

Let a vector bundle `E` and a quasi-coherent module `E'` on `X × S` be dual, over every affine
open `V` of `S`, on the boxes of two charts of the curve, by forms that commute with restriction
in `V`. The determinants of the induced perfect pairings are a rule on pairs of resolutions; it
commutes with isomorphisms and with change of base as soon as the forms do.

## Main statements

* `AlgebraicGeometry.DetCohomology.boxKernel`.
* `AlgebraicGeometry.DetCohomology.boxKernel_val_map`,
  `AlgebraicGeometry.DetCohomology.boxKernel_val_pullback`.
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace Matrix
open ClassicalLanglands.Picard ClassicalLanglands.CurveBridge
open ClassicalLanglands.DetCohomology.Lattice

namespace DetCohomology

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁}

/-- Transition scalars are unchanged by pushing along a map of complexes. -/
theorem transition_push {φ : Square d d'} (hφ : φ.IsQuis) (a b : Res d) :
    transition (a.push hφ) (b.push hφ) = transition a b := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 b.1 b.2
  rw [← det_eq_transition hf]
  refine (det_eq_transition (a := a.push hφ) (b := b.push hφ) (f := f) (h := φ.φ₀.comp h) ?_).symm
  exact ⟨fun x => by simp [hf.1], fun y => by simp [hf.2, φ.comm]⟩

end DetCohomology

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E E' E₂ E₂' : (Total f S).Modules}

/-- An invertible function on an open of the curve as one on a box over it. -/
def boxUnit {U : X.Opens} (u : Γ(X, U)ˣ) (V : S.left.Opens) : Γ(Total f S, box f S U V)ˣ :=
  Units.map ((pullback.fst f S.hom).appLE U (box f S U V)
    (box_le_preimage_fst U V)).hom.toMonoidHom u

theorem unitEquiv_boxUnit {U : X.Opens} (u : Γ(X, U)ˣ) (V : S.left.Opens) :
    unitEquiv (R := Γ(S.left, V)) (M := Γ(E, box f S U V)) (boxUnit (f := f) u V) =
      shiftEquiv E V (u : Γ(X, U)) ↑u⁻¹ u.mul_inv :=
  LinearEquiv.ext fun _ => rfl

variable [IsIntegral X] [IsSeparated f] (C : TwoChartCover f) {u : Γ(X, C.U₀ ⊓ C.U₁)ˣ}
  (hu : (u : Γ(X, C.U₀ ⊓ C.U₁)) = X.presheaf.map (homOfLE inf_le_left).op C.t)

/-- Forms making the charts of `E'` dual to those of `E`, one for each affine open of the base. -/
abbrev BoxDualities (u : Γ(X, C.U₀ ⊓ C.U₁)ˣ) (E E' : (Total f S).Modules) : Type u :=
  ∀ V : S.left.affineOpens,
    ChartDuality (unitEquiv (R := Γ(S.left, V.1))
        (M := Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1)) (boxUnit (f := f) u V.1))
      (resBox (E := E) (V := V.1) (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀))
      (resBox (E := E) (V := V.1) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁))
      (resBox (E := E') (V := V.1) (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀))
      (resBox (E := E') (V := V.1) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁))

variable {C}

/-- The forms commute with restriction in the base. -/
def BoxDualities.Restricts (Q : BoxDualities C u E E') : Prop :=
  ∀ (V W : S.left.affineOpens) (h : W.1 ≤ V.1) (m : Γ(E, box f S (C.U₀ ⊓ C.U₁) V.1))
    (n : Γ(E', box f S (C.U₀ ⊓ C.U₁) V.1)),
    (Q W).B (resSec E (box_mono le_rfl h) m) (resSec E' (box_mono le_rfl h) n) =
      resFun h ((Q V).B m n)

/-- The pairing of the two complexes of the cover. -/
abbrev BoxDualities.pairing (Q : BoxDualities C u E E') (V : S.left.affineOpens) :
    Pairing (pairDiff E V.1 C.U₀ C.U₁) (pairDiff E' V.1 C.U₀ C.U₁) :=
  (Q V).diffPairing

/-- A resolution of the complex of all affine opens as one of the cover. -/
abbrev pairRes' [E.IsQuasicoherent] (C : TwoChartCover f) {V : S.left.affineOpens}
    (a : Resolution E V) : Res (pairDiff E V.1 C.U₀ C.U₁) :=
  a.res.push (isQuis_toPair V.2 ⟨C.U₀, C.isAffineOpen₀⟩ ⟨C.U₁, C.isAffineOpen₁⟩ C.sup_eq_top)

omit [IsSeparated f] in
include hu in
/-- The pairing is perfect where both complexes have resolutions. -/
theorem BoxDualities.isPerfect (Q : BoxDualities C u E E') (hE : E.IsVectorBundle)
    (V : S.left.affineOpens) (a : Res (pairDiff E V.1 C.U₀ C.U₁))
    (b : Res (pairDiff E' V.1 C.U₀ C.U₁)) : (Q.pairing V).IsPerfect := by
  have := hE.isQuasicoherent
  have hU : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  let := polyModule (E := E) C.t V.1
  let := polyModule (E := E) C.s V.1
  have := polyModule_isScalarTower (E := E) C.t V.1
  have := polyModule_isScalarTower (E := E) C.s V.1
  have := hE.moduleFinite (isAffineOpen_box (f := f) C.isAffineOpen₀ V.2)
  have := hE.projective (isAffineOpen_box (f := f) C.isAffineOpen₀ V.2)
  have := hE.moduleFinite (isAffineOpen_box (f := f) C.isAffineOpen₁ V.2)
  have := hE.projective (isAffineOpen_box (f := f) C.isAffineOpen₁ V.2)
  obtain ⟨_, hP₀⟩ := finite_projective_polyModule (E := E) C.isAffineOpen₀ V.2 C.finite₀
    C.transcendental₀
  obtain ⟨_, hP₁⟩ := finite_projective_polyModule (E := E) C.isAffineOpen₁ V.2 C.finite₁
    C.transcendental₁
  have := projective_box_sections hE hU V.2
  have hs : X.presheaf.map (homOfLE (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).op C.s = ↑u⁻¹ := by
    rw [← Units.mul_right_inj u, Units.mul_inv, hu]
    exact C.mul_eq_one
  refine (Q V).diffPairing_isPerfect ?_ ?_ a b
  · rw [unitEquiv_boxUnit]
    exact isChart_resBox C.isAffineOpen₀ V.2 inf_le_left C.t C.basicOpen_t hu.symm u.mul_inv hP₀
  · rw [unitEquiv_boxUnit, shiftEquiv_symm]
    exact isChart_resBox C.isAffineOpen₁ V.2 inf_le_right C.s C.basicOpen_s hs _ hP₁

variable (hE : E.IsVectorBundle) (hE' : E'.IsVectorBundle)

include hE hE' hu in
/-- The determinant of the pairing at two resolutions is a unit. -/
theorem BoxDualities.isUnit_det (Q : BoxDualities C u E E') {V : S.left.affineOpens}
    (a : Resolution E V) (b : Resolution E' V) :
    haveI := hE.isQuasicoherent
    haveI := hE'.isQuasicoherent
    IsUnit ((Q.pairing V).toHom (pairRes' C a).1 (pairRes' C b).1).det :=
  haveI := hE.isQuasicoherent
  haveI := hE'.isQuasicoherent
  TwoTerm.Hom.isUnit_det (Q.isPerfect hu hE V (pairRes' C a) (pairRes' C b) _ _)

/-- **The rule of the determinants of the pairings.** -/
def boxKernel (Q : BoxDualities C u E E') (hQ : Q.Restricts) : DetKernel E E' where
  val {V} a b :=
    haveI := hE.isQuasicoherent
    haveI := hE'.isQuasicoherent
    ((Q.pairing V).toHom (pairRes' C a).1 (pairRes' C b).1).det
  isUnit a b := Q.isUnit_det hu hE hE' a b
  transition_eq {V} a a₂ b b₂ := by
    have := hE.isQuasicoherent
    have := hE'.isQuasicoherent
    rw [← transition_push (isQuis_toPair (E := E) V.2 ⟨C.U₀, C.isAffineOpen₀⟩
        ⟨C.U₁, C.isAffineOpen₁⟩ C.sup_eq_top) a.res a₂.res,
      ← transition_push (isQuis_toPair (E := E') V.2 ⟨C.U₀, C.isAffineOpen₀⟩
        ⟨C.U₁, C.isAffineOpen₁⟩ C.sup_eq_top) b.res b₂.res]
    exact Pairing.det_toHom (Q.isPerfect hu hE V (pairRes' C a) (pairRes' C b)) _ _ _ _
  resFun_val {V W} a b h := by
    have := hE.isQuasicoherent
    have := hE'.isQuasicoherent
    have hh : (Q.pairing W).toHom (pairRes' C (a.restrict h)).1 (pairRes' C (b.restrict h)).1 =
        ((Q.pairing V).toHom (pairRes' C a).1 (pairRes' C b).1).map (resFun h) := by
      ext i j
      · simp only [Pairing.toHom, TwoTerm.Hom.map, formMatrix, Matrix.map_apply, of_apply,
          LinearMap.comp_apply, ofColumns_single, BoxDualities.pairing, ChartDuality.diffPairing_γ, map_neg]
        refine congrArg Neg.neg ?_
        refine Eq.trans ?_ (hQ V W h _ _)
        refine congrArg₂ (fun x y => (Q W).B x y) rfl ?_
        exact (resSec_resSec _ _ _ _).trans (resSec_resSec _ _ _ _).symm
      · simp only [Pairing.toHom, TwoTerm.Hom.map, formMatrix, Matrix.map_apply, Matrix.neg_apply,
          of_apply, LinearMap.comp_apply, ofColumns_single, BoxDualities.pairing, ChartDuality.diffPairing_β,
          neg_neg]
        refine Eq.trans ?_ (hQ V W h _ _)
        refine congrArg₂ (fun x y => (Q W).B x y) ?_ rfl
        exact (resSec_resSec _ _ _ _).trans (resSec_resSec _ _ _ _).symm
    exact ((congrArg TwoTerm.Hom.det hh).trans
      (TwoTerm.Hom.det_map (Q.isPerfect hu hE V (pairRes' C a) (pairRes' C b) _ _) _)).symm

/-- The rule commutes with isomorphisms of the modules that preserve the forms. -/
theorem boxKernel_val_map (hE₂ : E₂.IsVectorBundle) (hE₂' : E₂'.IsVectorBundle) (e : E ≅ E₂)
    (e' : E₂' ≅ E') (Q : BoxDualities C u E E') (hQ : Q.Restricts)
    (Q₂ : BoxDualities C u E₂ E₂') (hQ₂ : Q₂.Restricts)
    (hB : ∀ (V : S.left.affineOpens) m n,
      (Q₂ V).B (e.hom.app (box f S (C.U₀ ⊓ C.U₁) V.1) m) n =
        (Q V).B m (e'.hom.app (box f S (C.U₀ ⊓ C.U₁) V.1) n))
    {V : S.left.affineOpens} (a : Resolution E₂ V) (b : Resolution E₂' V) :
    (boxKernel hu hE₂ hE₂' Q₂ hQ₂).val a b =
      (boxKernel hu hE hE' Q hQ).val (a.map e.symm) (b.map e') := by
  have := hE.isQuasicoherent
  have := hE'.isQuasicoherent
  have := hE₂.isQuasicoherent
  have := hE₂'.isQuasicoherent
  have he : ∀ (O : (Total f S).Opens) (x : Γ(E₂, O)), e.hom.app O (e.inv.app O x) = x :=
    fun O x => ConcreteCategory.congr_hom
      (congrArg (fun φ : E₂ ⟶ E₂ => φ.app O) e.inv_hom_id) x
  refine congrArg TwoTerm.Hom.det ?_
  ext i j
  · simp only [Pairing.toHom, formMatrix, of_apply, LinearMap.comp_apply, ofColumns_single,
      BoxDualities.pairing, ChartDuality.diffPairing_γ]
    refine congrArg Neg.neg ?_
    rw [← he _ ((toPair E₂ V.1 ⟨C.U₀, C.isAffineOpen₀⟩ ⟨C.U₁, C.isAffineOpen₁⟩).φ₁ _), hB]
    refine congrArg₂ (fun x y => (Q V).B x y) rfl ?_
    exact app_resSec e'.hom _ _
  · simp only [Pairing.toHom, formMatrix, Matrix.neg_apply, of_apply, LinearMap.comp_apply,
      ofColumns_single, BoxDualities.pairing, ChartDuality.diffPairing_β, neg_neg]
    rw [← he _ (resBox _ _), hB]
    refine congrArg₂ (fun x y => (Q V).B x y) ?_ rfl
    exact app_resSec e.inv _ _

/-- The rule commutes with change of base as soon as the forms do. -/
theorem boxKernel_val_pullback (φ : S' ⟶ S) {F : (Total f S').Modules}
    (e : (Scheme.Modules.pullback (totalMap f φ)).obj E' ≅ F)
    (hEφ : ((Scheme.Modules.pullback (totalMap f φ)).obj E).IsVectorBundle) (hF : F.IsVectorBundle)
    (Q : BoxDualities C u E E') (hQ : Q.Restricts)
    (Q' : BoxDualities C u ((Scheme.Modules.pullback (totalMap f φ)).obj E) F)
    (hQ' : Q'.Restricts)
    (hB : ∀ (V : S.left.affineOpens) (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) m n,
      (Q' V').B (pullbackSectionHom (U := C.U₀ ⊓ C.U₁) φ E h m)
          (e.hom.app (box f S' (C.U₀ ⊓ C.U₁) V'.1)
            (pullbackSectionHom (U := C.U₀ ⊓ C.U₁) φ E' h n)) =
        φ.left.appLE V.1 V'.1 h ((Q V).B m n))
    {V : S.left.affineOpens} (a : Resolution E V) (b : Resolution E' V)
    (hp : ∀ (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1),
      (a.toFrame.pullback φ h).IsQuasiIso)
    (hp' : ∀ (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1),
      (b.toFrame.pullback φ h).IsQuasiIso)
    (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    (boxKernel hu hEφ hF Q' hQ').val (a.pullback φ hp V' h) ((b.pullback φ hp' V' h).map e) =
      φ.left.appLE V.1 V'.1 h ((boxKernel hu hE hE' Q hQ).val a b) := by
  have := hE.isQuasicoherent
  have := hE'.isQuasicoherent
  have := hEφ.isQuasicoherent
  have := hF.isQuasicoherent
  have hh : (Q'.pairing V').toHom (pairRes' C (a.pullback φ hp V' h)).1
      (pairRes' C ((b.pullback φ hp' V' h).map e)).1 =
      ((Q.pairing V).toHom (pairRes' C a).1 (pairRes' C b).1).map
        (φ.left.appLE V.1 V'.1 h).hom := by
    ext i j
    · simp only [Pairing.toHom, TwoTerm.Hom.map, formMatrix, Matrix.map_apply, of_apply,
        LinearMap.comp_apply, ofColumns_single, BoxDualities.pairing, ChartDuality.diffPairing_γ, map_neg]
      refine congrArg Neg.neg ?_
      refine Eq.trans ?_ (hB V V' h _ _)
      refine congrArg₂ (fun x y => (Q' V').B x y) rfl ?_
      exact (app_resSec e.hom _ _).symm.trans
        (congrArg _ (pullbackSectionHom_resSec φ E' inf_le_right h _))
    · simp only [Pairing.toHom, TwoTerm.Hom.map, formMatrix, Matrix.map_apply, Matrix.neg_apply,
        of_apply, LinearMap.comp_apply, ofColumns_single, BoxDualities.pairing, ChartDuality.diffPairing_β,
        neg_neg]
      refine Eq.trans ?_ (hB V V' h _ _)
      refine congrArg₂ (fun x y => (Q' V').B x y) ?_ rfl
      exact pullbackSectionHom_resSec φ E inf_le_left h _
  exact (congrArg TwoTerm.Hom.det hh).trans
    (TwoTerm.Hom.det_map (Q.isPerfect hu hE V (pairRes' C a) (pairRes' C b) _ _) _)

end AlgebraicGeometry.DetCohomology

end
