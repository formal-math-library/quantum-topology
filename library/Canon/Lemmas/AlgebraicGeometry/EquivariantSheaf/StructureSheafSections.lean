import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation

/-!
# The sections of the structure sheaf of a closed subscheme

If the ideals of a closed subscheme contain the parts of pure weight of their functions, the sum
of the weights of its structure sheaf on an open is the ring modulo the ideal, compatibly with
restriction.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.totStructureEquiv`, with `totStructureEquiv_totRes`.
-/

open CategoryTheory DirectSum LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open Subquotient

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (I : ∀ U, Ideal (X.ring U))
  (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)

/-- The class of the function of a section. -/
def structureValue (A : X.Site) :
    (structureSheaf I hI).obj.obj A →ₗ[ℂ] X.ring A.pos ⧸ I A.pos :=
  Submodule.liftQ _
    ((Ideal.Quotient.mkₐ ℂ (I A.pos)).toLinearMap ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : PUnit => X.ring A.pos) PUnit.unit ∘ₗ
        (((Subquotient.unit X).restrictTo I hI).weightPart A).subtype)
    fun v hv => Ideal.Quotient.eq_zero_iff_mem.2 ((mem_den_iff (hI := hI) v.1).1 hv)

theorem structureValue_sectionOf (A : X.Site) (f : X.ring A.pos)
    (hf : f ∈ X.piece A.pos A.wt) :
    structureValue I hI A (sectionOf A f hf) = Ideal.Quotient.mk _ f :=
  rfl

/-- A morphism restricts the function and multiplies it. -/
theorem structureValue_map {A B : X.Site} (t : A ⟶ B) (h : A.pos ≤ B.pos) {f : X.ring A.pos}
    (hf : f ∈ X.piece A.pos A.wt) :
    structureValue I hI B ((structureSheaf I hI).obj.map t (sectionOf A f hf)) =
      Ideal.Quotient.mk _ (t.1 * X.res h f) :=
  congrArg (Ideal.Quotient.mk _) (congrFun (act_of_le t h (fun _ : PUnit => f)) PUnit.unit)

variable (U : P)

/-- The class of the function of a sum of sections of all weights. -/
def totStructureValue : Tot (structureSheaf I hI) U →ₗ[ℂ] X.ring U ⧸ I U :=
  DirectSum.toModule ℂ ℤ _ fun d => structureValue I hI (⟨U, d⟩ : X.Site)

theorem totStructureValue_totOf (d : ℤ) (x : (structureSheaf I hI).obj.obj (⟨U, d⟩ : X.Site)) :
    totStructureValue I hI U (totOf _ U d x) = structureValue I hI (⟨U, d⟩ : X.Site) x :=
  DirectSum.toModule_lof _ _ _

theorem totStructureValue_smul (f : X.ring U) (z : Tot (structureSheaf I hI) U) :
    totStructureValue I hI U (f • z) = f • totStructureValue I hI U z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]
  | of d x =>
    induction f using piece_induction with
    | hadd a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
    | hpiece i a ha =>
      obtain ⟨g, hg, rfl⟩ := exists_eq_sectionOf x
      show totStructureValue I hI U (a • totOf _ U d (sectionOf _ g hg)) =
        a • totStructureValue I hI U (totOf _ U d (sectionOf _ g hg))
      rw [smul_totOf rfl ha, totStructureValue_totOf, totStructureValue_totOf,
        structureValue_map I hI _ (le_refl U) hg, X.res_self, structureValue_sectionOf]
      rfl

/-- The unit of the sum of the weights. -/
abbrev totStructureOne : Tot (structureSheaf I hI) U :=
  totOf _ U 0 (oneSection I hI U)

theorem totStructureValue_one :
    totStructureValue I hI U (totStructureOne I hI U) = 1 :=
  (totStructureValue_totOf I hI U 0 _).trans
    (map_one (Ideal.Quotient.mk (I U)))

/-- A sum of sections is its function times the unit. -/
theorem exists_eq_smul_totStructureOne (z : Tot (structureSheaf I hI) U) :
    ∃ f : X.ring U, z = f • totStructureOne I hI U := by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add z z' hz hz' =>
    obtain ⟨f, hf⟩ := hz
    obtain ⟨g, hg⟩ := hz'
    exact ⟨f + g, by rw [add_smul, ← hf, ← hg]⟩
  | of d x =>
    obtain ⟨f, hf, rfl⟩ := exists_eq_sectionOf x
    refine ⟨f, ?_⟩
    show totOf _ U d _ = f • totOf _ U 0 (oneSection I hI U)
    rw [smul_totOf (zero_add d) hf]
    refine congrArg (totOf _ U d) ?_
    refine Eq.symm ((map_sectionOf _ (le_refl U) (hg := ?_)).trans (sectionOf_eq_iff.2 ?_))
    · show f * X.res le_rfl 1 ∈ X.piece U d
      rwa [map_one, mul_one]
    · show f * X.res le_rfl 1 - f ∈ I U
      rw [map_one, mul_one, sub_self]
      exact zero_mem _

variable (hI₀ : ∀ (U : P), ∀ x ∈ I U, ∀ d, (X.coaction U x).coeff d ∈ I U)

include hI₀ in
/-- The functions in the ideal kill the unit. -/
theorem smul_totStructureOne_eq_zero {f : X.ring U} (hf : f ∈ I U) :
    f • totStructureOne I hI U = 0 := by
  refine DFinsupp.ext fun e => ?_
  refine (smul_totOf_apply f 0 e _).trans ?_
  obtain ⟨g, hg, hy⟩ := exists_eq_sectionOf ((structureSheaf I hI).obj.map
    (homComponent le_rfl 0 e f : (⟨U, 0⟩ : X.Site) ⟶ ⟨U, e⟩) (oneSection I hI U))
  have hv := congrArg (structureValue I hI (⟨U, e⟩ : X.Site)) hy
  rw [structureValue_sectionOf] at hv
  have hval := (structureValue_map I hI
    (homComponent le_rfl 0 e f : (⟨U, 0⟩ : X.Site) ⟶ ⟨U, e⟩) (le_refl U)
    (one_mem_piece U : (1 : X.ring U) ∈ X.piece U 0)).symm.trans hv
  have hgI : g ∈ I U := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 (hval.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_))
    exact Ideal.mul_mem_right _ _ (hI₀ U f hf (e - 0))
  refine hy.trans ((sectionOf_eq_iff (g := 0) (hg := zero_mem _)).2 (by rwa [sub_zero]) |>.trans ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => rfl))

include hI₀ in
/-- **The sections are the functions modulo the ideal.** -/
def totStructureEquiv : Tot (structureSheaf I hI) U ≃ₗ[X.ring U] X.ring U ⧸ I U :=
  LinearEquiv.ofBijective
    { toFun := totStructureValue I hI U
      map_add' := map_add _
      map_smul' := totStructureValue_smul I hI U }
    ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
      obtain ⟨f, rfl⟩ := exists_eq_smul_totStructureOne I hI U z
      refine smul_totStructureOne_eq_zero I hI U hI₀ (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      have h : totStructureValue I hI U (f • totStructureOne I hI U) = 0 := hz
      rwa [totStructureValue_smul, totStructureValue_one, Algebra.smul_def, mul_one] at h,
    fun y => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨f • totStructureOne I hI U, ?_⟩
      show totStructureValue I hI U (f • totStructureOne I hI U) = _
      rw [totStructureValue_smul, totStructureValue_one, Algebra.smul_def, mul_one]
      rfl⟩

theorem totStructureEquiv_apply (z : Tot (structureSheaf I hI) U) :
    totStructureEquiv I hI U hI₀ z = totStructureValue I hI U z :=
  rfl

variable {U}

/-- **The comparison commutes with restriction.** -/
theorem totStructureEquiv_totRes {V : P} (h : U ≤ V) (f : X.ring U) :
    totStructureEquiv I hI V hI₀
        (totRes (structureSheaf I hI) h ((totStructureEquiv I hI U hI₀).symm
          (Ideal.Quotient.mk _ f))) = Ideal.Quotient.mk _ (X.res h f) := by
  have hinv : (totStructureEquiv I hI U hI₀).symm (Ideal.Quotient.mk _ f) =
      f • totStructureOne I hI U := by
    rw [LinearEquiv.symm_apply_eq, map_smul, totStructureEquiv_apply, totStructureValue_one,
      Algebra.smul_def, mul_one]
    rfl
  rw [hinv, LinearMap.map_smulₛₗ, map_smul]
  show X.res h f • totStructureValue I hI V (totRes _ h (totOf _ U 0 (oneSection I hI U))) = _
  rw [show totStructureValue I hI V (totRes _ h (totOf _ U 0 (oneSection I hI U))) = 1 from ?_,
    Algebra.smul_def, mul_one]
  · rfl
  show totStructureValue I hI V (DirectSum.toModule ℂ ℤ (Tot _ V) _ (totOf _ U 0 _)) = 1
  rw [DirectSum.toModule_lof]
  refine (totStructureValue_totOf I hI V 0 _).trans ?_
  refine (structureValue_map I hI _ h (one_mem_piece U)).trans ?_
  rw [homComponent_coe h (show (1 : X.ring V) ∈ X.piece V (0 - 0) by
    rw [sub_self]; exact one_mem_piece V), map_one, mul_one, map_one]

end AlgebraicGeometry.GradedRingDiagram
