import Canon.Bordism.Higher.FixedPointTheory
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# The bijection of the cobordism hypothesis for manifolds with a structure group

The homotopy fixed points of which a given field theory is a field theory are one path component.
By the cobordism hypothesis, so are the field theories of a given homotopy fixed point.

## Main results

* `HigherBord.PBordStrGamma.exists_isTheoryOfFixedPoint_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherBord

/-- **The field theories of homotopy fixed points.**  The homotopy fixed points `h` of which `Z` is
a field theory, for manifolds with the structure group `G`, are one path component.  If the map of
the cobordism hypothesis is a weak equivalence, as the hypothesis says, then the field theories of
every homotopy fixed point are one path component as well. -/
theorem PBordStrGamma.exists_isTheoryOfFixedPoint_iff {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {X : Type}
    [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {Q : Type} [TopologicalSpace Q]
    [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
    {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    (∀ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core _⦋0⦌,
      ∃ h, ∀ h', IsTheoryOfFixedPoint χ E hφ Z h' ↔ SSet.π₀.mk h' = SSet.π₀.mk h) ∧
    (IsWeakEquivalence (toHomotopyFixedPoints χ E hφ :
        (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core ⟶ _) →
      ∀ h, ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core _⦋0⦌,
        ∀ Z', IsTheoryOfFixedPoint χ E hφ Z' h ↔ SSet.π₀.mk Z' = SSet.π₀.mk Z) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  have hfill := extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2
  have hfree₀ (q : Q) : Function.Injective fun g : G => g • q := fun g g' h =>
    mul_inv_eq_one.1 (hφ.1.eq_one_of_smul_eq (p := g' • q)
      ((smul_smul _ _ _).trans ((congrArg (· • q) (inv_mul_cancel_right g g')).trans h)))
  have hfree (c : SimplexCategoryᵒᵖ) (q : (ContinuousMap.yonedaPresheaf extSimplexTop Q).obj c) :
      Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c =>
        smulApp _ (ContinuousMap.yonedaPresheaf extSimplexTop Q) g q := fun _ _ h =>
    ContinuousMap.ext fun s => hfree₀ _ (ContinuousMap.congr_fun h s)
  obtain ⟨u⟩ : Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :=
    nonempty_equivariantHom_of_free (fun _ p => smulApp_universalSpace_injective _ p) hfill
  let f := PBordStrGamma.toHomotopyFixedPoints (A := A) χ E hφ ≫ homotopyFixedPoints.precomp u
  have hΦ (Z h) : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h ↔
      SSet.π₀.mk h = SSet.mapπ₀ f (SSet.π₀.mk Z) := by
    refine ⟨fun ⟨v, hv⟩ => ?_, fun hZ => ⟨u, (SSet.mapπ₀_mk _ _).symm.trans hZ.symm⟩⟩
    obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p) hfill u v
    exact ((SSet.mapπ₀_mk _ _).trans
      ((homotopyFixedPoints.π₀_mk_precomp_app_eq (SSet.π₀.sound e) _).trans hv)).symm
  refine ⟨fun Z => ⟨f.app (op ⦋0⦌) Z, fun h' => (hΦ Z h').trans (by rw [SSet.mapπ₀_mk])⟩,
    fun hw h => ?_⟩
  have hf := (hw.comp (homotopyFixedPoints.isWeakEquivalence_precomp hfree hfill u)).bijective_mapπ₀
  obtain ⟨c, hc⟩ := hf.2 (SSet.π₀.mk h)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨Z, fun Z' => (hΦ Z' h).trans ⟨fun h' => hf.1 (h'.symm.trans hc.symm),
    fun h' => hc.symm.trans (congrArg (SSet.mapπ₀ f) h').symm⟩⟩

end HigherBord
