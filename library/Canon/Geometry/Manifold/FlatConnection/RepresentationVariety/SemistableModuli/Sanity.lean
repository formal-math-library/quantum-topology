import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety.SemistableModuli
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.TrivialGroup
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised

/-!
# Tests for the moduli space of semistable bundles
-/

noncomputable section

namespace AlgebraicGeometry.Scheme

open CategoryTheory MonoidalCategory Limits HopfAlgebra ClassicalLanglands StatementNotions
open ComplementaryLemmas StackModule

variable {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom] {N : ℕ}

/-- **The moduli space is determined by the curve and the rank**: any two are identified by exactly
one isomorphism that respects the points of all families of bundles. -/
theorem SemistableModuli.existsUnique_iso (S S' : SemistableModuli X N) :
    ∃! e : S.space.pt ≅ S'.space.pt, ∀ P, S.space.ι.app P ≫ e.hom = S'.space.ι.app P := by
  obtain ⟨h⟩ := S.isModuliSpace.nonempty_isColimit
  obtain ⟨h'⟩ := S'.isModuliSpace.nonempty_isColimit
  exact ⟨h.coconePointUniqueUpToIso h', h.comp_coconePointUniqueUpToIso_hom h', fun e he =>
    Iso.ext (h.hom_ext fun P => (he P).trans (h.comp_coconePointUniqueUpToIso_hom h' P).symm)⟩

/-- The determinants of cohomology of the families of bundles form a line bundle. -/
theorem isLineBundle_detCohomologyModule :
    ((Bun.detCohomologyModule (specialLinearStandard N) (Modules.structureModule X.left)).pullback
      (semistableFamilies X N).ι).IsLineBundle := by
  have h := (isLocallyFreeOfRank_one_structureModule X.left).isVectorBundle
  rw [Bun.detCohomologyModule_eq _ h]
  exact ((Bun.repFamily _ h).isLineBundle_detModule _).pullback_coherent _

/-- **The determinant line bundle is determined on families of bundles.** -/
theorem SemistableModuli.nonempty_iso (S S' : SemistableModuli X N) :
    Nonempty (ofScheme S.space.ι.app S.space.w S.L.1 ≅
      ofScheme S'.space.ι.app S'.space.w S'.L.1) := by
  have h (S : SemistableModuli X N) :
      (ofScheme S.space.ι.app S.space.w S.L.1).IsLineBundle :=
    isLineBundle_ofScheme _ (isLocallyFreeOfRank_one S.L.2)
  have hO := isLineBundle_const ((semistableFamilies X N).ι ⋙ Bun.toBase)
    (isLocallyFreeOfRank_one_structureModule (Spec (.of ℂ)))
  have key (S : SemistableModuli X N) :
      hO.class = (h S).class * isLineBundle_detCohomologyModule.class :=
    hO.class_eq_mul (h S) _ S.isDeterminant.some.symm
  exact ((h S).class_eq_iff (h S')).1 (mul_right_cancel ((key S).symm.trans (key S')))

/-- **Line bundles with trivial determinant**: the moduli space for rank one is a point. -/
theorem SemistableModuli.exists_isTerminal :
    ∃ S : SemistableModuli X 1, Nonempty (IsTerminal S.space.pt) := by
  let t := isTerminalPointFamily (algebraMap_counit_specialLinear (k := ℂ)) X
  let M := coconeOfDiagramTerminal t ((semistableFamilies X 1).ι ⋙ Bun.toBase)
  have hO := isLocallyFreeOfRank_one_structureModule (Spec (.of ℂ))
  refine ⟨⟨M, isModuliSpace_point _ X, ⟨Modules.structureModule _, isInvertible_of_rank_one hO⟩,
    (nonempty_iso_iff_of_isTerminal t).2 (nonempty_iso_of_field (k := ℂ) ?_ ?_)⟩,
    ⟨Over.mkIdTerminal⟩⟩
  · exact ((isLineBundle_ofScheme M.w hO).tensor isLineBundle_detCohomologyModule).isLocallyFree _
  · exact (isLineBundle_const _ hO).isLocallyFree _

/-- The space for rank one is a point in any case. -/
theorem SemistableModuli.nonempty_isTerminal (S : SemistableModuli X 1) :
    Nonempty (IsTerminal S.space.pt) := by
  obtain ⟨S', ⟨h⟩⟩ := SemistableModuli.exists_isTerminal (X := X)
  obtain ⟨e, -⟩ := (S.existsUnique_iso S').exists
  exact ⟨h.ofIso e.symm⟩

/-- For rank one there is one torsion point, and its lifts act by scalars. -/
theorem ThetaGroupAction.exists_of_rank_one (S : SemistableModuli X 1) (k : ℕ) :
    ∃ A : ThetaGroupAction S k, Nonempty (A.E ≃* Unit) := by
  obtain ⟨hS⟩ := S.nonempty_isTerminal
  have hO := isInvertible_of_rank_one (isLocallyFreeOfRank_one_structureModule X.left)
  refine ⟨{
    E := Unit
    point := fun _ => ⟨Modules.structureModule X.left, hO⟩
    point_mul := fun _ _ => ⟨(Modules.tensorUnitIso _).symm⟩
    exists_point_iff := fun ξ => ⟨fun ⟨_, ⟨i⟩⟩ =>
      ⟨Modules.tensorUnitIso ξ.1 ≪≫ ((ObjectProperty.ι _).mapIso i).symm⟩, fun ⟨i⟩ =>
      ⟨(), ⟨ObjectProperty.isoMk _ (i.symm ≪≫ Modules.tensorUnitIso ξ.1)⟩⟩⟩
    central := fun _ _ => Subgroup.mem_center_iff.2 fun _ => rfl
    act := 1
    act_eq := fun _ => ⟨Iso.refl _, fun _ _ _ _ _ _ => hS.hom_ext _ _,
      (Modules.pushforwardId _).app _, fun _ => rfl⟩ }, ⟨MulEquiv.refl _⟩⟩

/-- **For rank one the extension is commutative**, since all of it lies over the trivial bundle. -/
theorem ThetaGroupAction.commute_of_rank_one {S : SemistableModuli X 1} {k : ℕ}
    (A : ThetaGroupAction S k) (a b : A.E) : Commute a b := by
  obtain ⟨i⟩ := (A.exists_point_iff (A.point a)).1 ⟨a, ⟨Iso.refl _⟩⟩
  exact (Subgroup.mem_center_iff.1 (A.central a ⟨(Modules.tensorUnitIso _).symm ≪≫ i⟩) b).symm

/-- Only the identity is tensoring with the trivial line bundle. -/
theorem SemistableModuli.IsTensor.eq_id {S : SemistableModuli X N} {ξ : X.left.LineBundle}
    {t : S.space.pt ⟶ S.space.pt} (h : S.IsTensor ξ t)
    (i : ξ.1 ≅ Modules.structureModule X.left) : t = 𝟙 _ := by
  obtain ⟨hS⟩ := S.isModuliSpace.nonempty_isColimit
  refine hS.hom_ext fun P => (h _ P.obj.torsor P.obj.torsor P.2 P.2 ⟨?_⟩).symm.trans
    (Category.comp_id _).symm
  have := Modules.isIso_unitPullback (pullback.fst X.hom P.obj.base.hom)
  exact (Modules.tensorUnitIso _).symm ≪≫ Modules.tensorSwap _ _ ≪≫
    Modules.tensorMapIso (Iso.refl _) ((Modules.pullback _).mapIso i ≪≫
      asIso (Modules.unitPullback (pullback.fst X.hom P.obj.base.hom))).symm

/-- An element over the trivial line bundle acts linearly over the functions on the moduli space. -/
theorem ThetaGroupAction.act_smul {S : SemistableModuli X N} {k : ℕ} (A : ThetaGroupAction S k)
    {a : A.E} (i : (A.point a).1 ≅ Modules.structureModule X.left) (r : Γ(S.space.pt.left, ⊤))
    (s : S.sections k) : A.act a (r • s) = r • A.act a s := by
  obtain ⟨t, ht, ψ, h⟩ := A.act_eq a
  have h1 := ht.eq_id i
  obtain rfl : t = Iso.refl _ := Iso.ext h1
  rw [h, h]
  exact Modules.Hom.app_smul ψ.hom r s

end AlgebraicGeometry.Scheme
