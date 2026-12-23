import Canon.Bridge.Proofs.FactorizationHomology.Agree.Along
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Faithful
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# The slices of a manifold inside those of all families

For a framed manifold in `ℝ^N × ℝ^n` the discs over a vertex of its discs and opens are the discs
over its image among discs and families. So the restriction of a section with colimit cocones at
all tuples has colimit cocones at all vertices of the manifold which are no families of discs.

## Main definitions

* `Canon.DiscsAndOpens.IsDiscVertex`
* `Canon.DiscsAndOpens.toFamiliesSlice`

## Main results

* `Canon.DiscsAndOpens.isColimitCylinder_sliceCocone_restrictSection`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X₀ Z₀ : SSet.{0}} {f : X₀ ⟶ Z₀}
  {r : Z₀ ⟶ CategoryTheory.nerve I}
  {F : I ⥤ SSet.{u}} {P : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌ → Prop}
  {Q : (SSet.uliftFunctor.{u, 0}.obj Z₀) _⦋0⦌ → Prop}
  {x : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌} {c : I} [SSet.Quasicategory (F.obj c)]

omit [SSet.Quasicategory (F.obj c)] in
/-- The pull back of the section of a total section is the pull back of the total section. -/
theorem PartialSection.ofSection_pullback_val
    (Φ : PartialSection (upMap.{u} r) F fun {_} _ ↦ True) (f : X₀ ⟶ Z₀) {m : SimplexCategoryᵒᵖ}
    (y : (over (upMap.{u} (f ≫ r)) c : SSet.{u}).obj m) :
    (PartialSection.ofSection (Φ.toNerveSection.pullback f)).val c y trivial =
      Φ.val c ((overAlong f r c).app m y) trivial :=
  by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, y = RelativeExtension.mk (upMap.{u} (f ≫ r)) σ φ := ⟨_, _, eq_mk y⟩
  rw [ofSection_val, lastHom_mk, overAlong_mk]
  refine Eq.trans ?_ (val_eq_toNerveSection Φ _).symm
  exact congrArg (fun ψ ↦ (F.map ψ).app m (Φ.toNerveSection.app (f.app m σ.down)))
    (lastHom_mk (p := upMap.{u} r) (m := m) ⟨f.app m σ.down⟩ φ).symm

/-- Along an isomorphism of slices colimit cocones pull back. -/
theorem isColimitCylinder_sliceCocone_along
    (hPQ : ∀ v : (slice P x : SSet.{u}) _⦋0⦌,
      Q ⟨f.app _ ((SSet.overVertex.forget x).app _ v.1).down⟩)
    (hiso : IsIso (sliceAlong f P Q x hPQ))
    {Ψ : PartialSection (upMap.{u} (f ≫ r)) F fun {_} _ ↦ True}
    (Φ : PartialSection (upMap.{u} r) F fun {_} _ ↦ True)
    (hval : ∀ {m : SimplexCategoryᵒᵖ} (y : (over (upMap.{u} (f ≫ r)) c : SSet.{u}).obj m),
      Ψ.val c y trivial = Φ.val c ((overAlong f r c).app m y) trivial)
    {h : vertexObj (upMap.{u} (f ≫ r)) x ⟶ c}
    (hc : SSet.IsColimitCylinder (sliceCocone (upMap.{u} r) (P := Q) Φ ⟨f.app _ x.down⟩ h)
      (vertexValue (upMap.{u} r) Φ ⟨f.app _ x.down⟩ h)) :
    SSet.IsColimitCylinder (sliceCocone (upMap.{u} (f ≫ r)) (P := P) Ψ x h)
      (vertexValue (upMap.{u} (f ≫ r)) Ψ x h) := by
  refine (congrArg₂ SSet.IsColimitCylinder ?_ ?_).mpr
    (isColimitCylinder_precomp_of_isIso (sliceAlong f P Q x hPQ) hc)
  · refine Eq.trans ?_ (sliceCocone_along h (𝟙 _) (sliceAlong f P Q x hPQ) (fun _ _ ↦ rfl) Ψ Φ
      fun _ _ ↦ hval _)
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  · exact hval _

end Canon.RelativeExtension

namespace Canon.DiscsAndOpens

open RelativeExtension

variable {n N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))

/-- The vertices of discs and opens which become families of discs, in the universe of the
values. -/
def IsDiscVertex (v : (SSet.uliftFunctor.{u, 0}.obj (nerve M)) _⦋0⦌) : Prop :=
  DiscsAndFamilies.IsDiscVertex.{u} ⟨(toFamilies M).app _ v.down⟩

variable (x : (SSet.uliftFunctor.{u, 0}.obj (nerve M)) _⦋0⦌)

theorem isDiscVertex_forget (v : (slice (IsDiscVertex M) x : SSet.{u}) _⦋0⦌) :
    DiscsAndFamilies.IsDiscVertex.{u}
      ⟨(toFamilies M).app _ ((SSet.overVertex.forget x).app _ v.1).down⟩ := by
  refine (congrArg (IsDiscVertex M) ?_).mp (forget_mem (IsDiscVertex M) v 0)
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- The discs over a vertex among the discs over its image. -/
noncomputable def toFamiliesSlice :
    (slice (IsDiscVertex M) x : SSet.{u}) ⟶
      slice DiscsAndFamilies.IsDiscVertex.{u} ⟨(toFamilies M).app _ x.down⟩ :=
  sliceAlong (toFamilies M) (IsDiscVertex M) DiscsAndFamilies.IsDiscVertex x
    (isDiscVertex_forget M x)

/-- The discs over a vertex are those over its image. -/
instance isIso_toFamiliesSlice : IsIso (toFamiliesSlice M x) := by
  have : ∀ m, IsIso ((toFamiliesSlice M x).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun σ σ' h ↦ Subtype.ext (Subtype.ext (ULift.ext _ _ (toFamilies_injective _
      (congrArg (fun z ↦ z.1.1.down) h)))), fun τ ↦ ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  let τ' : (SSet.overVertex ((toFamilies M).app _ x.down)).obj m :=
    ⟨τ.1.1.down, congrArg ULift.down τ.1.2⟩
  obtain ⟨σ, -, hσ⟩ := isFullyFaithfulOn_familiesFunctor_true.exists_sliceMap_eq (v := x.down)
    trivial (τ := τ') fun z ↦ by
      obtain ⟨⟨j⟩⟩ := z
      induction j using Fin.lastCases with
      | last => exact ⟨coherentNerve.point x.down, trivial,
          (congrArg (fun s ↦ coherentNerve.objAt s ⟨⟨0⟩⟩) τ'.2).symm⟩
      | cast i =>
        obtain ⟨X, hX⟩ := Sum.isLeft_iff.1 (forget_mem DiscsAndFamilies.IsDiscVertex τ i)
        exact ⟨DiscsAndOpens.of (.inl X), trivial, hX.symm⟩
  have hσ' : (toFamilies M).app _ σ.1 = τ.1.1.down := congrArg Subtype.val hσ
  refine ⟨⟨⟨⟨σ.1⟩, congrArg ULift.up σ.2⟩, fun i ↦ ?_⟩,
    Subtype.ext (Subtype.ext (ULift.ext _ _ hσ'))⟩
  refine (congrArg DiscsAndFamilies.IsDiscVertex.{u} (ULift.ext _ _ ?_)).mpr
    (forget_mem DiscsAndFamilies.IsDiscVertex τ i)
  let z : (SSet.uliftFunctor.{u, 0}.obj (DiscsAndFamilies.nerve n)) _⦋0⦌ :=
    ⟨(toFamilies M).app _ x.down⟩
  let τ₁ : (SSet.overVertex z).obj m := τ.1
  have e := NatTrans.naturality_apply (SSet.overVertex.forget z)
    (SimplexCategory.const ⦋0⦌ m.unop i).op τ₁
  refine Eq.trans ?_ (congrArg ULift.down e)
  refine (NatTrans.naturality_apply (toFamilies M) _ _).trans (congrArg _ ?_)
  exact (NatTrans.naturality_apply (toFamilies M) _ σ.1).trans (congrArg _ hσ')

variable {S : SymmetricMonoidalQuasicategory.{u + 1}} {A : DiscAlgebra n S}

omit M in
/-- Colimit cocones at equal vertices. -/
theorem isColimitCylinder_of_eq
    {Φ : PartialSection (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) S.diagram
      fun {_} _ ↦ True}
    {v w : (SSet.uliftFunctor.{u + 1, 0}.obj (DiscsAndFamilies.nerve n)) _⦋0⦌} (e : v = w)
    {c : SegalGamma}
    (hw : ∀ h : vertexObj (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) w ⟶ c,
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve)
          (P := DiscsAndFamilies.IsDiscVertex) Φ w h)
        (vertexValue (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) Φ w h))
    (h : vertexObj (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) v ⟶ c) :
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve)
          (P := DiscsAndFamilies.IsDiscVertex) Φ v h)
        (vertexValue (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) Φ v h) := by
  subst e
  exact hw h

variable {M} in
/-- Two sections agreeing with one algebra on discs agree on the vertices of discs. -/
theorem ofSection_val_eq_of_restrict {H H' : NerveSection (toGamma M).toNerve S.diagram}
    (hH : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    (hH' : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H'.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    {c : SegalGamma} {m : SimplexCategoryᵒᵖ}
    (y : (over (upMap.{u + 1} (toGamma M).toNerve) c : SSet.{u + 1}).obj m)
    (hy : under y ∈
      ((SSet.uliftFunctor.{u + 1, 0}.obj (nerve M)).fullSubcomplex_o (IsDiscVertex M)).obj m) :
    (PartialSection.ofSection H).val c y trivial =
      (PartialSection.ofSection H').val c y trivial := by
  obtain ⟨w, hw⟩ := exists_inclDiscs (M := M) (under y).down fun i ↦ by
    let σ : (nerve M).obj m := (under y).down
    have e := NatTrans.naturality_apply (toFamilies M) (SimplexCategory.const ⦋0⦌ m.unop i).op σ
    exact (congrArg (fun v ↦ DiscsAndFamilies.IsDiscs (coherentNerve.point v)) e).mp (hy i)
  refine (PartialSection.ofSection_val H y).trans
    (Eq.trans ?_ (PartialSection.ofSection_val H' y).symm)
  have key : ∀ z (φ : (NerveSection.chain (toGamma M).toNerve z).right ⟶ c),
      (inclDiscs M).app m w = z →
        (S.diagram.map φ).app m (H.app z) = (S.diagram.map φ).app m (H'.app z) := by
    rintro _ φ rfl
    exact congrArg _ ((hH w).trans (hH' w).symm)
  exact key _ _ hw

/-- The restriction of a section with colimit cocones at all tuples has colimit cocones at all
vertices of a manifold which are no families of discs. -/
theorem isColimitCylinder_sliceCocone_restrictSection
    {Φ : PartialSection (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) S.diagram
      fun {_} _ ↦ True}
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve)
        (DiscsAndFamilies.tuplePoint T) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve)
          (P := DiscsAndFamilies.IsDiscVertex) Φ (DiscsAndFamilies.tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) Φ
          (DiscsAndFamilies.tuplePoint T) h))
    (x : (SSet.uliftFunctor.{u + 1, 0}.obj (nerve M)) _⦋0⦌) (hx : ¬ IsDiscVertex M x)
    (c : SegalGamma) (h : vertexObj (upMap.{u + 1} (toGamma M).toNerve) x ⟶ c) :
    SSet.IsColimitCylinder
      (sliceCocone (upMap.{u + 1} (toGamma M).toNerve) (P := IsDiscVertex M)
        (PartialSection.ofSection (restrictSection Φ.toNerveSection M)) x h)
      (vertexValue (upMap.{u + 1} (toGamma M).toNerve)
        (PartialSection.ofSection (restrictSection Φ.toNerveSection M)) x h) := by
  have := S.isQuasicategory c
  have key : ∀ (p : nerve M ⟶ CategoryTheory.nerve SegalGamma)
      (e : toFamilies M ≫ (DiscsAndFamilies.toGamma n).toNerve = p)
      (h : vertexObj (upMap.{u + 1} p) x ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} p) (P := IsDiscVertex M)
          (PartialSection.ofSection
            (e ▸ Φ.toNerveSection.pullback (toFamilies M) : NerveSection p S.diagram)) x h)
        (vertexValue (upMap.{u + 1} p) (PartialSection.ofSection
          (e ▸ Φ.toNerveSection.pullback (toFamilies M) : NerveSection p S.diagram)) x h) := by
    rintro _ rfl h
    obtain ⟨T, hT⟩ := DiscsAndFamilies.exists_eq_tuplePoint _ hx
    exact isColimitCylinder_sliceCocone_along (isDiscVertex_forget M x) (h := h)
      (isIso_toFamiliesSlice M x) Φ
      (fun y ↦ PartialSection.ofSection_pullback_val Φ (toFamilies M) y)
      (isColimitCylinder_of_eq hT (hc T c) h)
  exact key _ (toFamilies_toGamma M) h

end Canon.DiscsAndOpens
