/-
The clauses of defect theories for theories supported on a set of labels.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Extend

/-!
# The clauses for extensions by zero

For a theory supported on a set of labels the comparison with the theory of a region and
evaluations by graphs need only be shown on that set.

## Main definitions and results

* `FieldTheoryResults.RTDefect.TheoryOn.extendApp`, `FieldTheoryResults.RTDefect.TheoryOn.isBulkComparison_extend`:
  comparisons on bulk surfaces.
* `FieldTheoryResults.RTDefect.TheoryOn.evaluatesWallsByGraphs_extend`: evaluations by graphs.
-/

open CategoryTheory MonoidalCategory DGGPR
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph IsWallParametrisation)
open DefectTQFT.RTDefect.DefectSurface
open scoped Manifold

noncomputable section

universe v u w

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {D : DefectData.{u} 3} {Q : (Σ i, D.Label i) → Prop}
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} {r : D.Label 3}

/-- A surface with one allowed region label has allowed labels. -/
theorem usesOnly_of_isBulk (hr : Q ⟨3, r⟩) {S : DefectSurface D} (hS : S.IsBulk r) :
    UsesOnly Q S.shape.complex :=
  fun s x hs => hS s x hs ▸ hr

/-- A bordism with one allowed region label has allowed labels. -/
theorem usesOnly_of_eq_region (hr : Q ⟨3, r⟩) {S T : DefectSurface D} {M : DefectCobordism S T}
    (hM : ∀ s x, M.shape.complex.label s = some x → x = ⟨3, r⟩) : UsesOnly Q M.shape.complex :=
  fun s x hs => hM s x hs ▸ hr

/-- A bordism with regions of one allowed label and walls of an allowed label has allowed labels. -/
theorem usesOnly_of_walls (hr : Q ⟨3, r⟩) {x : D.Label 2} (hx : Q ⟨2, x⟩) {S T : DefectSurface D}
    {M : DefectCobordism S T}
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩) :
    UsesOnly Q M.shape.complex := fun s y hs => by
  rcases hM s y hs with rfl | rfl
  exacts [hx, hr]

namespace TheoryOn

variable (Z : TheoryOn k D Q) (hr : Q ⟨3, r⟩)
  (app : ∀ (S : DefectSurface D) (hS : S.IsBulk r),
    Z.obj S (usesOnly_of_isBulk hr hS) ≅ obj (S.plain C))

/-- A comparison on bulk surfaces, for the extension. -/
def extendApp (S : DefectSurface D) (hS : S.IsBulk r) : Z.extend.obj S ≅ obj (S.plain C) :=
  Z.extendIso (usesOnly_of_isBulk hr hS) ≪≫ app S hS

/-- **Comparisons with the theory of a region** pass to the extension. -/
theorem isBulkComparison_extend
    (hmap : ∀ {S T : DefectSurface D} (hS : S.IsBulk r) (hT : T.IsBulk r)
      (M : DefectCobordism S T) (hM : ∀ s x, M.shape.complex.label s = some x → x = ⟨3, r⟩),
      (∃ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB,
        G.figure = (∅, ∅)) ∧
      ∀ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB, G.figure = (∅, ∅) →
        Z.map (usesOnly_of_isBulk hr hS) (usesOnly_of_isBulk hr hT) M
            (usesOnly_of_eq_region hr hM) ≫ (app T hT).hom =
          (app S hS).hom ≫ map (S := S.plain C) (T := T.plain C) ⟨M.toBordismB, G, M.weight⟩)
    (hμ : ∀ {S T U : DefectSurface D} (h : IsSum S T U) (hS : S.IsBulk r) (hT : T.IsBulk r)
      (hU : U.IsBulk r) (e : U.plain C = (S.plain C).sum (T.plain C)),
      (Z.μ h (usesOnly_of_isBulk hr hS) (usesOnly_of_isBulk hr hT)
          (usesOnly_of_isBulk hr hU)).hom ≫ (app U hU).hom ≫ eqToHom (congrArg obj e) =
        ((app S hS).hom ⊗ₘ (app T hT).hom) ≫ (μ (S.plain C) (T.plain C)).hom)
    (hε : ∀ {U : DefectSurface D} (h : IsEmptySurface U) (hU : U.IsBulk r)
      (e : U.plain C = DecoratedSurface.empty),
      (Z.ε h (usesOnly_of_isBulk hr hU)).hom ≫ (app U hU).hom ≫ eqToHom (congrArg obj e) =
        u.hom) :
    IsBulkComparison Z.extend obj map μ u r (Z.extendApp hr app) := by
  refine ⟨fun {S T} hS hT M hM => ⟨(hmap hS hT M hM).1, fun G hG => ?_⟩,
    fun {S T U} h hS hT hU e => ?_, fun {U} h hU e => ?_⟩
  · show Z.extendMap M ≫ (Z.extendIso (usesOnly_of_isBulk hr hT)).hom ≫ (app T hT).hom =
      ((Z.extendIso (usesOnly_of_isBulk hr hS)).hom ≫ (app S hS).hom) ≫ _
    rw [Z.extendMap_eq (usesOnly_of_eq_region hr hM) (usesOnly_of_isBulk hr hS)
      (usesOnly_of_isBulk hr hT)]
    simp [(hmap hS hT M hM).2 G hG]
  · show (Z.extendμ h).hom ≫
        ((Z.extendIso (usesOnly_of_isBulk hr hU)).hom ≫ (app U hU).hom) ≫ _ =
      (((Z.extendIso (usesOnly_of_isBulk hr hS)).hom ≫ (app S hS).hom) ⊗ₘ
        ((Z.extendIso (usesOnly_of_isBulk hr hT)).hom ≫ (app T hT).hom)) ≫ _
    rw [Z.extendμ_hom h (usesOnly_of_isBulk hr hS) (usesOnly_of_isBulk hr hT)
      (usesOnly_of_isBulk hr hU)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hμ h hS hT hU e, tensorHom_comp_tensorHom_assoc]
  · show (Z.extendε h).hom ≫
        ((Z.extendIso (usesOnly_of_isBulk hr hU)).hom ≫ (app U hU).hom) ≫ _ = _
    simp [extendε, hε h hU e]

/-- **Evaluation by graphs**: it is enough on the set of labels. -/
theorem evaluatesWallsByGraphs_extend {A : C} [FrobeniusObj A] {x : D.Label 2}
    (hx : Q ⟨2, x⟩)
    (h : ∀ {S T : DefectSurface D} (hS : S.IsBulk r) (hT : T.IsBulk r) (M : DefectCobordism S T)
      (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
      (F : BordismB.ClosedOrientedManifold 2) (Φ : F.carrier × ℝ → M.toBordismB.carrier),
      IsWallParametrisation M F Φ →
      ∀ T' : TriangulationB F.carrier, TriangulationB.IsOfClass (𝓡 2) 1 T' →
        (∃ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB,
          IsWallGraph A M.toBordismB.orientation Φ T' G.figure) ∧
        ∀ G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB,
          IsWallGraph A M.toBordismB.orientation Φ T' G.figure →
          Z.map (usesOnly_of_isBulk hr hS) (usesOnly_of_isBulk hr hT) M
              (usesOnly_of_walls hr hx hM) ≫ (app T hT).hom =
            (app S hS).hom ≫ map (S := S.plain C) (T := T.plain C) ⟨M.toBordismB, G, M.weight⟩) :
    EvaluatesWallsByGraphs Z.extend obj map r (Z.extendApp hr app) A x := by
  intro S T hS hT M hM F Φ hΦ T' hT'
  refine ⟨(h hS hT M hM F Φ hΦ T' hT').1, fun G hG => ?_⟩
  show Z.extendMap M ≫ (Z.extendIso (usesOnly_of_isBulk hr hT)).hom ≫ (app T hT).hom =
    ((Z.extendIso (usesOnly_of_isBulk hr hS)).hom ≫ (app S hS).hom) ≫ _
  rw [Z.extendMap_eq (usesOnly_of_walls hr hx hM) (usesOnly_of_isBulk hr hS)
    (usesOnly_of_isBulk hr hT)]
  simp [(h hS hT M hM F Φ hΦ T' hT').2 G hG]

end TheoryOn

end FieldTheoryResults.RTDefect

end
