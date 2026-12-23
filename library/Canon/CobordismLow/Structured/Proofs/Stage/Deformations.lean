import Canon.CobordismLow.Structured.Proofs.Tower.RobustKan

/-!
# Subdiagrams into which every simplex deforms relative to its boundary

In a diagram with Kan levels and pullbacks along continuous maps of parameters, let a subdiagram
with Kan levels be such that each simplex with boundary in it has pullbacks along the maps into
the interval times the simplex which are the pullbacks of the simplex at the start and lie in the
subdiagram at the end and over the boundary.  Then the subdiagram includes by a weak equivalence
at every index.  With margins, the robust families are such a subdiagram as soon as they admit
these deformations.

## Main definitions

* `CobordismLow.Local.Pullbacks.Deforms A x`: `x` deforms into `A` relative to its boundary.

## Main results

* `CobordismLow.Local.Pullbacks.isWeakEquivalence_ι_of_deformations`: the criterion.
* `CobordismLow.Tower.isLocal_robustUnion_ι`: the robust families are local in all families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CartesianMonoidalCategory (fst snd)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Local

variable {N : ℕ} {X : Diagram N} (P : Pullbacks X)

/-- A deformation of a simplex into a subdiagram, relative to its boundary: pullbacks along maps
into the interval times the simplex. -/
def Pullbacks.Deforms (A : Sub X) {d : Index N} {l : ℕ} (x : (X.obj d) _⦋l⦌) : Prop :=
  ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) →
      (X.obj d) _⦋a⦌,
    (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
        I × Canon.TopologicalSimplex l)),
      (X.obj d).map α.op (Φ w) = Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
    (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
      Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = P.pull u x) ∧
    ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l)),
      (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → A.Mem (Φ w)

/-- A subdiagram with Kan levels into which every simplex with boundary there deforms relative
to the boundary includes by a weak equivalence. -/
theorem Pullbacks.isWeakEquivalence_ι_of_deformations (A : Sub X) {d : Index N}
    [SSet.KanComplex (X.obj d)] [SSet.KanComplex (A.set d : SSet.{0})]
    (h : ∀ {l : ℕ} (x : (X.obj d) _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        A.Mem ((X.obj d).map α.op x)) → P.Deforms A x) :
    HigherCat.IsWeakEquivalence (A.ι.app d) := by
  let S := A.set d
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
  refine isWeakEquivalence_of_deformed_lifts (S.ι : (S : SSet.{0}) ⟶ _) (fst _ _) (fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀]) rfl fun l σA τ hστ ↦ ?_
  let x : (X.obj d) _⦋l⦌ := SSet.yonedaEquiv τ
  have hτ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Δ[l] : SSet.{0}).obj L),
      τ.app L z = (X.obj d).map (SSet.stdSimplex.objEquiv z).op x := fun {L} z ↦ by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  obtain ⟨Φ, hΦmap, hΦ₀, hΦA⟩ := h x fun {a} α hα ↦ by
    have e := congrArg (fun g ↦ g.app (op ⦋a⦌)
      (⟨SSet.stdSimplex.objEquiv.symm α, hα⟩ : (∂Δ[l] : SSet.{0}).obj (op ⦋a⦌))) hστ
    have e' : S.ι.app (op ⦋a⦌) (σA.app _ ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩) =
        (X.obj d).map α.op x := e.trans ((hτ (SSet.stdSimplex.objEquiv.symm α)).trans
        (by rw [Equiv.apply_symm_apply]))
    exact e' ▸ (σA.app _ _).2
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ X.obj d :=
    { app := fun L ↦ ↾fun z ↦ Φ (a := L.unop.len) ((edgeParam z.2).prodMk
        (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)))
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Eq.trans ?_ (hΦmap (a := L'.unop.len) (a' := L.unop.len) g.unop _).symm
        change Φ ((edgeParam ((Δ[1] : SSet.{0}).map g z.2)).prodMk
          (Canon.TopologicalSimplex.map (g.unop ≫ SSet.stdSimplex.objEquiv z.1))) = _
        rw [edgeParam_map, Canon.TopologicalSimplex.map_comp]
        rfl }
  have hG₀ : SSet.ι₀ ≫ G = τ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (hτ z).symm
    refine Eq.trans ?_ (P.pull_map (a := L.unop.len) (b := l) (SSet.stdSimplex.objEquiv z) x)
    refine Eq.trans ?_ (hΦ₀ _)
    exact congrArg Φ (ContinuousMap.ext fun s ↦ Prod.ext (Subtype.ext (edgeParam_ι₀ z s)) rfl)
  have hside : ∀ L (z : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      z.1 ∈ (SSet.boundary l).obj L → A.Mem (G.app L z) := fun L z hz ↦
    hΦA (a := L.unop.len) _ fun s ↦ Or.inr (by
      cases l with
      | zero => exact absurd (fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ i⟩) hz
      | succ m =>
        obtain ⟨j, β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
          (SSet.stdSimplex.objEquiv z.1) hz
        refine ⟨j, ?_⟩
        change (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1) s).1 j = 0
        rw [hβ, Canon.TopologicalSimplex.map_comp]
        exact (congrFun (Canon.TopologicalSimplex.map_δ_apply j _) j).trans
          (Fin.insertNth_apply_same (α := fun _ => ℝ) j _ _))
  let T : Δ[l] ⟶ (S : SSet.{0}) := Subfunctor.lift (SSet.ι₁ ≫ G) (by
    rintro L - ⟨z, rfl⟩
    exact hΦA (a := L.unop.len) _ fun s ↦ Or.inl (Subtype.ext (edgeParam_ι₁ z s)))
  let R : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (S : SSet.{0}) :=
    Subfunctor.lift ((∂Δ[l]).ι ▷ _ ≫ G) (by
      rintro L - ⟨z, rfl⟩
      exact hside L _ z.1.2)
  refine ⟨T, G, R, ?_, ?_, ?_, rfl, rfl⟩
  · rw [← cancel_mono S.ι]
    change SSet.ι₀ ≫ (∂Δ[l]).ι ▷ _ ≫ G = _
    rw [SSet.ι₀_comp_assoc, hG₀, ← hστ]
    simp [SSet.ι₁]
  · rw [← cancel_mono S.ι]
    change SSet.ι₁ ≫ (∂Δ[l]).ι ▷ _ ≫ G = (∂Δ[l]).ι ≫ SSet.ι₁ ≫ G
    rw [SSet.ι₁_comp_assoc]
  · rw [hG₀]
    simp [SSet.ι₁]

end CobordismLow.Local

namespace CobordismLow.Tower

open Opens (fieldBord)

variable {n : ℕ} {D : FieldType n}

/-- With margins, the robust families are local in all families when every family with robust
boundary deforms to a robust one relative to the boundary. -/
theorem isLocal_robustUnion_ι {Y : Local.Sub (fieldBord D)} (hloc : IsLocalInParameter Y)
    (hmargin : HasMargin Y)
    (h : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        (robustUnion Y).Mem (((fieldBord D).obj d).map α.op x)) →
      (Stage.fieldPullbacks D).Deforms (robustUnion Y) x) :
    Local.IsLocal (robustUnion Y).ι :=
  Local.isLocal_of_levelwise fun d ↦ by
    have : SSet.KanComplex ((fieldBord D).obj d) :=
      Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
    have := kanComplex_robustUnion hloc hmargin d
    exact (Stage.fieldPullbacks D).isWeakEquivalence_ι_of_deformations _ h

end CobordismLow.Tower
