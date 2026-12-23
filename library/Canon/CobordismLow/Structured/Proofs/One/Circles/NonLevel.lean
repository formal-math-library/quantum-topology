import Canon.CobordismLow.Structured.Proofs.One.Circles.ShearField
import Canon.CobordismLow.Structured.Proofs.One.Open.FieldKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# The bordisms with fields without level pieces model all bordisms with fields

For fields of any kind the bordisms without level pieces form a Kan complex, and shearing the time
in the gaps deforms every family, keeping its boundary free of level pieces, to one without any.
So their inclusion in the bordisms with fields is a weak equivalence.

## Main definitions

* `CobordismLow.DimensionOne.fieldNonLevelPart`: the families without level pieces.

## Main results

* `CobordismLow.DimensionOne.kanComplex_fieldNonLevelPart`.
* `CobordismLow.DimensionOne.isWeakEquivalence_fieldNonLevelPart`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace CobordismLow.DimensionOne

variable {D : FieldType 1}

/-- A map out of a standard simplex is given by its top simplex. -/
theorem app_stdSimplex {X : SSet.{0}} {l : ℕ} (τ : (Δ[l] : SSet.{0}) ⟶ X) {L : SimplexCategoryᵒᵖ}
    (z : (Δ[l] : SSet.{0}).obj L) :
    τ.app L z = X.map (SSet.stdSimplex.objEquiv z).op (SSet.yonedaEquiv τ) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
  rfl

/-- A family without level pieces over the boundary has its pieces there spread uniformly. -/
theorem exists_spreads_boundary {m l : ℕ} {k : Fin 1 → ℕ}
    (σ : BordismFamily 1 m k l)
    (h : ∀ {a : SimplexCategory} (α : a ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      HasNoLevelPiece (pullFamily (Canon.TopologicalSimplex.map α) σ)) :
    ∃ μ, 0 < μ ∧ ∀ {a : SimplexCategory} (α : a ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      Spreads (pullFamily (Canon.TopologicalSimplex.map α) σ) univ timeOf μ := by
  cases l with
  | zero =>
    exact ⟨1, one_pos, fun α hα => absurd (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ i⟩) hα⟩
  | succ n =>
    have hj : ∀ j : Fin (n + 2), ∃ μ, 0 < μ ∧ Spreads
        (pullFamily (Canon.TopologicalSimplex.map (SimplexCategory.δ j)) σ) univ timeOf μ :=
      fun j => exists_spreads_time (a := ⦋n⦌)
        (h (SimplexCategory.δ j) fun hs => by
          obtain ⟨x, hx⟩ := hs j
          exact Fin.succAbove_ne j x hx)
    choose μ hμ hsp using hj
    refine ⟨Finset.univ.inf' Finset.univ_nonempty μ,
      (Finset.lt_inf'_iff _).2 fun j _ => hμ j, fun {a} α hα => ?_⟩
    obtain ⟨j, β, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α hα
    rw [Canon.TopologicalSimplex.map_comp, ← pullFamily_pullFamily]
    exact ((hsp j).pull (Canon.TopologicalSimplex.map β)).mono
      (Finset.inf'_le _ (Finset.mem_univ j))

/-- The simplices of the bordisms with fields without level pieces. -/
def fieldNonLevelPart (D : FieldType 1) (d : Index) : ((fieldBord D).obj d).Subcomplex where
  obj _ := {σ | HasNoLevelPiece σ.1}
  map _ _ h := h.reindex _ _ _

/-- The bordisms with fields without level pieces form a Kan complex: each member of the filler
of a horn is a member of a face. -/
theorem kanComplex_fieldNonLevelPart (d : Index) :
    SSet.KanComplex (fieldNonLevelPart D d : SSet.{0}) :=
  kanComplex_of_sameFieldMember (fieldNonLevelPart D d) fun y h s U hU ↦ by
    obtain ⟨a, x, t, hx, hs⟩ := h s
    rw [memberAt_eq_of_sameMember hs.1]
    exact hx t U hU

/-- A simplex of bordisms with fields whose boundary consists of families without level pieces
has none over each face. -/
theorem hasNoLevelPiece_pullFamily_of_boundary {d : Index} {l : ℕ}
    {τ : (Δ[l] : SSet.{0}) ⟶ (fieldBord D).obj d}
    {σA : (∂Δ[l] : SSet.{0}) ⟶ (fieldNonLevelPart D d : SSet.{0})}
    (hστ : σA ≫ (fieldNonLevelPart D d).ι = (∂Δ[l]).ι ≫ τ) {a : SimplexCategory} (α : a ⟶ ⦋l⦌)
    (hα : ¬ Function.Surjective α.toOrderHom) :
    HasNoLevelPiece
      (pullFamily (Canon.TopologicalSimplex.map α) (SSet.yonedaEquiv τ).1) := by
  let z : (∂Δ[l] : SSet.{0}).obj (op a) := ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩
  have e : ((fieldBord D).obj d).map α.op (SSet.yonedaEquiv τ) = (σA.app (op a) z).1 := by
    have h := congrArg (fun g => g.app (op a) z) hστ
    refine Eq.trans ?_ h.symm
    exact ((app_stdSimplex τ (SSet.stdSimplex.objEquiv.symm α)).trans (by
      rw [Equiv.apply_symm_apply])).symm
  have e' := congrArg Sigma.fst ((pullField_map (b := ⦋l⦌) α (SSet.yonedaEquiv τ)).trans e)
  exact Eq.mpr (congrArg HasNoLevelPiece e') (σA.app (op a) z).2

/-- The inclusion of the bordisms with fields without level pieces is a weak equivalence. -/
theorem isWeakEquivalence_fieldNonLevelPart (d : Index) :
    IsWeakEquivalence (fieldNonLevelPart D d).ι := by
  have := kanComplex_fieldBord_obj D d
  have := kanComplex_fieldNonLevelPart (D := D) d
  refine isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) rfl fun l σA τ hστ => ?_
  let x : ((fieldBord D).obj d) _⦋l⦌ := SSet.yonedaEquiv τ
  have hbd : ∀ {a : SimplexCategory} (α : a ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      HasNoLevelPiece (pullFamily (Canon.TopologicalSimplex.map α) x.1) :=
    fun α hα => hasNoLevelPiece_pullFamily_of_boundary hστ α hα
  obtain ⟨C, hC0, hC⟩ := exists_gapBump_bound (x.1.intervals 0)
  obtain ⟨N, hN⟩ := Generic.exists_isChartBound (a := ⦋l⦌) x.1
  obtain ⟨μ, hμ, hsp⟩ := exists_spreads_boundary x.1 hbd
  obtain ⟨f, hf, hfb, ν, hν, hfsp⟩ := exists_profile (a := ⦋l⦌) hN.zero hN.total
    (ε := min (1 / (2 * C)) (μ / (4 * C))) (lt_min (by positivity) (by positivity))
  have hsmall : ∀ t s y, |gapBump (x.1.intervals 0) (t, s) * f y| ≤ 1 / 2 ∧
      |deriv (fun r => gapBump (x.1.intervals 0) (r, s)) t * f y| ≤ 1 / 2 := fun t s y => by
    have h₁ : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    have h₂ := (hfb y).trans (min_le_left _ _)
    constructor <;> rw [abs_mul, ← h₁] <;> refine mul_le_mul ?_ h₂ (abs_nonneg _) hC0.le
    · exact (abs_of_nonneg (gapBump_nonneg _ _)).trans_le (hC t s).1
    · exact (hC t s).2
  let F : TimeShear (x.1.intervals 0) N :=
    { amount := ContinuousMap.const _ 0
      profile := f
      contDiff := hf
      small := hsmall }
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (fieldBord D).obj d :=
    { app := fun L => ↾fun z => shearPullField (a := L.unop) F hN
        (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)) (edgeParam z.2)
      naturality := fun L L' g => ConcreteCategory.hom_ext _ _ fun z => by
        change shearPullField (a := L'.unop) F hN
            (Canon.TopologicalSimplex.map (g.unop ≫ SSet.stdSimplex.objEquiv z.1))
            (edgeParam ((Δ[1] : SSet.{0}).map g z.2)) =
          ((fieldBord D).obj d).map g (shearPullField (a := L.unop) F hN
            (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)) (edgeParam z.2))
        rw [edgeParam_map, Canon.TopologicalSimplex.map_comp]
        exact (pullField_shearPullField (σ := x) (a := L.unop) (c := L'.unop) F hN _ _
          (Canon.TopologicalSimplex.map g.unop)).symm.trans (pullField_map g.unop _) }
  have hG₀ : SSet.ι₀ ≫ G = τ := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z => by
    refine Eq.trans ?_ (app_stdSimplex τ z).symm
    refine (shearPullField_zero F hN _ fun s => edgeParam_ι₀ z s).trans ?_
    exact pullField_map (b := ⦋l⦌) (SSet.stdSimplex.objEquiv z) x
  have hlast : ∀ L (z : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      (∀ s, (edgeParam z.2 s : ℝ) = 1) →
        G.app L z ∈ (fieldNonLevelPart D d).obj L := fun L z hz => by
    refine hasNoLevelPiece_shearPull F hN _ _ fun s => ⟨ν, hν, ?_⟩
    rw [hz s]
    exact hfsp.pull (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1))
  have hside : ∀ L (z : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      z.1 ∈ (SSet.boundary l).obj L →
        G.app L z ∈ (fieldNonLevelPart D d).obj L := fun L z hz => by
    refine hasNoLevelPiece_shearPull F hN _ _ fun s => ⟨μ / 2, half_pos hμ, ?_⟩
    refine ((hsp (SSet.stdSimplex.objEquiv z.1) hz).shearedTime
      (σ := pullFamily (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)) x.1)
      (C := C) (ε := μ / (4 * C))
      (fun t s => (hC t _).1) (fun y => (hfb y).trans (min_le_right _ _))
      (edgeParam z.2 s).2).mono (le_of_eq ?_)
    field_simp
    ring
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (fieldNonLevelPart D d : SSet.{0}) :=
    Subfunctor.lift ((∂Δ[l]).ι ▷ _ ≫ G) (by
      rintro L - ⟨z, rfl⟩
      exact hside L _ z.1.2)
  let T : Δ[l] ⟶ (fieldNonLevelPart D d : SSet.{0}) := Subfunctor.lift (SSet.ι₁ ≫ G) (by
    rintro L - ⟨z, rfl⟩
    exact hlast L _ fun s => edgeParam_ι₁ z s)
  refine ⟨T, G, S, ?_, ?_, ?_, rfl, rfl⟩
  · rw [← cancel_mono (fieldNonLevelPart D d).ι]
    change SSet.ι₀ ≫ (∂Δ[l]).ι ▷ _ ≫ G = _
    rw [SSet.ι₀_comp_assoc, hG₀, ← hστ]
    simp [SSet.ι₁]
  · rw [← cancel_mono (fieldNonLevelPart D d).ι]
    change SSet.ι₁ ≫ (∂Δ[l]).ι ▷ _ ≫ G = (∂Δ[l]).ι ≫ SSet.ι₁ ≫ G
    rw [SSet.ι₁_comp_assoc]
  · rw [hG₀]
    simp [SSet.ι₁]

end CobordismLow.DimensionOne
