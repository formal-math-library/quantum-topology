import Canon.CobordismLow.Structured.Proofs.One.Circles.NonLevel
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Valid
import Canon.CobordismLow.Structured.Proofs.One.Colour.Kan
import Canon.CobordismLow.Structured.Proofs.One.Open.Lift

/-!
# Evaluation of the colours is a weak equivalence

An open structured family is given by a framing and colours, and its members contract along the
framing component by component.  Moving only the colours along this contraction deforms the family,
through structures on the same manifolds, to one with constant colours, and fixes colours which are
constant already.  Those are the evaluations of colours by singular simplices, so evaluation is a
weak equivalence.

## Main definitions

* `CobordismLow.DimensionOne.deformColour`: pullbacks of a family with deformed colours.

## Main results

* `CobordismLow.DimensionOne.isWeakEquivalence_evalColours`, `isLocal_evalColours`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace CobordismLow.DimensionOne

open Local

variable {P : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P] [TopologicalSpace P]
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  {m : ℕ} {k : Fin 1 → ℕ} {a b c : SimplexCategory} {F : BordismFamily 1 m k b.len}

/-- A structured family without compact pieces is given by a framing and colours. -/
theorem exists_colouredField (hF : HasNoCompactPiece F)
    (ψ : TangentField (structureClassType 1 P) F.total) :
    ∃ (φ : Framing F.total) (u : C(F.total, P)), ψ = colouredField φ u :=
  let ⟨φ, u, h⟩ := exists_framing_colour hF ψ
  ⟨φ, u, TangentField.ext (funext h)⟩

/-- A pullback of a family without compact pieces has none. -/
theorem hasNoCompactPiece_pullFamily (hF : HasNoCompactPiece F)
    (v : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) :
    HasNoCompactPiece (pullFamily v F) := fun s U hU ↦ by
  rw [memberAt_pullFamily]
  exact hF (v s) U hU

/-- A pullback of a family with deformed colours. -/
def deformColour (φ : Framing F.total) (U : C(unitInterval × F.total, P))
    (v : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure (structureClassType 1 P)) m k a :=
  let ψ : TangentField (structureClassType 1 P) (pullFamily v F).total :=
    { value := fun p ↦ Quotient.mk _ (U (r p.1.2, pullPoint v F p), φ.vec (pullPoint v F p))
      continuous_value := continuous_quotient_mk'.comp ((U.continuous.comp
        ((r.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_pullPoint v F))).prodMk (φ.continuous_vec.comp (continuous_pullPoint v F)))
      isAdmissible := fun p ↦ by
        rw [show verticalTangent (pullFamily v F).total p.1 =
            verticalTangent F.total (p.1.1, v p.1.2) by
          simp only [verticalTangent, fibre_total_pullFamily]]
        exact isAdmissible_mk _ (φ.linearIndependent _) (φ.span_eq (pullPoint v F p)) }
  ⟨pullFamily v F, ψ⟩

/-- A pullback of deformed colours is one of them. -/
theorem pullField_deformColour (φ : Framing F.total) (U : C(unitInterval × F.total, P))
    (v : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (r : C(Canon.TopologicalSimplex a.len, unitInterval))
    (w : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)) :
    pullField w (deformColour φ U v r) = deformColour φ U (v.comp w) (r.comp w) :=
  rfl

variable {d : Index}

/-- The open bordisms with constant colours include by a weak equivalence into all open bordisms
with structures. -/
theorem isWeakEquivalence_constantColourPart [T1Space P] (d : Index)
    (h : constantColourPart P d ≤ (openFieldSub (structureClassType 1 P)).set d) :
    IsWeakEquivalence (Subfunctor.homOfLe h) := by
  let B := (openFieldSub (structureClassType 1 P)).set d
  let incl : (constantColourPart P d : SSet.{0}) ⟶ (B : SSet.{0}) := Subfunctor.homOfLe h
  have := kanComplex_openFieldBord (structureClassType 1 P) d
  have : SSet.KanComplex (B : SSet.{0}) := this
  have := kanComplex_constantColourPart (P := P) d
  refine isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) rfl fun l σA τ hστ ↦ ?_
  let x : (B : SSet.{0}) _⦋l⦌ := SSet.yonedaEquiv τ
  obtain ⟨φ, u, hu⟩ := exists_colouredField (b := ⦋l⦌) x.2 x.1.2
  obtain ⟨T, hT, hT0, -, hTc, hT1⟩ := exists_track x.2 φ
  let U : C(unitInterval × x.1.1.total, P) := u.comp T
  have hbd : ∀ {a : SimplexCategory} (α : a ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      IsColourConstant (pullField (Canon.TopologicalSimplex.map α) x.1) := fun {a} α hα ↦ by
    let z : (∂Δ[l] : SSet.{0}).obj (op a) := ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩
    have e : (B : SSet.{0}).map α.op x = incl.app (op a) (σA.app (op a) z) := by
      have h := congrArg (fun g ↦ g.app (op a) z) hστ
      refine Eq.trans ?_ h.symm
      exact ((app_stdSimplex τ (SSet.stdSimplex.objEquiv.symm α)).trans (by
        rw [Equiv.apply_symm_apply])).symm
    have e' := (pullField_map (b := ⦋l⦌) α x.1).trans (congrArg Subtype.val e)
    exact Eq.mpr (congrArg IsColourConstant e') (σA.app (op a) z).2.2
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    { app := fun L ↦ ↾fun z ↦ ⟨deformColour (a := L.unop) φ U
          (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)) (edgeParam z.2),
        hasNoCompactPiece_pullFamily x.2 _⟩
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
        change deformColour (a := L'.unop) φ U
            (Canon.TopologicalSimplex.map (g.unop ≫ SSet.stdSimplex.objEquiv z.1))
            (edgeParam ((Δ[1] : SSet.{0}).map g z.2)) =
          ((fieldBord (structureClassType 1 P)).obj d).map g (deformColour (a := L.unop) φ U
            (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)) (edgeParam z.2))
        rw [edgeParam_map, Canon.TopologicalSimplex.map_comp]
        exact (pullField_deformColour (a := L.unop) (c := L'.unop) φ U _ _
          (Canon.TopologicalSimplex.map g.unop)).symm.trans (pullField_map g.unop _)) }
  have hG₀ : SSet.ι₀ ≫ G = τ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (app_stdSimplex τ z).symm
    refine Subtype.ext ?_
    refine Eq.trans ?_ (pullField_map (b := ⦋l⦌) (SSet.stdSimplex.objEquiv z) x.1)
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    change _ = TangentField.value (D := structureClassType 1 P) x.1.2 _
    rw [hu]
    refine congrArg (fun w ↦ Quotient.mk (structureClassSetoid P) (w, _)) (congrArg u ?_)
    have e : edgeParam ((SSet.ι₀ : (Δ[l] : SSet.{0}) ⟶ _).app L z).2 p.2 = 0 :=
      Subtype.ext (edgeParam_ι₀ z p.2)
    exact (congrArg (fun r ↦ T (r, _)) e).trans (hT0 _)
  have hlast : ∀ L (z : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      (∀ s, (edgeParam z.2 s : ℝ) = 1) → (G.app L z).1 ∈ (constantColourPart P d).obj L :=
    fun L z hz ↦ ⟨(G.app L z).2, fun s e e' he he' hc ↦ by
      set v := Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)
      let p : x.1.1.total := pullPoint v x.1.1 ⟨(e, s), he⟩
      let p' : x.1.1.total := pullPoint v x.1.1 ⟨(e', s), he'⟩
      refine ⟨U (1, p), φ.vec p, φ.vec p', ?_, ?_⟩
      · exact congrArg (fun r ↦ Quotient.mk (structureClassSetoid P) (U (r, p), φ.vec p))
          (Subtype.ext (hz s))
      · have hc' : e' ∈ connectedComponentIn (memberAt x.1.1 (v s)) e :=
          memberAt_pullFamily v x.1.1 s ▸ hc
        rw [show U (1, p) = U (1, p') from congrArg u (hT1 p p' rfl hc')]
        exact congrArg (fun r ↦ Quotient.mk (structureClassSetoid P) (U (r, p'), φ.vec p'))
          (Subtype.ext (hz s))⟩
  have hside : ∀ L (z : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      z.1 ∈ (SSet.boundary l).obj L → (G.app L z).1 ∈ (constantColourPart P d).obj L :=
    fun L z hz ↦ ⟨(G.app L z).2, fun s e e' he he' hc ↦ by
      set v := Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)
      let p : x.1.1.total := pullPoint v x.1.1 ⟨(e, s), he⟩
      let p' : x.1.1.total := pullPoint v x.1.1 ⟨(e', s), he'⟩
      have hc' : e' ∈ connectedComponentIn (memberAt x.1.1 (v s)) e :=
        memberAt_pullFamily v x.1.1 s ▸ hc
      -- on the boundary the colours are constant along the components
      have hfix : ∀ {q q' : x.1.1.total}, q.1.2 = v s → q'.1.2 = v s →
          q'.1.1 ∈ connectedComponentIn (memberAt x.1.1 (v s)) q.1.1 → u q = u q' := by
        intro q q' hq hq' hqq
        refine colour_eq_of_sameFieldMember (φ := φ) (t := s)
          (hbd (SSet.stdSimplex.objEquiv z.1) hz) ?_ (hq.trans hq'.symm) (hq ▸ hqq)
        rw [hq, ← hu]
        exact (sameFieldMember_pullField v x.1 s).symm
      refine ⟨U (edgeParam z.2 s, p), φ.vec p, φ.vec p', rfl, ?_⟩
      rw [show U (edgeParam z.2 s, p) = U (edgeParam z.2 s, p') from ?_]
      · rfl
      · refine hfix (hT _) (hT _) ?_
        have h₁ := hTc (edgeParam z.2 s) p
        have h₂ := hTc (edgeParam z.2 s) p'
        exact ((connectedComponentIn_eq h₁).symm.trans (connectedComponentIn_eq hc')).symm.subset
          h₂⟩
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (constantColourPart P d : SSet.{0}) :=
    Subfunctor.lift ((∂Δ[l]).ι ▷ _ ≫ G ≫ B.ι) (by
      rintro L - ⟨z, rfl⟩
      exact hside L _ z.1.2)
  let L₁ : Δ[l] ⟶ (constantColourPart P d : SSet.{0}) :=
    Subfunctor.lift (SSet.ι₁ ≫ G ≫ B.ι) (by
      rintro L - ⟨z, rfl⟩
      exact hlast L _ fun s ↦ edgeParam_ι₁ z s)
  refine ⟨L₁, G, S, ?_, ?_, ?_, rfl, rfl⟩
  · rw [← cancel_mono (constantColourPart P d).ι]
    change SSet.ι₀ ≫ (∂Δ[l]).ι ▷ _ ≫ G ≫ B.ι = _
    rw [SSet.ι₀_comp_assoc, reassoc_of% hG₀, ← reassoc_of% hστ]
    simp [SSet.ι₁, B]
  · rw [← cancel_mono (constantColourPart P d).ι]
    change SSet.ι₁ ≫ (∂Δ[l]).ι ▷ _ ≫ G ≫ B.ι = (∂Δ[l]).ι ≫ SSet.ι₁ ≫ G ≫ B.ι
    rw [SSet.ι₁_comp_assoc]
  · rw [hG₀]
    simp [SSet.ι₁]

/-- Evaluation of colours by singular simplices is levelwise a weak equivalence. -/
theorem isWeakEquivalence_evalColours [T1Space P] (d : Index) :
    IsWeakEquivalence ((evalColours P).app d) := by
  have hle : constantColourPart P d ≤ (openFieldSub (structureClassType 1 P)).set d :=
    fun L σ hσ ↦ hσ.1
  let f := (evalColours P).app d ≫ ((openFieldSub (structureClassType 1 P)).set d).ι
  let e : (diagonal.obj (singColours P)).obj d ⟶ (constantColourPart P d : SSet.{0}) :=
    Subfunctor.lift f (by
      rintro L - ⟨⟨⟨F, ψ⟩, hF⟩, rfl⟩
      obtain ⟨φ, c, rfl⟩ := exists_colouredField (F := F) (b := L.unop) hF ψ
      exact ⟨hF, isColourConstant_recolourField φ c⟩)
  have : IsIso e := by
    have : ∀ L, IsIso (e.app L) := fun L ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun z z' h ↦ ?_, fun σ ↦ ?_⟩
      · obtain ⟨⟨F, ψ⟩, hF⟩ := z
        obtain ⟨φ, c, rfl⟩ := exists_colouredField (F := F) (b := L.unop) hF ψ
        exact Subtype.ext (recolourField_eval_injective hF φ c z'.1
          (congrArg Subtype.val h))
      · obtain ⟨⟨F, ψ⟩, hF, hc⟩ := σ
        obtain ⟨φ, u, rfl⟩ := exists_colouredField (F := F) (b := L.unop) hF ψ
        obtain ⟨c, hz⟩ := exists_recolourField_eval_eq hF φ u hc
        exact ⟨⟨⟨F, colouredField φ c⟩, hF⟩, Subtype.ext hz⟩
    exact NatIso.isIso_of_isIso_app _
  have he : (evalColours P).app d = e ≫ Subfunctor.homOfLe hle := rfl
  rw [he]
  exact (IsWeakEquivalence.of_isIso e).comp (isWeakEquivalence_constantColourPart d hle)

/-- Evaluation of colours by singular simplices is local. -/
theorem isLocal_evalColours [T1Space P] : IsLocal (evalColours P) :=
  isLocal_of_levelwise fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_evalColours d)

end CobordismLow.DimensionOne
