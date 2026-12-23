import Canon.CobordismLow.Structured.Proofs.One.Colour.Lift
import Canon.CobordismLow.Structured.Proofs.One.Open.Track

/-!
# Colours constant along components

Colours by singular simplices are discrete, so they are constant along the components of members
and along the sections of crossings which follow these through the parameters.  Hence evaluation is
injective on open bordisms coloured by singular simplices, and its values are the structures whose
colours are constant along each component of each member.

## Main definitions

* `CobordismLow.DimensionOne.IsColourConstant`: constancy of the colours along components.

## Main results

* `CobordismLow.DimensionOne.isColourConstant_recolourField`: evaluated colours are constant.
* `CobordismLow.DimensionOne.exists_recolourField_eval_eq`: constant colours are evaluated ones.
* `CobordismLow.DimensionOne.recolourField_eval_injective`: evaluation is injective.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {F : BordismFamily 1 m k a.len}

/-- The points of the family in the component of a member form a preconnected set. -/
theorem isPreconnected_componentPoints (s : Canon.TopologicalSimplex a.len)
    (e : Canon.Bordism.Ambient 1) :
    _root_.IsPreconnected
      {p : F.total | p.1.2 = s ∧ p.1.1 ∈ connectedComponentIn (memberAt F s) e} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert isPreconnected_connectedComponentIn.image (fun x ↦ (x, s))
    (Continuous.prodMk_left s).continuousOn using 1
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨⟨x', t'⟩, hp⟩, ⟨rfl, hx⟩, he⟩
    exact ⟨x', hx, he⟩
  · rintro ⟨x', hx, he⟩
    exact ⟨⟨(x', s), connectedComponentIn_subset (memberAt F s) e hx⟩, ⟨rfl, hx⟩, he⟩

/-- A continuous function with finitely many values on a component of a member is constant
there. -/
theorem eq_of_mem_component {Y : Type*} [TopologicalSpace Y] {T : Set Y} (hT : IsDiscrete T)
    {f : F.total → Y} (hf : Continuous f) {p q : F.total} (hpq : p.1.2 = q.1.2)
    (hq : q.1.1 ∈ connectedComponentIn (memberAt F p.1.2) p.1.1)
    (hfT : ∀ r : F.total, r.1.2 = p.1.2 →
      r.1.1 ∈ connectedComponentIn (memberAt F p.1.2) p.1.1 → f r ∈ T) :
    f p = f q :=
  (isPreconnected_componentPoints p.1.2 p.1.1).constant_of_mapsTo hT hf.continuousOn
    (fun r hr ↦ hfT r hr.1 hr.2) ⟨rfl, mem_connectedComponentIn p.2⟩ ⟨hpq.symm, hq⟩

variable {φ : Framing F.total} {s : Canon.TopologicalSimplex a.len} {q : Lists.Pt (k 0)}

/-- The path in a family that follows a crossing. -/
noncomputable def crossingPath (hq : IsCrossing F φ s q) :
    C(Canon.TopologicalSimplex a.len, F.total) where
  toFun t := ⟨crossingPos F t (transportPt F φ s t q), hq.transportPt.1⟩
  continuous_toFun := (continuous_crossingPos_transportPt hq).subtype_mk _

/-- The path of a crossing lies over the parameters. -/
theorem crossingPath_snd (hq : IsCrossing F φ s q) (t : Canon.TopologicalSimplex a.len) :
    (crossingPath hq t).1.2 = t :=
  rfl

/-- The path of a crossing starts at it. -/
theorem crossingPath_self (hq : IsCrossing F φ s q) : (crossingPath hq s).1 = crossingPos F s q :=
  congrArg (crossingPos F s) (transportPt_self q)

/-- A function to a discrete space is constant along components and along the paths of their
crossings. -/
theorem eq_crossingPath {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {f : F.total → Y}
    (hf : Continuous f) {p : F.total} (hq : IsCrossing F φ p.1.2 q)
    (hqp : (crossingPos F p.1.2 q).1 ∈ connectedComponentIn (memberAt F p.1.2) p.1.1)
    (t : Canon.TopologicalSimplex a.len) : f p = f (crossingPath hq t) := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  refine Eq.trans ?_ ((isPreconnected_range (crossingPath hq).continuous).constant
    hf.continuousOn (mem_range_self p.1.2) (mem_range_self t))
  exact eq_of_mem_component (T := univ) (isDiscrete_univ_iff.2 inferInstance) hf
    (crossingPath_snd hq p.1.2).symm (by rwa [crossingPath_self]) fun _ _ _ ↦ trivial

variable {P : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P] [TopologicalSpace P]

/-- In each member the points of one component have colours in one orbit. -/
def IsColourConstant [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]
    (σ : StructuredFamily (fieldStructure (structureClassType 1 P)) m k a) : Prop :=
  ∀ s e e' (he : (e, s) ∈ σ.1.total) (he' : (e', s) ∈ σ.1.total),
    e' ∈ connectedComponentIn (memberAt σ.1 s) e →
    ∃ u v v',
      TangentField.value (D := structureClassType 1 P) σ.2 ⟨(e, s), he⟩ = Quotient.mk _ (u, v) ∧
      TangentField.value (D := structureClassType 1 P) σ.2 ⟨(e', s), he'⟩ = Quotient.mk _ (u, v')

variable [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- Colours read against a framing are constant along the components of a member which occurs in a
family with constant colours. -/
theorem colour_eq_of_sameFieldMember [T1Space P] {u : C(F.total, P)} {b : SimplexCategory}
    {y : StructuredFamily (fieldStructure (structureClassType 1 P)) m k b}
    (hy : IsColourConstant y) {p r : F.total} {t : Canon.TopologicalSimplex b.len}
    (hs : StructuredFamily.SameFieldMember (D := structureClassType 1 P)
      ⟨F, colouredField φ u⟩ p.1.2 y t)
    (hpr : p.1.2 = r.1.2)
    (hr : r.1.1 ∈ connectedComponentIn (memberAt F p.1.2) p.1.1) : u p = u r := by
  refine eq_of_mem_component (T := MulAction.orbit (Matrix.orthogonalGroup (Fin 1) ℝ) (u p))
    (Set.Finite.isDiscrete (Set.finite_range _)) u.continuous hpr hr fun x hx hxc ↦ ?_
  obtain ⟨⟨e, t'⟩, he⟩ := p
  obtain ⟨⟨e', t''⟩, he'⟩ := x
  obtain rfl : t'' = t' := hx
  have hmem : memberAt F t'' = memberAt y.1 t := Set.ext fun e ↦ hs.1.mem_total_iff e
  have hx₁ := (hs.1.mem_total_iff e).1 he
  have hx₁' := (hs.1.mem_total_iff e').1 he'
  obtain ⟨w, v, v', h₁, h₂⟩ := hy t e e' hx₁ hx₁' (hmem ▸ hxc)
  obtain ⟨g, hg, -⟩ := Quotient.exact ((hs.2 e he hx₁).trans h₁)
  obtain ⟨g', hg', -⟩ := Quotient.exact ((hs.2 e' he' hx₁').trans h₂)
  exact ⟨g'⁻¹ * g, by
    change (g'⁻¹ * g) • u ⟨(e, t''), he⟩ = u ⟨(e', t''), he'⟩
    rw [mul_smul, hg, inv_smul_eq_iff]
    exact hg'.symm⟩

/-- Constant colours read against a framing are constant. -/
theorem colour_eq_of_isColourConstant [T1Space P] {u : C(F.total, P)}
    (h : IsColourConstant (P := P) ⟨F, colouredField φ u⟩) {p r : F.total} (hpr : p.1.2 = r.1.2)
    (hr : r.1.1 ∈ connectedComponentIn (memberAt F p.1.2) p.1.1) : u p = u r :=
  colour_eq_of_sameFieldMember h ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
    hpr hr

/-- Colours by singular simplices are constant once evaluated. -/
theorem isColourConstant_recolourField (φ : Framing F.total) (c : C(F.total, SingColour P a)) :
    IsColourConstant (recolourField SingColour.eval SingColour.continuous_eval
      (⟨F, colouredField φ c⟩ :
        StructuredFamily (fieldStructure (structureClassType 1 (SingColour P a))) m k a)) := by
  intro s e e' he he' hc
  have h : c ⟨(e, s), he⟩ = c ⟨(e', s), he'⟩ :=
    eq_of_mem_component (p := ⟨(e, s), he⟩) (q := ⟨(e', s), he'⟩) (T := univ)
      (isDiscrete_univ_iff.2 inferInstance) c.continuous rfl hc fun _ _ _ ↦ trivial
  refine ⟨c ⟨(e, s), he⟩ s, φ.vec ⟨(e, s), he⟩, φ.vec ⟨(e', s), he'⟩, rfl, ?_⟩
  rw [h]
  rfl

/-- A structure with constant colours on a family without compact pieces is the evaluation of
colours by singular simplices: those traced along the crossings. -/
theorem exists_recolourField_eval_eq [T1Space P] (hσ : HasNoCompactPiece F) (φ : Framing F.total)
    (u : C(F.total, P)) (hc : IsColourConstant (P := P) ⟨F, colouredField φ u⟩) :
    ∃ c : C(F.total, SingColour P a),
      recolourField SingColour.eval SingColour.continuous_eval
          (⟨F, colouredField φ c⟩ :
            StructuredFamily (fieldStructure (structureClassType 1 (SingColour P a))) m k a) =
        ⟨F, colouredField φ u⟩ := by
  choose q hq hqp using fun p : F.total ↦ exists_isCrossing_mem_component hσ φ p.2
  let c : F.total → SingColour P a := fun p ↦ u.comp (crossingPath (hq p))
  have hcc : Continuous c := by
    refine ((IsLocallyConstant.iff_eventually_eq c).2 fun p ↦ ?_).continuous
    filter_upwards [eventually_mem_component hσ φ p (hq p) (hqp p)] with r hr
    refine DFunLike.ext _ _ fun t ↦ ?_
    refine colour_eq_of_isColourConstant hc (crossingPath_snd _ t) ?_
    have hpr := (hq p).transportPt (t := r.1.2)
    have hm := (mem_component_transportPt_iff hσ (hq r) hpr t).2 (by
      rw [← connectedComponentIn_eq (hqp r)]
      exact hr)
    rw [(hq p).transportPt_trans] at hm
    exact hm
  refine ⟨⟨c, hcc⟩, StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_⟩
  refine congrArg (fun x ↦ Quotient.mk (structureClassSetoid P) (x, φ.vec ⟨p, hp'⟩)) ?_
  refine (colour_eq_of_isColourConstant hc (p := ⟨p, hp⟩) (crossingPath_snd _ p.2).symm ?_).symm
  rw [crossingPath_self]
  exact hqp ⟨p, hp⟩

/-- Evaluation of colours by singular simplices is injective on families without compact
pieces. -/
theorem recolourField_eval_injective (hF : HasNoCompactPiece F) (φ : Framing F.total)
    (c : C(F.total, SingColour P a))
    (z' : StructuredFamily (fieldStructure (structureClassType 1 (SingColour P a))) m k a)
    (h : recolourField SingColour.eval SingColour.continuous_eval
        (⟨F, colouredField φ c⟩ :
          StructuredFamily (fieldStructure (structureClassType 1 (SingColour P a))) m k a) =
      recolourField SingColour.eval SingColour.continuous_eval z') :
    (⟨F, colouredField φ c⟩ :
      StructuredFamily (fieldStructure (structureClassType 1 (SingColour P a))) m k a) = z' := by
  obtain ⟨F', ψ'⟩ := z'
  obtain rfl : F = F' := congrArg Sigma.fst h
  have hval : ∀ p : F.total, Quotient.mk (structureClassSetoid P) (c p p.1.2, φ.vec p) =
      mapClassColour (SingColour.eval p.1.2)
        (TangentField.value (D := structureClassType 1 (SingColour P a)) ψ' p) := fun p ↦
    StructuredFamily.value_congr h p.2 p.2
  obtain ⟨c', rfl⟩ := exists_continuous_colour ψ' φ fun p ↦ by
    obtain ⟨⟨x, v⟩, hx⟩ := Quotient.exists_rep
      (TangentField.value (D := structureClassType 1 (SingColour P a)) ψ' p)
    have e := hval p
    rw [← hx] at e
    obtain ⟨g, -, hg⟩ := Quotient.exact e
    refine ⟨g⁻¹ • x, hx.symm.trans (Quotient.sound ⟨g⁻¹, rfl, ?_⟩)⟩
    change frameSMul g⁻¹ v = φ.vec p
    rw [← show frameSMul g (φ.vec p) = v from hg, ← frameSMul_mul, inv_mul_cancel, frameSMul_one]
  have hev : ∀ p : F.total, c p p.1.2 = c' p p.1.2 := fun p ↦
    colour_ext (φ.linearIndependent p) (hval p)
  obtain rfl : c = c' := ContinuousMap.ext fun p ↦ DFunLike.ext _ _ fun t ↦ by
    obtain ⟨q, hq, hqp⟩ := exists_isCrossing_mem_component hF φ p.2
    rw [eq_crossingPath c.continuous hq hqp t, eq_crossingPath c'.continuous hq hqp t]
    exact hev (crossingPath hq t)
  rfl

end CobordismLow.DimensionOne
