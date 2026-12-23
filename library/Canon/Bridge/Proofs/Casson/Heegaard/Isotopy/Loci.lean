/-
Isotopies and meetings of the irreducible loci of a surface and of two handlebodies.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Meetings
import Canon.Bridge.Proofs.Casson.Heegaard.LocusQuotient

/-!
# Isotopies of the loci of a splitting

Let a group have standard generators and map to two groups with free bases, such that the images
of the generators, written in the bases, are a splitting pair of word families.  The restriction
maps of the irreducible loci are then restriction of tuples along the words, so the results on
class maps apply: the images meet in a compact set, an isotopy of the surface locus is induced by an
equivariant isotopy of tuples and conversely, and transverse images meet finitely often.

## Main definitions

* `Casson.HeegaardLift.generatorWords`: the images of standard generators in a free basis.
* `Casson.HeegaardLift.handlebodyClass`: the class of an irreducible tuple for a free basis.

## Main results

* `Casson.HeegaardLift.isCompact_range_inter_loci`
* `Casson.HeegaardLift.finite_meetings_loci`
* `Casson.HeegaardLift.apply_handlebodyClass`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open SU2Rep HeegaardLocus
open Canon.CassonHeegaard (SUTwoTuple IsIrreducibleTuple IsSplittingPair surfaceRepresentations
  handlebodyImage conjugate)

variable {Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂] {g : ℕ} {a b : Fin g → Γ}

/-- The images of the letters of the surface, written in a free basis. -/
def generatorWords (a b : Fin g → Γ) (c : FreeGroupBasis (Fin g) G) (j : Γ →* G)
    (k : Fin g × Fin 2) : FreeGroup (Fin g) :=
  c.repr (j (HeegaardSign.letters a b k))

/-- The class of the representation with given irreducible values on a free basis. -/
def handlebodyClass (c : FreeGroupBasis (Fin g) G)
    (u : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u}) : irreducibleLocus G :=
  tupleClass c ⟨u.1, (isIrreducibleValues_freeGroupBasis_iff c u.1).2 u.2⟩

/-- A free basis generates. -/
theorem surjective_lift_freeGroupBasis (c : FreeGroupBasis (Fin g) G) :
    Surjective (FreeGroup.lift c) := by
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
  exact closure_range_freeGroupBasis c

/-- An element is the product of its word in the basis. -/
theorem lift_repr (c : FreeGroupBasis (Fin g) G) (x : G) : FreeGroup.lift c (c.repr x) = x := by
  obtain ⟨w, rfl⟩ := surjective_lift_freeGroupBasis c x
  have h : (c.repr : G →* FreeGroup (Fin g)).comp (FreeGroup.lift c) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by simp [FreeGroupBasis.repr_apply_coe]
  exact congrArg _ (DFunLike.congr_fun h w)

/-- The class depends continuously on the tuple. -/
theorem continuous_handlebodyClass (c : FreeGroupBasis (Fin g) G) :
    Continuous (handlebodyClass c) :=
  (continuous_tupleClass (surjective_lift_freeGroupBasis c)).comp
    (continuous_subtype_val.subtype_mk _)

/-- Every class is the class of a tuple. -/
theorem surjective_handlebodyClass (c : FreeGroupBasis (Fin g) G) :
    Surjective (handlebodyClass c) := by
  rintro ⟨_, ρ, rfl, hirr⟩
  exact ⟨⟨fun k => ρ (c k),
    (isIrreducibleValues_freeGroupBasis_iff c _).1 ⟨ρ, fun _ => rfl, hirr⟩⟩,
    tupleClass_eq (surjective_lift_freeGroupBasis c) _ _ fun _ => rfl⟩

/-- Conjugate tuples have one class. -/
theorem handlebodyClass_eq_of_conjugate (c : FreeGroupBasis (Fin g) G)
    (u v : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u})
    (k : Matrix.specialUnitaryGroup (Fin 2) ℂ) (h : conjugate k u.1 = v.1) :
    handlebodyClass c u = handlebodyClass c v :=
  (tupleClass_eq_iff (surjective_lift_freeGroupBasis c) _ _).2 ⟨k, h⟩

/-- A restriction map sends the class of a tuple to the class of its restriction along the
words. -/
theorem apply_handlebodyClass (hab : IsStandardGenerators a b) (c : FreeGroupBasis (Fin g) G)
    {j : Γ →* G}
    (hw : handlebodyImage (generatorWords a b c j) ⊆ surfaceRepresentations g)
    {r : irreducibleLocus G → irreducibleLocus Γ}
    (hr : ∀ x, RepSpace.IsRestriction j x.1 (r x).1)
    (u : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u}) :
    r (handlebodyClass c u) = surfaceClass hab (restrictionRep hw u) := by
  set u' : {x : SUTwoTuple (Fin g) // IsIrreducibleValues c x} :=
    ⟨u.1, (isIrreducibleValues_freeGroupBasis_iff c u.1).2 u.2⟩
  have h := eq_mk_of_isRestriction (ρ := tupleRep c u') (hr (handlebodyClass c u))
  have hmem : RepSpace.mk ((tupleRep c u').comp j) ∈ irreducibleLocus Γ :=
    h ▸ (r (handlebodyClass c u)).2
  rw [surfaceClass_eq hab hmem (restrictionRep hw u) fun k => ?_]
  · exact Subtype.ext h
  · show tupleRep c u' (j (HeegaardSign.letters a b k)) =
      FreeGroup.lift u.1 (generatorWords a b c j k)
    conv_lhs => rw [← lift_repr c (j (HeegaardSign.letters a b k))]
    exact tupleRep_lift u' _

variable [HasTraceCharts Γ (6 * g - 6)] (hab : IsStandardGenerators a b)
  {c₁ : FreeGroupBasis (Fin g) G₁} {c₂ : FreeGroupBasis (Fin g) G₂} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  (hp : IsSplittingPair (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂))
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
  (hr₁ : ∀ x, RepSpace.IsRestriction j₁ x.1 (r₁ x).1)
  (hr₂ : ∀ x, RepSpace.IsRestriction j₂ x.1 (r₂ x).1)

include hab hp hr₁ hr₂

/-- The images of the loci of the two handlebodies meet in a compact set. -/
theorem isCompact_range_inter_loci : IsCompact (range r₁ ∩ range r₂) :=
  (isClassMap_surfaceClass hab).isCompact_range_inter hp
    (apply_handlebodyClass hab c₁ hp.handlebodyImage_left_subset hr₁)
    (apply_handlebodyClass hab c₂ hp.handlebodyImage_right_subset hr₂)
    (surjective_handlebodyClass c₁) (surjective_handlebodyClass c₂)

/-- Transverse images, after a compactly supported isotopy, meet finitely often. -/
theorem finite_meetings_loci [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
    {ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂) :
    {p : irreducibleLocus G₁ × irreducibleLocus G₂ | ψ 1 (r₁ p.1) = r₂ p.2}.Finite :=
  (isClassMap_surfaceClass hab).finite_meetings hp
    (apply_handlebodyClass hab c₁ hp.handlebodyImage_left_subset hr₁)
    (apply_handlebodyClass hab c₂ hp.handlebodyImage_right_subset hr₂)
    (surjective_handlebodyClass c₁) (continuous_handlebodyClass c₁)
    (surjective_handlebodyClass c₂) (continuous_handlebodyClass c₂)
    (handlebodyClass_eq_of_conjugate c₂) (by omega) (contMDiff_of_isRestriction hr₁)
    (contMDiff_of_isRestriction hr₂) hψ ht

end Casson.HeegaardLift

end
