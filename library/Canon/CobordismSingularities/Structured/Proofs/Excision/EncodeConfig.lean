import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Configurations
import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeMembers
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeCollar
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeMembers
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRegular

/-!
# Encoded bordisms with structured singularities are configurations

The stand-ins, the mirror symmetry, the supports and the frames are those of the doubles; the
identifications of the walls become regular walls, translated near the corners of the links, and
the collars become exact collars.  So the members of a tuple form a family of configurations.

## Main definitions

* `CobordismSingularities.Structured.Excision.encodeConfig X hk hf`: the encoding, into
  configurations.

## Main results

* `CobordismSingularities.Structured.Excision.isConfigFamily_encMembers`: the members of a tuple
  form a family of configurations.
* `CobordismSingularities.Structured.Excision.isConfig_encodeFields`: encoded bordisms are
  configurations.
* `CobordismSingularities.Structured.Excision.mem_strata_encodeFields`: their strata.
-/

open CategoryTheory Set Filter HigherBord Canon Canon.Bordism
open CobordismLow
open CobordismSingularities.Excision (fold coordPart)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : StructuredShape n k}

/-- Folding the coordinates of a point of the stratum `j` is continuous. -/
theorem continuous_foldedPoint (j : ℕ) :
    Continuous fun x : Canon.Bordism.Ambient n × ExtSimplex l ↦
      ((fold (k - j) (coordPart n x.1.1), x.1.2, x.2) : TotalInf n l) := by
  refine (continuous_pi fun p ↦ ?_).prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hc : Continuous fun x : Canon.Bordism.Ambient n × ExtSimplex l ↦ x.1.1 (n + 2 + p) :=
    (continuous_apply _).comp continuous_fst.fst
  by_cases hp : p < k - j
  · simp only [fold, coordPart, if_pos hp]
    exact hc.abs
  · simp only [fold, coordPart, if_neg hp]
    exact hc

/-- The walls of encoded members are regular. -/
theorem hasWalls_encMembers (hk : k ≤ n) (p : X.Tuple m K l) :
    HasWalls (encMembers hk p) := fun β i j ↦
  (isRegularWalls_tuple p β i j).comap (continuous_foldedPoint (i.succ : ℕ))
    fun _ ⟨hmem, r, hr, hfr, hw⟩ ↦ ⟨r, (isRepAt_of_value_eq hk hmem hr).2, hfr, hw⟩

/-- **The members of a tuple form a family of configurations.** -/
theorem isConfigFamily_encMembers (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    (p : X.Tuple m K l) : IsConfigFamily (encMembers hk p) :=
  ⟨isFieldMemberFamily_encMembers hk p, isConfigMember_encMembers hk hf p,
    hasWalls_encMembers hk p, hasTranslations_encMembers hk hf p,
    hasCollars_encMembers hk hf p⟩

/-- **The strata of an encoded bordism**: the points of its graphs with their representatives. -/
theorem mem_strata_encodeFields (hk : k ≤ n) (p : X.Tuple m K a.len) (β : Fin m)
    (z : Point n a.len × ConfigValue (ofShape X)) :
    z ∈ strata (encodeFields hk p) β ↔ ∃ (j : Fin (k + 1)) (r : StratumRep (ofShape X) j),
      z.2 = mkValue j r ∧ IsRepAt p β j (z.1.1.1, z.1.1.2, stdToExt z.1.2) r := by
  rw [mem_strata_iff, fieldMembers_encodeFields]
  exact mem_memberStrata_encMembers hk _ _

/-- **Encoded bordisms are configurations.** -/
theorem isConfig_encodeFields (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    (p : X.Tuple m K a.len) : IsConfig (encodeFields hk p) := by
  rw [isConfig_iff_isConfigFamily, fieldMembers_encodeFields]
  exact (isConfigFamily_encMembers hk hf p).comp (stdIncl a.len)

variable (X) in
/-- **The encoding, into configurations.** -/
def encodeConfig (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α) :
    Functor.uncurry.obj X.bord ⟶ (configSub (ofShape X)).toDiagram :=
  Local.Sub.lift (encode X hk) (configSub (ofShape X)) fun p ↦ isConfig_encodeFields hk hf p

end CobordismSingularities.Structured.Excision
