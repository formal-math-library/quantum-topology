import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeStrata
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeWalls

/-!
# Encoded members satisfy the conditions of configurations

The stand-ins, the mirror symmetry, the supports and the frames of an encoded member are those of
the doubles, its walls are the wall maps over its points, and near the corners of the links these
move with the radial coordinate.

## Main results

* `CobordismSingularities.Structured.Excision.isConfigMember_encMembers`: the members.
* `CobordismSingularities.Structured.Excision.hasTranslations_encMembers`: the translations.
-/

open Bundle Set Filter HigherBord Canon Canon.Bordism
open CobordismLow
open CobordismSingularities.Excision (fold fold_eq_self coordPart liftVector IsStandIn timeBox
  liftVector_mem_paramTangent foldPre)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p : X.Tuple m K l} {β : Fin m}

/-- Every representative of the value at a point of a part is one over the folded point. -/
theorem isRepAt_of_value_eq (hk : k ≤ n) {s : ExtSimplex l} {e : Canon.Bordism.Ambient n}
    (he : e ∈ (encMembers hk p s).base.part β) {j : Fin (k + 1)}
    {r : StratumRep (ofShape X) j} (hv : (encMembers hk p s).value e = some (mkValue j r)) :
    IsStandIn n j e.1 ∧ IsRepAt p β j (fold (k - (j : ℕ)) (coordPart n e.1), e.2, s) r := by
  obtain ⟨j', r', heq, hst, hr⟩ := exists_isRepAt_of_mem_part hk he hv
  obtain rfl : j = j' := congrArg Sigma.fst heq
  obtain ⟨g, rfl⟩ := mkValue_eq_iff.1 heq
  exact ⟨hst, hr.smul g⟩

/-- The lifts of the vectors of a representative at a point of the orthant are tangent to the
member. -/
theorem liftVector_vec_mem (hk : k ≤ n) {s : ExtSimplex l} {e : Canon.Bordism.Ambient n}
    {j : Fin (k + 1)} {r : StratumRep (ofShape X) j} (hst : IsStandIn n j e.1)
    (hpos : ∀ x < k - (j : ℕ), 0 ≤ coordPart n e.1 x)
    (hr : IsRepAt p β j (fold (k - (j : ℕ)) (coordPart n e.1), e.2, s) r) (d : Fin n) :
    liftVector (r.vec d) ∈
      Submodule.span ℝ (tangentConeAt ℝ (encMembers hk p s).base.union e) := by
  rw [fold_eq_self hpos] at hr
  obtain ⟨R, τ, -, hsym, hG⟩ := exists_bundleDouble (p.2.1 j)
  have hu := hr.1.mono (subset_iUnion (fun β ↦ p.strata j β) β)
  have hdbl := toInf_image_eq_foldPre hsym hG
  obtain ⟨y, hy, hyq⟩ : (coordPart n e.1, e.2, s) ∈ Total.toInf '' τ.M := by
    rw [hdbl]
    obtain ⟨z, hz, hzq, -⟩ := hu.1
    exact ⟨z, hz, hzq.trans (Prod.ext (fold_eq_self hpos).symm rfl)⟩
  obtain ⟨w, hw, hwd⟩ := hu.exists_vertical hG hyq d
  have h := liftVector_mem_paramTangent (G := fun j β ↦ p.strata j β) (encodeTuple hk p)
    (fun _ ↦ rfl) (show (j : ℕ) ≤ n by omega) τ hdbl hy (q := (e, s)) hst hyq hw
  rw [(encodeTuple hk p).toFamily.paramTangent_total_eq_span] at h
  rw [hwd, inclVec_apply]
  exact h

/-- **An encoded member satisfies the conditions of a configuration.** -/
theorem isConfigMember_encMembers (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    (p : X.Tuple m K l) (s : ExtSimplex l) : IsConfigMember (encMembers hk p s) where
  standIn β e he v hv := by
    obtain ⟨j, r, rfl, hst, -⟩ := exists_isRepAt_of_mem_part hk he hv
    exact hst
  invariant β e he v hv y hy hfold := by
    obtain ⟨j, r, rfl, -, hr⟩ := exists_isRepAt_of_mem_part hk he hv
    change fold (k - (j : ℕ)) (coordPart n y) = fold (k - (j : ℕ)) (coordPart n e.1) at hfold
    rw [← hfold] at hr
    exact mem_part_and_value_eq hk hy hr
  support β e he v hv x hx := by
    obtain ⟨j, r, rfl, -, hr⟩ := exists_isRepAt_of_mem_part hk he hv
    have h := (hr.support hx).1
    have hx' : ¬x < k - (j : ℕ) := fun hlt ↦ hx (Or.inl hlt)
    simpa only [fold, if_neg hx'] using h
  frame β e he v hv hpos j r hvr := by
    subst hvr
    obtain ⟨hst, hr⟩ := isRepAt_of_value_eq hk he hv
    refine ⟨hr.linearIndependent, fun d ↦ ⟨liftVector_vec_mem hk hst hpos hr d, hr.vec_eq_zero d⟩,
      fun hj ↦ ?_⟩
    rw [hr.2]
    funext j'
    refine Set.eq_empty_of_forall_notMem fun w ↦ ?_
    rintro ⟨i, jj, hij, -⟩
    have h0 : (i : ℕ) + 1 = (j : ℕ) := congrArg Fin.val hij
    omega
  walls β e he v hv i r hvr := by
    subst hvr
    obtain ⟨-, hr⟩ := isRepAt_of_value_eq hk he hv
    exact ⟨hr.isWalls hk (hf i _), fun _ _ _ _ _ ha hw ↦ hr.eq_zero_of_radial ha hw⟩

/-- **The walls of encoded members move with the radial coordinates near the corners of the
links**, with widths that are locally constant. -/
theorem hasTranslations_encMembers (hk : k ≤ n) (hf : ∀ i α, X.IsLinkFibre i α)
    (p : X.Tuple m K l) : HasTranslations (encMembers hk p) := by
  intro β i i' q₀ hq₀
  obtain ⟨c, hc, hev⟩ := exists_isTranslated hk (hf i) p β i'
    (show q₀ ∈ boxFamily p.intervals from hq₀)
  refine ⟨c, hc, hev.mono fun q hq e he het r hr ↦ ?_⟩
  exact hq (fold (k - (i.succ : ℕ)) (coordPart n e.1), e.2, q.2) r (by rw [het])
    (isRepAt_of_value_eq hk he hr).2

end CobordismSingularities.Structured.Excision
