/-
Lemmas only: the groups of a graded part over the integers and the hat complex modulo two.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.ExtendedParts
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.DualPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount
import Canon.Lemmas.FurtherNotions.KnotFloer.ModTwo
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.LevelPart
import Canon.Lemmas.FurtherNotions.SuturedPaths.Capped
import Canon.Lemmas.FurtherNotions.SuturedPaths.DiscSigns

/-!
# The groups of a graded part modulo two

Modulo two the signed hat differential is the hat differential, for every system of orientations.
So two diagrams, all of whose generators form graded parts with the same groups over the integers,
have the same homology modulo two in every Maslov grading, and so have their associated graded
complexes in every pair of gradings.

## Main results

* `ComparisonTheorems.HatHomology.hatDifferential_single_eq_intCast`: the entries modulo two.
* `ComparisonTheorems.HatHomology.GradedPart.nonempty_equiv_modTwo`: the homology modulo two.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FarFloer.Based (IsHatClass Systems hatSigned)
open FarFloer.Sutured (hatSigned_single)
open FurtherNotions FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open Finsupp (single supportedHomology)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The generators of a level with one Maslov grading. -/
theorem GradedPart.image_levels {D : PointedDiagram} {z : Finset D.Surface}
    (N : GradedPart (toBasedDiagram D) z) {U : Set ℤ} (k : ℤ) :
    (fun x : ↥(N.levels U) => x.1.1) '' {x | N.maslov x.1.1 = k} =
      N.gens ∩ {x | N.alexander x ∈ U ∧ N.maslov x = k} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2.1, y.2.2, hy⟩
  · exact fun hx => ⟨⟨⟨x, mem_univ _⟩, hx.1, hx.2.1⟩, hx.2.2, rfl⟩

/-- The generators with one pair of gradings. -/
theorem setOf_mem_singleton_and_eq {G : Type*} (M A : G → ℤ) (m i : ℤ) :
    {x | A x ∈ ({i} : Set ℤ) ∧ M x = m} = {x | (M x, A x) = (m, i)} :=
  Set.ext fun _ => and_comm.trans Prod.mk_inj.symm

variable {D : PointedDiagram} (hD : D.IsAdmissible) {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (o : Systems (toBasedData A))
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : A.IsPath J) (hr : (toBasedDiagram D).IsHatRegular p J)

include hD hp hp' hJ hr

/-- **Modulo two** the signed hat differential is the hat differential. -/
theorem hatDifferential_single_eq_intCast (x y : D.Generator) :
    D.hatDifferential J (single x 1) y = (hatSigned (A := toBasedData A) o J
      (single ⟨x, mem_univ _⟩ 1) ⟨y, mem_univ _⟩ : ZMod 2) := by
  have : Finite D.Generator := D.finite_generator
  have hfin := SuturedPaths.finite_hatOrbit (toBasedData A) hp hp' hD hJ hr x y
  rw [hatSigned_single]
  refine (BrokenCount.linearCombination_single_apply _ x y).trans (intCast_signedCount
    (a := range ∘ D.lower) (b := range ∘ D.upper) o J (x := x) (y := y) (fun φ => ?_)
    (fun φ h O hO => SuturedPaths.diskSign_eq_one_or (toBasedData A) hp hp' (fun _ h => h) o hJ
      ((h.1 1).2 rfl) (fun u hu => SuturedPaths.isRegularDisc_of_isMaslovIndex (toBasedData A) hJ hr
        (fun i => h.2 i) ((h.1 1).2 rfl) one_ne_zero hu) hO)
    ((finite_range fun t : SuturedPaths.HatOrbit (D := toBasedDiagram D) J x y => t.1.1).subset
      fun φ ⟨h, O, hO⟩ => ⟨⟨⟨φ, h.2, (h.1 1).2 rfl⟩, ⟨O, hO⟩⟩, rfl⟩)).symm
  exact ⟨fun h => ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, fun i => ⟨h.2 i, h.2 i⟩⟩, fun h =>
    ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, fun i => (h.2.2 i).1⟩⟩

/-- The signed hat differential of a pointed diagram squares to zero. -/
theorem hatSigned_comp_self_of_pointed : hatSigned (A := toBasedData A) o J ∘ₗ
    hatSigned (A := toBasedData A) o J = 0 :=
  hatSigned_comp_self_of_isHatRegular (D := toBasedDiagram D) (A := toBasedData A) hD hp hp' o hJ hr

include o in
/-- The hat differential keeps a part and lowers the Maslov grading by one. -/
theorem GradedPart.maslov_of_mem_support {z : Finset D.Surface}
    (N : GradedPart (toBasedDiagram D) z)
    (hz : ∀ q ∈ z, q ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) {x y : D.Generator}
    (hx : x ∈ N.gens) (hy : y ∈ (D.hatDifferential J (single x 1)).support) :
    y ∈ N.gens ∧ N.maslov y = N.maslov x - 1 := by
  rw [Finsupp.mem_support_iff, hatDifferential_single_eq_intCast hD hp hp' o hJ hr] at hy
  have key := N.isFilteredMap_hatSigned hz (A := toBasedData A) o hJ _ _ fun h => hy (by
    rw [h, Int.cast_zero])
  exact ⟨key.1.1 hx, (key.2 hx).1⟩

variable {z : Finset D.Surface} {N : GradedPart (toBasedDiagram D) z}
  (hz : ∀ q ∈ z, q ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
  {D' : PointedDiagram} (hD' : D'.IsAdmissible) {A' : AnalyticData D'}
  {o' : Systems (toBasedData A')}
  {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
  (hJ' : A'.IsPath J') (hr' : (toBasedDiagram D').IsHatRegular p J') {z' : Finset D'.Surface}
  {N' : GradedPart (toBasedDiagram D') z'}
  (hz' : ∀ q ∈ z', q ∉ (⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j))
  (h : N.HaveSameGroups (A := toBasedData A) o J N' (A' := toBasedData A') o' J')

include hz hD' hJ' hr' hz' h

/-- The homology modulo two of the generators with Alexander gradings in an order-connected set. -/
private theorem nonempty_equiv_levels {U : Set ℤ} (hU : U.OrdConnected)
    {δ : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2)}
    (hδ : ∀ x ∈ N.gens, ∀ y, N.alexander x ∈ U → (N.alexander y ∈ U →
      δ (single x 1) y = D.hatDifferential J (single x 1) y) ∧
        (N.alexander y ∉ U → δ (single x 1) y = 0))
    {δ' : (D'.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D'.Generator →₀ ZMod 2)}
    (hδ' : ∀ x ∈ N'.gens, ∀ y, N'.alexander x ∈ U → (N'.alexander y ∈ U →
      δ' (single x 1) y = D'.hatDifferential J' (single x 1) y) ∧
        (N'.alexander y ∉ U → δ' (single x 1) y = 0)) (m : ℤ) :
    Nonempty (supportedHomology δ (N.gens ∩ {x | N.alexander x ∈ U ∧ N.maslov x = m})
        (N.gens ∩ {x | N.alexander x ∈ U ∧ N.maslov x = m + 1}) ≃ₗ[ZMod 2]
      supportedHomology δ' (N'.gens ∩ {x | N'.alexander x ∈ U ∧ N'.maslov x = m})
        (N'.gens ∩ {x | N'.alexander x ∈ U ∧ N'.maslov x = m + 1})) := by
  have : Finite D.Generator := D.finite_generator
  have : Finite D'.Generator := D'.finite_generator
  have key := nonempty_supportedHomology_equiv_of_partHomology (R := ZMod 2) (δ := δ) (δ' := δ')
    (M := fun x : ↥(univ : Set D.Generator) => N.maslov x.1)
    (M' := fun x : ↥(univ : Set D'.Generator) => N'.maslov x.1)
    (N.isComplex_levels hz hJ (hatSigned_comp_self_of_pointed hD hp hp' o hJ hr) hU)
    (N'.isComplex_levels hz' hJ' (hatSigned_comp_self_of_pointed hD' hp hp' o' hJ' hr') hU)
    (fun m => h U hU m) (v := fun x => x.1.1) (fun x y hxy => Subtype.ext (Subtype.ext hxy))
    (fun x y => ((hδ _ x.2.1 _ x.2.2).1 y.2.2).trans
      (hatDifferential_single_eq_intCast hD hp hp' o hJ hr _ _))
    (fun x y hy => by_contra fun hne => ?_)
    (v' := fun x => x.1.1) (fun x y hxy => Subtype.ext (Subtype.ext hxy))
    (fun x y => ((hδ' _ x.2.1 _ x.2.2).1 y.2.2).trans
      (hatDifferential_single_eq_intCast hD' hp hp' o' hJ' hr' _ _))
    (fun x y hy => by_contra fun hne => ?_) m
  · rwa [N.image_levels, N.image_levels, N'.image_levels, N'.image_levels] at key
  · have hU' : N.alexander y ∈ U := by_contra fun h' => hne ((hδ _ x.2.1 _ x.2.2).2 h')
    rw [(hδ _ x.2.1 _ x.2.2).1 hU', ← ne_eq, ← Finsupp.mem_support_iff] at hne
    exact hy ⟨⟨⟨y, mem_univ _⟩, (N.maslov_of_mem_support hD hp hp' o hJ hr hz x.2.1 hne).1, hU'⟩,
      rfl⟩
  · have hU' : N'.alexander y ∈ U := by_contra fun h' => hne ((hδ' _ x.2.1 _ x.2.2).2 h')
    rw [(hδ' _ x.2.1 _ x.2.2).1 hU', ← ne_eq, ← Finsupp.mem_support_iff] at hne
    exact hy ⟨⟨⟨y, mem_univ _⟩,
      (N'.maslov_of_mem_support hD' hp hp' o' hJ' hr' hz' x.2.1 hne).1, hU'⟩, rfl⟩

/-- **The homology modulo two** of two graded parts with the same groups over the integers: in every
Maslov grading, and for the associated graded complexes in every pair of gradings. -/
theorem GradedPart.nonempty_equiv_modTwo :
    (∀ m : ℤ, Nonempty (supportedHomology (D.hatDifferential J) (N.gens ∩ {x | N.maslov x = m})
        (N.gens ∩ {x | N.maslov x = m + 1}) ≃ₗ[ZMod 2]
      supportedHomology (D'.hatDifferential J') (N'.gens ∩ {x | N'.maslov x = m})
        (N'.gens ∩ {x | N'.maslov x = m + 1}))) ∧
    ∀ b : ℤ × ℤ, Nonempty (supportedHomology
        (levelPart N.alexander N.alexander (D.hatDifferential J))
        (N.gens ∩ {x | (N.maslov x, N.alexander x) = b})
        (N.gens ∩ {x | (N.maslov x, N.alexander x) = b + (1, 0)})
        ≃ₗ[ZMod 2] supportedHomology
          (levelPart N'.alexander N'.alexander (D'.hatDifferential J'))
          (N'.gens ∩ {x | (N'.maslov x, N'.alexander x) = b})
          (N'.gens ∩ {x | (N'.maslov x, N'.alexander x) = b + (1, 0)})) := by
  refine ⟨fun m => ?_, fun ⟨m, i⟩ => ?_⟩
  · have key := nonempty_equiv_levels hD hp hp' o hJ hr hz hD' hJ' hr' hz' h
      ordConnected_univ (δ := D.hatDifferential J) (δ' := D'.hatDifferential J')
      (fun x _ y _ => ⟨fun _ => rfl, fun h => (h trivial).elim⟩)
      (fun x _ y _ => ⟨fun _ => rfl, fun h => (h trivial).elim⟩) m
    have hset : ∀ {G : Type} (M A : G → ℤ) (k : ℤ),
        {x | A x ∈ (univ : Set ℤ) ∧ M x = k} = {x | M x = k} := fun M A k =>
      Set.ext fun x => and_iff_right trivial
    rwa [hset, hset, hset, hset] at key
  · have key := nonempty_equiv_levels hD hp hp' o hJ hr hz hD' hJ' hr' hz' h
      (U := {i}) ordConnected_singleton
      (δ := levelPart N.alexander N.alexander (D.hatDifferential J))
      (δ' := levelPart N'.alexander N'.alexander (D'.hatDifferential J'))
      (fun x _ y hx => ⟨fun hy => levelPart_single_apply_of_eq (Eq.trans hy hx.symm),
        fun hy => levelPart_single_apply_of_ne fun h => hy (h.trans hx)⟩)
      (fun x _ y hx => ⟨fun hy => levelPart_single_apply_of_eq (Eq.trans hy hx.symm),
        fun hy => levelPart_single_apply_of_ne fun h => hy (h.trans hx)⟩) m
    rw [setOf_mem_singleton_and_eq, setOf_mem_singleton_and_eq, setOf_mem_singleton_and_eq,
      setOf_mem_singleton_and_eq] at key
    have e : ((m, i) : ℤ × ℤ) + (1, 0) = (m + 1, i) := by simp
    rwa [e]

end ComparisonTheorems.HatHomology

end
