/-
The operators of cables used for periodicity.
-/
import Canon.Lasagna.SphereProduct.Proofs.CablingSystem
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.UnknotClasses
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler

/-!
# Braids, annuli and dots on the cables themselves

Before symmetrisation: the map of a permutation of the copies, the map of a dotted annulus as a
dot on either new strand after the bare one, their commutation rules and their degrees.

## Main definitions and results

* `Lasagna.Theory.permMap`: the map of a permutation of the copies.
* `Lasagna.Theory.bornMap`: the map of a dotted annulus.
* `Lasagna.Theory.permMap_strandDot`, `Lasagna.Theory.permMap_bareMap`: permutations pass.
* `Lasagna.Theory.bareMap_of`, `Lasagna.Theory.bornMap_of`: the degrees.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- All bidegrees of the homology of a cable together. -/
abbrev CableSpaces (A : Theory.{0} F 2) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Type :=
  ⨁ d, A.space (cable T k) d

/-- Permutations of the copies with one action on the strands are equal. -/
theorem CablePerm.ext_onStrands {σ τ : CablePerm k}
    (h : ∀ a, σ.onStrands a = τ.onStrands a) : σ = τ := by
  refine funext fun j => Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun x => ?_)
  · simpa [CablePerm.onStrands] using h ⟨j, Sum.inl x⟩
  · simpa [CablePerm.onStrands] using h ⟨j, Sum.inr x⟩

/-- **The map of a permutation of the copies**, when braids act through permutations. -/
def Theory.permMap (hfac : A.FactorsThroughSymmetricGroups T k) (σ : CablePerm k) :
    Module.End F (CableSpaces A T k) :=
  DirectSum.toModule F _ _ fun d =>
    (DirectSum.lof F _ (fun d => A.space (cable T k) d) d).comp (hfac.choose σ d).toLinearMap

variable (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) {p : ℤ × ℤ}

theorem Theory.permMap_of (σ : CablePerm k) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    A.permMap (hfac k) σ (DirectSum.of _ d v) =
      DirectSum.of (fun d => A.space (cable T k) d) d ((hfac k).choose σ d v) := by
  rw [Theory.permMap, ← DirectSum.lof_eq_of F, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearEquiv.coe_coe, DirectSum.lof_eq_of F]

/-- Every braid cobordism has the map of its permutation. -/
theorem Theory.totalMap_eq_permMap {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) :
    A.totalMap E = A.permMap (hfac k) b.perm := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of, Theory.permMap_of]
  exact (hfac k).choose_spec b E hE d v

theorem Theory.permMap_mul (σ τ : CablePerm k) :
    A.permMap (hfac k) (σ * τ) = A.permMap (hfac k) σ * A.permMap (hfac k) τ := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Module.End.mul_apply, Theory.permMap_of,
    map_mul]
  rfl

theorem Theory.permMap_mul_apply (σ τ : CablePerm k) (v : CableSpaces A T k) :
    A.permMap (hfac k) (σ * τ) v = A.permMap (hfac k) σ (A.permMap (hfac k) τ v) := by
  rw [Theory.permMap_mul hfac, Module.End.mul_apply]

theorem Theory.permMap_one : A.permMap (hfac k) 1 = 1 := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Module.End.one_apply, Theory.permMap_of,
    map_one]
  rfl

/-- **A permutation carries dots** to the images of their strands. -/
theorem Theory.permMap_strandDot (σ : CablePerm k) (a : Strand k) (hp : Even p.1)
    (x : A.space roundUnknot p) (v : CableSpaces A T k) :
    A.permMap (hfac k) σ (A.strandDot T a x v) =
      A.strandDot T (σ.onStrands a) x (A.permMap (hfac k) σ v) := by
  obtain ⟨b, E, hb, hE, hdot⟩ := A.exists_braid_strandDot (T := T) σ
  rw [← hb, ← Theory.totalMap_eq_permMap hfac hE]
  simpa [hb] using LinearMap.congr_fun (hdot a hp x) v

/-- **A permutation passes a bare annulus**, the new pair at rest. -/
theorem Theory.permMap_bareMap (σ : CablePerm k) (j : Fin m) (v : CableSpaces A T k) :
    A.permMap (hfac _) (σ.withPair j) (A.bareMap T k j v) =
      A.bareMap T k j (A.permMap (hfac k) σ v) := by
  obtain ⟨b, E, b', E', hb, hE, hE', ⟨ho, hP, hN⟩, h⟩ := A.exists_braid_bareMap T k j σ
  have hb' : b'.perm = σ.withPair j := by
    obtain ⟨ho', hP', hN'⟩ := σ.withPair_spec j
    refine CablePerm.ext_onStrands fun a => ?_
    rcases Strand.old_or_new k j a with ⟨c, rfl⟩ | rfl | rfl
    exacts [(ho c).trans (ho' c).symm, hP.trans hP'.symm, hN.trans hN'.symm]
  rw [← hb', ← hb, ← Theory.totalMap_eq_permMap hfac hE, ← Theory.totalMap_eq_permMap hfac hE']
  exact (LinearMap.congr_fun h v).symm

/-- A permutation with the new pair at rest is the old one with a further pair. -/
theorem CablePerm.withPair_onStrands_born (σ : CablePerm k) (j : Fin m) (s : Bool) :
    (σ.withPair j).onStrands (Strand.born k j s) = Strand.born k j s := by
  obtain ⟨-, hP, hN⟩ := σ.withPair_spec j
  cases s
  exacts [hN, hP]

variable (A T) in
/-- **The map of a dotted annulus**: the bare one, then a dot on the new positive strand. -/
def Theory.bornMap (k : (Fin m → ℕ) × (Fin m → ℕ)) (j : Fin m)
    (x : A.space roundUnknot p) : CableSpaces A T k →ₗ[F] CableSpaces A T (addPair k j) :=
  A.strandDot T (Strand.newPos k j) x ∘ₗ A.bareMap T k j

/-- **The dot may be on either new strand.** -/
theorem Theory.bornMap_eq (j : Fin m) (s : Bool) (hp : Even p.1) (x : A.space roundUnknot p) :
    A.bornMap T k j x = A.strandDot T (Strand.born k j s) x ∘ₗ A.bareMap T k j := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k j
  exact (A.dotMap_eq_strandDot_born_comp_bareMap hE true hp x).symm.trans
    (A.dotMap_eq_strandDot_born_comp_bareMap hE s hp x)

/-- A permutation passes a dotted annulus, the new pair at rest. -/
theorem Theory.permMap_bornMap (σ : CablePerm k) (j : Fin m) (hp : Even p.1)
    (x : A.space roundUnknot p) (v : CableSpaces A T k) :
    A.permMap (hfac _) (σ.withPair j) (A.bornMap T k j x v) =
      A.bornMap T k j x (A.permMap (hfac k) σ v) := by
  simp only [Theory.bornMap, LinearMap.comp_apply]
  rw [Theory.permMap_strandDot hfac _ _ hp x, Theory.permMap_bareMap hfac,
    CablePerm.withPair_onStrands_born]

/-- A dot on an old strand passes a dotted annulus. -/
theorem Theory.bornMap_strandDot (j : Fin m) (a : Strand k) (hp : Even p.1)
    (x : A.space roundUnknot p) (v : CableSpaces A T k) :
    A.strandDot T (Strand.old j a) x (A.bornMap T k j x v) =
      A.bornMap T k j x (A.strandDot T a x v) := by
  simp only [Theory.bornMap, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply, A.strandDot_comm _ _ hp x, LinearMap.comp_apply]
  exact congrArg _ (LinearMap.congr_fun (A.bareMap_comp_strandDot j a hp x) v).symm

/-- The bidegree of a dotted annulus on a label of bidegree `q`. -/
theorem Theory.exists_dotMap_annulus_of {j : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k j))} (hE : E.IsDottedAnnulus T j) (q : ℤ × ℤ)
    (x : A.space roundUnknot q) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    ∃ w, A.dotMap E x (DirectSum.of (fun d => A.space (cable T k) d) d v) =
      DirectSum.of (fun d => A.space (cable T (addPair k j)) d) (d + q + (0, 1)) w := by
  have hdeg : (E.surface.degree 2 fun b : Option Unit => b.elim q fun _ => d) =
      d + q + (0, 1) := by
    simp only [Surface.degree, hE.eulerCharacteristic_eq, Fintype.sum_option,
      Fintype.univ_ofSubsingleton, Finset.sum_singleton, Option.elim_none, Option.elim_some]
    simp [add_comm q d]
  rw [← hdeg]
  exact ⟨_, A.dotMap_of E x d v⟩

/-- **A bare annulus keeps the bidegree.** -/
theorem Theory.bareMap_of (j : Fin m) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    ∃ w, A.bareMap T k j (DirectSum.of (fun d => A.space (cable T k) d) d v) =
      DirectSum.of (fun d => A.space (cable T (addPair k j)) d) d w := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k j
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hq := Theory.degree_disc hUc
  have hp : Even (U.surface.degree 2 fun e : Empty => e.elim).1 := by rw [hq]; exact Even.zero
  obtain ⟨w, hw⟩ := Theory.exists_dotMap_annulus_of hE _
    (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) d v
  rw [A.dotMap_eq_strandDot_born_comp_bareMap hE true hp,
    A.strandDot_disc _ hUc hUf hUn, LinearMap.id_comp] at hw
  revert w
  rw [hq, show d + (0, -1) + (0, 1) = d by simp [add_assoc]]
  exact fun w hw => ⟨w, hw⟩

/-- **A dotted annulus moves the quantum degree by `2`.** -/
theorem Theory.bornMap_of (j : Fin m) (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    ∃ w, A.bornMap T k j x (DirectSum.of (fun d => A.space (cable T k) d) d v) =
      DirectSum.of (fun d => A.space (cable T (addPair k j)) d) (d + (0, 2)) w := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k j
  rw [Theory.bornMap, ← A.dotMap_eq_strandDot_born_comp_bareMap hE true Even.zero]
  have h := Theory.exists_dotMap_annulus_of hE _ x d v
  rwa [show d + (0, ((2 : ℕ) : ℤ) - 1) + (0, 1) = d + (0, 2) by simp [add_assoc]] at h

end Lasagna

end
