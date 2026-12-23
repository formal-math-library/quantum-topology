import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRename
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaReversal
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.CircleSymmetry
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeIota

/-!
# The symmetries of the map with one component kept

The map that keeps one site and replaces the others by forests does not depend on the numbering of
the removed sites, and reversing circles changes it only through the kept one, where it reverses
the legs with a sign for each.

## Main definitions

* `SkeinStructure.NullType.reverseKept`: the reversal of a single site.

## Main results

* `SkeinStructure.NullType.relativeValue_embedSites`: renumbering the removed sites.
* `SkeinStructure.NullType.relativeValue_reverseDiagram`: reversing sites.
* `SkeinStructure.NullType.isSymmetricBeside_relativeIota`,
  `SkeinStructure.NullType.isReversalCompatible_relativeIota`.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace SkeinStructure.NullType

variable {R : Type} [CommRing R]

variable (R) in
/-- The linear map that reverses a single site, with a sign for each of its legs. -/
def reverseKept (c : SiteKind) (hc : c = SiteKind.interval ∨ c = SiteKind.circle) :
    TangleSpace R (fun _ : Unit => c) →ₗ[R] TangleSpace R (fun _ : Unit => c) :=
  LoopExpansion.reverseSites R (fun _ : Unit => c) (fun _ => true) fun _ =>
    by rcases hc with h | h <;> rw [h] <;> nofun

/-- The reversal of a single site on a diagram. -/
theorem reverseKept_of (c : SiteKind) (hc : c = SiteKind.interval ∨ c = SiteKind.circle)
    (D : TangleDiagram Unit) :
    reverseKept R c hc (TangleSpace.of R _ D) =
      ((-1 : R) ^ LoopExpansion.reversedLegs (fun _ => true) D) •
        TangleSpace.of R _ (LoopExpansion.reverseDiagram (fun _ => true) D) :=
  LoopExpansion.reverseSites_of R _ D

namespace Placing

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The placing on one site read backwards. -/
def backwards (p : Placing Unit L) : Placing Unit L where
  legs u := (p.legs u).reverse
  legs_nodup u := List.nodup_reverse.2 (p.legs_nodup u)
  legs_disjoint _ _ h := absurd (Subsingleton.elim _ _) h
  legs_cover l := (p.legs_cover l).elim fun u hu => ⟨u, List.mem_reverse.2 hu⟩

/-- A class placed backwards is the reversed placed class, with a sign for each leg. -/
theorem classOn_backwards (c : SiteKind) (hc : c = SiteKind.interval ∨ c = SiteKind.circle)
    (p : Placing Unit L) (z : Space R L) :
    p.backwards.classOn R (fun _ : Unit => c) z =
      ((-1 : R) ^ (p.legs ()).length) •
        reverseKept R c hc (p.classOn R (fun _ : Unit => c) z) := by
  classical
  refine LinearMap.congr_fun (f := p.backwards.classOn R fun _ : Unit => c)
    (g := ((-1 : R) ^ (p.legs ()).length) •
      reverseKept R c hc ∘ₗ p.classOn R fun _ : Unit => c) (Space.hom_ext fun n G => ?_) z
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, ← Diagram.cls_fin, classOn_cls]
  split_ifs with hG
  · rw [reverseKept_of, smul_smul, LoopExpansion.reversedLegs, Fintype.sum_unique, if_pos rfl,
      show ((p.diagram G hG).legs default).length = (p.legs ()).length from rfl, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
    exact congrArg _ rfl
  · simp

end Placing

variable [Algebra ℚ R] {m : ℕ} {κ : Fin (m + 1) → SiteKind} (x : Fin (m + 1)) (δ : R) {n : ℕ}

/-- Renumbering the sites, the kept one fixed, gives the removed ones a permutation. -/
theorem exists_succAbove_perm (π : Equiv.Perm (Fin (m + 1))) (hπ : π x = x) :
    ∃ σ : Fin m ≃ Fin m, ∀ i, x.succAbove (σ i) = π.symm (x.succAbove i) := by
  have hne : ∀ i, π.symm (x.succAbove i) ≠ x := fun i h =>
    Fin.succAbove_ne x i (((Equiv.symm_apply_eq π).1 h).trans hπ)
  choose σ hσ using fun i => Fin.exists_succAbove_eq (hne i)
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun i j h => ?_), hσ⟩
  exact Fin.succAbove_right_injective (π.symm.injective (by rw [← hσ i, ← hσ j, h]))

/-- **Renumbering the removed sites changes nothing.** -/
theorem relativeValue_embedSites (π : Equiv.Perm (Fin (m + 1))) (hπ : π x = x)
    (D : TangleDiagram (Fin (m + 1))) :
    relativeValue R κ x (D.embedSites (isPartialInv_perm π)) δ n =
      relativeValue R κ x D δ n := by
  obtain ⟨σ, hσ⟩ := exists_succAbove_perm x π hπ
  have hx : π.symm x = x := π.symm_apply_eq.2 hπ.symm
  let a : Fin m → ℕ := fun i => D.numLegs (x.succAbove (σ i))
  let w : (Σ i, Fin (a i)) ≃ {l : D.L // l ∉ D.legs x} :=
    (Equiv.sigmaCongrLeft (β := fun i => Fin (D.numLegs (x.succAbove i))) σ).trans
      (removedPlaces x D)
  refine (relativeValue_eq_glueKeep x (D.embedSites (isPartialInv_perm π)) δ (splitKept x D) w
    (keptPlacing x D) (fun i => ?_) ?_).symm.trans ?_
  · show _ ~r D.legs (π.symm (x.succAbove i))
    rw [← hσ]
    exact (show (List.ofFn fun l => (D.legs (x.succAbove (σ i))).get l) =
      D.legs (x.succAbove (σ i)) from List.ofFn_get _) ▸ List.IsRotated.refl _
  · refine SiteKind.SameLegs.of_eq _ ?_
    show _ = D.legs (π.symm x)
    rw [hx]
    exact List.attach_map_subtype_val _
  · rw [relativeValue]
    refine congrArg (fun v => glueKeep _ δ v _ _) ?_
    rw [removedForests, Canon.FiniteType.LMO.circleForests, Canon.FiniteType.LMO.circleForests,
      familyCls_equiv σ (fun i => Fin (D.numLegs (x.succAbove i))), mapLegsCls_trans]

/-- **Reversing sites changes the value through the kept site alone**: with the sign for every
reversed leg, it reverses the kept site if that is among them. -/
theorem relativeValue_reverseDiagram (hc : κ x = SiteKind.interval ∨ κ x = SiteKind.circle)
    (r : Fin (m + 1) → Bool) (D : TangleDiagram (Fin (m + 1))) :
    ((-1 : R) ^ LoopExpansion.reversedLegs r D) •
        relativeValue R κ x (LoopExpansion.reverseDiagram r D) δ n =
      if r x then reverseKept R (κ x) hc (relativeValue R κ x D δ n)
      else relativeValue R κ x D δ n := by
  let a : Fin m → ℕ := fun i => D.numLegs (x.succAbove i)
  let E : ∀ i, Fin (a i) ≃ Fin (a i) := fun i =>
    if r (x.succAbove i) then Fin.revPerm else Equiv.refl _
  let w : (Σ i, Fin (a i)) ≃ {l : D.L // l ∉ D.legs x} :=
    (Equiv.sigmaCongrRight E).trans (removedPlaces x D)
  let q : Placing Unit {l : D.L // l ∈ D.legs x} :=
    if r x then (keptPlacing x D).backwards else keptPlacing x D
  have hF : mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n a) =
      (∏ i, if r (x.succAbove i) then (-1 : R) ^ a i else 1) • removedForests R x D n := by
    rw [removedForests, ← map_smul, ← mapLegsCls_trans]
    refine congrArg _ ?_
    rw [Canon.FiniteType.LMO.circleForests, ← familyCls_mapLegsCls, ← familyCls_smul]
    refine congrArg _ (funext fun i => ?_)
    by_cases h : r (x.succAbove i) = true
    · simp only [E, if_pos h, Canon.FiniteType.LMO.rev_forest]
    · simp only [E, if_neg h, mapLegsCls_refl, one_smul]
  have hval : relativeValue R κ x (LoopExpansion.reverseDiagram r D) δ n =
      glueKeep (fun _ : Unit => κ x) δ
        (mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n a)) q
        (mapLegsCls R (splitKept x D) (Space.legged R D.L (D.graph.cls R))) := by
    refine (relativeValue_eq_glueKeep x (LoopExpansion.reverseDiagram r D) δ (splitKept x D) w q
      (fun i => ?_) ?_).symm
    · show _ ~r (if r (x.succAbove i) then (D.legs (x.succAbove i)).reverse
        else D.legs (x.succAbove i))
      by_cases h : r (x.succAbove i) = true
      · rw [if_pos h]
        refine (show (List.ofFn fun l => (D.legs (x.succAbove i)).get (Fin.rev l)) =
          (D.legs (x.succAbove i)).reverse from ?_) ▸ ?_
        · exact List.ext_getElem (by simp) fun j h1 h2 => by simp [Fin.rev, Nat.sub_sub, add_comm]
        · refine congrArg List.ofFn (funext fun l => ?_) ▸ List.IsRotated.refl _
          have he : E i l = Fin.rev l := by simp only [E, if_pos h, Fin.revPerm_apply]
          exact congrArg (fun z => (D.legs (x.succAbove i)).get z) he.symm
      · rw [if_neg h]
        refine (show (List.ofFn fun l => (D.legs (x.succAbove i)).get l) =
          D.legs (x.succAbove i) from List.ofFn_get _) ▸ ?_
        refine congrArg List.ofFn (funext fun l => ?_) ▸ List.IsRotated.refl _
        have he : E i l = l := by simp only [E, if_neg h, Equiv.refl_apply]
        exact congrArg (fun z => (D.legs (x.succAbove i)).get z) he.symm
    · refine SiteKind.SameLegs.of_eq _ ?_
      show _ = (if r x then (D.legs x).reverse else D.legs x)
      by_cases h : r x = true
      · simp only [q, if_pos h]
        exact List.map_reverse.trans (congrArg List.reverse (List.attach_map_subtype_val _))
      · simp only [q, if_neg h]
        exact List.attach_map_subtype_val _
  have hsq : ∀ j, ((-1 : R) ^ j) * (-1) ^ j = 1 := fun j => by rw [← mul_pow]; simp
  have hsign : (-1 : R) ^ LoopExpansion.reversedLegs r D =
      (if r x then (-1 : R) ^ (D.legs x).length else 1) *
        ∏ i, if r (x.succAbove i) then (-1 : R) ^ a i else 1 := by
    rw [LoopExpansion.reversedLegs, Fin.sum_univ_succAbove _ x, pow_add,
      ← Finset.prod_pow_eq_pow_sum]
    refine congrArg₂ (· * ·) (by split_ifs <;> simp) (Finset.prod_congr rfl fun i _ => ?_)
    split_ifs
    · rfl
    · simp
  have hprod : (∏ i, if r (x.succAbove i) then (-1 : R) ^ a i else 1) *
      (∏ i, if r (x.succAbove i) then (-1 : R) ^ a i else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp [hsq]
  rw [hval, hF, hsign]
  simp only [glueKeep, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, smul_smul, mul_assoc,
    hprod, mul_one]
  by_cases h : r x = true
  · simp only [q, if_pos h, Placing.classOn_backwards _ hc, smul_smul]
    rw [show ((keptPlacing x D).legs ()).length = (D.legs x).length from List.length_attach,
      hsq, one_smul]
    rfl
  · simp only [q, if_neg h, one_smul]
    rfl

variable {k : ℕ}

/-- With the site `1` kept, the map reads series on circles symmetrically in the other circles. -/
theorem isSymmetricBeside_relativeIota (δ : ℂ) (n : ℕ) :
    IsSymmetricBeside (seriesValue (relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle)
      1 δ n fun _ => Or.inr rfl)) :=
  isSymmetricBeside_seriesValue fun π hπ D => by
    rw [relativeIota_of, relativeIota_of, relativeValue_embedSites 1 δ π hπ]

/-- With the site `1` kept, reversing circles acts on the values through that site alone. -/
theorem isReversalCompatible_relativeIota (δ : ℂ) (n : ℕ) :
    IsReversalCompatible
      (seriesValue (relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle) 1 δ n
        fun _ => Or.inr rfl))
      fun v d => reverseKept ℂ SiteKind.circle (Or.inr rfl) (v d) :=
  isReversalCompatible_seriesValue fun r D => by
    rw [map_smul, relativeIota_of, relativeIota_of,
      relativeValue_reverseDiagram 1 δ (Or.inr rfl) r D]

end SkeinStructure.NullType

end
