/-
Integral grid homology without torsion is determined by grid homology modulo two.
-/
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.PrimeCoefficients
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Integral grid homology from grid homology modulo two

Without two-torsion one degree below, reduction modulo two maps an integral grid homology group
onto the group modulo two with kernel its even elements.  So torsion-free integral groups are free
of the rank of the groups modulo two, and knots with the same groups modulo two then have the same
integral groups.

## Main results

* `FarFloer.LensSpace.natCard_gridHomology_zmod_two`: the count modulo two.
* `FarFloer.LensSpace.nonempty_addEquiv_gridHomology_of_torsionFree`: the comparison.
-/

noncomputable section

open Grid Module

namespace FarFloer.LensSpace

variable {n : ℕ} (G : Grid.Diagram n)

/-- **The count of the group modulo two** for a free integral group with no two-torsion one degree
below. -/
theorem natCard_gridHomology_zmod_two (S : SignAssignment n) (Z : Finset (Fin n)) (d : ℤ)
    (s : G.Component → ℚ) [Module.Free ℤ (G.gridHomology ℤ S.sign Z d s)]
    (h : ∀ a : G.gridHomology ℤ S.sign Z (d - 1) s, (2 : ℤ) • a = 0 → a = 0) :
    Nat.card (G.gridHomology (ZMod 2) S.sign Z d s) =
      2 ^ finrank ℤ (G.gridHomology ℤ S.sign Z d s) := by
  classical
  have := G.finite_gridHomology ℤ S.sign Z d s
  set δ := G.gridBoundary ℤ S.sign Z with hδ
  set A := LinearMap.ker δ ⊓ G.gradedPiece ℤ Z d s
  let red : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ) →+
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
  have hcomm : ∀ w, red (δ w) = G.gridBoundary (ZMod 2) S.sign Z (red w) :=
    fun w => G.mapRange_gridBoundary_castAddHom (ZMod 2) S Z w
  have hred : ∀ {e w}, w ∈ G.gradedPiece ℤ Z e s → red w ∈ G.gradedPiece (ZMod 2) Z e s :=
    fun {e w} hw => (Finsupp.mem_supported' (ZMod 2) _).2 fun x hx => by
      simp [red, (Finsupp.mem_supported' ℤ w).1 hw x hx]
  have hhalf : ∀ {e w}, red w = 0 → w ∈ G.gradedPiece ℤ Z e s →
      ∃ y ∈ G.gradedPiece ℤ Z e s, (2 : ℤ) • y = w := fun {e w} h0 hw => by
    refine ⟨w.mapRange (fun a => a / 2) (by simp), (Finsupp.mem_supported' ℤ _).2 fun x hx => ?_,
      Finsupp.ext fun x => ?_⟩
    · simp [(Finsupp.mem_supported' ℤ w).1 hw x hx]
    · have hx : ((w x : ℤ) : ZMod 2) = 0 := by simpa [red] using DFunLike.congr_fun h0 x
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
      exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hx)
  have hlift : ∀ {e} v, v ∈ G.gradedPiece (ZMod 2) Z e s →
      ∃ w ∈ G.gradedPiece ℤ Z e s, red w = v := fun {e} v hv =>
    ⟨v.mapRange (fun a => (a.val : ℤ)) (by simp), (Finsupp.mem_supported' ℤ _).2 fun x hx => by
      simp [(Finsupp.mem_supported' (ZMod 2) v).1 hv x hx], Finsupp.ext fun x => by simp [red]⟩
  -- reduction of the cycles
  let φ : A →+ G.gridHomology (ZMod 2) S.sign Z d s :=
    (Submodule.mkQ _).toAddMonoidHom.comp
      { toFun := fun v => ⟨red v.1,
          LinearMap.mem_ker.2 (by rw [← hcomm, LinearMap.mem_ker.1 v.2.1, map_zero]), hred v.2.2⟩
        map_zero' := Subtype.ext (map_zero red)
        map_add' := fun v w => Subtype.ext (map_add red v.1 w.1) }
  have hφ : Function.Surjective φ := fun a => by
    obtain ⟨⟨v, hv, hvA⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, hwA, hwv⟩ := hlift v hvA
    obtain ⟨u, huA, hu⟩ := hhalf (e := d - 1)
      (show red (δ w) = 0 by rw [hcomm, hwv]; exact hv)
      (G.gridBoundary_mem_gradedPiece ℤ S.sign Z (d := d - 1) (by rwa [sub_add_cancel]))
    have huker : δ u = 0 := by
      have hsq : δ (δ w) = 0 := by
        rw [hδ, G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ)]
        exact LinearMap.congr_fun
          (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℤ (S.isSignFunction ℤ) Z) w
      rw [← hu, map_smul] at hsq
      exact (smul_eq_zero.1 hsq).resolve_left two_ne_zero
    obtain ⟨t, ht, het⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (h (Submodule.Quotient.mk ⟨u, LinearMap.mem_ker.2 huker, huA⟩)
        ((Submodule.Quotient.mk_smul _ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2
          ⟨w, by rwa [sub_add_cancel], hu.symm⟩)))
    change δ t = u at het
    rw [sub_add_cancel] at ht
    refine ⟨⟨w - (2 : ℤ) • t, LinearMap.mem_ker.2 (by rw [map_sub, map_smul, het, hu, sub_self]),
      Submodule.sub_mem _ hwA (Submodule.smul_mem _ _ ht)⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
    show red (w - (2 : ℤ) • t) = v
    rw [map_sub, map_zsmul, hwv, sub_eq_self]
    ext x
    simp [show (2 : ZMod 2) = 0 from by decide]
  -- the coordinates of the integral class modulo two
  let b := Module.Free.chooseBasis ℤ (G.gridHomology ℤ S.sign Z d s)
  let mkA : A →+ G.gridHomology ℤ S.sign Z d s := (Submodule.mkQ _).toAddMonoidHom
  let ψ : A →+ (Module.Free.ChooseBasisIndex ℤ (G.gridHomology ℤ S.sign Z d s) → ZMod 2) :=
    ((Int.castAddHom (ZMod 2)).compLeft _).comp (b.equivFun.toLinearMap.toAddMonoidHom.comp mkA)
  have hψ : Function.Surjective ψ := fun c => by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
      (b.equivFun.symm fun i => ((c i).val : ℤ))
    refine ⟨v, funext fun i => ?_⟩
    show ((b.equivFun (Submodule.Quotient.mk v) i : ℤ) : ZMod 2) = c i
    rw [hv, LinearEquiv.apply_symm_apply]
    simp
  have hker : φ.ker = ψ.ker := by
    ext v
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨q', hq', hqv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
      obtain ⟨q, hq, rfl⟩ := hlift q' hq'
      replace hqv : red (δ q) = red v.1 := (hcomm q).trans hqv
      obtain ⟨y, hy, hyv⟩ := hhalf (e := d)
        (show red (v.1 - δ q) = 0 by rw [map_sub, hqv, sub_self])
        (Submodule.sub_mem _ v.2.2 (G.gridBoundary_mem_gradedPiece ℤ S.sign Z hq))
      have hyker : δ y = 0 := by
        have hsq : δ (δ q) = 0 := by
          rw [hδ, G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ)]
          exact LinearMap.congr_fun
            (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℤ (S.isSignFunction ℤ) Z) q
        have := congrArg δ hyv
        rw [map_smul, map_sub, LinearMap.mem_ker.1 v.2.1, hsq, sub_zero] at this
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      let y' : A := ⟨y, LinearMap.mem_ker.2 hyker, hy⟩
      have hmem : v - (2 : ℤ) • y' ∈ ((G.gradedPiece ℤ Z (d + 1) s).map δ).comap A.subtype :=
        ⟨q, hq, by
          show δ q = v.1 - (2 : ℤ) • y
          rw [hyv, sub_sub_cancel]⟩
      have hcls : mkA v = (2 : ℤ) • mkA y' :=
        ((Submodule.Quotient.eq _).2 hmem).trans (Submodule.Quotient.mk_smul _ _ _)
      funext i
      show ((b.equivFun (mkA v) i : ℤ) : ZMod 2) = 0
      rw [hcls, map_smul]
      simp [show (2 : ZMod 2) = 0 from by decide]
    · obtain ⟨a, ha⟩ : ∃ a, (2 : ℤ) • a = mkA v := by
        refine ⟨b.equivFun.symm fun i => b.equivFun (mkA v) i / 2, b.equivFun.injective ?_⟩
        rw [map_smul, LinearEquiv.apply_symm_apply]
        exact funext fun i => Int.mul_ediv_cancel'
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun hv i))
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨q, hq, hqv⟩ :=
        (Submodule.Quotient.eq _).1 ((Submodule.Quotient.mk_smul _ _ _).trans ha)
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨-red q, neg_mem (hred hq), ?_⟩
      show G.gridBoundary (ZMod 2) S.sign Z (-red q) = red v.1
      rw [map_neg, ← hcomm, show δ q = (2 : ℤ) • y.1 - v.1 from hqv, map_sub, neg_sub, map_zsmul,
        sub_eq_self]
      ext x
      simp [show (2 : ZMod 2) = 0 from by decide]
  have e : G.gridHomology (ZMod 2) S.sign Z d s ≃+
      (Module.Free.ChooseBasisIndex ℤ (G.gridHomology ℤ S.sign Z d s) → ZMod 2) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ))
  rw [Nat.card_congr e.toEquiv, finrank_eq_card_chooseBasisIndex, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card]

/-- A group without torsion is torsion-free over the integers, for any module structure. -/
theorem isTorsionFree_int (M : Type*) [AddCommGroup M] [Module ℤ M] [IsAddTorsionFree M] :
    Module.IsTorsionFree ℤ M := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  infer_instance

/-- **Integral groups without torsion follow the groups modulo two.**  If two grid diagrams have
torsion-free integral homology in all Maslov gradings of an Alexander grading and isomorphic
homology modulo two there, their integral groups are isomorphic. -/
theorem nonempty_addEquiv_gridHomology_of_torsionFree {m : ℕ} {G' : Grid.Diagram m}
    (S : SignAssignment n) (S' : SignAssignment m) {Z : Finset (Fin n)} {Z' : Finset (Fin m)}
    {s : G.Component → ℚ} {s' : G'.Component → ℚ}
    (hG : ∀ d, IsAddTorsionFree (G.gridHomology ℤ S.sign Z d s))
    (hG' : ∀ d, IsAddTorsionFree (G'.gridHomology ℤ S'.sign Z' d s'))
    (d : ℤ) (e : G.gridHomology (ZMod 2) (fun _ => 1) Z d s ≃ₗ[ZMod 2]
      G'.gridHomology (ZMod 2) (fun _ => 1) Z' d s') :
    Nonempty (G.gridHomology ℤ S.sign Z d s ≃+ G'.gridHomology ℤ S'.sign Z' d s') := by
  have := G.finite_gridHomology ℤ S.sign Z d s
  have := G'.finite_gridHomology ℤ S'.sign Z' d s'
  have := hG d
  have := hG' d
  have := isTorsionFree_int (G.gridHomology ℤ S.sign Z d s)
  have := isTorsionFree_int (G'.gridHomology ℤ S'.sign Z' d s')
  have h := natCard_gridHomology_zmod_two G S Z d s fun a ha =>
    have := hG (d - 1)
    have := isTorsionFree_int (G.gridHomology ℤ S.sign Z (d - 1) s)
    (smul_eq_zero.1 ha).resolve_left two_ne_zero
  have h' := natCard_gridHomology_zmod_two G' S' Z' d s' fun a ha =>
    have := hG' (d - 1)
    have := isTorsionFree_int (G'.gridHomology ℤ S'.sign Z' (d - 1) s')
    (smul_eq_zero.1 ha).resolve_left two_ne_zero
  rw [G.gridHomology_eq_of_two_eq_zero (k := ZMod 2) (by decide) S.sign (fun _ => 1),
    Nat.card_congr e.toEquiv] at h
  rw [G'.gridHomology_eq_of_two_eq_zero (k := ZMod 2) (by decide) S'.sign (fun _ => 1), h] at h'
  exact ⟨(LinearEquiv.ofFinrankEq _ _ (Nat.pow_right_injective le_rfl h')).toAddEquiv⟩

end FarFloer.LensSpace

end
