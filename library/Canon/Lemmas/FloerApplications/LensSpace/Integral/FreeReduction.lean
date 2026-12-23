/-
Lemmas only: grid homology modulo primes from integral grid homology without torsion.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.TorsionFree

/-!
# Reducing torsion-free integral grid homology

A group modulo `l` vanishes when the integral group of its degree does and the one below has no
`l`-torsion.  For integral groups without torsion the vanishing of the integral group is read
modulo two, so a vanishing group modulo two gives a vanishing group modulo every number: no two
adjacent groups modulo a prime are non-zero if none are modulo two.

## Main results

* `FarFloer.LensSpace.subsingleton_gridHomology_zmod_of_torsionFree`: vanishing modulo two gives
  vanishing modulo every non-zero number.
-/

noncomputable section

namespace FarFloer.LensSpace

open Grid

variable {n : ℕ} (G : Grid.Diagram n) (S : SignAssignment n) (Z : Finset (Fin n))
  (s : G.Component → ℚ) (l : ℕ) [NeZero l]

/-- A group modulo `l` vanishes when the integral group of its degree vanishes and the one below
has no torsion. -/
theorem subsingleton_gridHomology_zmod_of_subsingleton {d : ℤ}
    (h : Subsingleton (G.gridHomology ℤ S.sign Z d s))
    (h' : IsAddTorsionFree (G.gridHomology ℤ S.sign Z (d - 1) s)) :
    Subsingleton (G.gridHomology (ZMod l) S.sign Z d s) := by
  classical
  set δ := G.gridBoundary ℤ S.sign Z with hδ
  set red : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ) →+
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod l) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod l)) with hred
  have hcomm : ∀ w, red (δ w) = G.gridBoundary (ZMod l) S.sign Z (red w) :=
    fun w => G.mapRange_gridBoundary_castAddHom (ZMod l) S Z w
  rw [Diagram.gridHomology, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at h
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 ?_)
  rintro ⟨v, hv, hvA⟩
  let w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ := v.mapRange (fun a => (a.val : ℤ)) (by simp)
  have hw : red w = v := Finsupp.ext fun x => by simp [red, w]
  have hwA : w ∈ G.gradedPiece ℤ Z d s := (Finsupp.mem_supported' ℤ w).2 fun x hx => by
    simp [w, (Finsupp.mem_supported' (ZMod l) v).1 hvA x hx]
  have hdvd : ∀ x, (l : ℤ) ∣ δ w x := fun x =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (by
      have h0 : red (δ w) x = 0 := by rw [hcomm, hw, LinearMap.mem_ker.1 hv]; rfl
      simpa [red] using h0)
  let u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ := (δ w).mapRange (fun a => a / l) (by simp)
  have hu : (l : ℤ) • u = δ w := Finsupp.ext fun x => by
    simp [u, Int.mul_ediv_cancel' (hdvd x)]
  have huA : u ∈ G.gradedPiece ℤ Z (d - 1) s := (Finsupp.mem_supported' ℤ u).2 fun x hx => by
    have := (Finsupp.mem_supported' ℤ _).1 (G.gridBoundary_mem_gradedPiece ℤ S.sign Z
      (d := d - 1) (by rwa [sub_add_cancel])) x hx
    simp [u, δ, this]
  have huker : δ u = 0 := by
    have hsq : δ (δ w) = 0 := by
      rw [hδ, G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ)]
      exact LinearMap.congr_fun
        (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℤ (S.isSignFunction ℤ) Z) w
    rw [← hu, map_smul] at hsq
    exact (smul_eq_zero.1 hsq).resolve_left (Int.natCast_ne_zero.2 (NeZero.ne l))
  -- the class of the divided boundary is killed by `l`, so is zero
  let c : G.gridHomology ℤ S.sign Z (d - 1) s :=
    Submodule.Quotient.mk ⟨u, LinearMap.mem_ker.2 huker, huA⟩
  have hc : (l : ℤ) • c = 0 :=
    (Submodule.Quotient.mk_smul _ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2
      ⟨w, by rwa [sub_add_cancel], hu.symm⟩)
  have := isTorsionFree_int (G.gridHomology ℤ S.sign Z (d - 1) s)
  obtain ⟨t, ht, het⟩ := (Submodule.Quotient.mk_eq_zero _).1
    ((smul_eq_zero.1 hc).resolve_left (Int.natCast_ne_zero.2 (NeZero.ne l)))
  change δ t = u at het
  rw [sub_add_cancel] at ht
  obtain ⟨q, hq, heq⟩ := h ⟨w - (l : ℤ) • t,
    LinearMap.mem_ker.2 (by rw [map_sub, map_smul, het, hu, sub_self]),
    Submodule.sub_mem _ hwA (Submodule.smul_mem _ _ ht)⟩
  change δ q = w - (l : ℤ) • t at heq
  refine ⟨red q, (Finsupp.mem_supported' (ZMod l) _).2 fun x hx => by
    simp [red, (Finsupp.mem_supported' ℤ q).1 hq x hx], ?_⟩
  show G.gridBoundary (ZMod l) S.sign Z (red q) = v
  rw [← hcomm, heq, map_sub, hw, sub_eq_self]
  ext x
  simp [red]

/-- **Vanishing modulo two gives vanishing modulo every non-zero number** in an Alexander grading
whose integral groups have no torsion. -/
theorem subsingleton_gridHomology_zmod_of_torsionFree {d : ℤ}
    (htf : ∀ e, IsAddTorsionFree (G.gridHomology ℤ S.sign Z e s))
    (h : Subsingleton (G.gridHomology (ZMod 2) (fun _ => 1) Z d s)) :
    Subsingleton (G.gridHomology (ZMod l) S.sign Z d s) := by
  have := G.finite_gridHomology ℤ S.sign Z d s
  have := htf d
  have := isTorsionFree_int (G.gridHomology ℤ S.sign Z d s)
  have hcard := natCard_gridHomology_zmod_two G S Z d s fun a ha =>
    have := htf (d - 1)
    have := isTorsionFree_int (G.gridHomology ℤ S.sign Z (d - 1) s)
    (smul_eq_zero.1 ha).resolve_left two_ne_zero
  rw [G.gridHomology_eq_of_two_eq_zero (k := ZMod 2) (by decide) S.sign (fun _ => 1),
    Nat.card_of_subsingleton (0 : G.gridHomology (ZMod 2) (fun _ => 1) Z d s)] at hcard
  refine subsingleton_gridHomology_zmod_of_subsingleton G S Z s l ?_ (htf _)
  refine (Module.finrank_zero_iff (R := ℤ)).1 ?_
  simpa using hcard.symm

end FarFloer.LensSpace

end
