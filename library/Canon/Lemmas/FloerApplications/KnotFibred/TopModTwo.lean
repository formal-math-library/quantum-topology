/-
Lemmas only: integral grid homology that is infinite cyclic in all degrees together has rank one
modulo two.
-/
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.PrimeCoefficients
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# An infinite cyclic group of grid homology modulo two

If the integral group of degree `d - 1` has no element of order two, a cycle modulo two of degree
`d` lifts to an integral cycle.  So if the integral groups of one Alexander grading are together
infinite cyclic, their analogues modulo two are not zero in at most one degree and have at most
one nonzero element there.

## Main results

* `Grid.Diagram.zmod_two_of_addEquiv_int`, `Grid.Diagram.zmod_two_of_finrank_eq_one`
-/

open scoped DirectSum

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n)

/-- A class modulo two lifts to an integral one if the group a degree lower has no element of
order two. -/
theorem exists_integral_lift (S : SignAssignment n) (Z : Finset (Fin n)) {d : ℤ}
    (s : G.Component → ℚ)
    (htor : ∀ u : G.gridHomology ℤ S.sign Z (d - 1) s, (2 : ℤ) • u = 0 → u = 0)
    (v : ↥(LinearMap.ker (G.gridBoundary (ZMod 2) S.sign Z) ⊓ G.gradedPiece (ZMod 2) Z d s)) :
    ∃ w : ↥(LinearMap.ker (G.gridBoundary ℤ S.sign Z) ⊓ G.gradedPiece ℤ Z d s),
      (w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ).mapRange (Int.castAddHom (ZMod 2))
        (map_zero _) = (v : _ →₀ ZMod 2) := by
  classical
  obtain ⟨v, hv, hvA⟩ := v
  set red := fun w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ =>
    w.mapRange (Int.castAddHom (ZMod 2)) (map_zero _) with hred
  let w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ :=
    v.mapRange (fun a => (a.val : ℤ)) (by simp)
  have hw : red w = v := by
    ext x
    simp [red, w]
  have hwA : w ∈ G.gradedPiece ℤ Z d s :=
    (Finsupp.mem_supported' ℤ w).2 fun x hx => by
      simp [w, (Finsupp.mem_supported' (ZMod 2) v).1 hvA x hx]
  have hdvd : ∀ x, (2 : ℤ) ∣ G.gridBoundary ℤ S.sign Z w x := fun x => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have h := G.mapRange_gridBoundary_castAddHom (ZMod 2) S Z w
    have h' := congrArg (fun f => f x) (h.trans ((congrArg _ hw).trans (LinearMap.mem_ker.1 hv)))
    simpa using h'
  let u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ :=
    (G.gridBoundary ℤ S.sign Z w).mapRange (fun a => a / 2) (by simp)
  have hu : (2 : ℤ) • u = G.gridBoundary ℤ S.sign Z w := by
    ext x
    simp [u, Int.mul_ediv_cancel' (hdvd x)]
  have huA : u ∈ G.gradedPiece ℤ Z (d - 1) s := by
    refine (Finsupp.mem_supported' ℤ u).2 fun x hx => ?_
    have := (Finsupp.mem_supported' ℤ _).1 (G.gridBoundary_mem_gradedPiece ℤ S.sign Z
      (d := d - 1) (by rwa [sub_add_cancel])) x hx
    simp [u, this]
  have hsq : G.gridBoundary ℤ S.sign Z (G.gridBoundary ℤ S.sign Z w) = 0 := by
    rw [G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ)]
    exact LinearMap.congr_fun
      (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℤ (S.isSignFunction ℤ) Z) w
  have huker : G.gridBoundary ℤ S.sign Z u = 0 := by
    rw [← hu, map_smul] at hsq
    exact (smul_eq_zero.1 hsq).resolve_left two_ne_zero
  let uc : ↥(LinearMap.ker (G.gridBoundary ℤ S.sign Z) ⊓ G.gradedPiece ℤ Z (d - 1) s) :=
    ⟨u, LinearMap.mem_ker.2 huker, huA⟩
  -- twice its class is zero
  have h2 : (2 : ℤ) • (Submodule.Quotient.mk uc : G.gridHomology ℤ S.sign Z (d - 1) s) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact ⟨w, by rwa [sub_add_cancel], hu.symm⟩
  obtain ⟨t, ht, het⟩ := (Submodule.Quotient.mk_eq_zero _).1 (htor _ h2)
  change G.gridBoundary ℤ S.sign Z t = u at het
  rw [sub_add_cancel] at ht
  refine ⟨⟨w - (2 : ℤ) • t, LinearMap.mem_ker.2 (by rw [map_sub, map_smul, het, hu, sub_self]),
    Submodule.sub_mem _ hwA (Submodule.smul_mem _ _ ht)⟩, ?_⟩
  ext x
  have hwx : ((w x : ℤ) : ZMod 2) = v x := by simp [w]
  simp [hwx, show (2 : ZMod 2) = 0 by decide]

/-- **An infinite cyclic top modulo two**: at most one degree, and one nonzero element there. -/
theorem zmod_two_of_addEquiv_int (S : SignAssignment n) (Z : Finset (Fin n))
    (s : G.Component → ℚ) (E : (⨁ d : ℤ, G.gridHomology ℤ S.sign Z d s) ≃+ ℤ) :
    (∀ d d', Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) Z d s) →
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) Z d' s) → d = d') ∧
    ∀ d (u v : G.gridHomology (ZMod 2) (fun _ => 1) Z d s), u ≠ 0 → v ≠ 0 → u = v := by
  classical
  suffices H : (∀ d d', Nontrivial (G.gridHomology (ZMod 2) S.sign Z d s) →
      Nontrivial (G.gridHomology (ZMod 2) S.sign Z d' s) → d = d') ∧
      ∀ d (u v : G.gridHomology (ZMod 2) S.sign Z d s), u ≠ 0 → v ≠ 0 → u = v by
    have key : ∀ d, G.gridHomology (ZMod 2) (fun _ => 1) Z d s =
        G.gridHomology (ZMod 2) S.sign Z d s := fun d =>
      G.gridHomology_eq_of_two_eq_zero (by decide) _ _ Z d s
    refine ⟨fun d d' => ?_, fun d => ?_⟩
    · rw [key d, key d']
      exact H.1 d d'
    · rw [key d]
      exact H.2 d
  let ι : ∀ d, G.gridHomology ℤ S.sign Z d s → ℤ := fun d x =>
    E (DirectSum.of (fun d : ℤ => G.gridHomology ℤ S.sign Z d s) d x)
  have hι : ∀ d, Function.Injective (ι d) := fun d =>
    E.injective.comp (DirectSum.of_injective (β := fun d : ℤ => G.gridHomology ℤ S.sign Z d s) d)
  have htor : ∀ d (u : G.gridHomology ℤ S.sign Z d s), (2 : ℤ) • u = 0 → u = 0 := fun d u hu => by
    refine hι d ?_
    have h : ι d ((2 : ℤ) • u) = 2 * ι d u := by
      show E (DirectSum.of _ d ((2 : ℤ) • u)) = _
      rw [map_zsmul, map_zsmul]
      rfl
    rw [hu] at h
    simp only [ι, map_zero] at h ⊢
    omega
  have hone : ∀ d d', Nontrivial (G.gridHomology ℤ S.sign Z d s) →
      Nontrivial (G.gridHomology ℤ S.sign Z d' s) → d = d' := fun d d' hd hd' => by
    obtain ⟨a, ha⟩ := exists_ne (0 : G.gridHomology ℤ S.sign Z d s)
    obtain ⟨b, hb⟩ := exists_ne (0 : G.gridHomology ℤ S.sign Z d' s)
    by_contra hne
    have hA : ι d a ≠ 0 := fun h => ha (hι d (h.trans (by simp [ι])))
    have h : ι d' (ι d a • b) = ι d (ι d' b • a) := by
      simp only [ι, map_zsmul, smul_eq_mul]
      ring
    have h' := congrArg (fun z : ⨁ d : ℤ, G.gridHomology ℤ S.sign Z d s => z d') (E.injective h)
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)] at h'
    refine hA ?_
    have h'' : ι d a * ι d' b = 0 := by
      have := congrArg (ι d') h'
      simpa [ι, map_zsmul] using this
    exact (mul_eq_zero.1 h'').resolve_right fun h => hb (hι d' (h.trans (by simp [ι])))
  have hlift : ∀ d (u : G.gridHomology (ZMod 2) S.sign Z d s),
      ∃ (v : ↥(LinearMap.ker (G.gridBoundary (ZMod 2) S.sign Z) ⊓ G.gradedPiece (ZMod 2) Z d s))
        (w : ↥(LinearMap.ker (G.gridBoundary ℤ S.sign Z) ⊓ G.gradedPiece ℤ Z d s)),
        Submodule.Quotient.mk v = u ∧
          (w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ).mapRange (Int.castAddHom (ZMod 2))
            (map_zero _) = (v : _ →₀ ZMod 2) := fun d u => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨w, hw⟩ := G.exists_integral_lift S Z s (htor (d - 1)) v
    exact ⟨v, w, rfl, hw⟩
  -- classes with odd and even integral lifts
  have hred : ∀ d (v v' : ↥(LinearMap.ker (G.gridBoundary (ZMod 2) S.sign Z) ⊓
      G.gradedPiece (ZMod 2) Z d s))
      (w w' : ↥(LinearMap.ker (G.gridBoundary ℤ S.sign Z) ⊓ G.gradedPiece ℤ Z d s)) (a b : ℤ),
      (w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ).mapRange (Int.castAddHom (ZMod 2))
        (map_zero _) = (v : _ →₀ ZMod 2) →
      (w' : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ).mapRange (Int.castAddHom (ZMod 2))
        (map_zero _) = (v' : _ →₀ ZMod 2) →
      a • (Submodule.Quotient.mk w : G.gridHomology ℤ S.sign Z d s) =
        b • Submodule.Quotient.mk w' →
      (a : ZMod 2) • (Submodule.Quotient.mk v : G.gridHomology (ZMod 2) S.sign Z d s) =
        (b : ZMod 2) • Submodule.Quotient.mk v' := fun d v v' w w' a b hw hw' h => by
    obtain ⟨t, ht, het⟩ := (Submodule.Quotient.eq _).1 h
    change G.gridBoundary ℤ S.sign Z t = a • (w : _ →₀ ℤ) - b • (w' : _ →₀ ℤ) at het
    refine (Submodule.Quotient.eq _).2 ⟨t.mapRange (Int.castAddHom (ZMod 2)) (map_zero _),
      (Finsupp.mem_supported' (ZMod 2) _).2 fun x hx => by
        simp [(Finsupp.mem_supported' ℤ t).1 ht x hx], ?_⟩
    show G.gridBoundary (ZMod 2) S.sign Z _ =
      (a : ZMod 2) • (v : _ →₀ ZMod 2) - (b : ZMod 2) • (v' : _ →₀ ZMod 2)
    rw [← G.mapRange_gridBoundary_castAddHom (ZMod 2) S Z t, het, ← hw, ← hw']
    ext x
    simp
  have hne : ∀ d, Nontrivial (G.gridHomology (ZMod 2) S.sign Z d s) →
      Nontrivial (G.gridHomology ℤ S.sign Z d s) := fun d hd => by
    obtain ⟨u, hu⟩ := exists_ne (0 : G.gridHomology (ZMod 2) S.sign Z d s)
    obtain ⟨v, w, rfl, hw⟩ := hlift d u
    refine nontrivial_of_ne (Submodule.Quotient.mk w : G.gridHomology ℤ S.sign Z d s) 0 fun h =>
      hu ?_
    have h' := hred d v v w w 1 0 hw hw (by rw [zero_smul, one_smul]; exact h)
    rwa [Int.cast_one, Int.cast_zero, zero_smul, one_smul] at h'
  refine ⟨fun d d' hd hd' => hone d d' (hne d hd) (hne d' hd'), fun d u v hu hv => ?_⟩
  -- the only group that is not zero has a generator
  have hd := hne d (nontrivial_of_ne u 0 hu)
  set g : G.gridHomology ℤ S.sign Z d s := E.symm 1 d with hgdef
  have hg : ι d g = 1 := by
    show E (DirectSum.of (fun d : ℤ => G.gridHomology ℤ S.sign Z d s) d g) = 1
    rw [← E.eq_symm_apply]
    refine DFinsupp.ext fun d' => ?_
    by_cases h : d' = d
    · subst h
      exact DirectSum.of_eq_same _ _
    · have : Subsingleton (G.gridHomology ℤ S.sign Z d' s) :=
        not_nontrivial_iff_subsingleton.1 fun hn => h (hone d' d hn hd)
      exact Subsingleton.elim _ _
  obtain ⟨w₀, hw₀⟩ := Submodule.Quotient.mk_surjective _ g
  let v₀ : ↥(LinearMap.ker (G.gridBoundary (ZMod 2) S.sign Z) ⊓ G.gradedPiece (ZMod 2) Z d s) :=
    ⟨(w₀ : _ →₀ ℤ).mapRange (Int.castAddHom (ZMod 2)) (map_zero _), LinearMap.mem_ker.2 (by
      rw [← G.mapRange_gridBoundary_castAddHom (ZMod 2) S Z w₀, LinearMap.mem_ker.1 w₀.2.1,
        Finsupp.mapRange_zero]), (Finsupp.mem_supported' (ZMod 2) _).2 fun x hx => by
      simp [(Finsupp.mem_supported' ℤ _).1 w₀.2.2 x hx]⟩
  -- a class modulo two that is not zero is the reduction of the generator
  have hgen : ∀ u : G.gridHomology (ZMod 2) S.sign Z d s, u ≠ 0 →
      u = Submodule.Quotient.mk v₀ := fun u hu => by
    obtain ⟨v, w, rfl, hw⟩ := hlift d u
    set c := ι d (Submodule.Quotient.mk w)
    have h : (1 : ℤ) • (Submodule.Quotient.mk w : G.gridHomology ℤ S.sign Z d s) = c • g := hι d (by
      simp only [ι, map_zsmul, smul_eq_mul, one_smul]
      show c = c * ι d g
      rw [hg, mul_one])
    rw [← hw₀] at h
    have h' := hred d v v₀ w w₀ 1 c hw rfl h
    rw [Int.cast_one, one_smul] at h'
    have hc : (c : ZMod 2) = 1 := by
      by_contra hc
      refine hu ?_
      have h0 : (c : ZMod 2) = 0 := by
        revert hc; generalize (c : ZMod 2) = z; revert z; decide
      rwa [h0, zero_smul] at h'
    rwa [hc, one_smul] at h'
  exact (hgen u hu).trans (hgen v hv).symm

/-- A top of rank one modulo two has one nonzero class, in one degree. -/
theorem zmod_two_of_finrank_eq_one (S : SignAssignment n) (Z : Finset (Fin n))
    (s : G.Component → ℚ)
    (h : Module.finrank (ZMod 2) (⨁ d : ℤ, G.gridHomology (ZMod 2) S.sign Z d s) = 1) :
    (∀ d d', Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) Z d s) →
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) Z d' s) → d = d') ∧
    ∀ d (u v : G.gridHomology (ZMod 2) (fun _ => 1) Z d s), u ≠ 0 → v ≠ 0 → u = v := by
  classical
  suffices H : ∀ d d' (u : G.gridHomology (ZMod 2) S.sign Z d s)
      (v : G.gridHomology (ZMod 2) S.sign Z d' s), u ≠ 0 → v ≠ 0 →
      DirectSum.lof (ZMod 2) ℤ (fun e => G.gridHomology (ZMod 2) S.sign Z e s) d u =
        DirectSum.lof (ZMod 2) ℤ (fun e => G.gridHomology (ZMod 2) S.sign Z e s) d' v by
    have key : ∀ d, G.gridHomology (ZMod 2) (fun _ => 1) Z d s =
        G.gridHomology (ZMod 2) S.sign Z d s := fun d =>
      G.gridHomology_eq_of_two_eq_zero (by decide) _ _ Z d s
    refine ⟨fun d d' => ?_, fun d => ?_⟩
    · rw [key d, key d']
      intro hd hd'
      obtain ⟨u, hu⟩ := exists_ne (0 : G.gridHomology (ZMod 2) S.sign Z d s)
      obtain ⟨v, hv⟩ := exists_ne (0 : G.gridHomology (ZMod 2) S.sign Z d' s)
      by_contra hne
      have := congrArg (fun x => x d) (H d d' u v hu hv)
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne _ _ _ hne] at this
      exact hu this
    · rw [key d]
      exact fun u v hu hv => DirectSum.of_injective d (H d d u v hu hv)
  intro d d' u v hu hv
  obtain ⟨w, hw⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨a, ha⟩ := hw.2 (DirectSum.lof (ZMod 2) ℤ _ d u)
  obtain ⟨b, hb⟩ := hw.2 (DirectSum.lof (ZMod 2) ℤ _ d' v)
  have hne : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [← ha, ← hb, hne a (fun h0 => hu (DirectSum.of_injective (β := fun e => G.gridHomology (ZMod 2) S.sign Z e s) d (by
    rw [map_zero, ← DirectSum.lof_eq_of (ZMod 2), ← ha, h0, zero_smul]))),
    hne b (fun h0 => hv (DirectSum.of_injective (β := fun e => G.gridHomology (ZMod 2) S.sign Z e s) d' (by
    rw [map_zero, ← DirectSum.lof_eq_of (ZMod 2), ← hb, h0, zero_smul])))]

end Grid.Diagram
