import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCover
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy

/-!
# Maps into the connective cover

Over an algebra without elements of negative degree, classes of maps of degree `n ≥ 0` from a
semifree module without homology in negative degrees to any module `M` are the same as classes of
maps to the connective cover of `M`.

## Main results

* `DerivedGeometry.SemifreeModule.homComp_connectiveCoverι_bijective`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {Q : SemifreeModule A} {M : DGModule A}
  (hA : ∀ e < 0, A.deg e = ⊥)

/-- A map of degree `n ≥ 0` that kills the elements of negative degree, and sends those of degree
zero to cycles if `n = 0`, has values in the connective cover. -/
theorem exists_connectiveCoverι_comp_eq {n : ℤ} (hn : 0 ≤ n)
    {h : Q.toDGModule.carrier →+ M.carrier} (hh : h ∈ gradedHom Q.toDGModule M n)
    (hneg : ∀ m < 0, ∀ x ∈ Q.toDGModule.deg m, h x = 0)
    (hzero : n = 0 → ∀ x ∈ Q.toDGModule.deg 0, M.d (h x) = 0) :
    ∃ h' ∈ gradedHom Q.toDGModule (M.connectiveCover 0 hA) n,
      ∀ x, (M.connectiveCoverι 0 hA).toLinearMap (h' x) = h x := by
  have hmem : ∀ x, h x ∈ M.coverSubmodule 0 hA := fun x => by
    induction x using DGModule.induction_on with
    | h₀ => rw [map_zero]; exact zero_mem _
    | hadd y z hy hz => rw [map_add]; exact add_mem hy hz
    | hmem m y hy =>
      rcases lt_or_ge m 0 with hm | hm
      · rw [hneg m hm y hy]
        exact zero_mem _
      refine coverPiece_mem (m := m + n) hA ?_
      rcases (add_nonneg hm hn).lt_or_eq with h' | h'
      · rw [coverPiece_of_lt h']
        exact hh.1 hy
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        rw [add_zero, coverPiece_self]
        exact ⟨by simpa using hh.1 hy, hzero rfl y hy⟩
  exact ⟨AddMonoidHom.mk' (fun x => ⟨h x, hmem x⟩) fun x y => Subtype.ext (map_add h x y),
    ⟨fun hx => hh.1 hx, fun ha x => Subtype.ext (hh.2 ha x)⟩, fun x => rfl⟩

/-- **Maps into the connective cover.**  Classes of maps of degree `n ≥ 0` out of a semifree module
without homology in negative degrees factor uniquely through the connective cover. -/
theorem homComp_connectiveCoverι_bijective (hQ : ∀ m < 0, Q.toDGModule.HomologyVanishes m) {n : ℤ}
    (hn : 0 ≤ n) : Function.Bijective (homComp (M := Q.toDGModule) (add_zero n)
      (homClass (homCycleOfHom (M.connectiveCoverι 0 hA)))) := by
  obtain ⟨s, hs, hsid, hsneg⟩ := exists_truncation hA hQ
  let ι := M.connectiveCoverι 0 hA
  have hι : Function.Injective ι.toLinearMap := Subtype.val_injective
  have hsd : ∀ x, Q.toDGModule.d (s x) = s (Q.toDGModule.d x) := fun x =>
    (homCycles_zero_d ⟨s, hs⟩ x).symm
  have key : ∀ {l : ℤ} {h : Q.toDGModule.carrier →+ M.carrier}
      {h' : Q.toDGModule.carrier →+ (M.connectiveCover 0 hA).carrier},
      (∀ x, ι.toLinearMap (h' x) = h (s x)) → ∀ x,
        ι.toLinearMap (homD Q.toDGModule _ l h' x) = homD Q.toDGModule M l h (s x) :=
    fun {l h h'} e x => by
      rw [homD_apply, homD_apply, map_sub, map_zsmul, ι.map_d, e, e, hsd]
  have hcomp : ∀ {N : DGModule A} {n : ℤ} {f : Q.toDGModule.carrier →+ N.carrier},
      f ∈ homCycles Q.toDGModule N n → f - f.comp s ∈ homBoundaries Q.toDGModule N n :=
    fun {N n f} hf => by
      have h := comp_boundary_right (zero_add n) hf hsid
      rwa [AddMonoidHom.comp_sub, AddMonoidHom.comp_id] at h
  refine ⟨(injective_iff_map_eq_zero _).2 fun g hg => ?_, fun f => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨h, hh, e⟩ := (homClass_eq_zero_iff _).1 hg
    have hhs : h.comp s ∈ gradedHom Q.toDGModule M (n + 1) := by
      have := comp_mem_gradedHom hh hs.1
      rwa [zero_add] at this
    obtain ⟨h', hh', e'⟩ := exists_connectiveCoverι_comp_eq hA (by omega) hhs
      (fun m hm x hx => by rw [AddMonoidHom.comp_apply, hsneg m hm x hx, map_zero])
      fun h0 => absurd h0 (by omega)
    have hb : g.1.comp s ∈ homBoundaries Q.toDGModule (M.connectiveCover 0 hA) n := by
      exact ⟨h', hh', AddMonoidHom.ext fun x => hι ((key e' x).trans (DFunLike.congr_fun e (s x)))⟩
    have h := add_mem (hcomp g.2) hb
    rw [sub_add_cancel] at h
    exact (QuotientAddGroup.eq_zero_iff _).2 h
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
    obtain ⟨f', hf', e'⟩ := exists_connectiveCoverι_comp_eq hA hn
      (comp_mem_homCycles (zero_add n) f.2 hs).1
      (fun m hm x hx => by rw [AddMonoidHom.comp_apply, hsneg m hm x hx, map_zero])
      fun h0 x hx => by
        subst h0
        have h := DFunLike.congr_fun (show homD Q.toDGModule M 0 f.1 = 0 from f.2.2) (s x)
        rw [homD_apply, hsd, hsneg (0 - 1) (by norm_num) _ (Q.toDGModule.d_mem hx), map_zero,
          smul_zero, sub_zero] at h
        exact h
    have hc : f' ∈ homCycles Q.toDGModule (M.connectiveCover 0 hA) n :=
      ⟨hf', AddMonoidHom.ext fun x => hι ((key e' x).trans
        ((DFunLike.congr_fun (show homD Q.toDGModule M n f.1 = 0 from f.2.2) (s x)).trans
          (map_zero ι.toLinearMap).symm))⟩
    refine ⟨homClass ⟨f', hc⟩, (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm⟩
    refine AddSubgroup.mem_addSubgroupOf.2 ?_
    have h := hcomp f.2
    rwa [show f.1.comp s = ι.toLinearMap.toAddMonoidHom.comp f' from
      AddMonoidHom.ext fun x => (e' x).symm] at h

end DerivedGeometry.SemifreeModule
