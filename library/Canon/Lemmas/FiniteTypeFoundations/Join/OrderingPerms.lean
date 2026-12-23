import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.Jacobi.TreeIso
import Mathlib.Data.Fintype.Perm

/-!
# The reorderings of a diagram as renamings of its legs

Listing the legs at some sites in all possible orders is renaming the legs by the permutations
that keep the site of every leg and fix the legs at the other sites.

## Main definitions and results

* `FiniteTypeFoundations.legPerms`: these permutations.
* `FiniteTypeFoundations.sum_map_reorderings`: the sum over the reorderings.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {Y : Type} (D : TangleDiagram Y)

open Classical in
/-- The permutations of the legs that keep the site of every leg and fix the legs outside the
sites of the list. -/
def legPerms (l : List Y) : Finset (Equiv.Perm D.L) :=
  Finset.univ.filter fun π => ∀ x, D.site (π x) = D.site x ∧ (D.site x ∉ l → π x = x)

variable {D}

theorem mem_legPerms {l : List Y} {π : Equiv.Perm D.L} :
    π ∈ legPerms D l ↔ ∀ x, D.site (π x) = D.site x ∧ (D.site x ∉ l → π x = x) := by
  simp [legPerms]

theorem symm_mem_legPerms {l : List Y} {π : Equiv.Perm D.L} (h : π ∈ legPerms D l) :
    π.symm ∈ legPerms D l := mem_legPerms.mpr fun x => by
  obtain ⟨h1, h2⟩ := mem_legPerms.mp h (π.symm x)
  rw [π.apply_symm_apply] at h1 h2
  exact ⟨h1.symm, fun hx => (h2 (h1 ▸ hx)).symm⟩

/-- Legs at a site outside the list stay in their list. -/
theorem map_legs_of_notMem {l : List Y} {π : Equiv.Perm D.L} (h : π ∈ legPerms D l) {t : Y}
    (ht : t ∉ l) : (D.legs t).map π = D.legs t := by
  refine TangleDiagram.map_eq_self fun x hx => (mem_legPerms.mp h x).2 ?_
  rwa [D.site_eq_of_mem hx]

/-- The legs at a site are permuted. -/
theorem map_legs_perm {l : List Y} {π : Equiv.Perm D.L} (h : π ∈ legPerms D l) (t : Y) :
    ((D.legs t).map π).Perm (D.legs t) := by
  refine (List.perm_ext_iff_of_nodup ((D.legs_nodup t).map π.injective) (D.legs_nodup t)).mpr
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have := D.mem_legs_site (π x)
    rwa [(mem_legPerms.mp h x).1, D.site_eq_of_mem hx] at this
  · refine List.mem_map.mpr ⟨π.symm z, ?_, π.apply_symm_apply z⟩
    have := D.mem_legs_site (π.symm z)
    rwa [(mem_legPerms.mp (symm_mem_legPerms h) z).1, D.site_eq_of_mem hz] at this

/-- Every ordering of the legs at a site comes from such a permutation. -/
theorem exists_map_legs_eq [DecidableEq Y] {a : Y} {p : List D.L} (hp : p.Perm (D.legs a)) :
    ∃ σ ∈ legPerms D [a], (D.legs a).map σ = p := by
  classical
  have hlen : p.length = (D.legs a).length := hp.length_eq
  let f : D.L → D.L := fun x =>
    if h : x ∈ D.legs a then p[(D.legs a).idxOf x]'(hlen ▸ List.idxOf_lt_length_iff.mpr h) else x
  have hmem : ∀ x, x ∈ D.legs a → f x ∈ D.legs a := fun x hx => by
    simp only [f, dif_pos hx]
    exact hp.mem_iff.mp (List.getElem_mem _)
  have hinj : Function.Injective f := fun x y e => by
    by_cases hx : x ∈ D.legs a <;> by_cases hy : y ∈ D.legs a
    · simp only [f, dif_pos hx, dif_pos hy] at e
      exact (List.idxOf_inj hx).mp ((hp.nodup_iff.mpr (D.legs_nodup a)).getElem_inj_iff.mp e)
    · have h := hmem x hx
      rw [e] at h
      simp only [f, dif_neg hy] at h
      exact absurd h hy
    · have h := hmem y hy
      rw [← e] at h
      simp only [f, dif_neg hx] at h
      exact absurd h hx
    · simpa only [f, dif_neg hx, dif_neg hy] using e
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), mem_legPerms.mpr
    fun x => ?_, ?_⟩
  · by_cases hx : x ∈ D.legs a
    · refine ⟨(D.site_eq_of_mem (hmem x hx)).trans (D.site_eq_of_mem hx).symm, fun h => ?_⟩
      exact absurd (List.mem_singleton.mpr (D.site_eq_of_mem hx)) h
    · exact ⟨congrArg D.site (dif_neg hx), fun _ => dif_neg hx⟩
  · refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    rw [List.getElem_map]
    have hi : i < (D.legs a).length := hlen ▸ h2
    change f ((D.legs a)[i]) = _
    simp only [f, dif_pos (List.getElem_mem hi), (D.legs_nodup a).idxOf_getElem i hi]

variable [DecidableEq Y]

/-- **The sum over the reorderings** is the sum over the permutations. -/
theorem sum_map_reorderings {M : Type*} [AddCommMonoid M] (f : TangleDiagram Y → M) {l : List Y}
    (hl : l.Nodup) :
    ((D.reorderings l).map f).sum = ∑ π ∈ legPerms D l, f (D.permLegs π.symm) := by
  classical
  induction l generalizing f with
  | nil =>
    have h : legPerms D [] = {1} := Finset.ext fun π => by
      rw [mem_legPerms, Finset.mem_singleton]
      exact ⟨fun h => Equiv.ext fun x => (h x).2 List.not_mem_nil,
        fun h x => by subst h; exact ⟨rfl, fun _ => rfl⟩⟩
    rw [h, Finset.sum_singleton, TangleDiagram.reorderings_nil, List.map_singleton,
      List.sum_singleton]
    refine congrArg f ?_
    exact (TangleDiagram.mk_legs_congr D.graph (funext fun s => List.map_id (D.legs s)) ..).symm
  | cons a l ih =>
    obtain ⟨hal, hl'⟩ := List.nodup_cons.mp hl
    rw [TangleDiagram.reorderings_cons, TangleSpace.list_sum_map_flatMap]
    refine (ih (fun E => (((E.legs a).permutations.map fun p => E.setLegs a p).map f).sum)
      hl').trans ?_
    have hfix : ∀ π ∈ legPerms D l, ∀ x, D.site x = a → π x = x := fun π hπ x hx =>
      (mem_legPerms.mp hπ x).2 (hx ▸ hal)
    have step : ∀ π ∈ legPerms D l,
        ((((D.permLegs π.symm).legs a).permutations.map fun p =>
          (D.permLegs π.symm).setLegs a p).map f).sum =
          ∑ τ ∈ legPerms D [a], f (D.permLegs (π * τ).symm) := by
      intro π hπ
      have hla : (D.permLegs π.symm).legs a = D.legs a :=
        map_legs_of_notMem (symm_mem_legPerms hπ) hal
      rw [List.map_map]
      refine (List.sum_toFinset _ (List.nodup_permutations _
        ((D.permLegs π.symm).legs_nodup a))).symm.trans (Eq.symm ?_)
      refine Finset.sum_bij (fun τ _ => ((D.legs a).map τ.symm : List D.L)) (fun τ hτ => ?_)
        (fun τ hτ τ' hτ' e => ?_) (fun p hp => ?_) fun τ hτ => ?_
      · refine List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)
        exact (map_legs_perm (symm_mem_legPerms hτ) a).trans (List.Perm.of_eq hla.symm)
      · refine Equiv.symm_bijective.injective (Equiv.ext fun x => ?_)
        by_cases hx : x ∈ D.legs a
        · exact List.map_inj_left.mp e x hx
        · have hs : D.site x ∉ [a] := fun h =>
            hx (List.mem_singleton.mp h ▸ D.mem_legs_site x)
          rw [(mem_legPerms.mp (symm_mem_legPerms hτ) x).2 hs,
            (mem_legPerms.mp (symm_mem_legPerms hτ') x).2 hs]
      · have hp' : p.Perm (D.legs a) :=
          (List.mem_permutations.mp (List.mem_toFinset.mp hp)).trans (List.Perm.of_eq hla)
        obtain ⟨σ, hσ, hσp⟩ := exists_map_legs_eq (D := D) hp'
        exact ⟨σ.symm, symm_mem_legPerms hσ, by rw [Equiv.symm_symm]; exact hσp⟩
      · refine congrArg f (TangleDiagram.mk_legs_congr D.graph (funext fun t => ?_) ..)
        by_cases ht : t = a
        · subst ht
          rw [Function.update_self, (D.permLegs π.symm).reorder_of_perm
            ((map_legs_perm (symm_mem_legPerms hτ) t).trans (List.Perm.of_eq hla.symm))]
          refine List.map_congr_left fun x hx => ?_
          change τ.symm (π.symm x) = τ.symm x
          rw [hfix π.symm (symm_mem_legPerms hπ) x (D.site_eq_of_mem hx)]
        · rw [Function.update_of_ne ht]
          refine List.map_congr_left fun x hx => ?_
          change τ.symm (π.symm x) = π.symm x
          refine (mem_legPerms.mp (symm_mem_legPerms hτ) _).2 fun h => ht ?_
          rw [← List.mem_singleton.mp h, (mem_legPerms.mp (symm_mem_legPerms hπ) x).1,
            D.site_eq_of_mem hx]
    rw [Finset.sum_congr rfl step, ← Finset.sum_product']
    have hτfix : ∀ τ ∈ legPerms D [a], ∀ x, D.site x ≠ a → τ x = x := fun τ hτ x hx =>
      (mem_legPerms.mp hτ x).2 fun h => hx (List.mem_singleton.mp h)
    refine Finset.sum_bij (fun pt _ => pt.1 * pt.2) (fun pt hpt => ?_)
      (fun pt hpt qu hqu e => ?_) (fun ρ hρ => ?_) fun pt hpt => rfl
    · obtain ⟨hπ, hτ⟩ := Finset.mem_product.mp hpt
      refine mem_legPerms.mpr fun x => ⟨?_, fun hx => ?_⟩
      · rw [Equiv.Perm.mul_apply, (mem_legPerms.mp hπ _).1, (mem_legPerms.mp hτ x).1]
      · rw [List.mem_cons, not_or] at hx
        rw [Equiv.Perm.mul_apply, hτfix _ hτ x hx.1, (mem_legPerms.mp hπ x).2 hx.2]
    · obtain ⟨hπ, hτ⟩ := Finset.mem_product.mp hpt
      obtain ⟨hπ', hτ'⟩ := Finset.mem_product.mp hqu
      have h2 : pt.2 = qu.2 := Equiv.ext fun x => by
        by_cases hx : D.site x = a
        · have e' := Equiv.ext_iff.mp e x
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            hfix _ hπ _ ((mem_legPerms.mp hτ x).1.trans hx),
            hfix _ hπ' _ ((mem_legPerms.mp hτ' x).1.trans hx)] at e'
          exact e'
        · rw [hτfix _ hτ x hx, hτfix _ hτ' x hx]
      refine Prod.ext ?_ h2
      rw [h2] at e
      exact mul_right_cancel e
    · have h1 := mem_legPerms.mp hρ
      let τ : Equiv.Perm D.L :=
        { toFun := fun x => if D.site x = a then ρ x else x
          invFun := fun x => if D.site x = a then ρ.symm x else x
          left_inv := fun x => by
            by_cases hx : D.site x = a <;> simp [hx, (h1 x).1]
          right_inv := fun x => by
            have := (mem_legPerms.mp (symm_mem_legPerms hρ) x).1
            by_cases hx : D.site x = a <;> simp [hx, this] }
      have hτ : τ ∈ legPerms D [a] := mem_legPerms.mpr fun x => by
        change D.site (if D.site x = a then ρ x else x) = D.site x ∧
          (D.site x ∉ [a] → (if D.site x = a then ρ x else x) = x)
        by_cases hx : D.site x = a
        · rw [if_pos hx]
          exact ⟨(h1 x).1, fun h => absurd (List.mem_singleton.mpr hx) h⟩
        · rw [if_neg hx]
          exact ⟨rfl, fun _ => rfl⟩
      refine ⟨(ρ * τ.symm, τ), Finset.mem_product.mpr ⟨mem_legPerms.mpr fun x => ?_, hτ⟩, ?_⟩
      · change D.site (ρ (if D.site x = a then ρ.symm x else x)) = D.site x ∧
          (D.site x ∉ l → ρ (if D.site x = a then ρ.symm x else x) = x)
        by_cases hx : D.site x = a
        · rw [if_pos hx, ρ.apply_symm_apply]
          exact ⟨rfl, fun _ => rfl⟩
        · rw [if_neg hx]
          exact ⟨(h1 x).1, fun hl => (h1 x).2 fun h => by
            rcases List.mem_cons.mp h with h | h
            exacts [hx h, hl h]⟩
      · ext x
        simp

end FiniteTypeFoundations

end
