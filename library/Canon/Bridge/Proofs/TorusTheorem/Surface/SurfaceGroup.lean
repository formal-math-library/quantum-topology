/-
Closed surface groups: the torus, and groups that are not abelian.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.ThreeTorus

/-!
# Abelian and other groups of closed surfaces

A closed connected orientable surface with nontrivial abelian group is a torus.  If the group is
not abelian, it has no free abelian subgroup of rank two and no element except the unit commutes
with all squares.

## Main results

* `TorusTheorem.nonempty_homeomorph_torus_of_commute`
* `TorusTheorem.not_exists_injective_hom_of_not_commute`
* `TorusTheorem.infinite_of_not_commute`
* `TorusTheorem.eq_one_of_forall_commute_sq`
-/

open Set Function Canon
open scoped Manifold ContDiff

namespace TorusTheorem

/-- A product of `g ≥ 2` commutators presents a group that is not abelian. -/
theorem exists_not_commute_of_two_le {g : ℕ} (hg : 2 ≤ g) :
    ∃ a b : PresentedGroup {SurfaceWord.orientableWord g}, ¬ Commute a b := by
  let i₀ : Fin g := ⟨0, by omega⟩
  let i₁ : Fin g := ⟨1, by omega⟩
  let f : Fin g × Fin 2 → Equiv.Perm (Fin 3) := fun p =>
    if p.2 = 0 then (if p.1 = i₀ then Equiv.swap 0 1 else if p.1 = i₁ then Equiv.swap 1 2 else 1)
    else 1
  have hf : ∀ r ∈ ({SurfaceWord.orientableWord g} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift f r = 1 := by
    rintro r rfl
    rw [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun p hp => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    simp [map_commutatorElement, f]
  refine ⟨PresentedGroup.of (i₀, 0), PresentedGroup.of (i₁, 0), fun h => ?_⟩
  have h' := h.map (PresentedGroup.toGroup hf)
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  simp [f, hne] at h'
  exact absurd h'.eq (by decide)

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]

/-- **The torus by its group.**  A closed connected orientable surface with nontrivial abelian
fundamental group is a torus. -/
theorem nonempty_homeomorph_torus_of_commute (hor : IsOrientableManifold 2 S)
    (hint : manifoldInterior 2 S = univ) {x : S} [Nontrivial (FundamentalGroup S x)]
    (hab : ∀ a b : FundamentalGroup S x, Commute a b) :
    Nonempty (S ≃ₜ Circle × Circle) := by
  have := hor.1.t2Space
  have := hor.1.secondCountable
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨g, -, hπ⟩ := hor.exists_surfaceGroup hint
  obtain ⟨d⟩ := hπ x
  obtain rfl : g = 1 := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g
      · have : Subsingleton (FundamentalGroup S x) := d.toEquiv.subsingleton_congr.2
          ⟨fun a b => by
            induction a using QuotientGroup.induction_on with | _ a =>
            induction b using QuotientGroup.induction_on with | _ b =>
            exact congrArg _ (Subsingleton.elim a b)⟩
        exact absurd ‹Subsingleton (FundamentalGroup S x)› (not_subsingleton _)
      · rfl
    · obtain ⟨a, b, h⟩ := exists_not_commute_of_two_le hg
      exact absurd (by simpa using (hab (d.symm a) (d.symm b)).map d.toMonoidHom) h
  obtain ⟨A⟩ := nonempty_abelianized_of_surfaceGroup d
  let : CommGroup (FundamentalGroup S x) :=
    { (inferInstance : Group (FundamentalGroup S x)) with mul_comm := fun a b => hab a b }
  let E : FundamentalGroup S x ≃* Multiplicative (ℤ × ℤ) :=
    Abelianization.equivOfComm.trans (AddEquiv.toMultiplicativeRight
      (A.trans (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv))
  obtain ⟨φ, -, -⟩ := exists_homeomorph_inducing
    { compactSpace := ‹_›, t2Space := hor.1.t2Space, secondCountable := hor.1.secondCountable,
      interior_eq_univ := hint }
    isClosedTopologicalManifold_circle_prod hor
    (isOrientableManifold_two_of_prod_real
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        isClosedTopologicalManifold_circle_prod.interior_eq_univ)
      isOrientableManifold_torusLine) (y := ((1 : Circle), (1 : Circle)))
    (E.trans ((FundamentalGroup.torusEquiv (1 : Circle) 1).trans
      (MulEquiv.prodMultiplicative ℤ ℤ).symm).symm)
  exact ⟨φ⟩

variable (hor : IsOrientableManifold 2 S) (hint : manifoldInterior 2 S = univ) {x : S}
  (hna : ∃ a b : FundamentalGroup S x, ¬ Commute a b)

include hor hint hna

/-- A surface group that is not abelian has no free abelian subgroup of rank two. -/
theorem not_exists_injective_hom_of_not_commute :
    ¬ ∃ φ : Multiplicative (ℤ × ℤ) →* FundamentalGroup S x, Injective φ := by
  rintro ⟨φ, hφ⟩
  have := hor.1.t2Space
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 2) (M := S)
  let S₀ : ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  have : ConnectedSpace S₀.carrier := ‹ConnectedSpace S›
  obtain ⟨d, ⟨i, hi⟩, ⟨k, hk⟩⟩ := inCyclic_of_commute_of_not_commute (S := S₀) (x := x) hna
    ((Commute.all (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (Multiplicative.ofAdd (0, 1))).map φ)
  simp only at hi hk
  have h : φ (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ k) =
      φ (Multiplicative.ofAdd (0, 1) ^ i) := by
    rw [map_zpow, map_zpow, ← hi, ← hk, ← zpow_mul, ← zpow_mul, mul_comm]
  have h' := congrArg Multiplicative.toAdd (hφ h)
  simp [Prod.ext_iff] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rw [zpow_zero] at hi
  have h0 := congrArg Multiplicative.toAdd (hφ (hi.symm.trans (map_one φ).symm))
  simp at h0

omit hna in
/-- Two elements of a surface group that do not commute generate a free group on them. -/
private theorem pairsFree : NoncommutingPairsFree (FundamentalGroup S x) := by
  have := hor.1.t2Space
  have := hor.1.secondCountable
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 2) (M := S)
  exact (isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) o x).2

/-- A surface group that is not abelian is infinite. -/
theorem infinite_of_not_commute : Infinite (FundamentalGroup S x) :=
  let ⟨a, b, hab⟩ := hna
  Infinite.of_injective (fun n : ℕ => FreeGroup.lift ![a, b] (FreeGroup.of 0 ^ n))
    ((pairsFree hor hint a b hab).comp
      (injective_pow_iff_not_isOfFinOrder.2 fun h => absurd
        ((FreeGroup.lift fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)).isOfFinOrder h)
        (by simp [not_isOfFinOrder_of_isMulTorsionFree (G := Multiplicative ℤ)])))

/-- In a surface group that is not abelian only the unit commutes with all squares. -/
theorem eq_one_of_forall_commute_sq {z : FundamentalGroup S x}
    (hz : ∀ a : FundamentalGroup S x, Commute (a * a) z) : z = 1 := by
  have hpairs := pairsFree hor hint (x := x)
  have := hor.1.t2Space
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 2) (M := S)
  let S₀ : ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  have : ConnectedSpace S₀.carrier := ‹ConnectedSpace S›
  refine eq_one_of_forall_commute (S := S₀) hna fun a => Commute.symm ?_
  by_contra h
  have h' : Commute (FreeGroup.of (0 : Fin 2) * FreeGroup.of 0) (FreeGroup.of 1) :=
    hpairs a z h (by simpa [map_mul] using (hz a).eq)
  have h'' := h'.map (FreeGroup.lift ![Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, Equiv.swap 0 1])
  simp only [map_mul, FreeGroup.lift_apply_of] at h''
  exact absurd h''.eq (by decide)

end TorusTheorem
