/-
An endomorphism of the fundamental group of a standard surface fixing the based loops `αᵢ`, `βᵢ`
is the identity.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceLoops
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceType
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.GroupTheory.MilnorCongruence.Subword
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# The based loops detect endomorphisms of the fundamental group

The classes of `αᵢ` and `βᵢ` are a basis of the abelianised fundamental group of `F_g`, which is
free.  An endomorphism fixing them is the identity modulo every term of the lower central series,
by induction on the term, and these terms meet in the trivial subgroup.

## Main results

* `FiniteTypeFoundations.SurfaceLoops.eq_id_of_fix_alphaLoop_betaLoop`.
-/

open Set Topology
open scoped commutatorElement
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.SurfaceLoops

/-- Only the unit of a free group is in all terms of the lower central series. -/
theorem eq_one_of_mem_lowerCentralSeries {X : Type*} {x : FreeGroup X}
    (h : ∀ n, x ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n) : x = 1 := by
  classical
  refine FreeGroup.magnus_injective ℤ X ?_
  rw [map_one]
  refine Units.ext (FreeAlgebra.ext_wordCoeffL fun w => ?_)
  by_cases hw : w = 1
  · subst hw
    rw [Units.val_one, FreeAlgebra.wordCoeffL_one, if_pos rfl]
    exact FreeGroup.magnusCoeff_nil x
  · have h0 := FreeGroup.lowerCentralSeries_le_magnusCongruenceSubgroup (d := 0) le_rfl
      (h w.toList.length) w.toList (List.Sublist.refl _) fun e => hw
        (FreeMonoid.toList.injective e)
    rw [zero_dvd_iff, FreeGroup.magnusSubwordCoeff] at h0
    rw [Units.val_one, FreeAlgebra.wordCoeffL_one, if_neg hw]
    exact h0

/-- A surjection of a free group of finite rank onto the free abelian group of that rank kills
only the commutator subgroup. -/
theorem ker_le_commutator {X : Type*} [Finite X]
    {Φ : FreeGroup X →* Multiplicative (X → ℤ)} (hΦ : Function.Surjective Φ) :
    Φ.ker ≤ commutator (FreeGroup X) := by
  classical
  have := Fintype.ofFinite X
  let P : FreeGroup X →* Multiplicative (X → ℤ) :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (Pi.single x 1)
  let L : (X → ℤ) →ₗ[ℤ] (X → ℤ) :=
    Fintype.linearCombination ℤ fun x => Multiplicative.toAdd (Φ (FreeGroup.of x))
  let C : (X → ℤ) →ₗ[ℤ] Additive (Abelianization (FreeGroup X)) :=
    Fintype.linearCombination ℤ fun x => Additive.ofMul (Abelianization.of (FreeGroup.of x))
  have hL : (AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp P = Φ :=
    FreeGroup.ext_hom _ _ fun x => by
      simp [P, L, Fintype.linearCombination_apply_single]
  have hC : (AddMonoidHom.toMultiplicativeLeft C.toAddMonoidHom).comp P = Abelianization.of :=
    FreeGroup.ext_hom _ _ fun x => by
      simp [P, C, Fintype.linearCombination_apply_single]
  have hsurj : Function.Surjective L := fun v => by
    obtain ⟨x, hx⟩ := hΦ (Multiplicative.ofAdd v)
    rw [← hL] at hx
    exact ⟨Multiplicative.toAdd (P x), congrArg Multiplicative.toAdd hx⟩
  intro x hx
  have hP : Multiplicative.toAdd (P x) = 0 :=
    OrzechProperty.injective_of_surjective_endomorphism L hsurj (by
      rw [map_zero]
      rw [MonoidHom.mem_ker, ← hL] at hx
      exact congrArg Multiplicative.toAdd hx)
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← hC]
  show Additive.toMul (C (Multiplicative.toAdd (P x))) = 1
  rw [hP, map_zero]
  rfl

/-- An endomorphism fixing elements that span the abelianisation is the identity modulo each term
of the lower central series. -/
theorem div_mem_lowerCentralSeries {G : Type*} [Group G] (φ : G →* G) (s : Set G)
    (hs : ∀ x ∈ s, φ x = x) (hgen : Subgroup.closure s ⊔ commutator G = ⊤) (n : ℕ) (x : G) :
    φ x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    set N := (⊤ : Subgroup G).lowerCentralSeries (n + 1)
    have hcomm : ∀ a b : G, Commute (QuotientGroup.mk (φ a * a⁻¹) : G ⧸ N)
        (QuotientGroup.mk b) := fun a b => by
      rw [commute_iff_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm,
        QuotientGroup.eq, show (b * (φ a * a⁻¹))⁻¹ * (φ a * a⁻¹ * b) =
          ⁅(φ a * a⁻¹)⁻¹, b⁻¹⁆ by simp only [commutatorElement_def]; group]
      exact Subgroup.commutator_mem_commutator (inv_mem (ih a)) (Subgroup.mem_top _)
    let δ : G →* G ⧸ N :=
      { toFun := fun a => QuotientGroup.mk (φ a * a⁻¹)
        map_one' := by simp
        map_mul' := fun a b => by
          rw [map_mul, mul_inv_rev,
            show φ a * φ b * (b⁻¹ * a⁻¹) = φ a * (φ b * b⁻¹) * a⁻¹ by group,
            QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_assoc, (hcomm b a⁻¹).eq,
            ← mul_assoc, ← QuotientGroup.mk_mul] }
    have hle : Subgroup.closure s ⊔ commutator G ≤ δ.ker := by
      refine sup_le (Subgroup.closure_le _ |>.2 fun a ha => ?_) ?_
      · show QuotientGroup.mk (φ a * a⁻¹) = 1
        rw [hs a ha, mul_inv_cancel, QuotientGroup.mk_one]
      · rw [commutator_def, Subgroup.commutator_le]
        intro a _ b _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        have h := hcomm a (φ b * b⁻¹)
        exact h.eq
    rw [hgen] at hle
    exact (QuotientGroup.eq_one_iff _).1 (hle (Subgroup.mem_top x))

/-- An endomorphism of a free group of finite rank fixing elements whose images generate the free
abelian group of that rank is the identity. -/
theorem eq_id_of_fix {G X : Type*} [Group G] [Finite X] (e : G ≃* FreeGroup X)
    {Φ : G →* Multiplicative (X → ℤ)} (s : Set G)
    (hΦ : Subgroup.closure (Φ '' s) = ⊤) {φ : G →* G} (hs : ∀ x ∈ s, φ x = x) (x : G) :
    φ x = x := by
  have hsurj : Function.Surjective (Φ.comp e.symm.toMonoidHom) := fun v => by
    have hv : v ∈ (Subgroup.closure s).map Φ := by
      rw [MonoidHom.map_closure, hΦ]; trivial
    obtain ⟨w, -, rfl⟩ := hv
    exact ⟨e w, by simp⟩
  have hgen : Subgroup.closure (e '' s) ⊔ commutator (FreeGroup X) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : Φ (e.symm y) ∈ (Subgroup.closure s).map Φ := by
      rw [MonoidHom.map_closure, hΦ]; trivial
    obtain ⟨w, hw, hwy⟩ := hy
    rw [← mul_inv_cancel_left (e w) y]
    refine mul_mem (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right (ker_le_commutator hsurj ?_))
    · exact (MonoidHom.map_closure e.toMonoidHom s).le (Subgroup.mem_map_of_mem _ hw)
    · rw [MonoidHom.mem_ker]
      show Φ (e.symm ((e w)⁻¹ * y)) = 1
      simp [hwy]
  have h := eq_one_of_mem_lowerCentralSeries fun n => div_mem_lowerCentralSeries
    (e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom)) (e '' s)
    (fun _ ⟨a, ha, hae⟩ => by simp [← hae, hs a ha]) hgen n (e x)
  exact e.injective (by simpa [mul_inv_eq_one] using h)

open Windings HandleTwist

variable {g : ℕ}

/-- The windings around the cores and along the handles of a class of loops. -/
def windingHom (g : ℕ) : FundamentalGroup (standardSurface g) (surfaceBasepoint g) →*
    Multiplicative (Fin g ⊕ Fin g → ℤ) :=
  AddMonoidHom.toMultiplicativeRight
    (AddMonoidHom.pi fun a : Fin g ⊕ Fin g => (winding
      (Sum.elim (fun i => angleMap i) (fun i => alongMap i) a)).toAddMonoidHom.comp
        (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (surfaceBasepoint g)))

/-- The classes of the loops `αᵢ` and `βᵢ`. -/
def loopClasses (g : ℕ) : Set (FundamentalGroup (standardSurface g) (surfaceBasepoint g)) :=
  range (fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (alphaLoop (n := g) i))) ∪
    range fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (betaLoop (n := g) i))

/-- The windings of the loops `αᵢ`, `βᵢ` generate. -/
theorem closure_windingHom_loopClasses (g : ℕ) :
    Subgroup.closure (windingHom g '' loopClasses g) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have hv : v = ∏ a, Multiplicative.ofAdd (Pi.single a (1 : ℤ)) ^ (Multiplicative.toAdd v a) := by
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_prod]
    simp only [toAdd_zpow, toAdd_ofAdd]
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Subgroup.prod_mem _ fun a _ => Subgroup.zpow_mem _ ?_ _
  rcases a with i | i
  · refine Subgroup.subset_closure ⟨_, Or.inl ⟨i, rfl⟩, Multiplicative.toAdd.injective ?_⟩
    funext b
    rcases b with k | k
    · show winding (angleMap k) (loopClassInt (alphaLoop i)) = _
      simp [core_alphaLoop, Pi.single_apply]
    · show winding (alongMap k) (loopClassInt (alphaLoop i)) = _
      simp [along_alphaLoop]
  · rw [← inv_inv (Multiplicative.ofAdd (Pi.single (M := fun _ : Fin g ⊕ Fin g => ℤ) (Sum.inr i) 1))]
    refine Subgroup.inv_mem _ (Subgroup.subset_closure
      ⟨_, Or.inr ⟨i, rfl⟩, Multiplicative.toAdd.injective ?_⟩)
    funext b
    rcases b with k | k
    · show winding (angleMap k) (loopClassInt (betaLoop i)) = _
      simp [core_betaLoop]
    · show winding (alongMap k) (loopClassInt (betaLoop i)) = _
      rw [along_betaLoop, toAdd_inv, toAdd_ofAdd, Pi.neg_apply, Pi.single_apply]
      rcases eq_or_ne k i with rfl | h
      · rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg fun e => h (Sum.inr.inj e), neg_zero]

/-- The basepoint of `F_g` and the boundary circle. -/
theorem exists_mulEquiv_freeGroup (g : ℕ) :
    Nonempty (FundamentalGroup (standardSurface g) (surfaceBasepoint g) ≃*
      FreeGroup (Fin g ⊕ Fin g)) := by
  have hS := isOfType_standardSurface g
  have hx : surfaceBasepoint g ∈ TopManifold.boundary 2 (standardSurface g) := by
    rw [boundary_standardSurface]; simp [surfaceBasepoint]
  obtain ⟨γ, hγ, hrange, h1⟩ := hS.exists_boundaryCircle hx
  obtain ⟨e, -⟩ := hS.exists_mulEquiv_circleClass γ hγ fun z => by
    have : γ z ∈ TopManifold.boundary 2 (standardSurface g) := hrange ▸ mem_range_self z
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt] at this
  exact ⟨(h1 ▸ e : FundamentalGroup (standardSurface g) (surfaceBasepoint g) ≃* _)⟩

/-- **An endomorphism of the fundamental group of `F_g` fixing `αᵢ` and `βᵢ` is the identity.** -/
theorem eq_id_of_fix_alphaLoop_betaLoop
    {φ : FundamentalGroup (standardSurface g) (surfaceBasepoint g) →*
      FundamentalGroup (standardSurface g) (surfaceBasepoint g)}
    (hφ : ∀ x ∈ loopClasses g, φ x = x) : φ = MonoidHom.id _ := by
  obtain ⟨e⟩ := exists_mulEquiv_freeGroup g
  exact MonoidHom.ext (eq_id_of_fix e (loopClasses g) (closure_windingHom_loopClasses g) hφ)

end FiniteTypeFoundations.SurfaceLoops

end
