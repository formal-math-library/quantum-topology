import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Support
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Exceptional inverse images on formal schemes as unions

The exceptional inverse image `N` of a module along a map of affine formal schemes `Spf B → Spf A`
is a union: the pullback to the closed subscheme `Spec (B / J ^ n)` is the submodule of `N` of the
elements killed by `J ^ n` (`union_injective`, `mem_range_union`).
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace ComplementaryLemmas.UpperShriek

variable {A B : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B]
  (sh : CommRingCat.UpperShriek.{u}) (J : Ideal B) (f : A ⟶ B)
  (hq : ((Ideal.Quotient.mk J).comp f.hom).QuasiFinite)
  (ht : ((Ideal.Quotient.mk J).comp f.hom).FiniteType) (M : ModuleCat.{u} A)

theorem formalSystem_map_succ (n : ℕ) (x : ((formalSystem sh J f hq ht).obj n).obj M) :
    ((formalSystem sh J f hq ht).map (homOfLE n.le_succ)).app M x =
      (formalStep sh J f hq ht n).app M x := by
  have h : (formalSystem sh J f hq ht).map (homOfLE n.le_succ) = _ :=
    Functor.ofSequence_map_homOfLE_succ _ n
  rw [h]
  rfl

theorem formalSystem_map_succ_injective (n : ℕ) :
    Function.Injective (((formalSystem sh J f hq ht).map (homOfLE n.le_succ)).app M) := by
  intro x y h
  rw [formalSystem_map_succ, formalSystem_map_succ] at h
  exact supportInclusion_injective sh
    (f := f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))
    (p := CommRingCat.ofHom (Ideal.Quotient.factorPowSucc J n)) rfl _ _ _ _ _ M
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right n.le_succ)) h

theorem mem_range_formalSystem_map_succ (n : ℕ)
    (x : ((formalSystem sh J f hq ht).obj (n + 1)).obj M) :
    x ∈ Set.range (((formalSystem sh J f hq ht).map (homOfLE n.le_succ)).app M) ↔
      ∀ b ∈ J ^ n, b • x = 0 := by
  have h : Set.range (((formalSystem sh J f hq ht).map (homOfLE n.le_succ)).app M) =
      Set.range ((formalStep sh J f hq ht n).app M) :=
    congrArg Set.range (funext fun x => formalSystem_map_succ sh J f hq ht M n x)
  rw [h]
  refine (mem_range_supportInclusion sh
    (f := f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))
    (p := CommRingCat.ofHom (Ideal.Quotient.factorPowSucc J n)) rfl _ _ _ _ _ M
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right n.le_succ)) x).trans ?_
  refine ⟨fun h b hb => h (Ideal.Quotient.mk _ b) ?_, fun h => ?_⟩
  · rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hb
  · intro y hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact h b (Ideal.Quotient.eq_zero_iff_mem.1 hy)

theorem formalSystem_map_map {n m : ℕ} (h : n ≤ m)
    (x : ((formalSystem sh J f hq ht).obj n).obj M) :
    ((formalSystem sh J f hq ht).map (homOfLE (h.trans m.le_succ))).app M x =
      ((formalSystem sh J f hq ht).map (homOfLE m.le_succ)).app M
        (((formalSystem sh J f hq ht).map (homOfLE h)).app M x) := by
  have : homOfLE (h.trans m.le_succ) = homOfLE h ≫ homOfLE m.le_succ := rfl
  rw [this, CategoryTheory.Functor.map_comp]
  rfl

theorem formalSystem_map_self (n : ℕ) (x : ((formalSystem sh J f hq ht).obj n).obj M) :
    ((formalSystem sh J f hq ht).map (homOfLE (le_refl n))).app M x = x := by
  have : homOfLE (le_refl n) = 𝟙 n := rfl
  rw [this, CategoryTheory.Functor.map_id]
  rfl

/-- The pullbacks of `M` to the `Spec (B / J ^ n)` form an increasing sequence. -/
theorem formalSystem_map_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (((formalSystem sh J f hq ht).map (homOfLE h)).app M) := by
  induction m, h using Nat.le_induction with
  | base => exact fun x y hxy => by rwa [formalSystem_map_self, formalSystem_map_self] at hxy
  | succ m h ih =>
    intro x y hxy
    rw [formalSystem_map_map _ _ _ _ _ _ h, formalSystem_map_map _ _ _ _ _ _ h] at hxy
    exact ih (formalSystem_map_succ_injective sh J f hq ht M m hxy)

theorem smul_eq_zero_of_mem (n : ℕ) (x : ((formalSystem sh J f hq ht).obj n).obj M) {b : B}
    (hb : b ∈ J ^ n) : b • x = 0 := by
  have h (x : (formalStage sh J f hq ht n).obj M) : Ideal.Quotient.mk (J ^ n) b • x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_smul]
  exact h x

/-- In this sequence the pullback to `Spec (B / J ^ n)` consists of the elements killed by
`J ^ n`. -/
theorem mem_range_formalSystem_map {n m : ℕ} (h : n ≤ m)
    (x : ((formalSystem sh J f hq ht).obj m).obj M) :
    x ∈ Set.range (((formalSystem sh J f hq ht).map (homOfLE h)).app M) ↔
      ∀ b ∈ J ^ n, b • x = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ b hb
    rw [← map_smul, smul_eq_zero_of_mem sh J f hq ht M n x hb, map_zero]
  induction m, h using Nat.le_induction with
  | base => exact fun _ => ⟨x, formalSystem_map_self sh J f hq ht M n x⟩
  | succ m h ih =>
    intro hx
    obtain ⟨y, rfl⟩ := (mem_range_formalSystem_map_succ sh J f hq ht M m x).2
      fun b hb => hx b (Ideal.pow_le_pow_right h hb)
    obtain ⟨z, rfl⟩ := ih y fun b hb => formalSystem_map_succ_injective sh J f hq ht M m (by
      rw [map_smul, hx b hb, map_zero])
    exact ⟨z, formalSystem_map_map sh J f hq ht M h z⟩

section

variable {c : Cocone (formalSystem sh J f hq ht)} (hc : IsColimit c)

include hc

/-- The elements of the union, as a colimit of sets. -/
def isColimitForget : IsColimit (((evaluation (ModuleCat.{u} A) (ModuleCat.{u} B)).obj M ⋙
    forget (ModuleCat.{u} B)).mapCocone c) :=
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} B))
  have : PreservesColimitsOfShape ℕ (forget (ModuleCat.{u} B)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits ℕ
  isColimitOfPreserves _ hc

/-- Every element of the union comes from a pullback to some `Spec (B / J ^ n)`. -/
theorem exists_union_eq (x : c.pt.obj M) : ∃ (n : ℕ) (y : _), (c.ι.app n).app M y = x :=
  Types.jointly_surjective _ (isColimitForget sh J f hq ht M hc) x

/-- The pullbacks to the `Spec (B / J ^ n)` are submodules of the union. -/
theorem union_injective (n : ℕ) : Function.Injective ((c.ι.app n).app M) := by
  intro x y h
  obtain ⟨m, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' (isColimitForget sh J f hq ht M hc)
    x y).1 h
  exact formalSystem_map_injective sh J f hq ht M (leOfHom g) hg

omit hc in
theorem union_map {n m : ℕ} (h : n ≤ m) (x : ((formalSystem sh J f hq ht).obj n).obj M) :
    (c.ι.app m).app M (((formalSystem sh J f hq ht).map (homOfLE h)).app M x) =
      (c.ι.app n).app M x := by
  rw [← c.w (homOfLE h)]
  rfl

/-- The pullback to `Spec (B / J ^ n)` consists of the elements of the union killed by `J ^ n`. -/
theorem mem_range_union (n : ℕ) (x : c.pt.obj M) :
    x ∈ Set.range ((c.ι.app n).app M) ↔ ∀ b ∈ J ^ n, b • x = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ b hb
    rw [← map_smul, smul_eq_zero_of_mem sh J f hq ht M n x hb, map_zero]
  · intro h
    obtain ⟨m, y, rfl⟩ := exists_union_eq sh J f hq ht M hc x
    rcases le_total m n with hmn | hmn
    · exact ⟨_, union_map sh J f hq ht M hmn y⟩
    · obtain ⟨z, rfl⟩ := (mem_range_formalSystem_map sh J f hq ht M hmn y).2 fun b hb =>
        union_injective sh J f hq ht M hc m (by rw [map_smul, h b hb, map_zero])
      exact ⟨z, (union_map sh J f hq ht M hmn z).symm⟩

end

end ComplementaryLemmas.UpperShriek
