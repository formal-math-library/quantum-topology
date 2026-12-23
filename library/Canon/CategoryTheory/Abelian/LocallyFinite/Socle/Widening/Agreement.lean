import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.Limits

universe v u

namespace CategoryTheory.SocleAgreement

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The socle of a Noetherian object is the least upper bound of its simple subobjects. -/
theorem isLUB_socle (X : C) [IsNoetherianObject X] :
    IsLUB {T : Subobject X | Simple (T : C)} (socle X) := by
  classical
  let M : Set (Subobject X) :=
    {S | ∃ s : Finset (Subobject X), (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S}
  have hne : M.Nonempty := ⟨⊥, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  obtain ⟨s, hs, hm⟩ : socle X ∈ M := wellFounded_gt.min_mem M hne
  refine ⟨fun T (hT : Simple (T : C)) => ?_, fun S hS => ?_⟩
  · have hmem : T ⊔ socle X ∈ M := by
      refine ⟨insert T s, fun U hU => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hU with rfl | hU
        · exact hT
        · exact hs U hU
      · rw [Finset.sup_insert, hm]
        rfl
    have hnlt : ¬ socle X < T ⊔ socle X := wellFounded_gt.not_lt_min M hmem
    have heq : socle X = T ⊔ socle X := (le_sup_right.lt_or_eq).resolve_left hnlt
    rw [heq]
    exact le_sup_left
  · rw [← hm]
    exact Finset.sup_le fun T hT => hS (hs T hT)

/-- A quotient of an Artinian object is Artinian: pulling subobjects back along an epimorphism is
strictly monotone. -/
theorem isArtinianObject_of_epi {X Y : C} (π : X ⟶ Y) [Epi π] [IsArtinianObject X] :
    IsArtinianObject Y := by
  have hback : ∀ S T : Subobject Y,
      (Subobject.pullback π).obj S ≤ (Subobject.pullback π).obj T → S ≤ T := by
    intro S T h
    have hP := Subobject.isPullback π S
    have : Epi (Subobject.pullbackπ π S) := Abelian.epi_fst_of_isLimit _ _ hP.isLimit
    have hw : S.arrow ≫ cokernel.π T.arrow = 0 := by
      rw [← cancel_epi (Subobject.pullbackπ π S), ← Category.assoc, hP.w, comp_zero,
        ← Subobject.ofLE_arrow h, Category.assoc, Category.assoc,
        ← Category.assoc ((Subobject.pullback π).obj T).arrow π,
        ← (Subobject.isPullback π T).w, Category.assoc, cokernel.condition, comp_zero,
        comp_zero]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel T.arrow)) S.arrow hw
    exact Subobject.le_of_comm l hl
  have hsm : StrictMono (Subobject.pullback π).obj := fun S T hST =>
    lt_of_le_not_ge (leOfHom ((Subobject.pullback π).map (homOfLE hST.le)))
      fun h => hST.not_ge (hback T S h)
  exact ⟨hsm.wellFoundedLT⟩

variable [∀ Y : C, IsNoetherianObject Y]

/-- Each step of the socle filtration of an object of finite length is strict until it reaches
the whole object. -/
theorem socleFiltration_lt_succ (X : C) [IsArtinianObject X] (n : ℕ)
    (hn : socleFiltration X n ≠ ⊤) : socleFiltration X n < socleFiltration X (n + 1) := by
  set A := socleFiltration X n with hA
  have hle : A ≤ socleFiltration X (n + 1) := by
    refine Subobject.le_of_factors ((pullback_factors_iff _ _ _).2 ?_)
    rw [cokernel.condition]
    exact Subobject.factors_zero
  refine lt_of_le_of_ne hle fun heq => ?_
  change A = (Subobject.pullback (cokernel.π A.arrow)).obj (socle (cokernel A.arrow)) at heq
  have : IsArtinianObject (cokernel A.arrow) := isArtinianObject_of_epi (cokernel.π A.arrow)
  have hne : ¬ IsZero (cokernel A.arrow) := by
    intro hz
    have := Preadditive.epi_of_isZero_cokernel _ hz
    have : IsIso A.arrow := isIso_of_mono_of_epi _
    exact hn (Subobject.eq_top_of_isIso_arrow A)
  obtain ⟨T, hT⟩ := exists_simple_subobject hne
  have hP := Subobject.isPullback (cokernel.π A.arrow) (socle (cokernel A.arrow))
  have : Epi (Subobject.pullbackπ (cokernel.π A.arrow) (socle (cokernel A.arrow))) :=
    Abelian.epi_fst_of_isLimit _ _ hP.isLimit
  have hw : ((Subobject.pullback (cokernel.π A.arrow)).obj
      (socle (cokernel A.arrow))).arrow ≫ cokernel.π A.arrow = 0 := by
    rw [← heq]
    exact cokernel.condition _
  have h0 : (socle (cokernel A.arrow)).arrow = 0 := by
    rw [← cancel_epi (Subobject.pullbackπ (cokernel.π A.arrow) _), hP.w, hw, comp_zero]
  have hT0 : T.arrow = 0 := by
    rw [← Subobject.ofLE_arrow ((isLUB_socle _).1 hT), h0, comp_zero]
  exact Simple.not_isZero _ (IsZero.of_mono_eq_zero _ hT0)

/-- An object of finite length has finite Loewy length. -/
theorem loewyLength_lt_top (X : C) [IsArtinianObject X] : loewyLength X < ⊤ := by
  by_cases h : ∃ n, socleFiltration X n = ⊤
  · obtain ⟨n, hn⟩ := h
    exact lt_of_le_of_lt (iInf₂_le n hn) (ENat.natCast_lt_top n)
  · push Not at h
    exact absurd (strictMono_nat_of_lt_succ fun n => socleFiltration_lt_succ X n (h n))
      (not_strictMono_of_isNoetherianObject _)

/-- For an object of finite length, the socle filtration is strictly increasing on the indices
`n ≤ Lw(X)`: EGNO's `0 = X_0 ⊂ X_1 ⊂ ⋯ ⊂ X_{Lw(X)} = X`. -/
theorem socleFiltration_strictMonoOn (X : C) [IsArtinianObject X] :
    StrictMonoOn (socleFiltration X) {n : ℕ | (n : ℕ∞) ≤ loewyLength X} := by
  have hmono : Monotone (socleFiltration X) := monotone_nat_of_le_succ fun n => by
    refine Subobject.le_of_factors ((pullback_factors_iff _ _ _).2 ?_)
    rw [cokernel.condition]
    exact Subobject.factors_zero
  intro m _ n (hn : (n : ℕ∞) ≤ loewyLength X) hmn
  have hne : socleFiltration X m ≠ ⊤ := fun htop => by
    have h1 : loewyLength X ≤ m := iInf₂_le m htop
    have h2 : (n : ℕ∞) ≤ m := hn.trans h1
    exact absurd (Nat.cast_le.1 h2) (not_le.2 hmn)
  exact lt_of_lt_of_le (socleFiltration_lt_succ X m hne) (hmono hmn)

end CategoryTheory.SocleAgreement
