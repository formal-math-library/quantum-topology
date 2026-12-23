/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.VectorialStack.TruncatedNerve
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Chain homotopies give simplicial homotopies

Two maps from a simplicial set `Y` to the simplicial set of a complex `D` of modules are homotopic
if the corresponding maps from the normalised chains of `Y` to `D` are chain homotopic. The chain
homotopy gives the values of a chain map on those simplices of the cylinder `Y ⊗ Δ[1]` whose last
edge joins the two ends.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory SSet

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {C D : ChainComplex (ModuleCat.{u} k) ℕ} {φ : C ⟶ D}
  (h : Homotopy φ 0) {X : SSet.{u}} (e : ∀ n, X _⦋n⦌ → C.X n)

/-- The value of the homotopy at a simplex `x` of the cylinder whose vertices lie at the ends `a`:
`φ` on the first end, zero on the second end, and the chain homotopy on the last face of `x` if the
last edge joins the ends. -/
def cylinderValue : ∀ n, X _⦋n⦌ → (Fin (n + 1) → Fin 2) → D.X n
  | 0, x, a => if a 0 = 0 then φ.f 0 (e 0 x) else 0
  | n + 1, x, a =>
    if a (Fin.last _) = 0 then φ.f (n + 1) (e (n + 1) x) else
      if a (Fin.last n).castSucc = 0 then
        (-1 : ℤ) ^ (n + 1) • h.hom n (n + 1) (e n (X.δ (Fin.last _) x)) else 0

theorem cylinderValue_of_last {n : ℕ} (x : X _⦋n⦌) {a : Fin (n + 1) → Fin 2}
    (ha : a (Fin.last n) = 0) : cylinderValue h e n x a = φ.f n (e n x) := by
  cases n with
  | zero => exact if_pos ha
  | succ n => exact if_pos ha

theorem cylinderValue_of_edge {n : ℕ} (x : X _⦋n + 1⦌) {a : Fin (n + 2) → Fin 2}
    (ha : a (Fin.last _) ≠ 0) (ha' : a (Fin.last n).castSucc = 0) :
    cylinderValue h e (n + 1) x a =
      (-1 : ℤ) ^ (n + 1) • h.hom n (n + 1) (e n (X.δ (Fin.last _) x)) :=
  (if_neg ha).trans (if_pos ha')

theorem cylinderValue_of_castSucc {n : ℕ} (x : X _⦋n + 1⦌) {a : Fin (n + 2) → Fin 2}
    (ha : a (Fin.last _) ≠ 0) (ha' : a (Fin.last n).castSucc ≠ 0) :
    cylinderValue h e (n + 1) x a = 0 :=
  (if_neg ha).trans (if_neg ha')

theorem cylinderValue_of_forall {n : ℕ} (x : X _⦋n⦌) {a : Fin (n + 1) → Fin 2}
    (ha : ∀ i, a i ≠ 0) : cylinderValue h e n x a = 0 := by
  cases n with
  | zero => exact if_neg (ha 0)
  | succ n => exact cylinderValue_of_castSucc h e x (ha _) (ha _)

theorem succAbove_le_succ {n : ℕ} (p : Fin (n + 1)) (j : Fin n) : p.succAbove j ≤ j.succ := by
  rw [Fin.succAbove]
  split_ifs
  exacts [Fin.castSucc_lt_succ.le, le_rfl]

theorem homotopy_zero (y : C.X 0) : φ.f 0 y = D.d 1 0 (h.hom 0 1 y) := by
  have := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
    HomologicalComplex.zero_f, add_zero] at this
  rw [this]
  rfl

theorem homotopy_succ (n : ℕ) (y : C.X (n + 1)) : φ.f (n + 1) y =
    h.hom n (n + 1) (C.d (n + 1) n y) + D.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) y) := by
  have := h.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    HomologicalComplex.zero_f, add_zero] at this
  rw [this]
  rfl

variable {e} (he : ∀ n x, C.d (n + 1) n (e (n + 1) x) =
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • e n (X.δ i x))

include he in
/-- The values of the homotopy are compatible with the differentials. -/
theorem d_cylinderValue (n : ℕ) (x : X _⦋n + 1⦌) {a : Fin (n + 2) → Fin 2} (hm : Monotone a) :
    D.d (n + 1) n (cylinderValue h e (n + 1) x a) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      cylinderValue h e n (X.δ i x) (a ∘ i.succAbove) := by
  have hle {i j : Fin (n + 2)} (hij : i ≤ j) (hj : a j = 0) : a i = 0 :=
    Fin.le_zero_iff.1 (hj ▸ hm hij)
  by_cases ha : a (Fin.last _) = 0
  · rw [cylinderValue_of_last h e x ha]
    have hi (i : Fin (n + 2)) : cylinderValue h e n (X.δ i x) (a ∘ i.succAbove) =
        φ.f n (e n (X.δ i x)) :=
      cylinderValue_of_last h e _ (hle (Fin.le_last _) ha)
    simp only [hi, ← map_zsmul, ← map_sum, ← he]
    exact congr($(φ.comm (n + 1) n) (e (n + 1) x))
  · have hs (i : Fin (n + 1)) : (Fin.castSucc i).succAbove (Fin.last n) = Fin.last (n + 1) := by
      rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i), Fin.succ_last]
    by_cases ha' : a (Fin.last n).castSucc = 0
    · rw [cylinderValue_of_edge h e x ha ha', Fin.sum_univ_castSucc,
        cylinderValue_of_last h e (X.δ (Fin.last _) x)
          (by rwa [Function.comp_apply, Fin.succAbove_last]), map_zsmul, Fin.val_last]
      cases n with
      | zero =>
        have h0 : cylinderValue h e 0 (X.δ (Fin.castSucc 0) x)
            (a ∘ (Fin.castSucc 0).succAbove) = 0 :=
          if_neg ha
        rw [Fin.sum_univ_one, h0, smul_zero]
        exact (congrArg (_ • ·) (homotopy_zero h _).symm).trans (zero_add _).symm
      | succ n =>
        have hi (i : Fin (n + 2)) : cylinderValue h e (n + 1) (X.δ i.castSucc x)
            (a ∘ i.castSucc.succAbove) = (-1 : ℤ) ^ (n + 1) •
              h.hom n (n + 1) (e n (X.δ i (X.δ (Fin.last _) x))) := by
          have hl : i.castSucc.succAbove (Fin.last n).castSucc ≤ (Fin.last (n + 1)).castSucc :=
            (succAbove_le_succ _ _).trans_eq (Fin.succ_castSucc _)
          exact (cylinderValue_of_edge h e (a := a ∘ i.castSucc.succAbove) _
            (by rwa [Function.comp_apply, hs]) (hle hl ha')).trans
              (congrArg (fun y => (-1 : ℤ) ^ (n + 1) • h.hom n (n + 1) (e n y))
                congr($(X.δ_comp_δ (Fin.le_last i)) x).symm)
        simp only [hi, Fin.val_castSucc, smul_comm _ ((-1 : ℤ) ^ (n + 1)), ← Finset.smul_sum,
          ← map_zsmul (h.hom n (n + 1)).hom, ← map_sum]
        rw [← he n (X.δ (Fin.last _) x), homotopy_succ h n, map_zsmul, smul_add,
          pow_succ (-1 : ℤ) (n + 1), mul_neg_one, neg_smul, neg_smul]
        exact (add_neg_cancel_left _ _).symm
    · rw [cylinderValue_of_castSucc h e x ha ha', map_zero]
      cases n with
      | zero =>
        have h0 : ∀ i : Fin 2, (a ∘ i.succAbove) 0 ≠ 0 := Fin.forall_fin_two.2 ⟨ha, ha'⟩
        exact (Finset.sum_eq_zero fun i _ =>
          (congrArg (_ • ·) (if_neg (h0 i))).trans (smul_zero _)).symm
      | succ n =>
        have h0 (i : Fin (n + 1)) : cylinderValue h e (n + 1) (X.δ i.castSucc.castSucc x)
            (a ∘ i.castSucc.castSucc.succAbove) = 0 := by
          refine cylinderValue_of_castSucc h e (a := a ∘ i.castSucc.castSucc.succAbove) _
            (by rwa [Function.comp_apply, hs]) ?_
          rwa [Function.comp_apply, Fin.succAbove_castSucc_of_le _ _
            (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)), Fin.succ_castSucc, Fin.succ_last]
        have h1 : a ((Fin.last (n + 1)).castSucc.succAbove (Fin.last n).castSucc) =
            a (Fin.last n).castSucc.castSucc := by
          rw [Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last _)]
        have h2 : a ((Fin.last (n + 2)).succAbove (Fin.last (n + 1))) ≠ 0 := by
          rwa [Fin.succAbove_last]
        have h3 : a ((Fin.last (n + 2)).succAbove (Fin.last n).castSucc) =
            a (Fin.last n).castSucc.castSucc := by
          rw [Fin.succAbove_last]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [h0, smul_zero, Finset.sum_const_zero, zero_add]
        by_cases hc : a (Fin.last n).castSucc.castSucc = 0
        · rw [cylinderValue_of_edge h e (a := a ∘ (Fin.last (n + 1)).castSucc.succAbove) _
              (by rwa [Function.comp_apply, hs]) (h1.trans hc),
            cylinderValue_of_edge h e (a := a ∘ (Fin.last (n + 2)).succAbove) _ h2 (h3.trans hc)]
          have hx : X.δ (Fin.last (n + 1)) (X.δ (Fin.last (n + 1)).castSucc x) =
              X.δ (Fin.last (n + 1)) (X.δ (Fin.last (n + 2)) x) :=
            congr($(X.δ_comp_δ_self (i := Fin.last (n + 1))) x)
          rw [hx, Fin.val_castSucc, Fin.val_last, Fin.val_last, pow_succ (-1 : ℤ) (n + 1),
            mul_neg_one, neg_smul, add_neg_cancel]
        · rw [cylinderValue_of_castSucc h e (a := a ∘ (Fin.last (n + 1)).castSucc.succAbove) _
              (by rwa [Function.comp_apply, hs]) (h1.trans_ne hc),
            cylinderValue_of_castSucc h e (a := a ∘ (Fin.last (n + 2)).succAbove) _ h2
              (h3.trans_ne hc), smul_zero, smul_zero, add_zero]

/-- The free simplicial module on a simplicial set. -/
abbrev freeModules (k : Type u) [CommRing k] : SSet.{u} ⥤ SimplicialObject (ModuleCat.{u} k) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (ModuleCat.free k)

/-- The boundary of a simplex. -/
theorem d_freeMk (Y : SSet.{u}) (n : ℕ) (y : Y _⦋n + 1⦌) :
    ((alternatingFaceMapComplex (ModuleCat.{u} k)).obj ((freeModules k).obj Y)).d (n + 1) n
        (ModuleCat.freeMk y) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ModuleCat.freeMk (Y.δ i y) := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  refine (LinearMap.congr_fun (ModuleCat.hom_sum _ _) (ModuleCat.freeMk y)).trans ?_
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (ModuleCat.free_map_apply (R := k) (Y.δ i) y)

/-- A chain homotopy to zero as a chain map on the cylinder. -/
def cylinderMap (E : (alternatingFaceMapComplex _).obj ((freeModules k).obj X) ⟶ C) :
    (alternatingFaceMapComplex _).obj ((freeModules k).obj (X ⊗ Δ[1])) ⟶ D where
  f n := ModuleCat.freeDesc (↾fun s : (X ⊗ Δ[1] : SSet.{u}) _⦋n⦌ =>
    cylinderValue h (fun n x => E.f n (ModuleCat.freeMk x)) n s.1 fun j => s.2 j)
  comm' i n hi := by
    obtain rfl : n + 1 = i := hi
    refine ModuleCat.free_hom_ext fun s => ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ModuleCat.freeDesc_apply,
      d_freeMk, map_sum]
    refine (d_cylinderValue h (e := fun n x => E.f n (ModuleCat.freeMk x)) (fun n x => ?_) n s.1
      (stdSimplex.monotone_apply s.2)).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    · rw [← ConcreteCategory.comp_apply, E.comm, ConcreteCategory.comp_apply, d_freeMk, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
    · rw [map_zsmul, ModuleCat.freeDesc_apply]
      rfl

/-- On the first end the map on the cylinder is `φ`. -/
theorem map_ι₀_cylinderMap (E : (alternatingFaceMapComplex _).obj ((freeModules k).obj X) ⟶ C) :
    (alternatingFaceMapComplex _).map ((freeModules k).map ι₀) ≫ cylinderMap h E = E ≫ φ := by
  ext n : 1
  refine ModuleCat.free_hom_ext fun x => ?_
  refine (congrArg ((cylinderMap h E).f n)
    (ModuleCat.free_map_apply (R := k) (ι₀.app _) x)).trans ?_
  exact (ModuleCat.freeDesc_apply _ _).trans
    (cylinderValue_of_last h (fun n x => E.f n (ModuleCat.freeMk x)) x (a := fun _ => 0) rfl)

/-- On the second end the map on the cylinder is zero. -/
theorem map_ι₁_cylinderMap (E : (alternatingFaceMapComplex _).obj ((freeModules k).obj X) ⟶ C) :
    (alternatingFaceMapComplex _).map ((freeModules k).map ι₁) ≫ cylinderMap h E = 0 := by
  ext n : 1
  refine ModuleCat.free_hom_ext fun x => ?_
  refine (congrArg ((cylinderMap h E).f n)
    (ModuleCat.free_map_apply (R := k) (ι₁.app _) x)).trans ?_
  exact (ModuleCat.freeDesc_apply _ _).trans (cylinderValue_of_forall h
    (fun n x => E.f n (ModuleCat.freeMk x)) x (a := fun _ => 1) fun _ => one_ne_zero)

/-- The normalised chains of the free simplicial module are left adjoint to the simplicial set of a
complex. -/
def chainsAdjoint (k : Type u) [CommRing k] :
    freeModules k ⋙ Abelian.DoldKan.N ⊣ simplicialSetOf k :=
  ((ModuleCat.adj k).whiskerRight SimplexCategoryᵒᵖ).comp
    Abelian.DoldKan.equivalence.toAdjunction

variable {Y : SSet.{u}} {u v : Y ⟶ (simplicialSetOf k).obj D}

/-- **Maps to the simplicial set of a complex are homotopic if the corresponding chain maps
are.** -/
def homotopyOfChains (h : Homotopy (((chainsAdjoint k).homEquiv Y D).symm u)
    (((chainsAdjoint k).homEquiv Y D).symm v)) : SSet.Homotopy u v := by
  let u' := ((chainsAdjoint k).homEquiv Y D).symm u
  let v' := ((chainsAdjoint k).homEquiv Y D).symm v
  let p : (alternatingFaceMapComplex _).obj ((freeModules k).obj Y) ⟶
      (freeModules k ⋙ Abelian.DoldKan.N).obj Y :=
    DoldKan.PInftyToNormalizedMooreComplex ((freeModules k).obj Y)
  let q : (alternatingFaceMapComplex _).obj ((freeModules k).obj (Y ⊗ Δ[1])) ⟶ D :=
    (alternatingFaceMapComplex _).map ((freeModules k).map (CartesianMonoidalCategory.fst _ _)) ≫
      p ≫ v' + cylinderMap (Homotopy.equivSubZero h) p
  have key (i : Y ⟶ Y ⊗ Δ[1]) {w : Y ⟶ _}
      (hi : (alternatingFaceMapComplex _).map ((freeModules k).map i) ≫ q =
        p ≫ ((chainsAdjoint k).homEquiv Y D).symm w) :
      i ≫ (chainsAdjoint k).homEquiv (Y ⊗ Δ[1]) D (inclusionOfMooreComplexMap _ ≫ q) = w := by
    rw [← Adjunction.homEquiv_naturality_left]
    refine (Equiv.eq_symm_apply _).1 ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q) ((inclusionOfMooreComplex _).naturality _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (DoldKan.splitMonoInclusionOfMooreComplexMap _).id).trans (Category.id_comp _))
  have hfst (i : Y ⟶ Y ⊗ Δ[1]) (hi : i ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 Y) :
      (alternatingFaceMapComplex _).map ((freeModules k).map i) ≫ q = p ≫ v' +
        (alternatingFaceMapComplex _).map ((freeModules k).map i) ≫
          cylinderMap (Homotopy.equivSubZero h) p := by
    rw [Preadditive.comp_add, ← Functor.map_comp_assoc, ← Functor.map_comp, hi,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact SSet.RelativeMorphism.Homotopy.mk
    ((chainsAdjoint k).homEquiv (Y ⊗ Δ[1]) D (inclusionOfMooreComplexMap _ ≫ q))
    (key ι₀ (w := u) (by
      rw [hfst ι₀ rfl, map_ι₀_cylinderMap, Preadditive.comp_sub, add_sub_cancel]))
    (key ι₁ (w := v) (by rw [hfst ι₁ rfl, map_ι₁_cylinderMap, add_zero]))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim))

end ComplementaryLemmas
