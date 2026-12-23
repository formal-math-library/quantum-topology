/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SlotsAverage
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.StateVanish
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.NaturalFamily
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegPairing

/-!
# The collars at the top and at the bottom of any weight of a coupon

A matrix on cells with states, summed over the sides of degree one with the weights of the collar at
the top, is the matrix of one morphism of the slits.  The collar at the bottom makes this morphism
into its average, which commutes with the half-braidings.  So the two collars carry every weight of
a coupon to the matrix of a moved morphism of the `G`-centre.

## Main results

* `FieldTheoryResults.CouponWeights.exists_topCollar_sum_eq`: the collar at the top.
* `FieldTheoryResults.CouponWeights.bottomCollar_sum_eq`: the collar at the bottom.
* `FieldTheoryResults.CouponWeights.exists_collars_eq_segMatrix`: both, as a coupon.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT Pivotal
  DefectTQFT DefectTQFT.SurgeryHQFT TensorCat.Grading
open CategoryTheory.PivotalCategoryB (scalarDim)

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C]
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hS : ∀ j, γ.component (deg j) (S j))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)
  (hJ : ∀ j, StateSum.Graded.Covers γ deg S (deg j))
  {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)
  (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsIdempotentComplete C] [DecidableEq G] [Fintype J] [DecidableEq J]
  [Fintype I₀] [MonoidalCategory C] [Group G] [DecidableEq I₀] in
/-- Cells with states end at their last side. -/
theorem endSide_of_isStateCells (t' : J) : ∀ (ts : List (G × J × J)) (v : J)
    (l : List (Cell J I₀)), IsStateCells deg st t' ts v l → endSide v l = t'
  | [], _, [], h => h
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: ts, _, y :: l, h => endSide_of_isStateCells t' ts y.side l h.2

open scoped Classical in
/-- A matrix cut down to the cells with states before a side of degree `a`. -/
def stateMatrix (st : J → J → J → Finset I₀) (deg : J → G) (a : G) (ts us : List (G × J × J))
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) (i u : J) (l y : List (Cell J I₀)) : k :=
  if deg u = a ∧ l ∈ stateLists deg st ts i u ∧ y ∈ stateLists deg st us i u then W i u l y else 0

include hvan in
omit [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C]
  [DecidableEq I₀] in
/-- A sum over all cells is one over the cells with states. -/
theorem sum_cellLists_eq_sum_stateLists (c : List (Cell J I₀) → k) (ts : List (G × J × J))
    (v t' : J) :
    ∑ y ∈ cellLists J I₀ ts.length,
        c y • cellsVector S S' D B B' hR hS ts v y (endTo S t') =
      ∑ y ∈ stateLists deg st ts v t', c y • cellsVector S S' D B B' hR hS ts v y (endTo S t') := by
  classical
  refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
  · exact mem_cellLists_of_length (length_of_isStateCells t' ts v y (mem_stateLists.1 hy))
  · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan t' ts v y
      (fun h => hy (mem_stateLists.2 h)), smul_zero]

omit [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C] in
/-- **A matrix at every last side gives the action at every end**: `f` commutes with morphisms of
the ends and `W` is its matrix at the sides of degree `a`, where the end does not vanish. -/
theorem cellsVector_comp_eq_of_endTo {a : G} {ts us : List (G × J × J)}
    (f : ∀ X : C, slotsObj S S' R ts X ⟶ slotsObj S S' R us X)
    (hf : ∀ {X X' : C} (g : X ⟶ X'), endHom R S S' ts g ≫ f X' = f X ≫ endHom R S S' us g)
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (hW : ∀ i u, deg u = a → ∀ l ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS ts i l (endTo S u) ≫ f (S u) =
        ∑ y ∈ cellLists J I₀ us.length, W i u l y •
          cellsVector S S' D B B' hR hS us i y (endTo S u))
    {X : C} (e : I₀ → ∀ j, S j ⟶ X) (he : ∀ b j, deg j ≠ a → e b j = 0) (i : J) (b : I₀)
    (l : List (Cell J I₀)) (hl : l ∈ cellLists J I₀ ts.length) :
    cellsVector S S' D B B' hR hS ts i l (e b) ≫ f X =
      ∑ y ∈ cellLists J I₀ us.length, ∑ b', keepEnd W i l b y b' •
        cellsVector S S' D B B' hR hS us i y (e b') := by
  classical
  set u := endSide i l with hu'
  have hR' : ∑ y ∈ cellLists J I₀ us.length, ∑ b', keepEnd W i l b y b' •
        cellsVector S S' D B B' hR hS us i y (e b') =
      ∑ y ∈ cellLists J I₀ us.length, if endSide i y = u then
        W i u l y • cellsVector S S' D B B' hR hS us i y (e b) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single b (fun b' _ hb => by simp [keepEnd, hb]) (by simp)]
    simp only [keepEnd, true_and, u]
    split_ifs <;> simp
  rw [hR']
  by_cases hu : deg u = a
  · have h₁ := cellsVector_endTo S S' D B B' hR hS ts i u l (e b)
    rw [if_pos hu'.symm] at h₁
    rw [← h₁, Category.assoc, hf, ← Category.assoc, hW i u hu l hl, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Linear.smul_comp, cellsVector_endTo]
    split_ifs <;> simp
  · have h0 : e b u = 0 := he b u hu
    rw [cellsVector_congr S S' D B B' hR hS ts i l (e b) (fun _ => 0) (hu' ▸ h0),
      cellsVector_zero, zero_comp]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    split_ifs with h
    · rw [cellsVector_congr S S' D B B' hR hS us i y (e b) (fun _ => 0) (h ▸ h0), cellsVector_zero,
        smul_zero]
    · rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] [DecidableEq G] [Fintype J] [DecidableEq J] [Group G] in
/-- A natural family commutes with morphisms of the ends. -/
theorem endHom_endFamily {ts us : List (G × J × J)}
    (M : ∀ U : C, U ⊗ slotsObj S S' R ts (𝟙_ C) ⟶ U ⊗ slotsObj S S' R us (𝟙_ C))
    (hM : ∀ {U U' : C} (g : U ⟶ U'), g ▷ _ ≫ M U' = M U ≫ g ▷ _) {X X' : C} (g : X ⟶ X') :
    endHom R S S' ts g ≫ endFamily S S' M X' = endFamily S S' M X ≫ endHom R S S' us g := by
  simp [endFamily, endHom, reassoc_of% hM g]

section Sides

attribute [local instance] PivotalCategoryB.leftDualPairing

variable (hγ : γ.IsGFusion k) (hdimEq : ∀ j, scalarDim k (S j) = tr (S j) (𝟙 (S j)))
  (htrace : ∀ (z : J) (V : C) (g : S z ⊗ V ⟶ S z ⊗ V),
    tr V (leftPartialTrace (S z) ((S z)ᘁ : C) g) = tr (S z ⊗ V) g)
  {m : ℕ} (e : Fin m → J) (he : γ.IsRepresentativeSimples k 1 fun p => S (e p))
  (he₁ : ∀ p, deg (e p) = 1)

include hcyc hsep hL hB hinv hJ hst hvan hdim hγ hdimEq htrace he he₁

omit [IsIdempotentComplete C] in
/-- **The collar at the top**: for every matrix on cells with states the weighted sum over the
sides of degree one is the matrix of one morphism of the slits. -/
theorem exists_topCollar_sum_eq {a : G} {mA : ℕ} (eA : Fin mA → J)
    (heA : γ.IsRepresentativeSimples k a fun i => S (eA i))
    (hA : ∀ j, deg j = a → ∃ i, eA i = j) {ts us : List (G × J × J)}
    (hts : ∀ t ∈ ts, StateSum.Graded.Covers γ deg S t.1)
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    ∃ X : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C),
      ∀ v t', deg t' = a → ∀ l ∈ stateLists deg st ts v t',
        cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' X (S t') =
          ∑ y ∈ cellLists J I₀ us.length,
            (∑ p, tr (S (e p)) (𝟙 _) * topCollar S deg B B' hB (e p) v t' ts us st
              (keepEnd (stateMatrix st deg a ts us W)) l y) •
              cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  have hzero : ∀ a b c i, i ∉ st a b c → vec012 S S' D B B' a b c i = 0 := fun a b c i hi =>
    (cornerState_eq_zero S S' D B B' a b c i (hvan a b c i hi).1 (hvan a b c i hi).2 0 1 2
      _ _ _).1
  obtain ⟨M, hnat, hM⟩ := exists_endFamily_of_matrix S S' D B B' hR hS hL hst hcyc hdim eA heA
    (us := us) hts W
  let X := ∑ i, scalarDim k (S (eA i)) •
    leftPartialTrace (S (eA i)) ((S (eA i))ᘁ : C) (M (S (eA i)))
  refine ⟨X, fun v t' ht' l hl => ?_⟩
  have hls := mem_stateLists.1 hl
  have hlc : l ∈ cellLists J I₀ ts.length :=
    mem_cellLists_of_length (length_of_isStateCells t' ts v l hls)
  let W₀ := stateMatrix st deg a ts us W
  have hW₀ : ∀ i u, deg u = a → ∀ l' ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS ts i l' (endTo S u) ≫ endFamily S S' M (S u) =
        ∑ y ∈ cellLists J I₀ us.length, W₀ i u l' y •
          cellsVector S S' D B B' hR hS us i y (endTo S u) := by
    intro i u hu l' _
    obtain ⟨p, rfl⟩ := hA u hu
    rw [sum_cellLists_eq_sum_stateLists hR D hS hvan]
    by_cases h : l' ∈ stateLists deg st ts i (eA p)
    · rw [hM p i l' h]
      exact Finset.sum_congr rfl fun y hy => by simp [W₀, stateMatrix, hu, h, hy]
    · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan _ ts i l'
        (fun h' => h (mem_stateLists.2 h')), zero_comp]
      exact (Finset.sum_eq_zero fun y _ => by simp [W₀, stateMatrix, h]).symm
  let i₀ := slotsObjIso R S S' ts (S t')
  let j₀ := slotsObjIso R S S' us (S t')
  let P : ∀ p, S (e p) ⊗ slotsObj S S' R ts (S t') ⟶ S (e p) ⊗ slotsObj S S' R us (S t') :=
    fun p => S (e p) ◁ i₀.hom ≫ ((α_ _ _ _).inv ≫ M (S (e p) ⊗ S t') ≫ (α_ _ _ _).hom) ≫
      S (e p) ◁ j₀.inv
  let Mp := fun p => leftPartialTrace (S (e p)) ((S (e p))ᘁ : C) (P p)
  have hone : ∀ p, cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ Mp p =
      ∑ y ∈ cellLists J I₀ us.length, topCollar S deg B B' hB (e p) v t' ts us st (keepEnd W₀) l y •
        cellsVector S S' D B B' hR hS us v y (endTo S t') := fun p => by
    refine topCollar_spec hR D hS hcyc hsep hL hB hinv hst hzero hdim (e p) v t' ts us
      (by rw [he₁ p, one_mul]; exact hJ v) (P p) (endFamily S S' M (S (e p) ⊗ S t')) ?_ (Mp p)
      (fun f g => ?_) (keepEnd W₀) (fun i b _ l' hl' => ?_) (fun i l' b y b' hne => ?_) l hlc
      (endSide_of_isStateCells t' ts v l hls) (isPushTopCovered_of_deg_eq_one S (he₁ p) hJ l)
    · have h₁ := frontSlots_slotsObjIso (R := R) S S' (S (e p)) ts (S t')
      have h₂ := frontSlots_slotsObjIso (R := R) S S' (S (e p)) us (S t')
      rw [← cancel_mono (slotsObjIso R S S' us (S (e p) ⊗ S t')).hom]
      simp only [P, endFamily, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₂,
        reassoc_of% h₁, i₀, j₀]
      simp
    · simp only [Mp]
      rw [← htrace, leftPartialTrace_comp_left, leftPartialTrace_comp_right]
    · refine cellsVector_comp_eq_of_endTo hR D hS (endFamily S S' M)
        (fun g => endHom_endFamily M hnat g) W₀ hW₀
        (fun b u => vec012 S S' D B B' (e p) u t' b) (fun b u hu => ?_) i b l' hl'
      exact γ.eq_zero_of_ne (by rwa [he₁ p, one_mul, ht']) (hS u)
        (γ.tensor_mem (hS (e p)) (hS t')) _
    · simp only [keepEnd, ne_eq, ite_eq_right_iff, not_forall, W₀, stateMatrix] at hne
      obtain ⟨-, h, -⟩ := hne
      exact isPullTopCovered_of_deg_eq_one S B B' hS hst (he₁ p) hJ _ us i y
        (mem_stateLists.1 h.2.2)
  have key : slotsHom R S S' X (S t') = ∑ p, tr (S (e p)) (𝟙 _) • Mp p := by
    have hs := sum_leftPartialTrace_slide hγ heA he (one_mul a) (ht' ▸ hS t') M hnat
    change i₀.hom ≫ S t' ◁ X ≫ j₀.inv = _
    simp only [X]
    rw [← hs]
    simp only [Mp, P, leftPartialTrace_comp_left, leftPartialTrace_comp_right, ← hdimEq,
      Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rw [key]
  simp only [Preadditive.comp_sum, Linear.comp_smul, hone, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

end Sides

section Bottom

variable {m : ℕ} (e : Fin m → J) (he : γ.IsRepresentativeSimples k 1 fun p => S (e p))
  (he₁ : ∀ p, deg (e p) = 1)

include hcyc hsep hL hB hinv hJ hst hvan hdim he he₁

omit [IsSpherical C] [IsIdempotentComplete C] in
/-- **The collar at the bottom**: the weighted sum over the sides of degree one of a matrix of a
morphism of the slits is the matrix of its average. -/
theorem bottomCollar_sum_eq {a : G} {ts us : List (G × J × J)}
    (X : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C))
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (hW : ∀ i u, deg u = a → ∀ l ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS ts i l (endTo S u) ≫ slotsHom R S S' X (S u) =
        ∑ y ∈ cellLists J I₀ us.length, W i u l y •
          cellsVector S S' D B B' hR hS us i y (endTo S u))
    (hsupp : ∀ i u l y, W i u l y ≠ 0 → y ∈ stateLists deg st us i u)
    (v t' : J) (ht' : deg t' = a) (l : List (Cell J I₀)) (hl : l ∈ stateLists deg st ts v t') :
    cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫
        slotsHom R S S' (slotsAverage hR D e he X) (S t') =
      ∑ y ∈ cellLists J I₀ us.length,
        (∑ p, tr (S (e p)) (𝟙 _) *
          bottomCollar S deg B B' hB (e p) v t' ts us st (keepEnd W) l y) •
          cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  have hzero : ∀ a b c i, i ∉ st a b c → vec012 S S' D B B' a b c i = 0 := fun a b c i hi =>
    (cornerState_eq_zero S S' D B B' a b c i (hvan a b c i hi).1 (hvan a b c i hi).2 0 1 2
      _ _ _).1
  have hls := mem_stateLists.1 hl
  have hlc : l ∈ cellLists J I₀ ts.length :=
    mem_cellLists_of_length (length_of_isStateCells t' ts v l hls)
  let _ := fun p => (D (e p)).exactPairing
  let _ := fun p => (D (e p)).symm.exactPairing
  let T := fun p => rightPartialTrace (S (e p)) (S' (e p))
    (slotsConj hR X (S (e p)) (he.mem p))
  have hone : ∀ p, cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫
        slotsHom R S S' (T p) (S t') =
      ∑ y ∈ cellLists J I₀ us.length,
        bottomCollar S deg B B' hB (e p) v t' ts us st (keepEnd W) l y •
        cellsVector S S' D B B' hR hS us v y (endTo S t') := fun p => by
    have hts' := map_shiftSlit_of_deg_eq_one deg (he₁ p) ts
    have hus' := map_shiftSlit_of_deg_eq_one deg (he₁ p) us
    let N := eqToHom (congrArg (fun q => slotsObj S S' R q (S t' ⊗ S (e p))) hts') ≫
      slotsHom R S S' X (S t' ⊗ S (e p)) ≫
      eqToHom (congrArg (fun q => slotsObj S S' R q (S t' ⊗ S (e p))) hus'.symm)
    have := isIso_pushCuts hR D hS (e p) us (S t')
    let P := pushCuts S S' D hR hS (e p) ts (S t') ≫ N ≫
      inv (pushCuts S S' D hR hS (e p) us (S t'))
    have hP := rightPartialTrace_push_eq hR D hS (he₁ p) X (S t') P (by simp [P, N])
    refine bottomCollar_spec hR D hS hcyc hsep hL hB hinv hst hzero hdim (e p) v t' ts us
      (by rw [he₁ p, mul_one]; exact hJ v) P N (by simp [P]) (slotsHom R S S' (T p) (S t'))
      (fun f g => (trace_whiskerRight_eq D f g P).trans (by rw [hP])) (keepEnd W)
      (fun i b _ l' hl' => ?_) (fun i l' b y b' hne => ?_) l hlc
      (endSide_of_isStateCells t' ts v l hls) (isPushCovered_of_deg_eq_one S (he₁ p) hJ l)
    · have key : ∀ (ts' us' : List (G × J × J)) (h : ts' = ts) (h' : us' = us)
          (c : List (Cell J I₀) → I₀ → k) (ε : I₀ → ∀ j, S j ⟶ S t' ⊗ S (e p)),
          cellsVector S S' D B B' hR hS ts i l' (ε b) ≫ slotsHom R S S' X (S t' ⊗ S (e p)) =
              ∑ y ∈ cellLists J I₀ us.length, ∑ b', c y b' •
                cellsVector S S' D B B' hR hS us i y (ε b') →
          cellsVector S S' D B B' hR hS ts' i l' (ε b) ≫
              eqToHom (congrArg (fun q => slotsObj S S' R q (S t' ⊗ S (e p))) h) ≫
              slotsHom R S S' X (S t' ⊗ S (e p)) ≫
              eqToHom (congrArg (fun q => slotsObj S S' R q (S t' ⊗ S (e p))) h'.symm) =
            ∑ y ∈ cellLists J I₀ us.length, ∑ b', c y b' •
              cellsVector S S' D B B' hR hS us' i y (ε b') := by
        rintro _ _ rfl rfl c ε h
        simpa using h
      refine key _ _ hts' hus' _ (fun b u => vec012 S S' D B B' t' u (e p) b) ?_
      refine cellsVector_comp_eq_of_endTo hR D hS (fun Y => slotsHom R S S' X Y)
        (fun g => endHom_slotsHom X g) W hW (fun b u => vec012 S S' D B B' t' u (e p) b)
        (fun b u hu => ?_) i b l' hl'
      exact γ.eq_zero_of_ne (by rwa [he₁ p, mul_one, ht']) (hS u)
        (γ.tensor_mem (hS t') (hS (e p))) _
    · simp only [keepEnd, ne_eq, ite_eq_right_iff, not_forall] at hne
      exact isPullCovered_of_deg_eq_one S B B' hS hst (he₁ p) hJ hinv _ us i y
        (mem_stateLists.1 (hsupp _ _ _ _ hne.2))
  have key : slotsHom R S S' (slotsAverage hR D e he X) (S t') =
      ∑ p, tr (S (e p)) (𝟙 _) • slotsHom R S S' (T p) (S t') := by
    rw [slotsAverage_eq]
    simp [slotsHom, T, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [key]
  simp only [Preadditive.comp_sum, Linear.comp_smul, hone, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

end Bottom

section Coupon

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable (an : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {ι : Type} (hi lo : ι → J) {w : ∀ g, Fin (n g) → k}
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _) (hw0 : ∀ g i, w g i ≠ 0)
  (hγ : γ.IsGFusion k) (hdimEq : ∀ j, scalarDim k (S j) = tr (S j) (𝟙 (S j)))
  (htrace : ∀ (z : J) (V : C) (g : S z ⊗ V ⟶ S z ⊗ V),
    tr V (leftPartialTrace (S z) ((S z)ᘁ : C) g) = tr (S z ⊗ V) g)
  (htr : tr (𝟙_ C) (𝟙 _) = 1) (hone : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, c • 𝟙 (𝟙_ C) = f)
  {m : ℕ} (e : Fin m → J) (he : γ.IsRepresentativeSimples k 1 fun p => S (e p))
  (he₁ : ∀ p, deg (e p) = 1) (hu : ∃ p, Nonempty (S (e p) ≅ 𝟙_ C))

include hcyc hsep hL hB hinv hJ hst hvan hdim hw hγ hdimEq htrace htr hone he he₁ hu

/-- **The two collars carry any weights to those of coupons**: for any matrices `W` on cells with
states there are morphisms of the centre whose matrices are the sums over the sides of degree one
of `W` in the collar at the top and then in the collar at the bottom. -/
theorem exists_collars_eq_segMatrix {M : ℕ} (inputs outputs : Fin M → List (G × ι))
    (shift : Fin M → G) (a : Fin M → G)
    (hrep : ∀ c, ∃ (mA : ℕ) (eA : Fin mA → J),
      γ.IsRepresentativeSimples k (a c) (fun i => S (eA i)) ∧
        ∀ j, deg j = a c → ∃ i, eA i = j)
    (hout : ∀ c, ∀ t ∈ dualRow hi lo ((outputs c).map (moveLabel (shift c))),
      StateSum.Graded.Covers γ deg S t.1)
    (hin : ∀ c, ∀ t ∈ dualRow hi lo ((inputs c).map (moveLabel (shift c))),
      StateSum.Graded.Covers γ deg S t.1)
    (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    ∃ f : ∀ c, rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (inputs c) ⟶
        rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (outputs c),
      ∀ (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
          slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C)),
      (∀ c,
        letI := rowPairing hR an cr D hi lo hw0 ((inputs c).map (moveLabel (shift c)))
        letI := rowPairing hR an cr D hi lo hw0 ((outputs c).map (moveLabel (shift c)))
        mc c = rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
            ((inputs c).map (moveLabel (shift c)))).1 _
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
            ((outputs c).map (moveLabel (shift c)))).1 _
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
                (inputs c)).hom ≫
            ((Crossing.structure' an cr).action.F (shift c)).map (f c) ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
              (outputs c)).inv).f) →
      ∀ c v t', deg t' = a c →
        ∀ l ∈ stateLists deg st (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) v t',
        ∀ y ∈ stateLists deg st (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) v t',
        segMatrix S S' D B B' hR hS hi lo inputs outputs shift mc c v t' l y =
          ∑ p, tr (S (e p)) (𝟙 _) * bottomCollar S deg B B' hB (e p) v t'
            (dualRow hi lo ((outputs c).map (moveLabel (shift c))))
            (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) st
            (keepEnd (stateMatrix st deg (a c)
              (dualRow hi lo ((outputs c).map (moveLabel (shift c))))
              (dualRow hi lo ((inputs c).map (moveLabel (shift c))))
              fun i u l' y' => ∑ q, tr (S (e q)) (𝟙 _) * topCollar S deg B B' hB (e q) i u
                (dualRow hi lo ((outputs c).map (moveLabel (shift c))))
                (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) st
                (keepEnd (stateMatrix st deg (a c)
                  (dualRow hi lo ((outputs c).map (moveLabel (shift c))))
                  (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (W c))) l' y')) l y := by
  classical
  let ts := fun c => dualRow hi lo ((outputs c).map (moveLabel (shift c)))
  let us := fun c => dualRow hi lo ((inputs c).map (moveLabel (shift c)))
  let T : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k := fun c i u l' y' =>
    ∑ q, tr (S (e q)) (𝟙 _) * topCollar S deg B B' hB (e q) i u (ts c) (us c) st
      (keepEnd (stateMatrix st deg (a c) (ts c) (us c) (W c))) l' y'
  have main : ∀ c, ∃ f : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (inputs c) ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (outputs c),
      letI := rowPairing hR an cr D hi lo hw0 ((inputs c).map (moveLabel (shift c)))
      letI := rowPairing hR an cr D hi lo hw0 ((outputs c).map (moveLabel (shift c)))
      ∀ v t', deg t' = a c → ∀ l ∈ stateLists deg st (ts c) v t',
        cellsVector S S' D B B' hR hS (ts c) v l (endTo S t') ≫ slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
            ((inputs c).map (moveLabel (shift c)))).1 _
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
            ((outputs c).map (moveLabel (shift c)))).1 _
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
                (inputs c)).hom ≫
            ((Crossing.structure' an cr).action.F (shift c)).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
              (outputs c)).inv).f) (S t') =
          ∑ y ∈ stateLists deg st (us c) v t',
            (∑ p, tr (S (e p)) (𝟙 _) * bottomCollar S deg B B' hB (e p) v t' (ts c) (us c) st
              (keepEnd (stateMatrix st deg (a c) (ts c) (us c) (T c))) l y) •
              cellsVector S S' D B B' hR hS (us c) v y (endTo S t') := by
    intro c
    obtain ⟨mA, eA, heA, hA⟩ := hrep c
    obtain ⟨X, hX⟩ := exists_topCollar_sum_eq hR D hS hcyc hsep hL hB hinv hJ hst hvan hdim hγ
      hdimEq htrace e he he₁ eA heA hA (us := us c) (hout c) (W c)
    obtain ⟨f, hf⟩ := exists_rightMate_moved_eq hR an cr D hi lo hw hw0 (shift c) (inputs c)
      (outputs c) (slotsAverage hR D e he X)
      (fun U hU => slotsAverage_comm hR D e he hcyc htr hone hu X U hU)
    refine ⟨f, fun v t' ht' l hl => ?_⟩
    rw [hf, ← sum_cellLists_eq_sum_stateLists hR D hS hvan]
    refine bottomCollar_sum_eq hR D hS hcyc hsep hL hB hinv hJ hst hvan hdim e he he₁ X
      (stateMatrix st deg (a c) (ts c) (us c) (T c)) (fun i u hu l' _ => ?_)
      (fun i u l' y hne => ?_) v t' ht' l hl
    · rw [sum_cellLists_eq_sum_stateLists hR D hS hvan]
      by_cases h : l' ∈ stateLists deg st (ts c) i u
      · rw [hX i u hu l' h, sum_cellLists_eq_sum_stateLists hR D hS hvan]
        exact Finset.sum_congr rfl fun y hy => by rw [stateMatrix, if_pos ⟨hu, h, hy⟩]
      · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan _ (ts c) i l'
          (fun h' => h (mem_stateLists.2 h')), zero_comp]
        exact (Finset.sum_eq_zero fun y _ => by simp [stateMatrix, h]).symm
    · simp only [stateMatrix, ne_eq, ite_eq_right_iff, not_forall] at hne
      exact hne.1.2.2
  choose f hf using main
  refine ⟨f, fun mc hmc c v t' ht' l hl y hy => ?_⟩
  have h := hf c v t' ht' l hl
  rw [← hmc c] at h
  simp only [segMatrix, segPairing, segWeight]
  exact (congrArg (fun q => cellsDims tr S v y * (tr (S v) (𝟙 _))⁻¹ * tr (S v) q)
    (Category.assoc _ _ _)).trans
      (tr_cellsVector_comp_cellsCovector S S' D B B' hR hS hL hst hcyc hdim (hin c) v t' _ _ h
        (mem_stateLists.1 hy))

end Coupon

end FieldTheoryResults.CouponWeights

end
