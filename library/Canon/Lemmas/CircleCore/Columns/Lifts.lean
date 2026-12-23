/-
Filling two families of wells in a sheet.
-/
import Canon.Lemmas.CircleCore.Columns.FilledPairs
import Canon.Lemmas.CircleCore.Columns.Parts
import Canon.Lemmas.CircleCore.Columns.TwoParts

/-!
# Filling two families of wells

States can be put into the wells of a sheet over two families of wells, in an essentially unique
way.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toLabelledPairs`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {Y Y' : NUpleSimplicialSpace.{u} n}

instance epi_vertices {b : ℕ} (i : Fin (b + 1)) : Epi (vertices b i) :=
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋b⦌ i) := SimplexCategory.isTerminalZero.mono_from _
  inferInstanceAs (Epi (SimplexCategory.const ⦋0⦌ ⦋b⦌ i).op)

/-- **A line beside a state**, with the line beside the surfaces above the state given. -/
theorem exists_line_beside (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (i : Y' ⟶ Y) [Mono i] {m m' : ℕ} {e : Fin 1 ⊕ Fin m' ≃ Fin m}
    {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {φ' : @Quiver.Hom SegalGamma _ m m'}
    (hφ : IsDivision e φ φ')
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {ξ' : @Quiver.Hom SegalGamma _ (1 : ℕ) m'}
    (hξ : ξ ≫ φ = 𝟙 _) (hξ' : ξ ≫ φ' = ξ') {b : ℕ}
    {u : Y' ⟶ (grids R).obj (m, op a, op ⦋b + 1⦌)} (hu : IsWalled x ξ u)
    (hu₁ : u ≫ stepMap φ (𝟙 _) = constAt x (𝟙 _) _ _ _)
    (hu₂ : u ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x ξ _ _ _)
    {v : Y ⟶ (grids R).obj (m', op a, op ⦋b + 1⦌)} (hv : IsWalled x ξ' v)
    (hv' : v ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x ξ' _ _ _)
    {l : Y ⟶ (grids R).obj (m, op a, op ⦋b⦌)} (hl : IsWalled x ξ l)
    (hl' : l ≫ stepMap φ (𝟙 _) = constAt x (𝟙 _) _ _ _)
    (hvl : v ≫ stepMap (𝟙 _) (δ 0).op = l ≫ stepMap φ' (𝟙 _))
    (iv : i ≫ v = u ≫ stepMap φ' (𝟙 _)) (il : i ≫ l = u ≫ stepMap (𝟙 _) (δ 0).op) :
    ∃ P : Y ⟶ (grids R).obj (m, op a, op ⦋b + 1⦌), i ≫ P = u ∧ IsWalled x ξ P ∧
      P ≫ stepMap φ (𝟙 _) = constAt x (𝟙 _) _ _ _ ∧ P ≫ stepMap φ' (𝟙 _) = v ∧
      P ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x ξ _ _ _ ∧ P ≫ stepMap (𝟙 _) (δ 0).op = l := by
  have k₀ : constAt x (𝟙 _) (op a) (op ⦋b + 1⦌) Y ≫ stepMap (𝟙 _) (vertices _ 0) =
      constAt x ξ _ _ _ ≫ stepMap φ (𝟙 _) := by
    rw [constAt_comp_stepMap, constAt_comp_stepMap, hξ]
    rfl
  have k₁ : constAt x (𝟙 _) (op a) (op ⦋b + 1⦌) Y ≫ stepMap (𝟙 _) (δ 0).op =
      l ≫ stepMap φ (𝟙 _) := by
    rw [constAt_comp_stepMap, hl']
    rfl
  have k₂ : v ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x ξ _ _ _ ≫ stepMap φ' (𝟙 _) := by
    rw [constAt_comp_stepMap, hv', hξ']
  obtain ⟨P, h₁, h₂, h₃, h₄, h₅⟩ := hφ.exists_walled hR hR' hR₀ i
    (d := fun j => bif j then op ⦋b⦌ else op ⦋0⦌)
    (w := fun | false => vertices _ 0 | true => (δ 0).op)
    (z := fun | false => constAt x ξ _ _ _ | true => l)
    (fun | false => inferInstance | true => inferInstance) hu (by rw [hξ]; exact isWalled_constAt)
    (by rwa [hξ']) (fun | false => isWalled_constAt | true => hl) (fun | false => k₀ | true => k₁)
    (fun | false => k₂ | true => hvl)
    (fun
      | false, true, _ => fun t t' h =>
        absurd (congrArg (fun g => g.unop.toOrderHom 0) h) (Fin.succ_ne_zero _).symm
      | false, false, h | true, false, h | true, true, h => absurd h (by decide))
    hu₁.symm iv (fun | false => hu₂.symm | true => il)
  exact ⟨P, h₁, h₂, h₃, h₄, h₅ false, h₅ true⟩

/-- **A strip upon the image of another one** under a change of labels. -/
theorem exists_upper (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hS : ∀ m, IsNUpleSegal (R.obj m)) (i : Y' ⟶ Y) [Mono i] {m m' : SegalGamma} (γ : m ⟶ m')
      {N : ℕ}
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {ξ' : @Quiver.Hom SegalGamma _ (1 : ℕ) m'}
    (hξ : ξ ≫ γ = ξ') {P : Y ⟶ (grids R).obj (m, op a, op ⦋N + 1⦌)} (hP : IsWalled x ξ P)
    {l : Y ⟶ (grids R).obj (m, op a, op ⦋N⦌)} (hPl : P ≫ stepMap (𝟙 _) (δ 0).op = l)
    {q : Y ⟶ (grids R).obj (m', op a, op ⦋N + 1⦌)} (hq : IsWalled x ξ' q)
    (hql : q ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = l ≫ stepMap γ (𝟙 _))
    {u : Y' ⟶ (grids R).obj (m', op a, op ⦋N + 2⦌)} (hu : IsWalled x ξ' u)
    (hu₁ : u ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = (i ≫ P) ≫ stepMap γ (𝟙 _))
    (hu₂ : i ≫ q = u ≫ stepMap (𝟙 _) (δ 0).op) :
    ∃ Q : Y ⟶ (grids R).obj (m', op a, op ⦋N + 2⦌), i ≫ Q = u ∧ IsWalled x ξ' Q ∧
      Q ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = P ≫ stepMap γ (𝟙 _) ∧
        Q ≫ stepMap (𝟙 _) (δ 0).op = q := by
  refine exists_walled_strip hR hS i hu (hP.map hξ) hq ?_
    ((Category.assoc _ _ _).symm.trans hu₁.symm) hu₂
  rw [hql, ← hPl, stepMap_stepMap, stepMap_stepMap, id_comm, id_comm]

/-- **The endomorphism of the right wells first, the left state afterwards.** -/
theorem exists_turn (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (i : Y' ⟶ Y) [Mono i] {b : ℕ} {q : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)}
    (wq : IsWalled x (ofFun ![1]) q)
    (q₀ : q ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![1]) _ _ _)
    (q₁ : q ≫ stepMap (ofFun ![1, 0]) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _)
    {r : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)} (wr : IsWalled x (ofFun ![1]) r)
    (r₀ : r ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![1]) _ _ _)
    (r₁ : r ≫ stepMap (ofFun ![1, 0]) (𝟙 _) = constAt x (𝟙 _) _ _ _)
    (rq : r ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) = q ≫ stepMap (ofFun ![0, 1]) (𝟙 _))
    (rq' : r ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = q ≫ stepMap (𝟙 _)
      (vertices _ (Fin.last _)))
    {u : Y' ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋2⦌)} (hu : IsWalled x (ofFun ![1]) u)
    (u₁ : u ≫ stepMap (ofFun (m' := 1) ![1, 0]) (𝟙 _) =
      (i ≫ q) ≫ stepMap (ofFun ![1, 0]) (σ 1 ≫ SimplexCategory.diag _).op)
    (u₂ : u ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) =
      (i ≫ q) ≫ stepMap (ofFun ![0, 1]) (σ 0 ≫ SimplexCategory.diag _).op)
    (u₃ : u ≫ stepMap (𝟙 _) (δ 2).op = (i ≫ q) ≫ stepMap (ofFun ![1, 0])
      (SimplexCategory.diag _).op)
    (u₄ : u ≫ stepMap (𝟙 _) (δ 1).op = (i ≫ q) ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op)
    (u₅ : u ≫ stepMap (𝟙 _) (δ 0).op = (i ≫ r) ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op) :
    ∃ T : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋2⦌), i ≫ T = u ∧ IsWalled x (ofFun ![1]) T ∧
      T ≫ stepMap (ofFun (m' := 1) ![1, 0]) (𝟙 _) =
        q ≫ stepMap (ofFun ![1, 0]) (σ 1 ≫ SimplexCategory.diag _).op ∧
      T ≫ stepMap (ofFun (m' := 1) ![0, 1]) (𝟙 _) =
        q ≫ stepMap (ofFun ![0, 1]) (σ 0 ≫ SimplexCategory.diag _).op ∧
      T ≫ stepMap (𝟙 _) (δ 2).op = q ≫ stepMap (ofFun ![1, 0]) (SimplexCategory.diag _).op ∧
      T ≫ stepMap (𝟙 _) (δ 1).op = q ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op ∧
      T ≫ stepMap (𝟙 _) (δ 0).op = r ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op := by
  let y := q ≫ stepMap (ofFun (m' := 1) ![1, 0]) (σ 1 ≫ SimplexCategory.diag _).op
  let y' := q ≫ stepMap (ofFun (m' := 1) ![0, 1]) (σ 0 ≫ SimplexCategory.diag _).op
  let z : Fin 3 → (Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋1⦌)) :=
    ![r ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op, q ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op,
      q ≫ stepMap (ofFun ![1, 0]) (SimplexCategory.diag _).op]
  have k₀₀ : y ≫ stepMap (𝟙 _) (δ 0).op = z 0 ≫ stepMap (ofFun ![1, 0]) (𝟙 _) :=
    (stepMap_stepMap _ _ _ _ _).trans ((comp_stepMap_eq_constAt q₁ (𝟙 _)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op rfl
      (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (Category.comp_id _)).trans
        (Eq.trans (comp_stepMap_eq_constAt r₁ (𝟙 _) (SimplexCategory.diag _).op (id_comm _)
          (id_comm _).symm (Category.comp_id _)).symm (stepMap_stepMap _ _ _ _ _).symm))
  have k₀₁ : y ≫ stepMap (𝟙 _) (δ 1).op = z 1 ≫ stepMap (ofFun ![1, 0]) (𝟙 _) :=
    (stepMap_stepMap _ _ _ _ _).trans (Eq.trans (congrArg (q ≫ ·) (congrArg₂ stepMap
      (SegalGamma.hom_ext (by decide)) (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))))
        (stepMap_stepMap _ _ _ _ _).symm)
  have k₀₂ : y ≫ stepMap (𝟙 _) (δ 2).op = z 2 ≫ stepMap (ofFun ![1, 0]) (𝟙 _) :=
    (stepMap_stepMap _ _ _ _ _).trans (Eq.trans (congrArg (q ≫ ·) (congrArg₂ stepMap
      (SegalGamma.hom_ext (by decide)) (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))))
        (stepMap_stepMap _ _ _ _ _).symm)
  have k₁₀ : y' ≫ stepMap (𝟙 _) (δ 0).op = z 0 ≫ stepMap (ofFun ![0, 1]) (𝟙 _) :=
    (stepMap_stepMap _ _ _ _ _).trans (Eq.trans (comp_stepMap_eq rq (𝟙 _)
      (SimplexCategory.diag _).op
      (id_comm _) (id_comm _).symm rfl
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))).symm
          (stepMap_stepMap _ _ _ _ _).symm)
  have k₁₁ : y' ≫ stepMap (𝟙 _) (δ 1).op = z 1 ≫ stepMap (ofFun ![0, 1]) (𝟙 _) :=
    (stepMap_stepMap _ _ _ _ _).trans (Eq.trans (congrArg (q ≫ ·) (congrArg₂ stepMap
      (SegalGamma.hom_ext (by decide)) (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))))
        (stepMap_stepMap _ _ _ _ _).symm)
  have k₁₂ : y' ≫ stepMap (𝟙 _) (δ 2).op = z 2 ≫ stepMap (ofFun ![0, 1]) (𝟙 _) :=
    (stepMap_stepMap _ _ _ _ _).trans ((comp_stepMap_eq_constAt q₀ (ofFun ![0, 1])
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SegalGamma.hom_ext (by decide))
      (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (ξ' := ofFun ![0])
        (SegalGamma.hom_ext (by decide))).trans (Eq.trans
          (comp_stepMap_zero hR₀ q (by decide) _ (by decide)).symm
            (stepMap_stepMap _ _ _ _ _).symm))
  have key {i j : Fin 2} (hij : i ≤ j) (h : z j.succ ≫ stepMap (𝟙 _) (δ i).op =
      z i.castSucc ≫ stepMap (𝟙 _) (δ j).op) {e} (t t' : op ⦋1⦌ ⟶ e)
      (h' : (δ j.succ).op ≫ t = (δ i.castSucc).op ≫ t') :
      z j.succ ≫ stepMap (𝟙 _) t = z i.castSucc ≫ stepMap (𝟙 _) t' :=
    comp_stepMap_eq_of_le hij h (𝟙 _ ×ₘ t) (𝟙 _ ×ₘ t') (Prod.ext rfl h')
  have l₁₀ : z 1 ≫ stepMap (𝟙 _) (δ 0).op = z 0 ≫ stepMap (𝟙 _) (δ 0).op :=
    (stepMap_stepMap _ _ _ _ _).trans (Eq.trans (comp_stepMap_eq rq' (𝟙 _) (𝟙 _) rfl
      (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl)) rfl
        (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl))).symm (stepMap_stepMap _ _ _ _ _).symm)
  have l₂₀ : z 2 ≫ stepMap (𝟙 _) (δ 0).op = z 0 ≫ stepMap (𝟙 _) (δ 1).op :=
    (stepMap_stepMap _ _ _ _ _).trans ((comp_stepMap_eq_constAt q₁ (ofFun ![1]) (𝟙 _)
      (SegalGamma.hom_ext (by decide)) (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl))
        (Category.id_comp _)).trans (Eq.trans (comp_stepMap_eq_constAt r₀ (𝟙 _) (𝟙 _) rfl
          (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl)) (Category.comp_id _)).symm
            (stepMap_stepMap _ _ _ _ _).symm))
  have l₂₁ : z 2 ≫ stepMap (𝟙 _) (δ 1).op = z 1 ≫ stepMap (𝟙 _) (δ 1).op :=
    (stepMap_stepMap _ _ _ _ _).trans ((comp_stepMap_eq_constAt q₀ (ofFun ![1, 0]) (𝟙 _)
      (SegalGamma.hom_ext (by decide)) (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl))
        (ξ' := ofFun ![1]) (SegalGamma.hom_ext (by decide))).trans (Eq.trans
          (comp_stepMap_eq_constAt q₀ (𝟙 _) (𝟙 _) rfl
            (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl)) (Category.comp_id _)).symm
              (stepMap_stepMap _ _ _ _ _).symm))
  obtain ⟨T, h₁, h₂, h₃, h₄, h₅⟩ := isDivision_two.exists_walled hR hR' hR₀ i
    (w := fun j : Fin 3 => (δ j).op) (fun _ => inferInstance) hu (y := y) (wq.map rfl) (y' := y')
    (wq.map rfl) (z := z)
    (fun
      | 0 => wr.map (Category.comp_id _)
      | 1 => wq.map (Category.comp_id _)
      | 2 => wq.map (SegalGamma.hom_ext (by decide)))
    (fun | 0 => k₀₀ | 1 => k₀₁ | 2 => k₀₂) (fun | 0 => k₁₀ | 1 => k₁₁ | 2 => k₁₂)
    (fun
      | 0, 1, _ => fun t t' h => (key (i := 0) (j := 0) le_rfl l₁₀ t' t h.symm).symm
      | 0, 2, _ => fun t t' h => (key (i := 0) (j := 1) (by decide) l₂₀ t' t h.symm).symm
      | 1, 2, _ => fun t t' h => (key (i := 1) (j := 1) le_rfl l₂₁ t' t h.symm).symm
      | 0, 0, h | 1, 0, h | 1, 1, h | 2, 0, h | 2, 1, h | 2, 2, h => absurd h (by decide))
    ((Category.assoc _ _ _).symm.trans u₁.symm) ((Category.assoc _ _ _).symm.trans u₂.symm)
    (fun
      | 0 => (Category.assoc _ _ _).symm.trans u₅.symm
      | 1 => (Category.assoc _ _ _).symm.trans u₄.symm
      | 2 => (Category.assoc _ _ _).symm.trans u₃.symm)
  exact ⟨T, h₁, h₂, h₃, h₄, h₅ 2, h₅ 1, h₅ 0⟩

theorem δ_last_op_comp_diag (b : ℕ) : (δ (Fin.last _)).op ≫ (SimplexCategory.diag (b + 1)).op =
    (lastTriangle b).op ≫ (δ 2).op := by
  refine Quiver.Hom.unop_inj ?_
  ext i
  fin_cases i
  · rfl
  · exact congrArg Fin.val (Fin.succAbove_last_apply (Fin.last (b + 1)))

/-- A sheet on top of a face of a triangle fits to its image. -/
theorem triangle_eq {b : ℕ} {q : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)}
    {z : Y ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌)}
    (zq : z ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = q ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    {T : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋2⦌)} {j : Fin 3}
    (Tq : T ≫ stepMap (𝟙 _) (δ j).op = q ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op) :
    (T ≫ stepMap (ofFun (m' := 1) ![1, 1]) (𝟙 _)) ≫ stepMap (𝟙 _) (δ j).op =
      (z ≫ stepMap (𝟙 _) (lastTriangle _).op) ≫ stepMap (𝟙 _) (δ 2).op := by
  rw [stepMap_stepMap, stepMap_stepMap]
  exact (comp_stepMap_eq Tq (ofFun ![1, 1]) (𝟙 _) (id_comm _).symm (id_comm _) (id_comm _).symm
    (id_comm _)).trans (comp_stepMap_eq zq (𝟙 _) (SimplexCategory.diag _).op rfl
      (δ_last_op_comp_diag b) (id_comm _) rfl).symm

/-- **The endomorphisms of both families of wells upon each other.** -/
theorem exists_column (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hS : ∀ m, IsNUpleSegal (R.obj m)) (i : Y' ⟶ Y) [Mono i] {b : ℕ}
    {q r : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌)}
    {z : Y ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌)} (wz : IsWalled x (𝟙 _) z)
    (zq : z ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = q ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    {s : Y ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋b + 2⦌)} (ws : IsWalled x (𝟙 _) s)
    (sr : s ≫ stepMap (𝟙 _) (δ (Fin.last _)).op = r ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (sz : s ≫ stepMap (𝟙 _) (lastEdge _).op = z ≫ stepMap (𝟙 _) (lastEdge _).op)
    {T : Y ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋2⦌)} (wT : IsWalled x (ofFun ![1]) T)
    (Tq : T ≫ stepMap (𝟙 _) (δ 1).op = q ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op)
    (Tr : T ≫ stepMap (𝟙 _) (δ 0).op = r ≫ stepMap (𝟙 _) (SimplexCategory.diag _).op)
    {u : Y' ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋3⦌)} (hu : IsWalled x (𝟙 _) u)
    (u₁ : u ≫ stepMap (𝟙 _) (δ 3).op = (i ≫ T) ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (u₂ : u ≫ stepMap (𝟙 _) (δ 1).op = (i ≫ z) ≫ stepMap (𝟙 _) (lastTriangle _).op)
    (u₃ : u ≫ stepMap (𝟙 _) (δ 0).op = (i ≫ s) ≫ stepMap (𝟙 _) (lastTriangle _).op) :
    ∃ G : Y ⟶ (grids R).obj ((1 : ℕ), op a, op ⦋3⦌), i ≫ G = u ∧ IsWalled x (𝟙 _) G ∧
      G ≫ stepMap (𝟙 _) (δ 3).op = T ≫ stepMap (ofFun ![1, 1]) (𝟙 _) ∧
      G ≫ stepMap (𝟙 _) (δ 0).op = s ≫ stepMap (𝟙 _) (lastTriangle _).op ∧
      G ≫ stepMap (𝟙 _) (δ 1).op = z ≫ stepMap (𝟙 _) (lastTriangle _).op := by
  refine exists_walled_horn hR hS i hu (wT.map (SegalGamma.hom_ext (by decide)))
    (ws.map (Category.comp_id _)) (wz.map (Category.comp_id _)) (triangle_eq sr Tr)
      (triangle_eq zq Tq)
    ?_ ((Category.assoc _ _ _).symm.trans u₁.symm) ((Category.assoc _ _ _).symm.trans u₃.symm)
    ((Category.assoc _ _ _).symm.trans u₂.symm)
  have h : (lastTriangle b).op ≫ (δ 0).op = (lastEdge (b + 1)).op :=
    Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)
  rw [stepMap_stepMap, stepMap_stepMap, h]
  exact sz.symm

theorem comp_eq {C : Type*} [Category* C] {X Y Z Z' W : C} (f : X ⟶ Y) {g : Y ⟶ Z} {h : Z ⟶ W}
    {g' : Y ⟶ Z'} {h' : Z' ⟶ W} (e : g ≫ h = g' ≫ h') : (f ≫ g) ≫ h = (f ≫ g') ≫ h' := by
  rw [Category.assoc, e, Category.assoc]

theorem comp_eq_constAt {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m'} (f : Y' ⟶ Y) {g : Y ⟶ (grids R).obj (m, op a, b)}
    {γ : m ⟶ m'} {β : b ⟶ b'} (e : g ≫ stepMap γ β = constAt x ξ _ _ _) :
    (f ≫ g) ≫ stepMap γ β = constAt x ξ _ _ _ :=
  (Category.assoc _ _ _).trans (congrArg (f ≫ ·) e)

/-- **Two families of wells can be filled by states**, in an essentially unique way. -/
theorem rlp_toLabelledPairs (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (hS : ∀ m, IsNUpleSegal (R.obj m))
    (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) {b : ℕ} :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toLabelledPairs (R := R) (x := x) (a := a) (b := b)) := fun Y' Y i (_ : Mono i) => by
  refine ⟨fun {u w} sq => ?_⟩
  have sq' {Z : NUpleSimplicialSpace.{u} n} {p : (labelledPairs b).space x a ⟶ Z}
      {Z' : NUpleSimplicialSpace.{u} n} {p' : (filledPairs b).space x a ⟶ Z'} {k : Z' ⟶ Z}
      (h : toLabelledPairs ≫ p = p' ≫ k) : i ≫ w ≫ p = (u ≫ p') ≫ k := by
    rw [← Category.assoc, ← sq.w, Category.assoc, h, Category.assoc]
  obtain ⟨P, iP, wP, P₁, P₂, P₃, P₄⟩ := exists_line_beside hR hR' hR₀ i isDivision_three
    (ξ := ofFun ![1]) (ξ' := ofFun ![0]) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) ((filledPairs.floor_wall x a b).comp u)
    (comp_eq_constAt u (filledPairs.floor_line x a b))
    (comp_eq_constAt u (filledPairs.floor_low x a b)) ((labelledPairs.state_wall x a b).comp w)
    (comp_eq_constAt w (labelledPairs.state_low x a b)) ((labelledPairs.floor_wall x a b).comp w)
    (comp_eq_constAt w (labelledPairs.floor_line x a b))
      (comp_eq w (labelledPairs.state_upper x a b))
    (sq' (toLabelledPairs_comp_state x a b)) (sq' (toLabelledPairs_comp_floor x a b))
  obtain ⟨Q, iQ, wQ, Q₁, Q₂⟩ := exists_upper hR hS i (ofFun ![1, 2, 1]) (ξ' := ofFun ![1])
    (SegalGamma.hom_ext (by decide)) wP P₄ ((labelledPairs.lower_wall x a b).comp w)
    (comp_eq w (labelledPairs.lower_floor x a b)) ((filledPairs.lower_wall x a b).comp u)
    (by rw [iP]; exact comp_eq u (filledPairs.lower_floor x a b))
    (sq' (toLabelledPairs_comp_lower x a b))
  obtain ⟨T, iT, wT, T₁, T₂⟩ := exists_upper hR hS i (ofFun ![1, 1]) (ξ' := 𝟙 _)
    (SegalGamma.hom_ext (by decide)) wQ Q₂ ((labelledPairs.sheet_wall x a b).comp w)
    (comp_eq w (labelledPairs.sheet_lower x a b)) ((filledPairs.sheet_wall x a b).comp u)
    (by rw [iQ]; exact comp_eq u (filledPairs.sheet_lower x a b))
    (sq' (toLabelledPairs_comp_sheet x a b))
  have Q₀ : Q ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (ofFun ![1]) _ _ _ :=
    (comp_stepMap_eq Q₁ (𝟙 _) (vertices _ 0) rfl (op_comp_vertices _ rfl) (Category.comp_id _)
      (Category.id_comp _)).trans (comp_stepMap_eq_constAt P₃ (ofFun ![1, 2, 1]) (𝟙 _)
        (Category.id_comp _) (Category.comp_id _) (SegalGamma.hom_ext (by decide)))
  have Q₃ : Q ≫ stepMap (ofFun ![1, 0]) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _ :=
    (comp_stepMap_of_eq Q₂ (ofFun ![1, 0]) (vertices _ (Fin.last _)) (Category.id_comp _)
      (op_comp_vertices _ rfl)).trans (comp_eq_constAt w (labelledPairs.lower_top x a b))
  obtain ⟨M, iM, wM, M₁, M₂, M₃, M₄⟩ := exists_line_beside hR hR' hR₀ i isDivision_two
    (ξ := ofFun ![1]) (ξ' := ofFun ![0]) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) ((filledPairs.rim_wall x a b).comp u)
    (comp_eq_constAt u (filledPairs.rim_line x a b))
    (comp_eq_constAt u (filledPairs.rim_low x a b))
    (v := Q ≫ stepMap (ofFun ![0, 1]) (𝟙 _)) (wQ.map (SegalGamma.hom_ext (by decide)))
    ((stepMap_stepMap _ _ _ _ _).trans (comp_stepMap_eq_constAt Q₀ (ofFun ![0, 1]) (𝟙 _)
      (id_comm _).symm
      (id_comm _) (SegalGamma.hom_ext (by decide))))
    ((labelledPairs.rim_wall x a b).comp w) (comp_eq_constAt w (labelledPairs.rim_line x a b))
    ((stepMap_stepMap _ _ _ _ _).trans ((comp_stepMap_of_eq Q₂ (ofFun ![0, 1]) (𝟙 _)
      (id_comm _).symm
      (id_comm _)).trans (comp_eq w (labelledPairs.rim_lower x a b)).symm))
    (by
      rw [← Category.assoc, iQ]
      exact (comp_eq u (filledPairs.rim_lower x a b)).symm)
    (sq' (toLabelledPairs_comp_rim x a b))
  have M₅ : M ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) =
      Q ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) :=
    (comp_stepMap_of_eq M₄ (𝟙 _) (vertices _ (Fin.last _)) rfl (op_comp_vertices _ rfl)).trans
      ((comp_eq w (labelledPairs.rim_last x a b)).trans
        (comp_stepMap_of_eq Q₂ (𝟙 _) (vertices _ (Fin.last _)) rfl (op_comp_vertices _ rfl)).symm)
  obtain ⟨S, iS, wS, S₁, S₂⟩ := exists_upper hR hS i (ofFun ![1, 1]) (ξ' := 𝟙 _)
    (SegalGamma.hom_ext (by decide)) wM M₄ ((labelledPairs.side_wall x a b).comp w)
    (comp_eq w (labelledPairs.side_rim x a b)) ((filledPairs.side_wall x a b).comp u)
    (by rw [iM]; exact comp_eq u (filledPairs.side_rim x a b))
    (sq' (toLabelledPairs_comp_side x a b))
  have S₃ : S ≫ stepMap (𝟙 _) (lastEdge _).op = T ≫ stepMap (𝟙 _) (lastEdge _).op :=
    (comp_stepMap_of_eq S₂ (𝟙 _) (lastEdge _).op rfl (δ_zero_op_comp_lastEdge _)).trans
      ((comp_eq w (labelledPairs.side_last x a b)).trans
        (comp_stepMap_of_eq T₂ (𝟙 _) (lastEdge _).op rfl (δ_zero_op_comp_lastEdge _)).symm)
  obtain ⟨F, iF, wF, F₁, F₂, F₃, F₄, F₅⟩ := exists_turn hR hR' hR₀ i wQ Q₀ Q₃ wM M₃ M₁ M₂ M₅
    ((filledPairs.turn_wall x a b).comp u)
    (by rw [iQ]; exact comp_eq u (filledPairs.turn_right x a b))
    (by rw [iQ]; exact comp_eq u (filledPairs.turn_left x a b))
    (by rw [iQ]; exact comp_eq u (filledPairs.turn_two x a b))
    (by rw [iQ]; exact comp_eq u (filledPairs.turn_one x a b))
    (by rw [iM]; exact comp_eq u (filledPairs.turn_zero x a b))
  obtain ⟨G, iG, wG, G₁, G₂, G₃⟩ := exists_column hR hS i wT T₁ wS S₁ S₃ wF F₄ F₅
    ((filledPairs.column_wall x a b).comp u)
    (by rw [iF]; exact comp_eq u (filledPairs.column_three x a b))
    (by rw [iT]; exact comp_eq u (filledPairs.column_one x a b))
    (by rw [iS]; exact comp_eq u (filledPairs.column_zero x a b))
  have T₃ : T ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _ :=
    (comp_stepMap_of_eq T₂ (𝟙 _) (vertices _ (Fin.last _)) rfl (op_comp_vertices _ rfl)).trans
      (comp_eq_constAt w (labelledPairs.sheet_top x a b))
  let r : Y ⟶ (filledPairs b).space x a := filledPairs.lift wP wQ wT wM wS wF wG Q₁ T₁ M₂ M₅ S₁ S₃
    F₁ F₂
    F₃ F₄ F₅ G₁ G₃ G₂ P₃ P₁ Q₃ T₃ M₃ M₁
  have h₁ : i ≫ r = u := filledPairs.hom_ext iP iQ iT iM iS iF iG
  have h₂ : r ≫ toLabelledPairs = w := labelledPairs.hom_ext P₂ P₄ Q₂ T₂ M₄ S₂
  exact ⟨⟨⟨r, h₁, h₂⟩⟩⟩

end AdditionalLemmas.CircleCore

end
