import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorExact
import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.Sections
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Čech complexes of exterior products

On a fibre product `P` of `X` and `Y` over an affine `S`, with the preimages of a cover of `Y`,
the sections of the Čech complex of `M ⊠ N` over the preimage of an affine open `E` of `X` are
the sections of `M` over `E` tensored over `Γ(S, ⊤)` with the Čech complex of `N`, compatibly
with the differentials and with restriction in `E`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y S P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
  (w : p ≫ a = q ≫ b) {M : X.Modules} {N : Y.Modules} {E : X.Opens} {F : Y.Opens} {D : P.Opens}

lemma exteriorSection_add_left (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) (m m' : Γ(M, E))
    (n : Γ(N, F)) : exteriorSection p q M N hp hq (m + m') n =
      exteriorSection p q M N hp hq m n + exteriorSection p q M N hp hq m' n := by
  simp only [exteriorSection, map_add, add_tmul]

lemma exteriorSection_add_right (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) (m : Γ(M, E))
    (n n' : Γ(N, F)) : exteriorSection p q M N hp hq m (n + n') =
      exteriorSection p q M N hp hq m n + exteriorSection p q M N hp hq m n' := by
  simp only [exteriorSection, map_add, tmul_add]

lemma res_exteriorSection (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) {E' : X.Opens} {F' : Y.Opens}
    {D' : P.Opens} (hp' : D' ≤ p ⁻¹ᵁ E') (hq' : D' ≤ q ⁻¹ᵁ F') (hE : E' ≤ E) (hF : F' ≤ F)
    (hD : D' ≤ D) (m : Γ(M, E)) (n : Γ(N, F)) :
    (exteriorTensor p q M N).res hD (exteriorSection p q M N hp hq m n) =
      exteriorSection p q M N hp' hq' (M.res hE m) (N.res hF n) := by
  refine (res_tensorProductSection_tmul _ _ hD _ _).trans ?_
  rw [res_pullbackSection, res_pullbackSection, exteriorSection, pullbackSection_res,
    pullbackSection_res]

lemma exteriorSection_smul_left (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) (r : Γ(X, E)) (m : Γ(M, E))
    (n : Γ(N, F)) : exteriorSection p q M N hp hq (r • m) n =
      p.appLE E D hp r • exteriorSection p q M N hp hq m n := by
  rw [exteriorSection, pullbackSection_smul, ← smul_tmul']
  exact tensorProductSection_smul _ _ _ _ _

lemma exteriorSection_smul_right (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) (r : Γ(Y, F)) (m : Γ(M, E))
    (n : Γ(N, F)) : exteriorSection p q M N hp hq m (r • n) =
      q.appLE F D hq r • exteriorSection p q M N hp hq m n := by
  rw [exteriorSection, pullbackSection_smul, tmul_smul]
  exact tensorProductSection_smul _ _ _ _ _

lemma appLE_eq_of_eq {g g' : P ⟶ S} (e : g = g') (U : S.Opens) (D : P.Opens) (h : D ≤ g ⁻¹ᵁ U)
    (h' : D ≤ g' ⁻¹ᵁ U) : g.appLE U D h = g'.appLE U D h' := by
  subst e
  rfl

/-- The product of sections as a bilinear map over the functions of the base. -/
def exteriorBilin (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) :
    baseSectionsModule a M E →ₗ[Γ(S, ⊤)] baseSectionsModule b N F →ₗ[Γ(S, ⊤)]
      baseSectionsModule (p ≫ a) (exteriorTensor p q M N) D :=
  LinearMap.mk₂ Γ(S, ⊤) (exteriorSection p q M N hp hq)
    (exteriorSection_add_left hp hq)
    (fun r m n ↦ (exteriorSection_smul_left hp hq (a.appLE ⊤ E le_top r) m n).trans
      (congrArg (fun c : Γ(P, D) ↦ (c • _ : Γ(exteriorTensor p q M N, D)))
        (ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE p a ⊤ E D (show E ≤ a ⁻¹ᵁ ⊤ from le_top) hp) r)))
    (exteriorSection_add_right hp hq)
    (fun r m n ↦ (exteriorSection_smul_right hp hq (b.appLE ⊤ F le_top r) m n).trans
      (congrArg (fun c : Γ(P, D) ↦ (c • _ : Γ(exteriorTensor p q M N, D)))
        ((ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE q b ⊤ F D (show F ≤ b ⁻¹ᵁ ⊤ from le_top) hq) r).trans
          (ConcreteCategory.congr_hom (appLE_eq_of_eq w ⊤ D le_top le_top) r).symm)))

/-- The map from the tensor product of sections to the sections of the exterior product. -/
def exteriorLift (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) :
    baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b N F →ₗ[Γ(S, ⊤)]
      baseSectionsModule (p ≫ a) (exteriorTensor p q M N) D :=
  TensorProduct.lift (exteriorBilin w hp hq)

lemma exteriorLift_tmul (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) (m : baseSectionsModule a M E)
    (n : baseSectionsModule b N F) :
    exteriorLift w hp hq (m ⊗ₜ n) = exteriorSection p q M N hp hq m n :=
  rfl

/-- Over a product of affine opens the sections of the exterior product are the tensor product. -/
theorem bijective_exteriorLift [IsAffine S] [M.IsQuasicoherent] [N.IsQuasicoherent]
    (H : IsPullback p q a b) (hE : IsAffineOpen E) (hF : IsAffineOpen F)
    (hD : D = p ⁻¹ᵁ E ⊓ q ⁻¹ᵁ F) (hp : D ≤ p ⁻¹ᵁ E) (hq : D ≤ q ⁻¹ᵁ F) :
    Function.Bijective (exteriorLift (M := M) (N := N) w hp hq) := by
  subst hD
  obtain ⟨e, he⟩ := exists_addEquiv_exteriorTensor M N H hE hF (isAffineOpen_top S) le_top le_top
  have h : ∀ x : baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b N F,
      exteriorLift w hp hq x = e x := by
    intro x
    induction x with
    | zero => exact (map_zero _).trans (map_zero e).symm
    | tmul m n => exact (exteriorLift_tmul w hp hq m n).trans (he m n).symm
    | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ _ hx hy).trans (map_add e x y).symm)
  exact (funext h ▸ e.bijective :)

section Cech

variable {κ : Type} [LinearOrder κ] [Fintype κ] (V : κ → Y.Opens) (M N) (E)

omit [LinearOrder κ] [Fintype κ] in
lemma finsetInf_preimageCover_le (s : Finset κ) (D : P.Opens) :
    s.inf (preimageCover q V) ⊓ D ≤ q ⁻¹ᵁ (s.inf V ⊓ ⊤) := by
  rw [inf_top_eq, ← inf_preimageCover]
  exact inf_le_left

/-- Sections over `E` tensored with the Čech complex of `N`, in the Čech complex of the exterior
product. -/
def boxCech (n : ℕ) :
    baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b ((cechComplex V N).X n) ⊤ →ₗ[Γ(S, ⊤)]
      baseSectionsModule (p ≫ a)
        ((cechComplex (preimageCover q V) (exteriorTensor p q M N)).X n) (p ⁻¹ᵁ E) :=
  let L : ∀ s : FinsetComplex.Simplex κ n,
      baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b ((cechComplex V N).X n) ⊤ →ₗ[Γ(S, ⊤)]
        baseSectionsModule (p ≫ a) (exteriorTensor p q M N)
          (s.1.inf (preimageCover q V) ⊓ p ⁻¹ᵁ E) := fun s ↦
    LinearMap.comp (exteriorLift w inf_le_right (finsetInf_preimageCover_le V s.1 _))
      ((cechSectionsProj b V N ⊤ n s.1).lTensor (baseSectionsModule a M E))
  LinearMap.comp (cechSectionsEquiv (p ≫ a) (preimageCover q V) (exteriorTensor p q M N)
    (p ⁻¹ᵁ E) n).symm.toLinearMap (LinearMap.pi L)

variable {M N E}

lemma cechSectionsProj_boxCech {n : ℕ} {s : Finset κ} (hs : s.card = n + 1)
    (x : baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b ((cechComplex V N).X n) ⊤) :
    cechSectionsProj (p ≫ a) (preimageCover q V) (exteriorTensor p q M N) (p ⁻¹ᵁ E) n s
        (boxCech w M N E V n x) =
      exteriorLift w inf_le_right (finsetInf_preimageCover_le V s _)
        ((cechSectionsProj b V N ⊤ n s).lTensor _ x) := by
  refine (cechSectionsEquiv_apply (p ≫ a) _ _ _ n _ (⟨s, hs⟩ : FinsetComplex.Simplex κ n)).symm.trans ?_
  rw [boxCech, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- The map to the Čech complex of the exterior product commutes with the differentials. -/
lemma boxCech_d {n : ℕ}
    (x : baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b ((cechComplex V N).X n) ⊤) :
    baseSectionsMap (p ≫ a) ((cechComplex (preimageCover q V) (exteriorTensor p q M N)).d n (n + 1))
        (p ⁻¹ᵁ E) (boxCech w M N E V n x) =
      boxCech w M N E V (n + 1)
        ((baseSectionsMap b ((cechComplex V N).d n (n + 1)) ⊤).lTensor _ x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c =>
    refine (cechSectionsEquiv (p ≫ a) (preimageCover q V) _ _ (n + 1)).injective (funext fun t ↦ ?_)
    rw [cechSectionsEquiv_apply, cechSectionsEquiv_apply, cechSectionsProj_boxCech w V t.2,
      cechSectionsProj_d _ _ _ _ t.2, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      cechSectionsProj_d _ _ _ _ t.2, tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [tmul_smul, LinearMap.map_smul_of_tower, cechSectionsProj_boxCech w V
      (by rw [Finset.card_erase_of_mem hi, t.2]; rfl), LinearMap.lTensor_tmul]
    refine congrArg (_ • ·) ?_
    refine (res_exteriorSection _ _ inf_le_right (finsetInf_preimageCover_le V t.1 _) le_rfl
      (inf_le_inf_right ⊤ (Finset.inf_mono (Finset.erase_subset i t.1))) _ _ _).trans ?_
    rw [res_self]
    rfl

/-- The map to the Čech complex of the exterior product commutes with restriction in `E`. -/
lemma boxCech_res {n : ℕ} {E' : X.Opens} (h : E' ≤ E)
    (x : baseSectionsModule a M E ⊗[Γ(S, ⊤)] baseSectionsModule b ((cechComplex V N).X n) ⊤) :
    baseSectionsRes (p ≫ a) _ (p.preimage_mono h) (boxCech w M N E V n x) =
      boxCech w M N E' V n ((baseSectionsRes a M h).rTensor _ x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c =>
    refine (cechSectionsEquiv (p ≫ a) (preimageCover q V) _ _ n).injective (funext fun s ↦ ?_)
    rw [cechSectionsEquiv_apply, cechSectionsEquiv_apply, cechSectionsProj_boxCech w V s.2,
      cechSectionsProj_res, cechSectionsProj_boxCech w V s.2, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    refine (res_exteriorSection _ _ inf_le_right (finsetInf_preimageCover_le V s.1 _) h le_rfl
      _ _ _).trans ?_
    rw [res_self]
    rfl

/-- The sections of the Čech complex of the exterior product over `p⁻¹ E` are those of `M` over
`E` tensored with the Čech complex of `N`. -/
theorem bijective_boxCech [IsAffine S] [M.IsQuasicoherent] [N.IsQuasicoherent] [Y.IsSeparated]
    (H : IsPullback p q a b) (hE : IsAffineOpen E) (hV : ∀ j, IsAffineOpen (V j)) (n : ℕ) :
    Function.Bijective (boxCech w M N E V n) := by
  let L := fun s : FinsetComplex.Simplex κ n ↦ exteriorLift (M := M) (N := N) (E := E) w
    inf_le_right (finsetInf_preimageCover_le (q := q) V s.1 (p ⁻¹ᵁ E))
  have hL : ∀ s, Function.Bijective (L s) := fun s ↦ by
    refine bijective_exteriorLift w H hE ?_ ?_ _ _
    · rw [inf_top_eq]
      exact isAffineOpen_finsetInf hV (Finset.card_pos.mp (by omega))
    · rw [inf_top_eq, inf_preimageCover, inf_comm]
  let e := ((cechSectionsEquiv b V N ⊤ n).lTensor (baseSectionsModule a M E)).trans
    (TensorProduct.piRight Γ(S, ⊤) Γ(S, ⊤) (baseSectionsModule a M E)
      fun s : FinsetComplex.Simplex κ n ↦ baseSectionsModule b N (s.1.inf V ⊓ ⊤))
  have key : ∀ x, boxCech w M N E V n x =
      (cechSectionsEquiv (p ≫ a) (preimageCover q V) (exteriorTensor p q M N) (p ⁻¹ᵁ E) n).symm
        (fun s ↦ L s (e x s)) := by
    intro x
    refine congrArg (LinearEquiv.symm _) (funext fun s ↦ congrArg (L s) ?_)
    induction x with
    | zero => simp only [map_zero, Pi.zero_apply]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul m c => rfl
  rw [show ⇑(boxCech w M N E V n) = _ from funext key]
  exact (LinearEquiv.bijective _).comp ((Function.Bijective.piMap hL).comp e.bijective)

end Cech

end AlgebraicGeometry.Scheme.Modules
