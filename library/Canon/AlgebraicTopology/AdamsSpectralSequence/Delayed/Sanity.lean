import Canon.AlgebraicTopology.AdamsSpectralSequence.Delayed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Localization.Monoidal.Braided

universe w v u v' u'

open CategoryTheory Limits Opposite MonoidalCategory Pretriangulated ZeroObject

noncomputable section

namespace CategoryTheory

namespace ExactCouple

variable (X : ExactCouple.{w})

/-- `E_1 = E`. -/
private theorem page_one_aux (s n : ℤ) : Nonempty (X.page 1 s n ≅ X.E s n) := by
  have hZ : (X.imageIter 0 (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom = ⊤ := by
    simp only [imageIter, AddSubgroup.comap_top]
  have hB : ((X.kernelIter 0 s n).map (X.j s n).hom).addSubgroupOf
      ((X.imageIter 0 (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom) = ⊥ := by
    simp only [kernelIter, AddSubgroup.map_bot, AddSubgroup.bot_addSubgroupOf]
  exact ⟨AddEquiv.toAddCommGrpIso (((QuotientAddGroup.quotientAddEquivOfEq hB).trans
    QuotientAddGroup.quotientBot).trans
      ((AddEquiv.addSubgroupCongr hZ).trans AddSubgroup.topEquiv))⟩

/-- A page vanishes where `E` vanishes. -/
private theorem page_subsingleton_aux (r : ℕ+) (s n : ℤ) [Subsingleton (X.E s n)] :
    Subsingleton (X.page r s n) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on
  induction b using QuotientAddGroup.induction_on
  exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

end ExactCouple

namespace MonoidalCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasColimitsOfSize.{0, 0} V]

private lemma natOp_hom_ext {a b : ℕᵒᵖ} (f g : a ⟶ b) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- `(Y ∧ Z)_0 ≅ Y_0 ∧ Z_0`: every pair `(s₁, s₂)` dominates `0`, and `(0, 0)` is terminal. -/
theorem towerConvolution_zero (Y Z : ℕᵒᵖ ⥤ V) :
    Nonempty ((towerConvolution Y Z).obj (op 0) ≅ Y.obj (op 0) ⊗ Z.obj (op 0)) := by
  let t : CostructuredArrow towerAdd (op 0) := CostructuredArrow.mk (Y := (op 0, op 0)) (𝟙 (op 0))
  have ht : IsTerminal t := IsTerminal.ofUniqueHom
    (fun g => CostructuredArrow.homMk ((homOfLE (Nat.zero_le _)).op, (homOfLE (Nat.zero_le _)).op)
      (natOp_hom_ext _ _))
    (fun g m => CostructuredArrow.hom_ext _ _ (Prod.ext (natOp_hom_ext _ _) (natOp_hom_ext _ _)))
  exact ⟨(colimit.isColimit _).coconePointUniqueUpToIso (colimitOfDiagramTerminal ht _)⟩

/-- Constant towers convolve to the tensor product in every filtration: `(X ∧ X')_s ≅ X ⊗ X'`
(the index category `{(s₁, s₂) : s₁ + s₂ ≥ s}` is connected). -/
theorem towerConvolution_const (X X' : V) (s : ℕ) :
    Nonempty ((towerConvolution ((Functor.const ℕᵒᵖ).obj X) ((Functor.const ℕᵒᵖ).obj X')).obj
      (op s) ≅ X ⊗ X') := by
  let F := CostructuredArrow.proj towerAdd (op s) ⋙
    (((Functor.const ℕᵒᵖ).obj X).prod ((Functor.const ℕᵒᵖ).obj X') ⋙ tensor V)
  have hF : ∀ {j j' : CostructuredArrow towerAdd (op s)} (g : j ⟶ j'), F.map g = 𝟙 _ := by
    intro j j' g
    exact (tensor V).map_id (X, X')
  let j₀ : CostructuredArrow towerAdd (op s) :=
    CostructuredArrow.mk (Y := (op s, op 0)) (homOfLE (Nat.le_add_right s 0)).op
  have key : ∀ (c : Cocone F) (j : CostructuredArrow towerAdd (op s)), c.ι.app j = c.ι.app j₀ := by
    intro c j
    let j₁ : CostructuredArrow towerAdd (op s) :=
      CostructuredArrow.mk (Y := (op (max (unop j.left.1) s), j.left.2))
        (homOfLE (le_trans (le_max_right _ _) (Nat.le_add_right _ _))).op
    have h₁ := c.w (CostructuredArrow.homMk (f := j₁) (f' := j)
      ((homOfLE (le_max_left (unop j.left.1) s)).op, 𝟙 _) (natOp_hom_ext _ _))
    have h₂ := c.w (CostructuredArrow.homMk (f := j₁) (f' := j₀)
      ((homOfLE (le_max_right (unop j.left.1) s)).op, (homOfLE (Nat.zero_le _)).op)
      (natOp_hom_ext _ _))
    rw [hF, Category.id_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  let cc : Cocone F :=
    { pt := X ⊗ X'
      ι := { app := fun _ => 𝟙 (X ⊗ X'), naturality := fun _ _ g => by simp [hF g] } }
  have hc : IsColimit cc :=
    { desc := fun c => c.ι.app j₀
      fac := fun c j => (Category.id_comp _).trans (key c j).symm
      uniq := fun c m hm => (Category.id_comp m).symm.trans (hm j₀) }
  exact ⟨(colimit.isColimit F).coconePointUniqueUpToIso hc⟩

/-- Index check (not a characterisation): for `s ≤ s₁ + s₂`, `Y_{s₁} ∧ Z_{s₂}` maps into
filtration `s` of `Y ∧ Z` (a cocone leg). -/
theorem towerConvolution_incl (Y Z : ℕᵒᵖ ⥤ V) (s₁ s₂ s : ℕ) (h : s ≤ s₁ + s₂) :
    Nonempty (Y.obj (op s₁) ⊗ Z.obj (op s₂) ⟶ (towerConvolution Y Z).obj (op s)) :=
  ⟨colimit.ι (CostructuredArrow.proj towerAdd (op s) ⋙ (Y.prod Z ⋙ tensor V))
    (CostructuredArrow.mk (Y := (op s₁, op s₂)) (homOfLE h).op)⟩

omit [MonoidalCategory V] in
/-- Index check (not a characterisation): for `ℓ ≤ s - k`, `Z_{k,s}` maps into `D_ℓ` (a leg). -/
theorem balancedConvolution_incl (Z : ℕ × ℕᵒᵖ ⥤ V) (k s : ℕ) (ℓ : ℤ) (h : ℓ ≤ (s : ℤ) - k) :
    Nonempty (Z.obj (k, op s) ⟶ (balancedConvolution Z).obj (op ℓ)) :=
  ⟨colimit.ι (CostructuredArrow.proj towerDiff (op ℓ) ⋙ Z)
    (CostructuredArrow.mk (Y := (k, op s)) (homOfLE h).op)⟩

omit [MonoidalCategory V] in
/-- Index check (not a characterisation): the balanced degree is `s - k`, so `Z_{k+1,s+1}`
lies in `D_{s-k}`, like `Z_{k,s}`. -/
theorem balancedConvolution_incl_succ (Z : ℕ × ℕᵒᵖ ⥤ V) (k s : ℕ) :
    Nonempty (Z.obj (k + 1, op (s + 1)) ⟶ (balancedConvolution Z).obj (op ((s : ℤ) - k))) :=
  ⟨colimit.ι (CostructuredArrow.proj towerDiff (op ((s : ℤ) - k)) ⋙ Z)
    (CostructuredArrow.mk (Y := (k + 1, op (s + 1)))
      (homOfLE (by omega : (s : ℤ) - k ≤ ((s + 1 : ℕ) : ℤ) - (k + 1 : ℕ))).op)⟩

omit [MonoidalCategory V] in
private lemma intOp_hom_ext {a b : ℤᵒᵖ} (f g : a ⟶ b) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

omit [MonoidalCategory V] in
/-- A constant bifiltration `Z_{k,s} = X` has `D_ℓ ≅ X` in every filtration `ℓ` (the index
category `{(k, s) : s - k ≥ ℓ}` is connected: `(0, max(s, ℓ))` maps to `(k, s)` and `(0, ℓ)`). -/
theorem balancedConvolution_const (X : V) (ℓ : ℤ) :
    Nonempty ((balancedConvolution ((Functor.const (ℕ × ℕᵒᵖ)).obj X)).obj (op ℓ) ≅ X) := by
  let F := CostructuredArrow.proj towerDiff (op ℓ) ⋙ (Functor.const (ℕ × ℕᵒᵖ)).obj X
  let j₀ : CostructuredArrow towerDiff (op ℓ) :=
    CostructuredArrow.mk (Y := (0, op ℓ.toNat))
      (homOfLE (show ℓ ≤ ((ℓ.toNat : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega)).op
  have key : ∀ (c : Cocone F) (j : CostructuredArrow towerDiff (op ℓ)), c.ι.app j = c.ι.app j₀ := by
    intro c j
    let j₁ : CostructuredArrow towerDiff (op ℓ) :=
      CostructuredArrow.mk (Y := (0, op (max (unop j.left.2) ℓ.toNat)))
        (homOfLE (show ℓ ≤ ((max (unop j.left.2) ℓ.toNat : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega)).op
    have h₁ : c.ι.app j = c.ι.app j₁ := (Category.id_comp _).symm.trans
      (c.w (CostructuredArrow.homMk (f := j₁) (f' := j)
        (homOfLE (Nat.zero_le j.left.1), (homOfLE (le_max_left (unop j.left.2) ℓ.toNat)).op)
        (intOp_hom_ext _ _)))
    have h₂ : c.ι.app j₀ = c.ι.app j₁ := (Category.id_comp _).symm.trans
      (c.w (CostructuredArrow.homMk (f := j₁) (f' := j₀)
        (𝟙 _, (homOfLE (le_max_right (unop j.left.2) ℓ.toNat)).op) (intOp_hom_ext _ _)))
    exact h₁.trans h₂.symm
  let cc : Cocone F :=
    { pt := X
      ι := { app := fun _ => 𝟙 X, naturality := fun _ _ _ => rfl } }
  have hc : IsColimit cc :=
    { desc := fun c => c.ι.app j₀
      fac := fun c j => (Category.id_comp _).trans (key c j).symm
      uniq := fun c m hm => (Category.id_comp m).symm.trans (hm j₀) }
  exact ⟨(colimit.isColimit F).coconePointUniqueUpToIso hc⟩

omit [MonoidalCategory V] in
/-- A bifiltration independent of the skeletal degree, `Z_{k,s} = Z'_s`, has `D_ℓ ≅ Z'_ℓ` for
`ℓ ≥ 0`: every `Z_{k,s}` (`s - k ≥ ℓ`) is identified with `Z_{0,s}`, which maps to `Z_{0,ℓ}`. -/
theorem balancedConvolution_snd (Z' : ℕᵒᵖ ⥤ V) (ℓ : ℕ) :
    Nonempty ((balancedConvolution (Prod.snd ℕ ℕᵒᵖ ⋙ Z')).obj (op (ℓ : ℤ)) ≅ Z'.obj (op ℓ)) := by
  let F := CostructuredArrow.proj towerDiff (op (ℓ : ℤ)) ⋙ (Prod.snd ℕ ℕᵒᵖ ⋙ Z')
  have hj : ∀ j : CostructuredArrow towerDiff (op (ℓ : ℤ)), ℓ ≤ unop j.left.2 := fun j => by
    have h : (ℓ : ℤ) ≤ ((unop j.left.2 : ℕ) : ℤ) - (j.left.1 : ℤ) := leOfHom j.hom.unop
    omega
  let j₀ : CostructuredArrow towerDiff (op (ℓ : ℤ)) :=
    CostructuredArrow.mk (Y := (0, op ℓ))
      (homOfLE (show (ℓ : ℤ) ≤ ((ℓ : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by omega)).op
  let leg : ∀ j : CostructuredArrow towerDiff (op (ℓ : ℤ)), F.obj j ⟶ Z'.obj (op ℓ) :=
    fun j => Z'.map (homOfLE (hj j)).op
  let cc : Cocone F :=
    { pt := Z'.obj (op ℓ)
      ι := { app := leg
             naturality := fun j j' g => by
               change Z'.map g.left.2 ≫ Z'.map _ = Z'.map _ ≫ 𝟙 _
               rw [Category.comp_id, ← Z'.map_comp]
               exact congrArg Z'.map (natOp_hom_ext _ _) } }
  have hc : IsColimit cc :=
    { desc := fun c => c.ι.app j₀
      fac := fun c j => by
        let j₁ : CostructuredArrow towerDiff (op (ℓ : ℤ)) :=
          CostructuredArrow.mk (Y := (0, j.left.2))
            (homOfLE (show (ℓ : ℤ) ≤ ((unop j.left.2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by
              have := hj j; omega)).op
        have h₁ : c.ι.app j = c.ι.app j₁ := by
          have hw := c.w (CostructuredArrow.homMk (f := j₁) (f' := j)
            (homOfLE (Nat.zero_le j.left.1), 𝟙 _) (intOp_hom_ext _ _))
          have hid : Z'.map (𝟙 j.left.2) = 𝟙 _ := Z'.map_id _
          exact (Category.id_comp _).symm.trans ((congrArg (· ≫ c.ι.app j) hid).symm.trans hw)
        have h₂ := c.w (CostructuredArrow.homMk (f := j₁) (f' := j₀)
          (𝟙 _, (homOfLE (hj j)).op) (intOp_hom_ext _ _))
        exact h₂.trans h₁.symm
      uniq := fun c m hm => by
        have hid : Z'.map (homOfLE (hj j₀)).op = 𝟙 _ := by
          rw [natOp_hom_ext (homOfLE (hj j₀)).op (𝟙 _)]
          exact Z'.map_id _
        exact (Category.id_comp m).symm.trans ((congrArg (· ≫ m) hid).symm.trans (hm j₀)) }
  exact ⟨(colimit.isColimit F).coconePointUniqueUpToIso hc⟩

end MonoidalCategory

namespace Pretriangulated

variable {C : Type u'} [Category.{v'} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace TriangleTower

variable (T : TriangleTower C)

/-- `a¹ = a`. -/
theorem iterA_one (s : ℤ) : T.iterA 1 s (s + 1) (by omega) = T.a s (s + 1) rfl := by
  simp [iterA]

/-- The chosen cofibre sequence of `aʳ` is distinguished. -/
theorem cofiberTriangle_distinguished (r : ℕ) (s : ℤ) : T.cofiberTriangle r s ∈ distTriang C :=
  (distinguished_cocone_triangle (T.iterA r s (s + r) rfl)).choose_spec.choose_spec.choose_spec

/-- `Y_{s,0} = cof(𝟙) = 0`. -/
theorem cofiberTriangle_zero_isZero (s : ℤ) : IsZero (T.cofiberTriangle 0 s).obj₃ := by
  refine (Triangle.isZero₃_iff_isIso₁ _ (T.cofiberTriangle_distinguished 0 s)).2 ?_
  change IsIso (T.iterA 0 s (s + (0 : ℕ)) rfl)
  rw [iterA]
  infer_instance

/-- `Y_{s,1} ≅ K_s`: the cofibre of `a` is the cofibre in the tower. -/
theorem cofiberTriangle_one (s : ℤ) : Nonempty ((T.cofiberTriangle 1 s).obj₃ ≅ T.K s) := by
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _
    (Triangle.mk (T.a s (s + 1) rfl) (T.b s) (T.c s (s + 1) rfl))
    (T.cofiberTriangle_distinguished 1 s) (T.distinguished s (s + 1) rfl)
    (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
      simp [cofiberTriangle, iterA]; exact (Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨Triangle.π₃.mapIso e⟩

end TriangleTower

variable [MonoidalCategory C] {p : ℕ} [Fact p.Prime] {H : C}

/-- `F_s` in internal degree `t + s` is `H^t(Y_{s,1}) = [K_s, H[t]]`. -/
theorem AdamsResolution.resolutionTerm_add {X : C} (A : AdamsResolution p H X) (s t : ℤ) :
    A.resolutionTerm s (t + s) = AddCommGrpCat.of (A.K s ⟶ H⟦t⟧) := by
  rw [AdamsResolution.resolutionTerm, add_sub_cancel_right]

private lemma AdamsResolution.isZero_K' {X : C} (A : AdamsResolution p H X) (s : ℤ) (hs : s < 0) :
    IsZero (A.K s) :=
  (Triangle.isZero₃_iff_isIso₁ _ (A.distinguished s (s + 1) rfl)).2
    (A.isIso_of_neg s (s + 1) rfl hs)

/-- `F_s = 0` for `s < 0` (`Y_s = Y` there). -/
theorem AdamsResolution.resolutionTerm_subsingleton {X : C} (A : AdamsResolution p H X) (s t : ℤ)
    (hs : s < 0) : Subsingleton (A.resolutionTerm s t) :=
  ⟨fun f g => (A.isZero_K' s hs).eq_of_src (show A.K s ⟶ H⟦t - s⟧ from f) g⟩

/-- `∂ ∘ ∂ = 0`: the boundary of the free resolution squares to zero (`b ≫ c = 0` in the
distinguished triangles of the tower). -/
theorem AdamsResolution.resolutionBoundary_comp {X : C} (A : AdamsResolution p H X) (s t : ℤ) :
    A.resolutionBoundary (s + 1) t ≫ A.resolutionBoundary s t = 0 := by
  have hbc : A.b (s + 1) ≫ A.c (s + 1) (s + 1 + 1) rfl = 0 :=
    comp_distTriang_mor_zero₂₃ _ (A.distinguished (s + 1) (s + 1 + 1) rfl)
  have key : ∀ y : A.K (s + 1 + 1) ⟶ H⟦t - (s + 1 + 1)⟧,
      A.c s (s + 1) rfl ≫ (A.b (s + 1))⟦(1 : ℤ)⟧' ≫ (A.c (s + 1) (s + 1 + 1) rfl ≫
        (A.b (s + 1 + 1))⟦(1 : ℤ)⟧' ≫ y⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' C (t - (s + 1 + 1)) 1 (t - (s + 1)) (by omega)).inv.app H)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' C (t - (s + 1)) 1 (t - s) (by omega)).inv.app H = 0 := by
    intro y
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc, hbc, Functor.map_zero, zero_comp, comp_zero]
  ext x
  exact key x

/-- The action of `A^n = [H, H[n]]` commutes with the boundary: `∂ ∘ θ = θ ∘ ∂`. -/
theorem AdamsResolution.resolutionAction_boundary {X : C} (A : AdamsResolution p H X)
    (s t n : ℤ) (θ : H ⟶ H⟦n⟧) :
    A.resolutionAction (s + 1) t n θ ≫ A.resolutionBoundary s (t + n) =
      A.resolutionBoundary s t ≫ A.resolutionAction s t n θ := by
  have hθ := (shiftFunctorAdd' C (t - (s + 1)) 1 (t - s) (by omega)).inv.naturality θ
  simp only [Functor.comp_map] at hθ
  have key : ∀ y : A.K (s + 1) ⟶ H⟦t - (s + 1)⟧,
      A.c s (s + 1) rfl ≫ (A.b (s + 1))⟦(1 : ℤ)⟧' ≫ (y ≫ θ⟦t - (s + 1)⟧' ≫
        (shiftFunctorAdd' C n (t - (s + 1)) (t + n - (s + 1)) (by omega)).inv.app H)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' C (t + n - (s + 1)) 1 (t + n - s) (by omega)).inv.app H =
      (A.c s (s + 1) rfl ≫ (A.b (s + 1))⟦(1 : ℤ)⟧' ≫ y⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' C (t - (s + 1)) 1 (t - s) (by omega)).inv.app H) ≫ θ⟦t - s⟧' ≫
        (shiftFunctorAdd' C n (t - s) (t + n - s) (by omega)).inv.app H := by
    intro y
    simp only [Functor.map_comp, Category.assoc]
    rw [shiftFunctorAdd'_assoc_inv_app n (t - (s + 1)) 1 (t + n - (s + 1)) (t - s) (t + n - s)
      (by omega) (by omega) (by omega), reassoc_of% hθ]
  ext x
  exact key x

/-- `1 ∈ A^0` acts as the identity: `θ = (H ≅ H[0])` acts on `F_s^t` as `F_s^t = F_s^{t+0}`. -/
theorem AdamsResolution.resolutionAction_zero {X : C} (A : AdamsResolution p H X) (s t : ℤ)
    (x : A.K s ⟶ H⟦t - s⟧) :
    (A.resolutionAction s t 0 ((shiftFunctorZero C ℤ).inv.app H)).hom x =
      x ≫ eqToHom (by rw [add_zero]) := by
  have key : ∀ (a b : ℤ) (h : 0 + a = b), ((shiftFunctorZero C ℤ).inv.app H)⟦a⟧' ≫
      (shiftFunctorAdd' C 0 a b h).inv.app H = eqToHom (by rw [← h, zero_add]; rfl) := by
    intro a b h
    obtain rfl : b = a := by omega
    rw [shiftFunctorAdd'_zero_add_inv_app]
    simp
  change x ≫ ((shiftFunctorZero C ℤ).inv.app H)⟦t - s⟧' ≫ _ = _
  rw [key]

section SmashSquare

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ] {Y : C} {A : AdamsResolution p H Y} {φ : Y ⊗ Y ⟶ Y}

/-- `(Y ∧ Y)_{0,1} ≅ Y_{0,1} ∧ Y_{0,1}`: the only `(s₁, s₂)` with `s₁ + s₂ = 0` is `(0, 0)`. -/
theorem AdamsResolution.SmashSquare.cofiber_zero (S : A.SmashSquare φ) :
    Nonempty (S.res.K 0 ≅ A.K ((0 : ℕ) : ℤ) ⊗ A.K ((0 : ℕ) : ℤ)) := by
  have key : ∀ q : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = 0},
      A.K q.1.1 ⊗ A.K q.1.2 = A.K ((0 : ℕ) : ℤ) ⊗ A.K ((0 : ℕ) : ℤ) := by
    rintro ⟨⟨a, b⟩, h⟩
    have h' : (a : ℤ) + b = 0 := h
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rfl
  let q₀ : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = 0} := ⟨(0, 0), rfl⟩
  refine ⟨{ hom := Cofan.IsColimit.desc (S.isCoproduct 0) fun q => eqToHom (key q)
            inv := S.cell 0 q₀
            hom_inv_id := Cofan.IsColimit.hom_ext (S.isCoproduct 0) _ _ fun q => ?_
            inv_hom_id := ?_ }⟩
  · have hq : q = q₀ := by
      obtain ⟨⟨a, b⟩, h⟩ := q
      have h' : (a : ℤ) + b = 0 := h
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      rfl
    subst hq
    rw [← Category.assoc, Cofan.IsColimit.fac]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Cofan.IsColimit.fac (S.isCoproduct 0) (fun q => eqToHom (key q)) q₀).trans
      (eqToHom_refl _ _)

end SmashSquare

/-- For symmetric `C`, the twist lift squares to the identity in filtration `0`, where it is `τ`. -/
theorem AdamsResolution.SmashSquare.twist_twist_base [SymmetricCategory C]
    [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ] {Y : C}
    {A : AdamsResolution p H Y} {φ : Y ⊗ Y ⟶ Y} (S : A.SmashSquare φ) :
    S.res.base.inv ≫ S.twist 0 ≫ S.twist 0 ≫ S.res.base.hom = 𝟙 (Y ⊗ Y) := by
  have h : S.twist 0 = S.res.base.hom ≫ (β_ Y Y).hom ≫ S.res.base.inv := by
    rw [← S.twist_base]
    simp
  rw [h]
  simp

section Cofiber

variable {A B Cf : C} {f : A ⟶ B} {i : B ⟶ Cf} {δ : Cf ⟶ A⟦(1 : ℤ)⟧}

/-- The abutment: `D^{0,n} = [𝕊, Cf[n]] = π_{-n}(Cf)`. -/
theorem CofiberTower.D_zero (M : CofiberTower f i δ) (n : ℤ) :
    Nonempty ((M.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).D 0 n ≅
      AddCommGrpCat.of (𝟙_ C ⟶ Cf⟦n⟧)) :=
  ⟨((preadditiveCoyoneda.obj (op (𝟙_ C))).shift n).mapIso M.base ≪≫
    ((preadditiveCoyoneda.obj (op (𝟙_ C))).isoShift n).symm.app Cf⟩

/-- The spectral sequence of a tower ending at `Cf` has `E_1^{s,t} = π_{t-s}(K_s)`. -/
theorem CofiberTower.page_one (M : CofiberTower f i δ) (s t : ℤ) :
    Nonempty (M.page 1 s t ≅ AddCommGrpCat.of (𝟙_ C ⟶ (M.K s)⟦s - t⟧)) :=
  ExactCouple.page_one_aux _ s (s - t)

/-- The spectral sequence of a tower ending at `Cf` vanishes for `s < 0`. -/
theorem CofiberTower.page_subsingleton (M : CofiberTower f i δ) (r : ℕ+) (s t : ℤ)
    (hs : s < 0) : Subsingleton (M.page r s t) := by
  have hK := (shiftFunctor C (s - t)).map_isZero
    ((Triangle.isZero₃_iff_isIso₁ _ (M.distinguished s (s + 1) rfl)).2
      (M.isIso_of_neg s (s + 1) rfl hs))
  have : Subsingleton ((M.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).E s (s - t)) :=
    ⟨fun f g => hK.eq_of_tgt (show 𝟙_ C ⟶ (M.K s)⟦s - t⟧ from f) g⟩
  exact ExactCouple.page_subsingleton_aux _ r s (s - t)

variable {S : AdamsResolution p H (𝟙_ C)}

/-- Below `e` the bonding maps are those of the cofibre sequences: for `s + r = t ≤ e`,
`S_t ∧ B → W_t → W_s` is `S_t ∧ B → S_s ∧ B → W_s` (`aʳ ∧ B`). -/
theorem HastenedAdamsTower.upper₂_iterA (W : HastenedAdamsTower f i δ S) :
    ∀ (r s t : ℕ) (hst : s + r = t) (ht : t ≤ W.e),
      W.upper₂ t ht ≫ W.iterA r s t (by omega) =
        S.iterA r s t (by omega) ▷ B ≫ W.upper₂ s (by omega)
  | 0, s, t, hst, ht => by
    obtain rfl : t = s := by omega
    simp [TriangleTower.iterA]
  | r + 1, s, t, hst, ht => by
    have ih : W.upper₂ t ht ≫ W.iterA r ((s : ℤ) + 1) t (by omega) =
        S.iterA r ((s : ℤ) + 1) t (by omega) ▷ B ≫ W.upper₂ (s + 1) (by omega) :=
      HastenedAdamsTower.upper₂_iterA W r (s + 1) t (by omega) ht
    rw [TriangleTower.iterA, TriangleTower.iterA, ← Category.assoc, ih, Category.assoc,
      comp_whiskerRight, Category.assoc]
    congr 1
    exact W.upper₂_comm s (by omega)

/-- `S_r ∧ B → W_r → W_0 ≅ Cf` (`r ≤ e`) is `S_r ∧ B → S_0 ∧ B ≅ B → Cf`, i.e. `i ∘ (aʳ ∧ B)`. -/
theorem HastenedAdamsTower.upper₂_iterA_base (W : HastenedAdamsTower f i δ S) (r : ℕ)
    (h : r ≤ W.e) :
    W.upper₂ r h ≫ W.iterA r 0 r (by simp) ≫ W.base.hom =
      S.iterA r 0 r (by simp) ▷ B ≫ S.base.hom ▷ B ≫ (λ_ B).hom ≫ i := by
  have key : W.upper₂ r h ≫ W.iterA r 0 r (by simp) =
      S.iterA r 0 r (by simp) ▷ B ≫ W.upper₂ 0 (Nat.zero_le _) :=
    W.upper₂_iterA r 0 r (zero_add r) h
  rw [← Category.assoc, key, Category.assoc, W.upper₂_base]

/-- For `e = 0` (`f` not detected in positive filtration) the hastened tower is the
`S_•`-resolution of `Cf`: `W_s ≅ S_s ∧ Cf` for all `s ≥ 0`. -/
theorem HastenedAdamsTower.Y_iso_of_e_eq_zero (W : HastenedAdamsTower f i δ S) (h : W.e = 0)
    (s : ℕ) : Nonempty (W.Y s ≅ S.Y s ⊗ Cf) := by
  have e₁ := W.lower s (by omega)
  have e₂ : W.Y (W.e : ℤ) ≅ Cf := eqToIso (by rw [h]; rfl) ≪≫ W.base
  have e₃ : S.Y ((s - W.e : ℕ) : ℤ) ≅ S.Y s := eqToIso (by rw [h, Nat.sub_zero])
  exact ⟨e₁ ≪≫ tensorIso e₃ e₂⟩

end Cofiber

section Delayed

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasColimitsOfSize.{0, 0} V]
  [HomotopicalAlgebra.CategoryWithCofibrations V]
  [HomotopicalAlgebra.CategoryWithWeakEquivalences V] {γ : V ⥤ C} {S Z : ℕᵒᵖ ⥤ V}

/-- The delayed sequence has `E_1^{s,t} = π_{t-s}((S ∧ Z)_{s,1})`. -/
theorem DelayedAdamsTower.page_one (D : DelayedAdamsTower γ p H S Z) (s t : ℤ) :
    Nonempty (D.page 1 s t ≅ AddCommGrpCat.of (𝟙_ C ⟶ (D.K s)⟦s - t⟧)) :=
  ExactCouple.page_one_aux _ s (s - t)

/-- The delayed sequence vanishes for `s < 0`. -/
theorem DelayedAdamsTower.page_subsingleton (D : DelayedAdamsTower γ p H S Z) (r : ℕ+) (s t : ℤ)
    (hs : s < 0) : Subsingleton (D.page r s t) := by
  have hK := (shiftFunctor C (s - t)).map_isZero
    ((Triangle.isZero₃_iff_isIso₁ _ (D.distinguished s (s + 1) rfl)).2
      (D.isIso_of_neg s (s + 1) rfl hs))
  have : Subsingleton ((D.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).E s (s - t)) :=
    ⟨fun f g => hK.eq_of_tgt (show 𝟙_ C ⟶ (D.K s)⟦s - t⟧ from f) g⟩
  exact ExactCouple.page_subsingleton_aux _ r s (s - t)

/-- The delayed tower starts at `(S ∧ Z)_0 = S_0 ∧ Z_0`. -/
theorem DelayedAdamsTower.Y_zero (D : DelayedAdamsTower γ p H S Z) :
    Nonempty (D.Y 0 ≅ γ.obj (S.obj (op 0) ⊗ Z.obj (op 0))) := by
  obtain ⟨e⟩ := MonoidalCategory.towerConvolution_zero S Z
  exact ⟨D.iso 0 ≪≫ γ.mapIso e⟩

/-- The delayed tower abuts to `Z`: `Y_0 ≅ γ(S_0 ∧ Z_0) ≅ γS_0 ∧ γZ_0 ≅ 𝕊 ∧ γZ_0 ≅ γZ_0`. -/
theorem DelayedAdamsTower.Y_zero_unit (D : DelayedAdamsTower γ p H S Z) :
    Nonempty (D.Y 0 ≅ γ.obj (Z.obj (op 0))) := by
  obtain ⟨e⟩ := MonoidalCategory.towerConvolution_zero S Z
  exact ⟨D.iso 0 ≪≫ γ.mapIso e ≪≫ D.tensorIso 0 0 ≪≫
    whiskerRightIso ((D.sphereIso 0).symm ≪≫ D.sphere.base) _ ≪≫ λ_ _⟩

end Delayed

end Pretriangulated

end CategoryTheory

namespace CategoryTheory.DelayedModels

abbrev V2 := ModuleCat.{0} (ZMod 2)
abbrev Cx := CochainComplex V2 ℤ

scoped instance (X₁ X₂ : GradedObject ℤ V2) : GradedObject.HasTensor X₁ X₂ := fun _ => inferInstance

/-- `X ⊗ -` sends a homotopy equivalence to a homotopy equivalence. -/
def whiskerLeftHomotopyEquiv (X : Cx) {Y₁ Y₂ : Cx} (e : HomotopyEquiv Y₁ Y₂) :
    HomotopyEquiv (X ⊗ Y₁) (X ⊗ Y₂) where
  hom := X ◁ e.hom
  inv := X ◁ e.inv
  homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) e.homotopyHomInvId
      (curriedTensor V2) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (whiskerLeft_id X Y₁)))
  homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) e.homotopyInvHomId
      (curriedTensor V2) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (whiskerLeft_id X Y₂)))

/-- `- ⊗ Y` sends a homotopy equivalence to a homotopy equivalence. -/
def whiskerRightHomotopyEquiv {X₁ X₂ : Cx} (e : HomotopyEquiv X₁ X₂) (Y : Cx) :
    HomotopyEquiv (X₁ ⊗ Y) (X₂ ⊗ Y) where
  hom := e.hom ▷ Y
  inv := e.inv ▷ Y
  homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 Y)
      (curriedTensor V2) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (id_whiskerRight X₁ Y)))
  homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
    (((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 Y)
      (curriedTensor V2) (ComplexShape.up ℤ)) :).trans (Homotopy.ofEq (id_whiskerRight X₂ Y)))

scoped instance : (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ)).IsMonoidal where
  whiskerLeft X _ _ _ := fun ⟨e, he⟩ => ⟨whiskerLeftHomotopyEquiv X e, by
    simp [whiskerLeftHomotopyEquiv, he]⟩
  whiskerRight _ := fun ⟨e, he⟩ Y => ⟨whiskerRightHomotopyEquiv e Y, by
    simp [whiskerRightHomotopyEquiv, he]⟩

scoped instance : (HomotopyCategory.quotient V2 (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences _ _) :=
  (ComplexShape.up ℤ).quotient_isLocalization (fun j => ⟨j - 1, by simp⟩) V2

/-- The homotopy category `K(𝔽₂)` of cochain complexes of `𝔽₂`-vector spaces. -/
abbrev K2 := HomotopyCategory V2 (ComplexShape.up ℤ)

/-- The quotient functor `Ch(𝔽₂) ⥤ K(𝔽₂)`. -/
abbrev Q2 : Cx ⥤ K2 := HomotopyCategory.quotient V2 (ComplexShape.up ℤ)

/-- The derived tensor product on `K(𝔽₂)` (over a field every complex is K-flat), induced by
the tensor product of complexes, with unit `𝔽₂` in degree `0`. -/
scoped instance monoidalK2 : MonoidalCategory K2 :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal Q2
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ))
    (Iso.refl (Q2.obj (𝟙_ Cx)))))

scoped instance : HasColimitsOfSize.{0, 0} Cx := ⟨fun _ _ => inferInstance⟩

/-- A triangle whose first map is an isomorphism and whose third object is zero is
distinguished. -/
theorem dist_of_isIso₁ (T : Triangle K2) (h₁ : IsIso T.mor₁) (h₃ : IsZero T.obj₃) :
    T ∈ distTriang K2 := by
  refine isomorphic_distinguished _ (contractible_distinguished T.obj₁) _
    (Triangle.isoMk _ _ (Iso.refl _) (asIso T.mor₁).symm h₃.isoZero
      (by simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, contractibleTriangle_mor₁]
          exact (IsIso.hom_inv_id T.mor₁).trans (Category.comp_id _).symm)
      ((isZero_zero _).eq_of_tgt _ _) (h₃.eq_of_src _ _))

/-- The tower of triangles on a sequence `Y_{s+1} → Y_s` with chosen cofibres `K_s`. -/
abbrev coneTower (Y : ℤ → K2) (a : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (Y s₁ ⟶ Y s₀)) :
    TriangleTower K2 where
  Y := Y
  K s := (distinguished_cocone_triangle (a s (s + 1) rfl)).choose
  a := a
  b s := (distinguished_cocone_triangle (a s (s + 1) rfl)).choose_spec.choose
  c s₀ s₁ h := by
    subst h
    exact (distinguished_cocone_triangle (a s₀ (s₀ + 1) rfl)).choose_spec.choose_spec.choose
  distinguished s₀ s₁ h := by
    subst h
    exact (distinguished_cocone_triangle (a s₀ (s₀ + 1) rfl)).choose_spec.choose_spec.choose_spec

/-- The one-step tower `Y_s = X` (`s ≤ 0`), `Y_s = 0` (`s > 0`). -/
def Ys (X : K2) (s : ℤ) : K2 := if s ≤ 0 then X else 0

@[simp] theorem Ys_zero (X : K2) : Ys X 0 = X := rfl

/-- The cast `((0 : ℕ) : ℤ) = 0`, as a definitional simp lemma. -/
@[simp] theorem natCast_zero_int : ((0 : ℕ) : ℤ) = 0 := rfl

theorem Ys_of_le (X : K2) {s : ℤ} (h : s ≤ 0) : Ys X s = X := if_pos h

theorem isZero_Ys (X : K2) {s : ℤ} (h : 0 < s) : IsZero (Ys X s) := by
  rw [Ys, if_neg (by omega)]
  exact isZero_zero _

/-- The maps of the one-step tower. -/
def aYs (X : K2) (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) : Ys X s₁ ⟶ Ys X s₀ :=
  if hs : s₀ < 0 then eqToHom ((Ys_of_le X (by omega)).trans (Ys_of_le X hs.le).symm) else 0

/-- The unit of `K(𝔽₂)` is `𝔽₂` in degree `0`. -/
abbrev U : Cx := 𝟙_ Cx

theorem isZero_unit_X (i : ℤ) (hi : i ≠ 0) : IsZero (U.X i) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hi

theorem unit_end (g : U ⟶ U) : ∃ m : ℕ, g = m • 𝟙 U := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ V2)
  let φ : 𝟙_ V2 ⟶ 𝟙_ V2 := e.inv ≫ g.f 0 ≫ e.hom
  obtain ⟨m, hm⟩ : ∃ m : ℕ, φ = m • 𝟙 _ := by
    refine ⟨(show ZMod 2 from φ.hom (1 : ZMod 2)).val,
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    change φ.hom x = ((show ZMod 2 from φ.hom (1 : ZMod 2)).val : ℕ) • x
    have : φ.hom x = x • φ.hom (1 : ZMod 2) := by
      rw [← φ.hom.map_smul]; congr 1; exact (mul_one x).symm
    rw [this, nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul, mul_comm]
  refine ⟨m, HomologicalComplex.from_single_hom_ext ?_⟩
  have : g.f 0 = e.hom ≫ φ ≫ e.inv := by simp [φ]
  rw [this, hm]
  simp
  rfl

theorem unitK2_ne_zero : 𝟙 (𝟙_ K2) ≠ 0 := by
  intro h
  have h' : Q2.map (𝟙 U) = Q2.map 0 := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]; exact h
  have H := (HomotopyCategory.homotopyOfEq _ _ h').homologyMap_eq 0
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at H
  have hz : IsZero (𝟙_ V2) := IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 H)
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (𝟙_ V2)).symm
  have h1 : (1 : ZMod 2) = 0 :=
    congrArg (fun f : 𝟙_ V2 ⟶ 𝟙_ V2 => f.hom (1 : ZMod 2)) (hz.eq_of_src (𝟙 _) 0)
  exact absurd h1 (by decide)

theorem homotopy_H_K2 (k : ℤ) (hk : k ≠ 0) (f : 𝟙_ K2 ⟶ (𝟙_ K2)⟦k⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := Q2.map_surjective (f ≫ ((Q2.commShiftIso k).app U).inv)
  have hg0 : g = 0 := by
    ext i : 1
    by_cases hi : i = 0
    · subst hi; exact (isZero_unit_X (0 + k) (by omega)).eq_of_tgt _ _
    · exact (isZero_unit_X i hi).eq_of_src _ _
  have : f = Q2.map g ≫ ((Q2.commShiftIso k).app U).hom := by
    rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [this, hg0, CategoryTheory.Functor.map_zero, zero_comp]

theorem two_smul_unit : (2 • 𝟙 (𝟙_ K2) : 𝟙_ K2 ⟶ 𝟙_ K2) = 0 := by
  have : (2 • 𝟙 U : U ⟶ U) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (2 : ℕ) • x = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_smul]
  rw [show 𝟙 (𝟙_ K2) = Q2.map (𝟙 U) from (CategoryTheory.Functor.map_id _ _).symm,
    ← Functor.map_nsmul, this, CategoryTheory.Functor.map_zero]

/-- The mod `2` Adams resolution `Y_0 = X ← 0 ← 0 ← ⋯` of `X` in `K(𝔽₂)`, over `H = 𝔽₂ = 𝟙` with
`η = 𝟙`: here `H ∧ -` is the identity, so `X` is already `H`-injective. -/
abbrev adamsRes (X : K2) : AdamsResolution 2 (𝟙_ K2) X where
  toTriangleTower := coneTower (Ys X) (aYs X)
  unitH := 𝟙 _
  homotopy_H := homotopy_H_K2
  pi_zero_H f := by
    obtain ⟨g, rfl⟩ := Q2.map_surjective f
    obtain ⟨m, rfl⟩ := unit_end g
    exact ⟨m, by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl⟩
  p_smul_unitH := two_smul_unit
  unitH_ne_zero := unitK2_ne_zero
  base := Iso.refl X
  isIso_of_neg s₀ s₁ h hs := by
    change IsIso (aYs X s₀ s₁ h)
    rw [aYs, dif_pos hs]
    infer_instance
  injective s _ := ⟨(λ_ _).hom, by simp⟩
  monic s hs n f hf := by
    rcases hs.lt_or_eq with hs | rfl
    · exact ((shiftFunctor K2 n).map_isZero ((isZero_Ys X hs).of_iso (λ_ _))).eq_of_tgt _ _
    · have : IsIso ((coneTower (Ys X) (aYs X)).b 0) :=
        (Triangle.isZero₁_iff_isIso₂ _ ((coneTower (Ys X) (aYs X)).distinguished 0 1 rfl)).1
          (isZero_Ys X one_pos)
      exact (cancel_mono _).1 (hf.trans zero_comp.symm)

@[simp] theorem adamsRes_unitH (X : K2) : (adamsRes X).unitH = 𝟙 _ := rfl
@[simp] theorem adamsRes_Y (X : K2) (s : ℤ) : (adamsRes X).Y s = Ys X s := rfl

/-- The Adams resolution `S_•` of `𝕊 = 𝔽₂`. -/
abbrev sphereRes : AdamsResolution 2 (𝟙_ K2) (𝟙_ K2) := adamsRes (𝟙_ K2)

/-- `S_s = 𝕊` for `s ≤ 0`. -/
def sphereIsoUnit (s : ℕ) (hs : s ≤ 0) : sphereRes.Y s ≅ 𝟙_ K2 := eqToIso (Ys_of_le _ (by omega))

@[simp] theorem sphereIsoUnit_zero_hom (hs : 0 ≤ 0) : (sphereIsoUnit 0 hs).hom = 𝟙 (𝟙_ K2) := rfl
@[simp] theorem adamsRes_base (X : K2) : (adamsRes X).base = Iso.refl X := rfl

/-- `a⁰` is an `eqToHom`. -/
theorem iterA_zero (T : TriangleTower K2) (s t : ℤ) (h : s + (0 : ℕ) = t) :
    T.iterA 0 s t h = eqToHom (congrArg T.Y (by omega)) := by
  simp [TriangleTower.iterA]

/-- The base of `adamsRes X` is an `eqToHom`. -/
theorem adamsRes_base_hom (X : K2) : (adamsRes X).base.hom = eqToHom (Ys_zero X) := rfl

/-- `S_0 = 𝕊`. -/
theorem sphereRes_Y_zero : 𝟙_ K2 = sphereRes.Y ((0 : ℕ) : ℤ) := rfl

/-- `0 ▷ Y = 0` for cochain complexes. -/
theorem zero_whiskerRight_Cx (X Y : Cx) : (0 : X ⟶ X) ▷ Y = 0 := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  change HomologicalComplex.ιMapBifunctor X Y (curriedTensor V2) _ i₁ i₂ n h ≫
    (HomologicalComplex.mapBifunctorMap (0 : X ⟶ X) (𝟙 Y) (curriedTensor V2) _).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

/-- In `K(𝔽₂)`, `0 ⊗ B` is zero. -/
theorem isZero_tensor_left (A B : K2) (hA : IsZero A) : IsZero (A ⊗ B) := by
  have h1 : Homotopy (𝟙 A.as) 0 := HomotopyCategory.homotopyOfEq _ _ (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hA.eq_of_src _ _)
  have h2 : Homotopy (𝟙 (A.as ⊗ B.as)) 0 :=
    (Homotopy.ofEq (id_whiskerRight A.as B.as).symm).trans
      (((HomologicalComplex.mapBifunctorMapHomotopy₁ h1 (𝟙 B.as)
        (curriedTensor V2) (ComplexShape.up ℤ)) :).trans
        (Homotopy.ofEq (zero_whiskerRight_Cx A.as B.as)))
  have h3 : IsZero (Q2.obj (A.as ⊗ B.as)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      HomotopyCategory.eq_of_homotopy _ _ h2, CategoryTheory.Functor.map_zero]
  exact h3.of_iso (Localization.Monoidal.μ Q2
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ))
    (Iso.refl (Q2.obj (𝟙_ Cx))) A.as B.as)

/-- The hastened tower of `f : A → B` of Adams filtration `e = 0` (`g = f`, `W_s = S_s ∧ Cf`). -/
def hastenedOf (T : Triangle K2) (hT : T ∈ distTriang K2) (hf : T.mor₁ ≠ 0) :
    HastenedAdamsTower T.mor₁ T.mor₂ T.mor₃ sphereRes where
  toTriangleTower := coneTower (fun s => Ys (𝟙_ K2) s ⊗ T.obj₃)
    (fun s₀ s₁ h => aYs (𝟙_ K2) s₀ s₁ h ▷ T.obj₃)
  cofiber_dist := hT
  base := λ_ _
  isIso_of_neg s₀ s₁ h hs := by
    have : IsIso (aYs (𝟙_ K2) s₀ s₁ h) := sphereRes.isIso_of_neg s₀ s₁ h hs
    change IsIso (aYs (𝟙_ K2) s₀ s₁ h ▷ T.obj₃)
    infer_instance
  e := 0
  lift := T.mor₁ ≫ (λ_ _).inv ≫ eqToHom (congrArg (· ⊗ T.obj₂) sphereRes_Y_zero)
  fac := by
    change (T.mor₁ ≫ (λ_ _).inv ≫ 𝟙 _) ≫ 𝟙 (𝟙_ K2) ▷ T.obj₂ ≫ 𝟙 (𝟙_ K2) ▷ T.obj₂ ≫
      (λ_ _).hom = T.mor₁
    simp
  essential h := hf (by
    have : IsIso ((λ_ T.obj₂).inv ≫ eqToHom (congrArg (· ⊗ T.obj₂) sphereRes_Y_zero) ≫
        (λ_ (sphereRes.Y ((0 : ℕ) : ℤ) ⊗ T.obj₂)).inv ≫
          sphereRes.unitH ▷ (sphereRes.Y ((0 : ℕ) : ℤ) ⊗ T.obj₂)) := by
      rw [adamsRes_unitH]
      infer_instance
    exact (cancel_mono _).1 (by simpa only [Category.assoc, zero_comp] using h))
  upper₂ s _ := Ys (𝟙_ K2) s ◁ T.mor₂
  upper₃ s hs := (sphereIsoUnit s hs).hom ▷ T.obj₃ ≫ (λ_ _).hom ≫ T.mor₃
  upper_dist s hs := by
    obtain rfl : s = 0 := by omega
    change Triangle.mk ((T.mor₁ ≫ (λ_ _).inv ≫ 𝟙 _) ≫ 𝟙 (𝟙_ K2) ▷ T.obj₂) (𝟙_ K2 ◁ T.mor₂)
      (𝟙 (𝟙_ K2) ▷ T.obj₃ ≫ (λ_ T.obj₃).hom ≫ T.mor₃) ∈ distTriang K2
    refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (λ_ _) (λ_ _)
      ?_ ?_ ?_)
    · change ((T.mor₁ ≫ (λ_ T.obj₂).inv ≫ 𝟙 _) ≫ 𝟙 (𝟙_ K2) ▷ T.obj₂) ≫ (λ_ T.obj₂).hom =
        𝟙 T.obj₁ ≫ T.mor₁
      simp
    · change 𝟙_ K2 ◁ T.mor₂ ≫ (λ_ T.obj₃).hom = (λ_ T.obj₂).hom ≫ T.mor₂
      simp
    · change (𝟙 (𝟙_ K2) ▷ T.obj₃ ≫ (λ_ T.obj₃).hom ≫ T.mor₃) ≫ (shiftFunctor K2 1).map (𝟙 T.obj₁)
        = (λ_ T.obj₃).hom ≫ T.mor₃
      simp
  maximal := by
    rintro ⟨g', hg'⟩
    apply hf
    have hz : IsZero (sphereRes.Y ((0 + 1 : ℕ) : ℤ) ⊗ T.obj₂) :=
      isZero_tensor_left _ _ (isZero_Ys (𝟙_ K2) (s := ((0 + 1 : ℕ) : ℤ)) (by omega))
    rw [← hg', hz.eq_of_tgt g' 0, zero_comp]
  upper₂_comm s hs := absurd hs (by omega)
  upper₃_comm s hs := absurd hs (by omega)
  upper₂_base := by
    change 𝟙_ K2 ◁ T.mor₂ ≫ (λ_ T.obj₃).hom = 𝟙 (𝟙_ K2) ▷ T.obj₂ ≫ (λ_ T.obj₂).hom ≫ T.mor₂
    simp
  lower s _ := whiskerLeftIso (Ys (𝟙_ K2) (s - 0 : ℕ)) (λ_ T.obj₃).symm
  lower_comm s hs := (whisker_exchange _ _).symm

/-- The inclusion `𝕊 → 𝕊 ∨ 𝕊` of a summand, as a cochain map. -/
def inlU : U ⟶ U ⊞ U := biprod.inl

theorem Q2_inlU_ne_zero :
    (CochainComplex.mappingCone.triangleh inlU).mor₁ ≠ 0 := by
  intro h
  apply unitK2_ne_zero
  have h' : Q2.map (inlU ≫ biprod.fst) = 0 := by
    rw [Functor.map_comp]
    change (CochainComplex.mappingCone.triangleh inlU).mor₁ ≫ _ = 0
    rw [h]; exact zero_comp
  rw [inlU, biprod.inl_fst, CategoryTheory.Functor.map_id] at h'
  exact h'

/-- The *hastened Adams tower* of `f : 𝕊 → 𝕊 ∨ 𝕊` (the summand inclusion, Adams filtration
`e = σ(f) = 0`, `g = f`, `βg ≠ 0`) over the `𝔽₂`-Adams resolution `S_•` of `𝕊` in `K(𝔽₂)`:
`W_s = S_s ∧ Cf`.
Catalogue: ht-def-hastened-adams-resolution-and-hastened-adams-spectral-sequen. -/
def hastenedTowerInl : HastenedAdamsTower (CochainComplex.mappingCone.triangleh inlU).mor₁
    (CochainComplex.mappingCone.triangleh inlU).mor₂
    (CochainComplex.mappingCone.triangleh inlU).mor₃ sphereRes :=
  hastenedOf _ (HomotopyCategory.mappingCone_triangleh_distinguished inlU) Q2_inlU_ne_zero

/-- The stages of the cellular filtration `Cf ← B ← 0` of the cofibre of `f : A → B`:
`Y_s = Cf` (`s ≤ 0`), `Y_1 = B`, `Y_s = 0` (`s ≥ 2`). -/
def cellY (T : Triangle K2) : ℤ → K2
  | .ofNat 0 => T.obj₃
  | .ofNat 1 => T.obj₂
  | .ofNat (_ + 2) => 0
  | .negSucc _ => T.obj₃

/-- The maps of the cellular filtration: `i : B → Cf` from `Y_1` to `Y_0`, identities below. -/
def cellA (T : Triangle K2) : ∀ s₀ s₁ : ℤ, s₀ + 1 = s₁ → (cellY T s₁ ⟶ cellY T s₀)
  | .negSucc 0, .ofNat 0, _ => 𝟙 T.obj₃
  | .negSucc (_ + 1), .negSucc _, _ => 𝟙 T.obj₃
  | .ofNat 0, .ofNat 1, _ => T.mor₂
  | _, _, _ => 0

/-- The *cellular tower* `Cf ← B ← 0` of a cofibre sequence `A → B → Cf → ΣA`: `K_0 = cof(i) ≃ ΣA`,
`K_1 = B`; its spectral sequence has `E_1^{0,*} = π_*(ΣA)`, `E_1^{1,*} = π_*(B)` and
`d_1 = π_*(f)`, so it is the long exact sequence of the cofibre sequence. -/
def cellTower (T : Triangle K2) (hT : T ∈ distTriang K2) :
    CofiberTower T.mor₁ T.mor₂ T.mor₃ where
  toTriangleTower := coneTower (cellY T) (cellA T)
  cofiber_dist := hT
  base := Iso.refl _
  isIso_of_neg s₀ s₁ h hs := by
    rcases s₀ with m | (_ | m)
    · exact absurd hs (not_lt.2 (Int.natCast_nonneg m))
    · obtain rfl : s₁ = Int.ofNat 0 := by rw [← h]; rfl
      exact (inferInstance : IsIso (𝟙 T.obj₃))
    · obtain rfl : s₁ = Int.negSucc m := by rw [← h]; rfl
      exact (inferInstance : IsIso (𝟙 T.obj₃))

/-- The *cellular tower* of the cofibre of `f = inl : 𝕊 → 𝕊 ∨ 𝕊` in `K(𝔽₂)`: `W_0 = Cf`,
`W_1 = 𝕊 ∨ 𝕊`, `W_2 = 0`: a tower ending at `Cf` with two nonzero stages.
Catalogue: ht-def-hastened-adams-resolution-and-hastened-adams-spectral-sequen. -/
def cofiberTowerInl : CofiberTower (CochainComplex.mappingCone.triangleh inlU).mor₁
    (CochainComplex.mappingCone.triangleh inlU).mor₂
    (CochainComplex.mappingCone.triangleh inlU).mor₃ :=
  cellTower _ (HomotopyCategory.mappingCone_triangleh_distinguished inlU)

/-- Cofibrations of cochain complexes over `𝔽₂`: the degreewise monomorphisms. -/
scoped instance : HomotopicalAlgebra.CategoryWithCofibrations Cx where
  cofibrations := fun _ _ f => ∀ i, Mono (f.f i)

/-- Weak equivalences of cochain complexes over `𝔽₂`: the homotopy equivalences. -/
scoped instance : HomotopicalAlgebra.CategoryWithWeakEquivalences Cx where
  weakEquivalences := HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ)

/-- Every cochain complex over `𝔽₂` is cofibrant (degreewise monomorphisms out of `0`). -/
theorem isCofibrant_Cx (X : Cx) : HomotopicalAlgebra.IsCofibrant X :=
  ⟨fun i => ⟨fun g h _ => ((HomologicalComplex.eval _ _ i).map_isZero
    initialIsInitial.isZero).eq_of_tgt g h⟩⟩

/-- `[𝕊[n], 𝕊] = 0` for `n ≠ 0` in `K(𝔽₂)`. -/
theorem unit_shift_hom_zero (n : ℤ) (hn : n ≠ 0) (f : (𝟙_ K2)⟦n⟧ ⟶ 𝟙_ K2) : f = 0 := by
  let adj := (shiftEquiv K2 n).toAdjunction
  have h0 : adj.homEquiv _ _ f = 0 := homotopy_H_K2 (-n) (by omega) _
  rw [← (adj.homEquiv _ _).symm_apply_apply f, h0, Adjunction.homEquiv_counit]
  simp only [Functor.map_zero, zero_comp]
  rfl

/-- `S_0 = 𝔽₂`, `S_k = 0` (`k > 0`). -/
def sObj (n : ℕ) : Cx := if n = 0 then 𝟙_ Cx else 0

theorem isZero_sObj (n : ℕ) (h : n ≠ 0) : IsZero (sObj n) := by
  rw [sObj, if_neg h]
  exact isZero_zero _

/-- The point-set tower `S_•` (`S_0 = 𝔽₂ ← 0 ← 0 ← ⋯`) realising the Adams resolution of `𝕊`. -/
def sphereTower : ℕᵒᵖ ⥤ Cx := Functor.ofOpSequence (X := sObj) (fun _ => 0)

theorem sphereTower_cofibration (k : ℕ) : HomotopicalAlgebra.cofibrations Cx
    (sphereTower.map (homOfLE (Nat.le_succ k)).op) := fun i =>
  ⟨fun g h _ => ((HomologicalComplex.eval _ _ i).map_isZero
    (isZero_sObj (k + 1) (by omega))).eq_of_tgt g h⟩

/-- The convolution `(S ∧ S)_•` of the sphere tower with itself. -/
abbrev convSS : ℕᵒᵖ ⥤ Cx := MonoidalCategory.towerConvolution sphereTower sphereTower

/-- The *delayed Adams tower* `(S ∧ Z)_•` of `Z_• = S_•`, the sphere tower, in `K(𝔽₂)`.
Catalogue: ht-def-delayed-adams-spectral-sequence. -/
def delayedTowerSphere : DelayedAdamsTower Q2 2 (𝟙_ K2) sphereTower sphereTower where
  toTriangleTower := coneTower (fun s => Q2.obj (convSS.obj (op s.toNat)))
    (fun s₀ s₁ _ => Q2.map (convSS.map (homOfLE (by omega : s₀.toNat ≤ s₁.toNat)).op))
  sphere := sphereRes
  sphereIso k := if h : k = 0 then (by subst h; exact Iso.refl _) else
    (isZero_Ys _ (by omega)).iso (Q2.map_isZero (isZero_sObj k h))
  sphereIso_comm k := (isZero_Ys _ (by omega)).eq_of_src _ _
  isLocalization := inferInstanceAs (Q2.IsLocalization
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ)))
  tensorIso i j := (Localization.Monoidal.μ Q2
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ))
    (Iso.refl (Q2.obj (𝟙_ Cx))) (sphereTower.obj (op i)) (sphereTower.obj (op j))).symm
  tensorIso_left i j := (Localization.Monoidal.μ_inv_natural_left Q2
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ)) (Iso.refl _) _ _).symm
  tensorIso_right i j := (Localization.Monoidal.μ_inv_natural_right Q2
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ)) (Iso.refl _) _ _).symm
  connective k n hn f := by
    by_cases hk : k = 0
    · subst hk
      exact unit_shift_hom_zero n (by omega) f
    · exact (isZero_Ys _ (by omega)).eq_of_tgt _ _
  cofibrant k := ⟨isCofibrant_Cx _, isCofibrant_Cx _⟩
  cofibration k := ⟨sphereTower_cofibration k, sphereTower_cofibration k⟩
  iso k := Iso.refl _
  iso_comm k := (Category.comp_id _).trans (Category.id_comp _).symm
  isIso_of_neg s₀ s₁ h hs := by
    have : IsIso (homOfLE (by omega : s₀.toNat ≤ s₁.toNat)).op :=
      ⟨(homOfLE (by omega : s₁.toNat ≤ s₀.toNat)).op,
        Quiver.Hom.unop_inj (Subsingleton.elim _ _), Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
    change IsIso (Q2.map _)
    infer_instance

/-- A sign acts trivially on `𝔽₂`-linear maps. -/
theorem units_smul_V2 (u : ℤˣ) {A B : V2} (f : A ⟶ B) : u • f = f := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ _
  · rw [Units.neg_smul, one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change -(f.hom x) = f.hom x
    rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- The components of the braiding of two complexes. -/
def braidX (X Y : Cx) (n : ℤ) : (X ⊗ Y).X n ⟶ (Y ⊗ X).X n :=
  HomologicalComplex.mapBifunctorDesc (fun i₁ i₂ h => (β_ (X.X i₁) (Y.X i₂)).hom ≫
    HomologicalComplex.ιMapBifunctor Y X (curriedTensor V2) (ComplexShape.up ℤ) i₂ i₁ n
      ((ComplexShape.π_symm _ _ _ i₁ i₂).trans h))

@[reassoc (attr := simp)]
theorem ι_braidX (X Y : Cx) (i₁ i₂ n : ℤ) (h) :
    HomologicalComplex.ιMapBifunctor X Y (curriedTensor V2) (ComplexShape.up ℤ) i₁ i₂ n h ≫
      braidX X Y n =
      (β_ (X.X i₁) (Y.X i₂)).hom ≫
    HomologicalComplex.ιMapBifunctor Y X (curriedTensor V2) (ComplexShape.up ℤ) i₂ i₁ n
      ((ComplexShape.π_symm _ _ _ i₁ i₂).trans h) :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

theorem π_up (a b : ℤ) : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) =
    a + b := rfl

theorem tensor_d (X Y : Cx) (n m : ℤ) : (X ⊗ Y).d n m =
    HomologicalComplex.mapBifunctor.D₁ X Y (curriedTensor V2) (ComplexShape.up ℤ) n m +
    HomologicalComplex.mapBifunctor.D₂ X Y (curriedTensor V2) (ComplexShape.up ℤ) n m := rfl

/-- Every `i` is related to `i + 1` in `up ℤ`. -/
theorem rel_up (i : ℤ) : (ComplexShape.up ℤ).Rel i (i + 1) := rfl

theorem braidX_comm (X Y : Cx) (n m : ℤ) (hnm : (ComplexShape.up ℤ).Rel n m) :
    braidX X Y n ≫ (Y ⊗ X).d n m = (X ⊗ Y).d n m ≫ braidX X Y m := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  have hnm' : n + 1 = m := hnm
  have h' : i₁ + i₂ = n := h
  rw [ι_braidX_assoc]
  simp only [tensor_d, Preadditive.comp_add, Preadditive.add_comp,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (rel_up i₂)
      _ _ (by rw [π_up]; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ (rel_up i₁)
      _ (by rw [π_up]; omega),
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (rel_up i₁)
      _ _ (by rw [π_up]; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ (rel_up i₂)
      _ (by rw [π_up]; omega)]
  simp only [units_smul_V2, Category.assoc, ι_braidX, curriedTensor_map_app, curriedTensor_obj_map]
  rw [add_comm, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

theorem braidX_braidX (X Y : Cx) (n : ℤ) : braidX X Y n ≫ braidX Y X n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  rw [ι_braidX_assoc, ι_braidX, SymmetricCategory.symmetry_assoc]
  exact (Category.comp_id _).symm

/-- The braiding `X ⊗ Y ≅ Y ⊗ X` of cochain complexes over `𝔽₂` (the Koszul sign is `1`). -/
def braidCx (X Y : Cx) : X ⊗ Y ≅ Y ⊗ X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ⟨braidX X Y n, braidX Y X n, braidX_braidX X Y n, braidX_braidX Y X n⟩)
    (fun n m h => braidX_comm X Y n m h)

scoped instance : (HomologicalComplex.forget V2 (ComplexShape.up ℤ)).Monoidal :=
  Monoidal.fromInducedMonoidal _ (HomologicalComplex.Monoidal.inducingFunctorData V2 _)

/-- The symmetric braiding on `Ch(𝔽₂)`, checked on underlying graded objects. -/
scoped instance braidedCx : BraidedCategory Cx :=
  BraidedCategory.ofFaithful (HomologicalComplex.forget V2 (ComplexShape.up ℤ)) braidCx (by
    intro X Y
    ext n : 1
    change 𝟙 _ ≫ braidX X Y n = (GradedObject.Monoidal.braiding X.X Y.X).hom n ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i₁ i₂ h
    rw [ι_braidX]
    change _ = GradedObject.Monoidal.ιTensorObj X.X Y.X i₁ i₂ n h ≫
      GradedObject.Monoidal.tensorObjDesc _
    exact (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := X.X) (X₂ := Y.X) (k := n)
      (A := GradedObject.Monoidal.tensorObj Y.X X.X n)
      (fun i j hij => (β_ (X.X i) (Y.X j)).hom ≫
        GradedObject.Monoidal.ιTensorObj Y.X X.X j i n (by rw [add_comm]; exact hij))
      i₁ i₂ h).symm)

/-- The braiding on `K(𝔽₂)`, by localization. -/
scoped instance braidedK2 : BraidedCategory K2 :=
  inferInstanceAs (BraidedCategory (LocalizedMonoidal Q2
    (HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ))
    (Iso.refl (Q2.obj (𝟙_ Cx)))))

scoped instance (K L : Cx) : HomologicalComplex.HasMapBifunctor K L (curriedTensor V2)
    (ComplexShape.up ℤ) := fun _ => inferInstance

/-- `X ⊗ -` on cochain complexes commutes with shifts (`mapBifunctorShift₂Iso`). -/
scoped instance commShiftTensorLeftCx (X : Cx) : (tensorLeft X ⋙ Q2).CommShift ℤ :=
  have : (tensorLeft X).CommShift ℤ :=
    inferInstanceAs (((curriedTensor V2).map₂CochainComplex.obj X).CommShift ℤ)
  inferInstance

/-- `- ⊗ Y` on cochain complexes commutes with shifts (`mapBifunctorShift₁Iso`). -/
scoped instance commShiftTensorRightCx (Y : Cx) : (tensorRight Y ⋙ Q2).CommShift ℤ :=
  have : (tensorRight Y).CommShift ℤ :=
    inferInstanceAs (((curriedTensor V2).map₂CochainComplex.flip.obj Y).CommShift ℤ)
  inferInstance

/-- The homotopy equivalences of `Ch(𝔽₂)`. -/
abbrev WH : MorphismProperty Cx := HomologicalComplex.homotopyEquivalences V2 (ComplexShape.up ℤ)

/-- `Q2` as the functor to the localized monoidal category. -/
abbrev LM : Cx ⥤ LocalizedMonoidal Q2 WH (Iso.refl (Q2.obj (𝟙_ Cx))) :=
  Localization.Monoidal.toMonoidalCategory Q2 WH (Iso.refl _)

/-- `X ⊗ -` on `K(𝔽₂)` commutes with shifts, by localization. -/
scoped instance commShiftTensorLeftK2 (X : K2) : (tensorLeft X).CommShift ℤ :=
  haveI : Localization.Lifting Q2 WH (tensorLeft X.as ⋙ Q2) (tensorLeft X) :=
    inferInstanceAs (Localization.Lifting LM WH (tensorLeft X.as ⋙ LM)
      ((Localization.Monoidal.tensorBifunctor Q2 WH (Iso.refl _)).obj (LM.obj X.as)))
  Functor.commShiftOfLocalization Q2 WH ℤ (tensorLeft X.as ⋙ Q2) (tensorLeft X)

/-- `- ⊗ Y` on `K(𝔽₂)` commutes with shifts, by localization. -/
scoped instance commShiftTensorRightK2 (Y : K2) : (tensorRight Y).CommShift ℤ :=
  haveI : Localization.Lifting Q2 WH (tensorRight Y.as ⋙ Q2) (tensorRight Y) :=
    inferInstanceAs (Localization.Lifting LM WH (tensorRight Y.as ⋙ LM)
      ((Localization.Monoidal.tensorBifunctor Q2 WH (Iso.refl _)).flip.obj (LM.obj Y.as)))
  Functor.commShiftOfLocalization Q2 WH ℤ (tensorRight Y.as ⋙ Q2) (tensorRight Y)

/-- In `K(𝔽₂)`, `A ⊗ 0` is zero. -/
theorem isZero_tensor_right (A B : K2) (hB : IsZero B) : IsZero (A ⊗ B) :=
  (isZero_tensor_left B A hB).of_iso (β_ A B)

/-- `K_n = 0` for `n ≠ 0` in the one-step resolution. -/
theorem isZero_K (X : K2) (n : ℤ) (hn : n ≠ 0) : IsZero ((adamsRes X).K n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact (Triangle.isZero₃_iff_isIso₁ _ ((adamsRes X).distinguished n (n + 1) rfl)).2
      ((adamsRes X).isIso_of_neg n (n + 1) rfl h)
  · exact Triangle.isZero₃_of_isZero₁₂ _ ((adamsRes X).distinguished n (n + 1) rfl)
      (isZero_Ys X (by omega)) (isZero_Ys X h)

scoped instance isIso_b_zero (X : K2) : IsIso ((adamsRes X).b 0) :=
  (Triangle.isZero₁_iff_isIso₂ _ ((adamsRes X).distinguished 0 1 rfl)).1 (isZero_Ys X one_pos)

/-- `K_n → X`, the inverse of `X = Y_0 ≅ K_0` in degree `0`, zero elsewhere. -/
def kTo (X : K2) (n : ℤ) : (adamsRes X).K n ⟶ X :=
  if h : n = 0 then eqToHom (congrArg (adamsRes X).K h) ≫ inv ((adamsRes X).b 0) ≫
    (adamsRes X).base.hom else 0

/-- `X → K_n`, `X = Y_0 ≅ K_0` in degree `0`, zero elsewhere. -/
def toK (X : K2) (n : ℤ) : X ⟶ (adamsRes X).K n :=
  if h : n = 0 then (adamsRes X).base.inv ≫ (adamsRes X).b 0 ≫
    eqToHom (congrArg (adamsRes X).K h.symm) else 0

scoped instance isIso_kTo_zero (X : K2) : IsIso (kTo X 0) := by
  rw [kTo, dif_pos rfl]
  infer_instance

scoped instance isIso_toK_zero (X : K2) : IsIso (toK X 0) := by
  rw [toK, dif_pos rfl]
  infer_instance

/-- The sphere `𝕊 = 𝔽₂` of `K(𝔽₂)` and its one-step Adams resolution. -/
abbrev Sph : K2 := 𝟙_ K2

/-- The tower map `Y_s(X) → Y_s(X')` induced by `f : X → X'`. -/
def mapYs {X X' : K2} (f : X ⟶ X') (s : ℤ) : Ys X s ⟶ Ys X' s :=
  if h : s ≤ 0 then eqToHom (Ys_of_le X h) ≫ f ≫ eqToHom (Ys_of_le X' h).symm else 0

theorem mapYs_comm {X X' : K2} (f : X ⟶ X') (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁) :
    aYs X s₀ s₁ h ≫ mapYs f s₀ = mapYs f s₁ ≫ aYs X' s₀ s₁ h := by
  by_cases hs : s₀ < 0
  · rw [aYs, aYs, dif_pos hs, dif_pos hs, mapYs, mapYs, dif_pos (by omega), dif_pos (by omega)]
    simp
  · rw [aYs, aYs, dif_neg hs, dif_neg hs, zero_comp, comp_zero]

theorem mapYs_zero {X X' : K2} (f : X ⟶ X') : mapYs f 0 = f := by
  rw [mapYs, dif_pos le_rfl]
  show 𝟙 X ≫ f ≫ 𝟙 X' = f
  simp

theorem b_kTo (X : K2) : (adamsRes X).b 0 ≫ kTo X 0 = 𝟙 _ := by
  rw [kTo, dif_pos rfl, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id_assoc]
  rfl

theorem toK_eq (X : K2) : toK X 0 = (adamsRes X).b 0 := by
  rw [toK, dif_pos rfl, eqToHom_refl, Category.comp_id]
  exact Category.id_comp _

theorem toK_kTo (X : K2) : toK X 0 ≫ kTo X 0 = 𝟙 _ := by
  rw [toK_eq]
  exact b_kTo X

/-- The *smash square* `(𝕊 ∧ 𝕊)_•` of the mod `2` Adams resolution of `𝕊 = 𝔽₂` in `K(𝔽₂)`:
the Adams resolution of `𝕊 ∧ 𝕊` whose `s`-th cofibre is `∐_{s₁+s₂=s} K_{s₁} ∧ K_{s₂}`, with
the lifts of the product `φ = λ : 𝕊 ∧ 𝕊 → 𝕊` and of the twist `τ`.
Catalogue: ht-con-adams-resolution-of-y-y-realizing-the-tensor-square-resoluti. -/
def smashSquareSphere : (adamsRes Sph).SmashSquare (λ_ Sph).hom where
  res := adamsRes (Sph ⊗ Sph)
  cell s q := (kTo Sph q.1.1 ⊗ₘ kTo Sph q.1.2) ≫ toK (Sph ⊗ Sph) s
  isCoproduct s := by
    by_cases hs : s = 0
    · subst hs
      let q₀ : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = 0} := ⟨(0, 0), rfl⟩
      have hq : ∀ q, q = q₀ := by
        rintro ⟨⟨a, b⟩, h⟩
        have h' : (a : ℤ) + b = 0 := h
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        rfl
      have hi : IsIso ((kTo Sph ((0 : ℕ) : ℤ) ⊗ₘ kTo Sph ((0 : ℕ) : ℤ)) ≫ toK (Sph ⊗ Sph) 0) :=
        inferInstanceAs (IsIso ((kTo Sph 0 ⊗ₘ kTo Sph 0) ≫ toK (Sph ⊗ Sph) 0))
      refine Cofan.IsColimit.mk _ (fun t => inv ((kTo Sph ((0 : ℕ) : ℤ) ⊗ₘ kTo Sph ((0 : ℕ) : ℤ)) ≫
          toK (Sph ⊗ Sph) 0) ≫ t.inj q₀) (fun t q => ?_) (fun t m hm => ?_)
      · obtain rfl := hq q
        exact IsIso.hom_inv_id_assoc
          ((kTo Sph ((0 : ℕ) : ℤ) ⊗ₘ kTo Sph ((0 : ℕ) : ℤ)) ≫ toK (Sph ⊗ Sph) 0) _
      · rw [← hm q₀]
        exact (IsIso.inv_hom_id_assoc
          ((kTo Sph ((0 : ℕ) : ℤ) ⊗ₘ kTo Sph ((0 : ℕ) : ℤ)) ≫ toK (Sph ⊗ Sph) 0) _).symm
    · refine Cofan.IsColimit.mk _ (fun _ => 0) (fun t q => ?_) (fun t m _ => ?_)
      · have : IsZero ((adamsRes Sph).K q.1.1 ⊗ (adamsRes Sph).K q.1.2) := by
          obtain ⟨⟨a, b⟩, h⟩ := q
          have h' : (a : ℤ) + b = s := h
          by_cases ha : a = 0
          · exact isZero_tensor_right _ _ (isZero_K _ _ (by simp; omega))
          · exact isZero_tensor_left _ _ (isZero_K _ _ (by simp; omega))
        exact this.eq_of_src _ _
      · exact (isZero_K _ s hs).eq_of_src _ _
  mul s := mapYs (λ_ Sph).hom s
  mul_comm s₀ s₁ h := mapYs_comm _ s₀ s₁ h
  mul_base := (Category.id_comp _).trans ((Category.comp_id _).trans (mapYs_zero _))
  twist s := mapYs (β_ Sph Sph).hom s
  twist_comm s₀ s₁ h := mapYs_comm _ s₀ s₁ h
  twist_base := (Category.id_comp _).trans ((Category.comp_id _).trans (mapYs_zero _))
  twistK s := kTo (Sph ⊗ Sph) s ≫ (β_ Sph Sph).hom ≫ toK (Sph ⊗ Sph) s
  twistK_b s := by
    by_cases hs : s = 0
    · subst hs
      rw [mapYs_zero, toK_eq, reassoc_of% (b_kTo (Sph ⊗ Sph))]
      exact Category.id_comp _
    · exact (isZero_K _ s hs).eq_of_tgt _ _
  twistK_c s₀ s₁ h := by
    by_cases hs : s₀ < 0
    · exact (isZero_K _ s₀ (by omega)).eq_of_src _ _
    · exact ((shiftFunctor K2 (1 : ℤ)).map_isZero (isZero_Ys _ (by omega))).eq_of_tgt _ _
  cell_d s q := ((shiftFunctor K2 (1 : ℤ)).map_isZero
    (isZero_K _ (s + 1) (by have := q.2; omega))).eq_of_tgt _ _
  cell_twistK s q := by
    obtain ⟨⟨a, b⟩, h⟩ := q
    by_cases hs : s = 0
    · have h' : (a : ℤ) + b = s := h
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      subst hs
      simp only [mul_zero, pow_zero, one_smul, Category.assoc]
      rw [reassoc_of% (toK_kTo (Sph ⊗ Sph))]
      exact BraidedCategory.braiding_naturality_assoc _ _ _
    · exact (isZero_K _ s hs).eq_of_tgt _ _

end CategoryTheory.DelayedModels

