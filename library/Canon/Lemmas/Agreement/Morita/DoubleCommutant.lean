/-
Functors that commute with every module endofunctor of a module category.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Functors that commute with the dual category

Let `C` act on a semisimple category `M`, let `ih p` be an internal Hom from a fixed object `m` to
`p`, and let the unit `𝟙_ C ⟶ Hom(m, m)` have a retraction. A functor `F : M ⥤ M`, with no module
structure over `C` given, together with isomorphisms `σ H n : H (F n) ≅ F (H n)` that are natural
in the module endofunctor `H` and in `n` and multiplicative in `H`, is `Z ⊙ₗ -` for an object `Z`
of `C`, compatibly with `σ` (`RefAgreement.Morita.exists_action_iso`). The library has this for a
`C`-module endofunctor `F` (`TensorCat.DoubleCentralizer.exists_action_iso`), as the centre needs;
the double dual theorem of Müger and Etingof–Nikshych–Ostrik needs it for a plain functor.

The proof: `σ` at `Hom(m, -) ⊙ₗ n` identifies `F (Hom(m, m) ⊙ₗ n)` with `Hom(m, F m) ⊙ₗ n`, and
`n` is a retract of `Hom(m, m) ⊙ₗ n`, so `F` is cut out of `Hom(m, F m) ⊙ₗ -` by an idempotent,
which the fullness of `C` in the double centralizer makes an idempotent of `C`.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open TensorCat TensorCat.DoubleCentralizer

noncomputable section

namespace RefAgreement.Morita

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]
  [TensorCat.IsSemisimple M] {m : M} (ih : ∀ p : M, InternalHom C m p) {u' : (ih m).obj ⟶ 𝟙_ C}
  (hu : (ih m).unit ≫ u' = 𝟙 _) (F : M ⥤ M)
  (σ : ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.obj (F.obj n) ≅ F.obj (H.toFunctor.obj n))
  (hn : ∀ (H : ModuleEnd k C M) {n n' : M} (g : n ⟶ n'),
    H.toFunctor.map (F.map g) ≫ (σ H n').hom = (σ H n).hom ≫ F.map (H.toFunctor.map g))
  (hnat : ∀ {H H' : ModuleEnd k C M} (f : H ⟶ H') (n : M),
    (ModuleEnd.natTrans f).app (F.obj n) ≫ (σ H' n).hom =
      (σ H n).hom ≫ F.map ((ModuleEnd.natTrans f).app n))
  (hmul : ∀ (H H' : ModuleEnd k C M) (n : M), (σ (H ⊗ H') n).hom =
    H.toFunctor.map (σ H' n).hom ≫ (σ H (H'.toFunctor.obj n)).hom)

/-- The isomorphism `Hom(m, F m) ⊙ₗ n ≅ F (Hom(m, m) ⊙ₗ n)` by which `F` commutes with the
module endofunctor `Hom(m, -) ⊙ₗ n`, read at `m`. -/
def commutantTheta (n : M) : (ih (F.obj m)).obj ⊙ₗ n ≅ F.obj ((ih m).obj ⊙ₗ n) :=
  σ (genEnd k ih n) m

/-- The morphism `Hom(m, F m) ⊙ₗ n ⟶ F n`: the swap at `Hom(m, -) ⊙ₗ n` and the retraction of
the unit. -/
def commutantProj (u' : (ih m).obj ⟶ 𝟙_ C) (n : M) : (ih (F.obj m)).obj ⊙ₗ n ⟶ F.obj n :=
  (commutantTheta ih F σ n).hom ≫ F.map (u' ⊵ₗ n ≫ (λₗ n).hom)

/-- The morphism `F n ⟶ Hom(m, F m) ⊙ₗ n`: the unit and the swap at `Hom(m, -) ⊙ₗ n`
backwards. -/
def commutantIncl (n : M) : F.obj n ⟶ (ih (F.obj m)).obj ⊙ₗ n :=
  F.map ((λₗ n).inv ≫ (ih m).unit ⊵ₗ n) ≫ (commutantTheta ih F σ n).inv

include hu in
/-- `F n` is a retract of `Hom(m, F m) ⊙ₗ n`. -/
theorem commutantIncl_proj (n : M) :
    commutantIncl ih F σ n ≫ commutantProj ih F σ u' n = 𝟙 _ := by
  rw [commutantIncl, commutantProj, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp,
    Category.assoc, ← comp_actionHomLeft_assoc, hu]
  simp

include hnat in
/-- The swap at `Hom(m, -) ⊙ₗ n` is natural in `n`. -/
theorem sigma_gen_naturality {n n' : M} (g : n ⟶ n') :
    (ih (F.obj m)).obj ⊴ₗ g ≫ (commutantTheta ih F σ n').hom =
      (commutantTheta ih F σ n).hom ≫ F.map ((ih m).obj ⊴ₗ g) :=
  hnat (genMap (k := k) ih g) m

include hnat in
/-- The projection is natural. -/
theorem commutantProj_naturality {n n' : M} (g : n ⟶ n') :
    (ih (F.obj m)).obj ⊴ₗ g ≫ commutantProj ih F σ u' n' =
      commutantProj ih F σ u' n ≫ F.map g := by
  rw [commutantProj, commutantProj, reassoc_of% sigma_gen_naturality ih F σ hnat g,
    Category.assoc, ← F.map_comp, ← F.map_comp]
  simp [action_exchange_assoc]

include hnat in
/-- The inclusion is natural. -/
theorem commutantIncl_naturality {n n' : M} (g : n ⟶ n') :
    F.map g ≫ commutantIncl ih F σ n' =
      commutantIncl ih F σ n ≫ (ih (F.obj m)).obj ⊴ₗ g := by
  rw [commutantIncl, commutantIncl, ← cancel_mono (commutantTheta ih F σ n').hom, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, sigma_gen_naturality ih F σ hnat g,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, ← F.map_comp, ← F.map_comp]
  simp [← action_exchange]

include hnat hmul in
/-- The swap at `Hom(m, -) ⊙ₗ n` commutes with every module endofunctor. -/
theorem sigma_gen_δₗ (H : ModuleEnd k C M) (n : M) :
    δₗ H.toFunctor (ih (F.obj m)).obj n ≫ (commutantTheta ih F σ (H.toFunctor.obj n)).hom =
      H.toFunctor.map (commutantTheta ih F σ n).hom ≫ (σ H ((ih m).obj ⊙ₗ n)).hom ≫
        F.map (δₗ H.toFunctor (ih m).obj n) := by
  have h := hnat (genCompIso k ih H n).hom m
  rw [hmul] at h
  exact h.trans (Category.assoc _ _ _)

include hn hnat hmul in
/-- The projection commutes with every module endofunctor. -/
theorem commutantProj_swap (H : ModuleEnd k C M) (n : M) :
    δₗ H.toFunctor (ih (F.obj m)).obj n ≫ commutantProj ih F σ u' (H.toFunctor.obj n) =
      H.toFunctor.map (commutantProj ih F σ u' n) ≫ (σ H n).hom := by
  rw [commutantProj, commutantProj, reassoc_of% sigma_gen_δₗ ih F σ hnat hmul H n,
    H.toFunctor.map_comp, Category.assoc, hn, ← F.map_comp, ← δₗ_naturality_left_assoc,
    δₗ_unitality_hom, ← H.toFunctor.map_comp]

include hn hnat hmul in
/-- The inclusion commutes with every module endofunctor. -/
theorem commutantIncl_swap (H : ModuleEnd k C M) (n : M) :
    H.toFunctor.map (commutantIncl ih F σ n) ≫ δₗ H.toFunctor (ih (F.obj m)).obj n =
      (σ H n).hom ≫ commutantIncl ih F σ (H.toFunctor.obj n) := by
  rw [← cancel_mono (commutantTheta ih F σ (H.toFunctor.obj n)).hom, Category.assoc,
    sigma_gen_δₗ ih F σ hnat hmul H n, commutantIncl, commutantIncl,
    ← H.toFunctor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% hn H, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← F.map_comp, H.toFunctor.map_comp, Category.assoc, δₗ_naturality_left,
    ← δₗ_unitality_inv_assoc]

include hu hn hnat hmul in
/-- **A functor that commutes with the dual category is the action of an object**, by an
isomorphism that commutes with every module endofunctor. -/
theorem exists_action_iso [IsIdempotentComplete C] :
    ∃ (Z : C) (ψ : ∀ n : M, Z ⊙ₗ n ≅ F.obj n),
      (∀ {n n' : M} (g : n ⟶ n'), Z ⊴ₗ g ≫ (ψ n').hom = (ψ n).hom ≫ F.map g) ∧
      ∀ (H : ModuleEnd k C M) (n : M),
        H.toFunctor.map (ψ n).hom ≫ (σ H n).hom =
          δₗ H.toFunctor Z n ≫ (ψ (H.toFunctor.obj n)).hom := by
  obtain ⟨e, he⟩ := exists_eq_actionHomLeft (k := k) ih hu
    (fun n => commutantProj ih F σ u' n ≫ commutantIncl ih F σ n)
    (fun g => by
      rw [reassoc_of% commutantProj_naturality ih F σ hnat g,
        commutantIncl_naturality ih F σ hnat, Category.assoc])
    (fun H n => by
      rw [H.toFunctor.map_comp, Category.assoc, commutantIncl_swap ih F σ hn hnat hmul,
        reassoc_of% commutantProj_swap ih F σ hn hnat hmul H n])
  have hee : e ≫ e = e := DoubleCentralizer.hom_ext ih hu fun n => by
    rw [comp_actionHomLeft, he, Category.assoc,
      reassoc_of% commutantIncl_proj ih hu F σ n]
  obtain ⟨Z, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split _ e hee
  refine ⟨Z, fun n =>
    { hom := i ⊵ₗ n ≫ commutantProj ih F σ u' n
      inv := commutantIncl ih F σ n ≫ q ⊵ₗ n
      hom_inv_id := ?_
      inv_hom_id := ?_ }, fun {n n'} g => ?_, fun H n => ?_⟩
  · simp only [Category.assoc]
    rw [← reassoc_of% he n, ← comp_actionHomLeft, ← comp_actionHomLeft, ← hqi, Category.assoc,
      reassoc_of% hiq, hiq, id_actionHomLeft]
  · simp only [Category.assoc]
    rw [← comp_actionHomLeft_assoc, hqi, he, Category.assoc,
      reassoc_of% commutantIncl_proj ih hu F σ n, commutantIncl_proj ih hu F σ n]
  · dsimp only
    rw [action_exchange_assoc, commutantProj_naturality ih F σ hnat, Category.assoc]
  · dsimp only
    rw [← δₗ_naturality_left_assoc, commutantProj_swap ih F σ hn hnat hmul,
      H.toFunctor.map_comp, Category.assoc]

end RefAgreement.Morita
