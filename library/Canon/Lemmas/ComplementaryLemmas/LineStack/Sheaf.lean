import Canon.Lemmas.ComplementaryLemmas.LineStack.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Sections of invertible modules glue
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace ComplementaryLemmas.LineStack

variable {C : Type w} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}} (L : LineStack F 𝒪) {Z Y T : C}

/-- The pullback of a linear form. -/
theorem exists_form (f : Y ⟶ T) (x : F.obj ⟨op T⟩) (l : L.S x →ₗ[𝒪.obj (op T)] 𝒪.obj (op T)) :
    ∃ h : L.S (pull f x) →ₗ[𝒪.obj (op Y)] 𝒪.obj (op Y),
      ∀ m, h (L.res f x m) = (𝒪.map f.op).hom (l m) := by
  obtain ⟨h, hh⟩ := L.exists_ext f x (ModuleCat.of _ (𝒪.obj (op Y)))
    ((𝒪.map f.op).hom.toAddMonoidHom.comp l.toAddMonoidHom) fun r m =>
      (congrArg _ (map_smul l r m)).trans (map_mul (𝒪.map f.op).hom r (l m))
  exact ⟨h.hom, hh⟩

/-- The pullbacks of a linear form commute with transitions. -/
theorem form_tr {g : Z ⟶ Y} {f : Y ⟶ T} {k : Z ⟶ T} (hk : f.op.toLoc ≫ g.op.toLoc = k.op.toLoc)
    {x : F.obj ⟨op T⟩} {l : L.S x → 𝒪.obj (op T)}
    {h : L.S (pull f x) →ₗ[𝒪.obj (op Y)] 𝒪.obj (op Y)}
    (hh : ∀ m, h (L.res f x m) = (𝒪.map f.op).hom (l m))
    {h' : L.S (pull k x) →ₗ[𝒪.obj (op Z)] 𝒪.obj (op Z)}
    (hh' : ∀ m, h' (L.res k x m) = (𝒪.map k.op).hom (l m)) (y : L.S (pull f x)) :
    h' (L.tr hk y) = (𝒪.map g.op).hom (h y) := by
  obtain rfl : g ≫ f = k := congrArg (fun q => q.as.unop) hk
  refine L.induction f x (p := fun y => h' (L.tr hk y) = (𝒪.map g.op).hom (h y)) ?_
    (fun a b ha hb => ?_) (fun s m => ?_) y
  · have h0 : L.tr hk (0 : L.S (pull f x)) = 0 := by
      have := L.tr_smul hk 0 (0 : L.S (pull f x))
      rwa [zero_smul, map_zero, zero_smul] at this
    rw [h0, map_zero, map_zero, map_zero]
  · rw [L.tr_add, map_add, ha, hb, map_add, map_add]
  · rw [L.tr_smul, map_smul, L.tr_res, hh', map_smul, hh, smul_eq_mul, smul_eq_mul, map_mul,
      op_comp, 𝒪.map_comp]
    rfl

variable {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ T}

/-- The sections of an invertible module that agree on the overlaps of a family come from a unique
section, if the functions do. -/
theorem existsUnique_section (hf : (Presieve.ofArrows X f).IsSheafFor (𝒪 ⋙ forget CommRingCat))
    (x : F.obj ⟨op T⟩) (s : ∀ i, L.S (pull (f i) x))
    (hs : ∀ ⦃i j : ι⦄ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j) (q : Y ⟶ T)
      (ha : (f i).op.toLoc ≫ a.op.toLoc = q.op.toLoc)
      (hb : (f j).op.toLoc ≫ b.op.toLoc = q.op.toLoc), L.tr ha (s i) = L.tr hb (s j)) :
    ∃! n : L.S x, ∀ i, L.res (f i) x n = s i := by
  rw [Presieve.isSheafFor_arrows_iff] at hf
  have := L.invertible x
  obtain ⟨n, p, l, -, -, hpl⟩ := Module.Finite.exists_comp_eq_id_of_projective
    (𝒪.obj (op T)) (L.S x)
  choose h hh using fun (Y : C) (f : Y ⟶ T) (k : Fin n) =>
    L.exists_form f x (LinearMap.proj k ∘ₗ l)
  have hsum (m : L.S x) : ∑ k, l m k • p (Pi.single k 1) = m := by
    refine Eq.trans ?_ (LinearMap.congr_fun hpl m)
    rw [LinearMap.comp_apply]
    conv_rhs => rw [← Finset.univ_sum_single (l m), map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hadd {Y : C} (f : Y ⟶ T) (c : Fin n → 𝒪.obj (op T)) :
      L.res f x (∑ k, c k • p (Pi.single k 1)) =
        ∑ k, (𝒪.map f.op).hom (c k) • L.res f x (p (Pi.single k 1)) :=
    (map_sum (AddMonoidHom.mk' (L.res f x) (L.res_add f x)) _ _).trans
      (Finset.sum_congr rfl fun k _ => L.res_smul f x _ _)
  have hres {Y : C} (f : Y ⟶ T) (y : L.S (pull f x)) :
      ∑ k, h Y f k y • L.res f x (p (Pi.single k 1)) = y := by
    refine L.induction f x
      (p := fun y => ∑ k, h Y f k y • L.res f x (p (Pi.single k 1)) = y) ?_
      (fun a b ha hb => ?_) (fun r m => ?_) y
    · exact Finset.sum_eq_zero fun k _ => by rw [map_zero, zero_smul]
    · conv_rhs => rw [← ha, ← hb, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [map_add, add_smul]
    · conv_rhs => rw [← hsum m, hadd, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hh, smul_assoc]; rfl
  choose c hc hc' using fun k => hf (fun i => h (X i) (f i) k (s i)) fun i j Y a b hab => by
    have ha : (f i).op.toLoc ≫ a.op.toLoc = (a ≫ f i).op.toLoc := rfl
    have hb : (f j).op.toLoc ≫ b.op.toLoc = (a ≫ f i).op.toLoc := by rw [hab]; rfl
    exact (L.form_tr ha (hh _ _ k) (hh _ _ k) (s i)).symm.trans
      ((congrArg _ (hs a b _ ha hb)).trans (L.form_tr hb (hh _ _ k) (hh _ _ k) (s j)))
  refine ⟨∑ k, c k • p (Pi.single k 1), fun i => ?_, fun m hm => ?_⟩
  · refine (hadd (f i) c).trans (Eq.trans ?_ (hres (f i) (s i)))
    exact Finset.sum_congr rfl fun k _ => congrArg (· • _) (hc k i)
  · refine (hsum m).symm.trans (Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_)
    exact hc' k _ fun i => ((congrArg _ (hm i)).symm.trans (hh _ _ k m)).symm

end ComplementaryLemmas.LineStack
