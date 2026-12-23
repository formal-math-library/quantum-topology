import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Functors with weights preserve limits and colimits

Let `F : A ⥤ B` be a functor to a preadditive category with natural projections `w i : F ⟶ F`, such
that every `F X` is the sum of finitely many weight parts. If the functors that send `X` to the maps
`V ⟶ F X` of weight `i` are representable, then `F` preserves limits. Dually, if the functors that
send `X` to the maps `F X ⟶ V` of weight `i` are representable, then `F` preserves colimits. For the
underlying module of a representation of a split torus both hold, and the representing object is `V`
with a character.
-/

open CategoryTheory Limits Opposite

namespace ComplementaryLemmas.SatakeTower

variable {A B : Type*} [Category* A] [Category* B] [Preadditive B] {F : A ⥤ B} {ι : Type*}
  (w : ι → (F ⟶ F)) (hw : ∀ X, ∃ S : Finset ι, (∀ i ∉ S, (w i).app X = 0) ∧
    ∑ i ∈ S, (w i).app X = 𝟙 (F.obj X))
include hw

/-- A map to `F X` is the sum of its parts of weight `i ∈ S`, if the other parts vanish. -/
theorem sum_comp_weight {V : B} {X : A} (f : V ⟶ F.obj X) (S : Finset ι)
    (hS : ∀ i ∉ S, f ≫ (w i).app X = 0) : ∑ i ∈ S, f ≫ (w i).app X = f := by
  classical
  obtain ⟨T, hT, hT'⟩ := hw X
  calc ∑ i ∈ S, f ≫ (w i).app X = ∑ i ∈ S ∪ T, f ≫ (w i).app X :=
        Finset.sum_subset Finset.subset_union_left fun i _ hi => hS i hi
    _ = ∑ i ∈ T, f ≫ (w i).app X :=
        (Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [hT i hi, comp_zero]).symm
    _ = f := by rw [← Preadditive.comp_sum, hT', Category.comp_id]

/-- A functor with weights preserves limits, if the maps `V ⟶ F X` of weight `i` are
representable. -/
theorem preservesLimit_of_weights {J : Type*} [Category* J] (K : J ⥤ A)
    (h : ∀ (V : B) (i : ι), ∃ (V' : A) (u : V ⟶ F.obj V'), u ≫ (w i).app V' = u ∧
      (∀ (X : A) (f : V ⟶ F.obj X), ∃ t : V' ⟶ X, u ≫ F.map t = f ≫ (w i).app X) ∧
      ∀ (X : A) (t t' : V' ⟶ X), u ≫ F.map t = u ≫ F.map t' → t = t') :
    PreservesLimit K F := ⟨fun {c} hc => by
  choose E u hu ht hE using h
  choose t ht using ht
  obtain ⟨S, hS, hS'⟩ := hw c.pt
  let k (s : Cone (K ⋙ F)) (i : ι) : Cone K :=
    { pt := E s.pt i
      π :=
        { app := fun j => t s.pt i (K.obj j) (s.π.app j)
          naturality := fun j j' f => by
            refine (Category.id_comp _).trans (hE _ _ _ _ _ ?_)
            rw [F.map_comp, reassoc_of% ht, ht, ← (w i).naturality]
            exact (s.w_assoc f _).symm } }
  have fac (s : Cone (K ⋙ F)) (i : ι) (j : J) :
      (u s.pt i ≫ F.map (hc.lift (k s i))) ≫ F.map (c.π.app j) =
        s.π.app j ≫ (w i).app (K.obj j) := by
    rw [Category.assoc, ← F.map_comp, hc.fac]
    exact ht _ _ _ _
  refine ⟨{ lift := fun s => ∑ i ∈ S, u s.pt i ≫ F.map (hc.lift (k s i))
            fac := fun s j => ?_
            uniq := fun s m hm => ?_ }⟩
  · have h (i : ι) (hi : i ∉ S) : s.π.app j ≫ (w i).app (K.obj j) = 0 := by
      have h₁ : u s.pt i ≫ F.map (hc.lift (k s i)) = 0 := by
        rw [← hu s.pt i, Category.assoc, ← (w i).naturality, hS i hi, comp_zero, comp_zero]
      rw [← fac, h₁, zero_comp]
    refine (Preadditive.sum_comp _ _ _).trans ?_
    exact (Finset.sum_congr rfl fun i _ => fac s i j).trans (sum_comp_weight w hw _ S h)
  · have h (i : ι) : m ≫ (w i).app c.pt = u s.pt i ≫ F.map (hc.lift (k s i)) := by
      rw [← ht]
      refine congrArg (fun t => u s.pt i ≫ F.map t) (hc.uniq (k s i) _ fun j => hE _ _ _ _ _ ?_)
      rw [F.map_comp, reassoc_of% ht, ← (w i).naturality, ← Category.assoc]
      exact (congrArg (· ≫ (w i).app (K.obj j)) (hm j)).trans (ht _ _ _ _).symm
    refine (sum_comp_weight w hw m S fun i hi => by rw [hS i hi, comp_zero]).symm.trans
      (Finset.sum_congr rfl fun i _ => h i)⟩

/-- A functor with weights preserves colimits, if the maps `F X ⟶ V` of weight `i` are
representable. -/
theorem preservesColimit_of_weights {J : Type*} [Category* J] (K : J ⥤ A)
    (h : ∀ (V : B) (i : ι), ∃ (V' : A) (u : F.obj V' ⟶ V), (w i).app V' ≫ u = u ∧
      (∀ (X : A) (f : F.obj X ⟶ V), ∃ t : X ⟶ V', F.map t ≫ u = (w i).app X ≫ f) ∧
      ∀ (X : A) (t t' : X ⟶ V'), F.map t ≫ u = F.map t' ≫ u → t = t') :
    PreservesColimit K F := by
  have : PreservesLimit K.op F.op := by
    refine preservesLimit_of_weights (fun i => NatTrans.op (w i)) (fun X => ?_) K.op fun V i => ?_
    · obtain ⟨S, hS, hS'⟩ := hw X.unop
      exact ⟨S, fun i hi => congrArg Quiver.Hom.op (hS i hi),
        (op_sum _ _ S _).symm.trans (congrArg Quiver.Hom.op hS')⟩
    · obtain ⟨V', u, hu, h₁, h₂⟩ := h V.unop i
      refine ⟨op V', u.op, congrArg Quiver.Hom.op hu, fun X f => ?_, fun X t t' e => ?_⟩
      · obtain ⟨t, ht⟩ := h₁ X.unop f.unop
        exact ⟨t.op, congrArg Quiver.Hom.op ht⟩
      · exact Quiver.Hom.unop_inj (h₂ X.unop t.unop t'.unop (congrArg Quiver.Hom.unop e))
  exact preservesColimit_of_op K F

end ComplementaryLemmas.SatakeTower
