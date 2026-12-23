import Canon.DerivedGeometry.ClassicalStack

/-!
# Prestacks in groupoids with constant functions

## Main definitions

* `DerivedGeometry.ClassicalPrestack.HasConstantFunctions V`: every function on `V` is a constant.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasConstantFunctions.of_reach`: this passes to a prestack whose
  points are reached from `V`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

/-- Every function on the prestack, an element of the algebra of each point that is natural in the
point, is a constant. -/
def HasConstantFunctions {k : Type u} [CommRing k] (V : ClassicalPrestack k) : Prop :=
  ∀ f : ∀ a : V.obj, V.p.obj a, (∀ {a b : V.obj} (φ : a ⟶ b), (V.p.map φ).hom (f a) = f b) →
    ∃ c : k, ∀ a, f a = algebraMap k (V.p.obj a) c

variable {k : Type u} [CommRing k] {V W : ClassicalPrestack k} (hV : V.HasConstantFunctions)
include hV

/-- Functions on `W` are constants if they are so on a prestack that reaches all points of `W` after
injective maps of algebras. -/
theorem HasConstantFunctions.of_reach (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (h : ∀ w : W.obj, ∃ (w' : W.obj) (m : w ⟶ w') (v : V.obj), Nonempty (F.obj v ⟶ w') ∧
      Function.Injective (W.p.map m).hom) : W.HasConstantFunctions := by
  intro f hf
  obtain ⟨c, hc⟩ := hV (fun v => (eqToHom (F.w_obj v)).hom (f (F.obj v))) fun {v v'} φ => by
    have h₁ : W.p.map (F.map φ) ≫ eqToHom (F.w_obj v') = eqToHom (F.w_obj v) ≫ V.p.map φ :=
      (congrArg (· ≫ _) (Functor.congr_hom F.w φ)).trans (by simp)
    rw [← hf (F.map φ)]
    exact (congrArg (fun g => g.hom (f (F.obj v))) h₁).symm
  refine ⟨c, fun w => ?_⟩
  obtain ⟨w', m, v, ⟨φ⟩, hm⟩ := h w
  have h₁ : f (F.obj v) = algebraMap k _ c := by
    have h₂ := congrArg (eqToHom (F.w_obj v).symm).hom (hc v)
    rw [AlgHom.commutes] at h₂
    have h₃ : eqToHom (F.w_obj v) ≫ eqToHom (F.w_obj v).symm = 𝟙 _ := by simp
    exact (congrArg (fun g => g.hom (f (F.obj v))) h₃).symm.trans h₂
  apply hm
  rw [hf m, ← hf φ, h₁, AlgHom.commutes, AlgHom.commutes]

/-- Functions on `W` are constants if they are so on a prestack from which all points of `W`
come. -/
theorem HasConstantFunctions.of_comp {F : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {G : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : Nonempty (G.comp F ⟶ BasedFunctor.id _)) :
    W.HasConstantFunctions :=
  of_reach hV F fun w => ⟨w, 𝟙 w, G.obj w, h.map fun α => α.toNatTrans.app w, by
    rw [W.p.map_id]
    exact Function.injective_id⟩

end DerivedGeometry.ClassicalPrestack
