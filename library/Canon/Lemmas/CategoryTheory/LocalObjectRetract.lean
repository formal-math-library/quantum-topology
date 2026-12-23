import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Retracts of universal arrows

Let a functor `δ` split another one, `r`.  If a universal arrow to `r` starts at an object that has
the maps of its value under `δ` up to a retract, then this value is a retract of its end.

## Main definitions and results

* `CategoryTheory.Functor.IsLocalObject`: objects with the same maps as their values.
* `CategoryTheory.Functor.IsLocalObject.exists_map_eq`: extension of maps.
* `CategoryTheory.Functor.IsUniversalArrowTo.exists_retract`
-/

open CategoryTheory

namespace CategoryTheory.Functor

variable {B C D W : Type*} [Category* B] [Category* C] [Category* D] [Category* W]

/-- Objects with the same maps, in both directions, as their values. -/
def IsLocalObject (R : C ⥤ D) (K : C) : Prop :=
  ∀ J, Function.Bijective (R.map : (J ⟶ K) → _) ∧ Function.Bijective (R.map : (K ⟶ J) → _)

/-- **Extension by zero.** -/
theorem IsLocalObject.exists_map_eq {R : C ⥤ D} {N L K : C} (hK : R.IsLocalObject K)
    (e : R.obj K ≅ R.obj N) (γ : R.obj N ⟶ R.obj L) :
    ∃ c : N ⟶ L, R.map c = γ ∧ ∀ (n : N ⟶ N) (l : L ⟶ L),
      R.map n ≫ γ = γ ≫ R.map l → n ≫ c = c ≫ l := by
  obtain ⟨u, hu⟩ := (hK N).1.2 e.inv
  obtain ⟨v, hv⟩ := (hK L).2.2 (e.hom ≫ γ)
  refine ⟨u ≫ v, by rw [R.map_comp, hu, hv, e.inv_hom_id_assoc], fun n l h => ?_⟩
  obtain ⟨κ, hκ⟩ := (hK K).1.2 (e.hom ≫ R.map n ≫ e.inv)
  have h₁ : n ≫ u = u ≫ κ := (hK N).1.1 (by simp [hu, hκ])
  have h₂ : κ ≫ v = v ≫ l := (hK L).2.1 (by simp [hv, hκ, h])
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- **Retracts of universal arrows.** -/
theorem IsUniversalArrowTo.exists_retract {q : C ⥤ W} {r : D ⥤ W} {δ : W ⥤ D} {i : C ⥤ D}
    (ε : i ≅ q ⋙ δ) (ε' : r ⋙ δ ≅ 𝟭 D) {M : C} {V : D} {η : q.obj M ⟶ r.obj V}
    (hη : r.IsUniversalArrowTo η) {K : W} (hK : δ.IsLocalObject K)
    (e : δ.obj K ≅ δ.obj (q.obj M)) :
    ∃ (a : i.obj M ⟶ V) (b : V ⟶ i.obj M), a ≫ b = 𝟙 _ ∧ ∀ (m : M ⟶ M) (v : V ⟶ V),
      q.map m ≫ η = η ≫ r.map v → i.map m ≫ a = a ≫ v ∧ v ≫ b = b ≫ i.map m := by
  obtain ⟨c, hc, hcα⟩ := hK.exists_map_eq e (L := r.obj (i.obj M)) (ε.inv.app M ≫ ε'.inv.app _)
  obtain ⟨b, hb⟩ := (hη _).2 c
  have hb : η ≫ r.map b = c := hb
  have h₁ {X Y : D} (f : X ⟶ Y) : ε'.hom.app X ≫ f = δ.map (r.map f) ≫ ε'.hom.app Y :=
    (ε'.hom.naturality f).symm
  refine ⟨ε.hom.app M ≫ δ.map η ≫ ε'.hom.app V, b, ?_, fun m v h => ⟨?_, (hη _).1 ?_⟩⟩
  · rw [Category.assoc, Category.assoc, h₁, ← δ.map_comp_assoc, hb, hc]
    simp
  · have h₂ : i.map m ≫ ε.hom.app M = ε.hom.app M ≫ δ.map (q.map m) := ε.hom.naturality m
    rw [reassoc_of% h₂, ← δ.map_comp_assoc, h, δ.map_comp_assoc, Category.assoc, Category.assoc, h₁]
  · have h₂ : δ.map (q.map m) ≫ ε.inv.app M = ε.inv.app M ≫ i.map m := ε.inv.naturality m
    have h₃ : i.map m ≫ ε'.inv.app (i.obj M) = ε'.inv.app (i.obj M) ≫ δ.map (r.map (i.map m)) :=
      ε'.inv.naturality (i.map m)
    have h₄ := hcα (q.map m) (r.map (i.map m)) (by rw [reassoc_of% h₂, h₃, Category.assoc])
    simp only [r.map_comp]
    rw [← reassoc_of% h, hb, h₄, ← hb, Category.assoc]

end CategoryTheory.Functor
