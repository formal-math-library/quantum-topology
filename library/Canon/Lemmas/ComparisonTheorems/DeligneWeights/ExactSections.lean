/-
Exactness of the canonical resolutions of direct images.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Godement

/-!
# Exactness of the canonical resolutions of direct images

Maps of presheaves that are exact on sections stay so for the terms of the canonical resolutions of
the direct images, and the same holds for the kernels of maps to other presheaves.

## Main results

* `ComparisonTheorems.DeligneWeights.exact_power_pushforward`
* `ComparisonTheorems.DeligneWeights.ExactOn.power_pushforward`
-/

open CategoryTheory Opposite FurtherNotions.Godement TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {S T : TopCat.{0}}

section

variable {A B C : Coefficients T} {f : A ⟶ B} {g : B ⟶ C}

/-- The terms of the canonical resolution of a direct image are exact when the maps are exact on
sections. -/
theorem exact_power_pushforward (j : T ⟶ S)
    (h : ∀ V : Opens T, Function.Exact (f.app (op V)).hom (g.app (op V)).hom) (a : ℕ)
    (V : Opens S) :
    Function.Exact (((power (a + 1)).map ((Presheaf.pushforward _ j).map f)).app (op V)).hom
      (((power (a + 1)).map ((Presheaf.pushforward _ j).map g)).app (op V)).hom :=
  (stalkExact_of_sections fun W _ => h ((Opens.map j).obj W)).sections a

end

/-- A section whose germ at a point is zero is zero near the point. -/
theorem exists_map_eq_zero {C : Coefficients T} {W : Opens T} {x : T} (hx : x ∈ W)
    {s : C.obj (op W)} (h : C.germ W x hx s = 0) :
    ∃ (W' : Opens T) (i : W' ⟶ W), x ∈ W' ∧ C.map i.op s = 0 := by
  obtain ⟨W', hx', i, i', hi⟩ :=
    Presheaf.germ_eq C x hx hx s 0 (h.trans (map_zero (C.germ W x hx).hom).symm)
  exact ⟨W', i, hx', hi.trans (map_zero _)⟩

/-- A section that is zero on an open set is zero on smaller ones. -/
theorem map_eq_zero_of_le {C : Coefficients T} {W W₁ W₂ : Opens T} (j : W₂ ⟶ W) (i : W₁ ⟶ W)
    (h : W₂ ≤ W₁) {s : C.obj (op W)} (hs : C.map i.op s = 0) : C.map j.op s = 0 :=
  (congrArg (fun k => k.hom s) (C.map_comp i.op (homOfLE h).op)).trans
    ((congrArg (C.map (homOfLE h).op) hs).trans (map_zero _))

section

variable {A A' B B' C : Coefficients T}

/-- The maps `f` and `g` are exact over `V` on the kernels of the maps `φ` and `ψ`. -/
def ExactOn (φ : A ⟶ A') (f : A ⟶ B) (ψ : B ⟶ B') (g : B ⟶ C) (V : Opens T) : Prop :=
  ∀ s, ψ.app (op V) s = 0 → g.app (op V) s = 0 → ∃ t, φ.app (op V) t = 0 ∧ f.app (op V) t = s

variable {φ : A ⟶ A'} {f : A ⟶ B} {ψ : B ⟶ B'} {g : B ⟶ C} {V : Opens T}

/-- Families of germs keep this property. -/
theorem ExactOn.germs (h : ∀ W ≤ V, ExactOn φ f ψ g W) :
    ExactOn ((germs T).map φ) ((germs T).map f) ((germs T).map ψ) ((germs T).map g) V := by
  intro s hψ hg
  have key (x : V) : ∃ t : A.stalk x.1, (Presheaf.stalkFunctor _ x.1).map φ t = 0 ∧
      (Presheaf.stalkFunctor _ x.1).map f t = s x := by
    obtain ⟨W, hWV, hW, b, hb⟩ := Presheaf.exists_le_germ_eq B (s x) x.2
    have h1 : B'.germ W x.1 hW (ψ.app (op W) b) = 0 :=
      (Presheaf.stalkFunctor_map_germ_apply W x.1 hW ψ b).symm.trans
        ((congrArg ((Presheaf.stalkFunctor _ x.1).map ψ) hb).trans (congrFun hψ x))
    have h2 : C.germ W x.1 hW (g.app (op W) b) = 0 :=
      (Presheaf.stalkFunctor_map_germ_apply W x.1 hW g b).symm.trans
        ((congrArg ((Presheaf.stalkFunctor _ x.1).map g) hb).trans (congrFun hg x))
    obtain ⟨W₁, i₁, hx₁, h1⟩ := exists_map_eq_zero hW h1
    obtain ⟨W₂, i₂, hx₂, h2⟩ := exists_map_eq_zero hW h2
    let j : W₁ ⊓ W₂ ⟶ W := homOfLE inf_le_left ≫ i₁
    obtain ⟨t, ht, ht'⟩ := h (W₁ ⊓ W₂) ((leOfHom j).trans hWV) (B.map j.op b)
      ((congrArg (fun k => k.hom b) (ψ.naturality j.op)).trans
        (map_eq_zero_of_le j i₁ inf_le_left h1))
      ((congrArg (fun k => k.hom b) (g.naturality j.op)).trans
        (map_eq_zero_of_le j i₂ inf_le_right h2))
    refine ⟨A.germ (W₁ ⊓ W₂) x.1 ⟨hx₁, hx₂⟩ t, ?_, ?_⟩
    · exact (Presheaf.stalkFunctor_map_germ_apply _ x.1 _ φ t).trans
        ((congrArg (A'.germ (W₁ ⊓ W₂) x.1 ⟨hx₁, hx₂⟩) ht).trans (map_zero _))
    · exact (Presheaf.stalkFunctor_map_germ_apply _ x.1 _ f t).trans
        ((congrArg (B.germ (W₁ ⊓ W₂) x.1 ⟨hx₁, hx₂⟩) ht').trans
          ((Presheaf.germ_res_apply B j x.1 ⟨hx₁, hx₂⟩ b).trans hb))
  choose t ht ht' using key
  exact ⟨t, funext ht, funext ht'⟩

/-- The terms of the canonical resolution of a direct image keep this property. -/
theorem ExactOn.power_pushforward (h : ∀ V, ExactOn φ f ψ g V) (j : T ⟶ S) (a : ℕ) (V : Opens S) :
    ExactOn ((power a).map ((Presheaf.pushforward _ j).map φ))
      ((power a).map ((Presheaf.pushforward _ j).map f))
      ((power a).map ((Presheaf.pushforward _ j).map ψ))
      ((power a).map ((Presheaf.pushforward _ j).map g)) V := by
  induction a generalizing V with
  | zero => exact h ((Opens.map j).obj V)
  | succ a ih => exact ExactOn.germs fun W _ => ih W

end

end ComparisonTheorems.DeligneWeights
