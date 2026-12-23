/-
Natural morphisms killed by a morphism of functors with which they anticommute.
-/
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Connecting morphisms through which anticommuting natural morphisms factor

Let `θ : 𝟭 C ⟶ S` be natural, commute with a functor `G` and change sign under a functor `F`, and
let `p : F ⟶ G` respect this.  Then `p` followed by `θ` is zero where two is invertible, so on the
target of `p` the morphism `θ` factors through the connecting morphism of any triangle with `p` in
second place: this connecting morphism kills nothing that `θ` does not kill.  Dually for a morphism
`G ⟶ F` and what a connecting morphism reaches.  For the two triangles of a crossing of Cautis and
Kamnitzer, with `θ` the difference of the two dots at the crossing, this shows that the maps along
the edges of the cube are nonzero.

## Main results

* `CategoryTheory.NatTrans.map_sub_app_comp_of_exchange`: the difference of two exchanged
  morphisms changes sign.
* `CategoryTheory.NatTrans.app_comp_app_eq_zero_of_anticommute`,
  `CategoryTheory.NatTrans.app_comp_app_eq_zero_of_anticommute'`
* `CategoryTheory.Pretriangulated.exists_eq_mor₂_comp`,
  `CategoryTheory.Pretriangulated.exists_eq_comp_mor₁`
* `CategoryTheory.Pretriangulated.exists_eq_mor₃_comp`,
  `CategoryTheory.Pretriangulated.exists_eq_comp_mor₃`
* `CategoryTheory.Pretriangulated.map_eq_zero_of_map_mor₃_eq_zero`,
  `CategoryTheory.Pretriangulated.mem_range_map_mor₃`
-/

universe w

namespace CategoryTheory

open Category Limits

variable {C : Type*} [Category* C] [Preadditive C] {F G S : C ⥤ C}

/-- A morphism that is its own negative is zero where two is invertible. -/
theorem Linear.eq_zero_of_eq_neg {R : Type*} [Ring R] [Linear R C] (h₂ : IsUnit (2 : R)) {X Y : C}
    {f : X ⟶ Y} (h : f = -f) : f = 0 := by
  obtain ⟨u, hu⟩ := h₂
  have h' : (u : R) • f = 0 := by
    rw [hu, two_smul]
    exact add_eq_zero_iff_eq_neg.2 h
  rw [← one_smul R f, ← u.inv_mul, mul_smul, h', smul_zero]

namespace NatTrans

/-- Two natural morphisms exchanged by an additive functor have a difference that changes sign. -/
theorem map_sub_app_comp_of_exchange [F.Additive] {θ θ' : 𝟭 C ⟶ S} {X : C}
    (a : F.obj (S.obj X) ⟶ S.obj (F.obj X)) (h : F.map (θ.app X) ≫ a = θ'.app (F.obj X))
    (h' : F.map (θ'.app X) ≫ a = θ.app (F.obj X)) :
    F.map ((θ - θ').app X) ≫ a = -(θ - θ').app (F.obj X) := by
  simp [Functor.map_sub, Preadditive.sub_comp, h, h']

variable {R : Type*} [Ring R] [Linear R C] (h₂ : IsUnit (2 : R)) (θ : 𝟭 C ⟶ S)

variable {X : C} {a : F.obj (S.obj X) ⟶ S.obj (F.obj X)} {b : G.obj (S.obj X) ⟶ S.obj (G.obj X)}
  (hF : F.map (θ.app X) ≫ a = -θ.app (F.obj X)) (hG : G.map (θ.app X) ≫ b = θ.app (G.obj X))

include h₂ hF hG in
/-- A morphism to a functor commuting with `θ` from one anticommuting with it, followed by `θ`,
is zero. -/
theorem app_comp_app_eq_zero_of_anticommute (p : F ⟶ G)
    (hp : a ≫ S.map (p.app X) = p.app (S.obj X) ≫ b) : p.app X ≫ θ.app (G.obj X) = 0 := by
  refine Linear.eq_zero_of_eq_neg h₂ ?_
  calc p.app X ≫ θ.app (G.obj X) = θ.app (F.obj X) ≫ S.map (p.app X) := θ.naturality (p.app X)
    _ = -(F.map (θ.app X) ≫ a ≫ S.map (p.app X)) := by
      rw [← Category.assoc, hF, Preadditive.neg_comp, neg_neg]
    _ = -(p.app X ≫ G.map (θ.app X) ≫ b) := by rw [hp, p.naturality_assoc]; rfl
    _ = -(p.app X ≫ θ.app (G.obj X)) := by rw [hG]

include h₂ hF hG in
/-- The value of a functor commuting with `θ` at `θ`, followed by a morphism to a functor
anticommuting with it, is zero. -/
theorem app_comp_app_eq_zero_of_anticommute' [Mono a] (q : G ⟶ F)
    (hq : q.app (S.obj X) ≫ a = b ≫ S.map (q.app X)) :
    G.map (θ.app X) ≫ q.app (S.obj X) = 0 := by
  rw [← cancel_mono a, zero_comp, Category.assoc, hq, ← Category.assoc, hG]
  refine Linear.eq_zero_of_eq_neg h₂ ?_
  have hn : q.app X ≫ θ.app (F.obj X) = θ.app (G.obj X) ≫ S.map (q.app X) :=
    θ.naturality (q.app X)
  calc θ.app (G.obj X) ≫ S.map (q.app X) = G.map (θ.app X) ≫ q.app (S.obj X) ≫ a := by
        rw [hq, ← Category.assoc, hG]
    _ = -(q.app X ≫ θ.app (F.obj X)) := by
      rw [q.naturality_assoc, hF, Preadditive.comp_neg]; rfl
    _ = -(θ.app (G.obj X) ≫ S.map (q.app X)) := by rw [hn]

end NatTrans

namespace Pretriangulated

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {R : Type*} [Ring R] [Linear R C] (h₂ : IsUnit (2 : R)) (θ : 𝟭 C ⟶ S)
  {X Y : C} {a : F.obj (S.obj X) ⟶ S.obj (F.obj X)} {b : G.obj (S.obj X) ⟶ S.obj (G.obj X)}
  (hF : F.map (θ.app X) ≫ a = -θ.app (F.obj X)) (hG : G.map (θ.app X) ≫ b = θ.app (G.obj X))

section

variable (p : F ⟶ G) (hp : a ≫ S.map (p.app X) = p.app (S.obj X) ≫ b)
  {f : Y ⟶ F.obj X} {δ : G.obj X ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f (p.app X) δ ∈ distTriang C)

include h₂ hF hG hp hT

/-- **`θ` factors through the connecting morphism after `p`.** -/
theorem exists_eq_mor₃_comp : ∃ g : Y⟦(1 : ℤ)⟧ ⟶ S.obj (G.obj X), θ.app (G.obj X) = δ ≫ g :=
  Triangle.yoneda_exact₃ _ hT (θ.app (G.obj X))
    (NatTrans.app_comp_app_eq_zero_of_anticommute h₂ θ hF hG p hp)

/-- **The connecting morphism after `p` kills only what `θ` kills.** -/
theorem map_eq_zero_of_map_mor₃_eq_zero (H : C ⥤ AddCommGrpCat.{w}) {z : H.obj (G.obj X)}
    (hz : H.map δ z = 0) : H.map (θ.app (G.obj X)) z = 0 := by
  obtain ⟨g, hg⟩ := exists_eq_mor₃_comp h₂ θ hF hG p hp hT
  rw [hg, H.map_comp, ConcreteCategory.comp_apply, hz, map_zero]

end

section

variable [Mono a] (q : G ⟶ F) (hq : q.app (S.obj X) ≫ a = b ≫ S.map (q.app X))
  {g : F.obj (S.obj X) ⟶ Y} {δ : Y ⟶ (G.obj (S.obj X))⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (q.app (S.obj X)) g δ ∈ distTriang C)

include h₂ hF hG hq hT

/-- **The value of `G` at `θ`, shifted, factors through the connecting morphism before `q`.** -/
theorem exists_eq_comp_mor₃ :
    ∃ k : (G.obj X)⟦(1 : ℤ)⟧ ⟶ Y, (G.map (θ.app X))⟦(1 : ℤ)⟧' = k ≫ δ :=
  Triangle.coyoneda_exact₁ _ hT ((G.map (θ.app X))⟦(1 : ℤ)⟧' ) <| by
    show (G.map (θ.app X))⟦(1 : ℤ)⟧' ≫ (q.app (S.obj X))⟦(1 : ℤ)⟧' = 0
    rw [← Functor.map_comp, NatTrans.app_comp_app_eq_zero_of_anticommute' h₂ θ hF hG q hq,
      Functor.map_zero]

/-- **The connecting morphism before `q` reaches all that `θ` reaches.** -/
theorem mem_range_map_mor₃ (H : C ⥤ AddCommGrpCat.{w}) (z : H.obj ((G.obj X)⟦(1 : ℤ)⟧)) :
    ∃ y : H.obj Y, H.map δ y = H.map ((G.map (θ.app X))⟦(1 : ℤ)⟧' ) z := by
  obtain ⟨k, hk⟩ := exists_eq_comp_mor₃ h₂ θ hF hG q hq hT
  exact ⟨H.map k z, by rw [hk, H.map_comp, ConcreteCategory.comp_apply]⟩

end

section

variable (p : F ⟶ G) (hp : a ≫ S.map (p.app X) = p.app (S.obj X) ≫ b)
  {g : G.obj X ⟶ Y} {h : Y ⟶ (F.obj X)⟦(1 : ℤ)⟧} (hT : Triangle.mk (p.app X) g h ∈ distTriang C)

include h₂ hF hG hp hT

/-- **`θ` factors through the morphism after `p`.** -/
theorem exists_eq_mor₂_comp : ∃ r : Y ⟶ S.obj (G.obj X), θ.app (G.obj X) = g ≫ r :=
  Triangle.yoneda_exact₂ _ hT (θ.app (G.obj X))
    (NatTrans.app_comp_app_eq_zero_of_anticommute h₂ θ hF hG p hp)

end

section

variable [Mono a] (q : G ⟶ F) (hq : q.app (S.obj X) ≫ a = b ≫ S.map (q.app X))
  {f : Y ⟶ G.obj (S.obj X)} {h : F.obj (S.obj X) ⟶ Y⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f (q.app (S.obj X)) h ∈ distTriang C)

include h₂ hF hG hq hT

/-- **The value of `G` at `θ` factors through the morphism before `q`.** -/
theorem exists_eq_comp_mor₁ : ∃ r : G.obj X ⟶ Y, G.map (θ.app X) = r ≫ f :=
  Triangle.coyoneda_exact₂ _ hT (G.map (θ.app X))
    (NatTrans.app_comp_app_eq_zero_of_anticommute' h₂ θ hF hG q hq)

end

end Pretriangulated

end CategoryTheory
