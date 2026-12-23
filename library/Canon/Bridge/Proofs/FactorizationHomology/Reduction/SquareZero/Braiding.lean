/-
The braiding and the twist of a square-zero extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Tensor
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.TensorCat.Ribbon

/-!
# A square-zero extension by a braided module category is braided

The braiding of an object of `A` past a marked one is the identity and the other one is the
counterclockwise monodromy `E⁻¹`; a balancing of the module category is a twist of the extension.

* `SquareZero.braided E`, `SquareZero.twist θ φ`, `SquareZero.isTwist_twist`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, v, u} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
  (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)

/-- The part in `M` of the braiding of `(a, x)` and `(b, y)`. -/
def braidingSnd (x y : M.carrier) (a b : A.carrier) :
    (x ⊙ᵣ b ⊞ y ⊙ᵣ a) ≅ (y ⊙ᵣ a ⊞ x ⊙ᵣ b) where
  hom := biprod.desc ((E.aut x b).inv ≫ biprod.inr) biprod.inl
  inv := biprod.desc biprod.inr ((E.aut x b).hom ≫ biprod.inl)
  hom_inv_id := biprod.hom_ext' _ _ (by simp) (by simp)
  inv_hom_id := biprod.hom_ext' _ _ (by simp) (by simp)

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem inl_braidingSnd (x y : M.carrier) (a b : A.carrier) :
    biprod.inl ≫ (braidingSnd E x y a b).hom = (E.aut x b).inv ≫ biprod.inr := by
  simp [braidingSnd]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem inr_braidingSnd (x y : M.carrier) (a b : A.carrier) :
    biprod.inr ≫ (braidingSnd E x y a b).hom = biprod.inl := by
  simp [braidingSnd]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem inl_braidingSnd_action (x y : M.carrier) (a b c : A.carrier) :
    (biprod.inl : x ⊙ᵣ b ⟶ x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊵ᵣ c ≫ (braidingSnd E x y a b).hom ⊵ᵣ c =
      (E.aut x b).inv ⊵ᵣ c ≫ biprod.inr ⊵ᵣ c := by
  rw [← comp_actionHomLeft, inl_braidingSnd, comp_actionHomLeft]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
@[reassoc (attr := simp)]
theorem inr_braidingSnd_action (x y : M.carrier) (a b c : A.carrier) :
    (biprod.inr : y ⊙ᵣ a ⟶ x ⊙ᵣ b ⊞ y ⊙ᵣ a) ⊵ᵣ c ≫ (braidingSnd E x y a b).hom ⊵ᵣ c =
      biprod.inl ⊵ᵣ c := by
  rw [← comp_actionHomLeft, inr_braidingSnd]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
/-- The inverse monodromy is natural. -/
@[reassoc]
theorem aut_inv_naturality {x x' : M.carrier} {b b' : A.carrier} (f : x ⟶ x') (g : b ⟶ b') :
    (f ⊙ᵣₘ g) ≫ (E.aut x' b').inv = (E.aut x b).inv ≫ (f ⊙ᵣₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, E.aut_naturality, Iso.inv_hom_id_assoc]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
/-- The inverse monodromy is natural in the object acted on. -/
@[reassoc]
theorem actionHomLeft_aut_inv {x x' : M.carrier} (f : x ⟶ x') (b : A.carrier) :
    f ⊵ᵣ b ≫ (E.aut x' b).inv = (E.aut x b).inv ≫ f ⊵ᵣ b := by
  simpa using aut_inv_naturality E f (𝟙 b)

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
/-- The inverse monodromy is natural in the object acting. -/
@[reassoc]
theorem actionHomRight_aut_inv (x : M.carrier) {b b' : A.carrier} (g : b ⟶ b') :
    x ⊴ᵣ g ≫ (E.aut x b').inv = (E.aut x b).inv ≫ x ⊴ᵣ g := by
  simpa using aut_inv_naturality E (𝟙 x) g

/-- The braided structure. -/
@[implicit_reducible]
def braided : BraidedCategory (SquareZero A M) where
  braiding X Y := isoMk (β_ X.fst Y.fst) (braidingSnd E X.snd Y.snd X.fst Y.fst)
  braiding_naturality_right X {Y Z} f := hom_ext (BraidedCategory.braiding_naturality_right _ _)
    (biprod.hom_ext' _ _
      (by simp [-action_actionHomRight, actionHomRight_aut_inv_assoc])
      (by simp))
  braiding_naturality_left f Z := hom_ext (BraidedCategory.braiding_naturality_left _ _)
    (biprod.hom_ext' _ _ (by simp [actionHomLeft_aut_inv_assoc])
      (by simp))
  hexagon_forward X Y Z := hom_ext (BraidedCategory.hexagon_forward _ _ _)
    (tripleHom_ext (by simp [reassoc_of% hexagon_forward_first E])
      (by simp [assocMid_hom]) (by simp [reassoc_of% hexagon_forward_last]))
  hexagon_reverse X Y Z := hom_ext (BraidedCategory.hexagon_reverse _ _ _)
    (biprod.hom_ext' _ _
      (by simp [actionHomLeft_aut_inv_assoc, reassoc_of% hexagon_reverse_first E])
      (actHom_ext (by simp [actionHomLeft_aut_inv_assoc, reassoc_of% hexagon_reverse_second E])
        (by simp [assocMid_inv, assocLast_inv])))

variable (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier)

/-- The twist: `θ` on `A` and the inverse of the clockwise turn `φ` on `M`. -/
def twist : 𝟭 (SquareZero A M) ≅ 𝟭 (SquareZero A M) :=
  NatIso.ofComponents (fun X => isoMk (θ.app X.fst) (φ.symm.app X.snd))
    fun f => hom_ext (θ.hom.naturality f.fst) (φ.inv.naturality f.snd)

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M] in
/-- The inverse of a balancing at an action. -/
theorem balancing_inv_app {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
    (hφ : E.IsBalancedBy θ φ) (x : M.carrier) (b : A.carrier) :
    φ.inv.app (x ⊙ᵣ b) = (E.aut x b).inv ≫ (φ.inv.app x ⊙ᵣₘ θ.hom.app b) := by
  rw [← cancel_epi (φ.hom.app (x ⊙ᵣ b)), Iso.hom_inv_id_app, hφ.2]
  simp [← actionHom_comp]

/-- A balancing gives a twist of the extension. -/
theorem isTwist_twist (hθ : TensorCat.IsTwist θ) (hφ : E.IsBalancedBy θ φ) :
    letI := braided E
    TensorCat.IsTwist (twist θ φ) := by
  intro X Y
  refine hom_ext (hθ X.fst Y.fst) ?_
  change φ.inv.app (X.snd ⊙ᵣ Y.fst ⊞ Y.snd ⊙ᵣ X.fst) =
    (braidingSnd E X.snd Y.snd X.fst Y.fst).hom ≫ (braidingSnd E Y.snd X.snd Y.fst X.fst).hom ≫
      biprod.map (φ.inv.app X.snd ⊙ᵣₘ θ.hom.app Y.fst) (φ.inv.app Y.snd ⊙ᵣₘ θ.hom.app X.fst)
  refine biprod.hom_ext' _ _ ?_ ?_
  · refine (φ.inv.naturality biprod.inl).trans ?_
    rw [balancing_inv_app E hφ]
    simp
  · refine (φ.inv.naturality biprod.inr).trans ?_
    rw [balancing_inv_app E hφ]
    simp

end FactorizationHomology.Bridge.SquareZero
