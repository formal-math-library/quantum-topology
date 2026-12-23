/-
The outer central structures of matched triple composites, on pairs.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.Associativity

/-!
# The outer central structures on pairs

In a composite of central algebras the outer central structures on the two factors combine to a
map from the value at a pair of their images to the tensor product of their images in the
composite. Matched triple composites carry these maps to each other.

* `BraidedDualizability.outerPair`: the map of one composite.
* `BraidedDualizability.isAssociativity_outerPair`: matched triple composites respect it.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability

open Canon Canon.CentralAlgebraComposition

universe w v u v₁ u₁

/-- Moving invertible morphisms to the other side of a square of five morphisms. -/
theorem inv_square {T : Type u₁} [Category.{v₁} T] {o x₁ x₂ y₁ y₂ : T} {l : o ⟶ x₁}
    {li : x₁ ⟶ o} {m : x₁ ⟶ x₂} {mi : x₂ ⟶ x₁} {f : x₂ ⟶ y₂} {l' : o ⟶ y₁} {li' : y₁ ⟶ o}
    {q : y₁ ⟶ y₂} {qi : y₂ ⟶ y₁} (h : l ≫ m ≫ f = l' ≫ q) (hl : li ≫ l = 𝟙 x₁)
    (hm : mi ≫ m = 𝟙 x₂) (hl' : l' ≫ li' = 𝟙 o) (hq : q ≫ qi = 𝟙 y₁) :
    mi ≫ li = f ≫ qi ≫ li' := by
  have h' : f = mi ≫ li ≫ l' ≫ q := by
    rw [← h, reassoc_of% hl, reassoc_of% hm]
  rw [h']
  simp only [Category.assoc, reassoc_of% hq, hl', Category.comp_id]

/-- Tensor products of images after an inverse tensor comparison of images. -/
theorem map_δ_tensor {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u}
    [Category.{v} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal] {x x' u u' y y' : X}
    {f : x ⟶ x'} {d : x' ⟶ u ⊗ y} (m : u ⟶ u') (n : y ⟶ y') {r : x ⟶ u' ⊗ y'}
    (h : f ≫ d ≫ (m ⊗ₘ n) = r) :
    Φ.map f ≫ (Φ.map d ≫ δ Φ u y) ≫ (Φ.map m ⊗ₘ Φ.map n) = Φ.map r ≫ δ Φ u' y' := by
  rw [← h, Category.assoc, δ_natural]
  simp

/-- Splitting off a unit on the right after a morphism out of an image. -/
theorem map_rightUnitor_split {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u}
    [Category.{v} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal] (z : X) {t : T}
    (f : Φ.obj z ⟶ t) :
    Φ.map (ρ_ z).inv ≫ δ Φ z (𝟙_ X) ≫ (f ⊗ₘ η Φ) = f ≫ (ρ_ t).inv := by
  rw [rightUnitor_inv_naturality, Functor.Monoidal.map_rightUnitor_inv, tensorHom_def']
  simp

/-- Splitting off a unit on the left after a morphism out of an image. -/
theorem map_leftUnitor_split {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {T : Type u}
    [Category.{v} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal] (z : X) {t : T}
    (f : Φ.obj z ⟶ t) :
    Φ.map (λ_ z).inv ≫ δ Φ (𝟙_ X) z ≫ (η Φ ⊗ₘ f) = f ≫ (λ_ t).inv := by
  rw [leftUnitor_inv_naturality, Functor.Monoidal.map_leftUnitor_inv, tensorHom_def]
  simp

variable {k : Type w} [CommRing k] {A B E F : Canon.BraidedTensorCat.{w, v, u} k}

/-- The images in a composite of the outer central structures at `a` and `e`, read on the value
at the pair of their images in the factors. -/
noncomputable def outerPair {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E}
    {T : Canon.CentralAlgebra A E} (γ : CentralAlgebraComposition C D T) (a : A.carrier)
    (e : E.carrier) :
    γ.proj.obj (C.leftFunctor.obj a, D.rightFunctor.obj e) ⟶
      T.leftFunctor.obj a ⊗ T.rightFunctor.obj e :=
  (splitPair γ.proj (C.leftFunctor.obj a) (D.rightFunctor.obj e)).hom ≫
    (γ.leftIso.inv.app a ⊗ₘ γ.rightIso.inv.app e)

variable {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E}
  {G : Canon.CentralAlgebra E F}
  {P : Canon.CentralAlgebra A E} {Q : Canon.CentralAlgebra B F} {T : Canon.CentralAlgebra A F}
  {γP : CentralAlgebraComposition C D P} {γT : CentralAlgebraComposition P G T}
  {γQ : CentralAlgebraComposition D G Q} {γT' : CentralAlgebraComposition C Q T}
  {α : ∀ (c : C.carrier) (d : D.carrier) (g : G.carrier),
    γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}

/-- A pair with units in the inner places, as a tensor product of two triples. -/
noncomputable def tripleSplit (a : A.carrier) (x : F.carrier) :
    (C.leftFunctor.obj a, (𝟙_ D.carrier, G.rightFunctor.obj x)) ⟶
      (C.leftFunctor.obj a, (𝟙_ D.carrier, 𝟙_ G.carrier)) ⊗
        (𝟙_ C.carrier, (𝟙_ D.carrier, G.rightFunctor.obj x)) :=
  (ρ_ (C.leftFunctor.obj a)).inv ×ₘ
    ((λ_ (𝟙_ D.carrier)).inv ×ₘ (λ_ (G.rightFunctor.obj x)).inv)

/-- Matched triple composites carry the outer central structures to each other on pairs. -/
theorem isAssociativity_outerPair (hα : IsAssociativity γP γT γQ γT' α) (a : A.carrier)
    (x : F.carrier) :
    γT.proj.map (γP.leftIso.inv.app a ×ₘ 𝟙 (G.rightFunctor.obj x)) ≫ outerPair γT a x =
      (α (C.leftFunctor.obj a) (𝟙_ D.carrier) (G.rightFunctor.obj x)).hom ≫
        γT'.proj.map (𝟙 (C.leftFunctor.obj a) ×ₘ γQ.rightIso.inv.app x) ≫
          outerPair γT' a x := by
  let c := C.leftFunctor.obj a
  let g := G.rightFunctor.obj x
  let z : C.carrier × (D.carrier × G.carrier) := (c, (𝟙_ D.carrier, 𝟙_ G.carrier))
  let y : C.carrier × (D.carrier × G.carrier) := (𝟙_ C.carrier, (𝟙_ D.carrier, g))
  let az := α c (𝟙_ D.carrier) (𝟙_ G.carrier)
  let ay := α (𝟙_ C.carrier) (𝟙_ D.carrier) g
  -- the two halves
  have hL : γT.proj.map (γP.leftIso.inv.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ≫ γT.leftIso.inv.app a =
      az.hom ≫ γT'.proj.map (𝟙 c ×ₘ η γQ.proj) ≫ γT'.leftIso.inv.app a := by
    have hm : γT.proj.map (γP.leftIso.inv.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
        γT.proj.map (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ G.carrier)) = 𝟙 _ :=
      (γT.proj.map_comp _ _).symm.trans ((congrArg γT.proj.map (Prod.ext
        (γP.leftIso.inv_hom_id_app a) (Category.id_comp _))).trans (γT.proj.map_id _))
    have hq : γT'.proj.map (𝟙 c ×ₘ ε γQ.proj) ≫ γT'.proj.map (𝟙 c ×ₘ η γQ.proj) = 𝟙 _ :=
      (γT'.proj.map_comp _ _).symm.trans ((congrArg γT'.proj.map (Prod.ext (Category.id_comp _)
        (Functor.Monoidal.ε_η γQ.proj))).trans (γT'.proj.map_id _))
    have h : γT.leftIso.hom.app a ≫ γT.proj.map (γP.leftIso.hom.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
        az.hom = γT'.leftIso.hom.app a ≫ γT'.proj.map (𝟙 c ×ₘ ε γQ.proj) := hα.leftIso a
    exact inv_square h (γT.leftIso.inv_hom_id_app _) hm (γT'.leftIso.hom_inv_id_app _) hq
  have hR : γT.proj.map (η γP.proj ×ₘ 𝟙 g) ≫ γT.rightIso.inv.app x =
      ay.hom ≫ γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x) ≫
        γT'.rightIso.inv.app x := by
    have hm : γT.proj.map (η γP.proj ×ₘ 𝟙 g) ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 g) = 𝟙 _ :=
      (γT.proj.map_comp _ _).symm.trans ((congrArg γT.proj.map (Prod.ext
        (Functor.Monoidal.η_ε γP.proj) (Category.id_comp _))).trans (γT.proj.map_id _))
    have hq : γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) ≫
        γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x) = 𝟙 _ :=
      (γT'.proj.map_comp _ _).symm.trans ((congrArg γT'.proj.map (Prod.ext (Category.id_comp _)
        (γQ.rightIso.hom_inv_id_app x))).trans (γT'.proj.map_id _))
    have h : γT.rightIso.hom.app x ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 g) ≫ ay.hom =
        γT'.rightIso.hom.app x ≫ γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.hom.app x) :=
      hα.rightIso x
    exact inv_square h (γT.rightIso.inv_hom_id_app _) hm (γT'.rightIso.hom_inv_id_app _) hq
  -- splitting in the first bracketing
  have sL : γT.proj.map (γP.leftIso.inv.app a ×ₘ 𝟙 g) ≫
      (splitPair γT.proj (P.leftFunctor.obj a) g).hom =
      (tripleProj γP γT).map (tripleSplit a x) ≫ δ (tripleProj γP γT) z y ≫
        (γT.proj.map (γP.leftIso.inv.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ⊗ₘ
          γT.proj.map (η γP.proj ×ₘ 𝟙 g)) := by
    refine Eq.trans ?_ (congrArg (fun t => (tripleProj γP γT).map (tripleSplit a x) ≫ t ≫
      (γT.proj.map (γP.leftIso.inv.app a ×ₘ 𝟙 (𝟙_ G.carrier)) ⊗ₘ
        γT.proj.map (η γP.proj ×ₘ 𝟙 g))) (tripleProj_δ γP γT z y).symm)
    refine Eq.trans ?_ (map_δ_tensor γT.proj (γP.leftIso.inv.app a ×ₘ 𝟙 (𝟙_ G.carrier))
      (η γP.proj ×ₘ 𝟙 g) rfl).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (γT.proj.map_comp _ _).symm.trans (congrArg γT.proj.map (Prod.ext ?_ ?_))
    · change γP.leftIso.inv.app a ≫ (ρ_ _).inv =
        γP.proj.map ((ρ_ c).inv ×ₘ (λ_ (𝟙_ D.carrier)).inv) ≫
          δ γP.proj (c, 𝟙_ D.carrier) (𝟙_ C.carrier, 𝟙_ D.carrier) ≫
            (γP.leftIso.inv.app a ⊗ₘ η γP.proj)
      rw [unitors_inv_equal]
      exact (map_rightUnitor_split γP.proj (c, 𝟙_ D.carrier) (γP.leftIso.inv.app a)).symm
    · change 𝟙 g ≫ (λ_ g).inv = (λ_ g).inv ≫ 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 g)
      simp
  -- splitting in the second bracketing
  have sR : (pairBox (C := C) γQ ⋙ γT'.proj).map (tripleSplit a x) ≫
      δ (pairBox (C := C) γQ ⋙ γT'.proj) z y ≫
        (γT'.proj.map (𝟙 c ×ₘ η γQ.proj) ⊗ₘ
          γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x)) =
      γT'.proj.map (𝟙 c ×ₘ γQ.rightIso.inv.app x) ≫
        (splitPair γT'.proj c (Q.rightFunctor.obj x)).hom := by
    refine (congrArg (fun t => (pairBox (C := C) γQ ⋙ γT'.proj).map (tripleSplit a x) ≫ t ≫
      (γT'.proj.map (𝟙 c ×ₘ η γQ.proj) ⊗ₘ
        γT'.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x)))
          (Functor.OplaxMonoidal.comp_δ (pairBox (C := C) γQ) γT'.proj z y)).trans ?_
    refine (map_δ_tensor γT'.proj (f := (pairBox (C := C) γQ).map (tripleSplit a x))
      (𝟙 c ×ₘ η γQ.proj) (𝟙 (𝟙_ C.carrier) ×ₘ γQ.rightIso.inv.app x) rfl).trans ?_
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    refine Eq.trans (congrArg γT'.proj.map (Prod.ext ?_ ?_)) (γT'.proj.map_comp _ _)
    · change (ρ_ c).inv ≫ 𝟙 _ ≫ (𝟙 c ⊗ₘ 𝟙 _) = 𝟙 c ≫ (ρ_ c).inv
      simp
    · change γQ.proj.map ((λ_ (𝟙_ D.carrier)).inv ×ₘ (λ_ g).inv) ≫
          δ γQ.proj (𝟙_ D.carrier, 𝟙_ G.carrier) (𝟙_ D.carrier, g) ≫
            (η γQ.proj ⊗ₘ γQ.rightIso.inv.app x) =
        γQ.rightIso.inv.app x ≫ (λ_ _).inv
      exact map_leftUnitor_split γQ.proj (𝟙_ D.carrier, g) (γQ.rightIso.inv.app x)
  -- the matching respects the splitting
  have := assocIso_isMonoidal hα
  let β := (assocIso hα).inv
  have hβδ : β.app (z ⊗ y) ≫ δ (pairBox (C := C) γQ ⋙ γT'.proj) z y =
      δ (tripleProj γP γT) z y ≫ (β.app z ⊗ₘ β.app y) := by
    refine (cancel_epi (μ (tripleProj γP γT) z y)).1 ?_
    refine Eq.trans ?_ (Functor.Monoidal.μ_δ_assoc _ _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (NatTrans.IsMonoidal.tensor (τ := β) z y)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Functor.Monoidal.μ_δ _ _ _)).trans
      (Category.comp_id _))
  have hn : (tripleProj γP γT).map (tripleSplit a x) ≫ β.app (z ⊗ y) =
      β.app (c, (𝟙_ D.carrier, g)) ≫ (pairBox (C := C) γQ ⋙ γT'.proj).map (tripleSplit a x) :=
    β.naturality (tripleSplit a x)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sL).trans ?_)
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((tensorHom_comp_tensorHom _ _ _ _).trans
      ((congr_arg₂ (· ⊗ₘ ·) hL hR).trans (tensorHom_comp_tensorHom _ _ _ _).symm)))))).trans ?_
  refine (congrArg (_ ≫ ·) ((reassoc_of% hβδ) _)).symm.trans ?_
  refine ((reassoc_of% hn) _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) sR)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _).symm

end BraidedDualizability
