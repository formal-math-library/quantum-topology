/-
Monoidal structures on cocontinuous functors, from a dense functor.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.ActionExtension
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# Monoidal structures on cocontinuous functors

* `BraidedDualizability.TensDual.IsCocontDense.exists_monoidal`: a cocontinuous functor of tensor
  categories is monoidal if it is so on a dense functor.
-/

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace BraidedDualizability.TensDual

variable {k : Type u} [Field k] {W : Type w} [Category.{v} W]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] {U : W ⥤ P}

variable [MonoidalCategory W] [MonoidalCategory P] [MonoidalCategory Q] [U.Monoidal]

/-- A cocontinuous functor of tensor categories that is monoidal on a dense functor is monoidal. -/
theorem IsCocontDense.exists_monoidal (hU : IsCocontDense k U) (hP : IsPrTensor k P)
    (hQ : IsPrTensor k Q) {F : P ⥤ Q} (hF : IsCocontinuousLinear k F) {G : W ⥤ Q} [G.Monoidal]
    (i : U ⋙ F ≅ G) : ∃ _ : F.Monoidal, NatTrans.IsMonoidal i.hom := by
  have := hQ.locallyPresentable
  let _ : (CategoryTheory.Prod.fst W W).Monoidal := TensorCat.prodFstMonoidal
  let T := CategoryTheory.Prod.fst W W ⋙ U
  let T' := CategoryTheory.Prod.fst W W ⋙ G
  let i' : T ⋙ F ≅ T' := Functor.isoWhiskerLeft (CategoryTheory.Prod.fst W W) i
  let s (w : W) : W × W := (w, w)
  obtain ⟨hL, hR⟩ := hP.isCocontinuousBilinear_curriedTensor
  obtain ⟨hL', hR'⟩ := hQ.isCocontinuousBilinear_curriedTensor
  obtain ⟨φ, hφ⟩ := hU.exists_natIso₂ hU (isCocontinuousBilinear_thenTensor k hQ hF)
    (isCocontinuousBilinear_tensorThen k hP hF) (fun w w' => pureTensorIso T T' i' (s w) (s w'))
    (fun f w' => pureTensorIso_natural_left T T' i' (Prod.mkHom f f) (s w'))
    (fun w _ _ g => pureTensorIso_natural_right T T' i' (s w) (Prod.mkHom g g))
  let m (x y : P) : F.obj x ⊗ F.obj y ⟶ F.obj (x ⊗ y) := (φ.hom.app x).app y
  have hl {x x' : P} (f : x ⟶ x') (y : P) : F.map f ▷ F.obj y ≫ m x' y = m x y ≫ F.map (f ▷ y) :=
    congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr (x : P) {y y' : P} (g : y ⟶ y') : F.obj x ◁ F.map g ≫ m x y' = m x y ≫ F.map (x ◁ g) :=
    (φ.hom.app x).naturality g
  have hm (p q : W × W) : m (T.obj p) (T.obj q) = (pureTensorIso T T' i' p q).hom := hφ _ _
  let a (x y z : P) := m x y ▷ F.obj z ≫ m (x ⊗ y) z ≫ F.map (α_ x y z).hom
  let b (x y z : P) := (α_ (F.obj x) (F.obj y) (F.obj z)).hom ≫ F.obj x ◁ m y z ≫ m x (y ⊗ z)
  have h₃ (w w' : W) (z : P) : a (U.obj w) (U.obj w') z = b (U.obj w) (U.obj w') z :=
    hU.app_eq (F := F ⋙ tensorLeft _) (G := tensorLeft _ ⋙ tensorLeft _ ⋙ F) (hF.comp k (hL' _))
      ((hL _).comp k ((hL _).comp k hF)) _ _ (fun h => assoc_left_natural₃ hr _ _ h)
      (fun h => assoc_right_natural₃ hr _ _ h)
      (fun r => associativity_of_pureTensorIso T T' i' m hm hl hr (s w) (s w') (s r)) z
  have h₂ (w : W) (y z : P) : a (U.obj w) y z = b (U.obj w) y z :=
    hU.app_eq (F := F ⋙ tensorLeft _ ⋙ tensorRight _) (G := tensorRight _ ⋙ tensorLeft _ ⋙ F)
      (hF.comp k ((hL' _).comp k (hR' _))) ((hR _).comp k ((hL _).comp k hF))
      (fun y => a (U.obj w) y z) (fun y => b (U.obj w) y z)
      (fun g => assoc_left_natural₂ hl hr _ g _) (fun g => assoc_right_natural₂ hl hr _ g _)
      (fun w' => h₃ w w' z) y
  have h₁ (x y z : P) : a x y z = b x y z :=
    hU.app_eq (F := F ⋙ tensorRight _ ⋙ tensorRight _) (G := tensorRight _ ⋙ F)
      (hF.comp k ((hR' _).comp k (hR' _))) ((hR _).comp k hF)
      (fun x => a x y z) (fun x => b x y z)
      (fun f => assoc_left_natural₁ hl f _ _) (fun f => assoc_right_natural₁ hl f _ _)
      (fun w => h₂ w y z) x
  let u := pureUnitIso T T' i'
  let _ : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := u
      μIso := fun x y => (φ.app x).app y
      μIso_hom_natural_left := hl
      μIso_hom_natural_right := fun x g => hr x g
      associativity := h₁
      left_unitality := hU.app_eq (F := F ⋙ tensorLeft (𝟙_ Q)) (G := F) (hF.comp k (hL' _)) hF
        (fun x => (λ_ (F.obj x)).hom) (fun x => u.hom ▷ F.obj x ≫ m (𝟙_ P) x ≫ F.map (λ_ x).hom)
        (fun f => leftUnitor_naturality (F.map f))
        (fun {x y} f => by
          change 𝟙_ Q ◁ F.map f ≫ u.hom ▷ F.obj y ≫ m (𝟙_ P) y ≫ F.map (λ_ y).hom =
            (u.hom ▷ F.obj x ≫ m (𝟙_ P) x ≫ F.map (λ_ x).hom) ≫ F.map f
          rw [whisker_exchange_assoc, reassoc_of% (hr (𝟙_ P) f), ← F.map_comp,
            leftUnitor_naturality, F.map_comp]
          simp only [Category.assoc])
        (fun w => left_unitality_of_pureTensorIso T T' i' m hm hl (s w))
      right_unitality := hU.app_eq (F := F ⋙ tensorRight (𝟙_ Q)) (G := F) (hF.comp k (hR' _)) hF
        (fun x => (ρ_ (F.obj x)).hom) (fun x => F.obj x ◁ u.hom ≫ m x (𝟙_ P) ≫ F.map (ρ_ x).hom)
        (fun f => rightUnitor_naturality (F.map f))
        (fun {x y} f => by
          change F.map f ▷ 𝟙_ Q ≫ F.obj y ◁ u.hom ≫ m y (𝟙_ P) ≫ F.map (ρ_ y).hom =
            (F.obj x ◁ u.hom ≫ m x (𝟙_ P) ≫ F.map (ρ_ x).hom) ≫ F.map f
          rw [← whisker_exchange_assoc, reassoc_of% (hl f (𝟙_ P)), ← F.map_comp,
            rightUnitor_naturality, F.map_comp]
          simp only [Category.assoc])
        (fun w => right_unitality_of_pureTensorIso T T' i' m hm hr (s w)) }
  refine ⟨inferInstance, ?_, fun w w' => ?_⟩
  · have h : u.hom = (ε G ≫ G.map (𝟙 _)) ≫ i.inv.app (𝟙_ W) ≫ F.map (U.map (𝟙 _) ≫ η U) := rfl
    change (u.hom ≫ F.map (ε U)) ≫ i.hom.app (𝟙_ W) = ε G
    rw [h]
    simp
  · have h : m (U.obj w) (U.obj w') = (i.hom.app w ⊗ₘ i.hom.app w') ≫ (μ G w w' ≫ G.map (𝟙 _)) ≫
        i.inv.app (w ⊗ w') ≫ F.map (U.map (𝟙 _) ≫ δ U w w') := hφ w w'
    change (m (U.obj w) (U.obj w') ≫ F.map (μ U w w')) ≫ i.hom.app (w ⊗ w') = _
    rw [h]
    simp

end BraidedDualizability.TensDual
