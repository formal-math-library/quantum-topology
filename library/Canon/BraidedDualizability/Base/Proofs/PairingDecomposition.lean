import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.Other.Proofs.Lemmas.Category.Braided.ProdBraided

/-!
# Pairs of functors of two variables, slot by slot

Let `T : X × Y ⥤ V` and `T' : X' × Y' ⥤ V'` be monoidal functors into braided categories, each
monoidally the tensor product of its restrictions, and `P : V × V' ⥤ W` a braided functor. Monoidal
functors `F` on a category of pairs of `X × X'` and `G` on one of `Y × Y'` which agree with the
pairs of restrictions give, by their tensor product, the pair of `T` and `T'`, monoidally.

* `BraidedDualizability.pairIso`: the comparison.
* `BraidedDualizability.pairIso_naturality`, `BraidedDualizability.pairIso_tensor`,
  `BraidedDualizability.pairIso_unit`: it is natural and monoidal.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

namespace BraidedDualizability

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

attribute [local instance] Canon.prodBraidedCategory

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [BraidedCategory V]
  {V' : Type u₂} [Category.{v₂} V'] [MonoidalCategory V'] [BraidedCategory V']
  {W : Type u₃} [Category.{v₃} W] [MonoidalCategory W] [BraidedCategory W]
  {X : Type u₄} [Category.{v₄} X] [MonoidalCategory X]
  {Y : Type u₅} [Category.{v₅} Y] [MonoidalCategory Y]
  {X' : Type u₆} [Category.{v₆} X'] [MonoidalCategory X']
  {Y' : Type u₇} [Category.{v₇} Y'] [MonoidalCategory Y']
  {XX : Type u₈} [Category.{v₈} XX] [MonoidalCategory XX]
  {YY : Type u₉} [Category.{v₉} YY] [MonoidalCategory YY]
  [(Prod.sectL X (𝟙_ Y)).Monoidal] [(Prod.sectR (𝟙_ X) Y).Monoidal]
  [(Prod.sectL X' (𝟙_ Y')).Monoidal] [(Prod.sectR (𝟙_ X') Y').Monoidal]
  {T : X × Y ⥤ V} [T.Monoidal] {T' : X' × Y' ⥤ V'} [T'.Monoidal]
  {P : V × V' ⥤ W} [P.Braided]
  {PX : X × X' ⥤ XX} [PX.Monoidal] {PY : Y × Y' ⥤ YY} [PY.Monoidal]
  {F : XX ⥤ W} [F.Monoidal] {G : YY ⥤ W} [G.Monoidal]
  (θ : PX ⋙ F ≅ (Prod.sectL X (𝟙_ Y) ⋙ T).prod (Prod.sectL X' (𝟙_ Y') ⋙ T') ⋙ P)
  (θ' : PY ⋙ G ≅ (Prod.sectR (𝟙_ X) Y ⋙ T).prod (Prod.sectR (𝟙_ X') Y' ⋙ T') ⋙ P)

/-- The pair of `T` and `T'` at two pairs is the tensor product of the values at the two slots. -/
noncomputable def pairIso (p : X × Y) (p' : X' × Y') :
    F.obj (PX.obj (p.1, p'.1)) ⊗ G.obj (PY.obj (p.2, p'.2)) ≅ P.obj (T.obj p, T'.obj p') :=
  tensorIso (θ.app (p.1, p'.1)) (θ'.app (p.2, p'.2)) ≪≫
    Functor.Monoidal.μIso P _ _ ≪≫
      P.mapIso (Iso.prod ((PrTensorLemmas.prodSectIso T).app p)
        ((PrTensorLemmas.prodSectIso T').app p'))

omit [MonoidalCategory XX] [MonoidalCategory YY] [(Prod.sectL X (𝟙_ Y)).Monoidal]
  [(Prod.sectR (𝟙_ X) Y).Monoidal] [(Prod.sectL X' (𝟙_ Y')).Monoidal]
  [(Prod.sectR (𝟙_ X') Y').Monoidal] [PX.Monoidal] [PY.Monoidal] [F.Monoidal] [G.Monoidal] in
/-- The comparison is natural in both pairs. -/
theorem pairIso_naturality {p q : X × Y} {p' q' : X' × Y'} (f : p ⟶ q) (f' : p' ⟶ q') :
    (F.map (PX.map (Prod.mkHom f.1 f'.1)) ⊗ₘ G.map (PY.map (Prod.mkHom f.2 f'.2))) ≫
        (pairIso θ θ' q q').hom =
      (pairIso θ θ' p p').hom ≫ P.map (Prod.mkHom (T.map f) (T'.map f')) := by
  have h1 := θ.hom.naturality (Prod.mkHom f.1 f'.1)
  have h2 := θ'.hom.naturality (Prod.mkHom f.2 f'.2)
  simp only [Functor.comp_map] at h1 h2
  simp only [pairIso, Iso.trans_hom, tensorIso_hom, Category.assoc, Functor.mapIso_hom]
  erw [tensorHom_comp_tensorHom_assoc, h1, h2, ← tensorHom_comp_tensorHom_assoc]
  congr 1
  erw [μ_natural_assoc, ← P.map_comp, ← P.map_comp]
  congr 2
  exact Prod.ext ((PrTensorLemmas.prodSectIso T).hom.naturality f)
    ((PrTensorLemmas.prodSectIso T').hom.naturality f')

variable [NatTrans.IsMonoidal θ.hom] [NatTrans.IsMonoidal θ'.hom]
  [NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso T).hom]
  [NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso T').hom]

/-- The comparison is compatible with the tensor products. -/
theorem pairIso_tensor (p q : X × Y) (p' q' : X' × Y') :
    tensorμ (F.obj (PX.obj (p.1, p'.1))) (G.obj (PY.obj (p.2, p'.2)))
          (F.obj (PX.obj (q.1, q'.1))) (G.obj (PY.obj (q.2, q'.2))) ≫
        ((μ F _ _ ≫ F.map (μ PX (p.1, p'.1) (q.1, q'.1))) ⊗ₘ
          (μ G _ _ ≫ G.map (μ PY (p.2, p'.2) (q.2, q'.2)))) ≫
        (pairIso θ θ' (p ⊗ q) (p' ⊗ q')).hom =
      ((pairIso θ θ' p p').hom ⊗ₘ (pairIso θ θ' q q').hom) ≫ μ P _ _ ≫
        P.map (Prod.mkHom (μ T p q) (μ T' p' q')) := by
  have h1 := NatTrans.IsMonoidal.tensor (τ := θ.hom) (p.1, p'.1) (q.1, q'.1)
  have h2 := NatTrans.IsMonoidal.tensor (τ := θ'.hom) (p.2, p'.2) (q.2, q'.2)
  have h3 := NatTrans.IsMonoidal.tensor (τ := (PrTensorLemmas.prodSectIso T).hom) p q
  have h4 := NatTrans.IsMonoidal.tensor (τ := (PrTensorLemmas.prodSectIso T').hom) p' q'
  simp only [Functor.LaxMonoidal.comp_μ] at h1 h2 h3 h4
  simp only [pairIso, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom]
  erw [tensorHom_comp_tensorHom_assoc, h1, h2, ← tensorHom_comp_tensorHom_assoc,
    ← tensorμ_natural_assoc, ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
  erw [tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc (F := P)]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  congr 1
  erw [μ_natural_assoc, ← P.map_comp, ← P.map_comp, ← P.map_comp]
  congr 3
  exact Prod.ext ((Category.assoc _ _ _).symm.trans h3) ((Category.assoc _ _ _).symm.trans h4)

/-- The comparison is compatible with the unit objects. -/
theorem pairIso_unit :
    (λ_ (𝟙_ W)).inv ≫ ((ε F ≫ F.map (ε PX)) ⊗ₘ (ε G ≫ G.map (ε PY))) ≫
        (pairIso θ θ' (𝟙_ (X × Y)) (𝟙_ (X' × Y'))).hom =
      ε P ≫ P.map (Prod.mkHom (ε T) (ε T')) := by
  have h1 := NatTrans.IsMonoidal.unit (τ := θ.hom)
  have h2 := NatTrans.IsMonoidal.unit (τ := θ'.hom)
  have h3 := NatTrans.IsMonoidal.unit (τ := (PrTensorLemmas.prodSectIso T).hom)
  have h4 := NatTrans.IsMonoidal.unit (τ := (PrTensorLemmas.prodSectIso T').hom)
  simp only [Functor.LaxMonoidal.comp_ε] at h1 h2 h3 h4
  simp only [pairIso, Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom]
  erw [tensorHom_comp_tensorHom_assoc, h1, h2, ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
  have hu : ((λ_ (𝟙_ W)).inv ≫ (ε P ⊗ₘ ε P)) ≫ μ P (𝟙_ (V × V')) (𝟙_ (V × V')) =
      ε P ≫ P.map (λ_ (𝟙_ (V × V'))).inv := by
    rw [tensorHom_def', Category.assoc, Category.assoc, ← leftUnitor_inv_naturality_assoc,
      left_unitality_inv]
  rw [← Category.assoc, ← Category.assoc, hu, Category.assoc]
  erw [← P.map_comp, ← P.map_comp]
  congr 2
  exact Prod.ext ((Category.assoc _ _ _).symm.trans h3) ((Category.assoc _ _ _).symm.trans h4)

end BraidedDualizability
