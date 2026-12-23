/-
Monoidal functors of four variables, glued from extensions of their two slots.
-/
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.Central

/-!
# Gluing the slots of a functor of pairs of pairs

* `ProductExtension.exchange`: the strictly monoidal exchange
  `(X × X') × (Y × Y') ⥤ (X × Y) × (X' × Y')`.
* `ProductExtension.isProdBraided_exchange`: through it, two functors of two variables that
  are braided for the componentwise braidings give one.
* `ProductExtension.glueIso`: a monoidal functor `Ψ : S × R ⥤ W` whose restrictions extend
  along `S ⥤ S'` and `R ⥤ R'` is the tensor product of the extensions
  (`glueIso_tensor`, `glueIso_unit`).
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

namespace BraidedDualizability.ProductExtension

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

section Exchange

variable (X : Type u₁) [Category.{v₁} X] [MonoidalCategory X]
  (X' : Type u₂) [Category.{v₂} X'] [MonoidalCategory X']
  (Y : Type u₃) [Category.{v₃} Y] [MonoidalCategory Y]
  (Y' : Type u₄) [Category.{v₄} Y'] [MonoidalCategory Y']

/-- The exchange of the two middle variables. -/
def exchange : (X × X') × (Y × Y') ⥤ (X × Y) × (X' × Y') where
  obj q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  map f := Prod.mkHom (Prod.mkHom f.1.1 f.2.1) (Prod.mkHom f.1.2 f.2.2)

/-- The exchange of variables is strictly monoidal. -/
@[instance_reducible]
def exchangeMonoidal : (exchange X X' Y Y').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun _ _ _ => by ext <;> simp [exchange]
      left_unitality := fun _ => by ext <;> simp [exchange]
      right_unitality := fun _ => by ext <;> simp [exchange] }

end Exchange

/-- The componentwise braiding of a product of two braided categories. -/
@[instance_reducible]
def pairBraiding {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] :
    BraidedCategory (C × D) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

section ExchangeBraided

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] [BraidedCategory X]
  {X' : Type u₂} [Category.{v₂} X'] [MonoidalCategory X'] [BraidedCategory X']
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalCategory Y] [BraidedCategory Y]
  {Y' : Type u₄} [Category.{v₄} Y'] [MonoidalCategory Y'] [BraidedCategory Y']
  {V : Type u₅} [Category.{v₅} V] [MonoidalCategory V] [BraidedCategory V]
  {V' : Type u₆} [Category.{v₆} V'] [MonoidalCategory V'] [BraidedCategory V']
  {W : Type u₇} [Category.{v₇} W] [MonoidalCategory W] [BraidedCategory W]
  (T : X × Y ⥤ V) [T.Monoidal] (T' : X' × Y' ⥤ V') [T'.Monoidal] (P : V × V' ⥤ W) [P.Monoidal]

attribute [local instance] exchangeMonoidal pairBraiding

omit [BraidedCategory X] [BraidedCategory X'] [BraidedCategory Y] [BraidedCategory Y']
  [BraidedCategory V] [BraidedCategory V'] [BraidedCategory W] in
/-- The tensorator of the exchanged pair of two functors, followed by a third. -/
theorem μ_exchange_comp (p q : (X × X') × (Y × Y')) :
    μ (exchange X X' Y Y' ⋙ T.prod T' ⋙ P) p q =
      μ P (T.obj (p.1.1, p.2.1), T'.obj (p.1.2, p.2.2))
          (T.obj (q.1.1, q.2.1), T'.obj (q.1.2, q.2.2)) ≫
        P.map (Prod.mkHom (μ T (p.1.1, p.2.1) (q.1.1, q.2.1))
          (μ T' (p.1.2, p.2.2) (q.1.2, q.2.2))) :=
  (congrArg (μ (T.prod T' ⋙ P) ((exchange X X' Y Y').obj p) ((exchange X X' Y Y').obj q) ≫ ·)
    ((T.prod T' ⋙ P).map_id _)).trans (Category.comp_id _)

omit [BraidedCategory X] [BraidedCategory X'] [BraidedCategory Y] [BraidedCategory Y']
  [BraidedCategory V] [BraidedCategory V'] [BraidedCategory W] in
/-- The unit map of the exchanged pair of two functors, followed by a third. -/
theorem ε_exchange_comp :
    ε (exchange X X' Y Y' ⋙ T.prod T' ⋙ P) = ε P ≫ P.map (Prod.mkHom (ε T) (ε T')) :=
  (congrArg (ε (T.prod T' ⋙ P) ≫ ·) ((T.prod T' ⋙ P).map_id _)).trans (Category.comp_id _)

/-- Two functors that are braided for the componentwise braidings, paired by a third, give one
after exchanging the middle variables. -/
theorem isProdBraided_exchange (hT : TensorCat.IsProdBraided T)
    (hT' : TensorCat.IsProdBraided T') (hP : TensorCat.IsProdBraided P) :
    TensorCat.IsProdBraided (exchange X X' Y Y' ⋙ T.prod T' ⋙ P) := by
  intro a a' b b'
  rw [μ_exchange_comp, μ_exchange_comp]
  change (μ P _ _ ≫ P.map (Prod.mkHom (μ T (a.1, b.1) (a'.1, b'.1))
      (μ T' (a.2, b.2) (a'.2, b'.2)))) ≫
      P.map (Prod.mkHom (T.map (Prod.mkHom (β_ a.1 a'.1).hom (β_ b.1 b'.1).hom))
        (T'.map (Prod.mkHom (β_ a.2 a'.2).hom (β_ b.2 b'.2).hom))) =
    (β_ (P.obj (T.obj (a.1, b.1), T'.obj (a.2, b.2)))
        (P.obj (T.obj (a'.1, b'.1), T'.obj (a'.2, b'.2)))).hom ≫
      μ P _ _ ≫ P.map (Prod.mkHom (μ T (a'.1, b'.1) (a.1, b.1)) (μ T' (a'.2, b'.2) (a.2, b.2)))
  rw [← reassoc_of% (hP (T.obj (a.1, b.1)) (T.obj (a'.1, b'.1)) (T'.obj (a.2, b.2))
    (T'.obj (a'.2, b'.2))), Category.assoc, ← P.map_comp, ← P.map_comp]
  congr 2
  exact Prod.ext (hT a.1 a'.1 b.1 b'.1) (hT' a.2 a'.2 b.2 b'.2)

end ExchangeBraided

section Glue

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] [BraidedCategory S]
  {R : Type u₂} [Category.{v₂} R] [MonoidalCategory R] [BraidedCategory R]
  {S' : Type u₃} [Category.{v₃} S'] [MonoidalCategory S']
  {R' : Type u₄} [Category.{v₄} R'] [MonoidalCategory R']
  {W : Type u₅} [Category.{v₅} W] [MonoidalCategory W] [BraidedCategory W]
  {Ψ : S × R ⥤ W} [Ψ.Monoidal] {I : S ⥤ S'} [I.Monoidal] {J : R ⥤ R'} [J.Monoidal]
  {L : S' ⥤ W} [L.Monoidal] {M : R' ⥤ W} [M.Monoidal]
  (a : I ⋙ L ≅ Prod.sectL S (𝟙_ R) ⋙ Ψ) (b : J ⋙ M ≅ Prod.sectR (𝟙_ S) R ⋙ Ψ)

/-- A functor of two variables is the tensor product of the extensions of its restrictions. -/
noncomputable def glueIso : Ψ ≅ I.prod J ⋙ (L.prod M ⋙ tensor W) :=
  NatIso.ofComponents
    (fun p => (PrTensorLemmas.prodSectIso Ψ).symm.app p ≪≫
      tensorIso (a.symm.app p.1) (b.symm.app p.2))
    (fun {p q} f => by
      change Ψ.map f ≫ (PrTensorLemmas.prodSectIso Ψ).inv.app q ≫
          (a.inv.app q.1 ⊗ₘ b.inv.app q.2) =
        ((PrTensorLemmas.prodSectIso Ψ).inv.app p ≫ (a.inv.app p.1 ⊗ₘ b.inv.app p.2)) ≫
          (L.map (I.map f.1) ⊗ₘ M.map (J.map f.2))
      rw [(PrTensorLemmas.prodSectIso Ψ).inv.naturality_assoc, Category.assoc]
      congr 1
      change ((Prod.sectL S (𝟙_ R) ⋙ Ψ).map f.1 ⊗ₘ (Prod.sectR (𝟙_ S) R ⋙ Ψ).map f.2) ≫
          (a.inv.app q.1 ⊗ₘ b.inv.app q.2) =
        (a.inv.app p.1 ⊗ₘ b.inv.app p.2) ≫ ((I ⋙ L).map f.1 ⊗ₘ (J ⋙ M).map f.2)
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, a.inv.naturality,
        b.inv.naturality])

variable [NatTrans.IsMonoidal a.hom] [NatTrans.IsMonoidal b.hom]

/-- The glued comparison is compatible with tensor products. -/
theorem glueIso_tensor (hΨ : TensorCat.IsProdBraided Ψ) (p q : S × R) :
    μ Ψ p q ≫ (glueIso a b).hom.app (p ⊗ q) =
      ((glueIso a b).hom.app p ⊗ₘ (glueIso a b).hom.app q) ≫
        μ (L.prod M ⋙ tensor W) (I.obj p.1, J.obj p.2) (I.obj q.1, J.obj q.2) ≫
          (L.prod M ⋙ tensor W).map (Prod.mkHom (μ I p.1 q.1) (μ J p.2 q.2)) := by
  have := PrTensorLemmas.isMonoidal_prodSectIso Ψ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hΨ
  have hs := NatTrans.IsMonoidal.tensor (τ := (PrTensorLemmas.prodSectIso Ψ).inv) p q
  have ha := NatTrans.IsMonoidal.tensor (τ := a.inv) p.1 q.1
  have hb := NatTrans.IsMonoidal.tensor (τ := b.inv) p.2 q.2
  change μ Ψ p q ≫ (PrTensorLemmas.prodSectIso Ψ).inv.app (p ⊗ q) ≫
      (a.inv.app (p.1 ⊗ q.1) ⊗ₘ b.inv.app (p.2 ⊗ q.2)) =
    (((PrTensorLemmas.prodSectIso Ψ).inv.app p ≫ (a.inv.app p.1 ⊗ₘ b.inv.app p.2)) ⊗ₘ
      ((PrTensorLemmas.prodSectIso Ψ).inv.app q ≫ (a.inv.app q.1 ⊗ₘ b.inv.app q.2))) ≫
        (tensorμ (L.obj (I.obj p.1)) (M.obj (J.obj p.2)) (L.obj (I.obj q.1))
            (M.obj (J.obj q.2)) ≫
          (μ L (I.obj p.1) (I.obj q.1) ⊗ₘ μ M (J.obj p.2) (J.obj q.2))) ≫
            (L.map (μ I p.1 q.1) ⊗ₘ M.map (μ J p.2 q.2))
  rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
  erw [tensorμ_natural_assoc]
  rw [tensorHom_comp_tensorHom]
  erw [tensorHom_comp_tensorHom]
  have hs' : μ Ψ p q ≫ (PrTensorLemmas.prodSectIso Ψ).inv.app (p ⊗ q) =
      ((PrTensorLemmas.prodSectIso Ψ).inv.app p ⊗ₘ (PrTensorLemmas.prodSectIso Ψ).inv.app q) ≫
        tensorμ _ _ _ _ ≫ (μ (Prod.sectL S (𝟙_ R) ⋙ Ψ) p.1 q.1 ⊗ₘ
          μ (Prod.sectR (𝟙_ S) R ⋙ Ψ) p.2 q.2) := hs
  have ha' : μ (Prod.sectL S (𝟙_ R) ⋙ Ψ) p.1 q.1 ≫ a.inv.app (p.1 ⊗ q.1) =
      (a.inv.app p.1 ⊗ₘ a.inv.app q.1) ≫ μ L _ _ ≫ L.map (μ I p.1 q.1) := ha
  have hb' : μ (Prod.sectR (𝟙_ S) R ⋙ Ψ) p.2 q.2 ≫ b.inv.app (p.2 ⊗ q.2) =
      (b.inv.app p.2 ⊗ₘ b.inv.app q.2) ≫ μ M _ _ ≫ M.map (μ J p.2 q.2) := hb
  rw [← Category.assoc, hs', Category.assoc, Category.assoc, tensorHom_comp_tensorHom, ha', hb']

/-- The glued comparison is compatible with units. -/
theorem glueIso_unit (hΨ : TensorCat.IsProdBraided Ψ) :
    ε Ψ ≫ (glueIso a b).hom.app (𝟙_ (S × R)) =
      ε (L.prod M ⋙ tensor W) ≫ (L.prod M ⋙ tensor W).map (Prod.mkHom (ε I) (ε J)) := by
  have := PrTensorLemmas.isMonoidal_prodSectIso Ψ rfl (fun _ _ => rfl) rfl (fun _ _ => rfl) hΨ
  have hs : ε Ψ ≫ (PrTensorLemmas.prodSectIso Ψ).inv.app (𝟙_ (S × R)) =
      (λ_ (𝟙_ W)).inv ≫ (ε (Prod.sectL S (𝟙_ R) ⋙ Ψ) ⊗ₘ ε (Prod.sectR (𝟙_ S) R ⋙ Ψ)) :=
    NatTrans.IsMonoidal.unit (τ := (PrTensorLemmas.prodSectIso Ψ).inv)
  have ha : ε (Prod.sectL S (𝟙_ R) ⋙ Ψ) ≫ a.inv.app (𝟙_ S) = ε L ≫ L.map (ε I) :=
    NatTrans.IsMonoidal.unit (τ := a.inv)
  have hb : ε (Prod.sectR (𝟙_ S) R ⋙ Ψ) ≫ b.inv.app (𝟙_ R) = ε M ≫ M.map (ε J) :=
    NatTrans.IsMonoidal.unit (τ := b.inv)
  change ε Ψ ≫ (PrTensorLemmas.prodSectIso Ψ).inv.app (𝟙_ (S × R)) ≫
      (a.inv.app (𝟙_ S) ⊗ₘ b.inv.app (𝟙_ R)) =
    ((λ_ (𝟙_ W)).inv ≫ (ε L ⊗ₘ ε M)) ≫ (L.map (ε I) ⊗ₘ M.map (ε J))
  rw [← Category.assoc, hs, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, ha, hb,
    tensorHom_comp_tensorHom]

end Glue

end BraidedDualizability.ProductExtension
