/-
Central structures over two braided tensor categories are braided functors out of their product.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.PrTensor.Central

/-!
# Central algebras and braided functors out of a Deligne–Kelly product

An `A`–`B`-central structure on a tensor category `C` is a braided tensor functor from `A ⊠ Bᵇᵒᵖ`
to the Drinfeld centre of `C`. In `PrTensor.CentralAlg A B` this functor is given by its values on
pairs of objects. Here `Q` is a Deligne–Kelly product of `A` and of `B` with the reversed braiding,
and the two data are shown to be the same.

## Main statements

* `Checks.exists_braided_of_centralAlg`: the functor of a central algebra extends from pairs to a
  braided functor out of `Q`.
* `Checks.existsUnique_iso_of_restrict_iso`, `Checks.isMonoidal_of_restrict`: the extension is
  unique, up to exactly one isomorphism, which is monoidal.
* `Checks.centralAlgOfBraided`: every braided functor out of `Q` to the Drinfeld centre of a tensor
  category is, on pairs, the functor of a central algebra.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability ProductExtension TensDual

open Functor.LaxMonoidal

namespace Checks

universe u

variable {k : Type u} [Field k] {A B Q : BrTensCat k} (P : BrTensCat.Product A B.bop Q)

/-- The functor of an `A`–`B`-central algebra `C` extends from pairs of objects to a braided functor
from the Deligne–Kelly product of `A` and of `B` with the reversed braiding to the Drinfeld centre
of `C`. The extension is cocontinuous and linear, and it agrees with the given functor on pairs by a
monoidal isomorphism. -/
theorem exists_braided_of_centralAlg (C : CentralAlg A B) :
    ∃ (G : Q.carrier ⥤ Center C.carrier) (_ : G.Braided),
      IsCocontinuousLinear k (G ⋙ Center.forget C.carrier) ∧
        ∃ e : P.functor ⋙ G ≅ C.functor, NatTrans.IsMonoidal e.hom := by
  obtain ⟨E⟩ := nonempty_pairExtension P C.functor C.isProdBraided C.isCocontinuousBilinear
  exact ⟨E.functor, { toMonoidal := E.monoidal, braided := E.map_braiding },
    E.isCocontinuousLinear, E.iso, E.isMonoidal_iso⟩

/-- Comparisons that form a square, followed by crossings that are natural, form a square. -/
private theorem comp_crossing_square {M : Type*} [Category M] [MonoidalCategory M]
    {X X' Y Y' V : M} {u : X ⟶ X'} {w : Y ⟶ Y'} {m : X ⟶ Y} {m' : X' ⟶ Y'} {β : Y ⊗ V ⟶ V ⊗ Y}
    {β' : Y' ⊗ V ⟶ V ⊗ Y'} (c : w ▷ V ≫ β' = β ≫ V ◁ w) (h : u ≫ m' = m ≫ w) :
    u ▷ V ≫ m' ▷ V ≫ β' = (m ▷ V ≫ β) ≫ V ◁ w := by
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, c, Category.assoc]

variable {T : TensCat k} {G G' : Q.carrier ⥤ Center T.carrier}

/-- Two functors from the product to a Drinfeld centre, cocontinuous and linear to the tensor
category, that are isomorphic on pairs are isomorphic: exactly one isomorphism between them
restricts to the given one. -/
theorem existsUnique_iso_of_restrict_iso
    (hG : IsCocontinuousLinear k (G ⋙ Center.forget T.carrier))
    (hG' : IsCocontinuousLinear k (G' ⋙ Center.forget T.carrier))
    (e : P.functor ⋙ G ≅ P.functor ⋙ G') :
    ∃! θ : G ≅ G', ∀ x, θ.hom.app (P.functor.obj x) = e.hom.app x := by
  have := T.isPrTensor.locallyPresentable
  have hP := isCocontDense_brProduct P
  obtain ⟨φ, hφ⟩ := hP.exists_natIso hG hG'
    (fun x => (Center.forget T.carrier).mapIso (e.app x))
    fun f => congrArg Center.Hom.f (e.hom.naturality f)
  have hn {q q' : Q.carrier} (f : q ⟶ q') :
      (G.map f).f ≫ φ.hom.app q' = φ.hom.app q ≫ (G'.map f).f := φ.hom.naturality f
  have hc (q : Q.carrier) (V : T.carrier) : φ.hom.app q ▷ V ≫ ((G'.obj q).2.β V).hom =
      ((G.obj q).2.β V).hom ≫ V ◁ φ.hom.app q := by
    let l : (G ⋙ Center.forget T.carrier) ⋙ tensorRight V ⟶
        (G' ⋙ Center.forget T.carrier) ⋙ tensorLeft V :=
      { app := fun q => φ.hom.app q ▷ V ≫ ((G'.obj q).2.β V).hom
        naturality := fun q q' f => comp_crossing_square ((G'.map f).comm V) (hn f) }
    let r : (G ⋙ Center.forget T.carrier) ⋙ tensorRight V ⟶
        (G' ⋙ Center.forget T.carrier) ⋙ tensorLeft V :=
      { app := fun q => ((G.obj q).2.β V).hom ≫ V ◁ φ.hom.app q
        naturality := fun q q' f => crossing_comp_square ((G.map f).comm V) (hn f) }
    have h : l = r := hP.natTrans_ext (hG.comp k (isCocontinuousLinear_tensorRight V))
      (hG'.comp k (isCocontinuousLinear_tensorLeft V)) fun x => by
        change φ.hom.app _ ▷ V ≫ _ = _ ≫ V ◁ φ.hom.app _
        rw [hφ]
        exact (e.hom.app x).comm V
    exact congrArg (fun t => t.app q) h
  refine ⟨NatIso.ofComponents (fun q => @Center.isoMk _ _ _ _ _ ⟨φ.hom.app q, hc q⟩
    (inferInstanceAs (IsIso (φ.hom.app q)))) fun f => Center.ext _ _ (hn f),
    fun x => Center.ext _ _ (hφ x), fun θ hθ => ?_⟩
  have h : Functor.whiskerRight θ.hom (Center.forget T.carrier) = φ.hom :=
    hP.natTrans_ext hG hG' fun x => (congrArg Center.Hom.f (hθ x)).trans (hφ x).symm
  ext q
  exact congrArg (fun t => t.app q) h

/-- A transformation between monoidal functors out of the product that is monoidal on pairs is
monoidal. -/
theorem isMonoidal_of_restrict [G.Monoidal] [G'.Monoidal]
    (hG : IsCocontinuousLinear k (G ⋙ Center.forget T.carrier))
    (hG' : IsCocontinuousLinear k (G' ⋙ Center.forget T.carrier)) (θ : G ⟶ G')
    (h : NatTrans.IsMonoidal (Functor.whiskerLeft P.functor θ)) : NatTrans.IsMonoidal θ := by
  have := T.isPrTensor.locallyPresentable
  have hP := isCocontDense_brProduct P
  refine ⟨?_, fun p q => ?_⟩
  · have hu : (ε G ≫ G.map (ε P.functor)) ≫ θ.app (P.functor.obj (𝟙_ _)) =
        ε G' ≫ G'.map (ε P.functor) := h.unit
    rw [Category.assoc, θ.naturality, ← Category.assoc] at hu
    exact (cancel_mono _).1 hu
  · have ht (x y) : (μ G (P.functor.obj x) (P.functor.obj y) ≫ G.map (μ P.functor x y)) ≫
        θ.app (P.functor.obj (x ⊗ y)) = (θ.app (P.functor.obj x) ⊗ₘ θ.app (P.functor.obj y)) ≫
          μ G' (P.functor.obj x) (P.functor.obj y) ≫ G'.map (μ P.functor x y) := h.tensor x y
    have hxy (x y) : μ G (P.functor.obj x) (P.functor.obj y) ≫
        θ.app (P.functor.obj x ⊗ P.functor.obj y) =
          (θ.app (P.functor.obj x) ⊗ₘ θ.app (P.functor.obj y)) ≫
            μ G' (P.functor.obj x) (P.functor.obj y) := by
      have := ht x y
      rw [Category.assoc, θ.naturality, ← Category.assoc, ← Category.assoc] at this
      exact (cancel_mono _).1 this
    let l : PrTensorLemmas.thenTensor (G ⋙ Center.forget T.carrier) ⟶
        PrTensorLemmas.tensorThen (G' ⋙ Center.forget T.carrier) :=
      { app := fun p =>
          { app := fun q => (μ G p q ≫ θ.app (p ⊗ q)).f
            naturality := fun q q' g => congrArg Center.Hom.f
              (show G.obj p ◁ G.map g ≫ μ G p q' ≫ θ.app (p ⊗ q') =
                (μ G p q ≫ θ.app (p ⊗ q)) ≫ G'.map (p ◁ g) by
                rw [μ_natural_right_assoc, θ.naturality, Category.assoc]) }
        naturality := fun p p' f => NatTrans.ext (funext fun q => congrArg Center.Hom.f
          (show G.map f ▷ G.obj q ≫ μ G p' q ≫ θ.app (p' ⊗ q) =
            (μ G p q ≫ θ.app (p ⊗ q)) ≫ G'.map (f ▷ q) by
            rw [μ_natural_left_assoc, θ.naturality, Category.assoc])) }
    let r : PrTensorLemmas.thenTensor (G ⋙ Center.forget T.carrier) ⟶
        PrTensorLemmas.tensorThen (G' ⋙ Center.forget T.carrier) :=
      { app := fun p =>
          { app := fun q => ((θ.app p ⊗ₘ θ.app q) ≫ μ G' p q).f
            naturality := fun q q' g => congrArg Center.Hom.f
              (show G.obj p ◁ G.map g ≫ (θ.app p ⊗ₘ θ.app q') ≫ μ G' p q' =
                ((θ.app p ⊗ₘ θ.app q) ≫ μ G' p q) ≫ G'.map (p ◁ g) by
                rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, θ.naturality, Category.id_comp,
                  Category.assoc, ← μ_natural_right, ← id_tensorHom,
                  tensorHom_comp_tensorHom_assoc, Category.comp_id]) }
        naturality := fun p p' f => NatTrans.ext (funext fun q => congrArg Center.Hom.f
          (show G.map f ▷ G.obj q ≫ (θ.app p' ⊗ₘ θ.app q) ≫ μ G' p' q =
            ((θ.app p ⊗ₘ θ.app q) ≫ μ G' p q) ≫ G'.map (f ▷ q) by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, θ.naturality, Category.id_comp,
              Category.assoc, ← μ_natural_left, ← tensorHom_id,
              tensorHom_comp_tensorHom_assoc, Category.comp_id])) }
    have h : l = r := hP.natTrans_ext₂ hP
      (PrTensorLemmas.isCocontinuousBilinear_thenTensor k T.isPrTensor hG)
      (PrTensorLemmas.isCocontinuousBilinear_tensorThen k Q.isPrTensor hG')
      fun x y => congrArg Center.Hom.f (hxy x y)
    exact Center.ext _ _ (congrArg (fun t => (t.app p).app q) h)

/-- A braided functor `G` from the Deligne–Kelly product of `A` and of `B` with the reversed
braiding to the Drinfeld centre of a tensor category `T`, cocontinuous and linear to `T`, makes `T`
an `A`–`B`-central algebra: its functor is `G` on pairs of objects. -/
noncomputable def centralAlgOfBraided (G : Q.carrier ⥤ Center T.carrier) [G.Braided]
    (hG : IsCocontinuousLinear k (G ⋙ Center.forget T.carrier)) : CentralAlg A B where
  toTensCat := T
  functor := P.functor ⋙ G
  isProdBraided := isProdBraided_comp P.isProdBraided G
  isCocontinuousBilinear :=
    isCocontinuousBilinear_comp P.isDeligneKellyProduct.isCocontinuousBilinear hG

end Checks
