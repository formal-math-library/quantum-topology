/-
Extension of functors of pairs into a Drinfeld centre along a product of braided tensor categories.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Centre
import Canon.Lemmas.PrTensor.ProductUnique

/-!
# Extensions along a product of braided tensor categories

* `BraidedDualizability.exists_linearExtension`: a cocontinuous bilinear functor of pairs
  extends along a Deligne–Kelly product.
* `BraidedDualizability.exists_tensorExtension`: a monoidal one extends monoidally.
* `BraidedDualizability.PairExtension`, `nonempty_pairExtension`: a monoidal functor of pairs
  into a Drinfeld centre that is braided and cocontinuous bilinear extends to a braided functor
  on the product.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensDual ProductExtension
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k]

section Linear

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]

/-- A cocontinuous bilinear functor of pairs extends along a Deligne–Kelly product. -/
theorem exists_linearExtension {B : M × N ⥤ P}
    (hB : IsDeligneKellyProduct k (Functor.curry.obj B)) (F : M × N ⥤ L)
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) :
    ∃ (G : P ⥤ L) (_ : IsCocontinuousLinear k G), Nonempty (B ⋙ G ≅ F) := by
  have := hB.isEquivalence L
  obtain ⟨⟨G, hG⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := postcompBilinear k L (Functor.curry.obj B) hB.isCocontinuousBilinear)
    (⟨Functor.curry.obj F, hF⟩ : (cocontinuousBilinear k M N L).FullSubcategory)
  let j : (Functor.curry.obj B) ⋙ (Functor.whiskeringRight N P L).obj G ≅ Functor.curry.obj F :=
    (ObjectProperty.ι _).mapIso i
  refine ⟨G, hG, ⟨NatIso.ofComponents (fun p => (j.app p.1).app p.2) fun {p q} f => ?_⟩⟩
  have h₁ : G.map (B.map (Prod.mkHom f.1 (𝟙 p.2))) ≫ (j.hom.app q.1).app p.2 =
      (j.hom.app p.1).app p.2 ≫ F.map (Prod.mkHom f.1 (𝟙 p.2)) :=
    congrArg (fun t => t.app p.2) (j.hom.naturality f.1)
  have h₂ : G.map (B.map (Prod.mkHom (𝟙 q.1) f.2)) ≫ (j.hom.app q.1).app q.2 =
      (j.hom.app q.1).app p.2 ≫ F.map (Prod.mkHom (𝟙 q.1) f.2) :=
    (j.hom.app q.1).naturality f.2
  have hf : f = Prod.mkHom f.1 (𝟙 p.2) ≫ Prod.mkHom (𝟙 q.1) f.2 :=
    Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
  change G.map (B.map f) ≫ (j.hom.app q.1).app q.2 = (j.hom.app p.1).app p.2 ≫ F.map f
  rw [hf, B.map_comp, G.map_comp, F.map_comp, Category.assoc, h₂, reassoc_of% h₁]

end Linear

/-- A monoidal functor of pairs, cocontinuous bilinear, extends monoidally along a product of
tensor categories. -/
theorem exists_tensorExtension {C D P E : TensCat k} (B : TensCat.Product C D P)
    (F : C.carrier × D.carrier ⥤ E.carrier) [F.Monoidal]
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) :
    ∃ (G : P.carrier ⥤ E.carrier) (_ : G.Monoidal) (θ : B.functor ⋙ G ≅ F),
      NatTrans.IsMonoidal θ.hom ∧ IsCocontinuousLinear k G := by
  have := E.isPrTensor.locallyPresentable
  obtain ⟨G, hG, ⟨θ⟩⟩ := exists_linearExtension B.isDeligneKellyProduct F hF
  obtain ⟨hm, hθ⟩ := PrTensorLemmas.exists_monoidal_isMonoidal k B.functor F
    B.isDeligneKellyProduct P.isPrTensor E.isPrTensor hG θ
  exact ⟨G, hm, θ, hθ, hG⟩

/-- The tensor category presentation underlying a product of braided tensor categories. -/
@[reducible]
def brProductTens {A B P : BrTensCat k} (T : BrTensCat.Product A B P) :
    TensCat.Product A.toTensCat B.toTensCat P.toTensCat where
  functor := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct := T.isDeligneKellyProduct

namespace ProductExtension

section Transport

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- A half-braiding carried along an isomorphism of objects. -/
def conjHalfBraiding {Z Z' : M} (j : Z' ≅ Z) (b : HalfBraiding Z) : HalfBraiding Z' where
  β U := whiskerRightIso j U ≪≫ b.β U ≪≫ (whiskerLeftIso U j).symm
  monoidal U U' := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_inv, b.monoidal,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, associator_inv_naturality_right, associator_inv_naturality_left_assoc]
  naturality f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_inv,
      Category.assoc]
    rw [whisker_exchange_assoc, b.naturality_assoc, ← whisker_exchange]

/-- Crossings past an object that are natural in the other, carried along isomorphisms that
form a square, are natural. -/
theorem conj_square {Z₁ Z₂ G₁ G₂ V : M} {g : G₁ ⟶ G₂} {f : Z₁ ⟶ Z₂} (i₁ : G₁ ≅ Z₁)
    (i₂ : G₂ ≅ Z₂) {β₁ : Z₁ ⊗ V ⟶ V ⊗ Z₁} {β₂ : Z₂ ⊗ V ⟶ V ⊗ Z₂}
    (h : g ≫ i₂.hom = i₁.hom ≫ f) (c : f ▷ V ≫ β₂ = β₁ ≫ V ◁ f) :
    g ▷ V ≫ i₂.hom ▷ V ≫ β₂ ≫ V ◁ i₂.inv =
      (i₁.hom ▷ V ≫ β₁ ≫ V ◁ i₁.inv) ≫ V ◁ g := by
  have h' : i₁.inv ≫ g = f ≫ i₂.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, reassoc_of% c, Category.assoc,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h']

/-- A crossing that is natural, followed by a natural comparison, is natural. -/
theorem crossing_comp_square {A A' B B' V : M} {u : A ⟶ A'} {w : B ⟶ B'} {m : A ⟶ B}
    {m' : A' ⟶ B'} {β : A ⊗ V ⟶ V ⊗ A} {β' : A' ⊗ V ⟶ V ⊗ A'}
    (c : u ▷ V ≫ β' = β ≫ V ◁ u) (h : u ≫ m' = m ≫ w) :
    u ▷ V ≫ β' ≫ V ◁ m' = (β ≫ V ◁ m) ≫ V ◁ w := by
  rw [reassoc_of% c, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_comp]

omit [MonoidalCategory M] in
/-- A comparison in terms of the conjugating isomorphism and an inverse. -/
theorem eq_comp_inv_comp {A B C D : M} {e : A ⟶ B} {m : B ⟶ C} {m' : C ⟶ B} {e' : A ⟶ D}
    (i : C ≅ D) (hm : m ≫ m' = 𝟙 B) (h : (e ≫ m) ≫ i.hom = e') : e = e' ≫ i.inv ≫ m' := by
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, hm, Category.comp_id]

/-- The isomorphism along which a half-braiding is carried commutes with the half-braidings. -/
theorem conjHalfBraiding_comm {Z Z' : M} (j : Z' ≅ Z) (b : HalfBraiding Z) (V : M) :
    j.hom ▷ V ≫ (b.β V).hom = ((conjHalfBraiding j b).β V).hom ≫ V ◁ j.hom := by
  simp [conjHalfBraiding]

end Transport

end ProductExtension

section Lift

variable {C D P T : TensCat k} (π : TensCat.Product C D P)
  (F : C.carrier × D.carrier ⥤ Center T.carrier) [F.Monoidal]

variable (G : P.carrier ⥤ T.carrier) (hG : IsCocontinuousLinear k G)
  (i : π.functor ⋙ G ≅ F ⋙ Center.forget T.carrier)

omit [F.Monoidal] in
include hG in
/-- The values of an extension to the tensor category carry half-braidings, natural in the
object and equal on pairs to those of the functor of pairs. -/
theorem exists_extendedHalfBraiding :
    ∃ b : ∀ p, HalfBraiding (G.obj p),
      (∀ {p q : P.carrier} (f : p ⟶ q) (V : T.carrier),
        G.map f ▷ V ≫ ((b q).β V).hom = ((b p).β V).hom ≫ V ◁ G.map f) ∧
      ∀ x (V : T.carrier), ((b (π.functor.obj x)).β V).hom =
        ((conjHalfBraiding (i.app x) (F.obj x).2).β V).hom := by
  have := T.isPrTensor.locallyPresentable
  have hπ := isCocontDense_tensProduct π
  obtain ⟨hl, hr⟩ := T.isPrTensor.isCocontinuousBilinear_curriedTensor
  let A₁ : P.carrier ⥤ T.carrier ⥤ T.carrier := G ⋙ curriedTensor T.carrier
  let A₂ : P.carrier ⥤ T.carrier ⥤ T.carrier := G ⋙ (curriedTensor T.carrier).flip
  have hA₁ : IsCocontinuousBilinear k A₁ :=
    ⟨fun p => hl (G.obj p), fun V => hG.comp k (hr V)⟩
  have hA₂ : IsCocontinuousBilinear k A₂ :=
    ⟨fun p => hr (G.obj p), fun V => hG.comp k (hl V)⟩
  let J := fun x => conjHalfBraiding (i.app x) (F.obj x).2
  obtain ⟨φ, hφ⟩ := hπ.exists_natIso₂ isCocontDense_id hA₁ hA₂ (fun x V => (J x).β V)
    (fun {x y} f V => conj_square (i.app x) (i.app y) (i.hom.naturality f) ((F.map f).comm V))
    (fun x V V' g => (J x).naturality g)
  let ψ : ∀ p V, G.obj p ⊗ V ⟶ V ⊗ G.obj p := fun p V => (φ.hom.app p).app V
  have hψ : ∀ {p q : P.carrier} (f : p ⟶ q) (V : T.carrier),
      G.map f ▷ V ≫ ψ q V = ψ p V ≫ V ◁ G.map f := fun f V =>
    congrArg (fun t => t.app V) (φ.hom.naturality f)
  have hJ : ∀ x V, ψ (π.functor.obj x) V = ((J x).β V).hom := hφ
  have hm : ∀ (V V' : T.carrier) (p : P.carrier), ψ p (V ⊗ V') = (α_ (G.obj p) V V').inv ≫
      ψ p V ▷ V' ≫ (α_ V (G.obj p) V').hom ≫ V ◁ ψ p V' ≫ (α_ V V' (G.obj p)).inv := by
    intro V V'
    let whole : G ⋙ tensorRight (V ⊗ V') ⟶ G ⋙ tensorLeft (V ⊗ V') :=
      { app := fun p => ψ p (V ⊗ V'), naturality := fun _ _ f => hψ f _ }
    let split : G ⋙ tensorRight (V ⊗ V') ⟶ G ⋙ tensorLeft (V ⊗ V') :=
      { app := fun p => (α_ (G.obj p) V V').inv ≫ ψ p V ▷ V' ≫ (α_ V (G.obj p) V').hom ≫
          V ◁ ψ p V' ≫ (α_ V V' (G.obj p)).inv
        naturality := fun p q f => by
          change G.map f ▷ (V ⊗ V') ≫ (α_ (G.obj q) V V').inv ≫ ψ q V ▷ V' ≫
              (α_ V (G.obj q) V').hom ≫ V ◁ ψ q V' ≫ (α_ V V' (G.obj q)).inv =
            ((α_ (G.obj p) V V').inv ≫ ψ p V ▷ V' ≫ (α_ V (G.obj p) V').hom ≫
              V ◁ ψ p V' ≫ (α_ V V' (G.obj p)).inv) ≫ (V ⊗ V') ◁ G.map f
          simp only [Category.assoc]
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hψ,
            comp_whiskerRight_assoc, associator_naturality_middle_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, hψ,
            MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right] }
    have h : whole = split := hπ.natTrans_ext (hG.comp k (hr _)) (hG.comp k (hl _)) fun x => by
      change ψ (π.functor.obj x) (V ⊗ V') = (α_ _ V V').inv ≫ ψ (π.functor.obj x) V ▷ V' ≫
        (α_ V _ V').hom ≫ V ◁ ψ (π.functor.obj x) V' ≫ (α_ V V' _).inv
      rw [hJ, hJ, hJ]
      exact (J x).monoidal V V'
    exact fun p => congrArg (fun t => t.app p) h
  refine ⟨fun p => ⟨fun V => (φ.app p).app V, fun V V' => hm V V' p,
    fun g => (φ.hom.app p).naturality g⟩, fun f V => hψ f V, fun x V => hJ x V⟩

include hG in
/-- A monoidal extension to the tensor category of the underlying functor of pairs lifts to the
centre: its values carry half-braidings, natural, equal on pairs to the given ones and
compatible with the unit map and the tensorators. -/
theorem exists_centerLift [G.Monoidal] (hi : NatTrans.IsMonoidal i.hom) :
    ∃ (b : ∀ p, HalfBraiding (G.obj p))
      (_ : ∀ {p q : P.carrier} (f : p ⟶ q) (V : T.carrier),
        G.map f ▷ V ≫ ((b q).β V).hom = ((b p).β V).hom ≫ V ◁ G.map f),
      (∀ x (V : T.carrier), ((b (π.functor.obj x)).β V).hom =
        ((conjHalfBraiding (i.app x) (F.obj x).2).β V).hom) ∧
      (∀ V, ε G ▷ V ≫ ((b (𝟙_ _)).β V).hom =
        ((𝟙_ (Center T.carrier)).2.β V).hom ≫ V ◁ ε G) ∧
      (∀ (p q : P.carrier) (V : T.carrier), μ G p q ▷ V ≫ ((b (p ⊗ q)).β V).hom =
        ((α_ (G.obj p) (G.obj q) V).hom ≫ G.obj p ◁ ((b q).β V).hom ≫
          (α_ (G.obj p) V (G.obj q)).inv ≫ ((b p).β V).hom ▷ G.obj q ≫
            (α_ V (G.obj p) (G.obj q)).hom) ≫ V ◁ μ G p q) ∧
      (∀ x y, μ G (π.functor.obj x) (π.functor.obj y) =
        (i.hom.app x ⊗ₘ i.hom.app y) ≫ (μ F x y).f ≫ i.inv.app (x ⊗ y) ≫
          G.map (δ π.functor x y)) ∧
      (ε G ≫ G.map (ε π.functor)) ≫ i.hom.app (𝟙_ _) = (ε F).f ∧
      ∀ x y, (μ G (π.functor.obj x) (π.functor.obj y) ≫ G.map (μ π.functor x y)) ≫
        i.hom.app (x ⊗ y) = (i.hom.app x ⊗ₘ i.hom.app y) ≫ (μ F x y).f := by
  let G' : P.carrier ⥤ T.carrier := G
  have := T.isPrTensor.locallyPresentable
  let i' : π.functor ⋙ G' ≅ F ⋙ Center.forget T.carrier := i
  have hi' : NatTrans.IsMonoidal i'.hom := hi
  obtain ⟨b, hb, hbx⟩ := exists_extendedHalfBraiding π F G' hG i'
  let H := Center.liftFunctor G' b hb
  let J : ∀ x, H.obj (π.functor.obj x) ⟶ F.obj x := fun x =>
    ⟨i'.hom.app x, fun V => (conjHalfBraiding_comm (i'.app x) (F.obj x).2 V).trans
      (congrArg (· ≫ V ◁ i'.hom.app x) (hbx x V).symm)⟩
  let J' : ∀ x, F.obj x ⟶ H.obj (π.functor.obj x) := fun x =>
    ⟨i'.inv.app x, Center.comm_of_inverse (J x) (i'.inv.app x) (i'.hom_inv_id_app x)
      (i'.inv_hom_id_app x)⟩
  have hεu : (ε G' ≫ G'.map (ε π.functor)) ≫ i'.hom.app _ = (ε F).f :=
    hi'.unit.trans (Category.id_comp (ε F).f)
  have hμu : ∀ x y, (μ G' (π.functor.obj x) (π.functor.obj y) ≫ G'.map (μ π.functor x y)) ≫
      i'.hom.app (x ⊗ y) = (i'.hom.app x ⊗ₘ i'.hom.app y) ≫ (μ F x y).f := fun x y =>
    (hi'.tensor x y).trans (congrArg (_ ≫ ·) (Category.id_comp (μ F x y).f))
  have hε₀ : ε G' = (ε F).f ≫ i'.inv.app _ ≫ G'.map (η π.functor) :=
    eq_comp_inv_comp (i'.app _)
      (by rw [← G'.map_comp, Functor.Monoidal.ε_η, G'.map_id]) hεu
  have hμ₀ : ∀ x y, μ G' (π.functor.obj x) (π.functor.obj y) =
      (i'.hom.app x ⊗ₘ i'.hom.app y) ≫ (μ F x y).f ≫ i'.inv.app (x ⊗ y) ≫
        G'.map (δ π.functor x y) := fun x y =>
    (eq_comp_inv_comp (i'.app _)
      (by rw [← G'.map_comp, Functor.Monoidal.μ_δ, G'.map_id]) (hμu x y)).trans
      (Category.assoc _ _ _)
  have hεc : ∀ V, ε G' ▷ V ≫ ((b (𝟙_ _)).β V).hom =
      ((𝟙_ (Center T.carrier)).2.β V).hom ≫ V ◁ ε G' := fun V => by
    rw [hε₀]
    exact (ε F ≫ J' _ ≫ H.map (η π.functor)).comm V
  have hμc : ∀ (p q : P.carrier) (V : T.carrier), μ G' p q ▷ V ≫ ((b (p ⊗ q)).β V).hom =
      ((α_ (G'.obj p) (G'.obj q) V).hom ≫ G'.obj p ◁ ((b q).β V).hom ≫
        (α_ (G'.obj p) V (G'.obj q)).inv ≫ ((b p).β V).hom ▷ G'.obj q ≫
          (α_ V (G'.obj p) (G'.obj q)).hom) ≫ V ◁ μ G' p q := by
    intro p q V
    obtain ⟨hl, hr⟩ := T.isPrTensor.isCocontinuousBilinear_curriedTensor
    let S := PrTensorLemmas.thenTensor G' ⋙ (Functor.whiskeringRight _ _ _).obj (tensorRight V)
    let R := PrTensorLemmas.tensorThen G' ⋙ (Functor.whiskeringRight _ _ _).obj (tensorLeft V)
    let β₂ := fun p q => (((H.obj p) ⊗ (H.obj q)).2.β V).hom
    let l : S ⟶ R :=
      { app := fun p =>
          { app := fun q => μ G' p q ▷ V ≫ ((b (p ⊗ q)).β V).hom
            naturality := fun q q' g => by
              change (G'.obj p ◁ G'.map g) ▷ V ≫ μ G' p q' ▷ V ≫ ((b (p ⊗ q')).β V).hom =
                (μ G' p q ▷ V ≫ ((b (p ⊗ q)).β V).hom) ≫ V ◁ G'.map (p ◁ g)
              rw [← comp_whiskerRight_assoc, μ_natural_right, comp_whiskerRight_assoc, hb,
                Category.assoc] }
        naturality := fun p p' f => by
          ext q
          change (G'.map f ▷ G'.obj q) ▷ V ≫ μ G' p' q ▷ V ≫ ((b (p' ⊗ q)).β V).hom =
            (μ G' p q ▷ V ≫ ((b (p ⊗ q)).β V).hom) ≫ V ◁ G'.map (f ▷ q)
          rw [← comp_whiskerRight_assoc, μ_natural_left, comp_whiskerRight_assoc, hb,
            Category.assoc] }
    let r : S ⟶ R :=
      { app := fun p =>
          { app := fun q => β₂ p q ≫ V ◁ μ G' p q
            naturality := fun q q' g => crossing_comp_square ((H.obj p ◁ H.map g).comm V)
              (μ_natural_right G' p g) }
        naturality := fun p p' f => NatTrans.ext (funext fun q =>
          crossing_comp_square ((H.map f ▷ H.obj q).comm V) (μ_natural_left G' f q)) }
    have hlr : l = r := (isCocontDense_tensProduct π).natTrans_ext₂ (isCocontDense_tensProduct π)
      (isCocontinuousBilinear_comp
        (PrTensorLemmas.isCocontinuousBilinear_thenTensor k T.isPrTensor hG) (hr V))
      (isCocontinuousBilinear_comp
        (PrTensorLemmas.isCocontinuousBilinear_tensorThen k P.isPrTensor hG) (hl V)) fun x y => by
      change μ G' _ _ ▷ V ≫ ((b _).β V).hom = β₂ _ _ ≫ V ◁ μ G' _ _
      rw [hμ₀]
      exact ((J x ⊗ₘ J y) ≫ μ F x y ≫ J' (x ⊗ y) ≫ H.map (δ π.functor x y)).comm V
    exact congrArg (fun t => (t.app p).app q) hlr
  exact ⟨b, fun f V => hb f V, hbx, hεc, hμc, hμ₀, hεu, hμu⟩

end Lift

section Extension

variable {X Y P : BrTensCat k} (π : BrTensCat.Product X Y P) {T : TensCat k}
  (F : X.carrier × Y.carrier ⥤ Center T.carrier) [F.Monoidal]

/-- An extension along a product of braided tensor categories of a monoidal functor of pairs
into a Drinfeld centre: a braided functor from the product, cocontinuous and linear to the
tensor category, with a monoidal comparison on pairs. -/
structure PairExtension where
  /-- The functor on the product. -/
  functor : P.carrier ⥤ Center T.carrier
  /-- It is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- It carries the braiding to the braiding of the centre. -/
  map_braiding (p q : P.carrier) : μ functor p q ≫ functor.map (β_ p q).hom =
    (β_ (functor.obj p) (functor.obj q)).hom ≫ μ functor q p
  /-- It is cocontinuous and linear. -/
  isCocontinuousLinear : IsCocontinuousLinear k (functor ⋙ Center.forget T.carrier)
  /-- It agrees with the given functor on pairs. -/
  iso : π.functor ⋙ functor ≅ F
  /-- The agreement is monoidal. -/
  isMonoidal_iso : NatTrans.IsMonoidal iso.hom

instance PairExtension.instMonoidal {π : BrTensCat.Product X Y P}
    {F : X.carrier × Y.carrier ⥤ Center T.carrier} [F.Monoidal] (e : PairExtension π F) :
    e.functor.Monoidal :=
  e.monoidal

/-- The functor on pairs of a product of braided tensor categories is dense. -/
theorem isCocontDense_brProduct : IsCocontDense k π.functor := by
  have h := isCocontDense_product π.isDeligneKellyProduct
  rwa [Functor.uncurry_obj_curry_obj] at h

/-- A braided cocontinuous bilinear monoidal functor of pairs extends along a product. -/
theorem nonempty_pairExtension (hF : TensorCat.IsProdBraided F)
    (hFc : IsCocontinuousBilinear k (Functor.curry.obj (F ⋙ Center.forget T.carrier))) :
    Nonempty (PairExtension π F) := by
  have := T.isPrTensor.locallyPresentable
  let B : TensCat.Product X.toTensCat Y.toTensCat P.toTensCat :=
    @TensCat.Product.mk k _ X.toTensCat Y.toTensCat P.toTensCat π.functor π.monoidal
      π.isDeligneKellyProduct
  let F₀ : X.toTensCat.carrier × Y.toTensCat.carrier ⥤ T.carrier := F ⋙ Center.forget T.carrier
  let _ : F₀.Monoidal := show (F ⋙ Center.forget T.carrier).Monoidal from inferInstance
  obtain ⟨G, hm, i, hi, hG⟩ := exists_tensorExtension B F₀ hFc
  let G' : P.carrier ⥤ T.carrier := G
  let _ : G'.Monoidal := hm
  let i' : π.functor ⋙ G' ≅ F ⋙ Center.forget T.carrier := i
  have hi' : NatTrans.IsMonoidal i'.hom := hi
  let F' : X.toTensCat.carrier × Y.toTensCat.carrier ⥤ Center T.carrier := F
  let _ : F'.Monoidal := ‹F.Monoidal›
  obtain ⟨b, hb, hbx, hεc, hμc, hμ₀, hεu, hμu⟩ := exists_centerLift B F' G hG i hi
  let H := Center.liftFunctor G' b hb
  let J : ∀ x, H.obj (π.functor.obj x) ⟶ F.obj x := fun x =>
    ⟨i'.hom.app x, fun V => (conjHalfBraiding_comm (i'.app x) (F.obj x).2 V).trans
      (congrArg (· ≫ V ◁ i'.hom.app x) (hbx x V).symm)⟩
  let J' : ∀ x, F.obj x ⟶ H.obj (π.functor.obj x) := fun x =>
    ⟨i'.inv.app x, Center.comm_of_inverse (J x) (i'.inv.app x) (i'.hom_inv_id_app x)
      (i'.inv_hom_id_app x)⟩
  let _ : H.Monoidal := Center.liftFunctorMonoidal G' b hb hεc hμc
  have hbr : ∀ p q : P.carrier, μ G' p q ≫ G'.map (β_ p q).hom =
      ((b p).β (G'.obj q)).hom ≫ μ G' q p := by
    intro p q
    let l : PrTensorLemmas.thenTensor G' ⟶ (PrTensorLemmas.tensorThen G').flip :=
      { app := fun p =>
          { app := fun q => μ G' p q ≫ G'.map (β_ p q).hom
            naturality := fun q q' g => by
              change G'.obj p ◁ G'.map g ≫ μ G' p q' ≫ G'.map (β_ p q').hom =
                (μ G' p q ≫ G'.map (β_ p q).hom) ≫ G'.map (g ▷ p)
              rw [μ_natural_right_assoc, ← G'.map_comp,
                BraidedCategory.braiding_naturality_right, G'.map_comp, Category.assoc] }
        naturality := fun p p' f => by
          ext q
          change G'.map f ▷ G'.obj q ≫ μ G' p' q ≫ G'.map (β_ p' q).hom =
            (μ G' p q ≫ G'.map (β_ p q).hom) ≫ G'.map (q ◁ f)
          rw [μ_natural_left_assoc, ← G'.map_comp,
            BraidedCategory.braiding_naturality_left, G'.map_comp, Category.assoc] }
    let r : PrTensorLemmas.thenTensor G' ⟶ (PrTensorLemmas.tensorThen G').flip :=
      { app := fun p =>
          { app := fun q => ((b p).β (G'.obj q)).hom ≫ μ G' q p
            naturality := fun q q' g => by
              change G'.obj p ◁ G'.map g ≫ ((b p).β (G'.obj q')).hom ≫ μ G' q' p =
                (((b p).β (G'.obj q)).hom ≫ μ G' q p) ≫ G'.map (g ▷ p)
              rw [(b p).naturality_assoc, μ_natural_left, Category.assoc] }
        naturality := fun p p' f => by
          ext q
          change G'.map f ▷ G'.obj q ≫ ((b p').β (G'.obj q)).hom ≫ μ G' q p' =
            (((b p).β (G'.obj q)).hom ≫ μ G' q p) ≫ G'.map (q ◁ f)
          rw [reassoc_of% (hb f (G'.obj q)), μ_natural_right, Category.assoc] }
    have hflip : IsCocontinuousBilinear k (PrTensorLemmas.tensorThen G').flip :=
      ⟨(PrTensorLemmas.isCocontinuousBilinear_tensorThen k P.isPrTensor hG).2,
        (PrTensorLemmas.isCocontinuousBilinear_tensorThen k P.isPrTensor hG).1⟩
    have hlr : l = r := (isCocontDense_brProduct π).natTrans_ext₂ (isCocontDense_brProduct π)
      (PrTensorLemmas.isCocontinuousBilinear_thenTensor k T.isPrTensor hG) hflip fun x y => by
      let ι : π.functor ⋙ H ≅ F := NatIso.ofComponents (fun x =>
          { hom := J x, inv := J' x
            hom_inv_id := Center.ext _ _ (i'.hom_inv_id_app x)
            inv_hom_id := Center.ext _ _ (i'.inv_hom_id_app x) })
        (fun f => Center.ext _ _ (i'.hom.naturality f))
      have h := PrTensorLemmas.pureTensorIso_braiding π.functor F ι π.isProdBraided hF x y
      have hp : ∀ x y, μ H (π.functor.obj x) (π.functor.obj y) =
          (PrTensorLemmas.pureTensorIso π.functor F ι x y).hom := fun x y =>
        Center.ext _ _ (hμ₀ x y)
      rw [← hp, ← hp] at h
      exact (congrArg Center.Hom.f h).symm
    exact congrArg (fun t => (t.app p).app q) hlr
  exact ⟨{ functor := H
           map_braiding := fun p q => Center.ext _ _ (hbr p q)
           isCocontinuousLinear := hG
           iso := NatIso.ofComponents (fun x =>
               { hom := J x, inv := J' x
                 hom_inv_id := Center.ext _ _ (i'.hom_inv_id_app x)
                 inv_hom_id := Center.ext _ _ (i'.inv_hom_id_app x) })
             (fun f => Center.ext _ _ (i'.hom.naturality f))
           isMonoidal_iso :=
             { unit := Center.ext _ _ hεu
               tensor := fun x y => Center.ext _ _ (hμu x y) } }⟩

end Extension

end BraidedDualizability
