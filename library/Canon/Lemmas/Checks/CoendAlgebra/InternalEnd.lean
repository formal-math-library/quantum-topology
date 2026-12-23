/-
The coend algebra of a braided tensor category is the image of the internal endomorphisms of the
unit object under the tensor product functor.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.Checks.CoendAlgebra.Generators
import Canon.Lemmas.Checks.CoendAlgebra.Legs
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.PrTensor.Basic
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The coend algebra as `T (End_{A ⊠ A}(1))`

Let `A` be a rigid braided tensor category in `Pr_c`: a compactly generated presentable linear
category with a braided tensor product, linear and cocontinuous in each variable, whose compact
objects have duals. Let `P = A ⊠ A` be the Deligne–Kelly product with its componentwise tensor
product, and `T : A ⊠ A → A` the tensor product functor, `T (X ⊠ Y) ≅ X ⊗ Y`, which is a tensor
functor by the braiding. Through `T` the category `A ⊠ A` acts on `A` on the right, and the source
defines `F_A` as the image under `T` of the algebra `End_{A ⊠ A}(1)` of internal endomorphisms of
the unit object.

* `exists_tensorFunctor`: the functor `T` with its monoidal structure exists.
* `exists_toMon_eq`: the algebra `T (End_{A ⊠ A}(1))` is a coend algebra of `A`, in the sense of
  `CategoryTheory.BraidedCategory.CoendAlgebra`.
* `nonempty_toMon_iso`: every coend algebra of `A` is isomorphic to it, as an algebra.
-/

universe u

namespace Checks.InternalEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory PrTensor PrTensorLemmas
  MonObj

section Coaction

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]

/-- For dinatural maps `V* ⊗ V ⟶ M` the coactions `V ⟶ V ⊗ M` are natural. -/
theorem coaction_naturality {M V W : A} [HasRightDual V] [HasRightDual W] (gV : Vᘁ ⊗ V ⟶ M)
    (gW : Wᘁ ⊗ W ⟶ M) (f : V ⟶ W) (hf : fᘁ ▷ V ≫ gV = Wᘁ ◁ f ≫ gW) :
    coaction gV ≫ f ▷ M = f ≫ coaction gW := by
  have h : η_ V Vᘁ ≫ f ▷ Vᘁ = η_ W Wᘁ ≫ W ◁ fᘁ := (coevaluation_comp_rightAdjointMate f).symm
  calc _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ≫ f ▷ Vᘁ) ▷ V ⊗≫ W ◁ gV := by
        simp only [coaction, Category.assoc]
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ W Wᘁ ▷ V ⊗≫ W ◁ (fᘁ ▷ V ≫ gV) := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ W Wᘁ ▷ V ≫ (W ⊗ Wᘁ) ◁ f) ⊗≫ W ◁ gW := by rw [hf]; monoidal
    _ = _ := by rw [← whisker_exchange, coaction]; monoidal

open Cardinal in
attribute [local instance] fact_isRegular_aleph0 in
/-- In a compactly generated monoidal category whose compact objects have duals, the coactions
`V ⟶ V ⊗ M` of dinatural maps `V* ⊗ V ⟶ M` are the components of a natural transformation that is
defined on all objects. -/
theorem exists_natTrans_coaction [IsLocallyFinitelyPresentable.{u} A]
    (hA : ∀ V : A, IsFinitelyPresentable.{u} V → Nonempty (HasRightDual V)) {M : A}
    (g : ∀ (V : A) [HasRightDual V], Vᘁ ⊗ V ⟶ M)
    (hg : ∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      fᘁ ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) :
    ∃ τ : 𝟭 A ⟶ tensorRight M, ∀ (V : A) [HasRightDual V], τ.app V = coaction (g V) := by
  let K := isCardinalPresentable A ℵ₀
  let D : ∀ V : K.FullSubcategory, HasRightDual V.obj := fun V => (hA V.obj V.property).some
  let β : K.ι ⟶ K.ι ⋙ tensorRight M :=
    { app := fun V => (coaction (g V.obj) : V.obj ⟶ V.obj ⊗ M)
      naturality := fun V W f => (coaction_naturality _ _ f.hom (hg _ _ f.hom)).symm }
  let τ := (𝟭 A).descOfIsLeftKanExtension K.ι.rightUnitor.inv (tensorRight M) β
  have hτ : ∀ V : K.FullSubcategory, τ.app V.obj = coaction (g V.obj) := fun V => by
    have := (𝟭 A).descOfIsLeftKanExtension_fac_app K.ι.rightUnitor.inv (tensorRight M) β V
    rw [Functor.rightUnitor_inv_app, Category.id_comp] at this
    exact this
  refine ⟨τ, fun V _ => (K.ι.denseAt V).hom_ext' fun X p => ?_⟩
  have h₁ : p ≫ τ.app V = τ.app X.obj ≫ p ▷ M := τ.naturality p
  exact congrArg (𝟙 X.obj ≫ ·) (h₁.trans ((congrArg (· ≫ p ▷ M) (hτ X)).trans
    (coaction_naturality (V := X.obj) _ _ p (hg X.obj V p))))

end Coaction

/-- Two coend algebras of a braided category are isomorphic as algebras. -/
theorem nonempty_toMon_iso_toMon {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A]
    (F G : CoendAlgebra A) : Nonempty (F.toMon ≅ G.toMon) := by
  obtain ⟨f, hf, -⟩ := F.universal G.X (fun V _ => G.ι V) G.dinatural
  obtain ⟨g, hg, -⟩ := G.universal F.X (fun V _ => F.ι V) F.dinatural
  let i : F.X ≅ G.X :=
    { hom := f
      inv := g
      hom_inv_id := F.hom_ext fun V _ => by rw [reassoc_of% hf, hg, Category.comp_id]
      inv_hom_id := G.hom_ext fun V _ => by rw [reassoc_of% hg, hf, Category.comp_id] }
  have h₁ : F.one ≫ f = G.one := by rw [F.one_eq, G.one_eq, Category.assoc, hf]
  have h₂ : F.mul ≫ f = (f ⊗ₘ f) ≫ G.mul := F.tensor_ext fun V W _ _ => by
    have h := @hf (V ⊗ W) hasRightDualTensor
    rw [tensorHom_comp_tensorHom_assoc, hf, hf, G.mul_ι, ← h, ← Category.assoc, F.mul_ι]
    exact Category.assoc _ _ _
  exact ⟨Mon.mkIso (M := F.toMon) (N := G.toMon) i h₁ h₂⟩

variable {k : Type u} [Field k]
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsPrTensor k A]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {box : A × A ⥤ P} {T : P ⥤ A} [T.Additive] [T.Linear k] [T.IsLeftAdjoint]

omit [BraidedCategory A] [MonoidalCategory P] in
/-- A natural transformation from the identity of `A` to `- ⊗ M` gives one from `T` to `T ⊗ M`,
where `T` is the tensor product functor on a Deligne–Kelly product: on `X ⊠ Y` it is applied to
`Y`. -/
theorem exists_natTrans_tensorRight (hbox : IsDeligneKellyProduct k (Functor.curry.obj box))
    (e : box ⋙ T ≅ tensor A) {M : A} (τ : 𝟭 A ⟶ tensorRight M) :
    ∃ σ : T ⟶ T ⋙ tensorRight M, ∀ X Y : A, σ.app (box.obj (X, Y)) =
      e.hom.app (X, Y) ≫ X ◁ τ.app Y ≫ (α_ X Y M).inv ≫ e.inv.app (X, Y) ▷ M := by
  have hT : IsCocontinuousLinear k T :=
    ⟨inferInstance, inferInstance, (Adjunction.ofIsLeftAdjoint T).leftAdjoint_preservesColimits⟩
  have := IsPrTensor.locallyPresentable k (A := A)
  refine hbox.exists_natTrans_app hT
    (hT.comp k ((‹IsPrTensor k A›.isCocontinuousBilinear_curriedTensor).2 M))
    (fun X Y => e.hom.app (X, Y) ≫ X ◁ τ.app Y ≫ (α_ X Y M).inv ≫ e.inv.app (X, Y) ▷ M) ?_
  intro X X' Y Y' f g
  have h : ((Functor.curry.obj box).map f).app Y ≫ ((Functor.curry.obj box).obj X').map g =
      box.map ((f, g) : (X, Y) ⟶ (X', Y')) := by
    have := box.map_comp ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y)) ((𝟙 X', g) : (X', Y) ⟶ (X', Y'))
    rw [prod_comp, Category.comp_id, Category.id_comp] at this
    exact this.symm
  have h₁ : T.map (box.map ((f, g) : (X, Y) ⟶ (X', Y'))) ≫ e.hom.app (X', Y') =
      e.hom.app (X, Y) ≫ (f ⊗ₘ g) := e.hom.naturality ((f, g) : (X, Y) ⟶ (X', Y'))
  have h₂ : (f ⊗ₘ g) ≫ e.inv.app (X', Y') =
      e.inv.app (X, Y) ≫ T.map (box.map ((f, g) : (X, Y) ⟶ (X', Y'))) :=
    e.inv.naturality ((f, g) : (X, Y) ⟶ (X', Y'))
  have h₃ : g ≫ τ.app Y' = τ.app Y ≫ g ▷ M := τ.naturality g
  rw [h]
  change _ = _ ≫ T.map (box.map ((f, g) : (X, Y) ⟶ (X', Y'))) ▷ M
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← comp_whiskerRight, ← h₂, comp_whiskerRight, tensorHom_def_assoc,
    ← whiskerLeft_comp_assoc, h₃, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
    tensorHom_def f g]
  monoidal

/-- **The tensor product functor `T : A ⊠ A → A` is a tensor functor by the braiding.** There is a
cocontinuous linear functor `T` on the Deligne–Kelly product with `T (X ⊠ Y) ≅ X ⊗ Y`, and it has a
monoidal structure for which this isomorphism is monoidal; here `(X, Y) ↦ X ⊗ Y` is monoidal by the
braiding. -/
theorem exists_tensorFunctor [IsPrTensor k P] {box : A × A ⥤ P} [box.Monoidal]
    (hbox : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    ∃ (T : P ⥤ A) (_ : T.Monoidal) (e : box ⋙ T ≅ tensor A),
      IsCocontinuousLinear k T ∧ NatTrans.IsMonoidal e.hom := by
  have := IsPrTensor.locallyPresentable k (A := A)
  have := hbox.isEquivalence A
  let F := postcompBilinear k A (Functor.curry.obj box) hbox.isCocontinuousBilinear
  let X : (cocontinuousBilinear k A A A).FullSubcategory :=
    ⟨curriedTensor A, (‹IsPrTensor k A›).isCocontinuousBilinear_curriedTensor⟩
  let i := (ObjectProperty.ι _).mapIso (F.objObjPreimageIso X)
  let T := (F.objPreimage X).obj
  let θ (x y : A) : T.obj (box.obj (x, y)) ≅ x ⊗ y := (i.app x).app y
  let e : box ⋙ T ≅ tensor A := NatIso.ofComponents (fun p => θ p.1 p.2) fun {p q} f => by
    have h₁ : T.map (box.map ((f.1, 𝟙 p.2) : p ⟶ (q.1, p.2))) ≫ (θ q.1 p.2).hom =
      (θ p.1 p.2).hom ≫ f.1 ▷ p.2 := congrArg (fun t => t.app p.2) (i.hom.naturality f.1)
    have h₂ : T.map (box.map ((𝟙 q.1, f.2) : (q.1, p.2) ⟶ q)) ≫ (θ q.1 q.2).hom =
      (θ q.1 p.2).hom ≫ q.1 ◁ f.2 := (i.hom.app q.1).naturality f.2
    have hf : f = ((f.1, 𝟙 p.2) : p ⟶ (q.1, p.2)) ≫ ((𝟙 q.1, f.2) : (q.1, p.2) ⟶ q) := by
      ext <;> simp
    change T.map (box.map f) ≫ (θ q.1 q.2).hom = (θ p.1 p.2).hom ≫ (f.1 ⊗ₘ f.2)
    rw [tensorHom_def, ← reassoc_of% h₁, ← h₂, ← T.map_comp_assoc, ← box.map_comp, ← hf]
  obtain ⟨m, hm⟩ := exists_monoidal_isMonoidal k box (tensor A) hbox ‹_› ‹_›
    (F.objPreimage X).property e
  exact ⟨T, m, e, (F.objPreimage X).property, hm⟩

variable [IsLocallyFinitelyPresentable.{u} A]
  (hA : ∀ V : A, IsFinitelyPresentable.{u} V → Nonempty (HasRightDual V))
  (hbox : IsDeligneKellyProduct k (Functor.curry.obj box)) [box.Monoidal] [T.Monoidal]
  (e : box ⋙ T ≅ tensor A) [NatTrans.IsMonoidal e.hom]

include hA hbox e in
/-- **The algebra `T (End_{A ⊠ A}(1))` is a coend algebra** of the braided tensor category `A`. -/
theorem exists_toMon_eq : ∃ F : CoendAlgebra A, F.toMon = T.mapMon.obj (unitEnd T) := by
  obtain ⟨ev, h⟩ := exists_isUnitEnd T
  let E := (unitEnd T).X
  obtain ⟨ι, G, hG, htop⟩ := exists_compact_generators A
  have hs := (isStrongGenerator_of_colimitsClosure_eq_top _
    (colimitsClosure_deligneKelly hbox G G htop htop)).1
  have hsep : ∀ {Z : A} (a b : T.obj E ⟶ Z), (∀ (X V V' : A) [ExactPairing V V']
      (u : box.obj (X, V) ⟶ E), T.map u ≫ a = T.map u ≫ b) → a = b := fun {Z} a b hab => by
    let adj := Adjunction.ofIsLeftAdjoint T
    apply (adj.homEquiv E Z).injective
    refine hs _ _ ?_
    rintro _ ⟨⟨i, j⟩⟩ u
    obtain ⟨_⟩ := hA (G j) (hG j)
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    exact congrArg _ (hab (G i) (G j) (G j)ᘁ u)
  have huniv : ∀ (M : A) (g : ∀ (V : A) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W), fᘁ ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! a : T.obj E ⟶ M, ∀ (V : A) [HasRightDual V], h.leg e V Vᘁ ≫ a = g V := by
    intro M g hg
    obtain ⟨τ, hτ⟩ := exists_natTrans_coaction hA g hg
    obtain ⟨σ, hσ⟩ := exists_natTrans_tensorRight hbox e τ
    have hd : ∀ (V : A) [HasRightDual V],
        h.leg e V Vᘁ ≫ σ.app E ≫ ev ▷ M ≫ (λ_ M).hom = g V := fun V _ =>
      h.leg_desc e σ (g V) (by rw [hσ, hτ])
    refine ⟨_, fun V _ => hd V, fun a ha => h.ext_of_separating e (hsep _ _) fun V V' _ => ?_⟩
    let _ : HasRightDual V := ⟨V'⟩
    exact (ha V).trans (hd V).symm
  have hdin : ∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      fᘁ ▷ V ≫ h.leg e V Vᘁ = Wᘁ ◁ f ≫ h.leg e W Wᘁ := fun V W _ _ f =>
    h.leg_dinatural e f (rightAdjointMate f) (rightAdjointMate_comp_evaluation f)
  have := IsPrTensor.locallyPresentable k (A := A)
  have := fun Y : A => IsPrTensor.preservesColimits_tensorLeft (k := k) Y
  have := fun Y : A => (tensorLeft Y).isLeftAdjoint_of_isLocallyPresentable
  let F := T.mapMon.obj (unitEnd T)
  exact ⟨{
    X := F.X
    ι := fun V _ => h.leg e V Vᘁ
    universal := huniv
    dinatural := hdin
    mul := μ[F.X]
    tensor_ext := tensor_ext_of_universal _ huniv hdin
    mul_ι := fun V W _ _ => h.leg_mul e V Vᘁ W Wᘁ
    one := η[F.X]
    one_eq := h.leg_one e
    one_mul := MonObj.one_mul F.X
    mul_one := MonObj.mul_one F.X
    mul_assoc := MonObj.mul_assoc F.X }, rfl⟩

include hA hbox e in
/-- **The coend algebra of `A` is the algebra `F_A = T (End_{A ⊠ A}(1))`**, up to an isomorphism of
algebras. -/
theorem nonempty_toMon_iso (F : CoendAlgebra A) :
    Nonempty (F.toMon ≅ T.mapMon.obj (unitEnd T)) := by
  obtain ⟨G, hG⟩ := exists_toMon_eq hA hbox e
  exact hG ▸ nonempty_toMon_iso_toMon F G

end Checks.InternalEnd
