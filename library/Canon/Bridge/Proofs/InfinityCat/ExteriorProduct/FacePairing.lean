import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.HomotopyValues
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangePairingUniversal
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# Universal maps out of values of exterior products

Let a family `S` of objects over `[0]` of a bar construction have an equivalence as component in
`B` and a constant dualisable `n` as component in `C`.  A face pair from `S b` to `w`, followed by
a map `w ⟶ v` invertible in `B`, gives a map from the value at `S b` to the value at `v`.  With
base change and the projection formula its transpose is invertible when the map of components in
`C` is universal.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Theorem 4.7.

## Main results

* `InfinityCat.IsExteriorProduct.Operations.isIso_unit_comp_map_of_facePair`.
-/

universe u u₀ v₀ u₁ v₁ u₂ v₂

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal (μ)

namespace InfinityCat.IsExteriorProduct

open functorBar

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}
  {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}

/-- A square of two faces, composed with a map of components. -/
private theorem comp_of_face_square {T : Type*} [Category T] [MonoidalCategory T]
    {y v₀ w v x₀ xw xv s₀ sw sv a e z : T} {c₁ : y ⟶ w} {c₀ : y ⟶ v₀} {Iw : w ⟶ xw ⊗ sw}
    {I₀ : v₀ ⟶ x₀ ⊗ s₀} {Iv : v ⟶ xv ⊗ sv} {R : x₀ ⊗ s₀ ⟶ (xw ⊗ a) ⊗ s₀} {η : a ⊗ s₀ ⟶ e}
    {cz : sw ⟶ z} {d : z ⟶ e} {m : e ⟶ z} {eB : xw ⟶ xv} {eC : sw ⟶ sv} {vε : w ⟶ v}
    (hface : c₁ ≫ Iw ≫ xw ◁ (cz ≫ d) = c₀ ≫ I₀ ≫ R ≫ (α_ _ _ _).hom ≫ xw ◁ η)
    (hd : d ≫ m = 𝟙 z) {ci : z ⟶ sw} (hci : cz ≫ ci = 𝟙 sw)
    (hn : vε ≫ Iv = Iw ≫ (eB ⊗ₘ eC)) {b₀ t : T} (β : b₀ ≅ v₀) [IsIso c₀] {j : b₀ ⟶ t}
    {ψ : t ⟶ v} (hθ : c₀ ≫ β.inv ≫ j ≫ ψ = c₁ ≫ vε) :
    j ≫ ψ ≫ Iv = (β.hom ≫ I₀) ≫ R ≫ (α_ _ _ _).hom ≫ (eB ⊗ₘ (η ≫ m ≫ ci ≫ eC)) := by
  have h : (cz ≫ d) ≫ m ≫ ci ≫ eC = eC := by
    rw [Category.assoc, reassoc_of% hd, reassoc_of% hci]
  refine (cancel_epi β.inv).1 ((cancel_epi c₀).1 ?_)
  rw [Category.assoc β.hom, β.inv_hom_id_assoc, reassoc_of% hθ]
  calc c₁ ≫ vε ≫ Iv = (c₁ ≫ Iw ≫ xw ◁ (cz ≫ d)) ≫ (eB ⊗ₘ (m ≫ ci ≫ eC)) := by
        simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, h,
          hn]
    _ = _ := by
        rw [hface]
        simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- The components in `B` over `[0]`, as objects over `{*, 1}`. -/
noncomputable abbrev fstColours (hf : f ≫ associativeMonoidal B.proj = p) :
    ((truncation 2).obj
        (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex B) :=
  mapHomotopyCategory ((truncation 2).map (fibreFst p f g _)) ⋙
    rightModuleOfFunctor.markedColours hf

/-- The components in `C` over `[0]`, as objects over `{*, 1}`. -/
noncomputable abbrev sndColours (hg : g ≫ associativeMonoidal C.proj = p) :
    ((truncation 2).obj
        (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex C) :=
  mapHomotopyCategory ((truncation 2).map (fibreSnd p f g _)) ⋙
    leftModuleOfFunctor.markedColours hg

namespace Operations

variable (O : Operations P p bf cf) (hbf : IsSymmetricMonoidalFunctor B E bf)
  (hcf : IsSymmetricMonoidalFunctor C E cf)
  (hf : IsMonoidalFunctor p (associativeMonoidal B.proj) f)
  (hg : IsMonoidalFunctor p (associativeMonoidal C.proj) g) (hp : IsCoCartesianFibration p)

include O hp in
/-- **The transpose of the map given by a face pair is invertible.** -/
theorem isIso_unit_comp_map_of_facePair
    [Quasicategory (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})]
    {A₀ : Type u₀} [Category.{v₀} A₀]
    {fA : A₀ ⥤ Colours (isOperatorCategory_homotopyIndex B)}
    {gA : A₀ ⥤ Colours (isOperatorCategory_homotopyIndex C)} {g'} (adjg : gA ⊣ g') {p'}
    (adjp : colourMap hbf ⊣ p') (e : fA ⋙ colourMap hbf ⟶ gA ⋙ colourMap hcf)
    {n n' : Colours (isOperatorCategory_homotopyIndex C)} [ExactPairing n n']
    {B₀ : Type u₁} [Category.{v₁} B₀] {T₀ : Type u₂} [Category.{v₂} T₀] {H : B₀ ⥤ T₀}
    {K : T₀ ⥤ B₀} (adj : H ⊣ K) {J : T₀ ⥤ Colours (isOperatorCategory_homotopyIndex E)}
    [J.IsEquivalence]
    {S : B₀ ⥤ ((truncation 2).obj
      (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})).HomotopyCategory}
    (β : H ⋙ J ≅ S ⋙ valueColours P p) [(S ⋙ fstColours hf.1).IsEquivalence]
    (u : S ⋙ sndColours hg.1 ≅ (Functor.const B₀).obj n)
    {b : B₀} {y : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {w v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    (F : FacePair (barProj f g p) y (S.obj b).as.as w) [IsIso (valueMap P F.face₀)]
    (ε : Edge w v) [IsIso ((rightModuleOfFunctor.markedColours hf.1).map
      (HomotopyCategory.homMk (ε.map (fibreFst p f g _)).toTruncated))]
    (FC : FacePair (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g ≫ p)
      ((fibreSnd p f g _).app _ y) ((fibreSnd p f g _).app _ (S.obj b).as.as)
      ((fibreSnd p f g _).app _ w))
    (hFC₀ : FC.face₀.edge = (F.face₀.map (pullback.snd _ _)).edge)
    (hFC₁ : FC.face₁.edge = (F.face₁.map (pullback.snd _ _)).edge)
    {r : A₀} (i : fA.obj r ≅ (entryColours hf.1).obj
      (HomotopyCategory.mk (rightModuleOfFunctor.entry.app _ ((fibreFst p f g _).app _ y))))
    (i' : gA.obj r ≅ (entryColours hg.1).obj
      (HomotopyCategory.mk (leftModuleOfFunctor.entry.app _ ((fibreSnd p f g _).app _ y))))
    (hi : (colourMap hbf).map i.hom ≫ eqToHom (entry_eq O hbf hcf hf hg y) =
      e.app r ≫ (colourMap hcf).map i'.hom)
    (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r =>
      gA.map z ▷ n ≫ i'.hom ▷ n ≫
        ((entryColours hg.1).obj (HomotopyCategory.mk (leftModuleOfFunctor.entry.app _
          ((fibreSnd p f g _).app _ y)))) ◁ (show n ⟶ (leftModuleOfFunctor.markedColours hg.1).obj
            (HomotopyCategory.mk ((fibreSnd p f g _).app _ (S.obj b).as.as)) from u.inv.app b) ≫
        (leftModuleOfFunctor.actionIso hg hp FC).inv ≫
        (leftModuleOfFunctor.markedColours hg.1).map
          (HomotopyCategory.homMk (ε.map (fibreSnd p f g _)).toTruncated))
    [∀ X, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp e X)]
    [∀ X Y, IsIso (adjp.projectionMap X Y)]
    {t : T₀} (ψ : J.obj t ≅ (assocColours E).obj (HomotopyCategory.mk (P.app _ v.1)))
    (θ : H.obj b ⟶ t)
    (hθ : valueMap P F.face₀ ≫ β.inv.app b ≫ J.map θ ≫ ψ.hom =
      valueMap P F.face₁ ≫
        valueMap P (ε.map (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌)).ι)) :
    IsIso (adj.unit.app b ≫ K.map θ) := by
  obtain ⟨⟨FB, hFB₀, hFB₁⟩, -⟩ := exists_facePair_components hp hf hg F
  refine CategoryTheory.Adjunction.isIso_unit_comp_map_of_faces (n' := n') adjg adjp e adj u
    (E := S ⋙ fstColours hf.1) (J := J)
    (fun z => β.app z ≪≫ valueIso O hbf hcf hf hg (S.obj z).as.as) (fun {z z'} h => ?_) i i'
    (eqToHom (entry_eq O hbf hcf hf hg y)) hi (rightModuleOfFunctor.actionIso hf hp FB)
    (leftModuleOfFunctor.actionIso hg hp FC)
    ((rightModuleOfFunctor.markedColours hf.1).map
      (HomotopyCategory.homMk (ε.map (fibreFst p f g _)).toTruncated))
    ((leftModuleOfFunctor.markedColours hg.1).map
      (HomotopyCategory.homMk (ε.map (fibreSnd p f g _)).toTruncated)) h₀
    (ψ ≪≫ valueIso O hbf hcf hf hg v) θ ?_
  · obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (S.map h)
    refine (β.hom.naturality_assoc h _).trans ?_
    refine (congrArg (β.hom.app z ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    change (valueColours P p).map (S.map h) ≫ _ = _ ≫
      ((colourMap hbf).map ((fstColours hf.1).map (S.map h)) ⊗ₘ
        (colourMap hcf).map ((sndColours hg.1).map (S.map h)))
    rw [← hk]
    exact valueIso_natural O hbf hcf hf hg k
  · exact comp_of_face_square
      (valueIso_face O hbf hcf hf hg hp F FB hFB₀ hFB₁ FC hFC₀ hFC₁)
      (Functor.Monoidal.δ_μ (colourMap hcf) _ _)
      ((colourMap hcf).mapIso (leftModuleOfFunctor.actionIso hg hp FC)).hom_inv_id
      (valueIso_natural O hbf hcf hf hg ε) (β.app b) hθ

end Operations

end InfinityCat.IsExteriorProduct
