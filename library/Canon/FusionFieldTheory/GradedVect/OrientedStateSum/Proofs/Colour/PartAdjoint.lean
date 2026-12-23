/-
Cells of a part over adjoint bimodule functors are those of adjoint 2-morphisms.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionValues
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLower
import Canon.FusionFieldTheory.Proofs.Boundary.DescentLabels
import Canon.FusionFieldTheory.Proofs.Boundary.PartAdjointArrows

/-!
# Adjoint functors in a part

Two cells back and forth between 1-morphisms of the model of a part, whose images are conjugates,
by invertible 1-morphisms at the ends, of adjoint bimodule functors between semisimple bimodule
categories, are the cells of two 2-morphisms of the part, moved by invertible 1-morphisms, and
these 2-morphisms are adjoint: the part is full and faithful on 2-morphisms and higher ones, so
the transfer of bimodule functors to its arrows carries the adjunction.

## Main results

* `FusionFieldTheory.Colour.exists_adjunction_arrows`: **adjoint 2-morphisms of the part.**
* `FusionFieldTheory.Colour.exists_adjunction_arrows_conj`: for a conjugated reading.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (TCReading labelReading arr pt HasEdgesIn EdgeClasses)
open FusionFieldTheory.Extension (partPoint modelArrows modelLabels labelArrow targetMap modelMap
  conjugateEndsIso comp_conjugateEndsIso_conj_iff isEquivalence_precomp_postcomp)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

section Transfer

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C E : FinTensorCat.{0, 0, 1} k} (hsC : IsSeparable k C.carrier)
  (hsE : IsSeparable k E.carrier) {c₀ c₁ : FinBimodCat k C E} [IsSemisimple c₀.carrier]
  [IsSemisimple c₁.carrier] {p : c₀ ⟶ c₁} {l : c₁ ⟶ c₀} (adj : Bicategory.Adjunction p l)
  {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  (ψ : X ⟶ oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj E)) {u v : X.Obj}
  (hψ : ∀ f g, (hoCat.map (homSpaceMapOfEq ψ (x := f) (y := g) rfl rfl)).IsEquivalence)
  (e₀ : hoCat.mk (objMap ψ u) ≅ hoCat.mk (P.one c₀))
  (e₁ : hoCat.mk (objMap ψ v) ≅ hoCat.mk (P.one c₁))
  {d : (X.homSpace u v).Obj} {e : (X.homSpace v u).Obj}

include hsC hsE adj hψ in
/-- Arrows with the classes of adjoint functors at a space of arrows equivalent to that of the
presentation are adjoint. -/
theorem nonempty_adjunction_arr_of_classes
    (h₁ : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) d) ≫ e₁.hom =
      e₀.hom ≫ hoCat.homMk (P.two p))
    (h₂ : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) e) ≫ e₀.hom =
      e₁.hom ≫ hoCat.homMk (P.two l)) :
    Nonempty (Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX e)) := by
  let q : Fin 2 → FinBimodCat k C E := ![c₀, c₁]
  let x : Fin 2 → X.Obj := ![u, v]
  let es : ∀ i, hoCat.mk (objMap ψ (x i)) ≅ hoCat.mk (P.one (q i)) :=
    Fin.cases e₀ (Fin.cases e₁ fun i => i.elim0)
  have := fun i j => hψ (x i) (x j)
  obtain ⟨Φ, hΦ⟩ := Boundary.exists_transfer_labels P hX ψ (q := q) (x := x) es
  obtain ⟨id⟩ := hΦ (i := 0) (j := 1) p d h₁
  obtain ⟨ie⟩ := hΦ (i := 1) (j := 0) l e h₂
  have : ∀ i, IsSemisimple (q i).carrier := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have : ∀ i j, Limits.HasKernels (q i ⟶ q j) := fun i j => Dualizable.hasKernels_hom hsC hsE
  have : ∀ i j, SplitMonoCategory (q i ⟶ q j) := fun i j =>
    Dualizable.splitMonoCategory_hom hsC hsE
  obtain ⟨t⟩ := Φ.nonempty_adjunction
    (fun i j => (Dualizable.exists_simpleBasis_functorCategory hsC hsE).some) (i₀ := 0) (j₀ := 1)
    (fun y a => FinBimodCat.exists_leftAdjoint_of_isSemisimple _) adj
  exact ⟨Canon.BicatAdjunction.ofIsoRight (t.ofIsoLeft id) ie⟩

end Transfer

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {C E : FinTensorCat.{0, 0, 1} k} (hsC : IsSeparable k C.carrier) (hsE : IsSeparable k E.carrier)
  {a b : LabelBicat hM oneLabel} {c₀ c₁ : FinBimodCat k C E} [IsSemisimple c₀.carrier]
  [IsSemisimple c₁.carrier] {p : c₀ ⟶ c₁} {l : c₁ ⟶ c₀} (adj : Bicategory.Adjunction p l)
  {f g : a ⟶ b} (Pf : f ⟶ g) (Rf : g ⟶ f)

include hι hD hsC hsE adj in
/-- **Adjoint functors are adjoint 2-morphisms of the part.** Cells over the conjugates of adjoint
bimodule functors are the cells of adjoint 2-morphisms of the part, moved to their ends. -/
theorem exists_adjunction_arrows
    {E₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a ⟶
      (toModelReading hN (labelReading P hA₂)).pt C}
    {E₁ : (toModelReading hN (labelReading P hA₂)).pt E ⟶
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b}
    (h₀ : IsInvertible E₀) (h₁ : IsInvertible E₁)
    (j₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f ≅
      (E₀ ≫ (toModelReading hN (labelReading P hA₂)).one c₀) ≫ E₁)
    (j₁ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map g ≅
      (E₀ ≫ (toModelReading hN (labelReading P hA₂)).one c₁) ≫ E₁)
    (hP : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ Pf ≫
        j₁.hom = j₀.hom ≫ (E₀ ◁ (toModelReading hN (labelReading P hA₂)).two p) ▷ E₁)
    (hR : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ Rf ≫
        j₀.hom = j₁.hom ≫ (E₀ ◁ (toModelReading hN (labelReading P hA₂)).two l) ▷ E₁) :
    ∃ (x y : (D.obj oneLabel).Obj) (Q₀ : a ⟶ partPoint hC hM x) (Q₁ : partPoint hC hM y ⟶ b)
      (Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (partPoint hC hM x ⟶ partPoint hC hM y))
      (u v : ((D.obj oneLabel).homSpace x y).Obj)
      (i : (Q₀ ≫ Ψ.obj (hoCat.mk u)) ≫ Q₁ ≅ f) (j : (Q₀ ≫ Ψ.obj (hoCat.mk v)) ≫ Q₁ ≅ g)
      (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj)
      (e : (((D.obj oneLabel).homSpace x y).homSpace v u).Obj),
      IsInvertible Q₀ ∧ IsInvertible Q₁ ∧
      (∀ {u v} (q : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hM (Ψ.map (hoCat.homMk q)) =
          (labelArrow D (appendObj ⦋0⦌ _ q)).map (modelLabels D)) ∧
      (Q₀ ◁ Ψ.map (hoCat.homMk d)) ▷ Q₁ ≫ j.hom = i.hom ≫ Pf ∧
      (Q₀ ◁ Ψ.map (hoCat.homMk e)) ▷ Q₁ ≫ i.hom = j.hom ≫ Rf ∧
      Extension.HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y) d e := by
  obtain ⟨x, y, hx, hy, Q₀, Q₁, Ψ, hQ₀, hQ₁, hfull, hess, hΨ, ⟨χ⟩⟩ :=
    Extension.exists_partLabels P hι hD hC h₀ h₁
  let L := Ψ ⋙ Bicategory.precomp (partPoint hC hM y) Q₀ ⋙ Bicategory.postcomp a Q₁
  obtain ⟨u', ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := L) f
  obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 u'
  obtain ⟨v', ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := L) g
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 v'
  have hX := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y
  obtain ⟨d', hd'⟩ := L.map_surjective (i.hom ≫ Pf ≫ j.inv)
  obtain ⟨d, rfl⟩ := exists_homMk_eq hX d'
  obtain ⟨e', he'⟩ := L.map_surjective (j.hom ≫ Rf ≫ i.inv)
  obtain ⟨e, rfl⟩ := exists_homMk_eq hX e'
  have hd : L.map (hoCat.homMk d) ≫ j.hom = i.hom ≫ Pf := by simp [hd']
  have he : L.map (hoCat.homMk e) ≫ i.hom = j.hom ≫ Rf := by simp [he']
  -- the classes in the presented space
  let ψ := homSpaceMapOfEq (ι.app oneLabel) hx hy
  let W := modelArrows P hA₂ hN (P.obj C) (P.obj E) ⋙ Bicategory.precomp _ E₀ ⋙
    Bicategory.postcomp _ E₁
  have : W.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
    (isEquivalence_precomp_postcomp h₀ h₁)
  obtain ⟨ε₀, hε₀⟩ := Extension.exists_iso_map_over χ i (y := hoCat.mk (P.one c₀)) j₀
  obtain ⟨ε₁, hε₁⟩ := Extension.exists_iso_map_over χ j (y := hoCat.mk (P.one c₁)) j₁
  have h1 : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) d) ≫ ε₁.hom =
      ε₀.hom ≫ hoCat.homMk (P.two p) :=
    (Extension.homMk_comp_eq_iff_over ψ χ hε₀ hε₁ d hd _).2 hP
  have h2 : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) e) ≫ ε₀.hom =
      ε₁.hom ≫ hoCat.homMk (P.two l) :=
    (Extension.homMk_comp_eq_iff_over ψ χ hε₁ hε₀ e he _).2 hR
  -- the transfer at the two labels
  have : ∀ f g, (hoCat.map (homSpaceMapOfEq ψ (x := f) (y := g) rfl rfl)).IsEquivalence :=
    fun f g ↦
      have := isIso_twoHom_part hι hx hy (u := f) (v := g) rfl rfl
      (isEquivalence_and_discrete_iff (isCompleteNFoldSegal_homSpace hX _ _)
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C E) _ _) _
          fun K ↦ isWeakEquivalence_of_isIso _).1
  exact ⟨x, y, Q₀, Q₁, Ψ, u, v, i, j, d, e, hQ₀, hQ₁, hΨ, hd, he,
    nonempty_adjunction_arr_of_classes P hsC hsE adj hX ψ this ε₀ ε₁ h1 h2⟩

include hι hD hsC hsE adj in
/-- **Adjoint functors read by a conjugated reading.** -/
theorem exists_adjunction_arrows_conj {z : FinTensorCat.{0, 0, 1} k → LabelBicat hN oneLabel}
    (eR : ∀ C, Bicategory.Equivalence ((toModelReading hN (labelReading P hA₂)).pt C) (z C))
    (e₀ : Bicategory.Equivalence
      ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a) (z C))
    (e₁ : Bicategory.Equivalence
      ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (z E))
    (j₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f ≅
      (e₀.hom ≫ ((toModelReading hN (labelReading P hA₂)).conj eR).one c₀) ≫ e₁.inv)
    (j₁ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map g ≅
      (e₀.hom ≫ ((toModelReading hN (labelReading P hA₂)).conj eR).one c₁) ≫ e₁.inv)
    (hP : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ Pf ≫
        j₁.hom = j₀.hom ≫
          (e₀.hom ◁ ((toModelReading hN (labelReading P hA₂)).conj eR).two p) ▷ e₁.inv)
    (hR : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ Rf ≫
        j₀.hom = j₁.hom ≫
          (e₀.hom ◁ ((toModelReading hN (labelReading P hA₂)).conj eR).two l) ▷ e₁.inv) :
    ∃ (x y : (D.obj oneLabel).Obj) (Q₀ : a ⟶ partPoint hC hM x) (Q₁ : partPoint hC hM y ⟶ b)
      (Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (partPoint hC hM x ⟶ partPoint hC hM y))
      (u v : ((D.obj oneLabel).homSpace x y).Obj)
      (i : (Q₀ ≫ Ψ.obj (hoCat.mk u)) ≫ Q₁ ≅ f) (j : (Q₀ ≫ Ψ.obj (hoCat.mk v)) ≫ Q₁ ≅ g)
      (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj)
      (e : (((D.obj oneLabel).homSpace x y).homSpace v u).Obj),
      IsInvertible Q₀ ∧ IsInvertible Q₁ ∧
      (∀ {u v} (q : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hM (Ψ.map (hoCat.homMk q)) =
          (labelArrow D (appendObj ⦋0⦌ _ q)).map (modelLabels D)) ∧
      (Q₀ ◁ Ψ.map (hoCat.homMk d)) ▷ Q₁ ≫ j.hom = i.hom ≫ Pf ∧
      (Q₀ ◁ Ψ.map (hoCat.homMk e)) ▷ Q₁ ≫ i.hom = j.hom ≫ Rf ∧
      Extension.HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y) d e :=
  exists_adjunction_arrows P hι hD hC hsC hsE adj Pf Rf
    (IsInvertible.comp (isInvertible_iff_exists_equivalence.2 ⟨e₀, rfl⟩)
      ⟨(eR C).hom, ⟨(eR C).counit.symm⟩, ⟨(eR C).unit.symm⟩⟩)
    (IsInvertible.comp (isInvertible_iff_exists_equivalence.2 ⟨eR E, rfl⟩)
      ⟨e₁.hom, ⟨e₁.counit.symm⟩, ⟨e₁.unit.symm⟩⟩)
    (j₀ ≪≫ conjugateEndsIso e₀ e₁ (eR C) (eR E) ((toModelReading hN (labelReading P hA₂)).one c₀))
    (j₁ ≪≫ conjugateEndsIso e₀ e₁ (eR C) (eR E) ((toModelReading hN (labelReading P hA₂)).one c₁))
    ((comp_conjugateEndsIso_conj_iff (toModelReading hN (labelReading P hA₂)) eR e₀ e₁ j₀ j₁
      _ p).2 hP)
    ((comp_conjugateEndsIso_conj_iff (toModelReading hN (labelReading P hA₂)) eR e₀ e₁ j₁ j₀
      _ l).2 hR)

end FusionFieldTheory.Colour
