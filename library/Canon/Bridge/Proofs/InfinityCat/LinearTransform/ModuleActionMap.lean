import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# The action under a change of symmetric monoidal infinity-category

Let `f : C ⟶ D` be a symmetric monoidal functor and `φ` a map from `C` to `D`, as tensored over
`A`, with the arrows of `C` carried along `f`.  In homotopy categories `φ` on marked objects is
the monoidal functor of `f`, and the action at the image of a face pair is the image of the
action, followed by the comparison of tensor products.

See more: Lurie, *Higher algebra*, Example 4.2.2.4.

## Main results

* `InfinityCat.leftModuleOfFunctor.markedColours_comp_colourMap`: marked objects.
* `InfinityCat.leftModuleOfFunctor.colourMap_actionIso`: the action at an image.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

/-- Tensor triples with equal vertices and edges have the same isomorphism. -/
theorem Operators.tripleIso_congr {C : SymmetricMonoidalInfinityCategory.{u}} {x x' : C.total _⦋0⦌}
    {a b w a' b' w' : (underlying C.proj : SSet.{u}) _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
    {t : Edge x w.1} {r₀' : Edge x' a'.1} {r₁' : Edge x' b'.1} {t' : Edge x' w'.1}
    (h : C.IsTensorTriple r₀ r₁ t) (h' : C.IsTensorTriple r₀' r₁' t')
    (e₀ : r₀.edge = r₀'.edge) (e₁ : r₁.edge = r₁'.edge) (e : t.edge = t'.edge) :
    ∃ ha hb hw, eqToHom hw ≫ (tripleIso h').hom =
      (tripleIso h).hom ≫
        ((eqToHom ha : colourAt C a ⟶ colourAt C a') ⊗ₘ
          (eqToHom hb : colourAt C b ⟶ colourAt C b')) := by
  obtain rfl : x = x' := r₀.src_eq.symm.trans ((congrArg _ e₀).trans r₀'.src_eq)
  obtain rfl : a = a' := Subtype.ext (r₀.tgt_eq.symm.trans ((congrArg _ e₀).trans r₀'.tgt_eq))
  obtain rfl : b = b' := Subtype.ext (r₁.tgt_eq.symm.trans ((congrArg _ e₁).trans r₁'.tgt_eq))
  obtain rfl : w = w' := Subtype.ext (t.tgt_eq.symm.trans ((congrArg _ e).trans t'.tgt_eq))
  obtain rfl := Edge.ext e₀
  obtain rfl := Edge.ext e₁
  obtain rfl := Edge.ext e
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.comp_id]

namespace leftModuleOfFunctor

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {g' : A ⟶ associativeMonoidalTotal C.proj} {g : A ⟶ associativeMonoidalTotal D.proj}
  {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
  {h : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj}
  (hhf : h ≫ pullback.fst D.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ f)
  {φ : leftModuleOfFunctor (associativeMonoidal C.proj) g' ⟶
    leftModuleOfFunctor (associativeMonoidal D.proj) g}
  (hφ : φ ≫ toAlgebra (associativeMonoidal D.proj) g = toAlgebra (associativeMonoidal C.proj) g')
  (hφa : φ ≫ arrow (associativeMonoidal D.proj) g =
    arrow (associativeMonoidal C.proj) g' ≫ (ihom (Δ[1] : SSet.{u})).map h)

include hφ in
/-- A map of modules lies over the base. -/
theorem map_comp_base : φ ≫ toAlgebra (associativeMonoidal D.proj) g ≫ p =
    toAlgebra (associativeMonoidal C.proj) g' ≫ p := by
  rw [← Category.assoc, hφ]

include hhf hφa in
/-- The marked families of an image are the images of the marked families. -/
theorem source_map_fst :
    φ ≫ source (associativeMonoidal D.proj) g ≫ pullback.fst D.proj (NDelta.cut 1) =
      source (associativeMonoidal C.proj) g' ≫ pullback.fst C.proj (NDelta.cut 1) ≫ f := by
  rw [← hhf]
  have := congrArg (· ≫ arrowEnd _ 0 ≫ pullback.fst D.proj (NDelta.cut 1)) hφa
  simp only [Category.assoc, reassoc_of% map_arrowEnd] at this
  exact this

include hhf hφa in
/-- The image on marked objects is the monoidal functor of `f`. -/
theorem markedColours_comp_colourMap (hg' : g' ≫ associativeMonoidal C.proj = p)
    (hg : g ≫ associativeMonoidal D.proj = p) :
    markedColours hg' ⋙ colourMap hf =
      mapHomotopyCategory ((truncation 2).map
          (fibreMap φ (map_comp_base hφ) (NDelta.pt fun _ => ⦋0⦌))) ⋙ markedColours hg := by
  have hs := source_map_fst hhf hφa
  refine HomotopyCategory.functor_ext
    (fun x => Subtype.ext (congrArg (fun ψ : leftModuleOfFunctor _ g' ⟶ D.total =>
      HomotopyCategory.mk (V := (truncation 2).obj D.total) (ψ.app _ x.1)) hs).symm)
    fun x y e => ?_
  let e' : Edge (X := (tensoredUnderlying p
    (toAlgebra (associativeMonoidal C.proj) g') : SSet.{u})) x y := Edge.ofTruncated e
  refine Subtype.ext (Eq.trans ?_ (transport_colour_val D _ _ _).symm)
  exact (TwoCells.eqToHom_homMk_eqToHom (E := D.total)
    ((((e'.map (fibreMap φ (map_comp_base hφ) (NDelta.pt fun _ => ⦋0⦌))).map
      (fibreSource hg 0)).map (associativeUnderlying D.proj)).map
        (underlying D.proj).ι).toTruncated
    ((((e'.map (fibreSource hg' 0)).map (associativeUnderlying C.proj)).map
      (underlying C.proj).ι).map f).toTruncated
    (congrArg (fun ψ : leftModuleOfFunctor _ g' ⟶ D.total =>
      ψ.app _ e'.edge.1) hs) _ _).symm

include hhf hφa in
/-- **The action at an image** is the image of the action, followed by the comparison of tensor
products. -/
theorem colourMap_actionIso (hp : IsCoCartesianFibration p)
    (hg' : IsMonoidalFunctor p (associativeMonoidal C.proj) g')
    (hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g)
    (hφc : ∀ e, IsCoCartesianEdge (toAlgebra (associativeMonoidal C.proj) g' ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal D.proj) g ≫ p) (φ.app _ e))
    {y : (fibre (toAlgebra (associativeMonoidal C.proj) g' ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying p (toAlgebra (associativeMonoidal C.proj) g') : SSet.{u}) _⦋0⦌}
    (F : FacePair (toAlgebra (associativeMonoidal C.proj) g' ≫ p) y v₀ v₁) :
    ∃ ha hb hw, (colourMap hf).map (actionIso hg' hp F).hom ≫
        (Functor.Monoidal.μIso (colourMap hf) _ _).inv ≫
          ((eqToHom ha : (colourMap hf).obj ((entryColours hg'.1).obj
              (HomotopyCategory.mk (entry.app _ y))) ⟶ (entryColours hg.1).obj
              (HomotopyCategory.mk (entry.app _ ((fibreMap φ (map_comp_base hφ) _).app _ y)))) ⊗ₘ
            (eqToHom hb : (colourMap hf).obj ((markedColours hg'.1).obj
                (HomotopyCategory.mk v₀)) ⟶ (markedColours hg.1).obj
                (HomotopyCategory.mk ((fibreMap φ (map_comp_base hφ) _).app _ v₀)))) =
      (eqToHom hw : (colourMap hf).obj ((markedColours hg'.1).obj (HomotopyCategory.mk v₁)) ⟶
          (markedColours hg.1).obj
            (HomotopyCategory.mk ((fibreMap φ (map_comp_base hφ) _).app _ v₁))) ≫
        (actionIso hg hp (F.map φ (map_comp_base hφ) hφc)).hom := by
  have hs := source_map_fst hhf hφa
  have h₀ := isTensorTriple hg' hp F
  have e₀ : (((F.face₀.map (source (associativeMonoidal C.proj) g')).map
      (pullback.fst C.proj (NDelta.cut 1))).map f).edge =
      (((F.map φ (map_comp_base hφ) hφc).face₀.map (source (associativeMonoidal D.proj) g)).map
        (pullback.fst D.proj (NDelta.cut 1))).edge :=
    (congrArg (fun ψ : leftModuleOfFunctor _ g' ⟶ D.total => ψ.app _ F.face₀.edge) hs).symm
  have e₁ : (((F.face₁.map (source (associativeMonoidal C.proj) g')).map
      (pullback.fst C.proj (NDelta.cut 1))).map f).edge =
      (((F.map φ (map_comp_base hφ) hφc).face₁.map (source (associativeMonoidal D.proj) g)).map
        (pullback.fst D.proj (NDelta.cut 1))).edge :=
    (congrArg (fun ψ : leftModuleOfFunctor _ g' ⟶ D.total => ψ.app _ F.face₁.edge) hs).symm
  have eₐ : (((entryEdge y).map (pullback.fst C.proj (NDelta.cut 1))).map f).edge =
      ((entryEdge ((fibreMap φ (map_comp_base hφ) _).app _ y)).map
        (pullback.fst D.proj (NDelta.cut 1))).edge := by
    change f.app _ ((pullback.fst C.proj (NDelta.cut 1)).app _ (arrowOf _).edge) =
      (pullback.fst D.proj (NDelta.cut 1)).app _ (arrowOf _).edge
    refine (congrArg (fun ψ : associativeMonoidalTotal C.proj ⟶ D.total => ψ.app _ _)
      hhf).symm.trans ?_
    refine congrArg ((pullback.fst D.proj (NDelta.cut 1)).app _) ?_
    refine (congrArg (h.app _) (arrowOf_edge _)).trans (Eq.trans ?_ (arrowOf_edge _).symm)
    refine (ihomEdge_ihomMap h _).symm.trans (congrArg ihomEdge ?_)
    exact (congrArg (fun ψ : leftModuleOfFunctor _ g' ⟶ (ihom (Δ[1] : SSet.{u})).obj _ =>
      ψ.app _ y.1) hφa).symm
  obtain ⟨ha, hb, hw, e⟩ := tripleIso_congr (C := D)
    (a := (underlyingMap f hf.1).app _ ((associativeUnderlying C.proj).app _
      ((fibreMap g' hg'.1 (NDelta.corolla 1)).app _ (entry.app _ y))))
    (b := (underlyingMap f hf.1).app _ ((associativeUnderlying C.proj).app _
      ((fibreSource hg'.1 0).app _ v₀)))
    (w := (underlyingMap f hf.1).app _ ((associativeUnderlying C.proj).app _
      ((fibreSource hg'.1 0).app _ v₁)))
    (a' := (associativeUnderlying D.proj).app _ ((fibreMap g hg.1 (NDelta.corolla 1)).app _
      (entry.app _ ((fibreMap φ (map_comp_base hφ) _).app _ y))))
    (b' := (associativeUnderlying D.proj).app _ ((fibreSource hg.1 0).app _
      ((fibreMap φ (map_comp_base hφ) _).app _ v₀)))
    (w' := (associativeUnderlying D.proj).app _ ((fibreSource hg.1 0).app _
      ((fibreMap φ (map_comp_base hφ) _).app _ v₁)))
    (isTensorTriple_map hf h₀) (isTensorTriple hg hp (F.map φ (map_comp_base hφ) hφc))
    eₐ e₀ e₁
  refine ⟨ha, hb, hw, ?_⟩
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans e.symm
  exact (Iso.comp_inv_eq _).2 (tripleIso_map hf h₀).symm

end leftModuleOfFunctor

end InfinityCat
