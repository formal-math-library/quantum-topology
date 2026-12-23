/-
The homology of a link diagram and of the diagram with components run through backwards.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.BarNatan.BracketHom
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.Flip.Record
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Flipped components and homology

Running components of a link diagram backwards leaves its cube unchanged and moves the degrees of
its bracket by the change of the number of negative crossings.  So the homology is the same up to
that shift, and chain maps with the same entries up to a factor act alike.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.flipComplexIso`: the bracket of the flipped record is the
  shifted bracket.
* `BarNatan.OrientedTangleDiagram.flipHomologyIso`: the isomorphism of homologies.
* `BarNatan.OrientedTangleDiagram.homology_map_flip_comp`: its naturality in chain maps given by
  entries.
-/

noncomputable section

open CategoryTheory

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
  (he : IsCommCube e) (lo : LinearOrder ι) (so' so : LinearOrder (ι → Bool))
  {n' n k : ℤ} (h : n' = n + k)

/-- The formal complex of a cube, with another listing of the states and another height shift, is
the shifted formal complex. -/
def cubeComplexRegradeIso :
    cubeComplex e he lo so' n' ≅ (cubeComplex e he lo so n)⟦k⟧ :=
  eqToIso (by rw [h]) ≪≫
    cubeComplexIso e he lo lo so' so (n + k) (fun _ => 1) (fun _ => one_mul 1) (fun _ _ _ => rfl)
      ≪≫ cubeComplexShiftIso e he lo so n k

/-- In each degree it is a signed matrix of the identity. -/
theorem cubeComplexRegradeIso_hom_f (j : ℤ) :
    (cubeComplexRegradeIso e he lo so' so h).hom.f j =
      cubeShiftSign k j • cubeMatrix (cubeDelta X) so' n' j so n (j + k) := by
  subst h
  unfold cubeComplexRegradeIso
  rw [eqToIso_refl, Iso.refl_trans]
  change cubeMatrix (fun s t => (1 : ℤ) • cubeDelta X s t) so' (n + k) j so (n + k) j ≫
    (cubeShiftSign k j • cubeMatrix (cubeDelta X) so (n + k) j so n (j + k)) = _
  rw [← cubeMatrix_zsmul, one_smul, Preadditive.comp_zsmul,
    cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _ (fun _ hs => hs)]

end Cube

/-- The isomorphism with the shifted complex is natural in chain maps given by their entries. -/
theorem cubeComplexHom_comp_regradeIso {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', Y s ⟶ Y s'} (he : IsCommCube e) (he' : IsCommCube e') (lo : LinearOrder ι)
    (lo' : LinearOrder ι') (so₁ so₀ : LinearOrder (ι → Bool))
    (so₁' so₀' : LinearOrder (ι' → Bool)) {n₁ n₀ n₁' n₀' k : ℤ} (hn : n₁ = n₀ + k)
    (hn' : n₁' = n₀' + k) {m m' : ∀ s t, X s ⟶ Y t} {ε : ℤ} (h : ∀ s t, m' s t = ε • m s t)
    (hm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι n₀ j, ∀ t ∈ cubeLayer ι' n₀' (j + 1),
      ∑ t', m s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t)
    (hm' : ∀ j : ℤ, ∀ s ∈ cubeLayer ι n₁ j, ∀ t ∈ cubeLayer ι' n₁' (j + 1),
      ∑ t', m' s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m' s' t) :
    cubeComplexHom he he' lo so₁ n₁ lo' so₁' n₁' m' hm' ≫
        (cubeComplexRegradeIso e' he' lo' so₁' so₀' hn').hom =
      ε • ((cubeComplexRegradeIso e he lo so₁ so₀ hn).hom ≫
        (cubeComplexHom he he' lo so₀ n₀ lo' so₀' n₀' m hm)⟦k⟧' ) := by
  ext1 j
  rw [HomologicalComplex.zsmul_f_apply, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    cubeComplexRegradeIso_hom_f, cubeComplexRegradeIso_hom_f]
  change cubeMatrix m' so₁ n₁ j so₁' n₁' j ≫
      (cubeShiftSign k j • cubeMatrix (cubeDelta Y) so₁' n₁' j so₀' n₀' (j + k)) =
    ε • ((cubeShiftSign k j • cubeMatrix (cubeDelta X) so₁ n₁ j so₀ n₀ (j + k)) ≫
      cubeMatrix m so₀ n₀ (j + k) so₀' n₀' (j + k))
  rw [show m' = fun s t => ε • m s t from funext₂ h, ← cubeMatrix_zsmul, Preadditive.zsmul_comp,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    cubeMatrix_comp_cubeDelta _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega),
    cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega)]

/-- A square of chain maps stays one between equalities of objects. -/
private theorem eqToHom_square (T : C ⥤ C) [T.Additive] {K₁ C₁ L₁ D₁ K₀ C₀ L₀ D₀ : C}
    (a : K₁ = C₁) (b : L₁ = D₁) (c : K₀ = C₀) (d : L₀ = D₀) (ψ' : C₁ ⟶ D₁) (ψ : C₀ ⟶ D₀)
    (RX : C₁ ≅ T.obj C₀) (RY : D₁ ≅ T.obj D₀) {ε : ℤ}
    (h : ψ' ≫ RY.hom = ε • (RX.hom ≫ T.map ψ)) :
    (eqToHom a ≫ ψ' ≫ eqToHom b.symm) ≫ (eqToIso b ≪≫ RY ≪≫ T.mapIso (eqToIso d.symm)).hom =
      ε • ((eqToIso a ≪≫ RX ≪≫ T.mapIso (eqToIso c.symm)).hom ≫
        T.map (eqToHom c ≫ ψ ≫ eqToHom d.symm)) := by
  subst a b c d
  simpa using h

/-- A square of maps goes through an additive functor and two natural isomorphisms. -/
private theorem functor_square {D A : Type*} [Category D] [Preadditive D] [Category A]
    [Preadditive A] (G : C ⥤ D) [G.Additive] (T : C ⥤ C) (T' : D ⥤ D) (c : T ⋙ G ≅ G ⋙ T')
    (H H' : D ⥤ A) [H.Additive] (S : T' ⋙ H ≅ H') {K₁ L₁ K₀ L₀ : C} (iX : K₁ ≅ T.obj K₀)
    (iY : L₁ ≅ T.obj L₀) (φ' : K₁ ⟶ L₁) (φ : K₀ ⟶ L₀) {ε : ℤ}
    (h : φ' ≫ iY.hom = ε • (iX.hom ≫ T.map φ)) :
    H.map (G.map φ') ≫ (H.mapIso (G.mapIso iY ≪≫ c.app L₀) ≪≫ S.app (G.obj L₀)).hom =
      ε • ((H.mapIso (G.mapIso iX ≪≫ c.app K₀) ≪≫ S.app (G.obj K₀)).hom ≫ H'.map (G.map φ)) := by
  have hc : G.map (T.map φ) ≫ c.hom.app L₀ = c.hom.app K₀ ≫ T'.map (G.map φ) :=
    c.hom.naturality φ
  have hS : H.map (T'.map (G.map φ)) ≫ S.hom.app (G.obj L₀) =
      S.hom.app (G.obj K₀) ≫ H'.map (G.map φ) :=
    S.hom.naturality (G.map φ)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← H.map_comp_assoc, ← G.map_comp, h, G.map_zsmul, H.map_zsmul, Preadditive.zsmul_comp,
    G.map_comp, H.map_comp, Category.assoc, ← H.map_comp_assoc (G.map (T.map φ)), hc,
    H.map_comp_assoc, hS]

namespace OrientedTangleDiagram

variable (X : OrientedTangleDiagram []) (f : X.Flip) {k : ℤ}

/-- The bracket of the record with flipped components is the shifted bracket of the record. -/
def flipComplexIso (so' : LinearOrder (X.flip f).State) (so : LinearOrder X.State)
    (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k) :
    ((toKob 0).obj (khovanovBracket (X.flip f) inferInstance so')).obj ≅
      (((toKob 0).obj (khovanovBracket X inferInstance so)).obj)⟦k⟧ :=
  eqToIso (toKob_obj_khovanovBracket_obj (X.flip f) inferInstance so') ≪≫
    cubeComplexRegradeIso X.cubeEdgeMap
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1 inferInstance so'
      so h ≪≫
    (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k).mapIso
      (eqToIso (toKob_obj_khovanovBracket_obj X inferInstance so).symm)

variable {X} {Y : OrientedTangleDiagram []}

/-- The isomorphism of brackets is natural in chain maps given by their entries. -/
theorem bracketMap_flip_comp (g : Y.Flip) (soX' : LinearOrder (X.flip f).State)
    (soX : LinearOrder X.State) (soY' : LinearOrder (Y.flip g).State) (soY : LinearOrder Y.State)
    (hX : ((X.flip f).numNegative : ℤ) = X.numNegative + k)
    (hY : ((Y.flip g).numNegative : ℤ) = Y.numNegative + k)
    {m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {m' : ∀ (a : (X.flip f).State) (a' : (Y.flip g).State),
      Cob3l.of ((X.flip f).smoothing a) ⟶ Cob3l.of ((Y.flip g).smoothing a')}
    {ε : ℤ} (h : ∀ a a', m' a a' = ε • m a a') (hm : IsChainMap X Y m)
    (hm' : IsChainMap (X.flip f) (Y.flip g) m') :
    (bracketMap (X.flip f) (Y.flip g) soX' soY' m' hm').hom ≫
        (Y.flipComplexIso g soY' soY hY).hom =
      ε • ((X.flipComplexIso f soX' soX hX).hom ≫ (bracketMap X Y soX soY m hm).hom⟦k⟧' ) := by
  exact eqToHom_square (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k)
    (toKob_obj_khovanovBracket_obj (X.flip f) inferInstance soX')
    (toKob_obj_khovanovBracket_obj (Y.flip g) inferInstance soY')
    (toKob_obj_khovanovBracket_obj X inferInstance soX)
    (toKob_obj_khovanovBracket_obj Y inferInstance soY) _ _ _ _
    (cubeComplexHom_comp_regradeIso
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable Y.toTangleDiagram).1
      inferInstance inferInstance soX' soX soY' soY hX hY h hm hm')

section Homology

variable {A : Type*} [Category A] [Abelian A] (F : Cob3l 0 ⥤ A) [F.Additive]

/-- The homology of the record with flipped components in degree `r` is that of the record in
degree `k + r`. -/
def flipHomologyIso (so' : LinearOrder (X.flip f).State) (so : LinearOrder X.State)
    (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k) (r r' : ℤ) (hr : k + r = r') :
    (homology F r).obj ⟨(toKob 0).obj (khovanovBracket (X.flip f) inferInstance so')⟩ ≅
      (homology F r').obj ⟨(toKob 0).obj (khovanovBracket X inferInstance so)⟩ :=
  haveI : Limits.HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  let G := (matLift F).mapHomologicalComplex (ComplexShape.up ℤ)
  (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).mapIso
      (G.mapIso (X.flipComplexIso f so' so h) ≪≫ (G.commShiftIso k).app _) ≪≫
    (CochainComplex.ShiftSequence.shiftIso A k r r' hr).app _

/-- Chain maps with the same entries up to a factor act on the homologies of the records with
flipped components as on those of the records, up to that factor. -/
theorem homology_map_flip_comp (g : Y.Flip) (soX' : LinearOrder (X.flip f).State)
    (soX : LinearOrder X.State) (soY' : LinearOrder (Y.flip g).State) (soY : LinearOrder Y.State)
    (hX : ((X.flip f).numNegative : ℤ) = X.numNegative + k)
    (hY : ((Y.flip g).numNegative : ℤ) = Y.numNegative + k)
    {m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {m' : ∀ (a : (X.flip f).State) (a' : (Y.flip g).State),
      Cob3l.of ((X.flip f).smoothing a) ⟶ Cob3l.of ((Y.flip g).smoothing a')}
    {ε : ℤ} (h : ∀ a a', m' a a' = ε • m a a') (hm : IsChainMap X Y m)
    (hm' : IsChainMap (X.flip f) (Y.flip g) m') (r r' : ℤ) (hr : k + r = r') :
    (homology F r).map ((KomH.quotient _).map (bracketMap (X.flip f) (Y.flip g) soX' soY' m' hm')) ≫
        (flipHomologyIso g F soY' soY hY r r' hr).hom =
      ε • ((flipHomologyIso f F soX' soX hX r r' hr).hom ≫
        (homology F r').map ((KomH.quotient _).map (bracketMap X Y soX soY m hm))) := by
  have : Limits.HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  let G := (matLift F).mapHomologicalComplex (ComplexShape.up ℤ)
  exact functor_square G (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k)
    (shiftFunctor (CochainComplex A ℤ) k) (G.commShiftIso k)
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r)
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r')
    (CochainComplex.ShiftSequence.shiftIso A k r r' hr) (X.flipComplexIso f soX' soX hX)
    (Y.flipComplexIso g soY' soY hY) _ _ (bracketMap_flip_comp f g soX' soX soY' soY hX hY h hm hm')

end Homology

end OrientedTangleDiagram

end BarNatan

end
