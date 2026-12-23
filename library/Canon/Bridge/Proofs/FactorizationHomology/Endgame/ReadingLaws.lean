/-
The associativity of the attachment and the multiplication beside the surface, on elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingTwo
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripCells

/-!
# The laws of the surface beside two discs

In the reading of an action, the isotopy of associativity carries multiplying before attaching to
attaching twice with the associator of the action; and multiplying beside the surface, then
keeping the disc, is keeping the two discs, then the multiplication by strips that is the tensor
product.

## Main definitions

* `FactorizationHomology.Bridge.readingMul`: the tensor product at two strips.

## Main results

* `FactorizationHomology.Bridge.move_mul_comp_attach`: the associator.
* `FactorizationHomology.Bridge.mul_comp_snd`: multiplying beside the surface.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

open Mfld2Op DiskFunctor DiskFunctor.Elements

section Members

variable {k : Type w} [CommRing k] {X X₀ Y Y₀ Y' Y₀' Z Z₀ : PrOp.Fam.{w} k}
  {A : Pr.{w, w, w + 1} k} {C C' C'' : Type*} [Category C] [Category C'] [Category C'']
  {G : C ⥤ X₀.total} {N : C ⥤ C'} {G₁ : C' ⥤ Y₀.total} {H : C' ⥤ Z₀.total} {N' : C ⥤ C''}

/-- An identification of an object with itself, carried by a functor. -/
theorem map_eqToHom_self {D D' : Type*} [Category D] [Category D'] (P : D ⥤ D') {a : D}
    (h : a = a) : P.map (eqToHom h) = 𝟙 (P.obj a) :=
  P.map_id a

/-- An identification in the product of a one-member family, at its member. -/
theorem eqToHom_member {u v : (single A).total} (h : u = v) (i : Fin 1) :
    (eqToHom h : u ⟶ v) i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- Comparisons through equal composites, followed by identifications, are equal. -/
theorem castBack_comp_eqToHom {e : X ⟶ Y} {e₀ e₀' : X₀ ⟶ Y₀}
    (h : (⟨X, Y, e⟩ : Arr k) = ⟨X₀, Y₀, e₀⟩) (h' : (⟨X, Y, e⟩ : Arr k) = ⟨X₀, Y₀, e₀'⟩)
    (hX : X = X₀) (hY : Y = Y₀) (x : X₀.total) {z : Y₀.total}
    (p : (Hom.functor e₀).obj x = z) (p' : (Hom.functor e₀').obj x = z) :
    (castBack h hX hY).hom.app x ≫ (totalCast hY.symm).map (eqToHom p) =
      (castBack h' hX hY).hom.app x ≫ (totalCast hY.symm).map (eqToHom p') := by
  subst hX hY
  obtain rfl : e = e₀ := by simpa using h
  obtain rfl : e = e₀' := by simpa using h'
  rfl

/-- Two squares beside a common last comparison. -/
theorem reading_comp_square {D : Type*} [Category D] {a b c d e b' c' d' : D} {r : a ⟶ b}
    {l : b ⟶ c}
    {l' : c ⟶ d} {s : d ⟶ e} {f : D} {i : e ⟶ f} {r' : a ⟶ b'} {m : b' ⟶ c'} {m' : c' ⟶ d'}
    {s' : d' ⟶ f} {κ : d ⟶ d'} (h : r' ≫ m ≫ m' = r ≫ l ≫ l' ≫ κ) (hs : s ≫ i = κ ≫ s') :
    r ≫ (l ≫ l' ≫ s) ≫ i = r' ≫ m ≫ m' ≫ s' := by
  rw [reassoc_of% h, Category.assoc, Category.assoc, hs]

/-- Two composites with the same comparison in front. -/
theorem comp_triangle {D : Type*} [Category D] {a b c d e b' c' d' f : D} {r : a ⟶ b} {l : b ⟶ c}
    {l' : c ⟶ d} {s : d ⟶ e} {i : e ⟶ f} {r' : a ⟶ b'} {m : b' ⟶ c'} {m' : c' ⟶ d'}
    {s' : d' ⟶ f} {t : a ⟶ d} {t' : a ⟶ d'} (h : r ≫ l ≫ l' = t) (h' : r' ≫ m ≫ m' = t')
    (hs : t ≫ s ≫ i = t' ≫ s') :
    r ≫ (l ≫ l' ≫ s) ≫ i = r' ≫ m ≫ m' ≫ s' := by
  subst h h'
  simpa only [Category.assoc] using hs

/-- Two composites by equal triangles with the identity agree through the given products. -/
theorem castIn_composites_id {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {e : X ⟶ Z}
    {r : e ⟶ f ≫ g} {r' : e ⟶ f' ≫ g'} {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} {f₀' : X₀ ⟶ Y₀'}
    {g₀' : Y₀' ⟶ Z₀}
    (hr : (⟨X, Y, Z, f, g, e, r⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, f₀ ≫ g₀, 𝟙 (f₀ ≫ g₀)⟩)
    (hr' : (⟨X, Y', Z, f', g', e, r'⟩ : Tri k) =
      ⟨X₀, Y₀', Z₀, f₀', g₀', f₀' ≫ g₀', 𝟙 (f₀' ≫ g₀')⟩)
    (hX : X = X₀) (hY : Y = Y₀) (hY' : Y' = Y₀') (hZ : Z = Z₀)
    (hf : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hg : (⟨Y, Z, g⟩ : Arr k) = ⟨Y₀, Z₀, g₀⟩)
    (hf' : (⟨X, Y', f'⟩ : Arr k) = ⟨X₀, Y₀', f₀'⟩)
    (hg' : (⟨Y', Z, g'⟩ : Arr k) = ⟨Y₀', Z₀, g₀'⟩)
    {G₁' : C'' ⥤ Y₀'.total} {H' : C'' ⥤ Z₀.total}
    (hG : G ⋙ Hom.functor f₀ = N ⋙ G₁) (hH : G₁ ⋙ Hom.functor g₀ = H)
    (hG' : G ⋙ Hom.functor f₀' = N' ⋙ G₁') (hH' : G₁' ⋙ Hom.functor g₀' = H')
    (p : C) (hz : H.obj (N.obj p) = H'.obj (N'.obj p)) :
    cellApp r ((totalCast hX.symm).obj (G.obj p)) ≫
        (Hom.functor g).map ((castIn hf hX hY hG).hom.app p) ≫
          (castIn hg hY hZ hH).hom.app (N.obj p) ≫ (totalCast hZ.symm).map (eqToHom hz) =
      cellApp r' ((totalCast hX.symm).obj (G.obj p)) ≫
        (Hom.functor g').map ((castIn hf' hX hY' hG').hom.app p) ≫
          (castIn hg' hY' hZ hH').hom.app (N'.obj p) := by
  have he : (⟨X, Z, e⟩ : Arr k) = ⟨X₀, Z₀, f₀ ≫ g₀⟩ :=
    congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₂, T.hom₀₂⟩ : Arr k)) hr
  have he' : (⟨X, Z, e⟩ : Arr k) = ⟨X₀, Z₀, f₀' ≫ g₀'⟩ :=
    congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₂, T.hom₀₂⟩ : Arr k)) hr'
  have k₁ := cellApp_castBack_id hr hX hY hZ hf hg he (G.obj p)
  have k₂ := cellApp_castBack_id hr' hX hY' hZ hf' hg' he' (G.obj p)
  have e₁ := map_castIn_comp_castIn hX hY hZ hf hg hG hH p
  have e₂ := map_castIn_comp_castIn hX hY' hZ hf' hg' hG' hH' p
  refine (congrArg (cellApp r _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (totalCast hZ.symm).map (eqToHom hz)) e₁))).trans (Eq.trans ?_
      (congrArg (cellApp r' _ ≫ ·) e₂).symm)
  exact comp_triangle k₁ k₂ ((congrArg (_ ≫ ·) (((totalCast hZ.symm).map_comp _ _).symm.trans
    (congrArg (totalCast hZ.symm).map (eqToHom_trans _ _)))).trans
      (castBack_comp_eqToHom he he' hX hZ _ _ _))

/-- Two composites on one long side that differ by a cell, through the given products. -/
theorem castIn_composites {f f' : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z} {r : e ⟶ f ≫ g}
    {r' : e ⟶ f' ≫ g} {f₀ f₀' : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} {e₀ : X₀ ⟶ Z₀} {a₀ : e₀ ⟶ f₀ ≫ g₀}
    {κ : f₀ ≫ g₀ ⟶ f₀' ≫ g₀}
    (hr : (⟨X, Y, Z, f, g, e, r⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀, g₀, e₀, a₀⟩)
    (hr' : (⟨X, Y, Z, f', g, e, r'⟩ : Tri k) = ⟨X₀, Y₀, Z₀, f₀', g₀, e₀, a₀ ≫ κ⟩)
    (hX : X = X₀) (hY : Y = Y₀) (hZ : Z = Z₀) (hf : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩)
    (hf' : (⟨X, Y, f'⟩ : Arr k) = ⟨X₀, Y₀, f₀'⟩) (hg : (⟨Y, Z, g⟩ : Arr k) = ⟨Y₀, Z₀, g₀⟩)
    {N₂ : C ⥤ C'} (hG : G ⋙ Hom.functor f₀ = N ⋙ G₁) (hG' : G ⋙ Hom.functor f₀' = N₂ ⋙ G₁)
    (hH : G₁ ⋙ Hom.functor g₀ = H) (p : C) (ζ : H.obj (N.obj p) ⟶ H.obj (N₂.obj p))
    (hζ : eqToHom ((congrArg (Hom.functor g₀).obj (Functor.congr_obj hG p)).trans
        (Functor.congr_obj hH (N.obj p))) ≫ ζ = cellApp κ (G.obj p) ≫
          eqToHom ((congrArg (Hom.functor g₀).obj (Functor.congr_obj hG' p)).trans
            (Functor.congr_obj hH (N₂.obj p)))) :
    cellApp r ((totalCast hX.symm).obj (G.obj p)) ≫
        (Hom.functor g).map ((castIn hf hX hY hG).hom.app p) ≫
          (castIn hg hY hZ hH).hom.app (N.obj p) ≫ (totalCast hZ.symm).map ζ =
      cellApp r' ((totalCast hX.symm).obj (G.obj p)) ≫
        (Hom.functor g).map ((castIn hf' hX hY hG').hom.app p) ≫
          (castIn hg hY hZ hH).hom.app (N₂.obj p) := by
  have k₁ := cellApp_castBack hr hr' hX hY hZ hf hf' hg (G.obj p)
  have e₁ := map_castIn_comp_castIn hX hY hZ hf hg hG hH p
  have e₂ := map_castIn_comp_castIn hX hY hZ hf' hg hG' hH p
  refine (congrArg (cellApp r _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (totalCast hZ.symm).map ζ) e₁))).trans (Eq.trans ?_
      (congrArg (cellApp r' _ ≫ ·) e₂).symm)
  exact reading_comp_square k₁ (((totalCast hZ.symm).map_comp _ _).symm.trans
    ((congrArg (totalCast hZ.symm).map hζ).trans ((totalCast hZ.symm).map_comp _ _)))

omit [Category C'] [Category C''] in
/-- An isomorphism put in the middle and taken out again. -/
theorem comp_map_inv_comp_map_hom {D D' : Type*} [Category D] [Category D'] (P : D ⥤ D')
    {u X₁ X₂ t t' : D'} (r : u ⟶ X₁) (l₁ : X₁ ⟶ X₂) (l₂ : X₂ ⟶ t) {i : t ⟶ t} (hi : i = 𝟙 t)
    {v w w' : D} (r' : u ⟶ P.obj v) (two : v ⟶ w) (e : w' ≅ w) (n : P.obj w ⟶ t) (η : t ⟶ t')
    (h : r ≫ l₁ ≫ l₂ ≫ i = r' ≫ P.map two ≫ n) :
    r ≫ l₁ ≫ l₂ ≫ η = r' ≫ P.map (two ≫ e.inv) ≫ P.map e.hom ≫ n ≫ η := by
  subst hi
  rw [Category.comp_id] at h
  rw [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% h]

omit [Category C'] [Category C''] in
/-- A reversed cell in front of an equation. -/
theorem cellApp_symm_comp {e e' : X ⟶ Z} {q : e' ⟶ e} {p : e ⟶ e'} (hqp : q ≫ p = 𝟙 e')
    {f f' : X ⟶ Y} {g : Y ⟶ Z} {r : e ⟶ f ≫ g} {r' : e' ⟶ f' ≫ g} (x : X.total) {u t u' : Z.total}
    {l : (Hom.functor (f ≫ g)).obj x ⟶ u} {l' : u ⟶ t}
    {v : Z.total} {m : (Hom.functor (f' ≫ g)).obj x ⟶ u'} {m' : u' ⟶ v} {z : t ⟶ v}
    (h : cellApp r x ≫ l ≫ l' ≫ z = cellApp (p ≫ r') x ≫ m ≫ m') :
    (cellApp q x ≫ cellApp r x ≫ l ≫ l') ≫ z = cellApp r' x ≫ m ≫ m' := by
  rw [Category.assoc, Category.assoc, Category.assoc, h, cellApp_comp, Category.assoc,
    ← Category.assoc (cellApp q x), ← cellApp_comp, hqp, cellApp_id, Category.id_comp]

variable [MonoidalCategory A.carrier]

/-- The tensor product of two labels, in the product. -/
theorem pairLabels_comp_tensorHom
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    pairLabels A ⋙ Hom.functor (tensorHom A hA) = tensorAt (0 : Fin 2) 1 ⋙ singleIn A :=
  Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun p q f =>
      (MonoidalCategory.tensorHom_def (f 0) (f 1)).symm.trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The associator of an action at a module object and two labels, in the product. -/
theorem singleIn_map_assoc {M : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    (m : M.carrier) (a b : A.carrier)
    (u : (Hom.functor (actionTensorHom A M hA ≫ actionHom A M hM)).obj
        ((tupleTwo A M m).obj (a, b)) = (singleIn M).obj (m ⊙ᵣ (a ⊗ b)))
    (v : (Hom.functor (actionLeftHom A M hM ≫ actionHom A M hM)).obj
        ((tupleTwo A M m).obj (a, b)) = (singleIn M).obj ((m ⊙ᵣ a) ⊙ᵣ b)) :
    eqToHom u ≫ (singleIn M).map (αᵣ m a b).hom =
      cellApp (actionAssocCell A M hA hM) ((tupleTwo A M m).obj (a, b)) ≫ eqToHom v := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (eqToHom u) 0 ≫ (αᵣ m a b).hom = (αᵣ m a b).hom ≫ (eqToHom v) 0
  rw [eqToHom_member, eqToHom_member]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Members

/-- The reading of a path backwards and forwards. -/
theorem readPath_symm_comp {k : Type w} [CommRing k]
    {Q : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) → Prop}
    (D : CellMap k (familyPart Q : SSet.{w + 2})) {X Y : {X // Q X}} {f g : X.1 ⟶ Y.1}
    (γ : Path f g) : readPath D γ.symm ≫ readPath D γ = 𝟙 (readHom D g) :=
  (readPath_trans D γ.symm γ).symm.trans
    ((readPath_congr D ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩).trans (readPath_refl D g))

/-- A reading of a composite with its long side renamed. -/
theorem tri_readComp_eq {k : Type w} [CommRing k]
    {Q : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) → Prop}
    (D : CellMap k (familyPart Q : SSet.{w + 2})) {X Y Z : {X // Q X}} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1} (hw : f ≫ g = h) :
    (⟨readObj D X, readObj D Y, readObj D Z, readHom D f, readHom D g, readHom D h,
      readComp D f g h hw⟩ : Tri k) =
      ⟨readObj D X, readObj D Y, readObj D Z, readHom D f, readHom D g, readHom D (f ≫ g),
        readComp D f g (f ≫ g) rfl⟩ := by
  subst hw
  rfl

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] (hS : SendsAttachmentsTo 𝔽 c A M)
  (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
  {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η₁ : K.one ≅ planeIn hS)
  (η₂ : K.mult 2 ≅ labelsIn hS) (hc : Surface.IsProperAtEnd c)

/-- The tensor product at two strips, on coordinates. -/
def readingMul : K.mult 2 ⋙ (familiesReading 𝔽).app (X := K.planesObj 2) (Y := K.planesObj 1)
      Disk2Op.mulMap.toHom ≅ tensorAt (0 : Fin 2) 1 ⋙ K.one :=
  Functor.isoWhiskerRight η₂ _ ≪≫
    castIn (arr_mulMap_families hS) (readObj_planes_two hS) (readObj_planes_one hS)
      (pairLabels_comp_tensorHom hS.tensor) ≪≫
    (Functor.isoWhiskerLeft (tensorAt (0 : Fin 2) 1) η₁.symm :)

/-- Multiplying beside the surface, then keeping the disc, is keeping the two discs, then the
tensor product at two strips. -/
theorem mul_comp_snd (m : M.carrier) (a b : A.carrier) :
    (readingTwoElements hS h𝔽 η₁ η₂ hc m).mul a b ≫
        (readingElements hS h𝔽 η₁ hc).snd m (a ⊗ b) =
      (readingTwoElements hS h𝔽 η₁ η₂ hc m).two a b ≫
        K.ofNatIso (readingMul hS η₁ η₂) (PlaneCoordinates.pairObj a b) := by
  refine (Hom.comp_eq _ _ (attachMulHom_comp_memberHom_one S)).trans (Eq.trans
    (congrArg (Hom.mk _) ?_) (Hom.comp_eq _ _ rfl).symm)
  let r₁ : readHom (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨Disk2Op.planes 1, trivial⟩) (forgetFirstHom S ≫ Disk2Op.mulMap.toHom) ⟶ _ :=
    readComp (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨withDisk S, trivial⟩)
      (Z := ⟨Disk2Op.planes 1, trivial⟩) (attachMulHom S) (Fam.memberHom (withDisk S) 1) _
      (attachMulHom_comp_memberHom_one S)
  have ht₁ : (⟨_, _, _, familiesReadHom 𝔽 (attachMulHom S),
      familiesReadHom 𝔽 (Y := Disk2Op.planes 1) (Fam.memberHom (withDisk S) 1),
      familiesReadHom 𝔽 (forgetFirstHom S ≫ Disk2Op.mulMap.toHom), r₁⟩ : Tri k) =
      ⟨_, _, _, actionTensorHom A M hS.tensor, Hom.proj (pair M A) 1, _,
        𝟙 (actionTensorHom A M hS.tensor ≫ Hom.proj (pair M A) 1)⟩ :=
    (tri_readComp_eq (familiesData 𝔽) (X := ⟨withTwoDisks S, trivial⟩)
      (Y := ⟨withDisk S, trivial⟩) (Z := ⟨Disk2Op.planes 1, trivial⟩)
      (attachMulHom_comp_memberHom_one S)).trans (tri_attachMul_forget hS)
  have key := castIn_composites_id ht₁ (tri_forget_mulMap hS) (readObj_withTwoDisks hS)
    (readObj_withDisk hS) (readObj_planes_two hS) (readObj_planes_one (A := A) hS)
    (arr_attachMulHom hS) (arr_memberHom_one hS) (arr_forgetFirstHom hS) (arr_mulMap_families hS)
    (N := tensor A.carrier ⋙ CategoryTheory.Prod.sectR m A.carrier) (G₁ := pairFunctor M A)
    (N' := labelPair A.carrier) (G₁' := pairLabels A)
    (tupleTwo_comp_actionTensorHom A M m hS.tensor) (pairFunctor_comp_proj_one M A)
    (tupleTwo_comp_tripleSndThd A M m) (pairLabels_comp_tensorHom hS.tensor) (a, b) rfl
  exact comp_map_inv_comp_map_hom
    (Hom.functor (familiesReadHom 𝔽 Disk2Op.mulMap.toHom)) _
    ((Hom.functor (familiesReadHom 𝔽 (Y := Disk2Op.planes 1)
      (Fam.memberHom (withDisk S) 1))).map ((twoInMulIso hS m).hom.app (a, b)))
    ((pairInSndIso hS).hom.app (m, a ⊗ b))
    (map_eqToHom_self (totalCast (readObj_planes_one (A := A) hS).symm) rfl) _
    ((twoInTwoIso hS m).hom.app (a, b)) (η₂.app (PlaneCoordinates.pairObj a b))
    ((castIn (arr_mulMap_families hS) (readObj_planes_two hS) (readObj_planes_one hS)
      (pairLabels_comp_tensorHom hS.tensor)).hom.app (PlaneCoordinates.pairObj a b))
    (η₁.inv.app (a ⊗ b)) key

/-- The isotopy of associativity carries multiplying before attaching to attaching twice, with
the associator of the action. -/
theorem move_mul_comp_attach (m : M.carrier) (a b : A.carrier) :
    Elements.move ((readingTwoElements hS h𝔽 η₁ η₂ hc m).mul a b ≫
        (readingElements hS h𝔽 η₁ hc).attach m (a ⊗ b)) (attachAssocPath c hc) ≫
      Elements.lift ((surfaceEquiv hS).functor.map (αᵣ m a b).hom) =
    (readingTwoElements hS h𝔽 η₁ η₂ hc m).left a b ≫
      (readingElements hS h𝔽 η₁ hc).attach (m ⊙ᵣ a) b := by
  refine (comp_lift _ _).trans (congrArg (Hom.mk _) ?_)
  obtain ⟨h, u, hT, hT'⟩ := exists_tri_attachAssoc hS hc
  let D := familiesData 𝔽
  let γ := attachAssocPath c hc
  have key := castIn_composites (κ := actionAssocCell A M hS.tensor hS.act) hT hT'
    (readObj_withTwoDisks hS) (readObj_withDisk hS) (readObj_single hS) (arr_attachMulHom hS)
    (arr_attachLeftHom hS hc) (arr_attachHom hS hc)
    (N := tensor A.carrier ⋙ CategoryTheory.Prod.sectR m A.carrier) (G₁ := pairFunctor M A)
    (N₂ := (CategoryTheory.Prod.fst A.carrier A.carrier ⋙
      (MonoidalRightAction.curriedAction A.carrier M.carrier).flip.obj m).prod'
        (CategoryTheory.Prod.snd A.carrier A.carrier))
    (H := Functor.uncurry.obj (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙
      singleIn M)
    (tupleTwo_comp_actionTensorHom A M m hS.tensor) (tupleTwo_comp_actionLeftHom A M m hS.act)
    rfl (a, b) ((singleIn M).map (αᵣ m a b).hom) (singleIn_map_assoc hS.tensor hS.act m a b _ _)
  have hqp := readPath_symm_comp D (X := ⟨withTwoDisks S, trivial⟩) (Y := ⟨single S, trivial⟩) γ
  exact cellApp_symm_comp (g := familiesReadHom 𝔽 (attachHom c hc))
    (f := familiesReadHom 𝔽 (attachMulHom S)) (f' := familiesReadHom 𝔽 (attachLeftHom c hc)) hqp
    ((totalCast (readObj_withTwoDisks hS).symm).obj ((tupleTwo A M m).obj (a, b)))
    (l := (Hom.functor (familiesReadHom 𝔽 (attachHom c hc))).map
      ((twoInMulIso hS m).hom.app (a, b)))
    (l' := (pairInAttachIso hS hc).hom.app (m, a ⊗ b))
    (m := (Hom.functor (familiesReadHom 𝔽 (attachHom c hc))).map
      ((twoInLeftIso hS hc m).hom.app (a, b)))
    (m' := (pairInAttachIso hS hc).hom.app (m ⊙ᵣ a, b)) key

end FactorizationHomology.Bridge

end
