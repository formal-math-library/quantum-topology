/-
The cells of planes for the reading of the algebra of a braided category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingCells
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingVariables
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingLaws
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanePaths
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Alexander
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Unary

/-!
# The cells of planes in the reading of the algebra

The canonical isomorphisms between composites of generators are read as the readings of the
straight isotopies and of the comparisons. So the triangles of the algebra of a braided category
give the cells of the tensor product in the coordinate of one plane.

## Main results

* `FactorizationHomology.Bridge.nonempty_planesCells_readFunctor`: the cells in the reading.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite PrTensor PrTensor.PrOp.Fam InfinityCat
  InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {k : Type w} [CommRing k]

/-- An isomorphism read after an identity, as a triangle equal to a given one, is the given
isomorphism. -/
theorem heq_of_tri_id {X X₀ Z Z₀ : PrOp.Fam.{w} k} {h e : X ⟶ Z} {i : Z ⟶ Z} (hi : i = 𝟙 Z)
    {p : e ⟶ h} {p' : e ⟶ h ≫ i} (hhi : h = h ≫ i) (hp : p' = p ≫ eqToHom hhi) {h₀ e₀ : X₀ ⟶ Z₀}
    {p₀ : e₀ ⟶ h₀}
    (hT : (⟨X, Z, Z, h, i, e, p'⟩ : Tri k) =
      ⟨X₀, Z₀, Z₀, h₀, 𝟙 Z₀, e₀, p₀ ≫ eqToHom (Category.comp_id h₀).symm⟩) : HEq p p₀ := by
  obtain rfl : X = X₀ := congrArg Tri.pt₀ hT
  obtain rfl : Z = Z₀ := congrArg Tri.pt₁ hT
  obtain ⟨rfl, rfl, hc⟩ : h = h₀ ∧ e = e₀ ∧
      HEq p' (p₀ ≫ eqToHom (Category.comp_id h₀).symm) := by simpa [hi] using hT
  subst hi
  exact heq_of_eq ((cancel_mono (eqToHom hhi)).1 (hp.symm.trans (eq_of_heq hc)))

section Reading

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop}
  (D : CellMap k (familyPart Q : SSet.{w + 2})) {X Y Z : {X : OperadicNerve.Fam U hC // Q X}}

/-- The reading of a path whose triangle over an identity is read as a given homotopy. -/
theorem heq_readPath {h e : X.1 ⟶ Z.1} (γ : Path e h) {i : Z.1 ⟶ Z.1} (hi : i = 𝟙 _)
    (γ' : Path e (h ≫ i)) (hγ : ∀ t, γ' t = γ t) {X₀ Z₀ : PrOp.Fam.{w} k} {h₀ e₀ : X₀ ⟶ Z₀}
    {p₀ : e₀ ⟶ h₀}
    (hT : D.tri (partTriangle h i γ') =
      ⟨X₀, Z₀, Z₀, h₀, 𝟙 Z₀, e₀, p₀ ≫ eqToHom (Category.comp_id h₀).symm⟩) :
    HEq (readPath D γ) p₀ := by
  subst hi
  have hh : readHom D h = readHom D h ≫ readHom D (𝟙 Z.1) := (readHom_comp_id D h).symm
  refine heq_of_tri_id (readHom_id D) (p' := readCell D h (𝟙 Z.1) γ') hh ?_ hT
  have h₂ := readCell_eq D (Category.comp_id h) γ' γ
    ((show γ' = γ.cast rfl (Category.comp_id h) from Path.ext (funext hγ)) ▸ Path.Homotopic.refl _)
  have h₃ : readComp D h (𝟙 Z.1) h (Category.comp_id h) = eqToHom hh :=
    readCell_id_right D h _ (fun _ => (Category.comp_id h).symm) hh
  rw [h₂, h₃]

/-- The triangle of a composite with its long side renamed. -/
theorem tri_readComp_congr {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1} (w₁ : f ≫ g = h) :
    (⟨readObj D X, readObj D Y, readObj D Z, readHom D f, readHom D g, readHom D (f ≫ g),
      readComp D f g (f ≫ g) rfl⟩ : Tri k) =
      D.tri (partTriangle f g ((Path.refl h).cast rfl w₁)) := by
  subst w₁
  rfl

end Reading

section Shifts

variable {P : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) → Prop}
  (D : CellMap k (familyPart P : SSet.{w + 2})) {hP : ∀ n, P (planes.{w + 1} n)}
  (hF : PlanesLaws (readFunctor D) hP)

/-- A tame path is read as the canonical isomorphism. -/
theorem canon_hom_app_readFunctor {l n : ℕ} {φ ψ : planes.{w + 1} l ⟶ planes n}
    (h : ∀ i, Fam.Hom.index φ i = Fam.Hom.index ψ i) (p : Path φ ψ)
    (hp : IsTameFamily fun t => p t) (z : (readObj D (planesObj hP l)).total) :
    (hF.canon φ ψ h).hom.app z =
      cellApp (readPath D (X := planesObj hP l) (Y := planesObj hP n) p) z :=
  congrArg (fun η => NatTrans.app η z) (hF.canon_hom_eq h p hp)

/-- Two multiplications after a tame path, read. -/
theorem shift_between {l : ℕ} {f g : planes.{w + 1} l ⟶ planes 2}
    {m : planes.{w + 1} 2 ⟶ planes 1} (h : ∀ i, Fam.Hom.index (f ≫ m) i = Fam.Hom.index (g ≫ m) i)
    (p : Path (f ≫ m) (g ≫ m)) (hp : IsTameFamily fun t => p t)
    (z : (readObj D (planesObj hP l)).total) :
    (planesComp (F := readFunctor D) (hP := hP) f m _ rfl).inv.app z ≫
        (hF.canon (f ≫ m) (g ≫ m) h).hom.app z ≫
        (planesComp (F := readFunctor D) (hP := hP) g m _ rfl).hom.app z =
      cellApp (Groupoid.inv (readComp D (X := planesObj hP l) (Y := planesObj hP 2)
          (Z := planesObj hP 1) f m _ rfl) ≫
        readPath D (X := planesObj hP l) (Y := planesObj hP 1) p ≫
        readComp D (X := planesObj hP l) (Y := planesObj hP 2) (Z := planesObj hP 1) g m _ rfl)
        z := by
  rw [canon_hom_app_readFunctor D hF h p hp z]
  rfl

/-- A composite with a morphism after a tame path to the identity, read. -/
theorem shift_to_id {f : planes.{w + 1} 1 ⟶ planes 2} {m : planes.{w + 1} 2 ⟶ planes 1}
    (h : ∀ i, Fam.Hom.index (f ≫ m) i = Fam.Hom.index (𝟙 (planes.{w + 1} 1)) i)
    (p : Path (𝟙 (planes.{w + 1} 1)) (f ≫ m)) (hp : IsTameFamily fun t => p t)
    (hi : readHom D (X := planesObj hP 1) (Y := planesObj hP 1) (𝟙 _) =
      𝟙 (readObj D (planesObj hP 1)))
    (z : (readObj D (planesObj hP 1)).total) :
    (planesComp (F := readFunctor D) (hP := hP) f m _ rfl).inv.app z ≫
        (hF.canon (f ≫ m) (𝟙 _) h).hom.app z ≫
        ((readFunctor D).mapId (planesObj hP 1)).hom.app z =
      cellApp (Groupoid.inv (readComp D (X := planesObj hP 1) (Y := planesObj hP 2)
          (Z := planesObj hP 1) f m _ rfl) ≫
        Groupoid.inv (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) p) ≫ eqToHom hi)
        z := by
  have h₁ : (hF.canon (f ≫ m) (𝟙 _) h).hom.app z =
      cellApp (Groupoid.inv (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) p)) z := by
    have e : cellApp (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) p) z ≫
        (hF.canon (f ≫ m) (𝟙 _) h).hom.app z = 𝟙 _ := by
      rw [← canon_hom_app_readFunctor D hF (fun i => (h i).symm) p hp z]
      exact congrArg (fun η => NatTrans.app η z)
        ((hF.canon_trans _ _ _ (fun i => (h i).symm) h fun _ => rfl).trans (hF.canon_refl _ _))
    have e' : cellApp (Groupoid.inv (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) p)) z ≫
        cellApp (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) p) z = 𝟙 _ := by
      rw [← cellApp_comp, Groupoid.inv_comp]
      rfl
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) e'.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.comp_id _))))
  rw [h₁, cellApp_comp, cellApp_comp, cellApp_eqToHom, readFunctor_mapId]
  exact congrArg (fun t => _ ≫ _ ≫ t) (eqToHom_app (functor_readHom_id D (planesObj hP 1)) z)

/-- A tame path to a composite, read. -/
theorem shift_from {g : planes.{w + 1} 2 ⟶ planes 2} {m : planes.{w + 1} 2 ⟶ planes 1}
    (h : ∀ i, Fam.Hom.index m i = Fam.Hom.index (g ≫ m) i) (p : Path m (g ≫ m))
    (hp : IsTameFamily fun t => p t) (z : (readObj D (planesObj hP 2)).total) :
    (hF.canon m (g ≫ m) h).hom.app z ≫
        (planesComp (F := readFunctor D) (hP := hP) g m _ rfl).hom.app z =
      cellApp (readPath D (X := planesObj hP 2) (Y := planesObj hP 1) p ≫
        readComp D (X := planesObj hP 2) (Y := planesObj hP 2) (Z := planesObj hP 1) g m _ rfl)
        z := by
  rw [canon_hom_app_readFunctor D hF h p hp z]
  rfl

end Shifts

/-- The coordinate of a family equal to one category is that of its only member. -/
theorem singleCoords_eq_oneEval {A : CategoryTheory.Pr.{w, w, w + 1} k} {X : PrOp.Fam.{w} k}
    (e : X = single A) : singleCoords e = oneEval e := by
  subst e
  rfl

/-- The reading of a path of an isotopy is the homotopy that the algebra gives it. -/
theorem heq_readPath_homotopySimplex
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k} {m n : ℕ}
    (H : I → PlanesEmbedding m n) (hindex : ∀ t, (H t).index = (H 1).index)
    (hcont : ∀ i, Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => (H q.1).map i q.2)
    {φ ψ : planes.{w + 1} m ⟶ planes n} (p : Path φ ψ) (hp : ∀ t, p t = (H t).toHom)
    {X₀ Z₀ : PrOp.Fam.{w} k} {h₀ e₀ : X₀ ⟶ Z₀} {p₀ : e₀ ⟶ h₀}
    (hT : 𝔸.app (op ⦋2⦌) (homotopySimplex H hindex hcont) = PrOp.homotopy p₀) :
    HEq (readPath (diskData 𝔸) (X := planesObj isDiskFamily_planes.{w} m)
      (Y := planesObj isDiskFamily_planes n) p) p₀ := by
  have hw : ψ ≫ (PlanesEmbedding.refl n).toHom = ψ := by
    rw [PlanesEmbedding.toHom_refl, Category.comp_id]
  exact heq_readPath (diskData 𝔸) (X := planesObj isDiskFamily_planes.{w} m)
    (Z := planesObj isDiskFamily_planes n) p (PlanesEmbedding.toHom_refl n) (p.cast rfl hw)
    (fun _ => rfl) (tri_homotopySimplex H hindex hcont (p.target.symm.trans (hp 1))
      (p.source.symm.trans (hp 0)) (p.cast rfl hw) hp hT)

/-- The half turn starts at the multiplication. -/
theorem braidIsotopy_zero : braidIsotopy 0 = mulMap := by
  refine eq_of_complexMap (funext fun _ => Subsingleton.elim _ _) fun i z => ?_
  have hi : ∀ (θ : ℝ) (l : ℕ) (j : Fin l), (turn l θ).index j = j := fun _ _ _ => rfl
  simp [braidIsotopy, complexMap_comp, complexMap_turn, hi]

/-- The half turn ends at the exchange followed by the multiplication. -/
theorem braidIsotopy_one : braidIsotopy 1 = swapMap.comp mulMap := by
  refine eq_of_complexMap (funext fun _ => Subsingleton.elim _ _) fun i z => ?_
  have hi : ∀ (θ : ℝ) (l : ℕ) (j : Fin l), (turn l θ).index j = j := fun _ _ _ => rfl
  have hs : ∀ {m n : ℕ} (x : Fin m → Fin n) (a : Fin m → IncreasingMap) (h) (j : Fin m),
      (strips x a h).index j = x j := fun _ _ _ _ => rfl
  fin_cases i <;>
    simp [braidIsotopy, complexMap_comp, complexMap_turn, hi, hs, mulMap, swapMap,
      complexMap_strips, Complex.exp_neg, Complex.ext_iff,
      IncreasingMap.exp, IncreasingMap.negExp, Real.exp_neg]

/-- The straight path from the multiplication to its composite with the exchange. -/
def mulSwapPath : Path mulMap.toHom.{w} (swapMap.toHom.{w} ≫ mulMap.toHom) :=
  (tamePath.{w} isTame_braidIsotopy).cast
    (congrArg PlanesEmbedding.toHom braidIsotopy_zero.symm)
    ((swapMap.toHom_comp mulMap).symm.trans
      (congrArg PlanesEmbedding.toHom braidIsotopy_one.symm))

variable {k : Type w} [CommRing k] {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

/-- The reading of a projection keeps its member alone. -/
theorem eq_of_index_readProjection (h : IsDiskAlgebra false false (PrOp.proj k) 𝔸) {n : ℕ}
    (j : Fin n) (i : Fin (planesReadObj 𝔸 n).1)
    (hi : Hom.index (planesReadHom 𝔸 (projectHom j)) i ≠ none) : (i : ℕ) = j := by
  have hn : (planesReadObj 𝔸 n).1 = n :=
    card_readObj (diskData_proj h) (planesObj isDiskFamily_planes.{w} n)
  obtain ⟨i, rfl⟩ := (finCongr hn.symm).surjective i
  by_contra hne
  have e := (index_readHom (diskData_proj h) (X := planesObj isDiskFamily_planes.{w} n)
    (Y := planesObj isDiskFamily_planes 1) (projectHom j) i).trans (index_projectHom j i)
  rw [if_neg fun e' : i = j => hne (congrArg Fin.val e')] at e
  exact hi (Option.map_eq_none_iff.1 e)

/-- **The reading of the algebra has the cells of the tensor product**, in the coordinate of one
plane. -/
theorem nonempty_planesCells_readFunctor (hA : IsDiskAlgebraOf 𝔸 A (Iso.refl _))
    (e₁ : planesReadObj 𝔸 1 = single A) :
    Nonempty (PlanesCells (planesLaws_readFunctor hA)
      (singleCoords e₁ : (readFunctor (diskData 𝔸)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤
        A.carrier)) := by
  obtain ⟨hl, cl, hr, cr, pl, hSl, hSr, hTl, El⟩ := exists_tri_mul hA
  obtain ⟨ha, ca, pa, hSa, hTa, Ea⟩ := exists_tri_unitLeft hA
  obtain ⟨hb, cb, pb, hSb, hTb, Eb⟩ := exists_tri_unitRight hA
  obtain ⟨hs, cs, ps, hSs, hTs, Es⟩ := exists_tri_swap hA
  let u₁ : (readFunctor (diskData 𝔸)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤ A.carrier :=
    singleCoords e₁
  let w₂ : (readFunctor (diskData 𝔸)).obj (planesObj isDiskFamily_planes.{w} 2) ⥤
      (Fin 2 → A.carrier) := pairCoords (planesReadObj_two hA)
  let w₃ : (readFunctor (diskData 𝔸)).obj (planesObj isDiskFamily_planes.{w} 3) ⥤
      (Fin 3 → A.carrier) := tripleCoords (planesReadObj_three hA)
  have : u₁.IsEquivalence := isEquivalence_singleCoords e₁
  have : w₃.IsEquivalence := isEquivalence_tripleCoords _
  refine nonempty_planesCells_of_generatorCells (w₂ := w₂) (w₃ := w₃)
    (planesLaws_readFunctor hA) u₁ ?_ ?_ ?_
  · have key := (exists_generatorCells (isCocontinuousMultilinear_tensor hA) e₁
      (planesReadObj_two hA) (planesReadObj_three hA)
      (η := planesReadHom 𝔸 unitMap.toHom) (m := planesReadHom 𝔸 mulMap.toHom)
      (l := planesReadHom 𝔸 mulLeftMap.toHom) (r := planesReadHom 𝔸 mulRightMap.toHom)
      (a := planesReadHom 𝔸 unitLeftMap.toHom) (b := planesReadHom 𝔸 unitRightMap.toHom)
      (s := planesReadHom 𝔸 swapMap.toHom) (readHom_id (diskData 𝔸))
      (pl := readPath (diskData 𝔸) (X := planesObj isDiskFamily_planes.{w} 3)
        (Y := planesObj isDiskFamily_planes 1) planesAssocPath)
      (pa := readPath (diskData 𝔸) (X := planesObj isDiskFamily_planes.{w} 1)
        (Y := planesObj isDiskFamily_planes 1) planesLeftUnitPath)
      (pb := readPath (diskData 𝔸) (X := planesObj isDiskFamily_planes.{w} 1)
        (Y := planesObj isDiskFamily_planes 1) planesRightUnitPath)
      (ps := readPath (diskData 𝔸) (X := planesObj isDiskFamily_planes.{w} 2)
        (Y := planesObj isDiskFamily_planes 1) mulSwapPath)
      (arr_unitMap hA)
      ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex mulLeftMap mulMap hSl))
      ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex mulRightMap mulMap hSr))
      ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex unitLeftMap mulMap hSa))
      ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex unitRightMap mulMap hSb))
      ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex swapMap mulMap hSs))
      ?_ ?_ ?_ ?_ El Ea Eb Es)
    · refine cast ?_ key.choose
      congr 1 <;> funext z
      · exact (shift_between (diskData 𝔸) (planesLaws_readFunctor hA) _ planesAssocPath
          (isTameFamily_toHom isTame_assocIsotopy) z).symm
      · exact (shift_to_id (diskData 𝔸) (planesLaws_readFunctor hA) _ planesLeftUnitPath
          (isTameFamily_toHom (isTame_unitIsotopy _)) (readHom_id (diskData 𝔸)) z).symm
      · exact (shift_to_id (diskData 𝔸) (planesLaws_readFunctor hA) _ planesRightUnitPath
          (isTameFamily_toHom (isTame_unitIsotopy _)) (readHom_id (diskData 𝔸)) z).symm
      · exact (shift_from (diskData 𝔸) (planesLaws_readFunctor hA) _ mulSwapPath
          (isTameFamily_toHom isTame_braidIsotopy) z).symm
    · exact heq_readPath_homotopySimplex assocIsotopy _ _ planesAssocPath (fun _ => rfl) hTl
    · exact heq_readPath_homotopySimplex _ _ _ planesLeftUnitPath (fun _ => rfl) hTa
    · exact heq_readPath_homotopySimplex _ _ _ planesRightUnitPath (fun _ => rfl) hTb
    · exact heq_readPath_homotopySimplex braidIsotopy _ _ mulSwapPath (fun _ => rfl) hTs
  · intro j
    exact exists_pair_factor (planesReadObj_two hA) e₁ _ j fun i hi =>
      eq_of_index_readProjection hA.1 j i hi
  · exact exists_triple_factor (planesReadObj_three hA) e₁ _ fun i hi =>
      eq_of_index_readProjection hA.1 (1 : Fin 3) i hi

end FactorizationHomology.Bridge

end
