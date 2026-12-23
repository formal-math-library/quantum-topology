/-
Associativity and unit of the attachment of planes, read in the braided category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesLaws
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CentreValue

/-!
# The laws of the attachment

Two planes put to the left of a third by strips and the attachment of a plane to a plane are
joined by straight strips to the multiplications, so along any path in a row the iterated
attachments are compared by the associator and the attachment of the unit by the right unitor.

## Main definitions

* `FactorizationHomology.Bridge.dotPlanes`, `dotBack`, `HalfPlane.dotRead`.

## Main results

* `HalfPlane.ValComparison.attach_assoc`, `HalfPlane.ValComparison.attach_unit`.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve MonoidalCategory Canon
open FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap

universe w u

/-- The first two of three planes in the strips of the attachment, the third kept. -/
def dotPlanes : PlanesEmbedding 3 2 :=
  strips ![0, 0, 1] ![IncreasingMap.squeeze, beyond, .id] fun i i' h hi x y => by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (squeeze_lt_beyond x y).ne
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

/-- The strips between those of `dotPlanes` and those of the multiplication. -/
def dotPlanesStrips (t : unitInterval) : PlanesEmbedding 3 2 :=
  strips ![0, 0, 1]
    (fun i => mix t ((![IncreasingMap.squeeze, beyond, .id] : Fin 3 → IncreasingMap) i)
      ((![negExp, exp, .id] : Fin 3 → IncreasingMap) i))
    fun i i' h hi x y => by
      rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((mix_lt (squeeze_lt x) (negExp_neg x)).trans
          (lt_mix (two_lt_beyond y) (exp_pos y))).ne
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)

theorem isTame_dotPlanesStrips : IsTame dotPlanesStrips :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isAxial_dotPlanesStrips (t : unitInterval) : IsAxial (dotPlanesStrips t) :=
  isAxial_strips _ _ _ (by decide) fun i i' h hi x y => by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (mix_lt (squeeze_lt x) (negExp_neg x)).trans (lt_mix (two_lt_beyond y) (exp_pos y))
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

theorem dotPlanesStrips_zero : dotPlanesStrips 0 = dotPlanes := by
  refine eq_of_complexMap rfl fun i z => ?_
  rw [dotPlanesStrips, dotPlanes, complexMap_strips, complexMap_strips]
  simp

theorem dotPlanesStrips_one : dotPlanesStrips 1 = mulLeftMap := by
  refine eq_of_complexMap rfl fun i z => ?_
  rw [dotPlanesStrips, mulLeftMap, complexMap_strips, complexMap_strips]
  simp

/-- `dotPlanes` joined to the multiplication of the first two of three planes. -/
def dotBack : Path dotPlanes.toHom.{u} mulLeftMap.toHom :=
  (tamePath isTame_dotPlanesStrips).cast (congrArg PlanesEmbedding.toHom dotPlanesStrips_zero.symm)
    (congrArg PlanesEmbedding.toHom dotPlanesStrips_one.symm)

theorem isRowPath_dotBack : IsRowPath dotBack.{u} :=
  ⟨dotPlanesStrips, isTame_dotPlanesStrips, isAxial_dotPlanesStrips, fun _ => rfl⟩

theorem isRowPath_attachBack : IsRowPath attachBack.{u} :=
  ⟨attachStrips, isTame_attachStrips, isAxial_attachStrips, fun _ => rfl⟩

theorem isRowPath_planesAssocPath : IsRowPath planesAssocPath.{u} :=
  ⟨fun t => assocIsotopy t, isTame_assocIsotopy, isAxial_assocIsotopy, fun _ => rfl⟩

theorem isRowPath_planesRightUnitPath : IsRowPath planesRightUnitPath.{u} :=
  ⟨fun t => unitIsotopy .negExp t, isTame_unitIsotopy _, isAxial_unitIsotopy _, fun _ => rfl⟩

theorem isAxial_mulRightMap : IsAxial mulRightMap :=
  isAxial_strips _ _ _ (by decide) fun i i' h hi x y => by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact (negExp_neg x).trans (exp_pos y)

theorem isAxial_unitRightMap : IsAxial unitRightMap :=
  isAxial_strips _ _ _ monotone_const fun _ _ h _ => absurd h (by omega)

namespace HalfPlane

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

variable (σ ψ) in
/-- The reading at `dotPlanes`. -/
def dotRead :
    (Val σ 3 2).obj ⟨planesMor dotPlanes.toHom.{w + 1}⟩ ≅ DiscTuple.merge A.carrier 1 :=
  moveRead (planesPath dotBack) (mulLeftRead σ ψ)

/-- Moved along a path in a row or along another with the same ends, a reading is the same. -/
theorem moveRead_row {m : ℕ} {a b : planes.{w + 1} m ⟶ planes.{w + 1} 1} {p q : Path a b}
    (hp : IsRowPath p) (hq : IsRowPath q)
    {L : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)} (R : (Val σ m 1).obj ⟨planesMor b⟩ ≅ L) :
    moveRead (planesPath p) R = moveRead (planesPath q) R :=
  moveRead_congr (congrArg ((FundamentalGroupoid.map planesMor.{w + 1}).map) (hp.pathClass_eq hq)) R

/-- Moving along two isotopies of planes. -/
theorem moveRead_planes_trans {m n : ℕ} {a b c : planes.{w + 1} m ⟶ planes.{w + 1} n}
    (p : Path a b) (q : Path b c) {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    (R : (Val σ m n).obj ⟨planesMor c⟩ ≅ L) :
    moveRead (planesPath p) (moveRead (planesPath q) R) = moveRead (planesPath (p.trans q)) R := by
  rw [moveRead_trans, planesPath, planesPath, planesPath, Path.map_trans]

/-- An equation at the whole disc along a path in a row passes to moved readings. -/
theorem app_row_square {m : ℕ} {a b c d : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {L L' : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {R : (Val σ m 1).obj ⟨planesMor c⟩ ≅ L} {R' : (Val σ m 1).obj ⟨planesMor d⟩ ≅ L'}
    {S : Path c d} {x : Fin m → A.carrier} {y : A.carrier} {φ : L.obj x 0 ≅ y}
    {e : y = L'.obj x 0}
    (h : (moveRead (planesPath S) R').hom.app x 0 = R.hom.app x 0 ≫ φ.hom ≫ eqToHom e)
    (hS : IsRowPath S) {γ : Path a b} (hγ : IsRowPath γ) (P : Path b c) (hP : IsRowPath P)
    (Q : Path a d) (hQ : IsRowPath Q) {R₁ : (Val σ m 1).obj ⟨planesMor b⟩ ≅ L}
    {R₂ : (Val σ m 1).obj ⟨planesMor a⟩ ≅ L'} (h₁ : R₁ = moveRead (planesPath P) R)
    (h₂ : R₂ = moveRead (planesPath Q) R') :
    (moveRead (planesPath γ) R₁).hom.app x 0 =
      R₂.hom.app x 0 ≫ eqToHom e.symm ≫ φ.inv := by
  subst h₁ h₂
  have k := app_symm_cast (rfl : planesMor d = planesMor d) (planesPath S) R R' x
    (φ ≪≫ eqToIso e) h
  rw [castRead_rfl, castRead_rfl] at k
  rw [moveRead_planes_trans, moveRead_row (hγ.trans hP) (hQ.trans hS.symm),
    ← moveRead_planes_trans]
  exact (congrArg (_ ≫ ·) k).trans (Category.assoc _ _ _).symm

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- Along a path in a row, the two iterated attachments differ by the associator. -/
theorem attach_assoc
    (γ : Path
      (CategoryStruct.comp (X := planes.{w + 1} 3) (Y := planes 2) (Z := planes 1)
        mulRightMap.toHom attachPlanes.toHom)
      (CategoryStruct.comp (X := planes.{w + 1} 3) (Y := planes 2) (Z := planes 1)
        dotPlanes.toHom attachPlanes.toHom))
    (hγ : IsRowPath γ) (x : Fin 3 → A.carrier) :
    ((moveRead (planesPath γ) (V.planesComp (dotRead σ ψ) (attachRead σ ψ) rfl)).hom.app x 0 :
        _ ⟶ _) =
      (V.planesComp V.mulRightRead (attachRead σ ψ) rfl).hom.app x 0 ≫
        eqToHom (assocRight_label x).symm ≫ (α_ (x 0) (x 1) (x 2)).inv := by
  let P : Path (dotPlanes.toHom.{w + 1} ≫ attachPlanes.toHom)
      (mulLeftMap.toHom.{w + 1} ≫ mulMap.toHom) :=
    (dotBack.prod attachBack).map (Fam.continuous_comp_hom _ _ _)
  let Q : Path (mulRightMap.toHom.{w + 1} ≫ attachPlanes.toHom)
      (mulRightMap.toHom.{w + 1} ≫ mulMap.toHom) :=
    pathPrecomp (fun X Y Z => Fam.continuous_comp_hom X Y Z) mulRightMap.toHom attachBack rfl rfl
  exact app_row_square (V.assoc_planes.{w, w, w + 1, w + 1} x) isRowPath_planesAssocPath hγ
    P (isRowPath_dotBack.comp isRowPath_attachBack P fun _ => rfl)
    Q (isRowPath_attachBack.precomp isAxial_mulRightMap Q fun _ => rfl)
    (V.planesComp_move dotBack attachBack P (fun _ => rfl) rfl rfl _ _).symm
    (V.planesComp_move_right attachBack Q (fun _ => rfl) _ _)

/-- Along a path in a row, the attachment of the unit is the inverse right unitor. -/
theorem attach_unit
    (γ : Path (𝟙 (planes.{w + 1} 1))
      (CategoryStruct.comp (X := planes.{w + 1} 1) (Y := planes 2) (Z := planes 1)
        unitRightMap.toHom attachPlanes.toHom))
    (hγ : IsRowPath γ) (x : Fin 1 → A.carrier) :
    ((moveRead (planesPath γ) (V.planesComp V.unitRightRead (attachRead σ ψ) rfl)).hom.app x 0 :
        _ ⟶ _) =
      (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1)).hom.app x 0 ≫ (ρ_ (x 0)).inv ≫
        eqToHom (unitRight_label x) := by
  let Q : Path (unitRightMap.toHom.{w + 1} ≫ attachPlanes.toHom)
      (unitRightMap.toHom.{w + 1} ≫ mulMap.toHom) :=
    pathPrecomp (fun X Y Z => Fam.continuous_comp_hom X Y Z) unitRightMap.toHom attachBack rfl rfl
  have hQ : ∀ t, Q t = unitRightMap.toHom ≫ attachBack t := fun _ => rfl
  have e : moveRead (planesPath γ) (V.planesComp V.unitRightRead (attachRead σ ψ) rfl) =
      moveRead (planesPath (φ := 𝟙 (planes 1))
          (φ' := CategoryStruct.comp (Y := planes 2) unitRightMap.toHom mulMap.toHom)
          planesRightUnitPath.{w + 1})
        (V.planesComp V.unitRightRead (mulRead σ ψ) rfl) := by
    rw [attachRead, V.planesComp_move_right attachBack Q hQ, moveRead_planes_trans]
    exact moveRead_row (hγ.trans (isRowPath_attachBack.precomp isAxial_unitRightMap Q hQ))
      isRowPath_planesRightUnitPath _
  rw [e]
  exact V.unit_right_planes x

end ValComparison

end HalfPlane

end FactorizationHomology.Bridge

end
