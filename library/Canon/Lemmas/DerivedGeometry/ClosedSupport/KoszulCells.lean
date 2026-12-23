import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellFibration
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Cell

/-!
# The Koszul algebra of finitely many functions

For degree-zero cycles `f₁, …, f_r` of a commutative dg algebra `R` over a `ℚ`-algebra, the algebra
`R[e₁, …, e_r]` with `d e_a = f_a`, built one cell of degree one at a time. It is semifree over a
semifree `R`, restriction along `R → R[e]` is a Kan fibration of mapping spaces, and a map
`R → R'` carrying the cycles to given ones extends to a pushout of mapping spaces.

* `DerivedGeometry.koszulAlgebra`, `DerivedGeometry.koszulIncl`: the algebra and its map.
* `DerivedGeometry.koszulMap`: the extension of a map.
* `DerivedGeometry.isPullback_mapsPrecomp_koszulMap`: maps out of the square form a pullback.
-/

universe u

open CategoryTheory SimplicialCategory HomotopicalAlgebra CommDGAlgCat
open SSet.modelCategoryQuillen

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The Koszul algebra with the map into it. -/
noncomputable def koszulPair (R : CommDGAlgCat.{u} k) :
    ∀ r : ℕ, (Fin r → zeroCycles R) → (E : CommDGAlgCat.{u} k) × (R ⟶ E)
  | 0, _ => ⟨R, 𝟙 R⟩
  | r + 1, f =>
    let c := oneCell (B := (koszulPair R r (Fin.init f)).1)
      (zeroCyclesMap (koszulPair R r (Fin.init f)).2 (f (Fin.last r))).2.1
      (zeroCyclesMap (koszulPair R r (Fin.init f)).2 (f (Fin.last r))).2.2
    ⟨c.total, (koszulPair R r (Fin.init f)).2 ≫ c.incl⟩

variable {R R' : CommDGAlgCat.{u} k} {r : ℕ}

/-- The Koszul algebra of cycles of degree zero. -/
noncomputable abbrev koszulAlgebra (f : Fin r → zeroCycles R) : CommDGAlgCat.{u} k :=
  (koszulPair R r f).1

/-- The map into the Koszul algebra. -/
noncomputable abbrev koszulIncl (f : Fin r → zeroCycles R) : R ⟶ koszulAlgebra f :=
  (koszulPair R r f).2

/-- The last step of a Koszul algebra. -/
noncomputable abbrev koszulLastCell (f : Fin (r + 1) → zeroCycles R) :
    CellExtension (koszulAlgebra (Fin.init f)) :=
  oneCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
    (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2

theorem koszulIncl_succ (f : Fin (r + 1) → zeroCycles R) :
    koszulIncl f = koszulIncl (Fin.init f) ≫ (koszulLastCell f).incl :=
  rfl

/-- The Koszul algebra of a semifree algebra is semifree. -/
theorem isSemifree_koszulAlgebra (hR : IsSemifree R) :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R), IsSemifree (koszulAlgebra f)
  | 0, _ => hR
  | _ + 1, f => CellExtension.isSemifree_total _ (isSemifree_koszulAlgebra hR (Fin.init f))

omit [Algebra ℚ k] in
/-- Squares with pullbacks of mapping spaces paste. -/
theorem isPullback_mapsPrecomp_paste {A B E A' B' E' S : CommDGAlgCat.{u} k} {i : A ⟶ B}
    {j : B ⟶ E} {i' : A' ⟶ B'} {j' : B' ⟶ E'} {ψ : A ⟶ A'} {χ : B ⟶ B'} {χ' : E ⟶ E'}
    (h₁ : IsPullback (mapsPrecomp S χ') (mapsPrecomp S j') (mapsPrecomp S j) (mapsPrecomp S χ))
    (h₂ : IsPullback (mapsPrecomp S χ) (mapsPrecomp S i') (mapsPrecomp S i) (mapsPrecomp S ψ)) :
    IsPullback (mapsPrecomp S χ') (mapsPrecomp S (i' ≫ j')) (mapsPrecomp S (i ≫ j))
      (mapsPrecomp S ψ) := by
  rw [mapsPrecomp_comp, mapsPrecomp_comp]
  exact h₁.paste_vert h₂

omit [Algebra ℚ k] in
/-- Restrictions that are Kan fibrations compose. -/
theorem fibration_mapsPrecomp_comp {A B E S : CommDGAlgCat.{u} k} (i : A ⟶ B) (j : B ⟶ E)
    [Fibration (mapsPrecomp S i)] [Fibration (mapsPrecomp S j)] :
    Fibration (mapsPrecomp S (i ≫ j)) := by
  rw [mapsPrecomp_comp]
  infer_instance

/-- Restriction along one cell is a Kan fibration. -/
theorem fibration_mapsPrecomp_oneCell {B : CommDGAlgCat.{u} k} {a : B.obj.carrier}
    (ha : a ∈ B.obj.deg 0) (hda : B.obj.d a = 0) (S : CommDGAlgCat.{u} k) :
    Fibration (mapsPrecomp S (oneCell ha hda).incl) :=
  fibration_mapsPrecomp_ofCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => a)
    (fun _ => by simpa using ha) (fun _ => hda) S

/-- Restriction along the Koszul algebra is a Kan fibration of mapping spaces. -/
theorem fibration_mapsPrecomp_koszulIncl (S : CommDGAlgCat.{u} k) :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R), Fibration (mapsPrecomp S (koszulIncl f))
  | 0, _ => by
    show Fibration (mapsPrecomp S (𝟙 R))
    rw [mapsPrecomp_id]
    infer_instance
  | r + 1, f => by
    have := fibration_mapsPrecomp_koszulIncl S (Fin.init f)
    have := fibration_mapsPrecomp_oneCell
      (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2 S
    exact fibration_mapsPrecomp_comp (koszulIncl (Fin.init f)) (koszulLastCell f).incl

section OneCell

variable {B B' : CommDGAlgCat.{u} k} (φ : B ⟶ B') {a : B.obj.carrier} {a' : B'.obj.carrier}
  (ha : a ∈ B.obj.deg 0) (hda : B.obj.d a = 0) (ha' : a' ∈ B'.obj.deg 0) (hda' : B'.obj.d a' = 0)

/-- The map of the extensions by one cell along a map carrying one cycle to the other. -/
noncomputable def oneCellMap (h : φ.hom.toAlgHom a = a') :
    (oneCell ha hda).total ⟶ (oneCell ha' hda').total :=
  CellExtension.liftCycles _ _ _ _ (φ ≫ (oneCell ha' hda').incl)
    (y := fun _ => oneCellGen ha' hda') (fun _ => by simpa using oneCellGen_mem ha' hda')
    fun _ => by
      subst h
      exact d_oneCellGen ha' hda'

theorem incl_oneCellMap (h : φ.hom.toAlgHom a = a') :
    (oneCell ha hda).incl ≫ oneCellMap φ ha hda ha' hda' h = φ ≫ (oneCell ha' hda').incl :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem oneCellMap_gen (h : φ.hom.toAlgHom a = a') :
    (oneCellMap φ ha hda ha' hda' h).hom.toAlgHom (oneCellGen ha hda) = oneCellGen ha' hda' :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ PUnit.unit

/-- Maps out of the square of one cell are a pullback. -/
theorem isPullback_mapsPrecomp_oneCellMap (h : φ.hom.toAlgHom a = a')
    (S : CommDGAlgCat.{u} k) :
    IsPullback (mapsPrecomp S (oneCellMap φ ha hda ha' hda' h))
      (mapsPrecomp S (oneCell ha' hda').incl)
      (mapsPrecomp S (oneCell ha hda).incl) (mapsPrecomp S φ) := by
  subst h
  exact isPullback_mapsPrecomp_pushCells _ _ _ _ φ S

end OneCell

omit [Algebra ℚ k] in
/-- A square carries a cycle with its image to the cycle with that image. -/
theorem map_last_cycle {B B' : CommDGAlgCat.{u} k} {i : R ⟶ B} {i' : R' ⟶ B'} (ψ : R ⟶ R')
    {χ : B ⟶ B'} (hχ : i ≫ χ = ψ ≫ i') {a : zeroCycles R} {a' : zeroCycles R'}
    (h : zeroCyclesMap ψ a = a') :
    χ.hom.toAlgHom (zeroCyclesMap i a).1 = (zeroCyclesMap i' a').1 := by
  subst h
  exact congrArg (fun F : R ⟶ B' => F.hom.toAlgHom a.1) hχ

/-- The extension of a map to Koszul algebras, with its square. -/
noncomputable def koszulMapPair (ψ : R ⟶ R') :
    ∀ (r : ℕ) (f : Fin r → zeroCycles R) (f' : Fin r → zeroCycles R'),
      (∀ a, zeroCyclesMap ψ (f a) = f' a) →
        {χ : koszulAlgebra f ⟶ koszulAlgebra f' // koszulIncl f ≫ χ = ψ ≫ koszulIncl f'}
  | 0, _, _, _ => ⟨ψ, (Category.id_comp ψ).trans (Category.comp_id ψ).symm⟩
  | r + 1, f, f', h =>
    let χ := koszulMapPair ψ r (Fin.init f) (Fin.init f') fun a => h a.castSucc
    ⟨oneCellMap χ.1 (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2
      (zeroCyclesMap (koszulIncl (Fin.init f')) (f' (Fin.last r))).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f')) (f' (Fin.last r))).2.2
      (map_last_cycle ψ χ.2 (h (Fin.last r))),
      (Category.assoc (koszulIncl (Fin.init f)) (koszulLastCell f).incl _).trans
        ((congrArg (koszulIncl (Fin.init f) ≫ ·) (incl_oneCellMap χ.1 _ _ _ _ _)).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (koszulLastCell f').incl) χ.2)).trans
            (Category.assoc _ _ _)))⟩

variable {f : Fin r → zeroCycles R} {f' : Fin r → zeroCycles R'}

/-- The extension of a map to Koszul algebras. -/
noncomputable def koszulMap (ψ : R ⟶ R') (h : ∀ a, zeroCyclesMap ψ (f a) = f' a) :
    koszulAlgebra f ⟶ koszulAlgebra f' :=
  (koszulMapPair ψ r f f' h).1

theorem koszulIncl_koszulMap (ψ : R ⟶ R') (h : ∀ a, zeroCyclesMap ψ (f a) = f' a) :
    koszulIncl f ≫ koszulMap ψ h = ψ ≫ koszulIncl f' :=
  (koszulMapPair ψ r f f' h).2

/-- **Maps out of the square of Koszul algebras are a pullback.** -/
theorem isPullback_mapsPrecomp_koszulMap (ψ : R ⟶ R') (S : CommDGAlgCat.{u} k) :
    ∀ {r : ℕ} {f : Fin r → zeroCycles R} {f' : Fin r → zeroCycles R'}
      (h : ∀ a, zeroCyclesMap ψ (f a) = f' a),
      IsPullback (mapsPrecomp S (koszulMap ψ h)) (mapsPrecomp S (koszulIncl f'))
        (mapsPrecomp S (koszulIncl f)) (mapsPrecomp S ψ)
  | 0, f, f', h => by
    show IsPullback (mapsPrecomp S ψ) (mapsPrecomp S (𝟙 R')) (mapsPrecomp S (𝟙 R)) (mapsPrecomp S ψ)
    rw [mapsPrecomp_id, mapsPrecomp_id]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  | r + 1, f, f', h => by
    have h₁ := isPullback_mapsPrecomp_koszulMap ψ S (f := Fin.init f) (f' := Fin.init f')
      fun a => h a.castSucc
    exact isPullback_mapsPrecomp_paste (isPullback_mapsPrecomp_oneCellMap _ _ _ _ _
      (map_last_cycle ψ (koszulIncl_koszulMap ψ fun a => h a.castSucc) (h (Fin.last r))) S) h₁

end DerivedGeometry
