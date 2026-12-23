/-
Readings on half planes as identifications of the data on families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesReadings
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PowerWords
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Legs

/-!
# Cells from readings

A reading of the value at a morphism of planes with the functor of a morphism of powers is an
identification of the data on planes; at composites these are the readings of composites.  Two
identifications into one plane are the same as soon as their components agree.

## Main definitions

* `HalfPlane.Agrees`: readings into one half plane with equal components.
* `HalfPlane.ValComparison.cellOf`: a reading as an identification.
* `HalfPlane.ValComparison.planesPick`: the identification at a projection.

## Main results

* `ValComparison.cellApp_composite`: identifications at composites are readings of composites.
* `sameCell_of_agree`: identifications with equal components are the same.
* `planesMor_eq_inert`, `inertHom_eq_planeProj`: selections are renumberings.
-/

universe w v u u₀

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- The projection of a family of planes keeps one plane. -/
theorem inertHom_eq_planeProj {n : ℕ} (j : Fin n) :
    inertHom (planes.{w + 1} n) j = planeProj j := by
  refine (inertHom_eq_pickHom (planes.{w + 1} n) j).trans (Subtype.ext (funext fun i => ?_))
  by_cases hi : i = j
  · subst hi
    refine (selectComponent_eq_some _ (if_pos rfl)).trans
      (pickComponent_apply (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _) 0).symm
  · exact (selectComponent_eq_none _ (if_neg hi)).trans
      (pickComponent_eq_inl (σ := fun _ : Fin 1 => j) fun _ => Ne.symm hi).symm

namespace HalfPlane

/-- A morphism that keeps chosen planes by the identity is a renumbering. -/
theorem planesMor_eq_inert {m n : ℕ} (φ : planes.{u₀} m ⟶ planes.{u₀} n)
    (q : Fin m → Option (Fin n)) (h : Mor.IsInert q)
    (hn : ∀ i, q i = none → φ.1 i = Sum.inl PUnit.unit)
    (hs : ∀ i j, q i = some j → φ.1 i = Sum.inr ⟨j, 𝟙 (Surface.plane.{u₀} false)⟩) :
    planesMor φ = Mor.inert q h := by
  refine Mor.ext (funext fun i => ?_) fun i a h₁ h₂ z => ?_
  · rw [index_planesMor, Mor.index_inert]
    cases hq : q i with
    | none => exact Fam.Hom.index_of_eq_inl _ (hn i hq)
    | some j => exact Fam.Hom.index_of_eq_inr _ (hs i j hq)
  · have hq : q i = some a := h₂
    have hm : planeMemberMap φ i = id := by
      show Sum.elim (fun _ => id) (fun p => planeComplexMap p.2) (φ.1 i) = id
      rw [hs i a hq]
      exact planeComplexMap_id.{u₀}
    refine Eq.trans ?_ (Mor.disc_inert _ h h₂ z).symm
    rw [disc_planesMor, hm, id_eq, spreadDisc.symm_apply_apply]

/-- The planes sent by a projection. -/
abbrev projIndex {n : ℕ} (j : Fin n) (i : Fin n) : Option (Fin 1) :=
  if i = j then some 0 else none

theorem isInert_projIndex {n : ℕ} (j : Fin n) : Mor.IsInert (projIndex j) :=
  fun a => ⟨j, by simp [Subsingleton.elim a 0], fun i hi => by
    by_contra hne
    simp [projIndex, hne] at hi⟩

theorem planesMor_inertHom {n : ℕ} (j : Fin n) :
    planesMor (inertHom (planes.{w + 1} n) j) = Mor.inert (projIndex j) (isInert_projIndex j) := by
  rw [inertHom_eq_planeProj]
  refine planesMor_eq_inert _ _ _ (fun i hi => ?_) fun i a hi => ?_
  · exact pickComponent_eq_inl (σ := fun _ : Fin 1 => j) fun _ e => by simp [← e, projIndex] at hi
  · obtain rfl : i = j := by
      by_contra hne
      simp [projIndex, hne] at hi
    obtain rfl := Subsingleton.elim a 0
    exact pickComponent_apply (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _) 0

section Agrees

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {l m n : ℕ}

/-- Readings into one half plane with equal components. -/
def Agrees {f g : Mor m 1} {L M : (Fin m → A) ⥤ (Fin 1 → A)} (a : (Val σ m 1).obj ⟨f⟩ ≅ L)
    (b : (Val σ m 1).obj ⟨g⟩ ≅ M) : Prop :=
  ∀ x, L.obj x 0 = M.obj x 0 ∧ HEq (a.hom.app x 0) (b.hom.app x 0)

variable {f g h : Mor m 1} {L M N : (Fin m → A) ⥤ (Fin 1 → A)}
  {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {b : (Val σ m 1).obj ⟨g⟩ ≅ M} {c : (Val σ m 1).obj ⟨h⟩ ≅ N}

theorem Agrees.symm (hab : Agrees a b) : Agrees b a :=
  fun x => ⟨(hab x).1.symm, (hab x).2.symm⟩

theorem Agrees.trans (hab : Agrees a b) (hbc : Agrees b c) : Agrees a c :=
  fun x => ⟨(hab x).1.trans (hbc x).1, (hab x).2.trans (hbc x).2⟩

theorem agrees_castRead (e : f = g) (b : (Val σ m 1).obj ⟨g⟩ ≅ M) : Agrees (castRead e b) b := by
  subst e
  rw [castRead_rfl]
  exact fun _ => ⟨rfl, HEq.rfl⟩

/-- Moving along isotopies through equal morphisms keeps agreement. -/
theorem Agrees.moveRead {f' g' : Mor m 1} (P : Path f' f) (Q : Path g' g) (hPQ : ∀ t, P t = Q t)
    (hab : Agrees a b) : Agrees (HalfPlane.moveRead P a) (HalfPlane.moveRead Q b) := by
  obtain rfl : f' = g' := P.source.symm.trans ((hPQ 0).trans Q.source)
  obtain rfl : f = g := P.target.symm.trans ((hPQ 1).trans Q.target)
  obtain rfl : P = Q := Path.ext (funext hPQ)
  intro x
  refine ⟨(hab x).1, ?_⟩
  rw [moveRead_app, moveRead_app]
  exact heq_comp_of_heq rfl rfl (hab x).1 HEq.rfl (hab x).2

/-- A reading given by an operation, at an equal morphism. -/
theorem IsNumRead.castRead {s : ℕ} {d : DiscEmbeddings orientation s}
    {Φ : (Fin s → A) → (Fin 1 → A)}
    {op : ∀ X : Fin s → A, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)} (e : f = g)
    {ν : Fin s ≃ Fibre g.index 0} (hb : IsNumRead (ψ := ψ) b op ν) :
    ∃ ν' : Fin s ≃ Fibre f.index 0, (∀ i, (ν' i).1 = (ν i).1) ∧
      IsNumRead (ψ := ψ) (HalfPlane.castRead e b) op ν' :=
  hb.congr e _ (fun x => (agrees_castRead e b x).1) fun x => (agrees_castRead e b x).2

/-- A cast of the second reading passes to the composite. -/
theorem ValComparison.readComp_castRead_right (V : ValComparison σ ψ) {f : Mor l m} {g g' : Mor m n}
    (e : g = g') {L : (Fin l → A) ⥤ (Fin m → A)} {M : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ l m).obj ⟨f⟩ ≅ L) (b : (Val σ m n).obj ⟨g'⟩ ≅ M) :
    V.readComp a (HalfPlane.castRead e b) =
      HalfPlane.castRead (congrArg f.comp e) (V.readComp a b) := by
  subst e
  rw [castRead_rfl, castRead_rfl]

end Agrees

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

namespace ValComparison

variable (V : ValComparison σ ψ) {l m n : ℕ}

/-- A reading with the functor of a morphism of powers, as an identification. -/
def cellOf {φ : planes.{w + 1} m ⟶ planes.{w + 1} n} {R : planesPower A m ⟶ planesPower A n}
    (hi : PrOp.Fam.Hom.index R = Fam.Hom.index φ)
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)} (a : (Val σ m n).obj ⟨planesMor φ⟩ ≅ L)
    (hL : L = PrOp.Fam.Hom.functor R) : (V.planesPseudo.val m n).obj ⟨φ⟩ ⟶ R :=
  cellOfIso ((V.planesPseudo.index_val φ).trans hi.symm) (a ≪≫ eqToIso hL)

/-- Its components are those of the reading. -/
theorem cellApp_cellOf {φ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {R : planesPower A m ⟶ planesPower A n} (hi : PrOp.Fam.Hom.index R = Fam.Hom.index φ)
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)} (a : (Val σ m n).obj ⟨planesMor φ⟩ ≅ L)
    (hL : L = PrOp.Fam.Hom.functor R) (x : Fin m → A.carrier) (j : Fin n) :
    L.obj x j = (PrOp.Fam.Hom.functor R).obj x j ∧
      HEq (cellApp (V.cellOf hi a hL) x j) (a.hom.app x j) := by
  subst hL
  refine ⟨rfl, heq_of_eq ?_⟩
  show (a ≪≫ Iso.refl _).hom.app x j = _
  rw [Iso.trans_refl]

/-- The identification at a composite is the reading of the composite. -/
theorem cellApp_composite {φ : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ : planes.{w + 1} m ⟶ planes.{w + 1} n} {R : planesPower A l ⟶ planesPower A m}
    {S : planesPower A m ⟶ planesPower A n} (hi : PrOp.Fam.Hom.index R = Fam.Hom.index φ)
    (hi' : PrOp.Fam.Hom.index S = Fam.Hom.index χ)
    {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)} (a : (Val σ l m).obj ⟨planesMor φ⟩ ≅ L)
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)} (b : (Val σ m n).obj ⟨planesMor χ⟩ ≅ M)
    (hL : L = PrOp.Fam.Hom.functor R) (hM : M = PrOp.Fam.Hom.functor S)
    (x : Fin l → A.carrier) (j : Fin n) :
    (PrOp.Fam.Hom.functor (R ≫ S)).obj x j = (L ⋙ M).obj x j ∧
      HEq (cellApp (V.planesPseudo.composite (V.cellOf hi a hL) (V.cellOf hi' b hM)) x j)
        ((V.planesComp a b (rfl : φ ≫ χ = _)).hom.app x j) := by
  subst hL hM
  refine ⟨rfl, heq_of_eq (congrFun ?_ j)⟩
  have ha : cellApp (V.cellOf hi a rfl) x = a.hom.app x := by
    show (a ≪≫ Iso.refl _).hom.app x = _
    rw [Iso.trans_refl]
  have hb : ∀ y, cellApp (V.cellOf hi' b rfl) y = b.hom.app y := fun y => by
    show (b ≪≫ Iso.refl _).hom.app y = _
    rw [Iso.trans_refl]
  refine (cellApp_comp (V.planesPseudo.comp φ χ (φ ≫ χ) rfl)
    (hcomp (V.cellOf hi a rfl) (V.cellOf hi' b rfl)) x).trans ?_
  rw [cellApp_hcomp', ha, hb]
  refine (congrArg (· ≫ _) (V.cellApp_cell_eq (planesMor φ) (planesMor χ)
    ((planesMor_comp φ χ).symm.trans rfl) x)).trans ?_
  show _ = (eqToHom (congrArg (fun c => (Val σ l n).obj ⟨c⟩) (planesMor_comp φ χ))).app x ≫
    (V.readComp a b).hom.app x
  rw [readComp_app, eqToHom_app]
  exact Category.assoc _ _ _

/-- The identification at a projection. -/
def planesPick (n : ℕ) (j : Fin n) :
    (V.planesPseudo.val n 1).obj ⟨inertHom (planes.{w + 1} n) j⟩ ⟶
      PrOp.Fam.Hom.proj (planesPower A n) j :=
  V.cellOf ((funext fun i => PrOp.Fam.Hom.index_proj (planesPower A n) j i).trans
      (index_inertHom (planes.{w + 1} n) j).symm)
    (pickRead σ ψ (projIndex j) (isInert_projIndex j) (planesMor_inertHom j))
    (functor_proj j _ _ (if_pos rfl))

/-- Identifications into one plane at equal morphisms with equal components are the same. -/
theorem sameCell_of_agree {f f' : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {R R' : planesPower A m ⟶ planesPower A 1}
    (a : (V.planesPseudo.val m 1).obj ⟨f⟩ ⟶ R) (a' : (V.planesPseudo.val m 1).obj ⟨f'⟩ ⟶ R')
    (e : f = f')
    (h : ∀ x : Fin m → A.carrier,
      (PrOp.Fam.Hom.functor R).obj x 0 = (PrOp.Fam.Hom.functor R').obj x 0 ∧
        HEq (cellApp a x 0) (cellApp a' x 0)) :
    V.planesPseudo.SameCell a a' := by
  subst e
  have hR : PrOp.Fam.Hom.functor R = PrOp.Fam.Hom.functor R' := by
    refine functor_ext_entries (m := m) (n := 1) (C := A.carrier)
      (fun x j => by obtain rfl := Subsingleton.elim j 0; exact (h x).1) fun {x y} u j => ?_
    obtain rfl := Subsingleton.elim j 0
    have key : ∀ {z z' p p' q q' : A.carrier} (hp : p = p') (hq : q = q') {s : z ⟶ z'}
        {b : z ⟶ p} {b' : z ⟶ p'} {c : z' ⟶ q} {c' : z' ⟶ q'} {r : p ⟶ q} {r' : p' ⟶ q'},
        IsIso b → HEq b b' → HEq c c' → s ≫ c = b ≫ r → s ≫ c' = b' ≫ r' → HEq r r' := by
      intro z z' p p' q q' hp hq s b b' c c' r r' hb h₁ h₂ h₃ h₄
      subst hp hq h₁ h₂
      exact heq_of_eq ((cancel_epi b).1 (h₃.symm.trans h₄))
    have hb : IsIso (cellApp a x 0) :=
      ⟨a.1.inv.app x 0, congrFun (a.1.hom_inv_id_app x) 0, congrFun (a.1.inv_hom_id_app x) 0⟩
    exact key (h x).1 (h y).1 hb (h x).2 (h y).2 (congrFun (cellApp_naturality a u) 0)
      (congrFun (cellApp_naturality a' u) 0)
  obtain rfl : R = R' :=
    Hom.ext' ((index_eq_of_cell a).symm.trans (index_eq_of_cell a')) hR
  exact ⟨rfl, rfl, (Category.comp_id a).trans ((cell_ext fun x => funext fun j => by
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact eq_of_heq (h x).2).trans (Category.id_comp a').symm)⟩

end ValComparison

end HalfPlane

end FactorizationHomology.Bridge

end
