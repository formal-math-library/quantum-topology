/-
Associativity and unit of the attachments beside the marked plane, on the restricted data.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.ReflectedLaws
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachLaws
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAttachRows
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedHomotopyReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStandard

/-!
# The laws of the attachments beside the marked plane

Along a path of marked and unmarked planes that lies over a path in a row, the two iterated
attachments differ by the associator of the action, and no disc attached differs from the
identity by its unitor.

* `HalfPlane.ValComparison.read_moved`, `read_composite`, `read_identity`: the data read.
* `read_attach_assoc`, `read_attach_unit`: the iterated attachments of planes, read.
* `SquareZero.assoc_reflected`, `unit_reflected`: the structural isomorphisms, reflected.
* `markedAttachAssoc`, `markedAttachUnit`: the two laws.
* `attach_assoc_pieces`, `attach_unit_pieces`: the laws along the lifted isotopies.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction InfinityCat
  InfinityCat.OperadicNerve Canon
open ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam Disk2Op

universe w

namespace HalfPlane

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}
  {l m n : ℕ}

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The comparison at a composite, read. -/
theorem read_composite {φ φ' : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ χ' : planes.{w + 1} m ⟶ planes.{w + 1} n} {θ : planes.{w + 1} l ⟶ planes.{w + 1} n}
    (e : φ ≫ χ = θ) (hφ : φ = φ') (hχ : χ = χ') (hθ : θ = φ' ≫ χ')
    {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {N : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    (a : (Val σ l m).obj ⟨planesMor φ'⟩ ≅ L) (b : (Val σ m n).obj ⟨planesMor χ'⟩ ≅ N)
    (x : Fin l → A.carrier) :
    cellApp (V.planesPseudo.comp φ χ θ e) x ≫
        ((Val σ m n).obj ⟨planesMor χ⟩).map ((castRead (congrArg planesMor hφ) a).hom.app x) ≫
          (castRead (congrArg planesMor hχ) b).hom.app (L.obj x) =
      (castRead (congrArg planesMor hθ) (V.planesComp a b rfl)).hom.app x := by
  subst hφ hχ e
  simp only [castRead_rfl]
  refine (congrArg (· ≫ _) (V.cellApp_cell_eq (planesMor φ) (planesMor χ)
    ((planesMor_comp φ χ).symm.trans rfl) x)).trans ?_
  show _ = (eqToHom (congrArg (fun c => (Val σ l n).obj ⟨c⟩) (planesMor_comp φ χ))).app x ≫
    (V.readComp a b).hom.app x
  rw [readComp_app, eqToHom_app]
  exact Category.assoc _ _ _

/-- A path followed by the comparison at a composite, read. -/
theorem read_moved {φ φ' : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ χ' : planes.{w + 1} m ⟶ planes.{w + 1} n} {θ θ₀ θ₀' : planes.{w + 1} l ⟶ planes.{w + 1} n}
    (e : φ ≫ χ = θ) (hφ : φ = φ') (hχ : χ = χ') (h₀ : θ₀ = θ₀') (q : Path θ₀ θ)
    (γ : Path θ₀' (φ' ≫ χ')) (hq : ∀ t, q t = γ t)
    {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {N : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    (a : (Val σ l m).obj ⟨planesMor φ'⟩ ≅ L) (b : (Val σ m n).obj ⟨planesMor χ'⟩ ≅ N)
    (x : Fin l → A.carrier) :
    cellApp ((V.planesPseudo.val l n).map (X := ⟨θ₀⟩) (Y := ⟨θ⟩)
          (Path.Homotopic.Quotient.mk q)) x ≫
        cellApp (V.planesPseudo.comp φ χ θ e) x ≫
          ((Val σ m n).obj ⟨planesMor χ⟩).map ((castRead (congrArg planesMor hφ) a).hom.app x) ≫
            (castRead (congrArg planesMor hχ) b).hom.app (L.obj x) =
      (castRead (congrArg planesMor h₀)
        (moveRead (planesPath γ) (V.planesComp a b rfl))).hom.app x := by
  subst hφ hχ e h₀
  obtain rfl : q = γ := Path.ext (funext hq)
  have h := V.read_composite (θ := φ ≫ χ) rfl rfl rfl rfl a b x
  simp only [castRead_rfl] at h ⊢
  rw [h]
  rfl

/-- The identification at a morphism equal to the identity, read. -/
theorem cellApp_unitCell_cast {a : Mor n n} (ha : a = Mor.id n) (x : Fin n → A.carrier) :
    cellApp (unitCell σ ψ a ha) x = (castRead ha (idAt σ ψ n)).hom.app x := by
  subst ha
  rw [castRead_rfl]
  exact cellApp_unitCell x

/-- The comparison at an identity, read. -/
theorem read_identity {u : planes.{w + 1} n ⟶ planes.{w + 1} n} (hu : u = 𝟙 _)
    (x : Fin n → A.carrier) :
    cellApp (eqToHom (congrArg (fun u => (V.planesPseudo.val n n).obj ⟨u⟩) hu) ≫
        V.planesPseudo.unit n) x =
      (castRead (congrArg planesMor hu) (castRead (planesMor_id n) (idAt σ ψ n))).hom.app x := by
  subst hu
  rw [castRead_rfl]
  exact (congrArg (fun c => cellApp c x) (Category.id_comp (V.planesPseudo.unit n))).trans
    (cellApp_unitCell_cast (planesMor_id n) x)

/-- An equation of moved readings at composites, on the comparisons at those composites. -/
theorem read_moved_comp {φ₀ φ₀' : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ₀ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {L L' L'' : (planesPower A l).total ⥤ (planesPower A m).total}
    {N : (planesPower A m).total ⥤ (planesPower A 1).total} {x : (planesPower A l).total}
    {a : (Val σ l m).obj ⟨planesMor φ₀⟩ ≅ L} {a' : (Val σ l m).obj ⟨planesMor φ₀'⟩ ≅ L'}
    {b : (Val σ m 1).obj ⟨planesMor χ₀⟩ ≅ N} {γ : Path (φ₀' ≫ χ₀) (φ₀ ≫ χ₀)}
    {ω : (L' ⋙ N).obj x 0 ⟶ (L ⋙ N).obj x 0}
    (hk : (moveRead (planesPath γ) (V.planesComp a b rfl)).hom.app x 0 =
      (V.planesComp a' b rfl).hom.app x 0 ≫ ω)
    {φ φ' : planes.{w + 1} l ⟶ planes.{w + 1} m} {χ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {θ θ' : planes.{w + 1} l ⟶ planes.{w + 1} 1} (e : φ ≫ χ = θ) (e' : φ' ≫ χ = θ')
    (hφ : φ = φ₀) (hφ' : φ' = φ₀') (hχ : χ = χ₀) (q : Path θ' θ) (hq : ∀ t, q t = γ t)
    {h : L' = L''} {a'' : (Val σ l m).obj ⟨planesMor φ₀'⟩ ≅ L''} (ha : a'' = a' ≪≫ eqToIso h)
    (φ₁ : N.obj (L''.obj x) ⟶ N.obj (L.obj x))
    (hφ₁ : eqToHom (congrArg (fun F => (F ⋙ N).obj x 0) h.symm) ≫ ω = φ₁ 0) :
    cellApp ((V.planesPseudo.val l 1).map (X := ⟨θ'⟩) (Y := ⟨θ⟩)
          (Path.Homotopic.Quotient.mk q)) x ≫
        cellApp (V.planesPseudo.comp φ χ θ e) x ≫
          (Hom.functor ((V.planesPseudo.val m 1).obj ⟨χ⟩)).map
              ((castRead (congrArg planesMor hφ) a).hom.app x) ≫
            (castRead (congrArg planesMor hχ) b).hom.app (L.obj x) =
      (cellApp (V.planesPseudo.comp φ' χ θ' e') x ≫
          (Hom.functor ((V.planesPseudo.val m 1).obj ⟨χ⟩)).map
              ((castRead (congrArg planesMor hφ') a'').hom.app x) ≫
            (castRead (congrArg planesMor hχ) b).hom.app (L''.obj x)) ≫ φ₁ := by
  subst ha h hφ hφ' hχ e e'
  funext j
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hφ₁)
  refine (congrFun (V.read_moved rfl rfl rfl rfl q γ hq a b x) 0).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrFun (V.read_composite rfl rfl rfl rfl _ b x) 0).symm)
  simp only [eqToIso_refl, Iso.trans_refl, eqToHom_refl, Category.id_comp]
  rw [castRead_rfl, castRead_rfl]
  exact hk

/-- An equation of a moved reading and that of the identity, on the comparisons. -/
theorem read_moved_identity {φ₀ : planes.{w + 1} 1 ⟶ planes.{w + 1} m}
    {χ₀ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {L L' : (planesPower A 1).total ⥤ (planesPower A m).total}
    {N : (planesPower A m).total ⥤ (planesPower A 1).total} {x : (planesPower A 1).total}
    {a : (Val σ 1 m).obj ⟨planesMor φ₀⟩ ≅ L} {b : (Val σ m 1).obj ⟨planesMor χ₀⟩ ≅ N}
    {γ : Path (𝟙 (planes.{w + 1} 1)) (φ₀ ≫ χ₀)} {ω : x 0 ⟶ (L ⋙ N).obj x 0}
    (hk : (moveRead (planesPath γ) (V.planesComp a b rfl)).hom.app x 0 =
      (castRead (planesMor_id 1) (idAt σ ψ 1)).hom.app x 0 ≫ ω)
    {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} m} {χ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {θ u : planes.{w + 1} 1 ⟶ planes.{w + 1} 1} (e : φ ≫ χ = θ) (hu : u = 𝟙 _) (hφ : φ = φ₀)
    (hχ : χ = χ₀) (q : Path u θ) (hq : ∀ t, q t = γ t)
    {h : L = L'} {a₁ : (Val σ 1 m).obj ⟨planesMor φ₀⟩ ≅ L'} (ha : a₁ = a ≪≫ eqToIso h)
    (φ₁ : x ⟶ N.obj (L'.obj x))
    (hφ₁ : ω ≫ eqToHom (congrArg (fun F => (F ⋙ N).obj x 0) h) = φ₁ 0) :
    cellApp ((V.planesPseudo.val 1 1).map (X := ⟨u⟩) (Y := ⟨θ⟩)
          (Path.Homotopic.Quotient.mk q)) x ≫
        cellApp (V.planesPseudo.comp φ χ θ e) x ≫
          (Hom.functor ((V.planesPseudo.val m 1).obj ⟨χ⟩)).map
              ((castRead (congrArg planesMor hφ) a₁).hom.app x) ≫
            (castRead (congrArg planesMor hχ) b).hom.app (L'.obj x) =
      cellApp (eqToHom (congrArg (fun u => (V.planesPseudo.val 1 1).obj ⟨u⟩) hu) ≫
          V.planesPseudo.unit 1) x ≫ φ₁ := by
  subst ha h hφ hχ e hu
  rw [V.read_identity (n := 1) rfl x]
  funext j
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  refine (congrFun
    (V.read_moved (l := 1) (m := m) (n := 1) rfl rfl rfl rfl q γ hq _ b x) 0).trans ?_
  simp only [eqToIso_refl, Iso.trans_refl, castRead_rfl]
  rw [eqToHom_refl, Category.comp_id] at hφ₁
  subst hφ₁
  exact hk

end ValComparison

end HalfPlane

/-- The labels of the multiplication of the last two of three planes. -/
theorem mulRight_label (B : Type (w + 1)) [Category.{w} B] [MonoidalCategory B] :
    HalfPlane.inertLabel (A := B) _ (HalfPlane.Mor.isInert_equiv (rotateThree 0)) ⋙
        DiscTuple.merge B 1 ⋙
          HalfPlane.inertLabel _ (HalfPlane.Mor.isInert_equiv (swapFirst 0)) =
      tensorLastFun B := by
  rw [HalfPlane.inertLabel_eq_comap _ (HalfPlane.Mor.isInert_equiv (rotateThree 0)) ![1, 2, 0]
      (fun j => by fin_cases j <;> rfl),
    HalfPlane.inertLabel_eq_comap _ (HalfPlane.Mor.isInert_equiv (swapFirst 0)) ![1, 0]
      (fun j => by fin_cases j <;> rfl)]
  rfl

/-- The labels of the unit put on the right. -/
theorem unitRight_fun (B : Type (w + 1)) [Category.{w} B] [MonoidalCategory B] :
    DiscTuple.addUnit B 1 ⋙
        HalfPlane.inertLabel _ (HalfPlane.Mor.isInert_equiv (swapFirst 0)) =
      unitLastFun B := by
  rw [HalfPlane.inertLabel_eq_comap _ (HalfPlane.Mor.isInert_equiv (swapFirst 0)) ![1, 0]
      (fun j => by fin_cases j <;> rfl)]
  rfl

/-- The inverse associator of three objects, as a map of one-tuples. -/
def assocTuple {B : Type (w + 1)} [Category.{w} B] [MonoidalCategory B] (x : Fin 3 → B) :
    (DiscTuple.merge B 0).obj ((tensorLastFun B).obj x) ⟶
      (DiscTuple.merge B 0).obj ((DiscTuple.merge B 1).obj x) :=
  fun j => match j with
    | 0 => (α_ (x 0) (x 1) (x 2)).inv

/-- The inverse unitor of an object, as a map of one-tuples. -/
def unitTuple {B : Type (w + 1)} [Category.{w} B] [MonoidalCategory B] (x : Fin 1 → B) :
    x ⟶ (DiscTuple.merge B 0).obj ((unitLastFun B).obj x) :=
  fun j => match j with
    | 0 => (ρ_ (x 0)).inv

namespace HalfPlane.ValComparison

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}
  (V : ValComparison σ ψ)

/-- On the comparisons at two composites over those of the attachments, the associator. -/
theorem read_attach_assoc {φ φ' : planes.{w + 1} 3 ⟶ planes.{w + 1} 2}
    {χ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {θ θ' : planes.{w + 1} 3 ⟶ planes.{w + 1} 1}
    (e : φ ≫ χ = θ) (e' : φ' ≫ χ = θ') (hφ : φ = dotPlanes.toHom)
    (hφ' : φ' = mulRightMap.toHom) (hχ : χ = attachPlanes.toHom) (q : Path θ' θ)
    (γ : Path
      (CategoryStruct.comp (X := planes.{w + 1} 3) (Y := planes 2) (Z := planes 1)
        mulRightMap.toHom attachPlanes.toHom)
      (CategoryStruct.comp (X := planes.{w + 1} 3) (Y := planes 2) (Z := planes 1)
        dotPlanes.toHom attachPlanes.toHom))
    (hq : ∀ t, q t = γ t) (hγ : IsRowPath γ)
    {a'' : (Val σ 3 2).obj ⟨planesMor mulRightMap.toHom.{w + 1}⟩ ≅ tensorLastFun A.carrier}
    (ha : a'' = V.mulRightRead ≪≫ eqToIso (mulRight_label A.carrier))
    {L L'' : (planesPower A 3).total ⥤ (planesPower A 2).total}
    {N : (planesPower A 2).total ⥤ (planesPower A 1).total}
    (hL : DiscTuple.merge A.carrier 1 = L) (hL'' : tensorLastFun A.carrier = L'')
    (hN : DiscTuple.merge A.carrier 0 = N)
    {r : Hom.functor ((V.planesPseudo.val 3 2).obj ⟨φ⟩) ≅ L}
    (hr : r ≍ castRead (congrArg planesMor hφ) (dotRead σ ψ))
    {r' : Hom.functor ((V.planesPseudo.val 3 2).obj ⟨φ'⟩) ≅ L''}
    (hr' : r' ≍ castRead (congrArg planesMor hφ') a'')
    {s : Hom.functor ((V.planesPseudo.val 2 1).obj ⟨χ⟩) ≅ N}
    (hs : s ≍ castRead (congrArg planesMor hχ) (attachRead σ ψ))
    (x : (planesPower A 3).total) {φ₁ : N.obj (L''.obj x) ⟶ N.obj (L.obj x)}
    (hφ₁ : φ₁ ≍ assocTuple (B := A.carrier) x) :
    cellApp ((V.planesPseudo.val 3 1).map (X := ⟨θ'⟩) (Y := ⟨θ⟩)
          (Path.Homotopic.Quotient.mk q)) x ≫
        cellApp (V.planesPseudo.comp φ χ θ e) x ≫
          (Hom.functor ((V.planesPseudo.val 2 1).obj ⟨χ⟩)).map (r.hom.app x) ≫
            s.hom.app (L.obj x) =
      (cellApp (V.planesPseudo.comp φ' χ θ' e') x ≫
          (Hom.functor ((V.planesPseudo.val 2 1).obj ⟨χ⟩)).map (r'.hom.app x) ≫
            s.hom.app (L''.obj x)) ≫ φ₁ := by
  subst hL hL'' hN
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hr'
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hφ₁
  exact V.read_moved_comp (V.attach_assoc γ hγ x) e e' hφ hφ' hχ q hq ha _
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))

/-- On the comparisons at an identity and a composite over that of the attachment, the unitor. -/
theorem read_attach_unit {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {χ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {θ u : planes.{w + 1} 1 ⟶ planes.{w + 1} 1}
    (e : φ ≫ χ = θ) (hu : u = 𝟙 _) (hφ : φ = unitRightMap.toHom)
    (hχ : χ = attachPlanes.toHom) (q : Path u θ)
    (γ : Path (𝟙 (planes.{w + 1} 1))
      (CategoryStruct.comp (X := planes.{w + 1} 1) (Y := planes 2) (Z := planes 1)
        unitRightMap.toHom attachPlanes.toHom))
    (hq : ∀ t, q t = γ t) (hγ : IsRowPath γ)
    {a' : (Val σ 1 2).obj ⟨planesMor unitRightMap.toHom.{w + 1}⟩ ≅ unitLastFun A.carrier}
    (ha : a' = V.unitRightRead ≪≫ eqToIso (unitRight_fun A.carrier))
    {L : (planesPower A 1).total ⥤ (planesPower A 2).total}
    {N : (planesPower A 2).total ⥤ (planesPower A 1).total}
    (hL : unitLastFun A.carrier = L) (hN : DiscTuple.merge A.carrier 0 = N)
    {r : Hom.functor ((V.planesPseudo.val 1 2).obj ⟨φ⟩) ≅ L}
    (hr : r ≍ castRead (congrArg planesMor hφ) a')
    {s : Hom.functor ((V.planesPseudo.val 2 1).obj ⟨χ⟩) ≅ N}
    (hs : s ≍ castRead (congrArg planesMor hχ) (attachRead σ ψ))
    (x : (planesPower A 1).total) {φ₁ : x ⟶ N.obj (L.obj x)}
    (hφ₁ : φ₁ ≍ unitTuple (B := A.carrier) x) :
    cellApp ((V.planesPseudo.val 1 1).map (X := ⟨u⟩) (Y := ⟨θ⟩)
          (Path.Homotopic.Quotient.mk q)) x ≫
        cellApp (V.planesPseudo.comp φ χ θ e) x ≫
          (Hom.functor ((V.planesPseudo.val 2 1).obj ⟨χ⟩)).map (r.hom.app x) ≫
            s.hom.app (L.obj x) =
      cellApp (eqToHom (congrArg (fun u => (V.planesPseudo.val 1 1).obj ⟨u⟩) hu) ≫
          V.planesPseudo.unit 1) x ≫ φ₁ := by
  subst hL hN
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hφ₁
  exact V.read_moved_identity (V.attach_unit γ hγ x) e hu hφ hχ q hq ha _
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).trans
      (Category.comp_id _))

end HalfPlane.ValComparison

namespace SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k}

/-- An object of `M` is on the side of `M`. -/
theorem unit_inr (m : M.carrier) : ((sides A M).adj true).unit.app ((inrFunctor A M).obj m) ≫
    (inrFunctor A M).map (𝟙 m) = 𝟙 ((inrFunctor A M).obj m) :=
  hom_ext ((isZero_zero A.carrier).eq_of_tgt _ _) (Category.id_comp _)

/-- An object of `A` is on the side of `A`. -/
theorem unit_inl (a : A.carrier) : ((sides A M).adj false).unit.app ((inlFunctor A M).obj a) ≫
    (inlFunctor A M).map (𝟙 a) = 𝟙 ((inlFunctor A M).obj a) :=
  hom_ext (Category.id_comp _) ((isZero_zero M.carrier).eq_of_tgt _ _)

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

/-- The associator of the extension, reflected in the middle on both sides. -/
theorem assoc_reflected (m : M.carrier) (a b : A.carrier) :
    (α_ ((inrFunctor A M).obj m) ((inlFunctor A M).obj a) ((inlFunctor A M).obj b)).inv.snd ≫
        ((((sides A M).adj true).unit.app ((inrFunctor A M).obj m ⊗ (inlFunctor A M).obj a) ≫
            (inrFunctor A M).map (actionSide m a).hom) ⊗ₘ
          (((sides A M).adj false).unit.app ((inlFunctor A M).obj b) ≫
            (inlFunctor A M).map (𝟙 b))).snd ≫ (actionSide (m ⊙ᵣ a) b).hom =
      ((((sides A M).adj true).unit.app ((inrFunctor A M).obj m) ≫
          (inrFunctor A M).map (𝟙 m)) ⊗ₘ (((sides A M).adj false).unit.app
          ((inlFunctor A M).obj a ⊗ (inlFunctor A M).obj b) ≫
            (inlFunctor A M).map (𝟙 (a ⊗ b)))).snd ≫
        (actionSide m (a ⊗ b)).hom ≫ (αᵣ m a b).hom := by
  have h₁ := congrArg (fun u : (inlFunctor A M).obj b ⟶ (inlFunctor A M).obj b =>
    (α_ ((inrFunctor A M).obj m) ((inlFunctor A M).obj a) ((inlFunctor A M).obj b)).inv.snd ≫
      ((((sides A M).adj true).unit.app ((inrFunctor A M).obj m ⊗ (inlFunctor A M).obj a) ≫
        (inrFunctor A M).map (actionSide m a).hom) ⊗ₘ u).snd ≫ (actionSide (m ⊙ᵣ a) b).hom)
    (unit_inl (M := M) b)
  have h₂ := congrArg (fun u : (inrFunctor A M).obj m ⟶ (inrFunctor A M).obj m =>
    (u ⊗ₘ (((sides A M).adj false).unit.app ((inlFunctor A M).obj a ⊗ (inlFunctor A M).obj b) ≫
      (inlFunctor A M).map (𝟙 (a ⊗ b)))).snd ≫ (actionSide m (a ⊗ b)).hom ≫ (αᵣ m a b).hom)
    (unit_inr (A := A) m)
  exact h₁.trans ((assoc_side m a b).trans h₂.symm)

/-- The right unitor of the extension, reflected in the middle. -/
theorem unit_reflected (m : M.carrier) :
    (ρ_ ((inrFunctor A M).obj m)).inv.snd ≫
      ((((sides A M).adj true).unit.app ((inrFunctor A M).obj m) ≫
          (inrFunctor A M).map (𝟙 m)) ⊗ₘ (((sides A M).adj false).unit.app (𝟙_ (SquareZero A M)) ≫
        (inlFunctor A M).map (𝟙 (𝟙_ A.carrier)))).snd ≫
        (actionSide m (𝟙_ A.carrier)).hom ≫ (ρᵣ m).hom = 𝟙 m := by
  have h := congrArg (fun u : (inrFunctor A M).obj m ⟶ (inrFunctor A M).obj m =>
    (ρ_ ((inrFunctor A M).obj m)).inv.snd ≫
      (u ⊗ₘ (((sides A M).adj false).unit.app (𝟙_ (SquareZero A M)) ≫
        (inlFunctor A M).map (𝟙 (𝟙_ A.carrier)))).snd ≫
        (actionSide m (𝟙_ A.carrier)).hom ≫ (ρᵣ m).hom) (unit_inr (A := A) m)
  refine h.trans ?_
  refine (congrArg (_ ≫ ·) (rightUnitor_side m)).trans ?_
  exact (comp_snd _ _).symm.trans
    (congrArg (fun u => u.snd) (Iso.inv_hom_id ((ρ_ ((inrFunctor A M).obj m)))))

end SquareZero

/-- A composite of three morphisms of a groupoid, solved from an equation with the image of an
isomorphism read between equal objects. -/
theorem inv_comp_of_cast {C D : Type*} [Groupoid C] [Groupoid D] (F : D ⥤ C) {X X₁ X₂ Y Z : C}
    {a b : D} {p₁ : X ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ Y} {e : Y = F.obj a} {e' : F.obj b = Z}
    {K : a ⟶ b} {u : X ⟶ Z} (h : p₁ ≫ p₂ ≫ p₃ ≫ eqToHom e ≫ F.map K ≫ eqToHom e' = u) :
    Groupoid.inv u ≫ p₁ ≫ p₂ ≫ p₃ =
      eqToHom e'.symm ≫ F.map (Groupoid.inv K) ≫ eqToHom e.symm := by
  subst h e e'
  simp

section Laws

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
  [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M]
  [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)

/-- Along a path over a path in a row, the two iterated attachments differ by the associator of
the action. -/
theorem markedAttachAssoc
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    (γ : Path (markedHom.{w + 1} keepsMarks_mulBeside ≫ markedHom keepsMarks_attach)
      (markedHom.{w + 1} (keepsMarks_dotBeside h) ≫ markedHom keepsMarks_attach))
    (hγ : IsRowPath (γ.map (markedForget.map tripleColour oneColour).continuous)) :
    ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val tripleColour oneColour).map
        (X := ⟨_⟩) (Y := ⟨_⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
          (markedHom (keepsMarks_dotBeside h)) (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (dotBesideCell hM V (h := h) (HalfPlane.dotRead (A := SquareZero.pr A M) σ ψ))
            (attachCell hM V) =
      (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
        (markedHom keepsMarks_mulBeside) (markedHom keepsMarks_attach) _ rfl ≫
        hcomp (mulBesideCell hA V) (attachCell hM V) ≫
          eqToHom (CellMap.readHom_comp _ _ _ (actionTensorHom A M hA) (actionHom A M hM)).symm ≫
            (CellMap.readHom (piecesValue_tripleColour A M).symm
                (piecesValue_oneColour A M).symm).map (actionAssocCell A M hA hM) ≫
              eqToHom (CellMap.readHom_comp _ _ _ (actionLeftHom A M hM) (actionHom A M hM)) := by
  let γ₀ : Path
      (CategoryStruct.comp (X := planes.{w + 1} 3) (Y := planes 2) (Z := planes 1)
        mulRightMap.toHom attachPlanes.toHom)
      (CategoryStruct.comp (X := planes.{w + 1} 3) (Y := planes 2) (Z := planes 1)
        dotPlanes.toHom attachPlanes.toHom) :=
    (γ.map (markedForget.map tripleColour oneColour).continuous).cast
      ((markedForget.map_comp _ _).trans (congrArg₂ (· ≫ ·)
        (markedForget_map_markedHom keepsMarks_mulBeside)
        (markedForget_map_markedHom keepsMarks_attach))).symm
      ((markedForget.map_comp _ _).trans (congrArg₂ (· ≫ ·)
        (markedForget_map_markedHom (keepsMarks_dotBeside h))
        (markedForget_map_markedHom keepsMarks_attach))).symm
  have hγ₀ : IsRowPath γ₀ :=
    let ⟨H, hH, hA', e⟩ := hγ
    ⟨H, hH, hA', e⟩
  refine Parts.readingCell_map_comp (l := 3) (m := 2) (n := 1)
    (isStable_planesPseudo (A := A) (M := M) V)
    (tripleCats A M).symm (pairCats A M).symm (oneCats A M).symm
    _ _ _ γ _ _ _ _ _ _ _ _ _ (actionAssocCell A M hA hM)
    (fun x => assocTuple (B := SquareZero A M)
      ((Hom.functor ((SquareZero.sides A M).inclHom tripleColour)).obj x))
    (fun x => ?_) (fun x => funext fun j => ?_)
  · refine HalfPlane.ValComparison.read_attach_assoc (A := SquareZero.pr A M) V
      ((markedForget.map_comp _ _).symm) ((markedForget.map_comp _ _).symm)
      (markedForget_map_markedHom (keepsMarks_dotBeside h))
      (markedForget_map_markedHom keepsMarks_mulBeside)
      (markedForget_map_markedHom keepsMarks_attach)
      (γ.map (markedForget.map tripleColour oneColour).continuous) γ₀ (fun _ => rfl) hγ₀
      (a'' := tensorLastRead V) rfl ?hL ?hL'' ?hN ?hr ?hr' ?hs _ ?hφ₁
    case hL => rfl
    case hL'' => rfl
    case hN => rfl
    case hr => rfl
    case hr' => rfl
    case hs => rfl
    case hφ₁ => rfl
  · obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
    exact SquareZero.assoc_reflected (A := A) (M := M)
      (x (0 : Fin 3) : M.carrier) (x (1 : Fin 3) : A.carrier) (x (2 : Fin 3) : A.carrier)

/-- Along a path over a path in a row, no disc attached differs from the identity by the
unitor. -/
theorem markedAttachUnit
    (γ : Path (𝟙 (coveringClass.{w + 1}.pieces markedPiece.{w + 1} oneColour))
      (markedHom keepsMarks_emptyBeside ≫ markedHom keepsMarks_attach))
    (hγ : IsRowPath (γ.map (markedForget.map oneColour oneColour).continuous)) :
    ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val oneColour oneColour).map
        (X := ⟨_⟩) (Y := ⟨_⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
          (markedHom keepsMarks_emptyBeside) (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (emptyBesideCell V) (attachCell hM V) ≫
          eqToHom (CellMap.readHom_comp _ _ _ (actionUnitHom A M) (actionHom A M hM)).symm ≫
            (CellMap.readHom (piecesValue_oneColour A M).symm
                (piecesValue_oneColour A M).symm).map (actionUnitCell A M hM) ≫
              eqToHom (CellMap.readHom_id _) =
      (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).unit oneColour := by
  let γ₀ : Path (𝟙 (planes.{w + 1} 1))
      (CategoryStruct.comp (X := planes.{w + 1} 1) (Y := planes 2) (Z := planes 1)
        unitRightMap.toHom attachPlanes.toHom) :=
    (γ.map (markedForget.map oneColour oneColour).continuous).cast
      (markedForget.map_id oneColour).symm
      ((markedForget.map_comp _ _).trans (congrArg₂ (· ≫ ·)
        (markedForget_map_markedHom keepsMarks_emptyBeside)
        (markedForget_map_markedHom keepsMarks_attach))).symm
  have hγ₀ : IsRowPath γ₀ :=
    let ⟨H, hH, hA', e⟩ := hγ
    ⟨H, hH, hA', e⟩
  refine Parts.readingCell_map_unit (l := 1) (m := 2)
    (isStable_planesPseudo (A := A) (M := M) V)
    (oneCats A M).symm (pairCats A M).symm
    _ _ γ _ _ _ _ _ _ (actionUnitCell A M hM)
    (fun x => unitTuple (B := SquareZero A M)
      ((Hom.functor ((SquareZero.sides A M).inclHom oneColour)).obj x))
    (fun x => ?_) (fun x => funext fun j => ?_)
  · refine HalfPlane.ValComparison.read_attach_unit (A := SquareZero.pr A M) V
      ((markedForget.map_comp _ _).symm) (markedForget.map_id oneColour)
      (markedForget_map_markedHom keepsMarks_emptyBeside)
      (markedForget_map_markedHom keepsMarks_attach)
      (γ.map (markedForget.map oneColour oneColour).continuous) γ₀ (fun _ => rfl) hγ₀
      (a' := unitLastRead V) rfl ?hL ?hN ?hr ?hs _ ?hφ₁
    case hL => rfl
    case hN => rfl
    case hr => rfl
    case hs => rfl
    case hφ₁ => rfl
  · obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _)))).trans
      (SquareZero.unit_reflected (A := A) (M := M) (x (0 : Fin 1) : M.carrier))

/-- Along a path of marked planes over the associativity of the attachment, the two iterated
attachments differ by the associator of the action. -/
theorem attach_assoc_pieces
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    (γ : Path (markedHom.{w + 1} keepsMarks_mulBeside ≫ markedHom keepsMarks_attach)
      (markedHom.{w + 1} (keepsMarks_dotBeside h) ≫ markedHom keepsMarks_attach))
    (hγ : ∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.attachAssocPath
      (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id t) :
    ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val tripleColour oneColour).map
        (X := ⟨_⟩) (Y := ⟨_⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
          (markedHom (keepsMarks_dotBeside h)) (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (dotBesideCell hM V (h := h) (HalfPlane.dotRead (A := SquareZero.pr A M) σ ψ))
            (attachCell hM V) =
      (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
        (markedHom keepsMarks_mulBeside) (markedHom keepsMarks_attach) _ rfl ≫
        hcomp (mulBesideCell hA V) (attachCell hM V) ≫
          eqToHom (CellMap.readHom_comp (piecesValue_tripleColour A M).symm
            (piecesValue_pairColour A M).symm (piecesValue_oneColour A M).symm _ _).symm ≫
          (CellMap.readHom (piecesValue_tripleColour A M).symm
            (piecesValue_oneColour A M).symm).map (actionAssocCell A M hA hM) ≫
          eqToHom (CellMap.readHom_comp _ (piecesValue_pairColour A M).symm _ _ _) :=
  markedAttachAssoc hA hM V γ (isRowPath_markedAssoc γ hγ)

/-- Along a path of marked planes over the unit of the attachment, no disc attached differs from
the identity by the unitor. -/
theorem attach_unit_pieces
    (γ : Path (𝟙 (coveringClass.{w + 1}.pieces markedPiece.{w + 1} oneColour))
      (markedHom keepsMarks_emptyBeside ≫ markedHom keepsMarks_attach))
    (hγ : ∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.attachUnitPath
      (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id t) :
    Groupoid.inv ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).unit oneColour) ≫
        ((markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).val oneColour oneColour).map
            (X := ⟨_⟩) (Y := ⟨_⟩)
          (Path.Homotopic.Quotient.mk γ) ≫
        (markedPlanes (isStable_planesPseudo (A := A) (M := M) V)).comp
          (markedHom keepsMarks_emptyBeside) (markedHom keepsMarks_attach) _ rfl ≫
          hcomp (emptyBesideCell V) (attachCell hM V) =
      eqToHom (readHom_obj_id (piecesValue_oneColour A M).symm).symm ≫
        (CellMap.readHom (piecesValue_oneColour A M).symm (piecesValue_oneColour A M).symm).map
          (Groupoid.inv (actionUnitCell A M hM)) ≫
        eqToHom (CellMap.readHom_comp _ (piecesValue_pairColour A M).symm _ _ _) :=
  inv_comp_of_cast _ (markedAttachUnit hM V γ (isRowPath_markedUnit γ hγ))

end Laws

end FactorizationHomology.Bridge

end
