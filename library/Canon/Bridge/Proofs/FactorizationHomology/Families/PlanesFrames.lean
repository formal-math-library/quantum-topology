/-
Readings of data on families of planes between frames of planes with given categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesAgreement

/-!
# Frames of planes with equal categories

The frames of two and three planes list the category of the plane by cases, so readings of data
on families of planes are moved to them along equalities of families of categories.

* `FamPseudo.Frame.planesWith`: a frame of planes whose categories equal that of the plane.
* `castPower`, `castCell`: morphisms and isomorphisms between such families, on powers.
* `PlanesAgreement.readingOf`: readings between such frames; `readingOf_comp`, `readingOf_id`,
  `cell_readingOf`, `proj_planesWith`.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} {l m n : ℕ}
  {b : Fin l → Pr.{w, w, w+1} k} {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}

/-- A morphism between families of categories equal to powers, between the powers. -/
def castPower : ∀ {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k},
    (c = fun _ => A) → (d = fun _ => A) → (PrOp.Fam.of c ⟶ PrOp.Fam.of d) →
      (planesPower A m ⟶ planesPower A n)
  | _, _, rfl, rfl, R => R

theorem castPower_comp (hb : b = fun _ => A) (hc : c = fun _ => A) (hd : d = fun _ => A)
    (R : PrOp.Fam.of b ⟶ PrOp.Fam.of c) (S : PrOp.Fam.of c ⟶ PrOp.Fam.of d) :
    castPower hb hd (R ≫ S) = castPower hb hc R ≫ castPower hc hd S := by
  subst hb hc hd
  rfl

theorem castPower_id (hc : c = fun _ => A) :
    castPower hc hc (𝟙 (PrOp.Fam.of c)) = 𝟙 (planesPower A m) := by
  subst hc
  rfl

theorem castPower_proj (hc : c = fun _ => A) (j : Fin m)
    (hj : (fun _ : Fin 1 => c j) = fun _ => A) :
    castPower hc hj (Hom.proj (PrOp.Fam.of c) j) = Hom.proj (planesPower A m) j := by
  subst hc
  rfl

/-- An isomorphism between such morphisms, between their powers. -/
def castCell : ∀ {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}
    (hc : c = fun _ => A) (hd : d = fun _ => A) {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d},
    (R ⟶ R') → (castPower hc hd R ⟶ castPower hc hd R')
  | _, _, rfl, rfl, _, _, a => a

theorem castCell_injective (hc : c = fun _ => A) (hd : d = fun _ => A)
    {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d} {a a' : R ⟶ R'}
    (h : castCell hc hd a = castCell hc hd a') : a = a' := by
  subst hc hd
  exact h

namespace FamPseudo

variable {P : Surface.{w + 1} false → Prop}
  {W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

/-- A frame of planes whose categories equal that of the plane. -/
abbrev Frame.planesWith (hA : W.HasValue (Surface.plane.{w + 1} false) A)
    (hc : c = fun _ => A) : W.Frame :=
  ⟨m, fun _ => Surface.plane.{w + 1} false, fun _ => hA.mem, c,
    fun i => hA.value_eq.trans (congrFun hc i).symm⟩

namespace PlanesAgreement

variable {Vp : PlanesPseudo A} {hA : W.HasValue (Surface.plane.{w + 1} false) A}
  (K : W.PlanesAgreement Vp hA)

/-- The isomorphism of a reading between frames of planes. -/
def readingIso : ∀ {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}
    (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) {R : PrOp.Fam.of c ⟶ PrOp.Fam.of d},
    ((Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R) →
      ((Frame.val (Frame.planesWith hA hc) (Frame.planesWith hA hd)).obj ⟨f⟩ ⟶ R)
  | _, _, rfl, rfl, f, _, a => K.cell f ≫ a

/-- A reading of the data between frames of planes with given categories. -/
def readingOf (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d)
    (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R) :
    Frame.planesWith hA hc ⟶ Frame.planesWith hA hd :=
  ⟨f, R, readingIso K hc hd f a⟩

@[simp] theorem readingOf_hom (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d)
    (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R) : (K.readingOf hc hd f R a).hom = f :=
  rfl

@[simp] theorem readingOf_read (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d)
    (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R) : (K.readingOf hc hd f R a).read = R :=
  rfl

/-- Readings at one morphism with one value are equal when their identifications are. -/
theorem readingOf_congr (hc : c = fun _ => A) (hd : d = fun _ => A)
    {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n} (e : f = f')
    {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d} (h : R = R')
    {a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R}
    {a' : (Vp.val m n).obj ⟨f'⟩ ⟶ castPower hc hd R'}
    (ha : a ≫ eqToHom (congrArg (castPower hc hd) h) =
      eqToHom (congrArg (fun g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n =>
        (Vp.val m n).obj ⟨g⟩) e) ≫ a') :
    K.readingOf hc hd f R a = K.readingOf hc hd f' R' a' := by
  subst e h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at ha
  rw [ha]

/-- The composite of readings is a reading at the composite. -/
theorem readingOf_comp (hb : b = fun _ => A) (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (R : PrOp.Fam.of b ⟶ PrOp.Fam.of c) (S : PrOp.Fam.of c ⟶ PrOp.Fam.of d)
    (a : (Vp.val l m).obj ⟨f⟩ ⟶ castPower hb hc R)
    (a' : (Vp.val m n).obj ⟨g⟩ ⟶ castPower hc hd S) :
    K.readingOf hb hc f R a ≫ K.readingOf hc hd g S a' =
      K.readingOf hb hd (f ≫ g) (R ≫ S)
        (Vp.comp f g (f ≫ g) rfl ≫ hcomp a a' ≫ eqToHom (castPower_comp hb hc hd R S).symm) := by
  subst hb hc hd
  refine (K.reading_comp f g a a').trans ?_
  exact congrArg (K.readingOf rfl rfl _ _) (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- The reading of an identity. -/
theorem readingOf_id (hc : c = fun _ => A) :
    K.readingOf hc hc (𝟙 _) (𝟙 _) (Vp.unit m ≫ eqToHom (castPower_id hc).symm) =
      𝟙 (Frame.planesWith hA hc) := by
  subst hc
  exact (congrArg (K.reading _) (Category.comp_id _)).trans (K.reading_id m)

/-- Isomorphisms of readings are those of the data, on powers. -/
theorem cell_readingOf (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d) (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R)
    (a' : (Vp.val m n).obj ⟨f'⟩ ⟶ castPower hc hd R') (p : Path.Homotopic.Quotient f f') :
    castCell hc hd (Reading.cell (K.readingOf hc hd f R a) (K.readingOf hc hd f' R' a') p) =
      Groupoid.inv a ≫ (Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) p ≫ a' := by
  subst hc hd
  exact K.cell_reading f f' a a' p

/-- An isomorphism of readings is a given one when the data say so on powers. -/
theorem cell_readingOf_eq (hc : c = fun _ => A) (hd : d = fun _ => A)
    (f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d) (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R)
    (a' : (Vp.val m n).obj ⟨f'⟩ ⟶ castPower hc hd R') (p : Path.Homotopic.Quotient f f')
    {q : R ⟶ R'} (h : (Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) p ≫ a' = a ≫ castCell hc hd q) :
    Reading.cell (K.readingOf hc hd f R a) (K.readingOf hc hd f' R' a') p = q := by
  refine castCell_injective hc hd ((K.cell_readingOf hc hd f f' R R' a a' p).trans ?_)
  rw [h]
  simp

/-- A projection between frames of planes with given categories is the given one. -/
theorem proj_planesWith {ι : W.InertIso}
    {pick : ∀ (n : ℕ) (j : Fin n), (Vp.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
      Hom.proj (planesPower A n) j} (hK : K.IsInert ι pick) (hc : c = fun _ => A) (j : Fin m)
    (hj : (fun _ : Fin 1 => c j) = fun _ => A) :
    Reading.proj ι (Frame.planesWith hA hc) j =
      K.readingOf hc hj (inertHom (Disk2Op.planes.{w + 1} m) j) (Hom.proj (PrOp.Fam.of c) j)
        (pick m j ≫ eqToHom (castPower_proj hc j hj).symm) := by
  subst hc
  exact (hK m j).trans (congrArg (K.reading _) (Category.comp_id _).symm)

end PlanesAgreement

end FamPseudo

end FactorizationHomology.Bridge

end
