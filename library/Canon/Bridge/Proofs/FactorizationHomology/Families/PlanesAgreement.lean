/-
Coherent data on families of surfaces that restrict to given data on families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesPseudo
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Frames

/-!
# Agreement on families of planes

* `FamPseudo.Frame.planesFrame`: the frame of a number of planes.
* `FamPseudo.PlanesAgreement`: isomorphisms of the values at families of planes with given data,
  natural in classes of paths and compatible with composition.
* `PlanesAgreement.reading`: readings of the given data as readings; `reading_comp`,
  `cell_reading`, `reading_id`.
* `PlanesAgreement.IsInert`: identifications at projections that are the given ones at planes.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A : Pr.{w, w, w+1} k}

namespace Frame

variable (hA : W.HasValue (Surface.plane.{w + 1} false) A)

/-- The frame of a number of planes. -/
abbrev planesFrame (n : ℕ) : W.Frame :=
  ⟨n, fun _ => Surface.plane.{w + 1} false, fun _ => hA.mem, fun _ => A, fun _ => hA.value_eq⟩

end Frame

namespace Reading

variable {F G H : W.Frame}

/-- Readings through a comparison compose when the comparisons do. -/
theorem comp_of_comparison {f : F.fam.1 ⟶ G.fam.1} {g : G.fam.1 ⟶ H.fam.1}
    {v : F.cats ⟶ G.cats} {v' : G.cats ⟶ H.cats} {v'' : F.cats ⟶ H.cats} {R : F.cats ⟶ G.cats}
    {S : G.cats ⟶ H.cats} (η : (Frame.val F G).obj ⟨f⟩ ⟶ v) (η' : (Frame.val G H).obj ⟨g⟩ ⟶ v')
    (η'' : (Frame.val F H).obj ⟨f ≫ g⟩ ⟶ v'') (μ : v'' ⟶ v ≫ v')
    (h : Frame.comp f g ≫ hcomp η η' = η'' ≫ μ) (b : v ⟶ R) (b' : v' ⟶ S) :
    CategoryStruct.comp (X := F) (Y := G) (Z := H) (Reading.mk f R (η ≫ b))
        (Reading.mk g S (η' ≫ b')) =
      Reading.mk (f ≫ g) (R ≫ S) (η'' ≫ μ ≫ hcomp b b') := by
  refine ext' rfl rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine (congrArg (Frame.comp f g ≫ ·) (hcomp_comp η b η' b')).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hcomp b b') h)).trans
    (Category.assoc _ _ _)

/-- Isomorphisms of readings through a natural comparison. -/
theorem cell_of_comparison {f f' : F.fam.1 ⟶ G.fam.1} (c : Path.Homotopic.Quotient f f')
    {v v' R R' : F.cats ⟶ G.cats} (η : (Frame.val F G).obj ⟨f⟩ ⟶ v)
    (η' : (Frame.val F G).obj ⟨f'⟩ ⟶ v') (μ : v ⟶ v')
    (h : (Frame.val F G).map (X := ⟨f⟩) (Y := ⟨f'⟩) c ≫ η' = η ≫ μ) (b : v ⟶ R) (b' : v' ⟶ R') :
    cell (⟨f, R, η ≫ b⟩ : F ⟶ G) ⟨f', R', η' ≫ b'⟩ c = Groupoid.inv b ≫ μ ≫ b' := by
  rw [cell]
  dsimp only
  rw [reassoc_of% h]
  simp

/-- The inverse of a comparison for an identity composed with it is the identity. -/
theorem mk_eq_id {R : F.cats ⟶ F.cats} {η : (Frame.val F F).obj ⟨𝟙 F.fam.1⟩ ⟶ R}
    (hR : R = 𝟙 F.cats) (h : η ≫ eqToHom hR = eqToHom (Frame.val_id F)) :
    (⟨𝟙 F.fam.1, R, η⟩ : F ⟶ F) = 𝟙 F :=
  ext' rfl hR (h.trans (Category.id_comp _).symm)

/-- An endomorphism of an identity that equals its horizontal square is the identity. -/
theorem eq_eqToHom_of_hcomp_self {X : PrOp.Fam.{w} k} {T T₂ : X ⟶ X} (hT : T = 𝟙 X)
    (h₂ : T₂ = T) (a : T ⟶ 𝟙 X) (q : T₂ = T ≫ T) (t : 𝟙 X ≫ 𝟙 X = 𝟙 X)
    (h : eqToHom q ≫ hcomp a a ≫ eqToHom t = eqToHom h₂ ≫ a) : a = eqToHom hT := by
  subst hT h₂
  refine cell_ext fun x => ?_
  have e : 𝟙 x ≫ (cellApp a x ≫ cellApp a x) ≫ 𝟙 x = 𝟙 x ≫ cellApp a x := by
    refine Eq.trans ?_ (congrArg (fun s => cellApp s x) h)
    exact congrArg (fun s => 𝟙 x ≫ s ≫ 𝟙 x) (cellApp_hcomp' a a x).symm
  have : IsIso (cellApp a x) := inferInstanceAs (IsIso ((a.1.app x).hom))
  have e' : cellApp a x ≫ cellApp a x = cellApp a x :=
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm).trans
      (e.trans (Category.id_comp _))
  exact (cancel_epi (cellApp a x)).1 (e'.trans (Category.comp_id _).symm)

/-- A comparison at an identity compatible with composition is the one of the identity. -/
theorem comparison_id {F : W.Frame} {v v₂ : F.cats ⟶ F.cats}
    (η : (Frame.val F F).obj ⟨𝟙 F.fam.1⟩ ⟶ v)
    (η₂ : (Frame.val F F).obj ⟨𝟙 F.fam.1 ≫ 𝟙 F.fam.1⟩ ⟶ v₂) (μ : v₂ ⟶ v ≫ v)
    (u : v ⟶ 𝟙 F.cats) (h : Frame.comp (𝟙 F.fam.1) (𝟙 F.fam.1) ≫ hcomp η η = η₂ ≫ μ)
    (hv : v₂ = v)
    (hη : η₂ ≫ eqToHom hv = eqToHom (congrArg (fun t => (Frame.val F F).obj ⟨t⟩)
      (Category.id_comp (𝟙 F.fam.1))) ≫ η)
    (hμ : μ ≫ hcomp u u ≫ eqToHom (Category.id_comp (𝟙 F.cats)) = eqToHom hv ≫ u) :
    η ≫ u = eqToHom (Frame.val_id F) := by
  refine eq_eqToHom_of_hcomp_self _ (congrArg (fun t => (Frame.val F F).obj ⟨t⟩)
    (Category.id_comp (𝟙 F.fam.1))) _ (by rw [Category.id_comp, Frame.val_id, Category.id_comp])
    (Category.id_comp _) ?_
  rw [← Category.assoc (eqToHom _) η u, ← hη, Category.assoc, ← hμ, ← reassoc_of% h,
    hcomp_comp, Category.assoc, Frame.comp_id_left]

end Reading

/-- The comparison of an identity with itself is that of the identity. -/
theorem planesPseudo_comp_unit_unit (Vp : PlanesPseudo A) {n : ℕ}
    {h : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes.{w + 1} n}
    (e : 𝟙 (Disk2Op.planes.{w + 1} n) ≫ 𝟙 _ = h) (e' : h = 𝟙 _) :
    Vp.comp (𝟙 _) (𝟙 _) h e ≫ hcomp (Vp.unit n) (Vp.unit n) ≫
        eqToHom (Category.id_comp (𝟙 (planesPower A n))) =
      eqToHom (congrArg (fun f : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes.{w + 1} n =>
        (Vp.val n n).obj ⟨f⟩) e') ≫ Vp.unit n := by
  subst e'
  refine cell_ext fun x => ?_
  refine (congrArg (cellApp (Vp.comp _ _ _ e) x ≫ ·) ((congrArg (· ≫ 𝟙 _)
    (cellApp_hcomp' _ _ x)).trans (Category.comp_id _))).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ cellApp (Vp.unit n) x) (Vp.unit_comp (𝟙 _) x))).trans rfl

variable (W) in
set_option linter.checkUnivs false in
/-- The values at families of planes are identified with given data on them, naturally in classes
of paths and compatibly with composition. -/
structure PlanesAgreement (Vp : PlanesPseudo A)
    (hA : W.HasValue (Surface.plane.{w + 1} false) A) where
  /-- The identification at a morphism. -/
  cell : ∀ {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n),
    (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩ ⟶ (Vp.val m n).obj ⟨f⟩
  cell_natural : ∀ {m n : ℕ} {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    (c : Path.Homotopic.Quotient f f'),
    (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).map (X := ⟨f⟩) (Y := ⟨f'⟩) c ≫
      cell f' = cell f ≫ (Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) c
  cell_comp : ∀ {l m n : ℕ} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n),
    Frame.comp (F := Frame.planesFrame hA l) (G := Frame.planesFrame hA m)
        (H := Frame.planesFrame hA n) f g ≫ hcomp (cell f) (cell g) =
      cell (f ≫ g) ≫ Vp.comp f g (f ≫ g) rfl

namespace PlanesAgreement

variable {Vp : PlanesPseudo A} {hA : W.HasValue (Surface.plane.{w + 1} false) A}
  (K : W.PlanesAgreement Vp hA) {l m n : ℕ}

/-- A reading of the given data as a reading. -/
def reading (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {R : planesPower A m ⟶ planesPower A n} (b : (Vp.val m n).obj ⟨f⟩ ⟶ R) :
    Frame.planesFrame hA m ⟶ Frame.planesFrame hA n :=
  ⟨f, R, K.cell f ≫ b⟩

@[simp] theorem reading_hom (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {R : planesPower A m ⟶ planesPower A n} (b : (Vp.val m n).obj ⟨f⟩ ⟶ R) :
    (K.reading f b).hom = f := rfl

@[simp] theorem reading_read (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {R : planesPower A m ⟶ planesPower A n} (b : (Vp.val m n).obj ⟨f⟩ ⟶ R) :
    (K.reading f b).read = R := rfl

/-- The composite of readings is the reading at the composite. -/
theorem reading_comp (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {R : planesPower A l ⟶ planesPower A m} (b : (Vp.val l m).obj ⟨f⟩ ⟶ R)
    {S : planesPower A m ⟶ planesPower A n} (b' : (Vp.val m n).obj ⟨g⟩ ⟶ S) :
    K.reading f b ≫ K.reading g b' =
      K.reading (f ≫ g) (Vp.comp f g (f ≫ g) rfl ≫ hcomp b b') := by
  exact Reading.comp_of_comparison (F := Frame.planesFrame hA l) (G := Frame.planesFrame hA m)
    (H := Frame.planesFrame hA n) (K.cell f) (K.cell g) (K.cell (f ≫ g)) (Vp.comp f g (f ≫ g) rfl)
    (K.cell_comp f g) b b'

/-- Isomorphisms of readings given by classes of paths are those of the given data. -/
theorem cell_reading (f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {R R' : planesPower A m ⟶ planesPower A n} (b : (Vp.val m n).obj ⟨f⟩ ⟶ R)
    (b' : (Vp.val m n).obj ⟨f'⟩ ⟶ R') (c : Path.Homotopic.Quotient f f') :
    Reading.cell (K.reading f b) (K.reading f' b') c =
      Groupoid.inv b ≫ (Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) c ≫ b' := by
  exact Reading.cell_of_comparison (F := Frame.planesFrame hA m) (G := Frame.planesFrame hA n) c
    (K.cell f) (K.cell f') _ (K.cell_natural c) b b'

theorem cell_congr {h h' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n} (e : h = h') :
    K.cell h ≫ eqToHom (congrArg (fun f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n =>
        (Vp.val m n).obj ⟨f⟩) e) =
      eqToHom (congrArg (fun f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n =>
        (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩) e) ≫ K.cell h' := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The identification at an identity is the comparison for the identity. -/
theorem cell_id (n : ℕ) :
    K.cell (𝟙 (Disk2Op.planes.{w + 1} n)) ≫ Vp.unit n =
      eqToHom (Frame.val_id (Frame.planesFrame hA n)) :=
  Reading.comparison_id (F := Frame.planesFrame hA n) (K.cell (𝟙 _)) (K.cell (𝟙 _ ≫ 𝟙 _))
    (Vp.comp (𝟙 _) (𝟙 _) (𝟙 _ ≫ 𝟙 _) rfl) (Vp.unit n) (K.cell_comp (𝟙 _) (𝟙 _)) _
    (K.cell_congr (Category.id_comp _)) (planesPseudo_comp_unit_unit Vp rfl (Category.id_comp _))

/-- The reading of an identity. -/
theorem reading_id (n : ℕ) :
    K.reading (𝟙 (Disk2Op.planes.{w + 1} n)) (Vp.unit n) = 𝟙 (Frame.planesFrame hA n) :=
  Reading.mk_eq_id rfl ((Category.comp_id _).trans (K.cell_id n))

/-- Identifications at projections agree with given ones at the families of planes. -/
def IsInert (ι : W.InertIso)
    (pick : ∀ (n : ℕ) (j : Fin n), (Vp.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
      Hom.proj (planesPower A n) j) : Prop :=
  ∀ (n : ℕ) (j : Fin n), Reading.proj ι (Frame.planesFrame hA n) j =
    K.reading (inertHom (Disk2Op.planes.{w + 1} n) j) (pick n j)

end PlanesAgreement

end FamPseudo

end FactorizationHomology.Bridge

end
