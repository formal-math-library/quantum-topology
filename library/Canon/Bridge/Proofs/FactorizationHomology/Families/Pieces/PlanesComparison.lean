/-
The data on unions of planes from data on families of planes agree with them at families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Planes
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesLegs

/-!
# Agreement of the extension to unions of planes

The plane is cut by itself and the legs are member by member, so over a family of planes the leg
is a renumbering.  When data on families of planes read morphisms that select planes as
selections, their extension to unions of planes agrees with them on families of planes.

* `PlanesPseudo.HasSelections`: selections are read as selections.
* `PlanesPseudo.toDiskLegs`, `PlanesPseudo.toDiskAgreement`: the agreement of the extension.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam FamPseudo

namespace PlanesPseudo

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} (V : PlanesPseudo A)

/-- Morphisms that select planes are read as the selections of the variables. -/
def HasSelections : Prop :=
  ∀ {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) (σ : Fin n → Fin m),
    (∀ j, f.1 (σ j) = Sum.inr ⟨j, 𝟙 (Surface.plane.{w + 1} false)⟩) →
    (∀ i j, OperadicNerve.Fam.Hom.index f i = some j → i = σ j) →
      Nonempty (PrOp.Fam.Hom.functor ((V.val m n).obj ⟨f⟩) ≅
        Functor.pi' fun j => Pi.eval (fun i => (planesPower A m).cat i) (σ j))

end PlanesPseudo

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} (V : PlanesPseudo A)

namespace PlanesPseudo

/-- A family of unions of planes in the class of all morphisms. -/
abbrev cutFam (X : DiskFam.{w}) : surfClass.{w}.In (Surface.IsDiskUnion false) :=
  ⟨⟨X.1⟩, X.2⟩

/-- The planes over a family, as a morphism of families. -/
abbrev cutUnion (X : DiskFam.{w}) :
    Disk2Op.planes.{w + 1} (diskCutting.flatCard (cutFam X)) ⟶ X.1 :=
  diskCutting.union (cutFam X)

/-- The morphism of the planes over a morphism, in families of planes. -/
def cutLift {X Y : DiskFam.{w}} : C(X.1 ⟶ Y.1, Disk2Op.planes.{w + 1}
    (diskCutting.flatCard (cutFam X)) ⟶ Disk2Op.planes.{w + 1} (diskCutting.flatCard (cutFam Y))) :=
  (piecesToPlanes (diskCutting.flatColour (cutFam X)) (diskCutting.flatColour (cutFam Y))).comp
    ((isSeparated_diskCutting.lift (X := cutFam X) (Y := cutFam Y)).comp (inAllClass X Y))

theorem cutLift_union {X Y : DiskFam.{w}} (f : X.1 ⟶ Y.1) :
    cutLift f ≫ cutUnion Y = cutUnion X ≫ f :=
  congrArg Subtype.val
    (isSeparated_diskCutting.lift_comp_unionHom (X := cutFam X) (Y := cutFam Y) ⟨f, trivial⟩)

theorem cutLift_comp {X Y Z : DiskFam.{w}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    cutLift f ≫ cutLift g = cutLift (f ≫ g) :=
  congrArg Subtype.val (isSeparated_diskCutting.lift_comp (X := cutFam X) (Y := cutFam Y)
    (Z := cutFam Z) ⟨f, trivial⟩ ⟨g, trivial⟩)

/-- The leg over a family, in categories written otherwise. -/
def legTo {X : DiskFam.{w}} {Φ : PrOp.Fam.{w} k} (hX : V.toDiskPseudo.obj X = Φ) :
    planesPower A (diskCutting.flatCard (cutFam X)) ⟶ Φ :=
  match hX with
  | rfl => diskCutting.leg (fun _ => A) (cutFam X)

theorem isUniversalHom_legTo {X : DiskFam.{w}} {Φ : PrOp.Fam.{w} k}
    (hX : V.toDiskPseudo.obj X = Φ) : IsUniversalHom (V.legTo hX) := by
  subst hX
  exact diskCutting.isUniversalHom_leg _ _

/-- The value at a morphism, through the legs. -/
def cellTo {X Y : DiskFam.{w}} {Φ Ψ : PrOp.Fam.{w} k} (hX : V.toDiskPseudo.obj X = Φ)
    (hY : V.toDiskPseudo.obj Y = Ψ) (f : X.1 ⟶ Y.1) :
    V.legTo hX ≫ (Frame.valAt hX hY).obj ⟨f⟩ ⟶
      (V.val _ _).obj ⟨cutLift f⟩ ≫ V.legTo hY := by
  subst hX hY
  exact V.toPieces.extendCell isSeparated_diskCutting (X := cutFam X) (Y := cutFam Y) ⟨f, trivial⟩

theorem cellTo_natural {X Y : DiskFam.{w}} {Φ Ψ : PrOp.Fam.{w} k}
    (hX : V.toDiskPseudo.obj X = Φ) (hY : V.toDiskPseudo.obj Y = Ψ) {f f' : X.1 ⟶ Y.1}
    (c : Path.Homotopic.Quotient f f')
    (x : (planesPower A (diskCutting.flatCard (cutFam X))).total) :
    cellApp ((Frame.valAt hX hY).map (X := ⟨f⟩) (Y := ⟨f'⟩) c)
        ((PrOp.Fam.Hom.functor (V.legTo hX)).obj x) ≫ cellApp (V.cellTo hX hY f') x =
      cellApp (V.cellTo hX hY f) x ≫ (PrOp.Fam.Hom.functor (V.legTo hY)).map
        (cellApp ((V.val _ _).map (X := ⟨cutLift f⟩) (Y := ⟨cutLift f'⟩) (c.map cutLift)) x) := by
  subst hX hY
  induction c using Quotient.ind with | _ γ =>
  exact V.toPieces.extend_map_spec isSeparated_diskCutting (X := cutFam X) (Y := cutFam Y)
    ((Path.Homotopic.Quotient.mk γ).map (inAllClass X Y)) x

theorem cellTo_comp {X Y Z : DiskFam.{w}} {Φ Ψ Ω : PrOp.Fam.{w} k}
    (hX : V.toDiskPseudo.obj X = Φ) (hY : V.toDiskPseudo.obj Y = Ψ)
    (hZ : V.toDiskPseudo.obj Z = Ω) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (x : (planesPower A (diskCutting.flatCard (cutFam X))).total) :
    cellApp (Frame.compAt hX hY hZ f g) ((PrOp.Fam.Hom.functor (V.legTo hX)).obj x) ≫
      (PrOp.Fam.Hom.functor ((Frame.valAt hY hZ).obj ⟨g⟩)).map (cellApp (V.cellTo hX hY f) x) ≫
        cellApp (V.cellTo hY hZ g)
          ((PrOp.Fam.Hom.functor ((V.val _ _).obj ⟨cutLift f⟩)).obj x) =
      cellApp (V.cellTo hX hZ (f ≫ g)) x ≫ (PrOp.Fam.Hom.functor (V.legTo hZ)).map
        (cellApp (V.comp (cutLift f) (cutLift g) (cutLift (f ≫ g)) (cutLift_comp f g)) x) := by
  subst hX hY hZ
  exact V.toPieces.extend_comp_spec isSeparated_diskCutting (X := cutFam X) (Y := cutFam Y)
    (Z := cutFam Z) ⟨f, trivial⟩ ⟨g, trivial⟩ x

/-! ### Families of planes -/

/-- The value at the plane. -/
theorem hasValue_plane :
    V.toDiskPseudo.HasValue (Surface.plane.{w + 1} false) A :=
  ⟨Disk2Op.isDiskUnion_plane, V.toDiskPseudo_value_plane _⟩

/-- A family of planes as a family of unions of planes. -/
abbrev planesFam (n : ℕ) : DiskFam.{w} :=
  ⟨Disk2Op.planes.{w + 1} n, fun _ => Disk2Op.isDiskUnion_plane⟩

theorem card_plane (h : (Surface.plane.{w + 1} false).IsDiskUnion false) :
    diskCutting.card _ h = 1 :=
  congrArg DiskCover.card (chosenCover_plane h)

theorem incl_plane (h : (Surface.plane.{w + 1} false).IsDiskUnion false)
    (a : Fin (diskCutting.card _ h)) : diskCutting.incl _ h a = 𝟙 _ := by
  have key : ∀ c : DiskCover (Surface.plane.{w + 1} false), c = planeSelfCover →
      ∀ a, c.emb a = 𝟙 _ := by
    rintro c rfl a
    rfl
  exact key _ (chosenCover_plane h) a

/-- The only plane over a member of a family of planes. -/
abbrev planeNumber {n : ℕ} (j : Fin n) : Fin (diskCutting.flatCard (cutFam (planesFam.{w} n))) :=
  diskCutting.place (cutFam (planesFam n))
    ⟨j, ⟨0, zero_lt_one.trans_eq (card_plane _).symm⟩⟩

theorem cutUnion_planeNumber {n : ℕ} (j : Fin n) :
    (cutUnion (planesFam.{w} n)).1 (planeNumber j) =
      Sum.inr ⟨j, 𝟙 (Surface.plane.{w + 1} false)⟩ :=
  (diskCutting.union_place (cutFam (planesFam n)) j _).trans
    (congrArg Sum.inr (congrArg (Sigma.mk j) ((Category.id_comp _).trans (incl_plane _ _))))

theorem eq_planeNumber_of_index {n : ℕ}
    {i : Fin (diskCutting.flatCard (cutFam (planesFam.{w} n)))} {j : Fin n}
    (h : OperadicNerve.Fam.Hom.index (cutUnion (planesFam.{w} n)) i = some j) :
    i = planeNumber j := by
  obtain ⟨⟨l, a⟩, rfl⟩ := (diskCutting.place (cutFam (planesFam n))).surjective i
  obtain rfl : l = j := Option.some_injective _
    ((diskCutting.index_union_place (cutFam (planesFam n)) l a).symm.trans h)
  refine congrArg (fun a => diskCutting.place (cutFam (planesFam n)) ⟨l, a⟩) (Fin.ext ?_)
  have := a.2
  have : diskCutting.memberCard (cutFam (planesFam.{w} n)) l = 1 := card_plane _
  change (a : ℕ) = 0
  omega

theorem functor_legTo_eval {X : DiskFam.{w}} {v : Fin X.1.1 → Pr.{w, w, w+1} k}
    (hv : (fun l => V.toDiskPseudo.value (X.1.2 l) (X.2 l)) = v) (j : Fin X.1.1) :
    PrOp.Fam.Hom.functor (V.legTo (congrArg PrOp.Fam.of hv)) ⋙
        Pi.eval (fun l => (PrOp.Fam.of v).cat l) j =
      (PrOp.Fam.Hom.functor (diskCutting.leg (fun _ => A) (cutFam X)) ⋙
        Pi.eval (fun l => (diskCutting.memberValues (fun _ => A) (cutFam X)).cat l) j) ⋙
          carrierCast (congrFun hv j) := by
  subst hv
  rfl

/-- The leg over a family of planes renumbers the variables. -/
theorem functor_legTo_planes (n : ℕ) :
    PrOp.Fam.Hom.functor
        (V.legTo (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n))) =
      Functor.pi' fun j : Fin n =>
        Pi.eval (fun i => (planesPower A (diskCutting.flatCard (cutFam (planesFam n)))).cat i)
          (planeNumber j) :=
  Functor.pi_ext _ _ fun j => by
    refine (V.functor_legTo_eval (X := planesFam n) (funext fun _ => V.hasValue_plane.value_eq)
      j).trans ?_
    exact congrArg (Functor.pi' (fun a => Pi.eval
      (fun i => (planesPower A (diskCutting.flatCard (cutFam (planesFam n)))).cat i)
        (diskCutting.place (cutFam (planesFam n)) ⟨j, a⟩)) ⋙ ·)
      (diskCutting.unionFunctor_of_card_eq_one (fun _ => A) (card_plane _)
        ⟨0, zero_lt_one.trans_eq (card_plane _).symm⟩)

theorem index_legTo {X : DiskFam.{w}} {Φ : PrOp.Fam.{w} k} (hX : V.toDiskPseudo.obj X = Φ)
    (i : Fin (diskCutting.flatCard (cutFam X))) :
    HEq (PrOp.Fam.Hom.index (V.legTo hX) i) (OperadicNerve.Fam.Hom.index (cutUnion X) i) := by
  subst hX
  rfl

theorem index_legTo_planes (n : ℕ) :
    PrOp.Fam.Hom.index (V.legTo (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n))) =
      OperadicNerve.Fam.Hom.index (cutUnion (planesFam.{w} n)) :=
  funext fun i => eq_of_heq (V.index_legTo
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n)) i)

variable (hV : V.HasSelections)

/-- The leg over a family of planes is the value at the planes over it. -/
def legTheta (n : ℕ) : (V.val _ n).obj ⟨cutUnion (planesFam n)⟩ ⟶
    V.legTo (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n)) :=
  cellOfIso ((V.index_val _).trans (V.index_legTo_planes n).symm)
    ((hV (cutUnion (planesFam n)) planeNumber cutUnion_planeNumber
      fun _ _ h => eq_planeNumber_of_index h).some ≪≫ eqToIso (V.functor_legTo_planes n).symm)

/-- The legs of the extension over families of planes. -/
def toDiskLegs : V.toDiskPseudo.PlanesLegs V V.hasValue_plane where
  count n := diskCutting.flatCard (cutFam (planesFam n))
  union n := cutUnion (planesFam n)
  lift {m n} := cutLift (X := planesFam m) (Y := planesFam n)
  lift_union {m n} f := cutLift_union (X := planesFam m) (Y := planesFam n) f
  lift_comp {l m n} f g :=
    cutLift_comp (X := planesFam l) (Y := planesFam m) (Z := planesFam n) f g
  leg n := V.legTo (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n))
  isUniversal_leg _ := V.isUniversalHom_legTo _
  theta n := V.legTheta hV n
  cell {m n} f := V.cellTo (X := planesFam m) (Y := planesFam n)
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane m))
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n)) f
  cell_natural {m n _ _} c x := V.cellTo_natural (X := planesFam m) (Y := planesFam n)
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane m))
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n)) c x
  cell_comp {l m n} f g x := V.cellTo_comp (X := planesFam l) (Y := planesFam m)
    (Z := planesFam n)
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane l))
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane m))
    (Frame.obj_fam_eq (Frame.planesFrame V.hasValue_plane n)) f g x

/-- The extension to unions of planes agrees with the data on families of planes. -/
def toDiskAgreement : V.toDiskPseudo.PlanesAgreement V V.hasValue_plane :=
  (V.toDiskLegs hV).agreement

end PlanesPseudo

end FactorizationHomology.Bridge

end
