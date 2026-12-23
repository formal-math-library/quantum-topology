/-
The part without marks of coherent data on families of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.ComapFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.SelfCut
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesAgreement
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPlanes
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTriangleReadings

/-!
# The planes without marks

Data on families of marked and unmarked planes give data on families of planes through the
unmarked plane, and their extension to unions of marked and unmarked planes, restricted to the
unions of planes without marks, agrees with these on families of planes: a plane is cut by
itself, so the extension has the given values there.

* `unmarkPieces`, `PiecesPseudo.sidePlanes`: the data on families of planes.
* `PiecesPseudo.unmarkedDisks`: the data on unions of planes.
* `PiecesPseudo.unmarkedAgreement`: the agreement.
* `PiecesPseudo.hasProjections_unmarkedDisks`: the projections.
-/

universe w u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface FamPseudo

/-- Families of surfaces without marks as families of surfaces with marked points. -/
abbrev unmarkFam :
    OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) ⥤
      OperadicNerve.Fam MarkedPointSurface.forget.{w + 1}
        MarkedPointSurface.continuous_comp.{w + 1} :=
  famFunctor (hC := Surface.continuous_comp.{w + 1} false) (U' := MarkedPointSurface.forget)
    (hC' := MarkedPointSurface.continuous_comp.{w + 1}) unmarkedFunctor

/-- Morphisms of families of surfaces without marks cover the marks. -/
theorem mem_coveringClass_unmarked
    {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)}
    (f : X ⟶ Y) :
    coveringClass.mem (unmarkFam.map f) :=
  coversMarks_of_marks_eq_empty _ fun _ => rfl

theorem forget_unmarkFam
    {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)}
    (f : X ⟶ Y) :
    (famFunctor (hC' := Surface.continuous_comp.{w + 1} false) forgetMarksFunctor).map
      (unmarkFam.map f) = f :=
  Subtype.ext (funext fun i => by
    change mapComponent (hC := MarkedPointSurface.continuous_comp.{w + 1})
      (hC' := Surface.continuous_comp.{w + 1} false) forgetMarksFunctor
        (mapComponent (hC := Surface.continuous_comp.{w + 1} false)
          (U' := MarkedPointSurface.forget) (hC' := MarkedPointSurface.continuous_comp.{w + 1})
            unmarkedFunctor (f.1 i)) = f.1 i
    rcases f.1 i with z | z <;> rfl)

/-- A union of planes, without marks, is a union of marked and unmarked planes. -/
theorem isDiskUnion_unmarked (S : Surface.{u} false) (h : S.IsDiskUnion false) :
    (unmarked S).IsDiskUnion := by
  obtain ⟨c⟩ := nonempty_diskCover h
  exact ⟨c.card, fun _ => MarkedPointSurface.plane, fun a => unmarkedFunctor.map (c.emb a),
    fun _ => .inl rfl, c.disjoint, c.cover⟩

/-- A morphism of families of planes as one of unmarked planes. -/
def unmarkPieces (m n : ℕ) : C(Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n,
    coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin m => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false)) :=
  ⟨fun f => ⟨unmarkFam.map f, mem_coveringClass_unmarked f⟩,
    continuous_induced_rng.2
      (continuous_famFunctor_map (hC := Surface.continuous_comp.{w + 1} false)
        (U' := MarkedPointSurface.forget) (hC' := MarkedPointSurface.continuous_comp.{w + 1})
          unmarkedFunctor continuous_unmarkedFunctor_map (Disk2Op.planes m) (Disk2Op.planes n))⟩

theorem unmarkPieces_id (n : ℕ) :
    unmarkPieces.{w} n n (𝟙 (Disk2Op.planes.{w + 1} n)) = 𝟙 _ :=
  FamClass.wide_ext (unmarkFam.map_id (Disk2Op.planes.{w + 1} n))

theorem unmarkPieces_comp {l m n : ℕ} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    unmarkPieces l m f ≫ unmarkPieces m n g = unmarkPieces l n (f ≫ g) :=
  FamClass.wide_ext
    (unmarkFam.map_comp
      f g).symm

theorem markedForget_unmarkPieces {m n : ℕ}
    (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    markedForget.map (fun _ => false) (fun _ => false) (unmarkPieces m n f) = f :=
  forget_unmarkFam f

theorem map_pathPostcomp_unmarkPieces {l m n : ℕ}
    {f f' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m} (α : Path f f')
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {h h' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (e : f ≫ g = h)
    (e' : f' ≫ g = h') :
    (Path.Homotopic.Quotient.mk (pathPostcomp continuousComp_surfaceFam α g e e')).map
        (unmarkPieces l n) =
      (homClassComp coveringClass.continuous_comp
        ((Path.Homotopic.Quotient.mk α).map (unmarkPieces l m))
        (Path.Homotopic.Quotient.refl (unmarkPieces m n g))).cast
          ((unmarkPieces_comp f g).trans (congrArg _ e)).symm
          ((unmarkPieces_comp f' g).trans (congrArg _ e')).symm :=
  Path.Homotopic.Quotient.eq.2
    (homotopic_of_forall_eq fun t => (unmarkPieces_comp (α t) g).symm)

theorem map_pathPrecomp_unmarkPieces {l m n : ℕ}
    (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    {g g' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n} (β : Path g g')
    {h h' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (e : f ≫ g = h)
    (e' : f ≫ g' = h') :
    (Path.Homotopic.Quotient.mk (pathPrecomp continuousComp_surfaceFam f β e e')).map
        (unmarkPieces l n) =
      (homClassComp coveringClass.continuous_comp
        (Path.Homotopic.Quotient.refl (unmarkPieces l m f))
        ((Path.Homotopic.Quotient.mk β).map (unmarkPieces m n))).cast
          ((unmarkPieces_comp f g).trans (congrArg _ e)).symm
          ((unmarkPieces_comp f g').trans (congrArg _ e')).symm :=
  Path.Homotopic.Quotient.eq.2
    (homotopic_of_forall_eq fun t => (unmarkPieces_comp f (β t)).symm)

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {Av : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} Av)

/-- The data on families of planes through the unmarked plane. -/
def sidePlanes : PlanesPseudo (Av false) where
  val m n := FundamentalGroupoid.map (unmarkPieces m n) ⋙ P.val (fun _ => false) (fun _ => false)
  index_val {m n} f := (P.index_val (unmarkPieces m n f)).trans (funext fun i => by
    change Sum.elim (fun _ => none) (fun p => some p.1)
      (mapComponent (hC := Surface.continuous_comp.{w + 1} false)
        (U' := MarkedPointSurface.forget) (hC' := MarkedPointSurface.continuous_comp.{w + 1})
          unmarkedFunctor (f.1 i)) =
        Sum.elim (fun _ => none) (fun p => some p.1) (f.1 i)
    rcases f.1 i with z | z <;> rfl)
  comp {l m n} f g h e := P.comp (unmarkPieces l m f) (unmarkPieces m n g) (unmarkPieces l n h)
    ((unmarkPieces_comp f g).trans (congrArg _ e))
  unit n := eqToHom (congrArg (fun u => (P.val _ _).obj ⟨u⟩) (unmarkPieces_id n)) ≫ P.unit _
  comp_left {l m n f f'} α g {h h'} e e' x := by
    refine (congrArg (fun q => cellApp ((P.val _ _).map (X := ⟨unmarkPieces l n h⟩)
      (Y := ⟨unmarkPieces l n h'⟩) q) x ≫ _)
      (map_pathPostcomp_unmarkPieces α g e e')).trans ?_
    refine (P.comp_natural _ _ ((unmarkPieces_comp f g).trans (congrArg _ e)) _ x).trans ?_
    refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact (congrArg (fun q => cellApp q _) ((P.val _ _).map_id _)).trans rfl
  comp_right {l m n} f {g g'} β {h h'} e e' x := by
    refine (congrArg (fun q => cellApp ((P.val _ _).map (X := ⟨unmarkPieces l n h⟩)
      (Y := ⟨unmarkPieces l n h'⟩) q) x ≫ _)
      (map_pathPrecomp_unmarkPieces f β e e')).trans ?_
    refine (P.comp_natural _ _ ((unmarkPieces_comp f g).trans (congrArg _ e)) _ x).trans ?_
    refine congrArg (_ ≫ ·) ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (congrArg (fun q => (PrOp.Fam.Hom.functor _).map (cellApp q x))
      ((P.val _ _).map_id _)).trans ((PrOp.Fam.Hom.functor _).map_id _)
  assoc f g h fg gh t h₁ h₂ h₃ h₄ x := P.assoc _ _ _ _ _ _ _ _ _ _ x
  unit_comp g x := P.comp_cellApp_unit_left (unmarkPieces_id _) _ _ x
  comp_unit f x := P.comp_cellApp_unit_right (unmarkPieces_id _) _ _ x

/-- The data on unions of planes without marks. -/
def unmarkedDisks : DiskPseudo.{w} k :=
  P.toMarkedPseudo.comapFunctor unmarkedFunctor continuous_unmarkedFunctor_map
    mem_coveringClass_unmarked isDiskUnion_unmarked

/-- The category of the plane is that of the unmarked plane. -/
theorem hasValue_unmarkedDisks :
    P.unmarkedDisks.HasValue (Surface.plane.{w + 1} false) (Av false) :=
  ⟨Disk2Op.isDiskUnion_plane, P.toMarkedPseudo_value false _⟩

/-- A family of unions of planes among those of marked and unmarked planes. -/
abbrev unmarkedIn (X : DiskFam.{w}) :
    coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion.{w + 1} :=
  FamPseudoOn.imageIn unmarkedFunctor isDiskUnion_unmarked X

/-! ### The agreement on families of planes -/

/-- The values between equal families are the values, read. -/
theorem valAt_obj {X Y : DiskFam.{w}} {Φ Ψ : PrOp.Fam.{w} k} {W : DiskPseudo.{w} k}
    (hX : W.obj X = Φ) (hY : W.obj Y = Ψ) (f : X.1 ⟶ Y.1) :
    (Frame.valAt hX hY).obj ⟨f⟩ = (CellMap.readHom hX hY).obj ((W.val X Y).obj ⟨f⟩) := by
  subst hX hY
  rfl

omit P in
theorem valAt_natural {X Y : DiskFam.{w}} {Φ Ψ : PrOp.Fam.{w} k} {W : DiskPseudo.{w} k}
    (hX : W.obj X = Φ) (hY : W.obj Y = Ψ) {f f' : X.1 ⟶ Y.1}
    (c : Path.Homotopic.Quotient f f') {R R' : Φ ⟶ Ψ}
    (s : (CellMap.readHom hX hY).obj ((W.val X Y).obj ⟨f⟩) ⟶ R)
    (s' : (CellMap.readHom hX hY).obj ((W.val X Y).obj ⟨f'⟩) ⟶ R') (m : R ⟶ R')
    (h : (CellMap.readHom hX hY).map ((W.val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) c) ≫ s' = s ≫ m) :
    (Frame.valAt hX hY).map (X := ⟨f⟩) (Y := ⟨f'⟩) c ≫ eqToHom (valAt_obj hX hY f') ≫ s' =
      (eqToHom (valAt_obj hX hY f) ≫ s) ≫ m := by
  subst hX hY
  refine (congrArg (_ ≫ ·) (Category.id_comp s')).trans ?_
  exact h.trans (congrArg (· ≫ m) (Category.id_comp s).symm)

omit P in
theorem valAt_comp {X Y Z : DiskFam.{w}} {Φ Ψ Ω : PrOp.Fam.{w} k} {W : DiskPseudo.{w} k}
    (hX : W.obj X = Φ) (hY : W.obj Y = Ψ) (hZ : W.obj Z = Ω) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    {R : Φ ⟶ Ψ} {S : Ψ ⟶ Ω} {T : Φ ⟶ Ω}
    (s : (CellMap.readHom hX hY).obj ((W.val X Y).obj ⟨f⟩) ⟶ R)
    (s' : (CellMap.readHom hY hZ).obj ((W.val Y Z).obj ⟨g⟩) ⟶ S)
    (s'' : (CellMap.readHom hX hZ).obj ((W.val X Z).obj ⟨f ≫ g⟩) ⟶ T) (m : T ⟶ R ≫ S)
    (h : (CellMap.readHom hX hZ).map (W.comp f g) ≫
      eqToHom (CellMap.readHom_comp hX hY hZ _ _) ≫ hcomp s s' = s'' ≫ m) :
    Frame.compAt hX hY hZ f g ≫
        hcomp (eqToHom (valAt_obj hX hY f) ≫ s) (eqToHom (valAt_obj hY hZ g) ≫ s') =
      (eqToHom (valAt_obj hX hZ (f ≫ g)) ≫ s'') ≫ m := by
  subst hX hY hZ
  refine (congrArg (_ ≫ ·)
    (congrArg₂ hcomp (Category.id_comp s) (Category.id_comp s'))).trans ?_
  exact ((congrArg (_ ≫ ·) (Category.id_comp _).symm).trans h).trans
    (congrArg (· ≫ m) (Category.id_comp s'').symm)

/-- The extension at a composite equal to a morphism, on families of planes. -/
theorem selfCell_compEq {l m n : ℕ} {b : Fin l → Bool} {c : Fin m → Bool} {d : Fin n → Bool}
    {f : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece c}
    {g : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    {h : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece d}
    (e : f ≫ g = h) :
    (CellMap.readHom (cutsBySelf_markedCutting.memberValues_fam b)
        (cutsBySelf_markedCutting.memberValues_fam d)).map
          (P.toMarkedPseudo.compEq (X := markedFam b) (Y := markedFam c) (Z := markedFam d) f g e) ≫
        eqToHom (CellMap.readHom_comp _ (cutsBySelf_markedCutting.memberValues_fam c) _ _ _) ≫
        hcomp (P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting f)
          (P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting g) =
      P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting h ≫ P.comp f g h e := by
  subst e
  simp only [FamPseudoOn.compEq, eqToHom_refl, Category.id_comp]
  exact P.selfCell_comp cutsBySelf_markedCutting isSeparated_markedCutting f g

/-- A family of planes as a family of unions of planes. -/
abbrev sideFam (n : ℕ) : DiskFam.{w} :=
  ⟨Disk2Op.planes.{w + 1} n, fun _ => Disk2Op.isDiskUnion_plane⟩

/-- The identification at a morphism of families of planes. -/
def sideCell {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    (Frame.val (Frame.planesFrame P.hasValue_unmarkedDisks m)
      (Frame.planesFrame P.hasValue_unmarkedDisks n)).obj ⟨f⟩ ⟶
        (P.sidePlanes.val m n).obj ⟨f⟩ :=
  eqToHom (valAt_obj (X := sideFam m) (Y := sideFam n) _ _ f) ≫
    P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting (unmarkPieces m n f)

/-- The unions of planes without marks agree with the data on families of planes. -/
def unmarkedAgreement :
    P.unmarkedDisks.PlanesAgreement P.sidePlanes P.hasValue_unmarkedDisks where
  cell f := P.sideCell f
  cell_natural {m n _ _} c :=
    valAt_natural (X := sideFam m) (Y := sideFam n) _ _ c _ _ _
      (P.selfCell_natural cutsBySelf_markedCutting isSeparated_markedCutting
        (c.map (unmarkPieces m n)))
  cell_comp {l m n} f g :=
    valAt_comp (X := sideFam l) (Y := sideFam m) (Z := sideFam n) _ _ _ f g _ _ _ _
      (P.selfCell_compEq (unmarkPieces_comp f g))

/-! ### Projections -/

omit P in
theorem imageMap_inertHom (X : DiskFam.{w}) (i : Fin X.1.1) :
    FamPseudoOn.imageMap (Q := coveringClass.{w + 1}) unmarkedFunctor
        continuous_unmarkedFunctor_map mem_coveringClass_unmarked isDiskUnion_unmarked X
          (diskSingle (diskMember X i)) (inertHom X.1 i) =
      inertTo (unmarkedIn X).1 i := by
  refine FamClass.wide_ext (hom_ext_slots ?_ fun l j hF hG => ?_)
  · exact (FamPseudoOn.index_imageMap (Q := coveringClass.{w + 1}) unmarkedFunctor
      continuous_unmarkedFunctor_map mem_coveringClass_unmarked isDiskUnion_unmarked _).trans
        ((index_inertHom X.1 i).trans (index_inertTo (unmarkedIn X).1 i).symm)
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : l = i := index_inertTo_eq_some.1 hG
    refine ((slot_eq _ hF (congrArg (mapComponent (hC := Surface.continuous_comp.{w + 1} false)
      (U' := MarkedPointSurface.forget) (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        unmarkedFunctor) (slot_spec _ (index_inertHom_self X.1 l)))).trans ?_).trans
      (slot_inertTo (unmarkedIn X).1 l hG).symm
    exact (congrArg unmarkedFunctor.map (slot_inertHom X.1 l (index_inertHom_self X.1 l))).trans
      (unmarkedFunctor.map_id _)

/-- The unions of planes without marks send inert morphisms to projections. -/
theorem hasProjections_unmarkedDisks (hV : P.toMarkedPseudo.HasMarkedProjections) :
    P.unmarkedDisks.HasProjections := fun X i =>
  ⟨eqToIso (congrArg (fun g => PrOp.Fam.Hom.functor
      ((P.toMarkedPseudo.val (unmarkedIn X) (unmarkedIn (diskSingle (diskMember X i)))).obj ⟨g⟩) ⋙
        P.unmarkedDisks.eval (diskMember X i)) (imageMap_inertHom X i)) ≪≫
    (hV (unmarkedIn X) i).some⟩

end PiecesPseudo

end FactorizationHomology.Bridge

end
