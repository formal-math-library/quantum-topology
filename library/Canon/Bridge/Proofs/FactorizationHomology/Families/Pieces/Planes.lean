/-
Coherent data on the families of unions of planes from coherent data on families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesPseudo
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Extend
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlaneLifts
import Canon.Bridge.Proofs.FactorizationHomology.Extension.ValuesData
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles

/-!
# Unions of planes

Every disjoint union of planes is cut into its planes, so coherent data on the morphisms of
families of planes extend to the families of their unions.

* `allClass`, `FamPseudoOn.toFamPseudo`: the class of all morphisms of families.
* `diskCutting`, `isSeparated_diskCutting`: the planes of the unions of planes.
* `PlanesPseudo.toPieces`, `PlanesPseudo.toDiskPseudo`: the extension.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w u

section All

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The class of all morphisms of families. -/
def allClass : FamClass U hC where
  mem _ := True
  mem_id _ := trivial
  mem_comp _ _ := trivial
  mem_path _ _ := trivial

end All

section ToFamPseudo

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}

/-- The morphisms of families, in the class of all. -/
def inAllClass (X Y : FamIn U hC P) :
    C(X.1 ⟶ Y.1, (⟨⟨X.1⟩, X.2⟩ : (allClass U hC).In P).1 ⟶ ⟨Y.1⟩) :=
  ⟨fun f => ⟨f, trivial⟩, continuous_induced_rng.2 continuous_id⟩

theorem map_classComp {X Y Z : FamIn U hC P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') :
    (classComp α β).map (inAllClass X Z) =
      homClassComp (allClass U hC).continuous_comp (α.map (inAllClass X Y))
        (β.map (inAllClass Y Z)) := by
  induction α using Quotient.ind with | _ γ =>
  induction β using Quotient.ind with | _ δ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

/-- Coherent data on all morphisms of families. -/
def FamPseudoOn.toFamPseudo (V : FamPseudoOn k (allClass U hC) P) : FamPseudo k U hC P where
  value := V.value
  val X Y := FundamentalGroupoid.map (inAllClass X Y) ⋙ V.val ⟨⟨X.1⟩, X.2⟩ ⟨⟨Y.1⟩, Y.2⟩
  index_val {X Y} f := V.index_val (X := ⟨⟨X.1⟩, X.2⟩) (Y := ⟨⟨Y.1⟩, Y.2⟩) ⟨f, trivial⟩
  val_id X := V.val_id ⟨⟨X.1⟩, X.2⟩
  comp {X Y Z} f g :=
    V.comp (X := ⟨⟨X.1⟩, X.2⟩) (Y := ⟨⟨Y.1⟩, Y.2⟩) (Z := ⟨⟨Z.1⟩, Z.2⟩) ⟨f, trivial⟩ ⟨g, trivial⟩
  comp_natural {X Y Z f f' g g'} α β x := by
    refine Eq.trans ?_ (V.comp_natural (X := ⟨⟨X.1⟩, X.2⟩) (Y := ⟨⟨Y.1⟩, Y.2⟩)
      (Z := ⟨⟨Z.1⟩, Z.2⟩) (α.map (inAllClass X Y)) (β.map (inAllClass Y Z)) x)
    rw [← map_classComp α β]
    rfl
  comp_assoc f g h x := V.comp_assoc (X := ⟨⟨_⟩, _⟩) (Y := ⟨⟨_⟩, _⟩) (Z := ⟨⟨_⟩, _⟩)
    (T := ⟨⟨_⟩, _⟩) ⟨f, trivial⟩ ⟨g, trivial⟩ ⟨h, trivial⟩ x
  comp_id_left g := V.comp_id_left (X := ⟨⟨_⟩, _⟩) (Y := ⟨⟨_⟩, _⟩) ⟨g, trivial⟩
  comp_id_right f := V.comp_id_right (X := ⟨⟨_⟩, _⟩) (Y := ⟨⟨_⟩, _⟩) ⟨f, trivial⟩

end ToFamPseudo

/-- The class of all morphisms of families of oriented surfaces. -/
abbrev surfClass :
    FamClass (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) :=
  allClass _ _

/-- The cover of the plane by itself. -/
def planeSelfCover : DiskCover (Surface.plane.{w + 1} false) where
  card := 1
  emb _ := 𝟙 _
  disjoint a b hne := absurd (Subsingleton.elim a b) hne
  cover := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, x, by
    rw [Surface.Hom.toContinuousMap_id]
    rfl⟩

open scoped Classical in
/-- A cover of a union of planes by disjoint planes, that by itself for the plane. -/
def chosenCover (M : Surface.{w + 1} false) (h : M.IsDiskUnion false) : DiskCover M :=
  if e : Surface.plane.{w + 1} false = M then e ▸ planeSelfCover else (nonempty_diskCover h).some

/-- The chosen cover of the plane is by itself. -/
theorem chosenCover_plane (h : (Surface.plane.{w + 1} false).IsDiskUnion false) :
    chosenCover _ h = planeSelfCover :=
  dif_pos rfl

/-- The planes of the unions of planes. -/
def diskCutting : Cutting (Surface.forget.{w + 1} false)
    (fun _ : Unit => Surface.plane.{w + 1} false) (Surface.IsDiskUnion false) where
  card _ h := (chosenCover _ h).card
  colour _ _ _ := ()
  incl _ h := (chosenCover _ h).emb
  injective _ _ _ := Surface.injective_forget_false_map _
  disjoint _ h _ _ hne := (chosenCover _ h).disjoint hne

theorem isSeparated_diskCutting : diskCutting.{w}.IsSeparated surfClass.{w} where
  isOpenEmbedding _ _ h b := (chosenCover _ h).isOpenEmbedding_postcomp b
  exists_factor _ _ h f := (chosenCover _ h).exists_plane_factor f
  eq_of_factor _ _ h b b' g g' e := by
    have hx := congrArg (fun φ => Surface.Hom.toContinuousMap φ (ModelDisk.ofPlane 0)) e
    simp only [Surface.Hom.toContinuousMap_comp] at hx
    exact ((chosenCover _ h).eq_of_eq hx).1
  mem_union _ := trivial
  mem_of_comp _ _ _ _ := trivial

section Planes

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} (V : PlanesPseudo A)

/-- The morphisms of families of planes of the class of all are those of families of planes. -/
def piecesToPlanes {m n : ℕ} (c : Fin m → Unit) (d : Fin n → Unit) :
    C(surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) c ⟶
        surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) d,
      Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :=
  ⟨Subtype.val, continuous_induced_dom⟩

theorem cast_homClassComp_map {l m n : ℕ} {a : Fin l → Unit} {b : Fin m → Unit}
    {c : Fin n → Unit}
    {f f' : surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) a ⟶
      surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) b}
    {g g' : surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) b ⟶
      surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) c}
    {h h' : surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) a ⟶
      surfClass.{w}.pieces (fun _ : Unit => Surface.plane.{w + 1} false) c}
    (γ : Path f f') (δ : Path g g') (e : f ≫ g = h) (e' : f' ≫ g' = h') :
    ((homClassComp surfClass.{w}.continuous_comp (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.mk δ)).cast e.symm e'.symm).map (piecesToPlanes a c) =
      (Path.Homotopic.Quotient.mk (pathPostcomp continuousComp_surfaceFam
          (γ.map (piecesToPlanes a b).continuous) g.1 (congrArg Subtype.val e)
          (rfl : f'.1 ≫ g.1 = _))).trans
        (Path.Homotopic.Quotient.mk (pathPrecomp continuousComp_surfaceFam f'.1
          (δ.map (piecesToPlanes b c).continuous) rfl (congrArg Subtype.val e'))) := by
  subst e e'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, homClassComp_mk,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  rw [Path.map_coe, Function.comp_apply, Path.trans_apply]
  refine Eq.trans ?_ (Path.trans_apply _ _ t).symm
  split_ifs <;> rfl

/-- The data on families of planes as data on families of pieces. -/
def PlanesPseudo.toPieces :
    PiecesPseudo k surfClass.{w} (fun _ : Unit => Surface.plane.{w + 1} false) fun _ => A where
  val c d := FundamentalGroupoid.map (piecesToPlanes c d) ⋙ V.val _ _
  index_val f := V.index_val f.1
  comp f g h e := V.comp f.1 g.1 h.1 (congrArg Subtype.val e)
  unit c := V.unit _
  comp_natural {l m n a b c f f' g g'} α β {h h'} e e' x := by
    induction α using Quotient.ind with | _ γ =>
    induction β using Quotient.ind with | _ δ =>
    have hc := congrArg (fun q => cellApp ((V.val l n).map (X := ⟨h.1⟩) (Y := ⟨h'.1⟩) q) x)
      (cast_homClassComp_map γ δ e e')
    refine (congrArg (· ≫ _) (hc.trans ((congrArg (fun q => cellApp q x)
      ((V.val l n).map_comp (X := ⟨h.1⟩) (Y := ⟨f'.1 ≫ g.1⟩) (Z := ⟨h'.1⟩) _ _)).trans
        (cellApp_comp _ _ x)))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.comp_right f'.1 _
      (rfl : f'.1 ≫ g.1 = _) (congrArg Subtype.val e') x)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (V.comp_left _ g.1
          (congrArg Subtype.val e) (rfl : f'.1 ≫ g.1 = _) x)).trans (Category.assoc _ _ _))))
  assoc f g h fg gh t h₁ h₂ h₃ h₄ x :=
    V.assoc f.1 g.1 h.1 fg.1 gh.1 t.1 (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
      (congrArg Subtype.val h₃) (congrArg Subtype.val h₄) x
  unit_comp g x := V.unit_comp g.1 x
  comp_unit f x := V.comp_unit f.1 x

end Planes

/-- Coherent data on the families of unions of planes from coherent data on families of
planes. -/
def PlanesPseudo.toDiskPseudo {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k}
    (V : PlanesPseudo A) : DiskPseudo.{w} k :=
  (V.toPieces.extend isSeparated_diskCutting).toFamPseudo

/-- The category of the plane is that of the data. -/
theorem PlanesPseudo.toDiskPseudo_value_plane {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k}
    (V : PlanesPseudo A) (h : (Surface.plane.{w + 1} false).IsDiskUnion false) :
    V.toDiskPseudo.value (Surface.plane.{w + 1} false) h = A :=
  diskCutting.value_eq_of_card_eq_one (fun _ => A) (h := h)
    (chosenCover _ h).card_eq_one
    ⟨0, zero_lt_one.trans_eq (chosenCover _ h).card_eq_one.symm⟩

end FactorizationHomology.Bridge

end
