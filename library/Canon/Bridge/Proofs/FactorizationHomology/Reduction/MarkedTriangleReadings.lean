/-
The map on marked surfaces at morphisms of families of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.SelfCut
import Canon.Bridge.Proofs.FactorizationHomology.Families.RestrictedTriangles
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Marked
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedExtensionMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading

/-!
# Prescriptions at families of marked and unmarked planes

Data on families of marked and unmarked planes extend to all marked surfaces.  The map of the
extension has at the edges of morphisms of those families values isomorphic to the data, so an
isomorphic morphism to the value of the data prescribes one there; at a triangle of three
prescribed edges the gauged map has the prescribed morphisms and the isomorphism of the data,
read through them.

* `cutsBySelf_markedCutting`: either plane is cut by itself.
* `PiecesPseudo.markedMap`: the data of the map.
* `PiecesPseudo.replacement`, `PiecesPseudo.gauged_app_partTriangle`.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

/-- Either plane is cut by itself. -/
theorem cutsBySelf_markedCutting : markedCutting.{w + 1}.CutsBySelf where
  prop_piece := isDiskUnion_markedPiece
  card_piece _ _ := DiskCover.card_eq_one _
  colour_piece _ h b := markedCutting_colour_piece h b
  incl_piece a h b := by
    have key : ∀ c : MarkedCover (markedPiece.{w + 1} a), c = markedSelfCover a →
        ∀ (b : Fin c.cover.card) (e : markedPiece.{w + 1} (c.colour b) = markedPiece a),
          c.incl b = eqToHom e := by
      rintro c rfl b e
      have hs : ∀ {X Y : MarkedPointSurface.{w + 1}} (e : X = Y),
          (eqToHom e).1 = eqToHom (congrArg MarkedPointSurface.surface e) := by
        rintro X _ rfl
        rfl
      exact Subtype.ext (hs e).symm
    exact key _ (chosenMarkedCover_piece a h) b _

/-- A family of marked and unmarked planes. -/
abbrev markedFam {n : ℕ} (c : Fin n → Bool) : coveringClass.{w + 1}.In IsDiskUnion :=
  cutsBySelf_markedCutting.fam coveringClass c

/-- A family of marked discs as a family of the part of marked surfaces. -/
abbrev wideObj (X : coveringClass.{w + 1}.In IsDiskUnion) :
    {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨X.1, trivial⟩

section Extension

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} IsDiskUnion} (hV : V.HasMarkedProjections)

/-- The data of the map of the extension. -/
abbrev FamPseudoOn.markedMap : CellMap k (Mkd2Op.{w + 1}).1 :=
  CellMap.ofHom ((V.markedExtension hV).toMkd2Map fun _ => trivial)

/-- On families of marked discs the map has the triangles of the data. -/
theorem FamPseudoOn.tri_markedMap {X Y Z : coveringClass.{w + 1}.In IsDiskUnion} (f : X.1 ⟶ Y.1)
    (g : Y.1 ⟶ Z.1) {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g)) :
    (FamPseudoOn.markedMap hV).tri (partTriangle (P := coveringPart.{w}) (X := wideObj X)
        (Y := wideObj Y) (Z := wideObj Z) f g γ) =
      ⟨V.obj X, V.obj Y, V.obj Z, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨h⟩,
        V.triangleCell (Path.Homotopic.Quotient.mk γ)⟩ := by
  let σ := (partTriangle (P := coveringPart.{w}) (X := wideObj X)
        (Y := wideObj Y) (Z := wideObj Z) f g γ).simplex
  have hmem : σ ∈ Disk2MkdOp.{w + 1}.obj (op ⦋2⦌) := fun v => by
    have key : ∀ F : OperadicNerve.Fam MarkedPointSurface.forget.{w + 1}
        MarkedPointSurface.continuous_comp.{w + 1},
        F = X.1.fam ∨ F = Y.1.fam ∨ F = Z.1.fam → ∀ i, (F.2 i).IsDiskUnion := by
      rintro F (rfl | rfl | rfl) i
      exacts [X.2 i, Y.2 i, Z.2 i]
    exact key _ (OperadicNerve.family_map_triangle f.1 g.1 (coveringPart.{w}.mapPath γ) v)
  have hc : FamClass.liftClass (F := h) (G := f ≫ g)
      (Path.Homotopic.Quotient.mk (coveringPart.{w}.mapPath γ)) =
        Path.Homotopic.Quotient.mk γ :=
    FamClass.class_ext ((FamClass.valClass_liftClass _).trans
      (Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)))
  refine CellMap.tri_eq_of_app_triangle _ _ _ _ _ ((congrArg
    (fun F : (Disk2MkdOp.{w + 1} : SSet.{w + 2}) ⟶ PrOp.{w} k => F.app (op ⦋2⦌) ⟨σ, hmem⟩)
    (FamPseudoOn.ι_toMkd2Map_markedExtension hV)).trans ?_)
  exact (V.toMap_app_triangle _ _ _ _ f g (coveringPart.{w}.mapPath γ) rfl).trans
    (congrArg (fun q => PrOp.triangle _ _ (V.triangleCell q)) hc)

/-- On families of marked discs the map has the morphisms of the data. -/
theorem FamPseudoOn.arr_markedMap {X Y : coveringClass.{w + 1}.In IsDiskUnion} (f : X.1 ⟶ Y.1) :
    (⟨_, _, (FamPseudoOn.markedMap hV).map (partEdge (P := coveringPart.{w}) (X := wideObj X)
      (Y := wideObj Y) f)⟩ : Arr k) = ⟨V.obj X, V.obj Y, (V.val X Y).obj ⟨f⟩⟩ :=
  congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (FamPseudoOn.tri_markedMap hV (Y := Y) (Z := Y) f (𝟙 Y.1)
      ((Path.refl (f ≫ 𝟙 Y.1)).cast rfl rfl))

end Extension

namespace CellMap

variable {k : Type w} [CommRing k] {K : SSet.{w + 2}} {D : CellMap k K}

/-- The gauged map at a triangle, in the replacements at its edges. -/
theorem gauged_app_triangle_of_prescribed {Std : Set D.Prescription} (hStd : D.IsConsistent Std)
    {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {r₀₁ : D.Replacement e₀₁} {r₁₂ : D.Replacement e₁₂}
    {r₀₂ : D.Replacement e₀₂} (h₀₁ : D.prescribed Std e₀₁ = r₀₁)
    (h₁₂ : D.prescribed Std e₁₂ = r₁₂) (h₀₂ : D.prescribed Std e₀₂ = r₀₂) :
    (D.gauged hStd).toHom.app (op ⦋2⦌) t.simplex = PrOp.triangle r₀₁.1 r₁₂.1
      (r₀₂.2 ≫ D.cell t ≫ hcomp (Groupoid.inv r₀₁.2) (Groupoid.inv r₁₂.2)) := by
  subst h₀₁ h₁₂ h₀₂
  exact (D.gauged hStd).toHom_app_triangle t

/-- A replacement by a morphism isomorphic to a known value. -/
def replacementOfArr {a b : K _⦋0⦌} {e : SSet.Edge a b} {X Y X' Y' : PrOp.Fam.{w} k}
    {u : X ⟶ Y} (h : (⟨D.obj a, D.obj b, D.map e⟩ : Arr k) = ⟨X, Y, u⟩) (hX : X = X')
    (hY : Y = Y') (R : X' ⟶ Y') (θ : R ⟶ (CellMap.readHom hX hY).obj u) : D.Replacement e := by
  cases h
  subst hX hY
  exact ⟨R, θ⟩

/-- The triangle of replacements by morphisms isomorphic to known values. -/
theorem triangle_replacementOfArr {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {X Y Z X' Y' Z' : PrOp.Fam.{w} k}
    {u : X ⟶ Y} {v : Y ⟶ Z} {uv : X ⟶ Z} {p : uv ⟶ u ≫ v}
    (h : D.tri t = ⟨X, Y, Z, u, v, uv, p⟩)
    (h₀₁ : (⟨D.obj a, D.obj b, D.map e₀₁⟩ : Arr k) = ⟨X, Y, u⟩)
    (h₁₂ : (⟨D.obj b, D.obj c, D.map e₁₂⟩ : Arr k) = ⟨Y, Z, v⟩)
    (h₀₂ : (⟨D.obj a, D.obj c, D.map e₀₂⟩ : Arr k) = ⟨X, Z, uv⟩)
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {R : X' ⟶ Y'} {S : Y' ⟶ Z'} {T : X' ⟶ Z'}
    (θ : R ⟶ (CellMap.readHom hX hY).obj u) (θ' : S ⟶ (CellMap.readHom hY hZ).obj v)
    (θ'' : T ⟶ (CellMap.readHom hX hZ).obj uv) :
    PrOp.triangle (replacementOfArr h₀₁ hX hY R θ).1 (replacementOfArr h₁₂ hY hZ S θ').1
        ((replacementOfArr h₀₂ hX hZ T θ'').2 ≫ D.cell t ≫
          hcomp (Groupoid.inv (replacementOfArr h₀₁ hX hY R θ).2)
            (Groupoid.inv (replacementOfArr h₁₂ hY hZ S θ').2)) =
      PrOp.triangle R S (θ'' ≫ (CellMap.readHom hX hZ).map p ≫ eqToHom (CellMap.readHom_comp hX hY
        hZ u v) ≫
        hcomp (Groupoid.inv θ) (Groupoid.inv θ')) := by
  cases h
  subst hX hY hZ
  exact congrArg _ (congrArg (θ'' ≫ D.cell t ≫ ·) (Category.id_comp _).symm)

end CellMap

namespace PiecesPseudo

open CellMap

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)
  (hV : P.toMarkedPseudo.HasMarkedProjections) {l m n : ℕ} {b : Fin l → Bool} {c : Fin m → Bool}
  {d : Fin n → Bool} {X Y Z : PrOp.Fam.{w} k}

/-- The vertex of a family of marked and unmarked planes. -/
abbrev piecesVertex {n : ℕ} (c : Fin n → Bool) : (Mkd2Op.{w + 1}).1 _⦋0⦌ :=
  partVertex (P := coveringPart.{w}) (wideObj (markedFam c))

/-- The edge of a morphism of families of marked and unmarked planes. -/
abbrev piecesEdge {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d) :
    SSet.Edge (piecesVertex c) (piecesVertex d) :=
  partEdge (P := coveringPart.{w}) (X := wideObj (markedFam c)) (Y := wideObj (markedFam d)) f

/-- A family of marked and unmarked planes has the categories of the planes. -/
theorem obj_markedFam {n : ℕ} (c : Fin n → Bool) :
    P.toMarkedPseudo.obj (markedFam c) = piecesValue A c :=
  cutsBySelf_markedCutting.memberValues_fam c

/-- The agreement of the data, read between given families of categories. -/
def agreeTheta (hX : piecesValue A c = X) (hY : piecesValue A d = Y)
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    {R : X ⟶ Y} (a : (CellMap.readHom hX hY).obj ((P.val c d).obj ⟨f⟩) ⟶ R) :
    R ⟶ (CellMap.readHom ((P.obj_markedFam c).trans hX) ((P.obj_markedFam d).trans hY)).obj
      ((P.toMarkedPseudo.val (markedFam c) (markedFam d)).obj ⟨f⟩) :=
  match X, Y, hX, hY, R, a with
  | _, _, rfl, rfl, _, a =>
    Groupoid.inv (P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting f ≫ a)

/-- The prescription of an isomorphic morphism at the edge of a morphism of families of marked
and unmarked planes. -/
def replacement (hX : piecesValue A c = X) (hY : piecesValue A d = Y)
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    (R : X ⟶ Y) (a : (CellMap.readHom hX hY).obj ((P.val c d).obj ⟨f⟩) ⟶ R) :
    (FamPseudoOn.markedMap hV).Replacement (piecesEdge f) :=
  replacementOfArr (FamPseudoOn.arr_markedMap hV (X := markedFam c) (Y := markedFam d) f)
    ((P.obj_markedFam c).trans hX) ((P.obj_markedFam d).trans hY) R (P.agreeTheta hX hY f a)

/-- The isomorphism of the data at a triangle, read. -/
def readCell (hX : piecesValue A b = X) (hY : piecesValue A c = Y) (hZ : piecesValue A d = Z)
    (f : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece c)
    (g : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    {h : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece d}
    (γ : Path h (f ≫ g)) {R : X ⟶ Y} {S : Y ⟶ Z} {T : X ⟶ Z}
    (a : (CellMap.readHom hX hY).obj ((P.val b c).obj ⟨f⟩) ⟶ R)
    (a' : (CellMap.readHom hY hZ).obj ((P.val c d).obj ⟨g⟩) ⟶ S)
    (a'' : (CellMap.readHom hX hZ).obj ((P.val b d).obj ⟨h⟩) ⟶ T) : T ⟶ R ≫ S :=
  Groupoid.inv a'' ≫
    (CellMap.readHom hX hZ).map ((P.val b d).map (X := ⟨h⟩) (Y := ⟨f ≫ g⟩)
      (Path.Homotopic.Quotient.mk γ) ≫ P.comp f g (f ≫ g) rfl) ≫
    eqToHom (CellMap.readHom_comp hX hY hZ _ _) ≫ hcomp a a'

theorem inv_inv' {C : Type*} [Groupoid C] {X Y : C} (f : X ⟶ Y) :
    Groupoid.inv (Groupoid.inv f) = f := by
  simp [Groupoid.inv_eq_inv]

/-- The isomorphism of a triangle of the extension through the agreements. -/
theorem read_agree {b : Fin l → Bool} {c : Fin m → Bool} {d : Fin n → Bool}
    {f : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece c}
    {g : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    {h : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece d}
    (γ : Path h (f ≫ g)) {R : piecesValue A b ⟶ piecesValue A c}
    {S : piecesValue A c ⟶ piecesValue A d} {T : piecesValue A b ⟶ piecesValue A d}
    (a : (P.val b c).obj ⟨f⟩ ⟶ R) (a' : (P.val c d).obj ⟨g⟩ ⟶ S)
    (a'' : (P.val b d).obj ⟨h⟩ ⟶ T) :
    P.agreeTheta rfl rfl h a'' ≫
      (CellMap.readHom ((P.obj_markedFam b).trans rfl) ((P.obj_markedFam d).trans rfl)).map
        (P.toMarkedPseudo.triangleCell (X := markedFam b) (Y := markedFam c) (Z := markedFam d)
          (f := f) (g := g) (Path.Homotopic.Quotient.mk γ)) ≫
      eqToHom (CellMap.readHom_comp _ ((P.obj_markedFam c).trans rfl) _ _ _) ≫
        hcomp (Groupoid.inv (P.agreeTheta rfl rfl f a))
          (Groupoid.inv (P.agreeTheta rfl rfl g a')) =
    P.readCell rfl rfl rfl f g γ a a' a'' := by
  let s := cutsBySelf_markedCutting.{w}
  let i := isSeparated_markedCutting.{w + 1}
  change Groupoid.inv (P.selfCell s i h ≫ a'') ≫
    (CellMap.readHom (P.obj_markedFam b) (P.obj_markedFam d)).map
      ((P.toMarkedPseudo.val (markedFam b) (markedFam d)).map (X := ⟨h⟩) (Y := ⟨f ≫ g⟩)
        (Path.Homotopic.Quotient.mk γ) ≫
          P.toMarkedPseudo.comp (X := markedFam b) (Y := markedFam c) (Z := markedFam d) f g) ≫
    eqToHom (CellMap.readHom_comp (P.obj_markedFam b) (P.obj_markedFam c) (P.obj_markedFam d)
      ((P.toMarkedPseudo.val (markedFam b) (markedFam c)).obj ⟨f⟩)
      ((P.toMarkedPseudo.val (markedFam c) (markedFam d)).obj ⟨g⟩)) ≫
      hcomp (Groupoid.inv (Groupoid.inv (P.selfCell s i f ≫ a)))
        (Groupoid.inv (Groupoid.inv (P.selfCell s i g ≫ a'))) =
    Groupoid.inv a'' ≫ ((P.val b d).map (X := ⟨h⟩) (Y := ⟨f ≫ g⟩)
      (Path.Homotopic.Quotient.mk γ) ≫ P.comp f g (f ≫ g) rfl) ≫ 𝟙 _ ≫ hcomp a a'
  rw [inv_inv', inv_inv']
  refine Eq.trans (congrArg (Groupoid.inv (P.selfCell s i h ≫ a'') ≫ ·)
    (congrArg₂ (fun u v => u ≫ _ ≫ v) (Functor.map_comp _ _ _)
      (hcomp_comp (P.selfCell s i f) a (P.selfCell s i g) a'))) ?_
  exact (collapse (P.selfCell_comp s i f g)
    (P.selfCell_natural s i (Path.Homotopic.Quotient.mk γ))).trans
      (congrArg (fun u => Groupoid.inv a'' ≫ _ ≫ u) (Category.id_comp _).symm)
where
  collapse {𝒞 : Type _} [Groupoid 𝒞] {o o' t₀ t₁ q q' r u₁ u₂ : 𝒞} {sh : o ⟶ t₀}
      {sfg : o' ⟶ t₁} {vm : o ⟶ o'} {mu : o' ⟶ q} {e : q ⟶ q'} {hs : q' ⟶ r}
      {pm : t₀ ⟶ t₁} {pc : t₁ ⟶ r} {c : t₀ ⟶ u₁} {ha : r ⟶ u₂}
      (hc : mu ≫ e ≫ hs = sfg ≫ pc) (hn : vm ≫ sfg = sh ≫ pm) :
      Groupoid.inv (sh ≫ c) ≫ (vm ≫ mu) ≫ e ≫ hs ≫ ha =
        Groupoid.inv c ≫ (pm ≫ pc) ≫ ha := by
    simp only [Category.assoc]
    rw [reassoc_of% hc, reassoc_of% hn]
    simp [Groupoid.inv_eq_inv]


/-- The map gauged by three prescriptions at a triangle. -/
theorem gauged_app_partTriangle {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std)
    (hX : piecesValue A b = X) (hY : piecesValue A c = Y) (hZ : piecesValue A d = Z)
    {f : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece c}
    {g : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    {h : coveringClass.{w + 1}.pieces markedPiece b ⟶ coveringClass.pieces markedPiece d}
    (γ : Path h (f ≫ g)) {R : X ⟶ Y} {S : Y ⟶ Z} {T : X ⟶ Z}
    {a : (CellMap.readHom hX hY).obj ((P.val b c).obj ⟨f⟩) ⟶ R}
    {a' : (CellMap.readHom hY hZ).obj ((P.val c d).obj ⟨g⟩) ⟶ S}
    {a'' : (CellMap.readHom hX hZ).obj ((P.val b d).obj ⟨h⟩) ⟶ T}
    (h₀₁ : (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge f) =
      P.replacement hV hX hY f R a)
    (h₁₂ : (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge g) =
      P.replacement hV hY hZ g S a')
    (h₀₂ : (FamPseudoOn.markedMap hV).prescribed Std (piecesEdge h) =
      P.replacement hV hX hZ h T a'') :
    ((FamPseudoOn.markedMap hV).gauged hStd).toHom.app (op ⦋2⦌)
        (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam b))
          (Y := wideObj (markedFam c)) (Z := wideObj (markedFam d)) f g γ).simplex =
      PrOp.triangle R S (P.readCell hX hY hZ f g γ a a' a'') := by
  refine (gauged_app_triangle_of_prescribed hStd (partTriangle (P := coveringPart.{w})
    (X := wideObj (markedFam b)) (Y := wideObj (markedFam c)) (Z := wideObj (markedFam d)) f g γ)
    h₀₁ h₁₂ h₀₂).trans ?_
  subst hX hY hZ
  refine (triangle_replacementOfArr (D := FamPseudoOn.markedMap hV)
    (partTriangle (P := coveringPart.{w}) (X := wideObj (markedFam b))
      (Y := wideObj (markedFam c)) (Z := wideObj (markedFam d)) f g γ)
    (FamPseudoOn.tri_markedMap hV (X := markedFam b) (Y := markedFam c) (Z := markedFam d) f g γ)
    (FamPseudoOn.arr_markedMap hV (X := markedFam b) (Y := markedFam c) f)
    (FamPseudoOn.arr_markedMap hV (X := markedFam c) (Y := markedFam d) g)
    (FamPseudoOn.arr_markedMap hV (X := markedFam b) (Y := markedFam d) h)
    ((P.obj_markedFam b).trans rfl) ((P.obj_markedFam c).trans rfl)
    ((P.obj_markedFam d).trans rfl) (P.agreeTheta rfl rfl f a) (P.agreeTheta rfl rfl g a')
    (P.agreeTheta rfl rfl h a'')).trans ?_
  exact congrArg (fun q => PrOp.triangle R S (h := T) q) (P.read_agree γ a a' a'')

end PiecesPseudo

end FactorizationHomology.Bridge

end
