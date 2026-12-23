/-
Coherent data on families of pieces from data on families of planes and reflective summands.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesPseudo
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Data
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Legs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.ValuesData
import Canon.Bridge.Proofs.FactorizationHomology.Products.Diagonal

/-!
# Data on pieces from data on planes

Let every kind of piece be sent to the plane, and let every kind have a category that is a
reflective part of the category of coherent data on families of planes.  When the values of the
data at morphisms of families of pieces lie in the parts of their kinds, the data restrict to
coherent data on the families of pieces.

* `PlanesForget`: families of pieces seen as families of planes.
* `Parts`: a reflective part for every kind; `Parts.adjunction`, on families.
* `Parts.IsStable`: the values lie in the parts.
* `Parts.toPieces`: the restricted data.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

section Paste

variable {Y₀ Y Z W : Type*} [Category Y₀] [Category Y] [Category Z] [Category W]
  {S : Y ⥤ Y₀} {I : Y₀ ⥤ Y} (adj : S ⊣ I)

/-- A natural square stays natural after reflecting the middle. -/
theorem paste_natural {G G' : Y ⥤ Z} (β : G ⟶ G') (R : Z ⥤ W) {X X' : Y} (a : X ⟶ X')
    {s₀ s₁ : Z} (s : s₀ ⟶ s₁) (c : s₀ ⟶ G.obj X) (c' : s₁ ⟶ G'.obj X')
    (h : s ≫ c' = c ≫ G.map a ≫ β.app X') :
    R.map s ≫ R.map c' ≫ R.map (G'.map (adj.unit.app X')) =
      (R.map c ≫ R.map (G.map (adj.unit.app X))) ≫ R.map (G.map (I.map (S.map a))) ≫
        R.map (β.app (I.obj (S.obj X'))) := by
  simp only [← Functor.map_comp, Category.assoc]
  rw [reassoc_of% h, ← G.map_comp_assoc, ← β.naturality, adj.unit_naturality, G.map_comp,
    Category.assoc]
  rfl

/-- Reflecting in the middle of a composite and then in the middle of the first part. -/
theorem paste_assoc {Z₀ X₀ : Type*} [Category Z₀] [Category X₀] {T : Z ⥤ Z₀} {K : Z₀ ⥤ Z}
    (adj' : T ⊣ K) {G : Y ⥤ Z} {H : Z ⥤ X₀} {GH : Y ⥤ X₀} (v : GH ⟶ G ⋙ H) (R : X₀ ⥤ W) {X : Y}
    {P : Z} {o : X₀} (u : P ⟶ G.obj X) (a : o ⟶ H.obj P) (b : o ⟶ GH.obj X)
    (h : a ≫ H.map u = b ≫ v.app X) :
    (R.map a ≫ R.map (H.map (adj'.unit.app P))) ≫
        R.map (H.map (K.map (T.map u ≫ T.map (G.map (adj.unit.app X))))) =
      (R.map b ≫ R.map (GH.map (adj.unit.app X))) ≫
        R.map (v.app (I.obj (S.obj X))) ≫
          R.map (H.map (adj'.unit.app (G.obj (I.obj (S.obj X))))) := by
  have hv : GH.map (adj.unit.app X) ≫ v.app (I.obj (S.obj X)) =
      v.app X ≫ H.map (G.map (adj.unit.app X)) :=
    v.naturality _
  rw [← T.map_comp, Category.assoc, ← R.map_comp, ← H.map_comp, adj'.unit_naturality]
  simp only [Functor.map_comp, Category.assoc]
  rw [← R.map_comp_assoc a, h, R.map_comp_assoc, ← R.map_comp_assoc (GH.map _), hv,
    R.map_comp_assoc]
  rfl

/-- A left unit law stays one after reflecting the middle. -/
theorem paste_unit_left {G : Y ⥤ Z} (R : Z ⥤ W) {U : Y} {y : Y₀} (u : U ⟶ I.obj y)
    (c : G.obj (I.obj y) ⟶ G.obj U) (h : c ≫ G.map u = 𝟙 _) :
    (R.map c ≫ R.map (G.map (adj.unit.app U))) ≫
        R.map (G.map (I.map (S.map u ≫ adj.counit.app y))) = 𝟙 _ := by
  have hu : adj.unit.app U ≫ I.map (S.map u ≫ adj.counit.app y) = u := by
    rw [Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (adj.unit.naturality u).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (u ≫ ·) (adj.right_triangle_components y)).trans (Category.comp_id u)))
  simp only [← Functor.map_comp, Category.assoc]
  rw [hu, h, R.map_id]

/-- A right unit law stays one after reflecting the middle. -/
theorem paste_unit_right {G : Y ⥤ Y} (u : G ⟶ 𝟭 Y) {X : Y} (c : X ⟶ G.obj X)
    (h : c ≫ u.app X = 𝟙 X) :
    (S.map c ≫ S.map (G.map (adj.unit.app X))) ≫
        S.map (u.app (I.obj (S.obj X))) ≫ adj.counit.app (S.obj X) = 𝟙 _ := by
  have hu : G.map (adj.unit.app X) ≫ u.app (I.obj (S.obj X)) = u.app X ≫ adj.unit.app X :=
    u.naturality _
  rw [Category.assoc, ← S.map_comp_assoc (G.map _), hu, ← S.map_comp_assoc, reassoc_of% h]
  exact adj.left_triangle_components X

end Paste

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {κ : Type}

/-- The morphisms of families of pieces seen as morphisms of families of planes. -/
structure PlanesForget (Q : FamClass U hC) (piece : κ → C) where
  /-- The morphism of families of planes. -/
  map : ∀ {m n : ℕ} (c : Fin m → κ) (d : Fin n → κ),
    C(Q.pieces piece c ⟶ Q.pieces piece d, Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
  map_id : ∀ {n : ℕ} (c : Fin n → κ), map c c (𝟙 _) = 𝟙 _
  map_comp : ∀ {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece c),
    map a c (f ≫ g) = map a b f ≫ map b c g
  index_map : ∀ {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ}
    (f : Q.pieces piece c ⟶ Q.pieces piece d),
    OperadicNerve.Fam.Hom.index (map c d f) = OperadicNerve.Fam.Hom.index f.1

set_option linter.checkUnivs false in
/-- A reflective part of a category for every kind. -/
structure Parts (B : Pr.{w, w, w+1} k) (A : κ → Pr.{w, w, w+1} k) where
  /-- The reflection. -/
  proj : ∀ b, B.carrier ⥤ (A b).carrier
  /-- The inclusion. -/
  incl : ∀ b, (A b).carrier ⥤ B.carrier
  isCocontinuousLinear_proj : ∀ b, Canon.IsCocontinuousLinear k (proj b)
  isCocontinuousLinear_incl : ∀ b, Canon.IsCocontinuousLinear k (incl b)
  /-- The adjunction. -/
  adj : ∀ b, proj b ⊣ incl b
  isIso_counit : ∀ b, IsIso (adj b).counit

namespace Parts

variable {B : Pr.{w, w, w+1} k} {A : κ → Pr.{w, w, w+1} k} (S : Parts B A)

/-- The inclusions, on families. -/
def inclHom {n : ℕ} (c : Fin n → κ) : piecesValue A c ⟶ planesPower B n :=
  piHom (C := fun i => A (c i)) (D := fun _ => B) (fun i => S.incl (c i))
    fun i => S.isCocontinuousLinear_incl (c i)

/-- The reflections, on families. -/
def projHom {n : ℕ} (c : Fin n → κ) : planesPower B n ⟶ piecesValue A c :=
  piHom (C := fun _ => B) (D := fun i => A (c i)) (fun i => S.proj (c i))
    fun i => S.isCocontinuousLinear_proj (c i)

/-- The adjunctions, on families. -/
def adjunction {n : ℕ} (c : Fin n → κ) :
    Hom.functor (S.projHom c) ⊣ Hom.functor (S.inclHom c) where
  unit :=
    { app := fun X i => (S.adj (c i)).unit.app (X i)
      naturality := fun _ _ f => funext fun i => (S.adj (c i)).unit.naturality (f i) }
  counit :=
    { app := fun y i => (S.adj (c i)).counit.app (y i)
      naturality := fun _ _ f => funext fun i => (S.adj (c i)).counit.naturality (f i) }
  left_triangle_components X := funext fun i => (S.adj (c i)).left_triangle_components (X i)
  right_triangle_components y := funext fun i => (S.adj (c i)).right_triangle_components (y i)

instance isIso_adjunction_counit {n : ℕ} (c : Fin n → κ) : IsIso (S.adjunction c).counit := by
  have h := fun i => S.isIso_counit (c i)
  have h' : ∀ i z, IsIso ((S.adj (c i)).counit.app z) := fun i z => by
    have := h i
    infer_instance
  have : ∀ y, IsIso ((S.adjunction c).counit.app y) := fun y =>
    ⟨⟨fun i => @CategoryTheory.inv _ _ _ _ _ (h' i (y i)),
      funext fun i => @IsIso.hom_inv_id _ _ _ _ _ (h' i (y i)),
      funext fun i => @IsIso.inv_hom_id _ _ _ _ _ (h' i (y i))⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The values lie in the parts. -/
def IsStable {Q : FamClass U hC} {piece : κ → C} (F : PlanesForget Q piece)
    (V : PlanesPseudo B) : Prop :=
  ∀ {m n : ℕ} (c : Fin m → κ) (d : Fin n → κ) (f : Q.pieces piece c ⟶ Q.pieces piece d)
    (x : (piecesValue A c).total) (j : Fin n),
    IsIso ((S.adj (d j)).unit.app
      ((Hom.functor ((V.val m n).obj ⟨F.map c d f⟩)).obj
        ((Hom.functor (S.inclHom c)).obj x) j))

/-- Conjugating by the inclusions and the reflections. -/
def conj {m n : ℕ} (c : Fin m → κ) (d : Fin n → κ) :
    (planesPower B m ⟶ planesPower B n) ⥤ (piecesValue A c ⟶ piecesValue A d) where
  obj g := S.inclHom c ≫ g ≫ S.projHom d
  map a := whiskerLeft (S.inclHom c) (whiskerRight a (S.projHom d))
  map_id g := cell_ext fun x => by
    simp only [cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_id]
    exact (Hom.functor (S.projHom d)).map_id _
  map_comp a b := cell_ext fun x => by
    simp only [cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_comp]
    exact (Hom.functor (S.projHom d)).map_comp _ _

theorem index_conj {m n : ℕ} (c : Fin m → κ) (d : Fin n → κ)
    (g : planesPower B m ⟶ planesPower B n) :
    Hom.index (X := piecesValue A c) (Y := piecesValue A d) ((S.conj c d).obj g) =
      Hom.index (X := planesPower B m) (Y := planesPower B n) g := by
  funext i
  exact ((Hom.index_comp (S.inclHom c) (g ≫ S.projHom d) i).trans
    (Hom.index_comp g (S.projHom d) i)).trans (Option.bind_fun_some _)

variable {S} {Q : FamClass U hC} {piece : κ → C} {F : PlanesForget Q piece}
  {V : PlanesPseudo B} (hV : S.IsStable F V)
include hV

/-- A value is its reflection. -/
def stableIso {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ}
    (f : Q.pieces piece c ⟶ Q.pieces piece d) :
    Hom.functor (S.inclHom c) ⋙ Hom.functor ((V.val m n).obj ⟨F.map c d f⟩) ≅
      (Hom.functor (S.inclHom c) ⋙ Hom.functor ((V.val m n).obj ⟨F.map c d f⟩)) ⋙
        Hom.functor (S.projHom d) ⋙ Hom.functor (S.inclHom d) :=
  NatIso.ofComponents
    (fun x =>
      { hom := (S.adjunction d).unit.app _
        inv := fun j => @CategoryTheory.inv _ _ _ _ _ (hV c d f x j)
        hom_inv_id := funext fun j => @IsIso.hom_inv_id _ _ _ _ _ (hV c d f x j)
        inv_hom_id := funext fun j => @IsIso.inv_hom_id _ _ _ _ _ (hV c d f x j) })
    fun _ => (S.adjunction d).unit.naturality _

/-- A value is its reflection, as a cell. -/
def stableCell {m n : ℕ} {c : Fin m → κ} {d : Fin n → κ}
    (f : Q.pieces piece c ⟶ Q.pieces piece d) :
    S.inclHom c ≫ (V.val m n).obj ⟨F.map c d f⟩ ⟶
      (S.inclHom c ≫ (V.val m n).obj ⟨F.map c d f⟩) ≫ S.projHom d ≫ S.inclHom d :=
  cellOfIso (funext fun i => ((Hom.index_comp (S.inclHom c ≫ (V.val m n).obj ⟨F.map c d f⟩)
      (S.projHom d ≫ S.inclHom d) i).trans (Eq.trans (congrArg _ (funext fun j =>
        Hom.index_comp (S.projHom d) (S.inclHom d) j)) (Option.bind_fun_some _))).symm)
    (stableIso hV f)

/-- The comparison for a composite. -/
def compCell {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece c)
    (h : Q.pieces piece a ⟶ Q.pieces piece c) (e : f ≫ g = h) :
    (S.conj a c).obj ((V.val l n).obj ⟨F.map a c h⟩) ⟶
      (S.conj a b).obj ((V.val l m).obj ⟨F.map a b f⟩) ≫
        (S.conj b c).obj ((V.val m n).obj ⟨F.map b c g⟩) :=
  (S.conj a c).map (V.comp (F.map a b f) (F.map b c g) (F.map a c h)
      ((F.map_comp f g).symm.trans (congrArg (F.map a c) e))) ≫
    whiskerRight (stableCell hV f) ((V.val m n).obj ⟨F.map b c g⟩ ≫ S.projHom c)

theorem cellApp_compCell {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    (f : Q.pieces piece a ⟶ Q.pieces piece b) (g : Q.pieces piece b ⟶ Q.pieces piece c)
    (h : Q.pieces piece a ⟶ Q.pieces piece c) (e : f ≫ g = h)
    (x : (piecesValue A a).total) :
    cellApp (compCell hV f g h e) x =
      (Hom.functor (S.projHom c)).map (cellApp (V.comp (F.map a b f) (F.map b c g) (F.map a c h)
          ((F.map_comp f g).symm.trans (congrArg (F.map a c) e)))
          ((Hom.functor (S.inclHom a)).obj x)) ≫
        (Hom.functor (S.projHom c)).map ((Hom.functor ((V.val m n).obj ⟨F.map b c g⟩)).map
          ((S.adjunction b).unit.app
            ((Hom.functor ((V.val l m).obj ⟨F.map a b f⟩)).obj
              ((Hom.functor (S.inclHom a)).obj x)))) := by
  refine (cellApp_comp _ _ x).trans (congrArg₂ (· ≫ ·) ?_ ?_)
  · exact (cellApp_whiskerLeft _ _ x).trans (cellApp_whiskerRight _ _ _)
  · exact cellApp_whiskerRight _ _ x

omit hV in
theorem cellApp_conj_map {m n : ℕ} (c : Fin m → κ) (d : Fin n → κ)
    {g g' : planesPower B m ⟶ planesPower B n} (α : g ⟶ g') (x : (piecesValue A c).total) :
    cellApp ((S.conj c d).map α) x =
      (Hom.functor (S.projHom d)).map (cellApp α ((Hom.functor (S.inclHom c)).obj x)) :=
  (cellApp_whiskerLeft _ _ x).trans (cellApp_whiskerRight _ _ _)

omit hV in
variable (S) in
/-- The reflection of an inclusion, as a cell. -/
def counitCell {n : ℕ} (c : Fin n → κ) :
    S.inclHom c ≫ S.projHom c ⟶ 𝟙 (piecesValue A c) :=
  cellOfIso (funext fun i => Hom.index_comp (S.inclHom c) (S.projHom c) i)
    (@asIso _ _ _ _ _ (S.isIso_adjunction_counit c))

/-- The comparison for an identity. -/
def unitCell {n : ℕ} (c : Fin n → κ) :
    (S.conj c c).obj ((V.val n n).obj ⟨F.map c c (𝟙 _)⟩) ⟶ 𝟙 (piecesValue A c) :=
  (S.conj c c).map (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) (F.map_id c)) ≫ V.unit n) ≫
    S.counitCell c

omit hV in
/-- The comparisons of data on families of planes are natural in classes of paths of pieces. -/
theorem comp_natural_forget {l m n : ℕ} {a : Fin l → κ} {b : Fin m → κ} {c : Fin n → κ}
    {f f' : Q.pieces piece a ⟶ Q.pieces piece b} {g g' : Q.pieces piece b ⟶ Q.pieces piece c}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g')
    {h h' : Q.pieces piece a ⟶ Q.pieces piece c} (e : f ≫ g = h) (e' : f' ≫ g' = h')
    (ε : F.map a b f ≫ F.map b c g = F.map a c h)
    (ε' : F.map a b f' ≫ F.map b c g' = F.map a c h') (X : (planesPower B l).total) :
    cellApp ((FundamentalGroupoid.map (F.map a c) ⋙ V.val l n).map (X := ⟨h⟩) (Y := ⟨h'⟩)
        ((homClassComp Q.continuous_comp α β).cast e.symm e'.symm)) X ≫
          cellApp (V.comp _ _ _ ε') X =
      cellApp (V.comp _ _ _ ε) X ≫
        (Hom.functor ((V.val m n).obj ⟨F.map b c g⟩)).map
          (cellApp ((FundamentalGroupoid.map (F.map a b) ⋙ V.val l m).map (X := ⟨f⟩) (Y := ⟨f'⟩) α)
            X) ≫
        cellApp ((FundamentalGroupoid.map (F.map b c) ⋙ V.val m n).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
          ((Hom.functor ((V.val l m).obj ⟨F.map a b f'⟩)).obj X) := by
  induction α using Quotient.ind with | _ γ =>
  induction β using Quotient.ind with | _ δ =>
  subst e e'
  have hp : ((homClassComp Q.continuous_comp (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.mk δ)).cast rfl rfl).map (F.map a c) =
      (Path.Homotopic.Quotient.mk (pathPostcomp continuousComp_surfaceFam
          (γ.map (F.map a b).continuous) (F.map b c g) ε
          (rfl : F.map a b f' ≫ F.map b c g = _))).trans
        (Path.Homotopic.Quotient.mk (pathPrecomp continuousComp_surfaceFam (F.map a b f')
          (δ.map (F.map b c).continuous) rfl ε')) := by
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, homClassComp_mk,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
    refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
    rw [Path.map_coe, Function.comp_apply, Path.trans_apply]
    refine Eq.trans ?_ (Path.trans_apply _ _ t).symm
    split_ifs <;> exact F.map_comp _ _
  refine (congrArg (· ≫ _) ((congrArg (fun q => cellApp ((V.val l n).map
    (X := ⟨F.map a c (f ≫ g)⟩) (Y := ⟨F.map a c (f' ≫ g')⟩) q) X) hp).trans
      ((congrArg (fun q => cellApp q X) ((V.val l n).map_comp
        (X := ⟨F.map a c (f ≫ g)⟩) (Y := ⟨F.map a b f' ≫ F.map b c g⟩)
        (Z := ⟨F.map a c (f' ≫ g')⟩) _ _)).trans (cellApp_comp _ _ X)))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.comp_right (F.map a b f') _
    (rfl : F.map a b f' ≫ F.map b c g = _) ε' X)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (V.comp_left _ (F.map b c g)
        ε (rfl : F.map a b f' ≫ F.map b c g = _) X)).trans (Category.assoc _ _ _))))

omit hV in
theorem unit_comp_of_eq {m n : ℕ} (u : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} m)
    (hu : u = 𝟙 _) (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) (e : u ≫ g = g)
    (X : (planesPower B m).total) :
    cellApp (V.comp u g g e) X ≫ (Hom.functor ((V.val m n).obj ⟨g⟩)).map
      (cellApp (eqToHom (congrArg (fun u => (V.val m m).obj ⟨u⟩) hu) ≫ V.unit m) X) = 𝟙 _ := by
  subst hu
  rw [eqToHom_refl, Category.id_comp]
  exact V.unit_comp g X

omit hV in
theorem comp_unit_of_eq {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (u : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes.{w + 1} n) (hu : u = 𝟙 _) (e : f ≫ u = f)
    (X : (planesPower B m).total) :
    cellApp (V.comp f u f e) X ≫
      cellApp (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) hu) ≫ V.unit n)
        ((Hom.functor ((V.val m n).obj ⟨f⟩)).obj X) = 𝟙 _ := by
  subst hu
  rw [eqToHom_refl, Category.id_comp]
  exact V.comp_unit f X

/-- The data restricted to the parts, on families of pieces. -/
def toPieces : PiecesPseudo k Q piece A where
  val {m n} c d := FundamentalGroupoid.map (F.map c d) ⋙ V.val m n ⋙ S.conj c d
  index_val {m n c d} f :=
    (S.index_conj c d _).trans ((V.index_val (F.map c d f)).trans (F.index_map f))
  comp := compCell hV
  unit := unitCell
  comp_natural {l m n a b c f f' g g'} α β {h h'} e e' x := by
    refine Eq.trans (congrArg₂ (· ≫ ·) (cellApp_conj_map a c _ x)
      (cellApp_compCell hV f' g' h' e' x)) ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (cellApp_compCell hV f g h e x).symm
      (congrArg₂ (· ≫ ·)
        (congrArg (Hom.functor ((S.conj b c).obj ((V.val m n).obj ⟨F.map b c g⟩))).map
          (cellApp_conj_map a b _ x).symm) (cellApp_conj_map b c _ _).symm))
    exact paste_natural (S.adjunction b)
      ((FundamentalGroupoid.map (F.map b c) ⋙ V.val m n).map (X := ⟨g⟩) (Y := ⟨g'⟩) β).1.hom
      (Hom.functor (S.projHom c)) _ _ _ _
      (comp_natural_forget α β e e' _ _ ((Hom.functor (S.inclHom a)).obj x))
  assoc {l m n p a b c d} f g h fg gh t h₁ h₂ h₃ h₄ x := by
    refine Eq.trans (congrArg₂ (· ≫ ·) (cellApp_compCell hV fg h t h₃ x)
      (congrArg (Hom.functor ((S.conj c d).obj ((V.val n p).obj ⟨F.map c d h⟩))).map
        (cellApp_compCell hV f g fg h₁ x))) ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (cellApp_compCell hV f gh t h₄ x).symm
      (cellApp_compCell hV g h gh h₂ _).symm)
    exact paste_assoc (S.adjunction b) (S.adjunction c)
      (V.comp (F.map b c g) (F.map c d h) (F.map b d gh) _).1.hom (Hom.functor (S.projHom d))
      _ _ _ (V.assoc _ _ _ _ _ _ _ _ _ _ ((Hom.functor (S.inclHom a)).obj x))
  unit_comp {m n a b} g x := by
    refine Eq.trans (congrArg₂ (· ≫ ·) (cellApp_compCell hV _ g g _ x)
      (congrArg (Hom.functor ((S.conj a b).obj ((V.val m n).obj ⟨F.map a b g⟩))).map
        ((cellApp_comp _ _ x).trans (congrArg (· ≫ _) (cellApp_conj_map a a _ x))))) ?_
    exact paste_unit_left (S.adjunction a) (Hom.functor (S.projHom b)) _ _
      (unit_comp_of_eq _ (F.map_id a) (F.map a b g) _ ((Hom.functor (S.inclHom a)).obj x))
  comp_unit {m n a b} f x := by
    refine Eq.trans (congrArg₂ (· ≫ ·) (cellApp_compCell hV f _ f _ x)
      ((cellApp_comp _ _ _).trans (congrArg (· ≫ _) (cellApp_conj_map b b _ _)))) ?_
    exact paste_unit_right (S.adjunction b)
      (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) (F.map_id b)) ≫ V.unit n).1.hom _
      (comp_unit_of_eq (F.map a b f) _ (F.map_id b) _ ((Hom.functor (S.inclHom a)).obj x))

end Parts

end FactorizationHomology.Bridge

end
