/-
The functor read from data restricted along a functor of families.
-/
import Canon.Lemmas.PrOperad.CellMap.Comap
import Canon.Bridge.Proofs.FactorizationHomology.Reading.DiskFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells

/-!
# Reading restricted data

When a map of parts of operadic nerves sends the triangle of two morphisms and a path to that of
their images under a functor of the families, the functor read from the restricted data is the
restriction of the functor read from the data.

## Main results

* `DiskFunctor.ext_heq`: functors on disks with the same values are equal.
* `FactorizationHomology.Bridge.readFunctor_comap`.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u vC uC

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

/-- Functors on disks with the same categories, functors, transformations and comparisons are
equal. -/
theorem ext_heq {F G : DiskFunctor.{v, u} hC P} (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ X Y, F.map X Y ≍ G.map X Y)
    (hid : ∀ X, F.mapId X ≍ G.mapId X)
    (hcomp : ∀ {X Y Z : {X : C // P X}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : X.1 ⟶ Z.1)
      (w : f ≫ g = h), F.mapComp f g h w ≍ G.mapComp f g h w) : F = G := by
  obtain ⟨obj, map, mapId, mapComp, _, _, _, _, _⟩ := F
  obtain ⟨obj', map', mapId', mapComp', _, _, _, _, _⟩ := G
  obtain rfl : obj = obj' := funext hobj
  obtain rfl : map = map' := funext fun X => funext fun Y => eq_of_heq (hmap X Y)
  obtain rfl : mapId = mapId' := funext fun X => eq_of_heq (hid X)
  obtain rfl : @mapComp = @mapComp' := by
    funext X Y Z f g h w
    exact eq_of_heq (hcomp f g h w)
  rfl

end DiskFunctor

open PrTensor PrTensor.PrOp.Fam

section Heq

variable {k : Type w} [CommRing k]

theorem heq_of_tri_eq {T T' : Tri k} (h : T = T') :
    T.pt₀ = T'.pt₀ ∧ T.pt₁ = T'.pt₁ ∧ T.pt₂ = T'.pt₂ ∧ T.hom₀₁ ≍ T'.hom₀₁ ∧
      T.hom₁₂ ≍ T'.hom₁₂ ∧ T.hom₀₂ ≍ T'.hom₀₂ ∧ T.cell ≍ T'.cell := by
  subst h
  exact ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem functor_heq {X X' Y Y' : PrOp.Fam.{w} k} (eX : X = X') (eY : Y = Y') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : f ≍ f') : Hom.functor f ≍ Hom.functor f' := by
  subst eX eY
  rw [eq_of_heq hf]

theorem functorMap_heq {X X' Y Y' : PrOp.Fam.{w} k} (eX : X = X') (eY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : f ≍ f') (hg : g ≍ g') {a : f ⟶ g} {a' : f' ⟶ g'} (ha : a ≍ a') :
    a.1.hom ≍ a'.1.hom := by
  subst eX eY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq ha]

theorem compIso_heq {X X' Y Y' Z Z' : PrOp.Fam.{w} k} (eX : X = X') (eY : Y = Y') (eZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} {h : X ⟶ Z} {h' : X' ⟶ Z'}
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') {a : h ⟶ f ≫ g} {a' : h' ⟶ f' ≫ g'}
    (ha : a ≍ a') : a.1 ≍ a'.1 := by
  subst eX eY eZ
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  rw [eq_of_heq ha]

theorem comp_eqToHom_heq_of {X X' Y Y' : PrOp.Fam.{w} k} (eX : X = X') (eY : Y = Y')
    {f g g₀ : X ⟶ Y} {f' g' g₀' : X' ⟶ Y'} (hf : f ≍ f') (hg₀ : g₀ ≍ g₀') {a : f ⟶ g₀}
    {a' : f' ⟶ g₀'} (ha : a ≍ a') (hg : g ≍ g') (e : g₀ = g) (e' : g₀' = g') :
    a ≫ eqToHom e ≍ a' ≫ eqToHom e' := by
  subst eX eY e e'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg₀
  rw [eq_of_heq ha]

theorem comp_heq_of {X X' Y Y' Z Z' : PrOp.Fam.{w} k} (eX : X = X') (eY : Y = Y') (eZ : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ g ≍ f' ≫ g' := by
  subst eX eY eZ
  rw [eq_of_heq hf, eq_of_heq hg]

theorem functorFunctor_heq {I : Type*} [Category I] {A A' B B' : Cat.{w, w + 1}} (eA : A = A')
    (eB : B = B') {F : I ⥤ (A ⥤ B)} {F' : I ⥤ (A' ⥤ B')} (hobj : ∀ i, F.obj i ≍ F'.obj i)
    (hmap : ∀ {i j : I} (f : i ⟶ j), F.map f ≍ F'.map f) : F ≍ F' := by
  subst eA eB
  exact heq_of_eq (CategoryTheory.Functor.hext (fun i => eq_of_heq (hobj i)) fun i j f => hmap f)

theorem eqToIso_heq {A A' B B' : Cat.{w, w + 1}} (eA : A = A') (eB : B = B') {F G : A ⥤ B}
    {F' G' : A' ⥤ B'} (hF : F ≍ F') (hG : G ≍ G') (h : F = G) (h' : F' = G') :
    eqToIso h ≍ eqToIso h' := by
  subst eA eB h h'
  rw [eq_of_heq hF]

theorem id_heq {A A' : Cat.{w, w + 1}} (e : A = A') : (𝟭 A : A ⥤ A) ≍ (𝟭 A' : A' ⥤ A') := by
  subst e
  rfl

end Heq

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'}
  {C₂ : Type (w + 2)} [Category.{w + 1} C₂] [∀ X Y : C₂, TopologicalSpace (X ⟶ Y)]
  {U₂ : C₂ ⥤ Type (w + 1)}
  {hC₂ : ∀ X Y Z : C₂, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C₂' : Type (w + 2)} [Category.{w + 1} C₂'] [∀ X Y : C₂', TopologicalSpace (X ⟶ Y)]
  {P₂ : NervePart U₂ hC₂ C₂'}
  {k : Type w} [CommRing k] (D : CellMap k (P₂.sub : SSet.{w + 2}))
  (f : (P.sub : SSet.{w + 2}) ⟶ (P₂.sub : SSet.{w + 2})) (Φ : C' ⥤ C₂')
  (hΦ : ∀ X Y : C', Continuous fun a : X ⟶ Y => Φ.map a)
  (hP : ∀ X, P.mem X → P₂.mem (Φ.obj X))
  (hf : ∀ {X Y Z : {X : C' // P.mem X}} (a : X.1 ⟶ Y.1) (b : Y.1 ⟶ Z.1) {c : X.1 ⟶ Z.1}
    (γ : Path c (a ≫ b)),
    f.app (op ⦋2⦌) (partTriangle a b γ).simplex =
      (partTriangle (X := DiskFunctor.comapObj Φ hP X) (Y := DiskFunctor.comapObj Φ hP Y)
        (Z := DiskFunctor.comapObj Φ hP Z) (Φ.map a) (Φ.map b)
        ((γ.map (hΦ X.1 Z.1)).cast rfl (Φ.map_comp a b).symm)).simplex)

include hf in
/-- The triangle of restricted data is the triangle of the images. -/
theorem tri_comap_partTriangle {X Y Z : {X : C' // P.mem X}} (a : X.1 ⟶ Y.1) (b : Y.1 ⟶ Z.1)
    {c : X.1 ⟶ Z.1} (γ : Path c (a ≫ b))
    {a' : (DiskFunctor.comapObj Φ hP X).1 ⟶ (DiskFunctor.comapObj Φ hP Y).1}
    {b' : (DiskFunctor.comapObj Φ hP Y).1 ⟶ (DiskFunctor.comapObj Φ hP Z).1}
    {c' : (DiskFunctor.comapObj Φ hP X).1 ⟶ (DiskFunctor.comapObj Φ hP Z).1}
    (γ' : Path c' (a' ≫ b')) (ha : a' = Φ.map a) (hb : b' = Φ.map b)
    (hγ : ∀ t, γ' t = Φ.map (γ t)) :
    (D.comap f).tri (partTriangle a b γ) = D.tri (partTriangle a' b' γ') := by
  subst ha hb
  refine (CellMap.tri_comap D f _).trans (D.tri_congr ((hf a b γ).trans (Subtype.ext ?_)))
  exact OperadicNerve.triangle_congr rfl rfl fun t => congrArg P₂.toFam.map (hγ t).symm

include hf in
/-- **Reading restricted data**: it is the restriction of the reading. -/
theorem readFunctor_comap :
    readFunctor (D.comap f) = (readFunctor D).comap Φ hΦ hP := by
  have hO : ∀ X : {X : C' // P.mem X},
      readObj (D.comap f) X = readObj D (DiskFunctor.comapObj Φ hP X) := fun X =>
    (heq_of_tri_eq (tri_comap_partTriangle D f Φ hΦ hP hf (𝟙 X.1) (𝟙 X.1)
      ((Path.refl (𝟙 X.1)).cast rfl (Category.comp_id _))
      ((Path.refl (Φ.map (𝟙 X.1))).cast rfl
        ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (Category.comp_id _))))
      rfl rfl fun _ => rfl)).1
  have hH : ∀ {X Y : {X : C' // P.mem X}} (a : X.1 ⟶ Y.1), readHom (D.comap f) a ≍
      readHom D (X := DiskFunctor.comapObj Φ hP X) (Y := DiskFunctor.comapObj Φ hP Y)
        (Φ.map a) := fun {X Y} a =>
    (heq_of_tri_eq (tri_comap_partTriangle D f Φ hΦ hP hf a (𝟙 Y.1)
      ((Path.refl a).cast rfl (Category.comp_id a))
      ((Path.refl (Φ.map a)).cast rfl
        ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (Category.comp_id a))))
      rfl rfl fun _ => rfl)).2.2.2.1
  have hC' : ∀ X : {X : C' // P.mem X}, (readFunctor (D.comap f)).obj X =
      ((readFunctor D).comap (hC := P.continuous_comp) Φ hΦ hP).obj X := fun X =>
    congrArg (fun A : PrOp.Fam.{w} k => Cat.of A.total) (hO X)
  refine DiskFunctor.ext_heq hC' (fun X Y => ?_) (fun X => ?_) fun {X Y Z} a b c w => ?_
  · refine functorFunctor_heq (hC' X) (hC' Y) (fun a => functor_heq (hO X) (hO Y) (hH a.as))
      fun {a a'} c => ?_
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    have h := heq_of_tri_eq (tri_comap_partTriangle D f Φ hΦ hP hf (𝟙 X.1) a'.as
      (γ.cast rfl (Category.id_comp a'.as))
      ((γ.map (hΦ X.1 Y.1)).cast rfl (Category.id_comp (Φ.map a'.as)))
      (Φ.map_id X.1).symm rfl fun _ => rfl)
    exact functorMap_heq (hO X) (hO Y) (hH a.as) (hH a'.as)
      (comp_eqToHom_heq_of (hO X) (hO Y) (hH a.as)
        (comp_heq_of (hO X) (hO X) (hO Y) h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.2
        (hH a'.as) _ _)
  · exact HEq.trans (eqToIso_heq (hC' X) (hC' X) (functor_heq (hO X) (hO X) (hH (𝟙 X.1)))
      (id_heq (hC' X)) (functor_readHom_id (D.comap f) X)
      ((congrArg (fun a => Hom.functor (readHom D (X := DiskFunctor.comapObj Φ hP X)
        (Y := DiskFunctor.comapObj Φ hP X) a)) (Φ.map_id X.1)).trans
          (functor_readHom_id D (DiskFunctor.comapObj Φ hP X))))
      (heq_of_eq (eqToIso_trans _ _).symm)
  · have h := heq_of_tri_eq (tri_comap_partTriangle D f Φ hΦ hP hf a b
      ((Path.refl c).cast rfl w)
      ((Path.refl (Φ.map c)).cast rfl ((Φ.map_comp a b).symm.trans (congrArg Φ.map w)))
      rfl rfl fun _ => rfl)
    exact compIso_heq (hO X) (hO Y) (hO Z) (hH a) (hH b) (hH c) h.2.2.2.2.2.2

end FactorizationHomology.Bridge

end
