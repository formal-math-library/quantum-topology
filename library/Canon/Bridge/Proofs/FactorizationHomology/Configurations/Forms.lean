/-
The cells of the generating morphisms of planes, read in the coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.CellAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Normalise
import Canon.FactorizationHomology.Coefficient

/-!
# The partitions of planes from the cells of the generators

Let the multiplication, the unit, their whiskerings and the exchange of planes be isomorphic, in
the coordinates given by the projections, to the tensor product, the unit and their whiskerings,
so that the isotopies of the generators become associator, unitors and braiding. The isomorphisms
need not be compatible with the projections; twisting the pair by the two errors of the unit laws
makes them so, and the partitions then associate, commute and absorb the empty part.

## Main definitions

* `PlanesCells`: the isomorphisms and their five equations.

## Main results

* `PlanesCells.exists_planesProduct`: partitions with the three laws.
-/

universe u v u' vE uE

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op CellAlgebra

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)}
  {E : Type uE} [Category.{vE} E] [MonoidalCategory E]

omit [MonoidalCategory E] in
/-- Two natural families that agree on the variables of the planes agree. -/
theorem PlanesLaws.eq_of_coords (hF : PlanesLaws F hP) (u : F.obj (planesObj hP 1) ⥤ E)
    [u.IsEquivalence] {l : ℕ} {X : (Fin l → E) → E} {Y : (Fin l → E) → E}
    {mX : ∀ {y y' : Fin l → E}, (y ⟶ y') → (X y ⟶ X y')}
    {mY : ∀ {y y' : Fin l → E}, (y ⟶ y') → (Y y ⟶ Y y')} {a b : ∀ y, X y ⟶ Y y}
    (ha : ∀ {y y' : Fin l → E} (g : y ⟶ y'), mX g ≫ a y' = a y ≫ mY g)
    (hb : ∀ {y y' : Fin l → E} (g : y ⟶ y'), mX g ≫ b y' = b y ≫ mY g)
    (hmY : ∀ {y y' : Fin l → E} (g : y ⟶ y') [IsIso g], IsIso (mY g))
    (h : ∀ z, a ((planesCoords u l).obj z) = b ((planesCoords u l).obj z)) (y : Fin l → E) :
    a y = b y := by
  have := hF.isEquivalence_planesCoords u l
  let e := (planesCoords u l).objObjPreimageIso y
  have := hmY e.inv
  rw [← cancel_mono (mY e.inv), ← ha e.inv, ← hb e.inv, h]

/-- The product of two of the variables. -/
abbrev evalTensor (l : ℕ) (i j : Fin l) : (Fin l → E) ⥤ E :=
  Functor.prod' (Pi.eval _ i) (Pi.eval _ j) ⋙ tensor E

/-- A member of the image of a morphism of planes, read in one plane. -/
abbrev readMember (u : F.obj (planesObj hP 1) ⥤ E) {l : ℕ} (a : planes.{u} l ⟶ planes.{u} 2)
    (j : Fin 2) : F.obj (planesObj hP l) ⥤ E :=
  planesMap F hP a ⋙ planesMap F hP (projectHom j) ⋙ u

/-- The multiplication after a morphism, in the variables. -/
def cellHom {u : F.obj (planesObj hP 1) ⥤ E}
    (M : planesMap F hP mulMap.toHom ⋙ u ≅ planesCoords u 2 ⋙ tensorPair E) {l : ℕ}
    (a : planes.{u} l ⟶ planes.{u} 2) {G₀ G₁ : (Fin l → E) ⥤ E}
    (g₀ : readMember u a 0 ≅ planesCoords u l ⋙ G₀) (g₁ : readMember u a 1 ≅ planesCoords u l ⋙ G₁)
    (z : F.obj (planesObj hP l)) :
    u.obj ((planesMap F hP (a ≫ mulMap.toHom)).obj z) ⟶
      G₀.obj ((planesCoords u l).obj z) ⊗ G₁.obj ((planesCoords u l).obj z) :=
  u.map ((planesComp a mulMap.toHom _ rfl).hom.app z) ≫ M.hom.app ((planesMap F hP a).obj z) ≫
    (g₀.hom.app z ⊗ₘ g₁.hom.app z)

set_option linter.checkUnivs false in
/-- The generators are the tensor product, the unit and their whiskerings in the coordinates, and
their isotopies the associator, the unitors and the braiding. -/
structure PlanesCells [BraidedCategory E] (hF : PlanesLaws F hP)
    (u : F.obj (planesObj hP 1) ⥤ E) where
  /-- The multiplication. -/
  mul : planesMap F hP mulMap.toHom ⋙ u ≅ planesCoords u 2 ⋙ tensorPair E
  /-- The unit. -/
  unit : planesMap F hP unitMap.toHom ⋙ u ≅ (Functor.const _).obj (𝟙_ E)
  /-- The product of the first two planes, and the third. -/
  left₀ : readMember u mulLeftMap.toHom 0 ≅ planesCoords u 3 ⋙ evalTensor 3 0 1
  /-- The third plane after the first product. -/
  left₁ : readMember u mulLeftMap.toHom 1 ≅ planesCoords u 3 ⋙ Pi.eval _ 2
  /-- The first plane before the second product. -/
  right₀ : readMember u mulRightMap.toHom 0 ≅ planesCoords u 3 ⋙ Pi.eval _ 0
  /-- The product of the last two planes. -/
  right₁ : readMember u mulRightMap.toHom 1 ≅ planesCoords u 3 ⋙ evalTensor 3 1 2
  /-- The unit before a plane. -/
  unitLeft₀ : readMember u unitLeftMap.toHom 0 ≅
    planesCoords u 1 ⋙ (Functor.const _).obj (𝟙_ E)
  /-- A plane after the unit. -/
  unitLeft₁ : readMember u unitLeftMap.toHom 1 ≅ planesCoords u 1 ⋙ Pi.eval _ 0
  /-- A plane before the unit. -/
  unitRight₀ : readMember u unitRightMap.toHom 0 ≅ planesCoords u 1 ⋙ Pi.eval _ 0
  /-- The unit after a plane. -/
  unitRight₁ : readMember u unitRightMap.toHom 1 ≅
    planesCoords u 1 ⋙ (Functor.const _).obj (𝟙_ E)
  /-- The second plane of the exchange. -/
  swap₀ : readMember u swapMap.toHom 0 ≅ planesCoords u 2 ⋙ Pi.eval _ 1
  /-- The first plane of the exchange. -/
  swap₁ : readMember u swapMap.toHom 1 ≅ planesCoords u 2 ⋙ Pi.eval _ 0
  assoc : ∀ z h,
    cellHom mul mulLeftMap.toHom left₀ left₁ z ≫
        (α_ ((planesCoords u 3).obj z 0) ((planesCoords u 3).obj z 1)
          ((planesCoords u 3).obj z 2)).hom =
      u.map ((hF.canon (mulLeftMap.toHom ≫ mulMap.toHom) (mulRightMap.toHom ≫ mulMap.toHom) h).hom.app
          z) ≫ cellHom mul mulRightMap.toHom right₀ right₁ z
  unit_left : ∀ z h,
    cellHom mul unitLeftMap.toHom unitLeft₀ unitLeft₁ z ≫
        (λ_ ((planesCoords u 1).obj z 0)).hom =
      u.map ((hF.canon (unitLeftMap.toHom ≫ mulMap.toHom) (projectHom 0) h).hom.app z)
  unit_right : ∀ z h,
    cellHom mul unitRightMap.toHom unitRight₀ unitRight₁ z ≫
        (ρ_ ((planesCoords u 1).obj z 0)).hom =
      u.map ((hF.canon (unitRightMap.toHom ≫ mulMap.toHom) (projectHom 0) h).hom.app z)
  braid : ∀ z h,
    mul.hom.app z ≫ (β_ ((planesCoords u 2).obj z 0) ((planesCoords u 2).obj z 1)).hom =
      u.map ((hF.canon mulMap.toHom (swapMap.toHom ≫ mulMap.toHom) h).hom.app z) ≫
        cellHom mul swapMap.toHom swap₀ swap₁ z

namespace PlanesProduct

variable {hF : PlanesLaws F hP} {u : F.obj (planesObj hP 1) ⥤ E} [u.IsEquivalence]
  (Q : PlanesProduct hF u) {l : ℕ}

theorem pairing_naturality (R : Finset (Fin l)) (a b : Fin l) (h : Disjoint ({a} : Finset _) {b})
    (e : {a} ∪ {b} = R) {y y' : Fin l → E} (g : y ⟶ y') :
    (hF.value u R).map g ≫ (Q.pairing R a b h e y').hom =
      (Q.pairing R a b h e y).hom ≫ (g a ⊗ₘ g b) :=
  square_tensor ((Q.split R {a} {b} h e).hom.naturality g) ((single hF u a).hom.naturality g)
    ((single hF u b).hom.naturality g)

theorem leftTriple_naturality {y y' : Fin 3 → E} (g : y ⟶ y') :
    (hF.value u Finset.univ).map g ≫ Q.leftTriple y' =
      Q.leftTriple y ≫ ((g 0 ⊗ₘ g 1) ⊗ₘ g 2) :=
  square_tensor ((Q.split _ _ _ _ _).hom.naturality g) (Q.pairing_naturality _ _ _ _ _ g)
    ((single hF u 2).hom.naturality g)

theorem rightTriple_naturality {y y' : Fin 3 → E} (g : y ⟶ y') :
    (hF.value u Finset.univ).map g ≫ Q.rightTriple y' =
      Q.rightTriple y ≫ (g 0 ⊗ₘ (g 1 ⊗ₘ g 2)) :=
  square_tensor ((Q.split _ _ _ _ _).hom.naturality g) ((single hF u 0).hom.naturality g)
    (Q.pairing_naturality _ _ _ _ _ g)

variable (hF u) in
/-- A member of a morphism, twisted by an automorphism, as the functor of its fibre. -/
def part (a : planes.{u} l ⟶ planes.{u} 2) (A : Finset (Fin l)) (j : Fin 2)
    (hA : ∀ i, i ∈ A ↔ Fam.Hom.index a i = some j) {G : (Fin l → E) ⥤ E}
    (g : readMember u a j ≅ planesCoords u l ⋙ G) (e : 𝟭 E ≅ 𝟭 E) : G ≅ hF.value u A :=
  haveI := hF.isEquivalence_planesCoords u l
  descendIso (planesCoords u l) (g.symm ≪≫
    (NatIso.ofComponents (fun z => e.app ((readMember u a j).obj z))
      (fun _ => e.hom.naturality _) : readMember u a j ≅ readMember u a j) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (planesComp a (projectHom j) _ rfl).symm u ≪≫
    hF.valueIso u (a ≫ projectHom j) A (marks_comp_projectHom (fun _ => rfl) hA))

omit [MonoidalCategory E] in
theorem part_app (a : planes.{u} l ⟶ planes.{u} 2) (A : Finset (Fin l)) (j : Fin 2)
    (hA : ∀ i, i ∈ A ↔ Fam.Hom.index a i = some j) {G : (Fin l → E) ⥤ E}
    (g : readMember u a j ≅ planesCoords u l ⋙ G) (e : 𝟭 E ≅ 𝟭 E) (z : F.obj (planesObj hP l)) :
    g.hom.app z ≫ (part hF u a A j hA g e).hom.app ((planesCoords u l).obj z) =
      e.hom.app _ ≫ u.map ((planesComp a (projectHom j) _ rfl).inv.app z) ≫
        (hF.valueIso u (a ≫ projectHom j) A (marks_comp_projectHom (fun _ => rfl) hA)).hom.app z := by
  rw [part, descendIso_app]
  refine (Iso.hom_inv_id_app_assoc g z _).trans (congrArg (_ ≫ ·) ?_)
  exact Category.id_comp _

omit [MonoidalCategory E] in
theorem part_eq (a : planes.{u} l ⟶ planes.{u} 2) (A : Finset (Fin l)) (j : Fin 2)
    (hA : ∀ i, i ∈ A ↔ Fam.Hom.index a i = some j) {G : (Fin l → E) ⥤ E}
    (g : readMember u a j ≅ planesCoords u l ⋙ G) (e : 𝟭 E ≅ 𝟭 E) (y : Fin l → E) :
    (part hF u a A j hA g e).hom.app y =
      e.hom.app (G.obj y) ≫ (part hF u a A j hA g (Iso.refl _)).hom.app y := by
  have := hF.isEquivalence_planesCoords u l
  refine congrArg (fun t => NatTrans.app t y) (ext_of_equivalence (planesCoords u l) (a :=
    (part hF u a A j hA g e).hom) (b := Functor.whiskerLeft G e.hom ≫
      (part hF u a A j hA g (Iso.refl _)).hom) fun z => ?_)
  refine (cancel_epi (g.app z).hom).1 ((part_app a A j hA g e z).trans ?_)
  refine Eq.trans ?_ ((e.hom.naturality_assoc (g.hom.app z) _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact ((part_app a A j hA g (Iso.refl _) z).trans (Category.id_comp _)).symm

end PlanesProduct

namespace PlanesCells

variable [BraidedCategory E] {hF : PlanesLaws F hP} {u : F.obj (planesObj hP 1) ⥤ E}
  [u.IsEquivalence] (S : PlanesCells hF u) (e₀ e₁ : 𝟭 E ≅ 𝟭 E) {l : ℕ}

open PlanesProduct

omit [BraidedCategory E] in
theorem marks_mulMap : Marks mulMap.toHom.{u} (Finset.univ : Finset (Fin 2)) := fun i =>
  (index_toHom mulMap i).trans ((if_pos (Finset.mem_univ i)).trans
    (congrArg some (Subsingleton.elim _ _))).symm

omit [BraidedCategory E] in
theorem marks_unitMap : Marks unitMap.toHom.{u} (∅ : Finset (Fin 0)) := fun i => i.elim0

/-- The pair of the multiplication, twisted by automorphisms of the identity. -/
def product : PlanesProduct hF u where
  pair :=
    haveI := hF.isEquivalence_planesCoords u 2
    descendIso (planesCoords u 2) ((hF.valueIso u mulMap.toHom Finset.univ marks_mulMap).symm ≪≫
      S.mul ≪≫ Functor.isoWhiskerLeft _ (NatIso.ofComponents
        (fun y => e₀.app (y 0) ⊗ᵢ e₁.app (y 1))
        (fun {y y'} g => by
          show (g 0 ⊗ₘ g 1) ≫ (e₀.hom.app _ ⊗ₘ e₁.hom.app _) =
            (e₀.hom.app _ ⊗ₘ e₁.hom.app _) ≫ (g 0 ⊗ₘ g 1)
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
          exact congrArg₂ (· ⊗ₘ ·) (e₀.hom.naturality (g 0)) (e₁.hom.naturality (g 1)))))
  unit :=
    haveI := hF.isEquivalence_planesCoords u 0
    descendIso (planesCoords u 0)
      ((hF.valueIso u unitMap.toHom ∅ marks_unitMap).symm ≪≫ S.unit)

theorem valueIso_pair (z : F.obj (planesObj hP 2)) :
    (hF.valueIso u mulMap.toHom Finset.univ marks_mulMap).hom.app z ≫
        (S.product e₀ e₁).pair.hom.app ((planesCoords u 2).obj z) =
      S.mul.hom.app z ≫ (e₀.hom.app _ ⊗ₘ e₁.hom.app _) := by
  rw [product, descendIso_app]
  exact (Iso.hom_inv_id_app_assoc _ z _).trans rfl

/-- A partition read from a morphism to two planes. -/
theorem valueIso_split (a : planes.{u} l ⟶ planes.{u} 2) (R A B : Finset (Fin l))
    (h : Disjoint A B) (e : A ∪ B = R) (ha : ∀ i, Fam.Hom.index a i = twoPart A B i)
    {G₀ G₁ : (Fin l → E) ⥤ E} (g₀ : readMember u a 0 ≅ planesCoords u l ⋙ G₀)
    (g₁ : readMember u a 1 ≅ planesCoords u l ⋙ G₁) (hc) (hA) (hB) (z : F.obj (planesObj hP l)) :
    (hF.valueIso u (a ≫ mulMap.toHom) R hc).hom.app z ≫
        ((S.product e₀ e₁).split R A B h e).hom.app ((planesCoords u l).obj z) =
      cellHom S.mul a g₀ g₁ z ≫
        ((part hF u a A 0 hA g₀ e₀).hom.app ((planesCoords u l).obj z) ⊗ₘ
          (part hF u a B 1 hB g₁ e₁).hom.app ((planesCoords u l).obj z)) := by
  have h1 := hF.subst_valueIso u (twoPart A B) ![A, B] (mem_twoPart h) Finset.univ R
    (mem_union_twoPart e) a ha mulMap.toHom marks_mulMap (a ≫ mulMap.toHom) rfl hc z
  rw [split_app]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) ((S.product e₀ e₁).pair.hom.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.valueIso_pair e₀ e₁ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  refine (tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm)
  exact congrArg₂ (· ⊗ₘ ·) (part_app a A 0 hA g₀ e₀ z).symm (part_app a B 1 hB g₁ e₁ z).symm

omit [BraidedCategory E] in
/-- A natural automorphism of one variable as an automorphism of the identity. -/
def diagonal (j : Fin l) (e : Pi.eval (fun _ => E) j ≅ Pi.eval (fun _ => E) j) :
    𝟭 E ≅ 𝟭 E :=
  NatIso.ofComponents (fun x => e.app fun _ => x) fun {x x'} f =>
    e.hom.naturality (show (fun _ => x : Fin l → E) ⟶ fun _ => x' from fun _ => f)

omit [BraidedCategory E] [MonoidalCategory E] in
theorem diagonal_app (e : Pi.eval (fun _ : Fin 1 => E) 0 ≅ Pi.eval (fun _ : Fin 1 => E) 0)
    (y : Fin 1 → E) : (diagonal 0 e).hom.app (y 0) = e.hom.app y := by
  let g : y ⟶ fun _ => y 0 := fun
    | 0 => 𝟙 (y 0)
  have h := e.hom.naturality g
  simp only [g, Pi.eval_map] at h
  exact ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)

omit [BraidedCategory E] [MonoidalCategory E] in
/-- The components of an isomorphism of variables are isomorphisms. -/
theorem isIso_component {y y' : Fin l → E} (g : y ⟶ y') [IsIso g] (j : Fin l) : IsIso (g j) :=
  ⟨(inv g) j, congrFun (IsIso.hom_inv_id g) j, congrFun (IsIso.inv_hom_id g) j⟩

omit [BraidedCategory E] in
/-- A natural automorphism of a constant is one automorphism. -/
theorem const_app [Limits.HasZeroMorphisms E] (c : (Functor.const (Fin l → E)).obj (𝟙_ E) ≅
    (Functor.const (Fin l → E)).obj (𝟙_ E)) (y : Fin l → E) :
    c.hom.app y = c.hom.app fun _ => 𝟙_ E := by
  have h := c.hom.naturality (show y ⟶ fun _ => 𝟙_ E from fun _ => 0)
  simpa using h.symm

/-- The error of the unit on the left. -/
def leftError : 𝟭 E ≅ 𝟭 E :=
  diagonal 0 (part hF u unitLeftMap.toHom {0} 1 (fun i => by
    rw [index_toHom, Subsingleton.elim i 0]; exact iff_of_true (Finset.mem_singleton_self _) rfl)
    S.unitLeft₁ (Iso.refl _) ≪≫ PlanesProduct.single hF u 0)

/-- The error of the unit on the right. -/
def rightError : 𝟭 E ≅ 𝟭 E :=
  diagonal 0 (part hF u unitRightMap.toHom {0} 0 (fun i => by
    rw [index_toHom, Subsingleton.elim i 0]; exact iff_of_true (Finset.mem_singleton_self _) rfl)
    S.unitRight₀ (Iso.refl _) ≪≫ PlanesProduct.single hF u 0)

/-- The pair that absorbs the errors of the units. -/
def adjusted : PlanesProduct hF u :=
  S.product S.rightError.symm S.leftError.symm

omit [BraidedCategory E] [MonoidalCategory E] in
/-- The identity morphism, read at one plane. -/
theorem kappa_single_aux (z : F.obj (planesObj hP l)) (j : Fin l)
    {f : Fin l → Option (Fin l)} {Rs : Fin l → Finset (Fin l)}
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j)
    (ha : ∀ i, Fam.Hom.index (𝟙 (planes.{u} l)) i = f i) (hR : Rs j = {j}) :
    (hF.kappa u hRs (𝟙 (planes.{u} l)) ha).hom.app z j ≫
        eqToHom (congrArg (fun R => (hF.value u R).obj ((planesCoords u l).obj z)) hR) ≫
          (PlanesProduct.single hF u j).hom.app ((planesCoords u l).obj z) =
      u.map ((planesMap F hP (projectHom j)).map ((F.mapId (planesObj hP l)).hom.app z)) := by
  have general : ∀ (R : Finset (Fin l)) (hR : R = {j}) (χ : planes.{u} l ⟶ planes.{u} 1)
      (_ : χ = projectHom j) (w : 𝟙 _ ≫ projectHom j = χ) (hm : Marks χ R),
      (u.map ((planesComp (𝟙 _) (projectHom j) χ w).inv.app z) ≫
          (hF.valueIso u χ R hm).hom.app z) ≫
        eqToHom (congrArg (fun R => (hF.value u R).obj ((planesCoords u l).obj z)) hR) ≫
          (PlanesProduct.single hF u j).hom.app ((planesCoords u l).obj z) =
        u.map ((planesMap F hP (projectHom j)).map ((F.mapId (planesObj hP l)).hom.app z)) := by
    rintro R rfl χ rfl w hm
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (u.map ((planesComp (𝟙 (planes.{u} l)) (projectHom j) (projectHom j) w).inv.app
        z) ≫ ·) (single_spec j z)).trans ((Category.comp_id _).trans (congrArg u.map ?_))))
    refine (cancel_epi ((planesComp (F := F) (hP := hP) (𝟙 _) (projectHom j) _ w).app z).hom).1 ?_
    exact (Iso.hom_inv_id_app _ z).trans
      (F.mapId_comp (D := planesObj hP l) (D' := planesObj hP 1) (projectHom j) z).symm
  exact general (Rs j) hR (𝟙 _ ≫ projectHom j) (Category.id_comp _) rfl
    (marks_comp_projectHom ha (hRs j))

section Mains

variable [Limits.HasZeroMorphisms E]

theorem adjusted_right : ∃ c : 𝟙_ E ≅ 𝟙_ E, ∀ y : Fin 1 → E,
    (S.adjusted.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
      (_ ◁ ((S.adjusted.empty ∅ rfl).hom.app y ≫ c.hom)) ≫ (ρ_ _).hom = 𝟙 _ := by
  let Q := S.adjusted
  let a := unitRightMap.toHom.{u}
  have ha : ∀ i, Fam.Hom.index a i = twoPart ({0} : Finset (Fin 1)) ∅ i := fun i => by
    rw [index_toHom, Subsingleton.elim i 0]; rfl
  have hA : ∀ i, i ∈ ({0} : Finset (Fin 1)) ↔ Fam.Hom.index a i = some 0 := fun i => by
    rw [ha, Subsingleton.elim i 0]; simp [twoPart]
  have hB : ∀ i, i ∈ (∅ : Finset (Fin 1)) ↔ Fam.Hom.index a i = some 1 := fun i => by
    rw [ha, Subsingleton.elim i 0]; simp [twoPart]
  have hc : Marks (a ≫ mulMap.toHom) ({0} : Finset (Fin 1)) :=
    marks_comp ha marks_mulMap (mem_union_twoPart (A := ({0} : Finset (Fin 1))) (B := ∅)
      (R := {0}) (by decide))
  let p₀ := part hF u a {0} 0 hA S.unitRight₀ S.rightError.symm
  let p₁ := part hF u a (∅ : Finset (Fin 1)) 1 hB S.unitRight₁ S.leftError.symm
  let c := ((p₁ ≪≫ Q.empty ∅ rfl).app fun _ => 𝟙_ E).symm
  refine ⟨c, fun y => ?_⟩
  have hp₀ : ∀ y, p₀.hom.app y ≫ (PlanesProduct.single hF u 0).hom.app y = 𝟙 _ := fun y => by
    have h := diagonal_app (part hF u a {0} 0 hA S.unitRight₀ (Iso.refl _) ≪≫
      PlanesProduct.single hF u 0) y
    refine ((congrArg (· ≫ _) (part_eq a {0} 0 hA S.unitRight₀ _ y)).trans
      (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) h.symm).trans ?_)
    exact S.rightError.inv_hom_id_app (y 0)
  have hp₁ : ∀ y, p₁.hom.app y ≫ (Q.empty ∅ rfl).hom.app y ≫ c.hom = 𝟙 (𝟙_ E) := fun y =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.hom)
      (const_app (p₁ ≪≫ Q.empty ∅ rfl) y)).trans ((p₁ ≪≫ Q.empty ∅ rfl).app _).hom_inv_id)
  let w := fun y : Fin 1 → E => (PlanesProduct.single hF u (0 : Fin 1)).app y
  have key : (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
      ((w y).hom ⊗ₘ ((Q.empty ∅ rfl).hom.app y ≫ c.hom)) = (w y).hom ≫ (ρ_ (y 0)).inv := by
    refine hF.eq_of_coords u (mX := fun g => (hF.value u {0}).map g)
      (mY := fun g => g 0 ⊗ₘ 𝟙 (𝟙_ E))
      (a := fun y => (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
        ((w y).hom ⊗ₘ ((Q.empty ∅ rfl).hom.app y ≫ c.hom)))
      (b := fun y => (w y).hom ≫ (ρ_ (y 0)).inv) (fun g => ?_) (fun g => ?_) (fun g _ => ?_)
      (fun z => ?_) y
    · exact square_tensor ((Q.split _ _ _ _ _).hom.naturality g)
        ((PlanesProduct.single hF u 0).hom.naturality g)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.hom)
          (((Q.empty ∅ rfl).hom.naturality g).trans (Category.comp_id _)))).trans
            (Category.comp_id _).symm)
    · exact square_comp ((PlanesProduct.single hF u 0).hom.naturality g)
        ((rightUnitor_inv_naturality (g 0)).trans (congrArg (_ ≫ ·) (tensorHom_id _ _).symm))
    · have := isIso_component g 0
      infer_instance
    · have hpi : Marks (projectHom.{u} (0 : Fin 1)) {0} := marks_projectHom 0
      refine right_law_aux ((hF.valueIso u (a ≫ mulMap.toHom) {0} hc).app z).hom
        (S.valueIso_split _ _ a {0} {0} ∅ _ _ ha S.unitRight₀ S.unitRight₁ hc hA hB z)
        ((S.unit_right z (hc.index_eq hpi)).trans ?_) (hp₀ _) (hp₁ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) (hF.valueIso_canon u (a ≫ mulMap.toHom) (projectHom 0)
        {0} hc hpi z))
      exact ((congrArg (_ ≫ ·) (single_spec 0 z)).trans (Category.comp_id _)).symm.trans
        (Category.assoc _ _ _).symm
  exact right_unit_of_single (key.trans (congrArg (· ≫ _) (Category.id_comp _).symm))

theorem adjusted_left : ∃ c : 𝟙_ E ≅ 𝟙_ E, ∀ y : Fin 1 → E,
    (S.adjusted.split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫
      (((S.adjusted.empty ∅ rfl).hom.app y ≫ c.hom) ▷ _) ≫ (λ_ _).hom = 𝟙 _ := by
  let Q := S.adjusted
  let a := unitLeftMap.toHom.{u}
  have ha : ∀ i, Fam.Hom.index a i = twoPart ∅ ({0} : Finset (Fin 1)) i := fun i => by
    rw [index_toHom, Subsingleton.elim i 0]; rfl
  have hA : ∀ i, i ∈ (∅ : Finset (Fin 1)) ↔ Fam.Hom.index a i = some 0 := fun i => by
    rw [ha, Subsingleton.elim i 0]; simp [twoPart]
  have hB : ∀ i, i ∈ ({0} : Finset (Fin 1)) ↔ Fam.Hom.index a i = some 1 := fun i => by
    rw [ha, Subsingleton.elim i 0]; simp [twoPart]
  have hc : Marks (a ≫ mulMap.toHom) ({0} : Finset (Fin 1)) :=
    marks_comp ha marks_mulMap (mem_union_twoPart (A := ∅) (B := ({0} : Finset (Fin 1)))
      (R := {0}) (by decide))
  let p₀ := part hF u a (∅ : Finset (Fin 1)) 0 hA S.unitLeft₀ S.rightError.symm
  let p₁ := part hF u a {0} 1 hB S.unitLeft₁ S.leftError.symm
  let c := ((p₀ ≪≫ Q.empty ∅ rfl).app fun _ => 𝟙_ E).symm
  refine ⟨c, fun y => ?_⟩
  have hp₁ : ∀ y, p₁.hom.app y ≫ (PlanesProduct.single hF u 0).hom.app y = 𝟙 _ := fun y => by
    have h := diagonal_app (part hF u a {0} 1 hB S.unitLeft₁ (Iso.refl _) ≪≫
      PlanesProduct.single hF u 0) y
    refine ((congrArg (· ≫ _) (part_eq a {0} 1 hB S.unitLeft₁ _ y)).trans
      (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) h.symm).trans ?_)
    exact S.leftError.inv_hom_id_app (y 0)
  have hp₀ : ∀ y, p₀.hom.app y ≫ (Q.empty ∅ rfl).hom.app y ≫ c.hom = 𝟙 (𝟙_ E) := fun y =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.hom)
      (const_app (p₀ ≪≫ Q.empty ∅ rfl) y)).trans ((p₀ ≪≫ Q.empty ∅ rfl).app _).hom_inv_id)
  let w := fun y : Fin 1 → E => (PlanesProduct.single hF u (0 : Fin 1)).app y
  have key : (Q.split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫
      (((Q.empty ∅ rfl).hom.app y ≫ c.hom) ⊗ₘ (w y).hom) = (w y).hom ≫ (λ_ (y 0)).inv := by
    refine hF.eq_of_coords u (mX := fun g => (hF.value u {0}).map g)
      (mY := fun g => 𝟙 (𝟙_ E) ⊗ₘ g 0)
      (a := fun y => (Q.split {0} ∅ {0} (by decide) (by decide)).hom.app y ≫
        (((Q.empty ∅ rfl).hom.app y ≫ c.hom) ⊗ₘ (w y).hom))
      (b := fun y => (w y).hom ≫ (λ_ (y 0)).inv) (fun g => ?_) (fun g => ?_) (fun g _ => ?_)
      (fun z => ?_) y
    · exact square_tensor ((Q.split _ _ _ _ _).hom.naturality g)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.hom)
          (((Q.empty ∅ rfl).hom.naturality g).trans (Category.comp_id _)))).trans
            (Category.comp_id _).symm)
        ((PlanesProduct.single hF u 0).hom.naturality g)
    · exact square_comp ((PlanesProduct.single hF u 0).hom.naturality g)
        ((leftUnitor_inv_naturality (g 0)).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm))
    · have := isIso_component g 0
      infer_instance
    · have hpi : Marks (projectHom.{u} (0 : Fin 1)) {0} := marks_projectHom 0
      refine left_law_aux ((hF.valueIso u (a ≫ mulMap.toHom) {0} hc).app z).hom
        (S.valueIso_split _ _ a {0} ∅ {0} _ _ ha S.unitLeft₀ S.unitLeft₁ hc hA hB z)
        ((S.unit_left z (hc.index_eq hpi)).trans ?_) (hp₁ _) (hp₀ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) (hF.valueIso_canon u (a ≫ mulMap.toHom) (projectHom 0)
        {0} hc hpi z))
      exact ((congrArg (_ ≫ ·) (single_spec 0 z)).trans (Category.comp_id _)).symm.trans
        (Category.assoc _ _ _).symm
  exact left_unit_of_single (key.trans (congrArg (· ≫ _) (Category.id_comp _).symm))

omit [Limits.HasZeroMorphisms E] in
theorem adjusted_assoc :
    ∃ φ : ∀ y : Fin 3 → E, y 0 ⊗ y 1 ≅ y 0 ⊗ y 1,
      (∀ {y z : Fin 3 → E} (g : y ⟶ z),
        (g 0 ⊗ₘ g 1) ≫ (φ z).hom = (φ y).hom ≫ (g 0 ⊗ₘ g 1)) ∧
    ∃ ψ : ∀ y : Fin 3 → E, y 1 ⊗ y 2 ≅ y 1 ⊗ y 2,
      (∀ {y z : Fin 3 → E} (g : y ⟶ z),
        (g 1 ⊗ₘ g 2) ≫ (ψ z).hom = (ψ y).hom ≫ (g 1 ⊗ₘ g 2)) ∧
    ∀ y, S.adjusted.leftTriple y ≫ ((φ y).hom ▷ y 2) ≫ (α_ (y 0) (y 1) (y 2)).hom =
      S.adjusted.rightTriple y ≫ (y 0 ◁ (ψ y).hom) := by
  let Q := S.adjusted
  let l := mulLeftMap.toHom.{u}
  let r := mulRightMap.toHom.{u}
  have hl : ∀ i, Fam.Hom.index l i = twoPart ({0, 1} : Finset (Fin 3)) {2} i := fun i => by
    rw [index_toHom]; fin_cases i <;> rfl
  have hr : ∀ i, Fam.Hom.index r i = twoPart ({0} : Finset (Fin 3)) {1, 2} i := fun i => by
    rw [index_toHom]; fin_cases i <;> rfl
  have hl₀ : ∀ i, i ∈ ({0, 1} : Finset (Fin 3)) ↔ Fam.Hom.index l i = some 0 := fun i =>
    (mem_twoPart (A := ({0, 1} : Finset (Fin 3))) (B := {2}) (by decide) 0 i).trans (by rw [hl])
  have hl₁ : ∀ i, i ∈ ({2} : Finset (Fin 3)) ↔ Fam.Hom.index l i = some 1 := fun i =>
    (mem_twoPart (A := ({0, 1} : Finset (Fin 3))) (B := {2}) (by decide) 1 i).trans (by rw [hl])
  have hr₀ : ∀ i, i ∈ ({0} : Finset (Fin 3)) ↔ Fam.Hom.index r i = some 0 := fun i =>
    (mem_twoPart (A := {0}) (B := ({1, 2} : Finset (Fin 3))) (by decide) 0 i).trans (by rw [hr])
  have hr₁ : ∀ i, i ∈ ({1, 2} : Finset (Fin 3)) ↔ Fam.Hom.index r i = some 1 := fun i =>
    (mem_twoPart (A := ({0} : Finset (Fin 3))) (B := {1, 2}) (by decide) 1 i).trans (by rw [hr])
  have hcl : Marks (l ≫ mulMap.toHom) (Finset.univ : Finset (Fin 3)) :=
    marks_comp hl marks_mulMap (mem_union_twoPart (by decide))
  have hcr : Marks (r ≫ mulMap.toHom) (Finset.univ : Finset (Fin 3)) :=
    marks_comp hr marks_mulMap (mem_union_twoPart (by decide))
  -- the errors on the pairs and on the single variables
  let φ₀ := fun y : Fin 3 → E => (part hF u l {0, 1} 0 hl₀ S.left₀ S.rightError.symm).app y ≪≫
    Q.pairing {0, 1} 0 1 (by decide) (by decide) y
  let γ := fun y : Fin 3 → E => (part hF u l {2} 1 hl₁ S.left₁ S.leftError.symm).app y ≪≫
    (PlanesProduct.single hF u 2).app y
  let δ := fun y : Fin 3 → E => (part hF u r {0} 0 hr₀ S.right₀ S.rightError.symm).app y ≪≫
    (PlanesProduct.single hF u 0).app y
  let ψ₀ := fun y : Fin 3 → E => (part hF u r {1, 2} 1 hr₁ S.right₁ S.leftError.symm).app y ≪≫
    Q.pairing {1, 2} 1 2 (by decide) (by decide) y
  have nφ : ∀ {y y' : Fin 3 → E} (g : y ⟶ y'),
      (g 0 ⊗ₘ g 1) ≫ (φ₀ y').hom = (φ₀ y).hom ≫ (g 0 ⊗ₘ g 1) := fun g =>
    square_comp ((part hF u l {0, 1} 0 hl₀ S.left₀ S.rightError.symm).hom.naturality g)
      (Q.pairing_naturality _ _ _ _ _ g)
  have nγ : ∀ {y y' : Fin 3 → E} (g : y ⟶ y'), g 2 ≫ (γ y').hom = (γ y).hom ≫ g 2 := fun g =>
    square_comp ((part hF u l {2} 1 hl₁ S.left₁ S.leftError.symm).hom.naturality g)
      ((PlanesProduct.single hF u 2).hom.naturality g)
  have nδ : ∀ {y y' : Fin 3 → E} (g : y ⟶ y'), g 0 ≫ (δ y').hom = (δ y).hom ≫ g 0 := fun g =>
    square_comp ((part hF u r {0} 0 hr₀ S.right₀ S.rightError.symm).hom.naturality g)
      ((PlanesProduct.single hF u 0).hom.naturality g)
  have nψ : ∀ {y y' : Fin 3 → E} (g : y ⟶ y'),
      (g 1 ⊗ₘ g 2) ≫ (ψ₀ y').hom = (ψ₀ y).hom ≫ (g 1 ⊗ₘ g 2) := fun g =>
    square_comp ((part hF u r {1, 2} 1 hr₁ S.right₁ S.leftError.symm).hom.naturality g)
      (Q.pairing_naturality _ _ _ _ _ g)
  have main : ∀ y, (Q.leftTriple y ≫ ((φ₀ y).inv ⊗ₘ (γ y).inv)) ≫ (α_ (y 0) (y 1) (y 2)).hom =
      Q.rightTriple y ≫ ((δ y).inv ⊗ₘ (ψ₀ y).inv) := fun y => by
    refine hF.eq_of_coords u (mX := fun g => (hF.value u Finset.univ).map g)
      (mY := fun g => g 0 ⊗ₘ (g 1 ⊗ₘ g 2))
      (a := fun y => (Q.leftTriple y ≫ ((φ₀ y).inv ⊗ₘ (γ y).inv)) ≫ (α_ (y 0) (y 1) (y 2)).hom)
      (b := fun y => Q.rightTriple y ≫ ((δ y).inv ⊗ₘ (ψ₀ y).inv))
      (fun g => ?_) (fun g => ?_) (fun g _ => ?_) (fun z => ?_) y
    · refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·)
        (Category.assoc _ _ _).symm).trans (square_comp ?_ (associator_naturality _ _ _)))
      exact square_tensor (Q.leftTriple_naturality g) (inv_square (nφ g)) (inv_square (nγ g))
    · exact square_tensor (Q.rightTriple_naturality g) (inv_square (nδ g)) (inv_square (nψ g))
    · have := isIso_component g 0
      have := isIso_component g 1
      have := isIso_component g 2
      infer_instance
    · exact triple_cell_aux (hF.valueIso u (l ≫ mulMap.toHom) _ hcl |>.app z).hom
        (p₀ := (part hF u l {0, 1} 0 hl₀ S.left₀ S.rightError.symm).app _)
        (p₁ := (part hF u l {2} 1 hl₁ S.left₁ S.leftError.symm).app _)
        (q₀ := (part hF u r {0} 0 hr₀ S.right₀ S.rightError.symm).app _)
        (q₁ := (part hF u r {1, 2} 1 hr₁ S.right₁ S.leftError.symm).app _)
        (m₀ := Q.pairing {0, 1} 0 1 (by decide) (by decide) _)
        (m₁ := (PlanesProduct.single hF u 2).app _) (n₀ := (PlanesProduct.single hF u 0).app _)
        (n₁ := Q.pairing {1, 2} 1 2 (by decide) (by decide) _)
        (S.valueIso_split S.rightError.symm S.leftError.symm l Finset.univ {0, 1} {2}
          (by decide) (by decide) hl S.left₀ S.left₁ hcl hl₀ hl₁ z)
        (S.valueIso_split S.rightError.symm S.leftError.symm r Finset.univ {0} {1, 2}
          (by decide) (by decide) hr S.right₀ S.right₁ hcr hr₀ hr₁ z)
        (hF.valueIso_canon u (l ≫ mulMap.toHom) (r ≫ mulMap.toHom) _ hcl hcr z)
        (S.assoc z (hcl.index_eq hcr))
  refine ⟨fun y => (φ₀ y).symm ≪≫ whiskerRightIso (δ y) (y 1), fun g => ?_,
    fun y => (ψ₀ y).symm ≪≫ whiskerLeftIso (y 1) (γ y), fun g => ?_, fun y => ?_⟩
  · exact square_comp (inv_square (nφ g)) (whiskerRight_square (nδ g) (g 1))
  · exact square_comp (inv_square (nψ g)) (whiskerLeft_square (nγ g) (g 1))
  · exact triple_aux (main y) (γ y).inv_hom_id (δ y).inv_hom_id

omit [Limits.HasZeroMorphisms E] in
theorem pairing_valueIso (z : F.obj (planesObj hP 2)) :
    (hF.valueIso u mulMap.toHom Finset.univ marks_mulMap).hom.app z ≫
        (S.adjusted.pairing Finset.univ 0 1 (by decide) (by decide)
          ((planesCoords u 2).obj z)).hom =
      S.mul.hom.app z ≫ (S.rightError.inv.app _ ⊗ₘ S.leftError.inv.app _) := by
  let y := (planesCoords u 2).obj z
  let f : Fin 2 → Option (Fin 2) := twoPart {0} {1}
  let Rs : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hRs : ∀ j i, i ∈ Rs j ↔ f i = some j := mem_twoPart (by decide)
  have ha : ∀ i, Fam.Hom.index (𝟙 (planes.{u} 2)) i = f i := fun i => by fin_cases i <;> rfl
  have hu : ∀ i, i ∈ (Finset.univ : Finset (Fin 2)) ↔
      ∃ j ∈ (Finset.univ : Finset (Fin 2)), f i = some j := mem_union_twoPart (by decide)
  have h1 := hF.subst_valueIso u f Rs hRs Finset.univ Finset.univ hu (𝟙 _) ha
    mulMap.toHom marks_mulMap mulMap.toHom (Category.id_comp _) marks_mulMap z
  have h2 : ((hF.subst u f Rs hRs Finset.univ Finset.univ hu).hom.app y ≫
      S.adjusted.pair.hom.app _) ≫ ((PlanesProduct.single hF u 0).hom.app y ⊗ₘ
        (PlanesProduct.single hF u 1).hom.app y) =
      (S.adjusted.pairing Finset.univ 0 1 (by decide) (by decide) y).hom := rfl
  rw [← h2]
  exact braid_pair_aux h1 (S.adjusted.pair.hom.naturality _) (S.valueIso_pair _ _ _)
    ((congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
      (kappa_single_aux (hF := hF) (u := u) z 0 hRs ha rfl))
    ((congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
      (kappa_single_aux (hF := hF) (u := u) z 1 hRs ha rfl))
    (S.mul.hom.naturality ((F.mapId (planesObj hP 2)).hom.app z))
    ((u.map_comp _ _).symm.trans ((congrArg u.map (F.mapId_comp (D := planesObj hP 2)
      (D' := planesObj hP 1) mulMap.toHom z)).trans (u.map_id _)))
    (S.rightError.inv.naturality _) (S.leftError.inv.naturality _)

omit [Limits.HasZeroMorphisms E] in
theorem adjusted_braid :
    ∃ s : ∀ z : Fin 2 → E, z 1 ≅ z 1,
      (∀ {y z : Fin 2 → E} (g : y ⟶ z), g 1 ≫ (s z).hom = (s y).hom ≫ g 1) ∧
    ∃ t : ∀ z : Fin 2 → E, z 0 ≅ z 0,
      (∀ {y z : Fin 2 → E} (g : y ⟶ z), g 0 ≫ (t z).hom = (t y).hom ≫ g 0) ∧
    ∀ z, (S.adjusted.pairing Finset.univ 0 1 (by decide) (by decide) z).hom ≫
        (β_ (z 0) (z 1)).hom ≫ ((s z).hom ⊗ₘ (t z).hom) =
      (S.adjusted.pairing Finset.univ 1 0 (by decide) (by decide) z).hom := by
  let Q := S.adjusted
  let a := swapMap.toHom.{u}
  have ha : ∀ i, Fam.Hom.index a i = twoPart ({1} : Finset (Fin 2)) {0} i := fun i => by
    rw [index_toHom]; fin_cases i <;> rfl
  have ha₀ : ∀ i, i ∈ ({1} : Finset (Fin 2)) ↔ Fam.Hom.index a i = some 0 := fun i =>
    (mem_twoPart (A := {1}) (B := ({0} : Finset (Fin 2))) (by decide) 0 i).trans (by rw [ha])
  have ha₁ : ∀ i, i ∈ ({0} : Finset (Fin 2)) ↔ Fam.Hom.index a i = some 1 := fun i =>
    (mem_twoPart (A := ({1} : Finset (Fin 2))) (B := {0}) (by decide) 1 i).trans (by rw [ha])
  have hc : Marks (a ≫ mulMap.toHom) (Finset.univ : Finset (Fin 2)) :=
    marks_comp ha marks_mulMap (mem_union_twoPart (by decide))
  let s₀ := fun y : Fin 2 → E => (part hF u a {1} 0 ha₀ S.swap₀ S.rightError.symm).app y ≪≫
    (PlanesProduct.single hF u 1).app y
  let t₀ := fun y : Fin 2 → E => (part hF u a {0} 1 ha₁ S.swap₁ S.leftError.symm).app y ≪≫
    (PlanesProduct.single hF u 0).app y
  have ns : ∀ {y y' : Fin 2 → E} (g : y ⟶ y'), g 1 ≫ (s₀ y').hom = (s₀ y).hom ≫ g 1 := fun g =>
    square_comp ((part hF u a {1} 0 ha₀ S.swap₀ S.rightError.symm).hom.naturality g)
      ((PlanesProduct.single hF u 1).hom.naturality g)
  have nt : ∀ {y y' : Fin 2 → E} (g : y ⟶ y'), g 0 ≫ (t₀ y').hom = (t₀ y).hom ≫ g 0 := fun g =>
    square_comp ((part hF u a {0} 1 ha₁ S.swap₁ S.leftError.symm).hom.naturality g)
      ((PlanesProduct.single hF u 0).hom.naturality g)
  have main : ∀ y, (Q.pairing Finset.univ 0 1 (by decide) (by decide) y).hom ≫
      (S.rightError.hom.app (y 0) ⊗ₘ S.leftError.hom.app (y 1)) ≫ (β_ (y 0) (y 1)).hom =
        (Q.pairing Finset.univ 1 0 (by decide) (by decide) y).hom ≫
          ((s₀ y).inv ⊗ₘ (t₀ y).inv) := fun y => by
    refine hF.eq_of_coords u (mX := fun g => (hF.value u Finset.univ).map g)
      (mY := fun g => g 1 ⊗ₘ g 0)
      (a := fun y => (Q.pairing Finset.univ 0 1 (by decide) (by decide) y).hom ≫
        (S.rightError.hom.app (y 0) ⊗ₘ S.leftError.hom.app (y 1)) ≫ (β_ (y 0) (y 1)).hom)
      (b := fun y => (Q.pairing Finset.univ 1 0 (by decide) (by decide) y).hom ≫
          ((s₀ y).inv ⊗ₘ (t₀ y).inv))
      (fun g => ?_) (fun g => ?_) (fun g _ => ?_) (fun z => ?_) y
    · refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (((square_comp (square_tensor
        (Q.pairing_naturality _ _ _ _ _ g) (S.rightError.hom.naturality _)
        (S.leftError.hom.naturality _)) (BraidedCategory.braiding_naturality _ _))).trans ?_)
      exact congrArg (· ≫ _) (Category.assoc _ _ _)
    · exact square_tensor (Q.pairing_naturality _ _ _ _ _ g) (inv_square (ns g))
        (inv_square (nt g))
    · have := isIso_component g 0
      have := isIso_component g 1
      infer_instance
    · exact swap_cell_aux (hF.valueIso u mulMap.toHom _ marks_mulMap |>.app z).hom
        (q₀ := (part hF u a {1} 0 ha₀ S.swap₀ S.rightError.symm).app _)
        (q₁ := (part hF u a {0} 1 ha₁ S.swap₁ S.leftError.symm).app _)
        (n₀ := (PlanesProduct.single hF u 1).app _) (n₁ := (PlanesProduct.single hF u 0).app _)
        (S.pairing_valueIso z)
        (S.valueIso_split S.rightError.symm S.leftError.symm a Finset.univ {1} {0}
          (by decide) (by decide) ha S.swap₀ S.swap₁ hc ha₀ ha₁ z)
        (hF.valueIso_canon u mulMap.toHom (a ≫ mulMap.toHom) _ marks_mulMap hc z)
        (S.braid z (marks_mulMap.index_eq hc))
        (S.rightError.inv_hom_id_app _) (S.leftError.inv_hom_id_app _)
  refine ⟨fun z => S.leftError.app (z 1) ≪≫ s₀ z, fun g => ?_,
    fun z => S.rightError.app (z 0) ≪≫ t₀ z, fun g => ?_, fun z => ?_⟩
  · exact square_comp (S.leftError.hom.naturality _) (ns g)
  · exact square_comp (S.rightError.hom.naturality _) (nt g)
  · exact braid_aux (main z) (s₀ z).inv_hom_id (t₀ z).inv_hom_id

include S in
/-- **The cells of the generators make the partitions those of the tensor product.** -/
theorem exists_planesProduct :
    ∃ Q : PlanesProduct hF u,
      (∀ y : Fin 3 → E,
        (Q.split Finset.univ {0, 1} {2} (by decide) (by decide)).hom.app y ≫
            ((Q.split {0, 1} {0} {1} (by decide) (by decide)).hom.app y ▷ _) ≫ (α_ _ _ _).hom =
          (Q.split Finset.univ {0} {1, 2} (by decide) (by decide)).hom.app y ≫
            (_ ◁ (Q.split {1, 2} {1} {2} (by decide) (by decide)).hom.app y)) ∧
      (∀ y : Fin 2 → E,
        (Q.split Finset.univ {0} {1} (by decide) (by decide)).hom.app y ≫ (β_ _ _).hom =
          (Q.split Finset.univ {1} {0} (by decide) (by decide)).hom.app y) ∧
      ∀ y : Fin 1 → E,
        (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫
          (_ ◁ (Q.empty ∅ rfl).hom.app y) ≫ (ρ_ _).hom = 𝟙 _ := by
  obtain ⟨φ, hφ, ψ, hψ, hA⟩ := S.adjusted_assoc
  obtain ⟨s, hs, t, ht, hB⟩ := S.adjusted_braid
  exact S.adjusted.exists_normalised S.adjusted_right S.adjusted_left φ hφ ψ hψ hA s hs t ht hB

end Mains

end PlanesCells

end FactorizationHomology.Bridge
