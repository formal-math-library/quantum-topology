import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Setting
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.NerveValued
import Canon.Lemmas.InfinityCat.NerveLift
import Mathlib.CategoryTheory.Groupoid

/-!
# Coherent theories with values in a groupoid, read on the classifying diagonal

A homotopy coherent map from a `Γ`-object `A` of `n`-uple simplicial spaces into the target that is
constant at the nerves of a `Γ`-groupoid `P` gives, for every `m`, a map from the classifying
diagonal of `A⟨m⟩` to the nerve of `P⟨m⟩`.  At a vertex it is the value at that object.  At an
edge it is the value of the family at the edge in its level, carried to the objects at the two
ends by the morphisms of the family along the two vertices.  A parameter object is allowed
throughout, so that homotopies of theories are read in the same way.

## Main definitions

* `CobordismGeneral.diagonalNerve`: the map of the diagonal given by a coherent family.
* `CobordismGeneral.theoryNerve`: the same for a theory.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat (edgeOf edgeOfCompStruct edgeOf_self)

noncomputable section

namespace CobordismGeneral

open HigherCat NerveFamily

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {P : SegalGamma ⥤ Cat.{0, 0}}

/-- The functor to categories constant in the multi-index. -/
abbrev levelCat (n : ℕ) (P : SegalGamma ⥤ Cat.{0, 0}) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0} :=
  CategoryTheory.Prod.fst SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ P

/-- The diagram of a source inside its product with the cells at the objects, single points. -/
def withCell (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    Functor.uncurry.obj A ⟶ Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) where
  app d := lift (𝟙 _) (SSet.const (ULift.up (Quot.mk _ (toZero d.2.unop))))
  naturality d d' g := by
    ext q x
    refine Prod.ext rfl ?_
    exact congrArg (fun f => ULift.up (Quot.mk _ f)) (funext fun _ => Subsingleton.elim _ _)

/-- The constant target at the nerves, read as the nerves of the constant categories. -/
def toLevelNerve (P : SegalGamma ⥤ Cat.{0, 0}) :
    Functor.uncurry.obj (constTarget n (P ⋙ nerveFunctor)) ⟶ levelCat n P ⋙ nerveFunctor where
  app d := 𝟙 _
  naturality d d' g := by
    ext q x
    rfl

/-- The coherent family into nerves given by a theory with values in a constant target. -/
def theoryFamily (Z : (symmMonoidalFun A (constTarget n (P ⋙ nerveFunctor))).Obj) :
    CoherentFamily (Functor.uncurry.obj A) (levelCat n P ⋙ nerveFunctor) Δ[0] :=
  (Z.1.precomp (withCell A)).postcomp (toLevelNerve P)

/-- The family of a theory is coherent. -/
theorem theoryFamily_isCoherent (Z : (symmMonoidalFun A (constTarget n (P ⋙ nerveFunctor))).Obj) :
    (theoryFamily Z).IsCoherent :=
  (Z.2.precomp _).postcomp _

variable {K : SSet.{0}} {φ : CoherentFamily (Functor.uncurry.obj A) (levelCat n P ⋙ nerveFunctor) K}
  (hφ : φ.IsCoherent) {m : SegalGamma}

/-- The map of a family at a level. -/
def familyLevel (φ : CoherentFamily (Functor.uncurry.obj A) (levelCat n P ⋙ nerveFunctor) K)
    (m : SegalGamma) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (A.obj m).obj L ⊗ K ⟶ nerve (P.obj m) :=
  componentMap φ (m, L)

include hφ

/-- The morphism of a family along an arrow of multi-indices. -/
def levelCross {L L' : (Fin n → SimplexCategory)ᵒᵖ} (u : L ⟶ L') {x : ((A.obj m).obj L) _⦋0⦌}
    {y : ((A.obj m).obj L') _⦋0⦌} (h : ((A.obj m).map u).app _ x = y) (κ : K _⦋0⦌) :
    valueObj (familyLevel φ m L) (x, κ) ⟶ valueObj (familyLevel φ m L') (y, κ) :=
  eqToHom (by
      show _ = (P.map (𝟙 m)).toFunctor.obj _
      rw [P.map_id]
      rfl) ≫
    transport hφ (show ((m, L) : SegalGamma × _) ⟶ (m, L') from ⟨𝟙 m, u⟩) (by
      show ((A.map (𝟙 m)).app L ≫ (A.obj m).map u).app _ x = y
      rw [A.map_id]
      exact h) κ

/-- The morphisms along arrows of multi-indices compose. -/
theorem levelCross_comp {L L' L'' : (Fin n → SimplexCategory)ᵒᵖ} (u : L ⟶ L') (u' : L' ⟶ L'')
    {x : ((A.obj m).obj L) _⦋0⦌} {y : ((A.obj m).obj L') _⦋0⦌}
    {z : ((A.obj m).obj L'') _⦋0⦌} (hy : ((A.obj m).map u).app _ x = y)
    (hz : ((A.obj m).map u').app _ y = z) (hxz : ((A.obj m).map (u ≫ u')).app _ x = z)
    (κ : K _⦋0⦌) :
    levelCross hφ u hy κ ≫ levelCross hφ u' hz κ = levelCross hφ (u ≫ u') hxz κ := by
  let g : ((m, L) : SegalGamma × _) ⟶ (m, L') := ⟨𝟙 m, u⟩
  let g' : ((m, L') : SegalGamma × _) ⟶ (m, L'') := ⟨𝟙 m, u'⟩
  let gg : ((m, L) : SegalGamma × _) ⟶ (m, L'') := ⟨𝟙 m, u ≫ u'⟩
  have hg : g ≫ g' = gg := CategoryTheory.Prod.hom_ext (Category.comp_id _) rfl
  have hA : ∀ {M M' : (Fin n → SimplexCategory)ᵒᵖ} (w : M ⟶ M') {a b},
      ((A.obj m).map w).app (op ⦋0⦌) a = b →
      ((Functor.uncurry.obj A).map (show ((m, M) : SegalGamma × _) ⟶ (m, M') from ⟨𝟙 m, w⟩)).app
        (op ⦋0⦌) a = b := fun w a b h => by
    show ((A.map (𝟙 m)).app _ ≫ (A.obj m).map w).app (op ⦋0⦌) a = b
    rw [A.map_id]
    exact h
  have hc : ∀ (k : ((m, L) : SegalGamma × _) ⟶ (m, L''))
      (h : ((Functor.uncurry.obj A).map k).app _ x = z), k = gg →
      HEq (transport hφ k h κ) (transport hφ gg (hA _ hxz) κ) := fun k h hk => by
    subst hk
    rfl
  have hz' : ((Functor.uncurry.obj A).map (g ≫ g')).app _ x = z := by
    rw [hg]
    exact hA _ hxz
  have h := transport_comp hφ g g' (hA _ hy) (hA _ hz) hz' κ
  have hP : ∀ {a b : P.obj m} (f : a ⟶ b), HEq ((P.map (𝟙 m)).toFunctor.map f) f := fun f =>
    NerveFamily.map_id_heq (A := P) f
  refine eq_of_heq (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)
  refine HEq.trans (heq_comp ?_ ?_ rfl
    ((eqToHom_comp_heq _ _).trans (hP _).symm) (eqToHom_comp_heq _ _)) ?_
  · show _ = (P.map (𝟙 m)).toFunctor.obj ((P.map (𝟙 m)).toFunctor.obj _)
    rw [P.map_id]
    rfl
  · show _ = (P.map (𝟙 m)).toFunctor.obj _
    rw [P.map_id]
    rfl
  exact (heq_of_eq h).trans ((eqToHom_comp_heq _ _).trans (hc _ hz' hg))

/-- The morphisms along an arrow of multi-indices are natural in edges. -/
theorem levelCross_natural {L L' : (Fin n → SimplexCategory)ᵒᵖ} (u : L ⟶ L')
    {x x' : ((A.obj m).obj L) _⦋0⦌} {y y' : ((A.obj m).obj L') _⦋0⦌} (e : Edge x x')
    (e' : Edge y y') (he : ((A.obj m).map u).app _ e.edge = e'.edge)
    (hy : ((A.obj m).map u).app _ x = y) (hy' : ((A.obj m).map u).app _ x' = y') {κ κ' : K _⦋0⦌}
    (k : Edge κ κ') :
    valueHom (familyLevel φ m L) (prodEdge e k) ≫ levelCross hφ u hy' κ' =
      levelCross hφ u hy κ ≫ valueHom (familyLevel φ m L') (prodEdge e' k) := by
  let g : ((m, L) : SegalGamma × _) ⟶ (m, L') := ⟨𝟙 m, u⟩
  have hA : ∀ {q : SimplexCategoryᵒᵖ} {a : ((A.obj m).obj L).obj q} {b},
      ((A.obj m).map u).app q a = b → ((Functor.uncurry.obj A).map g).app q a = b :=
    fun {q a b} h => by
    show ((A.map (𝟙 m)).app _ ≫ (A.obj m).map u).app q a = b
    rw [A.map_id]
    exact h
  have h := transport_natural hφ g e e' (hA he) (hA hy) (hA hy') k
  have hP : ∀ {a b : P.obj m} (f : a ⟶ b), HEq ((P.map (𝟙 m)).toFunctor.map f) f := fun f =>
    NerveFamily.map_id_heq (A := P) f
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (Category.assoc _ _ _)).trans
    (eqToHom_comp_heq _ _)).symm)
  refine HEq.trans (heq_comp ?_ ?_ rfl (hP _).symm (eqToHom_comp_heq _ _)) (heq_of_eq h)
  all_goals
    show _ = (P.map (𝟙 m)).toFunctor.obj _
    rw [P.map_id]
    rfl

variable [hP : ∀ m, IsGroupoid (P.obj m)]

/-- The morphism at an edge of a level, carried to the objects along two vertices. -/
def conjHom {L : (Fin n → SimplexCategory)ᵒᵖ} (v v' : L ⟶ op (zeroIndex n))
    {x x' : ((A.obj m).obj L) _⦋0⦌} (e : Edge x x')
    {y y' : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌} (hy : ((A.obj m).map v).app _ x = y)
    (hy' : ((A.obj m).map v').app _ x' = y') {κ κ' : K _⦋0⦌} (k : Edge κ κ') :
    valueObj (familyLevel φ m (op (zeroIndex n))) (y, κ) ⟶
      valueObj (familyLevel φ m (op (zeroIndex n))) (y', κ') :=
  inv (levelCross hφ v hy κ) ≫ valueHom (familyLevel φ m L) (prodEdge e k) ≫
    levelCross hφ v' hy' κ'

/-- The carried morphism may be computed after an arrow of multi-indices. -/
theorem conjHom_push {L L' : (Fin n → SimplexCategory)ᵒᵖ} (u : L ⟶ L')
    (w w' : L' ⟶ op (zeroIndex n)) {v v' : L ⟶ op (zeroIndex n)} (hv : u ≫ w = v)
    (hv' : u ≫ w' = v') {x x' : ((A.obj m).obj L) _⦋0⦌} (e : Edge x x')
    {z z' : ((A.obj m).obj L') _⦋0⦌} (e' : Edge z z')
    (he : ((A.obj m).map u).app _ e.edge = e'.edge) (hz : ((A.obj m).map u).app _ x = z)
    (hz' : ((A.obj m).map u).app _ x' = z')
    {y y' : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌} (hy : ((A.obj m).map v).app _ x = y)
    (hy' : ((A.obj m).map v').app _ x' = y') (hwy : ((A.obj m).map w).app _ z = y)
    (hwy' : ((A.obj m).map w').app _ z' = y') {κ κ' : K _⦋0⦌} (k : Edge κ κ') :
    conjHom hφ v v' e hy hy' k = conjHom hφ w w' e' hwy hwy' k := by
  subst hv hv'
  unfold conjHom
  simp only [← levelCross_comp hφ u w hz hwy hy, ← levelCross_comp hφ u w' hz' hwy' hy']
  rw [← Category.assoc (valueHom (familyLevel φ m L) (prodEdge e k)),
    levelCross_natural hφ u e e' he hz hz' k]
  simp

/-- Carried morphisms compose on triangles. -/
theorem conjHom_comp {L : (Fin n → SimplexCategory)ᵒᵖ} (v v' v'' : L ⟶ op (zeroIndex n))
    {x x' x'' : ((A.obj m).obj L) _⦋0⦌} {e : Edge x x'} {e' : Edge x' x''} {e'' : Edge x x''}
    (T : Edge.CompStruct e e' e'')
    {y y' y'' : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌} (hy : ((A.obj m).map v).app _ x = y)
    (hy' : ((A.obj m).map v').app _ x' = y') (hy'' : ((A.obj m).map v'').app _ x'' = y'')
    {κ κ' κ'' : K _⦋0⦌} {k : Edge κ κ'} {k' : Edge κ' κ''} {k'' : Edge κ κ''}
    (S : Edge.CompStruct k k' k'') :
    conjHom hφ v v' e hy hy' k ≫ conjHom hφ v' v'' e' hy' hy'' k' =
      conjHom hφ v v'' e'' hy hy'' k'' := by
  simp [conjHom, ← valueHom_comp _ (prodCompStruct T S)]

/-- A degenerate edge is carried to an identity. -/
theorem conjHom_id {L : (Fin n → SimplexCategory)ᵒᵖ} (v : L ⟶ op (zeroIndex n))
    {x : ((A.obj m).obj L) _⦋0⦌} {y : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌}
    (hy : ((A.obj m).map v).app _ x = y) (κ : K _⦋0⦌) :
    conjHom hφ v v (Edge.id x) hy hy (Edge.id κ) = 𝟙 _ := by
  have h : prodEdge (Edge.id x) (Edge.id κ) = Edge.id (X := (A.obj m).obj L ⊗ K) (x, κ) :=
    Edge.ext rfl
  have h' := (congrArg (valueHom (familyLevel φ m L)) h).trans (valueHom_id _ _)
  refine (congrArg (fun u => inv (levelCross hφ v hy κ) ≫ u ≫ levelCross hφ v hy κ) h').trans ?_
  simp

/-- The carried morphism depends on the edges alone. -/
theorem conjHom_congr {L : (Fin n → SimplexCategory)ᵒᵖ} {v w v' w' : L ⟶ op (zeroIndex n)}
    (hv : v = w) (hv' : v' = w') {x x' z z' : ((A.obj m).obj L) _⦋0⦌} (e : Edge x x')
    (e' : Edge z z') (he : e.edge = e'.edge)
    {y y' t t' : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌} (hy : ((A.obj m).map v).app _ x = y)
    (hy' : ((A.obj m).map v').app _ x' = y') (ht : ((A.obj m).map w).app _ z = t)
    (ht' : ((A.obj m).map w').app _ z' = t') {κ κ' l l' : K _⦋0⦌} (k : Edge κ κ') (k' : Edge l l')
    (hk : k.edge = k'.edge) :
    HEq (conjHom hφ v v' e hy hy' k) (conjHom hφ w w' e' ht ht' k') := by
  subst hv hv'
  obtain rfl : x = z := by rw [← e.src_eq, ← e'.src_eq, he]
  obtain rfl : x' = z' := by rw [← e.tgt_eq, ← e'.tgt_eq, he]
  obtain rfl : κ = l := by rw [← k.src_eq, ← k'.src_eq, hk]
  obtain rfl : κ' = l' := by rw [← k.tgt_eq, ← k'.tgt_eq, hk]
  obtain rfl := Edge.ext he
  obtain rfl := Edge.ext hk
  subst hy hy' ht ht'
  rfl

omit hφ hP in
/-- The arrow of multi-indices to the objects at a vertex of the diagonal. -/
def diagLeg (q : SimplexCategory) (j : Fin (q.len + 1)) :
    op (fun _ : Fin n => q) ⟶ op (zeroIndex n) :=
  Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ q j

omit hφ hP in
/-- The vertices of a simplex of the diagonal. -/
def diagVertex {q : SimplexCategory} (a : (classifyingDiagonal (A.obj m)).obj (op q))
    (j : Fin (q.len + 1)) : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌ :=
  (classifyingDiagonal (A.obj m)).map (SimplexCategory.const ⦋0⦌ q j).op a

omit hφ hP in
/-- The object at a vertex of a simplex of the diagonal, computed in its level. -/
theorem map_diagLeg {q : SimplexCategory} (a : (classifyingDiagonal (A.obj m)).obj (op q))
    (j : Fin (q.len + 1)) :
    ((A.obj m).map (diagLeg q j)).app _
        (((A.obj m).obj (op fun _ : Fin n => q)).map (SimplexCategory.const ⦋0⦌ q j).op a) =
      diagVertex a j :=
  NatTrans.naturality_apply ((A.obj m).map (diagLeg q j)) _ a

/-- The simplex of the nerve at a simplex of the diagonal. -/
def diagonalSimplex (q : SimplexCategory)
    (a : (classifyingDiagonal (A.obj m)).obj (op q)) (κ : K.obj (op q)) :
    ComposableArrows (P.obj m) q.len where
  obj j := valueObj (familyLevel φ m (op (zeroIndex n)))
    (diagVertex a j, K.map (SimplexCategory.const ⦋0⦌ q j).op κ)
  map {i j} h := conjHom hφ (diagLeg q i) (diagLeg q j)
    (edgeOf (A := (A.obj m).obj (op fun _ : Fin n => q)) a _ _ h.le)
    (map_diagLeg a i) (map_diagLeg a j) (edgeOf κ _ _ h.le)
  map_id i := eq_of_heq ((conjHom_congr hφ rfl rfl _ (Edge.id _)
    (congrArg Edge.edge (edgeOf_self _ i))
    (map_diagLeg a i) (map_diagLeg a i) (map_diagLeg a i) (map_diagLeg a i) _ (Edge.id _)
    (congrArg Edge.edge (edgeOf_self _ i))).trans
      (heq_of_eq (conjHom_id hφ _ (map_diagLeg a i) _)))
  map_comp {i j l} h h' := (conjHom_comp hφ _ _ _ (edgeOfCompStruct _ _ _ _ h.le h'.le)
    (map_diagLeg a i) (map_diagLeg a j) (map_diagLeg a l)
      (edgeOfCompStruct _ _ _ _ h.le h'.le)).symm

omit hφ hP in
/-- The vertices of a face or degeneracy. -/
theorem diagVertex_map {q q' : SimplexCategory} (f : q' ⟶ q)
    (a : (classifyingDiagonal (A.obj m)).obj (op q)) (j : Fin (q'.len + 1)) :
    diagVertex ((classifyingDiagonal (A.obj m)).map f.op a) j = diagVertex a (f.toOrderHom j) :=
  (Functor.map_comp_apply (classifyingDiagonal (A.obj m)) _ _ a).symm

/-- The simplices of the nerve commute with faces and degeneracies. -/
theorem diagonalSimplex_map {q q' : SimplexCategory} (f : q' ⟶ q)
    (a : (classifyingDiagonal (A.obj m)).obj (op q)) (κ : K.obj (op q)) :
    diagonalSimplex hφ q' ((classifyingDiagonal (A.obj m)).map f.op a) (K.map f.op κ) =
      (diagonalSimplex hφ q a κ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor := by
  have hκ : ∀ j, K.map (SimplexCategory.const ⦋0⦌ q' j).op (K.map f.op κ) =
      K.map (SimplexCategory.const ⦋0⦌ q (f.toOrderHom j)).op κ := fun j =>
    (Functor.map_comp_apply K _ _ κ).symm
  refine CategoryTheory.Functor.hext (fun j => ?_) (fun i j h => ?_)
  · exact congrArg (valueObj (familyLevel φ m (op (zeroIndex n))))
      (Prod.ext (diagVertex_map f a j) (hκ j))
  · let u : op (fun _ : Fin n => q) ⟶ op (fun _ : Fin n => q') := Quiver.Hom.op fun _ => f
    let X := (A.obj m).obj (op fun _ : Fin n => q)
    let hfij := f.toOrderHom.monotone h.le
    let e' := (edgeOf (A := X) a _ _ hfij).map ((A.obj m).map u)
    have hu : ∀ l, u ≫ diagLeg q' l = diagLeg q (f.toOrderHom l) := fun l => by
      refine Quiver.Hom.unop_inj (funext fun _ => ?_)
      ext r : 3
      fin_cases r
      rfl
    have hw : ∀ l, ((A.obj m).map (diagLeg q' l)).app _
        (((A.obj m).map u).app _ (X.map (SimplexCategory.const ⦋0⦌ q (f.toOrderHom l)).op a)) =
          diagVertex a (f.toOrderHom l) := fun l => by
      rw [← map_diagLeg a (f.toOrderHom l), ← hu l, Functor.map_comp]
      rfl
    refine HEq.trans ?_ (heq_of_eq (conjHom_push hφ u _ _ (hu i) (hu j) _ e' rfl rfl rfl
      (map_diagLeg a _) (map_diagLeg a _) (hw i) (hw j) (edgeOf κ _ _ hfij)).symm)
    refine conjHom_congr hφ rfl rfl _ _ ?_ _ _ _ _ _ _ ?_
    · refine Eq.trans ?_ (congrArg (fun g : ⦋1⦌ ⟶ q => ((A.obj m).map u).app _ (X.map g.op a))
        (show SimplexCategory.mkOfLe (n := q'.len) i j h.le ≫ f =
            SimplexCategory.mkOfLe (n := q.len) (f.toOrderHom i) (f.toOrderHom j) hfij by
          ext r : 3
          fin_cases r <;> rfl))
      refine Eq.trans ?_ (NatTrans.naturality_apply ((A.obj m).map u) _ a).symm
      exact (Functor.map_comp_apply ((A.obj m).obj (op fun _ : Fin n => q')) _ _ _).symm
    · refine (Functor.map_comp_apply K _ _ κ).symm.trans ?_
      refine congrArg (fun g : ⦋1⦌ ⟶ q => K.map g.op κ) ?_
      ext r : 3
      fin_cases r <;> rfl

/-- The map of a diagonal into a nerve given by a family. -/
def diagonalNerve (m : SegalGamma) :
    classifyingDiagonal (A.obj m) ⊗ K ⟶ nerve (P.obj m) where
  app q := ↾fun x => diagonalSimplex hφ q.unop x.1 x.2
  naturality q q' f := by
    ext ⟨a, κ⟩
    exact diagonalSimplex_map hφ f.unop a κ

/-- At a vertex the map of the diagonal is the map of the family at the objects. -/
theorem valueObj_diagonalNerve (x : (classifyingDiagonal (A.obj m)) _⦋0⦌) (κ : K _⦋0⦌) :
    valueObj (diagonalNerve hφ m) (x, κ) =
      valueObj (familyLevel φ m (op (zeroIndex n))) (x, κ) := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  refine congrArg (valueObj (familyLevel φ m (op (zeroIndex n)))) (Prod.ext ?_ ?_)
  · show (classifyingDiagonal (A.obj m)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [h, CategoryTheory.Functor.map_id]
    rfl
  · show K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op κ = κ
    rw [h, CategoryTheory.Functor.map_id]
    rfl

/-- At an edge the map of the diagonal is the carried morphism. -/
theorem valueHom_diagonalNerve {x x' : (classifyingDiagonal (A.obj m)) _⦋0⦌} (e : Edge x x')
    {κ κ' : K _⦋0⦌} (k : Edge κ κ') :
    HEq (valueHom (diagonalNerve hφ m) (prodEdge e k))
      (conjHom hφ (diagLeg ⦋1⦌ 0) (diagLeg ⦋1⦌ 1)
        (edgeOf (A := (A.obj m).obj (op fun _ : Fin n => ⦋1⦌)) e.edge _ _ (Fin.zero_le 1))
        (map_diagLeg e.edge 0) (map_diagLeg e.edge 1) (edgeOf k.edge _ _ (Fin.zero_le 1))) :=
  valueHom_heq _ _

omit hφ in
/-- The map of a diagonal into a nerve given by a theory. -/
def theoryNerve (Z : (symmMonoidalFun A (constTarget n (P ⋙ nerveFunctor))).Obj) (m : SegalGamma) :
    classifyingDiagonal (A.obj m) ⟶ nerve (P.obj m) :=
  lift (𝟙 _) (SSet.const (chainVertex 0 0)) ≫ diagonalNerve (theoryFamily_isCoherent Z) m

end CobordismGeneral
