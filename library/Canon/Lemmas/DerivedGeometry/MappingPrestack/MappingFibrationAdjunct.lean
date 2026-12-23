import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesExtension

/-!
# The mapping object is right adjoint to arrows out

Maps over the base from `T` to the mapping object of `N` and `W` are, strictly, maps to `W` out of
the triples of a point of `T`, an arrow out of its image and a point of `N` over the end of the
arrow.

## Main definitions

* `InfinityCat.mappingFibration.adjunct`, `InfinityCat.mappingFibration.ofAdjunct`
* `InfinityCat.mappingFibration.homEquiv`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T T' : Over S}

/-- The arrows out of a map over the base are the map of triples. -/
theorem arrowsOut_map_left_eq (N : Over S) (k : T' ⟶ T) :
    ((arrowsOut N).map k).left = arrowTriplesMap k.left (Over.w k) N.hom := by
  refine triples_ext ?_ ?_ ?_
  · refine Eq.trans ?_ (triplesLift_point _ _ _ _ _ _ _).symm
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm
  · refine Eq.trans ?_ (triplesLift_arrow _ _ _ _ _ _ _).symm
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_snd _ _ _)
  · refine Eq.trans ?_ (triplesLift_end _ _ _ _ _ _ _).symm
    exact pullback.lift_snd _ _ _

/-- Evaluation of a map out of the triples of `K` at a point of `K` and the arrow and end of a
triple of `T`. -/
def evalOn {K L : SSet.{u}} (σ : K ⟶ S) (w : arrowTriples σ N.hom ⟶ W.left)
    (P : L ⟶ arrowTriples T.hom N.hom) (c : L ⟶ K)
    (hc : c ≫ σ = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) : L ⟶ W.left :=
  triplesLift σ N.hom c (P ≫ tripleArrow T.hom N.hom) (P ≫ tripleEnd T.hom N.hom)
    (by rw [hc, Category.assoc, triplePoint_comp]; exact (Category.assoc _ _ _).symm)
    (by rw [Category.assoc, tripleArrow_comp]; exact (Category.assoc _ _ _).symm) ≫ w

/-- The evaluation depends only on the data. -/
theorem evalOn_congr {K L : SSet.{u}} {σ : K ⟶ S} {w : arrowTriples σ N.hom ⟶ W.left}
    {P P' : L ⟶ arrowTriples T.hom N.hom} {c c' : L ⟶ K}
    {hc : c ≫ σ = (P ≫ triplePoint T.hom N.hom) ≫ T.hom}
    {hc' : c' ≫ σ = (P' ≫ triplePoint T.hom N.hom) ≫ T.hom} (hP : P = P') (h : c = c') :
    evalOn σ w P c hc = evalOn σ w P' c' hc' := by
  subst hP h
  rfl

/-- The evaluation is natural in the point. -/
theorem comp_evalOn {K L L' : SSet.{u}} (σ : K ⟶ S) (w : arrowTriples σ N.hom ⟶ W.left)
    (P : L ⟶ arrowTriples T.hom N.hom) (c : L ⟶ K)
    (hc : c ≫ σ = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) (d : L' ⟶ L) :
    d ≫ evalOn σ w P c hc =
      evalOn σ w (d ≫ P) (d ≫ c) (by simp only [Category.assoc, hc]) := by
  rw [evalOn, evalOn, ← Category.assoc]
  congr 1
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, triplesLift_point, triplesLift_point]
  · rw [Category.assoc, triplesLift_arrow, triplesLift_arrow, Category.assoc]
  · rw [Category.assoc, triplesLift_end, triplesLift_end, Category.assoc]

/-- The evaluation is natural in the simplicial set over the base. -/
theorem evalOn_map {K K' L : SSet.{u}} (σ : K ⟶ S) (w : arrowTriples σ N.hom ⟶ W.left)
    (k : K' ⟶ K) {σ' : K' ⟶ S} (hk : k ≫ σ = σ') (P : L ⟶ arrowTriples T.hom N.hom)
    (c : L ⟶ K') (hc : c ≫ σ' = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) :
    evalOn σ' (arrowTriplesMap k hk N.hom ≫ w) P c hc =
      evalOn σ w P (c ≫ k) (by rw [Category.assoc, hk, hc]) := by
  rw [evalOn, evalOn, ← Category.assoc]
  congr 1
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap, triplesLift_point, triplesLift_point (a := c ≫ k)]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (triplesLift_point _ _ _ _ _ _ _))
  · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, triplesLift_arrow, triplesLift_arrow]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_end, triplesLift_end, triplesLift_end]

/-- The evaluation lies over the base. -/
theorem evalOn_hom {K L : SSet.{u}} (σ : K ⟶ S) (w : arrowTriples σ N.hom ⟶ W.left)
    (hw : w ≫ W.hom = arrowTriples.hom σ N.hom)
    (P : L ⟶ arrowTriples T.hom N.hom) (c : L ⟶ K)
    (hc : c ≫ σ = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) :
    evalOn σ w P c hc ≫ W.hom = P ≫ arrowTriples.hom T.hom N.hom := by
  rw [evalOn, Category.assoc, hw]
  exact (triplesLift_end_assoc _ _ _ _ _ _ _ N.hom).trans (Category.assoc _ _ _)

/-- Evaluation at a triple itself, through the map of its point. -/
theorem evalOn_point {L : SSet.{u}} (g : arrowTriples T.hom N.hom ⟶ W.left)
    (P : L ⟶ arrowTriples T.hom N.hom) :
    evalOn T.hom g P (P ≫ triplePoint T.hom N.hom) rfl = P ≫ g := by
  rw [evalOn]
  congr 1
  refine triples_ext ?_ ?_ ?_
  · rw [triplesLift_point]
  · rw [triplesLift_arrow]
  · rw [triplesLift_end]

/-- The map of a restricted simplex of the mapping object. -/
theorem restrict_map_left {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : MappingSimplex N W n) :
    (x.restrict θ).map.left =
      arrowTriplesMap (SSet.stdSimplex.map θ.unop) (q := x.base) rfl N.hom ≫ x.map.left :=
  congrArg (· ≫ x.map.left) (arrowsOut_map_left_eq N (Over.homMk
    (U := Over.mk (SSet.stdSimplex.map θ.unop ≫ x.base)) (V := Over.mk x.base)
    (SSet.stdSimplex.map θ.unop) rfl))

/-- The value at a simplex of triples of the simplex of the mapping object over its point. -/
abbrev valueAt (T : Over S) {n : SimplexCategoryᵒᵖ}
    (P : SSet.stdSimplex.obj n.unop ⟶ arrowTriples T.hom N.hom) (x : MappingSimplex N W n)
    (hx : x.base = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) :
    SSet.stdSimplex.obj n.unop ⟶ W.left :=
  evalOn x.base x.map.left P (𝟙 _) ((Category.id_comp _).trans hx)

/-- The value depends only on the simplices. -/
theorem valueAt_congr {n : SimplexCategoryᵒᵖ}
    {P P' : SSet.stdSimplex.obj n.unop ⟶ arrowTriples T.hom N.hom} {x x' : MappingSimplex N W n}
    {hx : x.base = (P ≫ triplePoint T.hom N.hom) ≫ T.hom}
    {hx' : x'.base = (P' ≫ triplePoint T.hom N.hom) ≫ T.hom} (h : P = P') (h' : x = x') :
    valueAt T P x hx = valueAt T P' x' hx' := by
  subst h h'
  rfl

/-- The value of a restricted simplex is evaluation at the operator. -/
theorem valueAt_restrict {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (P : SSet.stdSimplex.obj m.unop ⟶ arrowTriples T.hom N.hom) (x : MappingSimplex N W n)
    (hx : (x.restrict θ).base = (P ≫ triplePoint T.hom N.hom) ≫ T.hom) :
    valueAt T P (x.restrict θ) hx =
      evalOn x.base x.map.left P (SSet.stdSimplex.map θ.unop) hx := by
  have h : ∀ (v : arrowTriples (x.restrict θ).base N.hom ⟶ W.left),
      v = arrowTriplesMap (SSet.stdSimplex.map θ.unop) (q := x.base) rfl N.hom ≫ x.map.left →
      evalOn (x.restrict θ).base v P (𝟙 _) ((Category.id_comp _).trans hx) =
        evalOn x.base x.map.left P (SSet.stdSimplex.map θ.unop) hx := fun v hv ↦ by
    subst hv
    exact (evalOn_map x.base x.map.left (SSet.stdSimplex.map θ.unop) rfl P (𝟙 _) _).trans
      (evalOn_congr rfl (Category.id_comp _))
  exact h _ (restrict_map_left θ x)

/-- A simplex of the mapping object lies over the same simplex of the base. -/
theorem base_app (f : T ⟶ mappingFibration N W) {n : SimplexCategoryᵒᵖ}
    (P : SSet.stdSimplex.obj n.unop ⟶ T.left) :
    MappingSimplex.base (N := N) (W := W) (f.left.app n (SSet.yonedaEquiv P)) = P ≫ T.hom := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n) _

/-- The map out of the triples given by a map to the mapping object. -/
def adjunctMap (f : T ⟶ mappingFibration N W) : arrowTriples T.hom N.hom ⟶ W.left where
  app n := ↾fun p ↦ SSet.yonedaEquiv (valueAt T (SSet.yonedaEquiv.symm p)
    (f.left.app n (SSet.yonedaEquiv (SSet.yonedaEquiv.symm p ≫ triplePoint T.hom N.hom)))
    (base_app f _))
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_naturality θ.unop _).symm
    have hP : SSet.yonedaEquiv.symm ((arrowTriples T.hom N.hom).map θ p) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm p :=
      (SSet.yonedaEquiv_symm_naturality_left θ.unop p).symm
    let c := SSet.yonedaEquiv.symm p ≫ triplePoint T.hom N.hom
    have hx : (f.left.app m (SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm ((arrowTriples T.hom N.hom).map θ p) ≫
          triplePoint T.hom N.hom)) : MappingSimplex N W m) =
        MappingSimplex.restrict θ (f.left.app n (SSet.yonedaEquiv c)) :=
      (congrArg (f.left.app m) ((congrArg SSet.yonedaEquiv ((congrArg (· ≫ _) hP).trans
        (Category.assoc _ _ _))).trans (SSet.yonedaEquiv_naturality θ.unop c).symm)).trans
        (NatTrans.naturality_apply f.left θ (SSet.yonedaEquiv c))
    refine (valueAt_congr (P' := SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm p)
      (hx' := ?_) hP hx).trans
      ((valueAt_restrict θ _ _ _).trans ?_)
    · exact (congrArg (SSet.stdSimplex.map θ.unop ≫ ·) (base_app f c)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) (Category.assoc _ _ _).symm))
    · exact (evalOn_congr rfl (Category.comp_id _).symm).trans (comp_evalOn _ _ _ _ _ _).symm

/-- The adjunct lies over the base. -/
theorem adjunctMap_hom (f : T ⟶ mappingFibration N W) :
    adjunctMap f ≫ W.hom = arrowTriples.hom T.hom N.hom := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  refine (SSet.yonedaEquiv_comp _ W.hom).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv (evalOn_hom _ _ (Over.w _) _ _ _)).trans ?_
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

/-- A map to the mapping object gives a map out of the triples. -/
def adjunct (f : T ⟶ mappingFibration N W) : (arrowsOut N).obj T ⟶ W :=
  Over.homMk (adjunctMap f) (adjunctMap_hom f)

/-- Restricting twice along maps over the base is restricting along their composite. -/
theorem map_comp₃ {A B C D : Over S} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : A ⟶ D)
    (h : d = a ≫ b ≫ c) (g : (arrowsOut N).obj D ⟶ W) :
    (arrowsOut N).map d ≫ g =
      (arrowsOut N).map a ≫ (arrowsOut N).map b ≫ (arrowsOut N).map c ≫ g := by
  subst h
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]

/-- A map out of the triples gives a map to the mapping object. -/
def ofAdjunct (g : (arrowsOut N).obj T ⟶ W) : T ⟶ mappingFibration N W :=
  Over.homMk
    { app n := ↾fun t ↦ (⟨SSet.yonedaEquiv.symm t ≫ T.hom, (arrowsOut N).map
        (Over.homMk (U := Over.mk (SSet.yonedaEquiv.symm t ≫ T.hom)) (V := T)
          (SSet.yonedaEquiv.symm t) rfl) ≫ g⟩ : MappingSimplex N W n)
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
        have e := SSet.yonedaEquiv_symm_naturality_left θ.unop t
        refine MappingSimplex.eq_of_map_eq
          ((congrArg (· ≫ T.hom) e.symm).trans (Category.assoc _ _ _))
          ((map_comp₃ _ _ _ _ (Over.OverMorphism.ext ?_) g))
        exact e.symm.trans (Category.id_comp _).symm }
    (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      (SSet.yonedaEquiv_comp _ T.hom).trans (congrArg _ (Equiv.apply_symm_apply _ t))))

/-- The value of the map to the mapping object at a simplex, as a map of triples. -/
theorem ofAdjunct_map_left (g : (arrowsOut N).obj T ⟶ W) {n : SimplexCategoryᵒᵖ}
    (t : T.left.obj n) :
    (((ofAdjunct g).left.app n t : MappingSimplex N W n)).map.left =
      arrowTriplesMap (SSet.yonedaEquiv.symm t) (q := T.hom) rfl N.hom ≫ g.left :=
  congrArg (· ≫ g.left) (arrowsOut_map_left_eq N (Over.homMk
    (U := Over.mk (SSet.yonedaEquiv.symm t ≫ T.hom)) (V := T) (SSet.yonedaEquiv.symm t) rfl))

/-- Taking the adjunct of the map to the mapping object gives back the map out of the triples. -/
theorem adjunct_ofAdjunct (g : (arrowsOut N).obj T ⟶ W) : adjunct (ofAdjunct g) = g := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  let P := SSet.yonedaEquiv.symm p
  let c := SSet.yonedaEquiv.symm (SSet.yonedaEquiv (P ≫ triplePoint T.hom N.hom))
  have hc : c = P ≫ triplePoint T.hom N.hom := Equiv.symm_apply_apply _ _
  refine Eq.trans (congrArg SSet.yonedaEquiv (?_ : _ = P ≫ g.left))
    ((SSet.yonedaEquiv_comp P g.left).trans (congrArg _ (Equiv.apply_symm_apply _ p)))
  have h : ∀ (v : arrowTriples (c ≫ T.hom) N.hom ⟶ W.left),
      v = arrowTriplesMap c (q := T.hom) rfl N.hom ≫ g.left →
      evalOn (c ≫ T.hom) v P (𝟙 _)
        ((Category.id_comp _).trans (congrArg (· ≫ T.hom) hc)) = P ≫ g.left := fun v hv ↦ by
    subst hv
    exact (evalOn_map T.hom g.left c rfl P (𝟙 _) _).trans
      ((evalOn_congr rfl ((Category.id_comp _).trans hc)).trans (evalOn_point g.left P))
  exact h _ (ofAdjunct_map_left g _)

/-- The map to the mapping object is recovered from its adjunct. -/
theorem ofAdjunct_adjunct (f : T ⟶ mappingFibration N W) : ofAdjunct (adjunct f) = f := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
  have hb : MappingSimplex.base (N := N) (W := W) (f.left.app n t) =
      SSet.yonedaEquiv.symm t ≫ T.hom :=
    (congrArg (fun y ↦ MappingSimplex.base (f.left.app n y))
      (Equiv.apply_symm_apply _ t).symm).trans (base_app f (SSet.yonedaEquiv.symm t))
  have key : ∀ (y : MappingSimplex N W n) (hy : y.base = SSet.yonedaEquiv.symm t ≫ T.hom),
      y = f.left.app n t →
      arrowTriplesMap (SSet.yonedaEquiv.symm t) (q := T.hom) hy.symm N.hom ≫ adjunctMap f =
        y.map.left := by
    rintro y hy rfl
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    let k := SSet.yonedaEquiv.symm t
    let Q := SSet.yonedaEquiv.symm p
    let c : SSet.stdSimplex.obj m.unop ⟶ SSet.stdSimplex.obj n.unop :=
      Q ≫ triplePoint _ N.hom
    let θ : n ⟶ m := (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv c)).op
    have hθ : SSet.stdSimplex.map θ.unop = c := SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _))
    let p' := (arrowTriplesMap k (q := T.hom) hy.symm N.hom).app m p
    have hP : SSet.yonedaEquiv.symm p' = Q ≫ arrowTriplesMap k (q := T.hom) hy.symm N.hom :=
      (SSet.yonedaEquiv_symm_comp p _).symm
    have hpt : SSet.yonedaEquiv.symm p' ≫ triplePoint T.hom N.hom =
        SSet.stdSimplex.map θ.unop ≫ k :=
      (congrArg (· ≫ triplePoint T.hom N.hom) hP).trans ((Category.assoc _ _ _).trans
        ((congrArg (Q ≫ ·) (triplesLift_point _ _ _ _ _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) hθ.symm))))
    have hx : (f.left.app m (SSet.yonedaEquiv (SSet.yonedaEquiv.symm p' ≫
        triplePoint T.hom N.hom)) : MappingSimplex N W m) =
        MappingSimplex.restrict θ (f.left.app n t) :=
      (congrArg (f.left.app m) ((congrArg SSet.yonedaEquiv hpt).trans
        ((SSet.yonedaEquiv_naturality θ.unop k).symm.trans
          (congrArg (T.left.map θ) (Equiv.apply_symm_apply _ t))))).trans
        (NatTrans.naturality_apply f.left θ t)
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) ((SSet.yonedaEquiv_comp Q _).trans
      (congrArg _ (Equiv.apply_symm_apply _ p)))
    refine (valueAt_congr (P' := SSet.yonedaEquiv.symm p') (hx' := ?_) rfl hx).trans
      ((valueAt_restrict θ _ _ _).trans ?_)
    · exact ((congrArg (SSet.stdSimplex.map θ.unop ≫ ·) hb).trans
        (Category.assoc _ _ _).symm).trans (congrArg (· ≫ T.hom) hpt.symm)
    unfold evalOn
    congr 1
    refine triples_ext ((triplesLift_point _ _ _ _ _ _ _).trans hθ)
      ((triplesLift_arrow _ _ _ _ _ _ _).trans ?_) ((triplesLift_end _ _ _ _ _ _ _).trans ?_)
    · exact (congrArg (· ≫ tripleArrow T.hom N.hom) hP).trans ((Category.assoc _ _ _).trans
        (congrArg (Q ≫ ·) (triplesLift_arrow _ _ _ _ _ _ _)))
    · exact (congrArg (· ≫ tripleEnd T.hom N.hom) hP).trans ((Category.assoc _ _ _).trans
        (congrArg (Q ≫ ·) (triplesLift_end _ _ _ _ _ _ _)))
  refine MappingSimplex.eq_of_map_eq hb.symm (Over.OverMorphism.ext ?_)
  refine (ofAdjunct_map_left (adjunct f) t).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (arrowsOut_map_left_eq N _)).symm
  refine Eq.trans ?_ (congrArg (arrowTriplesMap _ _ N.hom ≫ ·) (key (f.left.app n t) hb rfl))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ adjunctMap f) ?_
  exact ((arrowTriplesMap_comp _ _ _ _ _).trans (by congr 1)).symm

/-- Maps to the mapping object are maps out of the triples. -/
def homEquiv : (T ⟶ mappingFibration N W) ≃ ((arrowsOut N).obj T ⟶ W) where
  toFun := adjunct
  invFun := ofAdjunct
  left_inv := ofAdjunct_adjunct
  right_inv := adjunct_ofAdjunct

/-- The correspondence is natural in `T`, read on maps out of triples. -/
theorem ofAdjunct_map (k : T' ⟶ T) (g : (arrowsOut N).obj T ⟶ W) :
    ofAdjunct ((arrowsOut N).map k ≫ g) = k ≫ ofAdjunct g := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
  have e : SSet.yonedaEquiv.symm t ≫ k.left = SSet.yonedaEquiv.symm (k.left.app n t) :=
    SSet.yonedaEquiv_symm_comp _ _
  have hb : SSet.yonedaEquiv.symm t ≫ T'.hom = SSet.yonedaEquiv.symm (k.left.app n t) ≫ T.hom :=
    (congrArg (SSet.yonedaEquiv.symm t ≫ ·) (Over.w k).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) e))
  refine MappingSimplex.eq_of_map_eq hb ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ g) (Functor.map_comp _ _ _))
  refine Eq.trans (Category.assoc _ _ _).symm (congrArg (· ≫ g) ?_)
  refine (Functor.map_comp _ _ _).symm.trans
    (congrArg (arrowsOut N).map (Over.OverMorphism.ext ?_))
  exact e.trans (Category.id_comp _).symm

/-- The correspondence is natural in `T`. -/
theorem adjunct_comp (k : T' ⟶ T) (f : T ⟶ mappingFibration N W) :
    adjunct (k ≫ f) = (arrowsOut N).map k ≫ adjunct f := by
  refine (homEquiv (N := N) (W := W)).symm.injective ?_
  exact (ofAdjunct_adjunct _).trans ((congrArg (k ≫ ·) (ofAdjunct_adjunct f).symm).trans
    (ofAdjunct_map k (adjunct f)).symm)

end InfinityCat.mappingFibration
