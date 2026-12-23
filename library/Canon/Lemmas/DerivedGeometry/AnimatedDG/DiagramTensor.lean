import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsFamily

/-!
# The simplicial algebra of a diagram of polynomial algebras

For a diagram `p` of polynomial algebras of shape `K`, the tensor product over the `n`-simplices
`σ` of `K` of the algebras `k[p σ₀]` is a simplicial commutative algebra: it carries the universal
family of points.

* `DerivedGeometry.jointRing R`: the polynomial algebra on the variables of a family `R`.
* `DerivedGeometry.jointMap`: the map induced by a map of index sets and maps of the members.
* `DerivedGeometry.diagramAlgebra p`: the simplicial algebra.
* `DerivedGeometry.diagramAlgebra.points p`, `DerivedGeometry.diagramAlgebra.desc`: its universal
  family of points.
-/

universe v u w

open CategoryTheory Opposite Simplicial MvPolynomial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Joint

variable {ι : Type w} {κ : Type w} {μ : Type w}

/-- The polynomial algebra on the variables of all members of a family. -/
abbrev jointRing (R : ι → PolynomialAlgebraCat k) : Type max u w :=
  MvPolynomial (Σ i, Fin (R i).arity) k

variable {R : ι → PolynomialAlgebraCat k} {Q : κ → PolynomialAlgebraCat k}
  {P : μ → PolynomialAlgebraCat k}

/-- The inclusion of a member. -/
def jointIncl (R : ι → PolynomialAlgebraCat k) (i : ι) : (R i).Ring →ₐ[k] jointRing R :=
  rename fun a => (⟨i, a⟩ : Σ i, Fin (R i).arity)

theorem jointIncl_X (i : ι) (a : Fin (R i).arity) :
    jointIncl R i (X a) = X (⟨i, a⟩ : Σ i, Fin (R i).arity) :=
  rename_X _ _

/-- The map out of the joint algebra with given restrictions to the members. -/
def jointDesc {B : Type*} [CommRing B] [Algebra k B] (φ : ∀ i, (R i).Ring →ₐ[k] B) :
    jointRing R →ₐ[k] B :=
  aeval fun x => φ x.1 (X x.2)

theorem jointDesc_comp_jointIncl {B : Type*} [CommRing B] [Algebra k B]
    (φ : ∀ i, (R i).Ring →ₐ[k] B) (i : ι) : (jointDesc φ).comp (jointIncl R i) = φ i := by
  refine algHom_ext fun a => ?_
  rw [AlgHom.comp_apply, jointIncl_X]
  exact aeval_X _ _

theorem jointRing_hom_ext {B : Type*} [CommRing B] [Algebra k B] {f g : jointRing R →ₐ[k] B}
    (h : ∀ i, f.comp (jointIncl R i) = g.comp (jointIncl R i)) : f = g := by
  refine algHom_ext fun x => ?_
  have := DFunLike.congr_fun (h x.1) (X x.2)
  rwa [AlgHom.comp_apply, AlgHom.comp_apply, jointIncl_X] at this

/-- The map of joint algebras induced by a map of index sets and maps of the members. -/
def jointMap (g : ι → κ) (h : ∀ i, R i ⟶ Q (g i)) : jointRing R →ₐ[k] jointRing Q :=
  jointDesc fun i => (jointIncl Q (g i)).comp (h i)

theorem jointMap_comp_jointIncl (g : ι → κ) (h : ∀ i, R i ⟶ Q (g i)) (i : ι) :
    (jointMap g h).comp (jointIncl R i) = (jointIncl Q (g i)).comp (h i) :=
  jointDesc_comp_jointIncl _ i

theorem jointDesc_comp_jointMap {B : Type*} [CommRing B] [Algebra k B]
    (φ : ∀ j, (Q j).Ring →ₐ[k] B) (g : ι → κ) (h : ∀ i, R i ⟶ Q (g i)) :
    (jointDesc φ).comp (jointMap g h) = jointDesc fun i => (φ (g i)).comp (h i) := by
  refine jointRing_hom_ext fun i => ?_
  rw [AlgHom.comp_assoc, jointMap_comp_jointIncl, ← AlgHom.comp_assoc, jointDesc_comp_jointIncl,
    jointDesc_comp_jointIncl]

theorem jointMap_id : jointMap (R := R) (Q := R) id (fun i => 𝟙 (R i)) = AlgHom.id k _ :=
  jointRing_hom_ext fun i => by
    rw [jointMap_comp_jointIncl]
    rfl

theorem jointMap_jointMap (g : ι → κ) (h : ∀ i, R i ⟶ Q (g i)) (g' : κ → μ)
    (h' : ∀ j, Q j ⟶ P (g' j)) :
    (jointMap g' h').comp (jointMap g h) = jointMap (g' ∘ g) fun i => h i ≫ h' (g i) :=
  (jointDesc_comp_jointMap _ g h).trans (congrArg jointDesc (funext fun _ => rfl))

theorem jointMap_congr {g g' : ι → κ} {h : ∀ i, R i ⟶ Q (g i)} {h' : ∀ i, R i ⟶ Q (g' i)}
    (e : ∀ i, g i = g' i) (eh : ∀ i, h i ≫ eqToHom (congrArg Q (e i)) = h' i) :
    jointMap g h = jointMap g' h' := by
  obtain rfl : g = g' := funext e
  exact congrArg (jointMap g) (funext fun i => (Category.comp_id _).symm.trans (eh i))

/-- An injection of index sets induces an injection of joint algebras. -/
theorem jointMap_injective {g : ι → κ} (hg : Function.Injective g) (e : ∀ i, R i = Q (g i)) :
    Function.Injective (jointMap g fun i => eqToHom (e i)) := by
  obtain rfl : R = fun i => Q (g i) := funext e
  have key : jointMap (R := fun i => Q (g i)) (Q := Q) g (fun i => eqToHom (e i)) =
      rename fun x : Σ i, Fin (Q (g i)).arity => (⟨g x.1, x.2⟩ : Σ j, Fin (Q j).arity) := by
    refine algHom_ext fun x => ?_
    rw [rename_X]
    exact (aeval_X _ _).trans (jointIncl_X _ _)
  rw [key]
  refine rename_injective _ ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ h
  obtain rfl : i = i' := hg (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

end Joint

variable {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

theorem diagramTransition_id {n : SimplexCategoryᵒᵖ} (σ : K.obj n) :
    diagramTransition p (𝟙 n) σ =
      eqToHom (congrArg (diagramSource p) (Functor.map_id_apply K n σ).symm) := by
  let x : ComposableArrows (PolynomialAlgebraCat k) n.unop.len := p.app n σ
  have h : x.map' 0 ((𝟙 n : n ⟶ n).unop.toOrderHom 0).val (Nat.zero_le _)
      (Nat.lt_succ_iff.1 ((𝟙 n : n ⟶ n).unop.toOrderHom 0).isLt) = 𝟙 _ :=
    (congrArg x.map (Subsingleton.elim _ (𝟙 _))).trans (x.map_id _)
  exact (congrArg (· ≫ eqToHom _) h).trans (Category.id_comp _)

/-- The operator of the simplicial algebra of a diagram. -/
def diagramOperator {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) :
    jointRing (diagramSource p (n := n)) →ₐ[k] jointRing (diagramSource p (n := l)) :=
  jointMap (K.map θ) (diagramTransition p θ)

/-- The simplicial algebra of a diagram of polynomial algebras: in degree `n` the tensor product
over the `n`-simplices of the algebras of their first vertices. -/
def diagramAlgebra : SimplicialObject (CommAlgCat.{u} k) where
  obj n := .of k (jointRing (diagramSource p (n := n)))
  map θ := CommAlgCat.ofHom (diagramOperator p θ)
  map_id n := by
    refine CommAlgCat.hom_ext (Eq.trans ?_ jointMap_id)
    refine jointMap_congr (fun σ => Functor.map_id_apply K n σ) fun σ => ?_
    rw [diagramTransition_id, eqToHom_trans]
    rfl
  map_comp θ θ' := by
    refine CommAlgCat.hom_ext (Eq.trans ?_ (jointMap_jointMap _ _ _ _).symm)
    exact jointMap_congr (fun σ => Functor.map_comp_apply K θ θ' σ) fun σ => by
      rw [diagramTransition_comp p θ θ' σ]
      simp

/-- The universal family of points of a diagram. -/
def diagramAlgebra.points : PointsFamily p (diagramAlgebra p) where
  point {n} σ := jointIncl (diagramSource p (n := n)) σ
  map_point _ σ := jointMap_comp_jointIncl _ _ σ

/-- The map out of the simplicial algebra of a diagram given by a family of points. -/
def diagramAlgebra.desc {B : SimplicialObject (CommAlgCat.{u} k)} (c : PointsFamily p B) :
    diagramAlgebra p ⟶ B where
  app n := CommAlgCat.ofHom (jointDesc fun σ : K.obj n => c.point σ)
  naturality n l θ := by
    refine CommAlgCat.hom_ext ((jointDesc_comp_jointMap (Q := diagramSource p (n := l))
      (fun τ => c.point τ) _ _).trans ?_)
    refine jointRing_hom_ext fun σ => ?_
    exact (jointDesc_comp_jointIncl _ σ).trans ((c.map_point θ σ).symm.trans
      (congrArg (B.map θ).hom.comp (jointDesc_comp_jointIncl (fun σ => c.point σ) σ).symm))

theorem diagramAlgebra.points_postcomp_desc {B : SimplicialObject (CommAlgCat.{u} k)}
    (c : PointsFamily p B) : (points p).postcomp (desc p c) = c :=
  PointsFamily.ext (funext fun _ => funext fun σ => jointDesc_comp_jointIncl _ σ)

theorem diagramAlgebra.hom_ext {B : SimplicialObject (CommAlgCat.{u} k)}
    {f g : diagramAlgebra p ⟶ B} (h : (points p).postcomp f = (points p).postcomp g) : f = g :=
  NatTrans.ext <| funext fun _ => CommAlgCat.hom_ext <| jointRing_hom_ext fun σ =>
    congrArg (fun c : PointsFamily p B => c.point σ) h

end DerivedGeometry

end
