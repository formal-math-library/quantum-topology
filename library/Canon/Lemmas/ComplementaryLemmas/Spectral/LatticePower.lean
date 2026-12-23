import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Lattice powers of a commutative group object

Let `G` be a commutative group object of a category with finite products.  For a lattice `L`, that
is, a free abelian group of finite rank, the homomorphisms from `L` to the group of `T`-points of
`G` are the `T`-points of a power of `G`, with as many factors as `L` has rank.  These powers are a
functor on the opposite of the category of lattices, and it preserves finite products.

## Main definitions and results

* `ComplementaryLemmas.LatticePower.functor`: the lattice powers of a commutative group object.
* `ComplementaryLemmas.LatticePower.points`: their points are homomorphisms from the lattice to points of
  the group object, naturally in both (`points_comp`, `points_comp_map`).
* `ComplementaryLemmas.LatticePower.preservesFiniteProducts`: they preserve finite products.
* `ComplementaryLemmas.LatticePower.rankOneIso`: the value at a lattice of rank one is the group object.
-/

universe w v u

open CategoryTheory Limits Opposite
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.LatticePower

/-- The rank of a lattice. -/
def rank (L : AbLattice.{w}) : ℕ :=
  L.property.choose

/-- A basis of a lattice. -/
def basis (L : AbLattice.{w}) : Module.Basis (Fin (rank L)) ℤ L.obj :=
  .ofEquivFun L.property.choose_spec.some.toIntLinearEquiv

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D] (G : D)
  [GrpObj G] [IsCommMonObj G]

/-- Composition with a map of test objects, on the groups of points. -/
def pull {S T : D} (g : S ⟶ T) : Additive (T ⟶ G) →+ Additive (S ⟶ G) :=
  (MonoidHom.mk' (fun x : T ⟶ G => g ≫ x) fun x y => MonObj.comp_mul g x y).toAdditive

/-- The power of `G` with as many factors as the lattice has rank. -/
abbrev power (L : AbLattice.{w}) : D :=
  ∏ᶜ fun _ : Fin (rank L) => G

/-- **The points of a lattice power** are the homomorphisms from the lattice to the group of
points. -/
def points (T : D) (L : AbLattice.{w}) : (T ⟶ power G L) ≃ (L.obj →+ Additive (T ⟶ G)) :=
  ({ toFun x i := Additive.ofMul (x ≫ Pi.π _ i)
     invFun y := Pi.lift fun i => (y i).toMul
     left_inv _ := Pi.hom_ext _ _ fun i => Pi.lift_π _ i
     right_inv _ := funext fun i => congrArg Additive.ofMul (Pi.lift_π _ i) } :
    (T ⟶ power G L) ≃ (Fin (rank L) → Additive (T ⟶ G))).trans
  (((basis L).constr ℤ).toEquiv.trans (addMonoidHomLequivInt ℤ).symm.toEquiv)

variable {G}

/-- The value of a point at an element of the lattice, in the coordinates of the basis. -/
theorem points_apply {T : D} {L : AbLattice.{w}} (x : T ⟶ power G L) (l : L.obj) :
    points G T L x l =
      ∑ i, (basis L).repr l i • Additive.ofMul (x ≫ Pi.π (fun _ : Fin (rank L) => G) i) :=
  (basis L).constr_apply_fintype ℤ _ l

/-- The homomorphism of a point is natural in the test object. -/
theorem points_comp {S T : D} (g : S ⟶ T) {L : AbLattice.{w}} (x : T ⟶ power G L) :
    points G S L (g ≫ x) = (pull G g).comp (points G T L x) := by
  refine AddMonoidHom.ext fun l => ?_
  rw [AddMonoidHom.comp_apply, points_apply, points_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Category.assoc]
  rfl

variable (G)

/-- The map of lattice powers that is composition with a homomorphism of lattices on points. -/
def mapPower {L M : AbLattice.{w}} (f : L ⟶ M) : power G M ⟶ power G L :=
  (points G _ L).symm ((points G _ M (𝟙 _)).comp f.hom.hom)

variable {G}

/-- The homomorphism of a point is natural in the lattice. -/
theorem points_comp_mapPower {T : D} {L M : AbLattice.{w}} (x : T ⟶ power G M) (f : L ⟶ M) :
    points G T L (x ≫ mapPower G f) = (points G T M x).comp f.hom.hom := by
  rw [points_comp, mapPower, Equiv.apply_symm_apply, ← AddMonoidHom.comp_assoc, ← points_comp,
    Category.comp_id]

variable (G)

/-- The identity acts as the identity on lattice powers. -/
theorem mapPower_id (L : AbLattice.{w}) : mapPower G (𝟙 L) = 𝟙 _ :=
  (points G _ L).injective (Equiv.apply_symm_apply _ _)

/-- The action of homomorphisms of lattices on lattice powers reverses composition. -/
theorem mapPower_comp {L M N : AbLattice.{w}} (f : L ⟶ M) (g : M ⟶ N) :
    mapPower G (f ≫ g) = mapPower G g ≫ mapPower G f :=
  (points G _ L).injective <| by
    rw [points_comp_mapPower, mapPower, mapPower, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

/-- **The lattice powers** of a commutative group object, a functor on the opposite of the category
of lattices. -/
def functor : AbLattice.{w}ᵒᵖ ⥤ D where
  obj L := power G L.unop
  map f := mapPower G f.unop
  map_id L := mapPower_id G L.unop
  map_comp f g := mapPower_comp G g.unop f.unop

/-- The homomorphism of a map in the opposite of the category of lattices. -/
def hom {L M : AbLattice.{w}ᵒᵖ} : (L ⟶ M) →+ (M.unop.obj →+ L.unop.obj) where
  toFun f := f.unop.hom.hom
  map_zero' := rfl
  map_add' _ _ := rfl

variable {G}

/-- The homomorphism of a point is natural in the lattice. -/
theorem points_comp_map {T : D} {L M : AbLattice.{w}ᵒᵖ} (x : T ⟶ power G L.unop) (f : L ⟶ M) :
    points G T M.unop (x ≫ (functor G).map f) = (points G T L.unop x).comp (hom f) :=
  points_comp_mapPower x f.unop

variable (G)

/-- Lattice powers carry direct sums of lattices to products. -/
def isLimitMapCone {n : ℕ} {K : Fin n → AbLattice.{w}ᵒᵖ} (b : Bicone K) (hb : b.IsBilimit) :
    IsLimit ((functor G).mapCone b.toCone) where
  lift s := (points G s.pt b.pt.unop).symm
    (∑ j, (points G s.pt (K j).unop (s.π.app ⟨j⟩)).comp (hom (b.ι j)))
  fac s j := (points G s.pt (K j.as).unop).injective <| by
    refine (points_comp_map _ (b.π j.as)).trans ?_
    rw [Equiv.apply_symm_apply]
    refine AddMonoidHom.ext fun l => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply]
    have h (k : Fin n) : hom (b.ι k) (hom (b.π j.as) l) = hom (b.ι k ≫ b.π j.as) l := rfl
    refine (Finset.sum_eq_single_of_mem j.as (Finset.mem_univ _) fun k _ hk => ?_).trans ?_
    · rw [AddMonoidHom.comp_apply, h, bicone_ι_π_ne b hk, map_zero, AddMonoidHom.zero_apply,
        map_zero]
    · rw [AddMonoidHom.comp_apply, h, bicone_ι_π_self]
      rfl
  uniq s m hm := (points G s.pt b.pt.unop).injective <| by
    refine Eq.trans (AddMonoidHom.ext fun l => ?_) (Equiv.apply_symm_apply _ _).symm
    have total : ∑ j, hom (b.π j) (hom (b.ι j) l) = l := by
      have h := congrArg (fun f => hom f l) (IsBilimit.total hb)
      rw [map_sum, AddMonoidHom.finsetSum_apply] at h
      exact h
    rw [AddMonoidHom.finsetSum_apply]
    refine (congrArg (points G s.pt b.pt.unop m) total.symm).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun φ => φ (hom (b.ι j) l))
      ((points_comp_map m (b.π j)).symm.trans (congrArg (points G s.pt (K j).unop) (hm ⟨j⟩)))

/-- **Lattice powers preserve finite products.** -/
instance preservesFiniteProducts : PreservesFiniteProducts (functor.{w} G) where
  preserves n := by
    have (K : Fin n → AbLattice.{w}ᵒᵖ) : PreservesLimit (Discrete.functor K) (functor G) :=
      ⟨fun {c} hc => (preservesLimit_of_preserves_limit_cone
        (biconeIsBilimitOfLimitConeOfIsLimit hc).isLimit
        (isLimitMapCone G _ (biconeIsBilimitOfLimitConeOfIsLimit hc))).preserves hc⟩
    exact preservesLimitsOfShape_of_discrete _

/-- The value of a point at an element of the lattice, as a map to the group object. -/
theorem comp_points_id {T : D} {L : AbLattice.{w}} (x : T ⟶ power G L) (l : L.obj) :
    x ≫ (points G _ L (𝟙 _) l).toMul = (points G T L x l).toMul := by
  have h := points_comp x (𝟙 (power G L))
  rw [Category.comp_id] at h
  rw [h]
  rfl

/-- **The value of the lattice powers at a lattice of rank one is the group object.**  A point goes
to the value of its homomorphism at the generator. -/
def rankOneIso {L : AbLattice.{w}} (e : ℤ ≃+ L.obj) : power G L ≅ G where
  hom := (points G _ L (𝟙 _) (e 1)).toMul
  inv := (points G G L).symm ((zmultiplesHom _ (Additive.ofMul (𝟙 G))).comp e.symm.toAddMonoidHom)
  hom_inv_id := (points G _ L).injective <| by
    rw [points_comp, Equiv.apply_symm_apply]
    refine AddMonoidHom.ext fun l => ?_
    obtain ⟨n, rfl⟩ := e.surjective l
    change pull G _ (e.symm (e n) • Additive.ofMul (𝟙 G)) = _
    rw [e.symm_apply_apply, map_zsmul]
    have h : e n = n • e 1 := by rw [← map_zsmul, zsmul_one, Int.cast_id]
    rw [h, map_zsmul]
    exact congrArg (n • ·) (congrArg Additive.ofMul (Category.comp_id _))
  inv_hom_id := by
    rw [comp_points_id, Equiv.apply_symm_apply]
    change (e.symm (e 1) • Additive.ofMul (𝟙 G)).toMul = _
    rw [e.symm_apply_apply, one_zsmul]
    rfl

end ComplementaryLemmas.LatticePower
