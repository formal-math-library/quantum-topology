import Canon.AlgebraicTopology.EllipticCohomology.TMF
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Classification
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Suspension

/-!
# Theories whose classes are those of singular cocycles

The Eilenberg–MacLane ring spectrum of a commutative ring `R`, whose spaces consist of the linear
combinations of points of the spheres with coefficients in `R`, represents every multiplicative
theory whose classes are those of relative singular cocycles with values in `R`, with the products
and the connecting homomorphisms of cochains.

## Main definitions

* `ComplementaryLemmas.SingularCocycles`
* `ComplementaryLemmas.SingularCocycles.represented`
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial TopPair

noncomputable section

namespace ComplementaryLemmas

variable {R : Type} [CommRing R]

variable (R) in
/-- An identification of the classes of the degrees `n ≥ 0` of a multiplicative theory with those of
relative singular cocycles with values in `R`. -/
structure SingularCocycles (E : MultiplicativeCohomologyTheory.{0}) where
  /-- The identification of the classes of a pair. -/
  equiv (P : TopPair.{0}) (n : ℕ) : (E.A (Int.ofNat n)).obj (op P) ≃+
    relativeSingularCohomology R R P.fst {Set.range P.map} n
  /-- Maps of pairs act by the pullback of cochains. -/
  equiv_map {P Q : TopPair.{0}} (g : P ⟶ Q)
    (hg : Set.MapsTo (Hom.fst g) (Set.range P.map) (Set.range Q.map)) (n : ℕ)
    (x : (E.A (Int.ofNat n)).obj (op Q)) : equiv P n (((E.A (Int.ofNat n)).map g.op).hom x) =
      relativeSingularCohomologyMap R R (Hom.fst g) hg n (equiv Q n x)
  /-- The unit is the class of the constant cochain `1`. -/
  equiv_one (X : TopCat.{0}) : ∃ w : relativeSingularCocycles R R X {Set.range (incl.obj X).map} 0,
    w.1 = (fun _ => 1) ∧ equiv (incl.obj X) 0 (E.one X) = Submodule.Quotient.mk w
  /-- Products are those of cocycles. -/
  equiv_mul (X : TopCat.{0}) {n m : ℕ} (h : Int.ofNat n + Int.ofNat m = Int.ofNat (n + m))
    {x : (E.A (Int.ofNat n)).obj (op (incl.obj X))} {y : (E.A (Int.ofNat m)).obj (op (incl.obj X))}
    {z : relativeSingularCocycles R R X {Set.range (incl.obj X).map} n}
    {z' : relativeSingularCocycles R R X {Set.range (incl.obj X).map} m}
    (hx : equiv (incl.obj X) n x = Submodule.Quotient.mk z)
    (hy : equiv (incl.obj X) m y = Submodule.Quotient.mk z') :
    ∃ w : relativeSingularCocycles R R X {Set.range (incl.obj X).map} (n + m),
      w.1 = singularCupProduct X z.1 z'.1 ∧
        equiv (incl.obj X) (n + m) (E.mul X h x y) = Submodule.Quotient.mk w
  /-- The connecting homomorphism extends a cocycle of the subspace to a cochain of the space and
  takes the alternating sum over the faces. -/
  equiv_δ (P : TopPair.{0}) {n : ℕ} {x : (E.A (Int.ofNat n)).obj (op (incl.obj P.snd))}
    {z : relativeSingularCocycles R R P.snd {Set.range (incl.obj P.snd).map} n}
    (hx : equiv (incl.obj P.snd) n x = Submodule.Quotient.mk z)
    (a : (TopCat.toSSet.obj P.fst) _⦋n⦌ → R)
    (ha : LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋n⦌)) a = z.1) :
    ∃ w : relativeSingularCocycles R R P.fst {Set.range P.map} (n + 1),
      w.1 = (-1 : ℤ) ^ n • singularCochainCoboundary R R P.fst n a ∧
        equiv P (n + 1) (((E.δ (Int.ofNat n)).app (op P)).hom x) = Submodule.Quotient.mk w

namespace SingularCocycles

variable {E : MultiplicativeCohomologyTheory.{0}} (c : SingularCocycles R E) {n : ℕ}
  {P Q : TopPair.{0}}

/-- The class of a map of pairs. -/
def cls (f : PairMap (linearSphereRing R) n P) : (E.A (Int.ofNat n)).obj (op P) :=
  (c.equiv P n).symm (Submodule.Quotient.mk ⟨LinearSphere.mapCocycle f.1,
    LinearSphere.mapCocycle_mem (by rintro _ ⟨y, rfl⟩; exact f.2 y)⟩)

/-- The cocycle of the class of a map. -/
theorem equiv_cls (f : PairMap (linearSphereRing R) n P) :
    c.equiv P n (c.cls f) = Submodule.Quotient.mk ⟨LinearSphere.mapCocycle f.1,
      LinearSphere.mapCocycle_mem (by rintro _ ⟨y, rfl⟩; exact f.2 y)⟩ :=
  AddEquiv.apply_symm_apply _ _

/-- The class of a map is that of a cocycle if the difference is a relative coboundary. -/
theorem cls_eq_iff (f : PairMap (linearSphereRing R) n P) {x : (E.A (Int.ofNat n)).obj (op P)}
    {z : relativeSingularCocycles R R P.fst {Set.range P.map} n}
    (h : c.equiv P n x = Submodule.Quotient.mk z) :
    c.cls f = x ↔ LinearSphere.mapCocycle f.1 - z.1 ∈
      relativeSingularCoboundaries R R P.fst {Set.range P.map} n := by
  rw [← (c.equiv P n).injective.eq_iff, equiv_cls, h]
  exact Submodule.Quotient.eq _

/-- The class of a composite is the pullback of the class. -/
theorem map_cls (g : P ⟶ Q) {f : PairMap (linearSphereRing R) n Q}
    {f' : PairMap (linearSphereRing R) n P} (h : ∀ x, f'.1 x = f.1 (Hom.fst g x)) :
    ((E.A (Int.ofNat n)).map g.op).hom (c.cls f) = c.cls f' := by
  apply (c.equiv P n).injective
  rw [c.equiv_map g (by rintro _ ⟨y, rfl⟩; exact ⟨Hom.snd g y, Hom.w_apply g y⟩), equiv_cls,
    equiv_cls]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg LinearSphere.mapCocycle
    (ContinuousMap.ext h : f'.1 = f.1.comp (Hom.fst g).hom)).symm)

/-- The coboundaries relative to the empty subspace. -/
theorem mem_relativeSingularCoboundaries_incl_iff {X : TopCat.{0}}
    {a : (TopCat.toSSet.obj X) _⦋n⦌ → R} :
    a ∈ relativeSingularCoboundaries R R X {Set.range (incl.obj X).map} n ↔
      StableMappingClass.IsCoboundary a := by
  rw [show Set.range (incl.obj X).map = (∅ : Set X) from
    Set.eq_empty_iff_forall_notMem.2 (by rintro _ ⟨y, -⟩; exact y.elim)]
  exact LinearSphere.mem_relativeSingularCoboundaries_empty_iff

/-- On a CW complex every class is the class of a map. -/
theorem exists_cls_eq {X : TopCat.{0}} (hX : Topology.HasCWHomotopyType X)
    (x : (E.A (Int.ofNat n)).obj (op (incl.obj X))) :
    ∃ f : PairMap (linearSphereRing R) n (incl.obj X), c.cls f = x := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (c.equiv (incl.obj X) n x)
  obtain ⟨f, hf⟩ := LinearSphere.exists_isCoboundary_mapCocycle_sub hX
    (LinearSphere.coboundary_eq_zero_of_mem z.2)
  exact ⟨⟨f, fun y => y.elim⟩, (c.cls_eq_iff _ hz.symm).2
    (mem_relativeSingularCoboundaries_incl_iff.2 hf)⟩

/-- On a CW complex maps with the same class are homotopic. -/
theorem homotopic_of_cls_eq {X : TopCat.{0}} (hX : Topology.HasCWHomotopyType X)
    {f g : PairMap (linearSphereRing R) n (incl.obj X)} (h : c.cls f = c.cls g) :
    f.1.Homotopic g.1 :=
  LinearSphere.homotopic_of_isCoboundary hX (mem_relativeSingularCoboundaries_incl_iff.1
    ((c.cls_eq_iff f (c.equiv_cls g)).1 h))

/-- The class of the constant map at the unit is `1`. -/
theorem cls_eq_one {X : TopCat.{0}} {f : PairMap (linearSphereRing R) 0 (incl.obj X)}
    (hf : ∀ x, f.1 x = LinearSphereRing.one R) : c.cls f = E.one X := by
  obtain ⟨w, hw, h⟩ := c.equiv_one X
  refine (c.cls_eq_iff f h).2 ?_
  rw [LinearSphere.mapCocycle_eq_one hf, hw]
  exact (sub_self (fun _ => (1 : R))).symm ▸ Submodule.zero_mem _

/-- The cup product of singular cochains, by front and back faces. -/
theorem singularCupProduct_eq {X : TopCat.{0}} {m : ℕ} (a : (TopCat.toSSet.obj X) _⦋n⦌ → R)
    (b : (TopCat.toSSet.obj X) _⦋m⦌ → R) :
    singularCupProduct X a b = cochainCupAux (LinearMap.mul R R) n m (n + m) a b := by
  have h : SimplexCategory.subinterval 0 n (by omega) = frontFace n (n + m) :=
    simplexHom_ext_val _ _ fun i => show (i : ℕ) + 0 = min (i : ℕ) (n + m) by omega
  have h' : SimplexCategory.subinterval n m le_rfl = backFace m (n + m) :=
    simplexHom_ext_val _ _ fun i => show (i : ℕ) + n = n + m - (m - i) by omega
  funext s
  rw [singularCupProduct, h, h']
  rfl

/-- The class of a product of maps is the product of their classes. -/
theorem mul_cls {X : TopCat.{0}} {m : ℕ} (h : Int.ofNat n + Int.ofNat m = Int.ofNat (n + m))
    {f : PairMap (linearSphereRing R) n (incl.obj X)}
    {g : PairMap (linearSphereRing R) m (incl.obj X)}
    {p : PairMap (linearSphereRing R) (n + m) (incl.obj X)}
    (hp : ∀ x, p.1 x = LinearSphereRing.product rfl (f.1 x) (g.1 x)) :
    E.mul X h (c.cls f) (c.cls g) = c.cls p := by
  obtain ⟨w, hw, e⟩ := c.equiv_mul X h (c.equiv_cls f) (c.equiv_cls g)
  refine ((c.cls_eq_iff p e).2 ?_).symm
  rw [hw, singularCupProduct_eq]
  refine LinearSphere.mapCocycle_product_sub_mem (X := X) rfl hp ?_
  rintro _ ⟨y, rfl⟩
  exact y.elim

/-- The connecting homomorphism sends the class of a map to that of the suspended map. -/
theorem δ_cls {t : C(P.fst, unitInterval)} {f : C(P.fst, LinearSphere R n)}
    {b : PairMap (linearSphereRing R) n (incl.obj P.snd)}
    {p : PairMap (linearSphereRing R) (n + 1) P}
    (hb : ∀ y, t (P.map y) = 0 ∧ b.1 y = (linearSphereRing R).obj.base n ∨
      t (P.map y) = 1 ∧ b.1 y = f (P.map y))
    (hp : ∀ x, p.1 x = LinearSphereRing.product (Nat.add_comm 1 n) (LinearSphere.loop R (t x))
      (f x)) :
    ((E.δ (Int.ofNat n)).app (op P)).hom (c.cls b) = c.cls p := by
  obtain ⟨a, ha, ha'⟩ := LinearSphere.exists_coboundary_suspension (i := P.map.hom) (b := b.1) hb hp
  obtain ⟨w, hw, hδ⟩ := c.equiv_δ P (c.equiv_cls b) a ha
  rw [LinearSphere.singularCochainCoboundary_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul] at hw
  exact ((c.cls_eq_iff p hδ).2 (hw ▸ ha')).symm

/-- The Eilenberg–MacLane ring spectrum of `R`, together with the theory `E`. -/
def represented (hE : IsBoundaryLinear E) : RepresentedTheory.{0} where
  spectrum := linearSphereRing R
  theory := E
  cls {n k} h P f := (show Int.ofNat n = k from h) ▸ c.cls f
  map_cls {n k} h P Q g f f' e := by
    subst h
    exact c.map_cls g e
  exists_cls {n k} h _ X hX x := by
    subst h
    exact c.exists_cls_eq hX x
  homotopic {n k} h _ X hX f g e := by
    subst h
    exact c.homotopic_of_cls_eq hX e
  cls_one X f hf := c.cls_eq_one hf
  cls_mul {n m l} h {i j k} hi hj hk hij X f g p hp := by
    subst h hi hj hk
    exact c.mul_cls hij hp
  isBoundaryLinear := hE
  δ_cls {n k} h h' P t f b p hb hp := by
    subst h
    exact c.δ_cls hb hp

end SingularCocycles

end ComplementaryLemmas
