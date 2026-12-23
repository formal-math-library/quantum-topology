import Canon.AlgebraicTopology.GeneralizedCohomology.Basic.Sanity
import Canon.Lemmas.CWComplex.HomotopyType
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Ordinary cohomology in degree zero and the discrete ring

Let `R` be a commutative ring. The zeroth singular cohomology group of a space `X` with coefficients
in `R` is the ring of functions on the set of path components of `X`, with the cup product as
product. If the path components of `X` are open, for instance if `X` is homotopy equivalent to a CW
complex, these functions are the continuous maps from `X` to the ring `R` with the discrete
topology, and homotopic maps to `R` are equal. So the discrete ring `R` represents the degree zero
of ordinary cohomology, with its sums and products.

## Main definitions and results

* `ComplementaryLemmas.Spectral.ordinary R`: singular cohomology with coefficients in `R` and the cup
  product.
* `ComplementaryLemmas.Spectral.ordinaryZeroEquiv R X`: the classes of degree zero are the functions on the
  set of path components; `ordinaryZeroEquiv_map`, `ordinaryZeroEquiv_mul` and
  `ordinaryZeroEquiv_one` say what becomes of induced maps, products and the unit.
* `ComplementaryLemmas.Spectral.discreteRep R hX`: the classes of degree zero are the homotopy classes of
  maps to the discrete ring `R`; this is natural (`discreteRep_comp`), and pointwise sums and
  products go to sums and cup products (`discreteRep_add`, `discreteRep_mul`).
* `ComplementaryLemmas.Spectral.isOpen_pathComponent_of_exists_CWComplex`: the path components of a space
  of the homotopy type of a CW complex are open.
-/

universe u

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularCup

namespace ComplementaryLemmas.Spectral

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- Singular cohomology with coefficients in the ring `R` and the cup product. -/
noncomputable abbrev ordinary : _root_.MultiplicativeCohomologyTheory.{u} :=
  CohomologyTheorySanity.ofRelative (TopPair.MultiplicativeCohomologyTheory.singular R)

variable {R X} in
/-- The relative cocycles of degree zero for the empty subset are the functions on the points that
are constant on path components. -/
theorem mem_relativeSingularCocycles_zero_iff (c : (TopCat.toSSet.obj X) _⦋0⦌ → R) :
    c ∈ relativeSingularCocycles R R X {(∅ : Set X)} 0 ↔
      ∀ x y : X, Joined x y →
        c (SingularSimplex.vertexAt x) = c (SingularSimplex.vertexAt y) := by
  have h₁ : c ∈ relativeSingularCochains R R X {(∅ : Set X)} 0 :=
    (mem_familyCochains_iff R X _ _ _).2 (by
      rintro σ ⟨A, rfl, hσ⟩
      exact absurd (Set.subset_empty_iff.1 hσ) (Set.range_nonempty _).ne_empty)
  have h₂ : singularCochainCoboundary R R X 0 c = singularCoboundary R X R 0 c := by
    funext σ
    rw [singularCoboundary_apply_eq_sum]
    simp only [singularCochainCoboundary, pow_zero, one_smul, LinearMap.sum_apply,
      Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply]
    rfl
  rw [← mem_singularCocycles_zero_iff (R := R), mem_singularCocycles_iff, ← h₂]
  exact ⟨fun h => h.2, fun h => ⟨h₁, h⟩⟩

/-- The classes of degree zero of the cochains of `X` are the functions on the set of path
components. -/
noncomputable def relativeZeroEquiv :
    relativeSingularCohomology R R X {(∅ : Set X)} 0 ≃+ (ZerothHomotopy X → R) :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [eq_bot_iff]
    intro φ hφ
    exact Subtype.ext ((Submodule.mem_bot R).1 hφ))).toAddEquiv.trans
  { toFun := fun φ => ZerothHomotopy.lift
      (fun x => (φ : (TopCat.toSSet.obj X) _⦋0⦌ → R) (SingularSimplex.vertexAt x))
      fun x y p => (mem_relativeSingularCocycles_zero_iff _).1 φ.2 x y ⟨p⟩
    invFun := fun g => ⟨fun v => g (ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv v)),
      (mem_relativeSingularCocycles_zero_iff _).2 fun x y h => congrArg g (Quotient.sound h)⟩
    left_inv := fun φ => by
      ext v
      exact congrArg _ (SingularSimplex.vertexAt_toSSetObj₀Equiv v)
    right_inv := fun g => by
      funext c
      induction c with
      | mk x => rfl
    map_add' := fun φ ψ => by
      funext c
      induction c with
      | mk x => rfl }

/-- The ring of degree zero of a space is the ring of functions on its set of path components. -/
noncomputable def ordinaryZeroEquiv :
    (incl.op ⋙ (ordinary R).A 0).obj (op X) ≃+ (ZerothHomotopy X → R) :=
  ((((TopPair.MultiplicativeCohomologyTheory.singular R).A 0).mapIso
    (emptyIso X).op).addCommGroupIsoToAddEquiv.trans (subEquiv R (∅ : Set X) 0)).trans
      (relativeZeroEquiv R X)

variable {R X}

/-- The function of the class of a cocycle takes at the path component of a point the value of the
cocycle at the point. -/
theorem relativeZeroEquiv_mk (z : relativeSingularCocycles R R X {(∅ : Set X)} 0) (x : X) :
    relativeZeroEquiv R X (Submodule.Quotient.mk z) (ZerothHomotopy.mk x) =
      (z : (TopCat.toSSet.obj X) _⦋0⦌ → R) (SingularSimplex.vertexAt x) :=
  rfl

/-- The function of the pullback of a class is the pullback of its function. -/
theorem relativeZeroEquiv_map {Y : TopCat.{u}} (f : X ⟶ Y)
    (c : relativeSingularCohomology R R Y {(∅ : Set Y)} 0) (x : X) :
    relativeZeroEquiv R X
        (relativeSingularCohomologyMap R R f (Set.mapsTo_empty f ∅) 0 c) (ZerothHomotopy.mk x) =
      relativeZeroEquiv R Y c (ZerothHomotopy.mk (f x)) := by
  induction c using Submodule.Quotient.induction_on with | _ z => ?_
  rfl

/-- The function of the pullback of a class along a map is the pullback of its function. -/
theorem ordinaryZeroEquiv_map {Y : TopCat.{u}} (f : X ⟶ Y)
    (c : (incl.op ⋙ (ordinary R).A 0).obj (op Y)) (x : X) :
    ordinaryZeroEquiv R X (((incl.op ⋙ (ordinary R).A 0).map f.op).hom c) (ZerothHomotopy.mk x) =
      ordinaryZeroEquiv R Y c (ZerothHomotopy.mk (f x)) := by
  refine Eq.trans ?_ (relativeZeroEquiv_map f (subEquiv R (∅ : Set Y) 0
    (CohomologyTheorySanity.toEmpty (TopPair.MultiplicativeCohomologyTheory.singular R) 0 Y c)) x)
  refine congrArg (fun c => relativeZeroEquiv R X c (ZerothHomotopy.mk x)) ?_
  refine Eq.trans ?_ (subEquiv_natural R f (Set.mapsTo_empty f ∅) 0 _)
  exact congrArg (subEquiv R (∅ : Set X) 0) (CohomologyTheorySanity.toEmpty_map
    (TopPair.MultiplicativeCohomologyTheory.singular R) f 0 c)

/-- The function of a cup product of classes of degree zero is the product of the functions. -/
theorem relativeZeroEquiv_triadCup (h : AdmitsProduct (∅ : Set X) ∅) (hW : (∅ : Set X) ∪ ∅ = ∅)
    (a b : relativeSingularCohomology R R X {(∅ : Set X)} 0) :
    relativeZeroEquiv R X (triadCup R X h hW 0 0 a b) =
      relativeZeroEquiv R X a * relativeZeroEquiv R X b := by
  induction a using Submodule.Quotient.induction_on with | _ z => ?_
  induction b using Submodule.Quotient.induction_on with | _ w => ?_
  let d : relativeSingularCocycles R R X {(∅ : Set X)} (0 + 0) :=
    ⟨singularCupProduct X z.1 w.1, cup_mem_cocycles R X ∅ ∅ 0 0 z.1 z.2 w.1 w.2⟩
  rw [triadCup_mk R X h hW 0 0 z w d (by rw [sub_self]; exact Submodule.zero_mem _)]
  funext c
  induction c with
  | mk x =>
    have e : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, (TopCat.toSSet.obj X).map g.op (SingularSimplex.vertexAt x) =
        SingularSimplex.vertexAt x := fun g => by
      rw [Subsingleton.elim g (𝟙 _), op_id, CategoryTheory.Functor.map_id]
      rfl
    exact congrArg₂ (fun v v' => z.1 v * w.1 v') (e _) (e _)

/-- The function of a product is the product of the functions. -/
theorem ordinaryZeroEquiv_mul (a b : (incl.op ⋙ (ordinary R).A 0).obj (op X)) :
    ordinaryZeroEquiv R X ((ordinary R).mul X (add_zero (0 : ℤ)) a b) =
      ordinaryZeroEquiv R X a * ordinaryZeroEquiv R X b := by
  let T := TopPair.MultiplicativeCohomologyTheory.singular R
  have h₁ := CohomologyTheorySanity.toEmpty_mul T X (add_zero (0 : ℤ)) a b
  have h₂ := triadMul_ofNat R (admitsProduct_empty_left (∅ : Set X)) (Set.union_empty ∅) 0 0
    (add_zero (0 : ℤ)) (CohomologyTheorySanity.toEmpty T 0 X a)
    (CohomologyTheorySanity.toEmpty T 0 X b)
  rw [castDeg_self] at h₂
  refine (congrArg (fun c => relativeZeroEquiv R X (subEquiv R (∅ : Set X) 0 c))
    (h₁.trans h₂)).trans ?_
  refine (congrArg (relativeZeroEquiv R X) ((subEquiv R (∅ : Set X) 0).apply_symm_apply _)).trans ?_
  exact relativeZeroEquiv_triadCup _ _ _ _

/-- The function of the unit is the constant function `1`. -/
theorem ordinaryZeroEquiv_one : ordinaryZeroEquiv R X ((ordinary R).one X) = 1 := by
  let T := TopPair.MultiplicativeCohomologyTheory.singular R
  refine (congrArg (fun c => relativeZeroEquiv R X (subEquiv R (∅ : Set X) 0 c))
    (CohomologyTheorySanity.toEmpty_ofEmpty T 0 X (T.one X))).trans ?_
  refine (congrArg (relativeZeroEquiv R X) (subEquiv_triadOne R X)).trans ?_
  funext c
  induction c with
  | mk x => rfl

/-! ### Maps to a discrete space -/

section Discrete

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]

/-- Points of a discrete space that are joined by a path are equal. -/
theorem eq_of_joined_discrete {a b : D} (h : Joined a b) : a = b := by
  have hb : b ∈ connectedComponent a :=
    pathComponent_subset_component a (mem_pathComponent_iff.2 h)
  rw [connectedComponent_eq_singleton] at hb
  exact hb.symm

/-- Maps to a discrete space are homotopic only if they are equal. -/
theorem homotopic_discrete_iff {Y : Type*} [TopologicalSpace Y] {g h : C(Y, D)} :
    g.Homotopic h ↔ g = h :=
  ⟨fun ⟨H⟩ => ContinuousMap.ext fun y => eq_of_joined_discrete ⟨H.evalAt y⟩, fun e => e ▸ .refl g⟩

/-- The homotopy classes of maps to a discrete space are the maps. -/
def homotopyClassesDiscreteEquiv {Y : Type*} [TopologicalSpace Y] :
    Quot (fun g h : C(Y, D) => g.Homotopic h) ≃ C(Y, D) where
  toFun := Quot.lift id fun _ _ => homotopic_discrete_iff.1
  invFun := Quot.mk _
  left_inv := by
    rintro ⟨g⟩
    rfl
  right_inv _ := rfl

/-- If the path components of `Y` are open, the maps from `Y` to a discrete space are the functions
on the set of path components. -/
def discreteMapEquiv {Y : Type*} [TopologicalSpace Y] (hY : ∀ y : Y, IsOpen (pathComponent y)) :
    C(Y, D) ≃ (ZerothHomotopy Y → D) where
  toFun g := ZerothHomotopy.lift g fun _ _ p => eq_of_joined_discrete ⟨p.map g.continuous⟩
  invFun f := ⟨fun y => f (ZerothHomotopy.mk y), continuous_iff_continuousAt.2 fun y =>
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
      ((hY y).mem_nhds (mem_pathComponent_self y)) fun _ hz => congrArg f (Quotient.sound hz))⟩
  left_inv g := rfl
  right_inv f := by
    funext c
    induction c with
    | mk y => rfl

end Discrete

/-- A space homotopy equivalent to a CW complex has open path components. -/
theorem isOpen_pathComponent_of_exists_CWComplex {Y : Type u} [TopologicalSpace Y]
    (h : ∃ (K : Type u) (_ : TopologicalSpace K), T2Space K ∧
      Nonempty (Topology.CWComplex (Set.univ : Set K)) ∧
        Nonempty (ContinuousMap.HomotopyEquiv Y K)) (y : Y) : IsOpen (pathComponent y) := by
  obtain ⟨K, _, _, ⟨_⟩, ⟨e⟩⟩ := h
  exact Topology.CWComplex.isOpen_pathComponent_of_homotopyEquiv e y

/-! ### Ordinary cohomology in degree zero is represented by the discrete ring -/

section Representation

variable (R) [TopologicalSpace R] [DiscreteTopology R] {X : TopCat.{u}}
  (hX : ∀ x : X, IsOpen (pathComponent x))

/-- The homotopy classes of maps to the discrete ring `R` from a space with open path components are
the classes of degree zero in the ordinary cohomology with coefficients in `R`. -/
noncomputable def discreteRep :
    Quot (fun g h : C(X, R) => g.Homotopic h) ≃ (incl.op ⋙ (ordinary R).A 0).obj (op X) :=
  (homotopyClassesDiscreteEquiv.trans (discreteMapEquiv hX)).trans
    (ordinaryZeroEquiv R X).symm.toEquiv

variable {R}

/-- The class of a map has the values of the map. -/
theorem ordinaryZeroEquiv_discreteRep (g : C(X, R)) (x : X) :
    ordinaryZeroEquiv R X (discreteRep R hX (Quot.mk _ g)) (ZerothHomotopy.mk x) = g x :=
  congrFun ((ordinaryZeroEquiv R X).apply_symm_apply (discreteMapEquiv hX g)) (ZerothHomotopy.mk x)

variable {hX} in
/-- A class with the values of a map is the class of the map. -/
theorem discreteRep_eq (g : C(X, R)) (c : (incl.op ⋙ (ordinary R).A 0).obj (op X))
    (h : ∀ x, ordinaryZeroEquiv R X c (ZerothHomotopy.mk x) = g x) :
    discreteRep R hX (Quot.mk _ g) = c := by
  refine (ordinaryZeroEquiv R X).injective (funext fun a => ?_)
  induction a with
  | mk x => exact (ordinaryZeroEquiv_discreteRep hX g x).trans (h x).symm

/-- The identification is natural in the space. -/
theorem discreteRep_comp {Y : TopCat.{u}} (hY : ∀ y : Y, IsOpen (pathComponent y)) (f : X ⟶ Y)
    (g : C(Y, R)) :
    discreteRep R hX (Quot.mk _ (g.comp f.hom)) =
      ((incl.op ⋙ (ordinary R).A 0).map f.op).hom (discreteRep R hY (Quot.mk _ g)) :=
  discreteRep_eq _ _ fun x => (ordinaryZeroEquiv_map f _ x).trans
    (ordinaryZeroEquiv_discreteRep hY g (f x))

/-- Pointwise sums go to sums. -/
theorem discreteRep_add (g h k : C(X, R)) (e : ∀ x, k x = g x + h x) :
    discreteRep R hX (Quot.mk _ k) =
      discreteRep R hX (Quot.mk _ g) + discreteRep R hX (Quot.mk _ h) :=
  discreteRep_eq _ _ fun x => by
    rw [map_add, Pi.add_apply, ordinaryZeroEquiv_discreteRep, ordinaryZeroEquiv_discreteRep, e]

/-- Pointwise products go to cup products. -/
theorem discreteRep_mul (g h k : C(X, R)) (e : ∀ x, k x = g x * h x) :
    discreteRep R hX (Quot.mk _ k) = (ordinary R).mul X (add_zero (0 : ℤ))
      (discreteRep R hX (Quot.mk _ g)) (discreteRep R hX (Quot.mk _ h)) :=
  discreteRep_eq _ _ fun x => by
    rw [ordinaryZeroEquiv_mul, Pi.mul_apply, ordinaryZeroEquiv_discreteRep,
      ordinaryZeroEquiv_discreteRep, e]

end Representation

end ComplementaryLemmas.Spectral
