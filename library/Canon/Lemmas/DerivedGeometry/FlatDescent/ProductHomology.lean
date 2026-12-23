import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroProducts
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Homology of products of semifree algebras

When maps of semifree algebras give a product of animated algebras in the homotopy category, the
homology of the source is, in every degree, the product of the homology of the targets: classes
of maps from spheres are a product invariant, and they are pairs of homology classes.

## Main results

* `DerivedGeometry.bijective_homologyModuleMap_of_isLimit_animatedFan`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory Limits SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}

/-- A morphism between equal objects sends equal elements to equal elements. -/
theorem hom_eqToHom_comp_heq {X X' Y Y' : CommAlgCat.{u} k} (f : X ⟶ Y) (h : X' = X) (h' : Y = Y')
    {a : X'} {b : X} (hab : a ≍ b) : (eqToHom h ≫ f ≫ eqToHom h').hom a ≍ f.hom b := by
  subst h h' hab
  simp

/-- The morphism of an edge of the nerve on elements. -/
theorem homEquiv_hom_heq {x y : ComposableArrows (CommAlgCat.{u} k) 0}
    (e : (nerve (CommAlgCat.{u} k)).Edge x y)
    {F : ComposableArrows (CommAlgCat.{u} k) (op ⦋1⦌ : SimplexCategoryᵒᵖ).unop.len}
    (hF : e.edge = F) {a : (nerveEquiv x : CommAlgCat.{u} k)} {b : F.obj (0 : Fin 2)}
    (hab : a ≍ b) :
    (nerve.homEquiv e).hom a ≍ (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom b := by
  subst hF
  exact hom_eqToHom_comp_heq _ _ _ hab

/-- The class of maps from the sphere of a pair of cycles. -/
def pairClass (R : CommDGAlgCat.{u} k) (n : ℕ) (a : zeroCycles R)
    (c : homogeneousCycles R (n : ℤ)) :
    π₀ (sHom (animatedAlgebras.sphere.{u} n) (pointsSpace R ⟨1⟩)) :=
  classOf _ (pointsOfCycleMaps (a := ⟨1⟩)
    (MvPolynomial.aeval fun _ => sphereCycle a c : MvPolynomial (Fin 1) k →ₐ[k] _))

/-- The point of a subalgebra that an element is. -/
private theorem toSubalgebraHom_point {A : Type u} [CommRing A] [Algebra k A] {S : Subalgebra k A}
    (x : S) : toSubalgebraHom (AlgebraPresheaf.pointOf (M := subalgebraObj S) fun _ : Fin 1 => x) =
      MvPolynomial.aeval fun _ => x :=
  rfl

theorem sphereClass_sphereCycle (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) {n : ℕ}
    (a : zeroCycles (simplexAlgebra σ i).1)
    (c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)) :
    (sphereClass σ i n (sphereCycle a c) :
      π₀ (sHom (animatedAlgebras.sphere.{u} n) (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩))) =
      pairClass (simplexAlgebra σ i).1 n a c :=
  congrArg (fun ψ => classOf _ (pointsOfCycleMaps (a := ⟨1⟩) ψ))
    (toSubalgebraHom_point (sphereCycle a c))

variable [Algebra ℚ k]

set_option maxHeartbeats 1000000 in
/-- Two pairs of cycles have one class exactly when they differ by boundaries. -/
theorem pairClass_eq_iff (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {n : ℕ}
    (a a' : zeroCycles R.1) (c c' : homogeneousCycles R.1 (n : ℤ)) :
    pairClass R.1 n a c = pairClass R.1 n a' c' ↔
      (∃ b ∈ R.1.obj.deg 1, R.1.obj.d b = (a - a').1) ∧
        toHomologyModule R.1 (n : ℤ) c = toHomologyModule R.1 (n : ℤ) c' := by
  suffices key : ∀ (σ : (DGAlgebra k).obj (op ⦋0⦌))
      (a a' : zeroCycles (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1)
      (c c' : homogeneousCycles (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1 (n : ℤ)),
      pairClass (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1 n a c = pairClass _ n a' c' ↔
      (∃ b ∈ (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1.obj.deg 1,
        (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1.obj.d b = (a - a').1) ∧
        toHomologyModule (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1 (n : ℤ) c =
          toHomologyModule (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1 (n : ℤ) c' from
    key (algebraVertex R) a a' c c'
  intro σ a a' c c'
  have h : sphereCycle a c = sphereCycle (n := n) (a - a') (c - c') + sphereCycle a' c' := by
    rw [← sphereCycle_add, sub_add_cancel, sub_add_cancel]
  rw [← sphereClass_sphereCycle, ← sphereClass_sphereCycle]
  refine Iff.trans (b := sphereClass (m := op ⦋0⦌) σ (0 : Fin 1) n (sphereCycle a c) =
    sphereClass (m := op ⦋0⦌) σ (0 : Fin 1) n (sphereCycle a' c')) Iff.rfl ?_
  rw [h, map_add, add_eq_right, sphereClass_eq_zero_iff,
    ← sub_eq_zero
      (b := toHomologyModule (simplexAlgebra (m := op ⦋0⦌) σ (0 : Fin 1)).1 (n : ℤ) c'),
    ← map_sub, toHomologyModule_eq_zero_iff]

/-- Every class is that of a pair of cycles. -/
theorem surjective_pairClass (R : CommDGAlgCat.{u} k) (n : ℕ)
    (x : π₀ (sHom (animatedAlgebras.sphere.{u} n) (pointsSpace R ⟨1⟩))) :
    ∃ a c, pairClass R n a c = x := by
  obtain ⟨f, hf⟩ := classOf_surjective (animatedAlgebras.sphere.{u} n)
    (classMap (animatedAlgebras.sphere.{u} n) (pointsEval R) x)
  obtain ⟨a, c, ha, hda, hc, hdc, e⟩ := exists_classOf_eq_sphereMap f
  refine ⟨⟨a, ha, hda⟩, ⟨c, hc, hdc⟩, (bijective_classMap_pointsEval _ _).1 ?_⟩
  rw [pairClass, classMap_classOf, pointsOfCycleMaps_pointsEval, ← hf, e]
  rfl

omit [Algebra ℚ k] in
set_option maxHeartbeats 1000000 in
/-- The map of animated algebras of a map of semifree algebras on classes of pairs of cycles. -/
theorem invariantAlgebra_map_pairClass {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) (n : ℕ) (a : zeroCycles R.1) (c : homogeneousCycles R.1 (n : ℤ)) :
    (nerve.homEquiv (((algebraEdge φ).map (toAnimated k)).map (invariantAlgebra
        (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))))).hom
        (pairClass R.1 n a c) =
      pairClass S.1 n (zeroCyclesMap φ a) ⟨φ.hom.toAlgHom c.1, map_mem_cycles φ c.2⟩ := by
  have h := homEquiv_hom_heq (((algebraEdge φ).map (toAnimated k)).map (invariantAlgebra
        (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))))
    (F := animatedAlgebras.sphereClasses n ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge)) rfl
    (a := pairClass R.1 n a c)
    (b := sphereClass (m := op ⦋1⦌) (algebraEdge φ).edge (0 : Fin 2) n (sphereCycle a c))
    (heq_of_eq (sphereClass_sphereCycle (m := op ⦋1⦌) (algebraEdge φ).edge (0 : Fin 2)
      a c).symm)
  have h' := (sphereClasses_map_sphereClass (m := op ⦋1⦌) (algebraEdge φ).edge n
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) (sphereCycle a c)).trans
    ((congrArg (sphereClass (m := op ⦋1⦌) (algebraEdge φ).edge (1 : Fin 2) n)
      (cycleMapsPostcomp_sphereCycle
        (R := (simplexAlgebra (m := op ⦋1⦌) (algebraEdge φ).edge (0 : Fin 2)).1) _ a c)).trans
        (sphereClass_sphereCycle (m := op ⦋1⦌) (algebraEdge φ).edge (1 : Fin 2) _ _))
  refine (eq_of_heq (h.trans (heq_of_eq h'))).trans ?_
  exact congrArg (fun ψ : R.1 ⟶ S.1 => pairClass S.1 n (zeroCyclesMap ψ a)
    ⟨ψ.hom.toAlgHom c.1, map_mem_cycles ψ c.2⟩) (simplexMap_algebraEdge φ)

/-- **Homology of a product of semifree algebras.** Maps of semifree algebras whose maps of
animated algebras form a product in the homotopy category are jointly bijective on homology. -/
theorem bijective_homologyModuleMap_of_isLimit_animatedFan {N : ℕ}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {S : Fin N → {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : ∀ j, R.1 ⟶ (S j).1)
    (hlim : Nonempty (IsLimit (Fan.mk _ fun j =>
      homotopyHom ((algebraEdge (φ j)).map (toAnimated k))))) (d : ℤ) :
    Function.Bijective fun (x : R.1.homologyModule d) j => homologyModuleMap (φ j) d x := by
  rcases lt_or_ge d 0 with hd | hd
  · have := subsingleton_homologyModule_of_neg R hd
    have := fun j => subsingleton_homologyModule_of_neg (S j) hd
    exact ⟨fun x y _ => Subsingleton.elim x y, fun z => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, d = (m : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd).symm⟩
  choose e key he using fun j => show ∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R))
      ((toAnimated k).app _ (algebraVertex (S j))), (∀ a c,
      (nerve.homEquiv (e.map (invariantAlgebra
        (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))))).hom
          (pairClass R.1 n a c) = pairClass (S j).1 n (zeroCyclesMap (φ j) a)
            ⟨(φ j).hom.toAlgHom c.1, map_mem_cycles (φ j) c.2⟩) ∧
      homotopyHom ((algebraEdge (φ j)).map (toAnimated k)) = homotopyHom e from
    ⟨_, invariantAlgebra_map_pairClass (φ j) n, rfl⟩
  have hb := animatedAlgebras.bijective_invariantAlgebra_of_isLimit_fan
    (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n)) e
    (funext he ▸ hlim)
  constructor
  · intro x y h
    obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ x
    obtain ⟨c', rfl⟩ := toHomologyModule_surjective _ y
    refine ((pairClass_eq_iff R 0 0 c c').1 (hb.1 (funext fun j => ?_))).2
    refine (key j 0 c).trans (Eq.trans ?_ (key j 0 c').symm)
    refine (pairClass_eq_iff (S j) _ _ _ _).2
      ⟨⟨0, zero_mem _, by rw [sub_self]; exact map_zero _⟩, ?_⟩
    exact (homologyModuleMap_toHomologyModule _ _ c).symm.trans
      ((congrFun h j).trans (homologyModuleMap_toHomologyModule _ _ c'))
  · intro z
    choose c hc using fun j => toHomologyModule_surjective _ (z j)
    obtain ⟨x, hx⟩ := hb.2 fun j => pairClass (S j).1 n 0 (c j)
    obtain ⟨a, p, rfl⟩ := surjective_pairClass R.1 n x
    refine ⟨toHomologyModule R.1 (n : ℤ) p, funext fun j => ?_⟩
    exact (homologyModuleMap_toHomologyModule _ _ p).trans
      (((pairClass_eq_iff (S j) _ _ _ _).1 ((key j a p).symm.trans (congrFun hx j))).2.trans (hc j))

end DerivedGeometry

end
