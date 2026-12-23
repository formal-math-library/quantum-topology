import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.SplitPairs
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.CellGenerators
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Inverting a cycle of degree zero in a semifree algebra

For a cycle `a` of degree zero, adjoin `t` of degree zero and `u` of degree one with
`d u = a t - 1`: a semifree model of the localisation. Its linear complex is that of the algebra,
over the new `H₀`, with a line in degree zero and one in degree one, matched by the class of `a`.

* `DerivedGeometry.Localisation.algebra a`, `generators G a`, `incl a`;
* `DerivedGeometry.Localisation.isUnit_mapZeroHomology`,
  `DerivedGeometry.Localisation.classMap_surjective`: its `H₀`;
* `DerivedGeometry.Localisation.linearD_baseMap`, `linearD_inverterIndex`: its linear complex.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)

/-- The variable to be the inverse, as a cell of degree zero. -/
abbrev inverseCells (A : CommDGAlgCat.{u} k) : CellExtension A :=
  CellExtension.ofCycles A (ι := PUnit.{u + 1}) (fun _ => 0) (fun _ => 0) (fun _ => zero_mem _)
    fun _ => map_zero _

/-- The variable to be the inverse, as a cycle. -/
def inverseCycle (A : CommDGAlgCat.{u} k) : (inverseCells A).total.zeroCycles :=
  ⟨(inverseCells A).gen PUnit.unit, (inverseCells A).gen_mem PUnit.unit, by
    rw [CellExtension.d_gen]
    exact map_zero _⟩

/-- The cycle that has to bound. -/
def relation : (inverseCells A).total.zeroCycles :=
  zeroCyclesMap (inverseCells A).incl a * inverseCycle A - 1

/-- The cell bounding the relation. -/
abbrev inverterCells : CellExtension (inverseCells A).total :=
  CellExtension.ofCycles (inverseCells A).total (ι := PUnit.{u + 1}) (fun _ => 1)
    (fun _ => (relation a).1) (fun _ => by simpa using (relation a).2.1)
    fun _ => (relation a).2.2

/-- The localised algebra. -/
def algebra : CommDGAlgCat.{u} k :=
  (inverterCells a).total

/-- The map from the algebra to its localisation. -/
def incl : A ⟶ algebra a :=
  (inverseCells A).incl ≫ (inverterCells a).incl

/-- The inverse, as a cycle. -/
def inverse : (algebra a).zeroCycles :=
  zeroCyclesMap (inverterCells a).incl (inverseCycle A)

variable (G : FreeGenerators A)

/-- The generators of the localisation. -/
def generators : FreeGenerators (algebra a) :=
  (inverterCells a).generators ((inverseCells A).generators G)

/-- The index of a generator of the algebra. -/
def baseIndex (i : G.Index) : (generators a G).Index :=
  (inverterCells a).baseIndex ((inverseCells A).generators G) ((inverseCells A).baseIndex G i)

/-- The index of the inverse. -/
def inverseIndex : (generators a G).Index :=
  (inverterCells a).baseIndex ((inverseCells A).generators G)
    ((inverseCells A).cellIndex G PUnit.unit)

/-- The index of the generator of degree one. -/
def inverterIndex : (generators a G).Index :=
  (inverterCells a).cellIndex ((inverseCells A).generators G) PUnit.unit

theorem degree_baseIndex (i : G.Index) :
    (generators a G).degree (baseIndex a G i) = G.degree i := rfl

theorem degree_inverseIndex : (generators a G).degree (inverseIndex a G) = 0 := rfl

theorem degree_inverterIndex : (generators a G).degree (inverterIndex a G) = 1 := rfl

theorem gen_baseIndex (i : G.Index) :
    (generators a G).gen (baseIndex a G i) = (incl a).hom.toAlgHom (G.gen i) := rfl

theorem gen_inverseIndex : (generators a G).gen (inverseIndex a G) = (inverse a).1 := rfl

/-- Every generator is one of the algebra or one of the two new ones. -/
theorem index_cases (i : (generators a G).Index) :
    (∃ j, i = baseIndex a G j) ∨ i = inverseIndex a G ∨ i = inverterIndex a G := by
  rcases (inverterCells a).generators_cases ((inverseCells A).generators G) i with
    ⟨l, rfl⟩ | ⟨e, rfl⟩
  · rcases (inverseCells A).generators_cases G l with ⟨j, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem baseIndex_injective : Function.Injective (baseIndex a G) := fun _ _ h =>
  (CellExtension.baseIndex_inj _ _).1 ((CellExtension.baseIndex_inj _ _).1 h)

theorem baseIndex_ne_inverseIndex (i : G.Index) : baseIndex a G i ≠ inverseIndex a G := fun h =>
  CellExtension.baseIndex_ne_cellIndex _ _ _ _ ((CellExtension.baseIndex_inj _ _).1 h)

theorem baseIndex_ne_inverterIndex (i : G.Index) : baseIndex a G i ≠ inverterIndex a G :=
  CellExtension.baseIndex_ne_cellIndex _ _ _ _

theorem inverseIndex_ne_inverterIndex : inverseIndex a G ≠ inverterIndex a G :=
  CellExtension.baseIndex_ne_cellIndex _ _ _ _

/-- The differential of the generator of degree one. -/
theorem d_gen_inverterIndex :
    (algebra a).obj.d ((generators a G).gen (inverterIndex a G)) =
      (incl a).hom.toAlgHom a.1 * (inverse a).1 - 1 := by
  refine (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_
  show (inverterCells a).incl.hom.toAlgHom
    ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
  rw [map_sub, map_mul, map_one]
  rfl

/-- The map on `H₀`. -/
abbrev zeroMap : A.zeroHomology →ₐ[k] (algebra a).zeroHomology :=
  mapZeroHomology (incl a)

include G in
theorem mapZeroHomology_mul_inverse :
    zeroMap a (A.toZeroHomology a) * (algebra a).toZeroHomology (inverse a) = 1 := by
  have h := (generators a G).classZero_d ((generators a G).gen (inverterIndex a G))
  rw [d_gen_inverterIndex, map_sub, map_mul, map_one, sub_eq_zero, classZero_map _ G,
    show G.classZero a.1 = A.toZeroHomology a from congrArg A.toZeroHomology
      (Subtype.ext (DirectSum.decompose_of_mem_same _ a.2.1)),
    show (generators a G).classZero (inverse a).1 = (algebra a).toZeroHomology (inverse a) from
      congrArg (algebra a).toZeroHomology
        (Subtype.ext (DirectSum.decompose_of_mem_same _ (inverse a).2.1))] at h
  exact h

include G in
/-- The class of the cycle becomes a unit. -/
theorem isUnit_mapZeroHomology : IsUnit (zeroMap a (A.toZeroHomology a)) :=
  .of_mul_eq_one _ (mapZeroHomology_mul_inverse a G)

variable {n : ℕ} (x : Fin n → A.zeroCycles)

/-- The old coordinates and the inverse. -/
def coordinates : Fin (n + 1) → (algebra a).zeroCycles :=
  Fin.snoc (fun i => zeroCyclesMap (incl a) (x i)) (inverse a)

theorem classMap_coordinates_rename (p : MvPolynomial (Fin n) k) :
    Presentation.classMap (coordinates a x) (MvPolynomial.rename Fin.castSucc p) =
      zeroMap a (Presentation.classMap x p) :=
  DFunLike.congr_fun (show (Presentation.classMap (coordinates a x)).comp
      (MvPolynomial.rename Fin.castSucc) = (zeroMap a).comp (Presentation.classMap x) from
    MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Presentation.classMap,
        MvPolynomial.aeval_X, coordinates, Fin.snoc_castSucc]
      rfl) p

include G in
/-- The old coordinates and the inverse generate the new `H₀`. -/
theorem classMap_surjective (hx : Function.Surjective (Presentation.classMap x)) :
    Function.Surjective (Presentation.classMap (coordinates a x)) := by
  intro h
  obtain ⟨r, hr, rfl⟩ := (generators a G).exists_classZero_eq h
  refine (generators a G).deg_induction
    (C := fun r => ∃ p, Presentation.classMap (coordinates a x) p = (generators a G).classZero r)
    ⟨1, by rw [map_one, map_one]⟩ ⟨0, by rw [map_zero, map_zero]⟩
    (fun r r' ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add, map_add, hp, hq]⟩)
    (fun c r ⟨p, hp⟩ => ⟨c • p, by rw [map_smul, map_smul, hp]⟩) ?_ hr
  intro i hi r ⟨p, hp⟩
  rcases index_cases a G i with ⟨j, rfl⟩ | rfl | rfl
  · obtain ⟨q, hq⟩ := hx (G.classZero (G.gen j))
    refine ⟨MvPolynomial.rename Fin.castSucc q * p, ?_⟩
    rw [map_mul, map_mul, hp, classMap_coordinates_rename, hq, gen_baseIndex, classZero_map _ G]
  · refine ⟨MvPolynomial.X (Fin.last n) * p, ?_⟩
    rw [map_mul, map_mul, hp, ← Presentation.classZero_substitution (generators a G),
      Presentation.substitution_X, coordinates, Fin.snoc_last, gen_inverseIndex]
  · rw [degree_inverterIndex] at hi
    omega

include G in
/-- A map to an algebra in degree zero that inverts the class factors through the localisation. -/
theorem exists_zeroHomology_hom {B : Type u} [CommRing B] [Algebra k B]
    (χ : A.zeroHomology →ₐ[k] B) (b : B) (hb : χ (A.toZeroHomology a) * b = 1) :
    ∃ θ : (algebra a).zeroHomology →ₐ[k] B, θ.comp (zeroMap a) = χ ∧
      θ ((algebra a).toZeroHomology (inverse a)) = b := by
  let S := ofAlgebra k B
  let g₀ : A ⟶ S := ObjectProperty.homMk
    { toAlgHom := χ.comp G.classZero
      map_mem := fun {m r} hr => by
        show χ (G.classZero r) ∈ degreeZeroDeg k B m
        rcases eq_or_ne m 0 with rfl | hm
        · exact mem_degreeZeroDeg_zero _
        · rw [G.classZero_of_ne hm hr, map_zero]
          exact zero_mem _
      map_d := fun r => (congrArg χ (G.classZero_d r)).trans (map_zero χ) }
  let g₁ : (inverseCells A).total ⟶ S :=
    CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero A.obj.d) g₀ (y := fun _ => b)
      (fun _ => mem_degreeZeroDeg_zero _) fun _ => (map_zero g₀.hom.toAlgHom).symm
  have h₁ : ∀ r, g₁.hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom r) =
      χ (G.classZero r) := fun r =>
    DFunLike.congr_fun (congrArg (fun F : A ⟶ S => F.hom.toAlgHom)
      (show (inverseCells A).incl ≫ g₁ = g₀ from CellExtension.incl_lift _ _ _)) r
  have hz : g₁.hom.toAlgHom (relation a).1 = 0 := by
    show g₁.hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = 0
    rw [map_sub, map_mul, map_one, h₁,
      show g₁.hom.toAlgHom (inverseCycle A).1 = b from CellExtension.lift_gen _ _ _ _,
      show G.classZero a.1 = A.toZeroHomology a from congrArg A.toZeroHomology
        (Subtype.ext (DirectSum.decompose_of_mem_same _ a.2.1))]
    exact sub_eq_zero.2 hb
  let g₂ : algebra a ⟶ S :=
    CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 1) (fun _ => (relation a).1)
      (fun _ => by simpa using (relation a).2.1) (fun _ => (relation a).2.2) g₁ (y := fun _ => 0)
      (fun _ => zero_mem _) fun _ => (map_zero S.obj.d).trans hz.symm
  have h₂ : ∀ r, g₂.hom.toAlgHom ((inverterCells a).incl.hom.toAlgHom r) = g₁.hom.toAlgHom r :=
    fun r => DFunLike.congr_fun (congrArg (fun F : (inverseCells A).total ⟶ S => F.hom.toAlgHom)
      (show (inverterCells a).incl ≫ g₂ = g₁ from CellExtension.incl_lift _ _ _)) r
  let θ : (algebra a).zeroHomology →ₐ[k] B :=
    Ideal.Quotient.liftₐ (algebra a).zeroBoundaries
      (g₂.hom.toAlgHom.comp (algebra a).zeroCycles.val) fun z hz => by
      obtain ⟨y, -, hyz⟩ := hz
      show g₂.hom.toAlgHom z.1 = 0
      rw [← hyz, g₂.hom.map_d]
      rfl
  refine ⟨θ, AlgHom.ext fun h => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) h
    refine (h₂ _).trans ((h₁ z.1).trans (congrArg χ ?_))
    exact congrArg A.toZeroHomology (Subtype.ext (DirectSum.decompose_of_mem_same _ z.2.1))
  · exact (h₂ _).trans (CellExtension.lift_gen _ _ _ _)

section Linear

/-- Old chains inside the new complex. -/
def baseMap :
    (G.Index →₀ (algebra a).zeroHomology) →ₗ[(algebra a).zeroHomology]
      (generators a G).LinearModule :=
  Finsupp.lmapDomain _ _ (baseIndex a G)

theorem baseMap_apply (z : G.Index →₀ (algebra a).zeroHomology) (i : G.Index) :
    baseMap a G z (baseIndex a G i) = z i :=
  Finsupp.mapDomain_apply (baseIndex_injective a G) z i

theorem baseMap_apply_of_forall_ne {j : (generators a G).Index}
    (hj : ∀ i, baseIndex a G i ≠ j) (z : G.Index →₀ (algebra a).zeroHomology) :
    baseMap a G z j = 0 :=
  Finsupp.mapDomain_of_notMem_range z j (by rintro ⟨i, hi⟩; exact hj i hi)

/-- The linear part of an old element. -/
theorem linearPart_incl (r : A.obj.carrier) :
    (generators a G).linearPart ((incl a).hom.toAlgHom r) =
      baseMap a G (Amplitude.push (zeroMap a).toRingHom (G.linearPart r)) := by
  rw [linearPart_map (generators a G) G (incl a)]
  induction G.linearPart r using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, hp, hq, LinearMap.map_add, map_add]
  | single i c =>
    rw [linearComplexMap_single, ← gen_baseIndex a G i, FreeGenerators.linearPart_gen,
      Amplitude.push_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.mapDomain_single).symm

/-- The differential on old chains. -/
theorem linearD_baseMap (z : G.Index →₀ (algebra a).zeroHomology) :
    (generators a G).linearD (baseMap a G z) =
      baseMap a G (Amplitude.extendMap (zeroMap a).toRingHom G.linearD z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i c =>
    rw [Amplitude.extendMap_single, baseMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      FreeGenerators.linearD_single, gen_baseIndex, ← (incl a).hom.map_d, linearPart_incl,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_smul, FreeGenerators.linearD_single, one_smul]
    rfl

/-- The differential of the chain of the new generator of degree one. -/
theorem linearD_inverterIndex (c : (algebra a).zeroHomology) :
    (generators a G).linearD (Finsupp.single (inverterIndex a G) c) =
      Finsupp.single (inverseIndex a G) (c * zeroMap a (A.toZeroHomology a)) +
        (c * (algebra a).toZeroHomology (inverse a)) •
          baseMap a G (Amplitude.push (zeroMap a).toRingHom (G.linearPart a.1)) := by
  rw [FreeGenerators.linearD_single, d_gen_inverterIndex, map_sub,
    FreeGenerators.linearPart_one, sub_zero, FreeGenerators.linearPart_mul, linearPart_incl,
    classZero_map _ G, ← gen_inverseIndex a G, FreeGenerators.linearPart_gen, smul_add,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, smul_smul,
    gen_inverseIndex]
  rw [show G.classZero a.1 = A.toZeroHomology a from congrArg A.toZeroHomology
      (Subtype.ext (DirectSum.decompose_of_mem_same _ a.2.1)),
    show (generators a G).classZero (inverse a).1 = (algebra a).toZeroHomology (inverse a) from
      congrArg (algebra a).toZeroHomology
        (Subtype.ext (DirectSum.decompose_of_mem_same _ (inverse a).2.1))]

end Linear

end DerivedGeometry.Localisation

end
