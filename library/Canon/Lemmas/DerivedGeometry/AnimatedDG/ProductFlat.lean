import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DG.FiniteProduct
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors

/-!
# Products in the homotopy category of dg algebras have flat factors

Maps of one class induce one map on homology.  Hence the homology of a finite product in the
homotopy category of semifree algebras is the product of the homologies, so the projections are
flat and their spectra cover.

## Main results

* `DerivedGeometry.homologyModuleMap_eq_of_classOfHom_eq`: homotopy invariance.
* `DerivedGeometry.isFlatMap_of_isLimit_fan`: the projections of a product are flat.
* `DerivedGeometry.exists_mem_range_comap_of_isLimit_fan`: their spectra cover.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory CommDGAlgCat DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map bijective on homology is bijective on the homology of each degree. -/
theorem IsHomologyBijective.bijective_homologyModuleMap {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : IsHomologyBijective f) (m : ℤ) : Function.Bijective (homologyModuleMap f m) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := A) m c
    rw [homologyModuleMap_toHomologyModule] at hc
    obtain ⟨b, -, hb⟩ := (toHomologyModule_eq_zero_iff _).1 hc
    obtain ⟨w, hw⟩ := hf.2 z.1 z.2.2 ⟨b, hb⟩
    refine (toHomologyModule_eq_zero_iff z).2
      ⟨(decompose A.obj.deg w (m + 1)).1, (decompose A.obj.deg w (m + 1)).2, ?_⟩
    rw [d_decompose, hw, add_sub_cancel_right, decompose_of_mem_same _ z.2.1]
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := B) m c
    obtain ⟨a, b, ha, e⟩ := hf.1 z.1 z.2.2
    let a' : homogeneousCycles A m := ⟨(decompose A.obj.deg a m).1, (decompose A.obj.deg a m).2, by
      show A.obj.d _ = 0
      rw [d_decompose, ha, decompose_zero]
      rfl⟩
    refine ⟨toHomologyModule A m a', ?_⟩
    rw [homologyModuleMap_toHomologyModule, ← sub_eq_zero, ← map_sub,
      toHomologyModule_eq_zero_iff]
    refine ⟨-(decompose B.obj.deg b (m + 1)).1, neg_mem (decompose B.obj.deg b (m + 1)).2, ?_⟩
    rw [map_neg, d_decompose, add_sub_cancel_right, eq_sub_of_add_eq' e, decompose_sub]
    show -((decompose B.obj.deg z.1 m - decompose B.obj.deg (f.hom.toAlgHom a) m :
      B.obj.deg m) : B.obj.carrier) = f.hom.toAlgHom (decompose A.obj.deg a m).1 - z.1
    rw [Submodule.coe_sub, decompose_of_mem_same _ z.2.1, map_decompose, neg_sub]

/-- The maps on homology compose. -/
theorem homologyModuleMap_comp_apply {A B C : CommDGAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (m : ℤ) (c : A.homologyModule m) :
    homologyModuleMap (f ≫ g) m c = homologyModuleMap g m (homologyModuleMap f m c) := by
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := A) m c
  rfl

variable [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}

/-- Maps of one class induce one map on homology. -/
theorem homologyModuleMap_eq_of_classOfHom_eq {p q : X.1 ⟶ Y.1}
    (h : classOfHom (homOfMap q) = classOfHom (homOfMap p)) (m : ℤ) (c : X.1.homologyModule m) :
    homologyModuleMap p m c = homologyModuleMap q m c := by
  obtain ⟨r, h₁, h₀⟩ := (homMk_edgeOfHom_eq_iff _ _).1 h
  have face : ∀ (i : Fin 2) (g : X.1 ⟶ Y.1),
      (sHom X Y).δ i r = homEquiv' X Y (homOfMap g) →
      mapsUnderFormsEquiv X.1 Y.1 (op ⦋1⦌) r ≫ (tensorForms Y.1).map (SimplexCategory.δ i).op =
        g ≫ constants Y.1 (op ⦋0⦌) := fun i g hg =>
    (mapsUnderFormsEquiv_map (SimplexCategory.δ i).op r).symm.trans
      ((congrArg _ hg).trans (mapsUnderFormsEquiv_homOfMap g))
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := X.1) m c
  obtain ⟨b, hb⟩ := exists_d_eq_sub_of_homotopy _ (face 1 p h₁) (face 0 q h₀) z.2.2
  rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule, eq_comm,
    ← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
  refine ⟨(decompose Y.1.obj.deg b (m + 1)).1, (decompose Y.1.obj.deg b (m + 1)).2, ?_⟩
  rw [d_decompose, hb, add_sub_cancel_right, decompose_of_mem_same _
    (sub_mem (q.hom.map_mem z.2.1) (p.hom.map_mem z.2.1))]
  rfl

section Product

variable {n : ℕ} {S : Fin n → (semifreeAlgebras k).Obj} (φ : ∀ i, X.1 ⟶ (S i).1)
  (L : IsLimit (Fan.mk _ fun i => classOfHom (homOfMap (φ i))))

include L

/-- The homology of a product in the homotopy category is the product of the homologies. -/
theorem bijective_homologyModuleMap_of_isLimit_classFan (m : ℤ) :
    Function.Bijective fun (c : X.1.homologyModule m) i => homologyModuleMap (φ i) m c := by
  let P := finiteProduct fun i => (S i).1
  have hneg : ∀ Z : {R : CommDGAlgCat.{u} k // IsSemifree R}, ∀ j : ℤ, j < 0 →
      ∀ a ∈ Z.1.obj.deg j, a = 0 := fun Z j hj a ha =>
    (Submodule.eq_bot_iff _).1 (Z.2.deg_eq_bot j hj) a ha
  obtain ⟨E, q, hq, hdeg, hker⟩ := CellExtension.exists_factorization (finiteLift φ) (hneg X)
    fun j hj x hx => funext fun i => hneg (S i) j hj (x i) ((mem_finiteDeg _).1 hx i)
  have hqb := (isHomologyBijective_of_surjective q
    (CommDGAlgCat.surjective_of_forall_mem q hdeg)
    (CommDGAlgCat.exists_kernel_primitive q hker)).bijective_homologyModuleMap m
  let Q : (semifreeAlgebras k).Obj := E.semifreeTotal
  let p : ∀ i, Q.1 ⟶ (S i).1 := fun i => q ≫ finiteProj _ i
  have hp : ∀ i, E.incl ≫ p i = φ i := fun i => by
    rw [← Category.assoc, hq, finiteLift_finiteProj]
  obtain ⟨v, hv⟩ := exists_classOfHom_eq
    (L.lift (Fan.mk _ fun i => classOfHom (homOfMap (X := Q) (p i))))
  obtain ⟨v, rfl⟩ := exists_homOfMap_eq v
  have comp : ∀ {A B C : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1) (g : B.1 ⟶ C.1),
      classOfHom (homOfMap f) ≫ classOfHom (homOfMap g) = classOfHom (homOfMap (f ≫ g)) :=
    fun f g => (classOfHom_comp _ _).trans (congrArg classOfHom (homOfMap_comp f g).symm)
  have hvφ : ∀ i, classOfHom (homOfMap (v ≫ φ i)) = classOfHom (homOfMap (p i)) := fun i =>
    (comp v (φ i)).symm.trans ((congrArg (· ≫ _) hv).trans (L.fac _ ⟨i⟩))
  have hid : classOfHom (homOfMap (E.incl ≫ v)) = classOfHom (homOfMap (𝟙 X.1)) := by
    refine L.hom_ext fun ⟨i⟩ => ?_
    show classOfHom (homOfMap (E.incl ≫ v)) ≫ classOfHom (homOfMap (φ i)) =
      classOfHom (homOfMap (𝟙 X.1)) ≫ classOfHom (homOfMap (φ i))
    rw [comp, comp, Category.id_comp, Category.assoc, ← comp (B := Q) E.incl, hvφ i, comp, hp]
  have hP : Function.Bijective fun (c : Q.1.homologyModule m) i => homologyModuleMap (p i) m c := by
    refine Eq.mp (congrArg Function.Bijective (funext fun c => funext fun i => ?_))
      ((bijective_homologyModuleMap_finiteProj (S := fun i => (S i).1) m).comp hqb)
    exact (homologyModuleMap_comp_apply q _ m c).symm
  have hu : ∀ i c, homologyModuleMap (p i) m (homologyModuleMap E.incl m c) =
      homologyModuleMap (φ i) m c := fun i c =>
    (homologyModuleMap_comp_apply _ _ m c).symm.trans (by rw [hp])
  have huv : ∀ c : X.1.homologyModule m,
      homologyModuleMap v m (homologyModuleMap E.incl m c) = c := fun c => by
    rw [← homologyModuleMap_comp_apply,
      homologyModuleMap_eq_of_classOfHom_eq (X := X) (Y := X) hid.symm m c]
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := X.1) m c
    rfl
  refine ⟨fun c c' h => ?_, fun d => ?_⟩
  · refine (huv c).symm.trans ((congrArg _ (hP.1 (funext fun i => ?_))).trans (huv c'))
    exact (hu i c).trans ((congrFun h i).trans (hu i c').symm)
  · obtain ⟨c, rfl⟩ := hP.2 d
    refine ⟨homologyModuleMap v m c, funext fun i => ?_⟩
    exact (homologyModuleMap_comp_apply v (φ i) m c).symm.trans
      (homologyModuleMap_eq_of_classOfHom_eq (X := Q) (hvφ i).symm m c)

/-- The maps of `H₀` of a product exhibit a product of rings. -/
theorem bijective_homologyZeroMap_of_isLimit_fan :
    Function.Bijective fun (r : X.1.homologyZero) i => homologyZeroMap (φ i) r := by
  have h := bijective_homologyModuleMap_of_isLimit_classFan φ L 0
  refine ⟨fun r r' e => ?_, fun d => ?_⟩
  · exact Subtype.ext (congrArg Subtype.val (h.1 (a₁ := ⟨r.1, r.2⟩) (a₂ := ⟨r'.1, r'.2⟩)
      (funext fun i => Subtype.ext (congrArg Subtype.val (congrFun e i)))))
  · obtain ⟨c, hc⟩ := h.2 fun i => ⟨(d i).1, (d i).2⟩
    exact ⟨⟨c.1, c.2⟩, funext fun i => Subtype.ext (congrArg Subtype.val (congrFun hc i))⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The projections of a product in the homotopy category are flat. -/
theorem isFlatMap_of_isLimit_fan (i : Fin n) : IsFlatMap (φ i) := by
  refine ⟨?_, fun m => ?_⟩
  · exact @RingHom.flat_of_bijective_pi (Fin n) X.1.homologyZero inferInstance
      (fun i => ↥((S i).1.homologyZero)) (fun i => inferInstance) (fun i => homologyZeroMap (φ i))
      (bijective_homologyZeroMap_of_isLimit_fan φ L) i
  · exact LinearMap.isSemilinearBaseChange_of_bijective_pi
      (bijective_homologyZeroMap_of_isLimit_fan φ L) (fun i => homologyModuleMap (φ i) m)
      (bijective_homologyModuleMap_of_isLimit_classFan φ L m) i

/-- The spectra of the factors of a product in the homotopy category cover. -/
theorem exists_mem_range_comap_of_isLimit_fan (p : PrimeSpectrum X.1.zeroHomology) :
    ∃ i, p ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (φ i)).toRingHom) := by
  refine RingHom.exists_mem_range_comap_of_bijective_pi
    (fun i => (zeroHomologyMap (φ i)).toRingHom) ?_ p
  have h := bijective_homologyZeroMap_of_isLimit_fan φ L
  refine ⟨fun r r' e => (zeroClassEquiv X.1).injective (h.1 (funext fun i => ?_)), fun d => ?_⟩
  · exact (zeroClassEquiv_zeroHomologyMap (φ i) r).symm.trans
      ((congrArg (zeroClassEquiv (S i).1) (congrFun e i)).trans
        (zeroClassEquiv_zeroHomologyMap (φ i) r'))
  · obtain ⟨r, hr⟩ := h.2 fun i => zeroClassEquiv (S i).1 (d i)
    obtain ⟨r, rfl⟩ := (zeroClassEquiv X.1).surjective r
    exact ⟨r, funext fun i => (zeroClassEquiv (S i).1).injective
      ((zeroClassEquiv_zeroHomologyMap (φ i) r).trans (congrFun hr i))⟩

end Product

end DerivedGeometry

end
