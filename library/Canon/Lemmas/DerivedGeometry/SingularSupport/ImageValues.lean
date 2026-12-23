import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothClasses

/-!
# Pulling values on generators back along maps of algebras

Let `f : A ⟶ B` and `g : B ⟶ C` be maps of semifree algebras. Values `e` in `H₀(C)` on the
generators of `A` are the image of values `e'` on those of `B` if on the generators of degree one
they differ from `e'` pulled back along the map of linear complexes by values coming from degree
zero. With `g` the identity and `e` a combination of values on `A` this is the relation between
a combination of classes of `A` and a class of `B`.

## Main definitions and results

* `DerivedGeometry.IsImageValues`: the relation; it is linear, composes, is pushed forward and
  only depends on the homotopy class of the map.
* `DerivedGeometry.IsImageValues.of_comp_of_smooth`: along a smooth map it can be cancelled.
* `DerivedGeometry.exists_classValue_eq_sum`: the values of a combination of classes.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B C D : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B) (GC : FreeGenerators C)

/-- The values `e` on the generators of `A` are, on those of degree one, the values `e'` on the
generators of `B` pulled back along `f`, up to values coming from degree zero. -/
def IsImageValues (f : A ⟶ B) (g : B ⟶ C) (e : GA.Index → C.zeroHomology)
    (e' : GB.Index → C.zeroHomology) : Prop :=
  ∃ ψ : GA.Index → C.zeroHomology, ∀ i, GA.degree i = 1 →
    e i - evalValues GB g e' (GB.linearPart (f.hom.toAlgHom (GA.gen i))) =
      evalValues GA (f ≫ g) ψ (GA.linearPart (A.obj.d (GA.gen i)))

/-! ### Evaluation -/

omit [Algebra ℚ k] in
theorem evalValues_sub (f : A ⟶ B) (φ φ' : GA.Index → B.zeroHomology) (z : GA.LinearModule) :
    evalValues GA f (φ - φ') z = evalValues GA f φ z - evalValues GA f φ' z := by
  rw [sub_eq_add_neg φ φ', evalValues_add, evalValues_neg, ← sub_eq_add_neg]

omit [Algebra ℚ k] in
theorem evalValues_sum_mul (f : A ⟶ B) {ι : Type*} (s : Finset ι) (t : ι → B.zeroHomology)
    (φ : ι → GA.Index → B.zeroHomology) (z : GA.LinearModule) :
    evalValues GA f (fun i => ∑ l ∈ s, t l * φ l i) z =
      ∑ l ∈ s, t l * evalValues GA f (φ l) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [LinearMap.map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [LinearMap.map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | single i c =>
    simp only [evalValues_single, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

omit [Algebra ℚ k] in
/-- Values followed by a map. -/
theorem evalValues_comp_mapZeroHomology (f : A ⟶ B) (g : B ⟶ C)
    (φ : GA.Index → B.zeroHomology) (z : GA.LinearModule) :
    evalValues GA (f ≫ g) (fun i => mapZeroHomology g (φ i)) z =
      mapZeroHomology g (evalValues GA f φ z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
  | single i c => rw [evalValues_single, evalValues_single, map_mul, mapZeroHomology_comp_apply]

omit [Algebra ℚ k] in
/-- On the chains of degree one, values coming from degree zero are those of the differential. -/
theorem evalValues_eq_evalValues_linearD (f : A ⟶ B) {φ ψ : GA.Index → B.zeroHomology}
    (h : ∀ i, GA.degree i = 1 → φ i = evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i))))
    {z : GA.LinearModule} (hz : z ∈ GA.linearPiece 1) :
    evalValues GA f φ z = evalValues GA f ψ (GA.linearD z) := by
  rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : GA.degree i = 1 := by_contra fun hne =>
    Finsupp.mem_support_iff.1 hi ((GA.mem_linearPiece).1 hz i hne)
  rw [evalValues_single, GA.linearD_single, LinearMap.map_smulₛₗ, h i hi]
  rfl

/-- The linear part of the image of a generator of degree one has degree one. -/
theorem linearPart_map_mem_linearPiece (f : A ⟶ B) {i : GA.Index} (hi : GA.degree i = 1) :
    GB.linearPart (f.hom.toAlgHom (GA.gen i)) ∈ GB.linearPiece 1 :=
  (GB.mem_linearPiece).2 fun _ hj => by_contra fun hne =>
    hj ((degree_eq_of_linearPart_map_ne_zero GA GB hne).trans hi)

/-! ### The relation -/

variable {GA GB GC}

omit [Algebra ℚ k] in
theorem IsRelatedValues.isImageValues {f : A ⟶ B} {φ : GA.Index → A.zeroHomology}
    {φ' : GB.Index → B.zeroHomology} (h : IsRelatedValues GA GB f φ φ') (g : B ⟶ C) :
    IsImageValues GA GB f g (fun i => mapZeroHomology (f ≫ g) (φ i))
      fun j => mapZeroHomology g (φ' j) := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨fun i => mapZeroHomology g (ψ i), fun i hi => ?_⟩
  rw [evalValues_mapZeroHomology, evalValues_comp_mapZeroHomology]
  beta_reduce
  rw [mapZeroHomology_comp_apply, ← map_sub, hψ i hi]

namespace IsImageValues

variable {f : A ⟶ B} {g : B ⟶ C} {e : GA.Index → C.zeroHomology}
  {e' : GB.Index → C.zeroHomology}

omit [Algebra ℚ k] in
theorem sum_mul {ι : Type*} (s : Finset ι) (t : ι → C.zeroHomology)
    {e : ι → GA.Index → C.zeroHomology} {e' : ι → GB.Index → C.zeroHomology}
    (h : ∀ l, IsImageValues GA GB f g (e l) (e' l)) :
    IsImageValues GA GB f g (fun i => ∑ l ∈ s, t l * e l i)
      fun j => ∑ l ∈ s, t l * e' l j := by
  choose ψ hψ using h
  refine ⟨fun i => ∑ l ∈ s, t l * ψ l i, fun i hi => ?_⟩
  rw [evalValues_sum_mul, evalValues_sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_sub, hψ l i hi]

omit [Algebra ℚ k] in
theorem sub {d : GA.Index → C.zeroHomology} {d' : GB.Index → C.zeroHomology}
    (h : IsImageValues GA GB f g e e') (h' : IsImageValues GA GB f g d d') :
    IsImageValues GA GB f g (e - d) (e' - d') := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨χ, hχ⟩ := h'
  refine ⟨ψ - χ, fun i hi => ?_⟩
  rw [evalValues_sub, evalValues_sub, ← hψ i hi, ← hχ i hi, Pi.sub_apply]
  ring

omit [Algebra ℚ k] in
/-- The values on the source only matter up to values coming from degree zero. -/
theorem congr_left {d : GA.Index → C.zeroHomology} {θ : GA.Index → C.zeroHomology}
    (h : IsImageValues GA GB f g e e')
    (hd : ∀ i, GA.degree i = 1 →
      d i - e i = evalValues GA (f ≫ g) θ (GA.linearPart (A.obj.d (GA.gen i)))) :
    IsImageValues GA GB f g d e' := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨θ + ψ, fun i hi => ?_⟩
  rw [evalValues_add, ← hd i hi, ← hψ i hi]
  ring

/-- The values on the target only matter up to values coming from degree zero. -/
theorem congr_right {d' : GB.Index → C.zeroHomology} {θ : GB.Index → C.zeroHomology}
    (h : IsImageValues GA GB f g e e')
    (hd : ∀ j, GB.degree j = 1 →
      e' j - d' j = evalValues GB g θ (GB.linearPart (B.obj.d (GB.gen j)))) :
    IsImageValues GA GB f g e d' := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ + fun i => evalValues GB g θ (GB.linearPart (f.hom.toAlgHom (GA.gen i))),
    fun i hi => ?_⟩
  have hk := evalValues_eq_evalValues_linearD GB g (φ := e' - d') (ψ := θ) hd
    (linearPart_map_mem_linearPiece GA GB f hi)
  rw [evalValues_sub, linearD_linearPart_map GA GB f, evalValues_linearComplexMap] at hk
  rw [evalValues_add, ← hψ i hi, ← hk]
  ring

/-- The relation composes. -/
theorem trans {h : C ⟶ D} {e : GA.Index → D.zeroHomology} {e' : GB.Index → D.zeroHomology}
    {e'' : GC.Index → D.zeroHomology} (h₁ : IsImageValues GA GB f (g ≫ h) e e')
    (h₂ : IsImageValues GB GC g h e' e'') : IsImageValues GA GC (f ≫ g) h e e'' := by
  obtain ⟨ψ, hψ⟩ := h₁
  obtain ⟨χ, hχ⟩ := h₂
  refine ⟨ψ + fun i => evalValues GB (g ≫ h) χ (GB.linearPart (f.hom.toAlgHom (GA.gen i))),
    fun i hi => ?_⟩
  let τ : GB.Index → D.zeroHomology := fun j =>
    evalValues GC h e'' (GC.linearPart (g.hom.toAlgHom (GB.gen j)))
  have hk := evalValues_eq_evalValues_linearD GB (g ≫ h) (φ := e' - τ) (ψ := χ) hχ
    (linearPart_map_mem_linearPiece GA GB f hi)
  rw [evalValues_sub, linearD_linearPart_map GA GB f, evalValues_linearComplexMap,
    ← evalValues_linearComplexMap GB GC g h e'', ← linearPart_map GC GB g] at hk
  rw [Category.assoc, evalValues_add, ← hψ i hi, ← hk,
    show (f ≫ g).hom.toAlgHom (GA.gen i) = g.hom.toAlgHom (f.hom.toAlgHom (GA.gen i)) from rfl]
  ring

omit [Algebra ℚ k] in
/-- The relation is pushed forward. -/
theorem map (h : IsImageValues GA GB f g e e') (h' : C ⟶ D) :
    IsImageValues GA GB f (g ≫ h') (fun i => mapZeroHomology h' (e i))
      fun j => mapZeroHomology h' (e' j) := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨fun i => mapZeroHomology h' (ψ i), fun i hi => ?_⟩
  rw [evalValues_comp_mapZeroHomology, ← Category.assoc, evalValues_comp_mapZeroHomology,
    ← map_sub, hψ i hi]

/-- **Homotopy invariance.** The two ends of a path have the same images. -/
theorem of_eval {H : A ⟶ PathForms.obj B} {v w : Fin 2} {e : GA.Index → B.zeroHomology}
    {e' : GB.Index → B.zeroHomology}
    (he' : ∀ z, Finsupp.linearCombination B.zeroHomology e' (GB.linearD z) = 0)
    (h : IsImageValues GA GB (H ≫ PathForms.eval B v) (𝟙 B) e e') :
    IsImageValues GA GB (H ≫ PathForms.eval B w) (𝟙 B) e e' := by
  obtain ⟨L, hL⟩ := exists_evalValues_eval_sub GA GB H v w e' he'
  have hev : ∀ v φ z, evalValues GA ((H ≫ PathForms.eval B v) ≫ 𝟙 B) φ z =
      evalValues GA (H ≫ PathForms.eval B 0) φ z := fun v φ z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, hp, hq]
    | single i c =>
      rw [evalValues_single, evalValues_single, Category.comp_id]
      rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl
      · rfl
      · rw [mapZeroHomology_eval GB GA H]
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ + L, fun i hi => ?_⟩
  have hi' := hψ i hi
  rw [hev, evalValues_id] at hi'
  rw [hev, evalValues_id, evalValues_add, ← hi', ← hL i]
  ring

/-- **Cancellation along a smooth map.** -/
theorem of_comp_of_smooth {h : C ⟶ D} {e : GA.Index → D.zeroHomology}
    {e' : GB.Index → D.zeroHomology} {e'' : GC.Index → D.zeroHomology}
    (hflat : IsFlatMap f) (hs : (mapZeroHomology f).toRingHom.Smooth)
    (he'₁ : ∀ j, GB.degree j ≠ 1 → e' j = 0)
    (he'd : ∀ z, evalValues GB (g ≫ h) e' (GB.linearD z) = 0)
    (he''₁ : ∀ l, GC.degree l ≠ 1 → e'' l = 0)
    (he''d : ∀ z, evalValues GC h e'' (GC.linearD z) = 0)
    (h₁ : IsImageValues GA GB f (g ≫ h) e e') (h₂ : IsImageValues GA GC (f ≫ g) h e e'') :
    IsImageValues GB GC g h e' e'' := by
  obtain ⟨ψ, hψ⟩ := h₁
  obtain ⟨ψ₂, hψ₂⟩ := h₂
  let τ : GB.Index → D.zeroHomology := fun j =>
    evalValues GC h e'' (GC.linearPart (g.hom.toAlgHom (GB.gen j)))
  have hτ : ∀ z, evalValues GB (g ≫ h) (e' - τ) z =
      evalValues GB (g ≫ h) e' z - evalValues GC h e'' (linearComplexMap GC GB g z) := fun z => by
    rw [evalValues_sub, evalValues_linearComplexMap GB GC g h]
  refine exists_trivial_values_of_smooth GA GB hflat hs (g ≫ h) (e' - τ) (fun j hj => ?_)
    (fun z => by rw [hτ, he'd, linearComplexMap_linearD, he''d, sub_zero]) (ψ₂ - ψ) fun i hi => ?_
  · show e' j - τ j = 0
    rw [he'₁ j hj, zero_sub, neg_eq_zero]
    exact evalValues_eq_zero_of_degree GC he''₁ fun l hl =>
      GC.linearPart_apply_eq_zero (g.hom.map_mem (GB.gen_mem j)) (by omega)
  · have hi₂ := hψ₂ i hi
    rw [Category.assoc] at hi₂
    rw [hτ, ← linearPart_map GC GB g, evalValues_sub, ← hi₂, ← hψ i hi,
      show (f ≫ g).hom.toAlgHom (GA.gen i) = g.hom.toAlgHom (f.hom.toAlgHom (GA.gen i)) from rfl]
    ring

end IsImageValues

/-! ### Combinations of classes -/

/-- The values of a combination of classes are the combination of the values, up to values
coming from degree zero. -/
theorem exists_classValue_eq_sum [Fact (IsSemifree A)] {ι : Type*} (s : Finset ι)
    (c : ι → A.zeroHomology)
    (h : ι → DGModule.homCycles (differentials A) (DGModule.self A.obj) (-1))
    (g : DGModule.homCycles (differentials A) (DGModule.self A.obj) (-1))
    (hg : DGModule.homClass g = ∑ l ∈ s, c l • DGModule.homClass (h l)) :
    ∃ θ : GA.Index → A.zeroHomology, ∀ i, GA.degree i = 1 →
      classValue GA GA g.1 i - ∑ l ∈ s, c l * classValue GA GA (h l).1 i =
        evalValues GA (𝟙 A) θ (GA.linearPart (A.obj.d (GA.gen i))) := by
  have e := congrArg (degreeTwoClassHom GA) hg
  have e' : Submodule.Quotient.mk (classFunctional GA g) =
      (Submodule.Quotient.mk (∑ l ∈ s, c l • classFunctional GA (h l)) : DegreeOneClass GA) := by
    rw [← degreeTwoClassHom_homClass, e, ← Submodule.mkQ_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul]
    rfl
  obtain ⟨θ, hθ⟩ := (Submodule.Quotient.eq _).1 e'
  refine ⟨generatorValues GA θ, fun i hi => ?_⟩
  have h' := LinearMap.congr_fun hθ ⟨_, single_mem_linearPiece GA hi⟩
  rw [evalValues_id, show GA.linearPart (A.obj.d (GA.gen i)) =
    (GA.linearDiff 0 ⟨_, single_mem_linearPiece GA hi⟩).1 by
      rw [FreeGenerators.coe_linearDiff, GA.linearD_single, one_smul],
    linearCombination_generatorValues GA θ (Subtype.prop _)]
  refine Eq.trans ?_ h'.symm
  simp [classFunctional_apply, LinearMap.sum_apply]

end DerivedGeometry
