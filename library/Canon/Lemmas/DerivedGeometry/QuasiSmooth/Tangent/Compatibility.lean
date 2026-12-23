import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.LinearComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass

/-!
# Related classes of degree two

For algebras with linear complexes exact above degree one, with contractions, the relation of
classes along maps is equality along identities, composes, and only depends on the homotopy class
of the map.  Along a map that is bijective on `H₀` every class of the target is related to exactly
one class of the source, and if the map has a homotopy inverse the converse holds too.

* `DerivedGeometry.IsRelatedValues`: related classes in terms of values on generators;
* `DerivedGeometry.isRelatedClass_add`, `DerivedGeometry.isRelatedClass_smul`: linearity;
* `DerivedGeometry.isRelatedClass_eval_iff`: homotopy invariance;
* `DerivedGeometry.existsUnique_isRelatedClass_of_homotopyInverse`: transport of classes.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule FreeGenerators DG PathForms

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B C : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B) (GC : FreeGenerators C)

/-- Classes on the generators of `A` and of `B` agree along `f` on the generators of degree one,
up to classes coming from degree zero. -/
def IsRelatedValues (f : A ⟶ B) (φ : GA.Index → A.zeroHomology)
    (φ' : GB.Index → B.zeroHomology) : Prop :=
  ∃ ψ : GA.Index → B.zeroHomology, ∀ i, GA.degree i = 1 →
    mapZeroHomology f (φ i) -
        Finsupp.linearCombination B.zeroHomology φ' (GB.linearPart (f.hom.toAlgHom (GA.gen i))) =
      evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i)))

omit [Algebra ℚ k] in
theorem mapZeroHomology_id_apply (h : A.zeroHomology) : mapZeroHomology (𝟙 A) h = h := by
  obtain ⟨z, rfl⟩ := toZeroHomology_surjective h
  rfl

omit [Algebra ℚ k] in
theorem mapZeroHomology_comp_apply (f : A ⟶ B) (g : B ⟶ C) (h : A.zeroHomology) :
    mapZeroHomology (f ≫ g) h = mapZeroHomology g (mapZeroHomology f h) := by
  obtain ⟨z, rfl⟩ := toZeroHomology_surjective h
  rfl

omit [Algebra ℚ k] in
/-- Values pulled back along the map of linear complexes. -/
theorem evalValues_linearComplexMap (f : A ⟶ B) (g : B ⟶ C) (ψ : GB.Index → C.zeroHomology)
    (z : GA.LinearModule) :
    evalValues GB g ψ (linearComplexMap GB GA f z) =
      evalValues GA (f ≫ g)
        (fun i => evalValues GB g ψ (GB.linearPart (f.hom.toAlgHom (GA.gen i)))) z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hp, hq]
  | single i c =>
    rw [linearComplexMap_single, LinearMap.map_smulₛₗ, evalValues_single,
      mapZeroHomology_comp_apply]
    rfl

/-- The differential of the linear part of an image. -/
theorem linearD_linearPart_map (f : A ⟶ B) (r : A.obj.carrier) :
    GB.linearD (GB.linearPart (f.hom.toAlgHom r)) =
      linearComplexMap GB GA f (GA.linearPart (A.obj.d r)) := by
  rw [← GB.linearPart_d, ← f.hom.map_d, linearPart_map GB GA f]

/-- The linear part of the image of a generator only involves generators of its degree. -/
theorem degree_eq_of_linearPart_map_ne_zero {f : A ⟶ B} {i : GA.Index} {j : GB.Index}
    (hj : GB.linearPart (f.hom.toAlgHom (GA.gen i)) j ≠ 0) : GB.degree j = GA.degree i := by
  by_contra h
  exact hj (GB.linearPart_apply_eq_zero (f.hom.map_mem (GA.gen_mem i)) (by exact_mod_cast h))

variable {GA GB GC} in
/-- The relation of values composes. -/
theorem IsRelatedValues.comp {f : A ⟶ B} {g : B ⟶ C} {φ : GA.Index → A.zeroHomology}
    {φ' : GB.Index → B.zeroHomology} {φ'' : GC.Index → C.zeroHomology}
    (h : IsRelatedValues GA GB f φ φ') (h' : IsRelatedValues GB GC g φ' φ'') :
    IsRelatedValues GA GC (f ≫ g) φ φ'' := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨ψ', hψ'⟩ := h'
  refine ⟨fun i => mapZeroHomology g (ψ i) +
    evalValues GB g ψ' (GB.linearPart (f.hom.toAlgHom (GA.gen i))), fun i hi => ?_⟩
  have key : ∀ z ∈ GB.linearPiece 1,
      mapZeroHomology g (Finsupp.linearCombination B.zeroHomology φ' z) -
        Finsupp.linearCombination C.zeroHomology φ'' (linearComplexMap GC GB g z) =
      evalValues GB g ψ' (GB.linearD z) := by
    intro z hz
    rw [← z.sum_single]
    simp only [Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : GB.degree j = 1 := by_contra fun hne =>
      Finsupp.mem_support_iff.1 hj ((GB.mem_linearPiece).1 hz j hne)
    rw [Finsupp.linearCombination_single, smul_eq_mul, linearComplexMap_single, map_smul,
      map_mul, smul_eq_mul, ← mul_sub, hψ' j hj, GB.linearD_single, LinearMap.map_smulₛₗ]
    rfl
  have hz : GB.linearPart (f.hom.toAlgHom (GA.gen i)) ∈ GB.linearPiece 1 :=
    (GB.mem_linearPiece).2 fun j hj => by_contra fun hne =>
      hj ((degree_eq_of_linearPart_map_ne_zero GA GB hne).trans hi)
  have hcomp : ∀ z, evalValues GA (f ≫ g) (fun i => mapZeroHomology g (ψ i)) z =
      mapZeroHomology g (evalValues GA f ψ z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
    | single l c => rw [evalValues_single, evalValues_single, map_mul, mapZeroHomology_comp_apply]
  have hk := key _ hz
  rw [linearD_linearPart_map GA GB f, evalValues_linearComplexMap] at hk
  have hf := congrArg (mapZeroHomology g) (hψ i hi)
  rw [map_sub, ← hcomp] at hf
  rw [mapZeroHomology_comp_apply, show GC.linearPart ((f ≫ g).hom.toAlgHom (GA.gen i)) =
    linearComplexMap GC GB g (GB.linearPart (f.hom.toAlgHom (GA.gen i))) from
      linearPart_map GC GB g _]
  refine (sub_add_sub_cancel _ _ _).symm.trans ((congrArg₂ (· + ·) hf hk).trans ?_)
  exact (evalValues_add GA (f ≫ g) _ _ _).symm

/-- The linear parts of the images along the two ends of a path differ, after values killing the
linear differential, by values through the linear differential. -/
theorem exists_evalValues_eval_sub (H : A ⟶ PathForms.obj B) (v w : Fin 2)
    (φ' : GB.Index → B.zeroHomology)
    (hφ' : ∀ z, Finsupp.linearCombination B.zeroHomology φ' (GB.linearD z) = 0) :
    ∃ L : GA.Index → B.zeroHomology, ∀ i,
      Finsupp.linearCombination B.zeroHomology φ'
          (GB.linearPart ((H ≫ eval B v).hom.toAlgHom (GA.gen i))) -
        Finsupp.linearCombination B.zeroHomology φ'
          (GB.linearPart ((H ≫ eval B w).hom.toAlgHom (GA.gen i))) =
      evalValues GA (H ≫ eval B 0) L (GA.linearPart (A.obj.d (GA.gen i))) := by
  let L : GA.Index → B.zeroHomology := fun i =>
    Finsupp.linearCombination B.zeroHomology φ' (pathPrimitive GB (H.hom.toAlgHom (GA.gen i)))
  have hK : ∀ z, Finsupp.linearCombination B.zeroHomology φ' (pathHomotopy GB GA H z) =
      evalValues GA (H ≫ eval B 0) L z := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
    | single i c => rw [pathHomotopy_single, evalValues_single, map_smul, smul_eq_mul]
  have hdiff : ∀ i, Finsupp.linearCombination B.zeroHomology φ'
      (GB.linearPart ((H ≫ eval B 1).hom.toAlgHom (GA.gen i))) -
        Finsupp.linearCombination B.zeroHomology φ'
          (GB.linearPart ((H ≫ eval B 0).hom.toAlgHom (GA.gen i))) =
      evalValues GA (H ≫ eval B 0) L (GA.linearPart (A.obj.d (GA.gen i))) := fun i => by
    rw [← map_sub, linearPart_map GB GA (H ≫ eval B 1), linearPart_map GB GA (H ≫ eval B 0),
      linearComplexMap_sub, GA.linearPart_gen, map_add, hφ', zero_add, hK, GA.linearD_single,
      one_smul]
  rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
  · exact ⟨0, fun i => by rw [sub_self, evalValues_zero]⟩
  · exact ⟨-L, fun i => by rw [evalValues_neg, ← hdiff, neg_sub]⟩
  · exact ⟨L, hdiff⟩
  · exact ⟨0, fun i => by rw [sub_self, evalValues_zero]⟩

/-- Homotopic maps have the same related values, when the values kill the linear
differential. -/
theorem IsRelatedValues.of_eval {H : A ⟶ PathForms.obj B} {v w : Fin 2}
    {φ : GA.Index → A.zeroHomology} {φ' : GB.Index → B.zeroHomology}
    (hφ' : ∀ z, Finsupp.linearCombination B.zeroHomology φ' (GB.linearD z) = 0)
    (h : IsRelatedValues GA GB (H ≫ eval B v) φ φ') :
    IsRelatedValues GA GB (H ≫ eval B w) φ φ' := by
  have hχ : ∀ v : Fin 2, mapZeroHomology (H ≫ eval B v) = mapZeroHomology (H ≫ eval B 0) :=
    fun v => by
      rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl
      · rfl
      · exact mapZeroHomology_eval GB GA H
  have heval : ∀ v φ z, evalValues GA (H ≫ eval B v) φ z =
      evalValues GA (H ≫ eval B 0) φ z := fun v φ z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, hp, hq]
    | single i c => rw [evalValues_single, evalValues_single, hχ v]
  obtain ⟨L', hL'⟩ := exists_evalValues_eval_sub GA GB H v w φ' hφ'
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ + L', fun i hi => ?_⟩
  have hi' := hψ i hi
  rw [heval, hχ] at hi'
  rw [heval, hχ, evalValues_add, ← hi', ← hL', sub_add_sub_cancel]

/-! ### Classes -/

omit [Algebra ℚ k] in
theorem mapZeroHomology_eq_zeroHomologyMap (f : A ⟶ B) :
    mapZeroHomology f = zeroHomologyMap f := by
  refine AlgHom.ext fun h => ?_
  obtain ⟨z, rfl⟩ := toZeroHomology_surjective h
  rfl

/-- The values of a cycle kill the linear differential. -/
theorem linearCombination_classValue_linearD
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1)) (z : GA.LinearModule) :
    Finsupp.linearCombination A.zeroHomology (classValue GA GA g.1) (GA.linearD z) = 0 := by
  rw [← z.sum_single, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  show Finsupp.linearCombination A.zeroHomology _ (GA.linearD (Finsupp.single i (z i))) = 0
  have h := evalValues_classValue_linearPart_d GA GA (𝟙 A) (toValueModule g) (GA.gen i)
  rw [evalValues_id] at h
  rw [GA.linearD_single, map_smul, h, smul_zero]

variable [Fact (IsSemifree A)] [Fact (IsSemifree B)]

omit [Algebra ℚ k] in
/-- Zero classes are related. -/
theorem isRelatedClass_zero (f : A ⟶ B) :
    IsRelatedClass f (0 : DegreeTwoClass A) (0 : DegreeTwoClass B) :=
  (isRelatedClass_iff_tangentClassMap f).2 ((map_zero _).trans (map_zero _).symm)

omit [Algebra ℚ k] in
/-- Sums of related classes are related. -/
theorem isRelatedClass_add {f : A ⟶ B} {c d : DegreeTwoClass A} {c' d' : DegreeTwoClass B}
    (h : IsRelatedClass f c c') (h' : IsRelatedClass f d d') :
    IsRelatedClass f (c + d) (c' + d') := by
  rw [isRelatedClass_iff_tangentClassMap] at *
  rw [map_add, map_add, h, h']

omit [Algebra ℚ k] in
/-- Multiples of related classes by corresponding classes of degree zero are related. -/
theorem isRelatedClass_smul {f : A ⟶ B} {c : DegreeTwoClass A} {c' : DegreeTwoClass B}
    (h : A.zeroHomology) (hc : IsRelatedClass f c c') :
    IsRelatedClass f (h • c) (mapZeroHomology f h • c') := by
  rw [isRelatedClass_iff_tangentClassMap] at *
  rw [map_smul, hc, map_smulₛₗ, mapZeroHomology_eq_zeroHomologyMap]
  rfl

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)

include hexact hcontract in
theorem isRelatedClass_iff_values (f : A ⟶ B)
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1))
    (g' : homCycles (differentials B) (DGModule.self B.obj) (-1)) :
    IsRelatedClass f (homClass g) (homClass g') ↔
      IsRelatedValues GA GB f (classValue GA GA g.1) (classValue GB GB g'.1) :=
  isRelatedClass_iff GA GB hexact hcontract f g g'

include hexact hcontract in
/-- **Homotopy invariance.** The two ends of a path of maps have the same related classes. -/
theorem isRelatedClass_eval_iff (GB : FreeGenerators B) (H : A ⟶ PathForms.obj B)
    (v w : Fin 2) (c : DegreeTwoClass A) (c' : DegreeTwoClass B) :
    IsRelatedClass (H ≫ eval B v) c c' ↔ IsRelatedClass (H ≫ eval B w) c c' := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective c'
  rw [isRelatedClass_iff_values GA GB hexact hcontract,
    isRelatedClass_iff_values GA GB hexact hcontract]
  exact ⟨IsRelatedValues.of_eval GA GB (linearCombination_classValue_linearD GB g'),
    IsRelatedValues.of_eval GA GB (linearCombination_classValue_linearD GB g')⟩

include hexact hcontract in
/-- Related classes along the identity are equal. -/
theorem isRelatedClass_id_iff (c c' : DegreeTwoClass A) :
    IsRelatedClass (𝟙 A) c c' ↔ c = c' := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective c'
  rw [isRelatedClass_iff_values GA GA hexact hcontract]
  have hgen : ∀ (φ : GA.Index → A.zeroHomology) i, Finsupp.linearCombination A.zeroHomology φ
      (GA.linearPart ((𝟙 A : A ⟶ A).hom.toAlgHom (GA.gen i))) = φ i := fun φ i => by
    rw [show GA.linearPart ((𝟙 A : A ⟶ A).hom.toAlgHom (GA.gen i)) = Finsupp.single i 1 from
      GA.linearPart_gen i, Finsupp.linearCombination_single, one_smul]
  refine ⟨fun ⟨ψ, hψ⟩ => QuotientAddGroup.eq_iff_sub_mem.2 ?_, fun h => ?_⟩
  · refine mem_homBoundaries_of_classValue GA GA (𝟙 A) hexact hcontract (toValueModule (g - g'))
      ψ fun i hi => ?_
    rw [← hψ i hi, mapZeroHomology_id_apply, hgen]
    exact map_sub GA.classZero _ _
  · obtain ⟨ψ, hψ⟩ := classValue_eq_of_mem_boundaries GA GA (f := 𝟙 A)
      (show (toValueModule (g - g')).1 ∈ homBoundaries _ (valueModule (𝟙 A)) _ from
        AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 h))
    refine ⟨ψ, fun i _ => ?_⟩
    rw [← hψ i, mapZeroHomology_id_apply, hgen]
    exact (map_sub GA.classZero _ _).symm

include hexact hcontract in
/-- Related classes compose. -/
theorem isRelatedClass_comp
    (hexactB : Amplitude.IsExactAfterTensor GB)
    (hcontractB : ∀ d, ∃ h : GB.linearPiece (d + 1) →ₗ[B.zeroHomology] GB.linearPiece (d + 2),
      ∀ z, GB.linearDiff (d + 1) (h (GB.linearDiff (d + 1) z)) = GB.linearDiff (d + 1) z)
    (GC : FreeGenerators C) [Fact (IsSemifree C)] {f : A ⟶ B} {g : B ⟶ C} {c : DegreeTwoClass A}
    {c' : DegreeTwoClass B} {c'' : DegreeTwoClass C} (h : IsRelatedClass f c c')
    (h' : IsRelatedClass g c' c'') :
    IsRelatedClass (f ≫ g) c c'' := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective c'
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective c''
  rw [isRelatedClass_iff_values GA GB hexact hcontract] at h
  rw [isRelatedClass_iff_values GB GC hexactB hcontractB] at h'
  rw [isRelatedClass_iff_values GA GC hexact hcontract]
  exact h.comp h'

include hexact hcontract in
/-- Along a map bijective on `H₀` every class of the target is related to exactly one class
of the source. -/
theorem existsUnique_isRelatedClass_left (GB : FreeGenerators B) (f : A ⟶ B)
    (hf : Function.Bijective (mapZeroHomology f)) (c' : DegreeTwoClass B) :
    ∃! c, IsRelatedClass f c c' := by
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective c'
  let τ : GA.Index → B.zeroHomology := fun i => Finsupp.linearCombination B.zeroHomology
    (classValue GB GB g'.1) (GB.linearPart (f.hom.toAlgHom (GA.gen i)))
  choose φ hφ using fun i => hf.2 (τ i)
  have hτ : ∀ i, GA.degree i ≠ 1 → τ i = 0 := fun i hi => by
    refine Finset.sum_eq_zero fun j hj => ?_
    show GB.linearPart (f.hom.toAlgHom (GA.gen i)) j • classValue GB GB g'.1 j = 0
    rw [classValue_of_degree_ne GB GB (𝟙 B) (n := -1) g'.2.1 (by
      rw [degree_eq_of_linearPart_map_ne_zero GA GB (Finsupp.mem_support_iff.1 hj)]
      omega), smul_zero]
  have hφ0 : ∀ i, GA.degree i ≠ 1 → φ i = 0 := fun i hi =>
    hf.1 ((hφ i).trans ((hτ i hi).trans (map_zero _).symm))
  have hmap : ∀ (ψ : GA.Index → A.zeroHomology) z,
      mapZeroHomology f (evalValues GA (𝟙 A) ψ z) =
        evalValues GA f (fun i => mapZeroHomology f (ψ i)) z := fun ψ z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
    | single i c => rw [evalValues_single, evalValues_single, map_mul, mapZeroHomology_id_apply]
  have hφ2 : ∀ i, GA.degree i = 2 →
      evalValues GA (𝟙 A) φ (GA.linearPart (A.obj.d (GA.gen i))) = 0 := fun i _ => hf.1 <| by
    rw [hmap, map_zero, show (fun i => mapZeroHomology f (φ i)) = τ from funext hφ]
    have h := evalValues_linearComplexMap GA GB f (𝟙 B) (classValue GB GB g'.1)
      (GA.linearPart (A.obj.d (GA.gen i)))
    rw [Category.comp_id f] at h
    simp only [evalValues_id] at h
    rw [← h, ← linearD_linearPart_map, linearCombination_classValue_linearD]
  obtain ⟨g, hg⟩ := exists_homCycles_classValue GA GA (𝟙 A) hexact hcontract φ hφ0 hφ2
  refine ⟨homClass ⟨g.1, g.2⟩, ?_, fun c hc => ?_⟩
  · refine (isRelatedClass_iff_values GA GB hexact hcontract f ⟨g.1, g.2⟩ g').2 ⟨0, fun i _ => ?_⟩
    rw [evalValues_zero]
    exact sub_eq_zero.2 ((congrArg (mapZeroHomology f) (congrFun hg i)).trans (hφ i))
  · obtain ⟨g₂, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨ψ, hψ⟩ := (isRelatedClass_iff_values GA GB hexact hcontract f g₂ g').1 hc
    choose ψ₀ hψ₀ using fun i => hf.2 (ψ i)
    refine (isRelatedClass_id_iff GA hexact hcontract _ _).1
      ((isRelatedClass_iff_values GA GA hexact hcontract _ g₂ ⟨g.1, g.2⟩).2
        ⟨ψ₀, fun i hi => hf.1 ?_⟩)
    rw [map_sub, mapZeroHomology_id_apply, hmap, funext hψ₀, ← hψ i hi,
      show GA.linearPart ((𝟙 A : A ⟶ A).hom.toAlgHom (GA.gen i)) = Finsupp.single i 1 from
        GA.linearPart_gen i, Finsupp.linearCombination_single, one_smul]
    exact congrArg (_ - ·) ((congrArg (mapZeroHomology f) (congrFun hg i)).trans (hφ i))

include hexact hcontract in
/-- **Transport of classes.** Along a map with a homotopy inverse every class of the source is
related to exactly one class of the target. -/
theorem existsUnique_isRelatedClass_of_homotopyInverse
    (hexactB : Amplitude.IsExactAfterTensor GB)
    (hcontractB : ∀ d, ∃ h : GB.linearPiece (d + 1) →ₗ[B.zeroHomology] GB.linearPiece (d + 2),
      ∀ z, GB.linearDiff (d + 1) (h (GB.linearDiff (d + 1) z)) = GB.linearDiff (d + 1) z)
    {f : A ⟶ B} {h : B ⟶ A} {HA : A ⟶ PathForms.obj A} {HB : B ⟶ PathForms.obj B}
    (hA₀ : HA ≫ eval A 0 = f ≫ h) (hA₁ : HA ≫ eval A 1 = 𝟙 A)
    (hB₀ : HB ≫ eval B 0 = h ≫ f) (hB₁ : HB ≫ eval B 1 = 𝟙 B) (c : DegreeTwoClass A) :
    ∃! c', IsRelatedClass f c c' := by
  have idA : ∀ c₁ c₂, IsRelatedClass (f ≫ h) c₁ c₂ → c₁ = c₂ := fun c₁ c₂ e => by
    rw [← hA₀, isRelatedClass_eval_iff GA hexact hcontract GA HA 0 1, hA₁,
      isRelatedClass_id_iff GA hexact hcontract] at e
    exact e
  have idB : ∀ c₁ c₂, IsRelatedClass (h ≫ f) c₁ c₂ → c₁ = c₂ := fun c₁ c₂ e => by
    rw [← hB₀, isRelatedClass_eval_iff GB hexactB hcontractB GB HB 0 1, hB₁,
      isRelatedClass_id_iff GB hexactB hcontractB] at e
    exact e
  have bijH : Function.Bijective (mapZeroHomology h) := by
    refine ⟨fun x y e => ?_, fun y => ⟨mapZeroHomology f y, ?_⟩⟩
    · have := mapZeroHomology_eval GB GB HB
      rw [hB₀, hB₁] at this
      rw [← mapZeroHomology_id_apply x, ← mapZeroHomology_id_apply y, this,
        mapZeroHomology_comp_apply, mapZeroHomology_comp_apply, e]
    · have := mapZeroHomology_eval GA GA HA
      rw [hA₀, hA₁] at this
      rw [← mapZeroHomology_comp_apply, ← this, mapZeroHomology_id_apply]
  have bijF : Function.Bijective (mapZeroHomology f) := by
    refine ⟨fun x y e => ?_, fun y => ⟨mapZeroHomology h y, ?_⟩⟩
    · have := mapZeroHomology_eval GA GA HA
      rw [hA₀, hA₁] at this
      rw [← mapZeroHomology_id_apply x, ← mapZeroHomology_id_apply y, this,
        mapZeroHomology_comp_apply, mapZeroHomology_comp_apply, e]
    · have := mapZeroHomology_eval GB GB HB
      rw [hB₀, hB₁] at this
      rw [← mapZeroHomology_comp_apply, ← this, mapZeroHomology_id_apply]
  -- a class related along the inverse
  obtain ⟨c', hc', -⟩ := existsUnique_isRelatedClass_left GB hexactB hcontractB GA h bijH c
  have hback : ∀ b, IsRelatedClass f c b → b = c' := fun b hb =>
    (idB c' b (isRelatedClass_comp GB GA hexactB hcontractB hexact hcontract GB hc' hb)).symm
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_isRelatedClass_left GA hexact hcontract GB f bijF c'
  obtain rfl := idA c₀ c (isRelatedClass_comp GA GB hexact hcontract hexactB hcontractB GA
    hc₀ hc')
  exact ⟨c', hc₀, hback⟩

end DerivedGeometry
