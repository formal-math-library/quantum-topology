import Canon.Lemmas.ComplementaryLemmas.MixedStratification.FiniteRepresentations
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Finite-dimensional graded vector spaces

The finite-dimensional graded vector spaces `ComplementaryLemmas.GradedSpaces k` form an abelian category.
It has the shifts `V⟨n⟩` of the grading, its objects are built by extensions from the field `k` in
single degrees, and these lines are projective, have only scalar endomorphisms and no maps between
them.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits

universe u

variable (k : Type u) [Field k]

section Free

variable {J : Type} [SmallCategory J] (j : J)

/-- The free representation on one vector at `j`. -/
def freeRep : J ⥤ ModuleCat.{u} k where
  obj i := ModuleCat.of k ((j ⟶ i) →₀ k)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain k k (· ≫ g))
  map_id i := ModuleCat.hom_ext <| Finsupp.lhom_ext fun g c => by simp
  map_comp g h := ModuleCat.hom_ext <| Finsupp.lhom_ext fun g c => by
    simp [Finsupp.mapDomain_single]

variable {k j} {Y : J ⥤ ModuleCat.{u} k}

/-- The map from the free representation that sends the generator to `y`. -/
def freeRepDesc (y : Y.obj j) : freeRep k j ⟶ Y where
  app i := ModuleCat.ofHom (Finsupp.linearCombination k fun g : j ⟶ i => Y.map g y)
  naturality i i' g := ModuleCat.hom_ext <| Finsupp.lhom_ext fun g c => by
    simp [freeRep, Finsupp.mapDomain_single]

/-- The generator of the free representation. -/
def freeRepGen : (freeRep k j).obj j := Finsupp.single (𝟙 j) 1

/-- The map from the free representation takes the generator to `y`. -/
theorem freeRepDesc_gen (y : Y.obj j) : (freeRepDesc y).app j freeRepGen = y := by
  refine (Finsupp.linearCombination_single k 1 (𝟙 j)).trans ?_
  simp

/-- The images of the generator under the arrows are the basis vectors. -/
theorem freeRep_map_gen {i : J} (a : j ⟶ i) :
    (freeRep k j).map a freeRepGen = (Finsupp.single a 1 : (j ⟶ i) →₀ k) :=
  (Finsupp.mapDomain_single (f := (· ≫ a)) (a := 𝟙 j) (b := (1 : k))).trans (by simp)

/-- Maps from the free representation are determined by the image of the generator. -/
theorem freeRep_hom_ext {f g : freeRep k j ⟶ Y} (h : f.app j freeRepGen = g.app j freeRepGen) :
    f = g := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext <| Finsupp.lhom_ext' fun a =>
    LinearMap.ext_ring ?_)
  have hf := congr($(f.naturality a) freeRepGen)
  have hg := congr($(g.naturality a) freeRepGen)
  refine (congrArg (f.app i) (freeRep_map_gen a).symm).trans (hf.trans ?_)
  refine Eq.trans ?_ (hg.symm.trans (congrArg (g.app i) (freeRep_map_gen a)))
  exact congrArg (Y.map a) h

variable {R : MorphismProperty J}

/-- Epimorphisms of representations are surjective at each object. -/
theorem surjective_app_of_epi {X Z : Reps k R} (e : X ⟶ Z) [Epi e] (i : J) :
    Function.Surjective (e.hom.app i) := by
  have := (finiteReps k R).preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : Epi e.hom := inferInstanceAs (Epi ((finiteReps k R).ι.map e))
  exact (ModuleCat.epi_iff_surjective (e.hom.app i)).1 inferInstance

/-- Free representations are projective. -/
theorem projective_freeRep (h : finiteReps k R (freeRep k j)) :
    Projective (⟨freeRep k j, h⟩ : Reps k R) where
  factors {E X} f e _ := by
    obtain ⟨y, hy⟩ := surjective_app_of_epi e j (f.hom.app j freeRepGen)
    exact ⟨(finiteReps k R).homMk (freeRepDesc y), ObjectProperty.hom_ext _ (freeRep_hom_ext
      ((congrArg (e.hom.app j) (freeRepDesc_gen y)).trans hy))⟩

end Free

/-- The finite-dimensional graded vector spaces. -/
abbrev GradedSpaces : Type _ := Reps k (⊥ : MorphismProperty (Discrete ℤ))

/-- The translation of the integers by `n`. -/
def translate (n : ℤ) : Discrete ℤ ⥤ Discrete ℤ := Discrete.functor fun i => ⟨i + n⟩

/-- Translations are injective. -/
theorem translate_obj_injective (n : ℤ) : Function.Injective (translate n).obj :=
  fun i j h => by simpa [translate, Discrete.ext_iff] using h

/-- The shift `V⟨n⟩` of the grading: `V⟨n⟩_i = V_{i + n}`. -/
def gradedTwist (n : ℤ) : GradedSpaces k ⥤ GradedSpaces k :=
  reindex k (translate n) (translate_obj_injective n) bot_le

instance (n : ℤ) : PreservesFiniteLimits (gradedTwist k n) := by
  unfold gradedTwist; infer_instance

instance (n : ℤ) : PreservesFiniteColimits (gradedTwist k n) := by
  unfold gradedTwist; infer_instance

instance (n : ℤ) : (gradedTwist k n).Additive := by
  unfold gradedTwist; infer_instance

instance (n : ℤ) : (gradedTwist k n).Linear k := by
  unfold gradedTwist; infer_instance

/-- The shift of the grading by zero is the identity. -/
def gradedTwistZero : gradedTwist k 0 ≅ 𝟭 (GradedSpaces k) :=
  reindexIso k _ _ _ (G' := 𝟭 _) Function.injective_id bot_le
    (Discrete.natIso fun i => eqToIso (Discrete.ext (add_zero i.as))) ≪≫
    reindexId k ⊥ Function.injective_id bot_le

/-- The shifts of the grading compose as the integers add. -/
def gradedTwistAdd (m n : ℤ) : gradedTwist k (m + n) ≅ gradedTwist k m ⋙ gradedTwist k n :=
  reindexIso k _ _ _ (G' := translate n ⋙ translate m)
    ((translate_obj_injective m).comp (translate_obj_injective n)) bot_le
    (Discrete.natIso fun i => eqToIso (Discrete.ext (by
      change i.as + (m + n) = i.as + n + m
      omega))) ≪≫
    reindexComp k (translate m) (translate_obj_injective m) bot_le (translate n)
      (translate_obj_injective n) bot_le _ _

/-- The field `k` in degree `n`. -/
def gradedLine (n : ℤ) : GradedSpaces k :=
  ⟨freeRep k ⟨n⟩, fun _ _ _ h => h.elim,
    fun j => inferInstanceAs (Module.Finite k (((⟨n⟩ : Discrete ℤ) ⟶ j) →₀ k)),
    (Set.finite_singleton (⟨n⟩ : Discrete ℤ)).subset fun j hj => by
      have : Nontrivial (((⟨n⟩ : Discrete ℤ) ⟶ j) →₀ k) := hj
      obtain ⟨f, hf⟩ := exists_ne (0 : ((⟨n⟩ : Discrete ℤ) ⟶ j) →₀ k)
      obtain ⟨g, -⟩ := Finsupp.ne_iff.1 hf
      exact (Discrete.ext (Discrete.eq_of_hom g)).symm⟩

instance (n : ℤ) : Projective (gradedLine k n) := projective_freeRep _

variable {k}

/-- A graded space with a non-zero vector of degree `n` contains a copy of `k` in degree `n`. -/
theorem exists_shortExact_gradedLine {Y : GradedSpaces k} {j : Discrete ℤ} {y : Y.obj.obj j}
    (hy : y ≠ 0) : ∃ (Z : GradedSpaces k) (f : gradedLine k j.as ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧ g.hom.app j y = 0 := by
  let f : gradedLine k j.as ⟶ Y := (finiteReps k _).homMk (freeRepDesc y)
  have hf : Mono f := by
    have : Mono (freeRepDesc y) := by
      refine (NatTrans.mono_iff_mono_app _).2 fun i => (ModuleCat.mono_iff_injective _).2 ?_
      refine (injective_iff_map_eq_zero _).2 fun (v : (j ⟶ i) →₀ k) hv =>
        Finsupp.ext fun g => ?_
      obtain rfl : j = i := Discrete.ext (Discrete.eq_of_hom g)
      obtain rfl : g = 𝟙 j := Subsingleton.elim _ _
      have hv' : v = v (𝟙 j) • (Finsupp.single (𝟙 j) 1 : (j ⟶ j) →₀ k) :=
        Finsupp.ext fun a => by
          obtain rfl : a = 𝟙 j := Subsingleton.elim _ _
          simp
      have : v (𝟙 j) • y = 0 :=
        (congrArg (v (𝟙 j) • ·) (freeRepDesc_gen y)).symm.trans <| (map_smul _ _ _).symm.trans <|
          (congrArg ((freeRepDesc y).app j) hv'.symm).trans hv
      exact (smul_eq_zero.1 this).resolve_right hy
    exact (finiteReps k _).ι.mono_of_mono_map this
  refine ⟨cokernel f, f, cokernel.π f, cokernel.condition f,
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf inferInstance, ?_⟩
  have := congr(($(cokernel.condition f)).hom.app j freeRepGen)
  exact (congrArg ((cokernel.π f).hom.app j) (freeRepDesc_gen y)).symm.trans this

/-- A property of graded spaces that holds for the lines and passes to extensions holds for all. -/
theorem prop_of_gradedLine (P : ObjectProperty (GradedSpaces k)) (h0 : ∀ Y, IsZero Y → P Y)
    (hL : ∀ n, P (gradedLine k n))
    (hext : ∀ S : ShortComplex (GradedSpaces k), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (Y : GradedSpaces k) : P Y := by
  suffices ∀ (d : ℕ) (F : Finset (Discrete ℤ)) (Y : GradedSpaces k),
      {j | Nontrivial (Y.obj.obj j)} ⊆ F → ∑ j ∈ F, Module.finrank k (Y.obj.obj j) = d → P Y from
    this _ Y.property.2.2.toFinset Y (by simp) rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro F Y hF hd
    by_cases hY : ∃ j, Nontrivial (Y.obj.obj j)
    · obtain ⟨j, hj⟩ := hY
      obtain ⟨y, hy⟩ := exists_ne (0 : Y.obj.obj j)
      obtain ⟨Z, f, g, w, hS, hg⟩ := exists_shortExact_gradedLine hy
      have := hS.epi_g
      have hs (i) : Function.Surjective (g.hom.app i).hom := surjective_app_of_epi g i
      refine hext _ hS (hL _) (ih _ ?_ F Z (fun i hi => hF ?_) rfl)
      · rw [← hd]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hF hj, ?_⟩
        · have := Y.property.2.1 i
          exact LinearMap.finrank_le_finrank_of_surjective (hs i)
        · have := Y.property.2.1 j
          have h := (g.hom.app j).hom.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.2 (hs j), finrank_top] at h
          have : Nontrivial (LinearMap.ker (g.hom.app j).hom) :=
            ⟨⟨y, hg⟩, 0, fun h => hy (congrArg Subtype.val h)⟩
          have := Module.finrank_pos (R := k) (M := LinearMap.ker (g.hom.app j).hom)
          omega
      · have : Nontrivial (Z.obj.obj i) := hi
        exact (hs i).nontrivial
    · refine h0 _ ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_))
      ext j x
      have : Subsingleton (Y.obj.obj j) := not_nontrivial_iff_subsingleton.1 fun h => hY ⟨j, h⟩
      exact Subsingleton.elim _ _

variable (k)

/-- The endomorphisms of `k` in one degree are the scalars. -/
theorem bijective_smul_id_gradedLine (n : ℤ) :
    Function.Bijective fun c : k => c • 𝟙 (gradedLine k n) := by
  have h (c : k) : (c • 𝟙 (gradedLine k n)).hom.app ⟨n⟩ freeRepGen =
      (Finsupp.single (𝟙 _) c : ((⟨n⟩ : Discrete ℤ) ⟶ ⟨n⟩) →₀ k) :=
    (Finsupp.smul_single c (𝟙 (⟨n⟩ : Discrete ℤ)) (1 : k)).trans (by simp)
  refine ⟨fun c d hcd => Finsupp.single_injective (𝟙 (⟨n⟩ : Discrete ℤ)) ?_, fun f => ?_⟩
  · exact (h c).symm.trans ((congrArg (fun f => f.hom.app ⟨n⟩ freeRepGen) hcd).trans (h d))
  · let v : ((⟨n⟩ : Discrete ℤ) ⟶ ⟨n⟩) →₀ k := f.hom.app ⟨n⟩ freeRepGen
    refine ⟨v (𝟙 _), ObjectProperty.hom_ext _ (freeRep_hom_ext ((h _).trans ?_))⟩
    refine Finsupp.ext fun g => ?_
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    exact Finsupp.single_eq_same

/-- There are no maps between copies of `k` in different degrees. -/
theorem gradedLine_hom_eq_zero {m n : ℤ} (h : m ≠ n) (f : gradedLine k m ⟶ gradedLine k n) :
    f = 0 := by
  refine ObjectProperty.hom_ext _ (freeRep_hom_ext ?_)
  refine Finsupp.ext fun g => ?_
  exact (h (Discrete.eq_of_hom g).symm).elim

/-- The shifts of `k` in one degree. -/
def gradedTwistLineIso (m n : ℤ) :
    (gradedTwist k n).obj (gradedLine k m) ≅ gradedLine k (m - n) :=
  (finiteReps k _).isoMk (Discrete.natIso fun i => LinearEquiv.toModuleIso (Finsupp.domLCongr
    { toFun := fun g => eqToHom (Discrete.ext (by
        have := Discrete.eq_of_hom g
        simp only [translate, Discrete.functor_obj_eq_as] at this
        change m - n = i.as
        omega))
      invFun := fun g => eqToHom (Discrete.ext (by
        have := Discrete.eq_of_hom g
        change m = i.as + n
        simp only at this
        omega))
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }))

/-- There are no maps from `k` in one degree to its shifts. -/
theorem gradedLine_hom_twist_eq_zero {m n : ℤ} (hn : n ≠ 0)
    (f : gradedLine k m ⟶ (gradedTwist k n).obj (gradedLine k m)) : f = 0 := by
  rw [← cancel_mono (gradedTwistLineIso k m n).hom, zero_comp]
  exact gradedLine_hom_eq_zero k (by omega) _

end ComplementaryLemmas
