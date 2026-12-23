/-
The bar complex preserves coproducts.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The bar complex preserves coproducts

An additive functor to modules preserves a coproduct as soon as the images of the summands span
the value at the coproduct: they are independent by the projections onto the summands.  So the
sums of tensor products with given modules, and the degrees of the bar complex, preserve
coproducts.

## Main results

* `CategoryTheory.Functor.preservesColimit_of_iSup_range_eq_top`
* `CategoryTheory.Linear.RightModule.preservesCoproducts_familySum`
* the instance of `PreservesColimitsOfShape (Discrete J) (bar K)`.
-/

universe v u w

open CategoryTheory Limits ComplexShape TensorProduct DirectSum

noncomputable section

namespace CategoryTheory.Functor

variable {k : Type v} [Ring k] {A : Type u} [Category.{w} A] [Preadditive A]
  (G : A ⥤ ModuleCat.{v} k) [G.Additive]

omit [Preadditive A] [G.Additive] in
/-- If a functor to modules preserves a coproduct, the images of the summands span. -/
theorem iSup_range_map_sigmaι_eq_top {J : Type} (X : J → A) [HasColimit (Discrete.functor X)]
    [PreservesColimit (Discrete.functor X) G] :
    (⨆ j, LinearMap.range (G.map (Sigma.ι X j)).hom) = ⊤ := by
  set S := ⨆ j, LinearMap.range (G.map (Sigma.ι X j)).hom
  have h : ModuleCat.ofHom S.mkQ = 0 := Cofan.IsColimit.hom_ext
    (isColimitOfHasCoproductOfPreservesColimit G X) _ _ fun j => ModuleCat.hom_ext
      (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero S).2
        (Submodule.mem_iSup_of_mem j ⟨y, rfl⟩))
  exact eq_top_iff.2 fun z _ => (Submodule.Quotient.mk_eq_zero S).1 congr($h z)

/-- An additive functor to modules preserves a coproduct if the images of the summands span. -/
theorem preservesColimit_of_iSup_range_eq_top {J : Type} (X : J → A)
    [HasColimit (Discrete.functor X)]
    (h : (⨆ j, LinearMap.range (G.map (Sigma.ι X j)).hom) = ⊤) :
    PreservesColimit (Discrete.functor X) G := by
  classical
  have hσ (j : J) : Sigma.ι (fun j => G.obj (X j)) j ≫ sigmaComparison G X = G.map (Sigma.ι X j) :=
    ι_comp_sigmaComparison G X j
  have : IsIso (sigmaComparison G X) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
    · let π (i : J) : (∐ fun j => G.obj (X j)) ⟶ G.obj (X i) :=
        Sigma.desc fun j => if h : j = i then eqToHom (by rw [h]) else 0
      have hπ (i : J) : sigmaComparison G X ≫
          G.map (Sigma.desc fun j => if h : j = i then eqToHom (by rw [h]) else 0) = π i := by
        refine Sigma.hom_ext _ _ fun j => ?_
        rw [← Category.assoc, hσ, ← G.map_comp, Sigma.ι_desc, Sigma.ι_desc]
        by_cases hji : j = i
        · subst hji
          simp
        · simp [hji]
      have hzero (i : J) : π i z = 0 := by
        rw [← hπ, ConcreteCategory.comp_apply, hz, map_zero]
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ z).1
        ((iSup_range_map_sigmaι_eq_top (𝟭 _) fun j => G.obj (X j)).symm ▸ Submodule.mem_top)
      choose g hg using hf
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 : g i = 0 := by
        rw [← hzero i, Finsupp.sum, _root_.map_sum, Finset.sum_eq_single i]
        · rw [← hg i]
          exact congr($((Sigma.ι_desc (f := fun j => G.obj (X j))
            (p := fun j => if h : j = i then eqToHom (by rw [h]) else 0) i).trans
              (dif_pos rfl)) (g i)).symm
        · intro j _ hji
          rw [← hg j]
          exact congr($((Sigma.ι_desc (f := fun j => G.obj (X j))
            (p := fun j => if h : j = i then eqToHom (by rw [h]) else 0) j).trans
              (dif_neg hji)) (g j))
        · exact fun h' => absurd hi h'
      show f i = 0
      rw [← hg i, hi0, map_zero]
    · have hy : y ∈ ⨆ j, LinearMap.range (G.map (Sigma.ι X j)).hom := h ▸ Submodule.mem_top
      induction hy using Submodule.iSup_induction' with
      | mem j y hy =>
        obtain ⟨x, rfl⟩ := hy
        exact ⟨Sigma.ι (fun j => G.obj (X j)) j x, congr($(hσ j) x)⟩
      | zero => exact ⟨0, map_zero _⟩
      | add y y' _ _ hy hy' =>
        obtain ⟨a, ha⟩ := hy
        obtain ⟨b, hb⟩ := hy'
        exact ⟨a + b, by rw [_root_.map_add, ha, hb]⟩
  exact PreservesCoproduct.of_iso_comparison G X

end CategoryTheory.Functor

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- Sums of tensor products with given modules preserve coproducts. -/
instance preservesCoproducts_familySum (K : C → RightModule k D) (J : Type) :
    PreservesColimitsOfShape (Discrete J) (familySum K) := by
  refine ⟨fun {F} => ?_⟩
  suffices h : ∀ X : J → RightModule k C, PreservesColimit (Discrete.functor X) (familySum K) from
    @preservesColimit_of_iso_diagram _ _ _ _ _ _ (Discrete.functor (fun j => F.obj ⟨j⟩)) F _
      Discrete.natIsoFunctor.symm (h _)
  intro X
  have hB (B : D) : PreservesColimit (Discrete.functor X) (familySum K ⋙ valueAt k B) := by
    refine Functor.preservesColimit_of_iSup_range_eq_top _ X (eq_top_iff.2 ?_)
    classical
    intro z hz
    clear hz
    set S := ⨆ j, LinearMap.range ((familySum K ⋙ valueAt k B).map (Sigma.ι X j)).hom
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | of A t =>
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero (incl K (∐ X) A B)).symm ▸ zero_mem S
      | add a b ha hb =>
        exact (map_add (incl K (∐ X) A B) a b).symm ▸ add_mem ha hb
      | tmul x y =>
        have hx : x ∈ ⨆ j, LinearMap.range ((valueAt k A).map (Sigma.ι X j)).hom :=
          (Functor.iSup_range_map_sigmaι_eq_top (valueAt k A) X).symm ▸ Submodule.mem_top
        show incl K (∐ X) A B (x ⊗ₜ y) ∈ S
        induction hx using Submodule.iSup_induction' with
        | mem j x hx =>
          obtain ⟨x', rfl⟩ := hx
          exact Submodule.mem_iSup_of_mem j
            ⟨incl K (X j) A B (x' ⊗ₜ y), familySum_map_app_incl K (Sigma.ι X j) A B x' y⟩
        | zero => rw [TensorProduct.zero_tmul, _root_.map_zero]; exact zero_mem S
        | add a b _ _ ha hb =>
          rw [TensorProduct.add_tmul, _root_.map_add]
          exact add_mem ha hb
  have : PreservesColimit (Discrete.functor X)
      (familySum K ⋙ (IsLinearCopresheaf k D).ι) :=
    preservesColimit_of_evaluation _ _ hB
  exact preservesColimit_of_reflects_of_preserves (familySum K) (IsLinearCopresheaf k D).ι

instance (J : Type) : PreservesColimitsOfShape (Discrete J) (freeCover k C) :=
  preservesCoproducts_familySum (corep k) J

instance preservesCoproducts_powerFunctor (J : Type) : ∀ n,
    PreservesColimitsOfShape (Discrete J) (powerFunctor (k := k) (C := C) n)
  | 0 => preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id f).trans (Category.id_comp f).symm :
          𝟭 (RightModule k C) ≅ powerFunctor 0)
  | n + 1 =>
    have := preservesCoproducts_powerFunctor J n
    preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm :
          powerFunctor (k := k) (C := C) n ⋙ freeCover k C ≅ powerFunctor (n + 1))

variable (K : PreBimodule k C D) [IsLinearBimodule K]

instance (J : Type) : PreservesColimitsOfShape (Discrete J) (bimoduleSum K) :=
  preservesCoproducts_familySum _ J

/-- The bar complex preserves coproducts. -/
instance (J : Type) : PreservesColimitsOfShape (Discrete J) (bar K) := by
  refine ⟨fun {F} => ⟨fun {c} hc => ⟨HomologicalComplex.isColimitOfEval _ _ fun p => ?_⟩⟩⟩
  have : PreservesColimitsOfShape (Discrete J) (bar K ⋙ HomologicalComplex.eval _ (up ℤ) p) :=
    match p with
    | Int.negSucc n => preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
          (Category.comp_id _).trans (Category.id_comp _).symm :
            powerFunctor (n + 1) ⋙ bimoduleSum K ≅ bar K ⋙ HomologicalComplex.eval _ _ _)
    | Int.ofNat 0 => preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
          (Category.comp_id _).trans (Category.id_comp _).symm :
            bimoduleSum K ≅ bar K ⋙ HomologicalComplex.eval _ _ _)
    | Int.ofNat (_ + 1) =>
      ⟨fun {F} => ⟨fun {c} _ => ⟨{
        desc := fun _ => 0
        fac := fun _ j => (isZero_zero _).eq_of_src _ _
        uniq := fun _ _ _ => (isZero_zero _).eq_of_src _ _ }⟩⟩⟩
  exact (isColimitOfPreserves (bar K ⋙ HomologicalComplex.eval _ (up ℤ) p) hc)

end CategoryTheory.Linear.RightModule
