/-
Graph functors of the universal construction with the same closed values are isomorphic.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.ReshetikhinTuraev.UniversalConstruction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Uniqueness of the universal construction

Two symmetric monoidal functors on decorated cobordisms given by the universal construction,
whose numbers on closed cobordisms agree, are related by exactly one natural monoidal
isomorphism: a vector of a filling goes to the vector of the same filling.

## Main results

* `DefectTQFT.exists_monoidalIso_on`: the isomorphism on a class of surfaces, with naturality,
  unit and tensor compatibility.
* `DefectTQFT.exists_monoidalIso_of_closed`: the same on all surfaces.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {obj' : DecoratedSurface C → ModuleCat.{w} k}
  {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
  {μ' : ∀ S T : DecoratedSurface C, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
  {ε' : 𝟙_ (ModuleCat.{w} k) ≅ obj' DecoratedSurface.empty}

omit [Field k] [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Two linear maps onto vector spaces with the same kernel differ by one isomorphism. -/
theorem exists_equiv_of_ker_eq {K : Type*} [Field K] {A V W : Type*} [AddCommGroup A]
    [Module K A] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : A →ₗ[K] V)
    (g : A →ₗ[K] W) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : LinearMap.ker f = LinearMap.ker g) : ∃ e : V ≃ₗ[K] W, ∀ a, e (f a) = g a := by
  refine ⟨(f.quotKerEquivOfSurjective hf).symm ≪≫ₗ (Submodule.quotEquivOfEq _ _ h) ≪≫ₗ
    g.quotKerEquivOfSurjective hg, fun a => ?_⟩
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f a) = Submodule.Quotient.mk a :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [LinearEquiv.trans_apply, h1, Submodule.quotEquivOfEq_mk]
  rfl

variable (hZ : IsGraphFunctor obj map μ ε)
  (hZ' : IsGraphFunctor obj' map' μ' ε')
  (hval : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, ε.hom ≫ map X ≫ ε.inv = ε'.hom ≫ map' X ≫ ε'.inv)

include hZ hZ' hval in
/-- A combination of fillings which is zero in one theory is zero in the other, where in the
second only zero is killed by all cobordisms into the empty surface. -/
theorem combination_eq_zero {S : DecoratedSurface C}
    (hzero : ∀ x : obj' S, (∀ N : DecoratedCobordism S DecoratedSurface.empty,
      (map' N).hom x = 0) → x = 0)
    {a : DecoratedCobordism DecoratedSurface.empty S →₀ k}
    (ha : Finsupp.linearCombination k (fun M => (ε.hom ≫ map M).hom (1 : k)) a = 0) :
    Finsupp.linearCombination k (fun M => (ε'.hom ≫ map' M).hom (1 : k)) a = 0 := by
  refine hzero _ fun N => ?_
  have h0 := congrArg (ε.inv.hom ∘ (map N).hom) ha
  simp only [Function.comp_apply, map_zero, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul] at h0 ⊢
  refine (map_eq_zero_iff ε'.inv.hom ?_).1 ?_
  · exact ((ModuleCat.mono_iff_injective _).1 inferInstance)
  · rw [map_sum, ← h0]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [map_smul]
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M N
    have e := hval X
    rw [hZ.map_comp M N X hX, hZ'.map_comp M N X hX] at e
    exact congrArg (a M • ·) (congrArg (fun q : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ _ => q.hom (1 : k))
      e).symm

include hZ hZ' hval

/-- The vectors of one filling in the two theories are matched by one isomorphism, at a surface
where the fillings span and only zero is killed by all cobordisms into the empty surface. -/
theorem exists_spaceEquiv {S : DecoratedSurface C}
    (hspan : Submodule.span k (Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
      (ε.hom ≫ map M).hom (1 : k)) = ⊤)
    (hspan' : Submodule.span k (Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
      (ε'.hom ≫ map' M).hom (1 : k)) = ⊤)
    (hzero : ∀ x : obj S, (∀ N : DecoratedCobordism S DecoratedSurface.empty,
      (map N).hom x = 0) → x = 0)
    (hzero' : ∀ x : obj' S, (∀ N : DecoratedCobordism S DecoratedSurface.empty,
      (map' N).hom x = 0) → x = 0) :
    ∃ Φ : obj S ≅ obj' S, ∀ M : DecoratedCobordism DecoratedSurface.empty S,
      ε.hom ≫ map M ≫ Φ.hom = ε'.hom ≫ map' M := by
  have hs : Function.Surjective (Finsupp.linearCombination k
      fun M : DecoratedCobordism DecoratedSurface.empty S => (ε.hom ≫ map M).hom (1 : k)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hspan
  have hs' : Function.Surjective (Finsupp.linearCombination k
      fun M : DecoratedCobordism DecoratedSurface.empty S => (ε'.hom ≫ map' M).hom (1 : k)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hspan'
  have hker : LinearMap.ker (Finsupp.linearCombination k
        fun M : DecoratedCobordism DecoratedSurface.empty S => (ε.hom ≫ map M).hom (1 : k)) =
      LinearMap.ker (Finsupp.linearCombination k
        fun M : DecoratedCobordism DecoratedSurface.empty S => (ε'.hom ≫ map' M).hom (1 : k)) :=
    Submodule.ext fun a => ⟨combination_eq_zero hZ hZ' hval hzero',
      combination_eq_zero hZ' hZ (fun X => (hval X).symm) hzero⟩
  obtain ⟨e, he⟩ := exists_equiv_of_ker_eq _ _ hs hs' hker
  refine ⟨e.toModuleIso, fun M => ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  have h := he (Finsupp.single M 1)
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h
  exact h

/-- **Uniqueness of the universal construction on a class of surfaces**: on a class `P` of
surfaces closed under sums and containing the empty one, on which the fillings span and only zero
is killed by the cobordisms into the empty surface, a natural monoidal isomorphism of the two
theories carries every vector of a filling to the vector of the same filling. -/
theorem exists_monoidalIso_on {P : DecoratedSurface C → Prop}
    (hsum : ∀ S T, P S → P T → P (S.sum T)) (hempty : P DecoratedSurface.empty)
    (hspan : ∀ S, P S → Submodule.span k (Set.range fun
      M : DecoratedCobordism DecoratedSurface.empty S => (ε.hom ≫ map M).hom (1 : k)) = ⊤)
    (hspan' : ∀ S, P S → Submodule.span k (Set.range fun
      M : DecoratedCobordism DecoratedSurface.empty S => (ε'.hom ≫ map' M).hom (1 : k)) = ⊤)
    (hzero : ∀ S, P S → ∀ x : obj S, (∀ N : DecoratedCobordism S DecoratedSurface.empty,
      (map N).hom x = 0) → x = 0)
    (hzero' : ∀ S, P S → ∀ x : obj' S, (∀ N : DecoratedCobordism S DecoratedSurface.empty,
      (map' N).hom x = 0) → x = 0) :
    ∃ Φ : ∀ S : DecoratedSurface C, P S → (obj S ≅ obj' S),
      (∀ {S T : DecoratedSurface C} (hS : P S) (hT : P T) (M : DecoratedCobordism S T),
        map M ≫ (Φ T hT).hom = (Φ S hS).hom ≫ map' M) ∧
      (∀ (S T : DecoratedSurface C) (hS : P S) (hT : P T),
        (μ S T).hom ≫ (Φ (S.sum T) (hsum S T hS hT)).hom =
          ((Φ S hS).hom ⊗ₘ (Φ T hT).hom) ≫ (μ' S T).hom) ∧
      ε.hom ≫ (Φ DecoratedSurface.empty hempty).hom = ε'.hom := by
  have hex : ∀ (S : DecoratedSurface C) (hS : P S), ∃ Φ : obj S ≅ obj' S,
      ∀ M : DecoratedCobordism DecoratedSurface.empty S,
        ε.hom ≫ map M ≫ Φ.hom = ε'.hom ≫ map' M := fun S hS =>
    exists_spaceEquiv hZ hZ' hval (hspan S hS) (hspan' S hS) (hzero S hS) (hzero' S hS)
  choose Φ hΦ using hex
  have hext : ∀ {S : DecoratedSurface C} {V : ModuleCat.{w} k} (_ : P S) (p q : obj S ⟶ V),
      (∀ M : DecoratedCobordism DecoratedSurface.empty S,
        ε.hom ≫ map M ≫ p = ε.hom ≫ map M ≫ q) → p = q := fun {S V} hS p q h => by
    refine ModuleCat.hom_ext (LinearMap.ext_on (hspan S hS) ?_)
    rintro _ ⟨M, rfl⟩
    exact congrArg (fun r : 𝟙_ (ModuleCat.{w} k) ⟶ V => r.hom (1 : k)) (h M)
  refine ⟨Φ, fun {S T} hS hT M => hext hS _ _ fun N => ?_, fun S T hS hT => ?_, ?_⟩
  · obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing N M
    rw [reassoc_of% hΦ S hS N, ← hZ'.map_comp N M X hX, ← hΦ T hT X, hZ.map_comp N M X hX,
      Category.assoc]
  · have key : ∀ (M : DecoratedCobordism DecoratedSurface.empty S)
        (N : DecoratedCobordism DecoratedSurface.empty T),
        ((ε.hom ≫ map M) ⊗ₘ (ε.hom ≫ map N)) ≫ (μ S T).hom ≫ (Φ (S.sum T) (hsum S T hS hT)).hom =
          ((ε'.hom ≫ map' M) ⊗ₘ (ε'.hom ≫ map' N)) ≫ (μ' S T).hom := fun M N => by
      obtain ⟨U, -, hU₀⟩ := DecoratedCobordism.exists_isDisjointUnion M N
      let e := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)
      obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder e
      obtain ⟨Q, hP, hP'⟩ : ∃ P : DecoratedCobordism DecoratedSurface.empty (S.sum T),
          map U = map L ≫ map P ∧ map' U = map' L ≫ map' P := by
        obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing L (U.relabelIn e.symm)
        have hd := hL.gluing_left hX
        rw [DecoratedCobordism.relabelIn_relabelIn, e.trans_symm,
          DecoratedCobordism.relabelIn_refl] at hd
        exact ⟨U.relabelIn e.symm, (hZ.map_congr _ _ hd).symm.trans (hZ.map_comp _ _ _ hX),
          (hZ'.map_congr _ _ hd).symm.trans (hZ'.map_comp _ _ _ hX)⟩
      have h1 := hZ.left_unitality _ L hL
      have h1' := hZ'.left_unitality _ L hL
      rw [MonoidalCategory.tensorHom_comp_tensorHom .. |>.symm,
        MonoidalCategory.tensorHom_comp_tensorHom .. |>.symm, Category.assoc, Category.assoc,
        ← Category.assoc (map M ⊗ₘ _), hZ.μ_natural M N U hU₀,
        hZ'.μ_natural M N U hU₀, hP, hP']
      simp only [Category.assoc, MonoidalCategory.tensorHom_def]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
      have h2 : (𝟙_ (ModuleCat.{w} k) ◁ ε.hom) ≫ (ε.hom ▷ obj DecoratedSurface.empty) ≫
          (μ DecoratedSurface.empty DecoratedSurface.empty).hom ≫ map L =
            (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ε.hom := by
        rw [← h1, leftUnitor_naturality]
      have h2' : (𝟙_ (ModuleCat.{w} k) ◁ ε'.hom) ≫ (ε'.hom ▷ obj' DecoratedSurface.empty) ≫
          (μ' DecoratedSurface.empty DecoratedSurface.empty).hom ≫ map' L =
            (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ε'.hom := by
        rw [← h1', leftUnitor_naturality]
      rw [reassoc_of% h2, reassoc_of% h2', hΦ _ (hsum S T hS hT) Q]
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    induction (hspan S hS).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
    | zero => simp [TensorProduct.zero_tmul]
    | add a b _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | smul r a _ ha => simp only [← TensorProduct.smul_tmul', map_smul, ha]
    | mem a ha =>
      obtain ⟨M, rfl⟩ := ha
      induction (hspan T hT).ge (Submodule.mem_top (x := y)) using
        Submodule.span_induction with
      | zero => simp [TensorProduct.tmul_zero]
      | add a b _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | smul r a _ ha => simp only [TensorProduct.tmul_smul, map_smul, ha]
      | mem b hb =>
        obtain ⟨N, rfl⟩ := hb
        have h3 := key M N
        rw [← hΦ S hS M, ← hΦ T hT N, ← Category.assoc ε.hom, ← Category.assoc ε.hom,
          MonoidalCategory.tensorHom_comp_tensorHom .. |>.symm, Category.assoc] at h3
        exact congrArg (fun r : 𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k) ⟶ _ =>
          r.hom ((1 : k) ⊗ₜ[k] (1 : k))) h3
  · obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl
      (DecoratedSurface.empty : DecoratedSurface C)
    have h := hΦ DecoratedSurface.empty hempty I
    rwa [hZ.map_id _ I hI, hZ'.map_id _ I hI, Category.id_comp, Category.comp_id] at h

/-- **Uniqueness of the universal construction**: a natural monoidal isomorphism of the two
theories which carries every vector of a filling to the vector of the same filling. -/
theorem exists_monoidalIso_of_closed
    {τ τ' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hU : ReshetikhinTuraev.IsUniversalConstruction k τ obj map ε)
    (hU' : ReshetikhinTuraev.IsUniversalConstruction k τ' obj' map' ε') :
    ∃ Φ : ∀ S : DecoratedSurface C, obj S ≅ obj' S,
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        map M ≫ (Φ T).hom = (Φ S).hom ≫ map' M) ∧
      (∀ S T : DecoratedSurface C, (μ S T).hom ≫ (Φ (S.sum T)).hom =
        ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ (μ' S T).hom) ∧
      ε.hom ≫ (Φ DecoratedSurface.empty).hom = ε'.hom := by
  obtain ⟨Φ, hnat, hμ, hε⟩ := exists_monoidalIso_on hZ hZ' hval (P := fun _ => True)
    (fun _ _ _ _ => trivial) trivial (fun S _ => SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU S)
    (fun S _ => SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU' S)
    (fun _ _ x => SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU x)
    (fun _ _ x => SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU' x)
  exact ⟨fun S => Φ S trivial, fun M => hnat trivial trivial M,
    fun S T => hμ S T trivial trivial, hε⟩

end DefectTQFT

end
