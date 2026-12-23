/-
Universal functors of no variable.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Universal
import Canon.Lemmas.Links.TensorCategory.VectActionExact
import Mathlib.Algebra.Category.FGModuleCat.Colimits

/-!
# Universal functors of no variable

Let `u` be an object of a linear category `P` over a field whose endomorphisms are the scalars, and
let the identity of every object be a finite sum of morphisms that factor through `u`.  Then `P` is
the category of finite-dimensional vector spaces and `u` is a line.  So the right exact linear
functors on `P` are determined by their value at `u`, which is arbitrary: the functor of no variable
with the value `u` is universal.

* `existsUnique_natTrans_app`: transformations are determined by their component at `u`.
* `exists_functor`: right exact linear functors with a given value at `u`.
* `isUniversalMultilinear_of_isEmpty`: the universal functor of no variable.
-/

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits Published.TensorCategory

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

variable (k) in
/-- The condition on an object `l` of a linear category to be a *line*: its endomorphisms are the
scalars and the identity of every object is a finite sum of morphisms that factor through `l`. -/
structure IsLine (l : P) : Prop where
  bijective_smul : Function.Bijective fun c : k => c • 𝟙 l
  exists_sum_eq_id (X : P) : ∃ (n : ℕ) (ι : Fin n → (l ⟶ X)) (π : Fin n → (X ⟶ l)),
    ∑ i, π i ≫ ι i = 𝟙 X

namespace IsLine

variable {l : P} (hl : IsLine k l)
include hl

/-- A natural transformation between linear functors is determined by its component at a line, and
every morphism between the values at the line is such a component. -/
theorem existsUnique_natTrans_app {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    (F G : P ⥤ D) [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] (a : F.obj l ⟶ G.obj l) :
    ∃! θ : F ⟶ G, θ.app l = a := by
  choose n ι π h using hl.exists_sum_eq_id
  have comm : ∀ e : l ⟶ l, F.map e ≫ a = a ≫ G.map e := fun e => by
    obtain ⟨c, rfl⟩ := hl.bijective_smul.2 e
    simp only [F.map_smul, G.map_smul, F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  let t : ∀ X, F.obj X ⟶ G.obj X := fun X => ∑ i, F.map (π X i) ≫ a ≫ G.map (ι X i)
  have ht : ∀ {X Y : P} (f : X ⟶ Y), F.map f ≫ t Y = t X ≫ G.map f := fun {X Y} f => by
    have e : ∀ i, f ≫ π Y i = ∑ j, π X j ≫ ι X j ≫ f ≫ π Y i := fun i => by
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, h X, Category.id_comp]
    have e' : ∀ j, ι X j ≫ f = ∑ i, (ι X j ≫ f ≫ π Y i) ≫ ι Y i := fun j => by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, h Y, Category.comp_id]
    simp only [t, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    calc ∑ i, F.map f ≫ F.map (π Y i) ≫ a ≫ G.map (ι Y i)
        = ∑ i, ∑ j, F.map (π X j) ≫ F.map (ι X j ≫ f ≫ π Y i) ≫ a ≫ G.map (ι Y i) :=
          Finset.sum_congr rfl fun i _ => by
            rw [← F.map_comp_assoc]
            refine (congrArg (fun g => F.map g ≫ a ≫ G.map (ι Y i)) (e i)).trans ?_
            rw [F.map_sum, Preadditive.sum_comp]
            exact Finset.sum_congr rfl fun j _ => by rw [F.map_comp, Category.assoc]
      _ = ∑ j, ∑ i, F.map (π X j) ≫ a ≫ G.map ((ι X j ≫ f ≫ π Y i) ≫ ι Y i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Category.assoc (F.map _) a, comm, Category.assoc, ← G.map_comp]
      _ = ∑ j, F.map (π X j) ≫ a ≫ G.map (ι X j) ≫ G.map f :=
          Finset.sum_congr rfl fun j _ => by
            rw [← G.map_comp, e' j, G.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  have ht₁ : t l = a := by
    simp only [t]
    calc ∑ i, F.map (π l i) ≫ a ≫ G.map (ι l i) = ∑ i, a ≫ G.map (π l i ≫ ι l i) :=
          Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, comm, Category.assoc, G.map_comp]
      _ = a := by rw [← Preadditive.comp_sum, ← G.map_sum, h, G.map_id, Category.comp_id]
  refine ⟨{ app := t, naturality := fun _ _ f => ht f }, ht₁, fun θ hθ => ?_⟩
  ext X
  change θ.app X = ∑ i, F.map (π X i) ≫ a ≫ G.map (ι X i)
  calc θ.app X = F.map (∑ i, π X i ≫ ι X i) ≫ θ.app X := by rw [h X, F.map_id, Category.id_comp]
    _ = ∑ i, F.map (π X i) ≫ a ≫ G.map (ι X i) := by
        rw [F.map_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [F.map_comp, Category.assoc, θ.naturality, hθ]

end IsLine

section Existence

variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P] {l : P}

/-- The morphisms from a line form a finite-dimensional space. -/
theorem IsLine.finite_hom (hl : IsLine k l) (X : P) : Module.Finite k (l ⟶ X) := by
  obtain ⟨n, ι, π, h⟩ := hl.exists_sum_eq_id X
  refine Module.Finite.of_surjective (Fintype.linearCombination k ι) fun f => ?_
  choose c hc using fun i => hl.bijective_smul.2 (f ≫ π i)
  refine ⟨c, ?_⟩
  calc Fintype.linearCombination k ι c = ∑ i, (f ≫ π i) ≫ ι i := by
        rw [Fintype.linearCombination_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [← hc, Linear.smul_comp, Category.id_comp]
    _ = f := by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, h, Category.comp_id]

variable (k l) in
/-- The functor that sends an object to the space of morphisms from `l`. -/
def homLine [∀ X : P, Module.Finite k (l ⟶ X)] : P ⥤ FGModuleCat.{w} k where
  obj X := FGModuleCat.of k (l ⟶ X)
  map f := FGModuleCat.ofHom (Linear.rightComp k l f)
  map_id _ := FGModuleCat.hom_ext (LinearMap.ext fun g => Category.comp_id g)
  map_comp f g := FGModuleCat.hom_ext (LinearMap.ext fun h => (Category.assoc h f g).symm)

instance [∀ X : P, Module.Finite k (l ⟶ X)] : (homLine k l).Additive where
  map_add := FGModuleCat.hom_ext (LinearMap.ext fun h => Preadditive.comp_add _ _ _ h _ _)

instance [∀ X : P, Module.Finite k (l ⟶ X)] : (homLine k l).Linear k where
  map_smul f c := FGModuleCat.hom_ext (LinearMap.ext fun h => Linear.comp_smul _ _ _ h c f)

/-- The morphisms from a line identify the category with that of finite-dimensional vector
spaces. -/
theorem IsLine.isEquivalence_homLine (hl : IsLine k l) [∀ X : P, Module.Finite k (l ⟶ X)]
    [HasFiniteBiproducts P] : (homLine k l).IsEquivalence where
  faithful := ⟨fun {X Y f g} e => by
    obtain ⟨n, ι, π, h⟩ := hl.exists_sum_eq_id X
    have e' : ∀ i, ι i ≫ f = ι i ≫ g := fun i =>
      LinearMap.congr_fun (congrArg (fun t => t.hom.hom) e) (ι i)
    rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, e', Category.assoc]⟩
  full := ⟨fun {X Y} φ => by
    obtain ⟨n, ι, π, h⟩ := hl.exists_sum_eq_id X
    let φ' : (l ⟶ X) →ₗ[k] (l ⟶ Y) := φ.hom.hom
    refine ⟨∑ i, π i ≫ φ' (ι i), FGModuleCat.hom_ext (LinearMap.ext ?_)⟩
    change ∀ g : l ⟶ X, g ≫ ∑ i, π i ≫ φ' (ι i) = φ' g
    intro g
    choose c hc using fun i => hl.bijective_smul.2 (g ≫ π i)
    calc g ≫ ∑ i, π i ≫ φ' (ι i) = ∑ i, c i • φ' (ι i) := by
          rw [Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← Category.assoc, ← hc, Linear.smul_comp, Category.id_comp]
      _ = φ' (∑ i, (g ≫ π i) ≫ ι i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← hc, Linear.smul_comp, Category.id_comp, map_smul]
      _ = φ' g := by
          simp only [Category.assoc]
          rw [← Preadditive.comp_sum, h, Category.comp_id]⟩
  essSurj := ⟨fun V => by
    let n := Module.finrank k V
    let ι : Fin n → (l ⟶ ⨁ fun _ : Fin n => l) := biproduct.ι fun _ : Fin n => l
    have key : Function.Bijective (Fintype.linearCombination k ι) := by
      constructor
      · refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun j =>
          hl.bijective_smul.1 ?_
        rw [Fintype.linearCombination_apply] at hc
        have h := congrArg (fun f => f ≫ biproduct.π (fun _ : Fin n => l) j) hc
        simp only [Preadditive.sum_comp, Linear.smul_comp, zero_comp] at h
        rw [Finset.sum_eq_single j (fun i _ hi => by rw [biproduct.ι_π_ne _ hi, smul_zero])
          (fun hj => absurd (Finset.mem_univ j) hj), biproduct.ι_π_self] at h
        simpa using h
      · intro f
        choose c hc using fun i => hl.bijective_smul.2 (f ≫ biproduct.π (fun _ : Fin n => l) i)
        refine ⟨c, ?_⟩
        calc Fintype.linearCombination k ι c = ∑ i, (f ≫ biproduct.π _ i) ≫ ι i := by
              rw [Fintype.linearCombination_apply]
              exact Finset.sum_congr rfl fun i _ => by
                rw [← hc, Linear.smul_comp, Category.id_comp]
          _ = f := by
              simp only [Category.assoc]
              rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id]
    exact ⟨_, ⟨((LinearEquiv.ofBijective _ key).symm ≪≫ₗ
      (Module.finBasis k V).equivFun.symm).toFGModuleCatIso⟩⟩⟩

/-- A finitely cocomplete linear category has right exact linear functors from `P` with any given
value at a line. -/
theorem IsLine.exists_functor (hl : IsLine k l) [HasFiniteBiproducts P] {D : Type (w + 1)}
    [Category.{w} D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D] (d : D) :
    ∃ G : P ⥤ D, TensorCat.rexFunctors k P D G ∧ Nonempty (G.obj l ≅ d) := by
  have := hl.finite_hom
  have := hl.isEquivalence_homLine
  refine ⟨homLine k l ⋙ copowerRight d, TensorCat.rexFunctors_comp k D
    ⟨inferInstance, inferInstance, inferInstance⟩ (isRightExactLinear_copowerRight d), ⟨?_⟩⟩
  let e : k ≃ₗ[k] (l ⟶ l) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (l ⟶ l) (𝟙 l)) hl.bijective_smul
  exact (copowerRight d).mapIso e.symm.toFGModuleCatIso ≪≫ copowerUnit d

variable {I : Type} [DecidableEq I] [IsEmpty I] {C : I → Type (w + 1)} [∀ i, Category.{w} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- The functor of no variable whose value is a line is universal. -/
theorem isUniversalMultilinear_of_isEmpty [HasFiniteBiproducts P] {T : (∀ i, C i) ⥤ P}
    {x₀ : ∀ i, C i} (hT : IsLine k (T.obj x₀)) : IsUniversalMultilinear k T where
  isRightExactMultilinear i := isEmptyElim i
  exists_comp_iso E F _ := by
    have : HasFiniteBiproducts (E : Type (w + 1)) := HasFiniteBiproducts.of_hasFiniteCoproducts
    obtain ⟨G, hG, ⟨e⟩⟩ := hT.exists_functor (F.obj x₀)
    have hx : ∀ x : ∀ i, C i, x = x₀ := fun x => funext isEmptyElim
    refine ⟨G, hG, ⟨NatIso.ofComponents (fun x => eqToIso (congrArg (T ⋙ G).obj (hx x)) ≪≫ e ≪≫
      eqToIso (congrArg F.obj (hx x).symm)) fun {x y} f => ?_⟩⟩
    obtain rfl := hx x
    obtain rfl := hx y
    obtain rfl : f = 𝟙 _ := funext isEmptyElim
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  bijective_whiskerLeft E G G' hG hG' := by
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨_, _, _⟩ := hG'
    have hx : ∀ x : ∀ i, C i, x = x₀ := fun x => funext isEmptyElim
    refine ⟨fun θ θ' h => ?_, fun β => ?_⟩
    · exact (hT.existsUnique_natTrans_app G G' (θ.app (T.obj x₀))).unique rfl
        (congrArg (fun t : T ⋙ G ⟶ T ⋙ G' => t.app x₀) h).symm
    · obtain ⟨θ, hθ, -⟩ := hT.existsUnique_natTrans_app G G' (β.app x₀)
      refine ⟨θ, NatTrans.ext (funext fun x => ?_)⟩
      obtain rfl := hx x
      exact hθ

end Existence

end ComparisonTheorems.TCPresentation
