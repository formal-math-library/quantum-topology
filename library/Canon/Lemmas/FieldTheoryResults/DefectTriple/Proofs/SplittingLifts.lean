/-
Splittings over their parts and over their targets.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.SliceLifts
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Splitting

/-!
# Slices of splittings over parts and over targets

Morphisms into the parts of a splitting lift by taking disjoint unions, morphisms into its targets
by decomposing their sources, and continuous families between lifts lift uniquely.  So on slices
both functors give trivial fibrations.

See more: Lurie, *Higher algebra*, proof of Theorem 3.1.2.3.

## Main results

* `FieldTheoryResults.DefectTriple.trivialFibrations_sliceLift_parts`
* `FieldTheoryResults.DefectTriple.trivialFibrations_sliceLift_targets`
-/

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat Topology
open SSet.coneSlice (point)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open OperadicNerve

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {n m : ℕ} {τ : Fin n → Fin m} (hsel : HasSelections U)

/-- The morphisms of families with a component in an open and closed set form one. -/
theorem isClopen_component_subset {k : ℕ} {X Y : Fin k → C} (b : Fin k) {S : Set (X b ⟶ Y b)}
    (hS : IsClopen S) :
    IsClopen (Set.ofPred fun F : Fam.ofFn U hC X ⟶ Fam.ofFn U hC Y => ∀ f : X b ⟶ Y b,
      F.1 b = Sum.inr ⟨b, f⟩ → f ∈ S) := by
  let ι : (X b ⟶ Y b) → Fam.Component (Fam.ofFn U hC X) (Fam.ofFn U hC Y) b :=
    fun f => Sum.inr ⟨b, f⟩
  have hV : IsClopen (ι '' Sᶜ) := by
    have ho : IsOpenEmbedding ι := IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk
    have hc : IsClosedEmbedding ι := IsClosedEmbedding.inr.comp IsClosedEmbedding.sigmaMk
    exact ⟨hc.isClosedMap _ hS.compl.1, ho.isOpenMap _ hS.compl.2⟩
  have e : (Set.ofPred fun F : Fam.ofFn U hC X ⟶ Fam.ofFn U hC Y => ∀ f : X b ⟶ Y b,
      F.1 b = Sum.inr ⟨b, f⟩ → f ∈ S) =
      (fun F : Fam.ofFn U hC X ⟶ Fam.ofFn U hC Y => F.1 b) ⁻¹' (ι '' Sᶜ)ᶜ := by
    refine Set.ext fun F => ⟨fun h => ?_, fun h f hf => ?_⟩
    · rintro ⟨f, hf, hF⟩
      exact hf (h f hF.symm)
    · by_contra hfS
      exact h ⟨f, hfS, hf.symm⟩
  rw [e]
  exact hV.compl.preimage ((continuous_apply b).comp continuous_subtype_val)

/-- The components of a continuous family over the identity. -/
theorem exists_components {k : ℕ} {X Y : Fin k → C} {L : SimplexCategoryᵒᵖ}
    (w : (sHom (Fam.ofFn U hC X) (Fam.ofFn U hC Y)).obj L)
    (hw : ∀ t i, Fam.Hom.index (Fam.simplexMap w t) i = some i) :
    ∃ φ : ∀ i, C(stdSimplex ℝ (Fin (L.unop.len + 1)), X i ⟶ Y i),
      ∀ t i, (Fam.simplexMap w t).1 i = Sum.inr ⟨i, φ i t⟩ := by
  have h : ∀ (i : Fin k) t, ∃ f : X i ⟶ Y i, (Fam.simplexMap w t).1 i = Sum.inr ⟨i, f⟩ :=
    fun i t => Fam.Hom.exists_of_index_eq_some _ (hw t i)
  choose φ hφ using h
  refine ⟨fun i => ⟨φ i, ?_⟩, fun t i => hφ i t⟩
  have he : IsEmbedding fun f : X i ⟶ Y i =>
      (Sum.inr ⟨i, f⟩ : Fam.Component (Fam.ofFn U hC X) (Fam.ofFn U hC Y) i) :=
    IsEmbedding.inr.comp IsEmbedding.sigmaMk
  refine he.continuous_iff.2 ?_
  exact ((continuous_apply i).comp
    (continuous_subtype_val.comp (Fam.simplexMap w).continuous)).congr (hφ i)

/-- A simplex of morphisms of splittings given by a continuous family. -/
theorem exists_simplexMap_eq {s s' : Splitting.Model (U := U) hC τ} {L : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (L.unop.len + 1)), s ⟶ s')) :
    ∃ f : (sHom s s').obj L, Objects.simplexMap f = F :=
  ⟨(TopCat.toSSetObjEquiv (TopCat.of (s ⟶ s')) L).symm F,
    (TopCat.toSSetObjEquiv (TopCat.of (s ⟶ s')) L).apply_symm_apply F⟩

variable (P : (OperadicNerve U hC) _⦋0⦌ → Prop)
  (a : (SimplicialNerve (Splitting.Model (U := U) hC τ)) _⦋0⦌)

/-- The morphism of a vertex of a mapping object. -/
abbrev morphism {s s' : Splitting.Model (U := U) hC τ} (g : (sHom s s').obj (op ⦋0⦌)) :
    (s : Splitting U τ) ⟶ s' :=
  Objects.simplexMap g default

include hsel in
/-- Morphisms into the parts lift. -/
theorem liftsInto_parts : LiftsInto (partsFunctor hC τ hsel) P a := by
  rintro ⟨k, Z⟩ f ⟨hk, hf⟩ -
  obtain rfl : k = n := hk
  let A : Splitting U τ := (point a : Splitting.Model (U := U) hC τ)
  have hc : ∀ j, ∃ g : Z j ⟶ A.part j, f.1 j = Sum.inr ⟨j, g⟩ :=
    fun j => Fam.Hom.exists_of_index_eq_some f (hf j)
  choose g hg using hc
  choose S inc hS using fun b : Fin m =>
    hsel.exists_isDisjointUnion {j : Fin k // τ j = b} fun j => Z j.1
  have hmap : ∀ b, ∃ h : S b ⟶ A.tgt b, ∀ j, inc b j ≫ h = g j.1 ≫ A.inc b j := fun b =>
    (hS b).2.2.2.2 _ (fun j => g j.1 ≫ A.inc b j) (fun _ => hsel.injective_map _)
      fun i j hij => by
        simp only [range_map_comp']
        exact ((A.isUnion b).2.1 hij).mono (Set.image_subset_range _ _)
          (Set.image_subset_range _ _)
  choose h hh using hmap
  refine ⟨(⟨Z, S, inc, hS⟩ : Splitting U τ), (⟨(g, h), fun b j => hh b j⟩ :
    (⟨Z, S, inc, hS⟩ : Splitting U τ) ⟶ A), ?_⟩
  exact congrArg ComposableArrows.mk₁ ((underlying_memberwiseFunctor_map _ _ _ _).trans
    (Subtype.ext (funext fun j => (hg j).symm)))

include hsel in
/-- Continuous families between parts lift. -/
theorem liftsBetween_parts : LiftsBetween (partsFunctor hC τ hsel) a := by
  rintro X Y - - L w ⟨_, hw⟩ -
  let X' : Splitting U τ := X
  let Y' : Splitting U τ := Y
  obtain ⟨φ, hφ⟩ := exists_components (X := X'.part) (Y := Y'.part) w
    fun t i => (hw t i).trans (congrArg some (Fin.ext rfl))
  have hp : ∀ t b, ∃ h : X'.tgt b ⟶ Y'.tgt b, ∀ j, X'.inc b j ≫ h = φ j.1 t ≫ Y'.inc b j :=
    fun t b => (X'.isUnion b).2.2.2.2 _ (fun j => φ j.1 t ≫ Y'.inc b j)
      (fun _ => hsel.injective_map _) fun i j hij => by
        simp only [range_map_comp']
        exact ((Y'.isUnion b).2.1 hij).mono (Set.image_subset_range _ _)
          (Set.image_subset_range _ _)
  choose ψ hψ using hp
  have hψc : ∀ b, Continuous fun t => ψ t b := fun b => by
    refine ((X'.isUnion b).2.2.2.1 (Y'.tgt b)).continuous_iff.2 (continuous_pi fun j => ?_)
    exact ((hC _ _ _).comp ((φ j.1).continuous.prodMk continuous_const)).congr
      fun t => (hψ t b j).symm
  obtain ⟨f, hf⟩ := exists_simplexMap_eq (s := X) (s' := Y)
    ⟨fun t => (⟨(fun j => φ j t, fun b => ψ t b), fun b j => hψ t b j⟩ : X' ⟶ Y'),
      ((continuous_pi fun j => (φ j).continuous).prodMk (continuous_pi hψc)).subtype_mk _⟩
  refine ⟨f, Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
  rw [simplexMap_memberwiseFunctor, hf]
  exact Subtype.ext (funext fun j => (hφ t j).symm)

include hsel in
/-- Morphisms into the targets lift. -/
theorem liftsInto_targets : LiftsInto (targetsFunctor hC τ hsel) P a := by
  rintro ⟨k, Z⟩ f ⟨hk, hf⟩ -
  obtain rfl : k = m := hk
  let A : Splitting U τ := (point a : Splitting.Model (U := U) hC τ)
  have hc : ∀ b, ∃ g : Z b ⟶ A.tgt b, f.1 b = Sum.inr ⟨b, g⟩ :=
    fun b => Fam.Hom.exists_of_index_eq_some f (hf b)
  choose g hg using hc
  choose M' inc' hM' hrange using fun b => hsel.exists_decomposition (A.isUnion b) (g b)
  let part : Fin n → C := fun j => M' (τ j) ⟨j, rfl⟩
  have key : ∀ b (N : {j : Fin n // τ j = b} → C), N = M' b →
      ∃ inc : ∀ j, N j ⟶ Z b, IsDisjointUnion U N (Z b) inc ∧
        ∀ j, Set.range (U.map (inc j ≫ g b)) ⊆ Set.range (U.map (A.inc b j)) := by
    rintro b _ rfl
    exact ⟨inc' b, hM' b, hrange b⟩
  have hN : ∀ b, (fun j : {j : Fin n // τ j = b} => part j.1) = M' b := fun b => funext fun j => by
    obtain ⟨j, rfl⟩ := j
    rfl
  choose inc hinc hsub using fun b => key b _ (hN b)
  have hfac : ∀ b j, ∃ q : part j.1 ⟶ A.part j.1, q ≫ A.inc b j = inc b j ≫ g b :=
    fun b j => hsel.exists_comp_eq (A.isUnion b) j (inc b j ≫ g b) (hsub b j)
  choose q hq using hfac
  have hq' : ∀ b j, inc b j ≫ g b = q (τ j.1) ⟨j.1, rfl⟩ ≫ A.inc b j := by
    rintro b ⟨j, rfl⟩
    exact (hq _ _).symm
  refine ⟨(⟨part, Z, inc, hinc⟩ : Splitting U τ), (⟨(fun j => q (τ j) ⟨j, rfl⟩, g), hq'⟩ :
    (⟨part, Z, inc, hinc⟩ : Splitting U τ) ⟶ A), ?_⟩
  exact congrArg ComposableArrows.mk₁ ((underlying_memberwiseFunctor_map _ _ _ _).trans
    (Subtype.ext (funext fun b => (hg b).symm)))

include hsel in
/-- Continuous families between targets lift when they are connected to morphisms to the
vertex. -/
theorem liftsBetween_targets : LiftsBetween (targetsFunctor hC τ hsel) a := by
  rintro X Y g h L w ⟨_, hw⟩ hW
  let X' : Splitting U τ := X
  let Y' : Splitting U τ := Y
  let A : Splitting U τ := (point a : Splitting.Model (U := U) hC τ)
  obtain ⟨φ, hφ⟩ := exists_components (X := X'.tgt) (Y := Y'.tgt) w
    fun t i => (hw t i).trans (congrArg some (Fin.ext rfl))
  have hin : ∀ t b j, Set.range (U.map (X'.inc b j ≫ φ b t ≫ (morphism h).1.2 b)) ⊆
      Set.range (U.map (A.inc b j)) := fun t b j => by
    have hcl : IsClopen ((fun f : X'.tgt b ⟶ A.tgt b => X'.inc b j ≫ f) ⁻¹'
        {f | Set.range (U.map f) ⊆ Set.range (U.map (A.inc b j))}) :=
      (hsel.isClopen_range_subset (A.isUnion b) j _).preimage
        ((hC _ _ _).comp (continuous_const.prodMk continuous_id))
    have hg₀ : Set.range (U.map (X'.inc b j ≫ (morphism g).1.2 b)) ⊆
        Set.range (U.map (A.inc b j)) := by
      rw [(morphism g).2 b j, range_map_comp']
      exact Set.image_subset_range _ _
    refine hW t _ (isClopen_component_subset b hcl) ?_ (φ b t ≫ (morphism h).1.2 b) ?_
    · intro f hf
      rw [simplexMap_memberwiseFunctor] at hf
      obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hf)).2
      exact hg₀
    · refine (Fam.comp_apply (X := Fam.ofFn U hC X'.tgt) (Y := Fam.ofFn U hC Y'.tgt)
        (Z := Fam.ofFn U hC A.tgt) _ _ b).trans ?_
      exact (congrArg (fun c => Fam.compComponent c _) (hφ t b)).trans
        (Fam.compComponent_inr_of_eq_inr _ rfl)
  have hsub : ∀ t b j, Set.range (U.map (X'.inc b j ≫ φ b t)) ⊆
      Set.range (U.map (Y'.inc b j)) := fun t b j => by
    rintro z ⟨x, rfl⟩
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 ((Y'.isUnion b).2.2.1.symm ▸
      Set.mem_univ (U.map (X'.inc b j ≫ φ b t) x))
    by_cases hij : i = j
    · subst hij
      exact ⟨y, hy⟩
    refine absurd (hin t b j ⟨x, rfl⟩) (Set.disjoint_left.1 ((A.isUnion b).2.1 hij)
      ⟨U.map ((morphism h).1.1 i.1) y, ?_⟩)
    rw [← U.map_comp_apply, ← (morphism h).2 b i, U.map_comp_apply, hy, ← U.map_comp_apply,
      Category.assoc]
  choose q hq using fun t b j =>
    hsel.exists_comp_eq (Y'.isUnion b) j (X'.inc b j ≫ φ b t) (hsub t b j)
  have hq' : ∀ t b j, X'.inc b j ≫ φ b t = q t (τ j.1) ⟨j.1, rfl⟩ ≫ Y'.inc b j := by
    rintro t b ⟨j, rfl⟩
    exact (hq t _ _).symm
  have hqc : ∀ j, Continuous fun t => q t (τ j) ⟨j, rfl⟩ := fun j => by
    refine (hsel.isEmbedding_comp (Y'.isUnion (τ j)) ⟨j, rfl⟩ (X'.part j)).continuous_iff.2 ?_
    exact ((hC _ _ _).comp (continuous_const.prodMk (φ (τ j)).continuous)).congr
      fun t => (hq t (τ j) ⟨j, rfl⟩).symm
  obtain ⟨f, hf⟩ := exists_simplexMap_eq (s := X) (s' := Y)
    ⟨fun t => (⟨(fun j => q t (τ j) ⟨j, rfl⟩, fun b => φ b t), hq' t⟩ : X' ⟶ Y'),
      ((continuous_pi hqc).prodMk (continuous_pi fun b => (φ b).continuous)).subtype_mk _⟩
  refine ⟨f, Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
  rw [simplexMap_memberwiseFunctor, hf]
  exact Subtype.ext (funext fun b => (hφ t b).symm)

/-- **Over the parts the map of slices is a trivial fibration.** -/
theorem trivialFibrations_sliceLift_parts :
    trivialFibrations (sliceLift (partsFunctor hC τ hsel)
      (range_memberwiseFunctor_le _ _ _) P a) :=
  trivialFibrations_sliceLift
    (fun _ _ L => memberwiseFunctor_map_injective _ _ _ Splitting.parts_map_injective _ _ L)
    (liftsInto_parts hsel P a) (liftsBetween_parts hsel a)

/-- **Over the targets the map of slices is a trivial fibration.** -/
theorem trivialFibrations_sliceLift_targets :
    trivialFibrations (sliceLift (targetsFunctor hC τ hsel)
      (range_memberwiseFunctor_le _ _ _) P a) :=
  trivialFibrations_sliceLift
    (fun _ _ L => memberwiseFunctor_map_injective _ _ _
      (Splitting.targets_map_injective hsel) _ _ L)
    (liftsInto_targets hsel P a) (liftsBetween_targets hsel a)

end FieldTheoryResults.DefectTriple

end
