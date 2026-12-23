import Canon.Lemmas.ClassicalLanglands.Mukai.LinearPullback
import Canon.Lemmas.FurtherTheory.LinearFunctors.Tensors
import Canon.Lemmas.InfinityCat.LinearPrecomposition

/-!
# Tensoring with an object is linear

Let `f : A ⟶ B` be a monoidal functor.  Tensoring with an object of `B` on the right is a linear
functor of `B`, as tensored over itself, and so also of `B`, as tensored over `A` through `f`.  So
for derived categories of quasi-coherent sheaves a functor `D(X) ⟶ D(Y)` linear over `D(B)`,
followed by tensoring with an object of `D(Y)`, is linear over `D(B)`.

## Main results

* `InfinityCat.exists_isLinearFunctor_tensor`: tensoring with an object is linear.
* `AlgebraicGeometry.Scheme.IsFamilyLinear.comp_tensoring`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat.leftModuleOfFunctor
open FurtherTheory.ModuleAlong (fibreSource fibreSource_ι isEquivalence_fibreSource_zero
  exists_isActionFunctor areNaturallyEquivalent_action)
open FurtherTheory.UnitValue (isMonoidalFunctor_id nonempty_tensors)

namespace InfinityCat

/-- If the tensor products `V` of objects of a module `M` are given by an action `t`, and this by
the tensor product `T` of an equivalent infinity-category `D`, then `V` with an object is `T` with
it. -/
theorem areNaturallyEquivalent_const_of_action {D M : SSet.{u}} [Quasicategory D] {s : M ⟶ D}
    {g : D ⟶ M} (hg : AreNaturallyEquivalent (g ≫ s) (𝟙 D)) {i : D ⟶ D} (hi : i = 𝟙 D)
    {t : D ⊗ M ⟶ M} {V : M ⊗ M ⟶ M} {T : D ⊗ D ⟶ D} (hV : AreNaturallyEquivalent V (s ▷ M ≫ t))
    (ht : AreNaturallyEquivalent (t ≫ s) ((i ⊗ₘ s) ≫ T)) (d : D _⦋0⦌) :
    AreNaturallyEquivalent ((lift (𝟙 M) (SSet.const (g.app _ d)) ≫ V) ≫ s)
      (s ≫ lift (𝟙 D) (SSet.const d) ≫ T) := by
  subst hi
  have h₁ := (hV.comp_left (lift (𝟙 M) (SSet.const (g.app _ d)))).comp_right s
  have h₂ := ht.comp_left (lift s (SSet.const (g.app _ d)))
  have h₃ := (Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl s)
    (hg.comp_left (SSet.const d : M ⟶ D))).comp_right T
  simp only [Category.assoc, lift_whiskerRight_assoc, lift_map_assoc, comp_lift_assoc, comp_const,
    Category.comp_id, Category.id_comp, const_comp] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}

/-- Tensoring with an object `d` on the right is linear, for `B` as tensored over itself. -/
theorem exists_isLinearFunctor_tensor_id (hq : IsDeltaMonoidal 1 q)
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      deltaUnderlying 1 q} (hT : IsMonoidalProduct q T)
    (d : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌) :
    ∃ (G : leftModuleOfFunctor q (𝟙 B) ⟶ leftModuleOfFunctor q (𝟙 B))
      (hG : IsLinearFunctor q (toAlgebra q (𝟙 B)) (toAlgebra q (𝟙 B)) G),
      AreNaturallyEquivalent (hG.underlying ≫ fibreSource (Category.id_comp q) 0)
        (fibreSource (Category.id_comp q) 0 ≫ lift (𝟙 _) (SSet.const d) ≫ T) := by
  have hid := isMonoidalFunctor_id q
  have hM := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hq hq hid
  obtain ⟨E⟩ := nonempty_tensors hM
  obtain ⟨t, ht⟩ := exists_isActionFunctor hM
  obtain ⟨-, -, g, -, hg⟩ := isEquivalence_fibreSource_zero hq hq hid.1
  have hG := E.isLinearFunctor hM (g.app _ d)
  refine ⟨_, hG, ?_⟩
  let U := tensoredUnderlying q (toAlgebra q (𝟙 B))
  let V : (U : SSet.{u}) ⊗ (U : SSet.{u}) ⟶ (U : SSet.{u}) := Subcomplex.lift (U.ι ▷ _ ≫ E.value)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, reassoc_of% E.value_comp, whiskerRight_fst_assoc, fibre_ι_comp,
        comp_const]))
  have hV : V ≫ U.ι = U.ι ▷ _ ≫ E.value := Subcomplex.lift_ι _ _
  have e : hG.underlying = lift (𝟙 _) (SSet.const (g.app _ d)) ≫ V := by
    rw [← cancel_mono U.ι, Category.assoc, hV]
    rfl
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  rw [e]
  exact areNaturallyEquivalent_const_of_action hg rfl (E.areNaturallyEquivalent_value hM ht hV)
    (areNaturallyEquivalent_action hq hid ht hT) d

/-- **Tensoring with an object is linear**: if `A` acts on `B` through a monoidal functor `f`, then
tensoring with an object `d` of `B` on the right underlies a functor linear over `A`. -/
theorem exists_isLinearFunctor_tensor (hp : IsCoCartesianFibration p) (hq : IsDeltaMonoidal 1 q)
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f)
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      deltaUnderlying 1 q} (hT : IsMonoidalProduct q T)
    (d : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌) :
    ∃ (G : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f)
      (hG : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) G),
      AreNaturallyEquivalent (hG.underlying ≫ fibreSource hf.1 0)
        (fibreSource hf.1 0 ≫ lift (𝟙 _) (SSet.const d) ≫ T) := by
  obtain ⟨G₁, hG₁, h⟩ := exists_isLinearFunctor_tensor_id hq hT d
  have hid := isMonoidalFunctor_id q
  have hc := hq.isCoCartesianFibration
  let K : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q (𝟙 B) :=
    pullback.lift (toAlgebra q f ≫ f) (pullback.snd _ _)
      ((Category.comp_id _).trans pullback.condition)
  have hK : K ≫ toAlgebra q (𝟙 B) = toAlgebra q f ≫ f := pullback.lift_fst _ _ _
  have hKs : K ≫ source q (𝟙 B) = source q f := pullback.lift_snd_assoc _ _ _ _
  have hKG : (K ≫ G₁) ≫ toAlgebra q (𝟙 B) = toAlgebra q f ≫ f := by
    rw [Category.assoc, hG₁.1, hK]
  let G : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f :=
    pullback.lift (toAlgebra q f) ((K ≫ G₁) ≫ pullback.snd _ _) (by
      rw [Category.assoc _ (pullback.snd _ _), ← pullback.condition, Category.comp_id]
      exact hKG.symm)
  have hGa : G ≫ toAlgebra q f = toAlgebra q f := pullback.lift_fst _ _ _
  have hGK : G ≫ K = K ≫ G₁ := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ hKG.symm
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hGa]
    · rw [Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  have hG : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) G := by
    refine ⟨hGa, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := (hf.isCoCartesianEdge_module_iff hp hc e).1 he
    refine (hf.isCoCartesianEdge_module_iff hp hc _).2 ⟨?_, ?_⟩
    · rwa [← NatTrans.comp_app_apply, hGa]
    · rw [← hKs, ← NatTrans.comp_app_apply, reassoc_of% hGK]
      refine ((hid.isCoCartesianEdge_module_iff hc hc _).1 (hG₁.2 _
        ((hid.isCoCartesianEdge_module_iff hc hc (K.app _ e)).2 ⟨?_, ?_⟩))).2
      · rw [← NatTrans.comp_app_apply, hK]
        exact hf.2 _ h₁
      · rwa [← NatTrans.comp_app_apply, hKs]
  refine ⟨G, hG, ?_⟩
  let K₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶
      tensoredUnderlying q (toAlgebra q (𝟙 B)) :=
    fibreMap K (by rw [reassoc_of% hK, hf.1]) _
  have e₁ : K₀ ≫ fibreSource hid.1 0 = fibreSource hf.1 0 := by
    rw [← cancel_mono (fibre q _).ι, Category.assoc, fibreSource_ι, fibreSource_ι, ← hKs]
    exact Subcomplex.lift_ι_assoc _ _ _
  have e₂ : hG.underlying ≫ K₀ = K₀ ≫ hG₁.underlying := by
    rw [← cancel_mono (tensoredUnderlying q (toAlgebra q (𝟙 B))).ι]
    exact congrArg ((tensoredUnderlying p (toAlgebra q f)).ι ≫ ·) hGK
  rw [← e₁, reassoc_of% e₂]
  exact h.comp_left K₀

end InfinityCat

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {B X Y : P.FullSubcategory}

/-- Tensor products, carried along an isomorphism `j` of infinity-categories, after a functor. -/
theorem areNaturallyEquivalent_comp_tensoring {M N D D' C : SSet.{u}} [Quasicategory D']
    {j : D ≅ D'} {c : D' _⦋0⦌} {T : D' ⊗ D' ⟶ D'} {F : D' ⟶ D'}
    (hF : AreNaturallyEquivalent F (lift (𝟙 D') (SSet.const c) ≫ T)) {G : M ⟶ N} {s : N ⟶ D}
    {G' : N ⟶ N} (h : AreNaturallyEquivalent (G' ≫ s)
      (s ≫ lift (𝟙 D) (SSet.const (j.inv.app _ c)) ≫ (j.hom ⊗ₘ j.hom) ≫ T ≫ j.inv))
    {U : M ⟶ C} {Φ : C ⟶ D'} (hΦ : AreNaturallyEquivalent (G ≫ s ≫ j.hom) (U ≫ Φ)) :
    AreNaturallyEquivalent ((G ≫ G') ≫ s ≫ j.hom) (U ≫ Φ ≫ F) := by
  have e : j.hom.app _ (j.inv.app _ c) = c := by
    rw [← NatTrans.comp_app_apply, j.inv_hom_id]
    rfl
  have h₁ := (h.comp_left G).comp_right j.hom
  have h₂ := hF.symm.comp_left (G ≫ s ≫ j.hom)
  have h₃ := hΦ.comp_right F
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp, lift_map_assoc,
    comp_lift_assoc, comp_const, const_comp, e] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- **A linear functor followed by tensoring with an object is linear.** -/
theorem IsFamilyLinear.comp_tensoring (hq : IsCoCartesianFibration q)
    (hB : IsCoCartesianFibration (monoidalQCoh.proj q B))
    (hY : IsDeltaMonoidal 1 (monoidalQCoh.proj q Y)) {a : X ⟶ B} {b : Y ⟶ B}
    {Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hΦ : IsFamilyLinear q a b Φ)
    {c : (familyValue q Y : SSet.{u + 1}) _⦋0⦌}
    {F : (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q Y} (hF : IsTensoringWith q c F) :
    IsFamilyLinear q a b (Φ ≫ F) := by
  obtain ⟨Fa, Fb, ha, hb, G, hG, U, V, hU, hV, hGΦ⟩ := hΦ
  obtain ⟨T, hT, hFT⟩ := hF
  obtain ⟨j, hj⟩ := exists_deltaUnderlyingIso q Y
  obtain rfl : V = fibreSource hb.1 0 ≫ j.hom :=
    (cancel_mono (familyValue q Y).ι).1 (hV.trans (fibreSource_comp_ι hb.1 hj).symm)
  obtain ⟨G', hG', h⟩ := exists_isLinearFunctor_tensor hB hY (hb.isMonoidalFunctor hq)
    (hT.isMonoidalProduct hq hj hY) (j.inv.app _ c)
  have := hq.1
  have := quasicategory_fibre q (operatorBase.pt Y 1)
  refine ⟨Fa, Fb, ha, hb, G ≫ G', hG.comp hG', U, _, hU, hV, ?_⟩
  rw [hG.underlying_comp hG']
  exact areNaturallyEquivalent_comp_tensoring hFT h hGΦ

end AlgebraicGeometry.Scheme
