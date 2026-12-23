import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.InfinityCat.Good
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits

/-!
# Goodness of the straightened symmetric monoidal quasicategory

For a good symmetric monoidal infinity-category `q` and a symmetric monoidal quasicategory whose
values are equivalent to the fibres of `q`, compatibly with the associated functors, the latter
is good: colimits transfer along the equivalence, and a colimit of pairs is one in each variable,
pulled back along the diagonal of the sifted index.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.6.

## Main results

* `InfinityCat.isColimitCylinder_comp_iff_of_isCategoricalEquivalence`
* `InfinityCat.exists_isColimitCylinder_of_comparison`
* `InfinityCat.preservesColimitOf_tensor_of_comparison`
* `InfinityCat.IsGood.isGood_of_comparison`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- A categorical equivalence preserves and reflects colimit cylinders. -/
theorem isColimitCylinder_comp_iff_of_isCategoricalEquivalence {K X Y : SSet.{u}}
    [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f)
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = SSet.const z) :
    IsColimitCylinder (k ≫ f) (f.app _ z) ↔ IsColimitCylinder k z := by
  let H := Homotopy.ofCylinder k rfl hk
  exact (isColimitCylinder_comp_iff H f).trans
    ((isColimitCocone_map_iff hf _).trans (isColimitCylinder_iff H).symm)

/-- A constant map has its value at every vertex. -/
theorem app_vertex_const {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  exact Y.map_id_apply _ y

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The shape of a sifted diagram in the lower universe is one of those of a good symmetric
monoidal infinity-category. -/
theorem IsGood.compatible_uliftFunctor (hq : IsGood q) {K : SSet.{u}} (hK : SSet.IsSifted_o K) :
    IsCompatibleWithColimitsOfShape (SSet.uliftFunctor.{u + 1}.obj K) (𝟙 _) q :=
  hq.compatible _ (fun m => inferInstanceAs (Small.{u} (ULift.{u + 1} (K.obj m))))
    (isSifted_uliftFunctor_obj hK)

/-- The tensor product of two variables sends a pair of colimit cylinders on a sifted index to a
colimit cylinder. -/
theorem isColimitCylinder_lift_tensor (hsm : IsSymmetricMonoidal q) {K : SSet.{u + 1}}
    (hK : SSet.IsSifted_o K) (hcomp : IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    {F : Fin 2 → ((fibre q (NFin.pt 2) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 1))}
    (hF : ∀ i, IsAssociatedFunctor q (NFin.rho 2 i) (F i))
    {T : (fibre q (NFin.pt 2) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 1)}
    (hT : IsAssociatedFunctor q (NFin.fold 2) T)
    {G : (∏ᶜ fun _ : Fin 2 => (fibre q (NFin.pt 1) : SSet.{u + 1})) ⟶ fibre q (NFin.pt 2)}
    (hG : AreNaturallyEquivalent (G ≫ Pi.lift F) (𝟙 _))
    {k₀ k₁ : K ⊗ Δ[1] ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})}
    {z₀ z₁ : (fibre q (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌}
    (h₀ : IsColimitCylinder k₀ z₀) (h₁ : IsColimitCylinder k₁ z₁) :
    IsColimitCylinder (lift k₀ k₁ ≫ Pi.lift ![fst _ _, snd _ _] ≫ G ≫ T)
      ((Pi.lift ![fst _ _, snd _ _] ≫ G ≫ T).app _ (z₀, z₁)) := by
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u + 1}) := quasicategory_fibre q _
  let P : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1) ⟶
      fibre q (NFin.pt 2) := Pi.lift ![fst _ _, snd _ _] ≫ G
  have hP : ∀ (L : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
      (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)) (i : Fin 2),
      AreNaturallyEquivalent ((L ≫ P) ≫ F i) (L ≫ ![fst _ _, snd _ _] i) := fun L i => by
    have := (hG.comp_right (Pi.π _ i)).comp_left (L ≫ Pi.lift ![fst _ _, snd _ _])
    simpa [P] using this
  have slot : ∀ (i : Fin 2) (y : (fibre q (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌)
      (L : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
        (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)),
      L ≫ ![fst _ _, snd _ _] i = 𝟙 _ →
      (∀ j, j ≠ i → L ≫ ![fst _ _, snd _ _] j = SSet.const y) →
      ∀ {k : K ⊗ Δ[1] ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})} {z},
        IsColimitCylinder k z →
          IsColimitCylinder (k ≫ L ≫ P ≫ T) ((L ≫ P ≫ T).app _ z) := by
    intro i y L hi hj k z hk
    refine isColimitCocone_iff_isColimitCylinder.1
      (hcomp.2 2 (NFin.pt 2) (NFin.pt 1) (fun _ => NFin.pt 1)
        (NFin.rho 2) (NFin.fold 2) (fun _ => ⟨rfl, isCoCartesianEdge_id _⟩) rfl i (fun _ => y)
        (L ≫ P ≫ T) ⟨F, T, L ≫ P, hF, hT, (Category.assoc _ _ _).symm, ?_, fun j => ?_⟩
        k z (isColimitCocone_iff_isColimitCylinder.2 hk))
    · simpa [hi] using hP L i
    · simpa [hj j.1 j.2] using hP L j.1
  obtain ⟨H₀, e₀, -⟩ := h₀.exists_homotopy
  obtain ⟨H₁, e₁, -⟩ := h₁.exists_homotopy
  refine hK.isColimitCylinder_lift _ (e₀ ▸ H₀.h₁) (e₁ ▸ H₁.h₁) ?_ fun a => ?_
  · have h := slot 0 z₁ (lift (𝟙 _) (SSet.const z₁)) (lift_fst _ _) (fun j hj => by
      obtain rfl : j = 1 := by omega
      exact lift_snd _ _) h₀
    have hz : (lift (𝟙 _) (SSet.const z₁) : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
        (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)).app _ z₀ = (z₀, z₁) :=
      Prod.ext rfl (app_vertex_const z₁ z₀)
    rw [← hz]
    exact h
  · have h := slot 1 ((ι₀ ≫ k₀).app _ a) (lift (SSet.const ((ι₀ ≫ k₀).app _ a)) (𝟙 _))
      (lift_snd _ _) (fun j hj => by
        obtain rfl : j = 0 := by omega
        exact lift_fst _ _) h₁
    have hz : (lift (SSet.const ((ι₀ ≫ k₀).app _ a)) (𝟙 _) :
        (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶
        (fibre q (NFin.pt 1) : SSet.{u + 1}) ⊗ fibre q (NFin.pt 1)).app _ z₁ =
          ((ι₀ ≫ k₀).app _ a, z₁) :=
      Prod.ext (by exact app_vertex_const ((ι₀ ≫ k₀).app _ a) z₁) rfl
    rw [← hz]
    exact h

variable (hsm : IsSymmetricMonoidal q) (S : Canon.SymmetricMonoidalQuasicategory.{u + 1})
  (ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre q (NFin.pt m) : SSet.{u + 1}))
  (hε : ∀ m, IsCategoricalEquivalence_o (ε m))
  (hnat : ∀ {m k} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (F : (fibre q (NFin.pt m) : SSet.{u + 1}) ⟶ fibre q (NFin.pt k)),
    IsAssociatedFunctor q (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
      AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F))

include hsm hε in
/-- Diagrams of a shape with which the infinity-category is compatible have colimits in the
straightened quasicategory. -/
theorem exists_isColimitCylinder_of_comparison {K : SSet.{u + 1}}
    (hcomp : IsCompatibleWithColimitsOfShape K (𝟙 _) q) (d : K ⟶ S.underlying) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z := by
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u + 1}) := quasicategory_fibre q _
  have := S.isQuasicategory
  obtain ⟨k', z', e₀, hk'⟩ := hcomp.1 (NFin.pt 1) rfl (d ≫ ε 1)
  obtain ⟨k, z, hk₀, hk₁, L, e, hL, he, hLe⟩ := exists_cylinder_of_homotopy
    (hε 1).hasHomotopyLifts d hk'.1
    (Homotopy.ofCylinder (Homotopy.constant (d ≫ ε 1)).h (Homotopy.constant _).h₀
      ((Homotopy.constant _).h₁.trans e₀.symm))
    fun x => isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (d ≫ ε 1)).track x) rfl
      (Homotopy.isInvertible_constant (d ≫ ε 1) x)
  exact ⟨k, z, hk₀, (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) hk₁).1
    ((IsColimitCylinder.iff_of_homotopy L hL e he hLe).2
      (isColimitCocone_iff_isColimitCylinder.1 hk'))⟩

include hsm hε hnat in
/-- Over a sifted shape with which the infinity-category is compatible, the tensor product of the
straightened quasicategory keeps colimits. -/
theorem preservesColimitOf_tensor_of_comparison {K : SSet.{u + 1}} (hK : SSet.IsSifted_o K)
    (hcomp : IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (d : K ⟶ S.diagram.obj (Canon.SegalGamma.mk 2)) : PreservesColimitOf S.tensor d := by
  intro kk z hk hη
  have := S.isQuasicategory
  have hc := hsm.isCoCartesianFibration
  have := hc.1
  have : ∀ m, Quasicategory (fibre q (NFin.pt m) : SSet.{u + 1}) := fun m => quasicategory_fibre q _
  obtain ⟨F, hF, hE⟩ := hsm.segal 2
  obtain ⟨T, hT⟩ := hc.exists_isAssociatedFunctor (NFin.fold 2)
  obtain ⟨-, hQ, G, hG₀, hG⟩ := hE
  obtain ⟨H, eH, -⟩ := hη.exists_homotopy
  rw [← eH] at hη ⊢
  -- each coordinate of the cylinder is a colimit in the fibre
  have comp : ∀ i, IsColimitCylinder (((H.h ≫ ε 2) ≫ F i))
      ((ε 2 ≫ F i).app _ _) := fun i => by
    have h := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
      (by rw [← Category.assoc, H.h₁, SSet.const_comp])).2
        ((S.isColimitCylinder_iff_proj H.h₁).1 hη i)
    rw [Category.assoc] at h ⊢
    obtain ⟨K', hK'⟩ := areNaturallyEquivalent_iff.1 (hnat (Canon.SegalGamma.proj 2 i) (F i) (hF i))
    exact (IsColimitCylinder.comp_iff_of_equivalent H.h₁
      (.of_homotopy K' hK')).1 h
  have key := isColimitCylinder_lift_tensor hsm hK hcomp hF hT hG (comp 0) (comp 1)
  obtain ⟨K₁, hK₁⟩ := areNaturallyEquivalent_iff.1 (hnat ⟨fun _ => some 0⟩ T hT)
  obtain ⟨K₂, hK₂⟩ := areNaturallyEquivalent_iff.1 hG₀
  have e : AreEquivalentMaps (S.tensor ≫ ε 1) (ε 2 ≫ Pi.lift F ≫ G ≫ T) :=
    (AreEquivalentMaps.of_homotopy K₁ hK₁).trans (by
      simpa using ((AreEquivalentMaps.of_homotopy K₂ hK₂).postcomp T).precomp (ε 2))
  refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
    (by rw [← Category.assoc, H.h₁, SSet.const_comp])).1 ?_
  rw [Category.assoc]
  refine (IsColimitCylinder.comp_iff_of_equivalent H.h₁ e).2 ?_
  have eP : ε 2 ≫ Pi.lift F ≫ G ≫ T =
      lift (ε 2 ≫ F 0) (ε 2 ≫ F 1) ≫ Pi.lift ![fst _ _, snd _ _] ≫ G ≫ T := by
    simp only [← Category.assoc]
    congr 2
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp
  rw [eP, ← Category.assoc, comp_lift, ← Category.assoc H.h, ← Category.assoc H.h]
  exact key


variable (hq : IsGood q)

include hq hε hnat in
/-- A symmetric monoidal quasicategory with values equivalent to the fibres of a good symmetric
monoidal infinity-category, compatibly with associated functors, is good. -/
theorem IsGood.isGood_of_comparison : S.IsGood := by
  refine ⟨fun K hK d => ?_, fun K hK d η hη => ?_⟩
  · obtain ⟨k, z, rfl, hk⟩ := exists_isColimitCylinder_of_comparison hq.isSymmetricMonoidal S ε hε
      (hq.compatible_uliftFunctor hK) d
    obtain ⟨H, -, hH⟩ := hk.exists_homotopy
    exact ⟨_, hH⟩
  · obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
    rw [← hH] at hη ⊢
    rw [← isColimitCylinder_comp_iff H S.tensor]
    rw [← isColimitCylinder_iff H] at hη
    exact preservesColimitOf_tensor_of_comparison hq.isSymmetricMonoidal S ε hε hnat
      hK.uliftFunctor_obj (hq.compatible_uliftFunctor hK) d H.h η.apex H.h₀ hη

end InfinityCat
