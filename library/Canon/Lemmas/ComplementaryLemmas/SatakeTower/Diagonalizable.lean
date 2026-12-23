import Canon.Lemmas.ComplementaryLemmas.SatakeTower.ComoduleTensor
import Canon.Lemmas.ComplementaryLemmas.SatakeTower.WeightFunctor
import Canon.Lemmas.ComplementaryLemmas.SatakeTower.Weights

/-!
# Representations of a diagonalizable group: the fibre functor is exact

Let `H` be a commutative Hopf algebra with a basis `b` of group-like elements, for example the
coordinate ring of a split torus, and `W` a group that acts trivially on `H`. A comodule over `H` in
representations of `W` is the direct sum of its weight parts. Therefore the functor from comodules
on finitely generated projective modules to representations of `W` preserves limits and colimits.

* `ComplementaryLemmas.SatakeTower.fibreFunctor`: the functor to representations of `W`.
* `ComplementaryLemmas.SatakeTower.fibreFunctor_preservesLimits`,
  `ComplementaryLemmas.SatakeTower.fibreFunctor_preservesColimits`: it preserves limits and colimits.
-/

open CategoryTheory HopfAlgebra Limits TensorProduct

noncomputable section

namespace ComplementaryLemmas.SatakeTower

variable {Λ : Type} [CommRing Λ] {H : Type} [CommRing H] [HopfAlgebra Λ H] {W : Type} [Group W]
  {ι : Type*} {b : Module.Basis ι Λ H} (hb : ∀ i, IsGroupLikeElem Λ (b i))

/-- The comodules over `H` in representations of a group `W` that acts trivially on `H`. -/
abbrev Comod (Λ H W : Type) [CommRing Λ] [CommRing H] [HopfAlgebra Λ H] [Group W] : Type 1 :=
  EquivariantComodule (1 : W →* (H ≃ₐ[Λ] H))

/-- A sum of maps of representations at an element. -/
theorem rep_sum_apply {V V' : Rep.{0} Λ W} (S : Finset ι) (f : ι → (V ⟶ V')) (v : V) :
    (∑ i ∈ S, f i).hom v = ∑ i ∈ S, (f i).hom v := by
  rw [Rep.sum_hom]
  exact map_sum (AddMonoidHom.mk' (fun t : V.ρ.IntertwiningMap V'.ρ => t v) fun _ _ => rfl) _ _

section Weights

variable (M : Comod Λ H W)

/-- The coaction commutes with the action of `W`. -/
theorem coact_ρ (w : W) (v : M.V) :
    M.comodule.coact (M.V.ρ w v) = (M.V.ρ w).rTensor H (M.comodule.coact v) :=
  LinearMap.congr_fun (M.equivariant w) v

variable (b) in
/-- The projection to the part of weight `i` as a map of representations of `W`. -/
def weightHom (i : ι) : M.V ⟶ M.V :=
  ConcreteCategory.ofHom (C := Rep.{0} Λ W) ⟨weightPart b M.comodule i, fun w =>
    LinearMap.ext fun v => weightPart_comp (LinearMap.ext fun v => coact_ρ M w v) i v⟩

/-- Maps of comodules commute with the projections to the weight parts. -/
theorem weightHom_comp {M N : Comod Λ H W} (f : M ⟶ N) (i : ι) :
    f.1 ≫ weightHom b N i = weightHom b M i ≫ f.1 := by
  ext v
  exact weightPart_comp f.2 i v

/-- The representation `V` of `W` on which the group of `H` acts by the character `b i`. -/
def character (i : ι) (V : Rep.{0} Λ W) : Comod Λ H W where
  V := V
  comodule :=
    { coact := (TensorProduct.mk Λ V H).flip (b i)
      coassoc := LinearMap.ext fun v => by simp [(hb i).comul_eq_tmul_self]
      coact_counit := LinearMap.ext fun v => by simp [(hb i).counit_eq_one] }
  equivariant w := LinearMap.ext fun v => by simp

/-- The part of weight `i` of a map of representations from `V` to a comodule. -/
def characterTo (i : ι) {V : Rep.{0} Λ W} (f : V ⟶ M.V) : character hb i V ⟶ M :=
  ⟨f ≫ weightHom b M i, LinearMap.ext fun v => coact_weightPart hb M.comodule i (f.hom v)⟩

/-- The part of weight `i` of a map of representations from a comodule to `V`. -/
def toCharacter (i : ι) {V : Rep.{0} Λ W} (f : M.V ⟶ V) : M ⟶ character hb i V :=
  ⟨weightHom b M i ≫ f, LinearMap.ext fun v => by
    have h : (f.hom.toLinearMap ∘ₗ weightPart b M.comodule i).rTensor H (M.comodule.coact v) =
        f.hom (weightPart b M.comodule i v) ⊗ₜ b i := by
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, rTensor_weightPart hb]
      rfl
    exact h.symm⟩

include hb in
/-- A comodule on a finitely generated module is the sum of finitely many weight parts. -/
theorem exists_finset_weightHom [Module.Finite Λ M.V] : ∃ S : Finset ι,
    (∀ i ∉ S, weightHom b M i = 0) ∧ ∑ i ∈ S, weightHom b M i = 𝟙 M.V := by
  obtain ⟨S, hS, hS'⟩ := exists_finset_weightPart hb M.comodule
  refine ⟨S, fun i hi => ?_, ?_⟩
  · ext v
    exact hS i hi v
  · ext v
    exact (rep_sum_apply S _ v).trans (hS' v)

end Weights

section Exact

variable [TopologicalSpace Λ] [TopologicalSpace W]

/-- The functor from comodules on finitely generated projective modules to the underlying
representations of `W`. -/
def fibreFunctor (Λ H W : Type) [CommRing Λ] [CommRing H] [HopfAlgebra Λ H] [Group W]
    [TopologicalSpace Λ] [TopologicalSpace W] :
    ContinuousComodule Λ W (1 : W →* (H ≃ₐ[Λ] H)) ⥤ (Rep.continuousObjects Λ W).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ EquivariantComodule.forget 1) fun A => A.property

instance fibreFunctor_faithful : (fibreFunctor Λ H W).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Subtype.ext (congrArg (fun f => f.hom) h))

instance fibreFunctor_reflectsIsomorphisms : (fibreFunctor Λ H W).ReflectsIsomorphisms where
  reflects f _ := by
    have : IsIso f.hom.1 :=
      inferInstanceAs (IsIso ((Rep.continuousObjects Λ W).ι.map ((fibreFunctor Λ H W).map f)))
    exact (ObjectProperty.isoMk _ (comodIsoMk (asIso f.hom.1) f.hom.2)).isIso_hom

variable (b) in
/-- The projection to the part of weight `i` as an endomorphism of the fibre functor. -/
def weightTrans (i : ι) : fibreFunctor Λ H W ⟶ fibreFunctor Λ H W where
  app A := ObjectProperty.homMk (weightHom b A.obj i)
  naturality _ _ f := ObjectProperty.hom_ext _ (weightHom_comp f.hom i)

include hb

/-- The fibre of a comodule on a finitely generated module is the sum of finitely many weight
parts. -/
theorem exists_finset_weightTrans (A : ContinuousComodule Λ W (1 : W →* (H ≃ₐ[Λ] H))) :
    ∃ S : Finset ι, (∀ i ∉ S, (weightTrans b i).app A = 0) ∧
      ∑ i ∈ S, (weightTrans b i).app A = 𝟙 ((fibreFunctor Λ H W).obj A) := by
  have : Module.Finite Λ A.obj.V := A.property.1
  obtain ⟨S, hS, hS'⟩ := exists_finset_weightHom hb A.obj
  exact ⟨S, fun i hi => ObjectProperty.hom_ext _ (hS i hi),
    ObjectProperty.hom_ext _ (((Rep.continuousObjects Λ W).ι.map_sum _ _).trans hS')⟩

/-- The functor from comodules to representations of `W` preserves limits: a map of representations
from `V` to a comodule is the sum of maps of comodules from `V` with a character. -/
theorem fibreFunctor_preservesLimits : PreservesLimitsOfSize.{0, 0} (fibreFunctor Λ H W) where
  preservesLimitsOfShape := ⟨fun {K} =>
    preservesLimit_of_weights (weightTrans b) (exists_finset_weightTrans hb) K fun V i => by
      refine ⟨⟨character hb i V.obj, V.property⟩, 𝟙 V, ?_, fun X f => ?_, fun X t t' e => ?_⟩
      · refine (Category.id_comp _).trans (ObjectProperty.hom_ext _ ?_)
        ext v
        exact weightPart_of_coact_eq (P := (character hb i V.obj).comodule) rfl
      · exact ⟨ObjectProperty.homMk (characterTo hb X.obj i f.hom), Category.id_comp _⟩
      · exact (fibreFunctor Λ H W).map_injective
          ((Category.id_comp _).symm.trans (e.trans (Category.id_comp _)))⟩

/-- The functor from comodules to representations of `W` preserves colimits: a map of
representations from a comodule to `V` is the sum of maps of comodules to `V` with a character. -/
theorem fibreFunctor_preservesColimits : PreservesColimitsOfSize.{0, 0} (fibreFunctor Λ H W) where
  preservesColimitsOfShape := ⟨fun {K} =>
    preservesColimit_of_weights (weightTrans b) (exists_finset_weightTrans hb) K fun V i => by
      refine ⟨⟨character hb i V.obj, V.property⟩, 𝟙 V, ?_, fun X f => ?_, fun X t t' e => ?_⟩
      · refine (Category.comp_id _).trans (ObjectProperty.hom_ext _ ?_)
        ext v
        exact weightPart_of_coact_eq (P := (character hb i V.obj).comodule) rfl
      · exact ⟨ObjectProperty.homMk (toCharacter hb X.obj i f.hom), Category.comp_id _⟩
      · exact (fibreFunctor Λ H W).map_injective
          ((Category.comp_id _).symm.trans (e.trans (Category.comp_id _)))⟩

end Exact

end ComplementaryLemmas.SatakeTower
