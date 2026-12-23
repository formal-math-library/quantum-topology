import Canon.ClassicalLanglands.DiscAroundTuple.BaseChange
import Canon.Lemmas.ClassicalLanglands.IdealSheafComap
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.FinitePresentation

/-!
# The ideal of the graphs of a tuple of points

For a separated `X` the graphs are closed; their ideal commutes with change of test scheme; it is
locally finitely generated over an affine test scheme when `X` is locally of finite type; and for
a proper `X` the infinitesimal neighbourhoods of the graphs over an affine test scheme are affine,
with the ideals of the smaller neighbourhoods given by powers.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Scheme (IdealSheafData)

namespace ClassicalLanglands

/-- A map of towers of schemes gives a map of the limits of their functions, which commutes with
restriction to the stages. -/
theorem limMap_whiskerRight_Γ_π {F G : ℕ ⥤ Scheme.{u}} (φ : F ⟶ G) (n : ℕ) :
    limMap (Functor.whiskerRight (NatTrans.op φ) Scheme.Γ) ≫ limit.π (F.op ⋙ Scheme.Γ) (op n) =
      limit.π (G.op ⋙ Scheme.Γ) (op n) ≫ (φ.app n).appTop :=
  limMap_π _ _

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} [Fintype ι]

/-- The graph of a point of a separated scheme is a closed immersion. -/
theorem isClosedImmersion_graph [IsSeparated X.hom] (p : S ⟶ X) :
    IsClosedImmersion (pullback.lift p.left (𝟙 S.left) (by simp) :
      S.left ⟶ pullback X.hom S.hom) := by
  have : IsClosedImmersion ((pullback.lift p.left (𝟙 S.left) (by simp) :
      S.left ⟶ pullback X.hom S.hom) ≫ pullback.snd X.hom S.hom) := by
    rw [pullback.lift_snd]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd X.hom S.hom)

/-- The inverse image of the ideal of a graph is the ideal of the pulled back graph. -/
theorem comap_ker_graph [IsSeparated X.hom] (a : S' ⟶ S) (p : S ⟶ X) :
    (pullback.lift p.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker.comap
        (testMap a) =
      (pullback.lift (a ≫ p).left (𝟙 S'.left) (by simp) :
        S'.left ⟶ pullback X.hom S'.hom).ker := by
  have := isClosedImmersion_graph p
  have ht : IsPullback (testMap (X := X) a) (pullback.snd X.hom S'.hom) (pullback.snd X.hom S.hom)
      a.left := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom S.hom)
    rw [testMap, pullback.map, pullback.lift_fst, Category.comp_id, Over.w a]
    exact IsPullback.of_hasPullback X.hom S'.hom
  have hs : IsPullback a.left
      ((pullback.lift (a ≫ p).left (𝟙 S'.left) (by simp) : S'.left ⟶ pullback X.hom S'.hom) ≫
        pullback.snd X.hom S'.hom)
      ((pullback.lift p.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) ≫
        pullback.snd X.hom S.hom) a.left := by
    simp only [pullback.lift_snd]
    exact IsPullback.of_id_snd
  have h := (IsPullback.of_bot hs (by
    apply pullback.hom_ext <;>
      simp only [testMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, Over.comp_left, Category.comp_id,
        Category.id_comp]) ht).flip
  rw [← IdealSheafData.ker_fst_of_isClosedImmersion,
    ← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

/-- The ideal of the graphs commutes with change of test scheme. -/
theorem comap_graphsIdeal [IsSeparated X.hom] (a : S' ⟶ S) (x : ι → (S ⟶ X)) :
    (graphsIdeal x).comap (testMap a) = graphsIdeal (fun i ↦ a ≫ x i) := by
  classical
  simp only [graphsIdeal]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, IdealSheafData.comap_mul, ih,
      comap_ker_graph]

/-- The support of the ideal of the graphs is their union. -/
theorem support_graphsIdeal [IsSeparated X.hom] (x : ι → (S ⟶ X)) :
    ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) =
      ⋃ i, Set.range (pullback.lift (x i).left (𝟙 S.left) (by simp) :
        S.left ⟶ pullback X.hom S.hom) := by
  classical
  suffices h : ∀ s : Finset ι, ((∏ i ∈ s, (pullback.lift (x i).left (𝟙 S.left) (by simp) :
      S.left ⟶ pullback X.hom S.hom).ker : (pullback X.hom S.hom).IdealSheafData).support :
        Set ↑(pullback X.hom S.hom)) = ⋃ i ∈ s, Set.range (pullback.lift (x i).left (𝟙 S.left)
          (by simp) : S.left ⟶ pullback X.hom S.hom) by
    simpa [graphsIdeal] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have := isClosedImmersion_graph (x j)
    rw [Finset.prod_insert hj, IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      Scheme.Hom.support_ker, ih,
      (pullback.lift (x j).left (𝟙 S.left) _ :
        S.left ⟶ pullback X.hom S.hom).isClosedEmbedding.isClosed_range.closure_eq]
    simp

/-- A section of a map locally of finite type to an affine scheme has finitely generated ideal. -/
theorem fg_ideal_ker_section {Y Z : Scheme.{u}} [IsAffine Z] (q : Y ⟶ Z) [LocallyOfFiniteType q]
    (σ : Z ⟶ Y) [IsClosedImmersion σ] (hσ : σ ≫ q = 𝟙 Z) (U : Y.affineOpens) :
    (σ.ker.ideal U).FG := by
  have hW : IsAffineOpen (σ ⁻¹ᵁ U.1) := U.2.preimage σ
  have hq : (q.appLE ⊤ U.1 le_top).hom.FiniteType :=
    q.finiteType_appLE (isAffineOpen_top Z) U.2 le_top
  have hcomp : q.appLE ⊤ U.1 le_top ≫ σ.app U.1 = (𝟙 Z : Z ⟶ Z).appLE ⊤ (σ ⁻¹ᵁ U.1) le_top := by
    rw [Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE σ q ⊤ U.1 (σ ⁻¹ᵁ U.1) le_top le_rfl).trans
      (by simp only [hσ])
  have hfp : ((σ.app U.1).hom.comp (q.appLE ⊤ U.1 le_top).hom).FinitePresentation := by
    rw [← CommRingCat.hom_comp, hcomp]
    exact HasRingHomProperty.appLE @LocallyOfFinitePresentation (𝟙 Z) inferInstance
      ⟨⊤, isAffineOpen_top Z⟩ ⟨_, hW⟩ le_top
  have hf : (σ.app U.1).hom.FinitePresentation :=
    RingHom.FinitePresentation.of_comp_finiteType _ hfp hq
  rw [Scheme.Hom.ker_apply]
  algebraize [(σ.app U.1).hom]
  exact Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId Γ(Y, U.1) Γ(Z, σ ⁻¹ᵁ U.1)) (σ.app_surjective U.1 U.2)

/-- Over an affine test scheme the ideal of the graphs is locally finitely generated. -/
theorem fg_graphsIdeal [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [IsAffine S.left]
    (x : ι → (S ⟶ X)) (U : (pullback X.hom S.hom).affineOpens) :
    ((graphsIdeal x).ideal U).FG := by
  classical
  simp only [graphsIdeal]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact ⟨{1}, by simp⟩
  | insert j s hj ih =>
    have := isClosedImmersion_graph (x j)
    rw [Finset.prod_insert hj, IdealSheafData.ideal_mul, Pi.mul_apply]
    exact (fg_ideal_ker_section (pullback.snd X.hom S.hom) _ (pullback.lift_snd _ _ _) U).mul ih

variable [IsProper X.hom] [IsAffine S.left] (x : ι → (S ⟶ X))

omit [IsAffine S.left] in
/-- The neighbourhoods of the graphs are finite over the test scheme. -/
theorem isFinite_neighbourhood (n : ℕ) :
    IsFinite ((graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S.hom) := by
  set π := (graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S.hom
  have : IsProper (pullback.snd X.hom S.hom) := inferInstance
  have : IsProper π := inferInstance
  have : LocallyQuasiFinite π := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro s
    refine Set.Finite.subset ((Set.finite_range fun i =>
      (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) s).preimage
        (graphsIdeal x ^ (n + 1)).subschemeι.isClosedEmbedding.injective.injOn) ?_
    intro z hz
    have hmem : (graphsIdeal x ^ (n + 1)).subschemeι z ∈
        ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) := by
      rw [← IdealSheafData.support_pow_succ (graphsIdeal x) n,
        ← IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    rw [support_graphsIdeal, Set.mem_iUnion] at hmem
    obtain ⟨i, t, ht⟩ := hmem
    refine ⟨i, ?_⟩
    have hts : t = s := by
      have h1 : pullback.snd X.hom S.hom ((pullback.lift (x i).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom) t) = t := by
        rw [← Scheme.Hom.comp_apply, pullback.lift_snd]; rfl
      rw [← h1, ht]
      exact hz
    rw [← hts]
    exact ht
  exact IsFinite.of_isProper_of_locallyQuasiFinite π

/-- The neighbourhoods of the graphs over an affine test scheme are affine. -/
instance isAffine_neighbourhood (n : ℕ) : IsAffine ((graphsNeighbourhood x).obj n) := by
  have := isFinite_neighbourhood x n
  exact @isAffine_of_isAffineHom _ _
    ((graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S.hom) this.toIsAffineHom _

omit [IsProper X.hom] [IsAffine S.left] in
/-- An inclusion of neighbourhoods is cut out by the smaller power of the ideal of the graphs. -/
theorem ker_graphsNeighbourhood_map {m n : ℕ} (h : m ⟶ n) :
    ((graphsNeighbourhood x).map h).ker =
      (graphsIdeal x ^ (m + 1)).comap (graphsIdeal x ^ (n + 1)).subschemeι :=
  IdealSheafData.ker_inclusion _

/-- The kernel of restriction to a smaller neighbourhood is a power of the ideal of the graphs. -/
theorem ker_appTop_graphsNeighbourhood_map {m n : ℕ} (h : m ⟶ n) :
    RingHom.ker ((graphsNeighbourhood x).map h).appTop.hom =
      ((graphsIdeal x).comap (graphsIdeal x ^ (n + 1)).subschemeι).ideal
        ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩ ^ (m + 1) := by
  have h1 := congrArg (fun I : ((graphsNeighbourhood x).obj n).IdealSheafData =>
    I.ideal ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩)
    (Scheme.ker_of_isAffine ((graphsNeighbourhood x).map h))
  dsimp only at h1
  rw [ker_graphsNeighbourhood_map, IdealSheafData.comap_pow] at h1
  refine (IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm.trans (h1.symm.trans ?_)
  exact congrFun (IdealSheafData.ideal_pow _ _) _

end ClassicalLanglands
