import Canon.Bridge.Proofs.HigherCat.Morita.GammaFamily
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Fibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.LevelMaps
import Canon.Bridge.Proofs.InfinityCat.Powers.SymmetricDirections
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Tuples of composite algebras are products

For a symmetric monoidal infinity-category with good relative tensor products every `m`-tuple of
composite algebras in the first power is equivalent, among the maps over the base, to the
components of one composite algebra in the `m`-th power.

## Main results

* `HigherCat.Bridge.exists_compositeAlg_equivalent_tuple`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open InfinityCat.Rectification
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- An edge of the core of maps out of `K` gives, at a vertex of `K`, an equivalence. -/
theorem isEquivalenceEdge_core_evalAt {K X Y : SSet.{u}} [Quasicategory Y] (v : K _⦋0⦌)
    (φ : X ⟶ Y) {x y : (core ((ihom K).obj X) : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    IsEquivalenceEdge_o (e.map ((core _).ι ≫ evalAt v X ≫ φ)) := by
  have h : IsInvertibleEdge (e.map (core ((ihom K).obj X)).ι) :=
    isInvertibleEdge_of_edge_eq (((ihom K).obj X).map_id_apply _ e.edge.1) (e.edge.2 (𝟙 _))
  refine (isInvertibleEdge_iff_isEquivalenceEdge _).1 ?_
  exact isInvertibleEdge_of_edge_eq rfl (h.map (evalAt v X ≫ φ))

/-- Evaluation at a vertex is natural on simplices. -/
theorem evalAt_app_map {K X Y : SSet.{u}} (v : K _⦋0⦌) (ψ : X ⟶ Y) {m : SimplexCategoryᵒᵖ}
    (b : ((ihom K).obj X).obj m) :
    (evalAt v Y).app m (((ihom K).map ψ).app m b) = ψ.app m ((evalAt v X).app m b) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (evalAt_naturality v ψ) m) b

/-- Evaluation of a constant map at a simplex. -/
theorem evalAt_app_constMaps {K : SSet.{u}} (v : K _⦋0⦌) (X : SSet.{u}) {m : SimplexCategoryᵒᵖ}
    (x : X.obj m) : (evalAt v X).app m ((constMaps K X).app m x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (constMaps_evalAt v X) m) x

/-- The components of a map into a product. -/
theorem piLift_app_π {ι : Type} (B : ι → SSet.{u}) {X : SSet.{u}} (f : ∀ i, X ⟶ B i) (i : ι)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    (Pi.π B i).app m ((Pi.lift f).app m x) = (f i).app m x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π f i) m) x

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) {n : ℕ} (hn : 1 ≤ n)

include hq hgood hn

/-- Tuples of composite algebras are, up to equivalence, the components of composite algebras in
the powers: the equivalences are edges of the core of maps out of a simplex, read at a vertex. -/
theorem exists_compositeAlg_equivalent_tuple (u : Fin (n + 1) → SimplexCategory)
    (v : (SSet.stdSimplex.{u}.obj (u (Fin.last n))) _⦋0⦌) {m : ℕ}
    (c : Fin m → (compositeAlg (deltaPower.proj q n (1 : ℕ))
      ((initFunctor n).obj u) : SSet.{u}) _⦋0⦌) :
    ∃ (a : (compositeAlg (deltaPower.proj q n (m : ℕ))
        ((initFunctor n).obj u) : SSet.{u}) _⦋0⦌),
      ∀ β, ∃ (x y : (core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).obj
          (compositeAlg (deltaPower.proj q n (1 : ℕ)) ((initFunctor n).obj u) : SSet.{u})) :
            SSet.{u}) _⦋0⦌) (_ : Edge x y),
          ((evalAt v _).app _ x.1).1 = ((ihom (NDelta.over.{u} ((initFunctor n).obj u))).map
            (deltaPowerMap q n (SegalGamma.segalMorphism m β))).app _ a.1 ∧
          (evalAt v _).app _ y.1 = c β := by
  have hpq : IsDeltaOfSymmetric q (pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨_, IsPullback.of_hasPullback _ _⟩
  have hψ := isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n
  have hbar := hasBarColimits_gammaDiagrams_one hq hψ hpq
    fun k D r hr => hgood D r (hpq.of_isUnderlyingMonoidal hr)
  have : ∀ m : SegalGamma, @SSet.InnerFibration ((deltaPowerFunctor q n).obj m) _
      (deltaPower.proj q n m) := innerFibration_deltaPower_proj hq
  have : ∀ m : SegalGamma, SSet.InnerFibration
      ((gammaToRelative q n).app m ≫ diagramBase ((gammaDiagrams q n).obj m)) := fun m => by
    rw [gammaToRelative_diagramBase]
    exact innerFibration_gammaSections hq m
  obtain ⟨h, hmap, -, hprod⟩ := exists_predFamily_of_span
    (quasicategory_gammaDiagrams hq) (hasStableFamilies_gammaDiagrams hq hbar hn)
    (isComposite_iff_isStableAlg_gammaDiagrams hq hbar hn)
    (X := deltaPowerFunctor q n) (π := fun m => deltaPower.proj q n m)
    (fun f => deltaPowerMap_proj q n f) (gammaToPower q n) (gammaToRelative q n)
    (fun m => (gammaToPower_proj q n m).trans (gammaToRelative_diagramBase q n m).symm)
    (isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration) hψ
  have := innerFibration_deltaPower_proj hq (n := n) (1 : ℕ)
  let K := SSet.stdSimplex.{u}.obj (u (Fin.last n))
  let p := fun k : SegalGamma => deltaPower.proj q n k
  let A := fun k : SegalGamma =>
    predAlg (p k) (DeltaAlg.IsComposite (p k)) ((initFunctor n).obj u)
  have hA : ∀ k, A k = compositeAlg (p k) ((initFunctor n).obj u) := fun k =>
    predAlg_isComposite (p k) _
  let w : ∀ β, (core ((ihom K).obj (A (1 : ℕ) : SSet.{u})) : SSet.{u}) _⦋0⦌ := fun β =>
    ⟨(constMaps K _).app _ ⟨(c β).1, (hA (1 : ℕ)).symm ▸ (c β).2⟩, vertex_mem_core _ _⟩
  obtain ⟨z, hz⟩ := SSet.exists_piObj (A := fun _ : Fin m =>
    (core ((ihom K).obj (A (1 : ℕ) : SSet.{u})) : SSet.{u})) w
  let segal : ∀ β : Fin m, (((predFamily (X := deltaPowerFunctor q n)
      (π := fun m => deltaPower.proj q n m) (fun f => deltaPowerMap_proj q n f) h hmap).obj
        (m : ℕ)).obj (op u)) ⟶ (core ((ihom K).obj (A (1 : ℕ) : SSet.{u})) : SSet.{u}) :=
    fun β => ((predFamily (X := deltaPowerFunctor q n)
      (π := fun m => deltaPower.proj q n m) (fun f => deltaPowerMap_proj q n f) h hmap).map
        (SegalGamma.segalMorphism m β)).app (op u)
  have hW := hprod (fun β : Fin m => SegalGamma.segalMorphism m β) (op u)
    (isWeakEquivalence_moritaSpace_segal hq hbar hn m (op u))
  obtain ⟨d, hd⟩ := hW.bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective d
  have : ∀ k, SSet.KanComplex (core ((ihom K).obj (A k : SSet.{u})) : SSet.{u}) := fun k =>
    kanComplex_predUple_obj (h k) (op u)
  let a₀ := (evalAt v (A (m : ℕ) : SSet.{u})).app _ b.1
  refine ⟨⟨a₀.1, hA (m : ℕ) ▸ a₀.2⟩, fun β => ?_⟩
  have hβ : SSet.π₀.mk ((segal β).app _ b) = SSet.π₀.mk (w β) := by
    let πβ := Pi.π (fun _ : Fin m => (core ((ihom K).obj (A (1 : ℕ) : SSet.{u})) : SSet.{u})) β
    have hd' : SSet.π₀.mk (πβ.app (op ⦋0⦌) ((Pi.lift segal).app (op ⦋0⦌) b)) =
        SSet.π₀.mk (πβ.app (op ⦋0⦌) z) := congrArg (SSet.mapπ₀ πβ) hd
    exact ((congrArg SSet.π₀.mk (piLift_app_π (fun _ : Fin m =>
      (core ((ihom K).obj (A (1 : ℕ) : SSet.{u})) : SSet.{u})) segal β b)).symm).trans
        (hd'.trans (congrArg SSet.π₀.mk (hz β)))
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq
    (X := (core ((ihom K).obj (A (1 : ℕ) : SSet.{u})) : SSet.{u})) hβ
  let φ : (A (1 : ℕ) : SSet.{u}) ⟶
      (compositeAlg (p (1 : ℕ)) ((initFunctor n).obj u) : SSet.{u}) :=
    SSet.Subcomplex.homOfLE (hA (1 : ℕ)).le
  let ψ : (A (m : ℕ) : SSet.{u}) ⟶ (A (1 : ℕ) : SSet.{u}) :=
    SSet.Subcomplex.lift _ (range_mapAlg_le (Q := DeltaAlg.IsComposite (p (m : ℕ)))
      (P := DeltaAlg.IsComposite (p (1 : ℕ)))
      (deltaPowerMap q n (SegalGamma.segalMorphism m β)) (deltaPowerMap_proj q n _) (hmap _)
      ((initFunctor n).obj u))
  refine ⟨_, _, e.map (InfinityCat.coreMap ((ihom K).map φ)), ?_, ?_⟩
  · exact (congrArg Subtype.val (evalAt_app_map v φ _)).trans
      (congrArg Subtype.val (evalAt_app_map v ψ b.1))
  · exact (evalAt_app_map v φ _).trans
      (Subtype.ext (congrArg Subtype.val (evalAt_app_constMaps v (A (1 : ℕ) : SSet.{u}) _) :))

end HigherCat.Bridge
