/-
The monodromies of mapping loops of closed framed manifolds form a homomorphism.
-/
import Canon.Lemmas.Bordism.Higher.FramedEmptyBoundary
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.ComposedLoops
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.EdgeMonodromy

/-!
# Monodromies of mapping loops

A multiplicative function on the edges at a marked closed framed manifold takes on mapping loops
the values of a homomorphism of the framed mapping class group. The monodromies of loops of
closed cells after a field theory are such a function, so they form a homomorphism to the
endomorphisms of the value of the manifold.

## Main results

* `BraidedDualizability.FFT.exists_monoidHom_edges`: the homomorphism on edges.
* `BraidedDualizability.FFT.exists_monoidHom_monodromy`: the homomorphism of monodromies.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped Manifold ContDiff

namespace BraidedDualizability.FFT

variable {n : ℕ}

/-- The indices of the bordisms under cells with an index of objects. -/
abbrev bordLevel (n : ℕ) (K : Fin 1 → SimplexCategory) : Fin n → SimplexCategory :=
  fun b => loopIndex n K (loopDir b)

variable [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- A closed framed manifold and its markings are the same at the level of objects. -/
theorem isMarking_toZero
    (p : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌)
    (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M Fr)
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M Fr j)
    {K : Fin 1 → SimplexCategory} (hK : K = zeroIndex 1) :
    let p₀ := (((extendedFrGamma.{w} n).obj (1 : ℕ)).map (loopIndexMap n (toZero K)).op).app
      (op ⦋0⦌) p
    PBordFrGamma.IsClosedFramedManifold (K := bordLevel n K) p₀.down M Fr ∧
      PBordFrGamma.IsMarking (K := bordLevel n K) p₀.down M Fr j := by
  subst hK
  rw [hom_zeroIndex_ext (toZero _) (𝟙 _), loopIndexMap_id, op_id,
    CategoryTheory.Functor.map_id]
  exact ⟨hp, hj⟩

omit [NeZero n] in
/-- A function on the edges of the lifted bordisms that is one on a degenerate edge and
multiplicative on the triangles there is such a function on the edges of the bordisms. -/
theorem isEdgeCocycle_uliftUp
    (p : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌)
    {E : Type*} [Monoid E]
    (μ : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))) _⦋1⦌ → E)
    (hone : μ (SSet.yonedaEquiv (SSet.const (objCell n p))) = 1)
    (hmul : ∀ τ : Δ[2] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex)),
      (∀ v, τ.app (op ⦋0⦌) v = objCell n p) →
        μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ τ)) =
          μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ τ)) *
            μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ τ))) :
    IsEdgeCocycle (K := bordLevel n objIndex) (objCell n p).down fun y => μ (ULift.up y) := by
  refine ⟨hone, fun τ hτ => ?_⟩
  refine hmul (SSet.yonedaEquiv.symm (ULift.up τ)) fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  exact congrArg ULift.up (hτ i)

/-- A multiplicative function on edges at a marked closed framed manifold takes on mapping loops
the values of a homomorphism of the framed mapping class group. -/
theorem exists_monoidHom_edges
    (p : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌)
    {hFr : Manifold.IsTangentFraming Fr}
    (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M Fr)
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M Fr j)
    {E : Type*} [Monoid E]
    (μ : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))) _⦋1⦌ → E)
    (hone : μ (SSet.yonedaEquiv (SSet.const (objCell n p))) = 1)
    (hmul : ∀ τ : Δ[2] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex)),
      (∀ v, τ.app (op ⦋0⦌) v = objCell n p) →
        μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ τ)) =
          μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ τ)) *
            μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ τ))) :
    ∃ m : Manifold.FramedMCG hFr →* E, ∀ (a : Manifold.FramedMCG hFr)
      (γ : Δ[1] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex))),
      (∀ i, intervalVertex i ≫ γ = SSet.const (objCell n p)) →
        PBordFrGamma.IsMappingLoop (K := bordLevel n objIndex) (SSet.yonedaEquiv γ).down M hFr
          j a → μ (SSet.yonedaEquiv γ) = m a := by
  obtain ⟨hp₀, hj₀⟩ := isMarking_toZero p hp hj objIndex_eq
  have hc := isEdgeCocycle_uliftUp p μ hone hmul
  obtain ⟨m, hm⟩ := hc.exists_monoidHom (hF := hFr) hp₀ hj₀
  refine ⟨m, fun a γ hγ hl => hm _ a hl fun i => ?_⟩
  have hi : SSet.yonedaEquiv (intervalVertex i) =
      (Δ[1] : SSet.{w}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (SSet.yonedaEquiv (𝟙 _)) := by
    ext t
    fin_cases t
    rfl
  have hid : γ.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv γ :=
    (SSet.yonedaEquiv_comp (𝟙 _) γ).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp γ))
  have key : ((((extendedFrGamma.{w} n).obj (1 : ℕ)).obj _).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (SSet.yonedaEquiv γ) = objCell n p := by
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv (hγ i)).trans (SSet.yonedaEquiv_const _))
    rw [SSet.yonedaEquiv_comp, hi, ← hid]
    exact (congrArg (fun f => f (SSet.yonedaEquiv (𝟙 Δ[1])))
      (γ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).symm
  exact congrArg ULift.down key

/-- An object of the space over `⟨0⟩` below a cell. -/
noncomputable def loopBaseObj {k : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌) : (F.obj (0 : ℕ)).Obj :=
  ((F.map (SegalGamma.zeroHom (1 : ℕ))).app _).app (op ⦋0⦌)
    (((F.obj (1 : ℕ)).map (Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0 :
      zeroIndex (1 + k) ⟶ loopIndex k (zeroIndex 1)))).app (op ⦋0⦌) p)

omit [NeZero n] in
/-- The morphism that a loop of closed cells at `x` gives on the value of the theory `Z`. -/
noncomputable abbrev monodromy (k : ℕ) {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)}
    (Z : (symmMonoidalFun F A).Obj) {x : (closedCells (n := 1) k F).Obj}
    (q : Δ[1] ⟶ (closedCells (n := 1) k F).zeroSlice _⦋0⦌)
    (hq : ∀ i, intervalVertex i ≫ q = SSet.const ((closedCells (n := 1) k F).objZero x)) :=
  (hoCat.map (symmMonoidalFun.closedCellsValue (n := 1) k Z)).map (hoCat.homOfPath q (hq 0) (hq 1))

omit [NeZero n] in
/-- When every multiplicative function on the edges at a closed cell takes on loops the values of
a homomorphism, so do the monodromies of the loops after a field theory. -/
theorem exists_monoidHom_monodromy (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + k)} (Z : (symmMonoidalFun F A).Obj)
    {e : (F.obj (0 : ℕ)).Obj} (P : Contraction (F.obj (0 : ℕ)) e)
    (hmono : ∀ L, IsComponentwiseMono (((emptyBoundaryIncl k F).app (1 : ℕ)).app L))
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (hu : closedCells.HasUnitFaces k F (zeroIndex 1) p) {G : Type*} [Monoid G]
    (loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop)
    (hgeo : ∀ (E : Type w) [Monoid E]
      (μ : ((F.obj (1 : ℕ)).obj (op (loopIndex k objIndex))) _⦋1⦌ → E),
      μ (SSet.yonedaEquiv (SSet.const (objCell k p))) = 1 →
      (∀ τ : Δ[2] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k objIndex)),
        (∀ v, τ.app (op ⦋0⦌) v = objCell k p) →
        μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ τ)) =
          μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ τ)) *
            μ (SSet.yonedaEquiv (SSet.stdSimplex.δ 2 ≫ τ))) →
      ∃ m : G →* E, ∀ a γ, (∀ i, intervalVertex i ≫ γ = SSet.const (objCell k p)) →
        loop a γ → μ (SSet.yonedaEquiv γ) = m a) :
    ∃ m : G →* End (hoCat.mk (objMap (symmMonoidalFun.closedCellsValue (n := 1) k Z)
        (closedCells.ofCell (n := 1) k F (zeroIndex 1) p hu))),
      ∀ a q (hq : ∀ i, intervalVertex i ≫ q = SSet.const ((closedCells (n := 1) k F).objZero
        (closedCells.ofCell (n := 1) k F (zeroIndex 1) p hu))),
        loop a (q ≫ closedCells.toCell k F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) →
          monodromy k Z q hq = m a := by
  obtain ⟨μ, hμ, hone, hmul⟩ := exists_edgeMonodromy k (symmMonoidalFun.strictify Z)
    (fun m L => symmMonoidalFun.kanComplex_resolution_obj_obj A m L) P hmono p hu
  obtain ⟨m, hm⟩ := hgeo _ μ hone hmul
  refine ⟨m, fun a q hq hl => (hμ q hq).symm.trans (hm a _ (fun i => ?_) hl)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ closedCells.toCell k F objIndex)
    (hq i)).trans ((SSet.const_comp _ _).trans (congrArg SSet.const
      (toCell_app_objZero_ofCell k p hu objIndex))))

end BraidedDualizability.FFT
