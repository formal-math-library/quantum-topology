/-
The degeneracies between the rows of a presentation keep coCartesian edges.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Under
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SectionThrough
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.RowPresentationObjects

/-!
# Degeneracies between rows keep coCartesian edges

If the rows `π` have a `Γ`-object of composite algebras with no multiplication, the image of an
object of a power of the row at `(0, …, 0)` in any other row is an object of the power of that
row: a family related by coCartesian edges.  Since every coCartesian edge is equivalent to one
of such a family, the degeneracies keep coCartesian edges.

## Main results

* `HigherCat.Bridge.app_mem_deltaPower_of_isAlgRows`
* `HigherCat.Bridge.isCoCartesianEdge_map_toZero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat.Bridge

open InfinityCat

/-- A chain of no maps classified by a vertex lies in a simplicial subset only if the vertex
does. -/
theorem mem_of_map_algChainVertex_eq {H : SSet.{u}} (A : H.Subcomplex) (c : H _⦋0⦌)
    {T : Fin (0 + 1) → SimplexCategory} (hT : T = zeroIndex (0 + 1))
    (φ : T ⟶ zeroIndex (0 + 1)) (w : (((algAmbient 0).obj (A : SSet.{u})).obj (op T)) _⦋0⦌)
    (hw : (((algAmbient 0).obj H).map φ.op).app _ (algChainVertex H (zeroIndex (0 + 1)) c) =
      (((algAmbient 0).map A.ι).app (op T)).app _ w) : c ∈ A.obj (op ⦋0⦌) := by
  subst hT
  obtain rfl : φ = 𝟙 _ := hom_zeroIndex_ext _ _
  rw [op_id, CategoryTheory.Functor.map_id] at hw
  obtain ⟨c', rfl⟩ := (algChainVertex_bijective (A : SSet.{u}) _).2 w
  rw [algAmbient_map_algChainVertex] at hw
  exact (algChainVertex_bijective H _).1 hw ▸ c'.2

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)}

/-- The image in any row of an object of a power of the row at `(0, …, 0)` is an object of the
power of that row. -/
theorem app_mem_deltaPower_of_isAlgRows (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hY : IsAlgRows π 0 Y) (k : SegalGamma) (K : Fin (0 + 1 + m) → SimplexCategory)
    (hK : (takeFunctor (0 + 1) m).obj K = zeroIndex (0 + 1))
    (x : (deltaPower (π.app (op (zeroIndex m))) 0 k : SSet.{u}) _⦋0⦌) :
    ((ihom (gammaUnder.{u}.obj (op k))).map
        (𝒱.map (toZero ((dropFunctor (0 + 1) m).obj K)).op) ▷ NDelta.{u} 0).app _ x.1 ∈
      (deltaPower (π.app (op ((dropFunctor (0 + 1) m).obj K))) 0 k).obj (op ⦋0⦌) := by
  obtain ⟨ι, hι⟩ := hY
  have := isDeltaMonoidal_zero_of_isCoCartesianFibration
    (InfinityCat.isCoCartesianFibration_deltaPower_proj (n := 0) (hπ (op (zeroIndex m))).1 k)
  let w₀ := algChainVertex (deltaPower (π.app (op (zeroIndex m))) 0 k : SSet.{u})
    (zeroIndex (0 + 1)) x
  have hd₀ : ∀ v : (deltaPower (π.app (op (zeroIndex m))) 0 k : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge (deltaPower.proj (π.app (op (zeroIndex m))) 0 k)
        ((deltaPower (π.app (op (zeroIndex m))) 0 k : SSet.{u}).σ 0 v) := fun v =>
    isCoCartesianEdge_σ_zero this.isCoCartesianFibration.1 v
  have hw₀ : w₀ ∈ (rowAlgLevel π 0 k ((initFunctor 0).obj (zeroIndex (0 + 1))) (zeroIndex m)
      (zeroIndex (0 + 1) (Fin.last 0))).obj (op ⦋0⦌) :=
    (rowAlgLevel_zeroIndex π 0 k _ _).ge (op ⦋0⦌) (algChainVertex_mem_algLevel_zero
      (p := deltaPower.proj (π.app (op (zeroIndex m))) 0 k) (zeroIndex (0 + 1)) x fun v => hd₀ _)
  have hr : (((algAmbient 0).map (deltaPower (π.app (op (zeroIndex m))) 0 k).ι).app
      (op (zeroIndex (0 + 1)))).app _ w₀ ∈
      (Subcomplex.range ((ι.app k).app (op (zeroIndex (0 + 1 + m))))).obj _ := by
    rw [(hι k (zeroIndex (0 + 1 + m))).2]
    exact ⟨w₀, hw₀, rfl⟩
  obtain ⟨y₀, hy₀⟩ := hr
  have hy : ((ι.app k).app (op K)).app _ (((Y.obj k).map (toZero K).op).app _ y₀) ∈
      (Subcomplex.range ((ι.app k).app (op K))).obj _ := ⟨_, rfl⟩
  rw [(hι k K).2] at hy
  obtain ⟨w, -, hw⟩ := hy
  refine mem_of_map_algChainVertex_eq
    (deltaPower (π.app (op ((dropFunctor (0 + 1) m).obj K))) 0 k)
    (((ihom (gammaUnder.{u}.obj (op k))).map
        (𝒱.map (toZero ((dropFunctor (0 + 1) m).obj K)).op) ▷ NDelta.{u} 0).app _ x.1)
    hK ((takeFunctor (0 + 1) m).map (toZero K)) w (Eq.trans ?_ hw.symm)
  refine Eq.symm ((congrArg (fun ψ => ψ.app (op ⦋0⦌) y₀)
    ((ι.app k).naturality (toZero K).op)).trans ?_)
  refine (congrArg ((((rowsAmbient 𝒱 0).obj k).map (toZero K).op).app (op ⦋0⦌)) hy₀).trans ?_
  refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) ((((algAmbient 0).map
    (deltaPower (π.app (op (zeroIndex m))) 0 k).ι).app (op (zeroIndex (0 + 1)))).app _ w₀))
    (rowsAmbient_obj_map 𝒱 0 k (toZero K))).trans ?_
  have hd : (dropFunctor (0 + 1) m).map (toZero K) = toZero ((dropFunctor (0 + 1) m).obj K) :=
    hom_zeroIndex_ext _ _
  rw [← hd]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  refine congrArg _ ?_
  refine (congrArg _ (algAmbient_map_algChainVertex
    (deltaPower (π.app (op (zeroIndex m))) 0 k).ι (zeroIndex (0 + 1)) x)).trans ?_
  exact algAmbient_map_algChainVertex
    ((ihom (gammaUnder.{u}.obj (op k))).map
      (𝒱.map ((dropFunctor (0 + 1) m).map (toZero K)).op) ▷ NDelta.{u} 0) (zeroIndex (0 + 1)) x.1

/-- If the rows `π` have a `Γ`-object of composite algebras with no multiplication, the
degeneracy from the row at `(0, …, 0)` to any row keeps coCartesian edges. -/
theorem isCoCartesianEdge_map_toZero (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hY : IsAlgRows π 0 Y) (l : Fin m → SimplexCategory)
    (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌)
    (he : IsCoCartesianEdge (π.app (op (zeroIndex m))) e) :
    IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e) := by
  obtain ⟨K, hK, rfl⟩ : ∃ K : Fin (0 + 1 + m) → SimplexCategory,
      (takeFunctor (0 + 1) m).obj K = zeroIndex (0 + 1) ∧ (dropFunctor (0 + 1) m).obj K = l :=
    ⟨Fin.append (zeroIndex (0 + 1)) l, funext (Fin.append_left _ _), funext (Fin.append_right _ _)⟩
  let q : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u} := π.app (op (zeroIndex m))
  obtain ⟨k, x, e₀, h₁, h₂⟩ := exists_power_edge (q := q) (hπ _).1
    ((𝒱.obj (op (zeroIndex m))).δ 1 e) (q.app _ e) (δ_naturality_apply q 1 e).symm
  refine isCoCartesianEdge_app_of_exists (𝒱.map (toZero _).op) (hπ _).1.1 (hπ _).1.1 he h₁ h₂
    ((vertex_mem_fullSubcomplex_iff _).1 x.2.2 e₀) ?_
  have hx := (vertex_mem_fullSubcomplex_iff _).1
    (app_mem_deltaPower_of_isAlgRows hπ hY k K hK x).2 e₀
  have key : (homVertexEquiv (gammaUnder.{u}.obj (op k)) _).symm
      (((ihom (gammaUnder.{u}.obj (op k))).map
        (𝒱.map (toZero ((dropFunctor (0 + 1) m).obj K)).op)).app _ x.1.1) =
      (homVertexEquiv _ _).symm x.1.1 ≫ 𝒱.map (toZero ((dropFunctor (0 + 1) m).obj K)).op := by
    rw [Equiv.symm_apply_eq, homVertexEquiv_comp, Equiv.apply_symm_apply]
  exact Eq.mp (congrArg (IsCoCartesianEdge _) (congrArg
    (fun φ : gammaUnder.{u}.obj (op k) ⟶ _ => φ.app _ e₀) key)) hx

end HigherCat.Bridge
