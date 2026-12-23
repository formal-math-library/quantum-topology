import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Manifold.FramedMappingClassGroup

/-!
# The loop of framed bordisms of a framed diffeomorphism

A diffeomorphism `f` of a closed manifold `M` embedded in Euclidean space moves the embedding
`j` to the embedding `j ∘ f` with the same image, and an isotopy of embeddings from `j` to
`j ∘ f` is a loop in the space of closed submanifolds, based at the image of `j`: the loop of
the mapping torus of `f`. For a framed manifold the loop has to carry framings, and these are
supplied by the homotopy of a framed diffeomorphism. This file says when a path of the space
of framed bordisms, an edge of a level of `HigherBord.PBordFrGamma`, is such a loop.

## Main definitions

* `HigherBord.PBordFrGamma.IsMappingLoop γ M hF j a`: the edge `γ` of a level of the framed
  bordisms, which has equal end points, is a loop of the framed mapping class `a` of the closed
  manifold `M` with the framing `F`, starting at the embedding `j`.
-/

open CategoryTheory Opposite Bundle HigherCat
open scoped Manifold ContDiff Simplicial

namespace HigherBord

/-- The edge `γ` of a level `K` of the value at `⟨1⟩` of the `Γ`-object of framed
`n`-dimensional bordisms, a family of framed bordisms over the extended 1-simplex, is a loop
of the framed mapping class `a` of the closed `n`-manifold `M` with the framing `F`, starting
at the embedding `j : M → ℝ^r × ℝ^n`: the loop of a framed diffeomorphism `φ = (f, h)` in
the class `a`. The time of a point `s = (s₀, s₁)` of the extended 1-simplex is `s₁`, which is
`0` at the first vertex and `1` at the second. The level `K` is `(1, …, 1)`, the edge `γ` is
closed, its two faces being one and the same vertex, with the same intervals, manifold and
framing, at which the loop is based, and there are a framed diffeomorphism `φ = (f, h)` of
class `a`, a number `r'` and a family `J t`, for real times `t`, of injective maps
`M → ℝ^r' × ℝ^n` with injective differentials, smooth in time and point together, such that

* `J 0` is `j`, as maps to `ℝ^∞ × ℝ^n`, and `J 1 = J 0 ∘ f`: the family is an isotopy from `j`
  to its composite with `f`, so the manifolds at times `0` and `1` are the same subset;
* the manifold of `γ` at the point `s` is the image of `J t`, for the time `t` of `s`;
* in each of the `n` directions, every point of each of these images lies strictly between
  the right end of the first interval of `γ` and the left end of the last one, so that all
  the bordisms of the family are closed manifolds;
* at a time `t` between `0` and `1` the framing of `γ` is the framing `F ∘ h (1 - t)` of `M`
  carried along `J t`: it sends the image of `F x (h (1 - t, x) v)` under the differential of
  `J t` at `x` to `v`. At time `0` this is the framing `F`, and at time `1` the pulled-back
  framing `f^*F`, which `J 1 = J 0 ∘ f` carries to the framing at time `0`.

So `γ` is a closed path in the space of closed framed manifolds, based at the image of `j`
with the framing that `j` carries there from `F`.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.19
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: a loop is an edge of the space of bordisms of Calaque and Scheimbauer with equal faces; the manifold is tied to it by a family of embeddings given for all real times, starting at `j`; the framing is prescribed for times in the unit interval only. The sources let diffeomorphisms act through such paths. -/
def PBordFrGamma.IsMappingLoop {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
    (γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    (hF : Manifold.IsTangentFraming F)
    {r : ℕ} (j : M → (Fin r → ℝ) × (Fin n → ℝ)) (a : Manifold.FramedMCG hF) : Prop :=
  (∀ i, (K i).len = 1) ∧
  (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 1 γ =
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)).δ 0 γ ∧
  ∃ (φ : Manifold.FramedDiffeo hF) (r' : ℕ) (J : ℝ → M → (Fin r' → ℝ) × (Fin n → ℝ)),
    (QuotientGroup.mk φ : Manifold.FramedMCG hF) = a ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) ∞
      (fun q : ℝ × M => J q.1 q.2) ∧
    (∀ t, Function.Injective (J t)) ∧
    (∀ t x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J t) x)) ∧
    (∀ x, extendZero r' (J 0 x).1 = extendZero r (j x).1 ∧ (J 0 x).2 = (j x).2) ∧
    (∀ x, J 1 x = J 0 (φ.toHomeomorph x)) ∧
    GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0) =
      Set.range (fun q : ExtSimplex 1 × M =>
        Total.toInf ((J (q.1.1 1) q.2).1, (J (q.1.1 1) q.2).2, q.1)) ∧
    (∀ (s : ExtSimplex 1) (x : M) (i : Fin n),
      (γ.1.1 i).b 0 s < (J (s.1 1) x).2 i ∧ (J (s.1 1) x).2 i < (γ.1.1 i).a (Fin.last _) s) ∧
    ∀ (s : ExtSimplex 1) (ht : 1 - s.1 1 ∈ unitInterval) (x : M)
      (v : EuclideanSpace ℝ (Fin n)),
      ((Total.toInf ((J (s.1 1) x).1, (J (s.1 1) x).2, s),
          (extendZero r' (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J (s.1 1)) x
              (F x ((φ.homotopy (⟨1 - s.1 1, ht⟩, x) :
                EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v))).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J (s.1 1)) x
              (F x ((φ.homotopy (⟨1 - s.1 1, ht⟩, x) :
                EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v))).2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ γ.1.2 0

end HigherBord
