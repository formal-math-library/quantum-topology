/-
Twisted acyclicity of a subspace of a quotient from a flow on the covering space.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.LoopHomotopy
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget
import Canon.Lemmas.CassonGordon.Twisted.CoverPullback

/-!
# Twisted acyclicity from a flow upstairs

Let `p : Q → V` be a quotient covering of a finite abelian group with the labels `b` of its
cochain `c`, let `f` be a map of `V` and `W` a subspace.  If the identity of `Q` is deformed into
the translation by `g`, keeping the preimages of `W` and of `R` and the value of `f`, and a
character of the group is nonzero on `g`, the twisted relative cohomology of `(W, R)` for the pair
of the character of `c` and a class pulled back by `f` is torsion.

## Main definitions

* `Knot.CassonGordon.pairCochain`: that pair.

## Main results

* `Knot.CassonGordon.pairCochain_mem`: it is a cocycle.
* `Knot.CassonGordon.isBasisMatrix_empty_of_flow`: the empty intersection matrix.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Set
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (trackSimplex)

variable {W V Y Q G : Type} [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace Y]
  [TopologicalSpace Q] [AddCommGroup G] {m : ℕ}

/-- A character of a cochain paired with the pull-back of a cochain, read along a map. -/
def pairCochain (χ : G →+ ZMod m) (c : singularCochain V G 1) (u : singularCochain Y ℤ 1)
    (f : C(V, Y)) (k : C(W, V)) : singularCochain W (ZMod m × ℤ) 1 := fun σ =>
  (χ (c (singularSimplexMap 1 k σ)), u (singularSimplexMap 1 (f.comp k) σ))

variable {χ : G →+ ZMod m} {c : singularCochain V G 1} {u : singularCochain Y ℤ 1}

/-- The pair is a cocycle. -/
theorem pairCochain_mem (hc : c ∈ singularCocyclesB ℤ V G 1)
    (hu : u ∈ singularCocyclesB ℤ Y ℤ 1) (f : C(V, Y)) (k : C(W, V)) :
    pairCochain χ c u f k ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1 := by
  refine (singularCocycles_one_eq ℤ W _).ge fun s => ?_
  have hδ : ∀ {X : Type} [TopologicalSpace X] (h : C(W, X)) i,
      singularSimplexMap 1 h ((TopCat.toSSet.obj (TopCat.of W)).δ i s) =
        (TopCat.toSSet.obj (TopCat.of X)).δ i (singularSimplexMap 2 h s) :=
    fun h i => ext_toMap fun _ => rfl
  refine Prod.ext ?_ ?_
  · simp only [pairCochain, Prod.fst_add, Prod.fst_sub, hδ, ← map_sub, ← map_add]
    exact (congrArg χ ((singularCocycles_one_eq ℤ V G).le hc (singularSimplexMap 2 k s))).trans
      (map_zero χ)
  · simp only [pairCochain, Prod.snd_add, Prod.snd_sub, hδ]
    exact (singularCocycles_one_eq ℤ Y ℤ).le hu (singularSimplexMap 2 (f.comp k) s)

variable [NeZero m] [Fintype G] [MulAction (Multiplicative G) Q] {p : C(Q, V)} {b : Q → G}

/-- **A flow upstairs kills the twisted relative cohomology.** -/
theorem isBasisMatrix_empty_of_flow (hq : IsQuotientCoveringMap p (Multiplicative G))
    (hp : IsCocycleCover c p b) (hb : ∀ (g : Multiplicative G) e, b (g • e) = g.toAdd + b e)
    (hu : u ∈ singularCocyclesB ℤ Y ℤ 1) (f : C(V, Y)) {k : C(W, V)} (hk : IsEmbedding k)
    {R : Set V} (F : C(unitInterval × Q, Q)) {g : G} (hg : χ g ≠ 0) (h0 : ∀ e, F (0, e) = e)
    (h1 : ∀ e, F (1, e) = Multiplicative.ofAdd g • e) (hf : ∀ t e, f (p (F (t, e))) = f (p e))
    (hW : ∀ t e, p e ∈ range k → p (F (t, e)) ∈ range k)
    (hR : ∀ t e, p e ∈ R → p (F (t, e)) ∈ R) (z : singularChain W 4) :
    IsTwistedIntersectionMatrix.IsBasisMatrix (k ⁻¹' R) (pairCochain χ c u f k) z
      (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) := by
  have hc : c ∈ singularCocyclesB ℤ V G 1 :=
      mem_singularCocycles_of_increase (b := b) hq fun e => by
    rw [← hp.edge e, add_sub_cancel_left]
  let H : C(unitInterval × (p ⁻¹' range k), p ⁻¹' range k) :=
    ⟨fun x => ⟨F (x.1, x.2), hW _ _ x.2.2⟩,
      (F.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        |>.subtype_mk _⟩
  refine isBasisMatrix_empty_of_loopHomotopy (hp.comap hk) H (fun e => Subtype.ext (h0 e))
    (fun e => hk.injective ?_) (fun t e he => ?_) (g := (χ g, 0))
    (fun h => hg (congrArg Prod.fst h)) (fun e => Prod.ext ?_ ?_) (pairCochain_mem hc hu f k) z
  · rw [apply_pullbackProj, apply_pullbackProj]
    show p (F (1, e)) = p e
    rw [h1]
    exact hq.map_smul _
  · rw [mem_preimage, apply_pullbackProj] at he ⊢
    exact hR t e he
  · have h := (hp.comap hk).edge (trackSimplex H e)
    have hv : ∀ i : Fin 2, toMap (trackSimplex H e) (stdSimplex.vertex i) =
        H (⟨stdSimplex.vertex i 1, coord_one_mem _⟩, e) := fun i => by
      rw [trackSimplex, toMap_ofMap]; rfl
    rw [hv, hv] at h
    have h0' : H (⟨stdSimplex.vertex (0 : Fin 2) 1, coord_one_mem _⟩, e) = e :=
      Subtype.ext (Eq.trans (congrArg (fun t => F (t, (e : Q))) (Subtype.ext (by
        simp [stdSimplex.vertex]))) (h0 e))
    have h1' : (H (⟨stdSimplex.vertex (1 : Fin 2) 1, coord_one_mem _⟩, e) : Q) =
        Multiplicative.ofAdd g • (e : Q) :=
      Eq.trans (congrArg (fun t => F (t, (e : Q))) (Subtype.ext (by simp [stdSimplex.vertex])))
        (h1 e)
    rw [h0', h1', hb, toAdd_ofAdd, add_comm g] at h
    exact congrArg χ (add_left_cancel h)
  · let y := f (p e)
    show u _ = 0
    rw [← SingularCochain.map_ofPath_refl ((singularCocycles_one_eq ℤ Y ℤ).le hu) y]
    refine congrArg u (ext_toMap fun s => ?_)
    rw [toMap_ofPath]
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, apply_pullbackProj, trackSimplex,
      toMap_ofMap]
    exact hf _ e

end Knot.CassonGordon

end
