/-
The first Chern cocycle modulo two from local complex frames with roots of their determinants.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.Parity
import Canon.Lemmas.Duality.Support

/-!
# The first Chern class modulo two by rooted frames

Let an almost complex pair have complex frames over sets `D i` and let the determinants of their
changes have continuous square roots, which compose up to signs.  On the simplices in the sets a
cocycle of the first Chern class is modulo two the sum of the coboundary of a cochain and of the
sign of the indices.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.RootedFrames`: the frames and the roots.
* `ComparisonTheorems.QuadraticLinking.RootedFrames.edgeParity`: the cochain.

## Main results

* `ComparisonTheorems.QuadraticLinking.RootedFrames.intCast_eq`: the formula.
-/

open scoped Manifold ContDiff Bundle Real
open Set CategoryTheory Simplicial Opposite AlgebraicTopology FloerAnalysis
open FloerTheory.NegativeDefinite SingularSimplex

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} (S : AlmostComplexPair oX)

/-- Complex frames of an almost complex pair over sets, with square roots of the determinants of
their changes which compose up to signs. -/
structure RootedFrames (κ : Type) where
  /-- The sets. -/
  dom : κ → Set X
  /-- The frames. -/
  frame : ∀ i, C(dom i, S.Pairs)
  /-- They are frames at the points. -/
  proj_eq : ∀ i x, (frame i x).1.proj = x
  /-- The roots. -/
  root : κ → κ → X → ℂ
  /-- They are continuous. -/
  continuousOn_root : ∀ i j, ContinuousOn (root i j) (dom i ∩ dom j)
  /-- Their squares are the determinants. -/
  isRootedChange : ∀ i j x (hi : x ∈ dom i) (hj : x ∈ dom j),
    IsRootedChange S (frame i ⟨x, hi⟩) (frame j ⟨x, hj⟩) (root i j x)
  /-- The signs. -/
  sign : κ → κ → κ → ZMod 2
  /-- The roots compose up to the signs. -/
  root_mul : ∀ i j k, ∀ x ∈ dom i ∩ dom j ∩ dom k,
    root i j x * root j k x = (-1) ^ (sign i j k).val * root i k x

namespace RootedFrames

variable {S} {κ : Type} (F : RootedFrames S κ) (η : singularCochain S.Pairs ℤ 1)
  (h : S.Pairs → S.Pairs → ℂ → ZMod 2)

/-- The frame along a simplex. -/
def along (i : κ) {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) (hf : ∀ t, f t ∈ F.dom i) :
    C(stdSimplex ℝ (Fin (n + 1)), S.Pairs) :=
  (F.frame i).comp ⟨fun t => ⟨f t, hf t⟩, f.continuous.subtype_mk _⟩

open scoped Classical in
/-- The value of `η` on the frame along an edge, and the parity of the change of frames at its
end. -/
def edgeParity (i j : κ) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : ZMod 2 :=
  if hτ : (∀ t, toMap τ t ∈ F.dom i) ∧ ∀ t, toMap τ t ∈ F.dom j then
    ((η (ofMap (F.along i (toMap τ) hτ.1)) : ℤ) : ZMod 2) +
      h (F.frame i ⟨_, hτ.1 (stdSimplex.vertex 1)⟩) (F.frame j ⟨_, hτ.2 (stdSimplex.vertex 1)⟩)
        (F.root i j (toMap τ (stdSimplex.vertex 1)))
  else 0

variable {η h} {ψ : singularCochain X ℤ 2}

/-- The value on an edge in the sets. -/
theorem edgeParity_eq {i j : κ} {τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    {f : C(stdSimplex ℝ (Fin 2), X)} (hτ : toMap τ = f) (hi : ∀ t, f t ∈ F.dom i)
    (hj : ∀ t, f t ∈ F.dom j) {g : C(stdSimplex ℝ (Fin 2), S.Pairs)}
    (hg : ∀ t, g t = F.frame i ⟨f t, hi t⟩) {x : X} (hx : f (stdSimplex.vertex 1) = x)
    (hxi : x ∈ F.dom i) (hxj : x ∈ F.dom j) :
    F.edgeParity η h i j τ = ((η (ofMap g) : ℤ) : ZMod 2) +
      h (F.frame i ⟨x, hxi⟩) (F.frame j ⟨x, hxj⟩) (F.root i j x) := by
  subst hτ hx
  obtain rfl : g = F.along i (toMap τ) hi := ContinuousMap.ext hg
  exact dif_pos ⟨hi, hj⟩

/-- The parity of a multiple of a root by a sign. -/
theorem _root_.ComparisonTheorems.QuadraticLinking.IsParity.sign_mul (hh : IsParity S η h)
    {s s' : S.Pairs} {w : ℂ} (hw : IsRootedChange S s s' w) (e : ZMod 2) :
    h s s' ((-1) ^ e.val * w) = h s s' w + e := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by revert e; decide
  · simp
  · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_mul, hh.neg_eq hw]

/-- **The first Chern cocycle modulo two by rooted frames.** -/
theorem intCast_eq (hη : IsChernPrimitive S ψ η) (hh : IsParity S η h) (i j k : κ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)
    (hσ : ∀ t, toMap σ t ∈ F.dom i ∩ F.dom j ∩ F.dom k) :
    ((ψ σ : ℤ) : ZMod 2) =
      F.edgeParity η h j k ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) +
        F.edgeParity η h i k ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) +
        F.edgeParity η h i j ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) + F.sign i j k := by
  have hi : ∀ t, toMap σ t ∈ F.dom i := fun t => (hσ t).1.1
  have hj : ∀ t, toMap σ t ∈ F.dom j := fun t => (hσ t).1.2
  have hk : ∀ t, toMap σ t ∈ F.dom k := fun t => (hσ t).2
  let d : Fin 3 → C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)) := fun m =>
    ⟨stdSimplex.map m.succAbove, stdSimplex.continuous_map _⟩
  have hface : ∀ m, toMap ((TopCat.toSSet.obj (TopCat.of X)).δ m σ) = (toMap σ).comp (d m) :=
    fun m => ContinuousMap.ext fun t => toMap_δ_apply σ m t
  -- the cocycle on the simplex by the first frame
  have h1 := congrFun (hη.coboundary_eq (F.along i (toMap σ) hi) fun t =>
    (F.isRootedChange i j _ (hi t) (hj t)).1) (ofMap (ContinuousMap.id _))
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at h1
  have h2 : ψ σ = η (ofMap ((F.along i (toMap σ) hi).comp (d 0))) -
      η (ofMap ((F.along i (toMap σ) hi).comp (d 1))) +
      η (ofMap ((F.along i (toMap σ) hi).comp (d 2))) := by
    have h3 : singularCochainMap ℤ ℤ 2 ((pairPoint S).comp (F.along i (toMap σ) hi)) ψ
        (ofMap (ContinuousMap.id _)) = ψ σ := by
      refine congrArg ψ (ext_toMap fun t => ?_)
      exact F.proj_eq i ⟨toMap σ t, hi t⟩
    rw [← h3, ← h1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow, sub_eq_add_neg]
    rfl
  -- the change to the second frame along the edge without the first vertex
  have h4 := hh.sub_eq (F.along i (toMap σ) hi) (F.along j (toMap σ) hj)
    ⟨fun t => F.root i j (toMap σ t), (F.continuousOn_root i j).comp_continuous
      (toMap σ).continuous fun t => ⟨hi t, hj t⟩⟩
    (fun t => F.isRootedChange i j _ (hi t) (hj t)) (edgePath (ofMap (d 0)))
  have h5 : ∀ G : C(stdSimplex ℝ (Fin 3), S.Pairs),
      ofPath ((edgePath (ofMap (d 0))).map G.continuous) = ofMap (G.comp (d 0)) := fun G => by
    rw [← toSSet_map_ofPath, ofPath_edgePath]
    rfl
  rw [h5, h5, toMap_ofMap] at h4
  have v₁ : d 0 (stdSimplex.vertex 1) = stdSimplex.vertex 2 := stdSimplex.map_vertex _ _
  have v₂ : d 0 (stdSimplex.vertex 0) = stdSimplex.vertex 1 := stdSimplex.map_vertex _ _
  have v₃ : d 1 (stdSimplex.vertex 1) = stdSimplex.vertex 2 := stdSimplex.map_vertex _ _
  have v₄ : d 2 (stdSimplex.vertex 1) = stdSimplex.vertex 1 := stdSimplex.map_vertex _ _
  rw [v₁, v₂] at h4
  rw [F.edgeParity_eq (hface 0) (fun t => hj (d 0 t)) (fun t => hk (d 0 t))
      (g := (F.along j (toMap σ) hj).comp (d 0)) (fun _ => rfl) (congrArg (toMap σ) v₁) (hj _)
      (hk _),
    F.edgeParity_eq (hface 1) (fun t => hi (d 1 t)) (fun t => hk (d 1 t))
      (g := (F.along i (toMap σ) hi).comp (d 1)) (fun _ => rfl) (congrArg (toMap σ) v₃) (hi _)
      (hk _),
    F.edgeParity_eq (hface 2) (fun t => hi (d 2 t)) (fun t => hj (d 2 t))
      (g := (F.along i (toMap σ) hi).comp (d 2)) (fun _ => rfl) (congrArg (toMap σ) v₄) (hi _)
      (hj _),
    h2]
  have h6 := hh.mul_eq (F.isRootedChange i j _ (hi (stdSimplex.vertex 2)) (hj _))
    (F.isRootedChange j k _ (hj _) (hk _))
  rw [F.root_mul i j k _ (hσ _), hh.sign_mul (F.isRootedChange i k _ (hi _) (hk _))] at h6
  have h7 : (2 : ZMod 2) = 0 := rfl
  push_cast at h4 ⊢
  change _ = h (F.frame i ⟨_, hi _⟩) (F.frame j ⟨_, hj _⟩) (F.root i j (toMap σ _)) -
    h (F.frame i ⟨_, hi _⟩) (F.frame j ⟨_, hj _⟩) (F.root i j (toMap σ _)) at h4
  linear_combination (norm := (ring_nf; simp only [h7, mul_zero, add_zero, sub_zero])) h4 + h6

end RootedFrames

end ComparisonTheorems.QuadraticLinking

end
