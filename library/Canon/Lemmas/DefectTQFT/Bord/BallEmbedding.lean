/-
Embeddings of the ball on a decorated sphere into itself, and what they leave of it.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.ProductCoordinates
import Canon.Lemmas.DefectTQFT.Bord.StratifiedEmbedding

/-!
# Embeddings of balls on decorated spheres

The closed unit ball on a decorated sphere is the cone on the sphere, as a decorated stratified
space without a label for its apex.  It is embedded into itself by maps that are defined on a
slightly larger open ball and keep the strata.  What is left of the ball is a bordism from the
sphere to itself, whose incoming end is read through the embedding.

## Main definitions

* `DefectTQFT.StratifiedComplex.cone`, `DefectTQFT.StratifiedComplex.coneCoordinates`
* `DefectTQFT.BallEmbedding`: embeddings of the ball into itself.
* `DefectTQFT.BallEmbedding.IsRest`: the bordism is what is left of the ball.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The points of the cone on `S` whose distance from the apex lies in `J`: the multiples of the
points of the realisation of `S` by the numbers in `J` that are not negative. -/
def cone (S : StratifiedComplex L c) (J : Set ℝ) : Set (ℕ → ℝ) :=
  {y | ∃ x : S.Space, ∃ t ∈ J, 0 ≤ t ∧ t • x.1 = y}

variable {S : StratifiedComplex L c} {J : Set ℝ}

theorem eq_zero_of_mem_cone {y : ℕ → ℝ} (hy : y ∈ S.cone J) {v : ℕ} (hv : v ∉ S.vertexFinset) :
    y v = 0 := by
  obtain ⟨x, t, -, -, rfl⟩ := hy
  simp [x.2.2.1 v hv]

theorem nonneg_of_mem_cone {y : ℕ → ℝ} (hy : y ∈ S.cone J) (v : ℕ) : 0 ≤ y v := by
  obtain ⟨x, t, -, ht, rfl⟩ := hy
  exact mul_nonneg ht (x.2.1 v)

/-- The cone on `S` as a stratified space.  Its strata are the products of those of `S` with the
distance from the apex, oriented in this order; the apex has no label. -/
def coneCoordinates (S : StratifiedComplex L (c + 1)) (J : Set ℝ) :
    Coordinates L c (S.cone J) where
  val y := Function.update y.1 S.nextVertex 1
  isEmbedding := by
    have hg : Continuous fun w : ℕ → ℝ => Function.update w S.nextVertex 0 :=
      continuous_id.update _ continuous_const
    refine .of_comp (continuous_subtype_val.update _ continuous_const) hg ?_
    convert IsEmbedding.subtypeVal using 1
    funext y
    rw [Function.comp_apply, Function.update_idem, Function.update_eq_self_iff,
      eq_zero_of_mem_cone y.2 S.nextVertex_notMem]
  nonneg y v := by
    by_cases hv : v = S.nextVertex
    · simp [hv]
    · simpa [hv] using nonneg_of_mem_cone y.2 v
  vertices := insert S.nextVertex S.vertexFinset
  val_eq_zero y v hv := by
    rw [Finset.mem_insert, not_or] at hv
    rw [Function.update_of_ne hv.1, eq_zero_of_mem_cone y.2 hv.2]
  weight := LinearMap.proj S.nextVertex
  weight_val y := by simp
  label y := S.label (S.support y.1)
  card_le y s σ hσ hs := by
    have h1 := S.card_le hσ
    have h2 : s ⊆ insert S.nextVertex (S.support y.1) := fun v hv => by
      by_cases hv' : v = S.nextVertex
      · exact hv' ▸ Finset.mem_insert_self _ _
      · have := hs v hv
        rw [Function.update_of_ne hv'] at this
        exact Finset.mem_insert_of_mem
          (mem_support.2 ⟨not_not.1 fun h => this (eq_zero_of_mem_cone y.2 h), this⟩)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
    omega
  orient s := -S.orient (s.erase S.nextVertex)

end StratifiedComplex

/-- An embedding of the ball on the sphere `S` into itself.  It is defined on an open ball that is
slightly larger, and it is an isomorphism onto its image as a map of labelled, oriented stratified
spaces.  So it fixes the apex, the only point without a label. -/
structure BallEmbedding {n c : ℕ} {L : Fin (n + 1) → Type u} (S : StratifiedComplex L (c + 1)) where
  /-- The open ball has the radius `1 + ε`. -/
  ε : ℝ
  ε_pos : 0 < ε
  /-- The embedding. -/
  toFun : S.cone (Iio (1 + ε)) → S.cone (Iic 1)
  isStratifiedEmbedding :
    (S.coneCoordinates _).IsStratifiedEmbedding (S.coneCoordinates _) toFun

variable {n : ℕ} {D : DefectData.{u} n} {S : DefectObj D}

/-- The bordism `W` is what is left of the ball on `S` when the image of its interior under `f` is
removed.  The outgoing end is the boundary of the ball, and the incoming end is read through `f`. -/
def BallEmbedding.IsRest (f : BallEmbedding S.complex) (W : DefectBordism S S) : Prop :=
  ∃ h : W.complex.Space → S.complex.cone (Iic 1),
    W.complex.coordinates.IsStratifiedEmbedding (S.complex.coneCoordinates _) h ∧
    range h = (f.toFun '' {y | y.1 ∈ S.complex.cone (Iio 1)})ᶜ ∧
    (∀ (x : S.complex.Space) (z : W.complex.Space),
      z.1 = markPoint W.outMap S.complex.vertexFinset x.1 → (h z).1 = x.1) ∧
    ∀ (x : S.complex.Space) (z : W.complex.Space) y,
      z.1 = markPoint W.inMap S.complex.vertexFinset x.1 → y.1 = x.1 → h z = f.toFun y

end DefectTQFT
