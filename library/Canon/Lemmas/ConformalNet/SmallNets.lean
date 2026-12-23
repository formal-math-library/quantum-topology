import Canon.ConformalNet.Net
import Canon.Lemmas.ConformalNet.EmbeddingOrientation
import Canon.Lemmas.VonNeumann.DiagonalTensor
import Canon.Lemmas.VonNeumann.Separability
import Canon.Lemmas.ConformalNet.EmbeddingEnds

/-!
# Small nets

Constant nets on `ℂ²`, used as examples and counterexamples.

## Main definitions

* `ConformalNet.SmallNets.transposeNet`: all operators, transposed by reversing embeddings.
* `ConformalNet.SmallNets.twoPointNet`, `exchangeNet`, `placedNet`: the diagonal operators with
  identity maps, exchanged by reversing embeddings, or exchanged by position.
* `ConformalNet.SmallNets.wideNet`: the scalars on a space that is not separable.
-/

noncomputable section

namespace ConformalNet.SmallNets

open VonNeumannAlgebra VonNeumannAlgebra.Plane

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The algebra of all operators on `ℂ²`. -/
def planeAlg : VonNeumannAlgCat.{0} := { space := Space, alg := allOperators Space }

/-- The transposition that a bit prescribes. -/
def transposePower : Bool → (Space →L[ℂ] Space) →ₗ[ℂ] (Space →L[ℂ] Space)
  | false => LinearMap.id
  | true => transpose

/-- It fixes the unit. -/
theorem transposePower_one : ∀ b, transposePower b 1 = 1
  | false => rfl
  | true => transpose_one

/-- It commutes with adjoints. -/
theorem transposePower_star : ∀ b x, transposePower b (star x) = star (transposePower b x)
  | false, _ => rfl
  | true, x => transpose_star x

/-- It does not increase the norm. -/
theorem norm_transposePower_le : ∀ b x, ‖transposePower b x‖ ≤ ‖x‖
  | false, _ => le_rfl
  | true, x => norm_transpose_le x

/-- Two transpositions compose. -/
theorem transposePower_transposePower : ∀ a b x,
    transposePower a (transposePower b x) = transposePower (xor a b) x
  | false, false, _ => rfl
  | false, true, _ => rfl
  | true, false, _ => rfl
  | true, true, x => transpose_transpose x

/-- It is injective. -/
theorem transposePower_injective (b : Bool) : Function.Injective (transposePower b) :=
  fun x y h => by
    have h' := congrArg (transposePower b) h
    simp only [transposePower_transposePower] at h'
    cases b <;> exact h'

/-- The same map on the elements of the algebra. -/
def transposeMap (b : Bool) : planeAlg.Elements →ₗ[ℂ] planeAlg.Elements where
  toFun x := ⟨transposePower b x.1, mem_allOperators (H := Space) _⟩
  map_add' x y := Subtype.ext (map_add (transposePower b) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (transposePower b) c x.1)

open scoped Classical in
/-- The bit that tells whether an embedding reverses the orientation. -/
def reverses {I J : Interval} (f : Interval.Emb I J) : Bool := decide ¬ f.IsPreserving

/-- The identity does not reverse. -/
theorem reverses_id (I : Interval) : reverses (Interval.Emb.id I) = false := by
  simp [reverses, Interval.Emb.isPreserving_id]

/-- Reversals compose. -/
theorem reverses_comp {I J K : Interval} (g : Interval.Emb J K) (f : Interval.Emb I J) :
    reverses (g.comp f) = xor (reverses g) (reverses f) := by
  by_cases hg : g.IsPreserving <;> by_cases hf : f.IsPreserving <;>
    simp [reverses, hg, hf, Interval.Emb.isPreserving_comp]

/-- An embedding that preserves the orientation does not reverse it. -/
theorem reverses_eq_false {I J : Interval} {f : Interval.Emb I J} (h : f.IsPreserving) :
    reverses f = false := by simp [reverses, h]

/-- An embedding that does not preserve the orientation reverses it. -/
theorem reverses_eq_true {I J : Interval} {f : Interval.Emb I J} (h : ¬ f.IsPreserving) :
    reverses f = true := by simp [reverses, h]

/-- All operators on `ℂ²` on every interval; reversing embeddings act by transposition. -/
def transposeNet : Net where
  alg _ := planeAlg
  map f := transposeMap (reverses f)
  map_one f := Subtype.ext (transposePower_one _)
  map_star f x := Subtype.ext (transposePower_star _ x.1)
  map_mul f h x y := by rw [reverses_eq_false h]; rfl
  map_mul_rev f h x y := by
    rw [reverses_eq_true h]
    exact Subtype.ext (transpose_mul x.1 y.1)
  map_normal f := isNormalMap_of_finiteDimensional (H := Space) (K := Space)
    ((transposePower (reverses f)).comp
      (allOperators Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
    fun x => norm_transposePower_le _ x.1
  map_injective f _ _ h := Subtype.ext (transposePower_injective _ (congrArg Subtype.val h))
  map_id I x := by rw [reverses_id]; rfl
  map_comp g f x := by
    rw [reverses_comp]
    exact Subtype.ext (transposePower_transposePower _ _ x.1).symm

/-- The diagonal operators on every interval, with entries exchanged as a function of embeddings
prescribes. -/
def diagNet (c : ∀ {I J : Interval}, Interval.Emb I J → Bool)
    (hid : ∀ I, c (Interval.Emb.id I) = false)
    (hcomp : ∀ {I J K : Interval} (g : Interval.Emb J K) (f : Interval.Emb I J),
      c (g.comp f) = xor (c g) (c f)) : Net where
  alg _ := { space := Space, alg := diag }
  map f := diagPower (c f)
  map_one f := diagPower_one _
  map_star f := diagPower_star _
  map_mul f _ := diagPower_mul _
  map_mul_rev f _ x y := (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x)
  map_normal f := isNormalMap_diagPower _
  map_injective f := diagPower_injective _
  map_id I x := by
    show diagPower (c (Interval.Emb.id I)) x = x
    rw [hid]
    rfl
  map_comp g f x := by
    show diagPower (c (g.comp f)) x = diagPower (c g) (diagPower (c f) x)
    rw [hcomp, diagPower_diagPower]

/-- The diagonal operators with identity maps. -/
def twoPointNet : Net := diagNet (fun _ => false) (fun _ => rfl) fun _ _ => rfl

/-- The diagonal operators, exchanged by the reversing embeddings. -/
def exchangeNet : Net := diagNet reverses reverses_id reverses_comp

/-- The diagonal operators, exchanged when exactly one of the intervals reaches past `1`. -/
def placedNet : Net :=
  diagNet (fun {I J} _ => xor (decide (1 < I.hi)) (decide (1 < J.hi))) (fun I => by simp)
    fun {I J K} _ _ => by
      by_cases hI : 1 < I.hi <;> by_cases hJ : 1 < J.hi <;> by_cases hK : 1 < K.hi <;>
        simp [hI, hJ, hK]

/-- Every bit exchanges the diagonal operators onto themselves. -/
theorem diagPower_surjective (b : Bool) : Function.Surjective (diagPower b) := fun y =>
  ⟨diagPower b y, by rw [diagPower_diagPower, Bool.xor_self]; rfl⟩

/-- The scalars on `ℓ²(ℝ)` with identity maps. -/
def wideNet : Net where
  alg _ := { space := lp (fun _ : ℝ => ℂ) 2, alg := scalarOperators _ }
  map _ := LinearMap.id
  map_one _ := rfl
  map_star _ _ := rfl
  map_mul _ _ _ _ := rfl
  map_mul_rev _ _ x y := by
    refine Subtype.ext ?_
    obtain ⟨c, hc⟩ := mem_scalarOperators.1 x.2
    show x.1 * y.1 = y.1 * x.1
    rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  map_normal _ := ⟨fun _ => le_rfl, fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

end ConformalNet.SmallNets

end
