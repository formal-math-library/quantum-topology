/-
An example net on the diagonal operators of the plane.
-/
import Canon.ConformalNet.Trivial
import Canon.Subfactor.GeneratedAlgebra
import Canon.Lemmas.ConformalNet.UnitMap
import Canon.Lemmas.VonNeumann.SmallAlgebras
import Canon.Lemmas.VonNeumann.Modular.StandardForm

/-!
# The exchange net

Every interval gets the diagonal operators on `ℂ²`; an embedding that reverses the orientation
exchanges the two entries. Locality and additivity hold, while the two actions on a standard form
do not extend to doubles, so this is an example on which defects can fail the vacuum sector axiom.

## Main definitions

* `ConformalNet.Exchange.net`: the net.

## Main results

* `ConformalNet.Exchange.nonempty_standardForm`: the algebra has a standard form.
* `VonNeumannAlgebra.StandardForm.right_eq_rep_of_comm`: the two actions of a commutative algebra
  agree.
-/

open VonNeumannAlgebra VonNeumannAlgebra.Plane

noncomputable section

namespace VonNeumannAlgebra.StandardForm

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- The two actions of a commutative algebra on a standard form agree. -/
theorem right_eq_rep_of_comm (S : StandardForm M) (hM : ∀ x y : M.toStarSubalgebra, x * y = y * x)
    (x : M.toStarSubalgebra) : (S.right x).unop = S.rep x :=
  S.right_of_mem_center x <| mem_commutant_iff.2 fun g hg =>
    congrArg Subtype.val (hM ⟨g, hg⟩ x)

end VonNeumannAlgebra.StandardForm

namespace ConformalNet.Exchange

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open scoped Classical in
/-- The bit that is set when a condition fails. -/
def bit (p : Prop) : Bool := decide ¬ p

/-- A condition that holds gives the bit unset. -/
theorem bit_of {p : Prop} (h : p) : bit p = false := by simp [bit, h]

/-- A condition that fails gives the bit set. -/
theorem bit_of_not {p : Prop} (h : ¬ p) : bit p = true := by simp [bit, h]

/-- Equivalences add bits. -/
theorem bit_iff {p q r : Prop} (h : r ↔ (p ↔ q)) : bit r = xor (bit p) (bit q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, h, hp, hq]

/-- The diagonal operators on `ℂ²`. -/
def alg : VonNeumannAlgCat.{0} := { space := Space, alg := diag }

/-- The element `diag(1, 0)`. -/
def firstElement : alg.Elements := ⟨first, first_mem_diag⟩

/-- The exchange moves `diag(1, 0)`. -/
theorem diagPower_firstElement_ne : diagPower true firstElement ≠ firstElement := fun h =>
  swap_first_ne (congrArg Subtype.val h)

/-- The diagonal operators on every interval, exchanged by the embeddings that reverse the
orientation. -/
def net : Net where
  alg _ := alg
  map f := diagPower (bit f.IsPreserving)
  map_one f := diagPower_one _
  map_star f := diagPower_star _
  map_mul f _ := diagPower_mul _
  map_mul_rev f _ x y := (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x)
  map_normal f := isNormalMap_diagPower _
  map_injective f := diagPower_injective _
  map_id I x := by
    show diagPower (bit (Interval.Emb.id I).IsPreserving) x = x
    rw [bit_of Interval.Emb.isPreserving_id]
    rfl
  map_comp g f x := by
    show diagPower (bit (g.comp f).IsPreserving) x = diagPower _ (diagPower _ x)
    rw [bit_iff (Interval.Emb.isPreserving_comp g f)]
    exact (diagPower_diagPower _ _ x).symm

/-- The diagonal operators have a standard form, on `ℂ²`. -/
theorem nonempty_standardForm : Nonempty (StandardForm alg.alg) := by
  refine nonempty_standardForm_of_cyclic_separating alg.alg
    (Ω := (WithLp.toLp 2 fun _ => 1 : Space)) (fun v => subset_closure
      ⟨op (Matrix.diagonal fun i => (show Space from v) i), mem_diag_iff.2 (by simp), ?_⟩)
    fun x hx h => ?_
  · show op _ (WithLp.toLp 2 fun _ => (1 : ℂ) : Space) = v
    ext i
    show (Matrix.diagonal _).mulVec (fun _ => 1) i = _
    rw [Matrix.mulVec_diagonal, mul_one]
  · change Space →L[ℂ] Space at x
    have hd := mem_diag_iff.1 hx
    change x (WithLp.toLp 2 fun _ => (1 : ℂ) : Space) = 0 at h
    show x = 0
    refine mat_injective ?_
    rw [mat_zero]
    have h' : ∀ i, ∑ j, mat x i j = 0 := fun i => by
      have he : op (mat x) (WithLp.toLp 2 fun _ => (1 : ℂ) : Space) = 0 := by rw [op_mat]; exact h
      have := congrArg (fun w : Space => w i) he
      change (mat x).mulVec (fun _ => 1) i = 0 at this
      simpa [Matrix.mulVec, dotProduct] using this
    have h0 := h' 0
    have h1 := h' 1
    rw [Fin.sum_univ_two, hd.1, add_zero] at h0
    rw [Fin.sum_univ_two, hd.2, zero_add] at h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd.1, hd.2, h0, h1]

/-- A generating set may be any set of elements that has all of them. -/
theorem isGeneratedBy_of_forall {M : VonNeumannAlgCat.{0}} {S : Set (M.space →L[ℂ] M.space)}
    (h₁ : ∀ z ∈ S, z ∈ M.alg) (h₂ : ∀ z ∈ M.alg, z ∈ S) : M.alg.IsGeneratedBy S :=
  ⟨h₁, fun _ hN z hz => hN (h₂ z hz)⟩

/-- Orientations of composites of bicoloured embeddings. -/
theorem isPreserving_comp_bi {I J K : BiInterval} (g : BiInterval.Emb J K)
    (f : BiInterval.Emb I J) :
    (g.comp f).IsPreserving ↔ (g.IsPreserving ↔ f.IsPreserving) := by
  simp only [BiInterval.Emb.IsPreserving]
  cases I.positive <;> cases J.positive <;> cases K.positive <;> simp

/-- Orientations of composites into the white part. -/
theorem isPreserving_white_comp {K L : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb L I)
    (f : Interval.Emb K L) : (g.comp f).IsPreserving ↔ (g.IsPreserving ↔ f.IsPreserving) := by
  simp only [BiInterval.WhiteEmb.IsPreserving, BiInterval.WhiteEmb.comp,
    Interval.Emb.isPreserving_comp]
  tauto

/-- Orientations of carried white embeddings. -/
theorem isPreserving_compWhite {K : Interval} {I J : BiInterval} (f : BiInterval.Emb I J)
    (g : BiInterval.WhiteEmb K I) :
    (f.compWhite g).IsPreserving ↔ (f.IsPreserving ↔ g.IsPreserving) := by
  simp only [BiInterval.WhiteEmb.IsPreserving, BiInterval.Emb.compWhite,
    Interval.Emb.isPreserving_comp, BiInterval.Emb.IsPreserving,
    iff_true_intro (show f.toEmb.IsPreserving from f.strictMono)]
  cases I.positive <;> cases J.positive <;> simp

end ConformalNet.Exchange

end
