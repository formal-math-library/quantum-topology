import Canon.Bridge.Proofs.ShadowStateSum.Regions
import Canon.Bridge.Proofs.ShadowStateSum.RowBlocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.FramingChange

/-!
# The weighted sum of the used word of a row

In the data of a row whose last pairs use the two middle strands in opposite directions, these
pairs are joints of two strands. So the weighted sum of a diagram of the link of the used word,
with the framings of the data in place of the blackboard ones, is a sum over the colours of the
classes of components that the pairs join: each component weighs its colour by the twist scalar to
the change of its framing.

## Main definitions

* `Canon.ShadowRow.RowData.threeEnds`, `Canon.ShadowRow.RowData.doublePair`: the other bundles and
  the components joined by the last pairs.
* `Canon.ShadowRow.RowData.regionBlock`: a block in the colours of the regions.

## Main results

* `Canon.ShadowRow.RowData.sum_weight_mul_eval_usedWord`
* `Canon.ShadowRow.RowData.colouringSum_usedWord_of_framings`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow.RowData

open SlicedTangle StateSum
open ChainMail (closeRow)

universe u v w

variable {ν σ₃ σ₂ τ : Type} (R : RowData ν (σ₃ ⊕ σ₂) τ)

/-- The bundles of the pairs other than the last. -/
def threeEnds (c : σ₃) : List (TangleEnd τ) := R.ends (.inl c)

/-- The two components joined by a pair on the middle strands. -/
def doublePair (c : σ₂) : τ × τ := (R.label (.inr c, 1), R.label (.inr c, 2))

variable (hslots : ∀ c, R.slots (.inr c) = {1, 2})
  (hdir : ∀ c, R.dir (.inr c) 2 = !R.dir (.inr c) 1)

include hslots hdir in
/-- The bundles, with two strands at the last pairs. -/
theorem ends_eq_rowEnds :
    R.ends = rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1 := by
  funext x
  obtain c | c := x
  · rfl
  · have h : (List.finRange 4).filter (· ∈ ({1, 2} : Finset (Fin 4))) = [1, 2] := by decide
    simp only [ends, rowEnds, Sum.elim_inr, doublePair, hslots, h]
    simp [hdir]

/-- A block on the bundles with two strands at the last pairs. -/
def doubleBlock (ξ : ν) : SlicedTangle τ (NoCoupon τ) []
    ((R.blockSides ξ).flatMap
      (sideEnds (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1))) :=
  (R.block ξ).copy rfl (by rw [R.ends_eq_rowEnds hslots hdir])

variable {C : Type u} {Q : Type} (region : τ → Q)

/-- A block in the colours of the regions. -/
def regionBlock (col : Q → C) (ξ : ν) :
    SlicedTangle C (NoCoupon C) [] ((R.blockSides ξ).flatMap
      (sideEnds (newEnds (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1)
        fun e => col (region e)))) :=
  newBlock (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1) R.blockSides
    (fun e => col (region e)) (R.doubleBlock hslots hdir) ξ

variable {k : Type w} [Field k] [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]
  [Fintype ν] [Fintype σ₃] [DecidableEq σ₃] [Fintype σ₂] [DecidableEq σ₂] [Fintype τ]
  [Fintype Q] [DecidableEq Q]
  (hpair : ∀ c, region (R.doublePair c).1 = region (R.doublePair c).2)

open Classical in
/-- **The weighted sum of the used word** as a sum over the colours of the regions. -/
theorem sum_weight_mul_eval_usedWord (wt : τ → SimpleClass C → k)
    (hsurj : Function.Surjective region)
    (hregion : ∀ e e', region e = region e' →
      Relation.EqvGen (fun a a' => ∃ c, R.doublePair c = (a, a')) e e')
    {m : ℕ} (ec : τ → Fin m) (dc : σ₃ ⊕ σ₂ → Fin m) (hb : Function.Bijective (Sum.elim ec dc))
    {ι : (Q → SimpleClass C) → σ₃ → Type*} [∀ φ c, Fintype (ι φ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ φ c, Module.Basis (ι φ c) k (𝟙_ C ⟶ endsObject (fun X : C => X)
        (regionEnds R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region φ (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ f : Fin m → SimpleClass C, (∏ i, qdim k (f i).rep) * (∏ e, wt e (f (ec e))) *
        endScalar k (X := 𝟙_ C) ((R.usedWord ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
          (fun i => (f i).rep) (noCouponMap fun i => (f i).rep)) =
      sphericalDim k C ^ Fintype.card (σ₃ ⊕ σ₂) * ∑ φ : Q → SimpleClass C,
        (∏ Y, qdim k (φ Y).rep ^ (((Finset.univ.filter fun e => region e = Y).card : ℤ) -
            (Finset.univ.filter fun c => region (R.doublePair c).1 = Y).card)) *
          (∏ e, wt e (φ (region e))) *
          ∑ p : ∀ c, ι φ c, ∏ ξ, endScalar k (X := 𝟙_ C)
            ((R.regionBlock hslots hdir region (fun Y => (φ Y).rep) ξ).eval
                (fun X => X) (noCouponMap fun X : C => X) ≫
              closeRow (fun X => X)
                (sideEnds (regionEnds R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region φ))
                (regionFunctional R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region hpair
                  φ (fun c => traceDual (b φ c) (p c)) (fun c => b φ c (p c)))
                (R.blockSides ξ)) := by
  have e : (R.usedWord ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) =
      word (newEnds (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1) ec) R.blockSides
        (newBlock (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1) R.blockSides ec
          (R.doubleBlock hslots hdir)) dc R.blockRow_perm_capRow :=
    word_congr R.blockSides (ends₁ := newEnds R.ends ec)
      (ends₂ := newEnds (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1) ec)
      (block₁ := newBlock R.ends R.blockSides ec R.block)
      (block₂ := newBlock (rowEnds R.threeEnds R.doublePair fun c => R.dir (.inr c) 1) R.blockSides
        ec (R.doubleBlock hslots hdir))
      (by rw [← R.ends_eq_rowEnds hslots hdir]) (fun _ => rfl) dc _
  rw [e]
  exact sum_weight_mul_eval_word_regions R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1)
    R.blockSides (R.doubleBlock hslots hdir) region hpair wt hsurj hregion ec dc hb
    R.blockRow_perm_capRow b

open Classical in
/-- **The weighted sum of the link of the used word in the framings of the data** as a sum over
the colours of the regions. -/
theorem colouringSum_usedWord_of_framings (hsurj : Function.Surjective region)
    (hregion : ∀ e e', region e = region e' →
      Relation.EqvGen (fun a a' => ∃ c, R.doublePair c = (a, a')) e e')
    {M : Link} (ec : τ → Fin M.numComponents) (dc : σ₃ ⊕ σ₂ → Fin M.numComponents)
    (hb : Function.Bijective (Sum.elim ec dc))
    {φ₀ φ₁ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {h₀ : ∀ i, IsFraming (M.curve i) (φ₀ i)} {h₁ : ∀ i, IsFraming (M.curve i) (φ₁ i)}
    (hword : IsNumberedDiagram (F := ⟨M, φ₀, h₀⟩) (R.usedWord ec dc))
    (hframing : ∀ e, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (ec e) -
      (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (ec e) = R.framing e)
    (hmeridian : ∀ c, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (dc c) =
      (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (dc c))
    {n : ℕ} {d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []} (hd : d.IsComponentLabelled)
    (hrep : d.linkDiagram.RepresentsFramed ⟨M, φ₁, h₁⟩)
    {ι : (Q → SimpleClass C) → σ₃ → Type*} [∀ φ c, Fintype (ι φ c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ φ c, Module.Basis (ι φ c) k (𝟙_ C ⟶ endsObject (fun X : C => X)
        (regionEnds R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region φ (.inl c)))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    colouringSum k C d hd =
      sphericalDim k C ^ Fintype.card (σ₃ ⊕ σ₂) * ∑ φ : Q → SimpleClass C,
        (∏ Y, qdim k (φ Y).rep ^ (((Finset.univ.filter fun e => region e = Y).card : ℤ) -
            (Finset.univ.filter fun c => region (R.doublePair c).1 = Y).card)) *
          (∏ e, twistScalar k (φ (region e)).rep ^ R.framing e) *
          ∑ p : ∀ c, ι φ c, ∏ ξ, endScalar k (X := 𝟙_ C)
            ((R.regionBlock hslots hdir region (fun Y => (φ Y).rep) ξ).eval
                (fun X => X) (noCouponMap fun X : C => X) ≫
              closeRow (fun X => X)
                (sideEnds (regionEnds R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region φ))
                (regionFunctional R.threeEnds R.doublePair (fun c => R.dir (.inr c) 1) region hpair
                  φ (fun c => traceDual (b φ c) (p c)) (fun c => b φ c (p c)))
                (R.blockSides ξ)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  obtain ⟨s, hs⟩ := hd.exists_isNumberedDiagram hrep
  rw [← colouringSum_colourStrands k C s d hd hs.isComponentLabelled,
    colouringSum_eq_sum_of_framings hword hs hs.isComponentLabelled,
    ← R.sum_weight_mul_eval_usedWord hslots hdir region hpair
      (fun e a => twistScalar k a.rep ^ R.framing e) hsurj hregion ec dc hb b]
  refine Finset.sum_congr (by ext; simp) fun f _ => congrArg (_ * · * _) ?_
  rw [← Fintype.prod_equiv (Equiv.ofBijective _ hb) _ _ fun x => rfl, Fintype.prod_sum_type]
  simp [hframing, hmeridian]

end Canon.ShadowRow.RowData
