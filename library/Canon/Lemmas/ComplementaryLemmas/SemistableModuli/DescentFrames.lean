/-
Frames of the sections of one block.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameChange
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockSemistable

/-!
# Frames of the sections of one block

A frame in blocks of the sections of a twisted bundle gives a frame of the sections of each block.

## Main definitions

* `ComplementaryLemmas.SemistableModuli.toBlockPair`: the component of a pair of sections in a block.
* `ComplementaryLemmas.SemistableModuli.blockFrame`: the members of a frame in a block.

## Main results

* `ComplementaryLemmas.SemistableModuli.isFrame_blockFrame`: they are a frame.
-/

noncomputable section

open TensorProduct
open BundleQuotient
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ComplementaryLemmas.SemistableModuli

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} (D : Setting C H) (b : ℕ)
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- The component of a pair of sections in a block. -/
def toBlockPair : T.P₀.rows D.c × T.P₁.rows D.c →ₗ[k]
    T.P₀.rows (D.blockCoeff b) × T.P₁.rows (D.blockCoeff b) :=
  ((D.toBlock b T.P₀).restrictScalars k).prodMap ((D.toBlock b T.P₁).restrictScalars k)

/-- A pair of sections of a block as a pair of sections of the whole bundle. -/
def ofBlockPair : T.P₀.rows (D.blockCoeff b) × T.P₁.rows (D.blockCoeff b) →ₗ[k]
    T.P₀.rows D.c × T.P₁.rows D.c :=
  ((D.ofBlock b T.P₀).restrictScalars k).prodMap ((D.ofBlock b T.P₁).restrictScalars k)

variable {b}

theorem toBlockPair_ofBlockPair (x : T.P₀.rows (D.blockCoeff b) × T.P₁.rows (D.blockCoeff b)) :
    toBlockPair D b (ofBlockPair D b x) = x :=
  Prod.ext (D.toBlock_ofBlock b x.1) (D.toBlock_ofBlock b x.2)

theorem ofBlockPair_toBlockPair (x : T.P₀.rows D.c × T.P₁.rows D.c) :
    ofBlockPair D b (toBlockPair D b x) = D.component T b x :=
  Prod.ext (D.ofBlock_toBlock b x.1) (D.ofBlock_toBlock b x.2)

theorem toBlockPair_baseSMul (r : R) (x : T.P₀.rows D.c × T.P₁.rows D.c) :
    toBlockPair D b (T.baseSMul D.c r x) = T.baseSMul _ r (toBlockPair D b x) :=
  Prod.ext (map_smul (D.toBlock b T.P₀) _ _) (map_smul (D.toBlock b T.P₁) _ _)

theorem ofBlockPair_baseSMul (r : R)
    (x : T.P₀.rows (D.blockCoeff b) × T.P₁.rows (D.blockCoeff b)) :
    ofBlockPair D b (T.baseSMul _ r x) = T.baseSMul D.c r (ofBlockPair D b x) :=
  Prod.ext (map_smul (D.ofBlock b T.P₀) _ _) (map_smul (D.ofBlock b T.P₁) _ _)

theorem mapPair_toBlockPair {f : R →ₐ[k] R'} (φ : TwoChartTorsor.Hom f T T')
    (x : T.P₀.rows D.c × T.P₁.rows D.c) :
    φ.mapPair (toBlockPair D b x) = toBlockPair D b (φ.mapPair x) :=
  rfl

theorem cech_toBlockPair (m : ℤ) (x : T.P₀.rows D.c × T.P₁.rows D.c) :
    T.cech (D.blockCoeff b) m (toBlockPair D b x) = D.toBlock b T.P (T.cech D.c m x) :=
  rfl

theorem cech_ofBlockPair (m : ℤ) (x : T.P₀.rows (D.blockCoeff b) × T.P₁.rows (D.blockCoeff b)) :
    T.cech D.c m (ofBlockPair D b x) = D.ofBlock b T.P (T.cech (D.blockCoeff b) m x) := by
  simp only [TwoChartTorsor.cech, LinearMap.coe_mk, AddHom.coe_mk, ofBlockPair,
    LinearMap.prodMap_apply, LinearMap.coe_restrictScalars, D.mapRows_ofBlock, map_sub, map_smul]

variable {D}

/-- If the whole twisted bundle has no first cohomology, then the block has none. -/
theorem surjective_cech_blockCoeff {m : ℤ} (h : Function.Surjective (T.cech D.c m)) :
    Function.Surjective (T.cech (D.blockCoeff b) m) := fun z ↦ by
  obtain ⟨x, hx⟩ := h (D.ofBlock b T.P z)
  exact ⟨toBlockPair D b x, by rw [cech_toBlockPair, hx, D.toBlock_ofBlock]⟩

variable (D b)

/-- The members of a frame in a block. -/
def frameEquiv :
    Fin (Fintype.card {j // D.frameBlock j = b}) ≃ {j // D.frameBlock j = b} :=
  (Fintype.equivFin _).symm

/-- The members of a frame in a block as sections of the bundle of the block. -/
def blockFrame (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c)
    (s : Fin (Fintype.card {j // D.frameBlock j = b})) :
    T.P₀.rows (D.blockCoeff b) × T.P₁.rows (D.blockCoeff b) :=
  toBlockPair D b (w (frameEquiv D b s))

variable {D b}

/-- Sums over the members in a block. -/
theorem sum_frameEquiv {M : Type*} [AddCommMonoid M] {f : Fin D.a → M}
    (hf : ∀ i, D.frameBlock i ≠ b → f i = 0) : ∑ s, f (frameEquiv D b s) = ∑ i, f i := by
  rw [(frameEquiv D b).sum_comp fun i ↦ f i,
    ← Finset.sum_subtype (Finset.univ.filter (D.frameBlock · = b)) (by simp) f]
  exact Finset.sum_filter_of_ne fun i _ h ↦ by_contra fun hi ↦ h (hf i hi)

/-- **The members of a frame in a block are a frame** of the sections of the block. -/
theorem isFrame_blockFrame {m : ℤ} {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw : T.IsFrame D.c m w) (hw' : ∀ j, D.component T (D.frameBlock j) (w j) = w j) :
    T.IsFrame (D.blockCoeff b) m (blockFrame D b w) where
  mem s := by
    rw [LinearMap.mem_ker, blockFrame, cech_toBlockPair, LinearMap.mem_ker.1 (hw.mem _), map_zero]
  existsUnique x hx := by
    have hx' : ofBlockPair D b x ∈ T.sections D.c m := by
      rw [LinearMap.mem_ker, cech_ofBlockPair, LinearMap.mem_ker.1 hx, map_zero]
    obtain ⟨r, hr, hu⟩ := hw.existsUnique _ hx'
    have h₀ (i) (hi : D.frameBlock i ≠ b) : r i = 0 := by
      refine D.eq_zero_of_sum_baseSMul hw hw' (b := b) ?_ hi
      rw [hr, ← ofBlockPair_toBlockPair, toBlockPair_ofBlockPair]
    have hsum (r : Fin D.a → R) (hr : ∀ i, D.frameBlock i ≠ b → r i = 0) :
        ∑ s, T.baseSMul D.c (r (frameEquiv D b s)) (w (frameEquiv D b s)) =
          ∑ i, T.baseSMul D.c (r i) (w i) :=
      sum_frameEquiv (f := fun i ↦ T.baseSMul D.c (r i) (w i)) fun i hi ↦ by
        rw [hr i hi]
        simp [TwoChartTorsor.baseSMul, Prod.mk_zero_zero]
    refine ⟨fun s ↦ r (frameEquiv D b s), ?_, fun r' hr' ↦ ?_⟩
    · simp only [blockFrame, ← toBlockPair_baseSMul, ← map_sum]
      rw [hsum r h₀, hr, toBlockPair_ofBlockPair]
    · let r'' (i : Fin D.a) : R :=
        if h : D.frameBlock i = b then r' ((frameEquiv D b).symm ⟨i, h⟩) else 0
      have h₁ (s) : r'' (frameEquiv D b s) = r' s := by
        simp only [r'', (frameEquiv D b s).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
      have h₂ := hu r'' ((hsum r'' fun i hi ↦ dif_neg hi).symm.trans <| by
        rw [← show _ = x from hr', map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h₃ := hw' (frameEquiv D b s)
        rw [(frameEquiv D b s).2] at h₃
        rw [ofBlockPair_baseSMul, blockFrame, ofBlockPair_toBlockPair, h₃, h₁])
      exact funext fun s ↦ (h₁ s).symm.trans (congrFun h₂ _)

/-- The members in a block after a change of the frame in blocks. -/
theorem sum_blockFrame {w w' : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    {g : Matrix (Fin D.a) (Fin D.a) R} (hg : ∀ i j, D.frameBlock i ≠ D.frameBlock j → g i j = 0)
    (hw : ∀ j, ∑ i, T.baseSMul D.c (g i j) (w i) = w' j)
    (s : Fin (Fintype.card {j // D.frameBlock j = b})) :
    ∑ s', T.baseSMul _ (g (frameEquiv D b s') (frameEquiv D b s)) (blockFrame D b w s') =
      blockFrame D b w' s := by
  simp only [blockFrame, ← toBlockPair_baseSMul, ← map_sum, ← hw]
  rw [sum_frameEquiv (f := fun i ↦ T.baseSMul D.c (g i (frameEquiv D b s)) (w i)) fun i hi ↦ by
    rw [hg i _ fun e ↦ hi (e.trans (frameEquiv D b s).2)]
    simp [TwoChartTorsor.baseSMul, Prod.mk_zero_zero]]

end ComplementaryLemmas.SemistableModuli
