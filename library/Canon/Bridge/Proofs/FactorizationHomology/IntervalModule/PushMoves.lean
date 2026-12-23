/-
Operations on the data of pushes that come from multiplying and attaching discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PushData
import Canon.FactorizationHomology.CollarCells
import Canon.FactorizationHomology.Coefficient

/-!
# Moves of the data of pushes

* `PushData.attachMix`: the data of the associativity isotopy of an attachment.
* `PushData.splitFirst`, `splitSecond`, `pushFirst`, `attachAfter`: what multiplying one of two
  discs, attaching a disc before, or attaching a disc afterwards does to data with two discs.
* `PushData.besidePlanes`: three planes multiplied along the isotopy of associativity, then
  attached.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap Disk2Op

/-- The maps of the first coordinate in the isotopy of associativity of planes. -/
def assocMap (t : I) (i : Fin 3) : IncreasingMap :=
  mix t ((![negExp, exp, .id] i).comp (![negExp, exp] (![0, 0, 1] i)))
    ((![IncreasingMap.id, negExp, exp] i).comp (![negExp, exp] (![0, 1, 1] i)))

theorem continuous_assocMap (i : Fin 3) :
    Continuous fun q : I × ℝ => assocMap q.1 i q.2 :=
  continuous_mix _ _

theorem assocMap_lt (t : I) {i i' : Fin 3} (h : i < i') (x y : ℝ) :
    assocMap t i x < assocMap t i' y := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
      (lt_mix (exp_comp_negExp_gt y) (negExp_comp_exp_gt y))
  · refine (mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
      (lt_of_le_of_lt ?_ (lt_mix (exp_pos y) (exp_comp_exp_gt y)))
    nlinarith
  · exact (mix_lt (exp_comp_negExp_lt x) (negExp_comp_exp_lt x)).trans
      (lt_mix (exp_pos y) (exp_comp_exp_gt y))

namespace PushData

variable {T : Type*} [TopologicalSpace T]

theorem disc_zero_lt_one (d : PushData 2) (x y : ℝ) : d.disc 0 x < d.disc 1 y :=
  d.disc_lt 0 1 (by decide) x y

/-- The data of the associativity isotopy of an attachment. -/
def attachMix (t : I) : PushData 2 where
  base := mix t squeeze (squeeze.comp squeeze)
  fixes := fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t
  disc := ![mix t (negExp.comp beyond) (beyond.comp squeeze), mix t (exp.comp beyond) beyond]
  base_lt i x y := by
    fin_cases i
    · exact (Mfld2Op.attachAssoc_lt t x y).1
    · exact (Mfld2Op.attachAssoc_lt t x 0).1.trans (Mfld2Op.attachAssoc_lt t 0 y).2
  disc_lt i j h x y := by
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    exact (Mfld2Op.attachAssoc_lt t x y).2

theorem continuous_attachMix : Continuous attachMix :=
  continuous_of_apply (continuous_mix _ _) fun i => by fin_cases i <;> exact continuous_mix _ _

/-- The first of two discs split into two. -/
def splitFirst (d : PushData 2) : PushData 3 where
  base := d.base
  fixes := d.fixes
  disc := ![negExp.comp (d.disc 0), exp.comp (d.disc 0), d.disc 1]
  base_lt i x y := by fin_cases i <;> exact d.base_lt _ _ _
  disc_lt i j h x y := by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (d.disc 0).strictMono ((negExp_neg x).trans (exp_pos y))
    · exact d.disc_zero_lt_one _ _
    · exact d.disc_zero_lt_one _ _

/-- The second of two discs split into two. -/
def splitSecond (d : PushData 2) : PushData 3 where
  base := d.base
  fixes := d.fixes
  disc := ![d.disc 0, negExp.comp (d.disc 1), exp.comp (d.disc 1)]
  base_lt i x y := by fin_cases i <;> exact d.base_lt _ _ _
  disc_lt i j h x y := by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact d.disc_zero_lt_one _ _
    · exact d.disc_zero_lt_one _ _
    · exact (d.disc 1).strictMono ((negExp_neg x).trans (exp_pos y))

/-- A disc attached before the two. -/
def pushFirst (d : PushData 2) : PushData 3 where
  base := squeeze.comp d.base
  fixes := fixesNonpos_squeeze.comp d.fixes
  disc := ![beyond.comp d.base, d.disc 0, d.disc 1]
  base_lt i x y := by
    fin_cases i
    · exact d.base.strictMono (squeeze_lt_beyond x y)
    · exact d.base_lt 0 _ _
    · exact d.base_lt 1 _ _
  disc_lt i j h x y := by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact d.base_lt 0 _ _
    · exact d.base_lt 1 _ _
    · exact d.disc_zero_lt_one _ _

/-- A disc attached after the two. -/
def attachAfter (d : PushData 2) : PushData 3 where
  base := d.base.comp squeeze
  fixes := d.fixes.comp fixesNonpos_squeeze
  disc := ![(d.disc 0).comp squeeze, (d.disc 1).comp squeeze, beyond]
  base_lt i x y := by
    fin_cases i
    · exact squeeze.strictMono (d.base_lt 0 x y)
    · exact squeeze.strictMono (d.base_lt 1 x y)
    · exact squeeze_lt_beyond _ _
  disc_lt i j h x y := by
    rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact squeeze.strictMono (d.disc_zero_lt_one x y)
    · exact squeeze_lt_beyond _ _
    · exact squeeze_lt_beyond _ _

/-- The three planes of the isotopy of associativity, attached. -/
def besidePlanes (t : I) : PushData 3 where
  base := squeeze
  fixes := fixesNonpos_squeeze
  disc i := (assocMap t i).comp beyond
  base_lt _ x _ := squeeze_lt_beyond x _
  disc_lt _ _ h x y := beyond.strictMono (assocMap_lt t h x y)

theorem continuous_precomp {φ : T × ℝ → ℝ} (hφ : Continuous φ) (a : IncreasingMap) :
    Continuous fun q : T × ℝ => φ (q.1, a q.2) :=
  hφ.comp (continuous_fst.prodMk (a.contDiff.continuous.comp continuous_snd))

theorem continuous_splitFirst : Continuous splitFirst :=
  continuous_of_apply (φ := splitFirst) (continuous_base_apply (φ := id) continuous_id) fun i => by
    fin_cases i
    · exact continuous_precomp (continuous_disc_apply continuous_id 0) negExp
    · exact continuous_precomp (continuous_disc_apply continuous_id 0) exp
    · exact continuous_disc_apply continuous_id 1

theorem continuous_splitSecond : Continuous splitSecond :=
  continuous_of_apply (φ := splitSecond) (continuous_base_apply (φ := id) continuous_id) fun i => by
    fin_cases i
    · exact continuous_disc_apply continuous_id 0
    · exact continuous_precomp (continuous_disc_apply continuous_id 1) negExp
    · exact continuous_precomp (continuous_disc_apply continuous_id 1) exp

theorem continuous_pushFirst : Continuous pushFirst :=
  continuous_of_apply (continuous_precomp (continuous_base_apply continuous_id) squeeze)
    fun i => by
      fin_cases i
      · exact continuous_precomp (continuous_base_apply continuous_id) beyond
      · exact continuous_disc_apply continuous_id 0
      · exact continuous_disc_apply continuous_id 1

theorem continuous_attachAfter : Continuous attachAfter :=
  continuous_of_apply (squeeze.contDiff.continuous.comp (continuous_base_apply continuous_id))
    fun i => by
      fin_cases i
      · exact squeeze.contDiff.continuous.comp (continuous_disc_apply continuous_id 0)
      · exact squeeze.contDiff.continuous.comp (continuous_disc_apply continuous_id 1)
      · exact beyond.contDiff.continuous.comp continuous_snd

theorem continuous_besidePlanes : Continuous besidePlanes :=
  continuous_of_apply (squeeze.contDiff.continuous.comp continuous_snd) fun i =>
    beyond.contDiff.continuous.comp (continuous_assocMap i)

end PushData

end FactorizationHomology.Bridge

end
