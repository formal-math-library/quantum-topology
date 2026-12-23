import Canon.CobordismSingularities.Structured.Proofs.Collar.WallPointsOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreStrata

/-!
# The doubles of the links of a datum over the classes of frames

A class of frames of the deepest bundle of a datum is a label, and the doubles of the strata of
the link over it are those of the fibre at that label.  These lie in one `ℝ^M` over compact sets of
labels and are banded over continuous families of labels, so a datum has banded links.

## Main definitions

* `CobordismSingularities.Collar.classBase X`: the label of a class of frames.

## Main results

* `CobordismSingularities.Collar.linkDoubleSet_ofShape`: the doubles over a class of frames.
* `CobordismSingularities.Collar.hasBandedLinks_ofShape`: a datum has banded links.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision
open CobordismSingularities.StrataSmoothing (doublePoints foldSeq)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The label of a class of frames of the deepest bundle. -/
def classBase : FrameClass (ofShape X.toStructuredShape) → X.topBundle.Base :=
  Quotient.lift
    (fun f : (ofShape X.toStructuredShape).Frame (Fin.last k).succ ↦ OrthonormalFrameB.proj f)
    fun f f' h ↦ by
      obtain ⟨g, rfl⟩ := h
      rfl

/-- The label of a class of frames depends continuously on it. -/
theorem continuous_classBase : Continuous (classBase X) :=
  continuous_quot_lift _ OrthonormalFrameB.continuous_proj

/-- **The doubles over a class of frames** are those of the fibre over its label. -/
theorem linkDoubleSet_ofShape (j : Fin (k + 1)) (b : FrameClass (ofShape X.toStructuredShape)) :
    linkDoubleSet (ofShape X.toStructuredShape) j b = doublePoints X j (classBase X b) := by
  ext e
  constructor
  · rintro ⟨f, rfl, r, -, -, hr⟩
    obtain ⟨b, v, -, hlink⟩ := hr 0
    refine ⟨_, hlink, Prod.ext rfl (Prod.ext rfl ?_)⟩
    simp
  · intro he
    induction b using Quotient.inductionOn with
    | h f =>
      have hX := X.isLink (Fin.last k) f
      obtain ⟨z, hz, hzq⟩ :=
        (Extend.mem_linkVectors_iff_slice hX (ExtSimplex.vertex 0) _).1 he
      obtain ⟨R, hR⟩ := Structured.Excision.exists_mem_fibreLink hX hz
      rw [show z.1.1.1 = foldSeq (k - (j : ℕ)) e from congrArg (fun y ↦ y.1.1) hzq] at hR
      exact ⟨f, rfl, R, hR⟩

/-- **A datum has banded links.** -/
theorem hasBandedLinks_ofShape : HasBandedLinks (ofShape X.toStructuredShape) where
  banded L hL := by
    obtain ⟨M, hM, hb⟩ :=
      StrataSmoothing.exists_nat_forall_doublePoints (hL.image (continuous_classBase X))
    refine ⟨M, hM, fun b hbL j e he q hq ↦ ?_, fun V _ _ _ D u hD hu hm ↦ ?_⟩
    · rw [linkDoubleSet_ofShape] at he
      obtain ⟨e', rfl⟩ := hb _ (mem_image_of_mem _ hbL) j e he
      exact dif_neg (not_lt.2 hq)
    · unfold linkFamily
      simp only [linkDoubleSet_ofShape]
      exact StrataSmoothing.exists_isBanded_doubles (u := classBase X ∘ u) hD
        ((continuous_classBase X).comp_continuousOn hu) hM
        fun s hs ↦ hb _ (mem_image_of_mem _ (hm hs))
  wall _ _ _ _ her _ _ hw := exists_link_of_mem_walls X her hw

end CobordismSingularities.Collar
