import Canon.CobordismSingularities.Link
import Canon.Lemmas.CobordismSingularities.InclusionImage

/-!
# Links as the links of framed data without singular points

A link of any framed singularity datum that has no singular point, one label on its regular part
and radial coordinates `1` is a `CobordismSingularities.Link`, and a `Link` is determined by the
datum it gives.  So links are exactly the fibres `p⁻¹ x` of framed data with one kind of
singularity.

## Main results

* `CobordismSingularities.SingularityDatum.exists_link_eq`: such a link comes from a `Link`.
* `CobordismSingularities.Link.ext_of_datum_link`: a `Link` is determined by its datum.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n k : ℕ}

/-- The sequence with `c` in front determines the rest. -/
theorem prefixInf_injective (k : ℕ) (c : ℝ) : Function.Injective (prefixInf k c) := fun v w h =>
  funext fun p => by simpa [prefixInf] using congrFun h (k + p)

/-- A framed triple is determined by its image among the regular triples of a datum. -/
theorem SingularityDatum.baseGraph_injective (X : SingularityDatum n k) (x : X.Label 0) :
    Function.Injective (X.baseGraph x) := fun z w h => by
  refine Prod.ext (Prod.ext (Prod.ext (prefixInf_injective k 1 ?_) ?_)
    (Prod.ext (prefixInf_injective k 0 ?_) ?_)) ?_
  · exact congrArg (fun u => u.1.1.1) h
  · exact congrArg (fun u => u.1.1.2) h
  · exact congrArg (fun u => u.1.2.1) h
  · exact congrArg (fun u => u.1.2.2) h
  · exact TotalSpace.ext rfl (heq_of_eq (congrArg (fun u => u.2.snd) h :))

/-- A link of a datum without singular points, with one label and radial coordinates `1`, is the
image of a `Link` under the inclusion of the framed triples. -/
theorem SingularityDatum.exists_link_eq (X : SingularityDatum n k) (i : Fin k)
    (x : X.Label i.succ) (x₀ : X.Label 0)
    (h : ∀ (j : Fin ((i : ℕ) + 1)), ∀ z ∈ X.link i x j,
      (j : ℕ) = 0 ∧ HEq z.2.proj.ofTopology x₀ ∧ ∀ p < (i : ℕ), z.1.1.1 p = 1) :
    ∃ Y : Link n ⟨i, i.isLt.trans_le X.length_le⟩,
      (∀ j : Fin (i : ℕ), X.link i x j.succ = ∅) ∧
      X.link i x 0 = (fun w => (((prefixInf i 1 w.1.1.1, w.1.1.2),
          (prefixInf i 0 w.1.2.1, w.1.2.2)), ⟨WithTopology.toTopology ⊥ x₀, w.2.snd⟩)) ''
        Y.cell.1.2 (0 : Fin 1) := by
  let X' : SingularityDatum n i :=
    { length_le := i.isLt.le.trans X.length_le
      Label := fun j => X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))
      link := fun a y => X.link (a.castLE i.isLt.le) y
      isLink := fun a y => X.isLink (a.castLE i.isLt.le) y }
  let x' : X'.Label 0 := x₀
  let p : ((X'.bord.obj (1 : ℕ)).obj (op (morphismIndex n i))).obj (op ⦋0⦌) :=
    ⟨(linkIntervals n i, fun j _ => X.link i x j),
      SingularityShape.IsLink.isTuple X.toShape X.length_le X.isLink i x⟩
  obtain ⟨q, hq⟩ := (X'.exists_baseInclusion_eq_iff x' p).2 fun j β z hz => h j z hz
  obtain ⟨hI, h0, hs⟩ := X'.baseInclusion_graphs x' _ q
  rw [hq] at hI h0 hs
  have e : X.link i x 0 = X'.baseGraph x' '' q.1.2 (0 : Fin 1) :=
    congrFun h0 (0 : Fin 1)
  have mem : ∀ w ∈ q.1.2 (0 : Fin 1), X'.baseGraph x' w ∈ X.link i x 0 := fun w hw =>
    e.symm ▸ ⟨w, hw, rfl⟩
  refine ⟨⟨q, hI.symm, fun w hw d hd => ((X.isLink i x).2 0 _ (mem w hw)).1 d hd,
    fun w hw t ht hbox => ?_⟩, fun j => hs j 0, e⟩
  have hm := ((X.isLink i x).2 0 _ (mem w hw)).2 t ht hbox
  obtain ⟨w', hw', he⟩ := (Set.ext_iff.1 e _).1 hm
  obtain rfl : w' = _ := X'.baseGraph_injective x' (a₂ := ((((w.1.1.1, (t, w.1.1.2.2)), w.1.2),
    w.2))) he
  exact hw'

/-- Two links that give their one-singularity data the same link are equal. -/
theorem Link.ext_of_datum_link {i : Fin n} {Y Y' : Link n i}
    (h : Y.datum.link (Fin.last i.val) Y.singularLabel 0 =
      Y'.datum.link (Fin.last i.val) Y.singularLabel 0) : Y = Y' := by
  have e : ∀ Z : Link n i, Z.datum.link (Fin.last i.val) Y.singularLabel 0 =
      (Link.baseDatum i).baseGraph (Link.regularLabel i.val) '' Z.cell.1.2 (0 : Fin 1) :=
    fun Z => congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum i)
      (Link.regularLabel i.val) _ Z.cell).2.1 0
  rw [e Y, e Y'] at h
  have hG := Set.image_injective.2 (SingularityDatum.baseGraph_injective _ _) h
  have hc : Y.cell = Y'.cell :=
    Subtype.ext (Prod.ext (Y.intervals_eq.trans Y'.intervals_eq.symm) (funext fun β => by
      obtain rfl : β = (0 : Fin 1) := Fin.fin_one_eq_zero β
      exact hG))
  cases Y
  cases Y'
  cases hc
  rfl

end CobordismSingularities
