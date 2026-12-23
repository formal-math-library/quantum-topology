import Canon.CobordismSingularities.Structured.Proofs.Excision.Encode
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeStrata

/-!
# A tuple is determined by its values

The representatives at the points of the strata of a tuple of bordisms with structured
singularities give back its graphs, as the combinations of their vectors, and the identifications
of its walls, read at these combinations.

## Main results

* `CobordismSingularities.Structured.Excision.eq_of_isRepAt_iff`: representatives determine a
  tuple.
* `CobordismSingularities.Structured.Excision.encMembers_injective`: members with values do.
-/

open Bundle Set HigherBord Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} {p p' : X.Tuple m K l}
  {β : Fin m}

/-- The frame part of components from `c` on. -/
theorem highPart_highBox (c : ℕ) (b : Fin (n - c) → ℝ) : highPart c (highBox c b) = b :=
  funext fun q ↦ (dif_pos (Nat.le_add_left c q)).trans
    (congrArg b (Fin.ext (Nat.add_sub_cancel _ _)))

/-- The representatives give back the graph. -/
theorem strata_subset_of_isRepAt {j : Fin (k + 1)}
    (h : ∀ q r, IsRepAt p β j q r → IsRepAt p' β j q r) : p.strata j β ⊆ p'.strata j β :=
  fun z hz ↦ by
    obtain ⟨r, hr⟩ := exists_isRepAt_of_mem hz
    exact ((h _ _ hr).mem_strata_iff z.1.2 z.2).2 ((hr.mem_strata_iff z.1.2 z.2).1 hz)

/-- The representatives give back the identifications of the walls. -/
theorem walls_subset_of_isRepAt {i : Fin k} {jj : Fin ((i : ℕ) + 1)}
    (h : ∀ q r, IsRepAt p β i.succ q r → IsRepAt p' β i.succ q r) :
    p.walls i jj β ⊆ p'.walls i jj β := by
  intro w hw
  obtain ⟨ι, hι, -⟩ := p.2.2.2.1 i jj β
  obtain ⟨x, ⟨zS, hS, zE, -, -, hx⟩, rfl⟩ := (Set.ext_iff.1 hι w).1 hw
  obtain ⟨r, hr⟩ := exists_isRepAt_of_mem hS
  obtain ⟨a, ha, -⟩ := (hr.mem_strata_iff zS.1.2 zS.2).1 hS
  subst hx
  let pt : ℕ → ℝ := (ι (zS.1, zE.1.1)).1 - zS.1.1.1
  let V : ℕ → ℝ := (ι (zS.1, zE.1.1)).2 - (frameComb (i.succ : ℕ) r.vec a).1
  have key : ∀ {p₀ : X.Tuple m K l}, IsRepAt p₀ β i.succ zS.1.1 r →
      (((zE.1.1.1, (zE.1.1.2, highBox (i.succ : ℕ) a)), (pt, V)) ∈ r.walls (jj : ℕ) ↔
        ((zS.1, zE.1.1), ι (zS.1, zE.1.1)) ∈ p₀.walls i jj β) := fun {p₀} hr₀ ↦ by
    have he : ((((zS.1.1, frameComb (i.succ : ℕ) r.vec
        (highPart (i.succ : ℕ) (highBox (i.succ : ℕ) a))), (zE.1.1.1, zE.1.1.2)),
        (zS.1.1.1 + pt, (frameComb (i.succ : ℕ) r.vec
          (highPart (i.succ : ℕ) (highBox (i.succ : ℕ) a))).1 + V)) : WallGraph n l) =
        ((zS.1, zE.1.1), ι (zS.1, zE.1.1)) := by
      rw [highPart_highBox]
      simp only [pt, V, ← ha, add_sub_cancel]
    rw [hr₀.mem_walls_iff]
    constructor
    · rintro ⟨jj', hjj, -, hw'⟩
      obtain rfl : jj' = jj := Fin.ext hjj
      exact he ▸ hw'
    · intro hw'
      exact ⟨jj, rfl, fun d hd ↦ dif_neg (show ¬((i.succ : ℕ) ≤ d) by rw [Fin.val_succ]; omega),
        he.symm ▸ hw'⟩
  exact (key (h _ _ hr)).1 ((key hr).2 hw)

/-- **Representatives determine a tuple.** -/
theorem eq_of_isRepAt_iff (hI : p.intervals = p'.intervals)
    (h : ∀ β j q r, IsRepAt p β j q r ↔ IsRepAt p' β j q r) : p = p' :=
  StructuredShape.Tuple.ext hI
    (fun j β ↦ (strata_subset_of_isRepAt fun q r ↦ (h β j q r).1).antisymm
      (strata_subset_of_isRepAt fun q r ↦ (h β j q r).2))
    fun i _ β ↦ (walls_subset_of_isRepAt fun q r ↦ (h β i.succ q r).1).antisymm
      (walls_subset_of_isRepAt fun q r ↦ (h β i.succ q r).2)

/-- Tuples with the same members have the same representatives. -/
theorem isRepAt_of_encMembers_eq (hk : k ≤ n) (h : encMembers hk p = encMembers hk p')
    {j : Fin (k + 1)} {q : TotalInf n l} {r : StratumRep (ofShape X) j}
    (hr : IsRepAt p β j q r) : IsRepAt p' β j q r := by
  have hmem : ((q.1, q.2.1), mkValue j r) ∈ memberStrata (encMembers hk p q.2.2) β :=
    (mem_memberStrata_encMembers (p := p) hk _ _).2 ⟨j, r, rfl, hr⟩
  rw [h] at hmem
  obtain ⟨j', r', hv, hr'⟩ := (mem_memberStrata_encMembers (p := p') hk _ _).1 hmem
  obtain rfl : j' = j := (congrArg Sigma.fst hv).symm
  obtain ⟨g, hg⟩ := mkValue_eq_iff.1 hv
  exact hg ▸ hr'.smul g

/-- **A tuple is determined by its members with values.** -/
theorem encMembers_injective (hk : k ≤ n) :
    Function.Injective (encMembers (X := X) (m := m) (K := K) (l := l) hk) := fun p p' h ↦ by
  have hf : encodeTuple hk p = encodeTuple hk p' := StablePBordTuple.toFamily_injective
    (ParamFamily.member_injective
      (congrArg (fun v ↦ fun s ↦ CobordismLow.FieldMember.base (v s)) h :))
  exact eq_of_isRepAt_iff (congrArg (fun t : StablePBordTuple n n m K l ↦ t.1.1) hf :)
    fun _ _ _ _ ↦ ⟨isRepAt_of_encMembers_eq hk h, isRepAt_of_encMembers_eq hk h.symm⟩

end CobordismSingularities.Structured.Excision
