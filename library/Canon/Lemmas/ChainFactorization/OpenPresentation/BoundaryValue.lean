/-
The value of the boundary of a cell.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscBoundary
import Canon.Lemmas.ChainFactorization.OpenPresentation.Renaming
import Canon.Lemmas.ChainFactorization.OpenPresentation.SplitPhases

/-!
# The value of the boundary

The boundary of every disc functional is the sum over the ways a block of slots leaves for a new
disc at a node, so the commutator of the differentials with the value of a cell is the value of
the terms of its boundary.

## Main results

* `CellList.IsNodal.d_value_splitList`: for slots from `2` on.
* `CellList.IsNodal.d_value`: for all cells, with the terms of their boundary.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim}

namespace UnitalExtendedCalabiYau

/-- A last absorber, acting first. -/
theorem Absorber.absorb_snoc {ι : Type*} {lab : ι → L × L} (fs : List (Absorber Φ lab))
    (f : Absorber Φ lab) {S : List ι} (hN : (S ++ absorbed (fs ++ [f])).Nodup)
    (x : Φ.obj ((S ++ absorbed (fs ++ [f])).map lab)) :
    absorb (fs ++ [f]) S x = absorb fs S (f.app (S ++ absorbed fs)
      (Φ.relabel lab (S ++ absorbed (fs ++ [f])) ((S ++ absorbed fs) ++ f.tags) x)) := by
  rw [absorb_append fs [f] hN]
  refine congrArg _ ?_
  show f.app _ (Φ.relabel lab (((S ++ absorbed fs) ++ f.tags) ++ []) ((S ++ absorbed fs) ++ f.tags)
    (Φ.relabel lab ((S ++ absorbed fs) ++ (f.tags ++ [])) (((S ++ absorbed fs) ++ f.tags) ++ [])
      (Φ.relabel lab _ ((S ++ absorbed fs) ++ (f.tags ++ [])) x))) = _
  rw [Φ.relabel_trans (by simp), Φ.relabel_trans (by simp [absorbed_append])]

end UnitalExtendedCalabiYau

namespace CellList

variable {α β : OpenClosedBoundary L}

/-- A block leaving a disc, in phases. -/
theorem IsNodal.value_split {pre post : CellList α β} {P B R : List (ℕ × L)}
    (hl : IsNodal
      (pre ++ CellItem.disc ((P ++ B ++ R).map fun q => (q.1, some q.2)) :: post))
    (ht : IsNodal (pre ++ [CellItem.disc (CellItem.splitWord (P.map fun q => (q.1, some q.2))
        (B.map fun q => (q.1, some q.2)) (R.map fun q => (q.1, some q.2))).1,
      CellItem.disc (CellItem.splitWord (P.map fun q => (q.1, some q.2))
        (B.map fun q => (q.1, some q.2)) (R.map fun q => (q.1, some q.2))).2,
      CellItem.edge 0 1] ++ post))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (hP : P ≠ []) (hB : 2 ≤ B.length)
    (hPR : 2 ≤ P.length + R.length) (x : Φ.obj (openIntervals α)) :
    let l : CellList α β :=
      pre ++ CellItem.disc ((P ++ B ++ R).map fun q => (q.1, some q.2)) :: post
    let U := (outTags β ++ absorbed (pre.absorbers (discValues Φ))) ++
      ((discValues Φ).disc (P ++ B ++ R)).tags
    (((phaseExp dim l + (pre.map (CellItem.emitDegree dim)).sum).negOnePow : ℤ) •
        value (discValues Φ) (pre ++ [CellItem.disc (CellItem.splitWord
          (P.map fun q => (q.1, some q.2)) (B.map fun q => (q.1, some q.2))
          (R.map fun q => (q.1, some q.2))).1,
        CellItem.disc (CellItem.splitWord (P.map fun q => (q.1, some q.2))
          (B.map fun q => (q.1, some q.2)) (R.map fun q => (q.1, some q.2))).2,
        CellItem.edge 0 1] ++ post) x) =
      Φ.perm (IntervalPerm.ofEq map_snd_outTags)
        (absorb (pre.absorbers (discValues Φ)) (outTags β)
          (phaseMap [copair Φ (Sum.inl 1) (Sum.inl 0)
              (B.getLast (List.ne_nil_of_length_pos (by omega))).2 (P.getLast hP).2]
            [(discValues Φ).disc (P ++
                (0, (B.getLast (List.ne_nil_of_length_pos (by omega))).2) :: R),
              (discValues Φ).disc (B ++ [(1, (P.getLast hP).2)])]
            U (outTags β ++ absorbed (pre.absorbers (discValues Φ)))
            (phaseMap (l.emitters Φ) (post.absorbers (discValues Φ)) l.inTags U
              (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x)))) := by
  intro l U
  have hB' : B ≠ [] := List.ne_nil_of_length_pos (by omega)
  set pP := (P.getLast hP).2 with hpP
  set pB := (B.getLast hB').2 with hpB
  set v₁ := P ++ (0, pB) :: R with hv₁
  set v₂ := B ++ [(1, pP)] with hv₂
  have hlastB : lastBrane (B.map fun q => (q.1, some q.2)) = some pB := by
    simp [lastBrane, List.getLast?_map, List.getLast?_eq_some_getLast hB', hpB]
  have hlastP : lastBrane (P.map fun q => (q.1, some q.2)) = some pP := by
    simp [lastBrane, List.getLast?_map, List.getLast?_eq_some_getLast hP, hpP]
  have hw₁ : (CellItem.splitWord (P.map fun q => (q.1, some q.2)) (B.map fun q => (q.1, some q.2))
      (R.map fun q => (q.1, some q.2))).1 = v₁.map fun q => (q.1, some q.2) := by
    simp [CellItem.splitWord, hlastB, hv₁]
  have hw₂ : (CellItem.splitWord (P.map fun q => (q.1, some q.2)) (B.map fun q => (q.1, some q.2))
      (R.map fun q => (q.1, some q.2))).2 = v₂.map fun q => (q.1, some q.2) := by
    simp [CellItem.splitWord, hlastP, hv₂]
  rw [hw₁, hw₂] at ht ⊢
  have hcor : ∀ v : List (ℕ × L), corners (v.map fun q => (q.1, some q.2)) = v := fun v => by
    simp [corners, List.filterMap_map]
  set t : CellList α β := pre ++ [CellItem.disc (v₁.map fun q => (q.1, some q.2)),
    CellItem.disc (v₂.map fun q => (q.1, some q.2)), CellItem.edge 0 1] ++ post with htdef
  obtain ⟨hsub₀, htag⟩ := cornerTags_subset_split (R := R) hP hB'
  have hsub : l.slotTags ⊆ t.slotTags := by
    intro u hu
    simp only [l, htdef, CellList.slotTags, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, CellItem.slotTags, CellItem.word, hcor, List.mem_append] at hu ⊢
    rcases hu with hu | hu | hu
    · exact Or.inl (Or.inl hu)
    · rcases List.mem_append.1 (hsub₀ hu) with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr hu
  have hI : t.intervalAt 1 = some (pB, pP) := ht.intervalAt_of_mem hα
    (List.mem_flatMap.2 ⟨CellItem.disc (v₂.map fun q => (q.1, some q.2)), by simp [htdef],
      by simpa [CellItem.slotTags, CellItem.word, hcor] using htag⟩)
  set c := copair Φ (Sum.inl 1) (Sum.inl 0) pB pP with hc
  set Ep := pre.filterMap (CellItem.emitter Φ l.intervalAt) with hEp
  set Eq' := post.filterMap (CellItem.emitter Φ l.intervalAt) with hEq'
  have hE : ∀ Q : CellList α β, Q ⊆ l →
      Q.filterMap (CellItem.emitter Φ t.intervalAt) =
        Q.filterMap (CellItem.emitter Φ l.intervalAt) := fun Q hQ =>
    (ht.filterMap_emitter_eq hα hl hsub hQ).symm
  have het : t.emitters Φ = Ep ++ c :: Eq' := by
    rw [emitters, hEp, hEq', ← hE pre (fun y hy => List.mem_append_left _ hy),
      ← hE post (fun y hy => List.mem_append_right _ (List.mem_cons_of_mem _ hy))]
    generalize t.intervalAt = T at hI
    simp [htdef, List.filterMap_append, List.filterMap_cons, CellItem.emitter, hI, hc]
  have hel : l.emitters Φ = Ep ++ Eq' := by
    rw [emitters, hEp, hEq']
    generalize l.intervalAt = T
    simp [l, List.filterMap_append, List.filterMap_cons, CellItem.emitter]
  set A₁ := pre.absorbers (discValues Φ) with hA₁
  set A₂ := post.absorbers (discValues Φ) with hA₂
  set f := (discValues Φ).disc (P ++ B ++ R) with hf
  have hat : t.absorbers (discValues Φ) =
      A₁ ++ ([(discValues Φ).disc v₁, (discValues Φ).disc v₂] ++ A₂) := by
    simp [htdef, hA₁, hA₂, absorbers, List.filterMap_append, List.filterMap_cons,
      CellItem.absorber, hcor]
  have hal : l.absorbers (discValues Φ) = A₁ ++ f :: A₂ := by
    simp [l, hA₁, hA₂, hf, absorbers, List.filterMap_append, CellItem.absorber, hcor,
      -List.map_append]
  have hin : t.inTags = l.inTags := by
    simp [htdef, l, inTags, List.filterMap_append, List.filterMap_cons, CellItem.openInIndex]
  have hcop : ∀ (T : ℕ → Option (L × L))
      {z : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
      {e : CornerEmitter Φ}, CellItem.emitter Φ T z = some e →
        ∃ n m p q, e = copair Φ n m p q := by
    intro T z e he
    cases z <;> simp only [CellItem.emitter, Option.map_eq_some_iff, reduceCtorEq] at he <;>
      obtain ⟨i, -, rfl⟩ := he <;> exact ⟨_, _, _, _, rfl⟩
  have hlike : EmitsLike (t.emitters Φ) (c.deg * Emitter.totalDeg Ep) (c :: l.emitters Φ) := by
    rw [het, hel]
    refine emitsLike_middle c Eq' Ep fun e he => ?_
    obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 he
    obtain ⟨_, _, _, _, rfl⟩ := hcop _ hz
    exact Emitter.commutes_ofDisc _ _ _ _ _ _
  have hpt := ht.perm_phase (discValues Φ) hα hβ
  have hNt := ht.nodup_phase (Φ := Φ) hα
  have hpl : (l.inTags ++ emitted (l.emitters Φ)).Perm
      (outTags β ++ absorbed (l.absorbers (discValues Φ))) := hl.perm_phase (discValues Φ) hα hβ
  rw [hin] at hpt hNt
  have hcongr := phaseMap_congr (fs := t.absorbers (discValues Φ)) hlike (AbsorbsLike.refl _)
    (S := l.inTags) (T := outTags β) hpt hNt
  have hq : (l.inTags ++ emitted (c :: l.emitters Φ)).Perm
      (outTags β ++ absorbed (A₁ ++ ([(discValues Φ).disc v₁, (discValues Φ).disc v₂] ++ A₂))) := by
    rw [← hat]
    exact (hlike.1.append_left _).symm.trans hpt
  have h₂ : (l.inTags ++ emitted (l.emitters Φ)).Perm
      (((outTags β ++ absorbed A₁) ++ f.tags) ++ absorbed A₂) := by
    rw [hal] at hpl
    simpa [absorbed_append, -List.map_append] using hpl
  have h₁ : (((outTags β ++ absorbed A₁) ++ f.tags) ++ c.tags).Perm
      ((outTags β ++ absorbed A₁) ++
        absorbed [(discValues Φ).disc v₁, (discValues Φ).disc v₂]) := by
    refine (List.perm_append_right_iff (absorbed A₂)).1 ?_
    refine List.Perm.trans ?_ ((h₂.symm.append_right c.tags).trans ?_)
    · simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _
        List.perm_append_comm))
    refine List.Perm.trans ?_ (hq.trans (by simp [absorbed_append]))
    simp only [emitted_cons, List.append_assoc]
    exact List.Perm.refl _
  have hN : ((l.inTags ++ emitted (l.emitters Φ)) ++ c.tags).Nodup := by
    have := ((hlike.1.append_left l.inTags).nodup_iff.1 hNt)
    simpa using this
  have hpass : ∀ g ∈ A₂, c.PassesAbsorber g := fun g hg => by
    obtain ⟨z, hz, hzg⟩ := List.mem_filterMap.1 hg
    exact copair_passes_discValues Φ _ _ _ _
      (hl.absorber_isValue hα (List.mem_append_right _ (List.mem_cons_of_mem _ hz)) hzg)
  have hins := phaseMap_insert hpass h₂ h₁ hN
    (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x)
  rw [← hat] at hins
  have hcast : ∀ (S' : List (CornerTag L)) (_ : S' = l.inTags)
      (p : openIntervals α = S'.map Prod.snd),
      phaseMap (t.emitters Φ) (t.absorbers (discValues Φ)) S' (outTags β)
          (Φ.perm (IntervalPerm.ofEq p) x) =
        phaseMap (t.emitters Φ) (t.absorbers (discValues Φ)) l.inTags (outTags β)
          (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x) := by
    rintro _ rfl p
    rfl
  rw [value, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hcast _ hin t.map_snd_inTags.symm, hcongr, LinearMap.smul_apply, hins]
  simp only [LinearMap.map_smul_of_tower, ← Units.smul_def, smul_smul, ← Int.negOnePow_add]
  rw [Int.negOnePow_even _ ?_, one_smul]
  have hdeg : Absorber.totalDeg A₂ = discDegree dim post :=
    (hl.totalDeg_phases hα fun y hy => List.mem_append_right _ (List.mem_cons_of_mem _ hy)).1
  have hedeg : Emitter.totalDeg Ep = (pre.map (CellItem.emitDegree dim)).sum :=
    (hl.totalDeg_phases hα fun y hy => List.mem_append_left _ hy).2
  have hexp : phaseExp dim t = phaseExp dim l +
      (pre.map (CellItem.emitDegree dim)).sum * (dim - 1) - dim * discDegree dim post := by
    simp only [htdef, l, List.append_assoc, phaseExp_append (s := pre), List.cons_append,
      List.nil_append, phaseExp_cons, discDegree_cons, CellItem.emitDegree, CellItem.absorbDegree,
      CellItem.degree, CellItem.cellDim, CellItem.detCount, List.length_map, hv₁, hv₂,
      List.length_append, List.length_cons, List.length_nil]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hexp, hedeg, hdeg, show c.deg = -dim from rfl, Int.even_iff]
  have e : phaseExp dim l + (pre.map (CellItem.emitDegree dim)).sum +
      (phaseExp dim l + (pre.map (CellItem.emitDegree dim)).sum * (dim - 1) -
          dim * discDegree dim post +
        (-dim * (pre.map (CellItem.emitDegree dim)).sum + 0 + -dim * discDegree dim post)) =
      2 * (phaseExp dim l - dim * discDegree dim post) := by ring
  omega

/-- The commutator of the differentials with the value of a cell with slots from `2` on. -/
theorem IsNodal.d_value_splitList {l : CellList α β}
    (hl : l.IsNodal) (h2 : ∀ a ∈ l.slots, 2 ≤ a) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (x : Φ.obj (openIntervals α)) :
    Φ.d _ (l.value (discValues Φ) x) =
      (l.degree dim).negOnePow • l.value (discValues Φ) (Φ.d _ x) +
        signedSum K (fun t => value (discValues Φ) t x) (splitList dim l) := by
  set cs := l.emitters Φ with hcs
  set S := l.inTags with hS
  set O := outTags β with hO
  set x₀ := Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x with hx₀
  have hp := hl.perm_phase (discValues Φ) hα hβ
  have hN := hl.nodup_phase (Φ := Φ) hα
  have hclosed : ∀ c ∈ cs, c.IsClosed := fun c hc => by
    obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 hc
    cases z <;> simp only [CellItem.emitter, Option.map_eq_some_iff, reduceCtorEq] at hz <;>
      obtain ⟨i, -, rfl⟩ := hz <;> exact Emitter.isClosed_ofDisc _ _ _ fun _ => rfl
  have htot := fun (Q : CellList α β) (hQ : Q ⊆ l) => hl.totalDeg_phases (Φ := Φ) hα hQ
  have key : ∀ (rest pre : CellList α β) (A₁ A₂ : List (CornerAbsorber Φ)), l = pre ++ rest →
      A₁ = CellList.absorbers (discValues Φ) pre → A₂ = CellList.absorbers (discValues Φ) rest →
      Φ.perm (IntervalPerm.ofEq map_snd_outTags)
          (absorb A₁ O (Φ.d _ (phaseMap cs A₂ S (O ++ absorbed A₁) x₀))) =
        (Emitter.totalDeg cs + Absorber.totalDeg A₂).negOnePow •
            Φ.perm (IntervalPerm.ofEq map_snd_outTags)
              (absorb A₁ O (phaseMap cs A₂ S (O ++ absorbed A₁) (Φ.d _ x₀))) +
          (phaseExp dim l + Absorber.totalDeg A₁).negOnePow •
            signedSum K (fun t => value (discValues Φ) t x)
              ((splitList dim rest).map fun t => (pre.degree dim + t.1, pre ++ t.2)) := by
    intro rest
    induction rest with
    | nil =>
      intro pre A₁ A₂ _ _ hA₂
      obtain rfl : A₂ = [] := hA₂
      simp only [splitList, List.map_nil, signedSum_nil, smul_zero, add_zero,
        show Absorber.totalDeg ([] : List (CornerAbsorber Φ)) = 0 from rfl]
      rw [phaseMap_apply, phaseMap_apply]
      show Φ.perm _ (absorb A₁ O (Φ.d _ (Φ.relabel _ _ _ (Φ.relabel _ _ _ (emit cs S x₀))))) = _
      rw [Φ.d_relabel, Φ.d_relabel, Emitter.d_emit hclosed]
      simp only [LinearMap.map_smul_of_tower]
      rfl
    | cons z rest ih =>
      intro pre A₁ A₂ hle hA₁ hA₂
      have hz : z ∈ l := by simp [hle]
      have hsplit : ∀ (e : ℤ), (e : ℤ).negOnePow •
          signedSum K (fun t => value (discValues Φ) t x)
            ((splitList dim (z :: rest)).map fun t => (pre.degree dim + t.1, pre ++ t.2)) =
          e.negOnePow • signedSum K (fun t => value (discValues Φ) t x)
              ((z.splitTerms dim).map fun t => (pre.degree dim + t.1, pre ++ (t.2 ++ rest))) +
            e.negOnePow • signedSum K (fun t => value (discValues Φ) t x)
              ((splitList dim rest).map fun t => ((pre ++ [z]).degree dim + t.1,
                (pre ++ [z]) ++ t.2)) := by
        intro e
        rw [← smul_add, ← signedSum_append]
        simp [splitList, Function.comp_def, CellList.degree, add_assoc]
      rcases hzf : CellItem.absorber (discValues Φ) z with _ | f
      · -- nothing is absorbed
        have hz0 : z.splitTerms dim = [] := by
          cases z with
          | disc w => simp [CellItem.absorber] at hzf
          | annulus i _ => exact (Fin.cast hβ i).elim0
          | _ => rfl
        have h := ih (pre ++ [z]) A₁ A₂ (by simp [hle])
          (by simp [hA₁, absorbers, List.filterMap_append, hzf])
          (by simp [hA₂, absorbers, hzf])
        rw [h, hsplit, hz0, List.map_nil, signedSum_nil, smul_zero, zero_add]
      · obtain ⟨A₂, rfl, hA₂'⟩ : ∃ A', A₂ = f :: A' ∧ A' = CellList.absorbers (discValues Φ) rest :=
          ⟨_, by simp [hA₂, absorbers, hzf], rfl⟩
        set V := O ++ absorbed A₁ with hV
        set V' := O ++ absorbed (A₁ ++ [f]) with hV'
        have hA₁' : A₁ ++ [f] = CellList.absorbers (discValues Φ) (pre ++ [z]) := by
          simp [hA₁, absorbers, List.filterMap_append, hzf]
        have hall : l.absorbers (discValues Φ) = A₁ ++ f :: A₂ := by
          simp [hle, hA₁, hA₂', absorbers, List.filterMap_append, hzf]
        have hp₂ : (S ++ emitted cs).Perm ((V ++ f.tags) ++ absorbed A₂) := by
          have h := hp
          rw [hall] at h
          simpa [hV, absorbed_append] using h
        have hVV : V'.Perm (V ++ f.tags) := by simp [hV, hV', absorbed_append]
        have hN' : ((V ++ f.tags) ++ absorbed A₂).Nodup := hp₂.nodup_iff.1 hN
        have hmove : ∀ y, Φ.relabel Prod.snd V' (V ++ f.tags) (phaseMap cs A₂ S V' y) =
            phaseMap cs A₂ S (V ++ f.tags) y := fun y => by
          rw [← phaseMap_relabel (List.Perm.refl S) hVV
            (hp₂.trans (hVV.symm.append_right _)) hN, Φ.relabel_refl hN.of_append_left]
        have hfirst : ∀ y, phaseMap cs (f :: A₂) S V y =
            f.app V (phaseMap cs A₂ S (V ++ f.tags) y) := fun y => by
          show f.app V (absorb A₂ (V ++ f.tags) (Φ.relabel Prod.snd _ _ (Φ.relabel Prod.snd
            (S ++ emitted cs) (V ++ (f.tags ++ absorbed A₂)) (emit cs S y)))) = _
          rw [Φ.relabel_trans (by simpa using hp₂)]
          rfl
        have hsnoc : ∀ y, absorb (A₁ ++ [f]) O y =
            absorb A₁ O (f.app V (Φ.relabel Prod.snd V' (V ++ f.tags) y)) := fun y =>
          absorb_snoc A₁ f (hVV.nodup_iff.2 hN'.of_append_left) y
        have hrec := ih (pre ++ [z]) (A₁ ++ [f]) A₂ (by simp [hle]) hA₁' hA₂'
        rw [hsnoc, hsnoc, ← Φ.d_relabel, hmove, hmove] at hrec
        have hfdeg : f.deg = z.absorbDegree dim := by
          rw [← hl.optDeg_absorber hα (discValues Φ) hz, hzf]; rfl
        rw [hfirst, hfirst, hsplit]
        -- the boundary of `f` gives the terms of `z`
        have hhead : Φ.d _ (f.app V (phaseMap cs A₂ S (V ++ f.tags) x₀)) =
            f.deg.negOnePow • f.app V (Φ.d _ (phaseMap cs A₂ S (V ++ f.tags) x₀)) +
              (Φ.d _ (f.app V (phaseMap cs A₂ S (V ++ f.tags) x₀)) -
                f.deg.negOnePow • f.app V (Φ.d _ (phaseMap cs A₂ S (V ++ f.tags) x₀))) := by abel
        have hterms : Φ.perm (IntervalPerm.ofEq map_snd_outTags) (absorb A₁ O
            (Φ.d _ (f.app V (phaseMap cs A₂ S (V ++ f.tags) x₀)) -
              f.deg.negOnePow • f.app V (Φ.d _ (phaseMap cs A₂ S (V ++ f.tags) x₀)))) =
            (phaseExp dim l + Absorber.totalDeg A₁).negOnePow •
              signedSum K (fun t => value (discValues Φ) t x)
                ((z.splitTerms dim).map fun t => (pre.degree dim + t.1, pre ++ (t.2 ++ rest))) := by
          cases z with
          | freeDisc a =>
            simp only [CellItem.absorber, Option.some.injEq] at hzf
            subst hzf
            rw [d_free a V,
              show ((discValues Φ).free a).deg = dim from rfl, sub_self]
            simp [CellItem.splitTerms]
          | disc w =>
            obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hz
            simp only [CellItem.word] at hv hw
            simp only [CellItem.absorber, Option.some.injEq, hv] at hzf
            subst hzf
            have hslots : ∀ q ∈ v, q.1 ∈ l.slots := fun q hq =>
              List.mem_map.2 ⟨(q.1, some q.2), List.mem_flatMap.2 ⟨_, hz, by
                simp only [CellItem.word, hw]; exact List.mem_map.2 ⟨q, hq, rfl⟩⟩, rfl⟩
            have hNv : (V ++ cornerTags v).Nodup := by
              have h := hN'.of_append_left
              rwa [(discValues Φ).tags_disc] at h
            have hfresh : ∀ t ∈ V, t.1 ≠ Sum.inl 0 ∧ t.1 ≠ Sum.inl 1 := by
              intro t ht
              rcases List.mem_append.1 ht with h | h
              · obtain ⟨o, -, rfl⟩ := List.mem_map.1 h
                simp
              · have hm : t ∈ l.slotTags := by
                  rw [← l.absorbed_absorbers (discValues Φ) hβ, hall, absorbed_append]
                  exact List.mem_append_left _ h
                have hm' : t.1 ∈ l.slots.map Sum.inl := by
                  rw [← hl.map_fst_slotTags hα]
                  exact List.mem_map_of_mem hm
                obtain ⟨a, ha, hta⟩ := List.mem_map.1 hm'
                rw [← hta]
                have := h2 a ha
                constructor <;> simp <;> omega
            have hfree : ∀ t ∈ V ++ cornerTags v, t.1 ≠ Sum.inl 0 ∧ t.1 ≠ Sum.inl 1 := by
              intro t ht
              rcases List.mem_append.1 ht with h | h
              · exact hfresh t h
              · have hm := List.mem_map_of_mem (f := Prod.fst) h
                rw [map_fst_cornerTags] at hm
                obtain ⟨c, hc, hct⟩ := List.mem_map.1 hm
                rw [← hct]
                have := h2 _ (hslots c hc)
                constructor <;> simp <;> omega
            rw [d_disc hNv hfree,
              add_sub_cancel_left, map_list_sum, map_list_sum, List.map_map, List.map_map]
            rw [CellItem.splitTerms, hw, cuts_map, List.filterMap_map, List.map_filterMap,
              signedSum_filterMap, List.smul_sum,
              List.map_map]
            refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
            obtain ⟨P, B, R⟩ := c
            have hc' := CellItem.eq_of_mem_cuts hc
            simp only [Function.comp_apply, Prod.map_apply, List.length_map, ne_eq,
              List.map_eq_nil_iff]
            by_cases hcond : P ≠ [] ∧ 2 ≤ B.length ∧ 2 ≤ P.length + R.length
            · rw [dif_pos hcond, if_pos hcond]
              subst hc'
              subst hw
              have hsurf := IsNodal.split (pre := pre) (post := rest) (d := dim)
                (hle ▸ hl) (fun a ha => h2 a (hle ▸ ha))
                (t := (_, [CellItem.disc (CellItem.splitWord (P.map fun q => (q.1, some q.2))
                    (B.map fun q => (q.1, some q.2)) (R.map fun q => (q.1, some q.2))).1,
                  CellItem.disc (CellItem.splitWord (P.map fun q => (q.1, some q.2))
                    (B.map fun q => (q.1, some q.2)) (R.map fun q => (q.1, some q.2))).2,
                  CellItem.edge 0 1])) (List.mem_filterMap.2
                  ⟨(P.map fun q => (q.1, some q.2), B.map fun q => (q.1, some q.2),
                    R.map fun q => (q.1, some q.2)), by
                      rw [cuts_map]; exact List.mem_map.2 ⟨_, hc, rfl⟩,
                    by dsimp only; rw [if_pos ⟨by simpa using hcond.1, by simpa using hcond.2.1,
                      by simpa using hcond.2.2⟩]⟩)
              subst hle
              have hval := IsNodal.value_split (Φ := Φ) hl hsurf hα hβ hcond.1 hcond.2.1
                hcond.2.2 x
              simp only [LinearMap.map_smul_of_tower, Option.map_some,
                Option.getD_some, Int.cast_smul_eq_zsmul, ← Units.smul_def]
              subst hA₁ hA₂'
              rw [← hval]
              simp only [Units.smul_def, List.append_assoc, smul_smul, ← Units.val_mul,
                ← Int.negOnePow_add, CellItem.splitWord]
              congr 2
              rw [Int.negOnePow_eq_iff]
              obtain ⟨ha, -⟩ := htot pre (List.subset_append_left _ _)
              have hd := degree_eq_add (d := dim) hα hβ pre
              rw [ha, hd]
              refine ⟨-discDegree dim pre, ?_⟩
              ring
            · rw [dif_neg hcond, if_neg hcond]
              simp
          | annulus i w => exact (Fin.cast hβ i).elim0
          | _ => simp [CellItem.absorber] at hzf
        rw [hhead, map_add, map_add, hterms]
        simp only [LinearMap.map_smul_of_tower]
        rw [hrec, smul_add, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
        have hA : Absorber.totalDeg (f :: A₂) = f.deg + Absorber.totalDeg A₂ := by
          simp [Absorber.totalDeg]
        have hA' : Absorber.totalDeg (A₁ ++ [f]) = Absorber.totalDeg A₁ + f.deg := by
          simp [Absorber.totalDeg]
        rw [hA, hA', show f.deg + (Emitter.totalDeg cs + Absorber.totalDeg A₂) =
          Emitter.totalDeg cs + (f.deg + Absorber.totalDeg A₂) by ring,
          show (f.deg + (phaseExp dim l + (Absorber.totalDeg A₁ + f.deg))).negOnePow =
            (phaseExp dim l + Absorber.totalDeg A₁).negOnePow from
          (Int.negOnePow_eq_iff _ _).2 ⟨f.deg, by ring⟩]
        abel
  have h := key l [] [] (l.absorbers (discValues Φ)) rfl rfl rfl
  simp only [List.nil_append, CellList.degree, List.map_nil, List.sum_nil, zero_add,
    show Absorber.totalDeg ([] : List (CornerAbsorber Φ)) = 0 from rfl, add_zero,
    List.map_id'] at h
  have hON : O.Nodup := (hp.nodup_iff.1 hN).of_append_left
  have hnil : ∀ y, absorb ([] : List (CornerAbsorber Φ)) O
      (phaseMap cs (l.absorbers (discValues Φ)) S (O ++ []) y) =
        phaseMap cs (l.absorbers (discValues Φ)) S O y := fun y => by
    show Φ.relabel Prod.snd (O ++ []) O _ = _
    rw [← phaseMap_relabel (List.Perm.refl S) (by simp) (by simpa using hp) hN,
      Φ.relabel_refl hN.of_append_left]
  have hd0 : Φ.d _ x₀ = Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) (Φ.d _ x) :=
    Φ.d_perm _ x
  obtain ⟨ha, he⟩ := htot l (List.Subset.refl l)
  have hdeg : Emitter.totalDeg cs + Absorber.totalDeg (l.absorbers (discValues Φ)) =
      l.degree dim := by
    rw [ha, degree_eq_add hα hβ l, ← he]
    rfl
  have hlhs : Φ.perm (IntervalPerm.ofEq map_snd_outTags) (absorb ([] : List (CornerAbsorber Φ)) O
      (Φ.d _ (phaseMap cs (l.absorbers (discValues Φ)) S (O ++ []) x₀))) =
        Φ.d _ (Φ.perm (IntervalPerm.ofEq map_snd_outTags)
          (phaseMap cs (l.absorbers (discValues Φ)) S O x₀)) := by
    rw [← hnil, Φ.d_perm]
    refine congrArg _ ?_
    exact (Φ.d_relabel (lab := Prod.snd) _).symm
  erw [hlhs, hnil, hdeg, hd0] at h
  rw [value, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← Units.smul_def,
    ← Units.smul_def, LinearMap.map_smul_of_tower, ← hx₀, h, smul_add, smul_smul, smul_smul,
    smul_smul, mul_comm, Int.units_mul_self, one_smul]

/-- The commutator of the differentials with the value of a cell is the value of the terms of
its boundary. -/
theorem IsNodal.d_value {l : CellList α β} (hl : l.IsNodal)
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (x : Φ.obj (openIntervals α)) :
    Φ.d _ (l.value (discValues Φ) x) =
      (l.degree dim).negOnePow • l.value (discValues Φ) (Φ.d _ x) +
        signedSum K (fun t => value (discValues Φ) t x) (l.boundaryTerms dim) := by
  obtain ⟨f, hf⟩ := hl.exists_map_shift
  have hval : value (discValues Φ) (l.map (CellItem.mapSlots (· + 2)) : CellList α β) =
      l.value (discValues Φ) := by
    rw [hf]; exact hl.value_rename hα hβ f
  have hdeg : CellList.degree (l.map (CellItem.mapSlots (· + 2)) : CellList α β) dim =
      l.degree dim := by
    simp only [CellList.degree, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun y _ => CellItem.degree_mapSlots dim y _)
  have h2 : ∀ a ∈ CellList.slots (l.map (CellItem.mapSlots (· + 2)) : CellList α β), 2 ≤ a := by
    intro a ha
    simp [slots, List.flatMap_map, List.map_flatMap, CellItem.word_mapSlots] at ha
    omega
  have h := hl.map_shift.d_value_splitList h2 hα hβ x
  rwa [hval, hdeg] at h

end CellList

end ChainFactorization
