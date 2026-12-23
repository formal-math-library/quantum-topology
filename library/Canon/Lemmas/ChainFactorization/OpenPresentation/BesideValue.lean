/-
The value of strips beside a cell.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.RelabellingValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.UnionValue

/-!
# Strips beside a cell

Beside an arbitrary cell strips only rename the intervals they carry, so the value of the union is
that of the cell next to bystander tags, followed by the permutation of the strips.  As the
comparison maps need not be onto, this does not follow from the value of a union on products.

## Main results

* `CellList.IsNodal.value_relabelling_disjointUnion`: the value of strips beside a cell.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {L : Type u} {α γ α' β' : OpenClosedBoundary L}

/-- The intervals of a boundary as tags beside those of a cell with `m` outgoing intervals: they
are named as the outgoing intervals from the `m`th on. -/
def bystanderTags (α : OpenClosedBoundary L) (m : ℕ) : List (CornerTag L) :=
  (List.finRange α.numOpen).map fun o => (Sum.inr (m + o.val), (α.src o, α.tgt o))

/-- Bystander tags carry the intervals of their boundary. -/
theorem map_snd_bystanderTags (α : OpenClosedBoundary L) (m : ℕ) :
    (bystanderTags α m).map Prod.snd = openIntervals α := by
  rw [bystanderTags, List.map_map]
  rfl

namespace CellList

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The value of strips beside a cell: the phases of the cell next to bystander tags, then the
permutation of the strips. -/
theorem IsNodal.value_relabelling_disjointUnion (e : BoundaryIso α γ) {r : CellList α' β'}
    (hr : r.IsNodal) (hα : α.numClosed = 0) (hα' : α'.numClosed = 0) (hβ' : β'.numClosed = 0)
    (x : Φ.obj (openIntervals α ++ openIntervals α')) :
    ((relabelling α γ e.closed e.intervals).disjointUnion r).value (discValues Φ)
        (Φ.perm (IntervalPerm.ofEq (openIntervals_union α α').symm) x) =
      Φ.perm (IntervalPerm.ofEq (openIntervals_union γ β').symm)
        (Φ.perm (e.intervalPerm.append (IntervalPerm.refl (openIntervals β')))
          (Φ.perm (IntervalPerm.ofEq (show
              (bystanderTags α β'.numOpen ++ outTags β').map Prod.snd =
                openIntervals α ++ openIntervals β' by
              rw [List.map_append, map_snd_bystanderTags, map_snd_outTags]))
            ((phaseExp dim r).negOnePow • phaseMap (r.emitters Φ) (r.absorbers (discValues Φ))
              (bystanderTags α β'.numOpen ++ r.inTags) (bystanderTags α β'.numOpen ++ outTags β')
              (Φ.perm (IntervalPerm.ofEq (show openIntervals α ++ openIntervals α' =
                  (bystanderTags α β'.numOpen ++ r.inTags).map Prod.snd by
                rw [List.map_append, map_snd_bystanderTags, r.map_snd_inTags])) x)))) := by
  set l := relabelling α γ e.closed e.intervals with hldef
  have hl : l.IsNodal := isNodal_relabelling α γ _ _ e.src_eq e.tgt_eq
  have hγ : γ.numClosed = 0 := by
    rw [← Fintype.card_fin γ.numClosed, ← Fintype.card_congr e.closed, Fintype.card_fin, hα]
  set n := γ.numOpen
  set m := β'.numOpen
  set jl : CornerTag L → CornerTag L := Prod.map (Sum.map (2 * ·) id) id
  set jr : CornerTag L → CornerTag L := Prod.map (Sum.elim (fun a => Sum.inl (2 * a + 1))
    fun k => if k < m then Sum.inr (n + k) else Sum.inl (8 * (k - m))) id
  have hjl2 : ∀ i, Prod.snd (jl i) = Prod.snd i := fun _ => rfl
  have hjr2 : ∀ i, Prod.snd (jr i) = Prod.snd i := fun _ => rfl
  have hjli : Function.Injective jl :=
    (two_mul_injective.sumMap Function.injective_id).prodMap Function.injective_id
  have hjri : Function.Injective jr := by
    refine Function.Injective.prodMap ?_ Function.injective_id
    rintro (a | k) (b | k') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
      (try split_ifs at h) <;> simp at h ⊢ <;> omega
  have hjro : ∀ (o : Fin β'.numOpen) i, jr (Sum.inr o.val, i) = (Sum.inr (n + o.val), i) :=
    fun o i => by simp [jr, m, o.isLt]
  obtain ⟨El, Er, Al, Ar, hcl, hcr, hfl, hfr, heg, -, hin, hval⟩ :=
    hl.exists_phases_disjointUnion Φ hr hα hγ hα' hβ' hjl2 hjr2 hjli hjri (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) hjro
  obtain ⟨hl', he, ha, hI⟩ := phases_relabelling Φ e hα
  rw [← hldef] at hl' he ha hI
  set B := bystanderTags α m with hB
  have hBl : l.inTags.map jl = B.map jr := by
    rw [hI, hB, bystanderTags, List.map_map, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    simp [jl, jr, stripIn]
    omega
  set P := (outTags β').map jr with hP
  have hPl : P.map jl = P := by
    rw [hP, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
    simp [jl, hjro]
  -- the second cell beside the bystanders
  have hN : ((B ++ r.inTags) ++ emitted (r.emitters Φ)).Nodup := by
    refine List.Nodup.of_map jr ?_
    have h := (hl.disjointUnion hr).nodup_phase (Φ := Φ)
      (show (α.union α').numClosed = 0 from show α.numClosed + α'.numClosed = 0 by omega)
    rw [heg, hin, emitted_append, emitted_retag _ hcr, ← List.append_assoc] at h
    simpa [hBl, List.append_assoc] using h.of_append_left
  have hp : ((B ++ r.inTags) ++ emitted (r.emitters Φ)).Perm
      ((B ++ outTags β') ++ absorbed (r.absorbers (discValues Φ))) := by
    simpa [List.append_assoc] using (hr.perm_phase (discValues Φ) hα' hβ').append_left B
  set z₀ := Φ.perm (IntervalPerm.ofEq (show openIntervals α ++ openIntervals α' =
      (B ++ r.inTags).map Prod.snd by
    rw [List.map_append, map_snd_bystanderTags, r.map_snd_inTags])) x
  set W := phaseMap (r.emitters Φ) (r.absorbers (discValues Φ)) (B ++ r.inTags) (B ++ outTags β')
    z₀
  have h₁ : phaseMap Er Ar ((B ++ r.inTags).map jr) ((B ++ outTags β').map jr)
      (retag hjr2 _ z₀) = retag hjr2 _ W :=
    phaseMap_retag hjr2 hjri hcr hfr hp hN z₀
  -- the strips beside the outgoing tags
  set os := List.finRange α.numOpen
  set O := os.map (stripOut e)
  have hNs : ((P ++ os.map stripIn) ++ emitted (stripEmitters Φ e os)).Nodup := by
    refine List.Nodup.of_map jl ?_
    have h := (hl.disjointUnion hr).nodup_phase (Φ := Φ)
      (show (α.union α').numClosed = 0 from show α.numClosed + α'.numClosed = 0 by omega)
    rw [heg, hin, emitted_append, ← List.append_assoc, emitted_retag _ hcl, hI] at h
    have hpr : (r.inTags.map jr ++ emitted Er).Perm (P ++ absorbed Ar) := by
      have h := (hr.perm_phase (discValues Φ) hα' hβ').map jr
      rw [List.map_append, List.map_append, ← emitted_retag _ hcr, ← absorbed_retag _ hfr] at h
      exact h
    rw [List.map_append, List.map_append, hPl, ← he]
    have h' := ((hpr.append_left _).append_right _).nodup_iff.1
      (by simpa [List.append_assoc] using h)
    refine (h'.sublist (((List.sublist_append_left P _).append_left _).append_right _)).perm ?_
    simpa [List.map_map, List.append_assoc] using
      (List.perm_append_comm (l₁ := os.map (jl ∘ stripIn)) (l₂ := P)).append_right
        ((emitted (l.emitters Φ)).map jl)
  have hps : ((P ++ os.map stripIn) ++ emitted (stripEmitters Φ e os)).Perm
      ((P ++ O) ++ absorbed (stripAbsorbers Φ os)) := by
    simpa [List.append_assoc] using (perm_strips Φ e os).append_left P
  have hOP : (P ++ O).Perm (outTags γ ++ P) :=
    List.perm_append_comm.trans ((perm_stripOut e).append_right P)
  have key : ∀ (S U : List (CornerTag L)) (_ : S = os.map stripIn ++ P) (_ : U = outTags γ ++ P)
      (v : Φ.obj (S.map Prod.snd))
      (p : S.map Prod.snd = openIntervals α ++ P.map Prod.snd)
      (q : openIntervals γ ++ P.map Prod.snd = U.map Prod.snd),
      phaseMap (l.emitters Φ) (l.absorbers (discValues Φ)) S U v =
        (phaseExp dim l).negOnePow • Φ.perm (IntervalPerm.ofEq q)
          (Φ.perm (e.intervalPerm.append (IntervalPerm.refl _))
            (Φ.perm (IntervalPerm.ofEq p) v)) := by
    rintro _ _ rfl rfl v p q
    have hc : (os.map stripIn ++ P).Perm (P ++ os.map stripIn) := List.perm_append_comm
    have hd : (os.map stripIn ++ P).Nodup := hc.nodup_iff.2 hNs.of_append_left
    have h := phaseMap_relabel hc.symm hOP hps hNs
      (Φ.relabel Prod.snd (os.map stripIn ++ P) (P ++ os.map stripIn) v)
    rw [Φ.relabel_trans hc, Φ.relabel_refl hd, phaseMap_strips Φ e os P hNs,
      LinearMap.map_smul_of_tower] at h
    rw [he, ha, h, hl']
    refine congrArg _ ?_
    have hσ := IntervalPerm.keepsTags_swap (lab := Prod.snd) (os.map (stripIn (α := α))) P
    have hτ := (IntervalPerm.keepsTags_swap (lab := Prod.snd) P O).trans
      ((keepsTags_stripOut e).append (IntervalPerm.keepsTags_refl (lab := Prod.snd) (S := P)))
    rw [Φ.relabel_eq_perm hc hd hσ,
      Φ.relabel_eq_perm hOP (hps.nodup_iff.1 hNs).of_append_left hτ]
    simp only [← Φ.perm_trans]
    refine congrArg (fun σ => Φ.perm σ v) (IntervalPerm.ext_val fun i => ?_)
    obtain ⟨y, hy⟩ := (IntervalPerm.appendEquiv ((os.map (stripIn (α := α))).map Prod.snd)
      (P.map Prod.snd)).symm.surjective (i.cast (by simp))
    obtain rfl : i = ((IntervalPerm.appendEquiv ((os.map (stripIn (α := α))).map Prod.snd)
      (P.map Prod.snd)).symm y).cast (by simp) := by rw [hy]; rfl
    have hlen : ∀ δ : OpenClosedBoundary L, (openIntervals δ).length = δ.numOpen ∧
        (outTags δ).length = δ.numOpen := fun δ => by simp [openIntervals, outTags]
    rcases y with y | y <;>
      · have hy' := y.isLt
        simp [os] at hy'
        simp [IntervalPerm.trans, IntervalPerm.ofEq, IntervalPerm.append, IntervalPerm.swap,
          IntervalPerm.refl, IntervalPerm.appendEquiv, finSumFinEquiv, Fin.addCases, os, O, hy',
          hlen]
        try (congr 2; exact Fin.ext (by simp))
  rw [hval (by rw [← hin, map_snd_inTags]) (by
    rw [List.map_append, openIntervals_union, ← map_snd_outTags, ← map_snd_outTags, List.map_map,
      List.map_map]
    rfl)]
  have k₁ : ∀ (S U : List (CornerTag L)) (_ : S = (B ++ r.inTags).map jr)
      (eU : U = (B ++ outTags β').map jr)
      (p : openIntervals α ++ openIntervals α' = S.map Prod.snd),
      phaseMap Er Ar S U (Φ.perm (IntervalPerm.ofEq p) x) =
        Φ.perm (IntervalPerm.ofEq (show (B ++ outTags β').map Prod.snd = U.map Prod.snd by
          rw [eU, List.map_map]; exact (map_lab_comp hjr2 _).symm)) W := by
    rintro _ _ rfl rfl p
    simpa only [retag, z₀, Φ.perm_ofEq_trans] using h₁
  have hpo : ((os.map stripIn ++ P) ++ emitted (l.emitters Φ)).Perm
      ((outTags γ ++ P) ++ absorbed (l.absorbers (discValues Φ))) := by
    rw [he, ha]
    exact (List.perm_append_comm.append_right _).trans (hps.trans (hOP.append_right _))
  have hNo : ((os.map stripIn ++ P) ++ emitted (l.emitters Φ)).Nodup := by
    rw [he]
    exact (List.perm_append_comm.append_right _).nodup_iff.1 hNs
  have k₂ : ∀ (S U : List (CornerTag L)) (eS : S = (os.map stripIn ++ P).map jl)
      (eU : U = (outTags γ ++ P).map jl) (v : Φ.obj ((os.map stripIn ++ P).map Prod.snd)),
      phaseMap El Al S U (Φ.perm (IntervalPerm.ofEq
          (show (os.map stripIn ++ P).map Prod.snd = S.map Prod.snd by
            rw [eS, List.map_map]; exact (map_lab_comp hjl2 _).symm)) v) =
        Φ.perm (IntervalPerm.ofEq (show (outTags γ ++ P).map Prod.snd = U.map Prod.snd by
          rw [eU, List.map_map]; exact (map_lab_comp hjl2 _).symm))
          (phaseMap (l.emitters Φ) (l.absorbers (discValues Φ)) (os.map stripIn ++ P)
            (outTags γ ++ P) v) := by
    rintro _ _ rfl rfl v
    simpa only [retag] using phaseMap_retag hjl2 hjli hcl hfl hpo hNo v
  have hSP : l.inTags.map jl ++ P = (os.map stripIn ++ P).map jl := by
    rw [List.map_append, hPl, hI]
  have hTP : (outTags γ).map jl ++ P = (outTags γ ++ P).map jl := by rw [List.map_append, hPl]
  have hP' : P.map Prod.snd = openIntervals β' := by
    rw [hP, List.map_map, map_lab_comp hjr2, map_snd_outTags]
  have hQ : ∀ {q q' : List (L × L)} (h : q = q') (v : Φ.obj (openIntervals α ++ q)),
      Φ.perm (IntervalPerm.ofEq (congrArg (openIntervals γ ++ ·) h))
          (Φ.perm (e.intervalPerm.append (IntervalPerm.refl q)) v) =
        Φ.perm (e.intervalPerm.append (IntervalPerm.refl q'))
          (Φ.perm (IntervalPerm.ofEq (congrArg (openIntervals α ++ ·) h)) v) := by
    rintro q _ rfl v
    rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
  have hIx : (os.map (stripIn (α := α))).map Prod.snd = openIntervals α := by
    rw [List.map_map]
    rfl
  have hBo : (B ++ outTags β').map Prod.snd = (os.map stripIn ++ P).map Prod.snd := by
    simp only [List.map_append, hB, map_snd_bystanderTags, map_snd_outTags, hP', hIx]
  rw [Φ.perm_ofEq_trans, k₁ _ _ (by rw [hBl, List.map_append])
    (by rw [hBl, List.map_append, hP]),
    ← Φ.perm_ofEq_trans hBo (by rw [hSP, List.map_map, map_lab_comp hjl2]),
    k₂ _ _ hSP hTP,
    key _ _ rfl rfl _ (by rw [List.map_append, hIx]) (by rw [List.map_append, map_snd_outTags])]
  simp only [LinearMap.map_smul_of_tower, smul_smul, ← Int.negOnePow_add, Φ.perm_ofEq_trans]
  rw [(Int.negOnePow_eq_iff (phaseExp dim l + phaseExp dim r + phaseExp dim l)
    (phaseExp dim r)).2 ⟨phaseExp dim l, by ring⟩]
  refine congrArg _ ?_
  rw [← Φ.perm_ofEq_trans (congrArg (openIntervals γ ++ ·) hP')
    (openIntervals_union γ β').symm, hQ hP', Φ.perm_ofEq_trans]

end CellList

end ChainFactorization
