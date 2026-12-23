/-
The value of a disjoint union of cells is the product of their values.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.PhaseComparison
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.IsSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscAbsorbers
import Canon.Lemmas.ChainFactorization.OpenPresentation.NormalForm
import Canon.Lemmas.ChainFactorization.OpenPresentation.Renaming

/-!
# The value of a disjoint union

In a disjoint union the slots of the first cell are the even ones and those of the second the odd
ones.  Its two-phase map is the composite of the maps of the two cells, each beside the tags of
the other, so through the comparison maps it is their product by the Koszul rule.

## Main results

* `CellList.IsNodal.value_disjointUnion`: the value of a union.
-/

universe w u v

open scoped TensorProduct

namespace ChainFactorization

open IntervalFunctor UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter
  UnitalExtendedCalabiYau.Absorber

variable {L : Type u} {α β α' β' : OpenClosedBoundary L}

/-- The intervals of a disjoint union. -/
theorem openIntervals_union (α α' : OpenClosedBoundary L) :
    openIntervals (α.union α') = openIntervals α ++ openIntervals α' := by
  refine List.ext_getElem (by simp [openIntervals, OpenClosedBoundary.union]) fun i h₁ h₂ => ?_
  simp only [openIntervals, List.length_map, List.length_finRange, List.getElem_map,
    List.getElem_finRange, List.getElem_append, OpenClosedBoundary.union] at h₁ ⊢
  split_ifs with h
  · simp [Fin.append, Fin.addCases, h]
  · simp [Fin.append, Fin.addCases, h, Fin.subNat, Fin.cast]

namespace CellList

/-- The tags of outgoing boundaries of a union, the second moved by the number of the first. -/
theorem outTags_union (β β' : OpenClosedBoundary L) :
    outTags (β.union β') = (outTags β).map (Prod.map (Sum.map (2 * ·) id) id) ++
      (outTags β').map (Prod.map (Sum.map (2 * · + 1) (β.numOpen + ·)) id) := by
  refine List.ext_getElem (by simp [outTags, OpenClosedBoundary.union]) fun i h₁ h₂ => ?_
  simp only [outTags, List.length_map, List.length_finRange, List.getElem_map,
    List.getElem_finRange, List.getElem_append, OpenClosedBoundary.union] at h₁ ⊢
  split_ifs with h
  · simp [Fin.append, Fin.addCases, h]
  · simp [Fin.append, Fin.addCases, h, Fin.subNat, Fin.cast]
    omega

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- A copairing on renamed tags. -/
theorem retags_copair {j : CornerTag L → CornerTag L} (hj : ∀ i, (j i).2 = i.2)
    (hinj : Function.Injective j) {n m n' m' : ℕ ⊕ ℕ} {p q : L}
    (hn : j (n, (p, q)) = (n', (p, q))) (hm : j (m, (q, p)) = (m', (q, p))) :
    Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) hj (copair Φ n m p q)
      (copair Φ n' m' p q) := by
  have gen : ∀ (T : List (CornerTag L)) (_ : T = [(n, (p, q)), (m, (q, p))].map j)
      (hT : T.map Prod.snd = (Disc.copairing p q).target),
      Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) hj (copair Φ n m p q)
        (Emitter.ofDisc (.copairing p q) rfl T hT) := by
    rintro _ rfl hT
    exact Emitter.retags_ofDisc hj hinj rfl [(n, (p, q)), (m, (q, p))] rfl
  exact gen _ (by simp [hn, hm]) _

/-- Moving slots and indices renames the phases of a cell, by any renaming `j` of tags that moves
the slots and the outgoing indices alike. -/
theorem IsNodal.retags_transport {W CI OI : Type} {m : ℕ} {l : CellList α β}
    (hl : l.IsNodal) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    {j : CornerTag L → CornerTag L} (hj : ∀ i, (j i).2 = i.2) (hinj : Function.Injective j)
    {f : ℕ → ℕ} (hjf : ∀ a i, j (Sum.inl a, i) = (Sum.inl (f a), i)) {fW : Fin β.numClosed → W}
    {fCI : Fin α.numClosed → CI} {fOI : Fin α.numOpen → OI} {fOO : Fin β.numOpen → Fin m}
    (hjo : ∀ (o : Fin β.numOpen) i, j (Sum.inr o.val, i) = (Sum.inr (fOO o).val, i))
    (T : ℕ → Option (L × L)) (hT : ∀ a ∈ l.slots, T (f a) = l.intervalAt a) :
    List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := j) hj)
      (l.emitters Φ)
      ((l.map (CellItem.transport f fW fCI fOI fOO)).filterMap (CellItem.emitter Φ T)) ∧
    List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := j) hj)
      (l.absorbers (discValues Φ))
      ((l.map (CellItem.transport f fW fCI fOI fOO)).filterMap
        (CellItem.absorber (discValues Φ))) := by
  rw [emitters, absorbers, List.filterMap_map, List.filterMap_map]
  refine ⟨forall₂_filterMap fun x hx => ?_, forall₂_filterMap fun x hx => ?_⟩
  · cases x with
    | edge a b =>
      obtain ⟨p, q, hb, -⟩ := hl.exists_intervalAt hα
        (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [Function.comp_apply, CellItem.transport, CellItem.emitter,
        hT b (hl.end_mem_slots hx (by simp [CellItem.ends])), hb, Option.map_some]
      exact Option.Rel.some (retags_copair Φ hj hinj (hjf _ _) (hjf _ _))
    | openOut o b =>
      obtain ⟨p, q, hb, -⟩ := hl.exists_intervalAt hα
        (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
      simp only [Function.comp_apply, CellItem.transport, CellItem.emitter,
        hT b (hl.end_mem_slots hx (by simp [CellItem.ends])), hb, Option.map_some]
      exact Option.Rel.some (retags_copair Φ hj hinj (hjf _ _) (hjo _ _))
    | annulus c w => exact (Fin.cast hβ c).elim0
    | _ => exact Option.Rel.none
  · cases x with
    | disc w =>
      obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
      simp only [CellItem.word] at hv hw
      simp only [Function.comp_apply, CellItem.transport, CellItem.absorber, corners_map, hv]
      exact Option.Rel.some (retags_disc Φ hj hjf fun e => hl.disc_ne_nil _ hx (by simp [hw, e]))
    | freeDisc a => exact Option.Rel.some (retags_free Φ hj a)
    | annulus c w => exact (Fin.cast hβ c).elim0
    | _ => exact Option.Rel.none

/-- The slots of the items moved along `f` carry the moved tags. -/
theorem slotTags_transport {W CI OI OO : Type} {l : CellList α β}
    {j : CornerTag L → CornerTag L} {f : ℕ → ℕ}
    (hjf : ∀ a i, j (Sum.inl a, i) = (Sum.inl (f a), i))
    (fW : Fin β.numClosed → W) (fCI : Fin α.numClosed → CI) (fOI : Fin α.numOpen → OI)
    (fOO : Fin β.numOpen → OO) :
    (l.map (CellItem.transport f fW fCI fOI fOO)).flatMap CellItem.slotTags =
      l.slotTags.map j := by
  rw [CellList.slotTags, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  rw [CellItem.slotTags, CellItem.slotTags, CellItem.word_transport, corners_map,
    cornerTags_map_eq (j := j) hjf]

/-- The tag at a slot of a surface is a tag of the slots. -/
theorem IsNodal.exists_mem_slotTags {l : CellList α β} (hl : l.IsNodal) (hα : α.numClosed = 0)
    {a : ℕ} (ha : a ∈ l.slots) :
    ∃ i, l.intervalAt a = some i ∧ ((Sum.inl a, i) : CornerTag L) ∈ l.slotTags := by
  obtain ⟨p, q, h, -⟩ := hl.exists_intervalAt hα ha
  have h' := h
  rw [intervalAt, Option.map_eq_some_iff] at h'
  obtain ⟨t, ht, he⟩ := h'
  have hn := List.find?_some ht
  simp only [decide_eq_true_eq] at hn
  refine ⟨_, h, ?_⟩
  rw [← he, ← hn]
  exact List.mem_of_find?_eq_some ht

namespace IsNodal

variable {l : CellList α β} {r : CellList α' β'} (hl : l.IsNodal) (hr : r.IsNodal)
  (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (hα' : α'.numClosed = 0)
  (hβ' : β'.numClosed = 0)

include hl hr

/-- The incoming boundaries of a union. -/
theorem inTags_disjointUnion :
    (l.disjointUnion r).inTags = l.inTags.map (Prod.map (Sum.map (2 * ·) id) id) ++
      r.inTags.map (Prod.map (Sum.map (2 * · + 1) (β.numOpen + ·)) id) := by
  refine List.ext_getElem (by simp [inTags, OpenClosedBoundary.union]) fun i h₁ h₂ => ?_
  simp only [inTags, List.length_map, List.length_finRange, List.getElem_map,
    List.getElem_finRange, List.getElem_append] at h₁ ⊢
  split_ifs with h
  · obtain ⟨a, ha, hm⟩ := hl.exists_inSlot ⟨i, h⟩
    have hg : CellItem.openIn ⟨i, h₁⟩ (2 * a) ∈ l.disjointUnion r := by
      rw [disjointUnion_eq]
      refine List.mem_append_left _ (List.mem_map.2 ⟨_, hm, ?_⟩)
      rfl
    simp only [Fin.cast_mk]
    rw [(hl.disjointUnion hr).lookup_openIn (a := 2 * a) hg, hl.lookup_openIn (a := a) hm]
    simp [OpenClosedBoundary.union, Fin.append, Fin.addCases, Fin.castLT, h]
  · obtain ⟨a, ha, hm⟩ := hr.exists_inSlot
      ⟨i - α.numOpen, by simp [OpenClosedBoundary.union] at h₁; omega⟩
    have hg : CellItem.openIn ⟨i, h₁⟩ (2 * a + 1) ∈ l.disjointUnion r := by
      rw [disjointUnion_eq]
      refine List.mem_append_right _ (List.mem_map.2 ⟨_, hm, ?_⟩)
      refine congrArg₂ CellItem.openIn (Fin.ext ?_) rfl
      show α.numOpen + (i - α.numOpen) = i
      omega
    simp only [Fin.cast_mk]
    rw [(hl.disjointUnion hr).lookup_openIn (a := 2 * a + 1) hg, hr.lookup_openIn (a := a) hm]
    simp [OpenClosedBoundary.union, Fin.append, Fin.addCases, h, Fin.subNat, Fin.cast]

include hα hβ hα' hβ'

/-- The phases of a union are those of its cells, renamed by any renamings `jl` and `jr` that move
the slots and outgoing indices alike; the value is that of the second cell beside the incoming
tags of the first, then that of the first beside the outgoing tags of the second. -/
theorem exists_phases_disjointUnion {jl jr : CornerTag L → CornerTag L}
    (hl₂ : ∀ i, (jl i).2 = i.2) (hr₂ : ∀ i, (jr i).2 = i.2)
    (hli : Function.Injective jl) (hri : Function.Injective jr)
    (hlf : ∀ a i, jl (Sum.inl a, i) = (Sum.inl (2 * a), i))
    (hrf : ∀ a i, jr (Sum.inl a, i) = (Sum.inl (2 * a + 1), i))
    (hlo : ∀ (o : Fin β.numOpen) i, jl (Sum.inr o.val, i) = (Sum.inr o.val, i))
    (hro : ∀ (o : Fin β'.numOpen) i,
      jr (Sum.inr o.val, i) = (Sum.inr (β.numOpen + o.val), i)) :
    ∃ El Er Al Ar,
      List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := jl) hl₂)
        (l.emitters Φ) El ∧
      List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := jr) hr₂)
        (r.emitters Φ) Er ∧
      List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := jl) hl₂)
        (l.absorbers (discValues Φ)) Al ∧
      List.Forall₂ (Absorber.Retags (lab := Prod.snd) (lab' := Prod.snd) (j := jr) hr₂)
        (r.absorbers (discValues Φ)) Ar ∧
      (l.disjointUnion r).emitters Φ = El ++ Er ∧
      (l.disjointUnion r).absorbers (discValues Φ) = Al ++ Ar ∧
      (l.disjointUnion r).inTags = l.inTags.map jl ++ r.inTags.map jr ∧
      ∀ (s : openIntervals (α.union α') =
          (l.inTags.map jl ++ r.inTags.map jr).map Prod.snd)
        (u : ((outTags β).map jl ++ (outTags β').map jr).map Prod.snd =
          openIntervals (β.union β')) (z : Φ.obj (openIntervals (α.union α'))),
        (l.disjointUnion r).value (discValues Φ) z =
          (phaseExp dim l + phaseExp dim r).negOnePow • Φ.perm (IntervalPerm.ofEq u)
            (phaseMap El Al (l.inTags.map jl ++ (outTags β').map jr)
              ((outTags β).map jl ++ (outTags β').map jr)
              (phaseMap Er Ar (l.inTags.map jl ++ r.inTags.map jr)
                (l.inTags.map jl ++ (outTags β').map jr) (Φ.perm (IntervalPerm.ofEq s) z))) := by
  set g := l.disjointUnion r with hg
  have hgs : g.IsNodal := hl.disjointUnion hr
  have hαu : (α.union α').numClosed = 0 := show α.numClosed + α'.numClosed = 0 by omega
  have hβu : (β.union β').numClosed = 0 := show β.numClosed + β'.numClosed = 0 by omega
  set L' : CellList (α.union α') (β.union β') := l.map (leftItem α β α' β') with hL'
  set R' : CellList (α.union α') (β.union β') := r.map (rightItem α β α' β') with hR'
  have hgLR : g = L' ++ R' := disjointUnion_eq l r
  have hslot : g.slotTags = l.slotTags.map jl ++ r.slotTags.map jr := by
    rw [CellList.slotTags, hgLR, List.flatMap_append, hL', hR']
    exact congrArg₂ (· ++ ·) (slotTags_transport hlf _ _ _ _) (slotTags_transport hrf _ _ _ _)
  obtain ⟨hcl, hfl⟩ := hl.retags_transport Φ hα hβ hl₂ hli hlf
    (fW := Fin.castAdd β'.numClosed) (fCI := Fin.castAdd α'.numClosed)
    (fOI := Fin.castAdd α'.numOpen) (fOO := Fin.castAdd β'.numOpen) hlo g.intervalAt
    fun a ha => by
      obtain ⟨i, hi, hm⟩ := hl.exists_mem_slotTags hα ha
      refine (hgs.intervalAt_of_mem hαu ?_).trans hi.symm
      rw [hslot, ← hlf]
      exact List.mem_append_left _ (List.mem_map_of_mem hm)
  obtain ⟨hcr, hfr⟩ := hr.retags_transport Φ hα' hβ' hr₂ hri hrf
    (fW := Fin.natAdd β.numClosed) (fCI := Fin.natAdd α.numClosed)
    (fOI := Fin.natAdd α.numOpen) (fOO := Fin.natAdd β.numOpen) hro g.intervalAt
    fun a ha => by
      obtain ⟨i, hi, hm⟩ := hr.exists_mem_slotTags hα' ha
      refine (hgs.intervalAt_of_mem hαu ?_).trans hi.symm
      rw [hslot, ← hrf]
      exact List.mem_append_right _ (List.mem_map_of_mem hm)
  set El := L'.filterMap (CellItem.emitter Φ g.intervalAt) with hEl
  set Er := R'.filterMap (CellItem.emitter Φ g.intervalAt) with hEr
  set Al := L'.filterMap (CellItem.absorber (discValues Φ)) with hAl
  set Ar := R'.filterMap (CellItem.absorber (discValues Φ)) with hAr
  have heg : g.emitters Φ = El ++ Er := by
    rw [emitters, hEl, hEr, ← List.filterMap_append, ← hgLR]
  have hag : g.absorbers (discValues Φ) = Al ++ Ar := by
    rw [absorbers, hgLR, List.filterMap_append]
  have hin : g.inTags = l.inTags.map jl ++ r.inTags.map jr := by
    rw [hl.inTags_disjointUnion hr]
    exact congrArg₂ (· ++ ·)
      (List.map_congr_left fun t ht => by
        obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
        exact (hlf _ _).symm)
      (List.map_congr_left fun t ht => by
        obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
        exact (hrf _ _).symm)
  have hout : outTags (β.union β') = (outTags β).map jl ++ (outTags β').map jr := by
    rw [outTags_union]
    exact congrArg₂ (· ++ ·)
      (List.map_congr_left fun t ht => by
        obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
        exact (hlo _ _).symm)
      (List.map_congr_left fun t ht => by
        obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
        exact (hro _ _).symm)
  refine ⟨El, Er, Al, Ar, hcl, hcr, hfl, hfr, heg, hag, hin, ?_⟩
  set Sl := l.inTags.map jl with hSl
  set Sr := r.inTags.map jr with hSr
  set Tl := (outTags β).map jl with hTl
  set Tr := (outTags β').map jr with hTr
  intro s u z
  have hpl : (Sl ++ emitted El).Perm (Tl ++ absorbed Al) := by
    have h := (hl.perm_phase (discValues Φ) hα hβ).map jl
    rw [List.map_append, List.map_append, ← emitted_retag _ hcl, ← absorbed_retag _ hfl] at h
    exact h
  have hpr : (Sr ++ emitted Er).Perm (Tr ++ absorbed Ar) := by
    have h := (hr.perm_phase (discValues Φ) hα' hβ').map jr
    rw [List.map_append, List.map_append, ← emitted_retag _ hcr, ← absorbed_retag _ hfr] at h
    exact h
  have h₁ : ((Sl ++ Sr) ++ emitted Er).Perm ((Sl ++ Tr) ++ absorbed Ar) := by
    simpa [List.append_assoc] using hpr.append_left Sl
  have hswap : ∀ A B C : List (CornerTag L), ((A ++ B) ++ C).Perm ((A ++ C) ++ B) := fun A B C => by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left A
  have h₂ : ((Sl ++ Tr) ++ emitted El).Perm ((Tl ++ Tr) ++ absorbed Al) :=
    (hswap _ _ _).trans ((hpl.append_right Tr).trans (hswap _ _ _))
  have hpass : ∀ c ∈ El, ∀ f ∈ Ar, c.PassesAbsorber f := by
    intro c hc f hf
    obtain ⟨z, hz, hzc⟩ := List.mem_filterMap.1 hc
    obtain ⟨w, hw, hwf⟩ := List.mem_filterMap.1 hf
    have hwv := hgs.absorber_isValue hαu (hgLR ▸ List.mem_append_right _ hw) hwf
    cases z <;> simp only [CellItem.emitter, Option.map_eq_some_iff, reduceCtorEq] at hzc <;>
      obtain ⟨i, -, rfl⟩ := hzc <;> exact copair_passes_discValues Φ _ _ _ _ hwv
  have hN : (((Sl ++ Sr) ++ emitted Er) ++ emitted El).Nodup := by
    have h := hgs.nodup_phase (Φ := Φ) hαu
    rw [heg, hin, emitted_append] at h
    simpa [List.append_assoc] using h
  have k := phaseMap_phaseMap hpass h₁ h₂ hN (Φ.perm (IntervalPerm.ofEq s) z)
  have hexp : phaseExp dim g = phaseExp dim l + phaseExp dim r +
      Emitter.totalDeg El * Absorber.totalDeg Ar := by
    rw [show Absorber.totalDeg Ar = _ from
        (hgs.totalDeg_phases hαu (hgLR ▸ List.subset_append_right L' R')).1,
      show Emitter.totalDeg El = _ from
        (hgs.totalDeg_phases hαu (hgLR ▸ List.subset_append_left L' R')).2, hgLR, phaseExp_append]
    have hsame : ∀ {α₀ β₀ : OpenClosedBoundary L} (u : CellList α₀ β₀) {W CI OI OO : Type}
        (f : ℕ → ℕ) (fW : Fin β₀.numClosed → W) (fCI : Fin α₀.numClosed → CI)
        (fOI : Fin α₀.numOpen → OI) (fOO : Fin β₀.numOpen → OO),
        discDegree dim (u.map (CellItem.transport f fW fCI fOI fOO)) = discDegree dim u ∧
          phaseExp dim (u.map (CellItem.transport f fW fCI fOI fOO)) = phaseExp dim u := by
      intro α₀ β₀ u W CI OI OO f fW fCI fOI fOO
      induction u with
      | nil => exact ⟨rfl, rfl⟩
      | cons z u ih =>
        cases z <;> simp [CellItem.transport, discDegree_cons, phaseExp_cons,
          CellItem.emitDegree, CellItem.absorbDegree, CellItem.degree, CellItem.cellDim,
          CellItem.detCount, ih]
    rw [show phaseExp dim L' = _ from (hsame l _ _ _ _ _).2,
      show phaseExp dim R' = _ from (hsame r _ _ _ _ _).2]
  have hread : ∀ (S U : List (CornerTag L)) (_ : S = Sl ++ Sr) (_ : U = Tl ++ Tr)
      (s' : openIntervals (α.union α') = S.map Prod.snd)
      (u' : U.map Prod.snd = openIntervals (β.union β')),
      Φ.perm (IntervalPerm.ofEq u') (phaseMap (El ++ Er) (Al ++ Ar) S U
        (Φ.perm (IntervalPerm.ofEq s') z)) =
      (Emitter.totalDeg El * Absorber.totalDeg Ar).negOnePow • Φ.perm (IntervalPerm.ofEq u)
        (phaseMap El Al (Sl ++ Tr) (Tl ++ Tr) (phaseMap Er Ar (Sl ++ Sr) (Sl ++ Tr)
          (Φ.perm (IntervalPerm.ofEq s) z))) := by
    rintro _ _ rfl rfl s' u'
    rw [k, LinearMap.map_smul_of_tower, smul_smul, Int.units_mul_self, one_smul]
  simp only [value, LinearMap.smul_apply, LinearMap.comp_apply, ← Units.smul_def]
  rw [heg, hag, hread _ _ hin hout, smul_smul, ← Int.negOnePow_add, hexp]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨Emitter.totalDeg El * Absorber.totalDeg Ar, by ring⟩

/-- The value of a union is the product of the values by the Koszul rule. -/
theorem value_disjointUnion {p q : ℤ} {x : Φ.obj (openIntervals α)}
    (hx : x ∈ Φ.deg _ p) {y : Φ.obj (openIntervals α')} (hy : y ∈ Φ.deg _ q) :
    (l.disjointUnion r).value (discValues Φ)
        (Φ.perm (IntervalPerm.ofEq (openIntervals_union α α').symm)
          (Φ.comparison (openIntervals α) (openIntervals α') (x ⊗ₜ y))) =
      (p * r.degree dim).negOnePow •
        Φ.perm (IntervalPerm.ofEq (openIntervals_union β β').symm)
          (Φ.comparison (openIntervals β) (openIntervals β')
            (l.value (discValues Φ) x ⊗ₜ r.value (discValues Φ) y)) := by
  set g := l.disjointUnion r with hg
  have hgs : g.IsNodal := hl.disjointUnion hr
  have hαu : (α.union α').numClosed = 0 := show α.numClosed + α'.numClosed = 0 by omega
  set jl : CornerTag L → CornerTag L := Prod.map (Sum.map (2 * ·) id) id with hjl
  set jr : CornerTag L → CornerTag L := Prod.map (Sum.map (2 * · + 1) (β.numOpen + ·)) id with hjr
  have hjl2 : ∀ i, Prod.snd (jl i) = Prod.snd i := fun _ => rfl
  have hjr2 : ∀ i, Prod.snd (jr i) = Prod.snd i := fun _ => rfl
  have hjl_inj : Function.Injective jl :=
    (two_mul_injective.sumMap Function.injective_id).prodMap Function.injective_id
  have hjr_inj : Function.Injective jr :=
    (two_mul_add_one_injective.sumMap (add_right_injective _)).prodMap Function.injective_id
  obtain ⟨El, Er, Al, Ar, hcl, hcr, hfl, hfr, heg, hag, hin, hval⟩ :=
    hl.exists_phases_disjointUnion Φ hr hα hβ hα' hβ' hjl2 hjr2 hjl_inj hjr_inj (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  set Sl := l.inTags.map jl with hSl
  set Sr := r.inTags.map jr with hSr
  set Tl := (outTags β).map jl with hTl
  set Tr := (outTags β').map jr with hTr
  have hpl : (Sl ++ emitted El).Perm (Tl ++ absorbed Al) := by
    have h := (hl.perm_phase (discValues Φ) hα hβ).map jl
    rw [List.map_append, List.map_append, ← emitted_retag _ hcl, ← absorbed_retag _ hfl] at h
    exact h
  have hpr : (Sr ++ emitted Er).Perm (Tr ++ absorbed Ar) := by
    have h := (hr.perm_phase (discValues Φ) hα' hβ').map jr
    rw [List.map_append, List.map_append, ← emitted_retag _ hcr, ← absorbed_retag _ hfr] at h
    exact h
  have hN : ((Sl ++ (Sr ++ emitted Er)) ++ emitted El).Nodup := by
    have h := hgs.nodup_phase (Φ := Φ) hαu
    rw [heg, hin, emitted_append] at h
    simpa [List.append_assoc] using h
  have hN₁ : (Sl ++ (Sr ++ emitted Er)).Nodup := hN.of_append_left
  have hswap : ∀ A B C : List (CornerTag L), ((A ++ B) ++ C).Perm ((A ++ C) ++ B) := fun A B C => by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left A
  have hN₂ : (Tr ++ (Sl ++ emitted El)).Nodup := by
    refine List.Nodup.of_append_left (l₂ := absorbed Ar) (List.Perm.nodup ?_ hN)
    refine ((hpr.append_left Sl).append_right _).trans ?_
    rw [← List.append_assoc Sl Tr]
    exact (hswap _ _ _).trans ((List.perm_append_comm.append_right _).append_right _ |>.trans
      (by simp [List.append_assoc]))
  have hcmpE : ∀ c ∈ g.emitters Φ, c.PassesComparison := by
    intro c hc
    obtain ⟨z, -, hzc⟩ := List.mem_filterMap.1 hc
    cases z <;> simp only [CellItem.emitter, Option.map_eq_some_iff, reduceCtorEq] at hzc <;>
      obtain ⟨i, -, rfl⟩ := hzc <;> exact Emitter.passesComparison_ofDisc _ _ _
  have hcmpA : ∀ f ∈ g.absorbers (discValues Φ), f.PassesComparison := by
    intro f hf
    obtain ⟨w, hw, hwf⟩ := List.mem_filterMap.1 hf
    obtain ⟨A, e, op, U, hU, rfl, -⟩ := exists_operator Φ f (hgs.absorber_isValue hαu hw hwf)
    exact Absorber.passesComparison_ofOperator op U hU
  rw [heg] at hcmpE
  rw [hag] at hcmpA
  -- the values of the two cells on common tags
  set x₀ := Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x with hx₀
  set y₀ := Φ.perm (IntervalPerm.ofEq r.map_snd_inTags.symm) y with hy₀
  set X := phaseMap (l.emitters Φ) (l.absorbers (discValues Φ)) l.inTags (outTags β) x₀ with hX
  set Y := phaseMap (r.emitters Φ) (r.absorbers (discValues Φ)) r.inTags (outTags β') y₀ with hY
  have eX : phaseMap El Al Sl Tl (retag hjl2 l.inTags x₀) = retag hjl2 (outTags β) X :=
    phaseMap_retag hjl2 hjl_inj hcl hfl (hl.perm_phase (discValues Φ) hα hβ)
      (hl.nodup_phase hα) x₀
  have eY : phaseMap Er Ar Sr Tr (retag hjr2 r.inTags y₀) = retag hjr2 (outTags β') Y :=
    phaseMap_retag hjr2 hjr_inj hcr hfr (hr.perm_phase (discValues Φ) hα' hβ')
      (hr.nodup_phase hα') y₀
  have hx₁ : retag hjl2 l.inTags x₀ ∈ Φ.deg _ p := Φ.perm_mem _ (Φ.perm_mem _ hx)
  have hy₁ : retag hjr2 r.inTags y₀ ∈ Φ.deg _ q := Φ.perm_mem _ (Φ.perm_mem _ hy)
  have hY₁ := phaseMap_mem (cs := Er) (fs := Ar) (T := Tr) hy₁
  have k₁ := slotComparison_phaseMap (cs := Er) (fs := Ar)
    (fun c hc => hcmpE c (List.mem_append_right _ hc))
    (fun f hf => hcmpA f (List.mem_append_right _ hf)) hpr hN₁ hx₁ (retag hjr2 r.inTags y₀)
  have k₂ := slotComparison_phaseMap_left (cs := El) (fs := Al)
    (fun c hc => hcmpE c (List.mem_append_left _ hc))
    (fun f hf => hcmpA f (List.mem_append_left _ hf)) hpl hN₂ hY₁ hx₁
  rw [eY] at k₁
  rw [eX, eY, k₁, LinearMap.map_smul_of_tower] at k₂
  -- the two sides of the statement
  have hdeg : Emitter.totalDeg Er + Absorber.totalDeg Ar = r.degree dim := by
    obtain ⟨hA, hE⟩ := hr.totalDeg_phases (Φ := Φ) hα' (List.Subset.refl r)
    rw [degree_eq_add hα' hβ' r, ← hA, ← hE]
    refine congrArg₂ (fun a b : List ℤ => a.sum + b.sum) ?_ ?_ <;> symm
    · exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2
        (List.forall₂_map_right_iff.2 (hcr.imp fun _ _ h => h.deg_eq.symm))
    · exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2
        (List.forall₂_map_right_iff.2 (hfr.imp fun _ _ h => h.deg_eq.symm))
  have hu : (Tl ++ Tr).map Prod.snd = openIntervals (β.union β') := by
    rw [openIntervals_union, ← map_snd_outTags, ← map_snd_outTags, List.map_append, hTl, hTr,
      List.map_map, List.map_map]
    rfl
  rw [hval (by rw [← hin]; exact (g.map_snd_inTags).symm) hu]
  have ecmp : ∀ {a a' b b' : List (L × L)} (e : a = a') (e' : b = b') (v : Φ.obj a)
      (v' : Φ.obj b), Φ.comparison a' b' (Φ.perm (IntervalPerm.ofEq e) v ⊗ₜ
          Φ.perm (IntervalPerm.ofEq e') v') =
        Φ.perm (IntervalPerm.ofEq (congrArg₂ (· ++ ·) e e')) (Φ.comparison a b (v ⊗ₜ v')) := by
    rintro a _ b _ rfl rfl v v'
    simp only [Φ.perm_ofEq_self]
  simp only [retag, hx₀, hy₀, IntervalFunctor.slotComparison, LinearMap.comp_apply,
    Φ.perm_ofEq_trans, ecmp, hdeg] at k₂
  simp only [value, LinearMap.smul_apply, LinearMap.comp_apply, ← Units.smul_def,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, LinearMap.map_smul_of_tower,
    ← hx₀, ← hy₀, ← hX, ← hY, Φ.perm_ofEq_trans, ecmp, smul_smul]
  have h := congrArg (fun z => (p * r.degree dim).negOnePow • Φ.perm (IntervalPerm.ofEq hu) z) k₂
  simp only [LinearMap.map_smul_of_tower, smul_smul, Φ.perm_ofEq_trans, Int.units_mul_self,
    one_smul] at h
  rw [← h, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨0, by ring⟩

end IsNodal

end CellList

end ChainFactorization
