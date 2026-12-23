/-
The value of a cell respects the reversal of an edge and the rotation of a disc.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.Zigzag
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.Reorder

/-!
# Symmetries of the value of a cell

Reversing an edge exchanges the two outputs of a copairing and costs `(-1) ^ d`; moving the first
slot of a disc to the end is cyclic symmetry and costs `(-1) ^ (n - 3)` for `n ≥ 3` slots.

## Main results

* `CellList.IsNodal.value_reverse`, `CellList.IsNodal.value_rotate`.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

namespace UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type*} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

/-- Alike lists of emitters stay alike when emitters acting earlier are added. -/
theorem Emitter.EmitsLike.append {cs cs' : List (Emitter Φ lab)} {e : ℤ} (h : EmitsLike cs e cs')
    (r : List (Emitter Φ lab)) : EmitsLike (cs ++ r) e (cs' ++ r) := by
  refine ⟨by simpa [emitted_append] using h.1.append_left _, fun S hN x => ?_⟩
  have hN₀ : ((S ++ emitted r) ++ emitted cs).Nodup := by simpa [emitted_append] using hN
  have hN' : (S ++ emitted (cs' ++ r)).Nodup := by
    refine List.Perm.nodup_iff ?_ |>.1 hN
    simpa [emitted_append] using (h.1.append_left (emitted r)).append_left S
  have hp : ((S ++ emitted r) ++ emitted cs).Perm (S ++ emitted (cs ++ r)) := by
    simp [emitted_append]
  rw [emit_append cs r hN, emit_append cs' r hN', Φ.relabel_trans hp,
    ← Φ.relabel_trans (T := (S ++ emitted r) ++ emitted cs') (h.1.append_left _), h.2 _ hN₀,
    LinearMap.map_smul_of_tower]

/-- Alike lists of absorbers stay alike when absorbers acting earlier are added. -/
theorem Absorber.AbsorbsLike.append {fs fs' : List (Absorber Φ lab)} {e : ℤ}
    (h : AbsorbsLike fs e fs') (r : List (Absorber Φ lab)) :
    AbsorbsLike (fs ++ r) e (fs' ++ r) := by
  refine ⟨by simpa [absorbed_append] using h.1.append_right _, fun S hN x => ?_⟩
  have hN₀ : ((S ++ absorbed fs) ++ absorbed r).Nodup := by simpa [absorbed_append] using hN
  have hp : (S ++ absorbed (fs ++ r)).Perm (S ++ absorbed (fs' ++ r)) := by
    simpa [absorbed_append] using (h.1.append_right (absorbed r)).append_left S
  rw [absorb_append fs r hN, absorb_append fs' r (hp.nodup_iff.1 hN),
    h.2 _ hN₀.of_append_left, Φ.relabel_trans hp,
    ← absorb_relabel r (h.1.append_left S) hN₀, Φ.relabel_trans (by simp [absorbed_append])]

/-- Two absorbing operators that differ by a reordering of their intervals. -/
theorem Absorber.absorbsLike_ofOperator {A A' : List (Λ × Λ)} {p q e : ℤ} {f : Φ.Operator A [] p}
    {g : Φ.Operator A' [] q} {σ : IntervalPerm A A'} (T T' : List ι) (hT : T.map lab = A)
    (hT' : T'.map lab = A') (hp : T.Perm T')
    (hkeep : (((IntervalPerm.ofEq hT).trans σ).trans (IntervalPerm.ofEq hT'.symm)).KeepsTags lab)
    (hfg : ∀ α x, f.app α x = e.negOnePow •
      g.app α (Φ.perm ((IntervalPerm.refl α).append σ) x)) :
    AbsorbsLike [Absorber.ofOperator f T hT] e [Absorber.ofOperator g T' hT'] := by
  subst hT hT'
  refine ⟨hp.append_right [], fun S hN x => ?_⟩
  have hN₁ : (S ++ T).Nodup := by
    have h : (S ++ (T ++ [])).Nodup := hN
    simpa using h
  have hq : (S ++ T).Perm (S ++ T') := hp.append_left S
  revert x
  change ∀ x : Φ.obj ((S ++ (T ++ [])).map lab), _
  intro x
  show Φ.perm _ (f.app _ (Φ.perm _ (Φ.relabel lab ((S ++ T) ++ []) (S ++ T)
      (Φ.relabel lab (S ++ (T ++ [])) ((S ++ T) ++ []) x)))) =
    e.negOnePow • Φ.perm _ (g.app _ (Φ.perm _ (Φ.relabel lab ((S ++ T') ++ []) (S ++ T')
      (Φ.relabel lab (S ++ (T' ++ [])) ((S ++ T') ++ [])
        (Φ.relabel lab (S ++ (T ++ [])) (S ++ (T' ++ [])) x)))))
  rw [Φ.relabel_trans (S := S ++ (T ++ [])) (T := (S ++ T) ++ []) (by simp),
    Φ.relabel_trans (S := S ++ (T' ++ [])) (T := (S ++ T') ++ []) (by simp),
    Φ.relabel_trans (S := S ++ (T ++ [])) (T := S ++ (T' ++ [])) (by simpa using hq),
    ← Φ.relabel_trans (S := S ++ (T ++ [])) (T := S ++ T) (U := S ++ T') (by simp)]
  generalize Φ.relabel lab (S ++ (T ++ [])) (S ++ T) x = y
  rw [Φ.relabel_eq_perm hq hN₁
    (((IntervalPerm.keepsTags_refl (lab := lab) (S := S)).append hkeep)), hfg,
    LinearMap.map_smul_of_tower]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  simp only [← Φ.perm_trans]
  refine congrArg (fun τ => Φ.perm τ y) (IntervalPerm.ext_val fun i => ?_)
  have := i.isLt
  simp only [IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_append,
    IntervalPerm.val_refl]
  split_ifs <;> rfl

end UnitalExtendedCalabiYau

namespace CellList

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ} {α β : OpenClosedBoundary L}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim}

/-- Reversing an edge multiplies the value by `(-1) ^ d`. -/
theorem IsNodal.value_reverse {pre post : CellList α β} {a b : ℕ}
    (hl : IsNodal (pre ++ CellItem.edge a b :: post)) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) :
    value (discValues Φ) (pre ++ CellItem.edge a b :: post) =
      (dim.negOnePow : ℤ) • value (discValues Φ) (pre ++ CellItem.edge b a :: post) := by
  have hl' := hl.reverse
  have hT : intervalAt (pre ++ CellItem.edge b a :: post : CellList α β) =
      intervalAt (pre ++ CellItem.edge a b :: post : CellList α β) :=
    hl.intervalAt_eq_of_slotTags hα hl'
      (by simp [CellList.slotTags, CellItem.slotTags, CellItem.word])
  have hx : (CellItem.edge a b : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)) ∈ pre ++ CellItem.edge a b :: post := by simp
  obtain ⟨p, q, hb, hbb, hab⟩ := hl.exists_intervalAt hα
    (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
  obtain ⟨p', q', ha, hba, haa⟩ := hl.exists_intervalAt hα
    (hl.end_mem_slots hx (a := a) (by simp [CellItem.ends]))
  obtain ⟨h₁, h₂⟩ := hl.edge_labels a b hx
  rw [haa, hbb] at h₁
  rw [hab, hba] at h₂
  simp only [Option.some.injEq] at h₁ h₂
  subst h₁ h₂
  have hc : EmitsLike ((pre ++ CellItem.edge a b :: post : CellList α β).emitters Φ) dim
      ((pre ++ CellItem.edge b a :: post : CellList α β).emitters Φ) := by
    rw [emitters, emitters, hT]
    simp only [List.filterMap_append, List.filterMap_cons, CellItem.emitter, hb, ha,
      Option.map_some]
    refine EmitsLike.prepend ?_ _
    exact EmitsLike.append (cs := [copair Φ (Sum.inl b) (Sum.inl a) q' q])
      (cs' := [copair Φ (Sum.inl a) (Sum.inl b) q q'])
        (emitsLike_copairing (lab := (Prod.snd : CornerTag L → L × L))
        (u := (Sum.inl b, (q', q))) (v := (Sum.inl a, (q, q'))) (a := q') (b := q) rfl rfl) _
  have hf : AbsorbsLike ((pre ++ CellItem.edge a b :: post : CellList α β).absorbers (discValues Φ))
      0 ((pre ++ CellItem.edge b a :: post : CellList α β).absorbers (discValues Φ)) := by
    simp only [absorbers, List.filterMap_append, List.filterMap_cons, CellItem.absorber]
    exact AbsorbsLike.refl _
  have hin : inTags (pre ++ CellItem.edge b a :: post : CellList α β) =
      inTags (pre ++ CellItem.edge a b :: post : CellList α β) := by
    simp [inTags, List.filterMap_cons, CellItem.openInIndex]
  rw [value_eq_of_like hl hα hβ hin hc hf]
  congr 2
  rw [Int.negOnePow_eq_iff]
  have hexp : ∀ (u : CellList α β), phaseExp dim (u ++ CellItem.edge b a :: post) =
      phaseExp dim (u ++ CellItem.edge a b :: post) := by
    intro u
    induction u with
    | nil => simp [phaseExp_cons, CellItem.emitDegree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount]
    | cons z u ih =>
      rw [List.cons_append, List.cons_append, phaseExp_cons, phaseExp_cons, ih, discDegree_append,
        discDegree_append, discDegree_cons, discDegree_cons]
      rfl
  exact ⟨phaseExp dim (pre ++ CellItem.edge a b :: post), by rw [hexp pre]; ring⟩

/-- The path of branes of a rotated word. -/
theorem branePath_snoc (h : ℕ × L) (t : List (ℕ × L)) :
    branePath (t ++ [h]) = (h :: t).map Prod.snd := by
  have e : ((h :: t).rotate 1).rotate ((h :: t).length - 1) = h :: t := by
    rw [List.rotate_rotate, show 1 + ((h :: t).length - 1) = (h :: t).length by simp; omega,
      List.rotate_length]
  rw [List.rotate_cons_succ, List.rotate_zero] at e
  rw [branePath, show (t ++ [h]).length = (h :: t).length by simp, e]

/-- A disc changes by `(-1) ^ (n - 3)` when its first slot becomes the last. -/
theorem absorbsLike_rotate (h : ℕ × L) (t : List (ℕ × L)) :
    AbsorbsLike [(discValues Φ).disc (h :: t)] ((t.length + 1 - 3 : ℕ) : ℤ)
      [(discValues Φ).disc (t ++ [h])] := by
  rcases t with _ | ⟨k, t⟩
  · exact AbsorbsLike.refl _
  obtain ⟨a, c, M, hM⟩ : ∃ a c M, branePath (h :: k :: t) = a :: c :: M := by
    have hlen := length_branePath (h :: k :: t)
    rcases hv : branePath (h :: k :: t) with _ | ⟨a, _ | ⟨c, M⟩⟩ <;> simp [hv] at hlen
    exact ⟨a, c, M, rfl⟩
  have hM' : branePath ((k :: t) ++ [h]) = c :: (M ++ [a]) := by
    have e₁ : ((h :: k :: t).map Prod.snd) =
        ((h :: k :: t).map Prod.snd).rotate ((h :: k :: t).length - 1 + 1) := by
      rw [show (h :: k :: t).length - 1 + 1 = ((h :: k :: t).map Prod.snd).length by simp,
        List.rotate_length]
    rw [branePath_snoc, e₁, ← List.rotate_rotate, ← List.map_rotate,
      show ((h :: k :: t).rotate ((h :: k :: t).length - 1)).map Prod.snd = a :: c :: M from hM]
    simp [List.rotate_cons_succ]
  have hT : cornerTags ((k :: t) ++ [h]) = (cornerTags (h :: k :: t)).rotate 1 := by
    rw [← cornerTags_rotate]
    simp [List.rotate_cons_succ]
  have hlenM : M.length = t.length := by
    have hlen := length_branePath (h :: k :: t)
    rw [hM] at hlen
    simpa using hlen
  simp only [discValues, wordAbsorber, List.cons_ne_nil, ↓reduceDIte, List.cons_append]
  have gen : ∀ (A A' : List L) (hA : A = a :: c :: M) (hA' : A' = c :: (M ++ [a])) (hn : A ≠ [])
      (hn' : A' ≠ []) {p q : ℤ} (ep : _ = p) (eq : _ = q) (T T' : List (CornerTag L))
      (hTA : T.map Prod.snd = closedArcs A) (hTA' : T'.map Prod.snd = closedArcs A')
      (_ : T' = T.rotate 1),
      AbsorbsLike [Absorber.ofOperator ((Φ.discFunctional A hn).castDeg ep) T hTA]
        ((t.length + 2 - 3 : ℕ) : ℤ)
        [Absorber.ofOperator ((Φ.discFunctional A' hn').castDeg eq) T' hTA'] := by
    rintro _ _ rfl rfl hn hn' p q ep eq T T' hTA hTA' rfl
    refine absorbsLike_ofOperator (σ := rotation a c M) T _ hTA hTA' (List.rotate_perm T 1).symm
      ?_ fun α x => ?_
    · intro i
      have hlen : T.length = M.length + 2 := by
        have h := congrArg List.length hTA
        simp [closedArcs, arcs] at h
        omega
      have hi : (i : ℕ) < M.length + 2 := by
        have := i.isLt
        simp only [List.length_map, hlen] at this
        exact this
      simp only [List.get_eq_getElem, List.getElem_rotate, Fin.val_cast]
      congr 1
      rw [IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_trans, val_rotation,
        IntervalPerm.val_ofEq, hlen]
      simp only [arcs, List.length_zip, List.tail_cons, List.length_cons]
      rcases Nat.lt_or_ge (i : ℕ) 1 with h0 | h0
      · rw [if_pos h0, show min (M.length + 1) M.length + 1 + (i : ℕ) + 1 = M.length + 2 by omega,
          Nat.mod_self]
        omega
      · rw [if_neg (by omega), show (i : ℕ) - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
    · have hr := Φ.discFunctional_rotate a c M α x
      simp only [List.length_cons, hlenM] at hr
      exact hr
  exact gen _ _ hM hM' _ _ _ _ _ _ _ _ hT

/-- Moving the first slot of a disc to the end multiplies the value by the sign of the rotation. -/
theorem IsNodal.value_rotate {pre post : CellList α β} {h : ℕ × Option L}
    {t : List (ℕ × Option L)} (hl : IsNodal (pre ++ CellItem.disc (h :: t) :: post))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    value (discValues Φ) (pre ++ CellItem.disc (h :: t) :: post) =
      CellItem.rotationSign (h :: t) •
        value (discValues Φ) (pre ++ CellItem.disc (t ++ [h]) :: post) := by
  have hl' := hl.rotate
  obtain ⟨v, hv, hw⟩ := hl.exists_corners hα
    (x := CellItem.disc (h :: t)) (by simp)
  simp only [CellItem.word] at hv hw
  obtain ⟨h₀, t₀, rfl⟩ : ∃ h₀ t₀, v = h₀ :: t₀ := by
    rcases v with _ | ⟨h₀, t₀⟩
    · simp at hw
    · exact ⟨_, _, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have hcorn : corners (t₀.map (fun q => (q.1, some q.2)) ++ [(h₀.1, some h₀.2)]) = t₀ ++ [h₀] := by
    simp [corners, List.filterMap_map]
  have hT := hl.intervalAt_eq_of_slotTags hα hl' (by
    simp only [CellList.slotTags, List.flatMap_append, List.flatMap_cons, CellItem.slotTags,
      CellItem.word, hv, hcorn]
    refine (List.Perm.append_right _ ?_).append_left _
    rw [show t₀ ++ [h₀] = (h₀ :: t₀).rotate 1 by simp [List.rotate_cons_succ], cornerTags_rotate]
    exact (List.rotate_perm _ 1).symm)
  have hc : EmitsLike
      ((pre ++ CellItem.disc ((h₀.1, some h₀.2) :: t₀.map fun q => (q.1, some q.2)) :: post :
        CellList α β).emitters Φ) 0
      ((pre ++ CellItem.disc ((t₀.map fun q => (q.1, some q.2)) ++ [(h₀.1, some h₀.2)]) :: post :
        CellList α β).emitters Φ) := by
    rw [emitters, emitters, hT]
    simp only [List.filterMap_append, List.filterMap_cons, CellItem.emitter]
    exact EmitsLike.refl _
  have hf : AbsorbsLike
      ((pre ++ CellItem.disc ((h₀.1, some h₀.2) :: t₀.map fun q => (q.1, some q.2)) :: post :
        CellList α β).absorbers (discValues Φ)) ((t₀.length + 1 - 3 : ℕ) : ℤ)
      ((pre ++ CellItem.disc ((t₀.map fun q => (q.1, some q.2)) ++ [(h₀.1, some h₀.2)]) :: post :
        CellList α β).absorbers (discValues Φ)) := by
    simp only [absorbers, List.filterMap_append, List.filterMap_cons, CellItem.absorber, hv, hcorn]
    exact ((absorbsLike_rotate h₀ t₀).append _).prepend _
  rw [value_eq_of_like hl hα hβ ?_ hc hf]
  · congr 1
    simp only [CellItem.rotationSign, List.length_cons, List.length_map]
    congr 1
    rw [Int.negOnePow_eq_iff]
    refine ⟨phaseExp dim (pre ++ CellItem.disc
      ((h₀.1, some h₀.2) :: t₀.map fun q => (q.1, some q.2)) :: post), ?_⟩
    have hexp : ∀ (u : CellList α β) (w w' : List (ℕ × Option L)), w.length = w'.length →
        phaseExp dim (u ++ CellItem.disc w :: post) =
          phaseExp dim (u ++ CellItem.disc w' :: post) := by
      intro u w w' e
      induction u with
      | nil => simp [phaseExp_cons, CellItem.emitDegree]
      | cons z u ih =>
        rw [List.cons_append, List.cons_append, phaseExp_cons, phaseExp_cons, ih,
          discDegree_append, discDegree_append, discDegree_cons, discDegree_cons]
        simp [CellItem.absorbDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount, e]
    rw [hexp pre (t₀.map (fun q => (q.1, some q.2)) ++ [(h₀.1, some h₀.2)])
      ((h₀.1, some h₀.2) :: t₀.map fun q => (q.1, some q.2)) (by simp)]
    ring
  · simp [inTags, List.filterMap_cons, CellItem.openInIndex]

end CellList

end ChainFactorization
