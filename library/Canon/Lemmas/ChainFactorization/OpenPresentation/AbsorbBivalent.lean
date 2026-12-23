/-
A disc with two slots is absorbed by an edge that meets it.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.NormalForm

/-!
# Absorbing a disc with two slots

A disc with two slots is a pairing and an edge at it a copairing; by the zigzag law the two
together rename one tag, which is the same as moving the end of the other edge at the disc.

## Main results

* `CellList.IsNodal.value_absorbBivalent`.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {L : Type u} {K : Type w} [CommRing K] {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The value of a disc with two slots is the pairing. -/
theorem absorbsLike_disc_pair (a b : ℕ) (p q : L) :
    AbsorbsLike [(discValues Φ).disc [(a, p), (b, q)]] 0
      [Absorber.ofDisc (Φ := Φ) (.pairing q p) rfl [(Sum.inl a, (q, p)), (Sum.inl b, (p, q))]
        rfl] := by
  have hne : [(a, p), (b, q)] ≠ [] := List.cons_ne_nil _ _
  rw [show (discValues Φ).disc [(a, p), (b, q)] = Absorber.ofOperator
      ((Φ.discFunctional (branePath [(a, p), (b, q)]) (branePath_ne_nil hne)).castDeg
        (show _ = ((([(a, p), (b, q)].length - 3 : ℕ) : ℤ) + dim) by rw [length_branePath]))
      (cornerTags [(a, p), (b, q)]) (map_snd_cornerTags _) from by
        simp only [discValues, wordAbsorber, dif_neg hne]]
  refine ⟨List.Perm.refl _, fun S hN x => ?_⟩
  rw [Int.negOnePow_zero, one_smul]
  erw [Φ.relabel_refl hN]
  set T : List (CornerTag L) := [(Sum.inl a, (q, p)), (Sum.inl b, (p, q))]
  have hS : (S ++ []).Nodup := by simpa using hN.of_append_left
  show Φ.perm _ ((Φ.act (.pairing q p) (S.map Prod.snd)) (Φ.perm _ _)) =
    Φ.relabel Prod.snd (S ++ []) S (Φ.slotAct Prod.snd (.pairing q p) _ (O := []) rfl S _)
  rw [Φ.relabel_eq_ofEq (List.append_nil S) hS]
  exact (Φ.perm_ofEq_trans _ _ _).symm

namespace CellList

variable {Φ} {α β : OpenClosedBoundary L}

/-- A disc with two slots next to an edge at it may be absorbed by the edge. -/
theorem IsNodal.value_absorbBivalent {pre post : CellList α β} {a b y : ℕ} {la lb : Option L}
    (hy : y ≠ b)
    (hl : IsNodal (pre ++ CellItem.disc [(a, la), (b, lb)] :: CellItem.edge y a :: post))
    (hl' : IsNodal ((pre ++ post).map (CellItem.mapEnds fun x => if x = b then y else x) :
      CellList α β))
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    value (discValues Φ) (pre ++ CellItem.disc [(a, la), (b, lb)] :: CellItem.edge y a :: post) =
      value (discValues Φ)
        ((pre ++ post).map (CellItem.mapEnds fun x => if x = b then y else x) : CellList α β) := by
  classical
  set g : ℕ → ℕ := fun x => if x = b then y else x with hg
  set D2 : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) :=
    CellItem.disc [(a, la), (b, lb)] with hD2
  set E : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) :=
    CellItem.edge y a with hE
  set R : CellList α β := pre ++ post with hR
  set l₁ : CellList α β := E :: R ++ [D2] with hl₁def
  have hperm : (pre ++ D2 :: E :: post).Perm l₁ := by
    have h₁ : (pre ++ D2 :: E :: post).Perm (D2 :: E :: R) :=
      List.perm_middle.trans ((List.perm_middle (l₁ := pre)).cons _)
    exact h₁.trans (List.perm_append_singleton D2 (E :: R)).symm
  have hl₁ : l₁.IsNodal := hl.of_perm hperm
  obtain ⟨v, hv, hw⟩ := hl.exists_corners hα (x := D2) (by simp)
  simp only [hD2, CellItem.word] at hv hw
  obtain ⟨pa, qb, rfl⟩ : ∃ pa qb, v = [(a, pa), (b, qb)] := by
    rcases v with _ | ⟨⟨a', pa⟩, _ | ⟨⟨b', qb⟩, _ | _⟩⟩ <;> simp at hw
    obtain ⟨⟨rfl, -⟩, rfl, -⟩ := hw
    exact ⟨pa, qb, rfl⟩
  -- the intervals at the three slots
  have htags : ∀ t ∈ [((Sum.inl a : ℕ ⊕ ℕ), (qb, pa)), (Sum.inl b, (pa, qb))],
      t ∈ l₁.slotTags := fun t ht =>
    List.mem_flatMap.2 ⟨D2, by simp [hl₁def],
      by rw [CellItem.slotTags, hD2, CellItem.word, hv]; exact ht⟩
  have hIa := hl₁.intervalAt_of_mem hα (htags _ List.mem_cons_self)
  have hIb := hl₁.intervalAt_of_mem hα (htags _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hEm : E ∈ l₁ := by simp [hl₁def]
  obtain ⟨py, qy, hIy, hby, hay⟩ := hl₁.exists_intervalAt hα
    (hl₁.end_mem_slots hEm (a := y) (by simp [hE, CellItem.ends]))
  obtain ⟨pa', qa', hIa', hba, haa⟩ := hl₁.exists_intervalAt hα
    (hl₁.end_mem_slots hEm (a := a) (by simp [hE, CellItem.ends]))
  obtain ⟨h₁, h₂⟩ := hl₁.edge_labels y a hEm
  rw [hay, hba] at h₁
  rw [haa, hby] at h₂
  rw [hIa] at hIa'
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂ hIa'
  obtain ⟨e₁, e₂⟩ := hIa'
  have hpy : py = pa := h₂.symm.trans e₂.symm
  have hqy : qy = qb := h₁.trans e₁.symm
  rw [hpy, hqy] at hIy
  clear h₁ h₂ hby hay hba haa e₁ e₂ hpy hqy
  -- the names in play
  have hends : ∀ x ∈ R, y ∉ x.ends := fun x hx hyx => by
    have hn := hl₁.nodup_ends
    rw [hl₁def, List.cons_append, List.map_cons, List.flatten_cons, List.nodup_append] at hn
    exact hn.2.2 y (by simp [hE, CellItem.ends]) y
      (List.mem_flatten.2 ⟨_, List.mem_map_of_mem (List.mem_append_left _ hx), hyx⟩) rfl
  have hswap : ∀ {x}, x ∈ R → ∀ c ∈ x.ends, Equiv.swap b y c = g c := fun hx c hc => by
    by_cases hcb : c = b
    · subst hcb
      simp [hg]
    · rw [Equiv.swap_apply_of_ne_of_ne hcb fun e => hends _ hx (by rw [← e]; exact hc)]
      simp [hg, hcb]
  set j : CornerTag L → CornerTag L := renameTag (Equiv.swap b y) with hj
  set T₁ := l₁.intervalAt with hT₁
  have hsub : CellList.slotTags (R.map (CellItem.mapEnds g) : CellList α β) ⊆ l₁.slotTags := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := List.mem_flatMap.1 ht
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    refine List.mem_flatMap.2 ⟨x₀, by simp [hl₁def, hx₀], ?_⟩
    rwa [CellItem.slotTags, CellItem.word_mapEnds] at hxt
  have hT : ∀ {x}, x ∈ R → ∀ c ∈ x.ends,
      intervalAt (R.map (CellItem.mapEnds g) : CellList α β) (g c) = T₁ c := by
    intro x hx c hc
    have hm : g c ∈ CellList.slots (R.map (CellItem.mapEnds g) : CellList α β) :=
      hl'.end_mem_slots (List.mem_map_of_mem hx)
        (by rw [CellItem.ends_mapEnds]; exact List.mem_map_of_mem hc)
    rw [hl₁.intervalAt_eq_of_subset hα hl' hsub hm]
    by_cases hcb : c = b
    · subst hcb
      simp only [hg, if_true]
      exact hIy.trans hIb.symm
    · simp [hg, hcb, hT₁]
  -- the phases
  set c : CornerEmitter Φ := copair Φ (Sum.inl a) (Sum.inl y) qb pa with hc
  set Ec : List (CornerEmitter Φ) := R.filterMap (CellItem.emitter Φ T₁) with hEc
  set A : List (CornerAbsorber Φ) := R.filterMap (CellItem.absorber (discValues Φ)) with hA
  set F : CornerAbsorber Φ := (discValues Φ).disc [(a, pa), (b, qb)] with hF
  have he : l₁.emitters Φ = [c] ++ Ec := by
    rw [emitters, ← hT₁, hl₁def, hE, hD2, hEc, hc]
    simp [List.filterMap_append, List.filterMap_cons, CellItem.emitter, hIa]
  have ha : l₁.absorbers (discValues Φ) = A ++ [F] := by
    simp [absorbers, hl₁def, List.filterMap_append, List.filterMap_cons, hE, hD2,
      CellItem.absorber, hA, hF, hv]
  have ha' : CellList.absorbers (discValues Φ) (R.map (CellItem.mapEnds g) : CellList α β) = A := by
    rw [absorbers, List.filterMap_map, hA]
    exact List.filterMap_congr fun x _ => by cases x <;> rfl
  have hc' : List.Forall₂ (Emitter.Retags (lab := Prod.snd) (lab' := Prod.snd)
      (j := j) fun _ => rfl) Ec
      (CellList.emitters Φ (R.map (CellItem.mapEnds g) : CellList α β)) := by
    rw [emitters, List.filterMap_map, hEc]
    refine forall₂_filterMap fun x hx => ?_
    cases x with
    | edge p q =>
      obtain ⟨i₁, i₂, hq, -⟩ := hl₁.exists_intervalAt hα (hl₁.end_mem_slots
        (x := CellItem.edge p q) (by simp [hl₁def, hx]) (a := q) (by simp [CellItem.ends]))
      simp only [Function.comp_apply, CellItem.mapEnds, CellItem.emitter,
        hT hx q (by simp [CellItem.ends]), hT₁, hq, Option.map_some]
      refine Option.Rel.some ?_
      rw [← hswap hx q (by simp [CellItem.ends]), ← hswap hx p (by simp [CellItem.ends])]
      exact Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd) (j := j)
        (g := .copairing i₁ i₂) (fun _ => rfl) (renameTag_injective (Equiv.injective _)) rfl
        [(Sum.inl q, (i₁, i₂)), (Sum.inl p, (i₂, i₁))] rfl
    | openOut o q =>
      obtain ⟨i₁, i₂, hq, -⟩ := hl₁.exists_intervalAt hα (hl₁.end_mem_slots
        (x := CellItem.openOut o q) (by simp [hl₁def, hx]) (a := q) (by simp [CellItem.ends]))
      simp only [Function.comp_apply, CellItem.mapEnds, CellItem.emitter,
        hT hx q (by simp [CellItem.ends]), hT₁, hq, Option.map_some]
      refine Option.Rel.some ?_
      rw [← hswap hx q (by simp [CellItem.ends])]
      exact Emitter.retags_ofDisc (lab := Prod.snd) (lab' := Prod.snd) (j := j)
        (g := .copairing i₁ i₂) (fun _ => rfl) (renameTag_injective (Equiv.injective _)) rfl
        [(Sum.inl q, (i₁, i₂)), (Sum.inr o.val, (i₂, i₁))] rfl
    | _ => exact Option.Rel.none
  have hin : CellList.inTags (R.map (CellItem.mapEnds g) : CellList α β) = l₁.inTags.map j := by
    rw [inTags, inTags, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    obtain ⟨⟨o', p⟩, hp, rfl⟩ := List.mem_map.1 (hl₁.openIn_perm.mem_iff.2 (List.mem_finRange o))
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    cases x with
    | openIn i k =>
      simp only [CellItem.openInIndex, Option.some.injEq, Prod.mk.injEq] at hxp
      obtain ⟨rfl, rfl⟩ := hxp
      have hxR : CellItem.openIn i k ∈ R := by
        simpa [hl₁def, hE, hD2] using hx
      rw [hl'.lookup_openIn (a := g k) (List.mem_map.2 ⟨_, hxR, rfl⟩), Function.comp_apply,
        hl₁.lookup_openIn hx, Option.getD_some, Option.getD_some,
        ← hswap hxR k (by simp [CellItem.ends])]
      rfl
    | _ => simp [CellItem.openInIndex] at hxp
  -- the two values
  have hsign : value (discValues Φ) (pre ++ D2 :: E :: post) =
      ((dim * (R.degree dim) + dim).negOnePow : ℤ) • l₁.value (discValues Φ) := by
    have s₁ := IsNodal.value_block_swap (Φ := Φ) hα hβ [] (pre ++ [D2]) [E] post
      (by simpa using hl)
    have h₂ : IsNodal ([E] ++ pre ++ ([D2] ++ (post ++ []))) := by
      refine hl.of_perm ?_
      simpa using (List.perm_middle (l₁ := pre ++ [D2]) (a := E) (l₂ := post))
    have s₂ := IsNodal.value_block_swap (Φ := Φ) hα hβ ([E] ++ pre) [D2] post [] h₂
    simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at s₁ s₂
    rw [s₁, s₂, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 1
    · congr 1
      rw [Int.negOnePow_eq_iff]
      obtain ⟨m, hm⟩ := Int.even_mul_succ_self dim
      refine ⟨-(dim * pre.degree dim) - m, ?_⟩
      simp only [hR, hD2, hE, CellList.degree, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, List.length_cons, List.length_nil]
      push_cast
      linear_combination (-1 : ℤ) * hm
    · simp [hl₁def, hR]
  have hexp : ((phaseExp dim l₁ + (dim * R.degree dim + dim)).negOnePow : ℤˣ) =
      (phaseExp dim (R.map (CellItem.mapEnds g) : CellList α β)).negOnePow := by
    have hmapped : ∀ u : CellList α β,
        phaseExp dim (u.map (CellItem.mapEnds g)) = phaseExp dim u ∧
          discDegree dim (u.map (CellItem.mapEnds g)) = discDegree dim u := by
      intro u
      induction u with
      | nil => exact ⟨rfl, rfl⟩
      | cons z u ih =>
        rw [List.map_cons, phaseExp_cons, phaseExp_cons, discDegree_cons, discDegree_cons, ih.1,
          ih.2]
        exact ⟨by cases z <;> rfl, by cases z <;> rfl⟩
    rw [(hmapped R).1, hl₁def, List.cons_append, phaseExp_cons, phaseExp_append, discDegree_append,
      degree_eq_add hα hβ R, Int.negOnePow_eq_iff]
    have hdd : ∃ k, dim * dim = dim + 2 * k := by
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self dim
      exact ⟨k, by linear_combination hk⟩
    obtain ⟨k, hk⟩ := hdd
    refine ⟨(R.map (CellItem.emitDegree dim)).sum * dim - k, ?_⟩
    simp only [hE, hD2, phaseExp, discDegree, CellItem.emitDegree, CellItem.degree,
      CellItem.cellDim, CellItem.detCount, List.length_cons, List.length_nil]
    push_cast
    linear_combination (-1 : ℤ) * hk
  rw [hsign, value, value, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    add_comm (dim * R.degree dim + dim), hexp]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply]
  have h := hl₁.perm_phase (discValues Φ) hα hβ
  have hN := hl₁.nodup_phase (Φ := Φ) hα
  rw [he, ha] at h
  rw [he] at hN
  set S := l₁.inTags with hS
  set U := S ++ emitted Ec with hU
  set x₀ := Φ.perm (IntervalPerm.ofEq l₁.map_snd_inTags.symm) x with hx₀
  set V := outTags β ++ absorbed A with hV
  set ta : CornerTag L := (Sum.inl a, (qb, pa)) with hta
  set tb : CornerTag L := (Sum.inl b, (pa, qb)) with htb
  set ty : CornerTag L := (Sum.inl y, (pa, qb)) with hty
  have hp : (U ++ [ta, ty]).Perm (V ++ [ta, tb]) := by
    have h' : ((S ++ (emitted Ec ++ ([] ++ [ta, ty])))).Perm
        (outTags β ++ (absorbed A ++ ([ta, tb] ++ []))) := by
      have e₁ : emitted ([c] ++ Ec) = emitted Ec ++ ([] ++ [ta, ty]) := by
        rw [emitted_append]; rfl
      have e₂ : absorbed (A ++ [F]) = absorbed A ++ ([ta, tb] ++ []) := by
        rw [absorbed_append, hF]
        exact congrArg _ (congrArg (· ++ []) (((discValues Φ).tags_disc _).trans rfl))
      rwa [e₁, e₂] at h
    simpa [hU, hV] using h'
  have hNU : (U ++ [ta, ty]).Nodup := by
    simpa [hU, emitted_append, hc, copair, Emitter.ofDisc] using hN
  have hp' : (U ++ [ta, ty]).Perm (V ++ [tb, ta]) :=
    hp.trans ((List.Perm.swap _ _ _).append_left V)
  have hnames : ((U ++ [ta, ty]).map Prod.fst).Nodup := by
    have hq : (U ++ [ta, ty]).Perm (outTags β ++ l₁.slotTags) := by
      refine hp.trans ?_
      rw [← l₁.absorbed_absorbers (discValues Φ) hβ, ha, absorbed_append, hF]
      refine List.Perm.of_eq ?_
      simp only [hV, absorbed_cons, absorbed_nil, (discValues Φ).tags_disc, List.append_assoc]
      rfl
    refine (hq.map Prod.fst).nodup_iff.2 ?_
    rw [List.map_append, List.nodup_append, hl₁.map_fst_slotTags hα]
    refine ⟨?_, hl₁.nodup_slots.map Sum.inl_injective, ?_⟩
    · rw [outTags, List.map_map]
      exact (List.nodup_finRange _).map fun o o' e => Fin.ext (Sum.inr.inj e)
    · intro n hn m hm
      simp only [outTags, List.map_map, List.mem_map] at hn hm
      obtain ⟨o, -, rfl⟩ := hn
      obtain ⟨k, -, rfl⟩ := hm
      simp
  have hfix : ∀ t ∈ U, t ≠ tb → j t = t := by
    intro t ht htb'
    have hne : ∀ u ∈ [ta, ty], t.1 ≠ u.1 := fun u hu e => by
      rw [List.map_append, List.nodup_append] at hnames
      exact hnames.2.2 _ (List.mem_map_of_mem ht) _ (List.mem_map_of_mem hu) e
    have hbU : tb ∈ U := by
      have hm : tb ∈ U ++ [ta, ty] := hp.mem_iff.2 (by simp)
      have hab : a ≠ b := by
        have hn := hl₁.nodup_slots
        simp [hl₁def, hD2, CellList.slots, CellItem.word, List.nodup_append] at hn
        intro e
        simp [e] at hn
      simpa [hta, htb, hty, Ne.symm hab, Ne.symm hy] using hm
    have hb : t.1 ≠ tb.1 := fun e => htb' (by
      rw [List.map_append, List.nodup_append] at hnames
      exact List.inj_on_of_nodup_map hnames.1 ht hbU e)
    have hy' := hne ty (by simp)
    rcases t with ⟨n | n, i⟩
    · simp only [hj, renameTag, Prod.map, Sum.map_inl, id_eq, htb, hty] at hb hy' ⊢
      rw [Equiv.swap_apply_of_ne_of_ne (fun e => hb (by rw [e])) fun e => hy' (by rw [e])]
    · rfl
  have hne : tb ≠ ty := by simp [htb, hty, Ne.symm hy]
  have hjb : j tb = ty := by simp [hj, htb, hty, renameTag]
  -- the zigzag in the middle
  have hmid : ∀ z, phaseMap [c] [F] U V z =
      Φ.relabel Prod.snd (U.map j) V (retag (j := j) (lab' := Prod.snd) (fun _ => rfl) U z) := by
    intro z
    have hlike : AbsorbsLike [F] (0 + 0)
        [Absorber.ofDisc (Φ := Φ) (lab := Prod.snd) (.pairing pa qb) rfl [tb, ta] rfl] :=
      (absorbsLike_disc_pair Φ a b pa qb).trans
        (absorbsLike_pairing (lab := (Prod.snd : CornerTag L → L × L)) (s := ta) (u := tb)
          (a := qb) (b := pa) rfl rfl)
    have hh := LinearMap.congr_fun (phaseMap_congr (EmitsLike.refl [c]) hlike (S := U) (T := V)
      (show (U ++ ([] ++ [ta, ty])).Perm (V ++ ([ta, tb] ++ [])) by simpa using hp)
      (show (U ++ ([] ++ [ta, ty])).Nodup by simpa using hNU)) z
    rw [LinearMap.smul_apply, add_zero, add_zero, Int.negOnePow_zero, one_smul] at hh
    exact hh.trans (phaseMap_zigzag (lab := (Prod.snd : CornerTag L → L × L)) (j := j) (s := tb)
      (u := ta) (v := ty)
      (fun _ => rfl) (renameTag_injective (Equiv.injective _)) rfl rfl rfl hjb hfix hne hp' hNU z)
  rw [he, ha, phaseMap_append h hN, hmid]
  have hNE : (S ++ emitted Ec).Nodup := hNU.of_append_left
  have key := emit_retag (Φ := Φ) (lab := Prod.snd) (lab' := Prod.snd) (j := j) (fun _ => rfl)
    (renameTag_injective (Equiv.injective _)) hc' hNE x₀
  have hemit : emitted (CellList.emitters Φ (R.map (CellItem.mapEnds g) : CellList α β)) =
      (emitted Ec).map j := emitted_retag _ hc'
  have gen : ∀ (S' E' : List (CornerTag L)) (_ : S' = S.map j) (_ : E' = (emitted Ec).map j)
      (p : (S ++ emitted Ec).map Prod.snd = (S' ++ E').map Prod.snd)
      (z : Φ.obj ((S ++ emitted Ec).map Prod.snd)),
      Φ.relabel Prod.snd (S' ++ E') V (Φ.perm (IntervalPerm.ofEq p) z) =
        Φ.relabel Prod.snd (U.map j) V (retag (j := j) (lab' := Prod.snd) (fun _ => rfl) U z) := by
    rintro _ _ rfl rfl p z
    have gen₂ : ∀ (W : List (CornerTag L)) (_ : W = U.map j)
        (p : U.map Prod.snd = W.map Prod.snd) (z : Φ.obj (U.map Prod.snd)),
        Φ.relabel Prod.snd W V (Φ.perm (IntervalPerm.ofEq p) z) =
          Φ.relabel Prod.snd (U.map j) V
            (retag (j := j) (lab' := Prod.snd) (fun _ => rfl) U z) := by
      rintro _ rfl p z
      rfl
    exact gen₂ _ (by simp [hU]) p z
  rw [← gen _ _ rfl hemit (by rw [hemit]; simp [List.map_map, Function.comp_def, hj, renameTag]),
    ← key]
  have gen₃ : ∀ (B : List (CornerTag L)) (_ : B = S.map j) (p : openIntervals α = B.map Prod.snd),
      phaseMap (CellList.emitters Φ (R.map (CellItem.mapEnds g) : CellList α β)) A B (outTags β)
          (Φ.perm (IntervalPerm.ofEq p) x) =
        phaseMap (CellList.emitters Φ (R.map (CellItem.mapEnds g) : CellList α β)) A (S.map j)
            (outTags β)
          (retag (j := j) (lab' := Prod.snd) (fun _ => rfl) S x₀) := by
    rintro _ rfl p
    rw [retag, hx₀, Φ.perm_ofEq_trans]
  rw [ha', gen₃ _ hin, phaseMap_apply]

end CellList

end ChainFactorization
