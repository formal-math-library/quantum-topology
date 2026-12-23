/-
The values of the cells of the generating discs.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscBoundary
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells
import Canon.Lemmas.ChainFactorization.OpenPresentation.AbsorbBivalent

/-!
# Values of the generating discs

On named intervals, next to any others, the two phases of the cell of a generating disc are the
disc times its weight: a copairing at the closing slot turns the functional back into the
operation, at a disc with one slot it gives the unit, and two copairings at the pairing give the
copairing by the zigzag.

## Main results

* `ChainFactorization.Disc.phaseMap_cell`: the phases of the cell of a disc.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

/-- The closing slot and the output change places. -/
theorem perm_closing {ι : Type*} (A I : List ι) (t w : ι) :
    ((A ++ I) ++ [t, w]).Perm ((A ++ [w]) ++ (I ++ [t])) := by
  classical
  exact List.perm_iff_count.2 fun s => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- The slots and the outputs of two copairings change places. -/
theorem perm_two_copairings {ι : Type*} (A : List ι) (s₀ s₁ v₀ v₁ : ι) :
    ((A ++ [s₁, v₁]) ++ [s₀, v₀]).Perm ((A ++ [v₀, v₁]) ++ [s₁, s₀]) := by
  classical
  exact List.perm_iff_count.2 fun s => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega

namespace Disc

variable {L : Type u}

/-- The corners of the cell of a disc. -/
def cornerWord (g : Disc L) : List (ℕ × L) := g.branes.zipIdx.map fun p => (p.2, p.1)

/-- The tag at an incoming slot of the cell of a disc. -/
def sourceTag (g : Disc L) (i : Fin g.source.length) : CornerTag L :=
  (Sum.inl i.val, g.source.get i)

/-- The tag at an outgoing slot of the cell of a disc. -/
def closingTag (g : Disc L) (o : Fin g.target.length) : CornerTag L :=
  (Sum.inl (g.source.length + o.val), (g.target.get o).swap)

/-- The slots of the cell of a disc, the incoming ones first. -/
theorem cornerTags_cornerWord (g : Disc L) : cornerTags g.cornerWord =
    (List.finRange g.source.length).map g.sourceTag ++
      (List.finRange g.target.length).map g.closingTag := by
  have hlen := g.length_branes
  refine List.ext_getElem (by simp [cornerTags, cornerWord, hlen]) fun i h₁ h₂ => ?_
  have hi : i < g.branes.length := by simpa [cornerTags, cornerWord] using h₁
  have hj : (i + (g.branes.length - 1)) % g.branes.length =
      (i + g.branes.length - 1) % g.branes.length := congrArg (· % _) (by omega)
  simp only [cornerTags, cornerWord, List.getElem_zipWith, List.getElem_rotate, List.getElem_map,
    List.getElem_zipIdx, List.length_map, List.length_zipIdx, hj, List.getElem_append,
    List.getElem_finRange, Nat.zero_add, List.length_finRange]
  split_ifs with h
  · exact Prod.ext rfl (g.source_getElem i h).symm
  · have he := g.target_getElem (i - g.source.length) (by omega)
    simp only [show g.source.length + (i - g.source.length) = i by omega] at he
    refine Prod.ext ?_ ?_
    · simp [closingTag]
      omega
    · simp [closingTag, he]

/-- The word of the cell of a disc carries its corners. -/
theorem corners_cell (g : Disc L) :
    corners (g.branes.zipIdx.map fun p => (p.2, some p.1)) = g.cornerWord := by
  simp [corners, cornerWord, List.filterMap_map]

/-- The tags of the incoming boundaries of the cell of a disc. -/
theorem inTags_cell (g : Disc L) :
    g.cell.inTags = (List.finRange g.source.length).map g.sourceTag := by
  refine List.map_congr_left fun o _ => ?_
  rw [g.isNodal_cell.lookup_openIn (a := o.val) (by simp [cell])]
  rfl

/-- The tags of the slots of the cell of a disc. -/
theorem slotTags_cell (g : Disc L) : g.cell.slotTags =
    (List.finRange g.source.length).map g.sourceTag ++
      (List.finRange g.target.length).map g.closingTag := by
  rw [← g.cornerTags_cornerWord]
  have h : ∀ t : List (CellItem L (Fin 0) (Fin 0) (Fin (openBoundary g.source).numOpen)
      (Fin (openBoundary g.target).numOpen)), (∀ x ∈ t, x.word = []) →
        t.flatMap CellItem.slotTags = [] := fun t ht =>
    List.flatMap_eq_nil_iff.2 fun x hx => by simp [CellItem.slotTags, ht x hx, corners, cornerTags]
  rw [CellList.slotTags, cell, List.cons_append, List.flatMap_cons]
  erw [h _ (fun x hx => by
    rcases List.mem_append.1 hx with hx | hx <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
       rfl))]
  rw [List.append_nil, CellItem.slotTags, CellItem.word, corners_cell]

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)

/-- The emissions of the cell of a disc. -/
theorem emitters_cell (g : Disc L) : g.cell.emitters Φ =
    (List.finRange g.target.length).map fun o : Fin g.target.length =>
      copair Φ (Sum.inl (g.source.length + o.val)) (Sum.inr o.val) (g.target.get o).2
        (g.target.get o).1 := by
  have hI : ∀ o : Fin g.target.length,
      g.cell.intervalAt (g.source.length + o.val) = some (g.target.get o).swap := fun o =>
    g.isNodal_cell.intervalAt_of_mem rfl (by
      rw [slotTags_cell]
      exact List.mem_append_right _ (List.mem_map.2 ⟨o, List.mem_finRange o, rfl⟩))
  rw [CellList.emitters]
  generalize g.cell.intervalAt = T at hI
  rw [cell, List.cons_append, List.filterMap_cons, CellItem.emitter, List.filterMap_append,
    List.filterMap_map, List.filterMap_map]
  · refine Eq.trans (congrArg₂ (· ++ ·) (List.filterMap_congr
      (g := fun o : Fin g.target.length => some (copair Φ (Sum.inl (g.source.length + o.val))
        (Sum.inr o.val) (g.target.get o).2 (g.target.get o).1)) fun o _ => ?_)
      (List.filterMap_eq_nil_iff.2 fun o _ => ?_)) ?_
    · show (T (g.source.length + o.val)).map (fun i => copair Φ _ _ i.1 i.2) = _
      rw [hI]
      rfl
    · rfl
    · rw [List.append_nil, List.filterMap_eq_map']
      rfl
  all_goals simp

/-- The absorption of the cell of a disc. -/
theorem absorbers_cell (g : Disc L) :
    g.cell.absorbers (discValues Φ) = [(discValues Φ).disc g.cornerWord] := by
  simp [CellList.absorbers, cell, List.filterMap_append, List.filterMap_map, Function.comp_def,
    CellItem.absorber, corners_cell]

/-- The cell of a disc has no sign. -/
theorem phaseExp_cell (g : Disc L) : CellList.phaseExp dim g.cell = 0 := by
  have h : ∀ {W CI OI OO : Type} (t : List (CellItem L W CI OI OO)),
      (∀ x ∈ t, x.word = [] ∧ x.absorbDegree dim = 0) →
        CellList.phaseExp dim t = 0 ∧ CellList.discDegree dim t = 0 := by
    intro W CI OI OO t
    induction t with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons x t ih =>
      intro hx
      obtain ⟨h₁, h₂⟩ := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
      rw [CellList.phaseExp_cons, CellList.discDegree_cons, h₁, h₂,
        (hx x List.mem_cons_self).2]
      simp
  obtain ⟨h₁, h₂⟩ := h g.cell.tail (by
    intro x hx
    simp [cell] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩)
  simp only [cell, List.cons_append, List.tail_cons] at h₁ h₂
  rw [cell, List.cons_append, CellList.phaseExp_cons, h₁, h₂]
  simp

/-- The copairing at the closing slot of the disc of an operation. -/
theorem phaseMap_mult {M : List L} (hM : 3 ≤ M.length) (hne : M ≠ []) {m : ℕ}
    {A I : List (CornerTag L)} (hI : I.map Prod.snd = arcs M) {v : List (ℕ × L)}
    (hv : cornerTags v = I ++ [(Sum.inl m, (M.getLast hne, M.head hne))])
    (hb : branePath v = M)
    (hN : ((A ++ I) ++ [((Sum.inl m : ℕ ⊕ ℕ), (M.getLast hne, M.head hne)),
      (Sum.inr 0, (M.head hne, M.getLast hne))]).Nodup) (x : Φ.obj ((A ++ I).map Prod.snd)) :
    phaseMap [copair Φ (Sum.inl m) (Sum.inr 0) (M.getLast hne) (M.head hne)]
        [(discValues Φ).disc v] (A ++ I)
        (A ++ [((Sum.inr 0 : ℕ ⊕ ℕ), (M.head hne, M.getLast hne))]) x =
      ((M.length : ℤ) + 1).negOnePow •
        Φ.slotAct Prod.snd (.mult M hM) hI
          (show [((Sum.inr 0 : ℕ ⊕ ℕ), (M.head hne, M.getLast hne))].map Prod.snd = _ from rfl)
          A x := by
  classical
  subst hb
  have hv₀ : v ≠ [] := fun e => hne (by simp [branePath, e])
  set t : CornerTag L := (Sum.inl m, ((branePath v).getLast hne, (branePath v).head hne)) with ht
  set w : CornerTag L := (Sum.inr 0, ((branePath v).head hne, (branePath v).getLast hne)) with hw
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (((A ++ I) ++ [t, w]).map Prod.fst).toFinset
  have ho : ((Sum.inl m : ℕ ⊕ ℕ) ≠ k) ∧
      ((k, ((branePath v).head hne, (branePath v).getLast hne)) : CornerTag L) ∉
        (A ++ I) ++ [t, w] := by
    refine ⟨fun e => hk ?_, fun h => hk ?_⟩
    · rw [List.mem_toFinset]
      exact List.mem_map.2 ⟨t, by simp, e⟩
    · rw [List.mem_toFinset]
      exact List.mem_map.2 ⟨_, h, rfl⟩
  set f := (discValues Φ).disc v with hf
  set e : ((((branePath v).length - 3 : ℕ) : ℤ) + dim) = ((v.length - 3 : ℕ) : ℤ) + dim := by
    rw [length_branePath]
  have hdisc : f = Absorber.ofOperator ((Φ.discFunctional (branePath v) hne).castDeg e) (I ++ [t])
      (by rw [← hv, map_snd_cornerTags]) := by
    simp only [hf, discValues, wordAbsorber, dif_neg hv₀]
    congr 1
  have hp : ((A ++ I) ++ [t, w]).Perm ((A ++ [w]) ++ (I ++ [t])) := perm_closing A I t w
  rw [hdisc]
  erw [phaseMap_single _ _ hp hN]
  exact discFunctional_copairing (o := (k, ((branePath v).head hne, (branePath v).getLast hne)))
    (u := t) (v := w) hM hne e hI rfl rfl rfl
    (List.nodup_append.2 ⟨hN, by simp, fun a ha b hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact fun h => ho.2 (h ▸ ha)⟩) x

/-- A disc with one slot at a copairing is the unit. -/
theorem phaseMap_unit (a : L) {A : List (CornerTag L)}
    (hN : (A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, a)), (Sum.inr 0, (a, a))]).Nodup)
    (x : Φ.obj (A.map Prod.snd)) :
    phaseMap [copair Φ (Sum.inl 0) (Sum.inr 0) a a] [(discValues Φ).disc [(0, a)]] A
        (A ++ [((Sum.inr 0 : ℕ ⊕ ℕ), (a, a))]) x =
      (Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.unit a) rfl
        [((Sum.inr 0 : ℕ ⊕ ℕ), (a, a))] rfl).app A x := by
  classical
  set t : CornerTag L := (Sum.inl 0, (a, a))
  set w : CornerTag L := (Sum.inr 0, (a, a))
  have hp : (A ++ [t, w]).Perm ((A ++ [w]) ++ [t]) := by simpa using perm_closing A [] t w
  have hM : (A ++ [w]).Nodup := (hp.nodup_iff.1 hN).of_append_left
  simp only [discValues, wordAbsorber, dif_neg (List.cons_ne_nil _ _)]
  refine (phaseMap_copairing_one (Φ := Φ) (lab := Prod.snd) (u := t) (v := w) rfl rfl _ hp hN
    x).trans ?_
  show absorb [] (A ++ [w]) (Φ.relabel Prod.snd (A ++ ([] ++ [w])) ((A ++ [w]) ++ [])
    (emit [Emitter.ofDisc (Φ := Φ) (.unit a) rfl [w] rfl] A x)) = _
  erw [emit_single _ hM]
  show Φ.relabel Prod.snd ((A ++ [w]) ++ []) (A ++ [w]) (Φ.relabel Prod.snd _ _ _) = _
  erw [Φ.relabel_trans (by simp), Φ.relabel_refl hM]

/-- The disc with two slots is the pairing. -/
theorem phaseMap_pairing (a b : L) {A : List (CornerTag L)}
    (hN : (A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))]).Nodup)
    (x : Φ.obj ((A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))]).map Prod.snd)) :
    phaseMap [] [(discValues Φ).disc [(0, b), (1, a)]]
        (A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))]) A x =
      (Absorber.ofDisc (Φ := Φ) (lab := Prod.snd) (.pairing a b) rfl
        [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))] rfl).app A x := by
  have h : ((A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))]) ++
        emitted ([] : List (CornerEmitter Φ))).Perm
      (A ++ absorbed [(discValues Φ).disc [(0, b), (1, a)]]) := by
    simp [(discValues Φ).tags_disc, cornerTags]
  rw [phaseMap_congr (EmitsLike.refl []) (absorbsLike_disc_pair Φ 0 1 b a) h
    (by simpa using hN), add_zero, Int.negOnePow_zero, one_smul]
  exact phaseMap_absorber (Absorber.ofDisc (Φ := Φ) (lab := Prod.snd) (.pairing a b) rfl
    [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))] rfl) hN x

/-- Two copairings at the disc with two slots are the copairing. -/
theorem phaseMap_copairing (a b : L) {A : List (CornerTag L)}
    (hN : (A ++ [((Sum.inl 1 : ℕ ⊕ ℕ), (a, b)), (Sum.inr 1, (b, a)), (Sum.inl 0, (b, a)),
      (Sum.inr 0, (a, b))]).Nodup)
    (x : Φ.obj (A.map Prod.snd)) :
    phaseMap [copair Φ (Sum.inl 0) (Sum.inr 0) b a, copair Φ (Sum.inl 1) (Sum.inr 1) a b]
        [(discValues Φ).disc [(0, a), (1, b)]] A
        (A ++ [((Sum.inr 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inr 1, (b, a))]) x =
      (Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.copairing a b) rfl
        [((Sum.inr 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inr 1, (b, a))] rfl).app A x := by
  classical
  set s₀ : CornerTag L := (Sum.inl 0, (b, a)) with hs₀
  set s₁ : CornerTag L := (Sum.inl 1, (a, b)) with hs₁
  set v₀ : CornerTag L := (Sum.inr 0, (a, b)) with hv₀
  set v₁ : CornerTag L := (Sum.inr 1, (b, a)) with hv₁
  set c₀ : CornerEmitter Φ := copair Φ (Sum.inl 0) (Sum.inr 0) b a
  set c₁ : CornerEmitter Φ := copair Φ (Sum.inl 1) (Sum.inr 1) a b
  set F : CornerAbsorber Φ := (discValues Φ).disc [(0, a), (1, b)]
  have hN' : ((A ++ [s₁, v₁]) ++ [s₀, v₀]).Nodup := by simpa using hN
  have hp : ((A ++ [s₁, v₁]) ++ [s₀, v₀]).Perm ((A ++ [v₀, v₁]) ++ [s₁, s₀]) :=
    perm_two_copairings A s₀ s₁ v₀ v₁
  have hp' : ((A ++ [s₁, v₁]) ++ [s₀, v₀]).Perm ((A ++ [v₀, v₁]) ++ [s₀, s₁]) :=
    hp.trans ((List.Perm.swap _ _ _).append_left _)
  have hF : F.tags = [s₀, s₁] := (discValues Φ).tags_disc _
  have hlike : AbsorbsLike [F] (0 + 0)
      [Absorber.ofDisc (Φ := Φ) (lab := Prod.snd) (.pairing a b) rfl [s₁, s₀] rfl] :=
    (absorbsLike_disc_pair Φ 0 1 a b).trans (absorbsLike_pairing (lab := Prod.snd) rfl rfl)
  have h₁ : (A ++ emitted ([c₀] ++ [c₁])).Perm ((A ++ [v₀, v₁]) ++ absorbed ([] ++ [F])) := by
    show (A ++ (([] ++ [s₁, v₁]) ++ [s₀, v₀])).Perm ((A ++ [v₀, v₁]) ++ (F.tags ++ []))
    rw [hF]
    simpa using hp'
  have h₁N : (A ++ emitted ([c₀] ++ [c₁])).Nodup := by
    show (A ++ (([] ++ [s₁, v₁]) ++ [s₀, v₀])).Nodup
    simpa using hN'
  have hj : ∀ i : CornerTag L, (Equiv.swap s₁ v₀ i).2 = i.2 := fun i => by
    by_cases e₁ : i = s₁
    · subst e₁; simp [hs₁, hv₀]
    · by_cases e₂ : i = v₀
      · subst e₂; simp [hs₁, hv₀]
      · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂]
  have hfix : ∀ t ∈ A ++ [s₁, v₁], t ≠ s₁ → Equiv.swap s₁ v₀ t = t := fun t ht hts =>
    Equiv.swap_apply_of_ne_of_ne hts fun e =>
      (List.nodup_append.1 hN').2.2 t ht v₀ (by simp) e
  have hmap : (A ++ [s₁, v₁]).map (Equiv.swap s₁ v₀) = A ++ [v₀, v₁] := by
    have hd := List.nodup_append.1 hN'.of_append_left
    simp only [List.map_append, List.map_cons, List.map_nil, Equiv.swap_apply_left]
    refine congrArg₂ (fun B c => B ++ [v₀, c]) ?_ (hfix v₁ (by simp) ?_)
    · conv_rhs => rw [← List.map_id' A]
      exact List.map_congr_left fun t ht => hfix t (List.mem_append_left _ ht)
        fun e => hd.2.2 t ht s₁ (by simp) e
    · simp [hv₁, hs₁]
  have hzig : ∀ y : Φ.obj ((A ++ [s₁, v₁]).map Prod.snd),
      phaseMap [c₀] [F] (A ++ [s₁, v₁]) (A ++ [v₀, v₁]) y =
        Φ.perm (IntervalPerm.ofEq (show (A ++ [s₁, v₁]).map Prod.snd = (A ++ [v₀, v₁]).map Prod.snd
          by simp [hs₁, hv₀])) y := by
    intro y
    rw [phaseMap_congr (EmitsLike.refl [c₀]) hlike
      (show ((A ++ [s₁, v₁]) ++ ([] ++ [s₀, v₀])).Perm ((A ++ [v₀, v₁]) ++ (F.tags ++ [])) by
        rw [hF]; simpa using hp')
      (show ((A ++ [s₁, v₁]) ++ ([] ++ [s₀, v₀])).Nodup by simpa using hN'),
      add_zero, add_zero, Int.negOnePow_zero, one_smul]
    refine (phaseMap_zigzag (Φ := Φ) (lab := (Prod.snd : CornerTag L → L × L)) (a := a) (b := b)
      (s := s₁) (u := s₀) (v := v₀) hj (Equiv.injective _) rfl rfl rfl
      (Equiv.swap_apply_left s₁ v₀) hfix (by simp [hs₁, hv₀]) hp hN' y).trans ?_
    rw [Φ.relabel_eq_ofEq hmap (hN'.of_append_left.map (Equiv.injective _)), retag,
      Φ.perm_ofEq_trans]
  show phaseMap ([c₀] ++ [c₁]) ([] ++ [F]) A (A ++ [v₀, v₁]) x = _
  rw [phaseMap_append h₁ h₁N]
  show Φ.relabel Prod.snd ((A ++ [v₀, v₁]) ++ []) (A ++ [v₀, v₁])
    (phaseMap [c₀] [F] (A ++ ([] ++ [s₁, v₁])) ((A ++ [v₀, v₁]) ++ []) (emit [c₁] A x)) = _
  have hV : (A ++ [v₀, v₁]).Nodup := (hp.nodup_iff.1 hN').of_append_left
  erw [emit_single c₁ (show (A ++ [s₁, v₁]).Nodup from hN'.of_append_left)]
  have gen : ∀ (V : List (CornerTag L)) (_ : V = A ++ [v₀, v₁])
      (y : Φ.obj ((A ++ [s₁, v₁]).map Prod.snd)),
      Φ.relabel Prod.snd V (A ++ [v₀, v₁]) (phaseMap [c₀] [F] (A ++ [s₁, v₁]) V y) =
        Φ.perm (IntervalPerm.ofEq (show (A ++ [s₁, v₁]).map Prod.snd =
          (A ++ [v₀, v₁]).map Prod.snd by simp [hs₁, hv₀])) y := by
    rintro _ rfl y
    rw [Φ.relabel_refl hV, hzig]
  erw [gen _ (List.append_nil _)]
  erw [Emitter.ofDisc_app _ _ _ hN'.of_append_left.of_append_left,
    Emitter.ofDisc_app _ _ _ hN'.of_append_left.of_append_left, Φ.perm_ofEq_trans]

/-- The cell of a disc, next to any intervals, acts as the disc times its weight. -/
theorem phaseMap_cell (g : Disc L) {A : List (CornerTag L)}
    (hN : ((A ++ g.cell.inTags) ++ emitted (g.cell.emitters Φ)).Nodup)
    (x : Φ.obj (A.map Prod.snd ++ g.source)) :
    phaseMap (g.cell.emitters Φ) (g.cell.absorbers (discValues Φ)) (A ++ g.cell.inTags)
        (A ++ outTags (openBoundary g.target))
        (Φ.perm (IntervalPerm.ofEq (show A.map Prod.snd ++ g.source =
          (A ++ g.cell.inTags).map Prod.snd by
            rw [List.map_append, CellList.map_snd_inTags, openIntervals_openBoundary])) x) =
      g.weight • Φ.perm (IntervalPerm.ofEq (show A.map Prod.snd ++ g.target =
        (A ++ outTags (openBoundary g.target)).map Prod.snd by
          rw [List.map_append, CellList.map_snd_outTags, openIntervals_openBoundary]))
        (Φ.act g (A.map Prod.snd) x) := by
  cases g with
  | mult M hM =>
    have hne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
    set t : CornerTag L := (Sum.inl (arcs M).length, (M.getLast hne, M.head hne)) with ht
    have hI : ((Disc.mult M hM).cell.inTags).map Prod.snd = arcs M :=
      (CellList.map_snd_inTags _).trans (openIntervals_openBoundary _)
    have hv : cornerTags (Disc.mult M hM).cornerWord = (Disc.mult M hM).cell.inTags ++ [t] := by
      rw [cornerTags_cornerWord, inTags_cell]
      rfl
    have hb : branePath (Disc.mult M hM).cornerWord = M := by
      simp only [branePath, cornerWord, List.map_rotate, List.map_map, List.length_map,
        List.length_zipIdx]
      rw [show (Prod.snd ∘ fun p : L × ℕ => (p.2, p.1)) = Prod.fst from rfl,
        List.zipIdx_map_fst]
      show (M.rotate 1).rotate ((M.rotate 1).length - 1) = M
      rw [List.rotate_rotate, List.length_rotate, show 1 + (M.length - 1) = M.length by omega,
        List.rotate_length]
    have hE : (Disc.mult M hM).cell.emitters Φ =
        [copair Φ (Sum.inl (arcs M).length) (Sum.inr 0) (M.getLast hne) (M.head hne)] := by
      rw [emitters_cell]
      rfl
    rw [hE] at hN ⊢
    rw [absorbers_cell]
    have key := phaseMap_mult Φ hM hne hI hv hb (A := A)
      (by simpa [copair, Emitter.ofDisc] using hN)
      (Φ.perm (IntervalPerm.ofEq (show A.map Prod.snd ++ arcs M =
        (A ++ (Disc.mult M hM).cell.inTags).map Prod.snd by rw [List.map_append, hI])) x)
    refine key.trans ?_
    simp only [slotAct, LinearMap.comp_apply]
    erw [Φ.perm_ofEq_trans, Φ.perm_ofEq_self _ x]
    rw [weight, Units.smul_def,
      Int.negOnePow_eq_iff (((M.length - 1 : ℕ) : ℤ)) ((M.length : ℤ) + 1) |>.2 ⟨-1, by omega⟩]
    rfl
  | unit a =>
    have hI : (Disc.unit a).cell.inTags = [] := rfl
    have hE : (Disc.unit a).cell.emitters Φ = [copair Φ (Sum.inl 0) (Sum.inr 0) a a] := by
      rw [emitters_cell]
      rfl
    have hF : (Disc.unit a).cornerWord = [(0, a)] := rfl
    rw [hE] at hN ⊢
    rw [absorbers_cell, hF]
    have hN' : (A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, a)), (Sum.inr 0, (a, a))]).Nodup := by
      simpa [hI, copair, Emitter.ofDisc] using hN
    have gen : ∀ (S : List (CornerTag L)) (hS : S = A) (y : Φ.obj (S.map Prod.snd)),
        phaseMap [copair Φ (Sum.inl 0) (Sum.inr 0) a a] [(discValues Φ).disc [(0, a)]] S
            (A ++ [((Sum.inr 0 : ℕ ⊕ ℕ), (a, a))]) y =
          (Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.unit a) rfl
            [((Sum.inr 0 : ℕ ⊕ ℕ), (a, a))] rfl).app A
            (Φ.perm (IntervalPerm.ofEq (congrArg (List.map Prod.snd) hS)) y) := by
      rintro _ rfl y
      rw [Φ.perm_ofEq_self]
      exact phaseMap_unit Φ a hN' y
    refine (gen _ (by rw [hI, List.append_nil]) _).trans ?_
    rw [Φ.perm_ofEq_trans]
    erw [Emitter.ofDisc_app _ _ _ hN'.of_append_left, Φ.perm_ofEq_trans, Φ.perm_ofEq_self _ x,
      one_smul]
    rfl
  | pairing a b =>
    have hI : (Disc.pairing a b).cell.inTags =
        [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))] := by
      rw [inTags_cell]
      rfl
    have hE : (Disc.pairing a b).cell.emitters Φ = [] := by
      rw [emitters_cell]
      rfl
    have hF : (Disc.pairing a b).cornerWord = [(0, b), (1, a)] := rfl
    rw [hE] at hN ⊢
    rw [absorbers_cell, hF]
    have hN' : (A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))]).Nodup := by
      simpa [hI] using hN
    have hA : (A ++ []).Nodup := by simpa using hN'.of_append_left
    have gen : ∀ (S T : List (CornerTag L))
        (hS : S = A ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))]) (hT : T = A)
        (y : Φ.obj (S.map Prod.snd)),
        phaseMap [] [(discValues Φ).disc [(0, b), (1, a)]] S T y =
          Φ.perm (IntervalPerm.ofEq (congrArg (List.map Prod.snd) hT.symm))
            ((Absorber.ofDisc (Φ := Φ) (lab := Prod.snd) (.pairing a b) rfl
              [((Sum.inl 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inl 1, (b, a))] rfl).app A
              (Φ.perm (IntervalPerm.ofEq (congrArg (List.map Prod.snd) hS)) y)) := by
      rintro _ _ rfl rfl y
      rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
      exact phaseMap_pairing Φ a b hN' y
    refine (gen _ _ (by rw [hI]) (List.append_nil A) _).trans ?_
    show Φ.perm _ (Φ.relabel Prod.snd (A ++ []) A (Φ.slotAct Prod.snd (.pairing a b) _
      (O := []) rfl A _)) = _
    rw [Φ.relabel_eq_ofEq (List.append_nil A) hA]
    simp only [slotAct, LinearMap.comp_apply, Φ.perm_ofEq_trans]
    erw [Φ.perm_ofEq_self _ x, one_smul]
    rfl
  | copairing a b =>
    have hI : (Disc.copairing a b).cell.inTags = [] := rfl
    have hE : (Disc.copairing a b).cell.emitters Φ =
        [copair Φ (Sum.inl 0) (Sum.inr 0) b a, copair Φ (Sum.inl 1) (Sum.inr 1) a b] := by
      rw [emitters_cell]
      rfl
    have hF : (Disc.copairing a b).cornerWord = [(0, a), (1, b)] := rfl
    rw [hE] at hN ⊢
    rw [absorbers_cell, hF]
    have hN' : (A ++ [((Sum.inl 1 : ℕ ⊕ ℕ), (a, b)), (Sum.inr 1, (b, a)), (Sum.inl 0, (b, a)),
        (Sum.inr 0, (a, b))]).Nodup := by
      simpa [hI, copair, Emitter.ofDisc] using hN
    have gen : ∀ (S : List (CornerTag L)) (hS : S = A) (y : Φ.obj (S.map Prod.snd)),
        phaseMap [copair Φ (Sum.inl 0) (Sum.inr 0) b a, copair Φ (Sum.inl 1) (Sum.inr 1) a b]
            [(discValues Φ).disc [(0, a), (1, b)]] S
            (A ++ [((Sum.inr 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inr 1, (b, a))]) y =
          (Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.copairing a b) rfl
            [((Sum.inr 0 : ℕ ⊕ ℕ), (a, b)), (Sum.inr 1, (b, a))] rfl).app A
            (Φ.perm (IntervalPerm.ofEq (congrArg (List.map Prod.snd) hS)) y) := by
      rintro _ rfl y
      rw [Φ.perm_ofEq_self]
      exact phaseMap_copairing Φ a b hN' y
    refine (gen _ (by rw [hI, List.append_nil]) _).trans ?_
    rw [Φ.perm_ofEq_trans]
    erw [Emitter.ofDisc_app _ _ _ hN'.of_append_left, Φ.perm_ofEq_trans, Φ.perm_ofEq_self _ x,
      one_smul]
    rfl

end Disc

end ChainFactorization
