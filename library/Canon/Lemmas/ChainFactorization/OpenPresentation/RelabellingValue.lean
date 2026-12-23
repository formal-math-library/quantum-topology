/-
The value of strips between matching boundaries is the permutation of the intervals.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Canon.Lemmas.ChainFactorization.OpenPresentation.AbsorbBivalent

/-!
# The value of a relabelling

Each strip of a relabelling is a pairing next to a copairing, which by the zigzag law renames the
incoming interval into the outgoing one.

## Main results

* `CellList.value_relabelling`: the value of a relabelling.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

/-- One more strip adds the same tags on both sides. -/
theorem perm_strip_cons {ι : Type*} {I E O A : List ι} (h : (I ++ E).Perm (O ++ A)) (s u v : ι) :
    ((s :: I) ++ (E ++ [u, v])).Perm ((v :: O) ++ ([s, u] ++ A)) := by
  classical
  refine List.perm_iff_count.2 fun t => ?_
  have := h.count_eq t
  simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
  omega

/-- The two ends of a strip change places. -/
theorem perm_strip_swap {ι : Type*} (P O : List ι) (s u v : ι) :
    (((P ++ [s]) ++ O) ++ [u, v]).Perm (((P ++ [v]) ++ O) ++ [s, u]) := by
  classical
  exact List.perm_iff_count.2 fun t => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The permutation of the intervals of an identification of objects. -/
def BoundaryIso.intervalPerm (e : BoundaryIso α β) :
    IntervalPerm (openIntervals α) (openIntervals β) where
  equiv := (finCongr (show (openIntervals α).length = α.numOpen by simp [openIntervals])).trans
    (e.intervals.trans (finCongr (show β.numOpen = (openIntervals β).length by
      simp [openIntervals])))
  get_equiv i := by
    obtain ⟨j, rfl⟩ : ∃ j : Fin α.numOpen, j.cast (by simp [openIntervals]) = i :=
      ⟨i.cast (by simp [openIntervals]), rfl⟩
    simp [openIntervals, List.get_eq_getElem]
    exact ⟨e.src_eq j, e.tgt_eq j⟩

/-- The permutation moves a position as the identification does. -/
theorem BoundaryIso.val_intervalPerm (e : BoundaryIso α β) (i : Fin (openIntervals α).length) :
    (e.intervalPerm.equiv i : ℕ) = e.intervals (i.cast (by simp [openIntervals])) := rfl

/-- The permutation of the identity is the identity. -/
theorem BoundaryIso.intervalPerm_refl (α : OpenClosedBoundary L) :
    (BoundaryIso.refl α).intervalPerm = IntervalPerm.refl (openIntervals α) :=
  IntervalPerm.ext_val fun _ => rfl

/-- The permutation of a composite is the composite of the permutations. -/
theorem BoundaryIso.intervalPerm_trans {γ : OpenClosedBoundary L} (e : BoundaryIso α β)
    (e' : BoundaryIso β γ) :
    (e.trans e').intervalPerm = e.intervalPerm.trans e'.intervalPerm :=
  IntervalPerm.ext_val fun _ => rfl

namespace CellList

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim)
  (e : BoundaryIso α β)

/-- The strip of an incoming boundary. -/
def relabelStripItems (o : Fin α.numOpen) : CellList α β :=
  [.disc [(2 * (2 * o.val), some (α.tgt o)), (2 * (2 * o.val + 1), some (α.src o))],
    .openOut (e.intervals o) (2 * (2 * o.val + 1)), .openIn o (2 * (2 * o.val))]

/-- The tag of the incoming end of a strip. -/
def stripIn (o : Fin α.numOpen) : CornerTag L := (Sum.inl (2 * (2 * o.val)), (α.src o, α.tgt o))

/-- The tag of the outgoing end of a strip. -/
def stripOut (o : Fin α.numOpen) : CornerTag L :=
  (Sum.inr (e.intervals o).val, (α.src o, α.tgt o))

/-- The emissions of strips. -/
noncomputable def stripEmitters (os : List (Fin α.numOpen)) : List (CornerEmitter Φ) :=
  os.map fun o =>
    copair Φ (Sum.inl (2 * (2 * o.val + 1))) (Sum.inr (e.intervals o).val) (α.tgt o) (α.src o)

/-- The absorptions of strips. -/
noncomputable def stripAbsorbers (os : List (Fin α.numOpen)) : List (CornerAbsorber Φ) :=
  os.map fun o =>
    (discValues Φ).disc [(2 * (2 * o.val), α.tgt o), (2 * (2 * o.val + 1), α.src o)]

/-- The tags of both phases of strips. -/
theorem perm_strips : ∀ os : List (Fin α.numOpen),
    (os.map stripIn ++ emitted (stripEmitters Φ e os)).Perm
      (os.map (stripOut e) ++ absorbed (stripAbsorbers Φ os))
  | [] => by simp [stripEmitters, stripAbsorbers]
  | o :: os => perm_strip_cons (perm_strips os) (stripIn o)
      (Sum.inl (2 * (2 * o.val + 1)), (α.tgt o, α.src o)) (stripOut e o)

/-- The two phases of strips keep every interval in its place. -/
theorem phaseMap_strips : ∀ (os : List (Fin α.numOpen)) (P : List (CornerTag L)),
    ((P ++ os.map stripIn) ++ emitted (stripEmitters Φ e os)).Nodup →
    ∀ z : Φ.obj ((P ++ os.map stripIn).map Prod.snd),
      phaseMap (stripEmitters Φ e os) (stripAbsorbers Φ os) (P ++ os.map stripIn)
          (P ++ os.map (stripOut e)) z =
        (phaseExp dim (os.flatMap (relabelStripItems e))).negOnePow •
          Φ.perm (IntervalPerm.ofEq (show (P ++ os.map stripIn).map Prod.snd =
            (P ++ os.map (stripOut e)).map Prod.snd by
              simp [Function.comp_def, stripIn, stripOut])) z
  | [], P, hN, z => by
    show phaseMap [] [] (P ++ []) (P ++ []) z = (0 : ℤ).negOnePow • _
    rw [phaseMap_nil, Φ.relabel_refl (by simpa [stripEmitters] using hN), Int.negOnePow_zero,
      one_smul]
    exact (Φ.perm_ofEq_self _ _).symm
  | o :: os, P, hN, z => by
    classical
    set a := α.src o with ha
    set b := α.tgt o with hb
    set s : CornerTag L := stripIn o with hs
    set u : CornerTag L := (Sum.inl (2 * (2 * o.val + 1)), (b, a)) with hu
    set v : CornerTag L := stripOut e o with hv
    set c : CornerEmitter Φ := copair Φ (Sum.inl (2 * (2 * o.val + 1)))
      (Sum.inr (e.intervals o).val) b a with hc
    set f : CornerAbsorber Φ :=
      (discValues Φ).disc [(2 * (2 * o.val), b), (2 * (2 * o.val + 1), a)] with hf
    set cs := stripEmitters Φ e os with hcs
    set fs := stripAbsorbers Φ os with hfs
    set I := os.map stripIn with hI
    set O := os.map (stripOut e) with hO
    have hct : c.tags = [u, v] := rfl
    have hft : f.tags = [s, u] := (discValues Φ).tags_disc _
    have hN₀ : ((((P ++ [s]) ++ I) ++ emitted cs) ++ [u, v]).Nodup := by
      have h : ((P ++ (s :: I)) ++ (emitted cs ++ [u, v])).Nodup := hN
      simpa [List.append_assoc] using h
    have hp₁ : (((P ++ [s]) ++ I) ++ emitted cs).Perm (((P ++ [s]) ++ O) ++ absorbed fs) := by
      simpa [List.append_assoc] using (perm_strips Φ e os).append_left (P ++ [s])
    have hM : (((P ++ [s]) ++ O) ++ [u, v]).Nodup := by
      refine List.Nodup.of_append_left (l₂ := absorbed fs) ?_
      refine (List.Perm.nodup_iff ?_).1 ((hp₁.append_right [u, v]).nodup_iff.1 hN₀)
      simp only [List.append_assoc]
      exact (((List.perm_append_comm).append_left _).append_left _).append_left _
    have hp₂ : (((P ++ [s]) ++ O) ++ [u, v]).Perm (((P ++ [v]) ++ O) ++ [s, u]) :=
      perm_strip_swap P O s u v
    have hsv : s ≠ v := by simp [hs, hv, stripIn, stripOut]
    -- the zigzag at the first strip
    have hfix : ∀ t ∈ (P ++ [s]) ++ O, t ≠ s → Equiv.swap s v t = t := fun t ht hts =>
      Equiv.swap_apply_of_ne_of_ne hts fun htv =>
        (List.nodup_append.1 hM).2.2 t ht v (by simp) htv
    have hj : ∀ i : CornerTag L, (Equiv.swap s v i).2 = i.2 := fun i => by
      by_cases h₁ : i = s
      · subst h₁; simp [hs, hv, stripIn, stripOut]
      · by_cases h₂ : i = v
        · subst h₂; simp [hs, hv, stripIn, stripOut]
        · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have hmap : ((P ++ [s]) ++ O).map (Equiv.swap s v) = (P ++ [v]) ++ O := by
      rw [List.map_append, List.map_append, List.map_singleton, Equiv.swap_apply_left]
      have hd := List.nodup_append.1 hM.of_append_left
      have hd' := List.nodup_append.1 hd.1
      refine congrArg₂ (fun A B => (A ++ [v]) ++ B) ?_ ?_
      · conv_rhs => rw [← List.map_id' P]
        exact List.map_congr_left fun t ht => hfix t
          (List.mem_append_left _ (List.mem_append_left _ ht)) fun h =>
            hd'.2.2 t ht s (by simp) h
      · conv_rhs => rw [← List.map_id' O]
        exact List.map_congr_left fun t ht => hfix t (List.mem_append_right _ ht) fun h =>
          hd.2.2 s (by simp) t ht h.symm
    have hzig : ∀ y : Φ.obj (((P ++ [s]) ++ O).map Prod.snd),
        phaseMap [c] [f] ((P ++ [s]) ++ O) ((P ++ [v]) ++ O) y =
          Φ.perm (IntervalPerm.ofEq (show ((P ++ [s]) ++ O).map Prod.snd =
            ((P ++ [v]) ++ O).map Prod.snd by simp [hs, hv, stripIn, stripOut])) y := by
      intro y
      rw [phaseMap_congr (EmitsLike.refl [c]) (absorbsLike_disc_pair Φ _ _ b a)
        (show ((((P ++ [s]) ++ O) ++ ([] ++ c.tags))).Perm
            (((P ++ [v]) ++ O) ++ (f.tags ++ [])) by
          rw [hct, hft]; simpa using hp₂)
        (show ((((P ++ [s]) ++ O) ++ ([] ++ c.tags))).Nodup by rw [hct]; simpa using hM),
        add_zero, Int.negOnePow_zero, one_smul]
      refine (phaseMap_zigzag (Φ := Φ) (lab := (Prod.snd : CornerTag L → L × L)) (a := a) (b := b)
        (s := s) (u := u) (v := v) hj (Equiv.injective _) rfl rfl rfl (Equiv.swap_apply_left s v)
        hfix hsv hp₂ hM y).trans ?_
      rw [Φ.relabel_eq_ofEq hmap (hM.of_append_left.map (Equiv.injective _)), retag,
        Φ.perm_ofEq_trans]
    -- the composite of the two
    have hpass : ∀ g ∈ [c], ∀ h ∈ fs, g.PassesAbsorber h := by
      intro g hg h hh
      obtain rfl := List.mem_singleton.1 hg
      obtain ⟨o', -, rfl⟩ := List.mem_map.1 hh
      exact copair_passes_discValues Φ _ _ _ _ (Or.inl ⟨_, by simp, rfl⟩)
    have hpp := phaseMap_phaseMap hpass (fs' := [f]) hp₁
      (show (((P ++ [s]) ++ O) ++ ([] ++ c.tags)).Perm (((P ++ [v]) ++ O) ++ (f.tags ++ [])) by
        rw [hct, hft]; simpa using hp₂)
      (show ((((P ++ [s]) ++ I) ++ emitted cs) ++ ([] ++ c.tags)).Nodup by
        rw [hct]; simpa using hN₀)
      (Φ.perm (IntervalPerm.ofEq (show (P ++ (s :: I)).map Prod.snd =
        ((P ++ [s]) ++ I).map Prod.snd by simp)) z)
    rw [phaseMap_strips os (P ++ [s]) hN₀.of_append_left, LinearMap.map_smul_of_tower, hzig,
      Φ.perm_ofEq_trans, Φ.perm_ofEq_trans] at hpp
    have hexp : phaseExp dim ((o :: os).flatMap (relabelStripItems e)) =
        Emitter.totalDeg [c] * Absorber.totalDeg fs +
          phaseExp dim (os.flatMap (relabelStripItems e)) := by
      have hd : discDegree dim (os.flatMap (relabelStripItems e)) = Absorber.totalDeg fs := by
        rw [hfs]
        clear * -
        induction os with
        | nil => rfl
        | cons x t ih =>
          simp [relabelStripItems, stripAbsorbers, discDegree_cons, CellItem.absorbDegree,
            CellItem.degree, CellItem.cellDim, CellItem.detCount, Absorber.totalDeg,
            (discValues Φ).deg_disc, ih, Function.comp_def]
      simp [relabelStripItems, phaseExp_cons, discDegree_cons, CellItem.emitDegree, CellItem.degree,
        CellItem.absorbDegree, CellItem.cellDim, CellItem.detCount, Emitter.totalDeg, hc, copair,
        Emitter.ofDisc, Disc.deg, hd]
    have gen : ∀ (S T : List (CornerTag L)) (_ : S = (P ++ [s]) ++ I) (_ : T = (P ++ [v]) ++ O)
        (x : Φ.obj (S.map Prod.snd)) (p : S.map Prod.snd = ((P ++ [s]) ++ I).map Prod.snd)
        (q : ((P ++ [v]) ++ O).map Prod.snd = T.map Prod.snd),
        phaseMap ([c] ++ cs) ([f] ++ fs) S T x = Φ.perm (IntervalPerm.ofEq q)
          (phaseMap ([c] ++ cs) ([f] ++ fs) ((P ++ [s]) ++ I) ((P ++ [v]) ++ O)
            (Φ.perm (IntervalPerm.ofEq p) x)) := by
      rintro _ _ rfl rfl x p q
      rw [Φ.perm_ofEq_self, Φ.perm_ofEq_self]
    have hpp' := congrArg (fun w => (Emitter.totalDeg [c] * Absorber.totalDeg fs).negOnePow • w) hpp
    simp only [smul_smul, Int.units_mul_self, one_smul, ← Int.negOnePow_add] at hpp'
    rw [← hexp] at hpp'
    show phaseMap ([c] ++ cs) ([f] ++ fs) (P ++ (s :: I)) (P ++ (v :: O)) z = _
    erw [gen _ _ (by simp [hI, hs]) (by simp) z (by simp [hI, hs]) (by simp), ← hpp',
      LinearMap.map_smul_of_tower,
      Φ.perm_ofEq_trans]

/-- The outgoing ends of the strips are the outgoing tags. -/
theorem perm_stripOut : ((List.finRange α.numOpen).map (stripOut e)).Perm (outTags β) := by
  have hcomp : stripOut e = (fun o : Fin β.numOpen =>
      ((Sum.inr o.val, (β.src o, β.tgt o)) : CornerTag L)) ∘ e.intervals := by
    funext o
    simp [stripOut, e.src_eq, e.tgt_eq]
  rw [outTags, hcomp, ← List.map_map]
  exact (map_finRange_perm_equiv e.intervals).map _

/-- The intervals at the outgoing ends of the strips. -/
theorem map_snd_stripOut :
    ((List.finRange α.numOpen).map (stripOut e)).map Prod.snd = openIntervals α := by
  rw [List.map_map]
  rfl

/-- The permutation of intervals keeps the tags of the ends of the strips. -/
theorem keepsTags_stripOut :
    (((IntervalPerm.ofEq (map_snd_stripOut e)).trans e.intervalPerm).trans
      (IntervalPerm.ofEq map_snd_outTags.symm)).KeepsTags Prod.snd := fun i => by
  simp [IntervalPerm.trans, IntervalPerm.ofEq, BoundaryIso.intervalPerm, outTags,
    List.get_eq_getElem, stripOut]
  exact ⟨rfl, e.src_eq _, e.tgt_eq _⟩

/-- The phases of a relabelling are those of its strips. -/
theorem phases_relabelling (hα : α.numClosed = 0) :
    let l := relabelling α β e.closed e.intervals
    l = (List.finRange α.numOpen).flatMap (relabelStripItems e) ∧
      l.emitters Φ = stripEmitters Φ e (List.finRange α.numOpen) ∧
      l.absorbers (discValues Φ) = stripAbsorbers Φ (List.finRange α.numOpen) ∧
      l.inTags = (List.finRange α.numOpen).map stripIn := by
  intro l
  have hl : l.IsNodal := isNodal_relabelling α β _ _ e.src_eq e.tgt_eq
  have hnil : List.finRange α.numClosed = [] := List.finRange_eq_nil_iff.2 hα
  have hl' : l = (List.finRange α.numOpen).flatMap (relabelStripItems e) := by
    show relabelling α β e.closed e.intervals = _
    rw [relabelling, hnil, List.flatMap_nil, List.append_nil]
    rfl
  have hdisc : ∀ o : Fin α.numOpen, CellItem.disc [(2 * (2 * o.val), some (α.tgt o)),
      (2 * (2 * o.val + 1), some (α.src o))] ∈ l := fun o => by
    rw [hl']
    exact List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp [relabelStripItems]⟩
  have hI : ∀ o : Fin α.numOpen,
      l.intervalAt (2 * (2 * o.val + 1)) = some (α.tgt o, α.src o) := fun o =>
    hl.intervalAt_of_mem hα (List.mem_flatMap.2 ⟨_, hdisc o, by
      simp [CellItem.slotTags, CellItem.word, corners, cornerTags]⟩)
  refine ⟨hl', ?_, ?_, List.map_congr_left fun o _ => ?_⟩
  · rw [emitters]
    generalize l.intervalAt = T at hI
    rw [hl', List.filterMap_flatMap, stripEmitters, ← List.flatMap_singleton' (List.map _ _),
      List.flatMap_map]
    exact List.flatMap_congr fun o _ => by
      simp [relabelStripItems, List.filterMap_cons, CellItem.emitter, hI]
  · rw [absorbers, hl', List.filterMap_flatMap, stripAbsorbers,
      ← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
    exact List.flatMap_congr fun o _ => by simp [relabelStripItems, CellItem.absorber, corners]
  · rw [hl.lookup_openIn (a := 2 * (2 * o.val)) (by
      rw [hl']; exact List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp [relabelStripItems]⟩)]
    rfl

/-- The value of a relabelling is the permutation of the intervals. -/
theorem value_relabelling (hα : α.numClosed = 0) (x : Φ.obj (openIntervals α)) :
    (relabelling α β e.closed e.intervals).value (discValues Φ) x = Φ.perm e.intervalPerm x := by
  classical
  set l := relabelling α β e.closed e.intervals with hldef
  have hl : l.IsNodal := isNodal_relabelling α β _ _ e.src_eq e.tgt_eq
  obtain ⟨hl', he, ha, hin⟩ := phases_relabelling Φ e hα
  rw [← hldef] at hl' he ha hin
  set I := (List.finRange α.numOpen).map (stripIn (L := L)) with hIdef
  set O := (List.finRange α.numOpen).map (stripOut e) with hOdef
  have hout : O.Perm (outTags β) := perm_stripOut e
  have hN : (I ++ emitted (stripEmitters Φ e (List.finRange α.numOpen))).Nodup := by
    have h := hl.nodup_phase (Φ := Φ) hα
    rwa [hin, he] at h
  have hp := perm_strips Φ e (List.finRange α.numOpen)
  have hOn : O.Nodup := (hp.nodup_iff.1 hN).of_append_left
  have hIx : openIntervals α = I.map Prod.snd := by
    rw [hIdef, List.map_map]
    rfl
  have key : ∀ (S : List (CornerTag L)) (_ : S = I) (p : openIntervals α = S.map Prod.snd),
      phaseMap (stripEmitters Φ e (List.finRange α.numOpen))
          (stripAbsorbers Φ (List.finRange α.numOpen)) S (outTags β)
          (Φ.perm (IntervalPerm.ofEq p) x) =
        (phaseExp dim l).negOnePow • Φ.relabel Prod.snd O (outTags β)
          (Φ.perm (IntervalPerm.ofEq (show openIntervals α = O.map Prod.snd by
            rw [hOdef, List.map_map]; rfl)) x) := by
    rintro _ rfl p
    have h := phaseMap_relabel (List.Perm.refl I) hout hp hN (Φ.perm (IntervalPerm.ofEq p) x)
    rw [Φ.relabel_refl hN.of_append_left] at h
    rw [h]
    have h' := phaseMap_strips Φ e (List.finRange α.numOpen) [] hN (Φ.perm (IntervalPerm.ofEq p) x)
    rw [hl']
    erw [h', LinearMap.map_smul_of_tower, Φ.perm_ofEq_trans]
  simp only [value, LinearMap.smul_apply, LinearMap.comp_apply, ← Units.smul_def]
  rw [he, ha, key _ hin, LinearMap.map_smul_of_tower, smul_smul, Int.units_mul_self, one_smul]
  rw [Φ.relabel_eq_perm hout hOn (keepsTags_stripOut e)]
  simp only [Φ.perm_trans, Φ.perm_ofEq_trans, Φ.perm_ofEq_self]

end CellList

end ChainFactorization
