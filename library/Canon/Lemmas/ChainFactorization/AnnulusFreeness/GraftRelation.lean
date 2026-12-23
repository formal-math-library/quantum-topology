/-
Grafting respects the relations between cells.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutRelation
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.GraftSurface

/-!
# Grafting standard annuli on chains

Grafting the standard annuli of non-empty words `w` gives a linear map from the chains to
`cutBoundary β w` to those to `β`.  It kills the chains with a unit at a corner other than the
first one of a word, by the rule for a unit at an annulus away from the marked point.

* `ChainFactorization.CellList.graftChain`: grafting on chains.
* `ChainFactorization.CellList.unitCells_le_ker`: units off the base are killed.
-/

universe w u

namespace ChainFactorization.CellList

open CellItem

variable (K : Type w) [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {w : Fin β.numClosed → List L}

/-- Grafting keeps the degrees of items. -/
theorem degree_graftItem (x : CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen)
    (Fin (β.numOpen + ∑ c, (w c).length))) : (graftItem w x).degree d = x.degree d := by
  cases x with
  | annulus c v => exact c.elim0
  | openOut j a => simp only [graftItem]; split <;> rfl
  | disc v => simp [graftItem, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | _ => rfl

/-- A permutation of slots, doubled and fixing the odd slots. -/
theorem exists_perm_even (f : Equiv.Perm ℕ) :
    ∃ g : Equiv.Perm ℕ, ∀ a, g (2 * a) = 2 * f a ∧ g (2 * a + 1) = 2 * a + 1 := by
  refine ⟨Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr f 1), fun a => ⟨?_, ?_⟩⟩
  · rw [show 2 * a = Equiv.natSumNatEquivNat (.inl a) by simp, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    simp
  · rw [show 2 * a + 1 = Equiv.natSumNatEquivNat (.inr a) by simp, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    simp

/-- Moving the ends of the standard annuli changes nothing. -/
theorem map_mapEnds_graftAnnuli (g : ℕ → ℕ) :
    (graftAnnuli (α := α) w).map (mapEnds g) = graftAnnuli w := by
  simp [graftAnnuli, mapEnds, Function.comp_def]

/-- Grafting carries the relations along. -/
theorem graft_relation {m m' : CellList α (cutBoundary β w)} {c : ℤ}
    (h : CellRelation d m c m') : CellRelation d (graft w m) c (graft w m') := by
  cases h with
  | rename m f =>
    obtain ⟨g, hg⟩ := exists_perm_even f
    convert CellRelation.rename (graft w m) g using 1
    rw [graft, graft, List.map_append, List.map_map, List.map_map]
    congr 1
    · simp [graftAnnuli, mapSlots, Function.comp_def, Prod.map, graftSlot, (hg _).2]
    · refine List.map_congr_left fun x _ => ?_
      cases x with
      | annulus c v => exact c.elim0
      | openOut j a =>
        simp only [Function.comp_apply, mapSlots, graftItem]
        split <;> simp [graftSlot, (hg _).1, (hg _).2]
      | disc v => simp [graftItem, mapSlots, Function.comp_def, Prod.map, (hg _).1]
      | _ => simp [graftItem, mapSlots, (hg _).1]
  | exchange pre post x y =>
    simp only [graft, List.map_append, List.map_cons, ← List.append_assoc]
    rw [← degree_graftItem (d := d) x, ← degree_graftItem (d := d) y]
    exact .exchange _ _ _ _
  | rotate pre post a t =>
    simp only [graft, List.map_append, List.map_cons, ← List.append_assoc]
    convert CellRelation.rotate (d := d)
      (graftAnnuli w ++ pre.map (graftItem w)) (post.map (graftItem w))
      (Prod.map (2 * ·) id a) (t.map (Prod.map (2 * ·) id)) using 1
    all_goals simp [graftItem, rotationSign]
  | reverse pre post a b =>
    simp only [graft, List.map_append, List.map_cons, ← List.append_assoc]
    exact .reverse _ _ _ _
  | absorbBivalent pre post a b y la lb hy =>
    have key : ((pre ++ post : CellList α (cutBoundary β w)).map
          (mapEnds fun x => if x = b then y else x)).map (graftItem w) =
        ((pre ++ post).map (graftItem (α := α) w)).map
          (mapEnds fun x => if x = 2 * b then 2 * y else x) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | annulus c v => exact c.elim0
      | openOut j p =>
        simp only [Function.comp_apply, mapEnds, graftItem]
        split <;> simp [graftSlot, show ∀ n, 2 * n + 1 ≠ 2 * b from fun n => by omega]
      | _ => simp [graftItem, mapEnds]
    convert CellRelation.absorbBivalent (d := d) (graftAnnuli w ++ pre.map (graftItem w))
      (post.map (graftItem w)) (2 * a) (2 * b) (2 * y) la lb (by omega) using 1
    · simp [graft, graftItem, List.append_assoc]
    · rw [graft, key, List.map_append, List.map_append, List.map_append, List.map_append,
        map_mapEnds_graftAnnuli, List.append_assoc]
  | absorbUnit pre post a b la lb q r hla hlast =>
    simp only [graft, List.map_append, List.map_cons, ← List.append_assoc]
    exact .absorbUnit _ _ _ _ _ _ _ _ hla (by simpa using hlast)
  | absorbUnitPair pre post a b v lb hlb =>
    simp only [graft, List.map_append, List.map_cons, ← List.append_assoc]
    exact .absorbUnitPair _ _ _ _ _ _ hlb
  | unitAtDisc pre post a b la lb v hv hla hlast =>
    simp only [graft, List.map_append, List.map_cons, ← List.append_assoc]
    exact .unitAtDisc _ _ _ _ _ _ _ (by simpa using hv) hla
      (by simpa using hlast)
  | unitAtAnnulus pre post a b la lb c v v' hv hla hlast => exact c.elim0

/-- A list that is no surface to the open part grafts to no chain, if it is related to one. -/
theorem chainClass_graft_eq_zero (hα : α.numClosed = 0)
    (hne : ∀ c, w c ≠ []) {m m' : CellList α (cutBoundary β w)} {c : ℤ} (hm : m.IsNodal)
    (h : CellRelation d m c m') (hn : ¬(m'.IsNodal ∧ m'.degree d = m.degree d)) :
    chainClass K d (graft w m) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact chainClass_eq_zero_of_relation_zero (hm.graft hα hne) (graft_relation h)
  · exact absurd ⟨h.isNodal hm hc, h.degree_eq hc⟩ hn

/-- Grafting respects the relations between cells. -/
theorem respectsRelations_graft (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ []) :
    RespectsRelations K d fun m : CellList α (cutBoundary β w) => chainClass K d (graft w m) :=
  fun m c m' hm h => ⟨fun _ hd => chainClass_eq_smul (hm.graft hα hne)
      (by rw [degree_graft, degree_graft, hd]) (graft_relation h),
    fun hn => chainClass_graft_eq_zero K hα hne hm h hn⟩

variable (d) (w)

/-- **Grafting**, on chains. -/
noncomputable def graftChain (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ []) :
    SurfaceChains K d α (cutBoundary β w) →ₗ[K] SurfaceChains K d α β :=
  liftChains _ (respectsRelations_graft K hα hne)

variable {d} {w}

/-- Grafting a cell. -/
theorem graftChain_chainClass (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ [])
    {m : CellList α (cutBoundary β w)} (hm : m.IsNodal) :
    graftChain K d w hα hne (chainClass K d m) = chainClass K d (graft w m) :=
  liftChains_chainClass _ hm

/-- **Units off the base are killed by grafting.** -/
theorem unitCells_le_ker (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ []) :
    unitCells K d w ≤ LinearMap.ker (graftChain (α := α) K d w hα hne) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨pre, post, b, lb, c, k, hk, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  by_cases hm : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .openOut (cutSlot β w (.inr ⟨c, k⟩)) b :: post)
  swap
  · rw [chainClass_eq_zero hm, map_zero]
  rw [graftChain_chainClass K hα hne hm]
  obtain ⟨A, A', hA⟩ := List.append_of_mem (List.mem_finRange c)
  obtain ⟨S, S', hS⟩ := List.append_of_mem (List.mem_finRange k)
  have hk' : S.length = k.val := by
    have := congrArg (fun u => u[S.length]?) hS
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at this
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 this
    simpa using congrArg Fin.val e
  let item : (i : Fin (w c).length) → ℕ × Option L :=
    fun i => (graftSlot (cutSlot β w (.inr ⟨c, i⟩)), some ((w c).get i))
  set R : CellList α β := graftAnnuli w ++ (pre.map (graftItem w) ++
    .disc [(2 * b, lb)] :: .edge (graftSlot (cutSlot β w (.inr ⟨c, k⟩))) (2 * b) ::
      post.map (graftItem w)) with hR
  have e : graft w (pre ++ .disc [(b, lb)] :: .openOut (cutSlot β w (.inr ⟨c, k⟩)) b :: post) =
      R := by
    simp [hR, graft, graftItem]
  have hs : R.IsNodal := e ▸ hm.graft hα hne
  let annulusOf : Fin β.numClosed → CellList α β :=
    fun i => [.annulus i ((List.finRange (w i).length).map fun k =>
      (graftSlot (cutSlot β w (.inr ⟨i, k⟩)), some ((w i).get k)))]
  have hann : graftAnnuli (α := α) w = A.flatMap annulusOf ++
      (.annulus c (S.map item ++ item k :: S'.map item) :: A'.flatMap annulusOf) := by
    rw [graftAnnuli, hA]
    simp [annulusOf, item, hS, ← List.map_eq_flatMap]
  have hperm : R.Perm ((A.flatMap annulusOf ++ pre.map (graftItem w)) ++
      .disc [(2 * b, lb)] :: .edge (graftSlot (cutSlot β w (.inr ⟨c, k⟩))) (2 * b) ::
        .annulus c (S.map item ++ item k :: S'.map item) ::
          (A'.flatMap annulusOf ++ post.map (graftItem w))) := by
    rw [hR, hann]
    rw [List.append_assoc]
    refine List.Perm.trans ((List.perm_append_comm_assoc _ _ _).append_left _) ?_
    rw [List.append_assoc (A.flatMap annulusOf)]
    exact ((List.perm_append_comm_assoc _ [_, _] _).append_left _).append_left _
  rw [e]
  have hne' : S.map item ≠ [] := fun h => by
    rw [List.map_eq_nil_iff] at h
    rw [h] at hk'
    exact hk hk'.symm
  have ht := (hs.of_perm hperm).unit_labels (a := (item k).1) (la := (item k).2) (lb := lb)
    (b := 2 * b) (v := S.map item) (w := S'.map item)
    (x := .annulus c (S.map item ++ item k :: S'.map item)) (by simp) (by simp [item]) (by simp)
    rfl (by simp [hne'])
  have h0 : CellRelation d ((A.flatMap annulusOf ++ pre.map (graftItem w)) ++
      .disc [(2 * b, lb)] :: .edge (graftSlot (cutSlot β w (.inr ⟨c, k⟩))) (2 * b) ::
        .annulus c (S.map item ++ item k :: S'.map item) ::
          (A'.flatMap annulusOf ++ post.map (graftItem w))) 0
      ((A.flatMap annulusOf ++ pre.map (graftItem w)) ++
        (A'.flatMap annulusOf ++ post.map (graftItem w))) :=
    CellRelation.unitAtAnnulus _ _ _ _ _ _ c _ _ hne' ht.1
      (by simpa [List.getLast?_append_of_ne_nil _ hne'] using ht.2)
  exact chainClass_eq_zero_of_perm hperm
    (chainClass_eq_zero_of_relation_zero (hs.of_perm hperm) h0)

end ChainFactorization.CellList
