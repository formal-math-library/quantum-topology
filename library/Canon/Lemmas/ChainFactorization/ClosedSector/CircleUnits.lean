/-
The units at one circle and the comparison with values at cyclic words.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Exactness
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleMap
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleUnit

/-!
# The tensor product at one circle computes the cyclic bar complex

The classes of generators are exactly the values at cyclic words modulo the units off the first
place.  So the map from values at cyclic words is a quasi-isomorphism from the cyclic bar
differential to the differential of the tensor product.

* `ChainFactorization.ClosedSector.ker_circleMap`, `circleMap_surjective`: the two sides.
* `ChainFactorization.ClosedSector.isHomologyIso_circleMap`: the quasi-isomorphism.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory CellList ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
  TheoryCalabiYau AnnulusFreeness
open scoped DirectSum

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

section Drop

variable {T : OpenClosedBoundary L} (j : Fin T.numOpen) {P : List (L × L)} {a : L}
  (f : BoundaryIso (openBoundary (P ++ (Disc.unit a).target)) T)
  (hf : ∀ m : Fin P.length, (f.intervals ((appendIso P _).intervals (Fin.castAdd _ m))).val =
    if m.val < j.val then m.val else m.val + 1)

include hf in
/-- An interval beside the unit keeps its place. -/
theorem dropSlot_eq (i : Fin (T.numOpen - 1)) (hi : i.val < P.length) :
    dropSlot j i = f.intervals ((appendIso P _).intervals (Fin.castAdd _ ⟨i.val, hi⟩)) := by
  refine Fin.ext (Eq.trans ?_ (hf ⟨i.val, hi⟩).symm)
  simp [dropSlot]
  split_ifs <;> rfl

/-- The intervals beside that of a unit. -/
def dropIso : BoundaryIso (openBoundary (P ++ (Disc.unit a).source)) (dropBoundary T j) where
  closed := finCongr rfl
  intervals := finCongr (by
    have := Fintype.card_congr f.intervals
    simp [openBoundary, Disc.source, Disc.target] at this ⊢
    omega)
  src_eq o := by
    have ho : o.val < P.length := o.isLt.trans_eq (by simp [openBoundary, Disc.source])
    refine (congrArg T.src (dropSlot_eq j f hf _ ho)).trans (((f.src_eq _).trans
      ((appendIso P _).src_eq _)).trans ((Fin.append_left _ _ _).trans ?_))
    exact congrArg Prod.fst (List.getElem_append_left (bs := (Disc.unit a).source) ho).symm
  tgt_eq o := by
    have ho : o.val < P.length := o.isLt.trans_eq (by simp [openBoundary, Disc.source])
    refine (congrArg T.tgt (dropSlot_eq j f hf _ ho)).trans (((f.tgt_eq _).trans
      ((appendIso P _).tgt_eq _)).trans ((Fin.append_left _ _ _).trans ?_))
    exact congrArg Prod.snd (List.getElem_append_left (bs := (Disc.unit a).source) ho).symm

end Drop

/-- The indices of the generator of a word at which there are units. -/
theorem exists_unit_index (V : ClosedWord L) {p : ℕ} (hp : 1 ≤ p) (hpV : p < V.size)
    (h : V.1[p]? = V.1[p + 1]?) :
    ∃ j : Fin (unitCorners (ClosedWord.cornersEquiv L V).1).length,
      (unitSlot (ClosedWord.cornersEquiv L V).1 j).val = p := by
  have hlen := V.length_corners
  have hl := V.length_eq
  let k : Fin V.corners.length := ⟨p, hlen.symm ▸ hpV⟩
  have hmem : (⟨0, k⟩ : Σ c : Fin 1, Fin ((ClosedWord.cornersEquiv L V).1 c).length) ∈
      unitCorners (ClosedWord.cornersEquiv L V).1 := by
    refine (mem_unitCorners _).2 ⟨show p ≠ 0 by omega, ?_⟩
    show V.corners.get (prevCorner k) = V.corners.get k
    rw [V.get_prevCorner_corners, V.get_corners]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  obtain ⟨j, hj⟩ := List.get_of_mem hmem
  refine ⟨j, ?_⟩
  rw [unitSlot, hj]
  exact val_circleSlot _ k

/-- The place of a unit of a generator and the word without it. -/
theorem exists_insertUnit_eq (V : ClosedWord L)
    (j : Fin (unitCorners (ClosedWord.cornersEquiv L V).1).length) :
    ∃ (W : ClosedWord L) (p : ℕ) (h : p ≤ W.size), 1 ≤ p ∧ W.insertUnit p h = V ∧
      (unitSlot (ClosedWord.cornersEquiv L V).1 j).val = p := by
  have hlen := V.length_corners
  have hl := V.length_eq
  obtain ⟨hk, e⟩ := (mem_unitCorners _).1
    (List.get_mem (unitCorners (ClosedWord.cornersEquiv L V).1) j)
  have hval : ∀ z : Σ c : Fin 1, Fin ((ClosedWord.cornersEquiv L V).1 c).length,
      z.2.val ≠ 0 → ((ClosedWord.cornersEquiv L V).1 z.1).get (prevCorner z.2) =
        ((ClosedWord.cornersEquiv L V).1 z.1).get z.2 →
      ∃ p, 1 ≤ p ∧ p < V.size ∧ V.1[p]? = V.1[p + 1]? ∧
        (cutSlot (circleBoundary L) (ClosedWord.cornersEquiv L V).1 (.inr z)).val = p := by
    rintro ⟨c, k⟩ hk e
    obtain rfl : c = 0 := Subsingleton.elim c 0
    have hk' : k.val < V.size := k.isLt.trans_eq hlen
    refine ⟨k.val, Nat.one_le_iff_ne_zero.2 hk, hk', ?_, val_circleSlot _ k⟩
    have e' := (V.get_prevCorner_corners k).symm.trans (e.trans (V.get_corners k))
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), e']
  obtain ⟨p, hp, hpV, hval, hslot⟩ := hval _ hk e
  let W : ClosedWord L := ⟨V.1.take (p + 1) ++ V.1.drop (p + 2), by
    rw [List.length_append, List.length_take, List.length_drop]
    omega, by
    rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by
        rw [List.length_take]; omega)), List.head?_take, if_neg (by omega)]
    rcases Nat.lt_or_ge (p + 2) V.1.length with h | h
    · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by
        rw [List.length_drop]; omega)), List.getLast?_drop, if_neg (by omega), V.2.2]
    · rw [List.drop_eq_nil_of_le h, List.append_nil, List.getLast?_take, if_neg (by omega),
        V.2.2, List.getLast?_eq_getElem?, show V.1.length - 1 = p + 1 by omega, ← hval]
      simp [List.getElem?_eq_getElem (show p < V.1.length by omega)]⟩
  have hW : W.size = V.size - 1 := by
    simp only [ClosedWord.size, W, List.length_append, List.length_take, List.length_drop]
    omega
  refine ⟨W, p, by omega, hp, Subtype.ext (List.ext_getElem? fun k => ?_), hslot⟩
  rw [W.getElem?_insertUnit]
  simp only [W, List.getElem?_append, List.length_take, List.getElem?_take, List.getElem?_drop]
  rcases lt_trichotomy k (p + 1) with h | rfl | h
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel, hval]
  · rw [if_neg (by omega), if_neg (by omega), show p + 2 + (k - 1 - min (p + 1) V.1.length) = k by
      omega]

/-- **A unit of a generator is the unit of the category at that place**, up to an identification
of the intervals beside it. -/
theorem exists_unitCellHom_eq {W V : ClosedWord L} {p : ℕ} {P : List (L × L)} {a : L}
    (τ : IntervalPerm (arcs W.1) (P ++ (Disc.unit a).source))
    (ρ : IntervalPerm (P ++ (Disc.unit a).target) (arcs V.1))
    (hρ : ∀ m < P.length, ρ.dest m = if m < p then m else m + 1) (hρ' : ρ.dest P.length = p)
    (j : Fin (unitCorners (ClosedWord.cornersEquiv L V).1).length)
    (hj : (unitSlot (ClosedWord.cornersEquiv L V).1 j).val = p) :
    ∃ (φ : (openObject (arcs W.1) : Open K d L) ⟶
          unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
      (ψ : unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j ⟶ openObject (arcs W.1)),
      ψ ≫ φ = 𝟙 _ ∧
        φ ≫ unitCellHom (oneCircle K d L) (ClosedWord.cornersEquiv L V) j =
          permHom τ ≫ discHom (Disc.unit a) P ≫ permHom ρ ≫ wordHom V := by
  set k := unitSlot (ClosedWord.cornersEquiv L V).1 j with hk
  set f : BoundaryIso (openBoundary (P ++ (Disc.unit a).target))
      (cutBoundary (circleBoundary L) (ClosedWord.cornersEquiv L V).1) :=
    ρ.boundaryIso.trans V.cornersIso
  have hlt : P.length < (P ++ (Disc.unit a).target).length := by simp [Disc.target]
  have hf : ∀ m : Fin P.length, (f.intervals ((appendIso P _).intervals (Fin.castAdd _ m))).val =
      if m.val < k.val then m.val else m.val + 1 := fun m => by
    have h := hρ m.val m.isLt
    rw [IntervalPerm.dest, dif_pos (by omega)] at h
    rw [hj]
    exact h
  have hout : discOut f rfl = k := Fin.ext (by
    have h := hρ'
    rw [IntervalPerm.dest, dif_pos hlt] at h
    rw [hj]
    exact h)
  let e := dropIso k f hf
  have hcell := chainClass_unitDisc (K := K) (d := d) rfl k e f hout
    fun m => (dropSlot_eq k f hf (besideIn e f m).1 m.isLt).symm
  refine ⟨relabelHom (X := openObject (arcs W.1))
      (Y := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j) (τ.boundaryIso.trans e),
    relabelHom (X := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
      (Y := openObject (arcs W.1)) (τ.boundaryIso.trans e).symm, ?_, ?_⟩
  · exact ((relabelHom_comp (X := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
      (Y := openObject (arcs W.1))
      (Z := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j) _ _).trans
      (congrArg _ (BoundaryIso.symm_trans_self _))).trans (relabelHom_refl _)
  · have hu : (unitCellHom (oneCircle K d L) (ClosedWord.cornersEquiv L V) j :
        unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j ⟶ _) =
        openHom (chainClass K d (((Disc.unit a).cellBeside P).reindex e f)) :=
      congrArg openHom hcell.symm
    have e₂ :
        (permHom ρ : (openObject (P ++ (Disc.unit a).target) : Open K d L) ⟶ _) ≫ wordHom V =
        relabelHom (X := openObject (P ++ (Disc.unit a).target))
          (Y := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V)) f :=
      relabelHom_comp (X := openObject (P ++ (Disc.unit a).target)) (Y := openObject (arcs V.1))
        (Z := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V)) _ _
    have e₁ : (relabelHom (X := openObject (arcs W.1))
        (Y := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
        (τ.boundaryIso.trans e) : (openObject (arcs W.1) : Open K d L) ⟶ _) ≫
        relabelHom (X := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
          (Y := openObject (P ++ (Disc.unit a).source)) e.symm = permHom τ :=
      (relabelHom_comp (X := openObject (arcs W.1))
        (Y := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
        (Z := openObject (P ++ (Disc.unit a).source)) _ _).trans (congrArg _
          ((BoundaryIso.trans_assoc τ.boundaryIso e e.symm).trans
            ((congrArg (BoundaryIso.trans τ.boundaryIso) (BoundaryIso.self_trans_symm e)).trans
              (BoundaryIso.trans_refl _))))
    refine (congrArg (_ ≫ ·) (hu.trans (openHom_reindex
      (X := openObject (P ++ (Disc.unit a).source))
      (X' := unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
      (Y := openObject (P ++ (Disc.unit a).target))
      (Y' := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V)) e f
      ((Disc.unit a).isNodal_cellBeside P)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg₂ (· ≫ ·) e₁ (congrArg (_ ≫ ·) e₂.symm)

variable {M : LeftModule.{u, u, u, u} K (Open K d L)}
  {Φ : UnitalExtendedCalabiYau.{u, u, u} K L d} (R : Realisation Φ M)

/-- A unit inserted off the first place, as a unit of the generator. -/
theorem value_wordUnit {W V : ClosedWord L} {p : ℕ} (h : p ≤ W.size) (hV : W.insertUnit p h = V)
    (j : Fin (unitCorners (ClosedWord.cornersEquiv L V).1).length)
    (hj : (unitSlot (ClosedWord.cornersEquiv L V).1 j).val = p) :
    ∃ G : Φ.obj (arcs W.1) →ₗ[K]
        M.obj (unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j),
      Function.Surjective G ∧ ∀ x, ∃ y : Φ.obj (arcs V.1),
        Φ.wordUnit p (Φ.wordIncl W x) = Φ.wordIncl V y ∧
          M.act (wordHom V) (R.value _ y) =
            ((((p : ℤ).negOnePow : ℤˣ) : ℤ) : K) •
              M.act (unitCellHom (oneCircle K d L) (ClosedWord.cornersEquiv L V) j) (G x) := by
  subst hV
  have hl := W.length_eq
  obtain ⟨a, ha⟩ : ∃ a, W.1[p]'(by omega) = a := ⟨_, rfl⟩
  set A := arcs (W.1.take (p + 1))
  set C := arcs (W.1.drop p)
  have hA : A.length = p := by
    simp only [A, length_arcs, List.length_take]; omega
  have hC : C.length = W.size - p := by
    simp only [C, length_arcs, List.length_drop]; omega
  have e : arcs W.1 = (A ++ []) ++ C := by
    rw [List.append_nil]
    exact (arcs_append_drop W.1 p (by omega)).symm
  have e' : (A ++ (Disc.unit a).target) ++ C = arcs (W.insertUnit p h).1 :=
    W.arcs_insertUnit_of h ha hA e
  set τ : IntervalPerm (arcs W.1) ((A ++ C) ++ (Disc.unit a).source) :=
    (IntervalPerm.ofEq e).trans (IntervalPerm.swapLast A (Disc.unit a).source C)
  set ρ : IntervalPerm ((A ++ C) ++ (Disc.unit a).target) (arcs (W.insertUnit p h).1) :=
    (IntervalPerm.swapLast A C (Disc.unit a).target).trans (IntervalPerm.ofEq e')
  have ht : (Disc.unit a).target.length = 1 := rfl
  obtain ⟨φ, ψ, hψ, hφ⟩ := exists_unitCellHom_eq (K := K) (d := d) (p := p) τ ρ
    (fun m hm => by
      simp only [ρ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swapLast,
        List.length_append, hA, hC, ht] at hm ⊢
      split_ifs <;> omega)
    (by
      simp only [ρ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swapLast,
        List.length_append, hA, hC, ht]
      split_ifs <;> omega) j hj
  refine ⟨M.act φ ∘ₗ (R.value _).toLinearMap, fun y => ⟨(R.value _).symm (M.act ψ y), ?_⟩,
    fun x => ⟨(((p : ℤ).negOnePow : ℤˣ) : ℤ) • Φ.perm (IntervalPerm.ofEq e')
      (Φ.place (.unit a) A C (Φ.perm (IntervalPerm.ofEq e) x)), ?_, ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [← M.act_comp, hψ, M.act_id]
  · rw [Φ.wordUnit_incl h ha rfl hA e e', map_zsmul]
    rfl
  · rw [map_zsmul, map_zsmul]
    erw [value_place R]
    rw [LinearMap.comp_apply, ← M.act_comp, hφ,
      ← Int.cast_smul_eq_zsmul K, map_smul, ← M.act_comp]
    refine congrArg (_ • ·) ?_
    rw [show ((Disc.unit a).weight : K) = 1 from Int.cast_one, one_smul]
    simp only [Category.assoc]
    rfl

/-- Units off the first place go to zero. -/
theorem degenerate_le_ker : Φ.wordUnits.degenerate ≤ LinearMap.ker (circleMap R) := by
  refine iSup_le fun q => iSup₂_le fun p hp => ?_
  rw [Finset.mem_Icc] at hp
  rw [LinearMap.range_le_ker_iff]
  refine Φ.words_ext fun W x => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases h : p ≤ W.size
  · rw [Φ.wordUnits.unitFrom_apply (Φ.wordIncl_mem W x) h]
    have hV := W.size_insertUnit h
    obtain ⟨j, hj⟩ := exists_unit_index (W.insertUnit p h) hp.1 (by omega) (by
      rw [W.getElem?_insertUnit h, W.getElem?_insertUnit h, if_pos le_rfl, if_neg (by omega),
        Nat.add_sub_cancel])
    obtain ⟨G, -, hG⟩ := value_wordUnit R h rfl j hj
    obtain ⟨y, hy, hy'⟩ := hG x
    rw [show Φ.wordUnits.unit = Φ.wordUnit from rfl, hy, circleMap_incl, wordClass,
      LinearMap.comp_apply, hy', map_smul, ← coendClass_act]
    refine (congrArg (fun z => _ • coendClass (homFunctor (openInclusion K d L) (oneCircle K d L))
      M _ z (G x)) ((homPresentation (oneCircle K d L)).act_unit _ j)).trans ?_
    exact (congrArg (_ • ·) (LinearMap.congr_fun (map_zero _) _)).trans (smul_zero _)
  · rw [Φ.wordUnits.unitFrom_eq_zero (Φ.wordIncl_mem W x) h, map_zero]

/-- The value at a word, in the coordinates of its generator. -/
def coordinate (W : ClosedWord L) : Φ.obj (arcs W.1) ≃ₗ[K]
    M.obj (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)) :=
  (R.value _).trans (LinearEquiv.ofLinearMap (M.act (wordHom W)) (M.act (wordHomInv W))
    (LinearMap.ext fun y => ((M.act_comp (wordHomInv W) (wordHom W) y).symm.trans
      (by rw [wordHomInv_hom, M.act_id]; rfl)).trans rfl)
    (LinearMap.ext fun y => ((M.act_comp (wordHom W) (wordHomInv W) y).symm.trans
      (by rw [wordHom_inv, M.act_id]; rfl)).trans rfl) :
    M.obj (openObject (arcs W.1)) ≃ₗ[K]
      M.obj (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)))

/-- The values from units of the generator are values with a unit off the first place. -/
theorem coordinate_symm_mem (W : ClosedWord L) {z}
    (hz : z ∈ (homPresentation (oneCircle K d L)).unitImages M (ClosedWord.cornersEquiv L W)) :
    Φ.wordIncl W ((coordinate R W).symm z) ∈ Φ.wordUnits.degenerate := by
  refine (iSup₂_le fun j _ => ?_ :
    (homPresentation (oneCircle K d L)).unitImages M (ClosedWord.cornersEquiv L W) ≤
      (Φ.wordUnits.degenerate).comap (Φ.wordIncl W ∘ₗ (coordinate R W).symm.toLinearMap)) hz
  rintro _ ⟨y, rfl⟩
  obtain ⟨V, p, h, hp, hV, hj⟩ := exists_insertUnit_eq W j
  obtain ⟨G, hG₁, hG⟩ := value_wordUnit R h hV j hj
  obtain ⟨x, hx⟩ := hG₁ (M.act ((homPresentation (oneCircle K d L)).merge _ j) y)
  obtain ⟨v, hv, hv'⟩ := hG x
  rw [hx] at hv'
  replace hv' := hv'.trans (congrArg (_ • ·) (M.act_comp _ _ y).symm)
  have hsign : ((((p : ℤ).negOnePow : ℤˣ) : ℤ) : K) * (((p : ℤ).negOnePow : ℤˣ) : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hco : (coordinate R W).symm
      ((homPresentation (oneCircle K d L)).unitEnd M _ j y) =
        ((((p : ℤ).negOnePow : ℤˣ) : ℤ) : K) • v := by
    refine (coordinate R W).injective (((coordinate R W).apply_symm_apply _).trans
      (Eq.trans ?_ (map_smul (coordinate R W) _ v).symm))
    show M.act _ y = _ • M.act (wordHom W) (R.value _ v)
    rw [hv']
    exact ((smul_smul _ _ _).trans ((congrArg (· • _) hsign).trans (one_smul _ _))).symm
  show Φ.wordIncl W ((coordinate R W).symm
    ((homPresentation (oneCircle K d L)).unitEnd M _ j y)) ∈ Φ.wordUnits.degenerate
  rw [hco, map_smul, ← hv]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem p ?_)
  exact Φ.wordUnits.mem_filtered hp le_rfl h (Φ.wordIncl_mem V x)

/-- **The classes that vanish are the words with a unit off the first place.** -/
theorem ker_circleMap : LinearMap.ker (circleMap R) = Φ.wordUnits.degenerate := by
  classical
  refine le_antisymm (fun z hz => ?_) (degenerate_le_ker R)
  set F := homPresentation (oneCircle K d L)
  rw [← DFinsupp.sum_single (f := z)]
  refine sum_mem fun W _ => ?_
  have key : F.component M (ClosedWord.cornersEquiv L W) ∘ₗ circleMap R =
      (F.pieceMk M (ClosedWord.cornersEquiv L W) ∘ₗ (coordinate R W).toLinearMap) ∘ₗ
        DirectSum.component K _ (fun W : ClosedWord L => Φ.obj (arcs W.1)) W := by
    refine Φ.words_ext fun V x => ?_
    simp only [LinearMap.comp_apply]
    rw [circleMap_incl, wordClass, LinearMap.comp_apply]
    rcases eq_or_ne V W with rfl | hne
    · rw [UnitalExtendedCalabiYau.wordIncl, DirectSum.component.lof_self]
      exact F.component_coendClass_self M _ _
    · rw [UnitalExtendedCalabiYau.wordIncl, DirectSum.component.of, dif_neg hne, map_zero]
      exact F.component_coendClass_of_ne M ((ClosedWord.cornersEquiv L).injective.ne hne) _
  have h0 : F.pieceMk M _ (coordinate R W (z W)) = 0 := by
    have := LinearMap.congr_fun key z
    rw [LinearMap.comp_apply, hz, map_zero] at this
    exact this.symm
  have := coordinate_symm_mem R W ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rwa [LinearEquiv.symm_apply_apply] at this

/-- **Every class comes from a word.** -/
theorem circleMap_surjective : Function.Surjective (circleMap R) := by
  classical
  intro c
  obtain ⟨w, rfl⟩ : ∃ w, (homPresentation (oneCircle K d L)).ofSum M w = c :=
    ⟨_, ((homPresentation (oneCircle K d L)).coendEquiv M).symm_apply_apply c⟩
  induction w using DirectSum.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add w w' hw hw' =>
    obtain ⟨y, hy⟩ := hw
    obtain ⟨y', hy'⟩ := hw'
    exact ⟨y + y', by rw [map_add, map_add, hy, hy']⟩
  | of i q =>
    obtain ⟨W, rfl⟩ := (ClosedWord.cornersEquiv L).surjective i
    obtain ⟨v, rfl⟩ : ∃ v, (homPresentation (oneCircle K d L)).pieceMk M _ v = q :=
      Submodule.mkQ_surjective _ q
    refine ⟨Φ.wordIncl W ((coordinate R W).symm v), ?_⟩
    rw [circleMap_incl]
    erw [← DirectSum.lof_eq_of K, (homPresentation (oneCircle K d L)).ofSum_lof M]
    exact congrArg (coendClass _ M _ _) ((coordinate R W).apply_symm_apply v)

/-- **The cyclic bar complex computes the tensor product at one circle.** -/
theorem isHomologyIso_circleMap :
    IsHomologyIso Φ.wordCyclicBar.boundary
      (coendD (homFunctor (openInclusion K d L) (oneCircle K d L)) M) (circleMap R) := by
  set U := Φ.wordUnits
  let g := Submodule.liftQ U.degenerate (circleMap R) (degenerate_le_ker R)
  have hg : Function.Bijective g := ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _
    (ker_circleMap R).le), fun c => by
      obtain ⟨x, rfl⟩ := circleMap_surjective R c
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  have hcomm : g ∘ₗ
      U.degenerate.mapQ U.degenerate Φ.wordCyclicBar.boundary U.degenerate_le_comap =
      coendD (homFunctor (openInclusion K d L) (oneCircle K d L)) M ∘ₗ g :=
    Submodule.linearMap_qext _ (LinearMap.ext fun x => circleMap_boundary R x)
  refine U.isHomologyIso_mkQ_degenerate.comp (g := g) ⟨hcomm, fun x hx h => ?_, fun c hc => ?_⟩
  · obtain ⟨y, hy⟩ := h
    obtain ⟨y, rfl⟩ := hg.2 y
    exact ⟨y, hg.1 ((LinearMap.congr_fun hcomm y).trans hy)⟩
  · obtain ⟨x, rfl⟩ := hg.2 c
    exact ⟨x, hg.1 ((LinearMap.congr_fun hcomm x).trans (hc.trans (map_zero g).symm)), 0,
      by rw [map_zero, sub_self]⟩

end ChainFactorization.ClosedSector
