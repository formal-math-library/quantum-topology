import Canon.Aarhus.Proofs.ColourPairing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestPairing

/-!
# Struts beside a graph

Struts placed beside a legged graph, and what becomes of them when one of their ends is joined to
a leg of the graph: that leg takes the place of the other end.

## Main definitions

* `Canon.FiniteType.LeggedGraph.struts m`: `m` disjoint struts, the ends of the `j`-th being
  `(j, 0)` and `(j, 1)`.
* `Canon.FiniteType.LeggedGraph.strutRename`: the names of the legs after joining a leg to an end
  of a strut.

## Main results

* `Canon.FiniteType.LeggedGraph.joinPair_unionCls_struts`: joining a leg to an end of one of
  `m + 1` struts leaves `m` struts beside the graph with the leg renamed.
* `Canon.FiniteType.LeggedGraph.joinPair_strut`: joining the two ends of a strut gives a circle.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

/-- `m` struts side by side: the leg `(j, 0)` is joined to the leg `(j, 1)`. -/
def struts (m : ℕ) : LeggedGraph Empty (Fin m × Fin 2) where
  mate := (Equiv.refl _).sumCongr ((Equiv.refl _).prodCongr (Equiv.swap 0 1))
  mate_mate := by
    rintro (⟨v, -⟩ | ⟨j, k⟩)
    · exact v.elim
    · simp [Equiv.swap_apply_self]
  mate_ne := by
    rintro (⟨v, -⟩ | ⟨j, k⟩)
    · exact v.elim
    · simp [swap_two_ne k]

/-- The edges of the struts. -/
theorem struts_mate {m : ℕ} (p : Fin m × Fin 2) :
    (struts m).mate (.inr p) = .inr (p.1, Equiv.swap 0 1 p.2) := rfl

/-- The ends of the strut `j` set apart from those of the other `m` struts. -/
def strutSplit {m : ℕ} (j : Fin (m + 1)) : (Fin m × Fin 2) ⊕ Fin 2 ≃ Fin (m + 1) × Fin 2 where
  toFun := Sum.elim (fun p => (j.succAbove p.1, p.2)) fun k => (j, k)
  invFun p := Fin.succAboveCases j (Sum.inr p.2) (fun i => Sum.inl (i, p.2)) p.1
  left_inv := by rintro (⟨i, k⟩ | k) <;> simp
  right_inv := by
    rintro ⟨i, k⟩
    induction i using Fin.succAboveCases j <;> simp

/-- The edge of a strut. -/
theorem strut_mate : ∀ k : Fin 2, strut.mate (.inr k) = .inr (Equiv.swap 0 1 k) := by decide

variable {R : Type} [CommRing R]

/-- One strut more is one strut beside the others. -/
theorem cls_struts_succ {m : ℕ} (j : Fin (m + 1)) :
    cls R (struts (m + 1)) =
      mapLegsCls R (strutSplit j) (unionCls R (cls R (struts m)) (cls R strut)) := by
  rw [unionCls_cls, mapLegsCls_cls,
    ← cls_mapVertices (R := R) (((struts m).union strut).mapLegs (strutSplit j))
      (Equiv.sumEmpty Empty Empty)]
  refine congrArg (cls R) (eq_of_mate fun p => ?_)
  rcases p with ⟨v, -⟩ | p
  · exact v.elim
  obtain ⟨x, rfl⟩ := (strutSplit j).surjective p
  rw [struts_mate]
  set H := ((struts m).union strut).mapLegs (strutSplit j)
  have h₁ : H.mate (Sum.inr (strutSplit j x)) = ((Equiv.refl _).sumCongr (strutSplit j))
      (((struts m).union strut).mate (Sum.inr x)) :=
    map_mate ((Equiv.refl _).sumCongr (strutSplit j)) _ (Sum.inr x)
  have h₂ : (H.mapVertices (Equiv.sumEmpty Empty Empty)).mate (Sum.inr (strutSplit j x)) =
      (((Equiv.sumEmpty Empty Empty).prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _))
        (H.mate (Sum.inr (strutSplit j x))) :=
    map_mate _ _ (Sum.inr (strutSplit j x))
  rw [h₂, h₁]
  rcases x with ⟨i, k⟩ | k
  · rw [show ((struts m).union strut).mate (Sum.inr (Sum.inl (i, k))) =
        unionPorts (.inl (.inr (i, Equiv.swap 0 1 k))) from union_mate_inl (struts m) strut (.inr (i, k))]
    rfl
  · rw [show ((struts m).union strut).mate (Sum.inr (Sum.inr k)) =
        unionPorts (.inr (strut.mate (.inr k))) from union_mate_inr (struts m) strut (.inr k),
      strut_mate]
    rfl

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The names of the legs when the leg `ℓ` is joined to the end `k` of a strut: the other end
takes the place of `ℓ`. -/
def strutRename (ℓ : L) (k : Fin 2) :
    L ≃ {l : L ⊕ Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr k} where
  toFun l := if h : l = ℓ then ⟨.inr (Equiv.swap 0 1 k), by simp, by simp [swap_two_ne k]⟩
    else ⟨.inl l, by simp [h], by simp⟩
  invFun x := x.1.elim id fun _ => ℓ
  left_inv l := by
    by_cases h : l = ℓ <;> simp [h]
  right_inv := by
    rintro ⟨l | i, h₁, h₂⟩
    · have : l ≠ ℓ := fun e => h₁ (congrArg _ e)
      simp [this]
    · have : i = Equiv.swap 0 1 k := (by decide : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b) i k
        fun e => h₂ (congrArg _ e)
      simp [this]

omit [Fintype L] in
/-- The leg joined to the strut is named by the other end. -/
theorem strutRename_self (ℓ : L) (k : Fin 2) :
    (strutRename ℓ k ℓ : L ⊕ Fin 2) = .inr (Equiv.swap 0 1 k) := by simp [strutRename]

omit [Fintype L] in
/-- The other legs keep their names. -/
theorem strutRename_of_ne {ℓ : L} {l : L} (k : Fin 2) (h : l ≠ ℓ) :
    (strutRename ℓ k l : L ⊕ Fin 2) = .inl l := by simp [strutRename, h]

/-- Joining a leg to an end of a strut renames it. -/
theorem joinPair_unionCls_strut (δ : R) (u : LeggedSpace R L) (ℓ : L) (k : Fin 2) :
    joinPair δ (Sum.inl_ne_inr : (Sum.inl ℓ : L ⊕ Fin 2) ≠ .inr k)
        (unionCls R u (cls R strut)) = mapLegsCls R (strutRename ℓ k) u := by
  classical
  refine LinearMap.congr_fun (f := (joinPair δ (Sum.inl_ne_inr : (Sum.inl ℓ : L ⊕ Fin 2) ≠ .inr k))
    ∘ₗ (unionCls R).flip (cls R strut)) (g := mapLegsCls R (strutRename ℓ k))
    (hom_ext fun n G => ?_) u
  rw [LinearMap.comp_apply, LinearMap.flip_apply, unionCls_cls, joinPair, LinearMap.comp_apply,
    mapLegsCls_cls, joinLegsCls_cls, mapLegsCls_cls]
  set e := pairFirst (Sum.inl_ne_inr : (Sum.inl ℓ : L ⊕ Fin 2) ≠ .inr k)
  set H := (G.union strut).mapLegs e.symm
  set σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let a : LeggedPort (Fin n) L ⊕ LeggedPort Empty (Fin 2) ≃
      LeggedPort (Fin n ⊕ Empty) (Fin 2 ⊕ {l : L ⊕ Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr k}) :=
    unionPorts.trans ((Equiv.refl _).sumCongr e.symm)
  have hl : ∀ p, H.mate (a (.inl p)) = a (.inl (G.mate p)) := fun p =>
    (map_mate _ _ _).trans (congrArg ((Equiv.refl _).sumCongr e.symm) (union_mate_inl G strut p))
  have hr : ∀ p, H.mate (a (.inr p)) = a (.inr (strut.mate p)) := fun p =>
    (map_mate _ _ _).trans (congrArg ((Equiv.refl _).sumCongr e.symm) (union_mate_inr G strut p))
  have hℓ : a (.inl (.inr ℓ)) = .inr (.inl 0) :=
    congrArg Sum.inr (e.symm_apply_eq.2 rfl)
  have hk : a (.inr (.inr k)) = .inr (.inl 1) :=
    congrArg Sum.inr (e.symm_apply_eq.2 rfl)
  let port : LeggedPort (Fin n) L →
      LeggedPort (Fin n ⊕ Empty) {l : L ⊕ Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr k} :=
    Sum.map (fun q => (Sum.inl q.1, q.2)) (strutRename ℓ k)
  have hport : ∀ p, Quot.mk (ArcStep H.mate (legGluing σ)) (freePort (port p)) =
      Quot.mk _ (a (.inl p)) := by
    intro p
    rcases p with q | l
    · rfl
    · by_cases hlℓ : l = ℓ
      · subst hlℓ
        have h1 : freePort (port (.inr l)) = a (.inr (.inr (σ k))) := by
          refine congrArg Sum.inr (Eq.symm (e.symm_apply_eq.2 ?_))
          rw [pairFirst_inr, strutRename_self]
          rfl
        have h2 : H.mate (a (.inr (.inr k))) = a (.inr (.inr (σ k))) := by
          rw [hr]
          exact congrArg (fun p => a (.inr p)) (strut_mate k)
        rw [h1, ← h2, mk_arc, hk, hℓ]
        exact mk_glue (Sum.inr (Sum.inl 0))
      · refine congrArg (Quot.mk _) (congrArg Sum.inr (Eq.symm (e.symm_apply_eq.2 ?_)))
        rw [pairFirst_inr, strutRename_of_ne k hlℓ]
        rfl
  have hcirc : numJoinCircles H σ = 0 := by
    rw [numJoinCircles_swap_two, if_neg]
    rw [← hℓ, hl, ← hk]
    exact fun h => Sum.inl_ne_inr (a.injective h)
  rw [joinValue, hcirc, pow_zero, one_smul]
  refine Eq.trans (congrArg (cls R) ?_)
    (cls_mapVertices (R := R) (G.mapLegs (strutRename ℓ k)) (Equiv.sumEmpty (Fin n) Empty).symm)
  refine eq_of_mate fun p => ?_
  have hp : ∃ q, port q = p := by
    rcases p with ⟨v | v, i⟩ | l
    · exact ⟨.inl (v, i), rfl⟩
    · exact v.elim
    · exact ⟨.inr ((strutRename ℓ k).symm l), congrArg Sum.inr ((strutRename ℓ k).apply_symm_apply l)⟩
  obtain ⟨q, rfl⟩ := hp
  have hmate : ((G.mapLegs (strutRename ℓ k)).mapVertices
      (Equiv.sumEmpty (Fin n) Empty).symm).mate (port q) = port (G.mate q) := by
    have hg : ∀ x, port x = ((Equiv.sumEmpty (Fin n) Empty).symm.prodCongr (Equiv.refl (Fin 3))
        |>.sumCongr (Equiv.refl _)) (((Equiv.refl _).sumCongr (strutRename ℓ k)) x) := by
      rintro (x | l) <;> rfl
    rw [hg, hg]
    exact (map_mate _ _ _).trans (congrArg _ (map_mate _ _ _))
  rw [hmate]
  refine joinLegs_mate_eq H σ _ _ ?_ ?_
  · rw [hport, hport, ← hl]
    exact mk_arc _
  · intro h
    have hinj : Function.Injective port :=
      Sum.map_injective.2 ⟨fun x y h => by simpa [Prod.ext_iff] using h,
        (strutRename ℓ k).injective⟩
    exact G.mate_ne q (hinj h)

/-- The names of the legs when the leg `ℓ` is joined to the end `k` of the strut `j` among
`m + 1`. -/
def strutsRename {m : ℕ} (ℓ : L) (j : Fin (m + 1)) (k : Fin 2) :
    L ⊕ Fin m × Fin 2 ≃
      {l : L ⊕ Fin (m + 1) × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr (j, k)} where
  toFun := Sum.elim
    (fun l => if h : l = ℓ then ⟨.inr (j, Equiv.swap 0 1 k), by simp, by simp [swap_two_ne k]⟩
      else ⟨.inl l, by simp [h], by simp⟩)
    fun p => ⟨.inr (j.succAbove p.1, p.2), by simp, by simp [Fin.succAbove_ne]⟩
  invFun x := x.1.elim Sum.inl fun p =>
    ((strutSplit j).symm p).elim Sum.inr fun _ => .inl ℓ
  left_inv := by
    rintro (l | ⟨i, i'⟩)
    · by_cases h : l = ℓ
      · subst h
        simp [strutSplit]
      · simp [h]
    · simp [strutSplit]
  right_inv := by
    rintro ⟨l | ⟨i, i'⟩, h₁, h₂⟩
    · have : l ≠ ℓ := fun e => h₁ (congrArg _ e)
      simp [this]
    · induction i using Fin.succAboveCases j with
      | x =>
        have : i' = Equiv.swap 0 1 k :=
          (by decide : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b) i' k
            fun e => h₂ (by rw [e])
        simp [strutSplit, this]
      | p i => simp [strutSplit]

omit [Fintype L] in
/-- The leg joined to a strut is named by the other end of it. -/
theorem strutsRename_self {m : ℕ} (ℓ : L) (j : Fin (m + 1)) (k : Fin 2) :
    (strutsRename ℓ j k (.inl ℓ) : L ⊕ Fin (m + 1) × Fin 2) =
      .inr (j, Equiv.swap 0 1 k) := by simp [strutsRename]

omit [Fintype L] in
/-- The other legs keep their names. -/
theorem strutsRename_of_ne {m : ℕ} {ℓ l : L} (j : Fin (m + 1)) (k : Fin 2) (h : l ≠ ℓ) :
    (strutsRename ℓ j k (.inl l) : L ⊕ Fin (m + 1) × Fin 2) = .inl l := by
  simp [strutsRename, h]

omit [Fintype L] in
/-- The remaining struts are numbered as before. -/
theorem strutsRename_inr {m : ℕ} (ℓ : L) (j : Fin (m + 1)) (k : Fin 2) (p : Fin m × Fin 2) :
    (strutsRename ℓ j k (.inr p) : L ⊕ Fin (m + 1) × Fin 2) = .inr (j.succAbove p.1, p.2) := rfl

/-- Joining a leg of a graph to an end of one of `m + 1` struts beside it leaves `m` struts beside
the graph with the leg renamed. -/
theorem joinPair_unionCls_struts (δ : R) {m : ℕ} (u : LeggedSpace R L) (ℓ : L)
    (j : Fin (m + 1)) (k : Fin 2) :
    joinPair δ (Sum.inl_ne_inr : (Sum.inl ℓ : L ⊕ Fin (m + 1) × Fin 2) ≠ .inr (j, k))
        (unionCls R u (cls R (struts (m + 1)))) =
      mapLegsCls R (strutsRename ℓ j k) (unionCls R u (cls R (struts m))) := by
  set U := unionCls R u (cls R (struts m))
  set e : (L ⊕ Fin m × Fin 2) ⊕ Fin 2 ≃ L ⊕ Fin (m + 1) × Fin 2 :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.refl L).sumCongr (strutSplit j))
  have hU : unionCls R u (cls R (struts (m + 1))) = mapLegsCls R e (unionCls R U (cls R strut)) := by
    rw [cls_struts_succ j]
    conv_lhs => rw [← mapLegsCls_refl u, unionCls_mapLegsCls, unionCls_assoc, mapLegsCls_trans]
  set ρ : {l : (L ⊕ Fin m × Fin 2) ⊕ Fin 2 // l ≠ .inl (.inl ℓ) ∧ l ≠ .inr k} ≃
      {l : L ⊕ Fin (m + 1) × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr (j, k)} :=
    e.subtypeEquiv fun l => by
      rw [show (Sum.inl ℓ : L ⊕ Fin (m + 1) × Fin 2) = e (.inl (.inl ℓ)) from rfl,
        show (Sum.inr (j, k) : L ⊕ Fin (m + 1) × Fin 2) = e (.inr k) from rfl,
        e.injective.ne_iff, e.injective.ne_iff]
  have key : joinPair δ (Sum.inl_ne_inr : (Sum.inl ℓ : L ⊕ Fin (m + 1) × Fin 2) ≠ .inr (j, k))
        (mapLegsCls R e (unionCls R U (cls R strut))) =
      mapLegsCls R ρ (joinPair δ Sum.inl_ne_inr (unionCls R U (cls R strut))) := by
    simp only [joinPair, LinearMap.comp_apply]
    rw [← joinLegsCls_mapLegsCls δ swap_two_involutive swap_two_ne swap_two_involutive swap_two_ne
      (Equiv.refl (Fin 2)) ρ (fun _ => rfl), mapLegsCls_trans, mapLegsCls_trans]
    refine congrArg _ (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) _)
    obtain ⟨y, rfl⟩ := (pairFirst (Sum.inl_ne_inr :
      (Sum.inl (Sum.inl ℓ) : (L ⊕ Fin m × Fin 2) ⊕ Fin 2) ≠ .inr k)).surjective l
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_eq]
    rcases y with i | x
    · fin_cases i <;> rfl
    · rfl
  rw [hU, key, joinPair_unionCls_strut, mapLegsCls_trans]
  refine LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => Subtype.ext ?_)) U
  rcases l with l | p
  · by_cases h : l = ℓ
    · subst h
      exact (congrArg e (strutRename_self _ k)).trans (strutsRename_self _ j k).symm
    · exact (congrArg e (strutRename_of_ne k (Sum.inl_injective.ne h))).trans
        (strutsRename_of_ne j k h).symm
  · exact (congrArg e (strutRename_of_ne k Sum.inr_ne_inl)).trans
      (strutsRename_inr ℓ j k p).symm

omit [Fintype L] [DecidableEq L] in
/-- Joining the two ends of a strut gives a circle. -/
theorem joinPair_strut (δ : R) {L' : Type} [Fintype L'] [DecidableEq L'] (e : Fin 2 ≃ L')
    {ℓ x : L'} (h : ℓ ≠ x) (f : Empty ≃ {l : L' // l ≠ ℓ ∧ l ≠ x}) :
    joinPair δ h (mapLegsCls R e (cls R strut)) = δ • mapLegsCls R f (cls R emptyLegged) := by
  classical
  set d := (pairFirst h).trans e.symm
  have hd : ∀ l : Fin 2 ⊕ {l : L' // l ≠ ℓ ∧ l ≠ x}, ∃ i, l = .inl i := by
    rintro (i | l)
    · exact ⟨i, rfl⟩
    · exact (f.symm l).elim
  rw [joinPair, LinearMap.comp_apply, mapLegsCls_cls, mapLegsCls_cls, joinLegsCls_cls, joinValue,
    numJoinCircles_swap_two, if_pos, pow_one]
  · refine congrArg (δ • ·) ?_
    rw [mapLegsCls_cls]
    refine congrArg (cls R) (eq_of_mate fun p => ?_)
    rcases p with ⟨v, -⟩ | l
    · exact v.elim
    · exact (f.symm l).elim
  · obtain ⟨i, hi⟩ := (e.surjective ℓ)
    obtain ⟨i', hi'⟩ := (e.surjective x)
    have hii : i' = Equiv.swap 0 1 i :=
      (by decide : ∀ a b : Fin 2, a ≠ b → b = Equiv.swap 0 1 a) i i'
        fun E => h (by rw [← hi, ← hi', E])
    have hs : strut.mate (.inr i) = .inr i' := by
      rw [hii]
      exact strut_mate i
    have e0 : (pairFirst h).symm (e i) = .inl 0 := (pairFirst h).symm_apply_eq.2 hi
    have e1 : (pairFirst h).symm (e i') = .inl 1 := (pairFirst h).symm_apply_eq.2 hi'
    rw [← e0, ← e1]
    exact (map_mate _ _ _).trans (congrArg _ ((map_mate _ _ _).trans (congrArg _ hs)))

end Canon.FiniteType.LeggedGraph

end
