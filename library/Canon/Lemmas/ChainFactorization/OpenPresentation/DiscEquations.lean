/-
The values of discs satisfy the local relations of cells.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.TagInsert
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscAbsorbers

/-!
# The local relations for the values of discs

A disc with one slot joined by an edge to another disc is absorbed: the disc with three slots
loses the slot, another disc with one slot becomes the disc without slots, and any larger disc
gives zero.

## Main results

* `phaseMap_absorbUnit`, `phaseMap_absorbUnitPair`, `phaseMap_unitAtDisc`.
-/

universe w u v

namespace ChainFactorization

open IntervalFunctor UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter
  UnitalExtendedCalabiYau.Absorber

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim}

/-- Absorptions by operators with the same maps give the same phase maps. -/
theorem phaseMap_ofOperator_congr {A : List (L × L)} {m m' : ℤ} {f : Φ.Operator A [] m}
    {f' : Φ.Operator A [] m'} (h : ∀ α x, f.app α x = f'.app α x) (T : List (CornerTag L))
    (hT : T.map Prod.snd = A) (U V : List (CornerTag L)) :
    phaseMap ([] : List (CornerEmitter Φ)) [Absorber.ofOperator f T hT] U V =
      phaseMap [] [Absorber.ofOperator f' T hT] U V := by
  have e : f.app = f'.app := funext fun α => LinearMap.ext (h α)
  ext x
  simp only [phaseMap_apply]
  show (Absorber.ofOperator f T hT).app _ _ = (Absorber.ofOperator f' T hT).app _ _
  simp only [Absorber.ofOperator, e]
  rfl

/-- The exchange with no intervals, at the outputs. -/
private theorem append_nil_target (α U : List (L × L)) (h : α ++ [] = α)
    (h' : (α ++ U) ++ [] = α ++ U) :
    ((IntervalPerm.ofEq h).append (IntervalPerm.refl U)).trans
        (IntervalPerm.refl (α ++ U)) =
      (IntervalPerm.swapLast α [] U).trans (IntervalPerm.ofEq h') := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply, List.length_append,
    List.length_nil]
  (repeat' split_ifs) <;> omega

/-- The exchange with no intervals, at the inputs. -/
private theorem append_nil_source (α : List (L × L)) (h₁ : ([] : List (L × L)) = [] ++ [])
    (h₂ : α ++ ([] ++ []) = (α ++ []) ++ []) (h₃ : α ++ [] = α) :
    (((IntervalPerm.refl α).append (IntervalPerm.ofEq h₁)).trans
          ((IntervalPerm.ofEq h₂).trans (IntervalPerm.swapLast α [] []))).trans
        ((IntervalPerm.ofEq h₃).append (IntervalPerm.refl [])) =
      IntervalPerm.refl (α ++ []) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply, List.length_append,
    List.length_nil]
  (repeat' split_ifs) <;> omega

/-- The path of branes of a word, from its last member. -/
theorem branePath_concat (v : List (ℕ × L)) (x : ℕ × L) :
    branePath (v ++ [x]) = x.2 :: v.map Prod.snd := by
  simp [branePath, List.rotate_eq_drop_append_take]

/-- An equality beside intervals is an equality. -/
private theorem ofEq_trans_refl_append_ofEq {X B B' : List (L × L)} (α : List (L × L))
    (e : B = B') (h : X = α ++ B) (h' : X = α ++ B') :
    (IntervalPerm.ofEq h).trans ((IntervalPerm.refl α).append (IntervalPerm.ofEq e)) =
      IntervalPerm.ofEq h' := by
  subst e h
  refine IntervalPerm.ext (Equiv.ext ?_)
  simp [IntervalPerm.forall_append, IntervalPerm.ofEq]

/-- An emission before no intervals is the emission. -/
theorem insertBefore_nil_comp (p : L) {m : ℤ} (f : Φ.Operator ([(p, p)] ++ []) [] m)
    (α : List (L × L)) (x : Φ.obj (α ++ [])) :
    ((Φ.insertBefore (.unit p) rfl []).comp f).app α x =
      f.app α ((Φ.discOperator (.unit p)).app α x) := by
  refine congrArg (f.app α) ?_
  simp only [insertBefore, Operator.whisker, Operator.precomp, Operator.between,
    LinearMap.comp_apply]
  show Φ.perm _ (Φ.perm _ ((Φ.discOperator (.unit p)).app (α ++ []) (Φ.perm _ (Φ.perm _
    (Φ.perm _ x))))) = _
  erw [← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans]
  conv_rhs => rw [← Φ.perm_refl _ ((Φ.discOperator (.unit p)).app α x), ← Φ.perm_refl _ x]
  refine (Φ.discOperator (.unit p)).app_congr (IntervalPerm.ofEq (List.append_nil α)) ?_ ?_ x
  · exact append_nil_target α [(p, p)] _ _
  · exact append_nil_source α _ _ _

variable {a b : ℕ} {p : L} {U V : List (CornerTag L)}

/-- A disc with one slot at an edge inserts the unit at the other end. -/
theorem phaseMap_copair_disc_one {f : CornerAbsorber Φ}
    (hf : (∃ v, v ≠ [] ∧ f = (discValues Φ).disc v) ∨ ∃ l, f = (discValues Φ).free l)
    (h : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Perm
      (V ++ ([((Sum.inl b : ℕ ⊕ ℕ), (p, p))] ++ f.tags)))
    (hN : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Nodup) :
    phaseMap [copair Φ (Sum.inl b) (Sum.inl a) p p] [(discValues Φ).disc [(b, p)], f] U V =
      (dim * f.deg).negOnePow • phaseMap [Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.unit p) rfl
        [((Sum.inl a : ℕ ⊕ ℕ), (p, p))] rfl] [f] U V := by
  set c := copair Φ (Sum.inl b) (Sum.inl a) p p
  set fb := (discValues Φ).disc [(b, p)] with hfb
  have hfbdeg : fb.deg = dim := by simp [hfb, (discValues Φ).deg_disc]
  have hcomm : fb.Commutes f := discValues_commutes Φ (Or.inl ⟨_, by simp, rfl⟩) hf
  have hA : AbsorbsLike [fb, f] (fb.deg * f.deg) [f, fb] := absorbsLike_swap hcomm []
  have htags : fb.tags = [((Sum.inl b : ℕ ⊕ ℕ), (p, p))] := (discValues Φ).tags_disc _
  have h' : (U ++ emitted [c]).Perm (V ++ absorbed [fb, f]) := by
    show (U ++ ([] ++ c.tags)).Perm (V ++ (fb.tags ++ (f.tags ++ [])))
    rw [htags, List.nil_append, List.append_nil]
    exact h
  rw [phaseMap_congr (EmitsLike.refl [c]) hA h' hN, zero_add, hfbdeg]
  refine congrArg _ ?_
  have h₁ : (U ++ emitted ([c] ++ [])).Perm (V ++ absorbed ([f] ++ [fb])) :=
    h'.trans (hA.1.append_left V)
  have h₂ : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Perm (V ++ f.tags) := by
    exact (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv
  have hN₂ : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Nodup :=
    hN.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) U)
  refine (phaseMap_local (e := 0) (cs₂ := [Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.unit p) rfl
    [((Sum.inl a : ℕ ⊕ ℕ), (p, p))] rfl]) (fs₂ := []) h₁
      (show (U ++ ([] ++ c.tags)).Nodup by simpa [c, copair, Emitter.ofDisc] using hN)
    (show (U ++ ([] ++ [_])).Perm (V ++ (f.tags ++ [])) by simpa using h₂)
    (show (U ++ ([] ++ [_])).Nodup by simpa using hN₂) ?_).trans ?_
  · rw [Int.negOnePow_zero, one_smul]
    refine LinearMap.ext fun x => ?_
    have hN₃ : ((U ++ []) ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Nodup := by
      simpa using hN
    have h₃ : ((U ++ []) ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Perm
        ((V ++ (f.tags ++ [])) ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p))]) := by
      simp only [List.append_nil, List.append_assoc]
      exact h.trans (List.perm_append_comm.append_left V)
    simp only [hfb, discValues, wordAbsorber, dif_neg (List.cons_ne_nil _ _)]
    exact phaseMap_copairing_one (Φ := Φ) (lab := Prod.snd) (u := ((Sum.inl b : ℕ ⊕ ℕ), (p, p)))
      (v := ((Sum.inl a : ℕ ⊕ ℕ), (p, p))) rfl rfl _ h₃ hN₃ x
  · rw [Int.negOnePow_zero, one_smul]
    rfl

/-- A disc with one slot at a disc with three slots removes the slot. -/
theorem phaseMap_absorbUnit {q r : ℕ} {k : L}
    (h : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Perm
      (V ++ ([((Sum.inl b : ℕ ⊕ ℕ), (p, p))] ++ cornerTags [(a, p), (q, k), (r, p)])))
    (hN : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Nodup) :
    phaseMap [copair Φ (Sum.inl b) (Sum.inl a) p p]
        [(discValues Φ).disc [(b, p)], (discValues Φ).disc [(a, p), (q, k), (r, p)]] U V =
      (dim.negOnePow : ℤ) • phaseMap [] [(discValues Φ).disc [(q, k), (r, p)]] U V := by
  rw [phaseMap_copair_disc_one (Or.inl ⟨_, by simp, rfl⟩)
    (by rw [(discValues Φ).tags_disc]; exact h) hN, (discValues Φ).deg_disc]
  have e : (dim * (((([(a, p), (q, k), (r, p)] : List (ℕ × L)).length - 3
    : ℕ) : ℤ) + dim)).negOnePow
      = dim.negOnePow := by
    simp
  rw [e, Units.smul_def]
  refine congrArg _ ?_
  simp only [discValues, wordAbsorber, dif_neg (List.cons_ne_nil _ _)]
  have h' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Perm
      (V ++ ([((Sum.inl a : ℕ ⊕ ℕ), (p, p))] ++ cornerTags [(q, k), (r, p)])) :=
    (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv
  have hN' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Nodup :=
    hN.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) U)
  refine Eq.trans (LinearMap.ext fun x => phaseMap_insertBefore (Φ := Φ) (lab := Prod.snd)
    (g := .unit p) rfl ((Φ.discFunctional [p, p, k] (List.cons_ne_nil _ _)).castDeg rfl) rfl
    (show (cornerTags [(q, k), (r, p)]).map Prod.snd = [(p, k), (k, p)] from rfl) h' hN' x) ?_
  refine phaseMap_ofOperator_congr (fun α x => ?_) _ _ _ _
  exact insertUnit_discFunctional_three Φ p k α x

/-- Two discs with one slot joined by an edge are the disc without slots. -/
theorem phaseMap_absorbUnitPair
    (h : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Perm
      (V ++ ([((Sum.inl b : ℕ ⊕ ℕ), (p, p))] ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))])))
    (hN : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Nodup) :
    phaseMap [copair Φ (Sum.inl b) (Sum.inl a) p p]
        [(discValues Φ).disc [(b, p)], (discValues Φ).disc [(a, p)]] U V =
      (dim.negOnePow : ℤ) • phaseMap [] [(discValues Φ).free p] U V := by
  rw [phaseMap_copair_disc_one (Or.inl ⟨_, by simp, rfl⟩)
    (by rw [(discValues Φ).tags_disc]; exact h) hN, (discValues Φ).deg_disc]
  have e : (dim * (((([(a, p)] : List (ℕ × L)).length - 3 : ℕ) : ℤ) + dim)).negOnePow =
      dim.negOnePow := by
    simp
  rw [e, Units.smul_def]
  refine congrArg _ ?_
  simp only [discValues, wordAbsorber, dif_neg (List.cons_ne_nil _ _)]
  have h' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Perm
      (V ++ ([((Sum.inl a : ℕ ⊕ ℕ), (p, p))] ++ [])) :=
    (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv
  have hN' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Nodup :=
    hN.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) U)
  refine Eq.trans (LinearMap.ext fun x => phaseMap_insertBefore (Φ := Φ) (lab := Prod.snd)
    (g := .unit p) rfl ((Φ.discFunctional [p] (List.cons_ne_nil _ _)).castDeg rfl) rfl
    (show ([] : List (CornerTag L)).map Prod.snd = [] from rfl) h' hN' x) ?_
  refine phaseMap_ofOperator_congr (fun α x => ?_) _ _ _ _
  exact insertBefore_nil_comp p _ α x

/-- The unit in the first slot of a disc with more than three slots gives zero. -/
theorem phaseMap_unit_higher {c : L} {N : List L} (hW : N ≠ [])
    (hN' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Nodup) (M : List L) (hM₀ : M ≠ [])
    (hM : M = p :: p :: c :: N) {n : ℤ} (e : ((M.length - 3 : ℕ) : ℤ) + dim = n)
    (T₁ T : List (CornerTag L)) (hT₁ : T₁.map Prod.snd = closedArcs M)
    (hT' : T₁ = [((Sum.inl a : ℕ ⊕ ℕ), (p, p))] ++ T)
    (h' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Perm (V ++ T₁)) :
    phaseMap [Emitter.ofDisc (Φ := Φ) (lab := Prod.snd) (.unit p) rfl
        [((Sum.inl a : ℕ ⊕ ℕ), (p, p))] rfl]
      [Absorber.ofOperator ((Φ.discFunctional M hM₀).castDeg e) T₁ hT₁] U V = 0 := by
  subst hM hT'
  have hT : T.map Prod.snd = closedArcs (p :: c :: N) :=
    (List.cons.inj (hT₁.trans (closedArcs_cons p p (c :: N)))).2
  let f : Φ.Operator ([(p, p)] ++ closedArcs (p :: c :: N)) [] n :=
    ((Φ.discFunctional (p :: p :: c :: N) hM₀).precomp
      (IntervalPerm.ofEq (closedArcs_cons p p (c :: N)).symm)).castDeg e
  have hf : Absorber.ofOperator ((Φ.discFunctional _ hM₀).castDeg e)
      ([((Sum.inl a : ℕ ⊕ ℕ), (p, p))] ++ T) hT₁ =
    Absorber.ofOperator f ([((Sum.inl a : ℕ ⊕ ℕ), (p, p))] ++ T)
      (by rw [List.map_append, hT]; rfl) := by
    simp only [Absorber.ofOperator, f, Operator.castDeg, Operator.precomp]
    congr 1
    funext S
    refine LinearMap.ext fun z => ?_
    refine congrArg (fun y => Φ.perm (IntervalPerm.ofEq _)
      ((Φ.discFunctional _ hM₀).app (S.map Prod.snd) y)) ?_
    show _ = Φ.perm _ (Φ.perm _ z)
    exact (congrArg (fun σ => Φ.perm σ z) (ofEq_trans_refl_append_ofEq _ _ _ _)).symm.trans
      (Φ.perm_trans _ _ z)
  rw [hf]
  refine LinearMap.ext fun z => ?_
  refine (phaseMap_insertBefore (Φ := Φ) (lab := Prod.snd) (g := .unit p) rfl f rfl hT h' hN'
    z).trans ?_
  rw [phaseMap_ofOperator_congr (f' := zeroOperator Φ _ [] n) (fun α x => ?_)]
  · show ((Absorber.ofOperator (zeroOperator Φ _ [] n) T hT).app _) _ = 0
    simp [Absorber.ofOperator, zeroOperator]
    rfl
  · exact insertUnit_discFunctional_higher Φ p c _ hW α x

/-- A disc with one slot at a disc with more than three slots gives zero. -/
theorem phaseMap_unitAtDisc {w : List (ℕ × L)} (hw : 3 ≤ w.length)
    (hp : (w.getLast (List.ne_nil_of_length_pos (by omega))).2 = p)
    (h : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Perm
      (V ++ ([((Sum.inl b : ℕ ⊕ ℕ), (p, p))] ++ cornerTags ((a, p) :: w))))
    (hN : (U ++ [((Sum.inl b : ℕ ⊕ ℕ), (p, p)), (Sum.inl a, (p, p))]).Nodup) :
    phaseMap [copair Φ (Sum.inl b) (Sum.inl a) p p]
        [(discValues Φ).disc [(b, p)], (discValues Φ).disc ((a, p) :: w)] U V = 0 := by
  obtain ⟨w', x, rfl⟩ := (List.eq_nil_or_concat w).resolve_left
    (List.ne_nil_of_length_pos (by omega))
  simp only [List.concat_eq_append, List.getLast_concat] at hp h hw ⊢
  simp only [List.length_append, List.length_singleton] at hw
  rw [phaseMap_copair_disc_one (Or.inl ⟨_, by simp, rfl⟩)
    (by rw [(discValues Φ).tags_disc]; exact h) hN]
  simp only [discValues, wordAbsorber, dif_neg (List.cons_ne_nil _ _)]
  obtain ⟨y, W, rfl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < w'.length by omega))
  have hM : branePath ((a, p) :: ((y :: W) ++ [x])) = p :: p :: y.2 :: W.map Prod.snd := by
    rw [← List.cons_append, branePath_concat, hp]
    rfl
  have hW : W.map Prod.snd ≠ [] := by
    rw [ne_eq, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
    simp at hw
    omega
  refine (congrArg _ ?_).trans (smul_zero _)
  have hv : cornerTags ((a, p) :: ((y :: W) ++ [x])) =
      [((Sum.inl a : ℕ ⊕ ℕ), (p, p))] ++ (cornerTags ((a, p) :: ((y :: W) ++ [x]))).tail := by
    simp [cornerTags, List.rotate_eq_drop_append_take, hp]
  have h' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Perm
      (V ++ cornerTags ((a, p) :: ((y :: W) ++ [x]))) :=
    (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv
  have hN' : (U ++ [((Sum.inl a : ℕ ⊕ ℕ), (p, p))]).Nodup :=
    hN.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) U)
  exact phaseMap_unit_higher hW hN' _ _ hM _ _ _ _ hv h'

end ChainFactorization
