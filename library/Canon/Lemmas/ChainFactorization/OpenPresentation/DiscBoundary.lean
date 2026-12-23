/-
The differential of the value of a disc is the sum over its degenerations.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.DiscDifferential
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscEquations
import Canon.Lemmas.ChainFactorization.OpenPresentation.SplitPhases

/-!
# The differential of the value of a disc

When a block of a disc leaves for a new disc at a node, the two discs and the copairing at the node
are, up to sign, the functional of the smaller disc after the operation on the block.  These are
the summands in the differential of the functional of the disc, with the signs of the degeneration
of cells: the block that holds the last slot is the complement of a block that does not.

## Main results

* `d_disc`: the differential of the value of a disc.
* `d_free`: the value of a disc without slots is a chain map up to sign.
-/

universe w u v t

namespace ChainFactorization

open IntervalFunctor UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter
  UnitalExtendedCalabiYau.Absorber

namespace UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

/-- The tags of a disc with the block `B` behind. -/
theorem perm_block_last (S A B C : List ι) (z : ι) :
    (S ++ (((A ++ B) ++ C) ++ [z])).Perm ((((S ++ [z]) ++ A) ++ C) ++ B) := by
  classical
  exact List.perm_iff_count.2 fun t => by simp only [List.count_append]; omega

/-- The tags of the outer disc with the slot `m` at the place of the block. -/
theorem perm_slot_back (S A C : List ι) (z m : ι) :
    ((((S ++ [z]) ++ A) ++ C) ++ [m]).Perm (S ++ (((A ++ [m]) ++ C) ++ [z])) := by
  classical
  exact List.perm_iff_count.2 fun t => by simp only [List.count_append]; omega

/-- The base before and after the block. -/
theorem perm_slot_middle (S A C : List ι) (z m : ι) :
    ((((S ++ [z]) ++ A) ++ C) ++ [m]).Perm ((S ++ [z]) ++ ((A ++ [m]) ++ C)) := by
  classical
  exact List.perm_iff_count.2 fun t => by simp only [List.count_append]; omega

/-- The tags of a disc and of a copairing as those of the two discs at the node, the second
rotated. -/
theorem perm_flip (S P R : List ι) (z a b : ι) :
    ((S ++ ((P ++ R) ++ [z])) ++ ([] ++ [a, b])).Perm
      (S ++ (((b :: R) ++ [z]) ++ ((P ++ [a]) ++ []))) := by
  classical
  exact List.perm_iff_count.2 fun t => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- One emitter and two absorbers. -/
theorem phaseMap_pair (c : Emitter Φ lab) (f g : Absorber Φ lab) {S T : List ι}
    (h : (S ++ c.tags).Perm ((T ++ f.tags) ++ g.tags)) (hN : (S ++ c.tags).Nodup)
    (x : Φ.obj (S.map lab)) :
    phaseMap [c] [f, g] S T x = f.app T (g.app (T ++ f.tags)
      (Φ.relabel lab (S ++ c.tags) ((T ++ f.tags) ++ g.tags) (c.app S x))) := by
  rw [phaseMap_apply, emit_single _ hN, absorb_cons_apply, absorb_cons_apply]
  show f.app T (g.app (T ++ f.tags) (Φ.relabel lab (((T ++ f.tags) ++ g.tags) ++ []) _
    (Φ.relabel lab ((T ++ f.tags) ++ (g.tags ++ [])) (((T ++ f.tags) ++ g.tags) ++ [])
      (Φ.relabel lab (T ++ (f.tags ++ (g.tags ++ []))) ((T ++ f.tags) ++ (g.tags ++ []))
        (Φ.relabel lab (S ++ c.tags) (T ++ (f.tags ++ (g.tags ++ []))) _))))) = _
  rw [Φ.relabel_trans (by simp), Φ.relabel_trans (by simp),
    Φ.relabel_trans (by simpa using h)]

/-- A copairing and a closed disc next to another absorption are that absorption after the
operation of the disc. -/
theorem phaseMap_copairing_discFunctional {M : List Λ} (hM : 3 ≤ M.length) (hne : M ≠ []) {n : ℤ}
    (e : (((M.length - 3 : ℕ) : ℤ) + dim) = n) (f : Absorber Φ lab) {I : List ι} {o u v : ι}
    (hI : I.map lab = arcs M) (hu : lab u = (M.getLast hne, M.head hne))
    (hv : lab v = (M.head hne, M.getLast hne)) (ho : lab o = (M.head hne, M.getLast hne))
    {U V S : List ι} (hU : U.Perm (S ++ I)) (hV : (S ++ [v]).Perm (V ++ f.tags))
    (hN : (((S ++ I) ++ [u, v]) ++ [o]).Nodup) (x : Φ.obj (U.map lab)) :
    phaseMap [Emitter.ofDisc (Φ := Φ) (.copairing (M.getLast hne) (M.head hne)) rfl [u, v]
        (by simp [Disc.target, hu, hv])]
      [f, Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (I ++ [u])
        (by rw [List.map_append, hI, List.map_singleton, hu, closedArcs_of_ne_nil hne])] U V x =
      ((M.length : ℤ) + 1).negOnePow •
        f.app V (Φ.relabel lab (S ++ [v]) (V ++ f.tags)
          (Φ.slotAct lab (.mult M hM) hI (show [v].map lab = _ by simp [Disc.target, span, hv]) S
            (Φ.relabel lab U (S ++ I) x))) := by
  classical
  set g := Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (I ++ [u])
    (by rw [List.map_append, hI, List.map_singleton, hu, closedArcs_of_ne_nil hne]) with hg
  set c := Emitter.ofDisc (Φ := Φ) (lab := lab) (.copairing (M.getLast hne) (M.head hne)) rfl [u, v]
    (by simp [Disc.target, hu, hv]) with hc
  have p₁ : (U ++ [u, v]).Perm ((S ++ I) ++ [u, v]) := hU.append_right _
  have hN₁ : ((S ++ I) ++ [u, v]).Nodup := hN.of_append_left
  have p₂ : ((S ++ I) ++ [u, v]).Perm ((S ++ [v]) ++ (I ++ [u])) :=
    List.perm_iff_count.2 fun t => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hx : x = Φ.relabel lab (S ++ I) U (Φ.relabel lab U (S ++ I) x) := by
    rw [Φ.relabel_trans hU, Φ.relabel_refl (p₁.nodup_iff.2 hN₁).of_append_left]
  rw [phaseMap_pair c f g (show (U ++ [u, v]).Perm ((V ++ f.tags) ++ (I ++ [u])) from
    (p₁.trans p₂).trans (hV.append_right _)) (p₁.nodup_iff.2 hN₁)]
  conv_lhs => rw [hx]
  generalize Φ.relabel lab U (S ++ I) x = y
  rw [c.app_relabel hU.symm (show ((S ++ I) ++ [u, v]).Nodup from hN₁)]
  erw [Φ.relabel_trans p₁.symm, ← Φ.relabel_trans (T := (S ++ [v]) ++ (I ++ [u])) p₂]
  erw [g.app_relabel hV (p₂.nodup_iff.1 hN₁)]
  erw [discFunctional_copairing hM hne e hI hu hv ho hN]
  simp only [LinearMap.map_smul_of_tower]

/-- The functional of a disc with at most two slots is a chain map up to the sign of its
degree. -/
theorem d_discFunctional_small : ∀ (M : List Λ) (hne : M ≠ []), M.length ≤ 2 →
    ∀ (α : List (Λ × Λ)) (x : Φ.obj (α ++ closedArcs M)),
      Φ.d _ ((Φ.discFunctional M hne).app α x) =
        dim.negOnePow • (Φ.discFunctional M hne).app α (Φ.d _ x)
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => fun α x => by
    show Φ.d (α ++ (Disc.pairing a a).target) (discSign dim 1 • Φ.act (.pairing a a) α
        (Φ.perm _ (Φ.perm _ (Φ.act (.unit a) _ (Φ.perm _ (Φ.perm _ x)))))) =
      dim.negOnePow • discSign dim 1 • Φ.act (.pairing a a) α
        (Φ.perm _ (Φ.perm _ (Φ.act (.unit a) _ (Φ.perm _ (Φ.perm _ (Φ.d _ x))))))
    rw [LinearMap.map_smul_of_tower, Φ.d_act]
    erw [Φ.d_perm, Φ.d_perm, Φ.d_act, Φ.d_perm, Φ.d_perm]
    simp [IntervalFunctor.discBoundary, Disc.deg, smul_smul, mul_comm]
  | [a, b], _, _ => fun α x => by
    show Φ.d (α ++ (Disc.pairing a b).target) (Φ.act (.pairing a b) α x) =
      dim.negOnePow • Φ.act (.pairing a b) α (Φ.d _ x)
    erw [Φ.d_act]
    simp [IntervalFunctor.discBoundary, Disc.deg]
    rfl
  | _ :: _ :: _ :: _, _, h => absurd h (by simp)

end UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim}

/-- The brane after a run of corners that starts after the brane `q`. -/
def braneAfter : L → List (ℕ × L) → L
  | q, [] => q
  | _, p :: v => braneAfter p.2 v

/-- The tags of a run of corners that starts after the brane `q`. -/
def cornerChain : L → List (ℕ × L) → List (CornerTag L)
  | _, [] => []
  | q, p :: v => ((Sum.inl p.1, (q, p.2)) : CornerTag L) :: cornerChain p.2 v

/-- A run breaks at every corner. -/
theorem cornerChain_append (q : L) (v w : List (ℕ × L)) :
    cornerChain q (v ++ w) = cornerChain q v ++ cornerChain (braneAfter q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons p v ih => simp [cornerChain, braneAfter, ih]

/-- The brane after two runs. -/
theorem braneAfter_append (q : L) (v w : List (ℕ × L)) :
    braneAfter q (v ++ w) = braneAfter (braneAfter q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons p v ih => exact ih p.2

/-- A run that is not empty ends at the brane of its last corner. -/
theorem braneAfter_eq_getLast (q : L) {v : List (ℕ × L)} (hv : v ≠ []) :
    braneAfter q v = (v.getLast hv).2 := by
  induction v generalizing q with
  | nil => exact absurd rfl hv
  | cons p v ih =>
    rcases v with _ | ⟨p', v⟩
    · rfl
    · rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact ih p.2 _

/-- The last brane of the path along a run. -/
theorem getLast_cons_map (q : L) (v : List (ℕ × L)) :
    (q :: v.map Prod.snd).getLast (List.cons_ne_nil _ _) = braneAfter q v := by
  induction v generalizing q with
  | nil => rfl
  | cons p v ih =>
    simp only [List.map_cons, braneAfter]
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact ih p.2

/-- The intervals along a run. -/
theorem map_snd_cornerChain (q : L) (v : List (ℕ × L)) :
    (cornerChain q v).map Prod.snd = arcs (q :: v.map Prod.snd) := by
  induction v generalizing q with
  | nil => rfl
  | cons p v ih =>
    rw [cornerChain, List.map_cons, ih, List.map_cons, arcs_cons_cons]

/-- The corners of a word as a run from the brane of its last one. -/
theorem cornerTags_concat (v : List (ℕ × L)) (z : ℕ × L) :
    cornerTags (v ++ [z]) =
      cornerChain z.2 v ++ [((Sum.inl z.1, (braneAfter z.2 v, z.2)) : CornerTag L)] := by
  have h : ∀ (q : L) (w : List (ℕ × L)),
      List.zipWith (fun p y => ((Sum.inl y.1, (p, y.2)) : CornerTag L)) (q :: w.map Prod.snd) w =
        cornerChain q w := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons y w ih => rw [List.map_cons, List.zipWith_cons_cons, ih, cornerChain]
  rw [cornerTags_eq_chain (v := v ++ [z]) (by simp), List.getLast_append_singleton, h,
    cornerChain_append]
  rfl

/-- The path along a run from one of its corners on. -/
theorem drop_cons_map : ∀ (q : L) (v : List (ℕ × L)) (r : ℕ), r ≤ v.length →
    (q :: v.map Prod.snd).drop r = braneAfter q (v.take r) :: (v.drop r).map Prod.snd
  | _, _, 0, _ => rfl
  | _, [], r + 1, h => absurd h (by simp)
  | q, p :: v, r + 1, h => drop_cons_map p.2 v r (by simpa using h)

/-- The value of a disc as an absorption by the functional of its path of branes. -/
theorem disc_concat_eq (v : List (ℕ × L)) (z : ℕ × L) {M : List L}
    (hM : M = z.2 :: v.map Prod.snd) (hne : M ≠ []) {n : ℤ}
    (e : (((M.length - 3 : ℕ) : ℤ) + dim) = n) {T : List (CornerTag L)}
    (hT : T = cornerTags (v ++ [z])) (hT' : T.map Prod.snd = closedArcs M) :
    (discValues Φ).disc (v ++ [z]) =
      Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) T hT' := by
  have gen : ∀ (M' : List L) (_ : M' = M) (hne' : M' ≠ []) (n' : ℤ) (_ : n' = n)
      (e' : (((M'.length - 3 : ℕ) : ℤ) + dim) = n') (T' : List (CornerTag L)) (_ : T' = T)
      (h' : T'.map Prod.snd = closedArcs M'),
      Absorber.ofOperator ((Φ.discFunctional M' hne').castDeg e') T' h' =
        Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) T hT' := by
    rintro _ rfl _ _ rfl _ _ rfl _
    rfl
  simp only [discValues, wordAbsorber, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
    ↓reduceDIte]
  refine gen _ ((branePath_concat v z).trans hM.symm) _ _ ?_ _ _ hT.symm _
  rw [← e, hM]
  simp

/-- A block leaving a disc: the copairing at the new node and the two discs are a summand in the
differential of the functional of the disc. -/
theorem phaseMap_split {a b : ℕ} (hab : a ≠ b) {P B R : List (ℕ × L)} {z : ℕ × L}
    {M : List L}
    (hM : M = z.2 :: (P ++ B ++ R).map Prod.snd) (hne : M ≠ [])
    {r s : ℕ} (hr : P.length = r) (hs : B.length = s) (h : r + s < M.length) (hs₂ : 2 ≤ s)
    (hL : 2 ≤ M.length) (h' : s + 2 ≤ M.length)
    {I : List (CornerTag L)} (hI : I = cornerChain z.2 (P ++ B ++ R))
    {zt o : CornerTag L} (hz : zt = (Sum.inl z.1, (M.getLast hne, z.2)))
    (ho : o.2 = span M hne)
    {S : List (CornerTag L)} (hN : (S ++ (I ++ [zt])).Nodup)
    (hfree : ∀ t ∈ S ++ (I ++ [zt]), t.1 ≠ Sum.inl a ∧ t.1 ≠ Sum.inl b ∧ t.1 ≠ o.1)
    (hoa : o.1 ≠ Sum.inl a) (hob : o.1 ≠ Sum.inl b)
    (x : Φ.obj ((S ++ (I ++ [zt])).map Prod.snd)) :
    phaseMap
        [copair Φ (Sum.inl b) (Sum.inl a) (braneAfter (braneAfter z.2 P) B) (braneAfter z.2 P)]
        [(discValues Φ).disc ((P ++ (a, braneAfter (braneAfter z.2 P) B) :: R) ++ [z]),
          (discValues Φ).disc (B ++ [(b, braneAfter z.2 P)])] (S ++ (I ++ [zt])) S x =
      ((s : ℤ) + (dim + 1) * ((M.length : ℤ) - s + 2)).negOnePow •
        (Absorber.ofDisc (Φ := Φ) (lab := Prod.snd) (.pairing (M.head hne) (M.getLast hne)) rfl
            [o, zt] (by subst hz; subst hM; simp [Disc.source, ho, span])).app S
          (Φ.relabel Prod.snd ((S ++ [zt]) ++ [o]) (S ++ [o, zt])
            (Φ.perm (IntervalPerm.ofEq
                (show (S ++ [zt]).map Prod.snd ++ [span M hne] =
                    ((S ++ [zt]) ++ [o]).map Prod.snd by simp [ho]))
              (Φ.toIntervalFunctor.relationTerm Φ.act M hL r s h hs₂ h'
                ((S ++ [zt]).map Prod.snd)
                (Φ.perm (IntervalPerm.ofEq
                    (show ((S ++ [zt]) ++ I).map Prod.snd = (S ++ [zt]).map Prod.snd ++ arcs M by
                      subst hI; subst hM; simp [map_snd_cornerChain]))
                  (Φ.relabel Prod.snd (S ++ (I ++ [zt])) ((S ++ [zt]) ++ I) x))))) := by
  classical
  subst hr hs
  set pP := braneAfter z.2 P with hpP
  set pB := braneAfter pP B with hpB
  have hIeq : I = (cornerChain z.2 P ++ cornerChain pP B) ++ cornerChain pB R := by
    rw [hI, cornerChain_append, cornerChain_append, braneAfter_append]
  set A := cornerChain z.2 P
  set Bt := cornerChain pP B
  set C := cornerChain pB R
  subst hIeq
  have htake : M.take (P.length + 1) = z.2 :: P.map Prod.snd := by
    rw [hM, List.take_succ_cons, ← List.map_take]
    simp
  have hdrop : M.drop (P.length + B.length) = pB :: R.map Prod.snd := by
    rw [hM, drop_cons_map _ _ _ (by simp), ← List.length_append, List.take_left, List.drop_left,
      braneAfter_append]
  have hblock : block M P.length B.length = pP :: B.map Prod.snd := by
    rw [block, hM, drop_cons_map _ _ _ (by simp), List.take_succ_cons, ← List.map_take]
    simp [hpP]
  have houter : outer M P.length B.length =
      z.2 :: (P ++ (a, pB) :: R).map Prod.snd := by
    rw [outer, htake, hdrop]
    simp
  have hout := length_outer M P.length B.length h h'
  have hblk := length_block M P.length B.length h hs₂
  have hsp := span_outer M P.length B.length h (List.ne_nil_of_length_pos (by omega)) hne
  simp only [span, List.cons.injEq, Prod.mk.injEq, and_true] at hsp
  have bhead : ∀ hn, (block M P.length B.length).head hn = pP := by
    rw [hblock]; exact fun _ => rfl
  have blast : ∀ hn, (block M P.length B.length).getLast hn = pB := by
    rw [hblock]; exact fun _ => getLast_cons_map pP B
  set m : CornerTag L := (Sum.inl a, (pP, pB)) with hm
  set u : CornerTag L := (Sum.inl b, (pB, pP)) with hu
  set o' : CornerTag L := (o.1, (pP, pB)) with ho'
  have hAt : A.map Prod.snd = arcs (M.take (P.length + 1)) := by
    rw [htake]; exact map_snd_cornerChain _ _
  have hBt : Bt.map Prod.snd = arcs (block M P.length B.length) := by
    rw [hblock]; exact map_snd_cornerChain _ _
  have hCt : C.map Prod.snd = arcs (M.drop (P.length + B.length)) := by
    rw [hdrop]; exact map_snd_cornerChain _ _
  have hzt : zt.2 = (M.getLast hne, M.head hne) := by subst hz; subst hM; rfl
  have hne₁ : block M P.length B.length ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne₂ : outer M P.length B.length ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [disc_concat_eq (Φ := Φ) (P ++ (a, pB) :: R) z houter hne₂ rfl
      (T := ((A ++ [m]) ++ C) ++ [zt])
      (by
        have hlast : M.getLast hne = braneAfter pB R := by
          subst hM
          exact (getLast_cons_map _ _).trans (by rw [braneAfter_append, braneAfter_append])
        rw [cornerTags_concat, cornerChain_append, hz, braneAfter_append, hlast]
        simp [cornerChain, braneAfter, A, C, m, hpP])
      (by
        rw [List.map_append, List.map_singleton, hzt, closedArcs_of_ne_nil hne₂, hsp.1, hsp.2,
          ← arcs_outer M P.length B.length h]
        simp [hAt, hCt, span, bhead, blast, m]),
    disc_concat_eq (Φ := Φ) B (b, pP) hblock hne₁ rfl (T := Bt ++ [u])
      (cornerTags_concat B (b, pP)).symm
      (by rw [List.map_append, hBt, closedArcs_of_ne_nil hne₁, bhead, blast]; rfl)]
  have key : (((((S ++ [zt]) ++ A) ++ C) ++ Bt) ++ [u, m]).Nodup ∧
      ((((((S ++ [zt]) ++ A) ++ C) ++ Bt) ++ [u, m]) ++ [o']).Nodup := by
    have hp := perm_block_last S A Bt C zt
    have hn := hp.nodup_iff.1 hN
    have hmem : ∀ t ∈ (((S ++ [zt]) ++ A) ++ C) ++ Bt,
        t.1 ≠ Sum.inl a ∧ t.1 ≠ Sum.inl b ∧ t.1 ≠ o.1 := fun t ht => hfree t (hp.mem_iff.2 ht)
    have h₁ : (((((S ++ [zt]) ++ A) ++ C) ++ Bt) ++ [u, m]).Nodup := by
      refine List.nodup_append.2 ⟨hn, ?_, fun t ht t' ht' => ?_⟩
      · simpa [u, m] using fun hba : b = a => absurd hba.symm hab
      · rintro rfl
        have := hmem t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl <;> simp [u, m] at this
    refine ⟨h₁, List.nodup_append.2 ⟨h₁, List.nodup_singleton _, fun t ht t' ht' => ?_⟩⟩
    rintro rfl
    obtain rfl := List.mem_singleton.1 ht'
    rcases List.mem_append.1 ht with h₂ | h₂
    · exact (hmem _ h₂).2.2 rfl
    · simp [u, m, o', hob, hoa] at h₂
  have hcop : copair Φ (Sum.inl b) (Sum.inl a) pB pP =
      Emitter.ofDisc (.copairing ((block M P.length B.length).getLast hne₁)
        ((block M P.length B.length).head hne₁)) rfl [u, m]
        (by simp [Disc.target, bhead, blast, u, m]) := by
    unfold copair
    (congr 1; simp [bhead, blast])
  rw [hcop, phaseMap_copairing_discFunctional (M := block M P.length B.length) hblk hne₁ rfl _
      (o := o') hBt (by simp [u, bhead, blast]) (by simp [m, bhead, blast])
      (by simp [o', bhead, blast]) (S := ((S ++ [zt]) ++ A) ++ C)
      (perm_block_last S A Bt C zt) (perm_slot_back S A C zt m) key.2]
  have hN₁ : ((((((S ++ [zt]) ++ A) ++ Bt) ++ C)) ++ [m]).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 (key.1.sublist
      ((List.Sublist.refl _).append (List.sublist_cons_self u [m])))
    simp only [List.append_assoc]
    exact ((List.perm_append_comm_assoc C Bt [m]).append_left _).append_left _ |>.append_left _
  have hN₂ : ((S ++ [zt]) ++ ((A ++ [m]) ++ C) ++ [o]).Nodup := by
    have hsub : (((((S ++ [zt]) ++ A) ++ C)) ++ [m]).Nodup :=
      key.1.sublist ((List.sublist_append_left _ Bt).append (List.sublist_cons_self u [m]))
    have hp := perm_slot_middle S A C zt m
    refine List.nodup_append.2 ⟨hp.nodup_iff.1 hsub, List.nodup_singleton _,
      fun t ht t' ht' => ?_⟩
    rintro rfl
    obtain rfl := List.mem_singleton.1 ht'
    rcases List.mem_append.1 (hp.mem_iff.2 ht) with h₂ | h₂
    · refine (hfree _ ?_).2.2 rfl
      simp only [List.mem_append] at h₂ ⊢
      tauto
    · exact hoa (congrArg Prod.fst (List.mem_singleton.1 h₂))
  have hrel := pairing_relationTerm (Φ := Φ) (lab := (Prod.snd : CornerTag L → L × L))
    (by omega) hne h hs₂ h'
    (o := o) (z := zt) (m := m) rfl hAt hBt hCt (by simp [m, span, bhead, blast]) ho hzt hN₁ hN₂ x
  erw [← hrel]
  rw [smul_smul]
  congr 1
  rw [hblock, houter, discSign, ← Int.negOnePow_add, Int.negOnePow_eq_iff, hM]
  simp only [List.length_cons, List.length_map, List.length_append]
  push_cast
  ring_nf
  exact Int.even_iff.2 (by omega)

/-- The two discs at a node in the other order, the second rotated. -/
theorem phaseMap_split_flip (a b : ℕ) {P B : List (ℕ × L)} (pP pB : L) {U V : List (CornerTag L)}
    (h : (U ++ emitted [copair Φ (Sum.inl a) (Sum.inl b) pP pB]).Perm
      (V ++ absorbed [(discValues Φ).disc ((b, pP) :: B), (discValues Φ).disc (P ++ [(a, pB)])]))
    (hN : (U ++ emitted [copair Φ (Sum.inl a) (Sum.inl b) pP pB]).Nodup) :
    phaseMap [copair Φ (Sum.inl b) (Sum.inl a) pB pP]
        [(discValues Φ).disc (P ++ [(a, pB)]), (discValues Φ).disc (B ++ [(b, pP)])] U V =
      (dim + (((B.length + 1 - 3 : ℕ) : ℤ) +
          (((B.length + 1 - 3 : ℕ) : ℤ) + dim) * (((P.length + 1 - 3 : ℕ) : ℤ) + dim))).negOnePow •
        phaseMap [copair Φ (Sum.inl a) (Sum.inl b) pP pB]
          [(discValues Φ).disc ((b, pP) :: B), (discValues Φ).disc (P ++ [(a, pB)])] U V := by
  have hc : EmitsLike [copair Φ (Sum.inl a) (Sum.inl b) pP pB] dim
      [copair Φ (Sum.inl b) (Sum.inl a) pB pP] :=
    emitsLike_copairing (lab := (Prod.snd : CornerTag L → L × L)) (u := (Sum.inl a, (pP, pB)))
      (v := (Sum.inl b, (pB, pP))) (a := pP) (b := pB) rfl rfl
  have hf := ((CellList.absorbsLike_rotate (Φ := Φ) (b, pP) B).append
      [(discValues Φ).disc (P ++ [(a, pB)])]).trans
    (absorbsLike_swap (discValues_commutes Φ (f := (discValues Φ).disc (B ++ [(b, pP)]))
      (f' := (discValues Φ).disc (P ++ [(a, pB)])) (Or.inl ⟨_, by simp, rfl⟩)
      (Or.inl ⟨_, by simp, rfl⟩)) [])
  have key := phaseMap_congr hc hf h hN
  rw [(discValues Φ).deg_disc, (discValues Φ).deg_disc] at key
  simp only [List.length_append, List.length_singleton, List.singleton_append] at key
  rw [key, smul_smul, Int.units_mul_self, one_smul]

/-- The sum over the cuts of a word by their two positions. -/
theorem sum_map_cuts_ite {E A : Type*} [AddCommMonoid A] (v : List E)
    (G : List E × List E × List E → A) :
    ((cuts v).map G).sum = ∑ i ∈ Finset.range (v.length + 1), ∑ j ∈ Finset.range (v.length + 1),
      if i + j ≤ v.length then G (v.take i, (v.drop i).take j, v.drop (i + j)) else 0 := by
  have hr : ∀ (m : ℕ) (f : ℕ → A), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [cuts, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, hr]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Function.comp_apply, List.map_map, hr]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun j _ => rfl
  ext j
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- The blocks without the last slot and the cuts correspond: a block at the start is the cut at
its end. -/
theorem sum_blocks_eq_sum_cuts {A : Type*} [AddCommMonoid A] {n m : ℕ} (hm : m = n)
    {F G : ℕ → ℕ → A}
    (hpos : ∀ r s, 1 ≤ r → r + s < n → 2 ≤ s → s + 2 ≤ n → G r s = F r s)
    (hzero : ∀ s, s < n → 2 ≤ s → s + 2 ≤ n → G 0 s = F s (n - s))
    (hG : ∀ r s, ¬(r + s < n ∧ 2 ≤ s ∧ s + 2 ≤ n) → G r s = 0)
    (hF : ∀ i j, ¬(1 ≤ i ∧ 2 ≤ j ∧ i + j ≤ n ∧ j + 2 ≤ n) → F i j = 0) :
    ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n, G r s =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), F i j := by
  subst m
  classical
  rw [← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => q.1 + q.2 < n ∧ 2 ≤ q.2 ∧ q.2 + 2 ≤ n)
      (f := fun q => G q.1 q.2) fun q _ h => not_not.1 fun hn => h (hG _ _ hn),
    ← Finset.sum_filter_of_ne
      (p := fun q : ℕ × ℕ => 1 ≤ q.1 ∧ 2 ≤ q.2 ∧ q.1 + q.2 ≤ n ∧ q.2 + 2 ≤ n)
      (f := fun q => F q.1 q.2) fun q _ h => not_not.1 fun hn => h (hF _ _ hn)]
  refine Finset.sum_nbij' (fun q => if q.1 = 0 then (q.2, n - q.2) else q)
    (fun q => if q.1 + q.2 = n then (0, q.1) else q) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨r, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
  · split_ifs <;> simp only at * <;> omega
  · split_ifs <;> simp only at * <;> omega
  · split_ifs <;> simp only [Prod.mk.injEq, and_true] at * <;> omega
  · split_ifs <;> simp only [Prod.mk.injEq, true_and, not_true] at * <;> omega
  · split_ifs with hr
    · subst hr
      exact hzero s (by omega) (by omega) (by omega)
    · exact hpos r s (by omega) h.2.1 h.2.2.1 h.2.2.2

/-- Some slot is not among finitely many named ones, nor `0` or `1`. -/
theorem exists_fresh_slot (T : List (CornerTag L)) :
    ∃ k : ℕ, k ≠ 0 ∧ k ≠ 1 ∧ ∀ t ∈ T, t.1 ≠ Sum.inl k := by
  refine ⟨(T.map fun t => t.1.elim id fun _ => 0).sum + 2, by omega, by omega, fun t ht he => ?_⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : CornerTag L =>
    t.1.elim id fun _ => 0) ht)
  rw [he] at this
  simp only [Sum.elim_inl, id] at this
  omega

/-- The differential of the value of a disc: the sum over its degenerations. -/
theorem d_disc {v : List (ℕ × L)} {S : List (CornerTag L)}
    (hN : (S ++ cornerTags v).Nodup)
    (hfree : ∀ t ∈ S ++ cornerTags v, t.1 ≠ Sum.inl 0 ∧ t.1 ≠ Sum.inl 1)
    (x : Φ.obj ((S ++ ((discValues Φ).disc v).tags).map Prod.snd)) :
    Φ.d _ (((discValues Φ).disc v).app S x) =
      ((discValues Φ).disc v).deg.negOnePow • ((discValues Φ).disc v).app S (Φ.d _ x) +
        ((cuts v).map fun t =>
          if h : t.1 ≠ [] ∧ 2 ≤ t.2.1.length ∧ 2 ≤ t.1.length + t.2.2.length then
            ((t.1.length : ℤ) + t.2.1.length * (t.2.2.length + 1) +
                dim * t.2.1.length).negOnePow •
              phaseMap [copair Φ (Sum.inl 1) (Sum.inl 0)
                  (t.2.1.getLast (List.ne_nil_of_length_pos (by omega))).2 (t.1.getLast h.1).2]
                [(discValues Φ).disc (t.1 ++
                    (0, (t.2.1.getLast (List.ne_nil_of_length_pos (by omega))).2) :: t.2.2),
                  (discValues Φ).disc (t.2.1 ++ [(1, (t.1.getLast h.1).2)])]
                (S ++ ((discValues Φ).disc v).tags) S x
          else 0).sum := by
  rcases v.eq_nil_or_concat' with rfl | ⟨u, z, rfl⟩
  · revert x
    simp only [discValues, wordAbsorber, ↓reduceDIte, Absorber.ofOperator, zeroOperator]
    intro x
    simp [cuts, List.range_succ]
    exact (map_zero _).trans (smul_zero _).symm
  rw [cornerTags_concat] at hN hfree
  set M : List L := z.2 :: u.map Prod.snd with hM
  have hne : M ≠ [] := List.cons_ne_nil _ _
  set zt : CornerTag L := (Sum.inl z.1, (M.getLast hne, z.2)) with hzt
  have hzt' : ((Sum.inl z.1, (braneAfter z.2 u, z.2)) : CornerTag L) = zt := by
    rw [hzt, getLast_cons_map]
  rw [hzt'] at hN hfree
  have hlen : M.length = u.length + 1 := by simp [hM]
  have hmap : (cornerChain z.2 u ++ [zt]).map Prod.snd = closedArcs M := by
    rw [List.map_append, map_snd_cornerChain, closedArcs_of_ne_nil hne]
    rfl
  have e : (((M.length - 3 : ℕ) : ℤ) + dim) = (((u ++ [z]).length - 3 : ℕ) : ℤ) + dim := by
    simp [hlen]
  have key : ∀ f : CornerAbsorber Φ,
      f = Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (cornerChain z.2 u ++ [zt])
        hmap →
      ∀ x : Φ.obj ((S ++ f.tags).map Prod.snd),
      Φ.d _ (f.app S x) = f.deg.negOnePow • f.app S (Φ.d _ x) +
        ((cuts (u ++ [z])).map fun t =>
          if h : t.1 ≠ [] ∧ 2 ≤ t.2.1.length ∧ 2 ≤ t.1.length + t.2.2.length then
            ((t.1.length : ℤ) + t.2.1.length * (t.2.2.length + 1) +
                dim * t.2.1.length).negOnePow •
              phaseMap [copair Φ (Sum.inl 1) (Sum.inl 0)
                  (t.2.1.getLast (List.ne_nil_of_length_pos (by omega))).2 (t.1.getLast h.1).2]
                [(discValues Φ).disc (t.1 ++
                    (0, (t.2.1.getLast (List.ne_nil_of_length_pos (by omega))).2) :: t.2.2),
                  (discValues Φ).disc (t.2.1 ++ [(1, (t.1.getLast h.1).2)])]
                (S ++ f.tags) S x
          else 0).sum := by
    rintro f rfl x
    have hlv : (u ++ [z]).length = M.length := by simp [hlen]
    rcases Nat.lt_or_ge M.length 3 with hsmall | hM3
    · rw [show ((cuts (u ++ [z])).map _).sum = (0 : Φ.obj (S.map Prod.snd)) from
        (sum_map_cuts_ite _ _).trans (Finset.sum_eq_zero fun i hi =>
          Finset.sum_eq_zero fun j hj => by
          simp only [Finset.mem_range, hlv] at hi hj
          split_ifs with h₁ h₂
          · simp only [List.length_take, List.length_drop, hlv] at h₂
            omega
          · rfl
          · rfl), add_zero]
      show Φ.d _ (Φ.perm _ ((Φ.discFunctional M hne).app (S.map Prod.snd) (Φ.perm _ x))) =
        _ • Φ.perm _ ((Φ.discFunctional M hne).app (S.map Prod.snd) (Φ.perm _ (Φ.d _ x)))
      erw [Φ.d_perm, d_discFunctional_small M hne (by omega), LinearMap.map_smul_of_tower,
        Φ.d_perm]
      congr 2
      show dim = (((u ++ [z]).length - 3 : ℕ) : ℤ) + dim
      omega
    · obtain ⟨k, hk₀, hk₁, hk⟩ := exists_fresh_slot (S ++ (cornerChain z.2 u ++ [zt]))
      set o : CornerTag L := (Sum.inl k, span M hne) with ho
      have hNo : (((S ++ [zt]) ++ cornerChain z.2 u) ++ [o]).Nodup := by
        have hp : (S ++ (cornerChain z.2 u ++ [zt])).Perm ((S ++ [zt]) ++ cornerChain z.2 u) := by
          rw [List.append_assoc]
          exact List.perm_append_comm.append_left S
        refine List.nodup_append.2 ⟨hp.nodup_iff.1 hN, List.nodup_singleton _,
          fun t ht t' ht' => ?_⟩
        rintro rfl
        obtain rfl := List.mem_singleton.1 ht'
        exact hk _ (hp.mem_iff.2 ht) rfl
      erw [d_discFunctional hM3 hne e (o := o) (map_snd_cornerChain z.2 u) rfl rfl hNo]
      refine congrArg (_ + ·) ((sum_blocks_eq_sum_cuts hlv ?_ ?_ ?_ ?_).trans
        (sum_map_cuts_ite _ _).symm)
      · intro r s hr h h₂ h₃
        have hrs : r + s ≤ u.length := by omega
        have e₁ : (u ++ [z]).take r = u.take r := List.take_append_of_le_length (by omega)
        have e₂ : ((u ++ [z]).drop r).take s = (u.drop r).take s := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        have e₃ : (u ++ [z]).drop (r + s) = u.drop (r + s) ++ [z] :=
          List.drop_append_of_le_length hrs
        have hu : u.take r ++ (u.drop r).take s ++ u.drop (r + s) = u := by
          rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
        have hlr : (u.take r).length = r := by simp; omega
        have hls : ((u.drop r).take s).length = s := by simp; omega
        rw [dif_pos ⟨h, h₂, h₃⟩, if_pos (by omega), e₁, e₂, e₃,
          dif_pos ⟨List.ne_nil_of_length_pos (show 0 < (u.take r).length by omega),
            show 2 ≤ ((u.drop r).take s).length by omega, by simp; omega⟩]
        have hPB : ∀ hP hB, ((u.take r).getLast hP).2 = braneAfter z.2 (u.take r) ∧
            (((u.drop r).take s).getLast hB).2 =
              braneAfter (braneAfter z.2 (u.take r)) ((u.drop r).take s) := fun hP hB =>
          ⟨(braneAfter_eq_getLast _ hP).symm, (braneAfter_eq_getLast _ hB).symm⟩
        have hP₀ : u.take r ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hB₀ : (u.drop r).take s ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [(hPB hP₀ hB₀).1, (hPB hP₀ hB₀).2]
        have key := phaseMap_split (Φ := Φ) (a := 0) (b := 1) (zt := zt) (o := o) (M := M)
          (P := u.take r) (B := (u.drop r).take s) (R := u.drop (r + s)) (z := z) (by omega)
          (by rw [hu]) hne hlr hls h h₂ (by omega) h₃
          (I := cornerChain z.2 u) (by rw [hu]) rfl rfl hN
          (fun t ht => ⟨(hfree t ht).1, (hfree t ht).2, hk t ht⟩) (by simpa [o] using hk₀)
          (by simpa [o] using hk₁) x
        simp only [List.append_assoc, List.cons_append] at key ⊢
        erw [key, smul_smul]
        simp only [hlr, hls]
        congr 1
        rw [← Int.negOnePow_add, Int.negOnePow_eq_iff, List.length_append, List.length_drop,
          List.length_singleton, hlen]
        push_cast [Nat.cast_sub hrs]
        ring_nf
        exact Int.even_iff.2 (by omega)
      · intro s h h₂ h₃
        have hs : s ≤ u.length := by omega
        have e₁ : (u ++ [z]).take s = u.take s := List.take_append_of_le_length hs
        have e₂ : ((u ++ [z]).drop s).take (M.length - s) = u.drop s ++ [z] := by
          rw [List.drop_append_of_le_length hs, List.take_of_length_le (by simp; omega)]
        have e₃ : (u ++ [z]).drop (s + (M.length - s)) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        have hls : (u.take s).length = s := by simp; omega
        rw [dif_pos ⟨by omega, h₂, h₃⟩, if_pos (by omega), e₁, e₂, e₃,
          dif_pos ⟨List.ne_nil_of_length_pos (show 0 < (u.take s).length by omega),
            by simp; omega, by simp; omega⟩]
        simp only [List.getLast_append_singleton]
        rw [← braneAfter_eq_getLast z.2 (v := u.take s) (List.ne_nil_of_length_pos (by omega))]
        have key := phaseMap_split (Φ := Φ) (a := 1) (b := 0) (zt := zt) (o := o) (M := M)
          (P := []) (B := u.take s) (R := u.drop s) (z := z) (by omega)
          (by simp [hM]) hne (List.length_nil) hls (by omega) h₂ (by omega) h₃
          (I := cornerChain z.2 u) (by simp) rfl rfl hN
          (fun t ht => ⟨(hfree t ht).2, (hfree t ht).1, hk t ht⟩) (by simpa [o] using hk₁)
          (by simpa [o] using hk₀) x
        simp only [braneAfter, List.nil_append, List.cons_append] at key
        rw [phaseMap_split_flip 0 1 (braneAfter z.2 (u.take s)) z.2]
        · erw [LinearMap.smul_apply, key, smul_smul, smul_smul]
          simp only [hls, List.length_nil, Nat.cast_zero]
          congr 1
          rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff, List.length_append,
            List.length_drop, List.length_singleton, hlen,
            show u.length - s + 1 + 1 - 3 = u.length - s - 1 by omega,
            show s + 1 - 3 = s - 2 by omega]
          push_cast [Nat.cast_sub hs, Nat.cast_sub h₂, Nat.cast_sub
            (show 1 ≤ u.length - s by omega)]
          ring_nf
          obtain ⟨c, hc⟩ := Int.even_mul_pred_self dim
          exact ⟨-1 - dim * u.length + dim * s - c, by linear_combination -hc⟩
        · have hc : cornerChain z.2 u = cornerChain z.2 (u.take s) ++
              cornerChain (braneAfter z.2 (u.take s)) (u.drop s) := by
            rw [← cornerChain_append, List.take_append_drop]
          simp only [absorbed_cons, absorbed_nil, (discValues Φ).tags_disc]
          rw [show cornerTags ((1, braneAfter z.2 (u.take s)) :: (u.drop s ++ [z])) =
              ((Sum.inl 1, (z.2, braneAfter z.2 (u.take s))) ::
                cornerChain (braneAfter z.2 (u.take s)) (u.drop s)) ++ [zt] by
            rw [← List.cons_append, cornerTags_concat, ← hzt']
            simp only [cornerChain, braneAfter, ← braneAfter_append, List.take_append_drop],
            cornerTags_concat]
          show ((S ++ (cornerChain z.2 u ++ [zt])) ++ ([] ++ _)).Perm _
          rw [hc]
          exact perm_flip S _ _ zt _ _
        · show ((S ++ (cornerChain z.2 u ++ [zt])) ++
            ([] ++ [((Sum.inl 0 : ℕ ⊕ ℕ), (braneAfter z.2 (u.take s), z.2)),
              (Sum.inl 1, (z.2, braneAfter z.2 (u.take s)))])).Nodup
          refine List.nodup_append.2 ⟨hN, by simp, fun t ht t' ht' hh => ?_⟩
          simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht'
          subst hh
          rcases ht' with rfl | rfl
          · exact (hfree _ ht).1 rfl
          · exact (hfree _ ht).2 rfl
      · intro r s h
        exact dif_neg h
      · intro i j h
        split_ifs with h₁ h₂
        · simp only [ne_eq, List.take_eq_nil_iff, List.length_take, List.length_drop, hlv] at h₂
          omega
        · rfl
        · rfl
  exact key _ (disc_concat_eq u z rfl hne e (by rw [cornerTags_concat, hzt']) hmap) x

/-- The value of a disc without slots is a chain map up to the sign of its degree. -/
theorem d_free (a : L) (S : List (CornerTag L))
    (x : Φ.obj ((S ++ ((discValues Φ).free a).tags).map Prod.snd)) :
    Φ.d _ (((discValues Φ).free a).app S x) =
      dim.negOnePow • ((discValues Φ).free a).app S (Φ.d _ x) := by
  show Φ.d _ (Φ.perm _ ((Φ.discFunctional [a] (List.cons_ne_nil a [])).app (S.map Prod.snd)
      (Φ.act (.unit a) (S.map Prod.snd) (Φ.perm _ x)))) =
    dim.negOnePow • Φ.perm _ ((Φ.discFunctional [a] (List.cons_ne_nil a [])).app (S.map Prod.snd)
      (Φ.act (.unit a) (S.map Prod.snd) (Φ.perm _ (Φ.d _ x))))
  rw [Φ.d_perm]
  erw [d_discFunctional_small [a] _ (by simp), LinearMap.map_smul_of_tower]
  have h₁ : ∀ y, Φ.d (S.map Prod.snd ++ closedArcs [a]) (Φ.act (.unit a) (S.map Prod.snd) y) =
      Φ.act (.unit a) (S.map Prod.snd) (Φ.d _ y) :=
    fun y => (Φ.d_act (.unit a) _ y).trans (by simp [IntervalFunctor.discBoundary, Disc.deg])
  erw [h₁, Φ.d_perm]

end ChainFactorization
