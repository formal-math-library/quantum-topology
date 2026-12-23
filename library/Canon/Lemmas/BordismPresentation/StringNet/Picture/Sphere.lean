/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WordTrace
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Unique

/-!
# Connected pictures on the sphere

A connected planar picture without legs is closed by the node that is joined last.  When a function
of the closed values does not see on which side a strand is closed, its value depends only on the
nodes and the keys, so on the picture as it lies on the sphere.

## Main definitions and results

* `NodesConnected`: every collection of some but not all nodes has an edge that leaves it.
* `LetterPairing.IsSpherical`: a function of closed values does not see how a strand is closed.
* `LetterPairing.IsPicture.sphere_unique`: a connected picture has one value on the sphere.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z t r

variable {ι : Type w} {κ : Type z} {ν : Type t}

/-- Every collection of some but not all nodes has an edge that leaves it. -/
def NodesConnected (N : ν → List (ι × κ)) (s : Multiset ν) : Prop :=
  ∀ t ≤ s, t ≠ 0 → t ≠ s → ∃ (v : ν) (t' : Multiset ν) (Y Z : List (ι × κ)) (x : ι × κ),
    t = v ::ₘ t' ∧ N v = Y ++ x :: Z ∧ x.2 ∉ pictureKeys N t' (Y ++ Z)

theorem NodesConnected.isAnchored {N : ν → List (ι × κ)} {v : ν} {s : Multiset ν}
    (h : NodesConnected N (v ::ₘ s)) : IsAnchored N s := by
  intro t ht h0
  refine h t (ht.trans (Multiset.le_cons_self _ _)) h0 ?_
  rintro rfl
  simpa using Multiset.card_le_card ht

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}

namespace LetterPairing

variable {P : LetterPairing o flip}

variable (P) in
/-- A function of closed values does not see on which side a strand is closed. -/
def IsSpherical {T : Type r} (Φ : (listObj o [] ⟶ listObj o []) → T) : Prop :=
  ∀ (a : ι) (p : listObj o [] ⟶ listObj o [a, flip a]) (h : [flip a, flip (flip a)] = [flip a, a]),
    Φ (p ≫ P.counit a) =
      Φ (P.turn [a] [flip a] rfl rfl p ≫ (castIso o h.symm).hom ≫ P.counit (flip a))

/-- Two values closed along all their legs: first along the last ones. -/
theorem closed_append {X Y L M : List ι} (h : L = X ++ Y)
    (k : M = revFlip flip Y ++ revFlip flip X) (e : M = revFlip flip L)
    (g : listObj o [] ⟶ listObj o L) (c : listObj o [] ⟶ listObj o M) :
    P.closed e g c = (g ≫ inWord (L' := X ++ revFlip flip X) X [] (by simp [h]) (by simp)
      (P.bend Y k c)) ≫ P.cap X := by
  subst h
  rw [closed, P.bend_append (e.trans (List.append_nil _).symm) (by simp [k]) (by simp) (by simp)
    (by simp) (by simp) c, P.bend_target (List.append_nil _) _ k, inWord_of_comp, inWord_castIso,
    Category.assoc, Category.assoc, castIso_comp_inWord, inWord_whole]
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  rw [inWord_comp_castIso_assoc]

/-- Two values closed along all their legs after both are turned by one letter. -/
theorem IsSpherical.closed_turn (hP : P.IsCyclic) {T : Type r}
    {Φ : (listObj o [] ⟶ listObj o []) → T} (hΦ : P.IsSpherical Φ) {a : ι} {X L L' M M' : List ι}
    (h : L = [a] ++ X) (h' : L' = X ++ [a]) (k : M = revFlip flip X ++ revFlip flip [a])
    (k' : M' = revFlip flip [a] ++ revFlip flip X) (e : M = revFlip flip L)
    (e' : M' = revFlip flip L') (g : listObj o [] ⟶ listObj o L)
    (c : listObj o [] ⟶ listObj o M) :
    Φ (P.closed e g c) =
      Φ (P.closed e' (P.turn [a] X h h' g)
        (P.turn (revFlip flip X) (revFlip flip [a]) k k' c)) := by
  subst h k
  have e₂ := glue_comm (P := P) [a] X (revFlip flip [a]) (A := L') (A' := M')
    (M := revFlip flip [a] ++ ([a] ++ [])) g c (by rw [h', P.revFlip_revFlip']) h'
    (by rw [List.append_nil]) (by rw [List.append_nil]) (by rw [k', List.append_nil]) k' rfl
    (by rw [List.append_nil])
  have e₃ : revFlip flip (revFlip flip [a]) = [a] := P.revFlip_revFlip' [a]
  rw [closed_append rfl rfl, closed_comm hP e' (by rw [e', P.revFlip_revFlip']),
    closed_append k' (by rw [h', P.revFlip_revFlip', e₃]),
    P.bend_target e₃ _ (by rw [h', P.revFlip_revFlip']), inWord_of_comp, inWord_castIso,
    ← Category.assoc, ← e₂, P.turn_castIso _ _ _ (by rw [e₃])]
  refine Eq.trans (congrArg Φ (congrArg (_ ≫ ·) (P.cap_singleton a)))
    (Eq.trans (hΦ a _ (by rw [P.flip_flip])) (congrArg Φ ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·)
    (P.turn_castIso (U := [a]) (V := [flip a]) rfl _ rfl _ _) (P.cap_singleton (flip a)).symm)

/-- Two values closed along all their legs, with the words spelled in another way. -/
theorem closed_castIso {L L' M M' : List ι} (h : L = L') (k : M = M') (e : M' = revFlip flip L')
    (e' : M = revFlip flip L) (g : listObj o [] ⟶ listObj o L) (c : listObj o [] ⟶ listObj o M) :
    P.closed e (g ≫ (castIso o h).hom) (c ≫ (castIso o k).hom) = P.closed e' g c := by
  subst h k
  simp

/-- Three values joined in a ring and closed: it does not matter which one is joined last. -/
theorem closed_ring (hP : P.IsCyclic) {B X Y L L' K M M' : List ι}
    (h' : L' = B ++ Y) (hK : K = revFlip flip Y ++ revFlip flip X)
    (k : L' = B ++ (Y ++ [])) (k' : M = B ++ (revFlip flip X ++ []))
    (l : K = revFlip flip Y ++ (revFlip flip X ++ []))
    (l' : M' = revFlip flip Y ++ (revFlip flip B ++ []))
    (m : L = revFlip flip (revFlip flip X) ++ revFlip flip B) (e : M = revFlip flip L)
    (e' : M' = revFlip flip L') (g : listObj o [] ⟶ listObj o L) (g' : listObj o [] ⟶ listObj o L')
    (c : listObj o [] ⟶ listObj o K) :
    P.closed e g (g' ≫ inWord B [] k k' (P.bend Y hK c)) =
      P.closed e' g' (c ≫ inWord (revFlip flip Y) [] l l' (P.bend (revFlip flip X) m g)) := by
  rw [closed_comm hP e (by rw [e, P.revFlip_revFlip']), closed_append (by simpa using k') m,
    closed_append h' (by simpa using l'),
    P.bend_comp hK _ (U := []) (by simp) l l' (by simp) (by simp), inWord_of_comp, inWord_nest]
  simp only [Category.assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ HEq.rfl)) <;> simp [k']

variable {N : ν → List (ι × κ)} {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}

/-- A new strand one end of which is joined to a value together with the last legs: the value
is joined to these legs only. -/
theorem unit_comp_close {a : ι} {A X G L L₁ L' : List ι} (hG : G = X ++ [flip a])
    (h : L = A ++ ([] ++ revFlip flip X)) (h₁ : L₁ = A ++ ([flip a, a] ++ revFlip flip X))
    (k : L₁ = (A ++ [flip a]) ++ (revFlip flip G ++ [])) (k' : L' = (A ++ [flip a]) ++ ([] ++ []))
    (l : L = A ++ (revFlip flip X ++ [])) (l' : L' = A ++ ([flip a] ++ []))
    (m : G = revFlip flip (revFlip flip X) ++ [flip a]) (g : listObj o [] ⟶ listObj o G) :
    inWord A (revFlip flip X) h h₁ (P.unit a) ≫
        inWord (A ++ [flip a]) [] k k' (P.close G rfl g) =
      inWord A [] l l' (P.bend (revFlip flip X) m g) := by
  have e : revFlip flip G = [a] ++ revFlip flip X := by simp [hG, P.flip_flip]
  have hz : inWord (L := [flip a]) (L' := [flip a, a, flip a]) [] [flip a] (by simp) (by simp)
      (P.unit a) ≫ inWord (X := [a] ++ revFlip flip [a]) (L' := [flip a]) [flip a] [] (by simp)
        (by simp) (P.cap [a]) = 𝟙 _ := by
    rw [P.cap_singleton]
    exact P.zag a
  rw [close, P.bend_congr e _ (by rw [← e, P.revFlip_revFlip', List.append_nil]),
    P.bend_append _ (by rw [P.revFlip_revFlip', hG]; rfl) (by simp) (by simp) (by simp) (by simp),
    P.bend_target (show revFlip flip [a] ++ [] = [flip a] from rfl) _ m]
  simp only [inWord_of_comp, inWord_nest, inWord_castIso, Category.assoc, castIso_comp_inWord_assoc]
  rw [inWord_swap_assoc (M := []) (eU := by simp) (eW := by simp), castIso_comp_inWord,
    inWord_lift A [] hz (by simp) (by simp) (by simp) (by simp), inWord_comp_castIso]
  refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp [l]

/-- A node joined to the last legs with all its ends but the last one. -/
theorem IsPicture.joinEnds (hP : P.IsCyclic) {s : Multiset ν} {v : ν} {U V A X : List (ι × κ)}
    {x : ι × κ} {L L' : List ι} {c : listObj o [] ⟶ listObj o L} (e : N v = U ++ V)
    (e' : V ++ U = X ++ [x]) (hF : P.IsPicture N f s (A ++ revKeyed flip X) L c)
    (hx : x.2 ∉ pictureKeys N s (A ++ revKeyed flip X))
    (h : L = A.map Prod.fst ++ (revFlip flip (X.map Prod.fst) ++ []))
    (h' : L' = A.map Prod.fst ++ ([x.1] ++ []))
    (m : (V ++ U).map Prod.fst = revFlip flip (revFlip flip (X.map Prod.fst)) ++ [x.1]) :
    P.IsPicture N f (v ::ₘ s) (A ++ [x]) L' (c ≫ inWord (A.map Prod.fst) [] h h'
      (P.bend (revFlip flip (X.map Prod.fst)) m (P.turnNode N f e))) := by
  have h1 := hF.insertAt (L' := ((A ++ [x]) ++ (revKeyed flip (V ++ U) ++ [])).map Prod.fst) hP
    (.arc (P := P) (N := N) (f := f) (flip x.1) x.2) (Multiset.disjoint_right.2 (by
      simpa [pictureKeys] using hx)) (by simpa using h)
    (by simp [e', P.flip_flip, revKeyed])
  have h2 := (h1.congr (t := s) (l' := (A ++ [x]) ++ (revKeyed flip (V ++ U) ++ [])) (by simp)
    (by simp [e', P.flip_flip, revKeyed]) rfl rfl).joinAt (L' := L') hP e (by simp)
      (by simpa using h')
  refine h2.congr rfl (by simp) rfl ?_
  have hf : flip (flip x.1) = x.1 := P.flip_flip _
  have key := unit_comp_close (P := P) (a := flip x.1) (A := A.map Prod.fst) (X := X.map Prod.fst)
    (G := (V ++ U).map Prod.fst) (L := L) (L' := L')
    (L₁ := ((A ++ [x]) ++ (revKeyed flip (V ++ U) ++ [])).map Prod.fst) (by simp [e', hf])
    (by simpa using h) (by simp [e', hf]) (by simp [hf]) (by simp [h', hf]) h (by simp [h', hf])
    (by simp [m, hf]) (P.turnNode N f e)
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
  rw [P.bend_target (show [x.1] = [flip (flip x.1)] by rw [hf]) m (by simp [m, hf]),
    inWord_of_comp, inWord_castIso, inWord_comp_castIso, ← key]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [hf]

/-- On the sphere it does not matter at which end a node that closes a picture is read first. -/
theorem IsSpherical.closed_turnNode (hP : P.IsCyclic) {T : Type r}
    {Φ : (listObj o [] ⟶ listObj o []) → T} (hΦ : P.IsSpherical Φ) {v : ν} {s : Multiset ν}
    (hA : IsAnchored N s) {L₁ : List ι} {c₁ : listObj o [] ⟶ listObj o L₁}
    (hc₁ : P.IsPicture N f s (revKeyed flip (N v)) L₁ c₁)
    (h₁ : L₁ = revFlip flip ((N v).map Prod.fst)) (U : List (ι × κ)) :
    ∀ (V : List (ι × κ)) (e : N v = U ++ V) {L₀ : List ι} {c₀ : listObj o [] ⟶ listObj o L₀}
      (_ : P.IsPicture N f s (revKeyed flip (V ++ U)) L₀ c₀)
      (h₀ : L₀ = revFlip flip ((V ++ U).map Prod.fst)),
      Φ (P.closed h₀ (P.turnNode N f e) c₀) = Φ (P.closed h₁ (f v) c₁) := by
  induction U using List.reverseRecOn with
  | nil =>
    intro V e L₀ c₀ hc₀ h₀
    congr 1
    have e₁ : L₀ = L₁ := by rw [h₀, h₁, e, List.append_nil, List.nil_append]
    have e₂ : (V ++ []).map Prod.fst = (N v).map Prod.fst := by simp [e]
    have hc : c₀ ≫ (castIso o e₁).hom = c₁ :=
      IsPicture.unique hP hA (hc₀.congr rfl (by simp [e]) e₁ rfl) hc₁
    rw [← closed_castIso e₂ e₁ h₁ h₀, hc]
    congr 1
    simp [turnNode, turn_nil]
  | append_singleton U x ih =>
    intro V e L₀ c₀ hc₀ h₀
    have e' : N v = U ++ (x :: V) := by simpa using e
    have hl := hc₀.letters_eq
    have hw : revKeyed flip (V ++ (U ++ [x])) = [(flip x.1, x.2)] ++ revKeyed flip (V ++ U) := by
      simp [revKeyed]
    have hw' : revKeyed flip ((x :: V) ++ U) = revKeyed flip (V ++ U) ++ [(flip x.1, x.2)] := by
      simp [revKeyed]
    have h₂ := ((hc₀.congr (t := s) rfl hw rfl rfl).turn (U := [(flip x.1, x.2)])
      (L' := (revKeyed flip ((x :: V) ++ U)).map Prod.fst)
      (by rw [hl, hw, List.map_append]) (by rw [hw', List.map_append])).congr rfl hw'.symm rfl rfl
    rw [← ih (x :: V) e' h₂ (by rw [map_fst_revKeyed])]
    have e₁ : (V ++ U).map Prod.fst ++ [x.1] = (V ++ (U ++ [x])).map Prod.fst := by simp
    rw [hΦ.closed_turn hP (a := x.1) (X := (V ++ U).map Prod.fst) (M' := L₀) rfl rfl
      (by rw [hw', List.map_append, map_fst_revKeyed]; rfl)
      (by rw [hl, hw, List.map_append, map_fst_revKeyed]; rfl) _ (h₀.trans (congrArg _ e₁.symm))]
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
    have e₂ : P.turnNode N f e = P.turn [x.1] ((V ++ U).map Prod.fst) rfl rfl
        (P.turnNode N f e') ≫ (castIso o e₁).hom := by
      rw [P.turn_castIso _ _ _ (by simp)]
      have := P.turn_append (U := U.map Prod.fst) (V := [x.1]) (W := V.map Prod.fst)
        (L := (N v).map Prod.fst) (L' := ((x :: V) ++ U).map Prod.fst)
        (L'' := (V ++ (U ++ [x])).map Prod.fst) (by simp [e']) (by simp) (by simp) (by simp)
        (by simp [e']) (by simp) (f v)
      simp only [turnNode, List.map_append, List.map_cons, List.map_nil]
      exact this.symm
    have e₃ := closed_castIso (P := P) e₁ rfl h₀ (h₀.trans (congrArg _ e₁.symm))
      (P.turn [x.1] ((V ++ U).map Prod.fst) rfl rfl (P.turnNode N f e')) c₀
    rw [← e₂, castIso_refl, Iso.refl_hom, Category.comp_id] at e₃
    rw [e₃]
    exact congrArg (fun c => Φ (P.closed _ _ c))
      (turn_back hP (map_fst_revKeyed flip (V ++ U)) _ _ _ _ c₀).symm

variable (P N f) in
/-- The picture with the nodes `s` has the value `τ` on the sphere when it is closed by `v`. -/
def ClosesTo {T : Type r} (Φ : (listObj o [] ⟶ listObj o []) → T) (s : Multiset ν) (v : ν)
    (τ : T) : Prop :=
  ∃ (s' : Multiset ν) (U V : List (ι × κ)) (e : N v = U ++ V) (L : List ι)
    (c : listObj o [] ⟶ listObj o L) (h : L = revFlip flip ((V ++ U).map Prod.fst)),
    s = v ::ₘ s' ∧ P.IsPicture N f s' (revKeyed flip (V ++ U)) L c ∧
      Φ (P.closed h (P.turnNode N f e) c) = τ

/-- A node that closes a picture may be read first at every end. -/
theorem ClosesTo.exists_turnNode (hP : P.IsCyclic) {T : Type r}
    {Φ : (listObj o [] ⟶ listObj o []) → T} (hΦ : P.IsSpherical Φ) {s : Multiset ν} {v : ν} {τ : T}
    (hs : NodesConnected N s) (hv : P.ClosesTo N f Φ s v τ) {U V : List (ι × κ)}
    (e : N v = U ++ V) :
    ∃ (s' : Multiset ν) (L : List ι) (c : listObj o [] ⟶ listObj o L)
      (h : L = revFlip flip ((V ++ U).map Prod.fst)),
      s = v ::ₘ s' ∧ P.IsPicture N f s' (revKeyed flip (V ++ U)) L c ∧
        Φ (P.closed h (P.turnNode N f e) c) = τ := by
  obtain ⟨s', U₀, V₀, e₀, L₀, c₀, h₀, rfl, hc₀, rfl⟩ := hv
  have h1 := ((hc₀.congr rfl (revKeyed_append flip V₀ U₀) rfl rfl).turn
    (L' := (revKeyed flip (N v)).map Prod.fst) (by simpa using hc₀.letters_eq)
      (by simp [e₀])).congr (l' := revKeyed flip (N v)) rfl (by simp [e₀]) rfl rfl
  have h2 := ((h1.congr (l' := revKeyed flip V ++ revKeyed flip U) rfl (by simp [e]) rfl rfl).turn
    (L' := (revKeyed flip (V ++ U)).map Prod.fst) (by simp [e]) (by simp)).congr
      (l' := revKeyed flip (V ++ U)) rfl (by simp) rfl rfl
  exact ⟨s', _, _, by simp, rfl, h2, (hΦ.closed_turnNode hP hs.isAnchored h1 (by simp) U V e h2
    (by simp)).trans (hΦ.closed_turnNode hP hs.isAnchored h1 (by simp) U₀ V₀ e₀ hc₀ h₀).symm⟩

/-- The value on the sphere of a picture closed by a given node is unique. -/
theorem ClosesTo.unique (hP : P.IsCyclic) {T : Type r} {Φ : (listObj o [] ⟶ listObj o []) → T}
    (hΦ : P.IsSpherical Φ) {s : Multiset ν} {v : ν} {τ τ' : T} (hs : NodesConnected N s)
    (hv : P.ClosesTo N f Φ s v τ) (hv' : P.ClosesTo N f Φ s v τ') : τ = τ' := by
  obtain ⟨s₁, L₁, c₁, h₁, e₁, hc₁, rfl⟩ := hv.exists_turnNode hP hΦ hs (List.nil_append _).symm
  obtain ⟨s₂, L₂, c₂, h₂, e₂, hc₂, rfl⟩ := hv'.exists_turnNode hP hΦ hs (List.nil_append _).symm
  obtain rfl : s₁ = s₂ := by simpa using e₁.symm.trans e₂
  obtain rfl := h₁.trans h₂.symm
  rw [IsPicture.unique hP (e₁ ▸ hs).isAnchored hc₁ hc₂]

/-- The two nodes at an edge close a picture to the same value. -/
theorem ClosesTo.of_edge (hP : P.IsCyclic) {T : Type r} {Φ : (listObj o [] ⟶ listObj o []) → T}
    (hΦ : P.IsSpherical Φ) {t : Multiset ν} {v w : ν} {τ : T}
    (hs : NodesConnected N (v ::ₘ w ::ₘ t)) (hv : P.ClosesTo N f Φ (v ::ₘ w ::ₘ t) v τ)
    {Y Z Y' Z' : List (ι × κ)} {x y : ι × κ} (ev : N v = Y ++ x :: Z) (ew : N w = Y' ++ y :: Z')
    (hxy : x.2 = y.2) : P.ClosesTo N f Φ (v ::ₘ w ::ₘ t) w τ := by
  classical
  have ev' : N v = (Y ++ [x]) ++ Z := by simp [ev]
  obtain ⟨s', L, c, h, e₁, hc, rfl⟩ := hv.exists_turnNode hP hΦ hs ev'
  obtain rfl : w ::ₘ t = s' := by simpa using e₁
  have hw : revKeyed flip (Z ++ (Y ++ [x])) = [] ++ (flip x.1, x.2) :: revKeyed flip (Z ++ Y) := by
    simp [revKeyed]
  have h0 : x.2 ∉ pictureKeys N t ((Y' ++ Z') ++ (Z ++ Y)) := by
    have hk := hc.count_keys x.2
    rw [← Multiset.count_eq_zero]
    simp only [pictureKeys, Multiset.cons_bind, ew, Multiset.count_add, Multiset.coe_count,
      List.map_append, List.map_cons, List.map_nil, List.count_append, map_snd_revKeyed,
      List.count_reverse, ← hxy, List.count_cons_self, List.count_nil] at hk ⊢
    omega
  obtain ⟨U, V, L₀, c₀, h₀, h', eUV, hUV, hc₀, hcv⟩ := hc.exists_node hP ew (fun hm => h0 (by
    rw [hxy]
    rw [mem_pictureKeys] at hm ⊢
    rcases hm with hm | hm
    · exact .inl hm
    · exact .inr (by rw [List.map_append]; exact List.mem_append_left _ hm)))
  obtain ⟨rfl, rfl, rfl⟩ := append_cons_unique (g := Prod.snd) (eUV.symm.trans hw) hxy.symm hUV
  have hf : flip (flip x.1) = x.1 := P.flip_flip _
  have hj := (hc₀.congr (l' := revKeyed flip (Z' ++ Y') ++ revKeyed flip (Z ++ Y)) rfl (by simp)
    rfl rfl).joinEnds hP (L' := (revKeyed flip (((flip x.1, x.2) :: Z') ++ Y')).map Prod.fst) ev'
      (X := Z ++ Y) (x := x) (by simp) (by
        rw [mem_pictureKeys] at h0 ⊢
        simpa [or_comm, or_left_comm, or_assoc] using h0) (by simp [h₀]) (by simp [revKeyed, hf])
      (by simp [P.revFlip_revFlip'])
  refine ⟨v ::ₘ t, Y', (flip x.1, x.2) :: Z', ew, _, _, by simp, Multiset.cons_swap _ _ _,
    hj.congr rfl (by simp [revKeyed, hf]) rfl rfl, ?_⟩
  have key := closed_ring hP (B := [flip x.1]) (X := (Z ++ Y).map Prod.fst)
    (Y := (Z' ++ Y').map Prod.fst) (L := (Z ++ (Y ++ [x])).map Prod.fst)
    (L' := (((flip x.1, x.2) :: Z') ++ Y').map Prod.fst) (K := L₀) (M := L)
    (M' := (revKeyed flip (((flip x.1, x.2) :: Z') ++ Y')).map Prod.fst) (by simp) (by simp [h₀])
    (by simp) (by simp [h]) (by simp [h₀]) (by simp [revFlip_cons])
    (by simp [P.revFlip_revFlip', hf]) h (by simp) (P.turnNode N f ev') (P.turnNode N f ew) c₀
  rw [hcv, withNode]
  congr 1
  simp only [List.map_nil, IsForest.turn_all hP, castIso_refl, Iso.refl_hom, Category.comp_id]
  refine Eq.trans ?_ (key.symm.trans ?_)
  · congr 2
    rw [P.bend_target (show [x.1] = revFlip flip [flip x.1] by simp [hf]) _
      (by simp [P.revFlip_revFlip', hf]), inWord_of_comp, inWord_castIso, inWord_comp_castIso]
    refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp
  · congr 1
    have e₂ : (revKeyed flip (Z ++ Y) ++ []).map Prod.fst =
        revFlip flip ((Z ++ Y).map Prod.fst) := by simp
    have e₃ := P.bend_target (b := c₀) e₂ h₀ (by rw [h₀, e₂])
    rw [e₃, inWord_of_comp, inWord_castIso, inWord_comp_castIso, Category.assoc,
      inWord_comp_castIso]

/-- A connected picture without legs is closed by one of its nodes. -/
theorem IsPicture.exists_closesTo (hP : P.IsCyclic) {T : Type r}
    (Φ : (listObj o [] ⟶ listObj o []) → T) {s : Multiset ν} {l : List (ι × κ)} {L : List ι}
    {c : listObj o [] ⟶ listObj o L} (hF : P.IsPicture N f s l L c) (hs : s ≠ 0) (hl : l = [])
    (hc : NodesConnected N s) (e : L = []) :
    ∃ v, P.ClosesTo N f Φ s v (Φ (c ≫ (castIso o e).hom)) := by
  induction hF with
  | nil => exact absurd rfl hs
  | arc => simp at hl
  | @append s t l m L M K c d h h' hF hG hdis ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
    obtain rfl := hF.letters_eq
    obtain rfl := hG.letters_eq
    by_cases h1 : s = 0
    · subst h1
      obtain ⟨v, hv⟩ := ih₂ (by simpa using hs) rfl (by simpa using hc) rfl
      refine ⟨v, ?_⟩
      rw [hF.eq_castIso rfl rfl rfl]
      have h3 : ∀ (q : [] = [] ++ ([] ++ [])) (q' : K = [] ++ ([] ++ [])),
          inWord [] [] q q' d ≫ (castIso o e).hom = d := fun q q' => by simp [inWord_whole]
      simpa [h3] using hv
    by_cases h2 : t = 0
    · subst h2
      obtain ⟨v, hv⟩ := ih₁ (by simpa using hs) rfl (by simpa using hc) rfl
      refine ⟨v, ?_⟩
      rw [hG.eq_castIso rfl rfl rfl]
      have h3 : ∀ (q : [] = [] ++ ([] ++ [])) (q' : K = [] ++ ([] ++ [])),
          inWord [] [] q q' (𝟙 (listObj o [])) ≫ (castIso o e).hom = 𝟙 _ := fun q q' => by
        rw [inWord_whole]
        simp
      have h4 : c ≫ 𝟙 (listObj o []) = c := Category.comp_id c
      simpa [h3, h4] using hv
    classical
    obtain ⟨u, t', Y, Z, x, rfl, eu, hx⟩ := hc s (Multiset.le_add_right _ _) h1 (by simpa using h2)
    have hk := hF.count_keys x.2
    rw [← Multiset.count_eq_zero] at hx
    simp only [pictureKeys, Multiset.cons_bind, eu, Multiset.count_add, Multiset.coe_count,
      List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons_self,
      List.count_nil] at hk hx
    omega
  | @turn s U V L L' c h h' _ ih =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
    obtain rfl : L = [] := by simpa using h
    obtain ⟨v, hv⟩ := ih hs rfl hc rfl
    refine ⟨v, ?_⟩
    simpa [turn_nil] using hv
  | @join s v U V M L L' c e₀ h h' hF _ =>
    subst hl e
    refine ⟨v, s, U, V, e₀, L, c, by simpa using h, rfl, by simpa using hF, ?_⟩
    rw [comp_close hP (by simpa using h)]
    simp [closed]

/-- Every node of a connected picture without legs closes it to its value. -/
theorem IsPicture.closesTo (hP : P.IsCyclic) {T : Type r}
    {Φ : (listObj o [] ⟶ listObj o []) → T} (hΦ : P.IsSpherical Φ) {s : Multiset ν}
    (hs : NodesConnected N s) {c : listObj o [] ⟶ listObj o []} (hF : P.IsPicture N f s [] [] c)
    {u : ν} (hu : u ∈ s) : P.ClosesTo N f Φ s u (Φ c) := by
  classical
  obtain ⟨v, hv⟩ := hF.exists_closesTo hP Φ (by rintro rfl; simp at hu) rfl hs rfl
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id] at hv
  have hvs : v ∈ s := by
    obtain ⟨s', U, V, e, L, c, h, rfl, -⟩ := hv
    exact Multiset.mem_cons_self _ _
  -- the nodes that close the picture to its value
  set p : ν → Prop := fun u => P.ClosesTo N f Φ s u (Φ c) with hp
  by_cases h1 : s.filter p = s
  · exact (Multiset.filter_eq_self.1 h1) u hu
  obtain ⟨u, t', Y, Z, x, ht, eu, hx⟩ := hs (s.filter p) (Multiset.filter_le _ _)
    (fun h => by simpa [h] using (Multiset.mem_filter (p := p)).2 ⟨hvs, hv⟩) h1
  have hu : p u := (Multiset.mem_filter.1 (ht ▸ Multiset.mem_cons_self u t')).2
  have hst : u ::ₘ t' + s.filter (fun u => ¬p u) = s := by rw [← ht, Multiset.filter_add_not]
  have hk := hF.count_keys x.2
  rw [← hst, pictureKeys, Multiset.add_bind] at hk
  rw [← Multiset.count_eq_zero] at hx
  simp only [pictureKeys, Multiset.cons_bind, eu, Multiset.count_add, Multiset.coe_count,
    List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons_self,
    List.count_nil] at hk hx
  have h2 : 0 < ((s.filter fun u => ¬p u).bind
      fun v => (((N v).map Prod.snd : List κ) : Multiset κ)).count x.2 := by omega
  obtain ⟨w', hw', hxw⟩ := Multiset.mem_bind.1 (Multiset.count_pos.1 h2)
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 (Multiset.mem_coe.1 hxw)
  obtain ⟨Y', Z', ew⟩ := List.append_of_mem hy
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hw'
  have hst' : s = u ::ₘ w' ::ₘ (t' + r) := by
    rw [← hst, hr, Multiset.cons_add, Multiset.add_cons]
  have hu' : P.ClosesTo N f Φ s u (Φ c) := hu
  have hn : ¬P.ClosesTo N f Φ s w' (Φ c) := (Multiset.mem_filter.1 hw').2
  rw [hst'] at hu' hn hs
  exact absurd (hu'.of_edge hP hΦ hs eu ew hyx.symm) hn

/-- **A connected picture without legs has one value on the sphere.** -/
theorem IsPicture.sphere_unique (hP : P.IsCyclic) {T : Type r}
    {Φ : (listObj o [] ⟶ listObj o []) → T} (hΦ : P.IsSpherical Φ) {s : Multiset ν}
    (hs : NodesConnected N s) {c c' : listObj o [] ⟶ listObj o []}
    (hF : P.IsPicture N f s [] [] c) (hF' : P.IsPicture N f s [] [] c') : Φ c = Φ c' := by
  rcases s.empty_or_exists_mem with h0 | ⟨u, hu⟩
  · rw [hF.eq_castIso h0 rfl rfl, hF'.eq_castIso h0 rfl rfl]
  · exact (hF.closesTo hP hΦ hs hu).unique hP hΦ hs (hF'.closesTo hP hΦ hs hu)

end LetterPairing

end BordismPresentation.StringNets
