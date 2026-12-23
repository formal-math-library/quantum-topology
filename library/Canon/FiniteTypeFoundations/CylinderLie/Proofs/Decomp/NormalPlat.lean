/-
The normal form of a tangle without circles on the leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafStart
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CurlSlide

/-!
# The normal form on the leaves

A tangle without circles which presents a class has a word whose morphism, on the ends of the
product and the leaves, is a splitting of the leaves followed by a plat: cups for the strands of
the product, a pure braid, a permutation of those strands and caps, with curls on the leaves.
Every strand of the product is joined to an end by the cups and the caps.

## Main definitions

* `FiniteTypeFoundations.endBands`, `platCups`, `platTop`.

## Main results

* `FiniteTypeFoundations.exists_normalPlat`: the normal form.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath Gen)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

open CylinderLie (framedCap)

/-- The bands of the ends of the product and of `a` further arcs. -/
def endBands (g a : ℕ) : List RibbonCat :=
  legsList (pt true) (pt false) g ++ legsList (pt true) (pt false) a

/-- The ends as bands, beside `a` cups. -/
def platCups (g a : ℕ) : ofList (pairSigns g) ⟶ prodList (endBands g a) :=
  (ρ_ _).inv ≫ ((arcsIso g).inv ≫ (legsIso (pt true) (pt false) g).inv ⊗ₘ
    cupsMany (RibbonCat.cup true) a ≫ (legsIso (pt true) (pt false) a).inv) ≫ (appendIso _ _).hom

/-- A permutation of the bands by crossings, then caps on the last `a` pairs. -/
def platTop (g a : ℕ) (w : List (ℕ × Bool)) (hw : permuteBy w (endBands g a) = endBands g a) :
    prodList (endBands g a) ⟶ ofList (pairSigns g) :=
  crossWord w (endBands g a) ≫ eqToHom (congrArg prodList hw) ≫ (appendIso _ _).inv ≫
    ((legsIso (pt true) (pt false) g).hom ≫ (arcsIso g).hom ⊗ₘ
      (legsIso (pt true) (pt false) a).hom ≫ capsMany (cap' true) a) ≫ (ρ_ _).hom

/-- Permutations of distinct entries determine those of all lists. -/
theorem permuteBy_congr_of_nodup {α β : Type*} {w w' : List (ℕ × Bool)} {T : List α}
    (hT : T.Nodup) (h : permuteBy w T = permuteBy w' T) {L : List β} (hL : L.length = T.length) :
    permuteBy w L = permuteBy w' L := by
  classical
  cases L with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero (length_permuteBy w []),
      List.eq_nil_of_length_eq_zero (length_permuteBy w' [])]
  | cons d L' =>
    have e : d :: L' = T.map fun t => (d :: L').getD (T.idxOf t) d :=
      List.ext_getElem (by simpa using hL) fun n h₁ h₂ => by
        have hn : n < T.length := by simpa using h₂
        rw [List.getElem_map, hT.idxOf_getElem n hn, List.getD_eq_getElem _ _ h₁]
    rw [e, ← map_permuteBy, ← map_permuteBy, h]

/-- **Caps under curls on their first legs.** -/
theorem ofWord_twists_capSlabs : ∀ (n : ℕ) (t : Fin n → ℤ)
    (h : IsPath (pairSigns n) (tailTwists (List.ofFn t) ++ capSlabs n) []),
    ofWord _ h = (arcsIso n).inv ≫ capsList fun i => framedCap (t i)
  | 0, _, h => (Category.id_comp _).symm
  | n + 1, t, h => by
    have hts : (List.ofFn fun i => t i.succ).length = n := List.length_ofFn
    have hT := isPath_tailTwists (List.ofFn fun i => t i.succ)
    rw [hts] at hT
    have hIH := hT.append (isPath_capSlabs n)
    have p := isPath_twistSlabs (t 0) true [] [false]
    have c : IsPath (S := RibbonCat.sig) [true, false] [⟨[], .cap false, []⟩] [] := ⟨rfl, rfl⟩
    have hone : ofWord _ (p.append c) = framedCap (t 0) := by
      refine (ofWord_append p c).trans ((congrArg₂ (· ≫ ·)
        (ofWord_twistSlabs_eq (t 0) true [] [false] p)
        (ofWord_singleton_nil (.cap false) c)).trans ?_)
      show 𝟙_ RibbonCat ◁ ((twistAut true ^ t 0).hom ▷ pt false) ≫ cap false =
        (twistAut true ^ t 0).hom ▷ pt false ≫ cap false
      rw [id_whiskerLeft]
      exact congrArg (· ≫ cap false) ((Category.id_comp _).trans (Category.comp_id _))
    have hex := SameHom.exchange p (isPath_capSlabs n)
    rw [twistSlabs_map_addRight, List.append_nil] at hex
    have hfirst : IsPath (pairSigns (n + 1))
        ((tailTwists (List.ofFn fun i => t i.succ)).map (Slab.addLeft [true, false]))
        (pairSigns (n + 1)) := hT.addLeft (S := RibbonCat.sig) [true, false]
    have hsame : SameHom (pairSigns (n + 1)) [] (tailTwists (List.ofFn t) ++ capSlabs (n + 1))
        ((tailTwists (List.ofFn fun i => t i.succ) ++ capSlabs n).map
            (Slab.addLeft [true, false]) ++
          (twistSlabs (t 0) true [] [false] ++ [⟨[], .cap false, []⟩])) := by
      have hc : capSlabs (n + 1) = (capSlabs n).map (Slab.addLeft [true, false]) ++
          [⟨[], .cap false, []⟩] := by
        rw [Nat.add_comm, capSlabs_add]; rfl
      have hex' : SameHom (pairSigns (n + 1)) [true, false]
          (twistSlabs (t 0) true [] (false :: pairSigns n) ++
            (capSlabs n).map (Slab.addLeft [true, false]))
          ((capSlabs n).map (Slab.addLeft [true, false]) ++
            twistSlabs (t 0) true [] [false]) := by
        erw [Slab.addRight_nil, List.map_id] at hex
        simpa [pairSigns, List.replicate_succ] using hex
      have := ((SameHom.refl hfirst).append hex').append (SameHom.refl c)
      rw [List.ofFn_succ, tailTwists, hts, hc]
      simpa [List.append_assoc, List.map_append] using this
    refine (hsame.eq h hsame.right).trans ?_
    have q := hIH.addLeft (S := RibbonCat.sig) [true, false]
    refine (ofWord_append q (p.append c)).trans ?_
    rw [hone, ofWord_map_addLeft [true, false] hIH q, ofWord_twists_capSlabs n _ hIH]
    have key : ∀ {P A B : RibbonCat} (e : A ≅ B) (k : A ⟶ 𝟙_ RibbonCat) (u : P ⟶ 𝟙_ RibbonCat),
        P ◁ (e.inv ≫ k) ≫ (ρ_ P).hom ≫ u =
          (whiskerLeftIso P e).inv ≫ (u ⊗ₘ k) ≫ (λ_ (𝟙_ RibbonCat)).hom := fun e k u => by
      rw [tensorHom_def']
      simp [unitors_equal]
    refine Eq.trans ?_
      (key (arcsIso n) (capsList fun i => framedCap (t i.succ)) (framedCap (t 0)))
    exact (congrArg (_ ≫ ·) (Category.id_comp (framedCap (t 0)))).symm

/-- The bands of the ends are the signs. -/
theorem endBands_eq (g a : ℕ) : endBands g a = (pairSigns g ++ pairSigns a).map pt := by
  rw [endBands, legsList_eq_map, legsList_eq_map, List.map_append]

/-- The product of the bands of the ends is the object of their signs. -/
theorem prodList_endBands (g a : ℕ) :
    prodList (endBands g a) = ofList (pairSigns g ++ pairSigns a) := by
  rw [endBands_eq, prodList_map_pt]

/-- **The cups of a plat.** -/
theorem ofWord_platCups (g a : ℕ) (h : IsPath (pairSigns g)
    ((cupSlabs a).map (Slab.addLeft (pairSigns g))) (pairSigns g ++ pairSigns a)) :
    ofWord _ h = platCups g a ≫ eqToHom (prodList_endBands g a) := by
  have hcup := isPath_cupSlabs a
  have hp : IsPath (pairSigns g ++ []) ((cupSlabs a).map (Slab.addLeft (pairSigns g)))
      (pairSigns g ++ pairSigns a) := hcup.addLeft (S := RibbonCat.sig) (pairSigns g)
  have e₀ : pairSigns g = pairSigns g ++ [] := (List.append_nil _).symm
  have c₀ : IsPath (S := RibbonCat.sig) (pairSigns g) [] (pairSigns g ++ []) := e₀
  have e : ofWord _ h = (ρ_ (ofList (pairSigns g))).inv ≫
      ofList (pairSigns g) ◁ (cupsMany (RibbonCat.cup true) a ≫ (arcsIso a).hom) := by
    refine (ofWord_congr (List.nil_append _).symm h (c₀.append hp)).trans ?_
    rw [ofWord_append c₀ hp, ofWord_map_addLeft _ hcup hp, ofWord_cupSlabs a hcup]
    rfl
  have hinv : ∀ n, (legsIso (pt true) (pt false) n).inv = (arcsIso n).hom ≫
      eqToHom ((prodList_legsList _ _ n).trans (arcsObj_eq_ofList n)).symm := fun n => by
    rw [legsIso_inv, arcsIso_hom, eqToHom_trans]
  have key : ∀ {Z A A' P Q R S : RibbonCat} (f : 𝟙_ RibbonCat ⟶ A) (i : A ⟶ A') (hP : Z = P)
      (hQ : A' = Q) (hR : P ⊗ Q = R) (hS : R = S) (hT : Z ⊗ A' = S),
      ((ρ_ Z).inv ≫ (eqToHom hP ⊗ₘ f ≫ i ≫ eqToHom hQ) ≫ eqToHom hR) ≫ eqToHom hS =
        ((ρ_ Z).inv ≫ Z ◁ (f ≫ i)) ≫ eqToHom hT := by
    rintro Z A A' P Q R S f i rfl rfl rfl rfl hT
    simp
  rw [e, platCups, hinv, hinv,
    appendIso_hom, Iso.inv_hom_id_assoc]
  exact ((key (cupsMany (RibbonCat.cup true) a) (arcsIso a).hom _ _ _ _ rfl).trans
    (Category.comp_id _)).symm

/-- **The top of a plat.** -/
theorem ofWord_platTop (g a : ℕ) {w : List (ℕ × Bool)}
    (hw : ∀ c ∈ w, c.1 + 1 < (pairSigns g ++ pairSigns a).length)
    (hp : permuteBy w (pairSigns g ++ pairSigns a) = pairSigns g ++ pairSigns a)
    (hb : permuteBy w (endBands g a) = endBands g a)
    (h : IsPath (pairSigns g ++ pairSigns a) (crossingSlabs w (pairSigns g ++ pairSigns a) ++
      (capSlabs a).map (Slab.addLeft (pairSigns g))) (pairSigns g)) :
    ofWord _ h = eqToHom (prodList_endBands g a).symm ≫ platTop g a w hb := by
  have hX : IsPath (pairSigns g ++ pairSigns a) (crossingSlabs w (pairSigns g ++ pairSigns a))
      (pairSigns g ++ pairSigns a) := by
    have := isPath_crossingSlabs w hw
    rwa [hp] at this
  have hcap := isPath_capSlabs a
  have hK : IsPath (pairSigns g ++ pairSigns a) ((capSlabs a).map (Slab.addLeft (pairSigns g)))
      (pairSigns g ++ []) := hcap.addLeft (S := RibbonCat.sig) (pairSigns g)
  have e₀ : pairSigns g ++ [] = pairSigns g := List.append_nil _
  have c₀ : IsPath (S := RibbonCat.sig) (pairSigns g ++ []) [] (pairSigns g) := e₀
  have hcaps : ofWord _ hcap = (arcsIso a).inv ≫ capsMany (cap' true) a := by
    have hT : tailTwists (List.ofFn fun _ : Fin a => (0 : ℤ)) = [] := by
      suffices ∀ l : List ℤ, (∀ x ∈ l, x = 0) → tailTwists l = [] from
        this _ (by simp)
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [tailTwists, ih fun y hy => hl y (List.mem_cons_of_mem _ hy), hl x List.mem_cons_self,
          twistSlabs_zero]
        rfl
    have hcl : ∀ n, capsList (fun _ : Fin n => cap' true) = capsMany (cap' true) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun k => (cap' true ⊗ₘ k) ≫ (λ_ (𝟙_ RibbonCat)).hom) ih
    have h0 : framedCap 0 = cap' true := by
      rw [framedCap, zpow_zero]
      exact (congrArg (· ≫ cap' true) (id_whiskerRight _ _)).trans (Category.id_comp _)
    have h' : IsPath (pairSigns a) (tailTwists (List.ofFn fun _ : Fin a => (0 : ℤ)) ++ capSlabs a)
        [] := by rw [hT]; exact hcap
    refine (ofWord_congr (by rw [hT]; rfl) hcap h').trans ((ofWord_twists_capSlabs a _ h').trans ?_)
    rw [← hcl]
    simp only [h0]
    rfl
  refine (ofWord_congr (List.append_nil _).symm h ((hX.append hK).append c₀)).trans ?_
  rw [ofWord_append (hX.append hK) c₀, ofWord_append hX hK,
    ofWord_crossingSlabs_eq_wordMap hw hp hX, ofWord_map_addLeft _ hcap hK, hcaps,
    show ofWord [] c₀ = (ρ_ (ofList (pairSigns g))).hom from rfl, wordMap,
    dif_pos (by rw [← map_permuteBy, hp]), platTop,
    appendIso_inv]
  have hhom : ∀ n, (legsIso (pt true) (pt false) n).hom =
      eqToHom ((prodList_legsList _ _ n).trans (arcsObj_eq_ofList n)) ≫ (arcsIso n).inv :=
    fun n => by
    rw [legsIso_hom, arcsIso_inv, eqToHom_trans]
  rw [hhom g, hhom a, Category.assoc _ (arcsIso g).inv, Iso.inv_hom_id, Category.comp_id,
    Category.assoc _ (arcsIso a).inv]
  have key : ∀ {L L' : List RibbonCat} (_ : L' = L) (h₁ : permuteBy w L = L)
      (h₂ : permuteBy w L' = L') {Z A P Q : RibbonCat} (k : A ⟶ 𝟙_ RibbonCat)
      (e₁ : Z ⊗ A = prodList L) (e₂ : prodList L = Z ⊗ A) (e₃ : Z ⊗ A = prodList L')
      (hR : prodList L' = P ⊗ Q) (hP : P = Z) (hQ : Q = A),
      ((eqToHom e₁ ≫ (crossWord w L ≫ eqToHom (congrArg prodList h₁)) ≫ eqToHom e₂) ≫ Z ◁ k) ≫
          (ρ_ Z).hom =
        eqToHom e₃ ≫ crossWord w L' ≫ eqToHom (congrArg prodList h₂) ≫ eqToHom hR ≫
          (eqToHom hP ⊗ₘ eqToHom hQ ≫ k) ≫ (ρ_ Z).hom := by
    intro L L' hL h₁ h₂ Z A P Q k e₁ e₂ e₃ hR hP hQ
    subst hL hP hQ
    simp
  exact key (endBands_eq g a) (by rw [← map_permuteBy, hp]) hb
    ((arcsIso a).inv ≫ capsMany (cap' true) a) _ _ _ _ _ _

/-- The two entries of a pair of a list of pairs. -/
theorem getElem?_pairsList {α : Type*} : ∀ (l : List (α × α)) (k : ℕ),
    (pairsList l)[2 * k]? = l[k]?.map Prod.fst ∧ (pairsList l)[2 * k + 1]? = l[k]?.map Prod.snd
  | [], k => by simp
  | p :: l, 0 => by simp
  | p :: l, k + 1 => by simpa [Nat.mul_add] using getElem?_pairsList l k

/-- Curls on first legs, as curls of labelled strands. -/
theorem sameHom_tailTwists : ∀ ts : List ℤ,
    SameHom (pairSigns ts.length) (pairSigns ts.length) (tailTwists ts)
      (curlsWord Prod.snd Prod.fst (ts.flatMap fun t => [((t, true) : ℤ × Bool), (0, false)]))
  | [] => SameHom.refl rfl
  | t :: ts => by
    have hs : ∀ l : List ℤ, (l.flatMap fun t => [((t, true) : ℤ × Bool), (0, false)]).map Prod.snd =
        pairSigns l.length := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih, pairSigns, List.replicate_succ]
    have ih := sameHom_tailTwists ts
    have hT : IsPath [true, false] (twistSlabs t true [] [false]) [true, false] :=
      isPath_twistSlabs t true [] [false]
    have hex := SameHom.exchange hT ih.right
    have h := (((ih.addLeft [true, false]).append (SameHom.refl (hT.addRight _)))).trans hex.symm
    rw [twistSlabs_map_addRight] at h
    have e : curlsWord Prod.snd Prod.fst ((t :: ts).flatMap fun t => [((t, true) : ℤ × Bool),
        (0, false)]) = twistSlabs t true [] (false :: pairSigns ts.length) ++
          (curlsWord Prod.snd Prod.fst (ts.flatMap fun t => [((t, true) : ℤ × Bool),
            (0, false)])).map (Slab.addLeft [true, false]) := by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, curlsWord, List.map_cons,
        hs, twistSlabs_zero, List.map_map, Slab.addLeft_comp_addLeft]
    rw [e, tailTwists]
    simpa [pairSigns, List.replicate_succ] using h

/-- **The normal form of a tangle without circles on the leaves.** -/
theorem exists_normalPlat {g m : ℕ} {S : FramedTangleB (g + (g + m)) 0}
    {x : CobordismClass g (g + m)} (hx : IsPresentedClass S x) :
    ∃ WR, PresentsWord (pairSigns (g + m)) (pairSigns g) WR x ∧
      ∃ (a n : ℕ) (t : Fin n → ℤ)
        (j : arcsObj (pt true) (pt false) m ⟶ arcsObj (pt true) (pt false) n)
        (wL : List (ℕ × Bool)) (hb : permuteBy wL (endBands g a) = endBands g a)
        (y : ↥(PureBraidGroup (endBands g a ++ legsList (pt true) (pt false) n).length)),
        IsSplitting (cup false) j ∧ (∀ c ∈ wL, c.1 + 1 < 2 * (g + a)) ∧
        (∀ h : ℕ → Prop, (∀ i < 2 * g, h i) →
          (∀ i < 2 * g, h ((permuteBy wL (List.range (2 * (g + a)))).getD i 0)) →
          (∀ k < a, h (2 * (g + k)) ↔ h (2 * (g + k) + 1)) →
          (∀ k < a, h ((permuteBy wL (List.range (2 * (g + a)))).getD (2 * (g + k)) 0) ↔
            h ((permuteBy wL (List.range (2 * (g + a)))).getD (2 * (g + k) + 1) 0)) →
          ∀ p < 2 * (g + a), h p) ∧
        ∀ hW : IsPath (pairSigns (g + m)) WR (pairSigns g),
          capBody WR hW = ofList (pairSigns g) ◁ j ≫
            leafPlat rfl (platCups g a) y (platTop g a wL hb) fun i => framedCap (t i) := by
  obtain ⟨WR, hWR, σ, f, Z, U, cs₀, ls, ks₀, hst⟩ := exists_leafState hx
  obtain ⟨cs, ds, ks, h⟩ := hst.exists_split
  clear hst
  refine ⟨WR, hWR, ?_⟩
  obtain ⟨J, ts, w, hts, hw, hperm, hsign, ⟨N, j, hN, hj, hJ, hJj⟩, hWs⟩ := h.plat
  have hks := h.length_ks
  simp only [List.length_nil, Nat.add_zero, Nat.zero_add, List.nil_append] at hks hw hN hperm hsign
  simp only [leafWord, List.length_nil, Nat.zero_add, Nat.add_zero, hts] at hWs
  subst hN
  rw [hks] at hsign
  obtain ⟨t, rfl⟩ : ∃ t : Fin ds.length → ℤ, List.ofFn t = ts :=
    ⟨fun i => ts[i.1], List.ext_getElem (by simp [hts]) fun _ _ _ => by simp⟩
  let a := cs.length
  let n := ds.length
  -- the permutation of the ends
  let bot := Z ++ pairsList cs
  let top := U ++ pairsList ks
  let D := pairsList ds
  have hperm' : permuteBy w (bot ++ D) = top ++ D := by simpa [bot, top, D] using hperm
  have hbl : bot.length = 2 * (g + a) := by
    simp [bot, a, length_pairsList, h.length_Z]; omega
  have hnd : (bot ++ D).Nodup := by simpa [bot, D] using h.nodup
  obtain ⟨wL, hwL, hwLT⟩ := exists_permuteBy_eq
    ((List.perm_append_right_iff D).1 (hperm' ▸ (permuteBy_perm w (bot ++ D)).symm))
  rw [hbl] at hwL
  have hlift : ∀ {α : Type} (L R : List α), L.length = 2 * (g + a) →
      permuteBy wL (L ++ R) = permuteBy wL L ++ R := fun L R hL =>
    (permuteBy_append_of_lt (G := fun _ _ => 0) _ fun c hc => hL ▸ hwL c hc).1
  have hsame : ∀ {α : Type} (L : List α), L.length = 2 * (g + a + n) →
      permuteBy w L = permuteBy wL L := fun L hL => by
    refine permuteBy_congr_of_nodup hnd ?_ ?_
    · rw [hperm', hlift bot D hbl, hwLT]
    · simp [hL, hbl, D, n, length_pairsList]; omega
  let M' := pairSigns g ++ pairSigns a
  let M := M' ++ pairSigns n
  have hM' : M'.length = 2 * (g + a) := by simp [M', length_pairSigns]; omega
  have hM : M.length = 2 * (g + a + n) := by simp [M, M', length_pairSigns]; omega
  have hwM : permuteBy w M = M := hsign.trans (by
    simp [M, M', a, n, pairSigns_add])
  have hwLM : permuteBy wL M' = M' := by
    have e := hwM
    rw [hsame M hM, hlift M' _ hM'] at e
    exact List.append_cancel_right e
  have hb : permuteBy wL (endBands g a) = endBands g a := by
    rw [endBands_eq, ← map_permuteBy, hwLM]
  -- the pure braid
  let xw := w ++ undoCrossings wL
  have hw' : ∀ c ∈ w, c.1 + 1 < 2 * (g + a + n) := hw
  have hxw : ∀ c ∈ xw, c.1 + 1 < 2 * (g + a + n) := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact hw' c hc
    · simp only [undoCrossings, List.mem_map, List.mem_reverse] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      have := hwL d hd
      show d.1 + 1 < _
      omega
  have hpure : ∀ {α : Type} (L : List α), L.length = 2 * (g + a + n) → permuteBy xw L = L :=
    fun L hL => by rw [permuteBy_append, hsame L hL, permuteBy_undoCrossings]
  let K := (endBands g a ++ legsList (pt true) (pt false) n).length
  have hK : K = 2 * (g + a + n) := by simp [K, endBands, length_legsList]; omega
  have hpos : positions (braidWordOf K xw) = xw := positions_braidWordOf fun c hc => hK ▸ hxw c hc
  have hmem : BraidGroup.mk K (FreeGroup.mk (braidWordOf K xw)) ∈ PureBraidGroup K := by
    refine PureBraidGroup.mem_iff.2 (inv_eq_one.1 (Equiv.ext fun i => Fin.ext ?_))
    have e := permuteBy_positions_ofFn (braidWordOf K xw) fun i : Fin K => (i : ℕ)
    rw [hpos, hpure _ (List.length_ofFn.trans hK), List.ofFn_inj] at e
    exact (congrFun e i).symm
  refine ⟨a, n, t, j, wL, hb, ⟨_, hmem⟩, hj, hwL, ?_, fun hW => ?_⟩
  · -- every position is joined to an end
    intro q hq₁ hq₂ hq₃ hq₄ p hp
    classical
    have hZl := h.length_Z
    have hUl := h.length_U
    have hbn : bot.Nodup := (List.nodup_append.1 hnd).1
    let r : ℕ → Prop := fun z => z ∈ bot → q (bot.idxOf z)
    have hP : permuteBy wL (List.range (2 * (g + a))) = top.map bot.idxOf := by
      rw [← hwLT, map_permuteBy]
      refine congrArg _ (List.ext_getElem (by simp [hbl]) fun i h₁ h₂ => ?_)
      simp [hbn.idxOf_getElem]
    have hat : ∀ i z, top[i]? = some z →
        (permuteBy wL (List.range (2 * (g + a)))).getD i 0 = bot.idxOf z := fun i z e => by
      rw [hP, List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
    have hin : ∀ z ∈ top, z ∈ bot := fun z hz => by
      rw [← hwLT] at hz
      exact (permuteBy_perm wL bot).mem_iff.1 hz
    have hspan := h.spans r ?_ ?_ bot[p] (List.getElem_mem (hbl ▸ hp)) (List.getElem_mem _)
    · rwa [hbn.idxOf_getElem] at hspan
    · intro z hz hzb
      simp only [List.nil_append, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · refine hq₁ _ ?_
        rw [List.idxOf_append_of_mem hz, ← h.length_Z]
        exact List.idxOf_lt_length_iff.2 hz
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        rw [← hat i _ (by simp [top, List.getElem?_append, hi])]
        exact hq₂ i (h.length_U ▸ hi)
      · exact absurd rfl ((List.nodup_append.1 hnd).2.2 z hzb z hz)
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        have e := getElem?_pairsList cs k
        have hi : ∀ i (hi : i < bot.length), bot.idxOf bot[i] = i := fun i hi =>
          hbn.idxOf_getElem i hi
        obtain ⟨h₁, e₁⟩ : ∃ h₁ : 2 * (g + k) < bot.length, bot[2 * (g + k)] = cs[k].1 := by
          refine List.getElem?_eq_some_iff.1 ?_
          rw [List.getElem?_append_right (by omega), h.length_Z,
            show 2 * (g + k) - 2 * g = 2 * k by omega, e.1, List.getElem?_eq_getElem hk]
          rfl
        obtain ⟨h₂, e₂⟩ : ∃ h₂ : 2 * (g + k) + 1 < bot.length,
            bot[2 * (g + k) + 1] = cs[k].2 := by
          refine List.getElem?_eq_some_iff.1 ?_
          rw [List.getElem?_append_right (by omega), h.length_Z,
            show 2 * (g + k) + 1 - 2 * g = 2 * k + 1 by omega, e.2, List.getElem?_eq_getElem hk]
          rfl
        simp only [r, ← e₁, ← e₂, hi, List.getElem_mem, forall_const]
        exact hq₃ k hk
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        have e := getElem?_pairsList ks k
        have e₁ : top[2 * (g + k)]? = some ks[k].1 := by
          rw [List.getElem?_append_right (by omega), h.length_U,
            show 2 * (g + k) - 2 * g = 2 * k by omega, e.1, List.getElem?_eq_getElem hk]
          rfl
        have e₂ : top[2 * (g + k) + 1]? = some ks[k].2 := by
          rw [List.getElem?_append_right (by omega), h.length_U,
            show 2 * (g + k) + 1 - 2 * g = 2 * k + 1 by omega, e.2, List.getElem?_eq_getElem hk]
          rfl
        simp only [r, hin _ (List.mem_of_getElem? e₁), hin _ (List.mem_of_getElem? e₂),
          forall_const, ← hat _ _ e₁, ← hat _ _ e₂]
        exact hq₄ k (by omega)
  -- the word
  have hA₀ := (isPath_cupSlabs a).addLeft (S := RibbonCat.sig) (pairSigns g)
  rw [List.append_nil] at hA₀
  have hTw : IsPath (pairSigns n) (tailTwists (List.ofFn t)) (pairSigns n) := by
    simpa [n] using isPath_tailTwists (List.ofFn t)
  have hTK := hTw.append (isPath_capSlabs n)
  have hXp : IsPath M (crossingSlabs xw M) M := by
    have := isPath_crossingSlabs xw (M := M) fun c hc => hM ▸ hxw c hc
    rwa [hpure M hM] at this
  have hLp : IsPath M' (crossingSlabs wL M') M' := by
    have := isPath_crossingSlabs wL (M := M') fun c hc => hM' ▸ hwL c hc
    rwa [hwLM] at this
  have hKa : IsPath M' ((capSlabs a).map (Slab.addLeft (pairSigns g))) (pairSigns g) := by
    simpa [M'] using (isPath_capSlabs a).addLeft (S := RibbonCat.sig) (pairSigns g)
  let A := ((cupSlabs a).map (Slab.addLeft (pairSigns g))).map (Slab.addRight (pairSigns n))
  let T := (tailTwists (List.ofFn t) ++ capSlabs n).map (Slab.addLeft M')
  have hcross : SameHom M M (crossingSlabs w M)
      (crossingSlabs xw M ++ (crossingSlabs wL M').map (Slab.addRight (pairSigns n))) := by
    have hR : IsPath M ((crossingSlabs wL M').map (Slab.addRight (pairSigns n))) M :=
      hLp.addRight _
    have hl : IsPath M (crossingSlabs w M) M := by
      have := isPath_crossingSlabs w (M := M) fun c hc => hM ▸ hw' c hc
      rwa [hwM] at this
    have e := crossingSlabs_append_right (pairSigns n) wL M' fun c hc => hM' ▸ hwL c hc
    have hcat : crossingSlabs (xw ++ wL) M =
        crossingSlabs xw M ++ (crossingSlabs wL M').map (Slab.addRight (pairSigns n)) := by
      rw [crossingSlabs_append, hpure M hM, e.1]
    refine ⟨hl, hXp.append hR, (ofWord_congr hcat.symm (hXp.append hR) (hcat ▸ hXp.append hR)).trans
      ?_ |>.symm⟩
    refine ofWord_crossingSlabs_of_wordProd hM (fun c hc => ?_) hw' ?_ _ _
    · rcases List.mem_append.1 hc with hc | hc
      · exact hxw c hc
      · have := hwL c hc; omega
    · simp [xw, wordProd_append, wordProd_undoCrossings]
  have hslide : SameHom M M
      ((tailTwists (List.ofFn t)).map (Slab.addLeft M') ++ crossingSlabs xw M)
      (crossingSlabs xw M ++ (tailTwists (List.ofFn t)).map (Slab.addLeft M')) := by
    let ms : List (ℤ × Bool) := M'.map (fun s => (0, s)) ++
      (List.ofFn t).flatMap fun t => [(t, true), (0, false)]
    have hT := (sameHom_tailTwists (List.ofFn t)).addLeft M'
    rw [List.length_ofFn] at hT
    have hms : ms.map Prod.snd = M := by
      simp [ms, M, Function.comp_def, List.flatMap_def, n, pairSigns]
    have hmsl : ms.length = 2 * (g + a + n) := by
      rw [← hM, ← hms, List.length_map]
    have hcur : curlsWord Prod.snd Prod.fst ms = (curlsWord Prod.snd Prod.fst
        ((List.ofFn t).flatMap fun t => [((t, true) : ℤ × Bool), (0, false)])).map
          (Slab.addLeft M') := by
      rw [curlsWord_append, curlsWord_eq_nil Prod.snd (ms := M'.map _)
        fun c hc => by obtain ⟨s, -, rfl⟩ := List.mem_map.1 hc; rfl]
      simp [Function.comp_def]
    have hs := sameHom_curlsWord_crossingSlabs Prod.snd Prod.fst xw ms fun c hc =>
      hmsl ▸ hxw c hc
    rw [hpure ms hmsl, hms, hcur] at hs
    exact ((hT.append (SameHom.refl hXp)).trans hs).trans ((SameHom.refl hXp).append hT.symm)
  have hall : SameHom (pairSigns g ++ pairSigns m) (pairSigns g) WR
      ((((J.map (Slab.addLeft (pairSigns g)) ++ A) ++ crossingSlabs xw M) ++ T) ++
        (crossingSlabs wL M' ++ (capSlabs a).map (Slab.addLeft (pairSigns g)))) := by
    have hJ' := hJ.addLeft (S := RibbonCat.sig) (pairSigns g)
    have hKn : IsPath M ((capSlabs n).map (Slab.addLeft M')) M' := by
      simpa [M] using (isPath_capSlabs n).addLeft (S := RibbonCat.sig) M'
    have hK' := hKn.append hKa
    have hTw' : IsPath M ((tailTwists (List.ofFn t)).map (Slab.addLeft M')) M := hTw.addLeft M'
    have hR : IsPath M ((crossingSlabs wL M').map (Slab.addRight (pairSigns n))) M :=
      hLp.addRight _
    have hA : IsPath (pairSigns g ++ pairSigns n) A M := hA₀.addRight _
    have s₁ : SameHom (pairSigns g ++ pairSigns n) M
        ((tailTwists (List.ofFn t)).map (Slab.addLeft (pairSigns g)) ++ A)
        (A ++ (tailTwists (List.ofFn t)).map (Slab.addLeft M')) :=
      (SameHom.exchange hA₀ hTw).symm
    have s₂ : SameHom M M' (((crossingSlabs wL M').map (Slab.addRight (pairSigns n))) ++ T)
        (T ++ crossingSlabs wL M') := by
      have h := SameHom.exchange hLp hTK
      erw [Slab.addRight_nil, List.map_id] at h
      rwa [List.append_nil] at h
    have s₂' : SameHom M M
        ((tailTwists (List.ofFn t)).map (Slab.addLeft M') ++
          (crossingSlabs wL M').map (Slab.addRight (pairSigns n)))
        ((crossingSlabs wL M').map (Slab.addRight (pairSigns n)) ++
          (tailTwists (List.ofFn t)).map (Slab.addLeft M')) := (SameHom.exchange hLp hTw).symm
    have c₁ := (((SameHom.refl hJ').append s₁).append hcross).append (SameHom.refl hK')
    have c₁' := (((SameHom.refl hJ').append (SameHom.refl hA)).append
      (hslide.append (SameHom.refl hR))).append (SameHom.refl hK')
    have c₂ := (((SameHom.refl hJ').append (SameHom.refl hA)).append
      ((SameHom.refl hXp).append s₂')).append (SameHom.refl hK')
    have c₃ := (((SameHom.refl hJ').append (SameHom.refl hA)).append (SameHom.refl hXp)).append
      (s₂.append (SameHom.refl hKa))
    have hWs' : SameHom (pairSigns g ++ pairSigns m) (pairSigns g) WR
        (J.map (Slab.addLeft (pairSigns g)) ++
          ((tailTwists (List.ofFn t)).map (Slab.addLeft (pairSigns g)) ++
          (A ++ (crossingSlabs w M ++
            ((capSlabs n).map (Slab.addLeft M') ++
              (capSlabs a).map (Slab.addLeft (pairSigns g))))))) := by
      have eA : (cupSlabs a).map (Slab.addLeft (pairSigns g) ∘ Slab.addRight (pairSigns n)) =
          A := by
        simp only [A, List.map_map]; rfl
      have eC : (capSlabs (a + n)).map (Slab.addLeft (pairSigns g)) =
          (capSlabs n).map (Slab.addLeft M') ++ (capSlabs a).map (Slab.addLeft (pairSigns g)) := by
        rw [capSlabs_add, List.map_append, List.map_map, Slab.addLeft_comp_addLeft]
      rw [← pairSigns_add]
      simp only [a, n] at eA eC
      rw [eA, eC, show pairSigns 0 = [] from rfl, List.append_nil] at hWs
      simpa only [M, M', a, List.append_assoc] using hWs
    simp only [T, List.map_append, List.append_assoc] at c₁ c₁' c₂ c₃ ⊢
    exact (((hWs'.trans c₁).trans c₁').trans c₂).trans c₃
  -- the morphism
  have pJ := hJ.addLeft (S := RibbonCat.sig) (pairSigns g)
  have pA : IsPath (pairSigns g ++ pairSigns n) A M := hA₀.addRight _
  have pT : IsPath M T (M' ++ []) := hTK.addLeft (S := RibbonCat.sig) M'
  have c₀ : IsPath (S := RibbonCat.sig) (M' ++ []) [] M' := List.append_nil _
  have pP := hLp.append hKa
  have eW : ∀ {v v' : List Bool} (e : v = v') (h₁ : IsPath v WR (pairSigns g))
      (h₂ : IsPath v' WR (pairSigns g)),
      eqToHom (congrArg ofList e) ≫ ofWord WR h₂ = ofWord WR h₁ := by
    rintro v _ rfl h₁ h₂; simp
  rw [capBody]
  refine (congrArg (_ ≫ ·) (eW (pairSigns_add g m).symm hall.left hW)).trans ?_
  refine (congrArg (_ ≫ ·) ((hall.eq hall.left (((((pJ.append pA).append hXp).append pT).append
    c₀).append pP |> fun q => by simpa using q)).trans (ofWord_congr (by simp) _
    (((((pJ.append pA).append hXp).append pT).append c₀).append pP)))).trans ?_
  rw [ofWord_append ((((pJ.append pA).append hXp).append pT).append c₀) pP,
    ofWord_append (((pJ.append pA).append hXp).append pT) c₀,
    ofWord_append ((pJ.append pA).append hXp) pT, ofWord_append (pJ.append pA) hXp,
    ofWord_append pJ pA, ofWord_map_addLeft _ hJ pJ, ofWord_map_addRight _ hA₀ pA,
    ofWord_map_addLeft _ hTK pT, ofWord_twists_capSlabs n t hTK, hJj, ofWord_platCups g a hA₀,
    ofWord_crossingSlabs_eq_wordMap (fun c hc => hM ▸ hxw c hc) (hpure M hM) hXp,
    ofWord_platTop g a (fun c hc => hM' ▸ hwL c hc) hwLM hb pP,
    show ofWord [] c₀ = (ρ_ (ofList M')).hom from rfl, leafPlat]
  have hhom : (legsIso (pt true) (pt false) n).hom =
      eqToHom ((prodList_legsList _ _ n).trans (arcsObj_eq_ofList n)) ≫ (arcsIso n).inv := by
    rw [legsIso_hom, arcsIso_inv, eqToHom_trans]
  have hinv : (legsIso (pt true) (pt false) n).inv = (arcsIso n).hom ≫
      eqToHom ((prodList_legsList _ _ n).trans (arcsObj_eq_ofList n)).symm := by
    rw [legsIso_inv, arcsIso_hom, eqToHom_trans]
  rw [hhom, hinv, appendIso_hom, appendIso_inv,
    show braidMap _ rfl ⟨_, hmem⟩ = _ from bandsHom_mk _ rfl _ hmem, hpos]
  have key : ∀ {L L' : List RibbonCat} (_ : L' = L) {Z Am Pm An Pn Y E R : RibbonCat}
      (am : Am ≅ Pm) (j : Am ⟶ An) (an : An ≅ Pn) (ι : Z ⟶ E) (τ : E ⟶ Z)
      (κ : An ⟶ 𝟙_ RibbonCat) (h₁ : E = Y) (h₂ : Y ⊗ Pn = prodList L')
      (h₃ : prodList L' = Y ⊗ Pn) (h₄ : R = Pn) (h₅ : E ⊗ R = prodList L)
      (h₆ : prodList L = E ⊗ R) (h₇ : Y = E),
      Z ◁ am.hom ≫ (((((Z ◁ (am.inv ≫ j ≫ an.hom)) ≫ (ι ≫ eqToHom h₁) ▷ Pn) ≫
        eqToHom h₂ ≫ wordMap xw L' ≫ eqToHom h₃) ≫ Y ◁ (an.inv ≫ κ)) ≫ (ρ_ Y).hom) ≫
          eqToHom h₇ ≫ τ =
        Z ◁ j ≫ (ι ⊗ₘ an.hom ≫ eqToHom h₄.symm) ≫ eqToHom h₅ ≫ wordMap xw L ≫ eqToHom h₆ ≫
          (τ ⊗ₘ (eqToHom h₄ ≫ an.inv) ≫ κ) ≫ (ρ_ Z).hom := by
    intro L L' hL Z Am Pm An Pn Y E R am j an ι τ κ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    subst hL h₁ h₄
    simp [tensorHom_def']
  exact key (by rw [endBands_eq, legsList_eq_map]; simp [M, M', List.map_append])
    (arcsIso m) j (arcsIso n) (platCups g a) (platTop g a wL hb)
    (capsList fun i => framedCap (t i)) _ _ _ _ _ _ _

end FiniteTypeFoundations

end
