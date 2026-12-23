/-
The values of cutting a word of slabs open at its points.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.CutOpen
import Canon.Lemmas.BorderedKnot.Invariance.Topology.Linked
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# Cut values at the points of a word

A closed word of slabs is cut open at each of its points.  Along a strand the value changes only
by curls and by turning the two ends round, so the points with a given value respect the word.

## Main definitions

* `BorderedKnot.CutEnds`, `BorderedKnot.EndsEquiv`: morphisms from two ends, up to curls and turns.
* `BorderedKnot.HasCutValue`: the value at a point of a word.

## Main results

* `BorderedKnot.respectsSlab_hasCutValue`: the points with one value respect every slab.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat TangleB TangleB.RibbonCat

namespace BorderedKnot

/-- A morphism from two ends to the unit. -/
structure CutEnds where
  /-- The label of the left end. -/
  left : Bool
  /-- The label of the right end. -/
  right : Bool
  /-- The morphism. -/
  hom : pt left ⊗ pt right ⟶ 𝟙_ RibbonCat

/-- A curl on the left end, or a turn of the two ends round one another. -/
inductive EndsStep : CutEnds → CutEnds → Prop
  /-- a curl on the left end -/
  | curl (a b : Bool) (G : pt a ⊗ pt b ⟶ 𝟙_ RibbonCat) :
      EndsStep ⟨a, b, G⟩ ⟨a, b, (twistPt a).hom ▷ pt b ≫ G⟩
  /-- the ends turn round one another -/
  | turn (a b : Bool) (G : pt b ⊗ pt a ⟶ 𝟙_ RibbonCat) :
      EndsStep ⟨b, a, G⟩ ⟨a, b, (β_ (pt a) (pt b)).hom ≫ G⟩

/-- Morphisms from two ends that differ by curls and turns. -/
def EndsEquiv : CutEnds → CutEnds → Prop := Relation.EqvGen EndsStep

/-- Equal morphisms differ by nothing. -/
theorem EndsEquiv.refl (E : CutEnds) : EndsEquiv E E := Relation.EqvGen.refl _

/-- Equal morphisms are equivalent. -/
theorem endsEquiv_of_eq {E F : CutEnds} (h : E = F) : EndsEquiv E F := h ▸ EndsEquiv.refl E

/-- The relation is symmetric. -/
theorem EndsEquiv.symm {E F : CutEnds} (h : EndsEquiv E F) : EndsEquiv F E :=
  Relation.EqvGen.symm _ _ h

/-- The relation is transitive. -/
theorem EndsEquiv.trans {E F G : CutEnds} (h : EndsEquiv E F) (h' : EndsEquiv F G) :
    EndsEquiv E G :=
  Relation.EqvGen.trans _ _ _ h h'

/-- The inverse of a curl on the left end also keeps the class. -/
theorem endsEquiv_curl_inv (a b : Bool) (G : pt a ⊗ pt b ⟶ 𝟙_ RibbonCat) :
    EndsEquiv ⟨a, b, (twistPt a).inv ▷ pt b ≫ G⟩ ⟨a, b, G⟩ := by
  have h := EndsStep.curl a b ((twistPt a).inv ▷ pt b ≫ G)
  rw [hom_inv_whiskerRight_assoc] at h
  exact .rel _ _ h

/-- The inverse turn also keeps the class. -/
theorem endsEquiv_turn_inv (a b : Bool) (G : pt b ⊗ pt a ⟶ 𝟙_ RibbonCat) :
    EndsEquiv ⟨a, b, (β_ (pt b) (pt a)).inv ≫ G⟩ ⟨b, a, G⟩ := by
  have h := EndsStep.turn b a ((β_ (pt b) (pt a)).inv ≫ G)
  rw [Iso.hom_inv_id_assoc] at h
  exact .rel _ _ h

/-- Cutting open at the point after `x` on the line `x ++ a :: y`. -/
noncomputable def cutEndsAt (x : List Bool) (a : Bool) (y : List Bool)
    (L : ofList [] ⟶ ofList (x ++ a :: y)) (H : ofList (x ++ a :: y) ⟶ ofList []) : CutEnds :=
  ⟨a, !a, cutOpen (cap a) (show 𝟙_ RibbonCat ⟶ ofList x ⊗ (pt a ⊗ ofList y) from L)
    (show ofList x ⊗ (pt a ⊗ ofList y) ⟶ 𝟙_ RibbonCat from H)⟩

/-- The value at the point `i` of the line above `k` slabs. -/
def HasCutValue (W : List (Slab RibbonCat.sig)) (G : CutEnds) (k i : ℕ) : Prop :=
  ∃ (x : List Bool) (a : Bool) (y : List Bool) (h₁ : IsPath [] (W.take k) (x ++ a :: y))
    (h₂ : IsPath (x ++ a :: y) (W.drop k) []),
      x.length = i ∧ EndsEquiv (cutEndsAt x a y (ofWord _ h₁) (ofWord _ h₂)) G

/-- The value at a point may be read off any splitting of the word there. -/
theorem hasCutValue_iff {p q : List (Slab RibbonCat.sig)} {x y : List Bool} {a : Bool}
    (h₁ : IsPath [] p (x ++ a :: y)) (h₂ : IsPath (x ++ a :: y) q []) (G : CutEnds) :
    HasCutValue (p ++ q) G p.length x.length ↔
      EndsEquiv (cutEndsAt x a y (ofWord _ h₁) (ofWord _ h₂)) G := by
  constructor
  · rintro ⟨x', a', y', k₁, k₂, hx, h⟩
    have k₁' : IsPath [] p (x' ++ a' :: y') := by simpa using k₁
    have e := isPath_tgt_unique h₁ k₁'
    obtain ⟨rfl, e'⟩ := List.append_inj e hx.symm
    obtain ⟨rfl, rfl⟩ : a = a' ∧ y = y' := by simpa using e'
    have e₁ : ofWord _ k₁ = ofWord _ h₁ := ofWord_congr (by simp) k₁ h₁
    have e₂ : ofWord _ k₂ = ofWord _ h₂ := ofWord_congr (by simp) k₂ h₂
    rwa [e₁, e₂] at h
  · intro h
    have k₁ : IsPath [] ((p ++ q).take p.length) (x ++ a :: y) := by simpa using h₁
    have k₂ : IsPath (x ++ a :: y) ((p ++ q).drop p.length) [] := by simpa using h₂
    refine ⟨x, a, y, k₁, k₂, rfl, ?_⟩
    rwa [ofWord_congr (by simp) k₁ h₁, ofWord_congr (by simp) k₂ h₂]

/-- Splittings with equivalent values give points that have the same values. -/
theorem hasCutValue_congr {p q p' q' : List (Slab RibbonCat.sig)} {x y x' y' : List Bool}
    {a a' : Bool} {W : List (Slab RibbonCat.sig)} {k k' i i' : ℕ}
    (h₁ : IsPath [] p (x ++ a :: y)) (h₂ : IsPath (x ++ a :: y) q [])
    (h₁' : IsPath [] p' (x' ++ a' :: y')) (h₂' : IsPath (x' ++ a' :: y') q' [])
    (hW : W = p ++ q) (hW' : W = p' ++ q') (hk : p.length = k) (hk' : p'.length = k')
    (hi : x.length = i) (hi' : x'.length = i')
    (h : EndsEquiv (cutEndsAt x a y (ofWord _ h₁) (ofWord _ h₂))
      (cutEndsAt x' a' y' (ofWord _ h₁') (ofWord _ h₂'))) (G : CutEnds) :
    HasCutValue W G k i ↔ HasCutValue W G k' i' := by
  subst hk hk' hi hi'
  calc HasCutValue W G p.length x.length ↔ _ := by rw [hW]; exact hasCutValue_iff h₁ h₂ G
    _ ↔ _ := ⟨fun e => h.symm.trans e, fun e => h.trans e⟩
    _ ↔ HasCutValue W G p'.length x'.length := by rw [hW']; exact (hasCutValue_iff h₁' h₂' G).symm

/-! ### The morphisms of slabs -/

/-- A piece to the right of a point does not change its value. -/
theorem hasCutValue_passive_right (p q : List (Slab RibbonCat.sig)) (x : List Bool) (a : Bool)
    (s : Slab RibbonCat.sig) (hp : IsPath [] p (x ++ a :: s.src))
    (hq : IsPath (x ++ a :: s.tgt) q []) (G : CutEnds) :
    HasCutValue (p ++ (s.addLeft [a]).addLeft x :: q) G p.length x.length ↔
      HasCutValue (p ++ (s.addLeft [a]).addLeft x :: q) G (p.length + 1) x.length := by
  have hs : IsPath s.src [s] s.tgt := ⟨rfl, rfl⟩
  have hs' : IsPath (x ++ a :: s.src) [(s.addLeft [a]).addLeft x] (x ++ a :: s.tgt) :=
    (hs.addLeft [a]).addLeft x
  refine hasCutValue_congr hp (hs'.append hq) (hp.append hs') hq rfl (by simp) rfl (by simp) rfl
    rfl ?_ G
  refine EndsEquiv.symm ?_
  have e : ofWord _ hs' = (show ofList (x ++ a :: s.src) ⟶ ofList (x ++ a :: s.tgt) from
      ofList x ◁ pt a ◁ (ofWord _ hs : ofList s.src ⟶ ofList s.tgt)) := rfl
  have h := cutOpen_slide_right (cap a) (x := ofList x)
    (show 𝟙_ RibbonCat ⟶ ofList x ⊗ (pt a ⊗ ofList s.src) from ofWord p hp)
    (ofWord _ hs : ofList s.src ⟶ ofList s.tgt)
    (show ofList x ⊗ (pt a ⊗ ofList s.tgt) ⟶ 𝟙_ RibbonCat from ofWord q hq)
  exact endsEquiv_of_eq (congrArg (CutEnds.mk a (!a)) h)

/-- A piece to the left of a point does not change its value. -/
theorem hasCutValue_passive_left (p q : List (Slab RibbonCat.sig)) (a : Bool) (y : List Bool)
    (s : Slab RibbonCat.sig) (hp : IsPath [] p (s.src ++ a :: y))
    (hq : IsPath (s.tgt ++ a :: y) q []) (G : CutEnds) :
    HasCutValue (p ++ s.addRight (a :: y) :: q) G p.length s.src.length ↔
      HasCutValue (p ++ s.addRight (a :: y) :: q) G (p.length + 1) s.tgt.length := by
  have hs : IsPath s.src [s] s.tgt := ⟨rfl, rfl⟩
  have hs' : IsPath (s.src ++ a :: y) [s.addRight (a :: y)] (s.tgt ++ a :: y) :=
    hs.addRight (a :: y)
  refine hasCutValue_congr hp (hs'.append hq) (hp.append hs') hq rfl (by simp) rfl (by simp) rfl
    rfl ?_ G
  refine EndsEquiv.symm ?_
  have h := cutOpen_slide_left (cap a)
    (show 𝟙_ RibbonCat ⟶ ofList s.src ⊗ (pt a ⊗ ofList y) from ofWord p hp)
    (ofWord _ hs : ofList s.src ⟶ ofList s.tgt)
    (show ofList s.tgt ⊗ (pt a ⊗ ofList y) ⟶ 𝟙_ RibbonCat from ofWord q hq)
  exact endsEquiv_of_eq (congrArg (CutEnds.mk a (!a)) h)

/-- The slab of a crossing between two parts of a word, the strand at the point leaving to the
right. -/
theorem cutEndsAt_crossing (pos : Bool) (L R : List Bool) (a t : Bool)
    {P Q : List (Slab RibbonCat.sig)} (hP : IsPath [] P (L ++ a :: t :: R))
    (hQ : IsPath ((L ++ [t]) ++ a :: R) Q [])
    (h : IsPath (L ++ a :: t :: R) [(⟨L, .box (pos, a, t), R⟩ : Slab RibbonCat.sig)]
      ((L ++ [t]) ++ a :: R)) :
    cutEndsAt L a (t :: R) (ofWord P hP) (ofWord _ (h.append hQ)) =
      cutEndsAt (L ++ [t]) a R (ofWord _ (hP.append h)) (ofWord Q hQ) := by
  have hom : ∀ (Lp : 𝟙_ RibbonCat ⟶ ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R))),
      (Lp ≫ show ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R)) ⟶
        (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) from ofWord _ h) =
      bif pos then Lp ⊗≫ ofList L ◁ (β_ (pt a) (pt t)).hom ▷ ofList R ⊗≫
          𝟙 ((ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R))
      else Lp ⊗≫ ofList L ◁ (β_ (pt t) (pt a)).inv ▷ ofList R ⊗≫
          𝟙 ((ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R)) := by
    intro Lp
    rw [braiding_pt_pt, braiding_pt_pt]
    induction Lp using MonoidalQuotient.hom_induction with | _ g =>
    induction g using Autonomous.WordCat.hom_induction with | _ W =>
    cases pos <;> simp only [monoidalComp, cond_true, cond_false] <;>
    exact congrArg proj.map (homMk_congr (by
      simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
        Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]))
  have hom' : ∀ (H : (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) ⟶ 𝟙_ RibbonCat),
      ((show ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R)) ⟶
        (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) from ofWord _ h) ≫ H) =
      bif pos then 𝟙 _ ⊗≫ ofList L ◁ (β_ (pt a) (pt t)).hom ▷ ofList R ⊗≫ H
      else 𝟙 _ ⊗≫ ofList L ◁ (β_ (pt t) (pt a)).inv ▷ ofList R ⊗≫ H := by
    intro H
    rw [braiding_pt_pt, braiding_pt_pt]
    induction H using MonoidalQuotient.hom_induction with | _ g =>
    induction g using Autonomous.WordCat.hom_induction with | _ W =>
    cases pos <;> simp only [monoidalComp, cond_true, cond_false] <;>
    exact congrArg proj.map (homMk_congr (by
      simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
        Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]))
  refine congrArg (CutEnds.mk a (!a)) (Eq.symm ?_)
  show cutOpen (cap a) (x := ofList L ⊗ pt t) (y := ofList R)
      ((show 𝟙_ RibbonCat ⟶ ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R)) from ofWord P hP) ≫
        (show ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R)) ⟶
          (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) from ofWord _ h))
      (show (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) ⟶ 𝟙_ RibbonCat from ofWord Q hQ) =
    cutOpen (cap a) (x := ofList L) (y := pt t ⊗ ofList R)
      (show 𝟙_ RibbonCat ⟶ ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R)) from ofWord P hP)
      ((show ofList L ⊗ (pt a ⊗ (pt t ⊗ ofList R)) ⟶
          (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) from ofWord _ h) ≫
        (show (ofList L ⊗ pt t) ⊗ (pt a ⊗ ofList R) ⟶ 𝟙_ RibbonCat from ofWord Q hQ))
  rw [hom, hom']
  cases pos
  · exact cutOpen_crossing' (cap a) twistApp (fun f => twistApp_naturality f) twistApp_unit
      twistApp_tensor rightAdjointMate_twistApp _ _
  · exact cutOpen_crossing (cap a) _ _

/-- The strand at a point leaves a crossing to the right. -/
theorem hasCutValue_crossing_right (p q : List (Slab RibbonCat.sig)) (pos : Bool)
    (L R : List Bool) (a t : Bool) (hp : IsPath [] p (L ++ a :: t :: R))
    (hq : IsPath ((L ++ [t]) ++ a :: R) q []) (G : CutEnds) :
    HasCutValue (p ++ ⟨L, .box (pos, a, t), R⟩ :: q) G p.length L.length ↔
      HasCutValue (p ++ ⟨L, .box (pos, a, t), R⟩ :: q) G (p.length + 1) (L.length + 1) := by
  have h : IsPath (L ++ a :: t :: R) [(⟨L, .box (pos, a, t), R⟩ : Slab RibbonCat.sig)]
      ((L ++ [t]) ++ a :: R) := ⟨rfl, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  refine hasCutValue_congr hp (h.append hq) (hp.append h) hq rfl (by simp) rfl (by simp) rfl
    (by simp) ?_ G
  rw [cutEndsAt_crossing pos L R a t hp hq h]
  exact EndsEquiv.refl _

/-- The strand at a point leaves a crossing to the left. -/
theorem hasCutValue_crossing_left (p q : List (Slab RibbonCat.sig)) (pos : Bool)
    (L R : List Bool) (t a : Bool) (hp : IsPath [] p ((L ++ [t]) ++ a :: R))
    (hq : IsPath (L ++ a :: t :: R) q []) (G : CutEnds) :
    HasCutValue (p ++ ⟨L, .box (pos, t, a), R⟩ :: q) G p.length (L.length + 1) ↔
      HasCutValue (p ++ ⟨L, .box (pos, t, a), R⟩ :: q) G (p.length + 1) L.length := by
  have h : IsPath ((L ++ [t]) ++ a :: R) [(⟨L, .box (pos, t, a), R⟩ : Slab RibbonCat.sig)]
      (L ++ a :: t :: R) := ⟨by simp [Slab.src, Gen.dom], rfl⟩
  have h' : IsPath (L ++ a :: t :: R) [(⟨L, .box (!pos, a, t), R⟩ : Slab RibbonCat.sig)]
      ((L ++ [t]) ++ a :: R) := ⟨rfl, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  refine hasCutValue_congr hp (h.append hq) (hp.append h) hq rfl (by simp) rfl (by simp)
    (by simp) rfl ?_ G
  have key := cutEndsAt_crossing (!pos) L R a t (hp.append h) (h.append hq) h'
  have cancel : ∀ (v : List Bool) (b c d : Bool) (hv : IsPath v
      [(⟨L, .box (b, c, d), R⟩ : Slab RibbonCat.sig), ⟨L, .box (!b, d, c), R⟩] v),
      ofWord _ hv = 𝟙 (ofList v) := by
    intro v b c d hv
    obtain rfl : v = L ++ ([c, d] ++ R) := hv.1
    have h2 : IsPath [c, d]
        [(⟨[], .box (b, c, d), []⟩ : Slab RibbonCat.sig), ⟨[], .box (!b, d, c), []⟩] [c, d] :=
      ⟨rfl, rfl, rfl⟩
    have e : ofWord _ h2 = 𝟙 (ofList [c, d]) := by
      have hh : proj.map (Diag.cross b c d ≫ Diag.cross (!b) d c) = proj.map (𝟙 _) :=
        MonoidalQuotient.functor_map_eq (RibbonCat.Rel.inv b c d)
      refine Eq.trans ?_ (hh.trans (proj.map_id _))
      exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.gen]))
    have h3 : IsPath (L ++ ([c, d] ++ R))
        (([(⟨[], .box (b, c, d), []⟩ : Slab RibbonCat.sig),
          ⟨[], .box (!b, d, c), []⟩]).map (Slab.addLeft L ∘ Slab.addRight R))
        (L ++ ([c, d] ++ R)) := by simpa [Slab.addLeft, Slab.addRight] using hv
    rw [ofWord_congr (by simp [Slab.addLeft, Slab.addRight]) hv h3, ofWord_map L R h2 h3, e]
    simp
    rfl
  have k₁ : IsPath ((L ++ [t]) ++ a :: R) [(⟨L, .box (pos, t, a), R⟩ : Slab RibbonCat.sig),
      ⟨L, .box (!pos, a, t), R⟩] ((L ++ [t]) ++ a :: R) := h.append h'
  have k₂ : IsPath (L ++ a :: t :: R) [(⟨L, .box (!pos, a, t), R⟩ : Slab RibbonCat.sig),
      ⟨L, .box (!!pos, t, a), R⟩] (L ++ a :: t :: R) := by simpa using h'.append h
  have e₁ : ofWord _ ((hp.append h).append h') = ofWord _ hp := by
    calc _ = ofWord _ (hp.append k₁) := ofWord_congr (by simp) _ _
      _ = ofWord _ hp ≫ ofWord _ k₁ := rfl
      _ = _ := by rw [cancel]; exact Category.comp_id _
  have e₂ : ofWord _ (h'.append (h.append hq)) = ofWord _ hq := by
    calc _ = ofWord _ ((h'.append h).append hq) := ofWord_congr (by simp) _ _
      _ = ofWord _ (h'.append h) ≫ ofWord _ hq := rfl
      _ = ofWord _ k₂ ≫ ofWord _ hq := by rw [ofWord_congr (by simp) (h'.append h) k₂]
      _ = _ := by rw [cancel]; exact Category.id_comp _
  rw [e₁, e₂] at key
  exact key ▸ EndsEquiv.refl _

/-- The two ends of a cup. -/
theorem hasCutValue_cup (p q : List (Slab RibbonCat.sig)) (L R : List Bool) (a : Bool)
    (hp : IsPath [] p (L ++ R)) (hq : IsPath (L ++ a :: (!a) :: R) q []) (G : CutEnds) :
    HasCutValue (p ++ ⟨L, .cup a, R⟩ :: q) G (p.length + 1) L.length ↔
      HasCutValue (p ++ ⟨L, .cup a, R⟩ :: q) G (p.length + 1) (L.length + 1) := by
  have h : IsPath (L ++ R) [(⟨L, .cup a, R⟩ : Slab RibbonCat.sig)] (L ++ a :: (!a) :: R) :=
    ⟨rfl, rfl⟩
  have hq' : IsPath ((L ++ [a]) ++ (!a) :: R) q [] := by simpa using hq
  have h' : IsPath (L ++ R) [(⟨L, .cup a, R⟩ : Slab RibbonCat.sig)]
      ((L ++ [a]) ++ (!a) :: R) := ⟨rfl, by simp [IsPath, Slab.tgt, Gen.cod]⟩
  refine hasCutValue_congr (hp.append h) hq (hp.append h') hq' (by simp) (by simp) (by simp)
    (by simp) rfl (by simp) ?_ G
  let Lp : 𝟙_ RibbonCat ⟶ ofList L ⊗ ofList R := ofWord p hp
  let H : ofList L ⊗ (pt a ⊗ pt (!a) ⊗ ofList R) ⟶ 𝟙_ RibbonCat := ofWord q hq
  let H' : (ofList L ⊗ pt a) ⊗ (pt (!a) ⊗ ofList R) ⟶ 𝟙_ RibbonCat := ofWord q hq'
  have e₁ : (show 𝟙_ RibbonCat ⟶ ofList L ⊗ (pt a ⊗ (pt (!a) ⊗ ofList R)) from
      ofWord _ (hp.append h)) =
      Lp ⊗≫ ofList L ◁ cup a ▷ ofList R ⊗≫
        𝟙 (ofList L ⊗ (pt a ⊗ pt (!a) ⊗ ofList R)) := by
    simp only [monoidalComp, Lp]
    exact congrArg proj.map (homMk_congr (by
      simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
        Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]))
  have e₂ : (show 𝟙_ RibbonCat ⟶ (ofList L ⊗ pt a) ⊗ (pt (!a) ⊗ ofList R) from
      ofWord _ (hp.append h')) =
      Lp ⊗≫ ofList L ◁ cup a ▷ ofList R ⊗≫
        𝟙 ((ofList L ⊗ pt a) ⊗ (pt (!a) ⊗ ofList R)) := by
    simp only [monoidalComp, Lp]
    exact congrArg proj.map (homMk_congr (by
      simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
        Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]))
  have e₃ : H = 𝟙 _ ⊗≫ H' := by
    simp only [monoidalComp, H, H']
    exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.ofEq, Word.whiskerRight]))
  let _ := pairing a
  have hz : 𝟙 (pt (!a)) ⊗≫ pt (!a) ◁ cup a ⊗≫ cap a ▷ pt (!a) ⊗≫ 𝟙 (pt (!a)) =
      𝟙 (pt (!a)) := by
    have z := ExactPairing.coevaluation_evaluation (pt a) (pt (!a))
    calc _ = (ρ_ _).inv ≫ (pt (!a) ◁ cup a ≫ (α_ _ _ _).inv ≫ cap a ▷ pt (!a)) ≫ (λ_ _).hom := by
          monoidal
      _ = (ρ_ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom := by rw [← z]; rfl
      _ = _ := by simp
  have hl := cutOpen_cup (cap a) (cup a) hz Lp H
  have hr := cutOpen_cup_right (cap' a) (cup a) Lp H'
  have hK : 𝟙 (pt a) ⊗≫ pt a ◁ cup a ⊗≫ (β_ (pt a) (pt a)).hom ▷ pt (!a) ⊗≫
      pt a ◁ cap' a ⊗≫ 𝟙 (pt a) = (twistPt a).hom := by
    rw [braiding_pt_pt]
    simp only [monoidalComp]
    exact congrArg proj.map (homMk_congr (by
      cases a <;> simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen,
        Slab.addLeft, Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk, Diag.pt]))
  rw [hK, BraidedCategory.braiding_naturality_right, Category.assoc] at hr
  have hl' : cutEndsAt L a ((!a) :: R) (ofWord _ (hp.append h)) (ofWord q hq) =
      ⟨a, !a, 𝟙 _ ⊗≫ (pt a ⊗ pt (!a)) ◁ Lp ⊗≫
        (β_ (pt a ⊗ pt (!a)) (ofList L)).hom ▷ ofList R ⊗≫ H'⟩ := by
    refine congrArg (CutEnds.mk a (!a)) ?_
    refine (congrArg (fun f => cutOpen (cap a) f H) e₁).trans (hl.trans ?_)
    rw [e₃]
    monoidal
  refine (endsEquiv_of_eq hl').trans ?_
  refine ((Relation.EqvGen.rel _ _ (EndsStep.curl a (!a) _)).trans _ _ _
    (Relation.EqvGen.rel _ _ (EndsStep.turn (!a) a _))).trans _ _ _ ?_
  have hr' : cutOpen (cap' a) (x := ofList L ⊗ pt a) (y := ofList R)
      (show 𝟙_ RibbonCat ⟶ (ofList L ⊗ pt a) ⊗ (pt (!a) ⊗ ofList R) from
        ofWord _ (hp.append h')) H' = _ := (congrArg (fun f => cutOpen (cap' a) f H') e₂).trans hr
  rw [← hr']
  cases a <;> exact EndsEquiv.refl _

/-- The two ends of a cap. -/
theorem hasCutValue_cap (p q : List (Slab RibbonCat.sig)) (L R : List Bool) (a : Bool)
    (hp : IsPath [] p (L ++ (!a) :: a :: R)) (hq : IsPath (L ++ R) q []) (G : CutEnds) :
    HasCutValue (p ++ ⟨L, .cap a, R⟩ :: q) G p.length L.length ↔
      HasCutValue (p ++ ⟨L, .cap a, R⟩ :: q) G p.length (L.length + 1) := by
  have h : IsPath (L ++ (!a) :: a :: R) [(⟨L, .cap a, R⟩ : Slab RibbonCat.sig)] (L ++ R) :=
    ⟨rfl, rfl⟩
  have hp' : IsPath [] p ((L ++ [!a]) ++ a :: R) := by simpa using hp
  have h' : IsPath ((L ++ [!a]) ++ a :: R) [(⟨L, .cap a, R⟩ : Slab RibbonCat.sig)] (L ++ R) :=
    ⟨by simp [Slab.src, Gen.dom], rfl⟩
  refine hasCutValue_congr hp (h.append hq) hp' (h'.append hq) (by simp) (by simp) rfl rfl rfl
    (by simp) ?_ G
  let H : ofList L ⊗ ofList R ⟶ 𝟙_ RibbonCat := ofWord q hq
  let Lp : 𝟙_ RibbonCat ⟶ (ofList L ⊗ pt (!a)) ⊗ (pt a ⊗ ofList R) := ofWord p hp'
  have e₁ : (show (ofList L ⊗ pt (!a)) ⊗ (pt a ⊗ ofList R) ⟶ 𝟙_ RibbonCat from
      ofWord _ (h'.append hq)) = 𝟙 _ ⊗≫ ofList L ◁ cap a ▷ ofList R ⊗≫ H := by
    simp only [monoidalComp, H]
    exact congrArg proj.map (homMk_congr (by
      simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
        Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]))
  have e₂ : (show ofList L ⊗ (pt (!a) ⊗ (pt a ⊗ ofList R)) ⟶ 𝟙_ RibbonCat from
      ofWord _ (h.append hq)) =
      𝟙 (ofList L ⊗ (pt (!a) ⊗ pt a ⊗ ofList R)) ⊗≫ ofList L ◁ cap a ▷ ofList R ⊗≫ H := by
    simp only [monoidalComp, H]
    exact congrArg proj.map (homMk_congr (by
      simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
        Slab.addRight, pt, ofList, MonoidalQuotient.as, Obj.as, Obj.mk]))
  have e₃ : (show 𝟙_ RibbonCat ⟶ ofList L ⊗ (pt (!a) ⊗ (pt a ⊗ ofList R)) from ofWord p hp) =
      Lp ⊗≫ 𝟙 (ofList L ⊗ (pt (!a) ⊗ (pt a ⊗ ofList R))) := by
    simp only [monoidalComp, Lp]
    exact congrArg proj.map (homMk_congr (by simp [Word.comp, Word.ofEq, Word.whiskerRight]))
  have hv : (β_ (pt a) (pt (!a))).hom ≫ cap a = (twistPt a).inv ▷ pt (!a) ≫ cap' a := by
    rw [cap'_eq, inv_hom_whiskerRight_assoc]
  have hc := cutOpen_cap (cap a) (cap' a) (twistPt a).inv hv Lp H
  refine EndsEquiv.symm ?_
  have hl : cutEndsAt (L ++ [!a]) a R (ofWord p hp') (ofWord _ (h'.append hq)) =
      ⟨a, !a, ((twistPt a).inv ▷ pt (!a) ≫ (β_ (pt (!a)) (pt a)).inv) ≫
        cutOpen (cap' a) (x := ofList L) (y := pt a ⊗ ofList R) (Lp ⊗≫ 𝟙 _)
          (𝟙 (ofList L ⊗ (pt (!a) ⊗ pt a ⊗ ofList R)) ⊗≫ ofList L ◁ cap a ▷ ofList R ⊗≫ H)⟩ := by
    refine congrArg (CutEnds.mk a (!a)) ?_
    exact (congrArg (fun f => cutOpen (cap a) (x := ofList L ⊗ pt (!a)) (y := ofList R) Lp f)
      e₁).trans hc
  rw [hl, ← e₂, ← e₃, Category.assoc]
  refine (endsEquiv_curl_inv a (!a) _).trans ((endsEquiv_turn_inv a (!a) _).trans ?_)
  cases a <;> exact EndsEquiv.refl _

/-- **The points with one value respect every slab.** -/
theorem respectsSlab_hasCutValue {W : List (Slab RibbonCat.sig)} (hW : IsPath [] W [])
    (G : CutEnds) (k : ℕ) (s : Slab RibbonCat.sig) (hs : W[k]? = some s) :
    RespectsSlab (HasCutValue W G) k s := by
  obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨p, q, rfl, rfl⟩ : ∃ p q, W = p ++ s :: q ∧ p.length = k := by
    refine ⟨W.take k, W.drop (k + 1), ?_, List.length_take_of_le hk.le⟩
    rw [← hget, List.getElem_cons_drop hk, List.take_append_drop]
  obtain ⟨l, hp, hsrc, hq⟩ := isPath_append_iff.1 hW
  subst hsrc
  obtain ⟨L, g, R⟩ := s
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨x, a, y, rfl, rfl⟩ : ∃ x a y, L = x ++ a :: y ∧ x.length = i :=
      ⟨L.take i, L[i], L.drop (i + 1), by simp [List.getElem_cons_drop hi],
        List.length_take_of_le (le_of_lt hi)⟩
    have := hasCutValue_passive_right p q x a ⟨y, g, R⟩
      (by simpa [Slab.src] using hp) (by simpa [Slab.tgt] using hq) G
    simpa [Slab.addLeft] using this
  · obtain ⟨x, a, y, rfl, rfl⟩ : ∃ x a y, R = x ++ a :: y ∧ x.length = i :=
      ⟨R.take i, R[i], R.drop (i + 1), by simp [List.getElem_cons_drop hi],
        List.length_take_of_le (le_of_lt hi)⟩
    have := hasCutValue_passive_left p q a y ⟨L, g, x⟩
      (by simpa [Slab.src] using hp) (by simpa [Slab.tgt] using hq) G
    simpa [Slab.addRight, Slab.src, Slab.tgt, Nat.add_assoc] using this
  · rcases g with ⟨pos, c, d⟩ | c | c
    · exact ⟨hasCutValue_crossing_right p q pos L R c d (by simpa [Slab.src, Gen.dom] using hp)
        (by simpa [Slab.tgt, Gen.cod] using hq) G,
        hasCutValue_crossing_left p q pos L R c d (by simpa [Slab.src, Gen.dom] using hp)
        (by simpa [Slab.tgt, Gen.cod] using hq) G⟩
    · exact hasCutValue_cup p q L R c (by simpa [Slab.src, Gen.dom] using hp)
        (by simpa [Slab.tgt, Gen.cod] using hq) G
    · exact hasCutValue_cap p q L R c (by simpa [Slab.src, Gen.dom] using hp)
        (by simpa [Slab.tgt, Gen.cod] using hq) G

end BorderedKnot
