/-
Moves of pairs at merged states and their reduction to merged cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Class
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.RunCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairsCarried
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Unique.Scanned

/-!
# Moves of pairs reduce to merged cells

A move of pairs pushes and pulls by cells of runs of pairs, and it keeps the linkage of colours,
so a merging of one of its states merges the other.  Carried along it those cells become, between
planar loops, cells of runs of pairs of single colours, which are merged cells.  So pushes and
pulls along moves of pairs reduce to merged cells.

## Main results

* `Push.IsPairMove.linked_iff`: a move of pairs keeps linkage.
* `Push.IsMergeBase.reduces_pairMove`: pushes and pulls along moves of pairs reduce.
* `Push.IsPairMove.reduces`: to merged cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}

/-- A move of pairs keeps the colours and all pairs, and adds only pairs of single colours. -/
theorem IsPairMove.pairs_mem {T : TailMove D q r} (hT : IsPairMove D T) :
    ∃ e : r = q, (e ▸ T).map.toFun = id ∧ (∀ x ∈ (e ▸ T).source, x ∈ (e ▸ T).target) ∧
      ∀ x ∈ (e ▸ T).target, x ∈ (e ▸ T).source ∨ x.1 = x.2 := by
  induction hT with
  | @loop q c ps =>
    refine ⟨rfl, rfl, fun x hx => List.mem_cons_of_mem _ hx, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr rfl
    · exact .inl hx
  | @reorder q a b c d ps =>
    refine ⟨rfl, rfl, fun x hx => ?_, fun x hx => .inl ?_⟩ <;>
    · change x ∈ _ :: _ :: _ at hx ⊢
      simp only [List.mem_cons] at hx ⊢
      exact or_left_comm.1 hx
  | @behind q r T _ ih =>
    obtain ⟨e, hf, h₁, h₂⟩ := ih
    subst e
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change Forest.behindFun T.map.toFun = id
      rw [show T.map.toFun = id from hf]
      funext i
      cases i using Fin.cases <;> rfl
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨y, h₁ y hy, rfl⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (h₂ y hy).imp (fun h => List.mem_map.2 ⟨y, h, rfl⟩) (congrArg Fin.succ)
  | @cons q r T a b _ ih =>
    obtain ⟨e, hf, h₁, h₂⟩ := ih
    subst e
    have hab : (T.map.toFun a, T.map.toFun b) = (a, b) := by
      rw [show T.map.toFun = id from hf]
      rfl
    refine ⟨rfl, hf, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons.2 (.inl hab.symm)
      · exact List.mem_cons_of_mem _ (h₁ x hx)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl (List.mem_cons.2 (.inl hab))
      · exact (h₂ x hx).imp_left fun h => List.mem_cons_of_mem _ h

/-- **A move of pairs keeps linkage.** -/
theorem IsPairMove.linked_iff {T : TailMove D q q} (hT : IsPairMove D T) (a b : Fin q) :
    (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b ↔
      (⟨q, PUnit.unit, T.target⟩ : State.{u} []).Linked a b := by
  obtain ⟨_, -, h₁, h₂⟩ := hT.pairs_mem
  constructor
  · intro h
    induction h with
    | rel x y h => exact .rel x y (h₁ _ h)
    | refl x => exact .refl x
    | symm x y _ ih => exact ih.symm x y
    | trans x y z _ _ ih ih' => exact ih.trans x y z ih'
  · intro h
    induction h with
    | rel x y h =>
      rcases h₂ _ h with h | h'
      · exact .rel x y h
      · obtain rfl : x = y := h'
        exact .refl _
    | refl x => exact .refl x
    | symm x y _ ih => exact ih.symm x y
    | trans x y z _ _ ih ih' => exact ih.trans x y z ih'

/-- The images of the pairs of a move of pairs are of single colours on both sides or neither. -/
theorem IsPairMove.merged_iff {T : TailMove D q q} (hT : IsPairMove D T) (f : Fin q → Fin r) :
    (∀ x ∈ T.source, f x.1 = f x.2) ↔ ∀ x ∈ T.target, f x.1 = f x.2 := by
  obtain ⟨_, -, h₁, h₂⟩ := hT.pairs_mem
  refine ⟨fun h x hx => ?_, fun h x hx => h x (h₁ x hx)⟩
  rcases h₂ x hx with hx | hx
  · exact h x hx
  · exact congrArg f hx

variable {hR : D.IsRibbon} {h : D.RigidityLaw}

section Reduce

variable {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop}
  (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (htr : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
include hb hB hu htr hj ha

/-- The push of a good map is, up to a planar loop, forward. -/
theorem DropMove.IsGood.exists_forward_push {M : DropMove D q r} (hM : M.IsGood)
    (ps : List (Fin q × Fin q)) :
    ∃ w, IsPlanar D (⟨r, PUnit.unit, M.map.mapPairs ps⟩ : State.{u} []) w ∧
      Forward D (⟨q, PUnit.unit, ps⟩ : State.{u} []) ⟨r, PUnit.unit, M.map.mapPairs ps⟩
        M.map.toFun (M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps ≫ w) := by
  obtain ⟨⟨f₁, F₁, c₁⟩, h₁, d₁⟩ := M
  obtain ⟨z, hz⟩ := exists_forward.{w, v, u₁, u} (D := D) f₁ ps
  obtain ⟨⟨⟨f₂, F₂, c₂⟩, h₂, d₂⟩, g₂, e, eσ⟩ := hz.exists_isGood hB hu htr hj ha
  change f₂ = f₁ at e
  subst f₂
  obtain rfl := eq_of_heq (Sigma.mk.inj eσ).2
  obtain ⟨w, hw, e'⟩ := agree hb hM.natural g₂.natural hM.back g₂.back hB hu ha hM.births g₂.births
    ps (L := ([] : List PUnit.{u + 1})) PUnit.unit
  exact ⟨w, hw, e' ▸ hz⟩

omit hb hB hu htr hj ha in
/-- A merging of one side of a move of pairs merges the other, once forward. -/
theorem IsPairMove.isMerging {T : TailMove D q q} (hT : IsPairMove D T)
    {ps ps' : List (Fin q × Fin q)} (hs : T.source = ps ∧ T.target = ps' ∨
      T.source = ps' ∧ T.target = ps) {f : Fin q → Fin r} {qs : List (Fin r × Fin r)}
    {J : (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
      (⟨r, PUnit.unit, qs⟩ : State.{u} []).value D}
    (hJ : IsMerging D (⟨q, PUnit.unit, ps⟩ : State.{u} []) ⟨r, PUnit.unit, qs⟩ f J)
    {J' : (⟨q, PUnit.unit, ps'⟩ : State.{u} []).value D ⟶
      (⟨r, PUnit.unit, ps'.map fun x => (f x.1, f x.2)⟩ : State.{u} []).value D}
    (hJ' : Forward D (⟨q, PUnit.unit, ps'⟩ : State.{u} [])
      ⟨r, PUnit.unit, ps'.map fun x => (f x.1, f x.2)⟩ f J') :
    IsMerging D (⟨q, PUnit.unit, ps'⟩ : State.{u} [])
      ⟨r, PUnit.unit, ps'.map fun x => (f x.1, f x.2)⟩ f J' := by
  have hp : ∀ x ∈ ps, f x.1 = f x.2 := fun x hx =>
    hJ.merged (f x.1, f x.2) (by
      change _ ∈ qs
      rw [show qs = ps.map fun x => (f x.1, f x.2) from hJ.forward.pairs_eq]
      exact List.mem_map.2 ⟨x, hx, rfl⟩)
  refine ⟨hJ', ?_, ?_, hJ.surjective⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hT.merged_iff f).1 hp y hy
    · exact (hT.merged_iff f).2 hp y hy
  · intro a b h
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hT.linked_iff a b).1 (hJ.linked a b h)
    · exact (hT.linked_iff a b).2 (hJ.linked a b h)

variable (hN : IsHeadNatural D)
  (hplanar : ∀ {m : State.{u} []} {z : m.value D ⟶ m.value D}, m.IsMerged → IsPlanar D m z →
    W m m z)
  (hruns : ∀ {p : ℕ} {l l' : List (Fin p)} {f : pairsRun D (loopsOf l) ⟶ pairsRun D (loopsOf l')},
    IsRunCell D l l' f →
      W ⟨p, PUnit.unit, loopsOf l⟩ ⟨p, PUnit.unit, loopsOf l'⟩ (runCell f))
include hN hplanar hruns

omit hb hB hu htr hj ha hplanar in
/-- At merged states cells of runs of pairs are in the class. -/
theorem IsPairRun.mem_of_isMerged {p : ℕ} {ps ps' : List (Fin p × Fin p)}
    {f : pairsRun D ps ⟶ pairsRun D ps'} (hf : IsPairRun D f)
    (hm : (⟨p, PUnit.unit, ps⟩ : State.{u} []).IsMerged)
    (hm' : (⟨p, PUnit.unit, ps'⟩ : State.{u} []).IsMerged) :
    W ⟨p, PUnit.unit, ps⟩ ⟨p, PUnit.unit, ps'⟩ (runCell f) := by
  obtain ⟨l, hl⟩ := hm.exists_colours
  obtain ⟨l', hl'⟩ := hm'.exists_colours
  change List (Fin p) at l l'
  obtain rfl : ps = loopsOf l := hl
  obtain rfl : ps' = loopsOf l' := hl'
  exact hruns (hf.isRunCell hN)

/-- **Pushes and pulls along moves of pairs reduce**, once cells of runs of pairs of single colours
are in the class. -/
theorem IsMergeBase.reduces_pairMove (hW : IsMergeBase.{w, v, u₁, u} D W) {T : TailMove D q r}
    (hT : IsPairMove D T) :
    Reduces D W (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit) ∧
      Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit) := by
  obtain ⟨e₀, _⟩ := hT.pairs_mem
  subst e₀
  obtain ⟨f₀, g₀, hf₀, hg₀, ef, eg⟩ := hT.exists_runCells.{w, v, u₁, u} hN
  rw [← TailMove.pushAt_rfl, ← TailMove.pullAt_rfl, ef, eg]
  constructor
  · obtain ⟨m, f, J, hJ⟩ := exists_isMerging.{w, v, u₁, u} D ⟨r, PUnit.unit, T.source⟩
    obtain ⟨M, hM, hf, eσ⟩ := hJ.forward.exists_isGood hB hu htr hj ha
    obtain ⟨p, ⟨⟩, qs⟩ := m
    change DropMove D r p at M
    change M.map.toFun = f at hf
    subst hf
    obtain rfl : qs = M.map.mapPairs T.source := congrArg Sigma.fst eσ
    obtain rfl : J = M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit T.source :=
      eq_of_heq (Sigma.ext_iff.1 eσ).2
    obtain ⟨w, hw, hJ'⟩ := hM.exists_forward_push hb hB hu htr hj ha T.target
    have hmg := hT.isMerging (.inl ⟨rfl, rfl⟩) hJ hJ'
    obtain ⟨f', hf', k⟩ := hf₀.exists_carried (M := M) hb hM.natural
    obtain ⟨p₁, p₂, h₁, h₂, k⟩ := k (L := ([] : List PUnit.{u + 1})) PUnit.unit
    refine ⟨_, _, _, _, _, _, p₁ ≫ runCell f' ≫ p₂ ≫ w, hJ, hmg,
      hW.comp (hplanar hJ.merged h₁) (hW.comp (hf'.mem_of_isMerged hN hruns hJ.merged hmg.merged)
        (hW.comp (hplanar hmg.merged h₂) (hplanar hmg.merged hw))), ?_⟩
    exact (reassoc_of% k) w
  · obtain ⟨m, f, J, hJ⟩ := exists_isMerging.{w, v, u₁, u} D ⟨r, PUnit.unit, T.target⟩
    obtain ⟨M, hM, hf, eσ⟩ := hJ.forward.exists_isGood hB hu htr hj ha
    obtain ⟨p, ⟨⟩, qs⟩ := m
    change DropMove D r p at M
    change M.map.toFun = f at hf
    subst hf
    obtain rfl : qs = M.map.mapPairs T.target := congrArg Sigma.fst eσ
    obtain rfl : J = M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit T.target :=
      eq_of_heq (Sigma.ext_iff.1 eσ).2
    obtain ⟨w, hw, hJ'⟩ := hM.exists_forward_push hb hB hu htr hj ha T.source
    have hmg := hT.isMerging (.inr ⟨rfl, rfl⟩) hJ hJ'
    obtain ⟨g', hg', k⟩ := hg₀.exists_carried (M := M) hb hM.natural
    obtain ⟨p₁, p₂, h₁, h₂, k⟩ := k (L := ([] : List PUnit.{u + 1})) PUnit.unit
    refine ⟨_, _, _, _, _, _, p₁ ≫ runCell g' ≫ p₂ ≫ w, hJ, hmg,
      hW.comp (hplanar hJ.merged h₁) (hW.comp (hg'.mem_of_isMerged hN hruns hJ.merged hmg.merged)
        (hW.comp (hplanar hmg.merged h₂) (hplanar hmg.merged hw))), ?_⟩
    exact (reassoc_of% k) w

omit hplanar hruns

include hb hB hu htr hj ha hN in
/-- **Pushes and pulls along moves of pairs reduce to merged cells.** -/
theorem IsPairMove.reduces
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
    (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
    (hl : HasLayerLaws.{w, v, u₁, u} D) (he : HasEndsLaws.{w, v, u₁, u} D)
    (hspan : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)),
      (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
          (componentFront h q g ps) ≤
        (componentTwists D hR g).map
          (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)))
    (hrt : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
      (.transpose D hs.length []) (bouquetColours (a :: b :: hs)))
    (hjo : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
      (.join D hs.length []) (bouquetColours (a :: b :: hs)))
    {T : TailMove D q r} (hp : IsPairMove D T) :
    Reduces D (IsMergedCell D h (IsStandardCell D hR))
        (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit) ∧
      Reduces D (IsMergedCell D h (IsStandardCell D hR))
        (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit) :=
  IsMergeBase.reduces_pairMove hb hB hu htr hj ha hN
    (fun hm hz => hz.isMergedCell hl he hnat hinv hsame hspan hm)
    (fun hf => hf.isMergedCell hinv hN hP htr hT hnat hsame)
    (isMergeBase_mergedCell hl he hB hu hb htr hj ha hnat hsame hspan hrt hjo) hp

end Reduce

end BordismPresentation.Push
