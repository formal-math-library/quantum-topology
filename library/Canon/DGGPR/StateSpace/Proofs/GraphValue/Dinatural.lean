import Canon.DGGPR.StateSpace.Proofs.GraphValue.CouponNaturality
import Canon.Lyubashenko.Proofs.Bichrome.CutPresentation

/-!
# The values of an opened word factor through the legs of the coend

The morphisms of an opened word with a colour for each red cycle are dinatural in the labels of all
cycles, and so factor through the structure morphisms of the coend on the pairs below the word.

## Main results

* `DGGPR.exists_bottomLegs_comp_cycleWord`: one morphism gives the values for all labels.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.ColourSplit Lyubashenko.Bichrome Lyubashenko.Contraction

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C]

theorem mk_comp_congr {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp

variable [MonoidalCategory C]

/-- The tensor product of a list of morphisms. -/
def arrowProd : List (Arrow C) → Arrow C
  | [] => Arrow.mk (𝟙 (𝟙_ C))
  | f :: l => Arrow.mk (f.hom ⊗ₘ (arrowProd l).hom)

theorem mk_tensorListMap {α : Type*} {f g : α → C} (η : ∀ a, f a ⟶ g a) : ∀ l : List α,
    Arrow.mk (tensorListMap η l) = arrowProd (l.map fun a => Arrow.mk (η a))
  | [] => rfl
  | a :: l => congrArg (fun h : Arrow C => Arrow.mk ((Arrow.mk (η a)).hom ⊗ₘ h.hom))
      (mk_tensorListMap η l)

variable [RigidCategory C]

/-- A morphism on one end of a line is its tensor product with identities. -/
theorem mk_eval_arrowS {a b : TangleEnd C} (f : endObject _root_.id a ⟶ endObject _root_.id b)
    [BraidedCategory C] [Canon.RibbonCategory C]
    (r : List (TangleEnd C)) : ∀ l : List (TangleEnd C),
    Arrow.mk ((arrowS l r f).eval _root_.id boxMap) =
      arrowProd ((l.map fun c => Arrow.mk (𝟙 (endObject _root_.id c))) ++
        Arrow.mk f :: r.map fun c => Arrow.mk (𝟙 (endObject _root_.id c)))
  | [] => by
    have h : Arrow.mk (𝟙 (lineObj r)) =
        arrowProd (r.map fun c => Arrow.mk (𝟙 (endObject _root_.id c))) := by
      rw [← mk_tensorListMap, tensorListMap_id]
    have e : (arrowS [] r f).eval _root_.id boxMap = f ⊗ₘ 𝟙 (lineObj r) := by
      have key : ∀ {A B R : C} (f : A ⟶ B), (A ◁ (λ_ R).inv ≫ (α_ A (𝟙_ C) R).inv) ≫
          (f ▷ 𝟙_ C) ▷ R ≫ (α_ B (𝟙_ C) R).hom ≫ B ◁ (λ_ R).hom = f ⊗ₘ 𝟙 R := by
        intros
        monoidal
      exact (padEnds_nil _root_.id r (arrow f)).trans (key f)
    rw [e]
    exact congrArg (fun h : Arrow C => Arrow.mk (f ⊗ₘ h.hom)) h
  | c :: l => by
    have e : (arrowS (c :: l) r f).eval _root_.id boxMap =
        𝟙 (endObject _root_.id c) ⊗ₘ (arrowS l r f).eval _root_.id boxMap :=
      (padEnds_cons _root_.id c l r (arrow f)).trans (id_tensorHom _ _).symm
    rw [e]
    exact congrArg (fun h : Arrow C => Arrow.mk (𝟙 (endObject _root_.id c) ⊗ₘ h.hom))
      (mk_eval_arrowS f r l)

theorem redPairs_eq_flatMap {κ : Type*} : ∀ cs : List κ,
    redPairs cs = cs.flatMap fun c => [(c, false), (c, true)]
  | [] => rfl
  | c :: cs => by simp [redPairs, redPairs_eq_flatMap cs]

theorem redPairs_injective {κ : Type*} : ∀ {cs cs' : List κ}, redPairs cs = redPairs cs' → cs = cs'
  | [], [], _ => rfl
  | c :: cs, c' :: cs', h => by
    simp only [redPairs, List.cons.injEq, Prod.mk.injEq, and_true] at h
    rw [h.1, redPairs_injective h.2.2]

variable {n : ℕ}

/-- Morphisms of the label on the line below an opened word. -/
theorem mk_biMap_cycleLine (T : Fin n → C ⥤ C) {Y Y' Z Z' : C} (f : Y' ⟶ Y) (g : Z ⟶ Z') (V : C) :
    Arrow.mk (biMap (labels T) f g (cycleLine n V)) =
      arrowProd (((List.ofFn T).flatMap fun P : C ⥤ C =>
        [Arrow.mk (rightAdjointMate (P.map f)), Arrow.mk (P.map g)]) ++
        [Arrow.mk (𝟙 V)]) := by
  refine (mk_tensorListMap _ _).trans (congrArg arrowProd ?_)
  rw [cycleLine, redPairs_eq_flatMap, List.map_append, List.map_flatMap]
  refine congrArg₂ (· ++ ·) ?_ rfl
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  rfl

theorem flatMap_const {Y Y' Z Z' : C} (f : Y' ⟶ Y) (g : Z ⟶ Z') : ∀ cs : List C,
    (cs.map (Functor.const C).obj).flatMap (fun P : C ⥤ C =>
        [Arrow.mk (rightAdjointMate (P.map f)), Arrow.mk (P.map g)]) =
      (redPairs cs).map fun c => Arrow.mk (𝟙 (endObject _root_.id c))
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, List.flatMap_cons, flatMap_const f g cs]
    exact congrArg (fun h : (cᘁ : C) ⟶ cᘁ => Arrow.mk h :: Arrow.mk (𝟙 c) :: _) rightAdjointMate_id

section Word

variable [BraidedCategory C] [Canon.RibbonCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
  {V : C} (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)])

open RibbonDiagramB.OtherBridge in
/-- The morphism of an opened word with the labels `X` of the cycles. -/
abbrev cycleValue (X : Fin n → C) :
    lineObj (redPairs (List.ofFn X) ++ [(V, true)]) ⟶ lineObj [((V, true) : TangleEnd C)] :=
  (forgetWord (filledWord i X V W)).eval _root_.id boxMap

open RibbonDiagramB.OtherBridge in
/-- The morphism of an opened word, when the labels depend on an object. -/
theorem mk_cycleValue (T : Fin n → C ⥤ C) (Y : C) :
    Arrow.mk (cycleValue i W fun k => (T k).obj Y) =
      Arrow.mk (biWord (labels T) (labelBox T i) Y W.isPath) := by
  have key : ∀ {s s' t t' : List (TangleEnd C)} {w w' : List (Sl C)} (_ : s = s') (_ : t = t')
      (_ : w = w') (h : IsPath s w t) (h' : IsPath s' w' t'),
      Arrow.mk (evalPath _root_.id boxMap w h) = Arrow.mk (evalPath _root_.id boxMap w' h') := by
    rintro s _ t _ w _ rfl rfl rfl _ _
    rfl
  have e : biWord (labels T) (labelBox T i) Y W.isPath = _ :=
    evalPath_mapColours _root_.id ((labels T).obj Y) boxMap
      (fun {_ _} x => fillBox i (fun k => (T k).obj Y) x) W.isPath
  rw [e]
  erw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  refine key ?_ rfl (slices_forget_bracketWord (W.mapColours _ _)) _ _
  rw [List.map_append, map_redPairs, List.map_ofFn]
  rfl

variable [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] {i W}

/-- **The morphism of an opened word is dinatural in the label of each cycle.** -/
theorem mk_biMap_comp_biWord (hi : TensorCat.IsDinaturalDual (𝟭 C) i) (hW : IsCycleWord V W)
    {T : Fin n → C ⥤ C} {j : Fin n} (hj : T j = 𝟭 C)
    (hT : ∀ k ≠ j, ∃ X, T k = (Functor.const C).obj X) {A B : C} (g : A ⟶ B) :
    Arrow.mk (biMap (labels T) g (𝟙 A) (cycleLine n V) ≫
        biWord (labels T) (labelBox T i) A W.isPath) =
      Arrow.mk (biMap (labels T) (𝟙 B) g (cycleLine n V) ≫
        biWord (labels T) (labelBox T i) B W.isPath) := by
  have hadd : ∀ {Y Z : C} (f g : Y ⟶ Z), (labels T).map (f + g) (.inr j) =
      (labels T).map f (.inr j) + (labels T).map g (.inr j) := by
    have key : ∀ P : C ⥤ C, P = 𝟭 C → ∀ {Y Z : C} (f g : Y ⟶ Z),
        P.map (f + g) = P.map f + P.map g := by
      rintro _ rfl Y Z f g
      rfl
    exact fun {_ _} f g => key _ hj f g
  have hne : ∀ {Y Z : C} (f g : Y ⟶ Z) (c : C ⊕ Fin n), c ≠ .inr j →
      (labels T).map f c = (labels T).map g c := by
    intro Y Z f g c hc
    obtain X | k := c
    · rfl
    · obtain ⟨X, hX⟩ := hT k fun e => hc (by rw [e])
      have key : ∀ P : C ⥤ C, P = (Functor.const C).obj X → P.map f = P.map g := by
        rintro _ rfl
        rfl
      exact key _ hX
  -- the pair of the label
  obtain ⟨l, r, hlr⟩ := List.append_of_mem
    (List.mem_ofFn.2 ⟨j, rfl⟩ : (Sum.inr j : C ⊕ Fin n) ∈ List.ofFn Sum.inr)
  have hnd : (l ++ Sum.inr j :: r).Nodup := hlr ▸ List.nodup_ofFn.2 Sum.inr_injective
  have hmem : ∀ (L : List (C ⊕ Fin n)) (a : TangleEnd (C ⊕ Fin n)), a ∈ redPairs L → a.1 ∈ L := by
    intro L a ha
    rw [redPairs_eq_flatMap, List.mem_flatMap] at ha
    obtain ⟨c, hc, ha⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain rfl | rfl := ha <;> exact hc
  have hl : ∀ a ∈ redPairs l, a.1 ≠ Sum.inr j := fun a ha e =>
    List.disjoint_of_nodup_append hnd (e ▸ hmem l a ha) List.mem_cons_self
  have hr : ∀ a ∈ redPairs r ++ [(.inl V, true)], a.1 ≠ Sum.inr j := fun a ha e => by
    obtain ha | ha := List.mem_append.1 ha
    · exact (List.nodup_cons.1 hnd.of_append_right).1 (e ▸ hmem r a ha)
    · obtain rfl := List.mem_singleton.1 ha
      exact absurd e Sum.inl_ne_inr
  have hline : cycleLine n V = redPairs l ++ (Sum.inr j, false) :: (Sum.inr j, true) ::
      (redPairs r ++ [(.inl V, true)]) := by
    rw [cycleLine, hlr, redPairs_append]
    simp [redPairs]
  have main : ∀ L : List (TangleEnd (C ⊕ Fin n)), L = redPairs l ++ (Sum.inr j, false) ::
      (Sum.inr j, true) :: (redPairs r ++ [(.inl V, true)]) →
      ∀ h : IsPath L W.slices [(.inl V, true)], (∀ b, ∀ Us ∈ chains (Sum.inr j) W.slices,
        IsChain (constPattern (Sum.inr j) b L) W.slices Us →
        AgreeAtCoupons (Sum.inr j) (constPattern (Sum.inr j) b L) W.slices Us →
          Us = constChain (Sum.inr j) b W.slices) →
      Arrow.mk (biMap (labels T) g (𝟙 A) L ≫ biWord (labels T) (labelBox T i) A h) =
        Arrow.mk (biMap (labels T) (𝟙 B) g L ≫ biWord (labels T) (labelBox T i) B h) := by
    rintro _ rfl h hconst
    have e := biMap_comp_biWord hadd hne (isDinaturalCoupon_labels T hi) g h hl hr (by simp)
      (lineIdem_labelBox hadd hne hi A B) hconst
    rw [biMap_labels T (s := [(.inl V, true)]) (by simp) (𝟙 A) g,
      biMap_labels T (s := [(.inl V, true)]) (by simp) g (𝟙 B), ← Category.assoc,
      ← Category.assoc] at e
    have e' := congrArg Arrow.mk e
    rwa [Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_comp_eqToHom] at e'
  exact main _ hline W.isPath fun b => hW j b

/-- Values on closed lines that close the morphisms of an opened word are dinatural in the label of
every pair. -/
theorem isPairsDinatural_of_closeEnd (hi : TensorCat.IsDinaturalDual (𝟭 C) i)
    (hW : IsCycleWord V W) {K : Val C}
    (hK : ∀ X : Fin n → C, K ((redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)]) =
      closeEnd (cycleValue i W X)) : IsPairsDinatural n [] [(V, true), (V, false)] K := by
  intro cs cs' hlen A B g
  -- the labels as functors of the one at the pair
  let L : List (C ⥤ C) := cs.map (Functor.const C).obj ++ 𝟭 C :: cs'.map (Functor.const C).obj
  have hL : L.length = n := by simpa [L] using hlen
  let T : Fin n → C ⥤ C := fun k => L[k.1]'(hL ▸ k.2)
  have hT : List.ofFn T = L := List.ext_getElem (by simp [hL]) (by simp [T])
  let j : Fin n := ⟨cs.length, by omega⟩
  have hj : T j = 𝟭 C := by simp [T, L, j]
  have hT' : ∀ k ≠ j, ∃ X, T k = (Functor.const C).obj X := by
    intro k hk
    have hk' : k.1 < n := k.2
    rcases lt_or_gt_of_ne (fun e : k.1 = cs.length => hk (Fin.ext e)) with h | h
    · exact ⟨cs[k.1], by simp [T, L, List.getElem_append_left, h]⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
      refine ⟨cs'[m]'(by omega), ?_⟩
      simp [T, L, hm, List.getElem_append, Nat.add_assoc]
  have hofFn : ∀ Y, List.ofFn (fun k => (T k).obj Y) = cs ++ Y :: cs' := by
    intro Y
    have h : List.ofFn (fun k => (T k).obj Y) = (List.ofFn T).map fun P => P.obj Y := by
      rw [List.map_ofFn]
      rfl
    rw [h, hT]
    simp [L, Function.comp_def]
  have value : ∀ (x : Sl C) (Y : C)
      (ht : redPairs (List.ofFn fun k => (T k).obj Y) ++ [(V, true)] = x.tgt),
      pullW [x.whisker [] [(V, false)]] K (x.src ++ [(V, false)]) =
        closeEnd (x.eval _root_.id boxMap ≫ eqToHom (congrArg lineObj ht.symm) ≫
          cycleValue i W fun k => (T k).obj Y) := by
    intro x Y ht
    have key : ∀ (t : List (TangleEnd C))
        (ht : redPairs (List.ofFn fun k => (T k).obj Y) ++ [(V, true)] = t),
        K (t ++ [(V, false)]) = closeEnd (eqToHom (congrArg lineObj ht.symm) ≫
          cycleValue i W fun k => (T k).obj Y) := by
      rintro _ rfl
      exact (hK _).trans (congrArg closeEnd (Category.id_comp _).symm)
    let d : SlicedTangle C (Box C) x.src x.tgt := ⟨[x], rfl, rfl⟩
    have hd : d.eval _root_.id boxMap = x.eval _root_.id boxMap := by
      simp [d, SlicedTangle.eval, evalPath]
    refine (pullW_of_isPath (d.whiskerRight [(V, false)]).isPath K).trans ?_
    rw [key _ ht, ← hd]
    refine Eq.trans ?_ (closeEnd_comp _ _).symm
    exact congrArg (· ≫ _) (eval_whiskerRight _root_.id boxMap d [(V, false)])
  let up : Sl C := upS (redPairs cs ++ [(B, false)]) (redPairs cs' ++ [(V, true)]) g
  let down : Sl C := downS (redPairs cs) ((A, true) :: (redPairs cs' ++ [(V, true)])) g
  have hup : Arrow.mk (up.eval _root_.id boxMap) =
      Arrow.mk (biMap (labels T) (𝟙 B) g (cycleLine n V)) := by
    refine (mk_eval_arrowS (a := (A, true)) (b := (B, true)) g _ _).trans ?_
    rw [mk_biMap_cycleLine, hT]
    refine congrArg arrowProd ?_
    rw [List.flatMap_append, List.flatMap_cons, flatMap_const, flatMap_const]
    simp
    exact ⟨rfl, rfl, rfl⟩
  have hdown : Arrow.mk (down.eval _root_.id boxMap) =
      Arrow.mk (biMap (labels T) g (𝟙 A) (cycleLine n V)) := by
    refine (mk_eval_arrowS (a := (B, false)) (b := (A, false)) (rightAdjointMate g) _ _).trans ?_
    rw [mk_biMap_cycleLine, hT]
    refine congrArg arrowProd ?_
    rw [List.flatMap_append, List.flatMap_cons, flatMap_const, flatMap_const]
    simp
    exact ⟨rfl, rfl, rfl⟩
  have tup : redPairs (List.ofFn fun k => (T k).obj B) ++ [(V, true)] = up.tgt := by
    rw [hofFn, redPairs_append]
    simp [up, redPairs]
  have tdown : redPairs (List.ofFn fun k => (T k).obj A) ++ [(V, true)] = down.tgt := by
    rw [hofFn, redPairs_append]
    simp [down, redPairs]
  have vup := value up B tup
  have vdown := value down A tdown
  have close : ∀ {s s' : List (TangleEnd C)} (_ : s = s')
      {f : lineObj s ⟶ lineObj [((V, true) : TangleEnd C)]}
      {f' : lineObj s' ⟶ lineObj [((V, true) : TangleEnd C)]} (_ : Arrow.mk f = Arrow.mk f'),
      Arrow.mk (closeEnd f) = Arrow.mk (closeEnd f') := by
    rintro s _ rfl f f' h
    rw [(Arrow.mk_inj _ _).1 h]
  have hu : upS ([] ++ redPairs cs ++ [(B, false)]) (redPairs cs' ++ [(V, true), (V, false)]) g =
      up.whisker [] [(V, false)] := by simp [up, upS, arrowS, Slice.whisker]
  have hd : downS ([] ++ redPairs cs) ((A, true) :: (redPairs cs' ++ [(V, true), (V, false)])) g =
      down.whisker [] [(V, false)] := by simp [down, downS, arrowS, Slice.whisker]
  refine (Arrow.mk_inj _ _).1 ?_
  rw [hu, hd]
  refine (congrArg (fun L => Arrow.mk (pullW [up.whisker [] [(V, false)]] K L))
    (show _ = up.src ++ [(V, false)] by simp [up])).trans (Eq.trans ?_
      (congrArg (fun L => Arrow.mk (pullW [down.whisker [] [(V, false)]] K L))
        (show _ = down.src ++ [(V, false)] by simp [down])).symm)
  rw [vup, vdown]
  refine close (by simp [up, down]) ?_
  refine (mk_comp_congr hup ((Arrow.arrow_mk_eqToHom_comp _ _).trans
    (mk_cycleValue i W T B))).trans ?_
  exact (mk_biMap_comp_biWord hi hW hj hT' g).symm.trans (mk_comp_congr hdown
    ((Arrow.arrow_mk_eqToHom_comp _ _).trans (mk_cycleValue i W T A))).symm

open RibbonDiagramB.OtherBridge in
/-- **The values of an opened word factor through the structure morphisms of the coend** on the
pairs below it, by one morphism for all labels of the red cycles. -/
theorem exists_bottomLegs_comp_cycleWord (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)])
    (hW : IsCycleWord V W) :
    ∃ f : BraidRep.tensorPow F n ⊗ V ⟶ V, ∀ X : Fin n → C,
      Lyubashenko.bottomLegs i n X V ≫ f =
        RibbonDiagramB.eval θ (cutExpression (filledWord i X V W)) := by
  classical
  let K : Val C := fun L =>
    if h : ∃ X : Fin n → C, (redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)] = L then
      eqToHom (congrArg lineObj h.choose_spec.symm) ≫ closeEnd (cycleValue i W h.choose)
    else 0
  have hK : ∀ X : Fin n → C, K ((redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)]) =
      closeEnd (cycleValue i W X) := by
    intro X
    have h : ∃ X' : Fin n → C, (redPairs (List.ofFn X') ++ [(V, true)]) ++ [(V, false)] =
      (redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)] := ⟨X, rfl⟩
    have key : ∀ (X' : Fin n → C) (e : (redPairs (List.ofFn X') ++ [(V, true)]) ++ [(V, false)] =
        (redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)]),
        eqToHom (congrArg lineObj e.symm) ≫ closeEnd (cycleValue i W X') =
          closeEnd (cycleValue i W X) := by
      intro X' e
      obtain rfl : X' = X := List.ofFn_injective
        (redPairs_injective (List.append_cancel_right (List.append_cancel_right e)))
      simp
    exact (dif_pos h).trans (key _ h.choose_spec)
  obtain ⟨f, hf⟩ := exists_legsLine_comp (TensorCat.isRightDualCoend_toRightCoendLeg hF)
    (isPairsDinatural_of_closeEnd hF.1 hW hK) (cycleValue i W) hK
  refine ⟨f, fun X => ?_⟩
  refine (cancel_epi (RibbonDiagramB.OtherBridge.lineIso (Lyubashenko.bottomRow n X V)).hom).1 ?_
  refine Eq.trans ?_ (eval_cutExpression θ hθ _).symm
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (hf X))
  rw [← Category.assoc (legsLine _ _ _), ← lineIso_comp_bottomLegs i n X V]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end Word

end DGGPR

end
