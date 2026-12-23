/-
The standard readings of a collar agree when their morphisms of families do.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardReadings
import Canon.Bridge.Proofs.FactorizationHomology.Families.GaugeReadings

/-!
# The set of standard readings of a collar

* `StandardTag`, `standardReading`, `standardSet`: the readings of the standard morphisms of
  planes, of a collar and of the empty family.
* `isCoherent_standardSet`: the set is coherent, so that it has a gauge.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- Some component of a morphism of families fixes a point of its member. -/
def HasFixedFirst (a : Σ X Y : SurfFam.{w}, X ⟶ Y) : Prop :=
  ∀ i : Fin a.1.1, (i : ℕ) = 0 → ∃ (j : Fin a.2.1.1) (g : a.1.2 i ⟶ a.2.1.2 j),
    a.2.2.1 i = Sum.inr ⟨j, g⟩ ∧ ∃ x, HEq ((Surface.forget false).map g x) x

/-- Pushing along a collar fixes a point. -/
theorem exists_push_fixed {S : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) {β : IncreasingMap} (hβ : β.FixesNonpos) :
    ∃ x, (Surface.forget false).map (Surface.push c hc β hβ) x = x := by
  let p : Surface.plane.{w + 1} false := ModelDisk.ofPlane (WithLp.toLp 2 ![-1, 0])
  refine ⟨(Surface.forget false).map c p,
    (Surface.forget_map_comp_apply c (Surface.push c hc β hβ) p).symm.trans ?_⟩
  rw [Surface.comp_push, Surface.forget_map_comp_apply]
  refine congrArg ((Surface.forget false).map c)
    (Surface.planeProd_apply_of_fixesNonpos hβ p ?_)
  intro h
  have h' : (0 : ℝ) ≤ ModelDisk.toPlane p 0 := h
  rw [show ModelDisk.toPlane p = WithLp.toLp 2 ![-1, 0] from ModelDisk.toPlane_ofPlane _] at h'
  norm_num at h'

/-- The left half-plane has no fixed point. -/
theorem planeProd_negExp_ne (x : Surface.plane.{w + 1} false) :
    (Surface.forget false).map (Surface.planeProd IncreasingMap.negExp IncreasingMap.id) x ≠ x := by
  intro h
  have h' := congrArg (fun q : Surface.plane.{w + 1} false => ModelDisk.toPlane q 0) h
  rw [Surface.toPlane_forget_map_planeProd, PlaneMap.prod_apply_zero] at h'
  have hn : IncreasingMap.negExp (ModelDisk.toPlane x 0) < 0 := IncreasingMap.negExp_neg _
  rw [IncreasingMap.negExp_apply] at h' hn
  have := Real.add_one_le_exp (-(ModelDisk.toPlane x 0))
  linarith

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

/-- The numbers of members and the map of indices of an item. -/
def Item.sig (p : V.Item) : ℕ × ℕ × List (Option ℕ) :=
  (p.1.1.1, p.2.1.1.1,
    List.ofFn fun i => (OperadicNerve.Fam.Hom.index p.2.2.hom i).map Fin.val)

theorem Reading.sig_item {F G : V.Frame} (r : F ⟶ G) : (Reading.item r).sig =
    (F.card, G.card,
      List.ofFn fun i => (OperadicNerve.Fam.Hom.index r.hom i).map Fin.val) :=
  congrArg (fun a : Σ X Y : FamIn (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) P, X.1 ⟶ Y.1 =>
    (a.1.1.1, a.2.1.1.1, List.ofFn fun i => (OperadicNerve.Fam.Hom.index a.2.2 i).map Fin.val))
    (Reading.arrow_item r)

theorem Item.sig_eq_of_arrow {p q : V.Item} (h : p.arrow = q.arrow) : p.sig = q.sig :=
  congrArg (fun a : Σ X Y : FamIn (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) P, X.1 ⟶ Y.1 =>
    (a.1.1.1, a.2.1.1.1, List.ofFn fun i => (OperadicNerve.Fam.Hom.index a.2.2 i).map Fin.val)) h

theorem Reading.hom_arrow_eq {F G F' G' : V.Frame} {r : F ⟶ G} {r' : F' ⟶ G'}
    (h : (Reading.item r).arrow = (Reading.item r').arrow) :
    (⟨F.fam.1, G.fam.1, r.hom⟩ : Σ X Y : SurfFam.{w}, X ⟶ Y) =
      ⟨F'.fam.1, G'.fam.1, r'.hom⟩ :=
  congrArg (fun a : Σ X Y : FamIn (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) P, X.1 ⟶ Y.1 =>
    (⟨a.1.1, a.2.1.1, a.2.2⟩ : Σ X Y : SurfFam.{w}, X ⟶ Y))
    ((Reading.arrow_item r).symm.trans (h.trans (Reading.arrow_item r')))

theorem Reading.item_injective {F G : V.Frame} {r r' : F ⟶ G}
    (h : Reading.item r = Reading.item r') : r = r' := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hd
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

theorem Frame.ext' {F F' : V.Frame} (hn : F.card = F'.card)
    (ho : ∀ i, F.obj i = F'.obj (Fin.cast hn i)) (hc : ∀ i, F.cat i = F'.cat (Fin.cast hn i)) :
    F = F' := by
  obtain ⟨n, a, ha, c, hv⟩ := F
  obtain ⟨m, b, hb, d, hv'⟩ := F'
  obtain rfl : n = m := hn
  obtain rfl : a = b := funext ho
  obtain rfl : c = d := funext hc
  rfl

variable (ι : V.InertIso)

theorem Reading.item_proj_congr {F F' : V.Frame} (h : F = F') (i : Fin F.card)
    (i' : Fin F'.card) (hi : (i : ℕ) = i') :
    Reading.item (Reading.proj ι F i) = Reading.item (Reading.proj ι F' i') := by
  subst h
  rw [Fin.ext hi]

theorem Reading.item_comp_congr {F F' G H : V.Frame} (hF : F = F') {r : F ⟶ G} {r' : F' ⟶ G}
    (h : Reading.item r = Reading.item r') (v : G ⟶ H) :
    Reading.item (r ≫ v) = Reading.item (r' ≫ v) := by
  subst hF
  rw [Reading.item_injective h]

/-- Readings give the same item when their composites with the projections do. -/
theorem Reading.item_eq_of_proj {F F' G G' : V.Frame} (hF : F = F') (hG : G = G') (r : F ⟶ G)
    (r' : F' ⟶ G') (h : ∀ (j : Fin G.card) (j' : Fin G'.card), (j : ℕ) = j' →
      Reading.item (r ≫ Reading.proj ι G j) = Reading.item (r' ≫ Reading.proj ι G' j')) :
    Reading.item r = Reading.item r' := by
  subst hF hG
  exact congrArg Reading.item
    (Reading.hom_ext (ι := ι) fun j => Reading.item_injective (h j j rfl))

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A)
  {S : Surface.{w + 1} false}

theorem two_eq_planesTwo :
    Frame.two Γ.hasValue Γ.hasValue = Frame.planesTwo Γ.hasValue :=
  Frame.ext' rfl (fun i => by fin_cases i <;> rfl) fun _ => rfl

theorem three_eq_planesThree :
    Frame.three Γ.hasValue Γ.hasValue Γ.hasValue = Frame.planesThree Γ.hasValue :=
  Frame.ext' rfl (fun i => by fin_cases i <;> rfl) fun _ => rfl

theorem item_forgetTwo_eq :
    Reading.item (forgetTwo ι Γ.hasValue Γ.hasValue) =
      Reading.item (lastTwoPlanes ι Γ.hasValue) :=
  Reading.item_eq_of_proj ι (three_eq_planesThree Γ) rfl _ _ fun j j' hj => by
    obtain rfl : j = j' := Fin.ext hj
    fin_cases j
    · exact (congrArg Reading.item (forgetTwo_proj_0 ι Γ.hasValue Γ.hasValue)).trans
        ((Reading.item_proj_congr ι (three_eq_planesThree Γ) 1 1 rfl).trans
          (congrArg Reading.item (lastTwoPlanes_proj_0 ι Γ.hasValue)).symm)
    · exact (congrArg Reading.item (forgetTwo_proj_1 ι Γ.hasValue Γ.hasValue)).trans
        ((Reading.item_proj_congr ι (three_eq_planesThree Γ) 2 2 rfl).trans
          (congrArg Reading.item (lastTwoPlanes_proj_1 ι Γ.hasValue)).symm)

/-- Beside a plane the multiplication of two discs is that of the last two of three planes. -/
theorem item_attachMul_plane :
    Reading.item (attachMul Γ ι Γ.hasValue) = Reading.item (Γ.mulRight ι) :=
  Reading.item_eq_of_proj ι (three_eq_planesThree Γ) (two_eq_planesTwo Γ) _ _ fun j j' hj => by
    obtain rfl : j = j' := Fin.ext hj
    fin_cases j
    · exact (congrArg Reading.item (attachMul_proj_zero Γ ι Γ.hasValue)).trans
        ((Reading.item_proj_congr ι (three_eq_planesThree Γ) 0 0 rfl).trans
          (congrArg Reading.item (Γ.mulRight_proj_zero ι)).symm)
    · exact (congrArg Reading.item (attachMul_proj_one Γ ι Γ.hasValue)).trans
        ((Reading.item_comp_congr (three_eq_planesThree Γ) (item_forgetTwo_eq ι Γ) Γ.mul).trans
          (congrArg Reading.item (Γ.mulRight_proj_one ι)).symm)

/-- Beside a plane the empty disc is the unit on the right. -/
theorem item_attachUnit_plane :
    Reading.item (attachUnit Γ ι Γ.hasValue) = Reading.item (Γ.unitRight ι) :=
  Reading.item_eq_of_proj ι rfl (two_eq_planesTwo Γ) _ _ fun j j' hj => by
    obtain rfl : j = j' := Fin.ext hj
    fin_cases j
    · exact congrArg Reading.item
        ((attachUnit_proj_zero Γ ι Γ.hasValue).trans (Γ.unitRight_proj_zero ι).symm)
    · exact congrArg Reading.item
        ((attachUnit_proj_one Γ ι Γ.hasValue).trans (Γ.unitRight_proj_one ι).symm)

variable (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

theorem arrow_attach_ne :
    (Reading.item (attach Γ hM hc)).arrow ≠ (Reading.item Γ.mul).arrow := by
  intro h
  obtain ⟨x, hx⟩ := exists_push_fixed c hc IncreasingMap.fixesNonpos_squeeze
  have hfix : HasFixedFirst ⟨_, _, (attach Γ hM hc).hom⟩ := fun i hi => by
    obtain rfl : i = (0 : Fin 2) := Fin.ext hi
    exact ⟨0, _, rfl, x, heq_of_eq hx⟩
  rw [Reading.hom_arrow_eq h] at hfix
  obtain ⟨j, g, hg, y, hy⟩ := hfix (0 : Fin 2) rfl
  obtain ⟨rfl, hg'⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj hg)
  obtain rfl := eq_of_heq hg'
  exact planeProd_negExp_ne y (eq_of_heq hy)

theorem arrow_attachLeft_ne :
    (Reading.item (attachLeft Γ ι hM hc)).arrow ≠ (Reading.item (Γ.mulLeft ι)).arrow := by
  intro h
  obtain ⟨x, hx⟩ := exists_push_fixed c hc IncreasingMap.fixesNonpos_squeeze
  have hfix : HasFixedFirst ⟨_, _, (attachLeft Γ ι hM hc).hom⟩ := fun i hi => by
    obtain rfl : i = (0 : Fin 3) := Fin.ext hi
    exact ⟨0, _, rfl, x, heq_of_eq hx⟩
  rw [Reading.hom_arrow_eq h] at hfix
  obtain ⟨j, g, hg, y, hy⟩ := hfix (0 : Fin 3) rfl
  obtain ⟨rfl, hg'⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj hg)
  obtain rfl := eq_of_heq hg'
  exact planeProd_negExp_ne y (eq_of_heq hy)

theorem obj_eq_of_arrow {F F' : V.Frame} {G G' : V.Frame} {r : F ⟶ G} {r' : F' ⟶ G'}
    (h : (Reading.item r).arrow = (Reading.item r').arrow) (i : ℕ) (hi : i < F.card)
    (hi' : i < F'.card) : F.obj ⟨i, hi⟩ = F'.obj ⟨i, hi'⟩ := by
  have hF : F.fam.1 = F'.fam.1 := congrArg Sigma.fst (Reading.hom_arrow_eq h)
  obtain ⟨n, a, ha, d, hd⟩ := F
  obtain ⟨n', a', ha', d', hd'⟩ := F'
  cases hF
  rfl

theorem item_attachMul_eq
    (h : (Reading.item (attachMul Γ ι hM)).arrow = (Reading.item (Γ.mulRight ι)).arrow) :
    Reading.item (attachMul Γ ι hM) = Reading.item (Γ.mulRight ι) := by
  obtain rfl : S = Surface.plane.{w + 1} false :=
    obj_eq_of_arrow h 0 (Nat.succ_pos 2) (Nat.succ_pos 2)
  obtain rfl : M = A := hM.value_eq.symm.trans Γ.hasValue.value_eq
  exact item_attachMul_plane ι Γ

theorem item_attachUnit_eq
    (h : (Reading.item (attachUnit Γ ι hM)).arrow = (Reading.item (Γ.unitRight ι)).arrow) :
    Reading.item (attachUnit Γ ι hM) = Reading.item (Γ.unitRight ι) := by
  obtain rfl : S = Surface.plane.{w + 1} false := obj_eq_of_arrow h 0 Nat.one_pos Nat.one_pos
  obtain rfl : M = A := hM.value_eq.symm.trans Γ.hasValue.value_eq
  exact item_attachUnit_plane ι Γ

/-- The names of the standard morphisms of planes and of a collar. -/
inductive StandardTag
  | mul
  | swap
  | mulLeft
  | mulRight
  | unitLeft
  | unitRight
  | attach
  | attachLeft
  | attachMul
  | attachUnit
  | member
  | forget
  | beside

/-- The reading of a standard morphism. -/
def standardReading : StandardTag → V.Item
  | .mul => Reading.item Γ.mul
  | .swap => Reading.item (PlaneMul.swap ι Γ)
  | .mulLeft => Reading.item (Γ.mulLeft ι)
  | .mulRight => Reading.item (Γ.mulRight ι)
  | .unitLeft => Reading.item (Γ.unitLeft ι)
  | .unitRight => Reading.item (Γ.unitRight ι)
  | .attach => Reading.item (FamPseudo.attach Γ hM hc)
  | .attachLeft => Reading.item (FamPseudo.attachLeft Γ ι hM hc)
  | .attachMul => Reading.item (FamPseudo.attachMul Γ ι hM)
  | .attachUnit => Reading.item (FamPseudo.attachUnit Γ ι hM)
  | .member => Reading.item (FamPseudo.member ι Γ hM)
  | .forget => Reading.item (FamPseudo.forget ι Γ hM)
  | .beside => Reading.item (FamPseudo.attachMul Γ ι hM ≫ FamPseudo.member ι Γ hM)

/-- The numbers of members and the maps of indices of the standard morphisms. -/
def standardSig : StandardTag → ℕ × ℕ × List (Option ℕ)
  | .mul => (2, 1, [some 0, some 0])
  | .swap => (2, 2, [some 1, some 0])
  | .mulLeft => (3, 2, [some 0, some 0, some 1])
  | .mulRight => (3, 2, [some 0, some 1, some 1])
  | .unitLeft => (1, 2, [some 1])
  | .unitRight => (1, 2, [some 0])
  | .attach => (2, 1, [some 0, some 0])
  | .attachLeft => (3, 2, [some 0, some 0, some 1])
  | .attachMul => (3, 2, [some 0, some 1, some 1])
  | .attachUnit => (1, 2, [some 0])
  | .member => (2, 1, [none, some 0])
  | .forget => (3, 2, [none, some 0, some 1])
  | .beside => (3, 1, [none, some 0, some 0])

theorem sig_standardReading (t : StandardTag) :
    (standardReading ι Γ hM hc t).sig = standardSig t := by
  cases t <;> exact (Reading.sig_item _).trans rfl

theorem standardReading_eq_of_arrow (t t' : StandardTag)
    (h : (standardReading ι Γ hM hc t).arrow = (standardReading ι Γ hM hc t').arrow) :
    standardReading ι Γ hM hc t = standardReading ι Γ hM hc t' := by
  have hs := (sig_standardReading ι Γ hM hc t).symm.trans
    ((Item.sig_eq_of_arrow h).trans (sig_standardReading ι Γ hM hc t'))
  cases t <;> cases t' <;> first
    | rfl
    | exact absurd hs (by decide)
    | exact absurd h (arrow_attach_ne Γ hM hc)
    | exact absurd h.symm (arrow_attach_ne Γ hM hc)
    | exact absurd h (arrow_attachLeft_ne ι Γ hM hc)
    | exact absurd h.symm (arrow_attachLeft_ne ι Γ hM hc)
    | exact item_attachMul_eq ι Γ hM h
    | exact (item_attachMul_eq ι Γ hM h.symm).symm
    | exact item_attachUnit_eq ι Γ hM h
    | exact (item_attachUnit_eq ι Γ hM h.symm).symm

/-- The item of the empty family in a surface with the property. -/
def pointItem (T : {T : Surface.{w + 1} false // P T}) : V.Item :=
  Reading.item (point Γ (T := T.1) (N := V.value T.1 T.2) ⟨T.2, rfl⟩)

theorem sig_pointItem (T : {T : Surface.{w + 1} false // P T}) :
    (pointItem Γ T).sig = (0, 1, []) :=
  (Reading.sig_item _).trans rfl

theorem pointItem_eq_of_arrow (T T' : {T : Surface.{w + 1} false // P T})
    (h : (pointItem Γ T).arrow = (pointItem Γ T').arrow) : pointItem Γ T = pointItem Γ T' := by
  have hY : (⟨1, fun _ => T.1⟩ : SurfFam.{w}) = ⟨1, fun _ => T'.1⟩ :=
    congrArg (fun a : Σ X Y : SurfFam.{w}, X ⟶ Y => a.2.1) (Reading.hom_arrow_eq h)
  obtain rfl : T = T' :=
    Subtype.ext (congrFun (eq_of_heq (Sigma.mk.inj_iff.1 hY).2) 0)
  rfl

/-- The readings of the standard morphisms of planes, of a collar and of the empty family. -/
def standardSet : Set V.Item :=
  Set.range (standardReading ι Γ hM hc) ∪ Set.range (pointItem Γ)

theorem eq_id_of_sig {p : V.Item} {X : FamIn (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) P} {r : V.frameOf X ⟶ V.frameOf X}
    (hp : p = ⟨X, X, r⟩) (hr : r.hom = 𝟙 X.1) :
    p.sig = (X.1.1, X.1.1, List.ofFn fun i : Fin X.1.1 => some (i : ℕ)) := by
  subst hp
  unfold Item.sig
  refine congrArg (fun l => (X.1.1, X.1.1, l)) (congrArg List.ofFn (funext fun i => ?_))
  exact (congrArg (fun f => (OperadicNerve.Fam.Hom.index f i).map Fin.val) hr).trans rfl

theorem standardSig_ne_id (t : StandardTag) (n : ℕ) :
    standardSig t ≠ (n, n, List.ofFn fun i : Fin n => some (i : ℕ)) := by
  intro h
  obtain rfl : (standardSig t).1 = n := congrArg Prod.fst h
  revert h
  cases t <;> decide

theorem isCoherent_standardSet : Gauge.IsCoherent (standardSet ι Γ hM hc) where
  eq_of_arrow := by
    have key : ∀ t T, (standardReading ι Γ hM hc t).arrow ≠ (pointItem Γ T).arrow := fun t T h => by
      have hs := (sig_standardReading ι Γ hM hc t).symm.trans
        ((Item.sig_eq_of_arrow h).trans (sig_pointItem Γ T))
      cases t <;> exact absurd hs (by decide)
    rintro p (⟨t, rfl⟩ | ⟨T, rfl⟩) q (⟨t', rfl⟩ | ⟨T', rfl⟩) h
    · exact standardReading_eq_of_arrow ι Γ hM hc t t' h
    · exact absurd h (key t T')
    · exact absurd h.symm (key t' T)
    · exact pointItem_eq_of_arrow Γ T T' h
  eq_id X r hX hr := by
    rcases hX with ⟨t, ht⟩ | ⟨T, hT⟩
    · exact absurd ((sig_standardReading ι Γ hM hc t).symm.trans (eq_id_of_sig ht hr))
        (standardSig_ne_id t _)
    · have h := (sig_pointItem Γ T).symm.trans (eq_id_of_sig hT hr)
      have h₀ : 0 = X.1.1 := congrArg Prod.fst h
      have h₁ : 1 = X.1.1 := congrArg (fun z => z.2.1) h
      omega

end FamPseudo

end FactorizationHomology.Bridge

end
