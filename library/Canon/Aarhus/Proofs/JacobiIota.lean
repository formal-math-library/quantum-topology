import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Jacobi.TangleLift
import Canon.Aarhus.Proofs.ForestStu
import Canon.Lemmas.Jacobi.Fuse

/-!
# The maps `ι_n` on Jacobi diagrams

The map `j_n` of Le, Murakami and Ohtsuki removes the solid components of a Jacobi diagram and
glues the elements `T_m^n` to the stubs that remain. It respects STU by Proposition 2.8 of the
source, so it is a linear map on every space of diagrams on intervals and circles.

The orientation of the trees of the source, drawn under the solid line, gives STU with the cyclic
order opposite to that of `Jacobi.TangleSpace`; the elements used here are those of
`Canon.FiniteType.LMO.forest`, `(-1) ^ m` times the others, and the value on a diagram without
vertices does not change.

## Main definitions

* `Jacobi.TangleDiagram.legPlaces`: the places at the sites as names of the legs.
* `LMO.jValue`: the value on a diagram.
* `LMO.jMap`: the linear map on the space of diagrams.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Jacobi.TangleDiagram

variable {k : ℕ}

/-- The places at the sites of a diagram, as names of its legs: the place `l` at the site `i`
names the `l`-th leg of that site. -/
def legPlaces (D : TangleDiagram (Fin k)) : (Σ i, Fin (D.numLegs i)) ≃ D.L :=
  Equiv.ofBijective (fun z => (D.legs z.1).get z.2) ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hij : i = j := by
      by_contra hne
      have hb : (D.legs i).get a ∈ D.legs j :=
        (show (D.legs i).get a = (D.legs j).get b from h).symm ▸ List.get_mem _ b
      exact D.legs_disjoint i j hne (List.get_mem _ a) hb
    subst hij
    exact congrArg (Sigma.mk i) ((D.legs_nodup i).injective_get h), fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l
    obtain ⟨a, ha⟩ := List.get_of_mem hs
    exact ⟨⟨s, a⟩, ha⟩⟩

@[simp]
theorem legPlaces_apply (D : TangleDiagram (Fin k)) (i : Fin k) (l : Fin (D.numLegs i)) :
    D.legPlaces ⟨i, l⟩ = (D.legs i).get l :=
  rfl

theorem ofFn_legPlaces (D : TangleDiagram (Fin k)) (i : Fin k) :
    (List.ofFn fun l => D.legPlaces ⟨i, l⟩) = D.legs i :=
  List.ofFn_get _

end Jacobi.TangleDiagram

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ}

variable (R) in
/-- The elements `T_m^n` of all the components, their legs carrying the names of the legs that
lie at the same places. -/
def placedForests (n : ℕ) (D : TangleDiagram (Fin k)) : LeggedSpace R D.L :=
  mapLegsCls R D.legPlaces (Canon.FiniteType.LMO.circleForests R n D.numLegs)

variable (R) in
/-- The value of `j_n` on a diagram: each component of the skeleton is replaced by `T_m^n`, glued
to the legs at its places, and a circle without vertices counts `δ`. -/
def jValue (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) : Space R Empty :=
  (Space.legged R Empty).symm
    (pairCls δ (Space.legged R D.L (D.graph.cls R)) (placedForests R n D))

/-- Any numbering of the legs which, component by component, is that of the diagram up to
rotation gives the same forests. -/
theorem placedForests_eq_of {n : ℕ} (D : TangleDiagram (Fin k)) (m : Fin k → ℕ)
    (e : (Σ i, Fin (m i)) ≃ D.L) (h : ∀ i, (List.ofFn fun l => e ⟨i, l⟩) ~r D.legs i) :
    mapLegsCls R e (Canon.FiniteType.LMO.circleForests R n m) = placedForests R n D := by
  have hm : ∀ i, m i = D.numLegs i := fun i => by
    have := (h i).perm.length_eq
    rwa [List.length_ofFn] at this
  obtain rfl : m = D.numLegs := funext hm
  choose r hr using h
  have he : e.trans D.legPlaces.symm =
      Equiv.sigmaCongrRight fun i => (finRotate (D.numLegs i) ^ r i).symm := by
    refine Equiv.ext fun ⟨i, l⟩ => ?_
    obtain ⟨l, rfl⟩ := (finRotate (D.numLegs i) ^ r i).surjective l
    simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_eq, TangleDiagram.legPlaces_apply]
    have hl := congrArg (fun L => L[(l : ℕ)]?) (hr i)
    simp only [List.getElem?_rotate (n := r i)
      (show (l : ℕ) < (List.ofFn fun l => e ⟨i, l⟩).length by simp)] at hl
    have hpos : (l : ℕ) < (D.legs i).length := l.2
    have hmod : ((l : ℕ) + r i) % D.numLegs i < D.numLegs i := Nat.mod_lt _ (by omega)
    rw [List.length_ofFn, List.getElem?_ofFn, dif_pos hmod, List.getElem?_eq_getElem hpos,
      Option.some.injEq] at hl
    change _ = (D.legs i)[(l : ℕ)]
    rw [← hl]
    congr 2
    exact Fin.ext (coe_finRotate_pow _ l)
  have hrot : ∀ i, mapLegsCls R ((finRotate (D.numLegs i) ^ r i).symm)
      (Canon.FiniteType.LMO.forest R n (D.numLegs i)) =
        Canon.FiniteType.LMO.forest R n (D.numLegs i) := fun i => by
    conv_lhs => rw [← Canon.FiniteType.LMO.forest_rotate_pow (D.numLegs i) (r i)]
    rw [mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl]
  rw [placedForests, ← Equiv.trans_refl e, ← Equiv.symm_trans_self D.legPlaces,
    ← Equiv.trans_assoc, ← mapLegsCls_trans, he, Canon.FiniteType.LMO.circleForests,
    ← familyCls_mapLegsCls]
  simp only [hrot]
where
  coe_finRotate_pow {m : ℕ} (r : ℕ) (l : Fin m) :
      ((finRotate m ^ r) l : ℕ) = ((l : ℕ) + r) % m := by
    induction r with
    | zero => simp [Nat.mod_eq_of_lt l.2]
    | succ r ih =>
      rcases m with _ | m
      · exact l.elim0
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one']
      simp [ih, Nat.add_assoc]

section Relations

variable {κ : Fin k → SiteKind}

/-- Identified diagrams on intervals and circles have equal values. -/
theorem jValue_iso (δ : R) (n : ℕ)
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {D E : TangleDiagram (Fin k)}
    (h : TangleDiagram.Iso κ D E) : jValue R δ n E = jValue R δ n D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hr : ∀ i, ((D.legs i).map g) ~r E.legs i := fun i => by
    have := hlegs i
    rcases hκ i with h | h <;> rw [h] at this <;> simp only [SiteKind.SameLegs] at this
    · rw [this]
    · exact this.symm
  have hF : placedForests R n E = mapLegsCls R g (placedForests R n D) := by
    rw [placedForests, placedForests, mapLegsCls_trans]
    refine (placedForests_eq_of E D.numLegs (D.legPlaces.trans g) fun i => ?_).symm
    refine List.IsRotated.trans ?_ (hr i)
    conv_rhs => rw [← D.ofFn_legPlaces i]
    rw [List.map_ofFn]
    rfl
  have hG : E.graph.cls R = Space.relabelLegs R g (D.graph.cls R) := by
    rw [hgraph, Space.relabelLegs_cls, ← Diagram.cls_relabel _ f, Diagram.relabel,
      Diagram.relabelLegs, Diagram.map_map]
    congr 2
    ext (x | x) <;> rfl
  rw [jValue, jValue, hF, hG, Space.legged_relabelLegs, pairCls_mapLegsCls]

/-- The value changes sign under AS. -/
theorem jValue_swapSlots (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : jValue R δ n (D.swapSlots v i j) = -jValue R δ n D := by
  change (Space.legged R Empty).symm (pairCls δ
    (Space.legged R D.L ((D.graph.conj _).cls R)) (placedForests R n D)) = _
  rw [Diagram.cls_swap_slots _ _ hij, map_neg, map_neg, LinearMap.neg_apply, map_neg]
  rfl

/-- The value respects IHX. -/
theorem jValue_ihx (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    jValue R δ n D = jValue R δ n (D.ihxSwap v w 1 hD (by decide)) +
      jValue R δ n (D.ihxSwap v w 2 hD (by decide)) := by
  change _ = (Space.legged R Empty).symm (pairCls δ
      (Space.legged R D.L ((D.graph.conj _).cls R)) (placedForests R n D)) +
    (Space.legged R Empty).symm (pairCls δ
      (Space.legged R D.L ((D.graph.conj _).cls R)) (placedForests R n D))
  rw [jValue, Diagram.cls_ihx _ hvw hD, map_add, map_add, LinearMap.add_apply, map_add]

/-- The forests of a diagram in which two legs have exchanged their places. -/
theorem placedForests_permLegs (n : ℕ) (D : TangleDiagram (Fin k)) (σ : Equiv.Perm D.L) :
    placedForests R n (D.permLegs σ) = mapLegsCls R σ (placedForests R n D) := by
  conv_rhs => rw [placedForests, mapLegsCls_trans]
  refine (placedForests_eq_of (D.permLegs σ) D.numLegs (D.legPlaces.trans σ) fun i => ?_).symm
  change _ ~r (D.legs i).map σ
  conv_rhs => rw [← D.ofFn_legPlaces i, List.map_ofFn]
  rfl

/-- The legs of a diagram with two legs merged, as legs of the diagram. -/
theorem map_val_fuse_legs (D : TangleDiagram (Fin k)) {p q : D.L} (hpq : p ≠ q) (i : Fin k) :
    ((D.fuse p q hpq).legs i).map Subtype.val = (D.legs i).filter (· ≠ q) := by
  change ((D.legs i).filterMap _).map _ = _
  rw [List.map_filterMap, ← List.filterMap_eq_filter]
  refine List.filterMap_congr fun a _ => ?_
  by_cases h : a = q <;> simp [h, Option.guard]

omit [Algebra ℚ R] in
/-- The diagram of a fusion is the fusion of the diagram, the leg `p` keeping its name. -/
theorem legged_fuse (D : TangleDiagram (Fin k)) {p q : D.L} (hpq : p ≠ q)
    (π : {l : D.L // l ≠ p} ≃ {l : D.L // l ≠ q})
    (hπ : ∀ l, (π l : D.L) = Equiv.swap p q l) :
    Space.legged R _ ((D.fuse p q hpq).graph.cls R) =
      mapLegsCls R π (fuseLegsCls R hpq (Space.legged R D.L (D.graph.cls R))) := by
  rw [Space.legged_cls, Space.legged_cls, fuseLegsCls_cls, mapLegsCls_cls,
    ← cls_mapVertices _ ((Equiv.sumCongr (Equiv.refl D.V) finOneEquiv).trans
      (Equiv.optionEquivSumPUnit D.V).symm)]
  congr 1
  refine LeggedGraph.eq_of_mate fun z => ?_
  rw [fuseLegs, mapLegs, mapVertices, LeggedGraph.rewire, map_map, map_map]
  generalize hM' : Equiv.trans _ _ = M
  obtain ⟨z, rfl⟩ := M.surjective z
  refine Eq.trans ?_ (map_mate M _ z).symm
  have hM : ∀ a, M a = Diagram.fuseEquiv p q hpq
      ((Equiv.sumAssoc (D.V × Fin 3) D.L (Fin 2)).symm a) := by
    rintro (⟨v, i⟩ | l | j)
    · rw [← hM']; rfl
    · by_cases hlp : l = p
      · subst hlp
        simp [← hM', joinPorts, Diagram.fuseEquiv, hpq]
      · by_cases hlq : l = q
        · subst hlq
          simp [← hM', joinPorts, Diagram.fuseEquiv, hlp]
        · simp [← hM', joinPorts, Diagram.fuseEquiv, hlp, hlq, Subtype.ext_iff, hπ,
            Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j
      · simp [← hM', joinPorts, Diagram.fuseEquiv]
      · simp [← hM', joinPorts, Diagram.fuseEquiv, Subtype.ext_iff, hπ]
  obtain ⟨y, rfl⟩ := (Equiv.sumAssoc (D.V × Fin 3) D.L (Fin 2)).surjective z
  rw [hM, hM, Equiv.symm_apply_apply]
  change (D.fuse p q hpq).graph.pair _ = _
  unfold TangleDiagram.fuse
  dsimp only
  rw [Diagram.ofPerm_pair_apply]
  congr 1
  rw [Equiv.eq_symm_apply]
  rcases y with y | j <;> simp [LeggedGraph.addEdge, Equiv.permCongr_apply,
    Equiv.swap_apply_def, Fin.rev, Diagram.toLegged]
  all_goals (fin_cases j <;> rfl)

/-- The value respects STU: the two legs on one vertex are the difference of the two orders of
the legs, by Proposition 2.8 of Le, Murakami and Ohtsuki. -/
theorem jValue_stu (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) (s : Fin k) (l₁ l₂ : List D.L)
    (p q : D.L) (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    jValue R δ n (D.fuse p q hpq) =
      jValue R δ n D - jValue R δ n (D.permLegs (Equiv.swap p q)) := by
  set P := l₁.length
  set m := D.numLegs
  have hms : m s = P + l₂.length + 2 := by
    change (D.legs s).length = _
    simp [hl, P]; omega
  set m' : Fin k → ℕ := fun i => if i = s then m i - 1 else m i
  have hx : m' s + 1 = m s := by simp [m']; omega
  have hne : ∀ i, i ≠ s → m' i = m i := fun i h => by simp [m', h]
  have hP : P + 1 < m s := by omega
  obtain ⟨E, h1, h2, h3⟩ := Canon.FiniteType.LMO.exists_insertion m m' s P
    (Nat.lt_of_succ_lt hP) hx hne
  have hplace : ∀ (l : ℕ) (hl' : l < m s),
      D.legPlaces ⟨s, ⟨l, hl'⟩⟩ = (l₁ ++ p :: q :: l₂)[l]'(by simp [P] at hms ⊢; omega) := by
    intro l hl'
    change (D.legs s)[l] = _
    exact List.getElem_of_eq hl _
  have ha : D.legPlaces ⟨s, ⟨P, Nat.lt_of_succ_lt hP⟩⟩ = p := by simp [hplace, P]
  have hc : D.legPlaces ⟨s, ⟨P + 1, hP⟩⟩ = q := by simp [hplace, P]
  have hnot : ∀ z, D.legPlaces (E (Sum.inl z)) ≠ p := fun z h => by
    have := E.injective (D.legPlaces.injective (h.trans (ha.symm.trans
      (congrArg D.legPlaces (h2 0).symm))))
    simp at this
  let π : {l : D.L // l ≠ p} ≃ {l : D.L // l ≠ q} :=
    (Equiv.swap p q).subtypeEquiv fun l => by
      rw [Ne, Ne, ← Equiv.apply_eq_iff_eq (Equiv.swap p q) (x := l), Equiv.swap_apply_left]
  -- the places of the diagram with the two legs merged
  let w : (Σ i, Fin (m' i)) ≃ {l : D.L // l ≠ p} :=
    Equiv.ofBijective (fun z => ⟨D.legPlaces (E (Sum.inl z)), hnot z⟩)
      ⟨fun z z' h => Sum.inl_injective
        (E.injective (D.legPlaces.injective (congrArg Subtype.val h))), fun l => by
        obtain ⟨z | j, hz⟩ := (E.trans D.legPlaces).surjective l.1
        · exact ⟨z, Subtype.ext hz⟩
        · exact absurd (hz.symm.trans ((congrArg D.legPlaces (h2 j)).trans ha)) l.2⟩
  have hw : ∀ z, (w z : D.L) = D.legPlaces (E (Sum.inl z)) := fun _ => rfl
  have hq_mem : q ∈ D.legs s := by simp [hl]
  have hnd := D.legs_nodup s
  rw [hl] at hnd
  have hfuse : placedForests R n (D.fuse p q hpq) =
      mapLegsCls R (w.trans π) (Canon.FiniteType.LMO.circleForests R n m') := by
    refine (placedForests_eq_of (D.fuse p q hpq) m' (w.trans π) fun i => ?_).symm
    suffices heq : List.ofFn (fun l => (w.trans π) ⟨i, l⟩) = (D.fuse p q hpq).legs i from
      heq ▸ List.IsRotated.refl _
    apply List.map_injective_iff.2 Subtype.val_injective
    rw [map_val_fuse_legs, List.map_ofFn]
    by_cases hi : i = s
    · subst hi
      have hf : (D.legs i).filter (· ≠ q) = l₁ ++ p :: l₂ := by
        rw [hl, List.filter_append, List.filter_cons_of_pos (by simpa using hpq),
          List.filter_cons_of_neg (by simp), List.filter_eq_self.2, List.filter_eq_self.2]
        · intro a ha; rw [decide_eq_true_eq]; rintro rfl
          simp [List.nodup_append] at hnd; exact hnd.2.1.2.1 ha
        · intro a ha; rw [decide_eq_true_eq]; rintro rfl
          simp [List.nodup_append] at hnd; exact (hnd.2.2 _ ha).2.1 rfl
      rw [hf]
      refine List.ext_getElem (by simp [P] at hms ⊢; omega) fun l hl1 hl2 => ?_
      simp only [List.getElem_ofFn, Function.comp_apply, Equiv.trans_apply]
      change Equiv.swap p q (w _ : D.L) = _
      rw [hw, h1, show Canon.FiniteType.LMO.insertPoint hx P _ (Sum.inl _) =
        (⟨if l < P then l else l + 1, by split_ifs <;> simp at hl1 <;> omega⟩ : Fin (m i)) from rfl,
        hplace]
      rcases lt_trichotomy l P with h | h | h
      · simp only [h, if_true]
        rw [List.getElem_append_left h, List.getElem_append_left h]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> intro e <;>
          have := List.getElem_mem h <;> simp [List.nodup_append] at hnd <;>
          first
          | exact (hnd.2.2 _ this).1 e
          | exact (hnd.2.2 _ this).2.1 e
      · subst h
        simp only [lt_irrefl, if_false]
        simp [P]
      · simp only [not_lt.2 h.le, if_false]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        obtain ⟨d, hd⟩ : ∃ d, l = P + 1 + d := ⟨l - P - 1, by omega⟩
        subst hd
        have hd2 : d < l₂.length := by simp [P] at hl2; omega
        simp only [show P + 1 + d + 1 - l₁.length = d + 1 + 1 by omega,
          show P + 1 + d - l₁.length = d + 1 by omega, List.getElem_cons_succ]
        have := List.getElem_mem hd2
        simp [List.nodup_append] at hnd
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hnd.2.1.1.2 (e ▸ this))
          (fun e => hnd.2.1.2.1 (e ▸ this))
    · rw [List.filter_eq_self.2 (show ∀ a ∈ D.legs i, decide (a ≠ q) = true from fun a ha =>
        decide_eq_true fun e => D.legs_disjoint i s hi (e ▸ ha) hq_mem)]
      refine List.ext_getElem (by simp [hne i hi, m]; rfl) fun l hl1 hl2 => ?_
      simp only [List.getElem_ofFn, Function.comp_apply, Equiv.trans_apply]
      change Equiv.swap p q (w _ : D.L) = _
      rw [hw, h3 i hi]
      change Equiv.swap p q (D.legs i)[(l : ℕ)] = (D.legs i)[l]
      have := List.getElem_mem hl2
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => D.legs_disjoint i s hi this (by rw [hl]; simp [← e]))
        (fun e => D.legs_disjoint i s hi this (e ▸ hq_mem))
  have hgraph := legged_fuse (R := R) D hpq π fun _ => rfl
  have hwq : w ⟨s, ⟨P, by omega⟩⟩ = ⟨q, hpq.symm⟩ := Subtype.ext (by
    rw [hw, h1, show Canon.FiniteType.LMO.insertPoint hx P _ (Sum.inl _) =
      (⟨if P < P then P else P + 1, by simp; omega⟩ : Fin (m s)) from rfl]
    simp [hplace, P])
  have hkey : mapLegsCls R (addBack p) (attachCls R (⟨q, hpq.symm⟩ : {l // l ≠ p})
      (mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n m'))) =
      placedForests R n D -
        (show LeggedSpace R D.L from placedForests R n (D.permLegs (Equiv.swap p q))) := by
    rw [← hwq, attachCls_mapLegs, mapLegsCls_trans, placedForests_permLegs,
      show (w.sumCongr (Equiv.refl (Fin 1))).trans (addBack p) = E.trans D.legPlaces from
        Equiv.ext (by
          rintro (z | j)
          · exact hw z
          · exact ha.symm.trans (congrArg D.legPlaces (h2 j).symm)),
      ← mapLegsCls_trans, ← Canon.FiniteType.LMO.circleForests_sub_swap m m' s P hP hx hne E
        h1 h2 h3, map_sub, mapLegsCls_trans, placedForests, mapLegsCls_trans]
    congr 3
    refine Equiv.ext fun z => ?_
    simp only [Equiv.trans_apply, ← ha, ← hc, D.legPlaces.injective.swap_apply]
  rw [jValue, jValue, jValue, hfuse, hgraph, ← mapLegsCls_trans]
  refine (congrArg _ (pairCls_mapLegsCls δ π _ _)).trans ?_
  rw [pairCls_fuseLegsCls, hkey, map_sub, map_sub]
  rfl

variable (R κ) in
/-- The map `j_n` of Le, Murakami and Ohtsuki on Jacobi diagrams on intervals and circles. -/
def jMap (δ : R) (n : ℕ) (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) :
    TangleSpace R κ →ₗ[R] Space R Empty :=
  TangleSpace.lift (jValue R δ n) (fun _ _ h => jValue_iso δ n hκ h)
    (fun D v _ _ hij => jValue_swapSlots δ n D v hij) (fun D v w hD h => jValue_ihx δ n D v w hD h)
    (fun D s l₁ l₂ p q hpq _ hl => jValue_stu δ n D s l₁ l₂ p q hpq hl)
    (fun _ s _ hs _ => by rcases hκ s with h | h <;> rw [h] at hs <;> cases hs)

end Relations

end LMO

end
