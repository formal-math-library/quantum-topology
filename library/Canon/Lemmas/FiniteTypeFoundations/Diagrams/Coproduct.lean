import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExp
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueLoops
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Mix
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingAssoc
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.KeepPlain

/-!
# The coproduct of coloured diagrams as a doubling of the colours

Each component of a coloured graph is sent to one of two copies of the colours. The sum over all
ways of doing this is a map of algebras to the diagrams coloured by `C ⊕ C`, which stands for the
coproduct, and it commutes with the changes of colours and with weighted gluing.

## Main definitions and results

* `Jacobi.Diagram.IsSideChoice`: a choice of a copy that is constant on the components.
* `DiagramSpace.coproduct`: the map of algebras.
* `DiagramSpace.coproduct_of_connected`: a connected diagram goes to the sum of its two copies.
* `DiagramSpace.coproduct_recolour`, `coproduct_mix`, `coproduct_keepLeft`, `coproduct_glueExp`,
  `coproduct_wick`: compatibility with the operations.
-/

noncomputable section

namespace Jacobi.Diagram

variable {V W L M : Type*}

/-- A choice of one of two sides at every vertex and leg that is constant along the edges. -/
def IsSideChoice (G : Diagram V L) (c : V ⊕ L → Bool) : Prop :=
  ∀ x, c (vertexOf (G.pair x)) = c (vertexOf x)

/-- A side choice is constant on linked vertices and legs. -/
theorem IsSideChoice.linked {G : Diagram V L} {c : V ⊕ L → Bool} (hc : G.IsSideChoice c)
    {a b : V ⊕ L} (h : G.Linked a b) : c a = c b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl⟩ := hbc
    exact ih.trans (hc x).symm

/-- The side choices are the functions constant on the components. -/
theorem isSideChoice_iff_linked {G : Diagram V L} {c : V ⊕ L → Bool} :
    G.IsSideChoice c ↔ ∀ a b, G.Linked a b → c a = c b :=
  ⟨fun hc _ _ h => hc.linked h, fun h x => (h _ _ (G.linked_pair x)).symm⟩

/-- Side choices correspond under renaming. -/
theorem isSideChoice_map_iff (G : Diagram V L) (f : V ≃ W) (g : L ≃ M) (c : W ⊕ M → Bool) :
    (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).IsSideChoice c ↔
      G.IsSideChoice (c ∘ Sum.map f g) := by
  set e := Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g
  have hv : ∀ x, vertexOf (e x) = Sum.map f g (vertexOf x) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  refine ⟨fun h x => ?_, fun h y => ?_⟩
  · have := h (e x)
    rwa [map_pair_apply, hv, hv] at this
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [map_pair_apply, hv, hv]
    exact h x

/-- A side choice of a disjoint union is one on each part. -/
theorem isSideChoice_sum_iff (G : Diagram V L) (H : Diagram W M)
    (c : (V ⊕ W) ⊕ (L ⊕ M) → Bool) :
    (G.sum H).IsSideChoice c ↔ G.IsSideChoice (c ∘ Sum.map Sum.inl Sum.inl) ∧
      H.IsSideChoice (c ∘ Sum.map Sum.inr Sum.inr) := by
  refine ⟨fun h => ⟨fun x => ?_, fun y => ?_⟩, fun h z => ?_⟩
  · have := h (sumEquiv V W L M (Sum.inl x))
    rwa [sum_pair_inl, vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl] at this
  · have := h (sumEquiv V W L M (Sum.inr y))
    rwa [sum_pair_inr, vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr] at this
  · obtain ⟨x | y, rfl⟩ := (sumEquiv V W L M).surjective z
    · rw [sum_pair_inl, vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl]
      exact h.1 x
    · rw [sum_pair_inr, vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr]
      exact h.2 y

variable [DecidableEq V] [DecidableEq L]

/-- Exchanging two half-edges at a vertex keeps the side choices. -/
theorem isSideChoice_swap_slots_iff (G : Diagram V L) (c : V ⊕ L → Bool) (v : V) (i j : Fin 3) :
    (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).IsSideChoice c ↔
      G.IsSideChoice c := by
  simp only [isSideChoice_iff_linked]
  exact forall₂_congr fun p q => imp_congr_left (linked_conj_swap_iff G
    (Sum.inl (v, i)) (Sum.inl (v, j))
    (Linked.refl G (Sum.inl v)) (Linked.refl _ (Sum.inl v)) p q)

/-- The exchanges of IHX keep the side choices. -/
theorem isSideChoice_ihx_iff {G : Diagram V L} (c : V ⊕ L → Bool) {v w : V} {j : Fin 3}
    (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).IsSideChoice c ↔
      G.IsSideChoice c := by
  have h1 : G.Linked (Sum.inl v) (Sum.inl w) := by
    have h := G.linked_pair (Sum.inl (v, 0))
    rwa [hG] at h
  simp only [isSideChoice_iff_linked]
  exact forall₂_congr fun p q => imp_congr_left (linked_conj_swap_iff G
    (Sum.inl (v, 2)) (Sum.inl (w, j)) h1
    (Linked.conj_swap_ihx hG (by decide) hj h1) p q)

end Jacobi.Diagram

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C D S : Type}

/-- The colours of the legs after a choice of sides. -/
def sideColour {V L : Type} (col : L → C) (c : V ⊕ L → Bool) : L → C ⊕ C :=
  fun l => cond (c (Sum.inr l)) (Sum.inr (col l)) (Sum.inl (col l))

open Classical in
variable (k) in
/-- The sum over the side choices of one coloured graph. -/
def sideSum {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) :
    DiagramSpace k (C ⊕ C) :=
  ∑ c : V ⊕ L → Bool, if G.IsSideChoice c then of k G (sideColour col c) else 0

open Classical in
/-- Renaming does not change the sum over the side choices. -/
theorem sideSum_map {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (f : V ≃ W) (g : L ≃ M) (G : Diagram V L) (col : M → C) :
    sideSum k (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) col =
      sideSum k G (col ∘ g) := by
  simp only [sideSum, Diagram.isSideChoice_map_iff]
  refine Fintype.sum_equiv ((Equiv.sumCongr f g).arrowCongr (Equiv.refl Bool)).symm _ _
    fun c => if_congr Iff.rfl ?_ rfl
  exact of_map G f g _ _ fun l => rfl

open Classical in
/-- Exchanging two half-edges at a vertex changes the sign of the sum over the side choices. -/
theorem sideSum_swap_slots {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L) (col : L → C) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    sideSum k (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col = -sideSum k G col := by
  simp only [sideSum, Diagram.isSideChoice_swap_slots_iff, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    split_ifs
    · exact of_swap_slots G _ v hij
    · exact neg_zero.symm

open Classical in
/-- The sum over the side choices satisfies IHX. -/
theorem sideSum_ihx {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L) (col : L → C) {v w : V} (hvw : v ≠ w)
    (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    sideSum k G col = sideSum k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
      sideSum k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col := by
  simp only [sideSum, fun c => Diagram.isSideChoice_ihx_iff c hG (j := 1) (by decide),
    fun c => Diagram.isSideChoice_ihx_iff c hG (j := 2) (by decide), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    split_ifs
    · exact of_ihx G _ hvw hG
    · exact (add_zero 0).symm

/-- Renaming the vertices does not change the sum over the side choices. -/
theorem sideSum_relabel {V W L : Type} [Fintype V] [Fintype W] [Fintype L] (f : V ≃ W)
    (G : Diagram V L) (col : L → C) : sideSum k (G.relabel f) col = sideSum k G col :=
  sideSum_map f (Equiv.refl L) G col

/-- Renamed legs carry the sum over the side choices along. -/
theorem sideSum_relabelLegs {V L L' : Type} [Fintype V] [Fintype L] [Fintype L'] (e : L ≃ L')
    (G : Diagram V L) (col : L' → C) : sideSum k (G.relabelLegs e) col = sideSum k G (col ∘ e) :=
  sideSum_map (Equiv.refl V) e G col

variable (k C) in
/-- The sum over the side choices, as a linear map. -/
def coproductHom : DiagramSpace k C →ₗ[k] DiagramSpace k (C ⊕ C) :=
  lift
    (fun L _ _ col => Space.lift (fun n G => sideSum k G col)
      (fun n G f => sideSum_relabel f G col)
      (fun n G v i j hij => sideSum_swap_slots G col v hij)
      (fun n G v w hvw h => sideSum_ihx G col hvw h))
    (fun L L' _ _ _ _ e col x => by
      induction x using Space.induction_on with
      | h0 => simp
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx]
      | hof n G =>
        rw [Space.relabelLegs_of, Space.lift_of, Space.lift_of]
        exact sideSum_relabelLegs e G col)

theorem coproductHom_of {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) :
    coproductHom k C (of k G col) = sideSum k G col := by
  classical
  rw [coproductHom, lift_of, Diagram.cls, Space.lift_of]
  exact sideSum_relabel _ G col

open Classical in
/-- The side choices of a disjoint union are the pairs of choices. -/
theorem sideSum_sum {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (H : Diagram W M) (col : L → C) (col' : M → C) :
    sideSum k (G.sum H) (Sum.elim col col') =
      mulHom k (C ⊕ C) (sideSum k G col) (sideSum k H col') := by
  simp only [sideSum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  let e : ((V ⊕ W) ⊕ (L ⊕ M) → Bool) ≃ (V ⊕ L → Bool) × (W ⊕ M → Bool) :=
    ((Equiv.sumSumSumComm V W L M).arrowCongr (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (V ⊕ L) (W ⊕ M) Bool)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr (by congr!) fun c _ => ?_
  rw [show (e c).1 = c ∘ Sum.map Sum.inl Sum.inl from funext (by rintro (v | l) <;> rfl),
    show (e c).2 = c ∘ Sum.map Sum.inr Sum.inr from funext (by rintro (v | l) <;> rfl)]
  by_cases h : (G.sum H).IsSideChoice c
  · obtain ⟨h1, h2⟩ := (Diagram.isSideChoice_sum_iff G H c).mp h
    rw [if_pos h, if_pos h1, if_pos h2, mulHom_of_of]
    exact congrArg (of k _) (funext fun z => by rcases z with l | l <;> rfl)
  · rw [if_neg h]
    rcases not_and_or.mp (mt (Diagram.isSideChoice_sum_iff G H c).mpr h) with h1 | h2
    · rw [if_neg h1, map_zero, LinearMap.zero_apply]
    · rw [if_neg h2, map_zero]

variable (k C) in
/-- The coproduct: every component goes to one of the two copies of the colours, in all ways. -/
def coproduct : DiagramSpace k C →ₐ[k] DiagramSpace k (C ⊕ C) :=
  AlgHom.ofLinearMap (coproductHom k C)
    (by
      classical
      rw [one_def, one_def, coproductHom_of, sideSum,
        Fintype.sum_subsingleton _ (fun z => z.elim (fun v => v.elim0) fun l => l.elim0),
        if_pos (show Diagram.IsSideChoice _ _ from fun x => by
          rcases x with ⟨v, -⟩ | l <;> [exact v.elim0; exact l.elim0])]
      exact congrArg (of k _) (funext fun l => l.elim0))
    (fun x y => by
      have h : (mulHom k C).compr₂ (coproductHom k C) =
          (mulHom k (C ⊕ C)).compl₁₂ (coproductHom k C) (coproductHom k C) := by
        refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of,
          coproductHom_of, sideSum_sum]
      exact LinearMap.congr_fun (LinearMap.congr_fun h x) y)

/-- The coproduct of a coloured graph. -/
theorem coproduct_of {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) :
    coproduct k C (of k G col) = sideSum k G col :=
  coproductHom_of G col

open Classical in
/-- **The coproduct of a connected diagram** is the sum of its two copies. -/
theorem coproduct_of_connected {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) (hG : G.Connected) : coproduct k C (of k G col) =
      recolour k Sum.inl (of k G col) + recolour k Sum.inr (of k G col) := by
  obtain ⟨a⟩ := hG.1
  rw [coproduct_of, sideSum, recolour_of, recolour_of,
    Fintype.sum_eq_add (fun _ => false) (fun _ => true) (fun e => Bool.false_ne_true
      (congrFun e a))]
  · rw [if_pos (show G.IsSideChoice _ from fun _ => rfl),
      if_pos (show G.IsSideChoice _ from fun _ => rfl)]
    rfl
  · rintro c ⟨h1, h2⟩
    refine if_neg fun hc => ?_
    have : ∀ b, c b = c a := fun b => hc.linked (hG.2 b a)
    rcases hca : c a with _ | _
    · exact h1 (funext fun b => (this b).trans hca)
    · exact h2 (funext fun b => (this b).trans hca)

/-- The coproduct commutes with a change of colours. -/
theorem coproduct_recolour (u : C → D) (x : DiagramSpace k C) :
    coproduct k D (recolour k u x) = recolour k (Sum.map u u) (coproduct k C x) := by
  classical
  refine LinearMap.congr_fun (f := (coproduct k D).toLinearMap.comp (recolour k u).toLinearMap)
    (g := (recolour k (Sum.map u u)).toLinearMap.comp (coproduct k C).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, coproduct_of, sideSum,
    map_sum, apply_ite, map_zero]
  exact Finset.sum_congr rfl fun c _ => if_congr Iff.rfl (congrArg (of k G) (funext fun l => by
    simp only [sideColour, Function.comp_apply]; cases c (Sum.inr l) <;> rfl)) rfl

/-- The colours of both copies replaced linearly in the same way. -/
def doubleMatrix (M : C → D → k) : C ⊕ C → D ⊕ D → k :=
  Sum.elim (fun a => Sum.elim (M a) 0) fun a => Sum.elim 0 (M a)

/-- The coproduct commutes with a linear change of colours. -/
theorem coproduct_mix [Fintype D] (M : C → D → k) (x : DiagramSpace k C) :
    coproduct k D (mix M x) = mix (doubleMatrix M) (coproduct k C x) := by
  classical
  refine LinearMap.congr_fun (f := (coproduct k D).toLinearMap.comp (mix M).toLinearMap)
    (g := (mix (doubleMatrix M)).toLinearMap.comp (coproduct k C).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  have hof : ∀ {C D : Type} [Fintype D] (M : C → D → k) (col : L → C),
      mix M (of k G col) = ∑ f : L → D, (∏ l, M (col l) (f l)) • of k G f :=
    fun M col => mixHom_of M G col
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hof, map_sum, map_smul,
    coproduct_of, sideSum, Finset.smul_sum, apply_ite, map_zero, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · refine Fintype.sum_of_injective (fun f => sideColour f c) (fun f f' h => funext fun l => ?_)
      _ _ (fun F hF => ?_) fun f => congrArg (· • _) (Finset.prod_congr rfl fun l _ => ?_)
    · have := congrFun h l
      simp only [sideColour] at this
      cases hl : c (Sum.inr l) <;> simpa [hl] using this
    · obtain ⟨l, hl⟩ : ∃ l, doubleMatrix M (sideColour col c l) (F l) = 0 := by
        by_contra hne
        refine hF ⟨fun l => Sum.elim id id (F l), funext fun l => ?_⟩
        have hl : doubleMatrix M (sideColour col c l) (F l) ≠ 0 := fun e => hne ⟨l, e⟩
        simp only [sideColour] at hl ⊢
        cases hb : c (Sum.inr l) <;> rcases hFl : F l with d | d <;>
          simp [hb, hFl, doubleMatrix] at hl ⊢
      rw [Finset.prod_eq_zero (Finset.mem_univ l) hl, zero_smul]
    · simp only [sideColour]
      cases c (Sum.inr l) <;> rfl
  · exact Finset.sum_eq_zero fun f _ => rfl

/-- The coproduct commutes with forgetting the diagrams with some colours. -/
theorem coproduct_keepLeft (x : DiagramSpace k (C ⊕ S)) :
    coproduct k C (keepLeft k x) =
      keepLeft k (recolour k (Equiv.sumSumSumComm C S C S) (coproduct k (C ⊕ S) x)) := by
  classical
  refine LinearMap.congr_fun (f := (coproduct k C).toLinearMap.comp (keepLeft k).toLinearMap)
    (g := (keepLeft k).toLinearMap.comp ((recolour k (Equiv.sumSumSumComm C S C S)).toLinearMap.comp
      (coproduct k (C ⊕ S)).toLinearMap))
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coproduct_of, sideSum, map_sum,
    apply_ite, map_zero, recolour_of]
  rcases colours_left_or_right col with ⟨d, rfl⟩ | ⟨l, s, hl⟩
  · rw [keepLeft_of, coproduct_of, sideSum]
    refine Finset.sum_congr rfl fun c _ => if_congr Iff.rfl ?_ rfl
    refine (keepLeft_of G (sideColour d c)).symm.trans (congrArg (fun u => keepLeft k (of k G u))
      (funext fun l => ?_))
    simp only [sideColour, Function.comp_apply]
    cases c (Sum.inr l) <;> rfl
  · rw [keepLeft_of_inr G col hl, map_zero]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    split_ifs
    · refine keepLeft_of_inr G _ (l := l) (s := cond (c (Sum.inr l)) (Sum.inr s) (Sum.inl s)) ?_
      simp only [sideColour, Function.comp_apply, hl]
      cases c (Sum.inr l) <;> rfl
    · rfl

/-- A chain of glued edges stays on one side of a side choice that respects the gluing. -/
theorem eq_of_reach_of_isSideChoice {V L : Type} {G : Diagram V L} {m : L → L}
    {c : V ⊕ L → Bool} (hc : G.IsSideChoice c) (hm : ∀ l, c (Sum.inr (m l)) = c (Sum.inr l))
    {x y : HalfEdge V L} (h : G.Reach m x y) :
    c (Diagram.vertexOf y) = c (Diagram.vertexOf x) := by
  induction h with
  | refl => rfl
  | @tail b d _ hbd ih =>
    rcases hbd with rfl | rfl
    · exact (hc b).trans ih
    · refine Eq.trans ?_ ih
      rcases b with p | l
      · rfl
      · exact hm l

open Classical in
/-- **The side choices of a gluing without circles** are those of the graph that respect the
pairs. -/
theorem sum_isSideChoice_glue {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {G : Diagram V L} {m : L → L} (hm : ∀ l, m (m l) = l) (h : G.GlueValid m)
    (hloop : G.glueLoops m = 0) {A : Type*} [AddCommMonoid A]
    (F : (V ⊕ {l // m l = l} → Bool) → A) :
    (∑ c : V ⊕ L → Bool, if G.IsSideChoice c ∧ ∀ l, c (Sum.inr (m l)) = c (Sum.inr l) then
      F (c ∘ Sum.map id Subtype.val) else 0) =
      ∑ c : V ⊕ {l // m l = l} → Bool, if (G.glue m h).IsSideChoice c then F c else 0 := by
  have hend : ∀ z : HalfEdge V L, ∃ y : HalfEdge V {l // m l = l},
      G.Reach m z (Diagram.glueIncl m y) := fun z => by
    have hz : ¬ OnCircle G m z := fun hz => by
      rw [glueLoops_eq_ncard_loopClasses hm, Set.ncard_eq_zero] at hloop
      exact Set.eq_empty_iff_forall_notMem.mp hloop _ ⟨z, hz, rfl⟩
    simp only [OnCircle, not_forall, not_not] at hz
    obtain ⟨y, hy, hy'⟩ := hz
    rcases y with p | l
    · exact ⟨Sum.inl p, hy⟩
    · exact ⟨Sum.inr ⟨l, Sum.inr_injective hy'⟩, hy⟩
  choose y hy using hend
  have hincl : ∀ u : HalfEdge V {l // m l = l},
      Diagram.vertexOf (Diagram.glueIncl m u) = Sum.map id Subtype.val (Diagram.vertexOf u) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hpair : ∀ {u v : HalfEdge V {l // m l = l}}, u ≠ v →
      G.Reach m (Diagram.glueIncl m u) (Diagram.glueIncl m v) →
        (G.glue m h).pair u = v := fun huv hr => Diagram.glueIncl_injective m (by
    rw [Diagram.glueIncl_glue_pair]
    exact G.glueEnd_eq_of_reach hm (Diagram.legMap_glueIncl m _) (Diagram.legMap_glueIncl m _)
      (fun e => huv (Diagram.glueIncl_injective m e.symm)) hr)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => c ∘ Sum.map id Subtype.val)
    (fun c => Sum.elim (fun v => c (Sum.inl v)) fun l => c (Diagram.vertexOf (y (Sum.inr l))))
    ?_ ?_ ?_ ?_ fun c _ => rfl
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro u
    simp only [Function.comp_apply, ← hincl, Diagram.glueIncl_glue_pair]
    exact eq_of_reach_of_isSideChoice hc.1 hc.2 (Diagram.reach_glueEnd G m _)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hsame : ∀ u w, G.Reach m (Diagram.glueIncl m u) (Diagram.glueIncl m w) →
        c (Diagram.vertexOf w) = c (Diagram.vertexOf u) := fun u w hr => by
      by_cases huw : u = w
      · rw [huw]
      · rw [← hpair huw hr]
        exact hc u
    have hy' : ∀ z z', G.Reach m z z' →
        c (Diagram.vertexOf (y z')) = c (Diagram.vertexOf (y z)) := fun z z' hr =>
      hsame _ _ (((hy z).symm hm).trans (hr.trans (hy z')))
    have hext : ∀ z, Sum.elim (fun v => c (Sum.inl v))
        (fun l => c (Diagram.vertexOf (y (Sum.inr l)))) (Diagram.vertexOf z) =
          c (Diagram.vertexOf (y z)) := by
      rintro (p | l)
      · exact (hsame (Sum.inl p) _ (hy (Sum.inl p))).symm
      · rfl
    exact ⟨fun z => by rw [hext, hext]; exact hy' _ _ (Diagram.reach_pair G m z),
      fun l => hy' (Sum.inr l) (Sum.inr (m l)) (Diagram.reach_legMap G m _)⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    funext a
    rcases a with v | l
    · rfl
    · simp only [Sum.elim_inr, Function.comp_apply, ← hincl]
      exact eq_of_reach_of_isSideChoice hc.1 hc.2 (hy _)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    funext a
    rcases a with v | ⟨l, hl⟩
    · rfl
    · have hr := hy (Sum.inr l)
      change c (Diagram.vertexOf (y (Sum.inr l))) = _
      by_cases he : (Sum.inr ⟨l, hl⟩ : HalfEdge V {l // m l = l}) = y (Sum.inr l)
      · rw [← he]; rfl
      · rw [← hpair he hr]
        exact hc (Sum.inr ⟨l, hl⟩)

open Classical in
/-- The weight of the pairs of a doubled colouring: zero if a pair joins two sides. -/
theorem pairWeight_sideColour {V L : Type} [Fintype L] [DecidableEq L] (w : Sym2 C → k)
    (col : L → C) (c : V ⊕ L → Bool) (m : LegPairs L) :
    pairWeight (fun z => blockWeight w w (z.map (sideColour col c))) m.1 =
      if ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l) then pairWeight (fun z => w (z.map col)) m.1
      else 0 := by
  split_ifs with h
  · refine Finset.prod_congr rfl fun z hz => ?_
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hz
    simp only [Sym2.map_mk, sideColour, h l]
    cases c (Sum.inr l) <;> simp [blockWeight]
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have hne : m.1 l ≠ l := fun e => hl (by rw [e])
    refine Finset.prod_eq_zero (mk_mem_movedPairs hne) ?_
    simp only [Sym2.map_mk, sideColour]
    cases h1 : c (Sum.inr l) <;> cases h2 : c (Sum.inr (m.1 l)) <;>
      simp_all [blockWeight]

/-- **The coproduct commutes with weighted gluing**, the weight acting on each side by itself. -/
theorem coproduct_glueExp (w : Sym2 C → k) (x : DiagramSpace k C) :
    coproduct k C (glueExp 0 w x) = glueExp 0 (blockWeight w w) (coproduct k C x) := by
  classical
  refine LinearMap.congr_fun (f := (coproduct k C).toLinearMap.comp (glueExp 0 w))
    (g := (glueExp 0 (blockWeight w w)).comp (coproduct k C).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, glueExp_of, glueExpAt_apply,
    coproduct_of, sideSum, map_sum, map_smul, apply_ite, map_zero, Space.contract_cls,
    ofSpace_cls]
  simp only [← Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  by_cases hloop : G.glueLoops m.1 = 0
  · simp only [hloop, pow_zero, one_smul, Finset.smul_sum, smul_ite, smul_zero]
    refine Eq.trans (Eq.trans (by congr!) (sum_isSideChoice_glue m.2
      (G.glueValid_of_involutive m.2) hloop fun c => pairWeight (fun z => w (z.map col)) m.1 •
        of k (G.glue m.1 (G.glueValid_of_involutive m.2))
          (sideColour (fun y => col y.1) c)).symm) ?_
    refine Finset.sum_congr (by congr!) fun c _ => ?_
    rw [pairWeight_sideColour, ite_smul, zero_smul, ite_and]
    exact if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) rfl
  · simp [zero_pow hloop]

/-- **The coproduct commutes with gluing all legs of some colours.** -/
theorem coproduct_wick (w : Sym2 S → k) (x : DiagramSpace k (C ⊕ S)) :
    coproduct k C (wick 0 w x) = wick 0 (blockWeight w w)
      (recolour k (Equiv.sumSumSumComm C S C S) (coproduct k (C ⊕ S) x)) := by
  have hw : (fun z => rightWeight (C := C ⊕ C) (blockWeight w w)
      (z.map (Equiv.sumSumSumComm C S C S))) =
      blockWeight (rightWeight (C := C) w) (rightWeight w) := by
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;> simp [blockWeight]
  rw [wick_apply, coproduct_keepLeft, coproduct_glueExp, wick_apply, glueExp_recolour, hw]

/-- The coproduct keeps the degree. -/
theorem coproduct_mem_degreePart (d : ℕ) (x : DiagramSpace k C) (hx : x ∈ degreePart k C d) :
    coproduct k C x ∈ degreePart k (C ⊕ C) d := by
  classical
  refine degreePart_induction (P := fun x => coproduct k C x ∈ degreePart k (C ⊕ C) d) hx
    (by simp) (fun n L _ _ G col hn => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha)
  rw [coproduct_of, sideSum]
  refine Submodule.sum_mem _ fun c _ => ?_
  split_ifs
  · exact of_mem_degreePart G _ (by rwa [Fintype.card_fin])
  · exact Submodule.zero_mem _

end DiagramSpace

end FiniteTypeFoundations

end
