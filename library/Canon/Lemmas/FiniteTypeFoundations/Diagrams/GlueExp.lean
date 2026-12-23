import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages
import Canon.Lemmas.Jacobi.GaussianParts.SumGlue

/-!
# Gluing pairs of coloured legs with weights

For a weight `w` of unordered pairs of colours, `glueExp δ w` takes a diagram to the sum over all
ways of gluing some of its legs in pairs, each pair weighted by `w` at its two colours: it is the
exponential of the second-order operator of one gluing. Two such operators compose by adding the
weights, which is the source of all rules of iterated gluing and integration.

## Main definitions and results

* `DiagramSpace.glueExp δ w`: the operator; `glueExp_glueExp`, `glueExp_zero`,
  `glueExp_recolour`.
* `DiagramSpace.keepLeft`: the map that forgets the diagrams with a leg of a colour in the second
  summand; `keepLeft_glueExp`.
* `DiagramSpace.wick δ w`: all legs of the colours in `S` glued in pairs; `wick_wick`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C D S T : Type}

/-- Recolouring the class of a graph with named legs composes the colours. -/
theorem recolour_ofSpace {L : Type} [Fintype L] [DecidableEq L] (f : C → D) (col : L → C)
    (x : Space k L) : recolour k f (ofSpace k col x) = ofSpace k (f ∘ col) x := by
  refine LinearMap.congr_fun (f := (recolour k f).toLinearMap.comp (ofSpace k col))
    (Space.hom_ext fun n G => ?_) x
  rw [LinearMap.comp_apply, ofSpace_of, AlgHom.toLinearMap_apply, recolour_of, ofSpace_of]

variable (δ : k)

/-- The gluings of some of the named legs of a graph in pairs, weighted by the colours of the two
legs of each pair, summed. -/
def glueExpAt (w : Sym2 C → k) {L : Type} [Fintype L] [DecidableEq L] (col : L → C) :
    Space k L →ₗ[k] DiagramSpace k C :=
  ∑ m : LegPairs L, pairWeight (fun z => w (z.map col)) m.1 •
    (ofSpace k fun x : {l : L // m.1 l = l} => col x.1).comp (Space.contract k δ m.1 m.2)

/-- The value of the sum of gluings of named legs. -/
theorem glueExpAt_apply (w : Sym2 C → k) {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Space k L) :
    glueExpAt δ w col x = ∑ m : LegPairs L, pairWeight (fun z => w (z.map col)) m.1 •
      ofSpace k (fun y : {l : L // m.1 l = l} => col y.1) (Space.contract k δ m.1 m.2 x) := by
  simp only [glueExpAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-- A bijection of the legs carries the pairings along. -/
def legPairsCongr {L M : Type} (e : L ≃ M) : LegPairs L ≃ LegPairs M :=
  (e.arrowCongr e).subtypeEquiv fun m => by
    refine ⟨fun h l => by simp [h], fun h l => ?_⟩
    simpa using h (e l)

/-- The value of a carried pairing at a carried leg. -/
theorem legPairsCongr_apply {L M : Type} (e : L ≃ M) (m : LegPairs L) (l : L) :
    (legPairsCongr e m).1 (e l) = e (m.1 l) := by
  simp [legPairsCongr]

/-- Renaming the legs does not change the sum of gluings. -/
theorem glueExpAt_relabelLegs (w : Sym2 C → k) {L M : Type} [Fintype L] [DecidableEq L]
    [Fintype M] [DecidableEq M] (e : L ≃ M) (col : M → C) (x : Space k L) :
    glueExpAt δ w col (Space.relabelLegs k e x) = glueExpAt δ w (col ∘ e) x := by
  rw [glueExpAt_apply, glueExpAt_apply]
  refine (Fintype.sum_equiv (legPairsCongr e) _ _ fun m => ?_).symm
  have h := legPairsCongr_apply e m
  rw [Space.contract_relabelLegs k δ e m.2 (legPairsCongr e m).2 h, ofSpace_relabelLegs,
    pairWeight_congr e (fun z => w (z.map (col ∘ e))) (fun z => w (z.map col))
      (fun z => by rw [Sym2.map_map]) m (legPairsCongr e m) h]
  rfl

/-- The sum over all gluings of some legs in pairs, each pair weighted by `w` at the two colours,
as a linear map of coloured diagrams. -/
def glueExp (w : Sym2 C → k) : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  lift (fun _ _ _ col => glueExpAt δ w col)
    fun _ _ _ _ _ _ e col x => glueExpAt_relabelLegs δ w e col x

/-- The value on a graph with named legs. -/
theorem glueExp_ofSpace (w : Sym2 C → k) {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Space k L) : glueExp δ w (ofSpace k col x) = glueExpAt δ w col x := by
  refine LinearMap.congr_fun (f := (glueExp δ w).comp (ofSpace k col))
    (Space.hom_ext fun n G => ?_) x
  rw [LinearMap.comp_apply, ofSpace_of, glueExp, lift_of, Diagram.cls_fin]

/-- The value on a coloured graph. -/
theorem glueExp_of (w : Sym2 C → k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) :
    glueExp δ w (of k G col) = glueExpAt δ w col (G.cls k) := by
  rw [← ofSpace_cls, glueExp_ofSpace]

/-- **Gluing twice adds the weights.** -/
theorem glueExp_glueExp (w₁ w₂ : Sym2 C → k) (x : DiagramSpace k C) :
    glueExp δ w₂ (glueExp δ w₁ x) = glueExp δ (w₁ + w₂) x := by
  refine LinearMap.congr_fun (f := (glueExp δ w₂).comp (glueExp δ w₁))
    (hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, glueExp_of, glueExp_of, glueExpAt_apply, glueExpAt_apply, map_sum]
  simp only [map_smul, glueExp_ofSpace, glueExpAt_apply]
  refine Eq.trans ?_ (sum_joinPairs (fun z => w₁ (z.map col)) (fun z => w₂ (z.map col))
    fun u : LegPairs L =>
      ofSpace k (fun y : {l : L // u.1 l = l} => col y.1)
        (Space.contract k δ u.1 u.2 (G.cls k)))
  refine Finset.sum_congr rfl fun m₁ _ => congrArg _ (Finset.sum_congr rfl fun m₂ _ => ?_)
  rw [contract_contract δ m₁.2 m₂.2, ofSpace_relabelLegs]
  simp only [Sym2.map_map]
  rfl

/-- Gluing with zero weights does nothing. -/
theorem glueExp_zero (x : DiagramSpace k C) : glueExp δ (0 : Sym2 C → k) x = x := by
  refine LinearMap.congr_fun (f := glueExp δ (0 : Sym2 C → k)) (g := LinearMap.id)
    (hom_ext fun n L _ _ G col => ?_) x
  rw [glueExp_of, glueExpAt_apply,
    Finset.sum_eq_single (⟨id, fun _ => rfl⟩ : LegPairs L)]
  · rw [contract_id, ofSpace_relabelLegs, ofSpace_cls, LinearMap.id_apply]
    have h : movedPairs (id : L → L) = ∅ := by simp [movedPairs]
    rw [pairWeight, h, Finset.prod_empty, one_smul]
    rfl
  · intro m _ hm
    obtain ⟨l, hl⟩ : ∃ l, m.1 l ≠ l := by
      by_contra h
      exact hm (Subtype.ext (funext fun l => not_not.mp fun e => h ⟨l, e⟩))
    rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs hl) rfl, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Gluing commutes with a change of colours that pulls the weights back. -/
theorem glueExp_recolour (w : Sym2 D → k) (f : C → D) (x : DiagramSpace k C) :
    glueExp δ w (recolour k f x) = recolour k f (glueExp δ (fun z => w (z.map f)) x) := by
  refine LinearMap.congr_fun (f := (glueExp δ w).comp (recolour k f).toLinearMap)
    (g := (recolour k f).toLinearMap.comp (glueExp δ fun z => w (z.map f)))
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, glueExp_of,
    glueExpAt_apply, map_sum, map_smul, recolour_ofSpace, Sym2.map_map]
  rfl

/-! ### Forgetting the diagrams with some colours -/

variable (k) in
open Classical in
/-- The part without colours in `S` of a graph with named legs. -/
def keepLeftAt {L : Type} [Fintype L] [DecidableEq L] (col : L → C ⊕ S) :
    Space k L →ₗ[k] DiagramSpace k C :=
  if h : ∀ l, (col l).isLeft = true then ofSpace k fun l => (col l).getLeft (h l) else 0

variable (k) in
/-- The part without legs of the colours in `S`, as a linear map. -/
def keepLeftHom : DiagramSpace k (C ⊕ S) →ₗ[k] DiagramSpace k C :=
  lift (fun _ _ _ col => keepLeftAt k col) fun L L' _ _ _ _ e col x => by
    by_cases h : ∀ l, (col l).isLeft = true
    · have h' : ∀ l, ((col ∘ e) l).isLeft = true := fun l => h (e l)
      rw [keepLeftAt, dif_pos h, keepLeftAt, dif_pos h', ofSpace_relabelLegs]
      rfl
    · have h' : ¬ ∀ l, ((col ∘ e) l).isLeft = true := fun h' => h fun l => by
        simpa using h' (e.symm l)
      rw [keepLeftAt, dif_neg h, keepLeftAt, dif_neg h']
      rfl

/-- A graph all of whose colours are on the left. -/
theorem keepLeftHom_of_forall {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) : keepLeftHom k (of k G fun l => (Sum.inl (col l) : C ⊕ S)) = of k G col := by
  classical
  have h : ∀ l, ((Sum.inl (col l) : C ⊕ S)).isLeft = true := fun l => rfl
  rw [keepLeftHom, lift_of, keepLeftAt, dif_pos h, ofSpace_cls]
  rfl

/-- A graph with a colour on the right is forgotten. -/
theorem keepLeftHom_of_inr {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C ⊕ S) {l : L} {s : S} (h : col l = Sum.inr s) :
    keepLeftHom k (of k G col) = 0 := by
  classical
  rw [keepLeftHom, lift_of, keepLeftAt, dif_neg fun h' => by simpa [h] using h' l]
  rfl

/-- A colouring either has all its values on the left or has a value on the right. -/
theorem colours_left_or_right {L : Type} (col : L → C ⊕ S) :
    (∃ c : L → C, col = fun l => Sum.inl (c l)) ∨ ∃ l s, col l = Sum.inr s := by
  by_cases h : ∀ l, (col l).isLeft = true
  · exact Or.inl ⟨fun l => (col l).getLeft (h l), funext fun l => (Sum.inl_getLeft _ _).symm⟩
  · obtain ⟨l, hl⟩ := not_forall.mp h
    rcases hc : col l with c | s
    · simp [hc] at hl
    · exact Or.inr ⟨l, s, hc⟩

variable (k) in
/-- The map that forgets the diagrams with a leg of a colour in `S`; it is a map of algebras. -/
def keepLeft : DiagramSpace k (C ⊕ S) →ₐ[k] DiagramSpace k C :=
  AlgHom.ofLinearMap (keepLeftHom k)
    (by
      rw [one_def, one_def]
      exact (congrArg (fun c => keepLeftHom k (of k _ c)) (funext fun l => l.elim0)).trans
        (keepLeftHom_of_forall _ _))
    (fun x y => by
      have h : (mulHom k (C ⊕ S)).compr₂ (keepLeftHom k) =
          (mulHom k C).compl₁₂ (keepLeftHom k) (keepLeftHom k) := by
        refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of]
        rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
        · rcases colours_left_or_right col' with ⟨c', rfl⟩ | ⟨l, s, hl⟩
          · rw [keepLeftHom_of_forall, keepLeftHom_of_forall, mulHom_of_of]
            refine Eq.trans (congrArg (fun c => keepLeftHom k (of k (G.sum H) c))
              (funext fun l => ?_)) (keepLeftHom_of_forall _ (Sum.elim c c'))
            rcases l with l | l <;> rfl
          · rw [keepLeftHom_of_inr _ _ (l := Sum.inr l) hl, keepLeftHom_of_inr H col' hl,
              map_zero]
        · rw [keepLeftHom_of_inr _ _ (l := Sum.inl l) hl, keepLeftHom_of_inr G col hl,
            map_zero, LinearMap.zero_apply]
      exact LinearMap.congr_fun (LinearMap.congr_fun h x) y)

/-- A graph all of whose colours are on the left keeps them. -/
theorem keepLeft_of {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) :
    keepLeft k (of k G fun l => (Sum.inl (col l) : C ⊕ S)) = of k G col :=
  keepLeftHom_of_forall G col

/-- A graph with a colour on the right is forgotten. -/
theorem keepLeft_of_inr {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C ⊕ S)
    {l : L} {s : S} (h : col l = Sum.inr s) : keepLeft k (of k G col) = 0 :=
  keepLeftHom_of_inr G col h

/-- Colours put on the left are kept. -/
theorem keepLeft_recolour_inl (x : DiagramSpace k C) :
    keepLeft k (recolour k (Sum.inl : C → C ⊕ S) x) = x := by
  refine LinearMap.congr_fun
    (f := (keepLeft k).toLinearMap.comp (recolour k (Sum.inl : C → C ⊕ S)).toLinearMap)
    (g := LinearMap.id) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, LinearMap.id_apply]
  exact keepLeft_of G col

/-- Forgetting commutes with a change of the colours that are kept. -/
theorem keepLeft_recolour_map (f : C → D) (g : S → T) (x : DiagramSpace k (C ⊕ S)) :
    keepLeft k (recolour k (Sum.map f g) x) = recolour k f (keepLeft k x) := by
  refine LinearMap.congr_fun
    (f := (keepLeft k).toLinearMap.comp (recolour k (Sum.map f g)).toLinearMap)
    (g := (recolour k f).toLinearMap.comp (keepLeft k).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of]
  rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
  · rw [keepLeft_of, recolour_of]
    exact keepLeft_of G (f ∘ c)
  · rw [keepLeft_of_inr G _ (l := l) (s := g s) (by simp [hl]), keepLeft_of_inr G col hl,
      map_zero]

/-- Forgetting two sets of colours one after the other is forgetting both. -/
theorem keepLeft_keepLeft (x : DiagramSpace k ((C ⊕ T) ⊕ S)) :
    keepLeft k (keepLeft k x) = keepLeft k (recolour k (Equiv.sumAssoc C T S) x) := by
  refine LinearMap.congr_fun
    (f := (keepLeft k).toLinearMap.comp (keepLeft k).toLinearMap)
    (g := (keepLeft k).toLinearMap.comp (recolour k (Equiv.sumAssoc C T S)).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of]
  rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
  · rw [keepLeft_of]
    rcases colours_left_or_right c with ⟨d, rfl⟩ | ⟨l, t, hl⟩
    · rw [keepLeft_of]
      exact (keepLeft_of G d).symm
    · rw [keepLeft_of_inr G c hl,
        keepLeft_of_inr G _ (l := l) (s := Sum.inl t) (by simp [hl])]
  · rw [keepLeft_of_inr G col hl,
      keepLeft_of_inr G _ (l := l) (s := Sum.inr s) (by simp [hl]), map_zero]

/-- Weights that vanish at the colours in `S` commute with forgetting them. -/
theorem keepLeft_glueExp (w : Sym2 (C ⊕ S) → k) (hw : ∀ s c, w s(Sum.inr s, c) = 0)
    (x : DiagramSpace k (C ⊕ S)) :
    keepLeft k (glueExp δ w x) = glueExp δ (fun z => w (z.map Sum.inl)) (keepLeft k x) := by
  refine LinearMap.congr_fun (f := (keepLeft k).toLinearMap.comp (glueExp δ w))
    (g := (glueExp δ fun z => w (z.map Sum.inl)).comp (keepLeft k).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
  · rw [keepLeft_of, show of k G (fun l => (Sum.inl (c l) : C ⊕ S)) =
      recolour k Sum.inl (of k G c) from (recolour_of _ G c).symm, glueExp_recolour,
      keepLeft_recolour_inl]
  · rw [keepLeft_of_inr G col hl, map_zero, glueExp_of, glueExpAt_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.1 l = l
    · rw [map_smul]
      suffices h : (keepLeft k).toLinearMap.comp
          (ofSpace k fun y : {l : L // m.1 l = l} => col y.1) = 0 by
        rw [show keepLeft k (ofSpace k (fun y : {l : L // m.1 l = l} => col y.1) _) = 0 from
          LinearMap.congr_fun h _, smul_zero]
      refine Space.hom_ext fun n' H => ?_
      rw [LinearMap.comp_apply, ofSpace_of, AlgHom.toLinearMap_apply,
        keepLeft_of_inr H _ (l := ⟨l, hm⟩) hl]
      rfl
    · rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs hm) (by simp [hl, hw]), zero_smul,
        map_zero]

/-! ### All legs of some colours glued -/

/-- A weight of pairs of colours in `S` as a weight of pairs in `C ⊕ S`, zero on the other
pairs. -/
def rightWeight (w : Sym2 S → k) : Sym2 (C ⊕ S) → k :=
  Sym2.lift ⟨fun a b => Sum.elim 0 (fun s => Sum.elim 0 (fun t => w s(s, t)) b) a,
    by rintro (a | a) (b | b) <;> simp [Sym2.eq_swap]⟩

@[simp]
theorem rightWeight_inr (w : Sym2 S → k) (s t : S) :
    rightWeight (C := C) w s(Sum.inr s, Sum.inr t) = w s(s, t) := rfl

@[simp]
theorem rightWeight_inl (w : Sym2 S → k) (c : C) (b : C ⊕ S) :
    rightWeight w s(Sum.inl c, b) = 0 := rfl

@[simp]
theorem rightWeight_inl' (w : Sym2 S → k) (c : C) (b : C ⊕ S) :
    rightWeight w s(b, Sum.inl c) = 0 := by
  rw [Sym2.eq_swap, rightWeight_inl]

/-- All legs of the colours in `S` glued in pairs, each pair weighted by `w` at its two colours,
with the other legs kept; a diagram with an odd number of such legs goes to zero. -/
def wick (w : Sym2 S → k) : DiagramSpace k (C ⊕ S) →ₗ[k] DiagramSpace k C :=
  (keepLeft k).toLinearMap.comp (glueExp δ (rightWeight w))

theorem wick_apply (w : Sym2 S → k) (x : DiagramSpace k (C ⊕ S)) :
    wick δ w x = keepLeft k (glueExp δ (rightWeight w) x) := rfl

/-- **Gluing the legs of two sets of colours in two stages.** -/
theorem wick_wick (wS : Sym2 S → k) (wT : Sym2 T → k) (w : Sym2 (T ⊕ S) → k)
    (hTT : ∀ a b, w s(Sum.inl a, Sum.inl b) = wT s(a, b))
    (hSS : ∀ a b, w s(Sum.inr a, Sum.inr b) = wS s(a, b))
    (hTS : ∀ a b, w s(Sum.inl a, Sum.inr b) = 0) (x : DiagramSpace k ((C ⊕ T) ⊕ S)) :
    wick δ wT (wick δ wS x) = wick δ w (recolour k (Equiv.sumAssoc C T S) x) := by
  set e : (C ⊕ T) ⊕ S → C ⊕ (T ⊕ S) := ⇑(Equiv.sumAssoc C T S) with he
  set v : Sym2 ((C ⊕ T) ⊕ S) → k :=
    (fun z => rightWeight (C := C) w (z.map e)) - rightWeight wS with hv
  have hv0 : ∀ s c, v s(Sum.inr s, c) = 0 := by
    rintro s ((c | t) | s')
    · simp [hv, he]
    · simp only [hv, he, Pi.sub_apply, Sym2.map_mk, Equiv.sumAssoc_apply_inr,
        Equiv.sumAssoc_apply_inl_inr, rightWeight_inr, rightWeight_inl', sub_zero]
      rw [Sym2.eq_swap, hTS]
    · simp [hv, he, hSS]
  have hvT : (fun z : Sym2 (C ⊕ T) => v (z.map Sum.inl)) = rightWeight wT := by
    funext z
    induction z using Sym2.ind with
    | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp [hv, he, hTT]
  have h1 : glueExp δ (fun z => rightWeight (C := C) w (z.map e)) x =
      glueExp δ v (glueExp δ (rightWeight wS) x) := by
    rw [glueExp_glueExp, hv, add_sub_cancel]
  rw [wick_apply, wick_apply, wick_apply, ← hvT, ← keepLeft_glueExp δ v hv0, ← h1,
    keepLeft_keepLeft, glueExp_recolour]

end DiagramSpace

end FiniteTypeFoundations

end
