/-
The homotopy coherent diagram of a coherent family of collections of little boxes.
-/
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.Burnside.CoherentBoxes
import Canon.Lemmas.HomotopyCoherent.Reduce

/-!
# The diagram of a coherent family of little boxes

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, and
assume that the sequences of composable non-identity morphisms of `C` have length at most `m`.
The disjoint box maps of a coherent family of collections of little boxes on these sequences
are the maps of a homotopy coherent diagram of wedges of spheres, and every map of this
diagram is the disjoint box map of a continuous family of collections of little boxes.

## Main results

* `Burnside.exists_diagram_boxes_of_coherent`: the diagram of a coherent family, with a
  continuous family of collections of little boxes for every sequence of composable
  morphisms, which is the given family on the sequences of non-identity morphisms.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

theorem ChainLengthLE.isChain {m : ℕ} (hC : ChainLengthLE C m) {x y : C} {p : Quiver.Path x y}
    (hp : NoIdentity p) (h0 : 0 < p.length) : IsChain m p :=
  ⟨hp, h0, hC p hp⟩

/-- The maps of a coherent family of collections of little boxes: the map of a chain is the
disjoint box map of its collection, and the map of the empty sequence is the identity. -/
noncomputable def refinementMap {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), NoIdentity p →
      C((Fin (p.length - 1) → unitInterval) × Wedge (F.obj ⟨x⟩).carrier k,
        Wedge (F.obj ⟨y⟩).carrier k)
  | _, _, .nil, _ => ContinuousMap.snd
  | _, _, .cons p f, hp =>
    ⟨fun q => induced (F.map (composePath (p.cons f)).toLoc).source
        (F.map (composePath (p.cons f)).toLoc).target
        (E (p.cons f) (hC.isChain hp (Nat.succ_pos _)) (extendSeq q.1)) q.2,
      have := (F.map (composePath (p.cons f)).toLoc).finite
      continuous_induced _ _ (fun s => E (p.cons f) (hC.isChain hp (Nat.succ_pos _)) (extendSeq s))
        ((hE.continuous _ _).comp continuous_extendSeq)⟩

/-- The map of a chain is the disjoint box map of its collection of little boxes, at any
sequence of parameters. -/
theorem refinementMap_apply {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) {x y : C} (p : Quiver.Path x y) (hp : NoIdentity p)
    (hc : IsChain m p) (t : ℕ → unitInterval) (a : Wedge (F.obj ⟨x⟩).carrier k) :
    refinementMap hC hE p hp (fun j => t j, a) =
      induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
        (E p hc t) a := by
  cases p with
  | nil => exact absurd hc.2.1 (lt_irrefl 0)
  | cons p f =>
    change induced _ _ (E (p.cons f) _ (extendSeq fun j : Fin ((p.cons f).length - 1) => t j)) a = _
    rw [hE.dep (p.cons f) _ (extendSeq fun j : Fin ((p.cons f).length - 1) => t j) t
      fun j hj => extendSeq_restrict t (by omega)]

/-- The composite of a sequence with no morphism is an identity, up to the equality of its
ends. -/
theorem composePath_of_length_eq_zero {x y : C} (q : Quiver.Path x y) (h : q.length = 0) :
    composePath q = eqToHom (Quiver.Path.eq_of_length_zero q h) := by
  cases q with
  | nil => rfl
  | cons q f => exact absurd h (Nat.succ_ne_zero _)

variable (F k) in
/-- The collection of the full boxes, one for every element of `F x`, labelled by the
correspondence of a morphism `f` of `C` that is an identity up to an equality of its ends,
through the unit 2-morphism of `F`. -/
noncomputable def unitBoxOfEq {x y : C} (hxy : x = y) {f : x ⟶ y} (hf : f = eqToHom hxy) :
    Config k (F.map f.toLoc).source := by
  subst hxy
  exact relabel (castHom F hf.symm) (relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)))

theorem unitBoxOfEq_rfl {x : C} {f : x ⟶ x} (hf : f = eqToHom rfl) :
    unitBoxOfEq F k rfl hf =
      relabel (castHom F hf.symm) (relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩))) :=
  rfl

theorem relabel_castHom_unitBoxOfEq {x y : C} (hxy : x = y) {f f' : x ⟶ y}
    (hf : f = eqToHom hxy) (hf' : f' = eqToHom hxy) (h : f = f') :
    relabel (castHom F h) (unitBoxOfEq F k hxy hf) = unitBoxOfEq F k hxy hf' := by
  subst h
  rfl

theorem induced_unitBoxOfEq {x : C} {f : x ⟶ x} (hf : f = eqToHom rfl)
    (a : Wedge (F.obj ⟨x⟩).carrier k) :
    induced (F.map f.toLoc).source (F.map f.toLoc).target (unitBoxOfEq F k rfl hf) a = a := by
  rw [unitBoxOfEq_rfl, induced_relabel]
  exact (induced_relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)) a).trans (induced_unitBox _ a)

open Classical in
/-- The collection of little boxes of a sequence `p` of composable morphisms at a sequence of
parameters, from a coherent family `E` on the chains: the collection of the sequence `red p`
without the identities of `p`, at the parameters `par s p`, and the collection of the full
boxes if `p` consists of identities. -/
noncomputable def refinementBoxes {m : ℕ} (hC : ChainLengthLE C m) (E : BoxFamily F k m)
    ⦃x y : C⦄ (p : Quiver.Path x y) (s : ℕ → unitInterval) :
    Config k (F.map (composePath p).toLoc).source :=
  if h : 0 < (red p).length then
    relabel (castHom F (composePath_red p)) (E (red p) (hC.isChain (noIdentity_red p) h) (par s p))
  else
    unitBoxOfEq F k (Quiver.Path.eq_of_length_zero (red p) (by omega))
      ((composePath_red p).symm.trans (composePath_of_length_eq_zero (red p) (by omega)))

theorem refinementBoxes_of_pos {m : ℕ} (hC : ChainLengthLE C m) (E : BoxFamily F k m) {x y : C}
    (p : Quiver.Path x y) (h : 0 < (red p).length) (s : ℕ → unitInterval) :
    refinementBoxes hC E p s = relabel (castHom F (composePath_red p))
      (E (red p) (hC.isChain (noIdentity_red p) h) (par s p)) :=
  dif_pos h

theorem refinementBoxes_of_not_pos {m : ℕ} (hC : ChainLengthLE C m) (E : BoxFamily F k m)
    {x y : C} (p : Quiver.Path x y) (h : ¬ 0 < (red p).length) (s : ℕ → unitInterval) :
    refinementBoxes hC E p s =
      unitBoxOfEq F k (Quiver.Path.eq_of_length_zero (red p) (by omega))
        ((composePath_red p).symm.trans (composePath_of_length_eq_zero (red p) (by omega))) :=
  dif_neg h

/-- The collections of a coherent family at two equal chains and at parameters that agree
are equal, up to the relabelling along the equality of the composites. -/
theorem Coherent.relabel_congr {m : ℕ} {E : BoxFamily F k m} (hE : Coherent F k E) {x y : C}
    {q q' : Quiver.Path x y} (h : q = q') (hq : IsChain m q) (hq' : IsChain m q')
    (hcomp : composePath q = composePath q') {σ σ' : ℕ → unitInterval}
    (hσ : ∀ l, l + 1 < q.length → σ l = σ' l) :
    relabel (castHom F hcomp) (E q hq σ) = E q' hq' σ' := by
  subst h
  rw [hE.dep q hq σ σ' hσ]
  rfl

/-- The collections of two sequences with the same sequence without identities, at
parameters that give the same parameters of that sequence, are equal, up to the relabelling
along the equality of the composites. -/
theorem refinementBoxes_congr {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) {x y : C} {p p' : Quiver.Path x y}
    (hcomp : composePath p = composePath p') (hred : red p = red p') {s s' : ℕ → unitInterval}
    (hpar : ∀ l, l + 1 < (red p).length → par s p l = par s' p' l) :
    refinementBoxes hC E p' s' = relabel (castHom F hcomp) (refinementBoxes hC E p s) := by
  by_cases h : 0 < (red p).length
  · have h' : 0 < (red p').length := hred ▸ h
    rw [refinementBoxes_of_pos hC E p h, refinementBoxes_of_pos hC E p' h',
      relabel_castHom_castHom,
      ← hE.relabel_congr hred (hC.isChain (noIdentity_red p) h) (hC.isChain (noIdentity_red p') h')
        (congrArg composePath hred) hpar,
      relabel_castHom_castHom]
  · have h' : ¬ 0 < (red p').length := hred ▸ h
    rw [refinementBoxes_of_not_pos hC E p h, refinementBoxes_of_not_pos hC E p' h']
    exact (relabel_castHom_unitBoxOfEq _ _ _ hcomp).symm

/-- The collection of a sequence depends only on the parameters between its morphisms. -/
theorem refinementBoxes_dep {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) {x y : C} (p : Quiver.Path x y) {s s' : ℕ → unitInterval}
    (h : ∀ j, j + 1 < p.length → s j = s' j) :
    refinementBoxes hC E p s = refinementBoxes hC E p s' :=
  (refinementBoxes_congr hC hE rfl rfl fun l _ => by rw [par_congr p h]).trans (relabel_id _)

/-- The collection of a chain is that of the family. -/
theorem refinementBoxes_of_isChain {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) {x y : C} (p : Quiver.Path x y) (hc : IsChain m p)
    (s : ℕ → unitInterval) : refinementBoxes hC E p s = E p hc s := by
  have h : 0 < (red p).length := by
    rw [red_of_noIdentity hc.1]
    exact hc.2.1
  rw [refinementBoxes_of_pos hC E p h]
  exact hE.relabel_congr (red_of_noIdentity hc.1) _ hc _ fun l hl =>
    par_of_noIdentity s hc.1 (by rwa [red_of_noIdentity hc.1] at hl)

/-- The collections of a sequence depend continuously on the parameters. -/
theorem continuous_refinementBoxes {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) {x y : C} (p : Quiver.Path x y) :
    Continuous (refinementBoxes hC E p) := by
  by_cases h : 0 < (red p).length
  · have hfun : refinementBoxes hC E p = fun s => relabel (castHom F (composePath_red p))
        (E (red p) (hC.isChain (noIdentity_red p) h) (par s p)) :=
      funext fun s => refinementBoxes_of_pos hC E p h s
    rw [hfun]
    exact (continuous_relabel _).comp ((hE.continuous _ _).comp (continuous_par p))
  · have hfun : refinementBoxes hC E p = fun _ =>
        unitBoxOfEq F k (Quiver.Path.eq_of_length_zero (red p) (by omega))
          ((composePath_red p).symm.trans (composePath_of_length_eq_zero (red p) (by omega))) :=
      funext fun s => refinementBoxes_of_not_pos hC E p h s
    rw [hfun]
    exact continuous_const

/-- The map of a sequence with no morphism, without identities, is the disjoint box map of
the collection of the full boxes. -/
theorem refinementMap_of_length_eq_zero {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k m}
    (hE : Coherent F k E) {x y : C} (q : Quiver.Path x y) (hq : NoIdentity q)
    (h0 : q.length = 0) {f : x ⟶ y} (hf : f = eqToHom (Quiver.Path.eq_of_length_zero q h0))
    (σ : Fin (q.length - 1) → unitInterval) (a : Wedge (F.obj ⟨x⟩).carrier k) :
    refinementMap hC hE q hq (σ, a) =
      induced (F.map f.toLoc).source (F.map f.toLoc).target
        (unitBoxOfEq F k (Quiver.Path.eq_of_length_zero q h0) hf) a := by
  cases q with
  | nil => exact (induced_unitBoxOfEq hf a).symm
  | cons q g => exact absurd h0 (Nat.succ_ne_zero _)

/-- **The diagram of a coherent family.** Let `C` be a category in which the sequences of
composable non-identity morphisms have length at most `m`. A coherent family `E` of
collections of `k`-dimensional little boxes on these sequences gives a homotopy coherent
diagram of wedges of `k`-dimensional spheres and, for every sequence of composable morphisms,
a continuous family of collections of little boxes whose disjoint box maps are the maps of the
diagram. On the sequences of non-identity morphisms these collections are those of `E`, and
they satisfy the rules for a parameter `0` and for a parameter `1`. -/
theorem exists_diagram_boxes_of_coherent {m : ℕ} (hC : ChainLengthLE C m)
    {E : BoxFamily F k m} (hE : Coherent F k E) :
    ∃ (D : HomotopyCoherentDiagram (fun c : C => Wedge (F.obj ⟨c⟩).carrier k)
        fun _ => Wedge.base)
      (B : ∀ ⦃x y : C⦄ (p : Quiver.Path x y),
        C(Fin (p.length - 1) → unitInterval, Config k (F.map (composePath p).toLoc).source)),
      (∀ ⦃x y : C⦄ (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
        (a : Wedge (F.obj ⟨x⟩).carrier k), D.map p (t, a) =
          induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
            (B p t) a) ∧
      (∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p) (t : ℕ → unitInterval),
        B p (fun j => t j) = E p hc t) ∧
      (∀ (x : C) (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval),
        B (Quiver.Path.nil : Quiver.Path x x) t =
          relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩))) ∧
      (∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
        (t : ℕ → unitInterval),
        NoIdentity ((p.cons f).comp (g.toPath.comp q)) → t p.length = 0 →
          B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
            relabel (compHom F (composePath (p.cons f)) (composePath (g.toPath.comp q))
                (composePath ((p.cons f).comp (g.toPath.comp q)))
                (composePath_eq_of_eq_comp rfl))
              (boxComp (B (g.toPath.comp q) fun j => t (p.length + 1 + j))
                (B (p.cons f) fun j => t j))) ∧
      (∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
        (t : ℕ → unitInterval),
        NoIdentity ((p.cons f).comp (g.toPath.comp q)) → t p.length = 1 →
          B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
            relabel (castHom F (composePath_eq_of_eq_contract rfl))
              (B ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j)) ∧
      (∀ ⦃x y : C⦄ (q : Quiver.Path x y) (t : ℕ → unitInterval),
        B ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) =
          relabel (castHom F (by simp [composePath_comp])) (B q fun j => skip 0 t j)) ∧
      (∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval),
        p.length ≠ 0 → q.length ≠ 0 →
          B (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) =
            relabel (castHom F (by simp [composePath_comp]))
              (B (p.comp q) fun j => merge (p.length - 1) t j)) ∧
      ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (t : ℕ → unitInterval),
        B (p.cons (𝟙 y)) (fun j => t j) =
          relabel (castHom F (by simp [composePath])) (B p fun j => t j) := by
  classical
  have hchain : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), NoIdentity p → 0 < p.length → IsChain m p :=
    fun x y p hp h0 => hC.isChain hp h0
  obtain ⟨D, hD, -⟩ := exists_of_noIdentity (X := fun c : C => Wedge (F.obj ⟨c⟩).carrier k)
    (base := fun _ => Wedge.base) (refinementMap hC hE) hC
    (fun x y p hp t => by
      cases p with
      | nil => rfl
      | cons p f => rfl)
    (fun x h t a => rfl)
    (fun x y z p q hp hq hpq t a hp0 hq0 ht => by
      have hpq0 : 0 < (p.comp q).length := by
        rw [Quiver.Path.length_comp]
        omega
      have h₂ := refinementMap_apply hC hE p hp (hchain _ hp hp0) t a
      have h₃ := refinementMap_apply hC hE q hq (hchain _ hq hq0) (shift p.length t)
        (refinementMap hC hE p hp (fun j => t j, a))
      rw [refinementMap_apply hC hE (p.comp q) hpq (hchain _ hpq hpq0) t a,
        hE.zero' (p.comp q) p q _ (hchain _ hp hp0) (hchain _ hq hq0) rfl t ht, induced_relabel,
        induced_boxComp, ← h₂]
      exact h₃.symm)
    (fun w x y z z' p f g q h h' t a ht => by
      have h0 : 0 < ((p.cons f).comp (g.toPath.comp q)).length := by
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      have h0' : 0 < ((p.cons (f ≫ g)).comp q).length := by
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      rw [refinementMap_apply hC hE _ h (hchain _ h h0) t a,
        refinementMap_apply hC hE _ h' (hchain _ h' h0') (skip p.length t) a,
        hE.one' _ p f g q _ (hchain _ h' h0') rfl t ht, induced_relabel])
  let B : ∀ ⦃x y : C⦄ (p : Quiver.Path x y),
      C(Fin (p.length - 1) → unitInterval, Config k (F.map (composePath p).toLoc).source) :=
    fun x y p => ⟨fun s => refinementBoxes hC E p (extendSeq s),
      (continuous_refinementBoxes hC hE p).comp continuous_extendSeq⟩
  have hBseq : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (t : ℕ → unitInterval),
      B p (fun j => t j) = refinementBoxes hC E p t :=
    fun x y p t => refinementBoxes_dep hC hE p fun j hj => extendSeq_restrict t (by omega)
  have hB : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p) (t : ℕ → unitInterval),
      B p (fun j => t j) = E p hc t :=
    fun x y p hc t => (hBseq p t).trans (refinementBoxes_of_isChain hC hE p hc t)
  have h0 : ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval),
      NoIdentity p → NoIdentity q → p.length ≠ 0 → q.length ≠ 0 → t (p.length - 1) = 0 →
        B (p.comp q) (fun j => t j) =
          relabel (compHom F (composePath p) (composePath q) (composePath (p.comp q))
              (composePath_eq_of_eq_comp rfl))
            (boxComp (B q fun j => t (p.length + j)) (B p fun j => t j)) := by
    intro x y z p q t hp hq hp0 hq0 ht
    have hp' := hchain p hp (Nat.pos_of_ne_zero hp0)
    have hq' := hchain q hq (Nat.pos_of_ne_zero hq0)
    have hpq' : IsChain m (p.comp q) := hchain _ ((noIdentity_comp p q).2 ⟨hp, hq⟩) (by
      rw [Quiver.Path.length_comp]
      omega)
    have h2 : B q (fun j => t (p.length + j)) = E q hq' (shift p.length t) :=
      hB q hq' (shift p.length t)
    rw [hB (p.comp q) hpq' t, hB p hp' t, h2]
    exact hE.zero' (p.comp q) p q _ _ _ rfl t ht
  refine ⟨D, B, fun x y p t a => ?_, hB, fun x t => ?_, fun w x y z z' p f g q t h ht => ?_,
    fun w x y z z' p f g q t h ht => ?_, fun x y q t => ?_, fun x y z p q t hp hq => ?_,
    fun x y p t => ?_⟩
  · have hfun : (fun j : Fin (p.length - 1) => extendSeq t j) = t :=
      funext fun j => extendSeq_of_lt t j.2
    have h1 := hD p (extendSeq t) a
    rw [hfun] at h1
    rw [h1]
    change _ = induced _ _ (refinementBoxes hC E p (extendSeq t)) a
    by_cases h : 0 < (red p).length
    · rw [refinementBoxes_of_pos hC E p h, induced_relabel]
      exact refinementMap_apply hC hE (red p) (noIdentity_red p) _ _ a
    · rw [refinementBoxes_of_not_pos hC E p h]
      exact refinementMap_of_length_eq_zero hC hE (red p) (noIdentity_red p) (by omega) _ _ a
  · change refinementBoxes hC E Quiver.Path.nil (extendSeq t) = _
    rw [refinementBoxes_of_not_pos hC E Quiver.Path.nil (by simp [red_nil])]
    rfl
  · have hsplit := (noIdentity_comp (p.cons f) (g.toPath.comp q)).1 h
    exact h0 (p.cons f) (g.toPath.comp q) t hsplit.1 hsplit.2 (Nat.succ_ne_zero _)
      (by rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega) ht
  · have h' := hC.noIdentity_contract p f g q h
    have h0' : 0 < ((p.cons f).comp (g.toPath.comp q)).length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
      omega
    have h0'' : 0 < ((p.cons (f ≫ g)).comp q).length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
      omega
    rw [hB _ (hchain _ h h0') t, hB _ (hchain _ h' h0'') (skip p.length t)]
    exact hE.one' _ p f g q _ _ rfl t ht
  · have hred : red (𝟙 x : x ⟶ x).toPath = red (Quiver.Path.nil : Quiver.Path x x) :=
      red_cons_id Quiver.Path.nil
    have hlen : (red (𝟙 x : x ⟶ x).toPath).length = 0 := by
      rw [hred, red_nil, Quiver.Path.length_nil]
    have key := comp_congr (A := (𝟙 x : x ⟶ x).toPath) (B := Quiver.Path.nil) (t := t)
      (t' := skip 0 t) hred (fun l hl => by omega) (fun h => by omega)
      (fun i => by
        rw [skip_of_le t (Nat.zero_le _), Quiver.Path.length_toPath, Quiver.Path.length_nil]
        exact congrArg t (by omega)) q
    rw [Quiver.Path.nil_comp] at key
    rw [hBseq, hBseq q (skip 0 t)]
    exact refinementBoxes_congr hC hE _ key.1.symm fun l hl =>
      (key.2.1 l (by rwa [key.1])).symm
  · have hpath : p.comp ((𝟙 y : y ⟶ y).toPath.comp q) = (p.cons (𝟙 y)).comp q := by
      rw [← Quiver.Path.comp_assoc]
      rfl
    have key := comp_congr (A := p.cons (𝟙 y)) (B := p) (t := t) (t' := merge (p.length - 1) t)
      (red_cons_id p)
      (fun l _ => by
        rw [par_cons_id, par_congr p (t := t) (t' := merge (p.length - 1) t)
          fun j hj => (merge_of_lt t (by omega)).symm])
      (fun _ => by rw [pend_cons_id, pend_merge t p (by omega)])
      (fun i => by
        rw [merge_of_gt t (by omega), Quiver.Path.length_cons]
        exact congrArg t (by omega)) q
    rw [← hpath] at key
    rw [hBseq, hBseq (p.comp q) (merge (p.length - 1) t)]
    exact refinementBoxes_congr hC hE _ key.1.symm fun l hl =>
      (key.2.1 l (by rwa [key.1])).symm
  · rw [hBseq, hBseq p t]
    exact refinementBoxes_congr hC hE _ (red_cons_id p).symm fun l _ => by rw [par_cons_id]

end Burnside
