/-
Collections of little boxes on sequences with identities.
-/
import Canon.Lemmas.Burnside.CoherentDiagram

/-!
# Little boxes on sequences with identities

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, and
let a family of collections of little boxes be given on all sequences of composable morphisms
of `C`. If a sequence with an identity has the collection of the sequence without it, then
the rules of (5.23) for a parameter `0` and for a parameter `1`, asked on the sequences of
non-identity morphisms, hold on all sequences. For a parameter `0` next to a part that
consists of identities, the rule is the unit law of the composition of collections of little
boxes, together with the unit law of `F`.

## Main results

* `Burnside.boxComp_unitBox_left`, `Burnside.boxComp_unitBox_right`: the collection of the
  full boxes is a unit for the composition of collections, up to the unitors.
* `Burnside.relabel_compHom_unitBox_left`, `Burnside.relabel_compHom_unitBox_right`: the same,
  relabelled along the structure 2-morphisms of `F` at an identity morphism.
* `Burnside.boxes_eq_red`: the collection of a sequence is that of the sequence without its
  identities.
* `Burnside.boxes_zero_of_red`, `Burnside.boxes_one_of_red`: the rules for a parameter `0` and
  for a parameter `1` on all sequences.
* `Burnside.exists_diagram_boxes_of_coherent_all`: the diagram and the collections of a
  coherent family satisfy these rules on all sequences.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

section Unit

variable {k : ℕ} {X Y : FiniteSet.{u}}

/-- The composite of a collection of little boxes with the collection of the full boxes of its
source is the collection itself, up to the relabelling along the left unitor. -/
theorem boxComp_unitBox_left {B : X ⟶ Y} (e : Config k B.source) :
    boxComp e (unitBox k X) = relabel (λ_ B).inv e := by
  refine config_ext_of_hom (λ_ B).inv (fun a => ?_) (fun a => ?_)
  · rw [relabel_lower]
    funext j
    change (0 : ℝ) + (1 - 0) * e.lower a j = e.lower a j
    ring
  · rw [relabel_upper]
    funext j
    change (0 : ℝ) + (1 - 0) * e.upper a j = e.upper a j
    ring

/-- The composite of the collection of the full boxes of the target of a collection of little
boxes with that collection is the collection itself, up to the relabelling along the right
unitor. -/
theorem boxComp_unitBox_right {A : X ⟶ Y} (e : Config k A.source) :
    boxComp (unitBox k Y) e = relabel (ρ_ A).inv e := by
  refine config_ext_of_hom (ρ_ A).inv (fun a => ?_) (fun a => ?_)
  · rw [relabel_lower]
    funext j
    change e.lower a j + (e.upper a j - e.lower a j) * 0 = e.lower a j
    ring
  · rw [relabel_upper]
    funext j
    change e.lower a j + (e.upper a j - e.lower a j) * 1 = e.upper a j
    ring

end Unit

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {k : ℕ}

/-- The left unit law of a lax 2-functor from a category, with the unitor of the category
written as an equality. -/
theorem mapComp_id_left_eqToHom {a b : LocallyDiscrete C} (f : a ⟶ b) (h : 𝟙 a ≫ f = f) :
    (λ_ (F.map f)).inv ≫ F.mapId a ▷ F.map f ≫ F.mapComp (𝟙 a) f =
      eqToHom (congrArg F.map h.symm) := by
  have aux : ∀ {u v : a ⟶ b} (e : u = v), F.map₂ (eqToHom e) = eqToHom (congrArg F.map e) := by
    intro u v e
    subst e
    simp
  rw [← F.map₂_leftUnitor f]
  exact aux h.symm

/-- The right unit law of a lax 2-functor from a category, with the unitor of the category
written as an equality. -/
theorem mapComp_id_right_eqToHom {a b : LocallyDiscrete C} (f : a ⟶ b) (h : f ≫ 𝟙 b = f) :
    (ρ_ (F.map f)).inv ≫ F.map f ◁ F.mapId b ≫ F.mapComp f (𝟙 b) =
      eqToHom (congrArg F.map h.symm) := by
  have aux : ∀ {u v : a ⟶ b} (e : u = v), F.map₂ (eqToHom e) = eqToHom (congrArg F.map e) := by
    intro u v e
    subst e
    simp
  rw [← F.map₂_rightUnitor f]
  exact aux h.symm

variable {x y z : C}

/-- The composite of a collection of little boxes with the full boxes of an identity morphism
before it, relabelled along the structure 2-morphism of `F`, is the collection itself. -/
theorem relabel_compHom_unitBox_left {b b' : x ⟶ z} (h : 𝟙 x ≫ b = b')
    (e : Config k (F.map b.toLoc).source) :
    relabel (compHom F (𝟙 x) b b' h)
        (boxComp e (relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)))) =
      relabel (castHom F ((Category.id_comp b).symm.trans h)) e := by
  subst h
  have key := mapComp_id_left_eqToHom F b.toLoc (Category.id_comp _)
  have e1 : compHom F (𝟙 x) b (𝟙 x ≫ b) rfl = F.mapComp (𝟙 x).toLoc b.toLoc :=
    Category.comp_id _
  have h1 : boxComp e (relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩))) =
      relabel (F.mapId ⟨x⟩ ▷ F.map b.toLoc) (relabel (λ_ (F.map b.toLoc)).inv e) := by
    rw [← boxComp_unitBox_left, relabel_whiskerRight]
  refine ((congrArg (fun η => relabel η _) e1).trans (congrArg (relabel _) h1)).trans ?_
  exact congrArg (fun η => relabel η e) key

/-- The composite of the full boxes of an identity morphism with a collection of little boxes
before them, relabelled along the structure 2-morphism of `F`, is the collection itself. -/
theorem relabel_compHom_unitBox_right {a a' : x ⟶ y} (h : a ≫ 𝟙 y = a')
    (e : Config k (F.map a.toLoc).source) :
    relabel (compHom F a (𝟙 y) a' h)
        (boxComp (relabel (F.mapId ⟨y⟩) (unitBox k (F.obj ⟨y⟩))) e) =
      relabel (castHom F ((Category.comp_id a).symm.trans h)) e := by
  subst h
  have key := mapComp_id_right_eqToHom F a.toLoc (Category.comp_id _)
  have e1 : compHom F a (𝟙 y) (a ≫ 𝟙 y) rfl = F.mapComp a.toLoc (𝟙 y).toLoc :=
    Category.comp_id _
  have h1 : boxComp (relabel (F.mapId ⟨y⟩) (unitBox k (F.obj ⟨y⟩))) e =
      relabel (F.map a.toLoc ◁ F.mapId ⟨y⟩) (relabel (ρ_ (F.map a.toLoc)).inv e) := by
    rw [← boxComp_unitBox_right, relabel_whiskerLeft]
  refine ((congrArg (fun η => relabel η _) e1).trans (congrArg (relabel _) h1)).trans ?_
  exact congrArg (fun η => relabel η e) key

variable {F}
  (B : ∀ ⦃x y : C⦄ (p : Quiver.Path x y),
    C(Fin (p.length - 1) → unitInterval, Config k (F.map (composePath p).toLoc).source))

/-- The collections of a family at two equal sequences and at parameters that agree are
equal, up to the relabelling along the equality of the composites. -/
theorem boxes_relabel_congr {x y : C} {q q' : Quiver.Path x y}
    (h : q = q') (hcomp : composePath q = composePath q') {σ σ' : ℕ → unitInterval}
    (hσ : ∀ l, l + 1 < q.length → σ l = σ' l) :
    B q' (fun l => σ' l) = relabel (castHom F hcomp) (B q fun l => σ l) := by
  subst h
  have hfun : (fun l : Fin (q.length - 1) => σ l) = fun l : Fin (q.length - 1) => σ' l :=
    funext fun l => hσ l (by have := l.2; omega)
  rw [hfun]
  rfl

/-- The collection of a sequence depends only on the parameters between its morphisms. -/
theorem boxes_dep {x y : C} (q : Quiver.Path x y)
    {σ σ' : ℕ → unitInterval} (hσ : ∀ l, l + 1 < q.length → σ l = σ' l) :
    B q (fun l => σ l) = B q fun l => σ' l :=
  congrArg (B q) (funext fun l => hσ l (by have := l.2; omega))

/-- **Reduction to the sequences of non-identity morphisms.** If a family of collections of
little boxes satisfies the three rules for identities, then the collection of a sequence `p` is
that of the sequence `red p` without the identities of `p`, at the parameters `par t p`. -/
theorem boxes_eq_red
    (hfirst : ∀ {x y : C} (q : Quiver.Path x y) (t : ℕ → unitInterval),
      B ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) =
        relabel (castHom F (by simp [composePath_comp])) (B q fun j => skip 0 t j))
    (hmiddle : ∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
      (t : ℕ → unitInterval), p.length ≠ 0 → q.length ≠ 0 →
        B (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) =
          relabel (castHom F (by simp [composePath_comp]))
            (B (p.comp q) fun j => merge (p.length - 1) t j))
    (hlast : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval),
      B (p.cons (𝟙 y)) (fun j => t j) =
        relabel (castHom F (by simp [composePath])) (B p fun j => t j))
    {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    B p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l) := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval),
      p.length = n → B p (fun j => t j) =
        relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l) from
    key _ p t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p t hn
    by_cases hp : NoIdentity p
    · exact boxes_relabel_congr B (red_of_noIdentity hp) (composePath_red p) fun l hl =>
        par_of_noIdentity t hp (by rwa [red_of_noIdentity hp] at hl)
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        have hred : red (𝟙 x : x ⟶ x).toPath = red (Quiver.Path.nil : Quiver.Path x x) :=
          red_cons_id Quiver.Path.nil
        have hlen0 : (red (𝟙 x : x ⟶ x).toPath).length = 0 := by
          rw [hred, red_nil, Quiver.Path.length_nil]
        have key := comp_congr (A := (𝟙 x : x ⟶ x).toPath) (B := Quiver.Path.nil) (t := t)
          (t' := skip 0 t) hred (fun l hl => by omega) (fun h => by omega)
          (fun i => by
            rw [skip_of_le t (Nat.zero_le _), Quiver.Path.length_toPath, Quiver.Path.length_nil]
            exact congrArg t (by omega)) q₁
        rw [Quiver.Path.nil_comp] at key
        have h₁ := ih q₁.length (by omega) q₁ (skip 0 t) rfl
        have h₂ := boxes_relabel_congr B key.1.symm (congrArg composePath key.1.symm)
          (σ := par (skip 0 t) q₁) (σ' := par t ((𝟙 x : x ⟶ x).toPath.comp q₁))
          fun l hl => (key.2.1 l (by rwa [key.1])).symm
        have h₃ : B ((𝟙 x : x ⟶ x).toPath.comp q₁) (fun j => t j) =
            relabel (castHom F (composePath_red _))
              (B (red ((𝟙 x : x ⟶ x).toPath.comp q₁))
                fun l => par t ((𝟙 x : x ⟶ x).toPath.comp q₁) l) := by
          rw [hfirst q₁ t, h₁, h₂, relabel_castHom_castHom, relabel_castHom_castHom]
        rw [Quiver.Path.nil_comp]
        exact h₃
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          have h₁ := ih p₁.length (by omega) p₁ t rfl
          have h₂ := boxes_relabel_congr B (red_cons_id p₁).symm
            (congrArg composePath (red_cons_id p₁).symm)
            (σ := par t p₁) (σ' := par t (p₁.cons (𝟙 w))) fun l _ => by rw [par_cons_id]
          have h₃ : B (p₁.cons (𝟙 w)) (fun j => t j) =
              relabel (castHom F (composePath_red _))
                (B (red (p₁.cons (𝟙 w))) fun l => par t (p₁.cons (𝟙 w)) l) := by
            rw [hlast p₁ t, h₁, h₂, relabel_castHom_castHom, relabel_castHom_castHom]
          exact h₃
        · have hpath : p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁) = (p₁.cons (𝟙 w)).comp q₁ := by
            rw [← Quiver.Path.comp_assoc]
            rfl
          have key := comp_congr (A := p₁.cons (𝟙 w)) (B := p₁) (t := t)
            (t' := merge (p₁.length - 1) t) (red_cons_id p₁)
            (fun l _ => by
              rw [par_cons_id, par_congr p₁ (t := t) (t' := merge (p₁.length - 1) t)
                fun j hj => (merge_of_lt t (by omega)).symm])
            (fun _ => by rw [pend_cons_id, pend_merge t p₁ (by omega)])
            (fun i => by
              rw [merge_of_gt t (by omega), Quiver.Path.length_cons]
              exact congrArg t (by omega)) q₁
          rw [← hpath] at key
          have h₁ := ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega)
            (p₁.comp q₁) (merge (p₁.length - 1) t) rfl
          have h₂ := boxes_relabel_congr B key.1.symm (congrArg composePath key.1.symm)
            (σ := par (merge (p₁.length - 1) t) (p₁.comp q₁))
            (σ' := par t (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)))
            fun l hl => (key.2.1 l (by rwa [key.1])).symm
          rw [hmiddle p₁ q₁ t h1 h2, h₁, h₂, relabel_castHom_castHom, relabel_castHom_castHom]

/-- The collections of two sequences with the same sequence without identities, at parameters
that give the same parameters of that sequence, are equal, up to the relabelling along the
equality of the composites. -/
theorem boxes_congr_red
    (hN : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval), B p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l))
    {x y : C} {p p' : Quiver.Path x y} (hcomp : composePath p = composePath p')
    (hred : red p = red p') {s s' : ℕ → unitInterval}
    (hpar : ∀ l, l + 1 < (red p).length → par s p l = par s' p' l) :
    B p' (fun j => s' j) = relabel (castHom F hcomp) (B p fun j => s j) := by
  rw [hN p' s', hN p s, boxes_relabel_congr B hred (congrArg composePath hred) hpar,
    relabel_castHom_castHom, relabel_castHom_castHom]

/-- **The rule for a parameter `0`, for all sequences.** Let a family of collections of little
boxes be reduced to the sequences of non-identity morphisms, have the full boxes on the empty
sequence, and satisfy the rule for a parameter `0` on the sequences of non-identity
morphisms. Then it satisfies this rule on all sequences: where the parameter between two parts
of a sequence is `0`, the collection is the composite of the collections of the two parts,
labelled through the structure 2-morphism of `F`. -/
theorem boxes_zero_of_red
    (hN : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval), B p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l))
    (hnil : ∀ (x : C)
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval),
      B (Quiver.Path.nil : Quiver.Path x x) t = relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)))
    (h0 : ∀ {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval),
      NoIdentity p → NoIdentity q → p.length ≠ 0 → q.length ≠ 0 → t (p.length - 1) = 0 →
        B (p.comp q) (fun j => t j) =
          relabel (compHom F (composePath p) (composePath q) (composePath (p.comp q))
              (composePath_eq_of_eq_comp rfl))
            (boxComp (B q fun j => t (p.length + j)) (B p fun j => t j)))
    {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval)
    (ht : t (p.length - 1) = 0) :
    B (p.comp q) (fun j => t j) =
      relabel (compHom F (composePath p) (composePath q) (composePath (p.comp q))
          (composePath_eq_of_eq_comp rfl))
        (boxComp (B q fun j => t (p.length + j)) (B p fun j => t j)) := by
  obtain ⟨c₁, c₂, -, -, c₅⟩ := par_pend_comp t p q
  have hP := hN (p.comp q) t
  have hp := hN p t
  have hq := hN q fun j => t (p.length + j)
  by_cases hp0 : (red p).length = 0
  · have hxy := Quiver.Path.eq_of_length_zero (red p) hp0
    subst hxy
    have hrp := Quiver.Path.eq_nil_of_length_zero (red p) hp0
    have hp' : B p (fun j => t j) =
        relabel (castHom F ((congrArg composePath hrp.symm).trans (composePath_red p)))
          (relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩))) := by
      rw [hp, boxes_relabel_congr B hrp.symm (congrArg composePath hrp.symm)
        (σ := fun _ => 0) (σ' := par t p) (fun l hl => absurd hl (by simp))]
      exact (relabel_castHom_castHom F _ _ _).trans (congrArg (relabel _) (hnil x _))
    have hredpq : red (p.comp q) = red q := by
      rw [red_comp, hrp, Quiver.Path.nil_comp]
    have hcq : composePath q = composePath (p.comp q) := by
      rw [← composePath_red q, ← composePath_red (p.comp q), hredpq]
    have hL : B (p.comp q) (fun j => t j) =
        relabel (castHom F hcq) (B q fun j => t (p.length + j)) := by
      rw [hP, hq, boxes_relabel_congr B hredpq.symm (congrArg composePath hredpq.symm)
        (σ := par (fun j => t (p.length + j)) q) (σ' := par t (p.comp q))
        (fun l hl => by
          have h := c₂ l hl
          rw [hp0, Nat.zero_add] at h
          exact h.symm),
        relabel_castHom_castHom, relabel_castHom_castHom]
    rw [hL, hp']
    exact ((relabel_compHom_castHom_left F (composePath q) _ _ _ _).trans
      (relabel_compHom_unitBox_left F _ _)).symm
  · by_cases hq0 : (red q).length = 0
    · have hyz := Quiver.Path.eq_of_length_zero (red q) hq0
      subst hyz
      have hrq := Quiver.Path.eq_nil_of_length_zero (red q) hq0
      have hq' : B q (fun j => t (p.length + j)) =
          relabel (castHom F ((congrArg composePath hrq.symm).trans (composePath_red q)))
            (relabel (F.mapId ⟨y⟩) (unitBox k (F.obj ⟨y⟩))) := by
        rw [hq, boxes_relabel_congr B hrq.symm (congrArg composePath hrq.symm)
          (σ := fun _ => 0) (σ' := par (fun j => t (p.length + j)) q)
          (fun l hl => absurd hl (by simp))]
        exact (relabel_castHom_castHom F _ _ _).trans (congrArg (relabel _) (hnil y _))
      have hredpq : red (p.comp q) = red p := by
        rw [red_comp, hrq, Quiver.Path.comp_nil]
      have hcp : composePath p = composePath (p.comp q) := by
        rw [← composePath_red p, ← composePath_red (p.comp q), hredpq]
      have hL : B (p.comp q) (fun j => t j) = relabel (castHom F hcp) (B p fun j => t j) := by
        rw [hP, hp, boxes_relabel_congr B hredpq.symm (congrArg composePath hredpq.symm)
          (σ := par t p) (σ' := par t (p.comp q))
          (fun l hl => (c₁ l hl).symm),
          relabel_castHom_castHom, relabel_castHom_castHom]
      rw [hL, hq']
      exact ((relabel_compHom_castHom_right F (composePath p) _ _ _ _).trans
        (relabel_compHom_unitBox_right F _ _)).symm
    · have hplen : 0 < p.length := lt_of_lt_of_le (by omega) (length_red_le p)
      have hσ0 : par t (p.comp q) ((red p).length - 1) = 0 :=
        c₅ (by omega) (by omega) (pend_eq_zero t p hplen ht)
      have h₂ := h0 (red p) (red q) (par t (p.comp q)) (noIdentity_red p) (noIdentity_red q)
        hp0 hq0 hσ0
      have h₃ : (B (red q) fun j => par t (p.comp q) ((red p).length + j)) =
          B (red q) fun j => par (fun j => t (p.length + j)) q j :=
        boxes_dep B (red q) (σ := fun j => par t (p.comp q) ((red p).length + j)) c₂
      have h₄ : (B (red p) fun j => par t (p.comp q) j) = B (red p) fun j => par t p j :=
        boxes_dep B (red p) c₁
      rw [hP, boxes_relabel_congr B (red_comp p q).symm
        (congrArg composePath (red_comp p q).symm) (σ := par t (p.comp q))
        (σ' := par t (p.comp q)) (fun _ _ => rfl), h₂, h₃, h₄, hp, hq,
        relabel_compHom_castHom_right, relabel_compHom_castHom_left, relabel_castHom_castHom,
        relabel_castHom_compHom]

/-- The rule for a parameter `1` on the sequence `P = p, f, g, q`, for a family that is reduced
to the sequences of non-identity morphisms, in a category in which composites of non-identity
morphisms are not identities. -/
theorem boxes_one_of_red_aux {m : ℕ} (hC : ChainLengthLE C m)
    (hN : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval), B p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l))
    (h1 : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (t : ℕ → unitInterval),
      NoIdentity ((p.cons f).comp (g.toPath.comp q)) → t p.length = 1 →
        B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
          relabel (castHom F (composePath_eq_of_eq_contract rfl))
            (B ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j))
    {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
    (t : ℕ → unitInterval) (ht : t p.length = 1) {P : Quiver.Path w z'}
    (hP : P = ((p.cons f).cons g).comp q)
    (hcomp : composePath ((p.cons (f ≫ g)).comp q) = composePath P) :
    B P (fun j => t j) =
      relabel (castHom F hcomp) (B ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j) := by
  subst hP
  have hparp : par (skip p.length t) p = par t p :=
    par_congr p fun j hj => skip_of_lt t (by omega)
  have hpendp : pend (skip p.length t) p = pend t p :=
    pend_congr p fun j hj => skip_of_lt t hj
  have hsk : skip p.length t p.length = t (p.length + 1) := skip_of_le t le_rfl
  by_cases hf : IsIdentity f
  · obtain ⟨h, rfl⟩ := hf
    subst h
    by_cases hg : IsIdentity g
    · obtain ⟨h, rfl⟩ := hg
      subst h
      have key := comp_congr (A := (p.cons (eqToHom rfl)).cons (eqToHom rfl))
        (B := p.cons (eqToHom rfl ≫ eqToHom rfl)) (t := t) (t' := skip p.length t)
        (by rw [eqToHom_trans, red_cons_eqToHom, red_cons_eqToHom])
        (fun l _ => by
          rw [eqToHom_trans, par_cons_eqToHom, par_cons_eqToHom, par_cons_eqToHom, hparp])
        (fun _ => by
          rw [eqToHom_trans, pend_cons_eqToHom, pend_cons_eqToHom, pend_cons_eqToHom, hpendp,
            hsk, ht, mul_one, Quiver.Path.length_cons])
        (fun i => by
          rw [skip_of_le t (by rw [Quiver.Path.length_cons]; omega)]
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)) q
      exact boxes_congr_red B hN hcomp key.1.symm fun l hl =>
        (key.2.1 l (by rwa [key.1])).symm
    · have hg' : ¬ IsIdentity (eqToHom rfl ≫ g) := by
        rw [eqToHom_refl, Category.id_comp]
        exact hg
      have key := comp_congr (A := (p.cons (eqToHom rfl)).cons g)
        (B := p.cons (eqToHom rfl ≫ g)) (t := t) (t' := skip p.length t)
        (by
          rw [red_cons_of_not _ hg, red_cons_of_not _ hg', red_cons_eqToHom, eqToHom_refl,
            Category.id_comp])
        (fun l _ => by
          rw [par_cons_of_not _ _ hg, par_cons_of_not _ _ hg', par_cons_eqToHom,
            red_cons_eqToHom, pend_cons_eqToHom, hparp, hpendp, ht, mul_one])
        (fun _ => by
          rw [pend_cons_of_not _ _ hg, pend_cons_of_not _ _ hg', hsk, Quiver.Path.length_cons])
        (fun i => by
          rw [skip_of_le t (by rw [Quiver.Path.length_cons]; omega)]
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)) q
      exact boxes_congr_red B hN hcomp key.1.symm fun l hl =>
        (key.2.1 l (by rwa [key.1])).symm
  · by_cases hg : IsIdentity g
    · obtain ⟨h, rfl⟩ := hg
      subst h
      have hf' : ¬ IsIdentity (f ≫ eqToHom rfl) := by
        rw [eqToHom_refl, Category.comp_id]
        exact hf
      have key := comp_congr (A := (p.cons f).cons (eqToHom rfl))
        (B := p.cons (f ≫ eqToHom rfl)) (t := t) (t' := skip p.length t)
        (by
          rw [red_cons_eqToHom, red_cons_of_not _ hf, red_cons_of_not _ hf', eqToHom_refl,
            Category.comp_id])
        (fun l _ => by
          rw [par_cons_eqToHom, par_cons_of_not _ _ hf, par_cons_of_not _ _ hf', hparp, hpendp])
        (fun _ => by
          rw [pend_cons_eqToHom, pend_cons_of_not _ _ hf, pend_cons_of_not _ _ hf', hsk, ht,
            one_mul, Quiver.Path.length_cons])
        (fun i => by
          rw [skip_of_le t (by rw [Quiver.Path.length_cons]; omega)]
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)) q
      exact boxes_congr_red B hN hcomp key.1.symm fun l hl =>
        (key.2.1 l (by rwa [key.1])).symm
    · have hfg : ¬ IsIdentity (f ≫ g) :=
        (not_isIdentity_iff _).2 (hC.comp_ne_eqToHom f g ((not_isIdentity_iff f).1 hf)
          ((not_isIdentity_iff g).1 hg))
      obtain ⟨k₁, k₂, -⟩ := par_pend_contract t p hf hg hfg ht q
      have hredA : red (((p.cons f).cons g).comp q) =
          ((red p).cons f).comp (g.toPath.comp (red q)) := by
        rw [red_comp, red_cons_of_not _ hg, red_cons_of_not _ hf, ← Quiver.Path.comp_assoc]
        rfl
      have hredB : red ((p.cons (f ≫ g)).comp q) = ((red p).cons (f ≫ g)).comp (red q) := by
        rw [red_comp, red_cons_of_not _ hfg]
      have hA : NoIdentity (((red p).cons f).comp (g.toPath.comp (red q))) :=
        hredA ▸ noIdentity_red _
      have h₁ := boxes_relabel_congr B hredA.symm (congrArg composePath hredA.symm)
        (σ := par t (((p.cons f).cons g).comp q)) (σ' := par t (((p.cons f).cons g).comp q))
        (fun _ _ => rfl)
      have h₂ := h1 (red p) f g (red q) (par t (((p.cons f).cons g).comp q)) hA k₂
      have h₃ := boxes_relabel_congr B hredB.symm (congrArg composePath hredB.symm)
        (σ := skip (red p).length (par t (((p.cons f).cons g).comp q)))
        (σ' := par (skip p.length t) ((p.cons (f ≫ g)).comp q))
        (fun l hl => by
          rw [Quiver.Path.length_comp, Quiver.Path.length_cons] at hl
          exact (k₁ l hl).symm)
      rw [hN _ t, h₁, h₂, hN _ (skip p.length t), h₃, relabel_castHom_castHom,
        relabel_castHom_castHom, relabel_castHom_castHom, relabel_castHom_castHom]

/-- **The rule for a parameter `1`, for all sequences.** Let composites of non-identity
morphisms of `C` be non-identities, as when the sequences of non-identity morphisms have
bounded length. If a family of collections of little boxes is reduced to the sequences of
non-identity morphisms and satisfies the rule for a parameter `1` on them, then it satisfies
this rule on all sequences: where the parameter between two consecutive morphisms `f` and `g`
is `1`, the collection is that of the sequence in which `f` and `g` are composed. -/
theorem boxes_one_of_red {m : ℕ} (hC : ChainLengthLE C m)
    (hN : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval), B p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l))
    (h1 : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (t : ℕ → unitInterval),
      NoIdentity ((p.cons f).comp (g.toPath.comp q)) → t p.length = 1 →
        B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
          relabel (castHom F (composePath_eq_of_eq_contract rfl))
            (B ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j))
    {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
    (t : ℕ → unitInterval) (ht : t p.length = 1) :
    B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
      relabel (castHom F (composePath_eq_of_eq_contract rfl))
        (B ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j) :=
  boxes_one_of_red_aux B hC hN h1 p f g q t ht
    (by rw [← Quiver.Path.comp_assoc]; rfl) (composePath_eq_of_eq_contract rfl)

/-- The rule for a parameter `0` between two consecutive morphisms, on the sequences of
non-identity morphisms, gives the rule for a parameter `0` between two nonempty sequences of
non-identity morphisms. -/
theorem boxes_zero_comp_of_noIdentity
    (hzero : ∀ {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (t : ℕ → unitInterval),
      NoIdentity ((p.cons f).comp (g.toPath.comp q)) → t p.length = 0 →
        B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
          relabel (compHom F (composePath (p.cons f)) (composePath (g.toPath.comp q))
              (composePath ((p.cons f).comp (g.toPath.comp q))) (composePath_eq_of_eq_comp rfl))
            (boxComp (B (g.toPath.comp q) fun j => t ((p.cons f).length + j))
              (B (p.cons f) fun j => t j)))
    {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval)
    (hp : NoIdentity p) (hq : NoIdentity q) (hp0 : p.length ≠ 0) (hq0 : q.length ≠ 0)
    (ht : t (p.length - 1) = 0) :
    B (p.comp q) (fun j => t j) =
      relabel (compHom F (composePath p) (composePath q) (composePath (p.comp q))
          (composePath_eq_of_eq_comp rfl))
        (boxComp (B q fun j => t (p.length + j)) (B p fun j => t j)) := by
  obtain ⟨c, q₀, q', rfl, hq₀⟩ := q.exists_eq_comp_of_le_length (n := 1) (by omega)
  cases q₀ with
  | nil => exact absurd hq₀ (by simp)
  | cons q₀ g =>
    cases q₀ with
    | cons q₀ g' => exact absurd hq₀ (by simp)
    | nil =>
      cases p with
      | nil => exact absurd rfl hp0
      | cons p f => exact hzero p f g q' t ((noIdentity_comp _ _).2 ⟨hp, hq⟩) ht

/-- **The diagram of a coherent family, with the rules on all sequences.** Let `C` be a
category in which the sequences of composable non-identity morphisms have length at most `m`.
A coherent family `E` of collections of `k`-dimensional little boxes on these sequences gives
a homotopy coherent diagram of wedges of `k`-dimensional spheres and, for every sequence of
composable morphisms, a continuous family of collections of little boxes whose disjoint box
maps are the maps of the diagram. On the sequences of non-identity morphisms these collections
are those of `E`, and they satisfy the rules for a parameter `0` and for a parameter `1` on
all sequences, with identities or not. -/
theorem exists_diagram_boxes_of_coherent_all {m : ℕ} (hC : ChainLengthLE C m)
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
        (t : ℕ → unitInterval), t p.length = 0 →
          B ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
            relabel (compHom F (composePath (p.cons f)) (composePath (g.toPath.comp q))
                (composePath ((p.cons f).comp (g.toPath.comp q)))
                (composePath_eq_of_eq_comp rfl))
              (boxComp (B (g.toPath.comp q) fun j => t (p.length + 1 + j))
                (B (p.cons f) fun j => t j))) ∧
      (∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
        (t : ℕ → unitInterval), t p.length = 1 →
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
  obtain ⟨D, B, hmap, hB, hnil, h0, h1, hfirst, hmiddle, hlast⟩ :=
    exists_diagram_boxes_of_coherent hC hE
  have hN : ∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval), B p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (B (red p) fun l => par t p l) := fun p t =>
    boxes_eq_red B (fun q t => hfirst q t) (fun p q t => hmiddle p q t) (fun p t => hlast p t)
      p t
  exact ⟨D, B, hmap, hB, hnil,
    fun w x y z z' p f g q t ht => boxes_zero_of_red B hN hnil
      (boxes_zero_comp_of_noIdentity B fun p f g q t => h0 p f g q t)
      (p.cons f) (g.toPath.comp q) t ht,
    fun w x y z z' p f g q t ht => boxes_one_of_red B hC hN (fun p f g q t => h1 p f g q t)
      p f g q t ht,
    hfirst, hmiddle, hlast⟩

end Burnside
