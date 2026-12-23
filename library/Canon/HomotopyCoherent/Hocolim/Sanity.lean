import Canon.HomotopyCoherent.Hocolim
import Canon.HomotopyCoherent.Diagram.Sanity
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Canon.Lemmas.HomotopyCoherent.HocolimSuspension
import Canon.Lemmas.HomotopyCoherent.Reduce
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.Topology.Homeomorph.Defs

/-!
# Tests for the homotopy colimit of a homotopy coherent diagram

The two ends of the cylinder over a morphism; every point lies in the piece of a sequence of
non-identity morphisms; the homotopy colimit of a diagram of one-point spaces is a point;
maps of diagrams induce maps of homotopy colimits, and homeomorphic diagrams have
homeomorphic homotopy colimits; on the category with one object and one
morphism the homotopy colimit is the space of the diagram; on the ordered set `false < true`
it is the reduced mapping cylinder of the map of the diagram; a continuous function on the
reduced cylinder of the unit interval; the homotopy colimit is not the colimit; on an ordered
set with a greatest element the homotopy colimit maps to the space at that element by the
maps of the diagram, and retracts onto it; the retraction for a diagram on the chain
`0 < 1 < 2` that does not commute; on the category of the shape of a span, the homotopy
colimit of a diagram with one-point spaces at the two ends is the reduced suspension of the
space at the apex.
-/

namespace HomotopyCoherentDiagram

namespace HocolimSanity

universe v u w w'

open CategoryTheory Hocolim

section General

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

/-- Value. The end `t = 0` of the cylinder over a morphism `f` is attached to the space at
the target of `f` by the map of `f`. -/
theorem mk_single_zero {x y : C} (f : x ⟶ y) (a : X x) :
    Hocolim.mk F f.toPath (fun _ => 0) a =
      Hocolim.mk F (Quiver.Path.nil : Quiver.Path y y) (fun j => j.elim0)
        (F.map f.toPath (fun j => j.elim0, a)) := by
  have h := mk_zero F (Quiver.Path.nil : Quiver.Path x x) f (Quiver.Path.nil : Quiver.Path y y)
    (fun _ => 0) a rfl
  refine h.trans ?_
  congr 1
  · exact funext fun j => j.elim0
  · congr 2
    exact funext fun j => j.elim0

/-- Value. The end `t = 1` of the cylinder over a morphism `f` is the space at the source
of `f`. -/
theorem mk_single_one {x y : C} (f : x ⟶ y) (a : X x) :
    Hocolim.mk F f.toPath (fun _ => 1) a =
      Hocolim.mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a := by
  have h := mk_one_last F (Quiver.Path.nil : Quiver.Path x x) f (fun _ => 1) a rfl
  refine h.trans ?_
  congr 1
  exact funext fun j => j.elim0

/-- Property (Observation 4.12). Every point of the homotopy colimit other than the base
point lies in the piece of a sequence of non-identity morphisms. -/
theorem exists_noIdentity (z : (Hocolim F).right) :
    z = (Hocolim F).pt ∨ ∃ (x y : C) (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
      (a : X x), Burnside.NoIdentity p ∧ z = Hocolim.mk F p t a := by
  induction z using Hocolim.induction_on with
  | base => exact Or.inl rfl
  | @mk x y p t a =>
  refine Or.inr ?_
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
      (a : X x), p.length = n → ∃ (x' y' : C) (p' : Quiver.Path x' y')
        (t' : Fin p'.length → unitInterval) (a' : X x'),
        Burnside.NoIdentity p' ∧ Hocolim.mk F p t a = Hocolim.mk F p' t' a' from
    key _ p t a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p t a hn
    by_cases hp : Burnside.NoIdentity p
    · exact ⟨x, y, p, t, a, hp, rfl⟩
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      cases p₁ with
      | nil =>
        rw [Quiver.Path.nil_comp, mk_id_first]
        exact ih q₁.length (by rw [← hn, hlen]; omega) q₁ _ a rfl
      | cons p₀ f =>
        rw [mk_id_later]
        refine ih ((p₀.cons f).comp q₁).length ?_ _ _ a rfl
        rw [← hn, hlen, Quiver.Path.length_comp]
        omega

/-- Property. The homotopy colimit of a diagram of one-point spaces is a point. -/
theorem subsingleton_of_subsingleton [∀ c, Subsingleton (X c)] : Subsingleton (Hocolim F).right := by
  refine ⟨fun z z' => ?_⟩
  have key : ∀ z : (Hocolim F).right, z = (Hocolim F).pt := by
    intro z
    induction z using Hocolim.induction_on with
    | base => rfl
    | @mk x y p t a => rw [Subsingleton.elim a (pt x), mk_base]
  rw [key z, key z']

/-- Property. A family of pointed maps between the spaces of two diagrams that commutes with
the maps of the diagrams induces a continuous map between the homotopy colimits, piece by
piece. -/
theorem exists_continuous_of_natural {Y : C → Type w'} [∀ c, TopologicalSpace (Y c)]
    {pt' : ∀ c, Y c} (G : HomotopyCoherentDiagram Y pt') (g : ∀ c, C(X c, Y c))
    (hpt : ∀ c, g c (pt c) = pt' c)
    (hg : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
      g y (F.map p (t, a)) = G.map p (t, g x a)) :
    ∃ Φ : (Hocolim F).right → (Hocolim G).right, Continuous Φ ∧ Φ ((Hocolim F).pt) = (Hocolim G).pt ∧
      ∀ {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x),
        Φ (Hocolim.mk F p t a) = Hocolim.mk G p t (g x a) := by
  have hφ : ∀ c c', HocolimRel F c c' →
      cellsLift ((Hocolim G).pt) (fun x _ p t (a : X x) => Hocolim.mk G p t (g x a)) c =
        cellsLift ((Hocolim G).pt) (fun x _ p t (a : X x) => Hocolim.mk G p t (g x a)) c' :=
    cellsLift_eq_of_hocolimRel F _ _ (fun q t a => mk_id_first G q t _)
      (fun p f q t a => mk_id_later G p f q t _)
      (fun p f q t a ht => (mk_zero G p f q t _ ht).trans (by rw [hg]))
      (fun p f g' q t a ht => mk_one G p f g' q t _ ht)
      (fun p f t a ht => mk_one_last G p f t _ ht)
      (fun p t => by rw [hpt]; exact mk_base G p t)
  exact ⟨Hocolim.lift F _ _ hφ, continuous_lift F _ _ hφ fun x y p =>
    (continuous_mk G p).comp (continuous_fst.prodMk ((g x).continuous.comp continuous_snd)),
    rfl, fun _ _ _ => rfl⟩

/-- Property. Two diagrams whose spaces are homeomorphic, by pointed homeomorphisms that
commute with the maps of the diagrams, have homeomorphic homotopy colimits, piece by piece. -/
theorem exists_homeomorph_of_natural {Y : C → Type w'} [∀ c, TopologicalSpace (Y c)]
    {pt' : ∀ c, Y c} (G : HomotopyCoherentDiagram Y pt') (g : ∀ c, X c ≃ₜ Y c)
    (hpt : ∀ c, g c (pt c) = pt' c)
    (hg : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
      g y (F.map p (t, a)) = G.map p (t, g x a)) :
    ∃ Φ : (Hocolim F).right ≃ₜ (Hocolim G).right, Φ ((Hocolim F).pt) = (Hocolim G).pt ∧
      ∀ {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x),
        Φ (Hocolim.mk F p t a) = Hocolim.mk G p t (g x a) := by
  obtain ⟨Φ, hΦ, hΦpt, hΦmk⟩ := exists_continuous_of_natural F G (fun c => (g c : C(X c, Y c)))
    hpt hg
  obtain ⟨Ψ, hΨ, hΨpt, hΨmk⟩ := exists_continuous_of_natural G F
    (fun c => ((g c).symm : C(Y c, X c)))
    (fun c => (g c).symm_apply_eq.2 (hpt c).symm)
    (fun {x y} p t b => (g y).symm_apply_eq.2 ((hg p t ((g x).symm b)).trans
      (congrArg (fun a => G.map p (t, a)) ((g x).apply_symm_apply b))).symm)
  have h₁ : Ψ ∘ Φ = id := ext_map F ((congrArg Ψ hΦpt).trans hΨpt) fun p t a => by
    change Ψ (Φ _) = _
    rw [hΦmk, hΨmk]
    exact congrArg (Hocolim.mk F p t) ((g _).symm_apply_apply a)
  have h₂ : Φ ∘ Ψ = id := ext_map G ((congrArg Φ hΨpt).trans hΦpt) fun p t b => by
    change Φ (Ψ _) = _
    rw [hΨmk, hΦmk]
    exact congrArg (Hocolim.mk G p t) ((g _).apply_symm_apply b)
  exact ⟨⟨⟨Φ, Ψ, congrFun h₁, congrFun h₂⟩, hΦ, hΨ⟩, hΦpt, hΦmk⟩

end General

section OneObject

variable {X : PUnit.{u + 1} → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt)

/-- On the category with one object and one morphism, every map of a homotopy coherent
diagram is the identity. -/
theorem map_punit {x y : PUnit.{u + 1}} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : X x) : F.map p (t, a) = a := by
  induction p with
  | nil => exact F.map_nil x t a
  | cons p f ih =>
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    exact (F.map_id_last p t' a).trans (ih _)

/-- On the category with one object and one morphism, every point of a piece is a point of
the piece of the empty sequence. -/
theorem mk_punit {x y : PUnit.{u + 1}} (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : X x) :
    Hocolim.mk F p t a =
      Hocolim.mk F (Quiver.Path.nil : Quiver.Path x x) (fun j => j.elim0) a := by
  induction p with
  | nil =>
    congr 1
    funext j
    exact j.elim0
  | cons p f ih =>
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    cases p with
    | nil =>
      refine (mk_id_first F (Quiver.Path.nil : Quiver.Path x x) t' a).trans ?_
      congr 1
      funext j
      exact j.elim0
    | cons p₀ g =>
      exact (mk_id_later F p₀ g Quiver.Path.nil t' a).trans (ih _)

/-- Example. On the category with one object and one morphism a homotopy coherent diagram is
one pointed space, and its homotopy colimit is that space: the inclusion of the space is a
homeomorphism onto the homotopy colimit, and it sends the base point to the base point. -/
theorem exists_homeomorph_punit :
    ∃ e : X PUnit.unit ≃ₜ (Hocolim F).right, e (pt PUnit.unit) = (Hocolim F).pt ∧
      ∀ a, e a = Hocolim.mk F (Quiver.Path.nil : Quiver.Path PUnit.unit PUnit.unit)
        (fun j => j.elim0) a := by
  have hφ : ∀ c c', HocolimRel F c c' →
      cellsLift (pt PUnit.unit) (fun x _ _ _ (a : X x) => (a : X PUnit.unit)) c =
        cellsLift (pt PUnit.unit) (fun x _ _ _ (a : X x) => (a : X PUnit.unit)) c' :=
    cellsLift_eq_of_hocolimRel F _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun p f _ _ a _ => (map_punit F (p.cons f) _ a).symm) (fun _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
  refine ⟨{
    toFun := fun a => Hocolim.mk F (Quiver.Path.nil : Quiver.Path PUnit.unit PUnit.unit)
      (fun j => j.elim0) a
    invFun := Hocolim.lift F (pt PUnit.unit) (fun x _ _ _ (a : X x) => (a : X PUnit.unit)) hφ
    left_inv := fun a => rfl
    right_inv := fun z => ?_
    continuous_toFun := continuous_mk_nil F PUnit.unit
    continuous_invFun := continuous_lift F _ _ hφ fun x y p => continuous_snd }, ?_, fun a => rfl⟩
  · induction z using Hocolim.induction_on with
    | base => exact mk_base F _ _
    | mk p t a => exact (mk_punit F p t a).symm
  · exact mk_base F _ _

end OneObject

section Arrow

/-- The non-identity morphism of the ordered set `false < true`. -/
def arrow : (false : Bool) ⟶ true :=
  homOfLE (Bool.false_le true)

/-- The cylinder coordinate of a point `(fₙ, …, f₁; t₁, …, tₙ; a)` over the ordered set
`false < true`: the product of the parameters of the morphisms with target `true`. -/
def cyl {x : Bool} : ∀ {y : Bool}, Quiver.Path x y → (ℕ → unitInterval) → unitInterval
  | _, .nil, _ => 1
  | z, .cons p _, t => if z then cyl p t * t p.length else cyl p t

theorem cyl_cons_true {x y : Bool} (p : Quiver.Path x y) (e : y ⟶ true) (t : ℕ → unitInterval) :
    cyl (p.cons e) t = cyl p t * t p.length :=
  rfl

theorem cyl_cons_false {x y : Bool} (p : Quiver.Path x y) (e : y ⟶ false)
    (t : ℕ → unitInterval) : cyl (p.cons e) t = cyl p t :=
  rfl

/-- The cylinder coordinate depends only on the parameters of the sequence. -/
theorem cyl_congr {x y : Bool} (p : Quiver.Path x y) {t t' : ℕ → unitInterval}
    (h : ∀ j, j < p.length → t j = t' j) : cyl p t = cyl p t' := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    have h₁ : cyl p t = cyl p t' := ih fun j hj => h j (by rw [Quiver.Path.length_cons]; omega)
    have h₂ : t p.length = t' p.length := h _ (by rw [Quiver.Path.length_cons]; omega)
    cases z with
    | true => rw [cyl_cons_true, cyl_cons_true, h₁, h₂]
    | false => rw [cyl_cons_false, cyl_cons_false, h₁]

/-- The cylinder coordinate of a concatenation is the product of the cylinder coordinates. -/
theorem cyl_comp {x y z : Bool} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) :
    cyl (p.comp q) t = cyl p t * cyl q fun j => t (p.length + j) := by
  induction q with
  | nil => exact (mul_one _).symm
  | @cons y' z' q e ih =>
    cases z' with
    | true =>
      rw [Quiver.Path.comp_cons, cyl_cons_true, cyl_cons_true, ih, Quiver.Path.length_comp,
        mul_assoc]
    | false => rw [Quiver.Path.comp_cons, cyl_cons_false, cyl_cons_false, ih]

/-- A sequence that ends at `false` has cylinder coordinate `1`. -/
theorem cyl_of_false {x y : Bool} (p : Quiver.Path x y) (hy : y = false) (t : ℕ → unitInterval) :
    cyl p t = 1 := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    subst hy
    have hy' : y = false := by
      cases y with
      | false => rfl
      | true => exact absurd (leOfHom e) (by decide)
    rw [cyl_cons_false, ih hy']

/-- Removing an identity at `false` in first place does not change the cylinder
coordinate. -/
theorem cyl_id_first {y : Bool} (q : Quiver.Path false y) (t : ℕ → unitInterval) :
    cyl ((𝟙 false : false ⟶ false).toPath.comp q) t = cyl q (skip 0 t) := by
  rw [cyl_comp]
  exact (one_mul _).trans (cyl_congr q fun j _ => by
    rw [skip_of_le t (Nat.zero_le j)]
    exact congrArg t (Nat.add_comm _ _))

/-- Removing an identity after a morphism does not change the cylinder coordinate, when the
two parameters next to it are multiplied. -/
theorem cyl_id_later {w x y z : Bool} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) :
    cyl ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) t =
      cyl ((p.cons f).comp q) (merge p.length t) := by
  have h₁ : cyl p (merge p.length t) = cyl p t :=
    cyl_congr p fun j hj => merge_of_lt t hj
  have h₂ : (cyl q fun j => merge p.length t ((p.cons f).length + j)) =
      cyl q fun j => t ((p.cons f).length + (1 + j)) :=
    cyl_congr q fun j _ => by
      rw [Quiver.Path.length_cons, merge_of_gt t (by omega)]
      exact congrArg t (by omega)
  rw [cyl_comp, cyl_comp, cyl_comp, h₂]
  cases y with
  | true =>
    rw [cyl_cons_true, cyl_cons_true, h₁, merge_self]
    change cyl p t * t p.length * (1 * t (p.length + 1 + 0) * _) = _
    rw [one_mul, Nat.add_zero, mul_assoc, mul_assoc, mul_assoc]
    rfl
  | false =>
    rw [cyl_cons_false, cyl_cons_false, h₁]
    change cyl p t * (1 * _) = _
    rw [one_mul]
    rfl

/-- Composing a morphism whose parameter is `1` with the next one does not change the
cylinder coordinate. -/
theorem cyl_one {w x y z z' : Bool} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 1) :
    cyl ((p.cons f).comp (g.toPath.comp q)) t =
      cyl ((p.cons (f ≫ g)).comp q) (skip p.length t) := by
  have h₁ : cyl p (skip p.length t) = cyl p t :=
    cyl_congr p fun j hj => skip_of_lt t hj
  have h₂ : (cyl q fun j => skip p.length t ((p.cons (f ≫ g)).length + j)) =
      cyl q fun j => t ((p.cons f).length + (1 + j)) :=
    cyl_congr q fun j _ => by
      rw [Quiver.Path.length_cons, skip_of_le t (by omega)]
      exact congrArg t (by rw [Quiver.Path.length_cons]; omega)
  have h₃ : cyl (p.cons f) t = cyl p t := by
    cases y with
    | true => rw [cyl_cons_true, ht, mul_one]
    | false => rfl
  rw [cyl_comp, cyl_comp, cyl_comp, h₂, h₃]
  cases z with
  | true =>
    rw [cyl_cons_true, h₁, skip_of_le t (le_refl _)]
    change cyl p t * (1 * t (p.length + 1 + 0) * _) = _
    rw [one_mul, Nat.add_zero, mul_assoc]
    rfl
  | false =>
    rw [cyl_cons_false, h₁]
    change cyl p t * (1 * _) = _
    rw [one_mul]
    rfl

/-- Removing a last morphism whose parameter is `1` does not change the cylinder
coordinate. -/
theorem cyl_one_last {x y z : Bool} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval)
    (ht : t p.length = 1) : cyl (p.cons f) t = cyl p t := by
  cases z with
  | true => rw [cyl_cons_true, ht, mul_one]
  | false => rfl

variable {X : Bool → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt)

/-- The map between the spaces at two objects of the ordered set `false < true` that a diagram
gives: the identity from an object to itself, and the map of the non-identity morphism. -/
def boolMap : ∀ x y : Bool, X x → X y
  | false, false, a => a
  | true, true, a => a
  | false, true, a => F.map arrow.toPath (fun j => j.elim0, a)
  | true, false, _ => pt false

/-- A sequence of non-identity morphisms of the ordered set `false < true` is empty or
consists of the non-identity morphism. -/
theorem length_le_one_of_noIdentity {x y : Bool} (p : Quiver.Path x y)
    (hp : Burnside.NoIdentity p) : p.length ≤ 1 := by
  cases p with
  | nil => exact Nat.zero_le 1
  | @cons y' _ p' e =>
    cases p' with
    | nil => exact le_refl 1
    | @cons y'' _ p'' e' =>
      exfalso
      rw [Burnside.noIdentity_cons, Burnside.noIdentity_cons] at hp
      obtain ⟨⟨-, h'⟩, h⟩ := hp
      have hle' := leOfHom e'
      have hle := leOfHom e
      have hne' : y'' ≠ y' := fun hh => h' hh (Subsingleton.elim _ _)
      have hne : y' ≠ y := fun hh => h hh (Subsingleton.elim _ _)
      revert hle' hle hne' hne
      cases y'' <;> cases y' <;> cases y <;> decide

/-- On the ordered set `false < true`, the map of every sequence of morphisms is the identity
or the map of the non-identity morphism. -/
theorem map_eq_boolMap {x y : Bool} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
    (a : X x) : F.map p (t, a) = boolMap F x y a := by
  suffices key : ∀ (n : ℕ) {x y : Bool} (p : Quiver.Path x y), p.length = n →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x), F.map p (t, a) = boolMap F x y a from
    key _ p rfl t a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p hn t a
    by_cases hp : Burnside.NoIdentity p
    · have hlen := length_le_one_of_noIdentity p hp
      cases p with
      | nil =>
        rw [F.map_nil]
        cases x <;> rfl
      | @cons y' _ p' e =>
        cases p' with
        | nil =>
          rw [Burnside.noIdentity_cons] at hp
          have hle := leOfHom e
          have hne : x ≠ y := fun hh => hp.2 hh (Subsingleton.elim _ _)
          cases x with
          | false =>
            cases y with
            | false => exact absurd rfl hne
            | true =>
              have he : e = arrow := Subsingleton.elim _ _
              subst he
              have ht : t = fun j => j.elim0 := funext fun j => j.elim0
              rw [ht]
              rfl
          | true =>
            cases y with
            | false => exact absurd hle (by decide)
            | true => exact absurd rfl hne
        | cons p'' e' =>
          rw [Quiver.Path.length_cons, Quiver.Path.length_cons] at hlen
          omega
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        rw [Quiver.Path.nil_comp, F.map_id_first]
        exact ih q₁.length (by omega) q₁ rfl _ a
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          exact (F.map_id_last p₁ t' a).trans (ih p₁.length (by omega) p₁ rfl _ a)
        · rw [F.map_id_middle p₁ q₁ t' a h1 h2]
          exact ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega) (p₁.comp q₁) rfl
            _ a

/-- The cylinder coordinate is continuous in the parameters. -/
theorem continuous_cyl {x y : Bool} (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => cyl p t := by
  induction p with
  | nil => exact continuous_const
  | @cons y z p e ih =>
    cases z with
    | true => exact ih.mul (continuous_apply _)
    | false => exact ih

/-- The identifications of the reduced mapping cylinder of the map `g` of the non-identity
morphism, on the disjoint union of `X false × [0, 1]` and `X true`: the point `(a, 0)` is
identified with `g a`, and the points `(∗, s)` over the base point with the base point. -/
def CylRel (c c' : (X false × unitInterval) ⊕ X true) : Prop :=
  (∃ a : X false, c = Sum.inl (a, 0) ∧ c' = Sum.inr (boolMap F false true a)) ∨
    ∃ s : unitInterval, c = Sum.inl (pt false, s) ∧ c' = Sum.inr (pt true)

/-- The point of the reduced mapping cylinder with cylinder coordinate `s` over a point of
`X false`, and the point of a point of `X true`. -/
def cylPoint : ∀ x : Bool, unitInterval → X x → Quot (CylRel F)
  | false, s, a => Quot.mk _ (Sum.inl (a, s))
  | true, _, a => Quot.mk _ (Sum.inr a)

/-- The function on the pieces of the homotopy colimit to the reduced mapping cylinder. -/
def toCylinderCell ⦃x y : Bool⦄ (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : X x) : Quot (CylRel F) :=
  cylPoint F x (cyl p (extendSeq t)) a

theorem toCylinderCell_restrict {x y : Bool} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    (a : X x) : toCylinderCell F p (fun j => t j) a = cylPoint F x (cyl p t) a :=
  congrArg (fun s => cylPoint F x s a) (cyl_congr p fun _ hj => extendSeq_restrict t hj)

theorem toCylinderCell_rel (c c' : HocolimCells X) (h : HocolimRel F c c') :
    cellsLift (Quot.mk _ (Sum.inr (pt true))) (toCylinderCell F) c =
      cellsLift (Quot.mk _ (Sum.inr (pt true))) (toCylinderCell F) c' := by
  refine cellsLift_eq_of_hocolimRel F _ _ ?_ ?_ ?_ ?_ ?_ ?_ c c' h
  · intro x y q t a
    rw [toCylinderCell_restrict, toCylinderCell_restrict F q (fun j => skip 0 t j)]
    cases x with
    | false => rw [cyl_id_first]
    | true => rfl
  · intro w x y z p f q t a
    rw [toCylinderCell_restrict, toCylinderCell_restrict F _ (fun j => merge p.length t j),
      cyl_id_later]
  · intro w x y z p f q t a ht
    rw [toCylinderCell_restrict, toCylinderCell_restrict F q (fun j => t (p.length + 1 + j)),
      map_eq_boolMap, cyl_comp]
    have hle := le_of_path (p.cons f)
    cases w with
    | true =>
      cases y with
      | true => rfl
      | false => exact absurd hle (by decide)
    | false =>
      cases y with
      | true =>
        rw [cyl_cons_true, ht, mul_zero, zero_mul]
        exact Quot.sound (Or.inl ⟨a, rfl, rfl⟩)
      | false =>
        rw [cyl_of_false (p.cons f) rfl, one_mul]
        rfl
  · intro w x y z z' p f g q t a ht
    rw [toCylinderCell_restrict, toCylinderCell_restrict F _ (fun j => skip p.length t j),
      cyl_one p f g q t ht]
  · intro x y z p f t a ht
    rw [toCylinderCell_restrict, toCylinderCell_restrict, cyl_one_last p f t ht]
  · intro x y p t
    cases x with
    | true => rfl
    | false => exact Quot.sound (Or.inr ⟨_, rfl, rfl⟩)

/-- The map from the homotopy colimit to the reduced mapping cylinder. -/
def toCylinder : (Hocolim F).right → Quot (CylRel F) :=
  Hocolim.lift F (Quot.mk _ (Sum.inr (pt true))) (toCylinderCell F) (toCylinderCell_rel F)

theorem continuous_toCylinder : Continuous (toCylinder F) := by
  refine continuous_lift F _ _ _ fun x y p => ?_
  have hc : Continuous fun q : (Fin p.length → unitInterval) × X x => cyl p (extendSeq q.1) :=
    (continuous_cyl p).comp (continuous_extendSeq.comp continuous_fst)
  cases x with
  | false =>
    exact continuous_quot_mk.comp (continuous_inl.comp (continuous_snd.prodMk hc))
  | true => exact continuous_quot_mk.comp (continuous_inr.comp continuous_snd)

/-- The map from the reduced mapping cylinder to the homotopy colimit. -/
def fromCylinder : Quot (CylRel F) → (Hocolim F).right :=
  Quot.lift (Sum.elim (fun c => Hocolim.mk F arrow.toPath (fun _ => c.2) c.1) fun b =>
    Hocolim.mk F (Quiver.Path.nil : Quiver.Path true true) (fun j => j.elim0) b) (by
    rintro c c' (⟨a, rfl, rfl⟩ | ⟨s, rfl, rfl⟩)
    · exact mk_single_zero F arrow a
    · exact (mk_base F _ _).trans (mk_base F _ _).symm)

theorem continuous_fromCylinder : Continuous (fromCylinder F) := by
  refine continuous_quot_lift _ (Continuous.sumElim ?_ (continuous_mk_nil F true))
  exact (continuous_mk F arrow.toPath).comp
    ((continuous_pi fun _ => continuous_snd).prodMk continuous_fst)

theorem toCylinder_mk_arrow (s : unitInterval) (a : X false) :
    toCylinder F (Hocolim.mk F arrow.toPath (fun _ => s) a) = Quot.mk _ (Sum.inl (a, s)) := by
  change Quot.mk _ (Sum.inl (a, 1 * extendSeq (fun _ : Fin arrow.toPath.length => s) 0)) = _
  rw [one_mul, extendSeq_of_lt _ (show 0 < arrow.toPath.length from Nat.one_pos)]

theorem toCylinder_fromCylinder (c : Quot (CylRel F)) : toCylinder F (fromCylinder F c) = c := by
  induction c using Quot.ind with
  | _ c =>
    rcases c with ⟨a, s⟩ | b
    · exact toCylinder_mk_arrow F s a
    · rfl

theorem exists_fromCylinder_eq (z : (Hocolim F).right) : ∃ c, fromCylinder F c = z := by
  rcases exists_noIdentity F z with rfl | ⟨x, y, p, t, a, hp, rfl⟩
  · exact ⟨Quot.mk _ (Sum.inr (pt true)), mk_base F _ _⟩
  · have hlen := length_le_one_of_noIdentity p hp
    cases p with
    | nil =>
      have ht : t = fun j => j.elim0 := funext fun j => j.elim0
      subst ht
      cases x with
      | false => exact ⟨Quot.mk _ (Sum.inl (a, 1)), mk_single_one F arrow a⟩
      | true => exact ⟨Quot.mk _ (Sum.inr a), rfl⟩
    | @cons y' _ p' e =>
      cases p' with
      | nil =>
        rw [Burnside.noIdentity_cons] at hp
        have hle := leOfHom e
        have hne : x ≠ y := fun hh => hp.2 hh (Subsingleton.elim _ _)
        cases x with
        | false =>
          cases y with
          | false => exact absurd rfl hne
          | true =>
            have he : e = arrow := Subsingleton.elim _ _
            subst he
            refine ⟨Quot.mk _ (Sum.inl (a, t ⟨0, Nat.one_pos⟩)), ?_⟩
            change Hocolim.mk F arrow.toPath (fun _ => t ⟨0, Nat.one_pos⟩) a = _
            congr 1
            funext j
            exact congrArg t (Fin.ext (by have := j.2; change (j : ℕ) < 1 at this; omega))
        | true =>
          cases y with
          | false => exact absurd hle (by decide)
          | true => exact absurd rfl hne
      | cons p'' e' =>
        rw [Quiver.Path.length_cons, Quiver.Path.length_cons] at hlen
        omega

theorem fromCylinder_toCylinder (z : (Hocolim F).right) : fromCylinder F (toCylinder F z) = z := by
  obtain ⟨c, rfl⟩ := exists_fromCylinder_eq F z
  rw [toCylinder_fromCylinder]

/-- Example. On the ordered set `false < true` a homotopy coherent diagram is a pointed map
`g : X false → X true`, and its homotopy colimit is the reduced mapping cylinder of `g`, the
quotient of the disjoint union of `X false × [0, 1]` and `X true` in which `(a, 0)` is
identified with `g a` and every `(∗, s)` with the base point: there is a homeomorphism that
sends the base point to the base point, the point `a` of `X false` to `(a, 1)`, the point
`b` of `X true` to `b` and the point `(t; a)` over the non-identity morphism to `(a, t)`. -/
theorem exists_homeomorph_cylinder :
    ∃ e : (Hocolim F).right ≃ₜ Quot (CylRel F),
      e ((Hocolim F).pt) = Quot.mk _ (Sum.inr (pt true)) ∧
      (∀ a, e (Hocolim.mk F (Quiver.Path.nil : Quiver.Path false false) (fun j => j.elim0) a) =
        Quot.mk _ (Sum.inl (a, 1))) ∧
      (∀ b, e (Hocolim.mk F (Quiver.Path.nil : Quiver.Path true true) (fun j => j.elim0) b) =
        Quot.mk _ (Sum.inr b)) ∧
      ∀ s a, e (Hocolim.mk F arrow.toPath (fun _ => s) a) = Quot.mk _ (Sum.inl (a, s)) :=
  ⟨{ toFun := toCylinder F
     invFun := fromCylinder F
     left_inv := fromCylinder_toCylinder F
     right_inv := toCylinder_fromCylinder F
     continuous_toFun := continuous_toCylinder F
     continuous_invFun := continuous_fromCylinder F }, rfl, fun _ => rfl, fun _ => rfl,
    toCylinder_mk_arrow F⟩

/-- The homotopy coherent diagram with the same pointed space at every object and the
identity map for every sequence of morphisms. -/
def identityDiagram (C : Type u) [Category.{v} C] (W : Type w) [TopologicalSpace W] (w₀ : W) :
    HomotopyCoherentDiagram (fun _ : C => W) fun _ => w₀ where
  map _ := ⟨fun q => q.2, continuous_snd⟩
  map_base _ _ := rfl
  map_nil _ _ _ := rfl
  map_zero _ _ _ _ _ := rfl
  map_one _ _ _ _ _ _ _ := rfl
  map_id_first _ _ _ := rfl
  map_id_middle _ _ _ _ _ _ := rfl
  map_id_last _ _ _ := rfl

/-- The product of the cylinder coordinate and the point, on the reduced cylinder of the
unit interval. -/
def cylinderProduct :
    Quot (CylRel (identityDiagram Bool unitInterval 0)) → unitInterval :=
  Quot.lift (Sum.elim (fun c => c.2 * c.1) fun _ => 0) (by
    rintro c c' (⟨a, rfl, rfl⟩ | ⟨s, rfl, rfl⟩)
    · exact zero_mul a
    · exact mul_zero s)

theorem continuous_cylinderProduct : Continuous cylinderProduct :=
  continuous_quot_lift _ (Continuous.sumElim (continuous_snd.mul continuous_fst) continuous_const)

/-- Example. On the ordered set `false < true`, take the unit interval, pointed at `0`, at
both objects and the identity map for every sequence of morphisms. The homotopy colimit is
the reduced cylinder of the interval, and the product of the cylinder coordinate and the
point is a continuous function on it: it is `a` at the point `a` of the interval at `false`
and `0` on the interval at `true`; on the cylinder over the non-identity morphism `e` it is
`s a` at `(s; a)`; it is `t₁ t₂ a` at `(t₁, t₂; a)` over `e` followed by an identity, and
`t₂ a` at `(t₁, t₂; a)` over an identity followed by `e`. -/
theorem exists_continuous_eq_mul (e : (false : Bool) ⟶ true) :
    ∃ (F : HomotopyCoherentDiagram (fun _ : Bool => unitInterval) fun _ => 0)
      (H : (Hocolim F).right → unitInterval), Continuous H ∧
      (∀ {x y : Bool} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
        (a : unitInterval), F.map p (t, a) = a) ∧
      (∀ a, H (Hocolim.mk F (Quiver.Path.nil : Quiver.Path false false) (fun j => j.elim0) a) =
        a) ∧
      (∀ b, H (Hocolim.mk F (Quiver.Path.nil : Quiver.Path true true) (fun j => j.elim0) b) =
        0) ∧
      (∀ s a, H (Hocolim.mk F e.toPath (fun _ => s) a) = s * a) ∧
      (∀ (t : ℕ → unitInterval) (a : unitInterval),
        H (Hocolim.mk F (e.toPath.cons (𝟙 true)) (fun j => t j) a) = t 0 * t 1 * a) ∧
      ∀ (t : ℕ → unitInterval) (a : unitInterval),
        H (Hocolim.mk F ((𝟙 false : false ⟶ false).toPath.cons e) (fun j => t j) a) =
          t 1 * a := by
  have he : e = arrow := Subsingleton.elim _ _
  subst he
  refine ⟨identityDiagram Bool unitInterval 0,
    fun z => cylinderProduct (toCylinder (identityDiagram Bool unitInterval 0) z),
    continuous_cylinderProduct.comp (continuous_toCylinder _), fun _ _ _ => rfl,
    fun a => one_mul a, fun _ => rfl, fun s a => ?_, fun t a => ?_, fun t a => ?_⟩
  · change cylinderProduct (toCylinder _ (Hocolim.mk _ arrow.toPath (fun _ => s) a)) = _
    rw [toCylinder_mk_arrow]
    rfl
  · change cylinderProduct (toCylinderCell _ (arrow.toPath.cons (𝟙 true)) (fun j => t j) a) = _
    rw [toCylinderCell_restrict]
    change 1 * t 0 * t 1 * a = _
    rw [one_mul]
  · change cylinderProduct (toCylinderCell _ ((𝟙 false : false ⟶ false).toPath.cons arrow)
      (fun j => t j) a) = _
    rw [toCylinderCell_restrict]
    change 1 * t 1 * a = _
    rw [one_mul]

/-- Non-example. The homotopy colimit is not the colimit: for the identity map of the unit
interval, seen as a diagram on the ordered set `false < true`, the colimit is the interval at
`true`, and its points do not fill the homotopy colimit. -/
theorem exists_not_surjective_mk_nil :
    ∃ F : HomotopyCoherentDiagram (fun _ : Bool => unitInterval) fun _ => 0,
      (∀ {x y : Bool} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
        (a : unitInterval), F.map p (t, a) = a) ∧
      ¬ Function.Surjective fun b : unitInterval =>
        Hocolim.mk F (Quiver.Path.nil : Quiver.Path true true) (fun j => j.elim0) b := by
  obtain ⟨F, H, -, hF, h₀, h₁, -⟩ := exists_continuous_eq_mul arrow
  refine ⟨F, hF, fun hs => ?_⟩
  obtain ⟨b, hb⟩ := hs (Hocolim.mk F (Quiver.Path.nil : Quiver.Path false false)
    (fun j => j.elim0) 1)
  have h := congrArg H hb
  rw [h₀, h₁] at h
  exact zero_ne_one h

end Arrow

section Top

variable {P : Type u} [Preorder P] [OrderTop P] {X : P → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

/-- The function on the pieces of the homotopy colimit to the space at the greatest element:
the map of the sequence followed by the morphism to the greatest element. -/
def toTopCell ⦃x y : P⦄ (p : Quiver.Path x y) (t : Fin p.length → unitInterval) (a : X x) :
    X ⊤ :=
  F.map (p.cons (homOfLE le_top)) (fun j => extendSeq t j, a)

theorem toTopCell_restrict {x y : P} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    toTopCell F p (fun j => t j) a = F.map (p.cons (homOfLE le_top)) (fun j => t j, a) := by
  have h : (fun j : Fin ((p.cons (homOfLE (le_top : y ≤ ⊤))).length - 1) =>
      extendSeq (fun j : Fin p.length => t j) j) =
        fun j : Fin ((p.cons (homOfLE (le_top : y ≤ ⊤))).length - 1) => t j :=
    funext fun j => extendSeq_restrict t j.isLt
  exact congrArg (fun s => F.map (p.cons (homOfLE le_top)) (s, a)) h

theorem toTopCell_rel (c c' : HocolimCells X) (h : HocolimRel F c c') :
    cellsLift (pt ⊤) (toTopCell F) c = cellsLift (pt ⊤) (toTopCell F) c' := by
  refine cellsLift_eq_of_hocolimRel F _ _ ?_ ?_ ?_ ?_ ?_ ?_ c c' h
  · intro x y q t a
    rw [toTopCell_restrict, toTopCell_restrict F q (fun j => skip 0 t j)]
    exact F.map_id_first (q.cons (homOfLE le_top)) t a
  · intro w x y z p f q t a
    rw [toTopCell_restrict, toTopCell_restrict F _ (fun j => merge p.length t j)]
    exact F.map_id_middle (p.cons f) (q.cons (homOfLE le_top)) t a (Nat.succ_ne_zero _)
      (Nat.succ_ne_zero _)
  · intro w x y z p f q t a ht
    rw [toTopCell_restrict, toTopCell_restrict F q (fun j => t (p.length + 1 + j))]
    exact F.map_zero (p.cons f) (q.cons (homOfLE le_top)) t a ht
  · intro w x y z z' p f g q t a ht
    rw [toTopCell_restrict, toTopCell_restrict F _ (fun j => skip p.length t j)]
    exact F.map_one p f g (q.cons (homOfLE le_top)) t a ht
  · intro x y z p f t a ht
    rw [toTopCell_restrict, toTopCell_restrict]
    have h₁ := F.map_one p f (homOfLE (le_top : z ≤ ⊤)) Quiver.Path.nil t a ht
    have h₂ : f ≫ homOfLE (le_top : z ≤ ⊤) = homOfLE (le_top : y ≤ ⊤) := Subsingleton.elim _ _
    have h₃ : (fun j : Fin ((p.cons (homOfLE (le_top : y ≤ ⊤))).length - 1) =>
        skip p.length t j) =
          fun j : Fin ((p.cons (homOfLE (le_top : y ≤ ⊤))).length - 1) => t j :=
      funext fun j => skip_of_lt t j.isLt
    rw [h₂] at h₁
    exact h₁.trans (congrArg (fun s => F.map (p.cons (homOfLE le_top)) (s, a)) h₃)
  · intro x y p t
    exact F.map_base _ _

/-- Property. On an ordered set with a greatest element, the homotopy colimit maps onto the
space at the greatest element: the point `(fₙ, …, f₁; t₁, …, tₙ; a)` goes to the image of `a`
under the map of the diagram for the sequence `f₁, …, fₙ` followed by the morphism to the
greatest element, at the parameters `t₁, …, tₙ`. The map is continuous and preserves the
base points. -/
theorem exists_continuous_to_top :
    ∃ r : (Hocolim F).right → X ⊤, Continuous r ∧ r (Hocolim F).pt = pt ⊤ ∧
      ∀ {x y : P} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
        r (Hocolim.mk F p (fun j => t j) a) =
          F.map (p.cons (homOfLE le_top)) (fun j => t j, a) := by
  refine ⟨Hocolim.lift F (pt ⊤) (toTopCell F) (toTopCell_rel F),
    continuous_lift F _ _ _ fun x y p => ?_, rfl, fun p t a => toTopCell_restrict F p t a⟩
  exact (F.map (p.cons (homOfLE le_top))).continuous.comp
    ((continuous_pi fun j : Fin ((p.cons (homOfLE (le_top : y ≤ ⊤))).length - 1) =>
      (continuous_apply (j : ℕ)).comp (continuous_extendSeq.comp continuous_fst)).prodMk
      continuous_snd)

/-- Property. On an ordered set with a greatest element, the space at the greatest element
is a retract of the homotopy colimit. -/
theorem exists_retraction_top :
    ∃ r : (Hocolim F).right → X ⊤, Continuous r ∧
      ∀ b, r (Hocolim.mk F (Quiver.Path.nil : Quiver.Path (⊤ : P) ⊤) (fun j => j.elim0) b) =
        b := by
  obtain ⟨r, hr, -, h⟩ := exists_continuous_to_top F
  refine ⟨r, hr, fun b => ?_⟩
  have h₁ := h (Quiver.Path.nil : Quiver.Path (⊤ : P) ⊤) (fun _ => 0) b
  have h₂ : (fun j : Fin (Quiver.Path.nil : Quiver.Path (⊤ : P) ⊤).length =>
      (0 : unitInterval)) = fun j => j.elim0 := funext fun j => j.elim0
  rw [h₂] at h₁
  rw [h₁]
  have h₃ : homOfLE (le_top : (⊤ : P) ≤ ⊤) = 𝟙 ⊤ := Subsingleton.elim _ _
  rw [h₃]
  exact (F.map_id_last (Quiver.Path.nil : Quiver.Path (⊤ : P) ⊤) (fun _ => 0) b).trans
    (F.map_nil _ _ b)

end Top

section Chain

/-- Example. A diagram that does not commute. On the chain `0 < 1 < 2`, with the unit
interval, pointed at `0`, at every object, take a diagram whose map of the sequence
`0 < 1 < 2` is the homotopy `(s, a) ↦ (1 - s) a`, from the identity to the constant map.
Its homotopy colimit retracts onto the interval at `2`, by a map that sends the point
`(t₁, t₂; a)` over the sequence `0 < 1 < 2` to `(1 - t₁) a`: the homotopy of the diagram at
the parameter `t₁`. -/
theorem exists_retraction_chain (f : (0 : Fin 3) ⟶ 1) (g : (1 : Fin 3) ⟶ 2) :
    ∃ (F : HomotopyCoherentDiagram (fun _ : Fin 3 => unitInterval) fun _ => 0)
      (r : (Hocolim F).right → unitInterval), Continuous r ∧
      (∀ s a, F.map (f.toPath.comp g.toPath) (fun _ => s, a) = unitInterval.symm s * a) ∧
      (∀ b, r (Hocolim.mk F (Quiver.Path.nil : Quiver.Path (2 : Fin 3) 2) (fun j => j.elim0) b) =
        b) ∧
      ∀ (t : ℕ → unitInterval) (a : unitInterval),
        r (Hocolim.mk F (f.toPath.comp g.toPath) (fun j => t j) a) =
          unitInterval.symm (t 0) * a := by
  obtain ⟨D, -, -, -, hD⟩ := DiagramSanity.exists_not_commutative
  have hf : f = homOfLE (show (0 : Fin 3) ≤ 1 by decide) := Subsingleton.elim _ _
  have hg : g = homOfLE (show (1 : Fin 3) ≤ 2 by decide) := Subsingleton.elim _ _
  subst hf hg
  obtain ⟨r, hr, -, h⟩ := exists_continuous_to_top D
  have hid : ∀ {x : Fin 3} (p : Quiver.Path x (2 : Fin 3)) (t : ℕ → unitInterval)
      (a : unitInterval), r (Hocolim.mk D p (fun j => t j) a) = D.map p (fun j => t j, a) :=
    fun p t a => (h p t a).trans (D.map_id_last p t a)
  refine ⟨D, r, hr, hD, fun b => ?_, fun t a => ?_⟩
  · have h₁ := hid (Quiver.Path.nil : Quiver.Path (2 : Fin 3) 2) (fun _ => 0) b
    have h₂ : (fun j : Fin (Quiver.Path.nil : Quiver.Path (2 : Fin 3) 2).length =>
        (0 : unitInterval)) = fun j => j.elim0 := funext fun j => j.elim0
    rw [h₂] at h₁
    exact h₁.trans (D.map_nil _ _ b)
  · rw [hid]
    have h₂ : (fun j : Fin (((homOfLE (show (0 : Fin 3) ≤ 1 by decide)).toPath.comp
        (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).toPath).length - 1) => t j) = fun _ => t 0 :=
      funext fun j => congrArg t (Nat.lt_one_iff.1 j.isLt)
    rw [h₂]
    exact hD (t 0) a

end Chain

section Span

open Limits

variable {X : WalkingSpan → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}

/-- Value. On the category `left ⟵ zero ⟶ right`, the homotopy colimit of a diagram with
one-point spaces at `left` and at `right` is the reduced suspension of the space at `zero`:
the homotopy pushout of `∗ ⟵ X ⟶ ∗`. The homeomorphism keeps the base points and sends the
space at `zero` to the middle of the suspension. -/
theorem exists_homeomorph_suspension_span (F : HomotopyCoherentDiagram X pt)
    [Subsingleton (X WalkingSpan.left)] [Subsingleton (X WalkingSpan.right)] :
    ∃ e : (Hocolim F).right ≃ₜ
        (PointedTopCat.suspension.obj
          (PointedTopCat.of (X WalkingSpan.zero) (pt WalkingSpan.zero))).right,
      e (Hocolim F).pt = (PointedTopCat.suspension.obj
          (PointedTopCat.of (X WalkingSpan.zero) (pt WalkingSpan.zero))).pt ∧
      ∀ a : X WalkingSpan.zero,
        e (Hocolim.mk F (Quiver.Path.nil : Quiver.Path WalkingSpan.zero WalkingSpan.zero)
          (fun j => j.elim0) a) = Quot.mk _ (a, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  refine Hocolim.exists_homeomorph_suspension F (f₀ := WalkingSpan.Hom.fst)
    (f₁ := WalkingSpan.Hom.snd) (fun {y} f => ?_) (fun {y} f => ?_) (fun {y} f => ?_)
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) fun c hc => ?_
  · cases f with
    | id => exact Or.inl ⟨rfl, rfl⟩
    | init j =>
      cases j
      · exact Or.inr (Or.inl ⟨rfl, (Category.comp_id WalkingSpan.Hom.fst).symm⟩)
      · exact Or.inr (Or.inr ⟨rfl, (Category.comp_id WalkingSpan.Hom.snd).symm⟩)
  · cases f
    exact ⟨rfl, rfl⟩
  · cases f
    exact ⟨rfl, rfl⟩
  · rcases c with _ | _ | _
    · exact absurd rfl hc
    · infer_instance
    · infer_instance

end Span

end HocolimSanity

end HomotopyCoherentDiagram
