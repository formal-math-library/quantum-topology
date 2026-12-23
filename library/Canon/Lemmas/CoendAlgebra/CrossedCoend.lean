import Canon.Lemmas.CoendAlgebra.CrossedRel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The coend algebra of crossed sets

The coend `∫^V V* ⊗ V` of the braided category of crossed `G`-sets and relations is the set of
pairs `(s, c)` of elements of `G`, with `G` acting by conjugation and the degree
`s⁻¹ c s c⁻¹`: the pair `(v, v')` of a point of `V*` and a point of `V` is related to `(s, c)`
when `s = |v|` and `v' = c • v`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

section Pairing

variable {X Y : CrossedRel G} [ExactPairing X Y]

/-- In an exact pairing of crossed sets, the unit followed by the counit is the identity of the
first object. -/
theorem pairing_left (x x' : X.α) :
    (∃ y : Y.α, Hom.rel (η_ X Y) PUnit.unit ((x, y) : X.α × Y.α) ∧
      Hom.rel (ε_ X Y) ((y, x') : Y.α × X.α) PUnit.unit) ↔ x = x' := by
  have h := congrArg (fun f => Hom.rel f ((PUnit.unit, x') : PUnit × X.α)
    ((x, PUnit.unit) : X.α × PUnit)) (ExactPairing.evaluation_coevaluation X Y)
  simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_hom, rel_leftUnitor_hom,
    rel_rightUnitor_inv, exists_tensor, exists_eq_left', eq_iff_iff] at h
  constructor
  · rintro ⟨y, h₁, h₂⟩
    exact (Prod.ext_iff.1 (h.1 ⟨x, y, x', ⟨h₁, rfl⟩, rfl, h₂⟩)).1.symm
  · rintro rfl
    obtain ⟨x₁, y, y₁, ⟨h₁, rfl⟩, rfl, h₂⟩ := h.2 rfl
    exact ⟨y, h₁, h₂⟩

/-- In an exact pairing of crossed sets, the unit followed by the counit is the identity of the
second object. -/
theorem pairing_right (y y' : Y.α) :
    (∃ x : X.α, Hom.rel (η_ X Y) PUnit.unit ((x, y') : X.α × Y.α) ∧
      Hom.rel (ε_ X Y) ((y, x) : Y.α × X.α) PUnit.unit) ↔ y = y' := by
  have h := congrArg (fun f => Hom.rel f ((y, PUnit.unit) : Y.α × PUnit)
    ((PUnit.unit, y') : PUnit × Y.α)) (ExactPairing.coevaluation_evaluation X Y)
  simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_inv, rel_rightUnitor_hom,
    rel_leftUnitor_inv, exists_tensor, exists_eq_left', eq_iff_iff] at h
  constructor
  · rintro ⟨x, h₁, h₂⟩
    exact (Prod.ext_iff.1 (h.1 ⟨y, x, y', ⟨rfl, h₁⟩, h₂, rfl⟩)).2
  · rintro rfl
    obtain ⟨y₁, x, y₂, ⟨rfl, h₁⟩, h₂, rfl⟩ := h.2 rfl
    exact ⟨x, h₁, h₂⟩

/-- In an exact pairing of crossed sets, points that the counit relates are related by the
unit. -/
theorem rel_coevaluation_of_rel_evaluation {x : X.α} {y : Y.α}
    (h : Hom.rel (ε_ X Y) ((y, x) : Y.α × X.α) PUnit.unit) :
    Hom.rel (η_ X Y) PUnit.unit ((x, y) : X.α × Y.α) := by
  obtain ⟨x₀, h₁, h₂⟩ := (pairing_right (X := X) y y).2 rfl
  obtain rfl := (pairing_left x₀ x).1 ⟨y, h₁, h⟩
  exact h₁

/-- In an exact pairing of crossed sets, every point of the second object is related by the
counit to a point of the first. -/
theorem exists_rel_evaluation (y : Y.α) :
    ∃ x : X.α, Hom.rel (ε_ X Y) ((y, x) : Y.α × X.α) PUnit.unit := by
  obtain ⟨x₀, -, h₂⟩ := (pairing_right (X := X) y y).2 rfl
  exact ⟨x₀, h₂⟩

/-- In an exact pairing of crossed sets, points that the counit relates have inverse degrees. -/
theorem deg_of_rel_evaluation {x : X.α} {y : Y.α}
    (h : Hom.rel (ε_ X Y) ((y, x) : Y.α × X.α) PUnit.unit) : Y.deg y = (X.deg x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (deg_eq (ε_ X Y) h)

end Pairing

/-- The adjoint mate of a morphism of crossed sets, as a relation. -/
theorem rel_rightAdjointMate {V W : CrossedRel G} [HasRightDual V] [HasRightDual W] (f : V ⟶ W)
    (e : (Wᘁ : CrossedRel G).α) (d : (Vᘁ : CrossedRel G).α) :
    Hom.rel (rightAdjointMate f) e d ↔ ∃ (v : V.α) (w : W.α),
      Hom.rel (η_ V Vᘁ) PUnit.unit ((v, d) : V.α × (Vᘁ : CrossedRel G).α) ∧ Hom.rel f v w ∧
        Hom.rel (ε_ W Wᘁ) ((e, w) : (Wᘁ : CrossedRel G).α × W.α) PUnit.unit := by
  simp only [rightAdjointMate, rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_inv,
    rel_leftUnitor_hom, rel_rightUnitor_inv, exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨_, v, _, ⟨rfl, h₁⟩, _, w, _, ⟨rfl, h₂, rfl⟩, _, _, ⟨h₃, rfl⟩, rfl⟩
    exact ⟨v, w, h₁, h₂, h₃⟩
  · rintro ⟨v, w, h₁, h₂, h₃⟩
    exact ⟨e, v, d, ⟨rfl, h₁⟩, e, w, d, ⟨rfl, h₂, rfl⟩, PUnit.unit, d, ⟨h₃, rfl⟩, rfl⟩

/-- A point of the coend of crossed sets: the degree `base` of a point `v` and an element
`move` of the group that carries `v` to a second point. -/
@[ext]
structure CoendPt (G : Type) where
  /-- The degree of the first point. -/
  base : G
  /-- An element of the group that carries the first point to the second. -/
  move : G

/-- Equality of points of the coend is decidable when equality in the group is. -/
instance {G : Type} [DecidableEq G] : DecidableEq (CoendPt G) := fun p q =>
  decidable_of_iff (p.base = q.base ∧ p.move = q.move) CoendPt.ext_iff.symm

/-- The group acts on the points of the coend by conjugation of both components. -/
instance : MulAction G (CoendPt G) where
  smul g p := ⟨g * p.base * g⁻¹, g * p.move * g⁻¹⟩
  one_smul p := CoendPt.ext (by change 1 * p.base * 1⁻¹ = p.base; group)
    (by change 1 * p.move * 1⁻¹ = p.move; group)
  mul_smul g h p := CoendPt.ext
    (by change g * h * p.base * (g * h)⁻¹ = g * (h * p.base * h⁻¹) * g⁻¹; group)
    (by change g * h * p.move * (g * h)⁻¹ = g * (h * p.move * h⁻¹) * g⁻¹; group)

/-- The component `base` of `g • p` is the conjugate by `g` of the component `base` of `p`. -/
@[simp] theorem CoendPt.smul_base (g : G) (p : CoendPt G) : (g • p).base = g * p.base * g⁻¹ := rfl

/-- The component `move` of `g • p` is the conjugate by `g` of the component `move` of `p`. -/
@[simp] theorem CoendPt.smul_move (g : G) (p : CoendPt G) : (g • p).move = g * p.move * g⁻¹ := rfl

/-- The degree of a point `(s, c)` of the coend: `s⁻¹ c s c⁻¹`. -/
def CoendPt.twist (p : CoendPt G) : G :=
  p.base⁻¹ * p.move * p.base * p.move⁻¹

/-- The degree of `g • p` is the conjugate by `g` of the degree of `p`. -/
theorem CoendPt.twist_smul (g : G) (p : CoendPt G) : (g • p).twist = g * p.twist * g⁻¹ := by
  simp only [CoendPt.twist, CoendPt.smul_base, CoendPt.smul_move]
  group

/-- The product of two points `(s₁, c₁)` and `(s₂, c₂)` of the coend with `c₂ = c₁ γ`, where
`γ = s₁⁻¹ c₁ s₁ c₁⁻¹`: the point `(s₁ γ s₂ γ⁻¹, c₁)`. -/
def CoendPt.mul (p₁ p₂ : CoendPt G) : CoendPt G :=
  ⟨p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹, p₁.move⟩

/-- The action of the group on the points of the coend respects their product. -/
theorem CoendPt.smul_mul (g : G) (p₁ p₂ : CoendPt G) :
    g • p₁.mul p₂ = (g • p₁).mul (g • p₂) := by
  refine CoendPt.ext ?_ rfl
  simp only [CoendPt.mul, CoendPt.smul_base, CoendPt.twist_smul]
  group

/-- The degree of the product of two points `p₁`, `p₂` of the coend is the product of their degrees,
when `p₂.move = p₁.move * p₁.twist`. -/
theorem CoendPt.twist_mul {p₁ p₂ : CoendPt G} (h : p₂.move = p₁.move * p₁.twist) :
    (p₁.mul p₂).twist = p₁.twist * p₂.twist := by
  simp only [CoendPt.twist, CoendPt.mul] at h ⊢
  rw [h]
  group

variable (G) in
/-- The coend of crossed sets: the pairs `(s, c)` of elements of the group, under conjugation,
with the degree `s⁻¹ c s c⁻¹`. -/
abbrev coend : CrossedRel G where
  α := CoendPt G
  deg p := p.twist
  deg_smul := CoendPt.twist_smul

/-- The free crossed set on a point of degree `s`: the group under left translation, with the
degree `a ↦ a s a⁻¹`. -/
abbrev orbit (s : G) : CrossedRel G where
  α := G
  deg a := a * s * a⁻¹
  deg_smul g a := by
    rw [smul_eq_mul]
    group

/-- The degree of the element `a` of the free crossed set on a point of degree `s` is `a s a⁻¹`. -/
@[simp] theorem deg_orbit (s a : G) : (orbit s).deg a = a * s * a⁻¹ := rfl

/-- The coend map of a crossed set `V` with a dual `V*`: a point `d` of `V*` and a point `v'` of
`V` are related to `(s, c)` when the point `v` dual to `d` has degree `s` and `v' = c • v`. -/
def coendι (V : CrossedRel G) [HasRightDual V] : (Vᘁ : CrossedRel G) ⊗ V ⟶ coend G :=
  (⟨fun p q => ∃ v : V.α, Hom.rel (ε_ V Vᘁ) ((p.1, v) : (Vᘁ : CrossedRel G).α × V.α) PUnit.unit ∧
      q.base = V.deg v ∧ p.2 = q.move • v,
    fun {p q} ⟨v, h, hb, hm⟩ => by
      change (Vᘁ : CrossedRel G).deg p.1 * V.deg p.2 = q.base⁻¹ * q.move * q.base * q.move⁻¹
      rw [deg_of_rel_evaluation h, hm, V.deg_smul, hb]
      group,
    fun g p q ⟨v, h, hb, hm⟩ => ⟨g • v, smul_rel (ε_ V Vᘁ) g h, by
      rw [V.deg_smul, ← hb]; rfl, by
      change g • p.2 = (g * q.move * g⁻¹) • g • v
      rw [hm, smul_smul, smul_smul, inv_mul_cancel_right]⟩⟩ :
    Hom ((Vᘁ : CrossedRel G) ⊗ V) (coend G))

/-- The coend maps of crossed sets are dinatural. -/
theorem coendι_dinatural (V W : CrossedRel G) [HasRightDual V] [HasRightDual W] (f : V ⟶ W) :
    rightAdjointMate f ▷ V ≫ coendι V = (Wᘁ : CrossedRel G) ◁ f ≫ coendι W := by
  refine hom_ext fun p q => ?_
  obtain ⟨e, v'⟩ := p
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, exists_tensor, rel_rightAdjointMate]
  constructor
  · rintro ⟨d, _, ⟨⟨v, w, h₁, h₂, h₃⟩, rfl⟩, v₂, h₄, hb, hm⟩
    obtain rfl := (pairing_left v v₂).1 ⟨d, h₁, h₄⟩
    obtain rfl : v' = q.move • v := hm
    exact ⟨e, q.move • w, ⟨rfl, smul_rel f _ h₂⟩, w, h₃, hb.trans (deg_eq f h₂), rfl⟩
  · rintro ⟨_, w', ⟨rfl, h₁⟩, w, h₂, hb, rfl⟩
    obtain ⟨d, h₃, h₄⟩ := (pairing_left (Y := (Vᘁ : CrossedRel G)) (q.move⁻¹ • v')
      (q.move⁻¹ • v')).2 rfl
    have h₅ : Hom.rel f (q.move⁻¹ • v') w := by
      rw [rel_smul_left, inv_inv]
      exact h₁
    exact ⟨d, v', ⟨⟨q.move⁻¹ • v', w, h₃, h₅, h₂⟩, rfl⟩, q.move⁻¹ • v', h₄,
      hb.trans (deg_eq f h₅).symm, (smul_inv_smul _ _).symm⟩

/-- The evaluation of a crossed set relates the pairs of equal points to the point of the unit. -/
@[simp] theorem rel_evaluation (X : CrossedRel G) (p : ((Xᘁ : CrossedRel G) ⊗ X).α)
    (u : (𝟙_ (CrossedRel G)).α) :
    Hom.rel (ε_ X Xᘁ) p u ↔ @_root_.Prod.fst X.α X.α p = @_root_.Prod.snd X.α X.α p := Iff.rfl

/-- The coevaluation of a crossed set relates the point of the unit to the pairs of equal points. -/
@[simp] theorem rel_coevaluation (X : CrossedRel G) (u : (𝟙_ (CrossedRel G)).α)
    (p : (X ⊗ (Xᘁ : CrossedRel G)).α) :
    Hom.rel (η_ X Xᘁ) u p ↔ @_root_.Prod.fst X.α X.α p = @_root_.Prod.snd X.α X.α p := Iff.rfl

/-- The degree of a point in the right dual of a crossed set is the inverse of its degree in the
crossed set. -/
@[simp] theorem deg_rightDual (X : CrossedRel G) (x : X.α) :
    (Xᘁ : CrossedRel G).deg x = (X.deg x)⁻¹ := rfl

/-- The relation from a crossed set to the free crossed set on one of its points `v`: a point
`v'` is related to the elements of the group that carry `v` to `v'`. -/
def toOrbit (V : CrossedRel G) (v : V.α) : V ⟶ orbit (V.deg v) :=
  (⟨fun v' a => a • v = v', fun {v' a} h => by rw [← h, V.deg_smul],
    fun g v' a h => by rw [← h, smul_eq_mul, mul_smul]⟩ : Hom V (orbit (V.deg v)))

/-- The morphism `toOrbit V v` relates a point `v'` to the elements `a` of the group with `a • v =
v'`. -/
@[simp] theorem rel_toOrbit (V : CrossedRel G) (v v' : V.α) (a : G) :
    Hom.rel (toOrbit V v) v' a ↔ a • v = v' := Iff.rfl

/-- Right translation by `u`, from the free crossed set on a point of degree `u s u⁻¹` to the
free crossed set on a point of degree `s`. -/
def orbitMul (s u : G) : orbit (u * s * u⁻¹) ⟶ orbit s :=
  (⟨fun a b => a * u = b, fun {a b} h => by rw [← h, deg_orbit, deg_orbit]; group,
    fun g a b h => by rw [← h]; exact mul_assoc g a u⟩ :
    Hom (orbit (u * s * u⁻¹)) (orbit s))

/-- The morphism `orbitMul s u` relates `a` to `a * u` and to nothing else. -/
@[simp] theorem rel_orbitMul (s u a b : G) : Hom.rel (orbitMul s u) a b ↔ a * u = b := Iff.rfl

section Universal

variable {M : CrossedRel G}
  (g : ∀ (V : CrossedRel G) [HasRightDual V], (Vᘁ : CrossedRel G) ⊗ V ⟶ M)
  (hg : ∀ (V W : CrossedRel G) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
    rightAdjointMate f ▷ V ≫ g V = (Wᘁ : CrossedRel G) ◁ f ≫ g W)

include hg

/-- A dinatural family on crossed sets is determined on a crossed set `V` by its value on the
free crossed set on a point of `V`. -/
theorem dinatural_toOrbit (V : CrossedRel G) [HasRightDual V] (v v' : V.α) (m : M.α) :
    (∃ d : (Vᘁ : CrossedRel G).α,
      Hom.rel (η_ V Vᘁ) PUnit.unit ((v, d) : V.α × (Vᘁ : CrossedRel G).α) ∧
        Hom.rel (g V) ((d, v') : (Vᘁ : CrossedRel G).α × V.α) m) ↔
      ∃ b : G, b • v = v' ∧ Hom.rel (g (orbit (V.deg v))) ((1, b) : G × G) m := by
  have h := congrArg (fun f => Hom.rel f ((1, v') : G × V.α) m)
    (hg V (orbit (V.deg v)) (toOrbit V v))
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, exists_tensor, rel_rightAdjointMate,
    rel_toOrbit, rel_evaluation, eq_iff_iff] at h
  constructor
  · rintro ⟨d, h₁, h₂⟩
    obtain ⟨_, b, ⟨rfl, hb⟩, h₃⟩ := h.1 ⟨d, v', ⟨⟨v, 1, h₁, one_smul _ _, rfl⟩, rfl⟩, h₂⟩
    exact ⟨b, hb, h₃⟩
  · rintro ⟨b, hb, h₃⟩
    obtain ⟨d, _, ⟨⟨_, _, h₁, rfl, rfl⟩, rfl⟩, h₂⟩ := h.2 ⟨1, b, ⟨rfl, hb⟩, h₃⟩
    rw [one_smul] at h₁
    exact ⟨d, h₁, h₂⟩

/-- A dinatural family on crossed sets, on the free crossed sets on points of conjugate
degrees. -/
theorem dinatural_orbitMul (s u a b : G) (m : M.α) :
    Hom.rel (g (orbit (u * s * u⁻¹))) ((a * u⁻¹, b) : G × G) m ↔
      Hom.rel (g (orbit s)) ((a, b * u) : G × G) m := by
  have h := congrArg (fun f => Hom.rel f ((a, b) : G × G) m)
    (hg (orbit (u * s * u⁻¹)) (orbit s) (orbitMul s u))
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, exists_tensor, rel_rightAdjointMate,
    rel_orbitMul, rel_evaluation, rel_coevaluation, eq_iff_iff] at h
  constructor
  · intro h₁
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ :=
      h.1 ⟨a * u⁻¹, b, ⟨⟨a * u⁻¹, a, rfl, inv_mul_cancel_right a u, rfl⟩, rfl⟩, h₁⟩
    exact h₂
  · intro h₁
    obtain ⟨x, _, ⟨⟨_, _, rfl, rfl, rfl⟩, rfl⟩, h₂⟩ := h.2 ⟨a, b * u, ⟨rfl, rfl⟩, h₁⟩
    rw [mul_inv_cancel_right]
    exact h₂

/-- The map out of the coend of crossed sets that a dinatural family induces: the pair
`(s, c)` goes where the family on the free crossed set on a point of degree `s` sends the pair
of `1` and `c`. -/
def coendDesc : coend G ⟶ M :=
  (⟨fun p m => Hom.rel (g (orbit p.base)) ((1, p.move) : G × G) m,
    fun {p m} h => by
      rw [← deg_eq _ h]
      change p.base⁻¹ * p.move * p.base * p.move⁻¹ =
        (1 * p.base * 1⁻¹)⁻¹ * (p.move * p.base * p.move⁻¹)
      group,
    fun u p m h => by
      change Hom.rel (g (orbit (u * p.base * u⁻¹))) ((1, u * p.move * u⁻¹) : G × G) (u • m)
      have h₁ : Hom.rel (g (orbit p.base)) ((u, u * p.move * u⁻¹ * u) : G × G) (u • m) := by
        have h₂ : Hom.rel (g (orbit p.base)) ((u * 1, u * p.move) : G × G) (u • m) :=
          smul_rel _ u h
        rw [mul_one] at h₂
        rw [inv_mul_cancel_right]
        exact h₂
      have h₃ := (dinatural_orbitMul g hg p.base u u (u * p.move * u⁻¹) (u • m)).2 h₁
      rwa [mul_inv_cancel] at h₃⟩ : Hom (coend G) M)

/-- A dinatural family on crossed sets factors through the coend maps. -/
theorem coendι_coendDesc (V : CrossedRel G) [HasRightDual V] :
    coendι V ≫ coendDesc g hg = g V := by
  refine hom_ext fun p m => ?_
  obtain ⟨d, v'⟩ := p
  constructor
  · rintro ⟨⟨s, c⟩, ⟨v, h₁, hb, hm⟩, h₂⟩
    obtain rfl : s = V.deg v := hb
    obtain rfl : v' = c • v := hm
    obtain ⟨d', h₃, h₄⟩ := (dinatural_toOrbit g hg V v (c • v) m).2 ⟨c, rfl, h₂⟩
    obtain rfl := (pairing_right d d').1 ⟨v, h₃, h₁⟩
    exact h₄
  · intro h
    obtain ⟨v, h₁⟩ := exists_rel_evaluation (X := V) d
    obtain ⟨b, hb, h₂⟩ := (dinatural_toOrbit g hg V v v' m).1
      ⟨d, rel_coevaluation_of_rel_evaluation h₁, h⟩
    exact ⟨⟨V.deg v, b⟩, ⟨v, h₁, rfl, hb.symm⟩, h₂⟩

omit hg in
/-- The coend map of the free crossed set on a point of degree `s` relates the pair of `1` and
`c` to `(s, c)` only. -/
theorem rel_coendι_orbit (s c : G) (q : CoendPt G) :
    Hom.rel (coendι (orbit s)) ((1, c) : G × G) q ↔ q = ⟨s, c⟩ := by
  constructor
  · rintro ⟨v, h₁, hb, hm⟩
    obtain rfl : (1 : G) = v := h₁
    refine CoendPt.ext ?_ ?_
    · rw [hb]
      change 1 * s * 1⁻¹ = s
      group
    · change c = q.move * 1 at hm
      rw [hm, mul_one]
  · rintro rfl
    exact ⟨1, rfl, by change s = 1 * s * 1⁻¹; group, (mul_one c).symm⟩

/-- A map out of the coend of crossed sets is determined by its composites with the coend
maps. -/
theorem coendDesc_unique (h' : coend G ⟶ M)
    (hh : ∀ (V : CrossedRel G) [HasRightDual V], coendι V ≫ h' = g V) : h' = coendDesc g hg := by
  refine hom_ext fun p m => ?_
  change Hom.rel h' p m ↔ Hom.rel (g (orbit p.base)) ((1, p.move) : G × G) m
  rw [← hh (orbit p.base)]
  constructor
  · intro h
    exact ⟨p, (rel_coendι_orbit p.base p.move p).2 rfl, h⟩
  · rintro ⟨q, h₁, h₂⟩
    rwa [(rel_coendι_orbit p.base p.move q).1 h₁] at h₂

end Universal

/-- The evaluation of a tensor product of exact pairings, with its associators. -/
theorem evaluation_tensor {C : Type*} [Category C] [MonoidalCategory C] {X₁ X₂ Y₁ Y₂ : C}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

/-- The evaluation of a tensor product of crossed sets with duals relates the pairs that the
evaluations of the factors relate. -/
theorem rel_evaluation_tensor (V W : CrossedRel G) [HasRightDual V] [HasRightDual W]
    (e : (Wᘁ : CrossedRel G).α) (d : (Vᘁ : CrossedRel G).α) (v : V.α) (w : W.α) :
    Hom.rel (ε_ (V ⊗ W) ((Wᘁ : CrossedRel G) ⊗ (Vᘁ : CrossedRel G)))
        ((((e, d) : (Wᘁ : CrossedRel G).α × (Vᘁ : CrossedRel G).α), ((v, w) : V.α × W.α)) :
          ((Wᘁ : CrossedRel G).α × (Vᘁ : CrossedRel G).α) × (V.α × W.α)) PUnit.unit ↔
      Hom.rel (ε_ V Vᘁ) ((d, v) : (Vᘁ : CrossedRel G).α × V.α) PUnit.unit ∧
        Hom.rel (ε_ W Wᘁ) ((e, w) : (Wᘁ : CrossedRel G).α × W.α) PUnit.unit := by
  rw [evaluation_tensor]
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, rel_associator_inv,
    rel_leftUnitor_hom, exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, h⟩, _, _, _, ⟨rfl, h₁, rfl⟩, _, _, ⟨rfl, rfl⟩, h₂⟩
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨e, d, v, w, ⟨rfl, rfl⟩, e, PUnit.unit, w, ⟨rfl, h₁, rfl⟩, e, w, ⟨rfl, rfl⟩, h₂⟩

/-- The product of the coend of crossed sets: `(s₁, c₁)` and `(s₂, c₂)` have a product when
`c₂ = c₁ γ`, with `γ = s₁⁻¹ c₁ s₁ c₁⁻¹` the degree of `(s₁, c₁)`, and it is
`(s₁ γ s₂ γ⁻¹, c₁)`. -/
def coendMul : coend G ⊗ coend G ⟶ coend G :=
  (⟨fun p q => p.2.move = p.1.move * p.1.twist ∧ q = p.1.mul p.2,
    fun {p q} ⟨h₁, h₂⟩ => by
      change p.1.twist * p.2.twist = q.twist
      rw [h₂, CoendPt.twist_mul h₁],
    fun g p q ⟨h₁, h₂⟩ => by
      refine ⟨?_, ?_⟩
      · change (g • p.2).move = (g • p.1).move * (g • p.1).twist
        rw [CoendPt.twist_smul, CoendPt.smul_move, CoendPt.smul_move, h₁]
        group
      · change g • q = (g • p.1).mul (g • p.2)
        rw [h₂, CoendPt.smul_mul]⟩ : Hom (coend G ⊗ coend G) (coend G))

/-- The product of the coend relates the pair `(p₁, p₂)` to `q` if and only if `p₂.move = p₁.move *
p₁.twist` and `q = p₁.mul p₂`. -/
theorem rel_coendMul (p₁ p₂ q : CoendPt G) :
    Hom.rel coendMul ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
      p₂.move = p₁.move * p₁.twist ∧ q = p₁.mul p₂ := Iff.rfl

/-- The braid in the product of the coend algebra, for crossed sets: the pair `(x₁, x₂)` acts
on `x₃` by its degree and passes it. -/
theorem rel_coendBraid (a b c d : CrossedRel G) (x₁ : a.α) (x₂ : b.α) (x₃ : c.α) (x₄ : d.α)
    (q : (c.α × a.α) × (b.α × d.α)) :
    Hom.rel ((α_ (a ⊗ b) c d).inv ≫ (β_ (a ⊗ b) c).hom ▷ d ≫ (α_ c (a ⊗ b) d).hom ≫
        c ◁ (α_ a b d).hom ≫ (α_ c a (b ⊗ d)).inv)
      (((x₁, x₂), (x₃, x₄)) : (a.α × b.α) × (c.α × d.α)) q ↔
      ((((a.deg x₁ * b.deg x₂) • x₃, x₁), (x₂, x₄)) : (c.α × a.α) × (b.α × d.α)) = q := by
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_braiding_hom, exists_tensor, exists_eq_left', deg_tensorObj,
    and_assoc, exists_and_left]

/-- The braid in the product of the coend algebra with the inverse braiding, for crossed sets:
the point `x₃` acts on the pair `(x₁, x₂)` by the inverse of its degree and passes it. -/
theorem rel_coendBraid_inv (a b c d : CrossedRel G) (x₁ : a.α) (x₂ : b.α) (x₃ : c.α) (x₄ : d.α)
    (q : (c.α × a.α) × (b.α × d.α)) :
    Hom.rel ((α_ (a ⊗ b) c d).inv ≫ (β_ c (a ⊗ b)).inv ▷ d ≫ (α_ c (a ⊗ b) d).hom ≫
        c ◁ (α_ a b d).hom ≫ (α_ c a (b ⊗ d)).inv)
      (((x₁, x₂), (x₃, x₄)) : (a.α × b.α) × (c.α × d.α)) q ↔
      (((x₃, (c.deg x₃)⁻¹ • x₁), ((c.deg x₃)⁻¹ • x₂, x₄)) : (c.α × a.α) × (b.α × d.α)) = q := by
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_braiding_inv, exists_tensor, exists_eq_left', and_assoc,
    exists_and_left]
  exact Iff.rfl

/-- The braid in which the strand `a` crosses `c` by the braiding and the strand `b` crosses it
by the inverse braiding, for crossed sets: the point `x₁` acts on `x₃` by its degree, and `x₃`
acts on `x₂` by the inverse of its degree. -/
theorem rel_coendBraid_mixed (a b c d : CrossedRel G) (x₁ : a.α) (x₂ : b.α) (x₃ : c.α)
    (x₄ : d.α) (q : (c.α × a.α) × (b.α × d.α)) :
    Hom.rel ((α_ (a ⊗ b) c d).inv ≫ ((α_ a b c).hom ≫ a ◁ (β_ c b).inv ≫ (α_ a c b).inv ≫
        (β_ a c).hom ▷ b ≫ (α_ c a b).hom) ▷ d ≫ (α_ c (a ⊗ b) d).hom ≫
        c ◁ (α_ a b d).hom ≫ (α_ c a (b ⊗ d)).inv)
      (((x₁, x₂), (x₃, x₄)) : (a.α × b.α) × (c.α × d.α)) q ↔
      (((a.deg x₁ • x₃, x₁), ((c.deg x₃)⁻¹ • x₂, x₄)) : (c.α × a.α) × (b.α × d.α)) = q := by
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_braiding_hom, rel_braiding_inv, exists_tensor, exists_eq_left',
    and_assoc, exists_and_left]

/-- The coend map of a tensor product of crossed sets with duals. -/
theorem rel_coendι_tensor (V W : CrossedRel G) [HasRightDual V] [HasRightDual W]
    (e : (Wᘁ : CrossedRel G).α) (d : (Vᘁ : CrossedRel G).α) (v' : V.α) (w' : W.α)
    (q : CoendPt G) :
    Hom.rel (@coendι G _ (V ⊗ W) hasRightDualTensor)
        ((((e, d) : (Wᘁ : CrossedRel G).α × (Vᘁ : CrossedRel G).α), ((v', w') : V.α × W.α)) :
          ((Wᘁ : CrossedRel G).α × (Vᘁ : CrossedRel G).α) × (V.α × W.α)) q ↔
      ∃ (v : V.α) (w : W.α),
        Hom.rel (ε_ V Vᘁ) ((d, v) : (Vᘁ : CrossedRel G).α × V.α) PUnit.unit ∧
          Hom.rel (ε_ W Wᘁ) ((e, w) : (Wᘁ : CrossedRel G).α × W.α) PUnit.unit ∧
            q.base = V.deg v * W.deg w ∧ v' = q.move • v ∧ w' = q.move • w := by
  constructor
  · rintro ⟨⟨v, w⟩, h, hb, hm⟩
    obtain ⟨h₁, h₂⟩ := (rel_evaluation_tensor V W e d v w).1 h
    exact ⟨v, w, h₁, h₂, hb, congrArg _root_.Prod.fst hm, congrArg _root_.Prod.snd hm⟩
  · rintro ⟨v, w, h₁, h₂, hb, hv, hw⟩
    exact ⟨(v, w), (rel_evaluation_tensor V W e d v w).2 ⟨h₁, h₂⟩, hb, _root_.Prod.ext hv hw⟩

/-- The product of the coend of crossed sets on the coend maps. -/
theorem coendι_mul (V W : CrossedRel G) [HasRightDual V] [HasRightDual W] :
    (coendι V ⊗ₘ coendι W) ≫ coendMul =
      ((α_ ((Vᘁ : CrossedRel G) ⊗ V) (Wᘁ : CrossedRel G) W).inv ≫
        (β_ ((Vᘁ : CrossedRel G) ⊗ V) (Wᘁ : CrossedRel G)).hom ▷ W ≫
        (α_ (Wᘁ : CrossedRel G) ((Vᘁ : CrossedRel G) ⊗ V) W).hom ≫
        (Wᘁ : CrossedRel G) ◁ (α_ (Vᘁ : CrossedRel G) V W).hom ≫
        (α_ (Wᘁ : CrossedRel G) (Vᘁ : CrossedRel G) (V ⊗ W)).inv) ≫
        @coendι G _ (V ⊗ W) hasRightDualTensor := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨d, v'⟩, ⟨e, w'⟩⟩ := p
  constructor
  · rintro ⟨⟨p₁, p₂⟩, ⟨⟨v, h₁, hb₁, hm₁⟩, ⟨w, h₂, hb₂, hm₂⟩⟩, hc, rfl⟩
    obtain rfl : v' = p₁.move • v := hm₁
    obtain rfl : w' = p₂.move • w := hm₂
    have hγ : (Vᘁ : CrossedRel G).deg d * V.deg (p₁.move • v) = p₁.twist := by
      rw [deg_of_rel_evaluation h₁, V.deg_smul, ← hb₁, CoendPt.twist]
      group
    refine ⟨_, (rel_coendBraid _ _ _ _ d (p₁.move • v) e (p₂.move • w) _).2 rfl, ?_⟩
    rw [rel_coendι_tensor]
    refine ⟨v, p₁.twist • w, h₁, ?_, ?_, rfl, ?_⟩
    · rw [hγ]
      exact smul_rel _ _ h₂
    · rw [W.deg_smul, ← hb₁, ← hb₂]
      simp only [CoendPt.mul, mul_assoc]
    · change p₂.move • w = p₁.move • p₁.twist • w
      rw [hc, mul_smul]
  · rintro ⟨y, hy, h⟩
    obtain rfl := (rel_coendBraid _ _ _ _ d v' e w' _).1 hy
    rw [rel_coendι_tensor] at h
    obtain ⟨v, w, h₁, h₂, hb, rfl, rfl⟩ := h
    have hγ : (Vᘁ : CrossedRel G).deg d * V.deg (q.move • v) =
        (⟨V.deg v, q.move⟩ : CoendPt G).twist := by
      rw [deg_of_rel_evaluation h₁, V.deg_smul, CoendPt.twist]
      group
    rw [hγ] at h₂
    set γ := (⟨V.deg v, q.move⟩ : CoendPt G).twist with hγ'
    refine ⟨((⟨V.deg v, q.move⟩ : CoendPt G), (⟨W.deg (γ⁻¹ • w), q.move * γ⟩ : CoendPt G)),
      ⟨⟨v, h₁, rfl, rfl⟩, ⟨γ⁻¹ • w, ?_, rfl, ?_⟩⟩, rfl, ?_⟩
    · rw [← smul_rel_iff _ γ]
      rw [smul_tensorObj, smul_inv_smul]
      exact h₂
    · change q.move • w = (q.move * γ) • γ⁻¹ • w
      rw [mul_smul, smul_inv_smul]
    · refine CoendPt.ext ?_ rfl
      change q.base = V.deg v * γ * W.deg (γ⁻¹ • w) * γ⁻¹
      rw [hb, W.deg_smul]
      group

/-- The unit of the coend of crossed sets: the pairs `(1, c)`. -/
def coendOne : 𝟙_ (CrossedRel G) ⟶ coend G :=
  (⟨fun _ q => q.base = 1, fun {_ q} h => by
      change (1 : G) = q.twist
      rw [CoendPt.twist, h]
      group,
    fun g _ q h => by
      change g * q.base * g⁻¹ = 1
      rw [h]
      group⟩ : Hom (𝟙_ (CrossedRel G)) (coend G))

/-- The unit of the coend of crossed sets is the coend map of the unit crossed set, after the
inverse of the left unitor. -/
theorem coendOne_eq :
    coendOne (G := G) = (λ_ (𝟙_ (CrossedRel G))).inv ≫ coendι (𝟙_ (CrossedRel G)) := by
  refine hom_ext fun u q => ?_
  constructor
  · intro h
    exact ⟨(PUnit.unit, PUnit.unit), rfl, PUnit.unit, rfl, h, rfl⟩
  · rintro ⟨_, -, _, -, h, -⟩
    exact h

/-- The unit of the coend of crossed sets is a left unit for its product. -/
theorem coendOne_mul : coendOne (G := G) ▷ coend G ≫ coendMul = (λ_ (coend G)).hom := by
  refine hom_ext fun p q => ?_
  obtain ⟨u, p₂⟩ := p
  constructor
  · rintro ⟨⟨p₁, _⟩, ⟨h₁, rfl⟩, hc, rfl⟩
    change p₂ = p₁.mul p₂
    have h₁' : p₁.base = 1 := h₁
    have ht : p₁.twist = 1 := by
      rw [CoendPt.twist, h₁']
      group
    refine CoendPt.ext ?_ ?_
    · change p₂.base = p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹
      rw [ht, h₁']
      group
    · change p₂.move = p₁.move
      rw [hc, ht, mul_one]
  · intro h
    obtain rfl : p₂ = q := h
    have ht : (⟨1, p₂.move⟩ : CoendPt G).twist = 1 := by
      rw [CoendPt.twist]
      group
    refine ⟨((⟨1, p₂.move⟩ : CoendPt G), p₂), ⟨rfl, rfl⟩, ?_, ?_⟩
    · change p₂.move = p₂.move * (⟨1, p₂.move⟩ : CoendPt G).twist
      rw [ht, mul_one]
    · refine CoendPt.ext ?_ rfl
      change p₂.base = 1 * (⟨1, p₂.move⟩ : CoendPt G).twist * p₂.base *
        ((⟨1, p₂.move⟩ : CoendPt G).twist)⁻¹
      rw [ht]
      group

/-- The unit of the coend of crossed sets is a right unit for its product. -/
theorem coendMul_one : coend G ◁ coendOne (G := G) ≫ coendMul = (ρ_ (coend G)).hom := by
  refine hom_ext fun p q => ?_
  obtain ⟨p₁, u⟩ := p
  constructor
  · rintro ⟨⟨_, p₂⟩, ⟨rfl, h₁⟩, hc, rfl⟩
    change p₁ = p₁.mul p₂
    have h₁' : p₂.base = 1 := h₁
    refine CoendPt.ext ?_ rfl
    change p₁.base = p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹
    rw [h₁']
    group
  · intro h
    obtain rfl : p₁ = q := h
    refine ⟨(p₁, (⟨1, p₁.move * p₁.twist⟩ : CoendPt G)), ⟨rfl, rfl⟩, rfl, ?_⟩
    refine CoendPt.ext ?_ rfl
    change p₁.base = p₁.base * p₁.twist * 1 * p₁.twist⁻¹
    group

/-- The product of the coend of crossed sets is associative. -/
theorem coendMul_assoc :
    coendMul (G := G) ▷ coend G ≫ coendMul =
      (α_ (coend G) (coend G) (coend G)).hom ≫ coend G ◁ coendMul ≫ coendMul := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨p₁, p₂⟩, p₃⟩ := p
  have key : ∀ h₁ : p₂.move = p₁.move * p₁.twist, (p₁.mul p₂).mul p₃ = p₁.mul (p₂.mul p₃) := by
    intro h₁
    refine CoendPt.ext ?_ rfl
    change (p₁.mul p₂).base * (p₁.mul p₂).twist * p₃.base * ((p₁.mul p₂).twist)⁻¹ =
      p₁.base * p₁.twist * (p₂.base * p₂.twist * p₃.base * p₂.twist⁻¹) * p₁.twist⁻¹
    rw [CoendPt.twist_mul h₁]
    change p₁.base * p₁.twist * p₂.base * p₁.twist⁻¹ * (p₁.twist * p₂.twist) * p₃.base *
      (p₁.twist * p₂.twist)⁻¹ = _
    group
  constructor
  · rintro ⟨⟨r, _⟩, ⟨⟨h₁, rfl⟩, rfl⟩, h₂, rfl⟩
    have h₁' : p₂.move = p₁.move * p₁.twist := h₁
    have h₂' : p₃.move = p₁.move * (p₁.mul p₂).twist := h₂
    rw [CoendPt.twist_mul h₁', ← mul_assoc, ← h₁'] at h₂'
    exact ⟨(p₁, (p₂, p₃)), rfl, ⟨(p₁, p₂.mul p₃), ⟨rfl, h₂', rfl⟩, h₁', key h₁'⟩⟩
  · rintro ⟨_, rfl, ⟨_, r⟩, ⟨rfl, h₂, rfl⟩, h₁, rfl⟩
    have h₁' : p₂.move = p₁.move * p₁.twist := h₁
    have h₂' : p₃.move = p₂.move * p₂.twist := h₂
    refine ⟨(p₁.mul p₂, p₃), ⟨⟨h₁', rfl⟩, rfl⟩, ?_, (key h₁').symm⟩
    change p₃.move = p₁.move * (p₁.mul p₂).twist
    rw [CoendPt.twist_mul h₁', ← mul_assoc, ← h₁', h₂']

/-- The coend map of the free crossed set on a point of degree `s` relates the pair of `a` and
`b` to `(a s a⁻¹, b a⁻¹)` only. -/
theorem rel_coendι_orbit' (s a b : G) (q : CoendPt G) :
    Hom.rel (coendι (orbit s)) ((a, b) : G × G) q ↔ q = ⟨a * s * a⁻¹, b * a⁻¹⟩ := by
  constructor
  · rintro ⟨v, h₁, hb, hm⟩
    obtain rfl : a = v := h₁
    refine CoendPt.ext hb ?_
    change b = q.move * a at hm
    change q.move = b * a⁻¹
    rw [hm, mul_inv_cancel_right]
  · rintro rfl
    exact ⟨a, rfl, rfl, (inv_mul_cancel_right b a).symm⟩

/-- The braiding of the coend of crossed sets with itself, on points. -/
theorem rel_braiding_coend (p₁ p₂ : CoendPt G) (q : CoendPt G × CoendPt G) :
    Hom.rel (β_ (coend G) (coend G)).hom ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
      q = (p₁.twist • p₂, p₁) :=
  eq_comm

end CategoryTheory.CrossedRel
