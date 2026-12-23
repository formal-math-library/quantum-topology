/-
Adjunctions, mates, dual pairs and Calabi–Yau objects in the double delooping of `ℤ/4`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Duality in the double delooping of `ℤ/4`

In the bicategory `DeloopFour.Deloop` (one object, one 1-cell, the elements of `ℤ/4` as 2-cells)
every 2-cell of an adjunction, of a dual pair and of a Calabi–Yau object is an element of `ℤ/4`:

* `DeloopFour.adjOf f g n`: the adjunction `f ⊣ g` whose unit has the value `n`; every
  adjunction is of this form (`adj_eq_adjOf`), and its counit has the value `-n`
  (`val_counit`).
* `DeloopFour.val_mateEquiv`: the mate of a 2-cell under two adjunctions has its value plus the
  values of the unit of the second and of the counit of the first.
* `DeloopFour.dualPair p m a b`: the dual pair of the object with cusp isomorphisms of values
  `a` and `b`; the object is fully dualizable (`isFullyDualizableObject`).
* `DeloopFour.calabiYau p m y a b n t`: the Calabi–Yau object of `sym p m y` with these cusp
  isomorphisms, the adjunction of unit `n` and the trivialisation of value `t`; every Calabi–Yau
  object of `sym p m y` is of this form (`eq_calabiYau`).
* `DeloopFour.transport`: the transports of duality data along the identity 1-cell; the
  naturality 2-cell of the Serre automorphisms has the value `n - n'` (`val_serreNaturality`).
* `DeloopFour.isCompatible_iff`: a 1-cell is compatible with the trivialisations of two
  Calabi–Yau objects exactly when the value of the trivialisation plus that of the unit of the
  adjunction agrees for source and target.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- Invertible 2-cells of `Deloop` with the same value are equal. -/
theorem iso_ext {a b : Deloop} {f g : a ⟶ b} {e e' : f ≅ g} (h : val e.hom = val e'.hom) :
    e = e' :=
  Iso.ext h

/-- The inverse of an invertible 2-cell of `Deloop` has the opposite value. -/
theorem val_inv {a b : Deloop} {f g : a ⟶ b} (e : f ≅ g) : val e.inv = -val e.hom :=
  eq_neg_of_add_eq_zero_right (show val e.hom + val e.inv = 0 from e.hom_inv_id)

/-- The adjunction between two 1-cells of `Deloop` whose unit has the value `n`; its counit
has the value `-n`. -/
def adjOf {a b : Deloop} (f : a ⟶ b) (g : b ⟶ a) (n : ZMod 4) : f ⊣ g where
  unit := n
  counit := (show ZMod 4 from -n)
  left_triangle := (by decide +kernel : ∀ n : ZMod 4, n + (0 + -n) = 0 + 0) n
  right_triangle := (by decide +kernel : ∀ n : ZMod 4, n + (0 + -n) = 0 + 0) n

/-- In `Deloop` the counit of an adjunction has the opposite value of its unit. -/
theorem val_counit {a b : Deloop} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    val adj.counit = -val adj.unit := by
  have h : val adj.unit + (0 + val adj.counit) = 0 + 0 := adj.left_triangle
  rw [zero_add, zero_add] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Every adjunction of `Deloop` is the adjunction `adjOf` of the value of its unit. -/
theorem adj_eq_adjOf {a b : Deloop} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    adj = adjOf f g (val adj.unit) := by
  have h := val_counit adj
  cases adj with
  | mk unit counit lt rt =>
    have h' : counit = (adjOf f g (val unit)).counit := h
    subst h'
    rfl

/-- The mate of a 2-cell `α` under two adjunctions of `Deloop` has the value of `α` plus the
values of the unit of the second adjunction and of the counit of the first. -/
theorem val_mateEquiv {c d e f : Deloop} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    val (mateEquiv adj₁ adj₂ α) = val adj₂.unit + val α + val adj₁.counit := by
  have core : ∀ n₁ n₂ x : ZMod 4,
      val (mateEquiv (g := (𝟙 pt : pt ⟶ pt)) (h := 𝟙 pt)
        (adjOf (𝟙 pt : pt ⟶ pt) (𝟙 pt) n₁) (adjOf (𝟙 pt : pt ⟶ pt) (𝟙 pt) n₂) x) =
        n₂ + x + -n₁ := by
    decide +kernel
  rw [adj_eq_adjOf adj₁, adj_eq_adjOf adj₂]
  exact core (val adj₁.unit) (val adj₂.unit) α

/-- The image of an adjunction of `Deloop` under multiplication by `k` has the unit of value
`k` times the value of the unit. -/
theorem val_mapAdjunction_scale_unit (k : ZMod 4) {a b : Deloop} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) : val ((scale k).mapAdjunction adj).unit = k * val adj.unit := by
  have core : ∀ k n : ZMod 4,
      val ((scale k).mapAdjunction (adjOf (𝟙 pt : pt ⟶ pt) (𝟙 pt) n)).unit = k * n := by
    decide +kernel
  rw [adj_eq_adjOf adj]
  exact core k (val adj.unit)

/-- The image of an adjunction of `Deloop` under the identity homomorphism has the unit of the
same value. -/
theorem val_mapAdjunction_id_unit {a b : Deloop} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    val ((Pseudofunctor.id Deloop).mapAdjunction adj).unit = val adj.unit := by
  have core : ∀ n : ZMod 4,
      val ((Pseudofunctor.id Deloop).mapAdjunction (adjOf (𝟙 pt : pt ⟶ pt) (𝟙 pt) n)).unit =
        n := by
    decide +kernel
  rw [adj_eq_adjOf adj]
  exact core (val adj.unit)

/-- The dual pair of the object of `Deloop`, in the monoidal structure `monoidal p m`, whose
cusp isomorphisms have the values `a` and `b`. -/
def dualPair (p m a b : ZMod 4) : (monoidal p m).DualPair where
  left := pt
  right := pt
  ev := 𝟙 pt
  coev := 𝟙 pt
  cuspLeft := isoOf a
  cuspRight := isoOf b

/-- Every 1-cell of `Deloop` has all adjoints. -/
theorem hasAllAdjoints {a b : Deloop} (f : a ⟶ b) : HasAllAdjoints f :=
  ⟨fun _ _ _ => True, fun _ _ g _ =>
    ⟨⟨(𝟙 pt : pt ⟶ pt), trivial, ⟨adjOf _ g 0⟩⟩, ⟨(𝟙 pt : pt ⟶ pt), trivial, ⟨adjOf g _ 0⟩⟩⟩,
    trivial⟩

/-- The object of `Deloop` is fully dualizable in every monoidal structure `monoidal p m`. -/
theorem isFullyDualizableObject (p m : ZMod 4) (a : Deloop) :
    (monoidal p m).IsFullyDualizableObject a :=
  ⟨dualPair p m 0 0, rfl, hasAllAdjoints _, hasAllAdjoints _⟩

/-- The Calabi–Yau object of `sym p m y` on the dual pair with cusp isomorphisms of values `a`
and `b`, with the adjunction of the evaluation whose unit has the value `n` and the
trivialisation of the Serre automorphism of value `t`. -/
def calabiYau (p m y a b n t : ZMod 4) : (sym p m y).CalabiYauObject where
  dual := ⟨dualPair p m a b, (𝟙 pt : pt ⟶ pt), adjOf _ _ n⟩
  fullyDualizable := isFullyDualizableObject p m pt
  triv := isoOf t

/-- Every Calabi–Yau object of `sym p m y` is one of the objects `calabiYau p m y a b n t`. -/
theorem eq_calabiYau {p m y : ZMod 4} (X : (sym p m y).CalabiYauObject) :
    X = calabiYau p m y (val X.dual.pair.cuspLeft.hom) (val X.dual.pair.cuspRight.hom)
      (val X.dual.adj.unit) (val X.triv.hom) := by
  obtain ⟨⟨⟨l, r, ev, coev, ⟨c₁, c₁', h₁, -⟩, ⟨c₂, c₂', h₂, -⟩⟩, evR, ⟨u, cu, lt, -⟩⟩, hfd,
    ⟨t, t', h₃, -⟩⟩ := X
  have e₁ : val c₁' = -val c₁ :=
    eq_neg_of_add_eq_zero_right (show val c₁ + val c₁' = 0 from h₁)
  have e₂ : val c₂' = -val c₂ :=
    eq_neg_of_add_eq_zero_right (show val c₂ + val c₂' = 0 from h₂)
  have e₃ : val t' = -val t := eq_neg_of_add_eq_zero_right (show val t + val t' = 0 from h₃)
  have e₄ : val cu = -val u := by
    have h : val u + (0 + val cu) = 0 + 0 := lt
    rw [zero_add, zero_add] at h
    exact eq_neg_of_add_eq_zero_right h
  have e₁' : c₁' = (show ZMod 4 from -val c₁) := e₁
  have e₂' : c₂' = (show ZMod 4 from -val c₂) := e₂
  have e₃' : t' = (show ZMod 4 from -val t) := e₃
  have e₄' : cu = (show ZMod 4 from -val u) := e₄
  subst e₁' e₂' e₃' e₄'
  rfl

/-- Every 1-cell of `Deloop` is an equivalence. -/
theorem isEquivalence {a b : Deloop} (f : a ⟶ b) : Bicategory.IsEquivalence f :=
  ⟨(𝟙 pt : pt ⟶ pt), ⟨isoOf 0⟩, ⟨isoOf 0⟩⟩

/-- The mate condition of a transport of duality data of `Deloop` along the identity 1-cell:
for adjunctions with units of values `n` and `n'` and a comparison of the evaluations of value
`w`, the comparison of the right adjoints of value `n' - n - w` is the mate. -/
theorem transport_mate (n n' w : ZMod 4) :
    (isoOf (n' - n - w) : (𝟙 pt : (pt : Deloop) ⟶ pt) ≫ 𝟙 pt ≅ 𝟙 pt).hom ≫
        (λ_ (𝟙 pt : (pt : Deloop) ⟶ pt)).inv =
      mateEquiv (adjOf (𝟙 pt : (pt : Deloop) ⟶ pt) (𝟙 pt) n)
        (adjOf (𝟙 pt : (pt : Deloop) ⟶ pt) (𝟙 pt) n')
        ((isoOf w : (𝟙 pt : (pt : Deloop) ⟶ pt) ≅ 𝟙 pt ≫ 𝟙 pt).inv ≫
          (ρ_ (𝟙 pt : (pt : Deloop) ⟶ pt)).inv) :=
  (by decide +kernel : ∀ n n' w : ZMod 4,
    (isoOf (n' - n - w) : (𝟙 pt : (pt : Deloop) ⟶ pt) ≫ 𝟙 pt ≅ 𝟙 pt).hom ≫
        (λ_ (𝟙 pt : (pt : Deloop) ⟶ pt)).inv =
      mateEquiv (adjOf (𝟙 pt : (pt : Deloop) ⟶ pt) (𝟙 pt) n)
        (adjOf (𝟙 pt : (pt : Deloop) ⟶ pt) (𝟙 pt) n')
        ((isoOf w : (𝟙 pt : (pt : Deloop) ⟶ pt) ≅ 𝟙 pt ≫ 𝟙 pt).inv ≫
          (ρ_ (𝟙 pt : (pt : Deloop) ⟶ pt)).inv)) n n' w

/-- The transport of the duality data of `calabiYau p m y a b n t` to those of
`calabiYau p m y a' b' n' t'` along the identity 1-cell whose comparison of the evaluations has
the value `w`; the comparison of the right adjoints has the value `n' - n - w`. -/
def transport (p m y a b n t a' b' n' t' w : ZMod 4) :
    (calabiYau p m y a b n t).dual.TransportAlong (calabiYau p m y a' b' n' t').dual (𝟙 pt) :=
  ⟨𝟙 pt, isoOf w, isoOf (n' - n - w), transport_mate n n' w⟩

/-- Every transport between the duality data of two of the Calabi–Yau objects `calabiYau` is one
of the transports `transport`. -/
theorem eq_transport {p m y a b n t a' b' n' t' : ZMod 4}
    (T : (calabiYau p m y a b n t).dual.TransportAlong (calabiYau p m y a' b' n' t').dual (𝟙 pt)) :
    T = transport p m y a b n t a' b' n' t' (val T.evIso.hom) := by
  obtain ⟨r, e, eR, h⟩ := T
  obtain ⟨w, rfl⟩ : ∃ w, e = isoOf w := ⟨val e.hom, iso_ext rfl⟩
  have h₁ : val eR.hom + 0 = n' + (-w + 0) + -n :=
    (congrArg val h).trans (val_mateEquiv _ _ _)
  obtain rfl : eR = isoOf (n' - n - w) := iso_ext (by
    show val eR.hom = n' - n - w
    rw [add_zero] at h₁
    rw [h₁]
    ring)
  rfl

/-- The naturality 2-cell of the Serre automorphisms for the identity 1-cell of `Deloop` has the
value of the unit of the adjunction of the source minus that of the target, whatever the
structure constants and the transport are. -/
theorem val_serreNaturality {p m y a b n t a' b' n' t' : ZMod 4}
    (T : (calabiYau p m y a b n t).dual.TransportAlong (calabiYau p m y a' b' n' t').dual (𝟙 pt)) :
    val T.serreNaturality.hom = n - n' := by
  have core : ∀ p m y n n' w : ZMod 4,
      val (transport p m y 0 0 n 0 0 0 n' 0 w).serreNaturality.hom = n - n' := by
    decide +kernel
  rw [eq_transport T]
  exact core p m y n n' _

/-- Between two of the Calabi–Yau objects `calabiYau` of `sym p m y`, a 1-cell is compatible
with the trivialisations exactly when `t + n` is the same for both. -/
theorem isCompatible_calabiYau_iff (p m y a b n t a' b' n' t' : ZMod 4)
    (f : (calabiYau p m y a b n t).dual.pair.left ⟶ (calabiYau p m y a' b' n' t').dual.pair.left) :
    (calabiYau p m y a b n t).IsCompatible (calabiYau p m y a' b' n' t') f ↔
      t + n = t' + n' := by
  constructor
  · rintro ⟨hf, h⟩
    rw [← (transport p m y a b n t a' b' n' t' 0).serreNaturality_eq_serreNaturalityIso hf] at h
    set T := transport p m y a b n t a' b' n' t' 0
    have h₁ : val T.serreNaturality.hom = n - n' := val_serreNaturality T
    have h₂ : t' + 0 = val T.serreNaturality.hom + (t + 0) := congrArg val h
    rw [h₁, add_zero, add_zero] at h₂
    rw [h₂]
    ring
  · intro h
    refine ⟨isEquivalence f, ?_⟩
    rw [← (transport p m y a b n t a' b' n' t' 0).serreNaturality_eq_serreNaturalityIso
      (isEquivalence f)]
    have h₁ := val_serreNaturality (transport p m y a b n t a' b' n' t' 0)
    show t' + 0 = val (transport p m y a b n t a' b' n' t' 0).serreNaturality.hom + (t + 0)
    rw [h₁, add_zero, add_zero]
    obtain rfl : t' = t + n - n' := eq_sub_of_add_eq h.symm
    ring

/-- In `sym p m y` a 1-cell is compatible with the trivialisations of two Calabi–Yau objects
exactly when the value of the trivialisation plus the value of the unit of the adjunction of
the evaluation is the same for its source and its target. -/
theorem isCompatible_iff {p m y : ZMod 4} (X Y : (sym p m y).CalabiYauObject)
    (f : X.dual.pair.left ⟶ Y.dual.pair.left) :
    X.IsCompatible Y f ↔
      val X.triv.hom + val X.dual.adj.unit = val Y.triv.hom + val Y.dual.adj.unit := by
  have h := isCompatible_calabiYau_iff p m y (val X.dual.pair.cuspLeft.hom)
    (val X.dual.pair.cuspRight.hom) (val X.dual.adj.unit) (val X.triv.hom)
    (val Y.dual.pair.cuspLeft.hom) (val Y.dual.pair.cuspRight.hom) (val Y.dual.adj.unit)
    (val Y.triv.hom) (𝟙 pt)
  rw [← eq_calabiYau X, ← eq_calabiYau Y] at h
  exact h

end CategoryTheory.Bicategory.DeloopFour
