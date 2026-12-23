/-
The axioms of a defect, for subintervals of any colours and for both orientations.
-/
import Canon.Lemmas.ConformalNet.AxiomsInSource
import Canon.Lemmas.ConformalNet.DefectFunctor
import Canon.Lemmas.Supplements.ConformalNets.NegativeVacuum

/-!
# The axioms of a defect in the form of the source

Locality and strong additivity speak of any two subintervals of a genuinely bicoloured interval, and
the vacuum sector axiom of intervals of both orientations and of every standard form.  Against the
coordinate the two halves of the double change places.

## Main results

* `ConformalNet.BicolouredNet.isDefect_iff`
-/

open VonNeumannAlgebra Supplements

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open ColouredSegment

/-- The colour change is an interior point of a bicoloured subinterval. -/
theorem BiInterval.Emb.zero_mem_interior_range {I J : BiInterval} (f : BiInterval.Emb I J) :
    (0 : ℝ) ∈ interior f.toEmb.range := by
  obtain ⟨ε, hε, h⟩ := f.eq_self_near
  refine mem_interior.2 ⟨Set.Ioo (max (-ε) I.lo) (min ε I.hi), fun x hx => ?_, isOpen_Ioo,
    max_lt (neg_lt_zero.2 hε) I.lo_neg, lt_min hε I.hi_pos⟩
  have h₁ := max_lt_iff.1 hx.1
  have h₂ := lt_min_iff.1 hx.2
  exact ⟨⟨x, h₁.2.le, h₂.2.le⟩, h _ (abs_lt.2 ⟨h₁.1, h₂.1⟩)⟩

/-- White subintervals lie on the white side. -/
theorem BiInterval.WhiteEmb.neg_of_mem_range {K : Interval} {I : BiInterval}
    (g : BiInterval.WhiteEmb K I) {t : ℝ} (ht : t ∈ g.toEmb.range) : t < 0 := by
  obtain ⟨x, rfl⟩ := ht
  exact g.neg x

/-- Black subintervals lie on the black side. -/
theorem BiInterval.BlackEmb.pos_of_mem_range {K : Interval} {I : BiInterval}
    (g : BiInterval.BlackEmb K I) {t : ℝ} (ht : t ∈ g.toEmb.range) : 0 < t := by
  obtain ⟨x, rfl⟩ := ht
  exact g.pos x

namespace BicolouredNet

variable {A B : Net} {D : BicolouredNet A B}

/-- The vacuum sector axiom at a white end, for both orientations. -/
theorem IsDefect.extendsToDouble_white (hD : D.IsDefect) (I : BiInterval) {m : ℝ} (h : I.lo < m)
    (h' : m < 0) {σ τ : Interval.Emb (I.toInterval.initial h) (I.toInterval.initial h).doubleLo}
    (hσ : ∀ x, (σ x : ℝ) = if I.positive then (x : ℝ) else 2 * I.lo - x)
    (hτ : ∀ x, (τ x : ℝ) = if I.positive then 2 * I.lo - x else (x : ℝ)) :
    A.ExtendsToDouble (D.alg I) (D.white (I.initialWhite h h')) σ τ := by
  cases hp : I.positive <;> simp only [hp, if_true, if_false, Bool.false_eq_true] at hσ hτ
  · exact extendsToDouble_of_anti
      (hD.vacuumSectorLo I.reverse h h' (by simp [BiInterval.reverse, hp]))
      (D.map_oriented I.flip) I.not_isPreserving_flip (bijective_map_flip I)
      (.id (I.toInterval.initial h)) (.id (I.toInterval.initial h).doubleLo)
      Interval.Emb.isPreserving_id (Interval.Emb.ext (funext fun x => Subtype.ext (hσ x)))
      (Interval.Emb.ext (funext fun x => Subtype.ext (hτ x)))
      fun x => (D.map_white I.flip (I.initialWhite h h') x).symm.trans
        (D.white_comp (I.reverse.initialWhite h h') (.id (I.toInterval.initial h)) x)
  · have e : τ = (I.toInterval.initial h).reflectLo :=
      Interval.Emb.ext (funext fun x => Subtype.ext (hτ x))
    have e' : σ = .incl (by simp only [Interval.doubleLo, Interval.initial]; linarith) le_rfl :=
      Interval.Emb.ext (funext fun x => Subtype.ext (hσ x))
    rw [e, e']
    exact hD.vacuumSectorLo I h h' hp

/-- The vacuum sector axiom at a black end, for both orientations. -/
theorem IsDefect.extendsToDouble_black (hD : D.IsDefect) (I : BiInterval) {m : ℝ} (h : 0 < m)
    (h' : m < I.hi) {σ τ : Interval.Emb (I.toInterval.final h') (I.toInterval.final h').doubleHi}
    (hσ : ∀ x, (σ x : ℝ) = if I.positive then (x : ℝ) else 2 * I.hi - x)
    (hτ : ∀ x, (τ x : ℝ) = if I.positive then 2 * I.hi - x else (x : ℝ)) :
    B.ExtendsToDouble (D.alg I) (D.black (I.finalBlack h h')) σ τ := by
  cases hp : I.positive <;> simp only [hp, if_true, if_false, Bool.false_eq_true] at hσ hτ
  · exact extendsToDouble_of_anti
      (hD.vacuumSectorHi I.reverse h h' (by simp [BiInterval.reverse, hp]))
      (D.map_oriented I.flip) I.not_isPreserving_flip (bijective_map_flip I)
      (.id (I.toInterval.final h')) (.id (I.toInterval.final h').doubleHi)
      Interval.Emb.isPreserving_id (Interval.Emb.ext (funext fun x => Subtype.ext (hσ x)))
      (Interval.Emb.ext (funext fun x => Subtype.ext (hτ x)))
      fun x => (D.map_black I.flip (I.finalBlack h h') x).symm.trans
        (D.black_comp (I.reverse.finalBlack h h') (.id (I.toInterval.final h')) x)
  · have e : τ = (I.toInterval.final h').reflectHi :=
      Interval.Emb.ext (funext fun x => Subtype.ext (hτ x))
    have e' : σ = .incl le_rfl (by simp only [Interval.doubleHi, Interval.final]; linarith) :=
      Interval.Emb.ext (funext fun x => Subtype.ext (hσ x))
    rw [e, e']
    exact hD.vacuumSectorHi I h h' hp

/-- **The axioms of a defect in the form of the source**, for the functor on all bicoloured
segments: the algebras of two subintervals with disjoint interiors commute; those of two
subintervals that cover generate; and for a genuinely bicoloured interval of either orientation and
every standard form of its algebra, the left and right actions of a white or black subinterval at an
end extend to the algebra of its double. -/
theorem isDefect_iff (D : BicolouredNet A B) : D.IsDefect ↔
    (∀ (X Y : ColouredSegment) (I : BiInterval) (f : X ⟶ both I) (g : Y ⟶ both I),
      Disjoint (interior f.toEmb.range) (interior g.toEmb.range) →
        ∀ x y, Commute ((D.functor.map f).1 x) ((D.functor.map g).1 y)) ∧
    (∀ (X Y : ColouredSegment) (I : BiInterval) (f : X ⟶ both I) (g : Y ⟶ both I),
      f.toEmb.range ∪ g.toEmb.range = I.toInterval.carrier →
        (D.functor.obj (both I)).alg.alg.IsGeneratedBy
          (Set.range (fun x => ((D.functor.map f).1 x).1) ∪
            Set.range fun y => ((D.functor.map g).1 y).1)) ∧
    (∀ (I : BiInterval) (m : ℝ) (h : I.lo < m) (h' : m < 0)
      (σ τ : Interval.Emb (I.toInterval.initial h) (I.toInterval.initial h).doubleLo),
      (∀ x, (σ x : ℝ) = if I.positive then (x : ℝ) else 2 * I.lo - x) →
      (∀ x, (τ x : ℝ) = if I.positive then 2 * I.lo - x else (x : ℝ)) →
      Nonempty (StandardForm (D.alg I).alg) ∧ ∀ S : StandardForm (D.alg I).alg,
        ∃ Φ : (A.alg (I.toInterval.initial h).doubleLo).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space),
          IsNormalMap (fun z => Φ z) ∧
          (∀ x, Φ (A.map σ x) = S.rep (D.white (I.initialWhite h h') x)) ∧
          ∀ x, Φ (A.map τ x) = (S.right (D.white (I.initialWhite h h') x)).unop) ∧
    ∀ (I : BiInterval) (m : ℝ) (h : 0 < m) (h' : m < I.hi)
      (σ τ : Interval.Emb (I.toInterval.final h') (I.toInterval.final h').doubleHi),
      (∀ x, (σ x : ℝ) = if I.positive then (x : ℝ) else 2 * I.hi - x) →
      (∀ x, (τ x : ℝ) = if I.positive then 2 * I.hi - x else (x : ℝ)) →
      Nonempty (StandardForm (D.alg I).alg) ∧ ∀ S : StandardForm (D.alg I).alg,
        ∃ Φ : (B.alg (I.toInterval.final h').doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space),
          IsNormalMap (fun z => Φ z) ∧
          (∀ x, Φ (B.map σ x) = S.rep (D.black (I.finalBlack h h') x)) ∧
          ∀ x, Φ (B.map τ x) = (S.right (D.black (I.finalBlack h h') x)).unop := by
  refine ⟨fun hD => ⟨fun X Y I f g hd x y => ?_, fun X Y I f g hc => ?_,
    fun I m h h' σ τ hσ hτ => Net.extendsToDouble_iff.1 (hD.extendsToDouble_white I h h' hσ hτ),
    fun I m h h' σ τ hσ hτ => Net.extendsToDouble_iff.1 (hD.extendsToDouble_black I h h' hσ hτ)⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ?_⟩
  · match X, Y, f, g, x, y with
    | .white _, .white _, f, g, x, y =>
      exact hD.locality_white_white (whiteEquiv f) (whiteEquiv g) hd x y
    | .black _, .black _, f, g, x, y =>
      exact hD.locality_black_black (blackEquiv f) (blackEquiv g) hd x y
    | .white _, .black _, f, g, x, y =>
      exact hD.locality_white_black (whiteEquiv f) (blackEquiv g) x y
    | .black _, .white _, f, g, x, y =>
      exact (hD.locality_white_black (whiteEquiv g) (blackEquiv f) y x).symm
    | .both _, .white _, f, g, x, y =>
      exact hD.locality_white (bothEquiv f) (whiteEquiv g) hd x y
    | .white _, .both _, f, g, x, y =>
      exact (hD.locality_white (bothEquiv g) (whiteEquiv f) hd.symm y x).symm
    | .both _, .black _, f, g, x, y =>
      exact hD.locality_black (bothEquiv f) (blackEquiv g) hd x y
    | .black _, .both _, f, g, x, y =>
      exact (hD.locality_black (bothEquiv g) (blackEquiv f) hd.symm y x).symm
    | .both _, .both _, f, g, x, y =>
      exact (Set.disjoint_left.1 hd (bothEquiv f).zero_mem_interior_range
        (bothEquiv g).zero_mem_interior_range).elim
  · have key {t : ℝ} (ht : t ∈ I.toInterval.carrier) (h : t ∉ f.toEmb.range)
        (h' : t ∉ g.toEmb.range) : False := (hc.superset ht).elim h h'
    match X, Y, f, g with
    | .both _, .both _, f, g => exact hD.additivity (bothEquiv f) (bothEquiv g) hc
    | .both _, .white _, f, g => exact hD.additivity_white (bothEquiv f) (whiteEquiv g) hc
    | .both _, .black _, f, g => exact hD.additivity_black (bothEquiv f) (blackEquiv g) hc
    | .white _, .both _, f, g =>
      rw [Set.union_comm] at hc ⊢
      exact hD.additivity_white (bothEquiv g) (whiteEquiv f) hc
    | .black _, .both _, f, g =>
      rw [Set.union_comm] at hc ⊢
      exact hD.additivity_black (bothEquiv g) (blackEquiv f) hc
    | .white _, .white _, f, g =>
      exact (key I.toInterval.hi_mem (fun h => ((whiteEquiv f).neg_of_mem_range h).not_gt I.hi_pos)
        fun h => ((whiteEquiv g).neg_of_mem_range h).not_gt I.hi_pos).elim
    | .black _, .black _, f, g =>
      exact (key I.toInterval.lo_mem (fun h => ((blackEquiv f).pos_of_mem_range h).not_gt I.lo_neg)
        fun h => ((blackEquiv g).pos_of_mem_range h).not_gt I.lo_neg).elim
    | .white _, .black _, f, g =>
      exact (key (BiInterval.Emb.zero_mem_carrier I)
        (fun h => lt_irrefl _ ((whiteEquiv f).neg_of_mem_range h))
        fun h => lt_irrefl _ ((blackEquiv g).pos_of_mem_range h)).elim
    | .black _, .white _, f, g =>
      exact (key (BiInterval.Emb.zero_mem_carrier I)
        (fun h => lt_irrefl _ ((blackEquiv f).pos_of_mem_range h))
        fun h => lt_irrefl _ ((whiteEquiv g).neg_of_mem_range h)).elim
  · exact
      { locality_white f g hd x y := h₁ _ _ _ (bothEquiv.symm f) (whiteEquiv.symm g) hd x y
        locality_black f g hd x y := h₁ _ _ _ (bothEquiv.symm f) (blackEquiv.symm g) hd x y
        locality_white_white f g hd x y :=
          h₁ _ _ _ (whiteEquiv.symm f) (whiteEquiv.symm g) hd x y
        locality_black_black f g hd x y :=
          h₁ _ _ _ (blackEquiv.symm f) (blackEquiv.symm g) hd x y
        locality_white_black f g x y := h₁ _ _ _ (whiteEquiv.symm f) (blackEquiv.symm g)
          (Set.disjoint_left.2 fun _ h h' => lt_asymm (f.neg_of_mem_range (interior_subset h))
            (g.pos_of_mem_range (interior_subset h'))) x y
        additivity f g h := h₂ _ _ _ (bothEquiv.symm f) (bothEquiv.symm g) h
        additivity_white f g h := h₂ _ _ _ (bothEquiv.symm f) (whiteEquiv.symm g) h
        additivity_black f g h := h₂ _ _ _ (bothEquiv.symm f) (blackEquiv.symm g) h
        vacuumSectorLo I m h h' hp := Net.extendsToDouble_iff.2 (h₃ I m h h' _ _
          (fun x => (if_pos hp).symm) fun x => (if_pos hp).symm)
        vacuumSectorHi I m h h' hp := Net.extendsToDouble_iff.2 (h₄ I m h h' _ _
          (fun x => (if_pos hp).symm) fun x => (if_pos hp).symm) }

end BicolouredNet

end ConformalNet
