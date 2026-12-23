/-
Tests for the category of dotted cobordisms modulo the local relations.
-/
import Canon.BarNatan.Cob3Dot
import Canon.BarNatan.DottedCobordism.Sanity
import Canon.Lemmas.BarNatan.DottedDisks
import Canon.Lemmas.BarNatan.DottedEval
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.BarNatan.DottedHandle

/-!
# Tests for `Cob³•/l`

The objects are the smoothings and the morphisms are the formal combinations of dotted
cobordisms, composed bilinearly.  The four local relations hold, and with them the values of
the closed surfaces, the trade of a handle for two dots and the relations `S`, `T` and `4Tu`
between the cobordisms without dots.  The relations do not collapse the category: no multiple
of an identity dies, the disk and the singly-dotted disk bounded by a loop are a basis of the
morphisms from the empty smoothing to the loop, which Khovanov's topological field theory sends
to `v₊` and `v₋`, and the morphisms from the empty smoothing to itself are the multiples of the
identity.  In general the morphisms are spanned by the families of disks with at most one dot.
-/

namespace BarNatan

namespace Cob3DotSanity

open CategoryTheory CobordismSanity DottedCobordismSanity

variable {k : ℕ} (R : Type) [CommRing R]

/-- A tube from the loop of the bottom to the first further loop of the bottom, and a tube from
the second further loop of the bottom to the loop of the top. -/
def uTurn : DottedCobordism ((loops 1).addLoops 2) (loops 1) where
  rel := Setoid.ker fun x : Port ((loops 1).addLoops 2) (loops 1) =>
    Sum.elim (fun i => i.elim0)
      (Sum.elim (Sum.elim (fun _ => (0 : ℕ)) fun j : Fin 2 => j.val) fun _ => 1) x
  decRel := fun _ _ => inferInstanceAs (Decidable (_ = _))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => 0
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The dotted cobordism without closed component whose components are the fibres of the label
`f`, each of genus `0`, the component with label `c` carrying `d c` dots. -/
def ofDotLabels {O O' : Smoothing k} (f : Port O O' → ℕ) (d : ℕ → ℕ)
    (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i))) : DottedCobordism O O' where
  rel := Setoid.ker f
  decRel := fun x y => inferInstanceAs (Decidable (f x = f y))
  rel_pair := h
  rel_pair' := h'
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun x => d (f x)
  dots_congr := fun _ _ h => congrArg d h
  closed := 0

/-- Two curtains over the two arcs of the smoothing `sideways`, the first with `a` dots and the
second with `b` dots. -/
def dotCurtains (a b : ℕ) : DottedCobordism sideways sideways :=
  ofDotLabels (fun x => Sum.elim (fun i : Fin 4 => i.val / 2) (fun _ => 0) x)
    (fun c => if c = 0 then a else b) (by decide) (by decide)

/-- Two curtains over the two arcs of the smoothing `sideways`, each with a disk removed: the
first is bounded below by the first further loop, the second by the second. -/
def holedDotCurtains : DottedCobordism (sideways.addLoops 2) sideways :=
  ofDotLabels (fun x => Sum.elim (fun i : Fin 4 => i.val / 2)
    (Sum.elim (Sum.elim (fun _ => 0) fun j : Fin 2 => j.val) fun _ => 0) x) (fun _ => 0)
    (by decide) (by decide)

/-! ### Objects and morphisms -/

/-- The objects are the smoothings. -/
theorem of_bijective : Function.Bijective (Cob3Dotl.of R : Smoothing k → Cob3Dotl R k) :=
  ⟨fun _ _ h => congrArg (Cob3Dotl.smoothing R) h, fun X => ⟨Cob3Dotl.smoothing R X, rfl⟩⟩

/-- The identity of a smoothing is the class of its product cobordism without dots. -/
theorem homMk_id_eq (O : Smoothing k) :
    Cob3Dotl.homMk R (DottedCobordism.id O) = 𝟙 (Cob3Dotl.of R O) :=
  Cob3Dotl.homMk_id R O

/-- The composite of the classes of two dotted cobordisms is the class of the second placed atop
the first. -/
theorem homMk_comp_eq {O O' O'' : Smoothing k} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') :
    Cob3Dotl.homMk R C ≫ Cob3Dotl.homMk R C' = Cob3Dotl.homMk R (C.comp C') :=
  Cob3Dotl.homMk_comp R C C'

/-- Composition is bilinear. -/
theorem smul_add_comp {O O' O'' : Smoothing k} (a b : R) (C D : DottedCobordism O O')
    (C' : DottedCobordism O' O'') :
    (a • Cob3Dotl.homMk R C + b • Cob3Dotl.homMk R D) ≫ Cob3Dotl.homMk R C' =
      a • Cob3Dotl.homMk R (C.comp C') + b • Cob3Dotl.homMk R (D.comp C') := by
  rw [Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Cob3Dotl.homMk_comp,
    Cob3Dotl.homMk_comp]

/-- Every morphism is a formal combination of dotted cobordisms with coefficients in `R`. -/
theorem exists_eq_sum {O O' : Smoothing k} (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    ∃ c : DottedCobordism O O' →₀ R, f = c.sum fun C r => r • Cob3Dotl.homMk R C :=
  Cob3Dotl.exists_eq_sum_homMk R f

/-- With integer coefficients the morphisms are the formal sums of dotted cobordisms and of
their negatives. -/
theorem closure_range_homMk {O O' : Smoothing k} :
    AddSubgroup.closure (Set.range (Cob3Dotl.homMk ℤ (O := O) (O' := O'))) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  refine Cob3Dotl.hom_induction ℤ
    (P := fun f => f ∈ AddSubgroup.closure (Set.range (Cob3Dotl.homMk ℤ (O := O) (O' := O'))))
    (zero_mem _) (fun C => AddSubgroup.subset_closure ⟨C, rfl⟩) (fun f g hf hg => add_mem hf hg)
    (fun r f hf => ?_) f
  have e := @Int.cast_smul_eq_zsmul ℤ _ _ _
    (@Linear.homModule ℤ _ (Cob3Dotl ℤ k) _ _ (Cob3Dotl.instLinear ℤ) _ _) r f
  rw [Int.cast_id] at e
  rw [e]
  exact AddSubgroup.zsmul_mem _ hf r

/-- Different dotted cobordisms can have the same class: a sphere with one dot beside the
empty cobordism, and the empty cobordism. -/
theorem homMk_not_injective :
    ¬ Function.Injective (Cob3Dotl.homMk R (O := loops 0) (O' := loops 0)) := fun h =>
  absurd (h (Cob3Dotl.homMk_addClosed_zero_one R (DottedCobordism.id (loops 0)))) (by decide)

/-! ### The four local relations -/

/-- A dotted cobordism with a closed sphere without dots is zero. -/
theorem homMk_eq_zero_of_sphere {O O' : Smoothing k} (C : DottedCobordism O O')
    (h : (0, 0) ∈ C.closed) : Cob3Dotl.homMk R C = 0 :=
  Cob3Dotl.homMk_eq_zero_of_sphere R C h

/-- A closed sphere with exactly one dot may be removed. -/
theorem homMk_addClosed_zero_one {O O' : Smoothing k} (C : DottedCobordism O O') :
    Cob3Dotl.homMk R (C.addClosed 0 1) = Cob3Dotl.homMk R C :=
  Cob3Dotl.homMk_addClosed_zero_one R C

/-- A dotted cobordism with two dots on a component with boundary is zero, and so is one with
two dots on a closed component. -/
theorem homMk_eq_zero_of_two_dots {O O' : Smoothing k} (C : DottedCobordism O O') :
    (∀ p, C.dots p = 2 → Cob3Dotl.homMk R C = 0) ∧
      ∀ g, (g, 2) ∈ C.closed → Cob3Dotl.homMk R C = 0 :=
  ⟨fun p h => Cob3Dotl.homMk_eq_zero_of_two_le_dots R C p h.ge,
    fun g h => Cob3Dotl.homMk_eq_zero_of_two_le_closed R C (g, 2) h le_rfl⟩

/-- Neck cutting: a dotted cobordism with a tube between two loops is the sum of the two dotted
cobordisms in which the tube is replaced by two disks, one of them with a dot. -/
theorem neck_cutting {O O' : Smoothing k} (D : DottedCobordism (O.addLoops 2) O') :
    Cob3Dotl.homMk R ((DottedCobordism.neck O).comp D) =
      Cob3Dotl.homMk R ((DottedCobordism.caps O ![1, 0]).comp D) +
        Cob3Dotl.homMk R ((DottedCobordism.caps O ![0, 1]).comp D) :=
  Cob3Dotl.homMk_neck_comp R D

/-- Neck cutting on the identity of a loop: the tube over a loop is the sum of the two ways of
placing a disk atop a disk, with a dot on the lower or on the upper one. -/
theorem id_loop_eq : 𝟙 (Cob3Dotl.of R (loops 1)) =
    Cob3Dotl.homMk R dotCap ≫ Cob3Dotl.homMk R plainCup +
      Cob3Dotl.homMk R plainCap ≫ Cob3Dotl.homMk R dotCup := by
  have h := Cob3Dotl.homMk_neck_comp R uTurn
  have h0 : (DottedCobordism.neck (loops 1)).comp uTurn = DottedCobordism.id (loops 1) := by
    decide
  have h1 : (DottedCobordism.caps (loops 1) ![1, 0]).comp uTurn = dotCap.comp plainCup := by
    decide
  have h2 : (DottedCobordism.caps (loops 1) ![0, 1]).comp uTurn = plainCap.comp dotCup := by
    decide
  rw [h0, h1, h2, Cob3Dotl.homMk_id, ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp] at h
  exact h

/-- The tube from the empty smoothing to two loops is the sum of the two pairs of disks of which
one carries a dot. -/
theorem neck_eq : Cob3Dotl.homMk R (DottedCobordism.neck (loops 0)) =
    Cob3Dotl.homMk R (DottedCobordism.caps (loops 0) ![1, 0]) +
      Cob3Dotl.homMk R (DottedCobordism.caps (loops 0) ![0, 1]) := by
  have h := Cob3Dotl.homMk_neck_comp R (DottedCobordism.id ((loops 0).addLoops 2))
  rwa [DottedCobordism.comp_id, DottedCobordism.comp_id, DottedCobordism.comp_id] at h

/-! ### Values -/

/-- A closed surface of genus `g` with `d` dots beside a dotted cobordism is a factor: `1` for
the sphere with one dot, `2` for the torus without dots, and `0` for all the others. -/
theorem homMk_addClosed {O O' : Smoothing k} (C : DottedCobordism O O') (g d : ℕ) :
    Cob3Dotl.homMk R (C.addClosed g d) =
      (if g + d = 1 then (2 : R) ^ g else 0) • Cob3Dotl.homMk R C :=
  Cob3Dotl.homMk_addClosed R C g d

/-- The closed torus is twice the identity of the empty smoothing, and the closed surface of
genus two, the torus with a dot and the sphere with three dots are zero. -/
theorem closedSurface_eq :
    Cob3Dotl.homMk R (closedSurface 1 0) = (2 : R) • 𝟙 (Cob3Dotl.of R (loops 0)) ∧
      Cob3Dotl.homMk R (closedSurface 2 0) = 0 ∧ Cob3Dotl.homMk R (closedSurface 1 1) = 0 ∧
      Cob3Dotl.homMk R (closedSurface 0 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Cob3Dotl.homMk_addClosed R _ 1 0).trans
      (by rw [if_pos rfl, pow_one, Cob3Dotl.homMk_id])
  · exact (Cob3Dotl.homMk_addClosed R _ 2 0).trans (by rw [if_neg (by decide), zero_smul])
  · exact (Cob3Dotl.homMk_addClosed R _ 1 1).trans (by rw [if_neg (by decide), zero_smul])
  · exact (Cob3Dotl.homMk_addClosed R _ 0 3).trans (by rw [if_neg (by decide), zero_smul])

/-- A handle is twice a dot: the surface of genus one bounded by a loop is twice the
singly-dotted disk. -/
theorem handle_eq_two_smul_dot :
    Cob3Dotl.homMk R (wholeDot (loops 0) (loops 1) 1 0) = (2 : R) • Cob3Dotl.homMk R dotCup := by
  have h := Cob3Dotl.homMk_addHandle R plainCup (top 0)
  have h1 : plainCup.addHandle (top 0) = wholeDot (loops 0) (loops 1) 1 0 := by decide
  have h2 : plainCup.addDots (top 0) 1 = dotCup := by decide
  rwa [h1, h2] at h

/-- A disk atop a disk: with one dot in all it is the identity of the empty smoothing, without
dots or with two dots it is zero. -/
theorem cup_comp_cap :
    Cob3Dotl.homMk R dotCup ≫ Cob3Dotl.homMk R plainCap = 𝟙 (Cob3Dotl.of R (loops 0)) ∧
      Cob3Dotl.homMk R plainCup ≫ Cob3Dotl.homMk R dotCap = 𝟙 (Cob3Dotl.of R (loops 0)) ∧
      Cob3Dotl.homMk R plainCup ≫ Cob3Dotl.homMk R plainCap = 0 ∧
      Cob3Dotl.homMk R dotCup ≫ Cob3Dotl.homMk R dotCap = 0 := by
  have h1 : dotCup.comp plainCap = (DottedCobordism.id (loops 0)).addClosed 0 1 := by decide
  have h2 : plainCup.comp dotCap = (DottedCobordism.id (loops 0)).addClosed 0 1 := by decide
  have h3 : ((0, 0) : ℕ × ℕ) ∈ (plainCup.comp plainCap).closed := by decide
  have h4 : ((0, 2) : ℕ × ℕ) ∈ (dotCup.comp dotCap).closed := by decide
  rw [Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp, h1, h2,
    Cob3Dotl.homMk_addClosed_zero_one, Cob3Dotl.homMk_id]
  exact ⟨rfl, rfl, Cob3Dotl.homMk_eq_zero_of_sphere R _ h3,
    Cob3Dotl.homMk_eq_zero_of_two_le_closed R _ _ h4 le_rfl⟩

/-- The tube over a loop with one dot squares to zero. -/
theorem dotTube_comp_dotTube : Cob3Dotl.homMk R dotTube ≫ Cob3Dotl.homMk R dotTube = 0 := by
  rw [Cob3Dotl.homMk_comp]
  exact Cob3Dotl.homMk_eq_zero_of_two_le_dots R _ (top 0) (by decide)

/-- The curtains without dots are the identity of the smoothing `sideways`. -/
theorem dotCurtains_eq_id : dotCurtains 0 0 = DottedCobordism.id sideways := by decide

/-- Two saddles, the second read backwards: the two curtains joined by a tube, which is the sum
of the two curtains with a dot on the first and of the two curtains with a dot on the second. -/
theorem saddle_comp_saddle :
    Cob3Dotl.homMk R (wholeDot sideways upright 0 0) ≫
        Cob3Dotl.homMk R (wholeDot upright sideways 0 0) =
      Cob3Dotl.homMk R (dotCurtains 1 0) + Cob3Dotl.homMk R (dotCurtains 0 1) := by
  have h := Cob3Dotl.homMk_neck_comp R holedDotCurtains
  have h0 : (DottedCobordism.neck sideways).comp holedDotCurtains =
      (wholeDot sideways upright 0 0).comp (wholeDot upright sideways 0 0) := by decide
  have h1 : (DottedCobordism.caps sideways ![1, 0]).comp holedDotCurtains = dotCurtains 1 0 := by
    decide
  have h2 : (DottedCobordism.caps sideways ![0, 1]).comp holedDotCurtains = dotCurtains 0 1 := by
    decide
  rw [h0, h1, h2, ← Cob3Dotl.homMk_comp] at h
  exact h

/-! ### Cobordisms without dots -/

/-- The relation `S`: a cobordism with a closed sphere is zero. -/
theorem homMk_ofCobordism_eq_zero_of_sphere {O O' : Smoothing k} (C : Cobordism O O')
    (h : 0 ∈ C.closed) : Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) = 0 :=
  Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere R C h

/-- The relation `T`: a closed torus may be traded for a factor of two. -/
theorem homMk_ofCobordism_addClosed_one {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism (C.addClosed 1)) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) +
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) :=
  Cob3Dotl.homMk_ofCobordism_addClosed_one R C

/-- The relation `4Tu` between the four ways of joining two of four disks by a tube. -/
theorem fourTu {O O' : Smoothing k} (D : Cobordism (O.addLoops 4) O') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 0 1).comp D)) +
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 2 3).comp D)) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 0 2).comp D)) +
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 1 3).comp D)) := by
  have h := Cob3Dotl.homMk_ofCobordism_fourTu R D
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul] at h
  rw [← sub_eq_zero, ← h]
  abel

/-! ### The relations do not collapse the category -/

/-- An integer multiple of the identity of a smoothing without boundary points is zero only when
the integer is zero in `R`. -/
theorem zsmul_id_eq_zero_iff (O : Smoothing 0) (n : ℤ) :
    n • 𝟙 (Cob3Dotl.of R O) = 0 ↔ (n : R) = 0 :=
  Cob3Dotl.zsmul_id_eq_zero_iff R O n

/-- Over a ring that is not zero, the identity of a smoothing without boundary points is not
zero. -/
theorem id_ne_zero [Nontrivial R] (O : Smoothing 0) : 𝟙 (Cob3Dotl.of R O) ≠ 0 :=
  Cob3Dotl.id_ne_zero R O

/-- The disk and the singly-dotted disk bounded by a loop are linearly independent. -/
theorem cup_linearIndependent (a b : R)
    (h : a • Cob3Dotl.homMk R plainCup + b • Cob3Dotl.homMk R dotCup = 0) : a = 0 ∧ b = 0 := by
  have : IsEmpty (loops 0).Loop := inferInstanceAs (IsEmpty (Fin 0))
  have e0 : dottedEval R (loops 0) (loops 1) (Cob3Dotl.homMk R plainCup) =
      Pi.single (∅ : Finset (Fin 1)) 1 :=
    dottedEval_homMk_of_disks plainCup (by decide) (by decide) (by decide) ∅ (by decide)
  have e1 : dottedEval R (loops 0) (loops 1) (Cob3Dotl.homMk R dotCup) =
      Pi.single ({0} : Finset (Fin 1)) 1 :=
    @dottedEval_homMk_of_disks R _ (loops 0) (loops 1) _ dotCup (by decide) (by decide)
      (by decide) ({0} : Finset (Fin 1))
      (fun (l : Fin 1) => inferInstanceAs (Decidable (l ∈ ({0} : Finset (Fin 1))))) (by decide)
  have h' : a • Pi.single (∅ : Finset (Fin 1)) (1 : R) +
      b • Pi.single ({0} : Finset (Fin 1)) (1 : R) = 0 := by
    have h' := congrArg (dottedEval R (loops 0) (loops 1)) h
    rwa [map_add, map_smul, map_smul, e0, e1, map_zero] at h'
  have ha := congrFun h' ∅
  have hb := congrFun h' {0}
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne (by decide), smul_zero, add_zero, Pi.zero_apply] at ha
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide), smul_zero, zero_add, smul_eq_mul, mul_one,
    Pi.zero_apply] at hb
  exact ⟨ha, hb⟩

/-- The disk and the singly-dotted disk bounded by a loop span the morphisms from the empty
smoothing to the loop. -/
theorem span_cup :
    Submodule.span R {Cob3Dotl.homMk R plainCup, Cob3Dotl.homMk R dotCup} = ⊤ := by
  have : IsEmpty (loops 0).Loop := inferInstanceAs (IsEmpty (Fin 0))
  have h := Cob3Dotl.span_dotDisks R (O₀ := loops 0) (O' := loops 1)
  have h0 : DottedCobordism.dotDisks (loops 0) (loops 1) (∅ : Finset (Fin 1)) = plainCup := by
    decide
  have h1 : DottedCobordism.dotDisks (loops 0) (loops 1) ({0} : Finset (Fin 1)) = dotCup := by
    decide
  have hT : ∀ T : Finset (Fin 1), T = ∅ ∨ T = {0} := by decide
  rw [eq_top_iff, ← h]
  refine Submodule.span_mono ?_
  rintro _ ⟨T, rfl⟩
  rcases hT T with rfl | rfl
  · exact Or.inl (congrArg (Cob3Dotl.homMk R) h0)
  · exact Or.inr (congrArg (Cob3Dotl.homMk R) h1)

/-- Every morphism from the empty smoothing to itself is a multiple of the identity. -/
theorem exists_eq_smul_id (f : Cob3Dotl.of R (loops 0) ⟶ Cob3Dotl.of R (loops 0)) :
    ∃ r : R, f = r • 𝟙 (Cob3Dotl.of R (loops 0)) := by
  have : IsEmpty (loops 0).Loop := inferInstanceAs (IsEmpty (Fin 0))
  have h := Cob3Dotl.span_dotDisks R (O₀ := loops 0) (O' := loops 0)
  have h0 : DottedCobordism.dotDisks (loops 0) (loops 0) (∅ : Finset (Fin 0)) =
      DottedCobordism.id (loops 0) := by
    decide
  have hf : f ∈ Submodule.span R {𝟙 (Cob3Dotl.of R (loops 0))} := by
    have hf : f ∈ Submodule.span R (Set.range fun T : Finset (Fin 0) =>
        Cob3Dotl.homMk R (DottedCobordism.dotDisks (loops 0) (loops 0) T)) := h ▸ Submodule.mem_top
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨T, rfl⟩
    rw [Finset.eq_empty_of_isEmpty T]
    exact (congrArg (Cob3Dotl.homMk R) h0).trans (Cob3Dotl.homMk_id R (loops 0))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf
  exact ⟨r, hr.symm⟩

/-- Over a ring that is not zero, the disk and the singly-dotted disk bounded by a loop are
different morphisms. -/
theorem plainCup_ne_dotCup [Nontrivial R] :
    Cob3Dotl.homMk R plainCup ≠ Cob3Dotl.homMk R dotCup := fun h =>
  one_ne_zero (cup_linearIndependent R 1 (-1) (by rw [h, one_smul, neg_smul, one_smul,
    add_neg_cancel])).1

/-- Over a ring that is not zero, the tube over a loop with one dot is not zero. -/
theorem dotTube_ne_zero [Nontrivial R] : Cob3Dotl.homMk R dotTube ≠ 0 := fun h => by
  have h1 : plainCup.comp dotTube = dotCup := by decide
  have h2 : Cob3Dotl.homMk R dotCup = 0 := by
    rw [← h1, ← Cob3Dotl.homMk_comp, h, Limits.comp_zero]
  exact one_ne_zero (cup_linearIndependent R 0 1 (by rw [h2, zero_smul, smul_zero,
    add_zero])).2

/-- With integer coefficients the closed torus is not zero. -/
theorem torus_ne_zero : Cob3Dotl.homMk ℤ (closedSurface 1 0) ≠ 0 := fun h => by
  have h2 := (closedSurface_eq ℤ).1
  rw [h] at h2
  have e := @Int.cast_smul_eq_zsmul ℤ _ _ _
    (@Linear.homModule ℤ _ (Cob3Dotl ℤ 0) _ _ (Cob3Dotl.instLinear ℤ) _ _) 2
    (𝟙 (Cob3Dotl.of ℤ (loops 0)))
  rw [Int.cast_id] at e
  exact absurd ((Cob3Dotl.zsmul_id_eq_zero_iff ℤ (loops 0) 2).1 (e.symm.trans h2.symm))
    (by decide)

/-- Every morphism is a combination of dotted cobordisms all of whose components are disks with
at most one dot: tubes and handles can be removed. -/
theorem span_isDisks (O O' : Smoothing k) :
    Submodule.span R {x : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' |
      ∃ C : DottedCobordism O O', C.IsDisks ∧ x = Cob3Dotl.homMk R C} = ⊤ :=
  Cob3Dotl.span_isDisks R O O'

/-- Khovanov's topological field theory on dotted cobordisms sends the disk bounded by a loop
to `v₊` and the singly-dotted disk to `v₋`: applied to the generator of the module of the empty
smoothing, they give the basis vector of the state in which the loop does not carry `v₋` and
the basis vector of the state in which it does. -/
theorem dottedFunctor_cup :
    ((dottedFunctor R).map (Cob3Dotl.homMk R plainCup)).hom (Pi.single ∅ 1) =
        Pi.single (∅ : Finset (Fin 1)) 1 ∧
      ((dottedFunctor R).map (Cob3Dotl.homMk R dotCup)).hom (Pi.single ∅ 1) =
        Pi.single ({0} : Finset (Fin 1)) 1 := by
  have : IsEmpty (loops 0).Loop := inferInstanceAs (IsEmpty (Fin 0))
  exact ⟨dottedEval_homMk_of_disks plainCup (by decide) (by decide) (by decide) ∅ (by decide),
    @dottedEval_homMk_of_disks R _ (loops 0) (loops 1) _ dotCup (by decide) (by decide)
      (by decide) ({0} : Finset (Fin 1))
      (fun (l : Fin 1) => inferInstanceAs (Decidable (l ∈ ({0} : Finset (Fin 1))))) (by decide)⟩

/-! ### The universal property -/

/-- The local relations are the only relations: an additive functor on the formal combinations
of dotted cobordisms that vanishes on the combinations which the four local relations set to
zero factors through the quotient. -/
theorem exists_quotient_comp_eq {D : Type*} [Category D] [Preadditive D]
    (F : Free R (Cob3Dot k) ⥤ D) [F.Additive]
    (hF : ∀ (O O' : Smoothing k) (x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'),
      x ∈ dottedGen R O O' → F.map x = 0) :
    ∃ G : Cob3Dotl R k ⥤ D, Cob3Dotl.quotient R k ⋙ G = F := by
  refine ⟨CategoryTheory.Quotient.lift (dottedRel R k) F fun X Y f g h => ?_,
    CategoryTheory.Quotient.lift_spec _ _ _⟩
  rw [← sub_eq_zero, ← F.map_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => F.map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨O, O', a, x, b, hx, rfl⟩
    rw [F.map_comp, F.map_comp, hF O O' x hx, Limits.zero_comp, Limits.comp_zero]
  · exact F.map_zero _ _
  · intro y z _ _ hy hz
    rw [F.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [F.map_neg, hy, neg_zero]

end Cob3DotSanity

end BarNatan
