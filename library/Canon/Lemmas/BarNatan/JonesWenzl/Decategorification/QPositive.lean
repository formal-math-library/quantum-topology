/-
Complexes of finite type and their objects without circles.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Lemmas.BarNatan.LooplessSummands
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Complexes of finite type and their objects without circles

In Rozansky's category of complexes bounded above the objects are formal sums of shifted
crossingless tangles without circles, since a circle is replaced by two shifted copies of the empty
diagram.  The `q`-order of such a sum is its least shift, and the class of a complex is defined when
the order of the term in degree `-i` tends to infinity with `i`.

Here the objects may have circles.  We show that every complex is isomorphic to one without them,
and that a complex has finite type exactly when the isomorphic complexes without circles satisfy
Rozansky's condition.

## Main results

* `BarNatan.exists_iso_isEmpty_loop`: the circles of all objects of a complex can be removed.
* `BarNatan.isFiniteType_iff_tendsto`: finite type is Rozansky's condition on the complex without
  circles.
-/

open CategoryTheory Filter Topology

namespace BarNatan

variable {R : Type} [CommRing R] {k : ℕ}

namespace ShiftedDotted

/-- A shifted smoothing is an orthogonal sum of smoothings without loops. -/
theorem exists_orthogonal_loopless (X : ShiftedDotted R k) :
    ∃ (J : Type) (_ : Fintype J) (A : J → ShiftedDotted R k) (p : ∀ j, X ⟶ A j)
      (i : ∀ j, A j ⟶ X), (∀ j, IsEmpty (A j).smoothing.Loop) ∧ (∀ j, i j ≫ p j = 𝟙 _) ∧
        (∀ j j', j ≠ j' → i j ≫ p j' = 0) ∧ ∑ j, p j ≫ i j = 𝟙 _ := by
  suffices H : ∀ (O : Smoothing k) (m : ℤ), ∃ (J : Type) (_ : Fintype J)
      (A : J → ShiftedDotted R k) (p : ∀ j, of R O m ⟶ A j) (i : ∀ j, A j ⟶ of R O m),
      (∀ j, IsEmpty (A j).smoothing.Loop) ∧ (∀ j, i j ≫ p j = 𝟙 _) ∧
        (∀ j j', j ≠ j' → i j ≫ p j' = 0) ∧ ∑ j, p j ≫ i j = 𝟙 _ from H X.smoothing X.shift
  intro O
  induction O using Smoothing.loop_induction with
  | h₀ O hO =>
    intro m
    exact ⟨Unit, inferInstance, fun _ => of R O m, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => hO,
      fun _ => Category.comp_id _, fun _ _ h => absurd rfl h, by simp⟩
  | h₁ O O' hp hc ih =>
    intro m
    obtain ⟨p₁, i₁, p₂, i₂, e₁, e₂, e⟩ := exists_deloop R hp hc m
    obtain ⟨J₁, _, A₁, P₁, I₁, a₁, b₁, c₁, d₁⟩ := ih (m + 1)
    obtain ⟨J₂, _, A₂, P₂, I₂, a₂, b₂, c₂, d₂⟩ := ih (m - 1)
    have h12 := Preadditive.comp_eq_zero_of_add_eq_id e₁ e₂ e
    have h21 := Preadditive.comp_eq_zero_of_add_eq_id e₂ e₁ ((add_comm _ _).trans e)
    refine ⟨J₁ ⊕ J₂, inferInstance, Sum.elim A₁ A₂, Sum.rec (fun j => p₁ ≫ P₁ j) fun j => p₂ ≫ P₂ j,
      Sum.rec (fun j => I₁ j ≫ i₁) fun j => I₂ j ≫ i₂, Sum.rec a₁ a₂, ?_, ?_, ?_⟩
    · rintro (j | j)
      · simpa [reassoc_of% e₁] using b₁ j
      · simpa [reassoc_of% e₂] using b₂ j
    · rintro (j | j) (j' | j') h
      · change (I₁ j ≫ i₁) ≫ p₁ ≫ P₁ j' = 0
        rw [Category.assoc, reassoc_of% e₁, c₁ j j' fun h' => h (congrArg _ h')]
      · change (I₁ j ≫ i₁) ≫ p₂ ≫ P₂ j' = 0
        rw [Category.assoc, reassoc_of% h12, Limits.zero_comp, Limits.comp_zero]
      · change (I₂ j ≫ i₂) ≫ p₁ ≫ P₁ j' = 0
        rw [Category.assoc, reassoc_of% h21, Limits.zero_comp, Limits.comp_zero]
      · change (I₂ j ≫ i₂) ≫ p₂ ≫ P₂ j' = 0
        rw [Category.assoc, reassoc_of% e₂, c₂ j j' fun h' => h (congrArg _ h')]
    · have h₁ : ∑ j, (p₁ ≫ P₁ j) ≫ I₁ j ≫ i₁ = p₁ ≫ i₁ := calc
        _ = p₁ ≫ (∑ j, P₁ j ≫ I₁ j) ≫ i₁ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [d₁, Category.id_comp]
      have h₂ : ∑ j, (p₂ ≫ P₂ j) ≫ I₂ j ≫ i₂ = p₂ ≫ i₂ := calc
        _ = p₂ ≫ (∑ j, P₂ j ≫ I₂ j) ≫ i₂ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [d₂, Category.id_comp]
      rw [Fintype.sum_sum_type, ← e, ← h₁, ← h₂]
      rfl

/-- A formal direct sum of shifted smoothings is isomorphic to one of smoothings without loops. -/
theorem exists_iso_loopless (M : Mat_ (ShiftedDotted R k)) :
    ∃ N : Mat_ (ShiftedDotted R k), (∀ y, IsEmpty (N.X y).smoothing.Loop) ∧ Nonempty (M ≅ N) := by
  classical
  choose J _ A p q hA h1 h0 hs using fun x => exists_orthogonal_loopless (M.X x)
  let i : ∀ y z : M.ι, M.X y ⟶ M.X z := (𝟙 M : Mat_.Hom M M)
  have hi (y z : M.ι) : ∑ w, i y w ≫ i w z = i y z :=
    congrFun (congrFun (Category.id_comp (𝟙 M)) y) z
  have hd (y : M.ι) : i y y = 𝟙 _ := Mat_.id_apply_self M y
  have hn (y z : M.ι) (h : y ≠ z) : i y z = 0 := Mat_.id_apply_of_ne M y z h
  let N : Mat_ (ShiftedDotted R k) := ⟨Σ x, J x, fun z => A z.1 z.2⟩
  let f : M ⟶ N := fun x z => i x z.1 ≫ p z.1 z.2
  let g : N ⟶ M := fun z x => q z.1 z.2 ≫ i z.1 x
  refine ⟨N, fun z => hA z.1 z.2, ⟨⟨f, g, ?_, ?_⟩⟩⟩
  · funext x y
    refine Eq.trans ?_ (hi x y)
    change ∑ z : Σ x, J x, (i x z.1 ≫ p z.1 z.2) ≫ q z.1 z.2 ≫ i z.1 y = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    calc
      _ = i x w ≫ (∑ j, p w j ≫ q w j) ≫ i w y := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = _ := by rw [hs, Category.id_comp]
  · funext z z'
    have h : (g ≫ f) z z' = q z.1 z.2 ≫ i z.1 z'.1 ≫ p z'.1 z'.2 := by
      change ∑ x, (q z.1 z.2 ≫ i z.1 x) ≫ i x z'.1 ≫ p z'.1 z'.2 = _
      rw [← hi z.1 z'.1, Preadditive.sum_comp, Preadditive.comp_sum]
      simp
    rw [h]
    obtain ⟨x, j⟩ := z
    obtain ⟨x', j'⟩ := z'
    by_cases hx : x = x'
    · subst hx
      rw [hd, Category.id_comp]
      by_cases hj : j = j'
      · subst hj
        exact (h1 x j).trans (Mat_.id_apply_self N ⟨x, j⟩).symm
      · exact (h0 x j j' hj).trans
          (Mat_.id_apply_of_ne N ⟨x, j⟩ ⟨x, j'⟩ fun h => hj (Sigma.mk.inj_iff.1 h).2.eq).symm
    · rw [hn x x' hx, Limits.zero_comp, Limits.comp_zero]
      exact (Mat_.id_apply_of_ne N ⟨x, j⟩ ⟨x', j'⟩ fun h => hx (congrArg Sigma.fst h)).symm

/-- Morphisms of degree `0` between smoothings without loops vanish in one direction if the shifts
differ. -/
theorem shift_eq_of_comp_ne_zero {X Y : ShiftedDotted R k} (hX : IsEmpty X.smoothing.Loop)
    (hY : IsEmpty Y.smoothing.Loop) {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g ≠ 0) :
    Y.shift = X.shift := by
  rcases lt_trichotomy Y.shift X.shift with hs | hs | hs
  · have hf : f = 0 := eq_zero_of_isEmpty R (A := X.smoothing) (B := Y.smoothing) hs.le
      (fun h' => absurd h' hs.ne) f
    exact absurd (by rw [hf, Limits.zero_comp]) h
  · exact hs
  · have hg : g = 0 := eq_zero_of_isEmpty R (A := Y.smoothing) (B := X.smoothing) hs.le
      (fun h' => absurd h' hs.ne) g
    exact absurd (by rw [hg, Limits.comp_zero]) h

/-- The low degree of a shifted smoothing is the shift of one of its summands without loops. -/
theorem exists_retract_lowDegree (X : ShiftedDotted R k) :
    ∃ (A : ShiftedDotted R k) (i : A ⟶ X) (p : X ⟶ A), IsEmpty A.smoothing.Loop ∧
      A.shift = X.lowDegree ∧ i ≫ p = 𝟙 A := by
  suffices H : ∀ (O : Smoothing k) (m : ℤ), ∃ (A : ShiftedDotted R k) (i : A ⟶ of R O m)
      (p : of R O m ⟶ A), IsEmpty A.smoothing.Loop ∧ A.shift = (of R O m).lowDegree ∧
        i ≫ p = 𝟙 A from H X.smoothing X.shift
  intro O
  induction O using Smoothing.loop_induction with
  | h₀ O hO =>
    refine fun m => ⟨of R O m, 𝟙 _, 𝟙 _, hO, ?_, Category.comp_id _⟩
    change m = m - (Fintype.card O.Loop : ℤ)
    simp
  | h₁ O O' hp hc ih =>
    intro m
    obtain ⟨-, -, p₂, i₂, -, e₂, -⟩ := exists_deloop R hp hc m
    obtain ⟨A, i, p, hA, hs, h⟩ := ih (m - 1)
    refine ⟨A, i ≫ i₂, p₂ ≫ p, hA, hs.trans ?_, by simpa [reassoc_of% e₂] using h⟩
    change m - 1 - (Fintype.card O.Loop : ℤ) = m - (Fintype.card O'.Loop : ℤ)
    rw [hc]
    push_cast
    ring

/-- A smoothing without loops through which a shifted smoothing is not annihilated has at least the
low degree of that shifted smoothing as its shift. -/
theorem lowDegree_le_of_comp_ne_zero {A X : ShiftedDotted R k} (hA : IsEmpty A.smoothing.Loop)
    {f : A ⟶ X} {g : X ⟶ A} (h : f ≫ g ≠ 0) : X.lowDegree ≤ A.shift := by
  suffices H : ∀ (O : Smoothing k) (m : ℤ) (f : A ⟶ of R O m) (g : of R O m ⟶ A), f ≫ g ≠ 0 →
      m - (Fintype.card O.Loop : ℤ) ≤ A.shift from H X.smoothing X.shift f g h
  intro O
  induction O using Smoothing.loop_induction with
  | h₀ O hO =>
    intro m f g h
    have h1 : m = A.shift := shift_eq_of_comp_ne_zero hA (Y := of R O m) hO h
    simp [h1]
  | h₁ O O' hp hc ih =>
    intro m f g h
    obtain ⟨p₁, i₁, p₂, i₂, -, -, e⟩ := exists_deloop R hp hc m
    have h1 : f ≫ g = (f ≫ p₁) ≫ i₁ ≫ g + (f ≫ p₂) ≫ i₂ ≫ g := calc
      _ = f ≫ (p₁ ≫ i₁ + p₂ ≫ i₂) ≫ g := by rw [e, Category.id_comp]
      _ = _ := by simp
    by_cases h2 : (f ≫ p₁) ≫ i₁ ≫ g = 0
    · rw [h1, h2, zero_add] at h
      have := ih _ _ _ h
      omega
    · have := ih _ _ _ h2
      omega

/-- In two isomorphic sums of shifted smoothings, the second without loops, the low degrees of the
first are among the shifts of the second. -/
theorem exists_shift_eq_lowDegree [Nontrivial R] {M N : Mat_ (ShiftedDotted R k)} (e : M ≅ N)
    (hN : ∀ y, IsEmpty (N.X y).smoothing.Loop) (x : M.ι) :
    ∃ y, (N.X y).shift = (M.X x).lowDegree := by
  obtain ⟨A, i, p, hA, hs, h⟩ := exists_retract_lowDegree (M.X x)
  have h1 : ∑ y, e.hom x y ≫ e.inv y x = 𝟙 (M.X x) :=
    (congrFun (congrFun e.hom_inv_id x) x).trans (Mat_.id_apply_self M x)
  have h2 : ∑ y, (i ≫ e.hom x y) ≫ e.inv y x ≫ p ≠ 0 := by
    intro h3
    refine id_shiftedDotted_ne_zero A ?_
    rw [← h, ← Category.id_comp p, ← h1, ← h3]
    simp [Preadditive.sum_comp, Preadditive.comp_sum]
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  exact ⟨y, (shift_eq_of_comp_ne_zero hA (hN y) hy).trans hs⟩

/-- In two isomorphic sums of shifted smoothings, the second without loops, the shifts of the
second are bounded below by low degrees of the first. -/
theorem exists_lowDegree_le_shift [Nontrivial R] {M N : Mat_ (ShiftedDotted R k)} (e : M ≅ N)
    (hN : ∀ y, IsEmpty (N.X y).smoothing.Loop) (y : N.ι) :
    ∃ x, (M.X x).lowDegree ≤ (N.X y).shift := by
  have h1 : ∑ x, e.inv y x ≫ e.hom x y = 𝟙 (N.X y) :=
    (congrFun (congrFun e.inv_hom_id y) y).trans (Mat_.id_apply_self N y)
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (h1.trans_ne (id_shiftedDotted_ne_zero (N.X y)))
  exact ⟨x, lowDegree_le_of_comp_ne_zero (hN y) hx⟩

end ShiftedDotted

variable {c : ComplexShape ℤ}

/-- Every complex of formal sums of shifted smoothings is isomorphic to one whose objects have no
circles. -/
theorem exists_iso_isEmpty_loop (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) :
    ∃ Q : HomologicalComplex (Mat_ (ShiftedDotted R k)) c,
      (∀ p y, IsEmpty ((Q.X p).X y).smoothing.Loop) ∧ Nonempty (P ≅ Q) := by
  choose N hN e using fun p => ShiftedDotted.exists_iso_loopless (P.X p)
  let e' (p : ℤ) : P.X p ≅ N p := (e p).some
  let Q : HomologicalComplex (Mat_ (ShiftedDotted R k)) c :=
    { X := N
      d := fun i j => (e' i).inv ≫ P.d i j ≫ (e' j).hom
      shape := fun i j h => by rw [P.shape i j h, Limits.zero_comp, Limits.comp_zero] }
  exact ⟨Q, hN, ⟨HomologicalComplex.Hom.isoOfComponents e' fun i j _ => by simp [Q]⟩⟩

/-- **Finite type is Rozansky's condition on the complex without circles.**  Let `Q` be a complex
without circles that is isomorphic to `P`; by `exists_iso_isEmpty_loop` there is one.  Then `P` has
finite type exactly when `Q` has no summand in the degrees above some bound and the `q`-order of its
term in degree `-i`, the infimum of the shifts of the summands, tends to infinity with `i`. -/
theorem isFiniteType_iff_tendsto [Nontrivial R]
    {P Q : HomologicalComplex (Mat_ (ShiftedDotted R k)) c} (e : P ≅ Q)
    (hQ : ∀ p y, IsEmpty ((Q.X p).X y).smoothing.Loop) :
    IsFiniteType P ↔ (∃ a, ∀ p, a < p → IsEmpty (Q.X p).ι) ∧
      Tendsto (fun i : ℕ => ⨅ y, ((((Q.X (-i)).X y).shift : ℝ) : EReal)) atTop (𝓝 ⊤) := by
  have ep (p : ℤ) : P.X p ≅ Q.X p := (HomologicalComplex.eval _ _ p).mapIso e
  have hz (p : ℤ) : Limits.IsZero (P.X p) ↔ IsEmpty (Q.X p).ι := by
    refine ⟨fun h => isEmpty_of_isZero (h.of_iso (ep p).symm), fun h => .of_iso ?_ (ep p)⟩
    exact (Limits.IsZero.iff_id_eq_zero _).2 (funext fun y => h.elim y)
  have hb : boundedAbove P ↔ ∃ a, ∀ p, a < p → IsEmpty (Q.X p).ι := by
    simp only [boundedAbove, hz]
  rw [IsFiniteType, hb, EReal.tendsto_nhds_top_iff_real]
  refine and_congr_right fun ⟨a, ha⟩ => ⟨fun h x => ?_, fun h N => ?_⟩
  · obtain ⟨A, hA⟩ := ((h (⌊x⌋ + 1)).image Sigma.fst).bddBelow
    filter_upwards [eventually_ge_atTop (1 - A).toNat] with i hi
    refine (EReal.coe_lt_coe_iff.2 (Int.lt_floor_add_one x)).trans_le (le_iInf fun y => ?_)
    obtain ⟨z, hz⟩ := ShiftedDotted.exists_lowDegree_le_shift (ep _) (hQ _) y
    by_contra hy
    have h1 : ((Q.X (-i)).X y).shift < ⌊x⌋ + 1 := by exact_mod_cast not_le.1 hy
    have h2 := hA ⟨⟨-i, z⟩, hz.trans_lt h1, rfl⟩
    have h3 : A ≤ -i := h2
    omega
  · obtain ⟨i₀, hi⟩ := eventually_atTop.1 (h N)
    refine ((Set.finite_Icc (-i₀ : ℤ) a).preimage' (f := Sigma.fst) fun p _ => by
      rw [← Set.range_sigmaMk]; exact Set.finite_range _).subset ?_
    rintro ⟨p, x⟩ hx
    obtain ⟨y, hy⟩ := ShiftedDotted.exists_shift_eq_lowDegree (ep p) (hQ p) x
    refine ⟨?_, ?_⟩
    · by_contra hp
      change ¬ -(i₀ : ℤ) ≤ p at hp
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = -i := ⟨(-p).toNat, by omega⟩
      have h1 := (hi i (by omega)).trans_le (iInf_le _ y)
      have h2 : N < ((Q.X (-i)).X y).shift := by exact_mod_cast h1
      exact absurd (hx.trans h2) (by rw [hy]; exact lt_irrefl _)
    · exact not_lt.1 fun hp => (ha p hp).elim y

end BarNatan
