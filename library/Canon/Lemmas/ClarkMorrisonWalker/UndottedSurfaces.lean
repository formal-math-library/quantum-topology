/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClarkMorrisonWalker.HandleCrossing

/-!
# Surfaces without dots

Where two is invertible half a handle can stand for a dot.  This respects gluing, leaves surfaces
without dots as they are and makes a dot equal to half a handle.  So modulo the local relations all
combinations are combinations of surfaces without dots, and between these hold the relations of
Clark, Morrison and Walker, without any dots, and no others.

## Main definitions and results

* `ClarkMorrisonWalker.UndottedSurfaces.halve`: half a handle for each dot.
* `ClarkMorrisonWalker.UndottedSurfaces.exists_sub_mem_relationSpan_localRelations`: dots are not
  needed.
* `ClarkMorrisonWalker.UndottedSurfaces.mem_relationSpan_localRelations_iff`: the relations between
  surfaces without dots.
-/

noncomputable section

namespace ClarkMorrisonWalker.UndottedSurfaces

open CategoryTheory Sum LocalPicture DisorientedSurface DotReplacement HalvedHandles

variable {R : Type} [CommRing R] {S T U : DisorientedSmoothing}

/-- The number of dots of a surface. -/
def numDots (Y : DisorientedSurface S T) : ℕ :=
  ∑ᶠ r, Y.dots r

/-- A surface with a handle in place of each dot. -/
def handles (Y : DisorientedSurface S T) : DisorientedSurface S T :=
  { Y with
    euler := fun r => Y.euler r - 2 * Y.dots r
    dots := fun _ => 0
    exists_genus := fun r => by
      obtain ⟨g, hg⟩ := Y.exists_genus r
      exact ⟨g + Y.dots r, by rw [hg]; push_cast; ring⟩ }

/-- Handles in place of dots respect homeomorphisms. -/
theorem handles_congr {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y') :
    (handles Y).IsHomeomorphic (handles Y') := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  exact ⟨eZ, eR, hz, hp, fun r => congrArg₂ (fun (e : ℤ) (d : ℕ) => e - 2 * d) (he r) (hd r),
    fun _ => rfl⟩

/-- Homeomorphic surfaces have as many dots. -/
theorem numDots_congr {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y') :
    numDots Y = numDots Y' := by
  obtain ⟨-, eR, -, -, -, hd⟩ := h
  rw [numDots, numDots, ← finsum_comp_equiv eR]
  exact finsum_congr fun r => (hd r).symm

/-- A fibre sum of Euler characteristics with handles in place of dots. -/
theorem fiberSum_sub_two_mul {α β : Type*} [Finite α] (e : α → ℤ) (d : α → ℕ) (φ : α → β) (c : β) :
    fiberSum (fun a => e a - 2 * (d a : ℤ)) φ c =
      fiberSum e φ c - 2 * ((fiberSum d φ c : ℕ) : ℤ) := by
  classical
  have := Fintype.ofFinite α
  simp only [fiberSum, finsum_eq_sum_of_fintype]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- The dots of a glued surface are those of its pieces. -/
theorem numDots_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    numDots (f.comp g) = numDots f + numDots g := by
  have h : ∀ {α : Type} (e : α → ℕ), fiberSum e (fun _ => ()) () = ∑ᶠ a, e a := fun e => by
    simp [fiberSum]
  rw [numDots, numDots, numDots, ← h, ← h f.dots, ← h g.dots]
  refine (fiberSum_fiberSum (Sum.elim f.dots g.dots) (Quot.mk (f.RegionJoined g))
    (fun _ => ()) ()).trans ?_
  exact fiberSum_elim f.dots g.dots _ ()

/-- Handles in place of dots respect gluing. -/
theorem handles_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    (handles (f.comp g)).IsHomeomorphic ((handles f).comp (handles g)) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with c | c | z <;> rfl, fun C => ?_, fun C => ?_⟩
  · have h := fiberSum_sub_two_mul (Sum.elim f.euler g.euler) (Sum.elim f.dots g.dots)
      (Quot.mk (f.RegionJoined g)) C
    rw [show (fun x => Sum.elim f.euler g.euler x - 2 * ((Sum.elim f.dots g.dots x : ℕ) : ℤ)) =
      Sum.elim (handles f).euler (handles g).euler from
        funext fun x => by rcases x with r | r <;> rfl] at h
    exact (congrArg (· - fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) C) h).trans
      (sub_right_comm _ _ _)
  · exact (fiberSum_elim (fun _ : f.Region => 0) (fun _ : g.Region => 0) _ C).trans
      (congrArg₂ (· + ·) (fiberSum_zero _ C) (fiberSum_zero _ C))

variable [Invertible (2 : R)]

variable (R) in
/-- Half a handle for each dot, as a functor to the formal combinations of surfaces. -/
def halveFunctor : DisorientedSmoothing ⥤ Free R DisorientedSmoothing where
  obj S := Free.of R S
  map := Quotient.lift (fun Y => ((⅟2 : R) ^ numDots Y) • single (handles Y)) fun Y Y' h => by
    rw [numDots_congr h, single_congr (handles_congr h)]
  map_id S := by
    show (⅟2 : R) ^ numDots (product S) • single (handles (product S)) = single (product S)
    rw [show numDots (product S) = 0 from finsum_zero, pow_zero, one_smul]
    exact single_congr ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun p => by rcases p with c | c | z <;> rfl, fun r => (sub_zero _).symm, fun _ => rfl⟩
  map_comp f g := by
    refine Quotient.inductionOn₂ f g fun Y Z => ?_
    show (⅟2 : R) ^ numDots (Y.comp Z) • single (handles (Y.comp Z)) =
      ((⅟2 : R) ^ numDots Y • single (handles Y)) ≫ ((⅟2 : R) ^ numDots Z • single (handles Z))
    rw [numDots_comp, single_congr (handles_comp Y Z), ← single_comp (IsHomeomorphic.rfl' _),
      Linear.smul_comp, Linear.comp_smul, smul_smul, pow_add]

/-- Half a handle for each dot, on formal combinations. -/
def halve : (Free.of R S ⟶ Free.of R T) →ₗ[R] (Free.of R S ⟶ Free.of R T) :=
  (Free.lift R (halveFunctor R)).mapLinearMap R

/-- Half a handle for each dot respects gluing. -/
theorem halve_comp (x : Free.of R S ⟶ Free.of R T) (y : Free.of R T ⟶ Free.of R U) :
    halve (x ≫ y) = halve x ≫ halve y :=
  (Free.lift R (halveFunctor R)).map_comp x y

/-- A surface with half a handle for each dot. -/
theorem halve_single (Y : DisorientedSurface S T) :
    halve (single Y : Free.of R S ⟶ Free.of R T) = (⅟2 : R) ^ numDots Y • single (handles Y) :=
  (Free.lift_map_single R (halveFunctor R) (DisorientedCobordism.mk Y) 1).trans (one_smul _ _)

omit [Invertible (2 : R)]

variable (R S T) in
/-- The combinations of surfaces without dots. -/
def undotted : Submodule R (Free.of R S ⟶ Free.of R T) :=
  Submodule.span R {x | ∃ Y : DisorientedSurface S T, (∀ r, Y.dots r = 0) ∧ x = single Y}

/-- A surface without dots is such a combination. -/
theorem single_mem {Y : DisorientedSurface S T} (h : ∀ r, Y.dots r = 0) :
    single Y ∈ undotted R S T :=
  Submodule.subset_span ⟨Y, h, rfl⟩

/-- Every combination is one of formal surfaces. -/
theorem induction_single {p : (Free.of R S ⟶ Free.of R T) → Prop}
    (x : Free.of R S ⟶ Free.of R T) (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (c : R) Y, p (c • single Y)) : p x :=
  Finsupp.induction_linear x h₀ h₁ fun C c =>
    Quotient.inductionOn C fun Y => finsuppSingle_eq_smul Y c ▸ h₂ c Y

variable [Invertible (2 : R)]

/-- What halving gives is without dots. -/
theorem halve_mem (x : Free.of R S ⟶ Free.of R T) : halve x ∈ undotted R S T := by
  refine induction_single (p := fun x => halve x ∈ undotted R S T) x ?_ (fun x y hx hy => ?_)
    fun c Y => ?_
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hx hy
  · rw [map_smul, halve_single]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_mem fun _ => rfl))

/-- Combinations without dots stay as they are. -/
theorem halve_eq {x : Free.of R S ⟶ Free.of R T} (hx : x ∈ undotted R S T) : halve x = x := by
  refine LinearMap.eqOn_span (g := LinearMap.id) (fun x hx => ?_) hx
  obtain ⟨Y, h, rfl⟩ := hx
  rw [halve_single, numDots, finsum_congr h, finsum_zero, pow_zero, one_smul]
  exact single_congr ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with c | c | z <;> rfl, fun r : Y.Region =>
      (show Y.euler r = Y.euler r - 2 * ((0 : ℕ) : ℤ) by simp).trans
        (congrArg (fun d : ℕ => Y.euler r - 2 * (d : ℤ)) (h r).symm), h⟩

omit [Invertible (2 : R)] in
/-- A relation between pictures without dots, put anywhere, is without dots. -/
theorem glueRelation_mem {r : LocalCombination R}
    (hr : r.2 ∈ Finsupp.supported R R {P | ∀ q, P.dots q = 0}) (U : DisorientedSmoothing) :
    glueRelation U r ∈ undotted R (U.disjointUnion r.1) U := by
  rw [Finsupp.supported_eq_span_single] at hr
  have h : Submodule.span R ((fun P : DisorientedSurface r.1 DisorientedSmoothing.empty =>
      Finsupp.single P 1) '' {P | ∀ q, P.dots q = 0}) ≤ Submodule.comap (Finsupp.lmapDomain R R
        fun P => DisorientedCobordism.mk (P.insertPicture U))
          (undotted R (U.disjointUnion r.1) U) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, rfl⟩
    refine Eq.mpr (congrArg (· ∈ undotted R (U.disjointUnion r.1) U) Finsupp.mapDomain_single) ?_
    exact single_mem fun q => by rcases q with q | q; exacts [rfl, hP q]
  exact h hr

/-- A dot less half a handle becomes zero. -/
theorem halve_dotAsHandle (U : DisorientedSmoothing) :
    halve (glueRelation U (dotAsHandle : LocalCombination R)) = 0 := by
  have h₁ : numDots ((disc.withDots fun _ => 1).insertPicture U) = 1 :=
    finsum_eq_single _ (inr ()) fun q hq => by
      rcases q with q | q
      exacts [rfl, absurd rfl hq]
  have h₂ : numDots (handleDisc.insertPicture U) = 0 :=
    (finsum_congr fun q => by rcases q with q | q <;> rfl).trans finsum_zero
  rw [glueRelation_sub, map_sub, map_smul, halve_single, halve_single, h₁, h₂, pow_one, pow_zero,
    one_smul, sub_eq_zero]
  refine congrArg _ (single_congr ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with (c | c) | c | ⟨m | z, b⟩ <;> rfl, fun q => ?_, fun _ => rfl⟩)
  rcases q with q | q
  · rfl
  · have h : handleDisc.euler q = disc.euler q - 2 :=
      congrArg (disc.euler q - ·) (if_pos (show q = () from rfl))
    show handleDisc.euler q - 2 * ((0 : ℕ) : ℤ) = disc.euler q - 2 * ((1 : ℕ) : ℤ)
    rw [h, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one]

/-- **Half a handle for each dot**: relations without dots give as many relations between surfaces
without dots whether dots are allowed in between or not. -/
theorem mem_span_iff {L : Set (LocalCombination R)}
    (hL : ∀ r ∈ L, r.2 ∈ Finsupp.supported R R {P | ∀ q, P.dots q = 0})
    {x : Free.of R S ⟶ Free.of R T} (hx : x ∈ undotted R S T) :
    x ∈ relationSpan (insert dotAsHandle L) (Free.of R S) (Free.of R T) ↔
      x ∈ Submodule.span R {z : Free.of R S ⟶ Free.of R T | ∃ r ∈ L, ∃ U : DisorientedSmoothing,
        ∃ f ∈ undotted R S (U.disjointUnion r.1), ∃ g ∈ undotted R U T,
          z = f ≫ glueRelation U r ≫ g} := by
  constructor
  · intro h
    rw [← halve_eq hx]
    refine (show relationSpan _ _ _ ≤ Submodule.comap halve (Submodule.span R _) from
      Submodule.span_le.2 ?_) h
    rintro z ⟨r, hr, U, f, g, rfl⟩
    show halve (f ≫ glueRelation U r ≫ g) ∈ Submodule.span R _
    rw [halve_comp, halve_comp]
    rcases hr with rfl | hr
    · rw [halve_dotAsHandle]
      simp
    · rw [halve_eq (glueRelation_mem (hL r hr) U)]
      exact Submodule.subset_span ⟨r, hr, U, _, halve_mem f, _, halve_mem g, rfl⟩
  · refine fun h => Submodule.span_le.2 ?_ h
    rintro z ⟨r, hr, U, f, -, g, -, rfl⟩
    exact Submodule.subset_span ⟨r, .inr hr, U, f, g, rfl⟩

/-- **The local relations between surfaces without dots are the undotted ones**, where two is
invertible: a sphere, a torus less two, the neck with halved handles, genus three and the three
relations of the fringes, put into surfaces without dots. -/
theorem mem_relationSpan_localRelations_iff (ω : Rˣ) {x : Free.of R S ⟶ Free.of R T}
    (hx : x ∈ undotted R S T) :
    x ∈ relationSpan (localRelations R ω) (Free.of R S) (Free.of R T) ↔
      x ∈ Submodule.span R {z : Free.of R S ⟶ Free.of R T | ∃ r ∈
        ({⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩, torusRelation, halvedNeck,
          ⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩,
          ⟨DisorientedSmoothing.ofCircles Unit,
            Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
          ⟨DisorientedSmoothing.ofCircles Unit,
            Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
          ⟨fourMarks,
            Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩} :
          Set (LocalCombination R)), ∃ U : DisorientedSmoothing,
            ∃ f ∈ undotted R S (U.disjointUnion r.1), ∃ g ∈ undotted R U T,
              z = f ≫ glueRelation U r ≫ g} := by
  rw [HandleCrossing.relationSpan_localRelations]
  refine mem_span_iff (fun r hr => ?_) hx
  have h : ∀ {M : DisorientedSmoothing} {P : DisorientedSurface M DisorientedSmoothing.empty}
      (a : R), (∀ q, P.dots q = 0) → Finsupp.single P a ∈ Finsupp.supported R R
        {P : DisorientedSurface M DisorientedSmoothing.empty | ∀ q, P.dots q = 0} :=
    fun a h => Finsupp.single_mem_supported R a h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ fun _ => rfl
  · exact sub_mem (h _ fun _ => rfl) (h _ fun _ => rfl)
  · exact sub_mem (sub_mem (h _ fun _ => rfl) (h _ fun _ => rfl)) (h _ fun _ => rfl)
  · exact h _ fun _ => rfl
  all_goals exact sub_mem (h _ fun _ => rfl) (h _ fun _ => rfl)

omit [Invertible (2 : R)] in
/-- One dot more. -/
theorem numDots_addDot (Y : DisorientedSurface S T) (a : Y.Region) :
    numDots (Y.addDot a) = numDots Y + 1 := by
  classical
  let _ : Fintype Y.Region := Fintype.ofFinite _
  refine (finsum_eq_sum_of_fintype (α := Y.Region) _).trans ?_
  refine Finset.sum_add_distrib.trans ?_
  rw [numDots, finsum_eq_sum_of_fintype]
  exact congrArg _ (by simp)

/-- A surface is its halved one modulo any relations that make a dot half a handle. -/
theorem single_sub_halve_mem {L : Set (LocalCombination R)} (hd : dotAsHandle ∈ L) (n : ℕ) :
    ∀ Y : DisorientedSurface S T, numDots Y = n →
      (single Y : Free.of R S ⟶ Free.of R T) - halve (single Y) ∈ relationSpan L _ _ := by
  classical
  induction n with
  | zero =>
    intro Y hY
    let _ : Fintype Y.Region := Fintype.ofFinite _
    rw [numDots, finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff] at hY
    rw [halve_eq (single_mem fun r => hY r (Finset.mem_univ r)), sub_self]
    exact zero_mem _
  | succ n ih =>
    intro Y hY
    obtain ⟨a, ha⟩ : ∃ a, Y.dots a ≠ 0 := by
      by_contra! h
      rw [numDots, finsum_congr h, finsum_zero] at hY
      exact absurd hY n.succ_ne_zero.symm
    let X := Y.withDots fun r => Y.dots r - if r = a then 1 else 0
    have hX : (X.addDot a).IsHomeomorphic Y := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun p => by rcases p with c | c | z <;> rfl, fun _ => rfl, fun r : Y.Region => by
        show Y.dots r = (Y.dots r - if r = a then 1 else 0) + if r = a then 1 else 0
        by_cases h : r = a
        · subst h
          simpa using (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ha)).symm
        · simp [h]⟩
    have h₁ := addDot_sub_mem hd X a
    have hn : numDots (addHandle X a) = n := by
      have := numDots_addDot X a
      rw [numDots_congr hX, hY] at this
      exact (Nat.succ_injective this).symm
    have h₂ := ih (addHandle X a) hn
    have h₃ : halve (single Y : Free.of R S ⟶ Free.of R T) =
        (⅟2 : R) • halve (single (addHandle X a)) := by
      rw [halve_single, halve_single, hY, hn, smul_smul, ← pow_succ']
      refine congrArg _ (single_congr ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
        fun p => by rcases p with c | c | z <;> rfl, fun r : Y.Region => ?_, fun _ => rfl⟩)
      show Y.euler r - (if r = a then 2 else 0) -
        2 * ((Y.dots r - if r = a then 1 else 0 : ℕ) : ℤ) = Y.euler r - 2 * (Y.dots r : ℤ)
      by_cases h : r = a
      · subst h
        rw [if_pos rfl, if_pos rfl, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 ha)]
        push_cast
        ring
      · simp [h]
    rw [single_congr hX] at h₁
    convert add_mem h₁ (Submodule.smul_mem _ (⅟2 : R) h₂) using 1
    rw [h₃]
    module

/-- **Every combination of surfaces with dots is one of surfaces without** modulo the local
relations, where two is invertible. -/
theorem exists_sub_mem_relationSpan_localRelations (ω : Rˣ) (x : Free.of R S ⟶ Free.of R T) :
    ∃ y ∈ undotted R S T,
      x - y ∈ relationSpan (localRelations R ω) (Free.of R S) (Free.of R T) := by
  refine ⟨halve x, halve_mem x, ?_⟩
  rw [HandleCrossing.relationSpan_localRelations]
  refine induction_single (p := fun x => x - halve x ∈ relationSpan _ _ _) x ?_
    (fun x y hx hy => ?_) fun c Y => ?_
  · rw [map_zero, sub_zero]
    exact zero_mem _
  · rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  · rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (single_sub_halve_mem (by simp) _ Y rfl)

end ClarkMorrisonWalker.UndottedSurfaces
