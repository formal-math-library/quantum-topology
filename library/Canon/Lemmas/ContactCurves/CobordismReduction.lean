/-
Reduction modulo two of the hat classes of a diagram: the map it is, and the sphere.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.HeegaardFloer.PolynomialHomology

/-!
# Reduction modulo two of hat classes

When the signed counts of a diagram with finitely many generators reduce to the counts modulo
two, `AnalyticDiagram.ReducesModTwo` is the graph of a map: it carries zero and every doubled
class to zero, so a class with a nonzero reduction is not zero.  On the diagram of genus zero
of the three-sphere the generator has a nonzero reduction, its double reduces to zero alone, and
every class modulo two is a reduction.
-/

open scoped Manifold ContDiff Polynomial

namespace ContactCurves.CobordismReduction

open HeegaardFloer FloerAnalysis

section Hat

open PolynomialHomology

variable {G : Type*}

/-- On the one level of the hat flavour the variable acts as zero. -/
theorem lowerLevel_hat_eq_zero (R : Type*) [CommRing R] :
    lowerLevel R G Flavour.hat.levels = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [lowerLevel, Finsupp.linearCombination_single, dif_neg, smul_zero, LinearMap.zero_apply]
  intro h
  have hp : (p.2 : ℤ) = 0 := p.2.2
  have hp' : (p.2 : ℤ) - 1 = 0 := h
  omega

/-- So it commutes with every differential. -/
theorem commute_lowerLevel_hat {R : Type*} [CommRing R] (c : G → G → ℤ → R) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) := by
  rw [lowerLevel_hat_eq_zero]
  exact Commute.zero_left _

/-- Reduction of chains modulo two. -/
noncomputable abbrev mapTwo (α : Type*) : (α →₀ ℤ) →+ (α →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- With finitely many generators it commutes with the differentials of coefficients that
reduce. -/
theorem mapTwo_levelDifferential [Finite G] {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (v : G × Flavour.hat.levels →₀ ℤ) :
    mapTwo _ (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c₂ Flavour.hat.levels (mapTwo _ v) := by
  have hf : ∀ {R : Type} [CommRing R] (d : G → G → ℤ → R) (x y : G),
      ∀ i ∈ Flavour.hat.levels, {k | k ∈ Flavour.hat.levels ∧ d x y (i - k) ≠ 0}.Finite :=
    fun _ _ _ _ _ => (Set.finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    simp [levelDifferential_single_apply (hf c),
      levelDifferential_single_apply (hf c₂), hc]

/-- For finitely many generators and coefficients that reduce, every hat class has exactly one
reduction. -/
theorem existsUnique_isModTwoReduction_hat [Finite G] {c : G → G → ℤ → ℤ}
    {c₂ : G → G → ℤ → ZMod 2} (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (a : levelHomology c Flavour.hat.levels) :
    ∃! g : levelHomology c₂ Flavour.hat.levels, IsModTwoReduction a g := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_lowerLevel_hat c) a
  have hv₂ : levelDifferential c₂ Flavour.hat.levels (mapTwo _ v) = 0 := by
    rw [← mapTwo_levelDifferential hc, hv, map_zero]
  refine ⟨cycleClass (commute_lowerLevel_hat c₂) (mapTwo _ v) hv₂,
    ⟨⟨_, (mem_stableCycles (commute_lowerLevel_hat c)).2 hv⟩,
      ⟨_, (mem_stableCycles (commute_lowerLevel_hat c₂)).2 hv₂⟩, rfl, by simp, rfl⟩, ?_⟩
  rintro g ⟨⟨v', hv'⟩, ⟨w, hw⟩, he, hvw, rfl⟩
  obtain ⟨v', rfl⟩ := (Module.AEval'.of _).surjective v'
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  obtain rfl : w = mapTwo _ v' := hvw
  have hb : Module.AEval'.of _ v' - Module.AEval'.of _ v ∈ Submodule.span ℤ[X]
      (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels) ''
        (LinearMap.range (levelDifferential c Flavour.hat.levels) : Set _)) := by
    have h0 := (Submodule.Quotient.eq _).1 he
    exact h0
  rw [← map_sub] at hb
  obtain ⟨u, hu⟩ := (mem_span_range (commute_lowerLevel_hat c)).1 hb
  exact cycleClass_eq (commute_lowerLevel_hat c₂)
    (hv := (mem_stableCycles (commute_lowerLevel_hat c₂)).1 hw) (hw := hv₂)
    ⟨mapTwo _ u, by rw [← mapTwo_levelDifferential hc, hu, map_sub]⟩

end Hat

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {or : D.Orientations}
  {J : D.StructurePath} {G : Set D.Generator}

/-- The signed counts between the generators in `G` reduce to the counts modulo two. -/
def CountsReduce (or : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) : Prop :=
  ∀ (x y : G) (n : ℤ),
    ((AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) n : ℤ) :
          ZMod 2) =
      levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) y.1 n

/-- With finitely many generators and counts that reduce, every class has exactly one
reduction. -/
theorem existsUnique_reducesModTwo [Finite G] (h : CountsReduce or J G)
    (c : D.integralHomology or J Flavour.hat G) :
    ∃! e : D.homology J Flavour.hat G, AnalyticDiagram.ReducesModTwo c e :=
  existsUnique_isModTwoReduction_hat h c

/-- Zero reduces to zero. -/
theorem reducesModTwo_zero :
    AnalyticDiagram.ReducesModTwo (0 : D.integralHomology or J Flavour.hat G)
      (0 : D.homology J Flavour.hat G) :=
  ⟨0, 0, rfl, by simp, rfl⟩

/-- Reductions add. -/
theorem reducesModTwo_add {c c' : D.integralHomology or J Flavour.hat G}
    {e e' : D.homology J Flavour.hat G} (h : AnalyticDiagram.ReducesModTwo c e)
    (h' : AnalyticDiagram.ReducesModTwo c' e') :
    AnalyticDiagram.ReducesModTwo (c + c') (e + e') := by
  obtain ⟨v, w, rfl, hw, rfl⟩ := h
  obtain ⟨v', w', rfl, hw', rfl⟩ := h'
  refine ⟨v + v', w + w', rfl, ?_, rfl⟩
  simp only [Submodule.coe_add, map_add, hw, hw']
  exact (map_add (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))) _ _).symm

/-- A class that has a reduction has twice itself reducing to zero. -/
theorem reducesModTwo_add_self {c : D.integralHomology or J Flavour.hat G}
    {e : D.homology J Flavour.hat G} (h : AnalyticDiagram.ReducesModTwo c e) :
    AnalyticDiagram.ReducesModTwo (c + c) (0 : D.homology J Flavour.hat G) := by
  have h2 := reducesModTwo_add h h
  rwa [show e + e = 0 by
    rw [← two_smul ((ZMod 2)[X]) e, show (2 : (ZMod 2)[X]) = 0 from CharTwo.two_eq_zero,
      zero_smul]] at h2

/-- Non-example: zero reduces to no nonzero class, so a class with a nonzero reduction is not
zero. -/
theorem ne_zero_of_reducesModTwo [Finite G] (h : CountsReduce or J G)
    {c : D.integralHomology or J Flavour.hat G} {e : D.homology J Flavour.hat G}
    (hc : AnalyticDiagram.ReducesModTwo c e) (he : e ≠ 0) : c ≠ 0 := by
  rintro rfl
  exact he ((existsUnique_reducesModTwo h 0).unique hc reducesModTwo_zero)

/-- A diagram of genus zero has no rigid disks, so its counts reduce. -/
theorem count_eq_zero_of_genus (hD : D.genus = 0) (x y : D.Generator) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J x.1 y.1
        (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) n = 0 ∧
      levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J
        (x : D.SymProduct) y n = 0 := by
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      (m : ℕ), m = 0 → ∀ (a b : Fin m → Set S) (u v : SymmetricProductSpace S m)
      (φ : WhitneyClass (torus a) (torus b) u v),
      ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 := by
    rintro S _ _ _ _ _ rfl a b u v φ h
    have := SphereDiagram.subsingleton_symmetricProduct S
    exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
  constructor
  · unfold AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key D.Surface _ (by omega) _ _ _ _ φ ((h.1 1).2 rfl)
  · unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        key D.Surface _ (by omega) _ _ _ _ φ h.1

/-- The counts of a diagram of genus zero reduce. -/
theorem countsReduce_of_genus (hD : D.genus = 0) : CountsReduce or J G := fun x y n => by
  rw [(count_eq_zero_of_genus (or := or) hD x.1 y.1 n).1,
    (count_eq_zero_of_genus (or := or) hD x.1 y.1 n).2,
    Int.cast_zero]

/-- Example on the three-sphere: for some orientations and every path the generator of the diagram
of genus zero reduces to a class that is not zero and to that alone, and its double reduces to
zero and not to that class. -/
theorem exists_reducesModTwo_sphereDiagram :
    ∃ or : SphereDiagram.analyticDiagram.Orientations,
      ∀ J : SphereDiagram.analyticDiagram.StructurePath,
        ∃ (c : SphereDiagram.analyticDiagram.integralHomology or J Flavour.hat Set.univ)
          (e : SphereDiagram.analyticDiagram.homology J Flavour.hat Set.univ),
          AnalyticDiagram.ReducesModTwo c e ∧ e ≠ 0 ∧
            (∀ e', AnalyticDiagram.ReducesModTwo c e' → e' = e) ∧
            AnalyticDiagram.ReducesModTwo (c + c)
              (0 : SphereDiagram.analyticDiagram.homology J Flavour.hat Set.univ) ∧
            ¬ AnalyticDiagram.ReducesModTwo (c + c) e := by
  obtain ⟨or⟩ : Nonempty SphereDiagram.analyticDiagram.Orientations :=
    PointOrientation.nonempty_coherentOrientation_zeroDim
      (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl _ _ _
  refine ⟨or, fun J => ?_⟩
  have hS : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let x₀ : SphereDiagram.analyticDiagram.Generator :=
    ⟨SymmetricProductSpace.mk fun k => k.elim0,
      ⟨fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩,
      fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩
  have : Subsingleton SphereDiagram.analyticDiagram.Generator :=
    ⟨fun _ _ => Subtype.ext (hS.elim _ _)⟩
  let p : ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator) × Flavour.hat.levels :=
    (⟨x₀, trivial⟩, ⟨0, rfl⟩)
  have gen : ∀ {G' : Type} (q : G' × Flavour.hat.levels) (c₁ : G' → G' → ℤ → ℤ)
      (c₂ : G' → G' → ℤ → ZMod 2), (∀ x y n, c₁ x y n = 0 ∧ c₂ x y n = 0) →
      ∃ (a : levelHomology c₁ Flavour.hat.levels) (g : levelHomology c₂ Flavour.hat.levels),
        IsModTwoReduction a g ∧ g ≠ 0 := by
    intro G' q c₁ c₂ h
    have h1 : levelDifferential c₁ Flavour.hat.levels = 0 :=
      Finsupp.lhom_ext fun p r => by simp [levelDifferential, h]
    have h2 : levelDifferential c₂ Flavour.hat.levels = 0 :=
      Finsupp.lhom_ext fun p r => by simp [levelDifferential, h]
    refine ⟨PolynomialHomology.cycleClass (commute_lowerLevel_hat c₁) (Finsupp.single q 1)
        (by simp [h1]),
      PolynomialHomology.cycleClass (commute_lowerLevel_hat c₂) (Finsupp.single q 1)
        (by simp [h2]),
      ⟨⟨_, (PolynomialHomology.mem_stableCycles (commute_lowerLevel_hat c₁)).2 (by simp [h1])⟩,
        ⟨_, (PolynomialHomology.mem_stableCycles (commute_lowerLevel_hat c₂)).2 (by simp [h2])⟩,
        rfl, by simp, rfl⟩, fun h0 => ?_⟩
    obtain ⟨u, hu⟩ := (PolynomialHomology.cycleClass_eq_zero _).1 h0
    rw [h2, LinearMap.zero_apply, eq_comm, Finsupp.single_eq_zero] at hu
    exact one_ne_zero hu
  obtain ⟨c, e, hce, he⟩ := gen p _ _ fun x y n => count_eq_zero_of_genus rfl x.1 y.1 n
  have hred : CountsReduce or J (Set.univ : Set SphereDiagram.analyticDiagram.Generator) :=
    countsReduce_of_genus rfl
  refine ⟨c, e, hce, he, fun e' h' => (existsUnique_reducesModTwo hred c).unique h' hce,
    reducesModTwo_add_self hce, fun h2 => he ?_⟩
  exact (existsUnique_reducesModTwo hred (c + c)).unique h2 (reducesModTwo_add_self hce)

/-- A class and its negative have the same reductions. -/
theorem isModTwoReduction_negation {G' : Type*} {c : G' → G' → ℤ → ℤ} {c₂ : G' → G' → ℤ → ZMod 2}
    {L : Set ℤ} {h : levelHomology c L} {g : levelHomology c₂ L} (hg : IsModTwoReduction h g) :
    IsModTwoReduction (-h) g := by
  obtain ⟨v, w, rfl, hw, rfl⟩ := hg
  refine ⟨-v, w, rfl, hw.trans (Finsupp.ext fun p => ?_), rfl⟩
  simp [ZMod.neg_eq_self_mod_two]

/-- Once the counts reduce and a homogeneous generator exists and is unique up to sign, there is one
reduction of such generators. -/
theorem existsUnique_reduction_isHomogeneousGenerator [Finite G] (h : CountsReduce or J G)
    (hex : ∃ a, D.IsHomogeneousGenerator or J G a)
    (huniq : ∀ a b, D.IsHomogeneousGenerator or J G a → D.IsHomogeneousGenerator or J G b →
      a = b ∨ a = -b) :
    ∃! g : D.homology J Flavour.hat G,
      ∃ a, D.IsHomogeneousGenerator or J G a ∧ AnalyticDiagram.ReducesModTwo a g := by
  obtain ⟨a, ha⟩ := hex
  obtain ⟨g, hg, hguniq⟩ := existsUnique_reducesModTwo h a
  refine ⟨g, ⟨a, ha, hg⟩, fun g' ⟨b, hb, hg'⟩ => hguniq g' ?_⟩
  rcases huniq a b ha hb with h | h
  · exact h ▸ hg'
  · exact h ▸ isModTwoReduction_negation hg'

end ContactCurves.CobordismReduction
