/-
Tests of the maps of Floer groups that signed relations of generators induce.
-/
import Canon.FloerAnalysis.Naturality.LevelMap.Sanity
import Canon.Models.FloerApplications.ContactIndependence.SignedMatching
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FurtherNotions.SignedEdges.MixedSigns
import Mathlib.Tactic

/-!
# Tests for `FarFloer.ContactIndependence.IsInducedBySignedRelation`

* A pair has its sign at one level and nothing between different levels; two pairs with the same
  first point may have different signs.  The map is that of the chains which sends a generator to
  the sum of all related ones at its level, each with the sign of the pair.
* Values: a generator matched with itself, with one sign, gives this multiple of the identity, and
  no relation gives zero.
* On the three-sphere no signed relation gives twice the identity.  On `S² × S¹` the matching with
  different signs at the two generators is no multiple of the identity, and the relation of each
  with both, with one pair of sign minus one, squares to twice the identity.
* The opposite signs give the negative.  The map of a correspondence followed by that of another
  relation belongs to the composite, with the products of the signs.
-/

noncomputable section

namespace FarFloer.ContactIndependence.SignedRelationSanity

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

/-- Where the differential vanishes, two maps that induce the same map of homology agree. -/
private theorem eq_of_inducesOnHomology {G : Type*} {c₀ : G → G → ℤ → ℤ} {L : Set ℤ}
    (hd : levelDifferential c₀ L = 0) {F F' : (G × L →₀ ℤ) →ₗ[ℤ] (G × L →₀ ℤ)}
    {m : levelHomology c₀ L →ₗ[ℤ[X]] levelHomology c₀ L} (h : InducesOnHomology F m)
    (h' : InducesOnHomology F' m) : F = F' := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨hv₁, e₁⟩ := h.2.2 v fun P => LinearMap.congr_fun hd _
  obtain ⟨hv₂, e₂⟩ := h'.2.2 v fun P => LinearMap.congr_fun hd _
  have e := (Submodule.Quotient.eq _).1 (e₁.symm.trans e₂)
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub] at e
  erw [hd] at e
  simpa only [LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero,
    Submodule.span_singleton_eq_bot.2, Submodule.mem_bot, sub_eq_zero,
    EmbeddingLike.apply_eq_iff_eq] using e

/-- Values: a related pair has its sign at level difference zero and nothing at others, another pair
has nothing. -/
theorem signedPointCoefficient_values :
    signedPointCoefficient (fun _ _ : Unit => True) (fun _ _ => -1) () () 0 = -1 ∧
      signedPointCoefficient (fun _ _ : Unit => True) (fun _ _ => -1) () () 1 = 0 ∧
      signedPointCoefficient (fun _ _ : Unit => False) (fun _ _ => 1) () () 0 = 0 := by
  simp [signedPointCoefficient]

/-- A point that is related to two others has a sign with each of them: here these are opposite. -/
theorem signedPointCoefficient_pairs :
    signedPointCoefficient (fun (_ : Unit) (_ : ℤˣ) => True) (fun _ y => y) () 1 0 = 1 ∧
      signedPointCoefficient (fun (_ : Unit) (_ : ℤˣ) => True) (fun _ y => y) () (-1) 0 = -1 := by
  simp [signedPointCoefficient]

/-- The map of chains: it sends a generator to the sum of all related ones at the same level, each
with the sign of the pair. -/
theorem levelMap_single {G G' : Type*} {L : Set ℤ} (r : G → G' → Prop) (ε : G → G' → ℤˣ) (x : G)
    (i : L) : levelMap (signedPointCoefficient r ε) L (Finsupp.single (x, i) 1) =
      ∑ᶠ (y : G') (_ : r x y), Finsupp.single (y, i) (ε x y : ℤ) := by
  classical
  have hinj : Function.Injective fun y : G' => (y, i) := fun _ _ h => congrArg Prod.fst h
  rw [levelMap, Finsupp.linearCombination_single, one_smul, ← finsum_mem_univ,
    finsum_mem_inter_support_eq _ _ (range fun y : G' => (y, i)) ?_, finsum_mem_range hinj]
  · refine finsum_congr fun y => ?_
    by_cases h : r x y <;> simp [signedPointCoefficient, h]
  · rw [univ_inter, eq_comm, inter_eq_right]
    rintro ⟨y, j⟩ h
    refine ⟨y, Prod.ext rfl (Subtype.ext ?_)⟩
    by_contra hij
    exact h (by
      rw [Finsupp.single_eq_zero, signedPointCoefficient, if_neg]
      exact fun h' => hij (sub_eq_zero.1 h'.1))

variable {X : BasedThreeManifold} {D D' D'' : AnalyticDiagram X.orientation} {o : D.Orientations}
  {o' : D'.Orientations} {o'' : D''.Orientations} {J : D.StructurePath} {J' : D'.StructurePath}
  {J'' : D''.StructurePath} {f : Flavour} {G : Set D.Generator} {G' : Set D'.Generator}
  {G'' : Set D''.Generator} {r : D.SymProduct → D'.SymProduct → Prop}
  {ε : D.Generator → D'.Generator → ℤˣ}

/-- So `m` is induced by the relation where it is induced by the map of chains that sends `[x, i]`
to the sum of the `ε x y [y, i]` over the generators `y` that are related to `x`. -/
theorem isInducedBySignedRelation_iff {F : (G × f.levels →₀ ℤ) →ₗ[ℤ] (G' × f.levels →₀ ℤ)}
    (hF : ∀ x i, F (Finsupp.single (x, i) 1) =
      ∑ᶠ (y : G') (_ : r x.1.1 y.1.1), Finsupp.single (y, i) (ε x.1 y.1 : ℤ))
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') :
    IsInducedBySignedRelation r ε o o' f J J' G G' m ↔ InducesOnHomology F m := by
  obtain rfl : levelMap (signedPointCoefficient (fun (x : G) (y : G') => r x.1.1 y.1.1)
      fun x y => ε x.1 y.1) f.levels = F := Finsupp.lhom_ext fun ⟨x, i⟩ c => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul, hF, levelMap_single]
  rfl

/-- Value: each generator matched with itself with the sign `u` gives `u` times the identity, and
that alone. -/
theorem isInducedBySignedRelation_eq_iff (u : ℤˣ)
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D.integralHomology o J f G) :
    IsInducedBySignedRelation (fun x y => x = y) (fun _ _ => u) o o f J J G G m ↔
      m = (u : ℤ) • LinearMap.id := by
  rw [isInducedBySignedRelation_iff (F := (u : ℤ) • LinearMap.id) fun x i => ?_]
  · exact ⟨fun hm => hm.unique (ScalarMaps.inducesOnHomology_smul_id _),
      fun hm => hm ▸ ScalarMaps.inducesOnHomology_smul_id _⟩
  · refine Eq.trans ?_ (finsum_eq_single _ x fun y hy => ?_).symm
    · simp
    · have hxy : x.1.1 ≠ y.1.1 := fun h => hy (Subtype.ext (Subtype.ext h)).symm
      simp [hxy]

/-- Value: where no generators are related the map is zero. -/
theorem isInducedBySignedRelation_false_iff
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') :
    IsInducedBySignedRelation (fun _ _ => False) ε o o' f J J' G G' m ↔ m = 0 := by
  rw [isInducedBySignedRelation_iff (F := 0) fun x i => by simp]
  exact ⟨fun hm => hm.unique LevelMapSanity.inducesOnHomology_zero,
    fun hm => hm ▸ LevelMapSanity.inducesOnHomology_zero⟩

/-- The opposite signs give the negative map. -/
theorem isInducedBySignedRelation_neg
    {m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'}
    (h : IsInducedBySignedRelation r ε o o' f J J' G G' m) :
    IsInducedBySignedRelation r (fun x y => -ε x y) o o' f J J' G G' (-m) := by
  rw [show -m = ((-1 : ℤ) • LinearMap.id) ∘ₗ m from
    LinearMap.ext fun v => (neg_one_smul ℤ (m v)).symm]
  refine (isInducedBySignedRelation_iff (fun x i => ?_) _).2
    ((ScalarMaps.inducesOnHomology_smul_id (-1)).comp h)
  refine (congrArg ((-1 : ℤ) • LinearMap.id : (G' × f.levels →₀ ℤ) →ₗ[ℤ] _)
    (levelMap_single _ _ x i)).trans ?_
  simp [← finsum_neg_distrib]

/-- **Composition**: where the first relation is a correspondence `φ`, its map followed by that of
another relation belongs to the composite, with the products of the signs. -/
theorem isInducedBySignedRelation_comp {r' : D'.SymProduct → D''.SymProduct → Prop}
    {r'' : D.SymProduct → D''.SymProduct → Prop} {ε' : D'.Generator → D''.Generator → ℤˣ}
    {ε'' : D.Generator → D''.Generator → ℤˣ}
    (φ : G → G') (hr : ∀ x y, r x.1.1 y.1.1 ↔ y = φ x)
    (hr' : ∀ (x : G) (z : G''), r'' x.1.1 z.1.1 ↔ r' (φ x).1.1 z.1.1)
    (hε : ∀ (x : G) (z : G''), ε'' x.1 z.1 = ε x.1 (φ x).1 * ε' (φ x).1 z.1)
    {m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'}
    {m' : D'.integralHomology o' J' f G' →ₗ[ℤ[X]] D''.integralHomology o'' J'' f G''}
    (h : IsInducedBySignedRelation r ε o o' f J J' G G' m)
    (h' : IsInducedBySignedRelation r' ε' o' o'' f J' J'' G' G'' m') :
    IsInducedBySignedRelation r'' ε'' o o'' f J J'' G G'' (m' ∘ₗ m) := by
  classical
  refine (isInducedBySignedRelation_iff (fun x i => ?_) _).2 (InducesOnHomology.comp h' h)
  have h1 : levelMap (signedPointCoefficient (fun (x : G) (y : G') => r x.1.1 y.1.1)
      fun x y => ε x.1 y.1) f.levels (Finsupp.single (x, i) 1) =
        (ε x.1 (φ x).1 : ℤ) • Finsupp.single (φ x, i) 1 := by
    rw [levelMap_single, finsum_eq_single _ (φ x) fun y hy => by simp [hr, hy]]
    simp [hr]
  refine (congrArg _ h1).trans (((levelMap (signedPointCoefficient
    (fun (y : G') (z : G'') => r' y.1.1 z.1.1) fun y z => ε' y.1 z.1) f.levels).map_smul _
      _).trans ?_)
  refine (congrArg ((ε x.1 (φ x).1 : ℤ) • ·) (levelMap_single _ _ (φ x) i)).trans ?_
  rw [smul_finsum]
  refine finsum_congr fun z => ?_
  by_cases hz : r' (φ x).1.1 z.1.1 <;> simp [hr', hz, hε]

open StabilisationExample (base basePath baseSphere) in
/-- Non-example: on the hat group of the three-sphere, at the diagram of genus zero, no relation and
no signs give twice the identity. -/
theorem not_isInducedBySignedRelation_two (s : baseSphere.SpinClass) (o : base.Orientations)
    (r : base.SymProduct → base.SymProduct → Prop)
    (ε : base.Generator → base.Generator → ℤˣ) :
    ¬ IsInducedBySignedRelation (X := baseSphere) (D := base) (D' := base) r ε o o .hat basePath
      basePath (base.spinGenerators s) (base.spinGenerators s) ((2 : ℤ) • LinearMap.id) := by
  classical
  intro h
  have hpoint := SphereDiagram.subsingleton_symmetricProduct base.Surface
  have : Subsingleton (base.spinGenerators s) :=
    ⟨fun _ _ => Subtype.ext (Subtype.ext (hpoint.elim _ _))⟩
  obtain ⟨⟨x⟩, -⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  have hk := ScalarMaps.levelMap_eq_smul (G := base.spinGenerators s) Flavour.hat.levels
    (c := signedPointCoefficient (fun x y => r x.1.1 y.1.1) fun x y => ε x.1 y.1)
    (if r x.1.1 x.1.1 then (ε x.1 x.1 : ℤ) else 0) fun y z n => by
      rw [Subsingleton.elim y x, Subsingleton.elim z x]
      by_cases hn : n = 0 <;> simp [signedPointCoefficient, hn]
  have hd : levelDifferential (fun x y : base.spinGenerators s =>
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ base.lower)
        (range ∘ base.upper) base.basepoint basePath (x.1 : base.SymProduct) y.1.1
        (fun φ O => CoherentOrientation.diskSign o (x := x.1) (y := y.1) basePath φ O))
      Flavour.hat.levels = 0 := Finsupp.lhom_ext fun p c => by
    rw [levelDifferential, Finsupp.linearCombination_single]
    exact (congrArg (c • ·) (finsum_eq_zero_of_forall_eq_zero fun q => Finsupp.single_eq_zero.2
      (ScalarMaps.count_eq_zero (S := base.Surface) _ _ _ _ _ _ _ _))).trans (smul_zero c)
  have e := hk.symm.trans
    (eq_of_inducesOnHomology hd h (ScalarMaps.inducesOnHomology_smul_id 2))
  have h2 := DFunLike.congr_fun (LinearMap.congr_fun e (Finsupp.single (x, ⟨0, rfl⟩) 1))
    (x, ⟨0, rfl⟩)
  rcases Int.units_eq_one_or (ε x.1 x.1) with hε | hε <;> by_cases hr : r x.1.1 x.1.1 <;>
    simp [hε, hr] at h2

/-- Without differentials let each of two generators be related to both, with the sign minus one for
the second and itself alone.  The map then squares to twice the identity. -/
private theorem exists_inducesOnHomology_comp_self {G : Type*} [Fintype G] {L : Set ℤ}
    {r : G → G → Prop} (hr : ∀ x y, r x y) {ε : G → G → ℤˣ} {c : G → G → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = 0) {x y : G} (hxy : x ≠ y) (h : ∀ z, z = x ∨ z = y)
    (hε : ∀ z w, ε z w = -1 ↔ z = y ∧ w = y) :
    ∃ m : levelHomology c L →ₗ[ℤ[X]] levelHomology c L,
      InducesOnHomology (levelMap (signedPointCoefficient r ε) L) m ∧
        m ∘ₗ m = (2 : ℤ) • LinearMap.id := by
  classical
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_signed (L := L) r ε hc hc
  refine ⟨m, hm, (hm.comp hm).unique ?_⟩
  have huniv : (Finset.univ : Finset G) = {x, y} := by
    ext z
    simpa using h z
  have hv : ∀ z w, (signedPointCoefficient r ε z w 0 : ℤ) = if z = y ∧ w = y then -1 else 1 := by
    intro z w
    simp only [signedPointCoefficient, hr, and_self, if_true]
    split_ifs with h'
    · rw [(hε z w).2 h']; rfl
    · rw [(Int.units_eq_one_or (ε z w)).resolve_right fun e => h' ((hε z w).1 e)]; rfl
  convert ScalarMaps.inducesOnHomology_smul_id (G := G) (L := L) (c := c) 2 using 1
  refine Finsupp.lhom_ext fun ⟨z, j⟩ t => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  refine congrArg (t • ·) ?_
  rw [LinearMap.comp_apply, levelMap_signedPointCoefficient_single, map_sum, huniv,
    Finset.sum_pair hxy]
  have hs : ∀ (w : G) (k : ℤ), levelMap (signedPointCoefficient r ε) L (Finsupp.single (w, j) k) =
      k • (Finsupp.single (x, j) (signedPointCoefficient r ε w x 0) +
        Finsupp.single (y, j) (signedPointCoefficient r ε w y 0)) := fun w k => by
    rw [← Finsupp.smul_single_one, map_smul, levelMap_signedPointCoefficient_single, huniv,
      Finset.sum_pair hxy]
  rw [hs, hs]
  simp only [hv]
  refine Eq.trans ?_ (two_smul ℤ (Finsupp.single (z, j) (1 : ℤ))).symm
  rcases h z with rfl | rfl <;>
    simp only [hxy, and_false, false_and, and_self, if_false, if_true, one_smul, neg_one_smul,
      Finsupp.single_neg] <;> abel

section TwoGenerators

open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open FloerTheory.SphereCircleVertex StatementNotions.SphereCircle StatementNotions.StepParity

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **The signs count one by one:** on a diagram of `S² × S¹` with two generators the matching of
each with itself, with different signs at the two, induces a map of the hat group, and this is no
multiple of the identity. -/
theorem exists_isInducedBySignedRelation_ne_smul :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
      (o : D.Orientations) (ε : D.Generator → ℤˣ) (G : Set D.Generator)
      (m : D.integralHomology o J .hat G →ₗ[ℤ[X]] D.integralHomology o J .hat G),
      IsInducedBySignedRelation (fun x y => x = y) (fun x _ => ε x) o o .hat J J G G m ∧
        ∀ k : ℤ, m ≠ k • LinearMap.id := by
  obtain ⟨s, o, ε, m, h⟩ := exists_matching_ne
  exact ⟨based, diagram base, complexPath base, o, ε, (diagram base).spinGenerators s, m, h⟩

/-- **A generator has a sign with each of those related to it:** on the same diagram the relation of
each generator with both, with the sign minus one for one pair alone, induces a map of the hat group
that squares to twice the identity. -/
theorem exists_isInducedBySignedRelation_comp_self :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
      (o : D.Orientations) (ε : D.Generator → D.Generator → ℤˣ) (G : Set D.Generator)
      (m : D.integralHomology o J .hat G →ₗ[ℤ[X]] D.integralHomology o J .hat G),
      Nat.card G = 2 ∧ IsInducedBySignedRelation (fun _ _ => True) ε o o .hat J J G G m ∧
        m ∘ₗ m = (2 : ℤ) • LinearMap.id := by
  classical
  obtain ⟨o, ho⟩ := exists_diskCoefficient_eq_zero
  let ε : (diagram base).Generator → (diagram base).Generator → ℤˣ := fun x y =>
    if x = target base ∧ y = target base then -1 else 1
  have : Finite (diagram base).Generator := AnalyticBridge.finite_generator _
  have : Fintype (Set.univ : Set (diagram base).Generator) := Fintype.ofFinite _
  obtain ⟨m, hm, hsq⟩ := exists_inducesOnHomology_comp_self (L := Flavour.hat.levels)
    (r := fun _ _ : (Set.univ : Set (diagram base).Generator) => True) (fun _ _ => trivial)
    (ε := fun x y => ε x.1 y.1) ho (x := ⟨source base, Set.mem_univ _⟩)
    (y := ⟨target base, Set.mem_univ _⟩) (fun h => source_ne_target base (congrArg Subtype.val h))
    (fun z => (eq_source_or_eq_target base z.1).imp Subtype.ext Subtype.ext)
    fun z w => by simp [ε, Subtype.ext_iff]
  refine ⟨based, diagram base, complexPath base, o, ε, Set.univ, m, ?_, hm, hsq⟩
  rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_two_iff]
  exact ⟨source base, target base, source_ne_target base,
    Set.eq_univ_of_forall fun x => eq_source_or_eq_target base x⟩

end TwoGenerators

end FarFloer.ContactIndependence.SignedRelationSanity

end
