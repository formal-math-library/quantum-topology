/-
Calculus of the maps induced on the homology of complexes on generators and levels.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching

/-!
# Maps induced on homology

Induced maps compose and are determined by the map of complexes.  A change of the set of
generators by an equality of sets gives the isomorphism induced by the matching of each generator
with itself.

## Main definitions

* `FloerAnalysis.homologyCongr`: the isomorphism of an equality of sets of generators.

## Main results

* `FloerAnalysis.InducesOnHomology.comp`, `FloerAnalysis.InducesOnHomology.unique`,
  `FloerAnalysis.exists_inducesOnHomology`.
* `FloerAnalysis.inducesOnHomology_homologyCongr`: what induces that isomorphism.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ} {cG : G → G → ℤ → R}
  {cG' : G' → G' → ℤ → R} {cG'' : G'' → G'' → ℤ → R}

/-- The identity induces the identity. -/
theorem InducesOnHomology.id :
    InducesOnHomology (cG := cG) (cG' := cG) (L := L) LinearMap.id LinearMap.id :=
  ⟨rfl, rfl, fun _ hv => ⟨hv, rfl⟩⟩

/-- The composite of two maps induces the composite of what they induce. -/
theorem InducesOnHomology.comp {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {f' : (G' × L →₀ R) →ₗ[R] (G'' × L →₀ R)} {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    {m' : levelHomology cG' L →ₗ[R[X]] levelHomology cG'' L}
    (h' : InducesOnHomology f' m') (h : InducesOnHomology f m) :
    InducesOnHomology (f' ∘ₗ f) (m' ∘ₗ m) := by
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [LinearMap.comp_assoc, h.1, ← LinearMap.comp_assoc, h'.1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, h.2.1, ← LinearMap.comp_assoc, h'.2.1, LinearMap.comp_assoc]
  obtain ⟨hfv, e⟩ := h.2.2 v hv
  obtain ⟨hf'v, e'⟩ := h'.2.2 (f v) hfv
  exact ⟨hf'v, (congrArg m' e).trans e'⟩

/-- A map of complexes induces at most one map. -/
theorem InducesOnHomology.unique {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m m' : levelHomology cG L →ₗ[R[X]] levelHomology cG' L} (h : InducesOnHomology f m)
    (h' : InducesOnHomology f m') : m = m' := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
  obtain ⟨_, e⟩ := h.2.2 v hb
  obtain ⟨_, e'⟩ := h'.2.2 v hb
  exact e.trans e'.symm

/-- A map given by coefficients after a relabelling of the generators is given by the relabelled
coefficients. -/
theorem levelMap_comp_mapDomain (c : G' → G'' → ℤ → R) (e : G → G') (L : Set ℤ) :
    levelMap c L ∘ₗ Finsupp.lmapDomain R R (Prod.map e _root_.id : G × L → G' × L) =
      levelMap (fun x z => c (e x) z) L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp [levelMap, Finsupp.linearCombination_single]

/-- A linear map carrying `U` to `U'` and `δ` to `δ'` gives a map of the homologies over the
polynomials that carries the class of a cycle to that of its image. -/
theorem exists_polynomialHomology_map {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] {U δ : Module.End R V} {U' δ' : Module.End R V'}
    (f : V →ₗ[R] V') (hU : ∀ v, f (U v) = U' (f v)) (hδ : ∀ v, f (δ v) = δ' (f v)) :
    ∃ m : polynomialHomology U δ →ₗ[R[X]] polynomialHomology U' δ',
      ∀ v (hv : Module.AEval'.of U v ∈ stableCycles U δ),
        ∃ hfv : Module.AEval'.of U' (f v) ∈ stableCycles U' δ',
          m (Submodule.Quotient.mk ⟨_, hv⟩) = Submodule.Quotient.mk ⟨_, hfv⟩ := by
  let g : Module.AEval' U →ₗ[R[X]] Module.AEval' U' :=
    LinearMap.ofAEval U ((Module.AEval'.of U').toLinearMap ∘ₗ f) fun v => by
      simp [hU, Module.AEval'.X_smul_of]
  have hg : ∀ v, g (Module.AEval'.of U v) = Module.AEval'.of U' (f v) := fun v => rfl
  have hcyc : ∀ w ∈ stableCycles U δ, g w ∈ stableCycles U' δ' := by
    intro w hw P
    obtain ⟨v, hv⟩ := (Module.AEval'.of U).surjective (P • w)
    have h0 : δ v = 0 := by
      have h := hw P
      rwa [← hv, LinearEquiv.symm_apply_apply] at h
    rw [← map_smul, ← hv, hg, LinearEquiv.symm_apply_apply, ← hδ, h0, map_zero]
  have hbd : Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set V)) ≤
      (Submodule.span R[X] (Module.AEval'.of U' '' (LinearMap.range δ' : Set V'))).comap g := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨_, ⟨f u, rfl⟩, ?_⟩
    rw [hg, hδ]
  exact ⟨Submodule.mapQ _ _ ((g.domRestrict _).codRestrict _ fun w => hcyc w.1 w.2)
    fun w hw => hbd hw, fun v hv => ⟨hcyc _ hv, rfl⟩⟩

/-- **Every chain map that commutes with `U` induces a map.** -/
theorem exists_inducesOnHomology {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    (hδ : f ∘ₗ levelDifferential cG L = levelDifferential cG' L ∘ₗ f)
    (hU : f ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ f) :
    ∃ m, InducesOnHomology (cG := cG) (cG' := cG') f m := by
  obtain ⟨m, hm⟩ := exists_polynomialHomology_map (U := lowerLevel R G L)
    (U' := lowerLevel R G' L) (δ := levelDifferential cG L) (δ' := levelDifferential cG' L) f
    (fun v => LinearMap.congr_fun hU v) (fun v => LinearMap.congr_fun hδ v)
  exact ⟨m, hδ, hU, hm⟩

section Congr

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (J : D.StructurePath) (f : Flavour)

/-- The isomorphism of homologies given by an equality of sets of generators. -/
def homologyCongr {A A' : Set D.Generator} (h : A = A') :
    D.homology J f A ≃ₗ[(ZMod 2)[X]] D.homology J f A' := by
  subst h
  exact LinearEquiv.refl _ _

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The identity carries an unordered tuple to itself and to nothing else. -/
theorem carries_id_iff {S : Type*} [TopologicalSpace S] {n : ℕ}
    (x y : SymmetricProductSpace S n) : Carries id x y ↔ y = x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine ⟨fun h => Carries.unique h ⟨p, Equiv.refl _, rfl, rfl⟩, ?_⟩
  rintro rfl
  exact ⟨p, Equiv.refl _, rfl, rfl⟩

/-- The isomorphism of an equality of sets of generators is induced by matching each generator
with itself. -/
theorem inducesOnHomology_homologyCongr {A A' : Set D.Generator} (h : A = A') :
    InducesOnHomology (levelMap (pointCoefficient fun (x : A) (y : A') => Carries id x.1.1 y.1.1)
      f.levels) (homologyCongr D J f h).toLinearMap := by
  subst h
  rw [levelMap_pointCoefficient_equiv (Equiv.refl A)
      (r := fun (x y : A) => Carries id x.1.1 y.1.1) fun x y =>
      (carries_id_iff _ _).trans ⟨fun e => Subtype.ext (Subtype.ext e), fun e => by rw [e]; rfl⟩]
  have : Prod.map (Equiv.refl A) (_root_.id : f.levels → f.levels) = _root_.id :=
    funext fun p => rfl
  rw [this, Finsupp.lmapDomain_id]
  exact InducesOnHomology.id

/-- Coefficients after the matching of each generator with itself, for equal sets of generators,
are the coefficients. -/
theorem levelMap_comp_carriesId {A A' : Set D.Generator} (h : A = A') (L : Set ℤ)
    (c : A' → G'' → ℤ → ZMod 2) :
    levelMap c L ∘ₗ
        levelMap (pointCoefficient fun (x : A) (y : A') => Carries id x.1.1 y.1.1) L =
      levelMap (fun (x : A) z => c ⟨x.1, h ▸ x.2⟩ z) L := by
  subst h
  rw [levelMap_pointCoefficient_equiv (Equiv.refl A)
      (r := fun (x y : A) => Carries id x.1.1 y.1.1) fun x y =>
      (carries_id_iff _ _).trans ⟨fun e => Subtype.ext (Subtype.ext e), fun e => by rw [e]; rfl⟩,
    levelMap_comp_mapDomain]
  rfl

/-- An induced map read along equalities of sets of generators is induced by the same
coefficients. -/
theorem InducesOnHomology.congr_sets {M' : Type*} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {D' : AnalyticDiagram o'} {J' : D'.StructurePath}
    {A B : Set D.Generator} {A' B' : Set D'.Generator} (h : A = B) (h' : A' = B')
    {c : A → A' → ℤ → ZMod 2} {m : D.homology J f A →ₗ[(ZMod 2)[X]] D'.homology J' f A'}
    (hm : InducesOnHomology (levelMap c f.levels) m) (c₂ : B → B' → ℤ → ZMod 2)
    (hc : ∀ x y n, c₂ ⟨x.1, h ▸ x.2⟩ ⟨y.1, h' ▸ y.2⟩ n = c x y n) :
    InducesOnHomology (levelMap c₂ f.levels)
      ((homologyCongr D' J' f h').toLinearMap ∘ₗ m ∘ₗ
        (homologyCongr D J f h).symm.toLinearMap) := by
  subst h h'
  obtain rfl : c₂ = c := funext fun x => funext fun y => funext fun n => hc x y n
  exact hm

end Congr

end FloerAnalysis

end
