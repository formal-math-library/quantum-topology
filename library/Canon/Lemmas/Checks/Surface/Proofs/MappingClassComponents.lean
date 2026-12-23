/-
The mapping class group of a surface as the set of path components of its diffeomorphism group.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Topology.IsotopyHomeomorph

/-!
# The mapping class group as `π₀(Diff⁺(S))`

Birman and Brendle (p. 6) give the group `Diff⁺(S)` of a surface `S` the compact-open topology and
define the mapping class group of `S` as the set `π₀(Diff⁺(S))` of its path components.
`Surface.Mod` is a quotient by smooth isotopy instead.  Here the two are shown to agree: a path of
diffeomorphisms for the compact-open topology, which need not be smooth in any sense, can be
replaced by a smooth isotopy.

## Main definition

* `Checks.MappingClassComponents.diffeoSpace o P`: the group `Diff⁺(S)` as a space of maps with the
  compact-open topology.

## Main results

* `Checks.MappingClassComponents.joined_of_mk_eq_mk`: on every manifold, diffeomorphisms with one
  mapping class lie in one path component.
* `Checks.MappingClassComponents.exists_equiv_zerothHomotopy`: for a surface of genus `g` with `n`
  punctures and negative Euler characteristic, `Surface.Mod` is `π₀(Diff⁺(S))`.
* `Checks.MappingClassComponents.exists_equiv_zerothHomotopy_closed`: the same for every closed
  surface, the sphere and the torus included.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.MappingClassComponents

open Surface

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The orientation-preserving diffeomorphisms of `S` that fix the boundary and preserve the set
`P`, as a subspace of the space of continuous maps with the compact-open topology. -/
def diffeoSpace : Set C(S, S) :=
  {F | ∃ f ∈ diffeoGroup o P, (f : C(S, S)) = F}

variable {o P}

/-- A diffeomorphism as a point of the space of diffeomorphisms. -/
def point (f : diffeoGroup o P) : diffeoSpace o P :=
  ⟨((f : S ≃ₜ S) : C(S, S)), f, f.2, rfl⟩

/-- Every point of the space of diffeomorphisms is a diffeomorphism. -/
theorem exists_point_eq (F : diffeoSpace o P) : ∃ f : diffeoGroup o P, point f = F := by
  obtain ⟨F, f, hf, rfl⟩ := F
  exact ⟨⟨f, hf⟩, rfl⟩

/-- Diffeomorphisms with the same mapping class lie in one path component. -/
theorem joined_of_mk_eq_mk {f h : diffeoGroup o P}
    (hfh : (QuotientGroup.mk f : Surface.Mod o P) = QuotientGroup.mk h) :
    Joined (point f) (point h) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 hfh
  let G : C(unitInterval × S, S) := ⟨fun q => F q.1 q.2,
    hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨⟨⟨fun t => ⟨G.curry t, F t, hF t, ContinuousMap.ext fun x => rfl⟩,
    G.curry.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
  · exact Subtype.ext (ContinuousMap.ext fun x => by simp [G, point, h0])
  · exact Subtype.ext (ContinuousMap.ext fun x => by simp [G, point, h1])

/-- Diffeomorphisms in one path component are homotopic. -/
theorem homotopic_of_joined [LocallyCompactSpace S] {f h : diffeoGroup o P}
    (hfh : Joined (point f) (point h)) :
    ((f : S ≃ₜ S) : C(S, S)).Homotopic ((h : S ≃ₜ S) : C(S, S)) := by
  obtain ⟨γ⟩ := hfh
  let G : C(unitInterval, C(S, S)) := ⟨fun t => (γ t : C(S, S)), by fun_prop⟩
  refine ⟨⟨G.uncurry, fun x => ?_, fun x => ?_⟩⟩
  · exact congrArg (fun F : diffeoSpace o P => (F : C(S, S)) x) γ.source
  · exact congrArg (fun F : diffeoSpace o P => (F : C(S, S)) x) γ.target

/-- Diffeomorphisms in one path component are isotopic through diffeomorphisms. -/
theorem isotopicThrough_of_joined [LocallyCompactSpace S] {f h : diffeoGroup o P}
    (hfh : Joined (point f) (point h)) :
    Homeomorph.IsotopicThrough (diffeoGroup o P) (f : S ≃ₜ S) (h : S ≃ₜ S) := by
  obtain ⟨γ⟩ := hfh
  let G : C(unitInterval, C(S, S)) := ⟨fun t => (γ t : C(S, S)), by fun_prop⟩
  refine Homeomorph.isotopicThrough_iff.2 ⟨G.uncurry, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · exact congrArg (fun F : diffeoSpace o P => (F : C(S, S)) x) γ.source
  · exact congrArg (fun F : diffeoSpace o P => (F : C(S, S)) x) γ.target
  · obtain ⟨k, hk, hkγ⟩ := (γ t).2
    exact ⟨k, hk, fun x => DFunLike.congr_fun hkγ x⟩

/-- If diffeomorphisms in one path component have one mapping class, then the mapping class group
is the set of path components. -/
theorem exists_equiv_of_forall (h : ∀ f k : diffeoGroup o P, Joined (point f) (point k) →
    (QuotientGroup.mk f : Surface.Mod o P) = QuotientGroup.mk k) :
    ∃ e : Surface.Mod o P ≃ ZerothHomotopy (diffeoSpace o P),
      ∀ f : diffeoGroup o P, e (QuotientGroup.mk f) = Quotient.mk _ (point f) := by
  let e : Surface.Mod o P → ZerothHomotopy (diffeoSpace o P) := fun c =>
    Quotient.mk _ (point (Quotient.out c))
  have he : ∀ f : diffeoGroup o P, e (QuotientGroup.mk f) = Quotient.mk _ (point f) := fun f =>
    Quotient.sound (joined_of_mk_eq_mk (QuotientGroup.out_eq' _))
  refine ⟨Equiv.ofBijective e ⟨fun a b hab => ?_, fun c => ?_⟩, he⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective b
    rw [he, he] at hab
    exact h f k (Quotient.exact hab)
  · obtain ⟨F, rfl⟩ := Quotient.mk_surjective c
    obtain ⟨f, rfl⟩ := exists_point_eq F
    exact ⟨QuotientGroup.mk f, he f⟩

end Manifold

section Surface

variable {g n : ℕ}

/-- **The mapping class group is `π₀(Diff⁺(S))`** for a surface `S` of genus `g` with `n` punctures
whose Euler characteristic is negative. -/
theorem exists_equiv_zerothHomotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] (o : Manifold.Orientation I S) (hS : IsOfType S g 0 n)
    (hgn : 2 < 2 * g + n) :
    ∃ e : Surface.Mod o (∅ : Set S) ≃ ZerothHomotopy (diffeoSpace o (∅ : Set S)),
      ∀ f : diffeoGroup o (∅ : Set S), e (QuotientGroup.mk f) = Quotient.mk _ (point f) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H S
  exact exists_equiv_of_forall fun f k hfk =>
    hS.mk_eq_mk_of_homotopic hgn (homotopic_of_joined hfk)

/-- **The mapping class group of a closed surface is `π₀(Diff⁺(S))`**, in every genus. -/
theorem exists_equiv_zerothHomotopy_closed {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {S : Type} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    (o : Manifold.Orientation I S) (hS : IsOfType S g 0 0) :
    ∃ e : Surface.Mod o (∅ : Set S) ≃ ZerothHomotopy (diffeoSpace o (∅ : Set S)),
      ∀ f : diffeoGroup o (∅ : Set S), e (QuotientGroup.mk f) = Quotient.mk _ (point f) := by
  have := hS.t2Space
  have := hS.compactSpace
  -- the surface with charts in the plane
  let X := Manifold.OverVectorSpace I S
  let Φ : X ≃ₘ^∞⟮𝓡 2, I⟯ S := (Manifold.OverVectorSpace.diffeomorph I S ∞).symm
  let o' := o.comap Φ (Φ.contMDiff.of_le (n := ∞) (by simp)) fun x =>
    (Φ.mfderivToContinuousLinearEquiv (n := ∞) (by simp) x).bijective
  have hΦ : o'.Preserves o Φ := Manifold.Orientation.preserves_comap o _ _ _
  let Sg : ClosedOriented X g := ⟨o', hS.of_homeomorph Φ.toHomeomorph.symm⟩
  have hc := preserves_diffeomorph_symm Φ hΦ
  refine exists_equiv_of_forall fun f k hfk => (modCongr Φ.symm hc).injective ?_
  have h := (Homeomorph.IsotopicThrough.refl (inv_mem f.2)).mul (isotopicThrough_of_joined hfk).symm
  rw [inv_mul_cancel] at h
  have h' := h.conj_homeomorph (G' := ⊤) Φ.toHomeomorph.symm fun _ _ => Subgroup.mem_top _
  rw [modCongr_mk, modCongr_mk, QuotientGroup.eq, ← map_inv, ← map_mul]
  refine Sg.smoothIsotopicThrough_one (Subtype.property _) fun _ => ?_
  convert h' using 1
  · exact Homeomorph.ext fun _ => rfl
  · exact Homeomorph.ext fun x => (Φ.symm_apply_apply x).symm

end Surface

end Checks.MappingClassComponents
