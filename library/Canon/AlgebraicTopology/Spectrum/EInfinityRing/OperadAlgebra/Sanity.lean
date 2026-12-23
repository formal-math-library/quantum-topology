import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.EndOperad
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.TwistedHalfSmash
import Canon.Lemmas.Spectrum.SphereStem
import Canon.Models.ZeroUniverseSpectra

/-!
# The operations on a spectrum: tests

The space `E_X[n]` of `n`-ary operations on a spectrum `X` separates operations: over one linear
isometry the value of an operation at a point depends continuously on it, points are closed when
the levels of `X` are `T₁`, and a family of operations over one isometry that jumps is not
continuous. The continuous maps from a space `T` to `E_X[n]` are the maps of spectra `T ⋉ X^(n) → X`.
-/

universe u

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.EndOperad

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (U) in
/-- The linear isometries `Uⁿ → U`. -/
abbrev Isometries (n : ℕ) : Type u := LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

variable (U) in
/-- The levels of spectra over `U`: its finite-dimensional subspaces. -/
abbrev Levels : IndexingSet U := IndexingSet.univ

variable {X : Spectrum.{u, u} (Levels U)} {n : ℕ}

/-- A set of operations is closed if its preimage in every continuous family of operations with
compact Hausdorff parameters is closed. -/
theorem isClosed_iff {S : Set (X.EndOperad n)} :
    IsClosed S ↔ ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T]
      (h : T → X.EndOperad n) (hc : Continuous fun t => (h t).1),
      (∃ g : TwistedSmashPowerHom ⟨fun t => (h t).1, hc⟩ X.obj X.obj, ∀ t, g.hom t = (h t).2) →
        IsClosed (h ⁻¹' S) := by
  simp only [isClosed_iSup_iff, isClosed_coinduced]

/-- A continuous family of operations with compact Hausdorff parameters is a continuous map to
`E_X[n]`. -/
theorem continuous_of_family {T : Type u} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {ξ : C(T, Isometries U n)} (g : TwistedSmashPowerHom ξ X.obj X.obj) :
    Continuous (Y := X.EndOperad n) fun t => ⟨ξ t, g.hom t⟩ :=
  continuous_iff_isClosed.2 fun _ hS =>
    isClosed_iff.1 hS T (fun t => ⟨ξ t, g.hom t⟩) ξ.continuous ⟨g, fun _ => rfl⟩

/-- **The universal property**: for a compactly generated space `T`, the continuous maps from `T` to
`E_X[n]` are the maps of spectra `T ⋉ X^(n) → X`. The levels of `X` are compactly generated and weak
Hausdorff here, as in the source. -/
theorem continuous_iff_smashFamily [IsUniverse U]
    [∀ V, UCompactlyGeneratedSpace.{u} (X.obj.space V)] [∀ V, WeakHausdorffSpace.{u} (X.obj.space V)]
    {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] {h : T → X.EndOperad n} :
    Continuous h ↔ ∃ (hc : Continuous fun t => (h t).1)
      (θ : SmashFamily ⟨fun t => (h t).1, hc⟩ (fun _ => X.obj) X.obj),
        ∀ t V W hW x, θ.map t V W hW x = (h t).2.map V W hW x :=
  continuous_iff_family

/-- In a continuous family of operations with compact Hausdorff parameters, the values at a point
depend continuously on the parameter as long as the isometry stays the same. -/
theorem continuous_apply_of_family {T : Type u} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {ξ : C(T, Isometries U n)} (g : TwistedSmashPowerHom ξ X.obj X.obj) (f : Isometries U n)
    (V : Fin n → Levels U) (x : ∀ i, X.obj.space (V i)) :
    Continuous fun t : {t : T // ξ t = f} =>
      (g.hom t.1).map V (IndexingSet.imageLevel f V) (by rw [t.2]) x := by
  have : T2Space (Isometries U n) := FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace
  have hcl : IsClosed {t : T | ξ t = f} := isClosed_eq ξ.continuous continuous_const
  have hle : ∀ t ∈ {t : T | ξ t = f},
      (IndexingSet.imageLevel (ξ t) V).1 ≤ (IndexingSet.imageLevel f V).1 := by
    rintro t rfl
    exact le_rfl
  have key := g.continuous_thom {t : T | ξ t = f} hcl.isCompact V (IndexingSet.imageLevel f V) hle
  let j : {t : T // ξ t = f} → OnePoint {p : T × (IndexingSet.imageLevel f V).1 //
      p.1 ∈ {t : T | ξ t = f} ∧ (p.2 : U) ∈ (IndexingSet.imageLevel (ξ p.1) V).1ᗮ} :=
    fun t => OnePoint.some ⟨(t.1, 0), t.2, Submodule.zero_mem _⟩
  have hj : Continuous j := OnePoint.continuous_coe.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  refine (key.comp (hj.prodMk (continuous_const (y := x)))).congr fun t => ?_
  change X.obj.structureMap (IndexingSet.imageLevel (ξ t.1) V) (IndexingSet.imageLevel f V) _
    ((g.hom t.1).map V _ rfl x, OnePoint.some ⟨0, _⟩) = _
  obtain ⟨t, rfl⟩ := t
  exact X.obj.structureMap_self _ _

/-- Over one linear isometry the value of an operation at a point depends continuously on the
operation. -/
theorem continuous_apply (f : Isometries U n) (V : Fin n → Levels U) (x : ∀ i, X.obj.space (V i)) :
    Continuous fun p : {p : X.EndOperad n // p.1 = f} =>
      p.1.2.map V (IndexingSet.imageLevel f V) (by rw [p.2]) x := by
  have : T2Space (Isometries U n) := FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace
  have hcl : IsClosed {p : X.EndOperad n | p.1 = f} :=
    isClosed_eq (Spectrum.EndOperad.proj X n).continuous continuous_const
  refine continuous_iff_isClosed.2 fun S hS => ?_
  refine hcl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.2 ?_
  refine isClosed_iff.2 fun T _ _ _ h hc ⟨g, hg⟩ => ?_
  have hT : IsClosed {t : T | (h t).1 = f} := isClosed_eq hc continuous_const
  have key := hS.preimage (continuous_apply_of_family g f V x)
  have := hT.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 key
  convert this using 1
  ext t
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  refine exists_congr fun e => ?_
  simp only [hg t]

/-- When the levels of `X` are `T₁`, every operation on `X` is a closed point of `E_X[n]`: two
operations over one isometry are told apart by open sets. -/
theorem t1Space [∀ V, T1Space (X.obj.space V)] : T1Space (X.EndOperad n) := by
  have : T2Space (Isometries U n) := FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace
  refine ⟨fun p => ?_⟩
  have hcl : IsClosed {q : X.EndOperad n | q.1 = p.1} :=
    isClosed_eq (Spectrum.EndOperad.proj X n).continuous continuous_const
  have key : IsClosed {q : {q : X.EndOperad n // q.1 = p.1} | ∀ V x,
      q.1.2.map V (IndexingSet.imageLevel p.1 V) (by rw [q.2]) x =
        p.2.map V (IndexingSet.imageLevel p.1 V) rfl x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun V => isClosed_iInter fun x =>
      isClosed_singleton.preimage (continuous_apply p.1 V x)
  have := hcl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 key
  convert this using 1
  ext q
  simp only [Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · obtain ⟨f, p⟩ := p
    obtain ⟨f', q⟩ := q
    rintro ⟨e, H⟩
    obtain rfl : f' = f := e
    congr 1
    obtain ⟨p, hp, hp'⟩ := p
    obtain ⟨q, hq, hq'⟩ := q
    congr 1
    funext V W h
    obtain ⟨W, hW⟩ := W
    obtain rfl : W = _ := h
    exact ContinuousMap.ext fun x => H V x

/-- A family of operations that jumps from one to another is not continuous, whatever the
isometries below them. -/
theorem not_continuous_jump [∀ V, T1Space (X.obj.space V)] {p q : X.EndOperad n} (hpq : p ≠ q) :
    ¬ Continuous fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then p else q := by
  intro hc
  have := t1Space (X := X) (n := n)
  have e₁ : (fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then p else q) ⁻¹' {q} =
      {t : unitInterval | (t : ℝ) ≤ 1 / 2}ᶜ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    split_ifs with ht
    exacts [iff_of_false hpq (not_not.2 ht), iff_of_true rfl ht]
  have h₁ := (isClosed_singleton (x := q)).preimage hc
  rw [e₁, isClosed_compl_iff] at h₁
  have h₂ : IsClosed {t : unitInterval | (t : ℝ) ≤ 1 / 2} :=
    isClosed_le continuous_subtype_val continuous_const
  obtain h | h := isClopen_iff.1 ⟨h₂, h₁⟩
  · have h0 : (0 : unitInterval) ∈ {t : unitInterval | (t : ℝ) ≤ 1 / 2} := by
      change ((0 : unitInterval) : ℝ) ≤ 1 / 2
      norm_num
    exact Set.notMem_empty _ (h ▸ h0)
  · have h1 : (1 : unitInterval) ∈ {t : unitInterval | (t : ℝ) ≤ 1 / 2} := h ▸ Set.mem_univ _
    change ((1 : unitInterval) : ℝ) ≤ 1 / 2 at h1
    norm_num at h1

variable (X) in
/-- The constant operation at the base points over a linear isometry `f`. -/
def const (f : Isometries U n) : X.EndOperad n :=
  ⟨f, { map := fun _ W _ => .const _ (X.obj.base W)
        map_base := fun _ _ _ _ _ _ => rfl
        map_structureMap := fun _ _ _ W W' _ _ hW _ _ _ _ =>
          (X.obj.structureMap_base W W' hW _).symm }⟩

/-- The identity of a spectrum with a point besides a base point is not a constant operation. -/
theorem one_ne_const {V : Levels U} {x : X.obj.space V} (hx : x ≠ X.obj.base V)
    (f : Isometries U 1) :
    Spectrum.EndOperad.one X ≠ const X f := by
  intro h
  obtain rfl : (Spectrum.EndOperad.one X).1 = f := congrArg Sigma.fst h
  have h' : (Spectrum.EndOperad.one X).2 = (const X (Spectrum.EndOperad.one X).1).2 :=
    eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hV : V.1 = (IndexingSet.imageLevel (Spectrum.EndOperad.one X).1 fun _ => V).1 := by
    ext y
    simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · intro hy
      exact ⟨_, ⟨fun i => ⟨y, hy⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact (z 0).2
  have key := congrArg
    (fun g : SmashPowerMap _ X.obj X.obj => g.map (fun _ => V) V hV fun _ => x) h'
  exact hx ((X.obj.structureMap_self V x).symm.trans key)

/-- The identity of the discrete two-point spectrum over the zero space is a closed point of the
unary operations. -/
theorem isClosed_one_bool : IsClosed
    {Spectrum.EndOperad.one (ZeroUniverseSpectra.discSpec Bool false)} :=
  have (V : (IndexingSet.univ : IndexingSet ZeroUniverseSpectra.R0)) :
      T1Space ((ZeroUniverseSpectra.discSpec Bool false).obj.space V) :=
    inferInstanceAs (T1Space Bool)
  t1Space.t1 _

/-- The universal property for the discrete two-point spectrum over the zero space. -/
example {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {h : T → (ZeroUniverseSpectra.discSpec Bool false).EndOperad n} :
    Continuous h ↔ ∃ (hc : Continuous fun t => (h t).1)
      (θ : SmashFamily ⟨fun t => (h t).1, hc⟩ (fun _ => (ZeroUniverseSpectra.discSpec Bool false).obj)
        (ZeroUniverseSpectra.discSpec Bool false).obj),
        ∀ t V W hW x, θ.map t V W hW x = (h t).2.map V W hW x :=
  have (V : Fin n → (IndexingSet.univ : IndexingSet ZeroUniverseSpectra.R0)) :
      UCompactlyGeneratedSpace.{0}
        (∀ i, (ZeroUniverseSpectra.discSpec Bool false).obj.space (V i)) :=
    inferInstanceAs (UCompactlyGeneratedSpace.{0} (Fin n → Bool))
  continuous_iff_family

section Sphere

variable (U) [IsUniverse U]

/-- The sphere spectrum over a universe. -/
abbrev sphere : Spectrum.{u, u} (Levels U) :=
  Prespectrum.spectrification (FoundationalLemmas.SphereLSpectrum.spherePrespectrum _)

instance (V : Levels U) : T1Space ((sphere U).obj.space V) := by
  have hD := isInclusion_spherePrespectrum (A := (IndexingSet.univ : IndexingSet U))
  obtain ⟨S, hS, hS'⟩ := (IndexingSet.univ : IndexingSet U).exists_cofinal
  refine ⟨fun y => ?_⟩
  obtain ⟨y, rfl⟩ := (hD.levelHomeomorph hS hS' V).surjective y
  obtain ⟨Y, φ, rfl⟩ := Prespectrum.exists_ofLoop _ (V := V.1) (W := V) le_rfl y
  have := hD.t1Space_loop (V := V.1) Y.1
  have h := ((hD.levelHomeomorph hS hS' V).isClosedEmbedding.comp
    (hD.isClosedEmbedding_ofLoop hS hS' Y)).isClosedMap _ (isClosed_singleton (x := φ))
  rwa [Set.image_singleton] at h

/-- On the sphere spectrum every operation is a closed point, and the identity is not the constant
operation. -/
example (n : ℕ) (f : Isometries U 1) : T1Space ((sphere U).EndOperad n) ∧
    Spectrum.EndOperad.one (sphere U) ≠ const (sphere U) f := by
  have hD := isInclusion_spherePrespectrum (A := (IndexingSet.univ : IndexingSet U))
  let V : Levels U := ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩
  refine ⟨t1Space, one_ne_const (V := V) (x := (Prespectrum.toSpectrification _).map V
    (OnePoint.some (0 : V.1))) (fun h => ?_) f⟩
  exact OnePoint.coe_ne_infty _ ((hD.isClosedEmbedding_toSpectrification V).injective
    (h.trans ((Prespectrum.toSpectrification _).map_base V).symm))

end Sphere

end ComplementaryLemmas.EndOperad
