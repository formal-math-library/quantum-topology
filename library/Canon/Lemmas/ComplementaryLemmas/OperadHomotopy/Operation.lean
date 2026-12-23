import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Level
import Canon.Lemmas.ComplementaryLemmas.OperadHomotopy.SpaceClasses
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Operations on maps to the spaces of a spectrum

A map of spectra `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` gives for every `t` operations
`X₁(V₁) × ⋯ × Xₙ(Vₙ) → Y(W)`, and so, for a compactly generated space `S`, operations on maps from
`S` to these spaces. They respect homotopies, do not change when `t` moves along a path, and are
additive in each variable.

## Main definitions

* `ComplementaryLemmas.SmashFamily.onMaps`: the operations on maps.

## Main results

* `ComplementaryLemmas.SmashFamily.homotopic_onMaps`: they respect homotopies.
* `ComplementaryLemmas.SmashFamily.map_update_sum`: they are additive in each variable.
* `ComplementaryLemmas.SmashFamily.mk_onMaps_update_add`: the same on homotopy classes.
-/

universe u v w z

open CategoryTheory CoordinateFree OnePoint Topology unitInterval
open CoordinateFree.IndexingSet (imageLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A function on `I × S`, for a compactly generated space `S`, is continuous if it is continuous
along compact Hausdorff spaces over `S`. -/
theorem continuous_interval_prod {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{w} S] {f : I × S → Z} (h : ∀ (K : CompHaus.{w}) (g : C(K, S)),
      Continuous fun p : I × K => f (p.1, g p.2)) : Continuous f := by
  have hs (s : S) : Continuous fun r : I => f (r, s) :=
    (h (CompHaus.of PUnit) (ContinuousMap.const _ s)).comp
      (continuous_id.prodMk (continuous_const (y := PUnit.unit)))
  have hf : Continuous fun s : S => (⟨fun r => f (r, s), hs s⟩ : C(I, Z)) :=
    continuous_from_uCompactlyGeneratedSpace.{w} _ fun K g =>
      ContinuousMap.continuous_of_continuous_uncurry _ ((h K g).comp continuous_swap)
  exact (continuous_eval (F := C(I, Z))).comp ((hf.comp continuous_snd).prodMk continuous_fst)

namespace SmashFamily

variable {T : Type w} [TopologicalSpace T] {n : ℕ}
  {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}
  {X : Fin n → Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
  {Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)} (θ : SmashFamily ξ X Y)
  {V : Fin n → (IndexingSet.univ : IndexingSet U)} {W : (IndexingSet.univ : IndexingSet U)}

/-- The value of an operation at an equal subspace. -/
theorem structureMap_map {t : T} {A : (IndexingSet.univ : IndexingSet U)}
    (hA : A.1 = (imageLevel (ξ t) V).1) (hW : W.1 = (imageLevel (ξ t) V).1) (h : A.1 ≤ W.1)
    (x : ∀ i, (X i).space (V i)) :
    Y.structureMap A W h (θ.map t V A hA x, OnePoint.some 0) = θ.map t V W hW x := by
  obtain rfl : A = W := Subtype.ext (hA.trans hW.symm)
  exact Y.structureMap_self _ _

/-- The operation is continuous along compact Hausdorff spaces as long as the subspace of its values
does not change. -/
theorem continuous_operation {P : Type (max v w)} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (t : C(P, T)) (hW : ∀ p, W.1 = (imageLevel (ξ (t p)) V).1)
    (x : C(P, ∀ i, (X i).space (V i))) :
    Continuous fun p => θ.map (t p) V W (hW p) (x p) := by
  have hc : Continuous fun p : P => (OnePoint.some ⟨(p, 0), zero_mem _⟩ :
      OnePoint {p : P × W.1 // (p.2 : U) ∈ (imageLevel (ξ (t p.1)) V).1ᗮ}) :=
    OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk _)
  exact ((θ.continuous_map P t V W (fun p => (hW p).ge) x).comp hc).congr fun p =>
    θ.structureMap_map rfl (hW p) _ _

section Maps

variable {S : Type z} [TopologicalSpace S] [UCompactlyGeneratedSpace.{max v w} S]

/-- The operation on maps from a compactly generated space to the spaces of the spectra. -/
def onMaps (t : T) (hW : W.1 = (imageLevel (ξ t) V).1) (x : ∀ i, C(S, (X i).space (V i))) :
    C(S, Y.space W) where
  toFun s := θ.map t V W hW fun i => x i s
  continuous_toFun := continuous_from_uCompactlyGeneratedSpace.{max v w} _ fun K g =>
    θ.continuous_operation (P := K) (ContinuousMap.const K t) (fun _ => hW)
      ⟨fun k i => x i (g k), continuous_pi fun i => (x i).continuous.comp g.continuous⟩

/-- Homotopic maps have homotopic images, also if the operation moves along a path. -/
theorem homotopic_onMaps {t₀ t₁ : T} (γ : Path t₀ t₁)
    (hW : ∀ r, W.1 = (imageLevel (ξ (γ r)) V).1) (h₀ : W.1 = (imageLevel (ξ t₀) V).1)
    (h₁ : W.1 = (imageLevel (ξ t₁) V).1) {x x' : ∀ i, C(S, (X i).space (V i))}
    (h : ∀ i, (x i).Homotopic (x' i)) : (θ.onMaps t₀ h₀ x).Homotopic (θ.onMaps t₁ h₁ x') := by
  let F (i) := (h i).some
  have key {t t' : T} (e : t = t') (hW hW') {y y' : ∀ i, (X i).space (V i)} (h : ∀ i, y i = y' i) :
      θ.map t V W hW y = θ.map t' V W hW' y' := by
    obtain rfl := e
    obtain rfl : y = y' := funext h
    rfl
  exact ⟨{
    toFun := fun p => θ.map (γ p.1) V W (hW p.1) fun i => F i p
    continuous_toFun := continuous_interval_prod.{max v w} fun K g =>
      θ.continuous_operation (P := I × K) (γ.toContinuousMap.comp ContinuousMap.fst)
        (fun p => hW p.1)
        ⟨fun p i => F i (p.1, g p.2), continuous_pi fun i =>
          (F i).continuous.comp (continuous_id.prodMap g.continuous)⟩
    map_zero_left := fun s => key γ.source _ _ fun i => (F i).apply_zero s
    map_one_left := fun s => key γ.target _ _ fun i => (F i).apply_one s }⟩

end Maps

section Additive

variable {X : Fin n → Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
  (θ : SmashFamily ξ (fun i => (X i).obj) Y.obj) {t : T}
  {V' : Fin n → (IndexingSet.univ : IndexingSet U)} {W' : (IndexingSet.univ : IndexingSet U)}

/-- The operation is additive in each variable: the sum along a line goes to the sum along the image
of the line. -/
theorem map_update_sum {i : Fin n} (L : LineStep (V i) (V' i)) (hV : ∀ j, (V j).1 ≤ (V' j).1)
    (hW : W.1 = (imageLevel (ξ t) V).1) (hW' : W'.1 = (imageLevel (ξ t) V').1) (L' : LineStep W W')
    (hL : ∀ r, (L'.equiv r : U) = ξ t (toLp 2 (Pi.single i (L.equiv r : U))))
    (x : ∀ j, (X j).obj.space (V j)) (y y' : (X i).obj.space (V i)) :
    θ.map t V W hW (Function.update x i (L.sum (X i) (y, y'))) =
      L'.sum Y (θ.map t V W hW (Function.update x i y),
        θ.map t V W hW (Function.update x i y')) := by
  refine L.map_sum L' (X := X i) (Y := Y)
    (f := fun y => θ.map t V W hW (Function.update x i y))
    (F := fun z => θ.map t V' W' hW' (Function.update
      (fun j => (X j).obj.structureMap (V j) (V' j) (hV j) (x j, OnePoint.some 0)) i z))
    (fun y s => ?_) y y'
  obtain ⟨h₁, h₂⟩ | ⟨r, h₁, h₂⟩ := L.point_eq_or L' s
  · rw [h₁, h₂, Y.obj.structureMap_infty, (X i).obj.structureMap_infty]
    exact (θ.map_base t V' W' hW' _ i (Function.update_self ..)).symm
  · rw [h₁, h₂, ← θ.map_structureMap t V V' hV W W' hW hW' L'.le _ (Pi.single i (L.equiv r))]
    · congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self, Pi.single_eq_same]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    · rw [hL]
      congr 2
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
        rfl

/-- A line orthogonal to one of the subspaces `V₁, …, Vₙ` gives a line orthogonal to `W`. -/
theorem exists_lineStep {i : Fin n} (hW : W.1 = (imageLevel (ξ t) V).1) {a : U} (ha : a ≠ 0)
    (hV : a ∈ (V i).1ᗮ) : ∃ (V' : Fin n → (IndexingSet.univ : IndexingSet U))
      (W' : (IndexingSet.univ : IndexingSet U)) (L : LineStep (V i) (V' i)) (L' : LineStep W W'),
      (∀ j, (V j).1 ≤ (V' j).1) ∧ W'.1 = (imageLevel (ξ t) V').1 ∧
        ∀ r, (L'.equiv r : U) = ξ t (toLp 2 (Pi.single i (L.equiv r : U))) := by
  classical
  have : FiniteDimensional ℝ (V i).1 := (V i).2
  have : FiniteDimensional ℝ W.1 := W.2
  let A : (IndexingSet.univ : IndexingSet U) := ⟨Submodule.span ℝ {a} ⊔ (V i).1,
    (inferInstance : FiniteDimensional ℝ ↥(Submodule.span ℝ {a} ⊔ (V i).1))⟩
  have key (B) (hB : B = A) : ∃ L : LineStep (V i) B, ∀ r, (L.equiv r : U) = r • a := by
    obtain rfl := hB
    exact ⟨LineStep.ofVector (V i) ha hV, fun _ => rfl⟩
  obtain ⟨L, hL⟩ := key (Function.update V i A i) (Function.update_self ..)
  have hA : ∀ j, (V j).1 ≤ (Function.update V i A j).1 := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact L.le
    · rw [Function.update_of_ne hj]
  let y : PiLp 2 fun _ : Fin n => U := toLp 2 (Pi.single i a)
  have hy : ∀ j, y j ∈ (Function.update V i A j).1 ⊓ (V j).1ᗮ := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · have := (L.equiv 1).2
      rw [hL, one_smul] at this
      simpa [y] using this
    · simp [y, hj]
  have hb := FunctionSpectrum.apply_mem_imageLevel (ξ t) hy
  have hb₀ : ξ t y ≠ 0 := fun h => ha (by
    have h' : y = 0 := (ξ t).toLinearIsometry.injective (h.trans (map_zero _).symm)
    simpa [y] using congrArg (fun z : PiLp 2 fun _ : Fin n => U => z i) h')
  have hbW : ξ t y ∈ W.1ᗮ := hW ▸ hb.2
  refine ⟨Function.update V i A, _, L, LineStep.ofVector W hb₀ hbW, hA, le_antisymm ?_ ?_,
    fun r => ?_⟩
  · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hb.1) ?_
    exact hW.le.trans (FunctionSpectrum.imageLevel_mono (ξ t) hA)
  · rintro _ ⟨z, hz, rfl⟩
    have hz := FunctionSpectrum.mem_piLevel.1 hz
    have hi := hz i
    rw [Function.update_self] at hi
    obtain ⟨_, hp, v, hv, hvz⟩ := Submodule.mem_sup.1 hi
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hp
    let z' : PiLp 2 fun _ : Fin n => U := toLp 2 (Function.update z i v)
    have hz' : z = r • y + z' := PiLp.ext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [y, z', hvz]
      · simp [y, z', hj]
    rw [hz', map_add, map_smul]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [hW]
    refine Submodule.mem_map_of_mem (FunctionSpectrum.mem_piLevel.2 fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · simpa [z'] using hv
    · have := hz j
      rw [Function.update_of_ne hj] at this
      simpa [z', hj] using this
  · rw [LineStep.equiv_ofVector, hL, ← (ξ t).toLinearIsometry.map_smul]
    congr 1
    exact PiLp.ext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [y]
      · simp [y, hj]

variable {S : Type z} [TopologicalSpace S] [UCompactlyGeneratedSpace.{max v w} S]

/-- Homotopic maps have the same image under the operation. -/
theorem mk_onMaps_eq (hW : W.1 = (imageLevel (ξ t) V).1) {x x' : ∀ i, C(S, (X i).obj.space (V i))}
    (h : ∀ i, SpaceClasses.mk (x i) = SpaceClasses.mk (x' i)) :
    SpaceClasses.mk (θ.onMaps t hW x) = SpaceClasses.mk (θ.onMaps t hW x') :=
  SpaceClasses.mk_eq_mk_iff.2 (θ.homotopic_onMaps (Path.refl t) (fun _ => hW) hW hW
    fun i => SpaceClasses.mk_eq_mk_iff.1 (h i))

/-- On homotopy classes of maps the operation is additive in each variable. -/
theorem mk_onMaps_update_add [IsUniverse U] (hW : W.1 = (imageLevel (ξ t) V).1)
    (x : ∀ i, C(S, (X i).obj.space (V i))) (i : Fin n) {f g h : C(S, (X i).obj.space (V i))}
    (e : SpaceClasses.mk h = SpaceClasses.mk f + SpaceClasses.mk g) :
    SpaceClasses.mk (θ.onMaps t hW (Function.update x i h)) =
      SpaceClasses.mk (θ.onMaps t hW (Function.update x i f)) +
        SpaceClasses.mk (θ.onMaps t hW (Function.update x i g)) := by
  obtain ⟨a, ha, ha₀⟩ := LineStep.exists_mem_orthogonal (V i)
  obtain ⟨V', W', L, L', hV, hW', hL⟩ := exists_lineStep hW ha₀ ha
  rw [SpaceClasses.mk_add_mk L] at e
  rw [SpaceClasses.mk_add_mk L']
  refine (θ.mk_onMaps_eq (x' := Function.update x i ((L.sum (X i)).comp (f.prodMk g))) hW
    fun j => ?_).trans (congrArg SpaceClasses.mk (ContinuousMap.ext fun s => ?_))
  · rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · have hu (k : C(S, (X i).obj.space (V i))) : (fun j => Function.update x i k j s) =
        Function.update (fun j => x j s) i (k s) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    change θ.map t V W hW _ = L'.sum Y (θ.map t V W hW _, θ.map t V W hW _)
    rw [hu, hu, hu]
    exact θ.map_update_sum L hV hW hW' L' hL (fun j => x j s) (f s) (g s)

end Additive

end SmashFamily

end ComplementaryLemmas
