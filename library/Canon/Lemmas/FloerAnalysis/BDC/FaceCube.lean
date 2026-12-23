/-
The spectral sequence of a face of a cube of complexes.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Abstract
import Canon.Lemmas.Khovanov.FaceTransport

/-!
# The spectral sequence of a face

Let a differential on generators with positions at the states of a diagram `E` not lower
positions, and let a diagram `D` be a face of `E`.  The generators at the extended states form a
complex over the states of `D`.  If the homology at every extended state is the reduced Khovanov
group of `E` there, naturally on the edges of the face, then this complex gives the spectral
sequence of the reduced Khovanov complex of `D` and the bound of its rank.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3.

## Main results

* `FloerAnalysis.KhovanovPage.exists_spectralSequence_face`.
-/

namespace FloerAnalysis.KhovanovPage

open HeegaardFloer KhovanovB Diagram Diagram.PD FilteredComplex CubeComplex

variable {D E : PD} (f : FaceMap D E)

/-- A state is extended from the face when it has the `0`-smoothing off the face. -/
theorem mem_range_ext_iff (t : E.State) :
    t ∈ Set.range f.ext ↔ ∀ k, k ∉ Set.range f.cr → t k = false := by
  refine ⟨?_, fun h => ⟨fun c => t (f.cr c), funext fun k => ?_⟩⟩
  · rintro ⟨s, rfl⟩ k hk
    exact f.ext_of_notMem s hk
  · by_cases hk : k ∈ Set.range f.cr
    · obtain ⟨c, rfl⟩ := hk
      exact f.ext_cr _ c
    · rw [f.ext_of_notMem _ hk, h k hk]

/-- The extended states form a face, which is convex. -/
theorem ordConnected_range_ext : (Set.range f.ext).OrdConnected := by
  refine ⟨fun a _ b hb t ht => (mem_range_ext_iff f t).2 fun k hk => ?_⟩
  have h := ht.2 k
  rw [(mem_range_ext_iff f b).1 hb k hk] at h
  cases ht' : t k
  · rfl
  · rw [ht'] at h
    exact absurd h (by simp)

/-- The extension raises the height by one along an edge of the face. -/
theorem height_ext_update {s : D.State} {c : D.Crossing} (hc : s c = false) :
    height E (f.ext (Function.update s c true)) = height E (f.ext s) + 1 := by
  rw [f.ext_update]
  exact height_update ((f.ext_cr s c).trans hc)

section

variable {X : Type} (pos : X → E.State)

/-- The state of the face of a generator. -/
def facePos (x : {x // pos x ∈ Set.range f.ext}) : D.State :=
  fun c => pos x.1 (f.cr c)

/-- The position of a generator of the face is the extension of its state. -/
theorem ext_facePos (x : {x // pos x ∈ Set.range f.ext}) : f.ext (facePos f pos x) = pos x.1 := by
  obtain ⟨x, s, hs⟩ := x
  have : facePos f pos ⟨x, s, hs⟩ = s := funext fun c => by
    show pos x (f.cr c) = s c
    rw [← hs, f.ext_cr]
  rw [this]
  exact hs

/-- The generators at a state of the face. -/
def faceVertexEquiv (s : D.State) :
    {x : {x // pos x ∈ Set.range f.ext} // facePos f pos x ∈ ({s} : Set D.State)} ≃
      {x // pos x ∈ ({f.ext s} : Set E.State)} where
  toFun x := ⟨x.1.1, (ext_facePos f pos x.1).symm.trans (congrArg f.ext x.2)⟩
  invFun x := ⟨⟨x.1, s, (Set.mem_singleton_iff.1 x.2).symm⟩, funext fun c => by
    show pos x.1 (f.cr c) = s c
    rw [Set.mem_singleton_iff.1 x.2, f.ext_cr]⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {pos} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}

/-- A component between states of the face is one of the whole complex. -/
theorem domLCongr_component_face (s t : D.State) :
    (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) (faceVertexEquiv f pos t)).toLinearMap ∘ₗ
        component (facePos f pos) (part pos d (Set.range f.ext)) {s} {t} =
      component pos d {f.ext s} {f.ext t} ∘ₗ
        (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) (faceVertexEquiv f pos s)).toLinearMap := by
  refine Counts.ext_entries fun a b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single]
  rw [BDC.component_single_apply, BDC.component_single_apply, BDC.component_single_apply]
  rfl

/-- The complex of the face does not lower its positions. -/
theorem face_mono (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
    (x y : {x // pos x ∈ Set.range f.ext})
    (h : part pos d (Set.range f.ext) (Finsupp.single x 1) y ≠ 0) :
    facePos f pos x ≤ facePos f pos y :=
  fun c => hmono x.1 y.1 (BDC.component_single_apply d x y ▸ h) (f.cr c)

variable [Finite X] (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
  (hd : d ∘ₗ d = 0) {p : D.Edge} {q : E.Dart}
  (hq : ∀ s, E.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p))
  (ψ : ∀ s : D.State, differentialHomology (part pos d {f.ext s}) ≃ₗ[ZMod 2]
    ({x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s} → ZMod 2))
  (hψ : ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
    (a : differentialHomology (part pos d {f.ext s}))
    (y : {y : ReducedState E (E.edgeOf q) // y.1.state = f.ext (Function.update s c true)}),
    ψ (Function.update s c true)
        (CubePage.edgeMap hmono height_strictMono (height_ext_update f hc) hd a) y =
      ∑ x : {x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s},
        ψ s a x * ((edgeIncidence mulCoeff comulCoeff E (f.cr c) x.1.1 y.1.1 : ℤ) : ZMod 2))
include hmono hd hq hψ

/-- **The spectral sequence of a face.**  The complex of the extended states, filtered by the
height in the face, has the reduced Khovanov complex of the smaller diagram as its first page,
reduced Khovanov homology as its second page, converges, and its homology is no larger than
reduced Khovanov homology. -/
theorem exists_spectralSequence_face (o : D.Orientation) :
    ∃ (hd' : part pos d (Set.range f.ext) ∘ₗ part pos d (Set.range f.ext) = 0)
      (F : ℤ → Submodule (ZMod 2) ({x // pos x ∈ Set.range f.ext} →₀ ZMod 2)),
      (∀ i, F (i + 1) ≤ F i) ∧ (∀ i, F i ≤ (F i).comap (part pos d (Set.range f.ext))) ∧
      (∃ a b, F a = ⊤ ∧ F b = ⊥) ∧
      (∃ e : ∀ i, page (part pos d (Set.range f.ext)) (part pos d (Set.range f.ext)) F F F 1 i
            ≃ₗ[ZMod 2] reducedChains (ZMod 2) D p i,
        ∀ i, (e (i + 1)).toLinearMap ∘ₗ pageDifferential (part pos d (Set.range f.ext))
            (part pos d (Set.range f.ext)) (part pos d (Set.range f.ext)) F F F F hd' hd' 1 i =
          reducedChainDifferential (ZMod 2) D p i ∘ₗ (e i).toLinearMap) ∧
      (∀ i, Nonempty (page (part pos d (Set.range f.ext)) (part pos d (Set.range f.ext)) F F F 2 i
          ≃ₗ[ZMod 2] DirectSum ℤ fun j => reducedHomology (ZMod 2) D o p
            (i - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j)) ∧
      FilteredComplex.Converges (part pos d (Set.range f.ext))
        (part pos d (Set.range f.ext)) F F F ∧
      Module.finrank (ZMod 2) (differentialHomology (part pos d (Set.range f.ext))) ≤
        Module.finrank (ZMod 2)
          (DirectSum (ℤ × ℤ) fun ij => reducedHomology (ZMod 2) D o p ij.1 ij.2) := by
  classical
  have := ordConnected_range_ext f
  have hd₀ : part pos d (Set.range f.ext) ∘ₗ part pos d (Set.range f.ext) = 0 :=
    LinearMap.ext fun u => part_part hmono hd u
  have hmono₀ := face_mono f hmono
  let R : ∀ s, {x : ReducedState D p // x.1.state = s} ≃
      {x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s} := faceReducedEquiv f hq
  have hcomm := fun s : D.State => domLCongr_component_face (d := d) f (pos := pos) s s
  let Ψ : ∀ s : D.State,
      differentialHomology (part (facePos f pos) (part pos d (Set.range f.ext)) {s}) ≃ₗ[ZMod 2]
        ({x : ReducedState D p // x.1.state = s} → ZMod 2) := fun s =>
    ((homologyEquivOfEquiv _ (hcomm s)).trans (ψ s)).trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (R s))
  have hΨ : ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
      (a : differentialHomology (part (facePos f pos) (part pos d (Set.range f.ext)) {s}))
      (y : {y : ReducedState D p // y.1.state = Function.update s c true}),
      Ψ (Function.update s c true)
          (CubePage.edgeMap hmono₀ height_strictMono (height_update hc) hd₀ a) y =
        ∑ x : {x : ReducedState D p // x.1.state = s},
          Ψ s a x * ((edgeIncidence mulCoeff comulCoeff D c x.1.1 y.1.1 : ℤ) : ZMod 2) := by
    intro s c hc a y
    refine Eq.trans ?_ ((hψ s c hc (homologyEquivOfEquiv _ (hcomm s) a)
      (R (Function.update s c true) y)).trans (Fintype.sum_equiv (R s) _ _ fun x => ?_).symm)
    · refine congrArg (fun t => ψ (Function.update s c true) t (R (Function.update s c true) y)) ?_
      obtain ⟨u, rfl⟩ := homologyMk_surjective _ a
      exact congrArg (homologyMk _) (Subtype.ext
        (LinearMap.congr_fun (domLCongr_component_face f s (Function.update s c true)) u.1))
    · have h := edgeIncidence_faceEnhanced mulCoeff comulCoeff f c x.1.1 y.1.1
      rw [← h]
      rfl
  obtain ⟨F, h⟩ := exists_spectralSequence hmono₀ Ψ hd₀ hΨ o
  exact ⟨hd₀, F, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    finrank_homology_le hmono₀ Ψ hd₀ hΨ o⟩

end

end FloerAnalysis.KhovanovPage
