/-
Codes that differ only inside a ring are diagrams of the same links.
-/
import Canon.Lemmas.Checks.CodeMoves.Components
import Canon.Lemmas.Checks.CodeMoves.RingFrame
import Canon.Lemmas.Checks.CodeMoves.Sublinks
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.LinkOfCode

/-!
# Fillings of a ring

Let a ring surround a face of a code.  A filling of the ring is a code which is the first one
outside the ring, and in which the strands inside the ring are stacked in given layers.  Any two
fillings with the same layers are diagrams of the same links: with the ring they are layouts of one
frame, in which the strands inside the ring are free, and forgetting the ring gives the codes back.

## Main definitions and results

* `Checks.CodeMoves.IsFilling`: a filling of a ring.
* `Checks.CodeMoves.IsFilling.isDiagramOf`: two fillings are diagrams of the same links.
-/

open Set Diagram Diagram.Layout Diagram.PD
open scoped Manifold

noncomputable section

namespace Checks.CodeMoves

/-- A course on some of the circles. -/
theorem isCourse_of_embedding {j k : ℕ} {X : PD} {o : X.Orientation} {comp : X.Dart → Fin j}
    {par : X.Dart → ℝ} (f : Fin j ↪ Fin k) (h : IsCourse o (fun d => f (comp d)) par) :
    IsCourse o comp par where
  opp d := ⟨f.injective (h.opp d).1, (h.opp d).2⟩
  inj d e hs ho := h.inj d e ((sameParam_embedding_iff f).2 hs) ho
  step d hd := by
    obtain ⟨δ, hδ, hs, hfree⟩ := h.step d hd
    exact ⟨δ, hδ, (sameParam_embedding_iff f).1 hs, fun θ hθ e he =>
      hfree θ hθ e ((sameParam_embedding_iff f).2 he)⟩

variable {n : ℕ} [NeZero n] {Y Z W X : PD} {a : ZMod n → Y.Dart} {u : Y.Crossing → Z.Crossing}
  {w : ZMod n × Bool → Z.Crossing} {lay : ZMod n → ℕ} {oY : Y.Orientation} {oZ : Z.Orientation}
  {oW : W.Orientation} {oX : X.Orientation} {v : offFace a u → W.Crossing} {θ : W.Dart → Z.Dart}
  {g : X.Dart → W.Dart} {ψ : X.Dart → Y.Dart}

/-- The code `X` is a filling of the ring around the face `a` of `Y`, in the layers `lay`.  With
the ring it is the code `W`, which has the crossings of `Z` outside the ring by `v`; the strands
keep their courses, the dart `d` of `W` being at the place of the dart `θ d` of `Z`, and the dart
`d` of `X` at that of the dart `ψ d` of `Y`. -/
structure IsFilling (a : ZMod n → Y.Dart) (u : Y.Crossing → Z.Crossing)
    (w : ZMod n × Bool → Z.Crossing) (lay : ZMod n → ℕ) (oY : Y.Orientation)
    (oZ : Z.Orientation) (oW : W.Orientation) (oX : X.Orientation) (v : offFace a u → W.Crossing)
    (θ : W.Dart → Z.Dart) (g : X.Dart → W.Dart) (ψ : X.Dart → Y.Dart) : Prop where
  /-- With the ring the strands keep their courses. -/
  course_ring : ∀ {k : ℕ} {comp : Z.Dart → Fin k} {par : Z.Dart → ℝ}, IsCourse oZ comp par →
    IsCourse oW (fun d => comp (θ d)) fun d => par (θ d)
  /-- With the ring the number of components is kept. -/
  numComponents_ring : W.numComponentsB = Z.numComponentsB
  /-- The crossings outside the ring and those of the ring are kept. -/
  kept : ∀ (c : offFace a u) i, θ (v c, i) = (c.1, i) ∧ W.isOver (v c, i) = Z.isOver (c.1, i) ∧
    oW.out (v c, i) = oZ.out (c.1, i)
  /-- At the other crossings the strands are stacked. -/
  stacked : ∀ c, (∃ c', v c' = c) ∨ ∃ l l',
    (θ (W.underDart c) = legDart a u l ∨ θ (W.underDart c) = Z.opp (legDart a u l)) ∧
      (θ (W.overDart c) = legDart a u l' ∨ θ (W.overDart c) = Z.opp (legDart a u l')) ∧
        lay (strand l) < lay (strand l')
  /-- Without the ring the strands keep their courses. -/
  course : ∀ {k : ℕ} {comp : Y.Dart → Fin k} {par : Y.Dart → ℝ}, IsCourse oY comp par →
    IsCourse oX (fun d => comp (ψ d)) fun d => par (ψ d)
  /-- Without the ring the number of components is kept. -/
  numComponents : X.numComponentsB = Y.numComponentsB
  /-- The two places of a dart of `X` are the same. -/
  place : ∀ d, θ (g d) = (u (ψ d).1, (ψ d).2)
  /-- The darts of `X` are darts of `W`. -/
  injective : Function.Injective g
  /-- Their order around the crossings is kept. -/
  rot : ∀ d, g (X.rot d) = W.rot (g d)
  /-- The over strands are kept. -/
  isOver : ∀ d, W.isOver (g d) = X.isOver d
  /-- The directions are kept. -/
  out : ∀ d, oW.out (g d) = oX.out d
  /-- All crossings of `W` but those of the ring are crossings of `X`. -/
  covers : ∀ c, (∃ c' l, v c' = c ∧ w l = c'.1) ∨ ∃ d, (g d).1 = c

namespace IsFilling

variable (hr : IsRing a u w) (hoY : ∀ d : Y.Dart, oZ.out (u d.1, d.2) = oY.out d)
  (F : IsFilling a u w lay oY oZ oW oX v θ g ψ)
include hr hoY F

/-- Without the ring the diagram of a filling with the ring is one of the filling. -/
theorem isDiagramOf_sublink {j : ℕ} (hj : X.numComponentsB = j) {comp : Z.Dart → Fin (j + 1)}
    {par : Z.Dart → ℝ} (h : IsCourse oZ comp par) {i₀ : Fin (j + 1)}
    (hi₀ : ∀ d, comp d = i₀ ↔ ∃ l, d = (w l, 1) ∨ d = (w l, 3)) {D : PlaneDiagram (j + 1)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (j + 1)}
    (hD : D.IsProjectionOf L) {comp' : W.Dart → Fin (j + 1)} {par' : W.Dart → ℝ}
    (hm : W.IsMarking oW D comp' par') {σ : Equiv.Perm (Fin (j + 1))}
    {φ : Fin (j + 1) → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (hplace : ∀ d, SameParam (σ (comp (θ d))) (comp' d) (φ (comp (θ d)) (par (θ d))) (par' d)) :
    X.IsDiagramOf oX ((L.reindex σ).sublink i₀.succAboveEmb) := by
  have hne : ∀ d, comp (θ (g d)) ≠ i₀ := fun d hd => by
    obtain ⟨l, hl⟩ := (hi₀ _).1 hd
    rw [F.place] at hl
    have h1 : u (ψ d).1 = w l := by rcases hl with hl | hl <;> exact congrArg Prod.fst hl
    have := hr.bijective.1 (show Sum.elim u w (.inl (ψ d).1) = Sum.elim u w (.inr l) from h1)
    simp at this
  choose q hq using fun d => Fin.exists_succAbove_eq (hne d)
  let f : Fin j ↪ Fin (j + 1) := i₀.succAboveEmb.trans σ.toEmbedding
  have hf : ∀ d, f (q d) = comp' (g d) := fun d => by
    show σ (i₀.succAbove (q d)) = _
    rw [hq]
    exact (hplace (g d)).1
  have hcourse : IsCourse oX q fun d => par' (g d) := by
    refine isCourse_of_embedding f ?_
    simp only [hf]
    refine isCourse_of_reparam (F.course (hr.isCourse h hoY)) (fun d => ?_) σ.injective hφ
      fun d => ?_
    · rw [← X.rot_rot, F.rot, F.rot, W.rot_rot]
      exact hm.1 _
    · rw [← F.place]
      exact hplace _
  refine ⟨D.subdiagram f, ⟨q, _, isMarking_subdiagram hm F.injective F.rot F.isOver F.out hf
    hcourse (fun c hc => ?_) (loops_eq_card hcourse hj)⟩, _, Knot.Link.IsotopicB.refl _,
    hD.subdiagram f⟩
  refine (F.covers c).resolve_left ?_
  rintro ⟨c', l, rfl, hl⟩
  obtain ⟨m, hm'⟩ := hc 1
  have h1 := (hplace (v c', 1)).1
  rw [(F.kept c' 1).1, ← hl, (hi₀ _).2 ⟨l, Or.inl rfl⟩, ← hm'] at h1
  exact Fin.succAbove_ne i₀ m (σ.injective h1.symm)

/-- **The layout of a filling.**  With the ring a filling is a diagram of a link which is, up to
isotopy, the lift of a layout of the frame outside the ring; without the ring it is a diagram of
the link without the ring. -/
theorem exists_layout {j : ℕ} (hj : Y.numComponentsB = j) {comp : Z.Dart → Fin (j + 1)}
    {par : Z.Dart → ℝ} (h : IsCourse oZ comp par) {i₀ : Fin (j + 1)}
    (hi₀ : ∀ d, comp d = i₀ ↔ ∃ l, d = (w l, 1) ∨ d = (w l, 3))
    {T : Finset (keptFrame h (offFace a u)).Arc}
    (hT : ∀ (l : ZMod n × Bool) (hl : oZ.out (w l, 0) = true), strandArc h hr hl ∉ T) :
    ∃ (η : ℝ) (p : Fin (j + 1) → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin (j + 1) → ℝ → ℝ)
      (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (j + 1)),
      IsLayout { keptFrame h (offFace a u) with tree := T } η (ringRank h hr lay) p z ∧
        (∃ hs : IsSpatial p z, hs.link.IsotopicB M) ∧
          X.IsDiagramOf oX (M.sublink i₀.succAboveEmb) := by
  obtain ⟨k, L₀, hL₀⟩ := W.exists_isDiagramOf oW
  have hk : k = j + 1 := by
    rw [← hL₀.numComponents_eq, F.numComponents_ring, hr.numComponents_eq h hoY, hj]
  subst hk
  obtain ⟨D, ⟨comp', par', hm⟩, L, -, hD⟩ := hL₀
  have hW := F.course_ring h
  obtain ⟨σ, φ, hφ, hplace⟩ := hW.exists_reparam hm.isCourse
  obtain ⟨η, p, z, hp, hs⟩ := exists_isLayout_ring h hr hT hD hm hφ hW hplace v
    (fun c i => ⟨congrArg comp (F.kept c i).1, congrArg par (F.kept c i).1, (F.kept c i).2⟩)
    fun c => (F.stacked c).imp_right fun ⟨l, l', h1, h2, h3⟩ => ⟨l, l',
      ⟨(h.place_eq h1).1, 0, by simp [(h.place_eq h1).2]⟩,
      ⟨(h.place_eq h2).1, 0, by simp [(h.place_eq h2).2]⟩, h3⟩
  exact ⟨η, p, z, _, hp, hs,
    F.isDiagramOf_sublink hr hoY (F.numComponents.trans hj) h hi₀ hD hm hφ hplace⟩

/-- **Two fillings of a ring with the same layers** are diagrams of the same links. -/
theorem isDiagramOf {W' X' : PD} {oW' : W'.Orientation} {oX' : X'.Orientation}
    {v' : offFace a u → W'.Crossing} {θ' : W'.Dart → Z.Dart} {g' : X'.Dart → W'.Dart}
    {ψ' : X'.Dart → Y.Dart} (F' : IsFilling a u w lay oY oZ oW' oX' v' θ' g' ψ') {j : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) j}
    (hL : X.IsDiagramOf oX L) : X'.IsDiagramOf oX' L := by
  have hj : Y.numComponentsB = j := by rw [← F.numComponents, hL.numComponents_eq]
  obtain ⟨k, L₀, D, ⟨comp, par, hm⟩, -⟩ := Z.exists_isDiagramOf oZ
  have h := hm.isCourse
  have hk : k = j + 1 := by
    rw [← hj, ← hr.numComponents_eq h hoY, Presents.numComponents_eq ⟨comp, par, hm⟩]
  subst hk
  obtain ⟨i₀, hi₀⟩ := hr.exists_comp_iff h
  obtain ⟨T, hT, hforest, hspan⟩ := exists_forest_ring h hr
  obtain ⟨_, p, z, M, hp, ⟨hs, e⟩, hX⟩ := F.exists_layout hr hoY hj h hi₀ hT
  obtain ⟨_, q, y, M', hq, ⟨hs', e'⟩, hX'⟩ := F'.exists_layout hr hoY hj h hi₀ hT
  obtain ⟨_, _, e₀⟩ := hp.spatiallyJoined hq hforest hspan
  have hiso : M'.IsotopicB M := (e.symm.trans (e₀.trans e')).symm
  obtain ⟨τ, hτ⟩ := hX.equivalent hL
  exact ((hX'.of_isotopic (hiso.sublink _)).reindex τ).of_isotopic hτ

end IsFilling

end Checks.CodeMoves
