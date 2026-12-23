/-
Homeomorphisms of bordisms become piecewise linear at points and lines without walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.FramedIsotopy
import Canon.Lemmas.DefectTQFT.Bord.FramedSubdivision
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.Topology.ProductIsotopy

/-!
# Homeomorphisms of bordisms on points and lines without walls

A homeomorphism of decorated bordisms of dimension three that keeps the labels and is linear near
the ends becomes piecewise linear at the points of index zero and on the lines that meet no wall.

## Main results

* `DefectTQFT.DefectBordism.exists_isotopy_isPLAt`: the isotopy.
-/

open Set Function DecompositionSpace Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.DefectBordism

open StratifiedComplex

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- **Points and lines without walls.**  An isotopy that keeps the labels and rests near the ends
makes a homeomorphism of bordisms piecewise linear at the points of index zero, on the lines without
walls, at the vertices and at the points that go to vertices. -/
theorem exists_isotopy_isPLAt (W W' : DefectBordism M N) (g : W.complex.Space ≃ₜ W'.complex.Space)
    (hg : ∀ x, W'.complex.labelAt (g x) = W.complex.labelAt x) (hE : IsIdNearEnds W W' g) :
    ∃ (V : Set W'.complex.Space) (Φ : SupportedIsotopy W'.complex.Space Vᶜ), IsOpen V ∧
      (∀ y : W'.complex.Space, (∀ v, y.1 v ≠ 0 → v ∈ W'.endVertices) → y ∈ V) ∧
      (∀ t y, W'.complex.labelAt (Φ.slice t y) = W'.complex.labelAt y) ∧
      ∀ x : W.complex.Space, x ∈ W.complex.bare ∨ (W.complex.support x.1).card = 1 ∨
        (W'.complex.support (Φ.slice 1 (g x)).1).card = 1 →
          IsPLAt (fun x => Φ.slice 1 (g x)) x := by
  obtain ⟨P, Q, e, e', κ, hF, he, he', hP, hQ⟩ := exists_isFramed W W' g hg hE
  set h := (e.toHomeomorph.trans g).trans e'.toHomeomorph.symm with hh
  have heh : ∀ x, e'.toHomeomorph (h x) = g (e.toHomeomorph x) := fun x =>
    e'.toHomeomorph.apply_symm_apply _
  -- vertices off the ends go to vertices off the ends
  have hsingle : ∀ {a b : ℕ}, (Pi.single b (1 : ℝ) : ℕ → ℝ) a ≠ 0 → a = b := fun h => by
    by_contra hn
    exact h (Pi.single_eq_of_ne hn _)
  have hκ : ∀ v ∈ P.vertices, v ∉ W.endVertices → κ v ∉ W'.endVertices := fun v hv hvE hκv => by
    obtain ⟨κ₀, h1, h2, h3⟩ := hE
    have h4 : ∀ w ∈ W.endVertices, κ₀ w = κ v → False := fun w hw hκw => by
      have hwW := W.endVertices_subset hw
      let y : W.complex.Space := ⟨_, single_mem_points hwW⟩
      obtain ⟨x, hx⟩ := e.toHomeomorph.surjective y
      have h5 : x.1 = Pi.single w 1 := by
        rw [← he x ⟨w, hw, .inr (by rw [hx]; simp [y])⟩, hx]
      have h6 : (g y).1 = Pi.single (κ₀ w) 1 :=
        apply_vertex_eq h3 hw (by rwa [Finset.pair_eq_singleton]) rfl
      have h7 := he' (h x) ⟨κ₀ w, hκw ▸ hκv, .inr (by rw [heh, hx, h6]; simp)⟩
      rw [heh, hx, h6, hF.apply_vertex x w h5] at h7
      have h8 : κ₀ w = κ w := hsingle (by rw [← h7]; simp)
      have hwP : w ∈ P.vertices :=
        mem_vertices_of_mem x.2.2.2.1 ((ne_zero_iff_mem_support x w).1 (by simp [h5]))
      exact hvE (hF.injOn hv hwP (hκw.symm.trans h8) ▸ hw)
    rcases hκv with ⟨u, hu, hu'⟩ | ⟨u, hu, hu'⟩
    · exact h4 _ (.inl ⟨u, hu, rfl⟩) ((h1 u hu).trans hu')
    · exact h4 _ (.inr ⟨u, hu, rfl⟩) ((h2 u hu).trans hu')
  have hmodP : ∀ v ∈ P.vertices, v ∉ W.endVertices → IsModelledAt D.adjacency P v :=
      fun v hv hvE => by
    let x : P.Space := ⟨_, single_mem_points hv⟩
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces (e.toHomeomorph x).2.2.2.1
    have ha0 := (ne_zero_iff_mem_support _ a).2 ha
    have haE : a ∉ W.endVertices := fun haE => hvE <| by
      rw [he x ⟨a, haE, .inr ha0⟩] at ha0
      exact hsingle ha0 ▸ haE
    exact FurtherTheory.PointDefects.isModelledAt_of_iso e (W.isModelled a
      (mem_vertices_of_mem (e.toHomeomorph x).2.2.2.1 ha) (fun h => haE (.inl h))
      fun h => haE (.inr h)) x rfl (((e.toHomeomorph x).2.1 a).lt_of_ne' ha0)
  have hmodQ : ∀ v ∈ P.vertices, v ∉ W.endVertices → IsModelledAt D.adjacency Q (κ v) :=
      fun v hv hvE => by
    let x : P.Space := ⟨_, single_mem_points hv⟩
    have hx : (h x).1 = Pi.single (κ v) 1 := hF.apply_vertex x v rfl
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces (e'.toHomeomorph (h x)).2.2.2.1
    have ha0 := (ne_zero_iff_mem_support _ a).2 ha
    have haE : a ∉ W'.endVertices := fun haE => hκ v hv hvE <| by
      rw [he' _ ⟨a, haE, .inr ha0⟩, hx] at ha0
      exact hsingle ha0 ▸ haE
    exact FurtherTheory.PointDefects.isModelledAt_of_iso e' (W'.isModelled a
      (mem_vertices_of_mem (e'.toHomeomorph (h x)).2.2.2.1 ha) (fun h => haE (.inl h))
      fun h => haE (.inr h)) (h x) hx (((e'.toHomeomorph (h x)).2.1 a).lt_of_ne' ha0)
  obtain ⟨Φ, hΦl, hΦv, hΦ⟩ := hF.exists_isotopy_isPLAt hmodP hmodQ
  -- the isotopy in the second bordism
  let K : Set Q.Space := {y | ∃ v ∈ P.vertices, v ∉ W.endVertices ∧ 1 / 4 ≤ y.1 (κ v)}
  have hK : IsCompact K := by
    have h1 : K = ⋃ v ∈ {v | v ∈ P.vertices ∧ v ∉ W.endVertices}, {y | 1 / 4 ≤ y.1 (κ v)} := by
      ext y
      simp [K, and_assoc]
    have h2 : {v | v ∈ P.vertices ∧ v ∉ W.endVertices}.Finite :=
      P.vertexFinset.finite_toSet.subset fun v hv => mem_vertexFinset.2 hv.1
    have h3 (v : ℕ) : IsClosed {y : Q.Space | 1 / 4 ≤ y.1 (κ v)} :=
      isClosed_le continuous_const ((continuous_apply (κ v)).comp continuous_subtype_val)
    rw [h1]
    exact (h2.isClosed_biUnion fun v _ => h3 v).isCompact
  obtain ⟨Ψ, hΨ⟩ := SupportedIsotopy.exists_extension e'.toHomeomorph.isOpenEmbedding hK
    (Φ.mono fun y ⟨v, hv, hvE, hy⟩ => ⟨v, hv, hvE, hy.le⟩)
  have hΨ' : ∀ t y, Ψ.slice t (e'.toHomeomorph y) = e'.toHomeomorph (Φ.slice t y) := hΨ
  refine ⟨(e'.toHomeomorph '' K)ᶜ, Ψ.mono (compl_compl _).ge,
    (hK.image e'.toHomeomorph.continuous).isClosed.isOpen_compl, ?_, fun t y => ?_, fun x hx => ?_⟩
  · rintro y hy ⟨z, ⟨v, hv, hvE, hz⟩, rfl⟩
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces (e'.toHomeomorph z).2.2.2.1
    have ha := (ne_zero_iff_mem_support _ a).2 ha
    refine hκ v hv hvE (hy _ ?_)
    rw [he' z ⟨a, hy a ha, .inr ha⟩]
    linarith
  · obtain ⟨z, rfl⟩ := e'.toHomeomorph.surjective y
    show W'.complex.labelAt (Ψ.slice t (e'.toHomeomorph z)) = _
    rw [hΨ', e'.labelAt_eq, e'.labelAt_eq, hΦl]
  · obtain ⟨p, rfl⟩ := e.toHomeomorph.surjective x
    have hp : (P.support p.1).card = 1 ∨ P.IsBareAt p := by
      rcases hx with ⟨y, hy, h0 | ⟨h1, h2⟩⟩ | hx | hx
      · rw [e.labelAt_eq] at hy
        have h1 := P.card_le hy
        have h2 := (nonempty_of_mem_faces p.2.2.2.1).card_pos
        exact .inl (by omega)
      · exact .inr ((isBareAt_apply_iff e.toHomeomorph e.labelAt_eq).1 ⟨y, hy, h1, h2⟩)
      · exact .inl (hP p hx)
      · let q := h.symm (Φ.slice 1 (h p))
        have hq : h q = Φ.slice 1 (h p) := h.apply_symm_apply _
        have h1 : (P.support q.1).card = 1 := hQ q <| by
          rw [← heh, hq, ← hΨ', heh]
          exact hx
        have h2 := hΦv q h1
        rw [hq, (Φ.slice 1).injective.eq_iff, ← hq] at h2
        exact .inl (h.injective h2 ▸ h1)
    have h1 := (e'.isPL _).comp (hΦ p hp) ((Φ.slice 1).continuous.comp h.continuous).continuousAt
    have h2 := PL.IsAffineSelectionAt.comp (f' := e.toHomeomorph.symm) (x := e.toHomeomorph p)
      (by rwa [e.toHomeomorph.symm_apply_apply]) (e.isPL_symm _)
      e.toHomeomorph.symm.continuous.continuousAt
    refine h2.congr_of_eventuallyEq (.of_forall fun x => congrArg Subtype.val ?_)
    show Ψ.slice 1 (g x) = e'.toHomeomorph (Φ.slice 1 (h (e.toHomeomorph.symm x)))
    rw [← hΨ', heh, e.toHomeomorph.apply_symm_apply]

end DefectTQFT.DefectBordism
