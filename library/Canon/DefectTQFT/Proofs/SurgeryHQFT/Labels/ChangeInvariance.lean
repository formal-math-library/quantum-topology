/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.VertexLast
import Canon.Lemmas.DefectTQFT.Pachner.Away.Renaming

/-!
# Changes of order and gauges from moves

In a three-dimensional space an inner edge is removed by a chain of moves inside, carried on the
two numberings at once; once it is gone they have one order on the edges. In the same way an
inner vertex is replaced by a new one, and a gauge at it is then trivial on the edges. So the
invariance under moves, congruence and homeomorphisms gives the invariance under all changes.

## Main results

* `DefectTQFT.IsMoveInvariant.exists_eq_moves`: twins along a chain of moves.
* `DefectTQFT.IsMoveInvariant.isChangeInvariant`: invariance under all changes.
-/

open Finset Function
open DefectTQFT.Away (InFaces SphereLinks Moves base exists_base_exchange)
open Canon.Stellar (push)
open StateSum (gaugeDeg IsFlatOn)

noncomputable section

namespace DefectTQFT

open NamedTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I 1 W] {G : Type*} [Group G] {α : Sort*} {o : Manifold.Orientation I W}
  {v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

/-- The trivial gauge changes no degree. -/
private theorem gaugeDeg_one (D : ℕ → ℕ → G) : gaugeDeg (1 : ℕ → G) D = D :=
  funext fun _ => funext fun _ => StateSum.gaugeDeg_of_eq_one D rfl rfl

omit [T2Space W] in
/-- A completed triangulation with signs is its own twin, the boundary below the apex. -/
theorem NamedTriangulation.IsCompletion.isTwin {d : ℕ} {p : NamedTriangulation W ℕ}
    {X : Set (Finset (Option ℕ))} (hX : p.IsCompletion I d X)
    {ε : p.T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε)) :
    IsTwin o (apexFaces X) p p ε ε :=
  IsTwin.refl
    { empty_mem := by simpa [apexFaces] using hX.apex_mem
      mem_of_subset := fun hs hts => hX.isFiniteComplex.mem_of_subset hs
        (insert_subset_insert _ (image_subset_image hts))
      bounded := hX.isFiniteComplex.bounded.imp' eraseNone fun U hU t ht x hx =>
        mem_eraseNone.2 (hU _ ht (mem_insert_of_mem (mem_image_of_mem _ hx))) }
    (fun t ht => hX.faces_eq.symm ▸ hX.isFiniteComplex.mem_of_subset ht (subset_insert _ _))
    hX.boundary hε

namespace IsMoveInvariant

variable (hv : IsMoveInvariant (d := 2) o v)
include hv

/-- **Twins along a chain of moves.** Both keep the quantity, with any gauge. -/
theorem exists_eq_moves {p q : NamedTriangulation W ℕ} {X Y : Set (Finset (Option ℕ))}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {η : q.T.Simplex (2 + 1) → ℤˣ} {D : ℕ → ℕ → G}
    (h : IsTwin o (apexFaces X) p q ε η) (hp : p.faces = base X)
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) (hmoves : Moves none (2 + 2) X Y) :
    ∃ (p' q' : NamedTriangulation W ℕ) (ε' : p'.T.Simplex (2 + 1) → ℤˣ)
      (η' : q'.T.Simplex (2 + 1) → ℤˣ) (D' : ℕ → ℕ → G),
      IsTwin o (apexFaces X) p' q' ε' η' ∧ p'.faces = base Y ∧
      (∀ s ∈ p'.faces, IsFlatOn D' (s : Set ℕ)) ∧
      (∀ S, SameOrderOff p q S → SameOrderOff p' q' S) ∧
      ∀ l : ℕ → G, v p'.T ε' (p'.degrees (gaugeDeg l D')) = v p.T ε (p.degrees (gaugeDeg l D)) ∧
        v q'.T η' (q'.degrees (gaugeDeg l D')) = v q.T η (q.degrees (gaugeDeg l D)) := by
  induction hmoves with
  | refl => exact ⟨p, q, ε, η, D, h, hp, hD, fun _ hS => hS, fun _ => ⟨rfl, rfl⟩⟩
  | tail hm hstep ih =>
    obtain ⟨p₁, q₁, ε₁, η₁, D₁, h₁, hp₁, hD₁, hS₁, hv₁⟩ := ih
    obtain ⟨hY, A', Q', hAQ, hadm', hoA, hoQ, rfl⟩ := hstep
    obtain ⟨A, Q, rfl, rfl, hex, hadm, hA, -, he⟩ := exists_base_exchange (B := apexFaces X) hY
      hAQ hadm' hoA hoQ fun t => (Moves.mem_iff_of_apex_mem hm (mem_insert_self none _)).symm
    obtain ⟨p₂, q₂, ε₂, η₂, D₂, hp₂, hq₂, h₂, hD₂, hage, hag, hag'⟩ :=
      h₁.exists_exchange_degrees (hp₁.symm ▸ hex) (hp₁.symm ▸ hadm) hA hD₁
    refine ⟨p₂, q₂, ε₂, η₂, D₂, h₂, by rw [hp₂.faces_eq, hp₁, he], hD₂,
      fun S hS => (hS₁ S hS).exchange h₁.faces_eq hp₂ hq₂, fun l => ?_⟩
    have hage' : ∀ a b, {a, b} ∈ p₁.faces → {a, b} ∈ p₂.faces →
        gaugeDeg l D₂ a b = gaugeDeg l D₁ a b := fun a b ha hb => by
      simp only [gaugeDeg, hage a b ha hb]
    have hflat₁ := fun s hs => (hD₁ s hs).gaugeDeg l
    have hflat₂ := fun s hs => (hD₂ s hs).gaugeDeg l
    obtain ⟨hl, hl'⟩ := hv₁ l
    rw [← hl, ← hl']
    exact ⟨hv.move_inside hp₂ (hp₁.symm ▸ hadm) (h₁.notMem_boundary hA).1 h₁.cycle h₂.cycle hag
        hflat₁ hflat₂ hage',
      hv.move_inside hq₂ (h₁.faces_eq.symm ▸ hp₁.symm ▸ hadm) (h₁.notMem_boundary hA).2
        h₁.cycle' h₂.cycle' hag' (h₁.faces_eq.symm ▸ hflat₁) (h₂.faces_eq.symm ▸ hflat₂)
        (by rwa [h₁.faces_eq, h₂.faces_eq])⟩

/-- Two vertices off the boundary change places. -/
theorem eq_of_isReorderOf {p q : NamedTriangulation W ℕ} {X : Set (Finset (Option ℕ))} {a b : ℕ}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {η : q.T.Simplex (2 + 1) → ℤˣ} {D : ℕ → ℕ → G} (hne : a ≠ b)
    (hre : p.IsReorderOf q a b) (hX : p.IsCompletion I 2 X) (hab : {a, b} ∉ apexFaces X)
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hη : Manifold.IsFundamentalCycle o (q.T.signedChain η))
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η))
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) :
    v q.T η (q.degrees D) = v p.T ε (p.degrees D) := by
  classical
  have h₀ := hX.isTwin hε
  have h : IsTwin o (apexFaces X) p q ε η :=
    ⟨hre.faces_eq, hre.coincide, h₀.bound_finite, h₀.bound_subset, h₀.boundary, hε, hη, hpush⟩
  -- without the edge the orders agree on all edges
  have done : ∀ {p q : NamedTriangulation W ℕ} {ε : p.T.Simplex (2 + 1) → ℤˣ}
      {η : q.T.Simplex (2 + 1) → ℤˣ} {D : ℕ → ℕ → G}, IsTwin o (apexFaces X) p q ε η →
      SameOrderOff p q {{a, b}} → (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) →
      {a, b} ∉ p.faces → v q.T η (q.degrees D) = v p.T ε (p.degrees D) :=
    fun h hord hD hnot => hv.congr _ _ _ _ _ _ h.faces_eq h.coincide
      (fun x y hxy => hord x y fun e => hnot (Set.mem_singleton_iff.1 e ▸ hxy)) h.cycle h.cycle'
      h.push_eq hD fun _ _ _ => rfl
  by_cases hedge : {a, b} ∈ p.faces
  swap
  · exact done h hre.sameOrderOff hD hedge
  -- star the edge
  set A : Finset (Option ℕ) := ({a, b} : Finset ℕ).image some
  have hA : A ∈ X := by rw [hX.faces_eq] at hedge; exact hedge
  obtain ⟨c, -, hc⟩ := hX.isFiniteComplex.exists_fresh ∅
  have hA2 : A.card = 2 := by
    rw [card_image_of_injective _ (Option.some_injective ℕ), card_pair hne]
  obtain ⟨hle, hsph⟩ := hX.sphereLinks.isSphere_link hX.isFiniteComplex (by omega)
    ((insert_nonempty a _).image _) (by simp) hA
  obtain ⟨p', q', ε', η', D', h', hp', hD', hord, hv'⟩ := hv.exists_eq_moves h hX.faces_eq hD
    (Away.moves_exchange_singleton hX.isFiniteComplex hX.apex_mem hA2.ge hA hab hle hsph hc).moves
  obtain ⟨hl, hl'⟩ := hv' 1
  simp only [gaugeDeg_one] at hl hl'
  rw [← hl, ← hl']
  refine done h' (hord _ hre.sameOrderOff) hD' ?_
  rw [hp']
  exact fun hm => hm.1 subset_rfl

/-- A gauge at one vertex off the boundary. -/
theorem eq_of_gauge_vertex {p : NamedTriangulation W ℕ} {X : Set (Finset (Option ℕ))} {u : ℕ}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {D D' : ℕ → ℕ → G} {l : ℕ → G} (hX : p.IsCompletion I 2 X)
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) (hl : ∀ x, x ≠ u → l x = 1)
    (hu : {u} ∉ apexFaces X) (hD' : ∀ x y, {x, y} ∈ p.faces → D' x y = gaugeDeg l D x y) :
    v p.T ε (p.degrees D') = v p.T ε (p.degrees D) := by
  classical
  have h := hX.isTwin hε
  have hid : ∀ {p : NamedTriangulation W ℕ} {ε : p.T.Simplex (2 + 1) → ℤˣ} {D D' : ℕ → ℕ → G},
      IsTwin o (apexFaces X) p p ε ε → (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) →
      (∀ x y, {x, y} ∈ p.faces → D' x y = D x y) →
      v p.T ε (p.degrees D') = v p.T ε (p.degrees D) :=
    fun h hD he => hv.congr _ _ _ _ _ _ rfl h.coincide (fun _ _ _ => id) h.cycle h.cycle rfl hD he
  have done : ∀ {p : NamedTriangulation W ℕ} {ε : p.T.Simplex (2 + 1) → ℤˣ} {D : ℕ → ℕ → G},
      IsTwin o (apexFaces X) p p ε ε → (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) →
      {u} ∉ p.faces → v p.T ε (p.degrees (gaugeDeg l D)) = v p.T ε (p.degrees D) :=
    fun {p ε D} h hD hnot => hid h hD fun x y hxy =>
      StateSum.gaugeDeg_of_eq_one D
        (hl x fun e => hnot (p.isFiniteComplex_faces.mem_of_subset hxy (by simp [e])))
        (hl y fun e => hnot (p.isFiniteComplex_faces.mem_of_subset hxy (by simp [e])))
  rw [hid h (fun s hs => (hD s hs).gaugeDeg l) hD']
  by_cases hmem : {u} ∈ p.faces
  swap
  · exact done h hD hmem
  -- replace the vertex
  obtain ⟨c, -, hc⟩ := hX.isFiniteComplex.exists_fresh ∅
  have huX : {some u} ∈ X := by
    rw [hX.faces_eq] at hmem
    simpa [base] using hmem
  obtain ⟨p', q', ε', η', D', h', hp', hD', -, hv'⟩ := hv.exists_eq_moves h hX.faces_eq hD
    (Away.carriesRename_swap (d := 2 + 1) hX.isFiniteComplex hX.sphereLinks (by omega) hX.apex_mem
      (v := some u) huX (fun hm => hu (by simpa [apexFaces] using hm)) hc).1
  have hstart := (hv' 1).1
  simp only [gaugeDeg_one] at hstart
  rw [← hstart, ← (hv' l).1]
  refine done (IsTwin.refl h'.bound_finite h'.bound_subset h'.boundary h'.cycle) hD' ?_
  rw [hp']
  rintro ⟨t, ht, he⟩
  have ht' : t = {c} := by
    have := congrArg (fun w : Finset (Option ℕ) => w.image (Equiv.swap (some u) c)) he
    simpa [image_image, show (⇑(Equiv.swap (some u) c) ∘ ⇑(Equiv.swap (some u) c)) = id from
      funext fun z => Equiv.swap_apply_self _ _ z] using this
  exact hc t ht (ht' ▸ mem_singleton_self c)

/-- A gauge that is trivial below the apex. -/
theorem eq_of_gauge {p : NamedTriangulation W ℕ} {X : Set (Finset (Option ℕ))}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {D D' : ℕ → ℕ → G} {l : ℕ → G} (hX : p.IsCompletion I 2 X)
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) (hl : ∀ x, {x} ∈ apexFaces X → l x = 1)
    (hD' : ∀ x y, {x, y} ∈ p.faces → D' x y = gaugeDeg l D x y) :
    v p.T ε (p.degrees D') = v p.T ε (p.degrees D) := by
  classical
  suffices key : ∀ (S : Finset ℕ) (l : ℕ → G) (D' : ℕ → ℕ → G),
      (∀ x, {x} ∈ apexFaces X → l x = 1) → (∀ x, {x} ∈ p.faces → x ∉ S → l x = 1) →
      (∀ x y, {x, y} ∈ p.faces → D' x y = gaugeDeg l D x y) →
      v p.T ε (p.degrees D') = v p.T ε (p.degrees D) by
    obtain ⟨U, hU⟩ := p.isFiniteComplex_faces.bounded
    exact key U l D' hl (fun x hx hxU => absurd (hU _ hx (mem_singleton_self x)) hxU) hD'
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro l D' _ hS hD'
    refine hv.congr p p ε ε D D' rfl (hX.isTwin hε).coincide (fun _ _ _ => id) hε hε rfl hD
      fun x y hxy => ?_
    rw [hD' x y hxy]
    have hm := fun {z : ℕ} (hz : z ∈ ({x, y} : Finset ℕ)) =>
      hS z (p.isFiniteComplex_faces.mem_of_subset hxy (singleton_subset_iff.2 hz)) (notMem_empty z)
    exact StateSum.gaugeDeg_of_eq_one D (hm (mem_insert_self x _))
      (hm (mem_insert_of_mem (mem_singleton_self y)))
  | insert u S _ ih =>
    intro l D' hl hS hD'
    by_cases hu : {u} ∈ apexFaces X
    · refine ih l D' hl (fun x hx hxS => ?_) hD'
      rcases eq_or_ne x u with rfl | hxu
      · exact hl x hu
      · exact hS x hx (by simp [hxu, hxS])
    rw [← ih (update l u 1) (gaugeDeg (update l u 1) D)
      (fun x hx => by rw [update_of_ne (show x ≠ u by rintro rfl; exact hu hx)]; exact hl x hx)
      (fun x hx hxS => ?_) fun _ _ _ => rfl]
    · refine hv.eq_of_gauge_vertex hX hε (fun s hs => (hD s hs).gaugeDeg _)
        (l := update 1 u (l u)) (fun x hx => update_of_ne hx _ _) hu fun x y hxy => ?_
      rw [hD' x y hxy]
      have key : ∀ z, l z = update (1 : ℕ → G) u (l u) z * update l u 1 z := fun z => by
        rcases eq_or_ne z u with rfl | hz
        · simp
        · simp [update_of_ne hz]
      simp only [gaugeDeg, key x, key y]
      group
    · rcases eq_or_ne x u with rfl | hxu
      · exact update_self _ _ _
      · rw [update_of_ne hxu]
        exact hS x hx (by simp [hxu, hxS])

/-- **Invariance under moves gives invariance under all changes.** -/
theorem isChangeInvariant : IsChangeInvariant (d := 2) o v where
  gauge _ _ _ _ _ _ hX hε hD hl hD' := hv.eq_of_gauge hX hε hD hl hD'
  move _ _ _ _ _ _ _ _ hex hadm hbd hε hε' hag hD hD' hage :=
    hv.move_inside hex hadm hbd hε hε' hag hD hD' hage
  swap _ _ _ _ _ _ _ _ hne hre hX hab hε hε' hpush hD :=
    hv.eq_of_isReorderOf hne hre hX hab hε hε' hpush hD
  homeo := hv.homeo

end IsMoveInvariant

end DefectTQFT

end
