/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Sorting
import Canon.Triangulation.TwistedBoundary

/-!
# Quantities invariant under the changes of a triangulation with degrees

A quantity of oriented triangulations with degrees that is unchanged by gauges at inner vertices,
bistellar moves inside, changes of order at inner edges and homeomorphisms fixing the boundary is
the same on the two ends of a chain of completions.

## Main definitions

* `DefectTQFT.NamedTriangulation.IsCompletion`: completions by a vertex beyond the boundary.
* `DefectTQFT.IsChangeInvariant`: the four invariances.

## Main results

* `DefectTQFT.IsChangeInvariant.eq_of_labelledChain`: the two ends have the same value.
-/

open Function Set
open DefectTQFT.Away
open Canon.Stellar (baseFaces push)
open StateSum (gaugeDeg IsFlatOn)

noncomputable section

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {G : Type*} [Group G] {α : Sort*} {d : ℕ}

/-- The degrees of a named triangulation read off degrees on the names. -/
def NamedTriangulation.degrees (p : NamedTriangulation W ℕ) (D : ℕ → ℕ → G)
    (u v : Fin p.T.numVertices) : G :=
  D (p.name u) (p.name v)

variable (I) in
/-- A complex completes a named triangulation when its faces off the apex are those of the
triangulation, its links off the apex are spheres and the boundary of the space lies below the
apex. -/
structure NamedTriangulation.IsCompletion (p : NamedTriangulation W ℕ) (d : ℕ)
    (X : Set (Finset (Option ℕ))) : Prop where
  isFiniteComplex : Pachner.IsFiniteComplex X
  apex_mem : {none} ∈ X
  faces_eq : p.faces = base X
  sphereLinks : SphereLinks none (d + 2) X
  boundary : ∀ z, p.T.toHomeomorph z ∈ I.boundary W → InFaces (apexFaces X) (p.coord z)

/-- A quantity of triangulations with signs and degrees is **invariant under changes** when
gauges at inner vertices, bistellar moves inside, changes of order at inner edges and
homeomorphisms fixing the boundary keep it. -/
structure IsChangeInvariant (o : Manifold.Orientation I W)
    (v : ∀ T : TriangulationB W, (T.Simplex (d + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α) : Prop where
  /-- Gauges that are trivial below the apex of a completion. -/
  gauge : ∀ (p : NamedTriangulation W ℕ) (X : Set (Finset (Option ℕ)))
    (ε : p.T.Simplex (d + 1) → ℤˣ) (D D' : ℕ → ℕ → G) (l : ℕ → G), p.IsCompletion I d X →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) → (∀ x, {x} ∈ apexFaces X → l x = 1) →
    (∀ x y, {x, y} ∈ p.faces → D' x y = gaugeDeg l D x y) →
    v p.T ε (p.degrees D') = v p.T ε (p.degrees D)
  /-- Bistellar moves inside: the vertices in both keep their order, new ones come last. -/
  move : ∀ (p q : NamedTriangulation W ℕ) (A Q : Finset ℕ) (ε : p.T.Simplex (d + 1) → ℤˣ)
    (ε' : q.T.Simplex (d + 1) → ℤˣ) (D D' : ℕ → ℕ → G), p.IsExchangeOf q A Q →
    Pachner.IsAdmissible (some (d + 2)) p.faces A Q →
    (∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ I.boundary W) →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    Manifold.IsFundamentalCycle o (q.T.signedChain ε') →
    Agree A Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')) →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) → (∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ)) →
    (∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) →
    v q.T ε' (q.degrees D') = v p.T ε (p.degrees D)
  /-- Two vertices change places in the order, their pair not below the apex of a completion. -/
  swap : ∀ (p q : NamedTriangulation W ℕ) (X : Set (Finset (Option ℕ))) (a b : ℕ)
    (ε : p.T.Simplex (d + 1) → ℤˣ) (ε' : q.T.Simplex (d + 1) → ℤˣ) (D : ℕ → ℕ → G), a ≠ b →
    p.IsReorderOf q a b → p.IsCompletion I d X → {a, b} ∉ apexFaces X →
    Manifold.IsFundamentalCycle o (p.T.signedChain ε) →
    Manifold.IsFundamentalCycle o (q.T.signedChain ε') →
    push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T ε') →
    (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) →
    v q.T ε' (q.degrees D) = v p.T ε (p.degrees D)
  /-- Homeomorphisms that fix the boundary and keep the orientation. -/
  homeo : ∀ (T : TriangulationB W) (e : W ≃ₜ W) (ε : T.Simplex (d + 1) → ℤˣ)
    (h : Fin T.numVertices → Fin T.numVertices → G), (∀ x ∈ I.boundary W, e x = x) →
    Manifold.IsFundamentalCycle o (T.signedChain ε) →
    Manifold.IsFundamentalCycle o
      ((TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).signedChain ε) →
    v (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) ε h = v T ε h

namespace IsChangeInvariant

/-- Signs with the same values are equal. -/
theorem signs_eq_of_push_eq {p : NamedTriangulation W ℕ} {ε ε' : p.T.Simplex d → ℤˣ}
    (h : ⇑(push p.name (signedTuples p.T ε)) = ⇑(push p.name (signedTuples p.T ε'))) : ε = ε' := by
  funext s
  have h₁ := push_signedTuples_vertex_comp (φ := p.name) (ε := ε) s 1
  have h₂ := push_signedTuples_vertex_comp (φ := p.name) (ε := ε') s 1
  rw [h] at h₁
  exact Units.ext (by simpa using h₁.symm.trans h₂)

variable {p₀ : NamedTriangulation W ℕ} {B : Set (Finset ℕ)} {r : ℕ → ℕ}

/-- What a chain of named triangulations keeps: the boundary faces with their points and their
order. -/
structure Keeps (p₀ p : NamedTriangulation W ℕ) (B : Set (Finset ℕ)) (r : ℕ → ℕ) : Prop where
  subset : ∀ t ∈ B, t ∈ p.faces
  apply_eq : ∀ w z, InFaces B (p₀.coord w) → p₀.coord w = p.coord z →
    p₀.T.toHomeomorph w = p.T.toHomeomorph z
  lt : ∀ i j, i < j → {p.name i, p.name j} ∈ B → r (p.name i) < r (p.name j)

omit [ChartedSpace H W] [IsManifold I 1 W] in
/-- A coinciding triangulation that keeps the order on `B` keeps it all. -/
theorem Keeps.of_coincide {p q : NamedTriangulation W ℕ} (h : Keeps p₀ p B r)
    (hco : NamedTriangulation.Coincide p q) (hsub : ∀ t ∈ B, t ∈ q.faces)
    (hlt : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' → i < j →
      {p.name i, p.name j} ∈ B → i' < j') : Keeps p₀ q B r := by
  refine ⟨hsub, fun w z hw e => ?_, fun i' j' hij hB => ?_⟩
  · obtain ⟨t, ht, hrest⟩ := id hw
    obtain ⟨z', hz'⟩ := p.exists_coord_eq (x := p₀.coord w) ⟨t, h.subset t ht, hrest⟩
    exact (h.apply_eq w z' hw hz'.symm).trans (hco z' z (hz'.trans e))
  · have hmem : ∀ x ∈ ({q.name i', q.name j'} : Finset ℕ), ∃ i, p.name i = x := fun x hx => by
      obtain ⟨s, -, hs⟩ := h.subset _ hB
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((show s.image p.name = _ from hs).symm ▸ hx)
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hmem _ (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases lt_trichotomy i j with hlt' | rfl | hgt
    · exact hi ▸ hj ▸ h.lt i j hlt' (hi ▸ hj ▸ hB)
    · exact absurd (q.name.injective (hi.symm.trans hj)) hij.ne
    · exact absurd (hlt j i j' i' hj hi hgt (by rwa [hi, hj, Finset.pair_comm])) hij.not_gt

variable [T2Space W] {o : Manifold.Orientation I W}
  {v : ∀ T : TriangulationB W, (T.Simplex (d + 1) → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

open Classical in
/-- **The two ends of a chain have the same value.** -/
theorem eq_of_labelledChain (hv : IsChangeInvariant o v) {p p' : NamedTriangulation W ℕ}
    {ε : p.T.Simplex (d + 1) → ℤˣ} {ε' : p'.T.Simplex (d + 1) → ℤˣ}
    {s t : LabelState (Option ℕ) G (d + 1)} (hch : LabelledChain none s t)
    (hfin : Pachner.IsFiniteComplex s.1) (hlinks : SphereLinks none (d + 2) s.1)
    (hnone : {none} ∈ s.1) (hp : p.faces = base s.1) (hp' : p'.faces = base t.1)
    (hcyc : IsTopCycle (d + 1) s.1 s.2.1) (hflat : IsFlatOff none s.1 s.2.2)
    (hbd : ∀ z, p.T.toHomeomorph z ∈ I.boundary W ↔ InFaces (apexFaces s.1) (p.coord z))
    (hfix : ∀ z z', InFaces (apexFaces s.1) (p.coord z) → p.coord z = p'.coord z' →
      p.T.toHomeomorph z = p'.T.toHomeomorph z')
    (hord : ∀ i j i' j', p.name i = p'.name i' → p.name j = p'.name j' →
      {p.name i, p.name j} ∈ apexFaces s.1 → i < j → i' < j')
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hC : baseCycle s.2.1 = ⇑(push p.name (signedTuples p.T ε)))
    (hε' : Manifold.IsFundamentalCycle o (p'.T.signedChain ε'))
    (hC' : baseCycle t.2.1 = ⇑(push p'.name (signedTuples p'.T ε'))) :
    v p'.T ε' (p'.degrees fun a b => t.2.2 (some a) (some b)) =
      v p.T ε (p.degrees fun a b => s.2.2 (some a) (some b)) := by
  obtain ⟨q, hq, hnamed, htfin, hapex, -⟩ := exists_namedChain hch hfin hp
  set B : Set (Finset ℕ) := apexFaces s.1
  have hBdown : ∀ {a b : Finset ℕ}, a ∈ B → b ⊆ a → b ∈ B := fun ha hb =>
    hfin.mem_of_subset ha (Finset.insert_subset_insert _ (Finset.image_subset_image hb))
  have hBp : ∀ a ∈ B, a ∈ p.faces := fun a ha =>
    hp ▸ hfin.mem_of_subset ha (Finset.subset_insert _ _)
  let r : ℕ → ℕ := Function.extend p'.name (fun i => (i : ℕ)) fun _ => 0
  have hr : ∀ i, r (p'.name i) = i := fun i => p'.name.injective.extend_apply _ _ i
  have hBp' : ∀ a ∈ B, a ∈ p'.faces := fun a ha => by
    rw [hp']
    exact htfin.mem_of_subset (show a ∈ apexFaces t.1 from hapex ▸ ha) (Finset.subset_insert _ _)
  have hlt₀ : ∀ i j, i < j → {p.name i, p.name j} ∈ B → r (p.name i) < r (p.name j) :=
    fun i j hij hB => by
      obtain ⟨u, -, hu⟩ := hBp' _ hB
      have hu' : u.image p'.name = {p.name i, p.name j} := hu
      obtain ⟨i', -, hi⟩ := Finset.mem_image.1 (hu'.symm ▸ Finset.mem_insert_self (p.name i) _)
      obtain ⟨j', -, hj⟩ := Finset.mem_image.1
        (hu'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (p.name j)))
      rw [← hi, ← hj, hr, hr]
      exact hord i j i' j' hi.symm hj.symm hB hij
  -- the boundary is carried by `B`
  have hbdB : ∀ {a : NamedTriangulation W ℕ}, Keeps p a B r → ∀ z,
      a.T.toHomeomorph z ∈ I.boundary W → InFaces B (a.coord z) := by
    intro a ha z hzb
    obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (a.T.toHomeomorph z)
    obtain ⟨u, hu, hrest⟩ := (hbd w).1 (hw ▸ hzb)
    obtain ⟨z', hz'⟩ := a.exists_coord_eq (x := p.coord w) ⟨u, ha.subset u hu, hrest⟩
    obtain rfl : z' = z := a.T.toHomeomorph.injective
      ((ha.apply_eq w z' ⟨u, hu, hrest⟩ hz'.symm).symm.trans hw)
    exact hz'.symm ▸ ⟨u, hu, hrest⟩
  -- no boundary point off `B`
  have hbd' : ∀ {a : NamedTriangulation W ℕ}, Keeps p a B r → ∀ {A : Finset ℕ}, A ∉ B → ∀ z,
      (∀ x ∈ A, a.coord z x ≠ 0) → a.T.toHomeomorph z ∉ I.boundary W := by
    intro a ha A hA z hz hzb
    obtain ⟨u, hu, -, hsupp, -⟩ := hbdB ha z hzb
    exact hA (hBdown hu fun x hx => by_contra fun hxu => hz x hx (hsupp x hxu))
  have hflatT : ∀ {a : NamedState W ℕ G (d + 1)}, a.1.faces = base a.2.1 →
      IsFlatOff none a.2.1 a.2.2.2 → ∀ u ∈ a.1.faces,
        IsFlatOn (fun x y => a.2.2.2 (some x) (some y)) (u : Set ℕ) := by
    intro a hf hfl u hu
    refine (hfl (u.image some) (show u ∈ base a.2.1 from hf ▸ hu) (by simp)).comp
      (π := some) fun x hx => ?_
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))
  -- the invariant along the chain
  have main : ∀ a : NamedState W ℕ G (d + 1),
      Relation.ReflTransGen NamedStep ((p, s) : NamedState W ℕ G (d + 1)) a →
      a.1.faces = base a.2.1 ∧ IsTopCycle (d + 1) a.2.1 a.2.2.1 ∧
      IsFlatOff none a.2.1 a.2.2.2 ∧ apexFaces a.2.1 = B ∧
      (Pachner.IsFiniteComplex a.2.1 ∧ SphereLinks none (d + 2) a.2.1 ∧ {none} ∈ a.2.1) ∧
      Keeps p a.1 B r ∧
      a.1.IsSigned o a.2.2.1 ∧ ∀ εa : a.1.T.Simplex (d + 1) → ℤˣ,
        baseCycle a.2.2.1 = ⇑(push a.1.name (signedTuples a.1.T εa)) →
          v a.1.T εa (a.1.degrees fun x y => a.2.2.2 (some x) (some y)) =
            v p.T ε (p.degrees fun x y => s.2.2 (some x) (some y)) := by
    intro a ha
    induction ha with
    | refl =>
      refine ⟨hp, hcyc, hflat, rfl, ⟨hfin, hlinks, hnone⟩, ⟨hBp, fun w z _ e => ?_, hlt₀⟩,
        ⟨ε, hε, hC⟩, fun εa he => ?_⟩
      · exact congrArg _ (p.coord_injective e)
      · rw [signs_eq_of_push_eq (he.symm.trans hC)]
    | @tail a b _ hstep ih =>
      obtain ⟨hfa, hca, hfla, hBa, ⟨hXa, hla, hna⟩, hka, hsa, hva⟩ := ih
      have hsb := hstep.isSigned hsa
      obtain ⟨-, hfb, -, hflb, hapx, hkind⟩ := id hstep
      obtain ⟨εa, hεa, hCa⟩ := id hsa
      rcases hkind with ⟨hmove, hage, A, Q, hadm, he, hag, hex⟩ | ⟨h₁, h₁', h₂, l, hl, hg⟩ |
        ⟨π, hπ, h₁, h₁', h₂, h₃⟩
      · have hAB : A ∉ B := fun hA => by
          have hA' : A ∈ apexFaces b.2.1 := hapx.symm ▸ hBa.symm ▸ hA
          rw [show apexFaces b.2.1 = {u | insert none (u.image some) ∈ b.2.1} from rfl, he] at hA'
          exact hA'.1 (Finset.subset_insert _ _)
        have hsub : ∀ u ∈ B, u ∈ b.1.faces := fun u hu => by
          rw [hex.faces_eq]
          exact ⟨fun hs => hAB (hBdown hu hs), Or.inl (hka.subset u hu)⟩
        obtain ⟨hK', -, -, A', Q', hAQ', hadm', hoA', hoQ', he', -⟩ := id hmove
        have hmv : Move none (d + 2) a.2.1 b.2.1 := ⟨hK', A', Q', hAQ', hadm', hoA', hoQ', he'⟩
        refine ⟨hfb, hmove.2.2.1, hflb, hapx.trans hBa, ⟨hmv.isFiniteComplex, hmv.sphereLinks hla,
          (hmv.mem_iff_of_apex_mem (Finset.mem_singleton_self none)).2 hna⟩,
          hka.of_coincide hex.coincide hsub
          (fun i j i' j' ei ej hij _ => hex.lt_of_lt i j i' j' ei ej hij), hsb, fun εb heb => ?_⟩
        obtain ⟨εb', hεb, hCb⟩ := id hsb
        rw [signs_eq_of_push_eq (heb.symm.trans hCb), ← hva εa hCa]
        refine hv.move a.1 b.1 A Q εa εb' _ _ hex hadm (hbd' hka hAB) hεa hεb
          (fun g h₁ h₂ => ?_) (hflatT hfa hfla) (hflatT hfb hflb) fun x y hx hy => ?_
        · rw [← hCa, ← hCb]
          refine hag (some ∘ g) (fun hs => h₁ ?_) fun hs => h₂ ?_ <;>
          · rw [← Finset.image_image,
              Finset.image_subset_image_iff (Option.some_injective ℕ)] at hs
            exact hs
        · rw [hfa] at hx
          rw [hfb] at hy
          have e : ({x, y} : Finset ℕ).image some = {some x, some y} := by
            rw [Finset.image_insert, Finset.image_singleton]
          exact hage _ _ (by simp) (by simp) (e ▸ hx) (e ▸ hy)
      · obtain ⟨a₁, a₂⟩ := a
        obtain ⟨b₁, b₂⟩ := b
        obtain rfl : b₁ = a₁ := h₁
        refine ⟨hfb, ?_, hflb, hapx.trans hBa, h₁'.symm ▸ ⟨hXa, hla, hna⟩, hka, hsb,
          fun εb heb => ?_⟩
        · rw [show b₂.1 = _ from h₁', show b₂.2.1 = _ from h₂]
          exact hca
        · rw [signs_eq_of_push_eq (heb.symm.trans
            ((congrArg baseCycle (show b₂.2.1 = _ from h₂)).trans hCa)), ← hva εa hCa]
          refine hv.gauge b₁ a₂.1 εa _ _ (fun x => l (some x))
            ⟨hXa, hna, hfa, hla, fun z hz => hBa.symm ▸ hbdB hka z hz⟩ hεa (hflatT hfa hfla)
            (fun x hx => hl _ ?_) fun x y hxy => hg _ _ (by simp) (by simp) ?_
          · rwa [apexFaces, Set.mem_ofPred_eq, Finset.image_singleton] at hx
          · rw [hfa] at hxy
            rwa [base, Set.mem_ofPred_eq, Finset.image_insert, Finset.image_singleton] at hxy
      · obtain ⟨b₁, b₂⟩ := b
        obtain rfl : b₁ = a.1.rename π := h₁
        have hfixB : ∀ u ∈ B, ∀ x ∈ u, π x = x := fun u hu x hx => hπ x <| by
          have : ({x} : Finset ℕ) ∈ apexFaces a.2.1 :=
            hBa ▸ hBdown hu (Finset.singleton_subset_iff.2 hx)
          rwa [apexFaces, Set.mem_ofPred_eq, Finset.image_singleton] at this
        have hsub : ∀ u ∈ B, u ∈ (a.1.rename π).faces := fun u hu => by
          obtain ⟨w, hw, hwu⟩ := hka.subset u hu
          rw [NamedTriangulation.faces_rename]
          exact ⟨u, hka.subset u hu, (Finset.image_congr fun x hx => hfixB u hu x hx).trans
            Finset.image_id⟩
        have hcy : IsTopCycle (d + 1) b₂.1 b₂.2.1 := by
          rw [show b₂.1 = _ from h₁', show b₂.2.1 = _ from h₂]
          exact hca.push _
        have hk : Keeps p (a.1.rename π) B r := by
          refine ⟨hsub, fun w z hw e => hka.apply_eq w z hw ?_, fun i j hij hB => ?_⟩
          · have e' := e.trans (a.1.coord_rename π z)
            obtain ⟨u, hu, -, hsupp, -⟩ := hw
            funext x
            have hx := congrFun e' (π x)
            rw [comp_apply, π.symm_apply_apply] at hx
            rw [← hx]
            by_cases hxu : x ∈ u
            · rw [hfixB u hu x hxu]
            · rw [hsupp x hxu, hsupp (π x) fun h => hxu ?_]
              rwa [π.injective (hfixB u hu _ h)] at h
          · have hi : π (a.1.name i) = a.1.name i := by
              have := hfixB _ hB _ (Finset.mem_insert_self _ _)
              exact π.injective this
            have hj : π (a.1.name j) = a.1.name j := by
              have := hfixB _ hB _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              exact π.injective this
            show r (π (a.1.name i)) < r (π (a.1.name j))
            have hB' : {a.1.name i, a.1.name j} ∈ B := by
              rw [← hi, ← hj]
              exact hB
            rw [hi, hj]
            exact hka.lt i j hij hB'
        refine ⟨hfb, hcy, hflb, hapx.trans hBa, h₁'.symm ▸ ⟨hXa.rename π.optionCongr,
          hla.rename π.optionCongr, {none}, hna, by simp⟩, hk, hsb, fun εb heb => ?_⟩
        obtain ⟨εb', hεb, hCb⟩ := id hsb
        -- the triangulation and its signs are the same
        have hsame : baseCycle a.2.2.1 = ⇑(push a.1.name (signedTuples a.1.T εb)) := by
          funext g
          have hb : baseCycle b₂.2.1 (π ∘ g) =
              push (a.1.rename π).name (signedTuples a.1.T εb) (π ∘ g) := congrFun heb (π ∘ g)
          rw [show b₂.2.1 = _ from h₂] at hb
          have e : push (a.1.rename π).name (signedTuples a.1.T εb) =
              push π (push a.1.name (signedTuples a.1.T εb)) :=
            (Canon.Stellar.push_push a.1.name π _).symm
          rw [e, Canon.Stellar.push, Finsupp.mapDomain_apply π.injective.comp_left] at hb
          refine Eq.trans ?_ hb
          exact congrArg a.2.2.1 (funext fun i => by simp [← Equiv.optionCongr_symm])
        rw [← hva εb hsame]
        refine congrArg (v a.1.T εb) (funext fun u => funext fun w => ?_)
        show b₂.2.2 (some (π (a.1.name u))) (some (π (a.1.name w))) = _
        rw [show b₂.2.2 = _ from h₃]
        simp [pullDeg, NamedTriangulation.degrees, ← Equiv.optionCongr_symm]
  obtain ⟨-, hct, hflt, hBt, ⟨hXt, hlt, hnt⟩, hkq, ⟨εq, hεq, hCq⟩, hvq⟩ := main (q, t) hnamed
  rw [← hvq εq hCq]
  -- into the order of the second
  have hfq : q.faces = p'.faces := hq.trans hp'.symm
  have hrq : Injective (r ∘ q.name) := by
    have hx : ∀ i, ∃ i', p'.name i' = q.name i := fun i => by
      have hi' : ({i} : Finset _).image q.name ∈ p'.faces :=
        hfq ▸ (show _ ∈ q.faces from ⟨{i}, Or.inr (q.T.singleton_mem i), rfl⟩)
      obtain ⟨u, -, hu⟩ := hi'
      have hu' : u.image p'.name = {q.name i} := (show u.image p'.name = _ from hu).trans
        (Finset.image_singleton _ _)
      obtain ⟨i', -, hi⟩ := Finset.mem_image.1 (hu'.symm ▸ Finset.mem_singleton_self (q.name i))
      exact ⟨i', hi⟩
    intro i j e
    obtain ⟨i', hi⟩ := hx i
    obtain ⟨j', hj⟩ := hx j
    simp only [comp_apply, ← hi, ← hj, hr] at e
    exact q.name.injective (hi ▸ hj ▸ congrArg p'.name (Fin.ext e))
  obtain ⟨q', hmono, hsort⟩ := NamedTriangulation.exists_sorted r B q hrq hkq.lt
  set D : ℕ → ℕ → G := fun x y => t.2.2 (some x) (some y)
  have hzero : ∀ f : Fin (d + 1) → ℕ, Finset.univ.image f ∉ B →
      ∑ᶠ x, push q.name (signedTuples q.T εq) (Fin.cons x f) = 0 := fun f hf => by
    rw [← hCq, finsum_baseCycle_cons hct, neg_eq_zero]
    refine not_not.1 fun hne => hf (hBt ▸ ?_)
    have hm := (hct.mem_of_ne_zero _ hne).2
    have e : Finset.univ.image (Fin.cons none (some ∘ f) : Fin (d + 2) → Option ℕ) =
        insert none ((Finset.univ.image f).image some) := by
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    rw [e] at hm
    exact hm
  -- one change of order
  have step : ∀ {x y : NamedTriangulation W ℕ} {a b : ℕ}, x.faces = q.faces → Keeps p x B r →
      a ≠ b → {a, b} ∉ B → x.IsReorderOf y a b → ∀ {εx : x.T.Simplex (d + 1) → ℤˣ},
      Manifold.IsFundamentalCycle o (x.T.signedChain εx) →
      push x.name (signedTuples x.T εx) = push q.name (signedTuples q.T εq) →
      ∃ εy : y.T.Simplex (d + 1) → ℤˣ, Manifold.IsFundamentalCycle o (y.T.signedChain εy) ∧
        push y.name (signedTuples y.T εy) = push q.name (signedTuples q.T εq) ∧
        v y.T εy (y.degrees D) = v x.T εx (x.degrees D) := by
    intro x y a b hx hkx hne hnB hre εx hεx hpx
    obtain ⟨εy, hεy, hpy⟩ := hre.exists_signs hεx fun f hf => by
      rw [hpx]
      exact hzero f fun hB => hnB (hBdown hB hf)
    refine ⟨εy, hεy, hpy.symm.trans hpx, hv.swap x y t.1 a b εx εy D hne hre
      ⟨hXt, hnt, hx.trans hq, hlt, fun z hz => hBt.symm ▸ hbdB hkx z hz⟩ (fun h => hnB (hBt ▸ h))
      hεx hεy hpy ?_⟩
    exact hx ▸ hflatT (a := (q, t)) hq hflt
  have hsorted : ∀ y, Relation.ReflTransGen (fun p q : NamedTriangulation W ℕ =>
      ∃ a b, a ≠ b ∧ {a, b} ∉ B ∧ p.IsReorderOf q a b) q y →
      y.faces = q.faces ∧ Keeps p y B r ∧ ∃ εy : y.T.Simplex (d + 1) → ℤˣ,
        Manifold.IsFundamentalCycle o (y.T.signedChain εy) ∧
        push y.name (signedTuples y.T εy) = push q.name (signedTuples q.T εq) ∧
        v y.T εy (y.degrees D) = v q.T εq (q.degrees D) := by
    intro y hy
    induction hy with
    | refl => exact ⟨rfl, hkq, εq, hεq, rfl, rfl⟩
    | @tail x y _ hstep ih =>
      obtain ⟨a, b, hne, hnB, hre⟩ := hstep
      obtain ⟨hx, hkx, εx, hεx, hpx, hvx⟩ := ih
      obtain ⟨εy, hεy, hpy, hvy⟩ := step hx hkx hne hnB hre hεx hpx
      refine ⟨hre.faces_eq.trans hx, hkx.of_coincide hre.coincide
        (fun u hu => hre.faces_eq.symm ▸ hkx.subset u hu) fun i j i' j' ei ej hij hB =>
          hre.lt_of_lt i j i' j' ei ej hij fun e => hnB (e ▸ hB), εy, hεy, hpy, hvy.trans hvx⟩
  obtain ⟨hf', hk', εs, hεs, hps, hvs⟩ := hsorted q' hsort
  rw [← hvs]
  -- onto the second by a homeomorphism
  have hfaces : q'.faces = p'.faces := hf'.trans hfq
  obtain ⟨e, he⟩ := q'.exists_homeomorph_of_faces_eq p' hfaces
  have hefix : ∀ x ∈ I.boundary W, e x = x := fun x hx => by
    obtain ⟨w, rfl⟩ := p.T.toHomeomorph.surjective x
    obtain ⟨u, hu, hrest⟩ := id ((hbd w).1 hx)
    obtain ⟨z, hz⟩ := q'.exists_coord_eq (x := p.coord w) ⟨u, hk'.subset u hu, hrest⟩
    obtain ⟨z', hz'⟩ := p'.exists_coord_eq (x := p.coord w) ⟨u, hBp' u hu, hrest⟩
    rw [hk'.apply_eq w z ⟨u, hu, hrest⟩ hz.symm, he z z' (hz.trans hz'.symm),
      ← hfix w z' ⟨u, hu, hrest⟩ hz'.symm]
    exact (hk'.apply_eq w z ⟨u, hu, hrest⟩ hz.symm)
  -- the second, pulled back, is a change of order of the sorted one
  let q'' : NamedTriangulation W ℕ :=
    ⟨TriangulationB.ofHomeomorph p'.T.complex (p'.T.toHomeomorph.trans e.symm), p'.name⟩
  obtain ⟨a, -, ha⟩ := q'.isFiniteComplex_faces.exists_fresh ∅
  obtain ⟨b, hba, hb⟩ := q'.isFiniteComplex_faces.exists_fresh {a}
  have hre : q'.IsReorderOf q'' a b := by
    refine ⟨hfaces.symm, fun z z' h => ?_, fun i j i' j' ei ej hij _ => ?_⟩
    · show _ = e.symm (p'.T.toHomeomorph z')
      rw [← he z z' h, e.symm_apply_apply]
    · have := hmono hij
      simp only [comp_apply] at this
      rw [show q'.name i = p'.name i' from ei, show q'.name j = p'.name j' from ej, hr, hr] at this
      exact this
  have hnab : ({a, b} : Finset ℕ) ∉ B := fun hB =>
    ha {a, b} (hfaces.symm ▸ hBp' _ hB) (Finset.mem_insert_self a _)
  obtain ⟨ε'', hε'', hp'', hv''⟩ :=
    step hf' hk' (fun e => hba (Finset.mem_singleton.2 e.symm)) hnab hre hεs hps
  rw [← hv'']
  obtain rfl : ε'' = ε' := signs_eq_of_push_eq (p := p') <| by
    show ⇑(push q''.name (signedTuples q''.T ε'')) = _
    rw [hp'', ← hCq, hC']
  exact (hv.homeo p'.T e.symm ε'' (p'.degrees D) (fun x hx => by
    rw [← hefix x hx, e.symm_apply_apply, hefix x hx]) hε' hε'').symm

end IsChangeInvariant

end DefectTQFT

end
