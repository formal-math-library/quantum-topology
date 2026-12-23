/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.SignedChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingData
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.Purity
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarConnected
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingSystem

/-!
# The system of a filling

In a triangulation of a compact three-manifold with boundary the tetrahedra around a face are
joined through triangles, so its system is glued.  The free faces of the system of a filling are
the triangles of the marks of the two bases, in their orders.

## Main results

* `FieldTheoryResults.RimSystem.isGlued_ofTriangulation`: the system of a triangulation is glued.
* `FieldTheoryResults.RimSystem.freeFaces_fillingSystem`: the free faces of the system of a filling.
-/

open Function Set AlgebraicTopology HQFT HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open Relation (EqvGen ReflTransGen)
open scoped Manifold

universe w' v'

noncomputable section

namespace FieldTheoryResults.RimSystem

section Triangulation

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- A point of the coordinate simplex supported in a simplex is a point of it. -/
theorem exists_map_vertex_eq {d : ℕ} (s : T.Simplex d) {p : stdSimplex ℝ (Fin T.numVertices)}
    (h : ∀ v, (p : Fin T.numVertices → ℝ) v ≠ 0 → v ∈ s.1) :
    ∃ z : stdSimplex ℝ (Fin (d + 1)), stdSimplex.map s.vertex z = p := by
  classical
  have hsum : ∑ i, (p : Fin T.numVertices → ℝ) (s.vertex i) = 1 := by
    refine Eq.trans ?_ p.2.2
    show ∑ i, (p : Fin T.numVertices → ℝ) (s.1.orderEmbOfFin s.2.2 i) = _
    rw [← Finset.sum_image (f := (p : Fin T.numVertices → ℝ))
      (fun _ _ _ _ e => (s.1.orderEmbOfFin s.2.2).injective e), Finset.image_orderEmbOfFin_univ]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => not_not.1 fun h0 => hv (h v h0)
  refine ⟨⟨fun i => (p : Fin T.numVertices → ℝ) (s.vertex i), fun i => p.2.1 _, hsum⟩,
    stdSimplex.ext (funext fun v => ?_)⟩
  by_cases hv : v ∈ s.1
  · obtain ⟨i, rfl⟩ : v ∈ range (s.1.orderEmbOfFin s.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 hv
    exact s.map_apply_vertex _ i
  · rw [s.map_apply_of_notMem _ hv]
    exact (not_not.1 fun h0 => hv (h v h0)).symm

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The system of a triangulation is glued**: the tetrahedra around a face are joined through
triangles. -/
theorem isGlued_ofTriangulation (ε : T.Simplex 3 → ℤˣ)
    (hε : singularChainBoundary M 3 (T.signedChain ε) ∈
      singularChainsIn M ((𝓡∂ 3).boundary M) 2) :
    (TetraSystem.ofTriangulation T ε hε).IsGlued := by
  classical
  let e := Fintype.equivFin (T.Simplex 3)
  rintro ⟨t, y⟩ ⟨t', y'⟩ h
  obtain ⟨s, rfl⟩ := e.surjective t
  obtain ⟨s', rfl⟩ := e.surjective t'
  have h' : s.toSingular y = s'.toSingular y' := by
    simpa [TetraSystem.ofTriangulation, e] using h
  have he := TetraSystem.coe_map_eq_of_toSingular_eq T h'
  set p : stdSimplex ℝ (Fin T.numVertices) := stdSimplex.map s.vertex y with hp
  set K := Finset.univ.filter fun v => (p : Fin T.numVertices → ℝ) v ≠ 0 with hK
  have hKs : K ⊆ s.1 := fun v hv =>
    by_contra fun hn => (Finset.mem_filter.1 hv).2 (s.map_apply_of_notMem y hn)
  have hKs' : K ⊆ s'.1 := fun v hv =>
    by_contra fun hn => (Finset.mem_filter.1 hv).2 (by rw [he]; exact s'.map_apply_of_notMem y' hn)
  have hne : K.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have h1 : ∑ v, (p : Fin T.numVertices → ℝ) v = 1 := p.2.2
    simp [fun v => not_not.1 (hemp (Finset.mem_univ v))] at h1
  have hKf : K ∈ T.faces := T.down_closed _ s.2.1 _ hKs hne
  have hxK : (p : Fin T.numVertices → ℝ) ∈ Canon.openFace (K.map Canon.unitVertex) :=
    TetraSystem.mem_openFace_support p.2
  have hpX : (p : Fin T.numVertices → ℝ) ∈ T.toPolyhedral.geometricComplex.space :=
    T.toPolyhedral.space_geometricComplex.symm ▸
      T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) y
  obtain ⟨U, f, hf, hpU⟩ := T.isPLManifoldSet_toPolyhedral _ hpX
  have hfin : T.toPolyhedral.geometricComplex.faces.Finite := (Set.toFinite _).image _
  have hcard : ∀ u : T.Simplex 3, (u.1.map Canon.unitVertex).card = 3 + 1 := fun u => by
    rw [Finset.card_map, u.2.2]
  have chain := Canon.reflTransGen_adjAround hfin hf (Set.mem_image_of_mem _ hKf) hxK hpU
    (Set.mem_image_of_mem _ s.2.1) (Finset.map_subset_map.2 hKs) (hcard s)
    (Set.mem_image_of_mem _ s'.2.1) (Finset.map_subset_map.2 hKs') (hcard s')
  suffices key : ∀ q, ReflTransGen
      (Canon.AdjAround T.toPolyhedral.geometricComplex 3 (K.map Canon.unitVertex))
      (s.1.map Canon.unitVertex) q → ∀ u : T.Simplex 3, u.1.map Canon.unitVertex = q →
      ∀ z, (stdSimplex.map u.vertex z : Fin T.numVertices → ℝ) = p →
      EqvGen (TetraSystem.ofTriangulation T ε hε).Glue (e s, y) (e u, z) from
    key _ chain s' rfl y' he.symm
  intro q hq
  induction hq with
  | refl =>
    intro u hu z hz
    obtain rfl : u = s := Subtype.ext (Finset.map_injective _ hu)
    obtain rfl : z = y := TetraSystem.eq_of_map_eq T hz
    exact EqvGen.refl _
  | tail _ hab ih =>
    intro u hu z hz
    obtain ⟨⟨ha, hKa, ha4⟩, ⟨-, hKb, -⟩, h3⟩ := hab
    obtain ⟨a, haf, rfl⟩ := ha
    rw [Finset.card_map] at ha4
    let u₀ : T.Simplex 3 := ⟨a, haf, ha4⟩
    subst hu
    rw [← Finset.map_inter, Finset.card_map] at h3
    have hKu₀ : K ⊆ u₀.1 := Finset.map_subset_map.1 hKa
    have hKu : K ⊆ u.1 := Finset.map_subset_map.1 hKb
    obtain ⟨z₀, hz₀⟩ := exists_map_vertex_eq u₀ (p := p) fun v hv =>
      hKu₀ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    refine (ih u₀ rfl z₀ (congrArg Subtype.val hz₀)).trans _ _ _ (EqvGen.rel _ _ ?_)
    -- the common triangle
    let F : T.Simplex 2 := ⟨u₀.1 ∩ u.1, T.down_closed _ u₀.2.1 _ Finset.inter_subset_left
      (Finset.card_pos.1 (h3.symm ▸ Nat.succ_pos 2)), h3⟩
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := u₀) (t := F)
      Finset.inter_subset_left
    obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq (s := u) (t := F)
      Finset.inter_subset_right
    have hne' : u ≠ u₀ := fun e' => by
      rw [e', Finset.inter_self, ha4] at h3
      omega
    obtain ⟨w, hw⟩ := exists_map_vertex_eq F (p := p) fun v hv => Finset.mem_inter.2
      ⟨hKu₀ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩),
        hKu (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)⟩
    have hcoord : ∀ (r : T.Simplex 3) (l : Fin 4) (x : stdSimplex ℝ (Fin 4)), r.face l = F →
        (stdSimplex.map r.vertex x : Fin T.numVertices → ℝ) = p →
        x = stdSimplex.map l.succAbove w := fun r l x hl hx => by
      refine TetraSystem.eq_of_map_eq T (hx.trans ?_)
      rw [stdSimplex.map_comp_apply, ← hw]
      refine congrArg (fun g => (stdSimplex.map g w : Fin T.numVertices → ℝ)) (funext fun n => ?_)
      exact (congrArg (fun t : T.Simplex 2 => t.vertex n) hl).symm.trans (r.vertex_face l n)
    refine ⟨i, j, w, ?_, hcoord u₀ i z₀ hi (congrArg Subtype.val hz₀), hcoord u j z hj hz⟩
    show (TetraSystem.partner T (e.symm (e u₀), i)).map _ = _
    rw [e.symm_apply_apply, (TetraSystem.partner_eq_some_iff T (u₀, i) (u, j)).2
      ⟨hne', hj.trans hi.symm⟩]
    rfl

end Triangulation

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- The system of a filling is glued. -/
theorem isGlued_fillingSystem (F : Filling W m₀ m₁) : (fillingSystem F).IsGlued :=
  isGlued_ofTriangulation _ _

/-- The system of a filling is oriented. -/
theorem isOriented_fillingSystem (F : Filling W m₀ m₁) :
    (fillingSystem F).IsOriented W.orientation.toOrientation :=
  isOriented_ofTriangulation F.isFundamentalCycle

/-- The free faces over the image of a triangle of a mark. -/
theorem faceMapping_fillingSystem (F : Filling W m₀ m₁) {N : XManifold.{0} X x 2} {m : Mark x N}
    {ι : Fin m.T.numVertices → Fin F.T.numVertices} (hι : Injective ι)
    (hlt : ∀ u v, u < v → {u, v} ∈ m.T.faces → ι u < ι v) {incl : N.M → W.W}
    (happ : ∀ (y : m.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin m.T.numVertices → ℝ) v) →
        F.T.toHomeomorph y' = incl (m.T.toHomeomorph y))
    {a : Fin (fillingSystem F).card × Fin 4} {r : m.T.Simplex 2}
    (h : ((fillingTet F a.1).face a.2).1 = r.1.image ι) :
    Orbifold.faceMapping (fillingSystem F) a = incl ∘ r.toSingular := by
  classical
  have hmono : StrictMono fun l => ι (r.vertex l) := fun l l' hl => hlt _ _ (r.vertex.strictMono hl)
    (m.T.down_closed _ r.2.1 _ (by
      simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
      (Finset.insert_nonempty _ _))
  have hvert : ∀ l, (fillingTet F a.1).vertex (a.2.succAbove l) = ι (r.vertex l) := fun l => by
    rw [← (fillingTet F a.1).vertex_face a.2 l]
    exact (congrFun (Finset.orderEmbOfFin_unique _
      (fun l => h ▸ Finset.mem_image_of_mem ι (Finset.orderEmbOfFin_mem _ _ l)) hmono) l).symm
  funext q
  refine happ _ _ fun v => ?_
  show (stdSimplex.map (fillingTet F a.1).vertex (stdSimplex.map a.2.succAbove q) :
    Fin F.T.numVertices → ℝ) (ι v) = (stdSimplex.map r.vertex q : Fin m.T.numVertices → ℝ) v
  rw [stdSimplex.map_comp_apply, show (fillingTet F a.1).vertex ∘ a.2.succAbove = ι ∘ r.vertex from
    funext hvert, ← stdSimplex.map_comp_apply]
  exact Orbifold.map_apply_of_injective hι _ _

/-- A free face at a base is the image of a triangle of its mark. -/
theorem exists_image_of_barycentre_mem (F : Filling W m₀ m₁) {N : XManifold.{0} X x 2}
    {m : Mark x N} {ι : Fin m.T.numVertices → Fin F.T.numVertices} (hι : Injective ι)
    (hmem : ∀ s ∈ m.T.faces, s.image ι ∈ F.T.faces) {incl : N.M → W.W}
    (happ : ∀ (y : m.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin m.T.numVertices → ℝ) v) →
        F.T.toHomeomorph y' = incl (m.T.toHomeomorph y))
    (t : F.T.Simplex 2) {p : N.M} (hp : incl p = F.T.barycentre t.1 t.2.1) :
    ∃ r : m.T.Simplex 2, t.1 = r.1.image ι := by
  classical
  obtain ⟨ξ, rfl⟩ := m.T.toHomeomorph.surjective p
  obtain ⟨s, hs, hξ⟩ := Set.mem_iUnion₂.1 ξ.2
  obtain ⟨q, hq, hqc, hsq⟩ := m.isOfClass.exists_top_containing hs
  rw [finrank_euclideanSpace_fin] at hqc
  refine ⟨⟨q, hq, hqc⟩, Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_⟩
  · let ξ' : F.T.complex.stdRealization :=
      ⟨stdSimplex.map ι ⟨(ξ : Fin m.T.numVertices → ℝ), hξ.1⟩,
        Set.mem_iUnion₂.2 ⟨q.image ι, hmem q hq, (stdSimplex.map ι _).2, fun u hu => ?_⟩⟩
    swap
    · rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun i hi => hξ.2 i fun his =>
        hu ((Finset.mem_filter.1 hi).2 ▸ Finset.mem_image_of_mem ι (hsq his))
    have he : ξ' = F.T.barycentreCoord t.1 t.2.1 := F.T.toHomeomorph.injective
      ((happ ξ ξ' fun u => Orbifold.map_apply_of_injective hι _ _).trans hp)
    by_contra hn
    have h0 : (ξ' : Fin F.T.numVertices → ℝ) v = 0 := by
      show (stdSimplex.map ι _ : Fin F.T.numVertices → ℝ) v = 0
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun i hi => hξ.2 i fun his =>
        hn ((Finset.mem_filter.1 hi).2 ▸ Finset.mem_image_of_mem ι (hsq his))
    rw [he] at h0
    simp [TriangulationB.barycentreCoord, hv, t.2.2] at h0
  · rw [Finset.card_image_of_injective _ hι, hqc, t.2.2]

/-- **The free faces of the system of a filling** are the triangles of its marks. -/
theorem freeFaces_fillingSystem (F : Filling W m₀ m₁) :
    Orbifold.freeFaces (fillingSystem F) = markFaces m₀ m₁ := by
  classical
  have hnone : ∀ a : Fin (fillingSystem F).card × Fin 4, (fillingSystem F).mate a = none ↔
      F.T.barycentre ((fillingTet F a.1).face a.2).1 ((fillingTet F a.1).face a.2).2.1 ∈
        (𝓡∂ 3).boundary W.W := fun a =>
    Option.map_eq_none_iff.trans (TetraSystem.partner_eq_none_iff F.T (fillingTet F a.1, a.2))
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases W.range_union.symm.subset ((hnone a).1 ha) with ⟨p, hp⟩ | ⟨p, hp⟩
    · obtain ⟨r, hr⟩ := exists_image_of_barycentre_mem F (m := m₀) F.injective₀ F.mem₀ F.apply₀ _ hp
      exact Or.inl ⟨r, (faceMapping_fillingSystem F F.injective₀ F.lt₀ F.apply₀ hr).symm⟩
    · obtain ⟨r, hr⟩ := exists_image_of_barycentre_mem F (m := m₁) F.injective₁ F.mem₁ F.apply₁ _ hp
      exact Or.inr ⟨r, (faceMapping_fillingSystem F F.injective₁ F.lt₁ F.apply₁ hr).symm⟩
  · have key : ∀ {N : XManifold.{0} X x 2} {m : Mark x N}
        {ι : Fin m.T.numVertices → Fin F.T.numVertices} {incl : N.M → W.W}, Injective ι →
        (∀ u v, u < v → {u, v} ∈ m.T.faces → ι u < ι v) →
        (∀ s ∈ m.T.faces, s.image ι ∈ F.T.faces) →
        (∀ (y : m.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
          (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin m.T.numVertices → ℝ) v) →
            F.T.toHomeomorph y' = incl (m.T.toHomeomorph y)) →
        (∀ p, incl p ∈ (𝓡∂ 3).boundary W.W) → ∀ r : m.T.Simplex 2,
          incl ∘ r.toSingular ∈ Orbifold.freeFaces (fillingSystem F) := by
      intro N m ι incl hι hlt hmem happ hincl r
      let t : F.T.Simplex 2 := ⟨r.1.image ι, hmem _ r.2.1,
        (Finset.card_image_of_injective _ hι).trans r.2.2⟩
      obtain ⟨q, hq, htq, hq4⟩ := F.T.exists_tetrahedron_superset t.2.1
      obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq
        (s := (⟨q, hq, hq4⟩ : F.T.Simplex 3)) (t := t) htq
      let a : Fin (fillingSystem F).card × Fin 4 :=
        (Fintype.equivFin (F.T.Simplex 3) ⟨q, hq, hq4⟩, i)
      have ht : (fillingTet F a.1).face a.2 = t := by
        simpa [fillingTet, a] using hi
      have hmap := faceMapping_fillingSystem F hι hlt happ (a := a) (r := r)
        (congrArg Subtype.val ht)
      refine ⟨a, (hnone a).2 ?_, hmap⟩
      rw [← TriangulationB.Simplex.toSingular_barycenter]
      have e₁ := congrFun hmap stdSimplex.barycenter
      have e₂ : ((fillingTet F a.1).face a.2).toSingular stdSimplex.barycenter =
          Orbifold.faceMapping (fillingSystem F) a stdSimplex.barycenter := by
        refine congrArg F.T.toHomeomorph (Subtype.ext ?_)
        show (stdSimplex.map _ _ : Fin F.T.numVertices → ℝ) = _
        refine Eq.trans ?_ (congrArg (fun z : stdSimplex ℝ (Fin F.T.numVertices) =>
          (z : Fin F.T.numVertices → ℝ)) (stdSimplex.map_comp_apply a.2.succAbove
            (fillingTet F a.1).vertex stdSimplex.barycenter).symm)
        refine congrArg (fun g => (stdSimplex.map g stdSimplex.barycenter :
          Fin F.T.numVertices → ℝ)) (funext fun n => ?_)
        exact (fillingTet F a.1).vertex_face a.2 n
      rw [e₂, e₁]
      exact hincl _
    rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact key F.injective₀ F.lt₀ F.mem₀ F.apply₀
        (fun p => W.range_union.subset (Or.inl (mem_range_self p))) r
    · exact key F.injective₁ F.lt₁ F.mem₁ F.apply₁
        (fun p => W.range_union.subset (Or.inr (mem_range_self p))) r

end FieldTheoryResults.RimSystem

end
