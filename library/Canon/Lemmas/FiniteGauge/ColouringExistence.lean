import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.Covering.SimplicialExistence
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Every flat colouring is the colouring of a framed principal bundle

For a finite group `Γ` and a triangulation `T` of a space `X`, every flat `Γ`-colouring of `T` is
the flat colouring of a principal `Γ`-bundle over `X` with chosen points over the vertices
(`FiniteGauge.PrincipalBundleB.exists_colouring_eq`). The bundle is the realisation of the covering
complex of the colouring (`AbstractSimplicialComplex.coveringComplex`), with its total space
lifted to the universe of the base.
-/

open Set MulOpposite

universe u v

namespace IsQuotientCoveringMap

variable {E : Type*} {X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {G : Type*} [Group G] [MulAction G E] {E' : Type*} [TopologicalSpace E'] [MulAction G E']

/-- A quotient covering map composed with an equivariant homeomorphism of total spaces is a
quotient covering map. -/
theorem comp_homeomorph (hp : IsQuotientCoveringMap p G) (ψ : E' ≃ₜ E)
    (hψ : ∀ (g : G) (a : E'), ψ (g • a) = g • ψ a) : IsQuotientCoveringMap (p ∘ ψ) G where
  toIsQuotientMap := hp.toIsQuotientMap.comp ψ.isQuotientMap
  continuous_const_smul g := by
    have h : (fun a : E' => g • a) = ψ.symm ∘ (fun e : E => g • e) ∘ ψ := by
      funext a
      simp [← hψ]
    rw [h]
    exact ψ.symm.continuous.comp ((hp.continuous_const_smul g).comp ψ.continuous)
  apply_eq_iff_mem_orbit {a b} := by
    change p (ψ a) = p (ψ b) ↔ _
    rw [hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, ψ.injective ((hψ g b).trans hg)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, (hψ g b).symm⟩
  disjoint a := by
    obtain ⟨U, hU, hdisj⟩ := hp.disjoint (ψ a)
    refine ⟨ψ ⁻¹' U, ψ.continuous.continuousAt.preimage_mem_nhds hU, fun g hg => hdisj g ?_⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, hgb⟩ := hg
    exact ⟨g • ψ b, ⟨ψ b, hb, rfl⟩, by rw [← hψ]; exact hgb⟩

end IsQuotientCoveringMap

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- For a finite group, every flat colouring of a triangulation is the flat colouring of a
principal bundle with chosen points over the vertices. -/
theorem exists_colouring_eq [Finite Γ] (T : TriangulationB X) (c : T.FlatColouring Γ) :
    ∃ (P : PrincipalBundleB Γ X) (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      P.colouring T t = c := by
  classical
  -- the colouring of the ordered pairs of vertices, with values in the opposite group
  let c' : Fin T.numVertices → Fin T.numVertices → Γᵐᵒᵖ := fun i j =>
    if h : i < j ∧ {i, j} ∈ T.complex.faces then
      op (c ⟨{i, j}, h.2, Finset.card_pair h.1.ne⟩)⁻¹ else 1
  have hc' : ∀ i j k, i < j → j < k → {i, j, k} ∈ T.complex.faces →
      c' i j * c' j k = c' i k := by
    intro i j k hij hjk hf
    have hcard : ({i, j, k} : Finset (Fin T.numVertices)).card = 3 :=
      Finset.card_eq_three.mpr ⟨i, j, k, hij.ne, (hij.trans hjk).ne, hjk.ne, rfl⟩
    let s : T.Simplex 2 := ⟨{i, j, k}, hf, hcard⟩
    have hmono : StrictMono ![i, j, k] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
      exact hij.trans hjk
    have hmem : ∀ x, ![i, j, k] x ∈ s.1 := by
      intro x
      fin_cases x <;> simp [s]
    have hvert := Finset.orderEmbOfFin_unique s.2.2 hmem hmono
    have h0 : s.vertex 0 = i := (congrFun hvert 0).symm
    have h1 : s.vertex 1 = j := (congrFun hvert 1).symm
    have h2 : s.vertex 2 = k := (congrFun hvert 2).symm
    have hsub : ∀ a b, a ∈ ({i, j, k} : Finset (Fin T.numVertices)) →
        b ∈ ({i, j, k} : Finset (Fin T.numVertices)) → {a, b} ∈ T.complex.faces :=
      fun a b ha hb => (T.complex.isRelLowerSet_faces hf).2
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) (Finset.insert_nonempty _ _)
    have hfij : {i, j} ∈ T.complex.faces := hsub i j (by simp) (by simp)
    have hfjk : {j, k} ∈ T.complex.faces := hsub j k (by simp) (by simp)
    have hfik : {i, k} ∈ T.complex.faces := hsub i k (by simp) (by simp)
    have e01 : s.edge 0 1 (by decide) = ⟨{i, j}, hfij, Finset.card_pair hij.ne⟩ :=
      Subtype.ext (by simp only [TriangulationB.Simplex.edge, h0, h1])
    have e12 : s.edge 1 2 (by decide) = ⟨{j, k}, hfjk, Finset.card_pair hjk.ne⟩ :=
      Subtype.ext (by simp only [TriangulationB.Simplex.edge, h1, h2])
    have e02 : s.edge 0 2 (by decide) = ⟨{i, k}, hfik, Finset.card_pair (hij.trans hjk).ne⟩ :=
      Subtype.ext (by simp only [TriangulationB.Simplex.edge, h0, h2])
    have hflat := c.flat s
    rw [e01, e12, e02] at hflat
    simp only [c', dif_pos (And.intro hij hfij), dif_pos (And.intro hjk hfjk),
      dif_pos (And.intro (hij.trans hjk) hfik)]
    rw [← op_mul, ← mul_inv_rev]
    exact congrArg (fun g => op g⁻¹) hflat
  have : Finite Γᵐᵒᵖ := Finite.of_equiv Γ opEquiv
  obtain ⟨E, tE, aE, p, hp, s₀, hs₀⟩ :=
    T.complex.exists_isQuotientCoveringMap_edgeHolonomy_eq_of_lt c' hc'
  -- the bundle over `X`, with total space lifted to the universe of the base
  have hq : IsQuotientCoveringMap (p ∘ (Homeomorph.ulift.{u, v} : ULift.{u, v} E ≃ₜ E)) Γᵐᵒᵖ :=
    hp.comp_homeomorph Homeomorph.ulift fun _ _ => rfl
  let P : PrincipalBundleB Γ X :=
    { TotalSpace := ULift.{u, v} E
      proj := T.toHomeomorph ∘ p ∘ ULift.down
      isQuotientCoveringMap := hq.homeomorph_comp T.toHomeomorph }
  have ht : ∀ i, (ULift.up (s₀ i : E) : P.TotalSpace) ∈
      P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} := fun i => by
    have h : p (s₀ i) = T.complex.vertex i := (s₀ i).2
    change T.toHomeomorph (p (s₀ i)) = T.toHomeomorph (T.complex.vertex i)
    rw [h]
  refine ⟨P, fun i => ⟨ULift.up (s₀ i : E), ht i⟩, TriangulationB.FlatColouring.ext' fun e => ?_⟩
  rw [colouring_apply]
  have hmap := T.complex.edgeHolonomy_eq_of_map (P.isQuotientCoveringMap_realization T) hp
    (φ := (ULift.down : P.TotalSpace → E)) continuous_uliftDown
    (fun a => (T.toHomeomorph.symm_apply_apply (p a.down)).symm) (fun _ _ => rfl)
    (P.vertexFraming T fun i => ⟨ULift.up (s₀ i : E), ht i⟩) s₀ (fun i => rfl)
    (e.vertex 0) (e.vertex 1)
  have hlt : e.vertex 0 < e.vertex 1 := e.vertex.strictMono (by decide)
  have hpair : e.1 = {e.vertex 0, e.vertex 1} := by
    refine (Finset.image_orderEmbOfFin_univ e.1 e.2.2).symm.trans ?_
    ext x
    rw [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, -, rfl⟩
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
  have hface : ({e.vertex 0, e.vertex 1} : Finset (Fin T.numVertices)) ∈ T.complex.faces := by
    rw [← hpair]
    exact e.2.1
  rw [hmap, hs₀ _ _ hlt hface]
  simp only [c', dif_pos (And.intro hlt hface)]
  rw [unop_op, inv_inv]
  exact congrArg c.1 (Subtype.ext hpair.symm)

end PrincipalBundleB

end FiniteGauge
