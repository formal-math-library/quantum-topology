/-
The value of a glued system is the value of a triangulation.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Chain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Simplicial
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Unstar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Vertices
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueCongr

/-!
# Values of systems are values of triangulations

When the patterns at the last three places move systems in a closed bordism, a glued system has
the value of a system with numbered vertices, and that is a triangulation with signs and degrees.
The balls of pillows and of three patterns of moves suffice, as chains give the pattern `{2, 4}`.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_triangulationValue`: the triangulation with the value.
* `DefectTQFT.SurgeryHQFT.exists_triangulationValue_of_balls`: the same from the balls of moves.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open StateSum (IsFlatOn)
open scoped Manifold ContDiff

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

section Edges

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {S : TriangulationB W}
  {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)
  {G : Type w'} [Group G] (ρ : PathDegree W G)

include hσ in
/-- Middles of edges agree exactly for equal edges. -/
theorem edgeCentre_eq_iff {t t' : Fin T.card} {a b a' b' : Fin 4} (hab : a < b) (hab' : a' < b') :
    T.edgeCentre t a b = T.edgeCentre t' a' b' ↔
      (σ t).vertex a = (σ t').vertex a' ∧ (σ t).vertex b = (σ t').vertex b' := by
  simp only [edgeCentre, ← hσ]
  constructor
  · intro e
    have h := congrArg Subtype.val (S.toHomeomorph.injective e)
    have h' : stdSimplex.map (σ t).vertex (edgeMiddle a b) =
        stdSimplex.map (σ t').vertex (edgeMiddle a' b') := stdSimplex.ext h
    rw [map_edgeMiddle, map_edgeMiddle] at h'
    exact edgeMiddle_injective ((σ t).vertex.strictMono hab) ((σ t').vertex.strictMono hab') h'
  · intro h
    refine congrArg S.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin S.numVertices) => (z : Fin S.numVertices → ℝ)) ?_))
    rw [map_edgeMiddle, map_edgeMiddle, h.1, h.2]

include hσ in
/-- **The product over the edges is the product over the classes of edges.** -/
theorem edgeProduct_onEdges {k : Type w} [CommMonoid k] (d : G → k) (hT : T.IsGlued)
    (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) :
    edgeProduct d S (ρ.onEdges S) = ρ.classProduct T d := by
  classical
  have hE : ∀ e : S.Simplex 1, ∃ t a b, a < b ∧ (σ t).vertex a = e.vertex 0 ∧
      (σ t).vertex b = e.vertex 1 := fun e => by
    obtain ⟨t, ht⟩ := hcover e.1 e.2.1
    have mem : ∀ i, ∃ a, (σ t).vertex a = e.vertex i := fun i => by
      have : e.vertex i ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht (Finset.orderEmbOfFin_mem _ _ _)
      exact this
    obtain ⟨a, ha⟩ := mem 0
    obtain ⟨b, hb⟩ := mem 1
    exact ⟨t, a, b, (σ t).vertex.lt_iff_lt.1 (ha ▸ hb ▸ e.vertex.strictMono Fin.zero_lt_one),
      ha, hb⟩
  choose τ A A' hA hA₀ hA₁ using hE
  refine Finset.prod_bij (fun e _ => T.edgeCentre (τ e) (A e) (A' e))
    (fun e _ => T.mem_edgeCentres.2 ⟨_, _, _, hA e, rfl⟩) (fun e _ e' _ he => ?_)
    (fun p hp => ?_) fun e _ => ?_
  · obtain ⟨h₀, h₁⟩ := (edgeCentre_eq_iff hσ (hA e) (hA e')).1 he
    rw [hA₀, hA₀] at h₀
    rw [hA₁, hA₁] at h₁
    have hfun : (e.vertex : Fin 2 → Fin S.numVertices) = e'.vertex :=
      funext fun i => by fin_cases i <;> assumption
    refine Subtype.ext ?_
    rw [← Finset.image_orderEmbOfFin_univ e.1 e.2.2, ← Finset.image_orderEmbOfFin_univ e'.1 e'.2.2]
    exact congrArg (fun f => Finset.image f Finset.univ) hfun
  · obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hp
    refine ⟨(σ t).edge a b hab, Finset.mem_univ _, (edgeCentre_eq_iff hσ (hA _) hab).2 ?_⟩
    rw [hA₀, hA₁]
    have mem : ∀ i, ((σ t).edge a b hab).vertex i = (σ t).vertex a ∨
        ((σ t).edge a b hab).vertex i = (σ t).vertex b := fun i =>
      Finset.mem_insert.1 (Finset.orderEmbOfFin_mem _ _ i) |>.imp_right Finset.mem_singleton.1
    have h₀ := ((σ t).edge a b hab).vertex.strictMono Fin.zero_lt_one
    have h₁ := (σ t).vertex.strictMono hab
    rcases mem 0 with e₀ | e₀ <;> rcases mem 1 with e₁ | e₁
    · exact absurd h₀ (by rw [e₀, e₁]; exact lt_irrefl _)
    · exact ⟨e₀, e₁⟩
    · exact absurd h₀ (by rw [e₀, e₁]; exact h₁.not_gt)
    · exact absurd h₀ (by rw [e₀, e₁]; exact lt_irrefl _)
  · rw [ρ.centreValue_eq d hT (hA e), ← hA₀ e, ← hA₁ e, onEdges_vertex hσ]

end Edges

section Value

variable {G : Type w'} [Group G] {A : Type (v + 1)} [Category.{v} A] [Preadditive A]
  [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  {γ : Grading G A} [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {S₀ S₁ : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S₀.surface S₁.surface} {k : Type w} [Field k] [Linear k A]
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T))

/-- **A system whose tetrahedra are those of a triangulation has its value.** -/
theorem mem_triangulationValue {n : ℤ} {ρ : PathDegree V.carrier G}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : obj S₀ ⟶ obj S₁}
    (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    (h : IsSystemValue c N hN map n ρ T g) {S : TriangulationB V.carrier}
    {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)
    (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) :
    g ∈ triangulationValue c N hN V map n S
      (fun s => if T.positive (σ.symm s) then -1 else 1) (ρ.onEdges S) := by
  classical
  obtain ⟨hor, hglue, hv, f, hf, rfl⟩ := h
  set ε : S.Simplex 3 → ℤˣ := fun s => if T.positive (σ.symm s) then -1 else 1
  have hsign : ∀ t, ε (σ t) = if T.positive t then -1 else 1 := fun t => by simp [ε]
  have hchain : S.signedChain ε = T.chain := by
    refine (σ.sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [hsign, TriangulationB.Simplex.toSSet, hσ]
    cases T.positive t <;> rfl
  have hε : Manifold.IsFundamentalCycle V.orientation (S.signedChain ε) :=
    (congrArg (Manifold.IsFundamentalCycle V.orientation) hchain).mpr hor
  have hh : ∀ s ∈ S.faces, IsFlatOn (ρ.onEdges S) (s : Set (Fin S.numVertices)) := by
    intro s hs x hx y hy z hz
    obtain ⟨t, ht⟩ := hcover s hs
    have mem : ∀ x ∈ s, ∃ i, (σ t).vertex i = x := fun x hx => by
      have : x ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht hx
      exact this
    obtain ⟨a, rfl⟩ := mem x hx
    obtain ⟨b, rfl⟩ := mem y hy
    obtain ⟨d, rfl⟩ := mem z hz
    rw [onEdges_vertex hσ, onEdges_vertex hσ, onEdges_vertex hσ, ρ.deg_edge_trans T t d b a]
  let σ' : Fin T.card ≃ Fin (Fintype.card (S.Simplex 3)) := σ.trans (Fintype.equivFin _)
  have hσ' : ∀ t, (Fintype.equivFin (S.Simplex 3)).symm (σ' t) = σ t := fun t =>
    Equiv.symm_apply_apply _ _
  have hre : TetraSystem.IsReindex T (TetraSystem.ofTriangulation S ε hε.2.1) σ' := fun t => by
    refine ⟨(congrArg TriangulationB.Simplex.toSingular (hσ' t)).trans (hσ t), ?_⟩
    show (ε ((Fintype.equivFin (S.Simplex 3)).symm (σ' t)) == -1) = T.positive t
    rw [hσ', hsign]
    cases T.positive t <;> rfl
  have hdeg : ∀ t a b, a < b → (triangulationLabelling S ε hε.2.1 (ρ.onEdges S) hh).deg (σ' t) a b =
      (ρ.labelling T).deg t a b := fun t a b _ => by
    show ρ.onEdges S (((Fintype.equivFin (S.Simplex 3)).symm (σ' t)).vertex b)
      (((Fintype.equivFin (S.Simplex 3)).symm (σ' t)).vertex a) = _
    rw [hσ']
    exact onEdges_vertex hσ ρ t b a
  have ho : ∀ a, ((triangulationLabelling S ε hε.2.1 (ρ.onEdges S) hh).data c N hN).obj
      (σ' a.1, a.2) = ((ρ.labelling T).data c N hN).obj a := fun a =>
    faceColour_congr c ((triangulationLabelling S ε hε.2.1 (ρ.onEdges S) hh).trans _)
      ((ρ.labelling T).trans _) (hdeg a.1) a.2
  have hc : ∀ t, Arrow.mk
      (((triangulationLabelling S ε hε.2.1 (ρ.onEdges S) hh).data c N hN).coupon (σ' t)) =
        Arrow.mk (((ρ.labelling T).data c N hN).coupon t) := fun t =>
    tetraCoupon_congr c N hN ((triangulationLabelling S ε hε.2.1 (ρ.onEdges S) hh).trans _)
      ((ρ.labelling T).trans _) (hre t).2 (hdeg t)
  refine ⟨hε, hh, ⟨fun a ha => ?_, hre.marksMatch ho hv.marksMatch⟩, f,
    hre.isGraphMap ho hc hf, ?_⟩
  · obtain ⟨b, hb⟩ := (TetraSystem.ofTriangulation S ε hε.2.1).exists_mate hclosed a
    rw [hb] at ha
    exact absurd ha (Option.some_ne_none b)
  rw [edgeProduct_onEdges hσ ρ _ hglue hcover]

/-- **The value of a glued system in a closed bordism is the value of a triangulation.** -/
theorem exists_triangulationValue (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {n : ℤ}
    {ρ : PathDegree V.carrier G}
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      HasSystemMove (S := S₀) (S' := S₁) c N hN map n ρ P)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : obj S₀ ⟶ obj S₁}
    (h : IsSystemValue c N hN map n ρ T g) :
    ∃ (S : TriangulationB V.carrier) (ε : S.Simplex 3 → ℤˣ),
      g ∈ triangulationValue c N hN V map n S ε (ρ.onEdges S) := by
  obtain ⟨T', M, num, hT', hnum⟩ := exists_vertexNumbering
    (Φ := fun T' => IsSystemValue c N hN map n ρ T' g) hclosed
    (fun P h₁ h₂ T' old hpat hval => hmove P h₁ h₂ T' old g hpat hval) h
  obtain ⟨S, σ, hσ, hcover⟩ := hnum.exists_triangulation hT'.2.1
  exact ⟨S, _, mem_triangulationValue c N hN map hclosed hT' hσ hcover⟩

end Value

section Balls

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {S₀ S₁ : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S₀.surface S₁.surface}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ} {D₀ : k}

/-- **With the balls of the moves every glued system has the value of a triangulation.** -/
theorem exists_triangulationValue_of_balls (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball₀₁ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {0, 1} g hg)
    (hball₁₄ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    (hball₃₄ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {3, 4} g hg)
    {n : ℤ} {ρ : PathDegree V.carrier G}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : Z.obj S₀ ⟶ Z.obj S₁}
    (h : IsSystemValue c N hN Z.map n ρ T g) :
    ∃ (S : TriangulationB V.carrier) (ε : S.Simplex 3 → ℤˣ),
      g ∈ triangulationValue c N hN V Z.map n S ε (ρ.onEdges S) := by
  refine exists_triangulationValue c N hN Z.map hclosed (fun P h₁ h₂ T' old' g hpat' hval' => ?_) h
  let Φ := fun T' => IsSystemValue c N hN Z.map n ρ T' g
  have back : ∀ {P : Finset (Fin 5)}, 2 ≤ P.card → 2 ≤ Pᶜ.card →
      (∀ σ g hg, HasMoveBall k c N hN hθ σ P g hg) → HasMove Φ P ∧ HasMove Φ Pᶜ :=
    fun hP hPc hball =>
      ⟨fun T old hpat hval => hasSystemMove_of_hasMoveBall (S := S₀) (S' := S₁) Z hD₀ hdim hclosed
          hP hPc hball n ρ T old g hpat hval,
        fun T old hpat hval => hasSystemMove_of_hasMoveBall (S := S₀) (S' := S₁) Z hD₀ hdim hclosed
          hPc (by rwa [compl_compl]) (fun σ g hg => by simpa using (hball (!σ) g hg).compl)
          n ρ T old g hpat hval⟩
  have h₄ : HasMove Φ {4} := fun T old hpat hval =>
    hasSystemMove_singleton Z hD₀ hdim hpillow hball₁₄ n ρ T old g hpat hval
  have h₄' : HasMove Φ ({4}ᶜ : Finset (Fin 5)) := fun T old hpat hval =>
    hasSystemMove_unstar Z hD₀ hdim hclosed hpillow hball₁₄ n ρ T old g hpat hval
  obtain ⟨h₀₁, h₂₃₄⟩ := back (P := {0, 1}) (by decide) (by decide) hball₀₁
  obtain ⟨h₁₄, h₀₂₃⟩ := back (P := {1, 4}) (by decide) (by decide) hball₁₄
  obtain ⟨h₃₄, h₀₁₂⟩ := back (P := {3, 4}) (by decide) (by decide) hball₃₄
  rw [show ({4}ᶜ : Finset (Fin 5)) = {0, 1, 2, 3} by decide] at h₄'
  rw [show ({0, 1}ᶜ : Finset (Fin 5)) = {2, 3, 4} by decide] at h₂₃₄
  rw [show ({1, 4}ᶜ : Finset (Fin 5)) = {0, 2, 3} by decide] at h₀₂₃
  rw [show ({3, 4}ᶜ : Finset (Fin 5)) = {0, 1, 2} by decide] at h₀₁₂
  have key : ∀ P : Finset (Fin 5), Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      P = {4} ∨ P = {2, 4} ∨ P = {3, 4} ∨ P = {2, 3, 4} := by decide
  suffices hP : HasMove Φ P from hP T' old' hpat' hval'
  rcases key P h₁ h₂ with rfl | rfl | rfl | rfl
  · exact h₄
  · exact HasMove.two_four h₄ h₄' h₀₁ h₁₄ h₃₄ h₀₁₂ h₀₂₃
  · exact h₃₄
  · exact h₂₃₄

end Balls

end DefectTQFT.SurgeryHQFT

end
