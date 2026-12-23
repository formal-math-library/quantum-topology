/-
The values of the two triangulations of a bistellar move.
-/
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MoveHomeomorph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementCells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndTracks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue

/-!
# Values of bistellar moves

A model ball on five vertices with labelled data and a relation between its two drawings gives the
invariance of the value of triangulations under the move that it models, once the coefficient of
the relation is the quotient of the products over the edges.

## Main results

* `DefectTQFT.ModelBall.Placement.isValueData`: copies share the data of a value.
* `DefectTQFT.ModelBall.Placement.exists_isGraphMap_relation`: their maps satisfy the relation.
* `DefectTQFT.SurgeryHQFT.triangulationValue_move`: the invariance.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Filter Function Set
open StateSum (IsFlatOn)
open DefectTQFT.Away (Agree)
open Canon.Stellar (push)
open scoped Manifold ContDiff Topology

universe w' v

noncomputable section

namespace DefectTQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface} {ι : Type} {l m : ℕ}
  {M : ModelBall (γ.component 1).FullSubcategory ι l}

namespace ModelBall.Placement

open TetraSystem SurgeryHQFT

variable (P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)

omit [RightRigidCategory A] [BraidedCategory (γ.component 1).FullSubcategory] [IsAlgClosed k]
  [MonoidalPreadditive A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] in
/-- **Copies of the systems of a ball share the data of a value**: their free faces have the same
germs. -/
theorem isValueData {i : ι} (hv : IsValueData V (P.data i)) (i' : ι) :
    IsValueData V (P.data i') := by
  have hplace : ∀ i a, (P.system i).mate a = none → ∃ x, a = P.place i x ∧ P.glue x = none := by
    intro i a ha
    rcases P.exists_place_or_inner i a with ⟨x, rfl⟩ | ⟨b, b', hb, rfl⟩
    · rw [P.mate_place, Option.map_eq_none_iff] at ha
      exact ⟨x, rfl, ha⟩
    · rw [P.mate_inner i b b' hb] at ha
      exact absurd ha (Option.some_ne_none _)
  have hnone : ∀ i x, P.glue x = none → (P.system i).mate (P.place i x) = none := fun i x hx => by
    rw [P.mate_place, hx, Option.map_none]
  have hgerm : ∀ i i' x, (fun z : ℝ × ℝ => (P.system i).chart (P.place i x).1
      (inward (P.place i x).2 z.1 z.2 0)) =ᶠ[𝓝 0] fun z => (P.system i').chart
        (P.place i' x).1 (inward (P.place i' x).2 z.1 z.2 0) := by
    intro i i' x
    have hz : Tendsto (fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hz.eventually (P.eventually_faceMap_place i i' x)] with z hz
    have := hz le_rfl
    simp only [TetraSystem.faceMap, TetraSystem.faceDiffeo_apply] at this
    exact this
  refine ⟨fun a ha => ?_, hv.marksMatch.of_germs (fun b hb => ?_) fun a ha => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := hplace i' a ha
    rcases hv.free_smooth _ (hnone i x hx) with ⟨g, h₁, h₂, h₃⟩ | ⟨g, h₁, h₂, h₃⟩
    · exact Or.inl ⟨g, h₁, h₂, (hgerm i' i x).trans h₃⟩
    · exact Or.inr ⟨g, h₁, h₂, (hgerm i' i x).trans h₃⟩
  · obtain ⟨x, rfl, hx⟩ := hplace i' b hb
    exact ⟨P.place i x, hnone i x hx, P.obj_place i i' x, P.outgoing_place i i' x, hgerm i i' x⟩
  · obtain ⟨x, rfl, hx⟩ := hplace i a ha
    exact ⟨P.place i' x, hnone i' x hx, hgerm i i' x⟩

omit [RightRigidCategory A] [PivotalCategoryB A] in
/-- **Copies of the systems of a ball have maps that satisfy a relation between the drawings**,
once one of them has the data of a value. -/
theorem exists_isGraphMap_relation [Fintype ι] {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _}
    {D : k} (Z : RTTheory k θ D) (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (c : ι → k)
    (hsum : ∑ i, c i • (M.drawing i).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top = 0)
    (hor : ∀ i, (P.system i).IsOriented V.orientation) {i₀ : ι}
    (hv : IsValueData V (P.data i₀)) (n : ℤ) :
    ∃ f : ι → (Z.obj S ⟶ Z.obj S'),
      (∀ i, (P.data i).IsGraphMap Z.map n (f i)) ∧ ∑ i, c i • f i = 0 := by
  obtain ⟨e, hB, q, q', hq, hq', hin, hout, hore, hleg, hsm⟩ :=
    TetraSystem.exists_smoothing_tracks (hor i₀) hv.free_smooth hv.marksMatch.bottom
      hv.marksMatch.top
  exact P.exists_isGraphMap_sum_smul_eq_zero Z hθ hD c hsum hq hq' hin hout
    (fun i => hore _ (hor i)) i₀ hsm (hv.marksMatch.map_of_legFrame_eq e hB hleg) n

end ModelBall.Placement

namespace SurgeryHQFT

variable (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)

omit [RigidCategory (γ.component 1).FullSubcategory] [IsAlgClosed k] [PivotalCategoryB A]
  [Linear k A] [MonoidalLinear k A]
  [BraidedCategory (γ.component 1).FullSubcategory] in
/-- The colours of the faces depend on the degrees of increasing pairs only. -/
theorem faceColour_congr {g g' : Fin 4 → Fin 4 → G} (hg hg')
    (h : ∀ a b, a < b → g a b = g' a b) (j : Fin 4) :
    faceColour c g hg j = faceColour c g' hg' j :=
  triangleColour_congr c (h _ _ (Fin.strictMono_succAbove j (by decide)))
    (h _ _ (Fin.strictMono_succAbove j (by decide)))
    (h _ _ (Fin.strictMono_succAbove j (by decide))) _ _

omit [RigidCategory (γ.component 1).FullSubcategory] [IsAlgClosed k] [Linear k A]
  [MonoidalLinear k A]
  [BraidedCategory (γ.component 1).FullSubcategory] in
/-- The coupon of a tetrahedron depends on the degrees of increasing pairs only. -/
theorem tetraCoupon_congr {g g' : Fin 4 → Fin 4 → G} (hg hg') {p p' : Bool} (hp : p = p')
    (h : ∀ a b, a < b → g a b = g' a b) :
    Arrow.mk (tetraCoupon c N hN g hg p) = Arrow.mk (tetraCoupon c N hN g' hg' p') := by
  subst hp
  let red : (Fin 4 → Fin 4 → G) → Fin 4 → Fin 4 → G := fun g a b => if a < b then g a b else 1
  have hred : red g = red g' := funext fun a => funext fun b => by
    by_cases hab : a < b <;> simp [red, hab, h a b]
  have hr : ∀ g : Fin 4 → Fin 4 → G, (∀ a b d, a < b → b < d → g a d = g a b * g b d) →
      ∀ a b d, a < b → b < d → red g a d = red g a b * red g b d := fun g hg a b d hab hbd => by
    simp only [red, if_pos hab, if_pos hbd, if_pos (hab.trans hbd)]
    exact hg a b d hab hbd
  have key : ∀ g hg, Arrow.mk (tetraCoupon c N hN g hg p) =
      Arrow.mk (tetraCoupon c N hN (red g) (hr g hg) p) := fun g hg => by
    cases p <;> rfl
  rw [key g hg, key g' hg']
  generalize hr g hg = h₁, hr g' hg' = h₂
  revert h₁ h₂
  rw [hred]
  exact fun _ _ => rfl

section Move

variable {B : ModelBall (γ.component 1).FullSubcategory Bool l}
  {miss : ∀ i, Fin (B.system i).card ↪ Fin 5} (hB : B.FiveCoordinates miss)
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)

include hB hD in
/-- **The two triangulations of a bistellar move have the same value**: a ball on the five
vertices in their order, with the data of their degrees and signs and a relation between its two
drawings by the quotient of the products over the edges, carries the value across. -/
theorem triangulationValue_move
    {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ} {ε : p.T.Simplex 3 → ℤˣ}
    {ε' : q.T.Simplex 3 → ℤˣ} {h : Fin p.T.numVertices → Fin p.T.numVertices → G}
    {h' : Fin q.T.numVertices → Fin q.T.numVertices → G} (hex : p.IsExchangeOf q A₀ Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hh : ∀ s ∈ p.T.faces, IsFlatOn h (s : Set _)) (hh' : ∀ s ∈ q.T.faces, IsFlatOn h' (s : Set _))
    (hcommon : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' →
      {i, j} ∈ p.T.faces → {i', j'} ∈ q.T.faces → h' i' j' = h i j)
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v)
    (hQ : ∀ i, i ∈ range (miss false) ↔ v i ∈ Q) (hA : ∀ i, i ∈ range (miss true) ↔ v i ∈ A₀)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hposp : ∀ (s : p.T.Simplex 3) t, p.name ∘ s.vertex = v ∘ (miss false t).succAbove →
      (ε s == -1) = (B.system false).positive t)
    (hposq : ∀ (s : q.T.Simplex 3) t, q.name ∘ s.vertex = v ∘ (miss true t).succAbove →
      (ε' s == -1) = (B.system true).positive t)
    {g : Fin 5 → Fin 5 → G}
    (hgp : ∀ i j a b, p.name i = v a → p.name j = v b → {i, j} ∈ p.T.faces → a < b → h j i = g a b)
    (hgq : ∀ i j a b, q.name i = v a → q.name j = v b → {i, j} ∈ q.T.faces → a < b →
      h' j i = g a b)
    (hg : ∀ i t a b d, a < b → b < d → g ((miss i t).succAbove a) ((miss i t).succAbove d) =
      g ((miss i t).succAbove a) ((miss i t).succAbove b) *
        g ((miss i t).succAbove b) ((miss i t).succAbove d))
    (hobj : ∀ i t j, (B.data i).obj (t, j) = faceColour c
      (fun a b => g ((miss i t).succAbove a) ((miss i t).succAbove b)) (hg i t) j)
    (hcoupon : ∀ i t, Arrow.mk ((B.data i).coupon t) = Arrow.mk (tetraCoupon c N hN
      (fun a b => g ((miss i t).succAbove a) ((miss i t).succAbove b)) (hg i t)
      ((B.system i).positive t)))
    {r : k} (hr : r ≠ 0)
    (hrel : (B.drawing true).presentedVal hθ.1.2 B.isCentred_bottom B.isCentred_top =
      r • (B.drawing false).presentedVal hθ.1.2 B.isCentred_bottom B.isCentred_top)
    (hedge : edgeProduct (colourDim (k := k) c) q.T h' =
      r * edgeProduct (colourDim (k := k) c) p.T h) (n : ℤ) :
    triangulationValue c N hN V Z.map n q.T ε' h' =
      triangulationValue c N hN V Z.map n p.T ε h := by
  classical
  have hsurj : ∀ (T : TriangulationB V.carrier) (δ : T.Simplex 3 → ℤˣ),
      Manifold.IsFundamentalCycle V.orientation (T.signedChain δ) → ∀ x,
        ∃ (s : T.Simplex 3) (y : stdSimplex ℝ (Fin 4)), s.toSingular y = x := fun T δ hδ x => by
    obtain ⟨t, y, hy⟩ := (TetraSystem.ofTriangulation T δ hδ.2.1).cell_surjective x
    exact ⟨_, y, hy⟩
  obtain ⟨E, sp, sq, e, H, hE, hEB, hspn, hsqn, hcp, hcq, hfar, hfix⟩ :=
    hex.exists_move_homeomorph hB false true hadm hbd hv hQ hA hop hoq (hsurj _ _ hε)
      (hsurj _ _ hε')
  have hfix' : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x := fun x hx => (hfix x hx).1
  have heB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr hfix').trans (image_id' _)
  set T₁ := TriangulationB.ofHomeomorph q.T.complex (q.T.toHomeomorph.trans e)
  have hor₁ : ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB).IsOriented V.orientation :=
    (isOriented_ofTriangulation hε').map_of_homotopy e heB H fun t x hx =>
      ((hfix x hx).2 t).symm ▸ hx
  have hε₁ : Manifold.IsFundamentalCycle V.orientation (T₁.signedChain ε') := by
    have hb : AlgebraicTopology.singularChainBoundary V.carrier 3 (T₁.signedChain ε') ∈
        AlgebraicTopology.singularChainsIn V.carrier ((𝓡∂ 3).boundary V.carrier) 2 := by
      have e₁ := (Manifold.isFundamentalCycle_iff.1 hor₁).2.1
      rwa [show ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB).chain =
        T₁.signedChain ε' from ?_] at e₁
      refine (Fintype.equivFin (T₁.Simplex 3)).symm.sum_comp (fun s => Finsupp.single s.toSSet
        (if (ε' s == -1) = true then (-1 : ℤ) else 1)) |>.trans ?_
      refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      rcases Int.units_eq_one_or (ε' s) with h | h <;> simp [h]
    exact (congrArg (Manifold.IsFundamentalCycle V.orientation)
      (chain_ofTriangulation (T := T₁) hb)).mp hor₁
  rw [← triangulationValue_homeomorph c N hN V Z.map (n := n) e hfix' hε' hε₁]
  -- the far tetrahedra, numbered
  set far : Type := {s : p.T.Simplex 3 // ¬A₀ ⊆ s.1.image p.name}
  set num := (Fintype.equivFin far).symm
  have hright : ∀ x : far, ∃ r : q.T.Simplex 3, q.name ∘ r.vertex = p.name ∘ x.1.vertex ∧
      ¬Q ⊆ r.1.image q.name := fun x => hex.exists_simplex_right x.1 x.2
  choose fq hfqn hfqQ using hright
  have hname : ∀ (u : NamedTriangulation V.carrier ℕ) (s s' : u.T.Simplex 3),
      u.name ∘ s.vertex = u.name ∘ s'.vertex → s = s' := fun u s s' hss => by
    refine Subtype.ext ?_
    rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2, ← Finset.image_orderEmbOfFin_univ s'.1 s'.2.2]
    exact congrArg (Finset.univ.image ·) (funext fun j => u.name.injective (congrFun hss j))
  have himage : ∀ (u : NamedTriangulation V.carrier ℕ) (s : u.T.Simplex 3),
      s.1.image u.name = Finset.univ.image (u.name ∘ s.vertex) := fun u s => by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2, Finset.image_image]
    rfl
  have hAsp : ∀ t, A₀ ⊆ (sp t).1.image p.name := fun t a ha => by
    rw [himage, hspn]
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hv ▸ Finset.mem_union_left Q ha)
    rcases Fin.eq_self_or_eq_succAbove (miss false t) i with rfl | ⟨j, rfl⟩
    · exact absurd ((hQ _).1 ⟨t, rfl⟩) (Finset.disjoint_left.1 hex.exchange.disjoint ha)
    · exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hQsq : ∀ t, Q ⊆ (sq t).1.image q.name := fun t a ha => by
    rw [himage, hsqn]
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hv ▸ Finset.mem_union_right A₀ ha)
    rcases Fin.eq_self_or_eq_succAbove (miss true t) i with rfl | ⟨j, rfl⟩
    · exact absurd ha (Finset.disjoint_left.1 hex.exchange.disjoint ((hA _).1 ⟨t, rfl⟩))
    · exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hexq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint p.isFiniteComplex_faces h2 h1).1
        (hex.faces_eq ▸ hm))⟩
  have hspi : Function.Injective sp := fun t t' ht => by
    have := (hspn t).symm.trans ((congrArg (fun s : p.T.Simplex 3 => ⇑p.name ∘ ⇑s.vertex) ht).trans (hspn t'))
    exact (miss false).injective (Fin.succAbove_left_injective
      (funext fun j => v.injective (congrFun this j)))
  have hsqi : Function.Injective sq := fun t t' ht => by
    have := (hsqn t).symm.trans ((congrArg (fun s : q.T.Simplex 3 => ⇑q.name ∘ ⇑s.vertex) ht).trans (hsqn t'))
    exact (miss true).injective (Fin.succAbove_left_injective
      (funext fun j => v.injective (congrFun this j)))
  have hfqi : Function.Injective fq := fun x x' hx => Subtype.ext (hname p _ _
    ((hfqn x).symm.trans ((congrArg (fun r : q.T.Simplex 3 => ⇑q.name ∘ ⇑r.vertex) hx).trans (hfqn x'))))
  let inner : ∀ i, Fin (B.system i).card ↪ Fin
      (bif i then TetraSystem.ofTriangulation T₁ ε' hε₁.2.1
        else TetraSystem.ofTriangulation p.T ε hε.2.1).card := fun i => match i with
    | false => ⟨fun t => Fintype.equivFin (p.T.Simplex 3) (sp t),
        (Equiv.injective _).comp hspi⟩
    | true => ⟨fun t => Fintype.equivFin (T₁.Simplex 3) (sq t), (Equiv.injective _).comp hsqi⟩
  let outside : ∀ i, Fin (Fintype.card far) ↪ Fin
      (bif i then TetraSystem.ofTriangulation T₁ ε' hε₁.2.1
        else TetraSystem.ofTriangulation p.T ε hε.2.1).card := fun i => match i with
    | false => ⟨fun x => Fintype.equivFin (p.T.Simplex 3) (num x).1,
        (Equiv.injective _).comp (Subtype.val_injective.comp num.injective)⟩
    | true => ⟨fun x => Fintype.equivFin (T₁.Simplex 3) (fq (num x)),
        (Equiv.injective _).comp (hfqi.comp num.injective)⟩
  have hout : ∀ i, range (outside i) = (range (inner i))ᶜ := by
    rintro (_ | _)
    · ext a
      constructor
      · rintro ⟨x, rfl⟩ ⟨t, ht⟩
        exact (num x).2 ((Equiv.injective _ ht : sp t = (num x).1) ▸ hAsp t)
      · intro ha
        have hs : ¬A₀ ⊆ ((Fintype.equivFin (p.T.Simplex 3)).symm a).1.image p.name := fun hs => by
          obtain ⟨t, ht⟩ := p.exists_eq_star hadm hv hQ hspn hs
          exact ha ⟨t, (congrArg (Fintype.equivFin _) ht).trans (Equiv.apply_symm_apply _ _)⟩
        refine ⟨num.symm ⟨_, hs⟩, ?_⟩
        show Fintype.equivFin (p.T.Simplex 3) (num (num.symm ⟨_, hs⟩)).1 = a
        rw [Equiv.apply_symm_apply]
        exact Equiv.apply_symm_apply _ _
    · ext a
      constructor
      · rintro ⟨x, rfl⟩ ⟨t, ht⟩
        exact hfqQ (num x) ((Equiv.injective _ ht : sq t = fq (num x)) ▸ hQsq t)
      · intro ha
        set s : q.T.Simplex 3 := (Fintype.equivFin (T₁.Simplex 3)).symm a with hs
        have hsQ : ¬Q ⊆ s.1.image q.name := fun hs' => by
          obtain ⟨t, ht⟩ := q.exists_eq_star hexq (by rw [Finset.union_comm, hv]) hA hsqn hs'
          exact ha ⟨t, (congrArg (Fintype.equivFin (T₁.Simplex 3)) ht).trans
            (Equiv.apply_symm_apply _ _)⟩
        obtain ⟨s₀, hs₀, hA₀⟩ := hex.exists_simplex_left s hsQ
        refine ⟨num.symm ⟨s₀, hA₀⟩, ?_⟩
        show Fintype.equivFin (T₁.Simplex 3) (fq (num (num.symm ⟨s₀, hA₀⟩))) = a
        rw [Equiv.apply_symm_apply, hname q (fq ⟨s₀, hA₀⟩) s ((hfqn _).trans hs₀), hs]
        exact Equiv.apply_symm_apply _ _
  have hcellq : ∀ x, (fq (num x)).toSingular = (num x).1.toSingular := fun x =>
    q.toSingular_eq_of_names hex.coincide.symm (hfqn (num x))
  have hcin : ∀ i t y, (bif i then TetraSystem.ofTriangulation T₁ ε' hε₁.2.1
      else TetraSystem.ofTriangulation p.T ε hε.2.1).cell (inner i t) y =
        E ((B.system i).cell t y) := by
    rintro (_ | _) t y
    · show ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))).toSingular y = _
      rw [Equiv.symm_apply_apply]
      exact hcp t y
    · show e (TriangulationB.Simplex.toSingular (T := q.T)
        ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (sq t))) y) = _
      rw [Equiv.symm_apply_apply]
      exact hcq t y
  have hcout : ∀ x, (TetraSystem.ofTriangulation T₁ ε' hε₁.2.1).cell (outside true x) =
      (TetraSystem.ofTriangulation p.T ε hε.2.1).cell (outside false x) := fun x => by
    ext y
    show e (TriangulationB.Simplex.toSingular (T := q.T)
      ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (fq (num x)))) y) =
        ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (num x).1)).toSingular y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hfar _ (hfqQ (num x)), hcellq]
  have hsign : ∀ x, ε' (fq (num x)) = ε (num x).1 := fun x => by
    have h₁ := hag (p.name ∘ (num x).1.vertex ∘ (1 : Equiv.Perm (Fin 4)))
      (by simpa only [Equiv.Perm.coe_one, comp_id, ← himage] using (num x).2)
      (by simpa only [Equiv.Perm.coe_one, comp_id, ← hfqn, ← himage] using hfqQ (num x))
    rw [push_signedTuples_vertex_comp] at h₁
    rw [show p.name ∘ (num x).1.vertex ∘ (1 : Equiv.Perm (Fin 4)) =
      q.name ∘ (fq (num x)).vertex ∘ (1 : Equiv.Perm (Fin 4)) by simp [← hfqn],
      push_signedTuples_vertex_comp] at h₁
    exact Units.ext (by simpa using h₁)
  let data : ∀ i, (bif i then TetraSystem.ofTriangulation T₁ ε' hε₁.2.1
      else TetraSystem.ofTriangulation p.T ε hε.2.1).DualData (γ.component 1).FullSubcategory :=
    fun i => match i with
      | false => (triangulationLabelling p.T ε hε.2.1 h hh).data c N hN
      | true => (triangulationLabelling T₁ ε' hε₁.2.1 h' hh').data c N hN
  have hedgep : ∀ (s : p.T.Simplex 3) a b, a < b → ({s.vertex a, s.vertex b} : Finset _) ∈
      p.T.faces := fun s a b hab => (s.edge a b hab).2.1
  have hedgeq : ∀ (s : q.T.Simplex 3) a b, a < b → ({s.vertex a, s.vertex b} : Finset _) ∈
      q.T.faces := fun s a b hab => (s.edge a b hab).2.1
  have hdegp : ∀ t a b, a < b → h ((sp t).vertex b) ((sp t).vertex a) =
      g ((miss false t).succAbove a) ((miss false t).succAbove b) := fun t a b hab =>
    hgp _ _ _ _ (congrFun (hspn t) a) (congrFun (hspn t) b) (hedgep _ a b hab)
      (Fin.strictMono_succAbove _ hab)
  have hdegq : ∀ t a b, a < b → h' ((sq t).vertex b) ((sq t).vertex a) =
      g ((miss true t).succAbove a) ((miss true t).succAbove b) := fun t a b hab =>
    hgq _ _ _ _ (congrFun (hsqn t) a) (congrFun (hsqn t) b) (hedgeq _ a b hab)
      (Fin.strictMono_succAbove _ hab)
  have hdegfar : ∀ x a b, a < b → h' ((fq (num x)).vertex b) ((fq (num x)).vertex a) =
      h ((num x).1.vertex b) ((num x).1.vertex a) := fun x a b hab =>
    hcommon _ _ _ _ (congrFun (hfqn (num x)) b).symm (congrFun (hfqn (num x)) a).symm
      (by rw [Finset.pair_comm]; exact hedgep _ a b hab)
      (by rw [Finset.pair_comm]; exact hedgeq _ a b hab)
  let P : B.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) (Fintype.card far) :=
    ModelBall.Placement.ofCells B
      (fun i => bif i then TetraSystem.ofTriangulation T₁ ε' hε₁.2.1
        else TetraSystem.ofTriangulation p.T ε hε.2.1)
      E inner outside hout hcin
      (by rintro (_ | _) (_ | _) x <;> first | rfl | exact hcout x | exact (hcout x).symm)
      false hE.injOn hEB
      (by
        rintro (_ | _) t
        · show (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))) == -1) = _
          rw [Equiv.symm_apply_apply]
          exact hposp _ t (hspn t)
        · show (ε' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (sq t))) == -1) = _
          rw [Equiv.symm_apply_apply]
          exact hposq _ t (hsqn t))
      (by
        have key : ∀ x, (TetraSystem.ofTriangulation T₁ ε' hε₁.2.1).positive (outside true x) =
            (TetraSystem.ofTriangulation p.T ε hε.2.1).positive (outside false x) := fun x => by
          show (ε' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (fq (num x)))) ==
            -1) = (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (num x).1)) == -1)
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsign]
        rintro (_ | _) (_ | _) x <;> first | rfl | exact key x | exact (key x).symm)
      data
      (by
        rintro (_ | _) t j <;> refine Eq.trans ?_ (hobj _ t j).symm
        · refine faceColour_congr c (g := (triangulationLabelling p.T ε hε.2.1 h hh).deg (inner false t))
            ((triangulationLabelling p.T ε hε.2.1 h hh).trans _) _ (fun a b hab => ?_) j
          show h (((Fintype.equivFin _).symm (Fintype.equivFin _ (sp t))).vertex b)
            (((Fintype.equivFin _).symm (Fintype.equivFin _ (sp t))).vertex a) = _
          rw [Equiv.symm_apply_apply]
          exact hdegp t a b hab
        · refine faceColour_congr c (g := (triangulationLabelling T₁ ε' hε₁.2.1 h' hh').deg (inner true t))
            ((triangulationLabelling T₁ ε' hε₁.2.1 h' hh').trans _) _ (fun a b hab => ?_) j
          show h' (((Fintype.equivFin _).symm (Fintype.equivFin _ (sq t))).vertex b)
            (((Fintype.equivFin _).symm (Fintype.equivFin _ (sq t))).vertex a) = _
          rw [Equiv.symm_apply_apply]
          exact hdegq t a b hab)
      (by
        rintro (_ | _) t <;> refine Eq.trans ?_ (hcoupon _ t).symm <;>
          refine tetraCoupon_congr c N hN _ _ ?_ fun a b hab => ?_
        · show (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))) == -1) = _
          rw [Equiv.symm_apply_apply]
          exact hposp _ t (hspn t)
        · show h (((Fintype.equivFin _).symm (Fintype.equivFin _ (sp t))).vertex b)
            (((Fintype.equivFin _).symm (Fintype.equivFin _ (sp t))).vertex a) = _
          rw [Equiv.symm_apply_apply]
          exact hdegp t a b hab
        · show (ε' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (sq t))) == -1) = _
          rw [Equiv.symm_apply_apply]
          exact hposq _ t (hsqn t)
        · show h' (((Fintype.equivFin _).symm (Fintype.equivFin _ (sq t))).vertex b)
            (((Fintype.equivFin _).symm (Fintype.equivFin _ (sq t))).vertex a) = _
          rw [Equiv.symm_apply_apply]
          exact hdegq t a b hab)
      (by
        have key : ∀ x j, (data true).obj (outside true x, j) =
            (data false).obj (outside false x, j) := fun x j => by
          refine faceColour_congr c (g := (triangulationLabelling T₁ ε' hε₁.2.1 h' hh').deg (outside true x))
            (g' := (triangulationLabelling p.T ε hε.2.1 h hh).deg (outside false x))
            ((triangulationLabelling T₁ ε' hε₁.2.1 h' hh').trans _) ((triangulationLabelling p.T ε hε.2.1 h hh).trans _) (fun a b hab => ?_) j
          show h' (((Fintype.equivFin _).symm (Fintype.equivFin _ (fq (num x)))).vertex b)
              (((Fintype.equivFin _).symm (Fintype.equivFin _ (fq (num x)))).vertex a) =
            h (((Fintype.equivFin _).symm (Fintype.equivFin _ (num x).1)).vertex b)
              (((Fintype.equivFin _).symm (Fintype.equivFin _ (num x).1)).vertex a)
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hdegfar x a b hab
        rintro (_ | _) (_ | _) x j <;> first | rfl | exact key x j | exact (key x j).symm)
      (by
        have key : ∀ x, Arrow.mk ((data true).coupon (outside true x)) =
            Arrow.mk ((data false).coupon (outside false x)) := fun x => by
          refine tetraCoupon_congr c N hN _ _ ?_ fun a b hab => ?_
          · show (ε' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (fq (num x)))) ==
              -1) = (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (num x).1)) ==
                -1)
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsign]
          · show h' (((Fintype.equivFin _).symm (Fintype.equivFin _ (fq (num x)))).vertex b)
                (((Fintype.equivFin _).symm (Fintype.equivFin _ (fq (num x)))).vertex a) =
              h (((Fintype.equivFin _).symm (Fintype.equivFin _ (num x).1)).vertex b)
                (((Fintype.equivFin _).symm (Fintype.equivFin _ (num x).1)).vertex a)
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            exact hdegfar x a b hab
        rintro (_ | _) (_ | _) x <;> first | rfl | exact key x | exact (key x).symm)
  have hor : ∀ i, (P.system i).IsOriented V.orientation := by
    rintro (_ | _)
    · exact isOriented_ofTriangulation hε
    · exact isOriented_ofTriangulation hε₁
  have hsum : ∑ i : Bool, (bif i then (1 : k) else -r) •
      (B.drawing i).presentedVal hθ.1.2 B.isCentred_bottom B.isCentred_top = 0 := by
    simp [hrel]
  have hmap := Z.isGraphTQFT.1
  have hedge₁ : edgeProduct (colourDim (k := k) c) T₁ h' =
      r * edgeProduct (colourDim (k := k) c) p.T h := hedge
  ext f
  constructor
  · rintro ⟨_, _, hvd, φ, hφ, rfl⟩
    obtain ⟨F, hF, hFs⟩ := ModelBall.Placement.exists_isGraphMap_relation P Z hθ hD _ hsum
      hor (i₀ := true) hvd n
    refine ⟨hε, hh, P.isValueData (i := true) hvd false, F false, hF false, ?_⟩
    rw [(hφ.eq hmap (hF true) : φ = F true)]
    simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, neg_smul] at hFs
    rw [eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans hFs), smul_smul, hedge₁, mul_inv,
      mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  · rintro ⟨_, _, hvd, φ, hφ, rfl⟩
    obtain ⟨F, hF, hFs⟩ := ModelBall.Placement.exists_isGraphMap_relation P Z hθ hD _ hsum
      hor (i₀ := false) hvd n
    refine ⟨hε₁, hh', P.isValueData (i := false) hvd true, F true, hF true, ?_⟩
    rw [(hφ.eq hmap (hF false) : φ = F false)]
    simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, neg_smul] at hFs
    rw [eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans hFs), smul_smul, hedge₁, mul_inv,
      mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr, mul_one]

end Move

end SurgeryHQFT

end DefectTQFT

end
