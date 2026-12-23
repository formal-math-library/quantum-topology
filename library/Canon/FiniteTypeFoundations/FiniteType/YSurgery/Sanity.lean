/-
Tests for surgery along graph claspers in cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FurtherTheory.HomologyCylinders.StrictSecondStep
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingReplace
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryUnique
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.InequivalentPair
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialHTree
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedExample
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedTwoExample
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.UnknotSurgery
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedSum
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedIdentity
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism

/-!
# Tests for surgery along graph claspers in cobordisms

* Interior pieces: every cobordism has one, the open box under a patch of its top; in the cube it
  is the box itself with the standard orientation of the space.
* Example: every cobordism is the result of surgery on itself along a Y-graph with unknotted,
  unlinked leaves in any interior piece.
* Example: surgery along the Y-graph with twisted leaves changes the cube, and so the
  Y-equivalence class of the cube has a second member.
* Example: every cobordism is obtained from itself by a `Y_2`-surgery, along a clasper with two
  nodes and four leaves.
* Link: surgery along a Y-graph is a `Y_1`-surgery.
* Invariant: a `Y_k`-surgery, and so `Y_k`-equivalence, keeps the classes of the boundary which
  die; so two cobordisms from `F_g` to `F_g`, `g > 0`, are `Y_k`-equivalent for no `k`, while
  two different classes over the disc are `Y_1`-equivalent.
* Connected claspers: in genus three and more some surgery on the product along a Y-graph gives a
  cobordism that is `Y_k`-equivalent to the product for no `k ≥ 2`.
* Non-examples: an interior piece with the reversed orientation is none; nothing is a result of
  surgery along a degenerate solid torus; there is no `Y_0`-surgery, and `Y_0`-equivalence is
  equality of classes.
* The results are closed under compatible homeomorphism, and surgery along the empty link gives
  exactly the compatibly homeomorphic cobordisms.
* Non-member: the product and the mapping cylinder of the twist of a handle, both Lagrangian, lie
  in different Y-equivalence classes.
* Framings: surgery along a small unknot of framing one in the open box gives the cube back, and
  with framing zero it does not.
* Invariant: all members of a Y-equivalence class have the linking matrix of its base.
* Surgery along disjoint Y-graphs has exactly one class of results.
* Locality: surgery sees a piece only through its regluing.  A link whose regluing gives the
  piece back by a map fixed outside a compact set, as a slam-dunk does, gives the cobordism back,
  and a clasper with `k` nodes of that kind gives a `Y_k`-surgery of the cobordism on itself.
* The Y-equivalence class contains `M₀`, is closed under surgeries in both directions and is the
  class of each of its members.
-/

namespace FiniteTypeFoundations.YSurgerySanity

noncomputable section

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

variable {g f : ℕ}

/-- Every cobordism has an interior piece: the open box under a patch of its top, embedded by a
chart which sees the orientation. -/
theorem nonempty_interiorPiece (M : Cobordism g f) :
    ∃ P : M.InteriorPiece, Nonempty P.space.carrier :=
  let ⟨j, hj, h⟩ := M.exists_box
  ⟨⟨⟨openBox, boxOrientation⟩, j, hj, h⟩, (inferInstance : Nonempty openBox)⟩

/-- Example: the open box in the cube, with the standard orientation of the space, is an oriented
piece of the cube. -/
theorem isOrientedPiece_openBox : IsOrientedPiece boxOrientation cubeCobordism.orientation
    (fun w : openBox => cubeRetraction (w : Space)) :=
  openBox_oriented_cubeRetraction

/-- An interior piece misses the parametrised boundary. -/
theorem param_notMem_range {M : Cobordism g f} (P : M.InteriorPiece) (x : modelSurface g f) :
    M.param x ∉ range P.map := by
  rintro ⟨w, hw⟩
  obtain ⟨-, h, -⟩ := P.isOrientedPiece.2 w
  have hb : M.param x ∈ TopManifold.manifoldBoundary 3 M.carrier :=
    M.range_param ▸ mem_range_self x
  exact h (hw ▸ hb)

/-- Example: in any non-empty interior piece of a cobordism there is a Y-graph with unknotted,
unlinked leaves, and surgery along it gives the cobordism back. -/
theorem exists_trivial_yGraph {M : Cobordism g f} (P : M.InteriorPiece) (w : P.space.carrier) :
    ∃ (G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (U : Set P.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier),
      G.IsYGraph ∧ G.IsSurgeryTube U κ ∧ M.IsSurgeryAlong P κ M := by
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  exact exists_trivial_yGraph_of_isOpenEmbedding P.isOrientedPiece.1 M.param
    (fun x => param_notMem_range P x) w

/-- Example: every cobordism is obtained from itself by surgery along a Y-graph. -/
theorem isYGraphSurgery_self (M : Cobordism g f) : M.IsYGraphSurgery M := by
  obtain ⟨P, ⟨w⟩⟩ := nonempty_interiorPiece M
  obtain ⟨G, U, κ, hG, hκ, hM⟩ := exists_trivial_yGraph P w
  exact ⟨P, G, hG, U, κ, hκ, hM⟩

/-- Link: a surgery along a Y-graph is a `Y_1`-surgery. -/
theorem isYkSurgery_one_of_isYGraphSurgery {M N : Cobordism g f} (h : M.IsYGraphSurgery N) :
    M.IsYkSurgery 1 N := by
  obtain ⟨P, G, ⟨hn, hl, hd, hc⟩, U, κ, hκ, hM⟩ := h
  exact ⟨P, G, hc, (Clasper.GraphClasper.isAllowable_iff_of_isConnected hc).2
    ⟨hd, by omega⟩, hn, U, κ, hκ, hM⟩

/-- Non-example: there is no `Y_0`-surgery. -/
theorem not_isYkSurgery_zero (M N : Cobordism g f) : ¬ M.IsYkSurgery 0 N := by
  rintro ⟨P, G, hc, hA, hn, -⟩
  exact Clasper.GraphClasper.not_isAllowable_of_numNodes_eq_zero hn hc.nonempty hA

/-- `Y_0`-equivalence is equality of classes. -/
theorem ykEquivalent_zero_iff (a b : CobordismClass g f) : YkEquivalent 0 a b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.EqvGen.refl _⟩
  induction h with
  | rel x y h =>
    obtain ⟨M, N, -, -, h⟩ := h
    exact absurd h (not_isYkSurgery_zero M N)
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Example: every cobordism is obtained from itself by a `Y_2`-surgery, along a clasper with
two nodes and four unknotted, unlinked leaves. -/
theorem isYkSurgery_two_self (M : Cobordism g f) : M.IsYkSurgery 2 M := by
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  obtain ⟨P, ⟨w⟩⟩ := nonempty_interiorPiece M
  obtain ⟨G, U, κ, hc, hA, hn, hκ, hM⟩ := exists_trivial_hTree_of_isOpenEmbedding
    P.isOrientedPiece.1 M.param (fun x => param_notMem_range P x) w
  exact ⟨P, G, hc, hA, hn, U, κ, hκ, hM⟩

/-- A `Y_k`-surgery keeps the classes of the boundary which die. -/
theorem isYkSurgery_keeps_dying {k : ℕ} {M N : Cobordism g f} (h : M.IsYkSurgery k N)
    (c : SingularHomology.integralH1 (modelSurface g f)) :
    SingularHomology.integralH1.map N.param c = 0 ↔
      SingularHomology.integralH1.map M.param c = 0 :=
  h.param_eq_zero_iff c

/-- `Y_k`-equivalence keeps the classes of the boundary which die. -/
theorem ykEquivalent_keeps_dying {k : ℕ} {M N : Cobordism g f}
    (h : YkEquivalent k (Quot.mk _ M : CobordismClass g f) (Quot.mk _ N))
    (c : SingularHomology.integralH1 (modelSurface g f)) :
    SingularHomology.integralH1.map M.param c = 0 ↔
      SingularHomology.integralH1.map N.param c = 0 :=
  h.param_eq_zero_iff c

/-- Non-example: two cobordisms which are `Y_k`-equivalent for no `k`. -/
theorem exists_ykEquivalent_never (i : Fin g) :
    ∃ M N : Cobordism g g,
      ∀ k, ¬ YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ N) :=
  (exists_not_ykEquivalent_identity i).elim fun M h => ⟨M, _, h⟩

/-- Claspers are connected: in genus three and more some surgery on the product along a Y-graph
gives a cobordism that is `Y_k`-equivalent to the product for no `k ≥ 2`. A second, trivial Y-graph
beside the Y-graph makes it a surgery along a clasper with two nodes, which is not connected. -/
theorem exists_isYGraphSurgery_not_ykEquivalent {g : ℕ} (hg : 3 ≤ g) :
    ∃ N : Cobordism g g, (Cobordism.identity g).IsYGraphSurgery N ∧ ∀ k, 2 ≤ k →
      ¬ YkEquivalent k (Quot.mk _ (Cobordism.identity g) : CobordismClass g g) (Quot.mk _ N) :=
  FurtherTheory.HomologyCylinders.exists_isYGraphSurgery_not_ykEquivalent hg

/-- `Y_k`-equivalence contains the surgeries in both directions. -/
theorem ykEquivalent_of_isYkSurgery {k : ℕ} {M N : Cobordism g f} (h : M.IsYkSurgery k N) :
    YkEquivalent (g := g) (f := f) k (Quot.mk _ M) (Quot.mk _ N) ∧
      YkEquivalent (g := g) (f := f) k (Quot.mk _ N) (Quot.mk _ M) :=
  ⟨.rel _ _ ⟨M, N, rfl, rfl, h⟩, .symm _ _ (.rel _ _ ⟨M, N, rfl, rfl, h⟩)⟩

/-- The surgeries see a cobordism only up to compatible homeomorphism. -/
theorem isSurgeryAlong_of_equivalent {M N N' : Cobordism g f} {P : M.InteriorPiece} {ι : Type}
    {κ : ι → ℝ × ℂ → P.space.carrier} (h : M.IsSurgeryAlong P κ N) (hN : N.Equivalent N') :
    M.IsSurgeryAlong P κ N' := by
  obtain ⟨F, hF, -⟩ := hN
  obtain ⟨hκ, hoff, φ, ν, ⟨hemb, ⟨hc, hinj⟩, hcore, hcov, hglue⟩, hm⟩ := h
  refine ⟨hκ, hoff, F ∘ φ, fun i => F ∘ ν i, ⟨F.isOpenEmbedding.comp hemb,
    ⟨fun i => ⟨F.continuous.comp_continuousOn (hc i).1, F.isOpenMap.comp (hc i).2⟩,
    fun i i' q hq q' hq' => F.injective.eq_iff.trans (hinj i i' q hq q' hq')⟩, ?_, ?_,
    fun i t θ r hr => congrArg F (hglue i t θ r hr)⟩,
    fun x => (congrArg F (hm x)).trans (hF x)⟩
  · intro i t hs
    rw [image_comp] at hs
    exact hcore i t (F.injective.mem_set_image.1 hs)
  · simp only [image_comp, ← image_iUnion, ← image_union]
    rw [hcov, image_univ, F.surjective.range_eq]

/-- Non-example: with the orientation of the piece reversed, an interior piece is none. -/
theorem not_isOrientedPiece_neg {M : Cobordism g f} (P : M.InteriorPiece) (w : P.space.carrier) :
    ¬ IsOrientedPiece (-P.space.orientation) M.orientation P.map := by
  rintro ⟨-, h⟩
  obtain ⟨hg, hint, hκ⟩ := P.isOrientedPiece.2 w
  obtain ⟨_, _, hκ'⟩ := h w
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  set T := (extChartAt (𝓡 3) w).target
  have hT : IsOpen T := isOpen_extChartAt_target w
  have hinj : InjOn (P.map ∘ (extChartAt (𝓡 3) w).symm) T :=
    P.isOrientedPiece.1.injective.comp_injOn (extChartAt (𝓡 3) w).symm.injOn
  have hneg := hκ.neg finrank_euclideanSpace_fin (by norm_num) hT hinj
  have hω : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      ((-P.space.orientation).toFun w) = -(Orientation.reindex ℝ Space
        (finCongr finrank_euclideanSpace_fin) (P.space.orientation.toFun w)) :=
    Orientation.reindex_neg (R := ℝ) _ _
  rw [hω] at hκ'
  have heq := hneg.unique hκ' hT hinj
  have hxT : extChartAt (𝓡 3) w w ∈ T := mem_extChartAt_target w
  obtain ⟨κ₀, hgen, hκ₀⟩ := exists_hasSimplexClass (hg := hg) finrank_euclideanSpace_fin
    (by norm_num) hT hinj (fun U hU hUo => by
      rw [image_comp]
      exact P.isOrientedPiece.1.isOpenMap _ (Manifold.isOpen_extChartAt_symm_image w (hU.trans hT.interior_eq.symm.subset) hUo)) hxT
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (P.space.orientation.toFun w))
  revert hgen hκ₀ κ₀
  rw [show (P.map ∘ (extChartAt (𝓡 3) w).symm) (extChartAt (𝓡 3) w w) = P.map w from
    congrArg P.map (extChartAt_to_inv w)]
  intro κ₀ hgen hκ₀
  rw [hκ.unique hκ₀ hT hinj] at heq
  have : Nonempty P.space.carrier := ⟨w⟩
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    ((P.isOrientedPiece.1.toOpenPartialHomeomorph P.map).symm.trans (chartAt Space w))
    (x := P.map w) (by simp [P.isOrientedPiece.1.toOpenPartialHomeomorph_left_inv]) (n := 3)
    finrank_euclideanSpace_fin
  exact neg_ne_self_of_bijective_smul ((span_singleton_eq_top_iff_bijective_smul hμ κ₀).1 hgen)
    (by norm_num) heq

/-- Non-example: nothing is a result of surgery along a solid torus squashed to a point. -/
theorem not_isSurgeryAlong_const {M : Cobordism g f} (P : M.InteriorPiece) (w : P.space.carrier)
    (N : Cobordism g f) : ¬ M.IsSurgeryAlong P (fun (_ : Unit) (_ : ℝ × ℂ) => w) N := by
  rintro ⟨-, -, φ, ν, ⟨-, ⟨-, hinj⟩, -, -, hglue⟩, -⟩
  have h1 := hglue () 0 0 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := hglue () 0 0 (1 / 3) ⟨by norm_num, by norm_num⟩
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1 h2
  have e := ((hinj () () _ ⟨trivial, by simp; norm_num⟩ _ ⟨trivial, by simp; norm_num⟩).1
    (h1.symm.trans h2)).2.1
  norm_num at e

/-- Surgery along no solid torus gives exactly the equivalent cobordisms. -/
theorem isSurgeryAlong_iff_equivalent_of_isEmpty {M N : Cobordism g f} (P : M.InteriorPiece)
    {ι : Type} [IsEmpty ι] (κ : ι → ℝ × ℂ → P.space.carrier) :
    M.IsSurgeryAlong P κ N ↔ M.Equivalent N := by
  refine ⟨?_, fun h => isSurgeryAlong_of_equivalent
    (isSurgeryRelBoundary_self_of_isEmpty (fun i => P.map ∘ κ i) M.param) h⟩
  rintro ⟨-, -, φ, ν, ⟨hemb, -, -, hcov, -⟩, hm⟩
  have hc : Clasper.GraphClasper.tubeCores (fun i => P.map ∘ κ i) = ∅ := iUnion_of_empty _
  rw [hc, compl_empty] at hemb hcov
  rw [iUnion_of_empty, union_empty, image_univ] at hcov
  have h := hemb.comp (Homeomorph.Set.univ M.carrier).symm.isOpenEmbedding
  exact Cobordism.equivalent_of_homeomorph
    (h.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hcov)) hm

/-- The Y-equivalence class contains its base. -/
theorem mem_yGraphClass_self (M₀ : LagrangianClass g f) : M₀ ∈ yGraphClass M₀ :=
  Relation.EqvGen.refl _

/-- It is closed under surgery along Y-graphs. -/
theorem mem_yGraphClass_of_isYGraphSurgery {M₀ a b : LagrangianClass g f} {M N : Cobordism g f}
    (ha : a ∈ yGraphClass M₀) (hM : Quot.mk _ M = a.1) (hN : Quot.mk _ N = b.1)
    (h : M.IsYGraphSurgery N) : b ∈ yGraphClass M₀ :=
  Relation.EqvGen.trans _ _ _ ha
    (.rel _ _ ⟨M, N, hM, hN, h⟩)

/-- It is closed under undoing a surgery along a Y-graph. -/
theorem mem_yGraphClass_of_isYGraphSurgery_rev {M₀ a b : LagrangianClass g f} {M N : Cobordism g f}
    (hb : b ∈ yGraphClass M₀) (hM : Quot.mk _ M = a.1) (hN : Quot.mk _ N = b.1)
    (h : M.IsYGraphSurgery N) : a ∈ yGraphClass M₀ :=
  Relation.EqvGen.trans _ _ _ hb
    (.symm _ _ (.rel _ _ ⟨M, N, hM, hN, h⟩))

/-- The classes are those of an equivalence relation: any member gives the same class. -/
theorem yGraphClass_eq_of_mem {M₀ c : LagrangianClass g f} (h : c ∈ yGraphClass M₀) :
    yGraphClass c = yGraphClass M₀ :=
  Set.ext fun _ => ⟨fun hd => Relation.EqvGen.trans _ _ _ h hd,
    fun hd => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hd⟩

/-- Link: the members of a class are `Y₁`-equivalent to its base. -/
theorem ykEquivalent_one_of_mem_yGraphClass {M₀ c : LagrangianClass g f}
    (h : c ∈ yGraphClass M₀) : YkEquivalent 1 M₀.1 c.1 :=
  h.mono fun _ _ ⟨M, N, hM, hN, h⟩ => ⟨M, N, hM, hN, isYkSurgery_one_of_isYGraphSurgery h⟩

/-- Locality: a link whose regluing gives the piece back, by a map which is the identity outside a
compact set, gives the cobordism back. -/
theorem isSurgeryAlong_self_of_regluing {M : Cobordism g f} (P : M.InteriorPiece) {ι : Type}
    {κ σ : ι → ℝ × ℂ → P.space.carrier} {ψ : P.space.carrier → P.space.carrier}
    (hκ : IsOpenSolidTori κ) (hC : IsCompact (Clasper.GraphClasper.tubeCores κ))
    (h : IsTopologicalRegluing κ ψ σ) (hψ : ψ =ᶠ[Filter.cocompact P.space.carrier] id) :
    M.IsSurgeryAlong P κ M := by
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  let e : PEmpty.{1} → ℝ × ℂ → P.space.carrier := fun i => i.elim
  have hc : Clasper.GraphClasper.tubeCores e = ∅ := iUnion_of_empty _
  refine IsSurgeryRelBoundary.of_eventuallyEq (σ := e) P.isOrientedPiece.1
    ⟨isEmptyElim, isEmptyElim⟩ ?_ hκ h hψ (hc ▸ isCompact_empty) hC
    (fun x => param_notMem_range P x) (isSurgeryRelBoundary_self_of_isEmpty _ M.param)
  refine ⟨?_, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, ?_, isEmptyElim⟩
  · rw [hc, compl_empty]
    exact (Homeomorph.Set.univ P.space.carrier).isOpenEmbedding
  · rw [hc, compl_empty, iUnion_of_empty, union_empty, image_id]

/-- Locality: links whose regluings of the piece agree outside a compact set have the same results
of surgery, so moves of links inside a piece, such as a slam-dunk, do not change them. -/
theorem isSurgeryAlong_of_regluing_eq {M N : Cobordism g f} (P : M.InteriorPiece) {ι ι' W : Type}
    [TopologicalSpace W] {κ : ι → ℝ × ℂ → P.space.carrier} {κ' : ι' → ℝ × ℂ → P.space.carrier}
    {ψ ψ' : P.space.carrier → W} {σ : ι → ℝ × ℂ → W} {σ' : ι' → ℝ × ℂ → W}
    (hκ : IsOpenSolidTori κ) (h : IsTopologicalRegluing κ ψ σ) (hκ' : IsOpenSolidTori κ')
    (h' : IsTopologicalRegluing κ' ψ' σ') (hψ : ψ' =ᶠ[Filter.cocompact P.space.carrier] ψ)
    (hC : IsCompact (Clasper.GraphClasper.tubeCores κ))
    (hC' : IsCompact (Clasper.GraphClasper.tubeCores κ')) (hN : M.IsSurgeryAlong P κ N) :
    M.IsSurgeryAlong P κ' N :=
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  IsSurgeryRelBoundary.of_eventuallyEq P.isOrientedPiece.1 hκ h hκ' h' hψ hC hC'
    (fun x => param_notMem_range P x) hN

/-- So a clasper with `k` nodes whose surgery gives the piece back in this way gives a
`Y_k`-surgery of the cobordism on itself. -/
theorem isYkSurgery_self_of_regluing {k : ℕ} {M : Cobordism g f} (P : M.InteriorPiece)
    {G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hc : IsConnected G.carrier) (hA : G.IsAllowable) (hn : G.numNodes = k)
    {U : Set P.space.carrier} {κ σ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hU : G.IsSurgeryTube U κ) (hκ : IsOpenSolidTori κ)
    (hC : IsCompact (Clasper.GraphClasper.tubeCores κ))
    {ψ : P.space.carrier → P.space.carrier} (h : IsTopologicalRegluing κ ψ σ)
    (hψ : ψ =ᶠ[Filter.cocompact P.space.carrier] id) : M.IsYkSurgery k M :=
  ⟨P, G, hc, hA, hn, U, κ, hU, isSurgeryAlong_self_of_regluing P hκ hC h hψ⟩

/-- Non-member: the product and the mapping cylinder of the twist of a handle are Lagrangian and
lie in different Y-equivalence classes. -/
theorem exists_not_mem_yGraphClass {g : ℕ} (i : Fin g) :
    ∃ M₀ c : LagrangianClass g g, c ∉ yGraphClass M₀ := by
  obtain ⟨N, hN⟩ := exists_isTwistCylinder i
  let M₀ : LagrangianClass g g :=
    ⟨Quot.mk _ (Cobordism.identity g), _, rfl, Cobordism.isLagrangian_identity g⟩
  let c : LagrangianClass g g := ⟨Quot.mk _ N, N, rfl, hN.isLagrangian⟩
  refine ⟨M₀, c, fun h => ?_⟩
  have hk := ykEquivalent_one_of_mem_yGraphClass h
  obtain ⟨e, ht, -, hb⟩ := id hN
  obtain ⟨hbij, -, he⟩ := Cobordism.firstHomologyMap_identity_ends g
  let φ : C(standardSurface g, standardSurface g) := ⟨handleTwist i, (handleTwist i).continuous⟩
  let E : C((Cobordism.identity g).carrier, N.carrier) := e
  have hE : Function.Bijective (SingularHomology.integralH1.map E) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom
  let α : SingularHomology.integralH1 (standardSurface g) := parallelClass i
  have hc : ∀ M : Cobordism g g, SingularHomology.integralH1.map M.param
      (SingularHomology.integralH1.map (modelTop g g) α - SingularHomology.integralH1.map (modelBottom g g) α) =
      SingularHomology.integralH1.map M.top α - SingularHomology.integralH1.map M.bottom α := fun M => by
    rw [map_sub, ← SingularHomology.integralH1.map_comp_apply, ← SingularHomology.integralH1.map_comp_apply]; rfl
  have he' : SingularHomology.integralH1.map (Cobordism.identity g).top α =
      SingularHomology.integralH1.map (Cobordism.identity g).bottom α := LinearMap.congr_fun he α
  have h0 := (YkEquivalent.param_eq_zero_iff (M := Cobordism.identity g) (N := N) hk _).1 (by rw [hc, he', sub_self])
  rw [hc, sub_eq_zero] at h0
  have et : SingularHomology.integralH1.map N.top α =
      SingularHomology.integralH1.map E (SingularHomology.integralH1.map (Cobordism.identity g).top (SingularHomology.integralH1.map φ α)) := by
    rw [← SingularHomology.integralH1.map_comp_apply, ← SingularHomology.integralH1.map_comp_apply,
      show N.top = (E.comp (Cobordism.identity g).top).comp φ from ContinuousMap.ext fun x => ht x]
  have eb : SingularHomology.integralH1.map N.bottom α =
      SingularHomology.integralH1.map E (SingularHomology.integralH1.map (Cobordism.identity g).top α) := by
    rw [he', ← SingularHomology.integralH1.map_comp_apply,
      show N.bottom = E.comp (Cobordism.identity g).bottom from ContinuousMap.ext fun x => hb x]
  exact HandleTwist.angleMap_moves i
    (congrArg _ (hbij.1 (hE.1 ((et.symm.trans h0).trans eb))))

/-- Example: a surgery along a Y-graph changes the cube, and the Y-equivalence class of the cube
has a second member. -/
theorem exists_isYGraphSurgery_ne :
    ∃ N : Cobordism 0 0, cubeCobordism.IsYGraphSurgery N ∧ ¬ cubeCobordism.Equivalent N ∧
      ∃ c ∈ yGraphClass cubeClass, c.1 = Quot.mk _ N ∧ c ≠ cubeClass := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYGraphSurgery_not_equivalent_cube
  refine ⟨N, hN, hne, ⟨Quot.mk _ N, N, rfl, hL⟩,
    mem_yGraphClass_of_isYGraphSurgery (mem_yGraphClass_self cubeClass) rfl rfl hN, rfl,
    fun e => hne (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val e).symm)⟩

/-- Example: the cube is `Y_1`-equivalent to another class. -/
theorem exists_ykEquivalent_one_ne :
    ∃ c : CobordismClass 0 0,
      c ≠ cubeClass.1 ∧ YkEquivalent 1 cubeClass.1 c := by
  obtain ⟨N, hN, hne, -⟩ := exists_isYGraphSurgery_ne
  exact ⟨Quot.mk _ N, fun e => hne (Cobordism.equivalent_of_mk_eq e.symm),
    .rel _ _ ⟨cubeCobordism, N, rfl, rfl, isYkSurgery_one_of_isYGraphSurgery hN⟩⟩

/-- Example: a surgery along a clasper with two nodes changes the cube, into another Lagrangian
cobordism which is `Y_2`-equivalent to it. -/
theorem exists_isYkSurgery_two_ne :
    ∃ N : Cobordism 0 0, cubeCobordism.IsYkSurgery 2 N ∧ N.IsLagrangian ∧
      (Quot.mk _ N : CobordismClass 0 0) ≠ cubeClass.1 ∧
        YkEquivalent 2 cubeClass.1 (Quot.mk _ N) := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYkSurgery_two_not_equivalent_cube
  exact ⟨N, hN, hL, fun e => hne (Cobordism.equivalent_of_mk_eq e.symm),
    .rel _ _ ⟨cubeCobordism, N, rfl, rfl, hN⟩⟩

/-- Surgery along a finite family of graph claspers in disjoint neighbourhoods has one class of
results. -/
theorem existsUnique_class_isSurgeryAlong {M : Cobordism g f} (P : M.InteriorPiece) {k : ℕ}
    {G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin k → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃! c : CobordismClass g f, ∃ N : Cobordism g f, Quot.mk _ N = c ∧
      M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2) N := by
  have : T2Space P.space.carrier :=
    have := M.isTopologicalManifold.2.1
    P.isOrientedPiece.1.isEmbedding.t2Space
  have h := isFramedTubes_sigma hκ hU
  obtain ⟨N, hN⟩ := M.exists_isSurgeryAlong P h
  refine ⟨_, ⟨N, rfl, hN⟩, ?_⟩
  rintro c ⟨N', rfl, hN'⟩
  exact Quot.sound (hN'.equivalent_of_isFramedTubes h hN)

/-- Framing one: surgery along a small unknot in the open box gives the cube back. -/
theorem isSurgeryAlong_unknot_one :
    cubeCobordism.IsSurgeryAlong
      ⟨⟨openBox, boxOrientation⟩, fun w => cubeRetraction (w : Space),
        openBox_oriented_cubeRetraction⟩
      (fun _ : Unit => unknotTube 1) cubeCobordism :=
  isSurgeryRelBoundary_unknot_one

/-- Framing zero: surgery along the same knot does not give the cube. -/
theorem not_isSurgeryAlong_unknot_zero :
    ¬ cubeCobordism.IsSurgeryAlong
      ⟨⟨openBox, boxOrientation⟩, fun w => cubeRetraction (w : Space),
        openBox_oriented_cubeRetraction⟩
      (fun _ : Unit => unknotTube 0) cubeCobordism :=
  not_isSurgeryRelBoundary_unknot_zero fun _ _ => rfl

/-- The members of a Y-equivalence class have the linking matrix of its base. -/
theorem hasLinking_of_mem {M₀ c : LagrangianClass g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hc : c ∈ yGraphClass M₀)
    (h : M₀.HasLinking L) : c.HasLinking L :=
  hasLinking_of_mem_yGraphClass h hc

end

end FiniteTypeFoundations.YSurgerySanity
