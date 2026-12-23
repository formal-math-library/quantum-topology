/-
Tests for ⊗-excision, homology theories and gluing morphisms of framed manifolds.
-/
import Canon.FactorizationHomology.Basic
import Canon.FactorizationHomology.Basic.Sanity
import Canon.FactorizationHomology.Excision.Sanity
import Canon.FactorizationHomology.FramedExcision
import Canon.FactorizationHomology.FramedExcision.Witnesses.ColouredManifolds
import Canon.FactorizationHomology.FramedExcision.Witnesses.Intervals
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.DisjointUnion
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.EmptyDiagram
import Canon.Lemmas.ComplementaryLemmas.FramingTheory.NoStructure
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.ColimitMorphismUnique
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Tests for ⊗-excision of framed manifolds

* The structure without data, `B = BTop(n)`, is a framing theory, and for it excision is
  `FactorizationHomology.IsExcisive` and the homology theories are
  `FactorizationHomology.HomologyTheory`.
* Framings restrict: the cocone of preimages of a collar-gluing lifts.
* Framings are local: the empty manifold has one framing, and a framing of a disjoint union is a
  pair of framings.  Being a disjoint union of intervals is no framing of the manifolds of dimension
  one, since the open balls of the circle are intervals.
* When the colimits exist, excision is the invertibility of all gluing morphisms, and the
  homology theories are the functors for which they are invertible.
* Connected components, with values in sets, are homology theories; their gluing morphisms are
  bijections, and not every map with the same ends is one.
* The relative tensor product is taken over all disc-like sets: two points give the product of
  their values, the circle cut into two arcs one point.
* The gluing morphism exists when the colimit does, and it ends at the value on the glued manifold.
  Whichever framed preimages it is made from, it is unique up to an equivalence of its source.  It
  is invertible for an excisive functor.
* A structure with data: framings that are locally constant colourings, `B = BTop(n) × S`.  For each
  colour, whether some point has it is a homology theory, and its gluing morphism depends on the
  colouring.
-/

namespace FactorizationHomology

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat CartesianMonoidalCategory

/-- A map without horns to fill: the identity is a right fibration. -/
theorem isRightFibration_id (X : SSet.{u}) : InfinityCat.IsRightFibration (𝟙 X) :=
  fun _ _ _ σ₀ τ h => ⟨τ, h.symm.trans (Category.comp_id σ₀), Category.comp_id τ⟩

/-- Example: no structure at all, `B = BTop(n)`: the identity of the ∞-category of manifolds. -/
theorem isFramingTheory_id (n : ℕ) :
    IsFramingTheory n (MfldOp.proj.{u} n) (𝟙 (MfldOp.{u} n)) :=
  ⟨inferInstance, ⟨Category.id_comp _, fun _ he => he⟩, isRightFibration_id _,
    ComplementaryLemmas.hasLocalFramings_id n⟩

/-- Non-example: the disjoint unions of intervals among the manifolds of dimension one.  They form a
symmetric monoidal right fibration, but being one of them is not local: the open balls of the circle
are intervals. -/
theorem _root_.ComplementaryLemmas.not_isFramingTheory_intervals :
    let p : (DiskOp.{0} 1 : SSet.{1}) ⟶ NFin.{1} := (DiskOp.{0} 1).ι ≫ MfldOp.proj 1
    IsSymmetricMonoidal p ∧ IsSymMonFunctor p (MfldOp.proj.{0} 1) (DiskOp.{0} 1).ι ∧
      InfinityCat.IsRightFibration (IsFramingTheory.forget 1 p (DiskOp.{0} 1).ι rfl) ∧
        ¬ IsFramingTheory 1 p (DiskOp.{0} 1).ι :=
  ⟨isSymmetricMonoidal_diskOp_ι_comp_proj 1, isSymMonFunctor_diskOp_ι 1,
    ComplementaryLemmas.Intervals.isRightFibration_forget,
    fun h => ComplementaryLemmas.Intervals.not_hasLocalFramings h.2.choose_spec.2⟩

/-- Framed manifolds have disjoint unions: manifolds without structure, but taken one at a time,
without families of them and their disjoint unions, forget framings and are no framing theory. -/
theorem _root_.ComplementaryLemmas.exists_isFramingFunctor_not_isFramingTheory (n : ℕ) :
    ∃ (D : SSet.{u+1}) (p : D ⟶ NFin.{u+1}) (π : D ⟶ MfldOp.{u} n),
      IsFramingFunctor n p π ∧ ¬ IsFramingTheory n p π := by
  let D : SSet.{u+1} := underlying (MfldOp.proj.{u} n)
  let π : D ⟶ MfldOp.{u} n := (underlying (MfldOp.proj.{u} n)).ι
  have hp : π ≫ MfldOp.proj n = SSet.const (NFin.pt 1) := fibre_ι_comp _ _
  let F := IsFramingTheory.forget n (π ≫ MfldOp.proj n) π rfl
  let G : D ⟶ underlying (π ≫ MfldOp.proj n) :=
    Subcomplex.lift (𝟙 D) (range_le_fibre _ _ _ ((Category.id_comp _).trans hp))
  have hG : G ≫ F = 𝟙 D := (cancel_mono π).1 rfl
  have hF : F ≫ G = 𝟙 _ := by
    rw [← cancel_mono (underlying (π ≫ MfldOp.proj n)).ι]
    exact (cancel_mono π).1 rfl
  refine ⟨D, π ≫ MfldOp.proj n, π, ⟨⟨rfl, fun e he => ?_⟩, fun m i hi σ₀ τ h => ?_, fun M => ?_⟩,
    fun h => ?_⟩
  · -- a coCartesian edge lies over an identity, so it is invertible
    have hi := he.isInvertibleEdge_of_base (innerFibration_of_quasicategory_nerve _) (Edge.mk' e)
      ⟨(Edge.InvStruct.invStructId (NFin.pt.{u+1} 1)).ofEq
        (congrArg (fun φ : D ⟶ NFin.{u+1} => φ.app (op ⦋1⦌) e) hp).symm⟩
    exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_of_quasicategory_nerve _)
      ((Edge.mk' e).map π) (hi.elim fun I => ⟨(I.map π).ofEq rfl⟩)
  · exact ⟨τ ≫ G, by rw [← Category.assoc, ← h, Category.assoc, hF, Category.comp_id],
      by rw [Category.assoc, hG, Category.comp_id]⟩
  · have : IsIso (Over.mk F).hom := ⟨G, hF, hG⟩
    exact SSet.isLocalAlong_of_mono _ (MorphismProperty.of_isIso leftHornInclusions.rlp _)
      fun _ => ⟨Over.homMk (ComplementaryLemmas.embeddedManifolds n M ≫ G) (by
        change (ComplementaryLemmas.embeddedManifolds n M ≫ G) ≫ F = _
        rw [Category.assoc, hG, Category.comp_id]
        rfl)⟩
  · obtain ⟨_, -, -, -, K, -, -⟩ := h.1.segal 0
    let x := K.app (op ⦋0⦌) ((Limits.Pi.lift fun i : Fin 0 => i.elim0 :
      (Δ[0] : SSet.{u+1}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0))
    have h₀ : (π ≫ MfldOp.proj n).app _ x.1 = NFin.pt 0 := (vertex_mem_fibre_iff _ _ _).1 x.2
    exact absurd (NFin.pt_injective (((InfinityCat.const_app_vertex _ _).symm.trans
      (congrArg (fun φ : D ⟶ NFin.{u+1} => φ.app (op ⦋0⦌) x.1) hp.symm)).trans h₀)) Nat.one_ne_zero

/-- Non-example: a map that does not commute with the maps to pointed finite sets presents no
framed manifolds. -/
theorem not_isFramingTheory_const (n : ℕ) (M : Mfld.{u} n) :
    ¬ IsFramingTheory n (MfldOp.proj.{u} n)
      (SSet.const (MfldOp.pt M) : MfldOp.{u} n ⟶ MfldOp.{u} n) := by
  intro h
  let e : (MfldOp.{u} n) _⦋0⦌ :=
    (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app _ (nerveEquiv.symm ⟨0, Fin.elim0⟩)
  have h0 : (MfldOp.proj n).app _ (MfldOp.pt M) = (MfldOp.proj n).app _ e :=
    congrArg (fun φ : MfldOp.{u} n ⟶ NFin.{u+1} => φ.app (op ⦋0⦌) e) h.2.choose.1
  rw [MfldOp.proj_app_pt, MfldOp.proj_app_vertex] at h0
  exact absurd (NFin.pt_injective h0) Nat.one_ne_zero

/-- Non-example: nothing at all.  A framing theory has the empty family of framed manifolds, the
object over `⟨0⟩`, so the empty simplicial set presents none. -/
theorem not_isFramingTheory_empty (n : ℕ) :
    ¬ IsFramingTheory n ((⊥ : (NFin.{u+1}).Subcomplex).ι)
      (Subcomplex.isInitialBot.to (MfldOp.{u} n)) := fun h => by
  obtain ⟨F, -, -, -, G, -, -⟩ := h.1.segal 0
  exact ((G.app (op ⦋0⦌) ((Limits.Pi.lift fun i : Fin 0 => i.elim0 :
    (Δ[0] : SSet.{u+1}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0))).1.2 :
      _ ∈ ((⊥ : (NFin.{u+1}).Subcomplex).obj (op ⦋0⦌))).elim

section General

variable {n : ℕ} {D : SSet.{u+1}} {p : D ⟶ NFin.{u+1}} {π : D ⟶ MfldOp.{u} n}
  (hπ : IsFramingFunctor n p π)

include hπ

/-- A framed manifold is an object of the underlying ∞-category. -/
theorem IsFramingFunctor.vertex_mem_underlying {M : Mfld.{u} n} {Mf : D _⦋0⦌}
    (hM : π.app _ Mf = MfldOp.pt M) : Mf ∈ (underlying p).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ Mf) hπ.choose.1).symm.trans
    ((congrArg ((MfldOp.proj n).app _) hM).trans (MfldOp.proj_app_pt M)))

/-- Framings restrict: the cocone of the preimages of the disc-like subsets of a collar-gluing
of a framed manifold lifts to framed manifolds, with the framed manifold as cocone point. -/
theorem IsFramingFunctor.exists_isPreimageLift {M : Mfld.{u} n} (Mf : D _⦋0⦌)
    (hM : π.app _ Mf = MfldOp.pt M) (f : C(M, ℝ)) :
    ∃ L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D,
      IsFramingTheory.IsPreimageLift n π Mf f L := by
  let K : SSet.{u+1} := nerve (IsExcisive.DiscLikeIndex n f)
  let H : K ⊗ Δ[1] ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) :=
    Subcomplex.lift (nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n)
      (range_le_fibre _ _ _ (by rw [Category.assoc, MfldOp.ofNerve_comp_proj, comp_const]))
  let v : K ⟶ (underlying p : SSet.{u+1}) :=
    SSet.const ⟨Mf, IsFramingFunctor.vertex_mem_underlying hπ hM⟩
  have hv : v ≫ IsFramingTheory.forget n p π hπ.choose.1 = ι₁ ≫ H := by
    rw [← cancel_mono (underlying (MfldOp.proj.{u} n)).ι, Category.assoc, Category.assoc]
    change SSet.const _ ≫ (underlying p).ι ≫ π =
      ι₁ ≫ nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n
    rw [ι₁_nerveCocone_assoc]
    refine ((const_comp _ _).trans ((congrArg SSet.const ?_).trans (const_comp _ _).symm))
    exact hM
  obtain ⟨L, hL, -, h1⟩ := exists_homotopy_lift hπ.choose_spec.1
    (⊥ : K.Subcomplex).ι H
    ((⊥ : K.Subcomplex).ι ▷ Δ[1] ≫ fst _ _ ≫ v) v
    (by rw [Category.assoc, Category.assoc, hv]
        have : IsEmpty ((((⊥ : K.Subcomplex) : SSet.{u+1}) ⊗ Δ[1] : SSet.{u+1}) _⦋0⦌) :=
          ⟨fun x => (x.1 : ((⊥ : K.Subcomplex).obj (op ⦋0⦌) : Set _)).2.elim⟩
        exact hom_ext_of_isEmpty_vertex _ _)
    hv (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨L ≫ (underlying p).ι, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      (congrArg (fun φ => φ ≫ (underlying (MfldOp.proj.{u} n)).ι) hL)
  · rw [← Category.assoc, h1]
    exact const_comp _ _

/-- **The empty manifold has one framing**: there is one, and any two are connected by a path of
framings.  So numbers attached to manifolds, which add up in disjoint unions, are no framings. -/
theorem _root_.ComplementaryLemmas.exists_edge_framing_of_isEmpty {M : Mfld.{u} n} [IsEmpty M] :
    (∃ x, π.app _ x = MfldOp.pt M) ∧ ∀ x y, π.app _ x = MfldOp.pt M → π.app _ y = MfldOp.pt M →
      ∃ e : Edge x y, π.app _ e.edge = (MfldOp.{u} n).σ 0 (MfldOp.pt M) := by
  obtain ⟨h, hr, hl⟩ := id hπ
  have : IsEmpty ((nerve (ComplementaryLemmas.openBalls n M).FullSubcategory) _⦋0⦌) := ⟨fun v => by
    obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨e⟩ := U.property
    exact isEmptyElim (U.obj.hom.1 (e.symm 0))⟩
  let b : (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) _⦋0⦌ :=
    ⟨MfldOp.pt M, (vertex_mem_fibre_iff _ _ _).2 (MfldOp.proj_app_pt M)⟩
  let c := nerveCocone (Over.forgetCocone M)
  have hc : Subcomplex.range (c ≫ MfldOp.ofNerve n) ≤ underlying (MfldOp.proj.{u} n) :=
    range_le_fibre _ _ _ (by rw [Category.assoc, MfldOp.ofNerve_comp_proj, comp_const])
  have key := ComplementaryLemmas.exists_edge_of_isLocalAlong_of_isEmpty hr _ this (hl M) (b := b)
    (Subcomplex.lift (c ≫ MfldOp.ofNerve n) hc)
    ((cancel_mono (underlying (MfldOp.proj.{u} n)).ι).1
      (ι₀_nerveCocone_assoc (Over.forgetCocone M) (MfldOp.ofNerve n)))
    ((cancel_mono (underlying (MfldOp.proj.{u} n)).ι).1
      ((ι₁_nerveCocone_assoc (Over.forgetCocone M) (MfldOp.ofNerve n)).trans
        ((const_comp _ _).trans (const_comp b (underlying (MfldOp.proj.{u} n)).ι).symm)))
    (nerveEquiv.symm (Over.mk (𝟙 M))) ((cancel_mono (underlying (MfldOp.proj.{u} n)).ι).1 (by
      refine SSet.yonedaEquiv.injective ((congrArg ((MfldOp.ofNerve n).app (op ⦋1⦌))
        ((component_nerveHomotopy (Over.forgetCocone M).ι (Over.mk (𝟙 M))).trans
          (nerve.σ₀_mk₀_eq M).symm)).trans ?_)
      exact (SSet.σ_naturality_apply (MfldOp.ofNerve n) 0 (nerveEquiv.symm M)).trans (congrArg
        (fun a : ⦋1⦌ ⟶ ⦋0⦌ => (MfldOp n).map a.op (MfldOp.pt M)) (Subsingleton.elim _ _))))
  refine ⟨let ⟨x, hx⟩ := key.1; ⟨x.1, congrArg Subtype.val hx⟩, fun x y hx hy => ?_⟩
  obtain ⟨e, he⟩ := key.2 ⟨x, IsFramingFunctor.vertex_mem_underlying hπ hx⟩
    ⟨y, IsFramingFunctor.vertex_mem_underlying hπ hy⟩ (Subtype.ext hx) (Subtype.ext hy)
  exact ⟨e.map (underlying p).ι, congrArg Subtype.val he⟩

/-- **A framing of a disjoint union is a pair of framings**: two framings of the parts are the
restrictions of a framing of the disjoint union, and any two such framings are connected by a path
of framings. -/
theorem _root_.ComplementaryLemmas.exists_framing_disjointUnion {M A B : Mfld.{u} n} {i : A ⟶ M}
    {j : B ⟶ M} (hij : IsHomeomorph (Sum.elim i.1 j.1)) {a b : D _⦋0⦌}
    (ha : π.app _ a = MfldOp.pt A) (hb : π.app _ b = MfldOp.pt B) :
    let IsJoint (m : D _⦋0⦌) : Prop := ∃ (e : Edge a m) (f : Edge b m),
      π.app _ e.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk i).edge ∧
        π.app _ f.edge = (MfldOp.ofNerve n).app _ (nerve.edgeMk j).edge
    (∃ m, IsJoint m) ∧ ∀ m m', IsJoint m → IsJoint m' →
      ∃ g : Edge m m', π.app _ g.edge = (MfldOp.{u} n).σ 0 (MfldOp.pt M) := by
  obtain ⟨m, e, f, -, he, hf⟩ := ComplementaryLemmas.DisjointUnion.exists_framing hπ hij ha hb
  exact ⟨⟨m, e, f, he, hf⟩, fun m m' ⟨_, _, he, hf⟩ ⟨_, _, he', hf'⟩ =>
    ComplementaryLemmas.DisjointUnion.exists_edge_framing hπ hij he he' hf hf'⟩

end General

section General

variable {n : ℕ} {D : SSet.{u+1}} {p : D ⟶ NFin.{u+1}} {π : D ⟶ MfldOp.{u} n}
  (hπ : IsFramingTheory n p π) {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q]

/-- Non-example, for every kind of framings: the property that every manifold has is never a
homology theory, since its value on the empty manifold is not the unit "false". -/
theorem IsFramingTheory.not_isFramedExcisive_true :
    ¬ IsFramedExcisive n p π PropFam.proj.{u+1} hπ
      (π ≫ MfldOp.ofInvariant (fun _ : Mfld.{u} n => True) fun _ _ _ _ => trivial) := by
  intro h
  obtain ⟨F, -, -, -, G, -, -⟩ := hπ.1.segal 0
  let x := G.app (op ⦋0⦌) ((Limits.Pi.lift fun i : Fin 0 => i.elim0 :
    (Δ[0] : SSet.{u+1}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨e, he1, hep, hec⟩ := hπ.1.isCoCartesianFibration.2 x.1
    (NFin.fold 0).edge ((NFin.fold 0).src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2).symm)
  let P : D ⟶ nerve PropFam.{u+1} :=
    π ≫ MfldOp.ofInvariant (fun _ : Mfld.{u} n => True) fun _ _ _ _ => trivial
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (P.app _ e)
  have hco := h.1.2 e hec
  rw [show P.app _ e = _ from hf] at hco
  have hp : PropFam.proj.{u+1}.app _ (P.app _ e) = (NFin.fold 0).edge :=
    (congrArg (fun φ : D ⟶ NFin.{u+1} => φ.app _ e) h.1.1).trans hep
  rw [hf] at hp
  replace hp := (nerveMap_app_mk₁ PropFam.index f).symm.trans hp
  have hX : X.card = 0 := congrArg FinPtd.card
    (congrArg (fun s : ComposableArrows FinPtd.{u+1} 1 => s.obj 0) hp)
  have hY : Y.card = 1 := congrArg FinPtd.card
    (congrArg (fun s : ComposableArrows FinPtd.{u+1} 1 => s.obj 1) hp)
  have hmem : ∀ b, Y.mem b := by
    have h0 : (nerve PropFam.{u+1}).δ 0 (P.app _ e) = nerveEquiv.symm
        ((MfldOp.Fam.invariantFunctor (fun _ : Mfld.{u} n => True) fun _ _ _ _ => trivial).obj
          (MfldOp.family (π.app _ (D.δ 0 e)))) := by
      rw [← SSet.δ_naturality_apply]
      exact (congrArg ((MfldOp.ofInvariant (fun _ : Mfld.{u} n => True)
        fun _ _ _ _ => trivial).app _) (MfldOp.ofNerve_app_family _).symm).trans
          (MfldOp.ofInvariant_app_vertex _ _ _)
    rw [hf] at h0
    obtain rfl : Y = _ := congrArg (fun s : ComposableArrows PropFam.{u+1} 0 => s.obj 0) h0
    exact fun _ => trivial
  obtain ⟨a, -, -⟩ := ((PropFam.isCoCartesianEdge_iff f).1 hco ⟨0, by omega⟩).1 (hmem _)
  exact absurd a.2 (by omega)

/-- A functor underlies a homology theory exactly when it is excisive. -/
theorem FramedHomologyTheory.exists_eq_iff (G : D ⟶ V) :
    (∃ F : (FramedHomologyTheory n p π q hπ).obj _⦋0⦌,
        FramedHomologyTheory.toHom n p π q hπ F = G) ↔
      IsFramedExcisive n p π q hπ G := by
  constructor
  · rintro ⟨F, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff _).1 F.2
  · intro h
    exact ⟨⟨⟨homVertexEquiv _ _ G, (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 h.1⟩,
      (vertex_mem_fullSubcomplex_iff _).2 (by
        change IsFramedExcisive n p π q hπ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ G))
        rwa [Equiv.symm_apply_apply])⟩, Equiv.symm_apply_apply _ _⟩

include hπ in
omit [IsSymmetricMonoidal q] in
/-- The functor of a collar-gluing sends the framed preimages and their inclusions into the
underlying ∞-category, with cocone point the value on the framed manifold. -/
theorem IsFramingTheory.IsPreimageLift.exists_underlying {F : D ⟶ V}
    (hF : IsSymMonFunctor p q F) {M : Mfld.{u} n} {Mf : D _⦋0⦌}
    (hM : π.app _ Mf = MfldOp.pt M) {f : C(M, ℝ)}
    {L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D}
    (hL : IsFramingTheory.IsPreimageLift n π Mf f L) :
    ∃ (c : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1}))
      (b : (underlying q : SSet.{u+1}) _⦋0⦌),
      c ≫ (underlying q).ι = L ≫ F ∧ ι₁ ≫ c = SSet.const b ∧ b.1 = F.app _ Mf := by
  have hc : (L ≫ F) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hF.1, ← hπ.2.choose.1, ← Category.assoc, hL.1,
      Category.assoc, MfldOp.ofNerve_comp_proj, comp_const]
  have hb : F.app _ Mf ∈ (underlying q).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ Mf) hF.1).trans
      ((vertex_mem_fibre_iff _ _ _).1
        (IsFramingFunctor.vertex_mem_underlying hπ.2 hM)))
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hc), ⟨_, hb⟩, Subcomplex.lift_ι _ _, ?_, rfl⟩
  rw [← cancel_mono (underlying q).ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
    hL.2]
  exact (const_comp Mf F).trans (const_comp (⟨_, hb⟩ : (underlying q : SSet.{u+1}) _⦋0⦌)
    (underlying q).ι).symm

/-- The gluing morphism exists as soon as the relative tensor product does, and it ends at the
value on the glued manifold. -/
theorem exists_isGluingMorphism {F : D ⟶ V} (hF : IsSymMonFunctor p q F) {M : Mfld.{u} n}
    {Mf : D _⦋0⦌} (hM : π.app _ Mf = MfldOp.pt M) {f : C(M, ℝ)} (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (hV : HasColimitsOfShape (nerve (IsExcisive.DiscLikeIndex n f))
      (underlying q : SSet.{u+1})) :
    ∃ (a b : (underlying q : SSet.{u+1}) _⦋0⦌) (g : Edge a b),
      IsGluingMorphism n p π q hπ F Mf f g ∧ b.1 = F.app _ Mf := by
  obtain ⟨L, hL⟩ := IsFramingFunctor.exists_isPreimageLift hπ.2 Mf hM f
  obtain ⟨c, b, hc, hb, hbF⟩ := hL.exists_underlying hπ hF hM
  obtain ⟨h, a, hp, hcol⟩ := hV (ι₀ ≫ c)
  obtain ⟨ha, hs⟩ := id hcol
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one (altSlice.coconeVertex h a ha)
    (altSlice.coconeVertexOf c b hp.symm hb)
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ σ₀)
  rw [σ₀, σ₁] at e
  have ea : (altSlice.forget (ι₀ ≫ h)).app _ (altSlice.coconeVertex h a ha) = a :=
    yonedaEquiv_const _
  have eb : (altSlice.forget (ι₀ ≫ h)).app _ (altSlice.coconeVertexOf c b hp.symm hb) = b :=
    yonedaEquiv_const _
  exact ⟨a, b, Edge.mk ((altSlice.forget (ι₀ ≫ h)).app _ e.edge)
      ((e.map (altSlice.forget (ι₀ ≫ h))).src_eq.trans ea)
      ((e.map (altSlice.forget (ι₀ ≫ h))).tgt_eq.trans eb),
    ⟨hF, hM, hf, h₁, h₂, h₀, L, h, c, ha, hp.symm, hb, hL, hc, hcol, e, rfl⟩, hbF⟩

omit [IsSymmetricMonoidal q] in
/-- The value at the cocone point of `F` applied to a cocone of framed preimages. -/
theorem IsFramingTheory.IsPreimageLift.val_eq {F : D ⟶ V} {M : Mfld.{u} n} {Mf : D _⦋0⦌}
    {f : C(M, ℝ)} {L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D}
    (hL : IsFramingTheory.IsPreimageLift n π Mf f L)
    {c : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u+1})}
    {b : (underlying q : SSet.{u+1}) _⦋0⦌} (hb : ι₁ ≫ c = SSet.const b)
    (hc : c ≫ (underlying q).ι = L ≫ F) : b.1 = F.app _ Mf := by
  obtain ⟨X, -⟩ := IsExcisive.DiscLikeIndex.exists_eq_empty n f
  have h : (SSet.const b.1 : nerve (IsExcisive.DiscLikeIndex n f) ⟶ V) =
      SSet.const (F.app _ Mf) := by
    rw [← const_comp Mf F, ← hL.2, Category.assoc, ← hc, ← Category.assoc, hb]
    exact (const_comp b (underlying q).ι).symm
  have h' := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm X)) h
  exact (InfinityCat.const_app_vertex _ _).symm.trans
    (h'.trans (InfinityCat.const_app_vertex _ _))

/-- Value: every gluing morphism ends at the value on the glued framed manifold, with the framing
that it has. -/
theorem IsGluingMorphism.tgt_eq_app {F : D ⟶ V} {M : Mfld.{u} n} {Mf : D _⦋0⦌} {f : C(M, ℝ)}
    {a b : (underlying q : SSet.{u+1}) _⦋0⦌} {g : Edge a b}
    (hg : IsGluingMorphism n p π q hπ F Mf f g) : b.1 = F.app _ Mf := by
  obtain ⟨-, -, -, -, -, -, L, h, c, ha, hc, hb, hL, hcF, -⟩ := hg
  exact hL.val_eq hb hcF

/-- Excision says that the gluing morphisms are equivalences. -/
theorem IsFramedExcisive.isInvertibleEdge {F : D ⟶ V} (hF : IsFramedExcisive n p π q hπ F)
    {M : Mfld.{u} n} {Mf : D _⦋0⦌} {f : C(M, ℝ)} {a b : (underlying q : SSet.{u+1}) _⦋0⦌}
    {g : Edge a b} (hg : IsGluingMorphism n p π q hπ F Mf f g) : IsInvertibleEdge g := by
  obtain ⟨-, hM, hf, h₁, h₂, h₀, L, h, c, ha, hc, hb, hL, hcF, hcol, e, he⟩ := hg
  obtain ⟨c', x, hc', hcol'⟩ := hF.2 M Mf hM f hf h₁ h₂ h₀ L hL
  obtain rfl : c' = c := (cancel_mono (underlying q).ι).1 (hc'.trans hcF.symm)
  obtain ⟨hx, -⟩ := id hcol'
  obtain ⟨X, -⟩ := IsExcisive.DiscLikeIndex.exists_eq_empty n f
  obtain rfl : x = b := by
    have := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm X)) (hx.symm.trans hb)
    exact (InfinityCat.const_app_vertex _ _).symm.trans
      (this.trans (InfinityCat.const_app_vertex _ _))
  have hs := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h a rfl ha).1 hcol
  have hs' := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf c' x hc hb).1 hcol'
  have hi := (hs.isInvertibleEdge hs' e).map (altSlice.forget (ι₀ ≫ h))
  have ea : (altSlice.forget (ι₀ ≫ h)).app _ (altSlice.coconeVertex h a ha) = a :=
    yonedaEquiv_const _
  have eb : (altSlice.forget (ι₀ ≫ h)).app _ (altSlice.coconeVertexOf c' x hc hb) = x :=
    yonedaEquiv_const _
  have key : ∀ {a' b' : (underlying q : SSet.{u+1}) _⦋0⦌} (g' : Edge a' b'), a' = a → b' = x →
      g'.edge = g.edge → IsInvertibleEdge g' → IsInvertibleEdge g := by
    rintro a' b' g' rfl rfl h' hi'
    obtain rfl := Edge.ext h'
    exact hi'
  exact key (e.map (altSlice.forget (ι₀ ≫ h))) ea eb he hi

/-- An excisive functor has a gluing morphism for every collar-gluing of a framed manifold: an
equivalence to its value on the glued manifold. -/
theorem IsFramedExcisive.exists_isGluingMorphism {F : D ⟶ V} (hF : IsFramedExcisive n p π q hπ F)
    {M : Mfld.{u} n} {Mf : D _⦋0⦌} (hM : π.app _ Mf = MfldOp.pt M) {f : C(M, ℝ)}
    (hf : IsCollarGluing n f) (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    ∃ (a b : (underlying q : SSet.{u+1}) _⦋0⦌) (g : Edge a b),
      IsGluingMorphism n p π q hπ F Mf f g ∧ IsInvertibleEdge g ∧ b.1 = F.app _ Mf := by
  obtain ⟨L, hL⟩ := IsFramingFunctor.exists_isPreimageLift hπ.2 Mf hM f
  obtain ⟨c, b, hcF, hcol⟩ := hF.2 M Mf hM f hf h₁ h₂ h₀ L hL
  obtain ⟨hb, -⟩ := id hcol
  obtain ⟨ha, ⟨e⟩⟩ := hcol.exists_edge_coconeVertexOf rfl hb
  have ea : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertex c b ha) = b :=
    yonedaEquiv_const _
  have eb : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertexOf c b rfl hb) = b :=
    yonedaEquiv_const _
  have hg : IsGluingMorphism n p π q hπ F Mf f
      (Edge.mk ((altSlice.forget (ι₀ ≫ c)).app _ e.edge)
        ((e.map (altSlice.forget (ι₀ ≫ c))).src_eq.trans ea)
        ((e.map (altSlice.forget (ι₀ ≫ c))).tgt_eq.trans eb)) :=
    ⟨hF.1, hM, hf, h₁, h₂, h₀, L, c, c, ha, rfl, hb, hL, hcF, hcol, e, rfl⟩
  exact ⟨b, b, _, hg, hF.isInvertibleEdge hπ hg, hL.val_eq hb hcF⟩

/-- **The condition of the source.**  When the underlying ∞-category of `V` has the colimits that
are the relative tensor products, as for a `⊗`-presentable `V`, a symmetric monoidal functor is
excisive exactly when all its gluing morphisms are equivalences. -/
theorem isFramedExcisive_iff_forall_isInvertibleEdge {F : D ⟶ V} (hF : IsSymMonFunctor p q F)
    (hV : ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      HasColimitsOfShape (nerve (IsExcisive.DiscLikeIndex n f)) (underlying q : SSet.{u+1})) :
    IsFramedExcisive n p π q hπ F ↔
      ∀ (M : Mfld.{u} n) (Mf : D _⦋0⦌) (f : C(M, ℝ))
        (a b : (underlying q : SSet.{u+1}) _⦋0⦌) (g : Edge a b),
          IsGluingMorphism n p π q hπ F Mf f g → IsInvertibleEdge g := by
  refine ⟨fun h M Mf f a b g hg => h.isInvertibleEdge hπ hg, fun H => ⟨hF, ?_⟩⟩
  intro M Mf hM f hf h₁ h₂ h₀ L hL
  obtain ⟨c, b, hcF, hb, -⟩ := hL.exists_underlying hπ hF hM
  obtain ⟨h, a, hp, hh⟩ := hV M f hf (ι₀ ≫ c)
  obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf hp.symm hb
  refine ⟨c, b, hcF, (hh.iff_isInvertibleEdge ha hp.symm hb e).2 ?_⟩
  have ea : (altSlice.forget (ι₀ ≫ h)).app _ (altSlice.coconeVertex h a ha) = a :=
    yonedaEquiv_const _
  have eb : (altSlice.forget (ι₀ ≫ h)).app _ (altSlice.coconeVertexOf c b hp.symm hb) = b :=
    yonedaEquiv_const _
  have key : ∀ {a' b' : (underlying q : SSet.{u+1}) _⦋0⦌} (g' : Edge a' b') (g : Edge a b),
      a' = a → b' = b → g.edge = g'.edge → IsInvertibleEdge g → IsInvertibleEdge g' := by
    rintro a' b' g' g rfl rfl h' hi
    obtain rfl := Edge.ext h'
    exact hi
  exact key _ _ ea eb rfl (H M Mf f a b
    (Edge.mk ((altSlice.forget (ι₀ ≫ h)).app _ e.edge)
      ((e.map (altSlice.forget (ι₀ ≫ h))).src_eq.trans ea)
      ((e.map (altSlice.forget (ι₀ ≫ h))).tgt_eq.trans eb))
    ⟨hF, hM, hf, h₁, h₂, h₀, L, h, c, ha, hp.symm, hb, hL, hcF, hh, e, rfl⟩)

/-- In that setting the homology theories are the symmetric monoidal functors all of whose
gluing morphisms are equivalences. -/
theorem FramedHomologyTheory.exists_eq_iff_forall_isInvertibleEdge (G : D ⟶ V)
    (hV : ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      HasColimitsOfShape (nerve (IsExcisive.DiscLikeIndex n f)) (underlying q : SSet.{u+1})) :
    (∃ F : (FramedHomologyTheory n p π q hπ).obj _⦋0⦌,
        FramedHomologyTheory.toHom n p π q hπ F = G) ↔
      IsSymMonFunctor p q G ∧ ∀ (M : Mfld.{u} n) (Mf : D _⦋0⦌) (f : C(M, ℝ))
        (a b : (underlying q : SSet.{u+1}) _⦋0⦌) (g : Edge a b),
          IsGluingMorphism n p π q hπ G Mf f g → IsInvertibleEdge g :=
  (FramedHomologyTheory.exists_eq_iff hπ G).trans
    ⟨fun h => ⟨h.1, ((isFramedExcisive_iff_forall_isInvertibleEdge hπ h.1 hV).1 h)⟩,
      fun h => (isFramedExcisive_iff_forall_isInvertibleEdge hπ h.1 hV).2 h.2⟩

/-- **Uniqueness.** Two gluing morphisms of one collar-gluing of a framed manifold agree up to
homotopy after an equivalence of their sources, whichever framed preimages they are made from. -/
theorem IsGluingMorphism.exists_compStruct {F : D ⟶ V} {M : Mfld.{u} n} {Mf : D _⦋0⦌} {f : C(M, ℝ)}
    {a a' b : (underlying q : SSet.{u+1}) _⦋0⦌} {g : Edge a b} {g' : Edge a' b}
    (hg : IsGluingMorphism n p π q hπ F Mf f g) (hg' : IsGluingMorphism n p π q hπ F Mf f g') :
    ∃ d : Edge a a', IsInvertibleEdge d ∧ Nonempty (Edge.CompStruct d g' g) := by
  obtain ⟨hF, hM, -, -, -, -, L, h, c, ha, hc, hb, hL, hcF, hcol, e, he⟩ := hg
  obtain ⟨-, -, -, -, -, -, L', h', c', ha', hc', hb', hL', hcF', hcol', e', he'⟩ := hg'
  have := hπ.1
  -- the lifts in the underlying ∞-category
  have key : ∀ {L}, IsFramingTheory.IsPreimageLift n π Mf f L →
      ∃ ℓ : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying p : SSet.{u+1}),
        ℓ ≫ (underlying p).ι = L := fun {L} hL =>
    ⟨Subcomplex.lift L (range_le_fibre _ _ _ (by
      rw [← hπ.2.choose.1, ← Category.assoc, hL.1, Category.assoc, MfldOp.ofNerve_comp_proj,
        comp_const])), Subcomplex.lift_ι _ _⟩
  obtain ⟨ℓ, rfl⟩ := key hL
  obtain ⟨ℓ', rfl⟩ := key hL'
  obtain ⟨W, hW₀, hW₁, hWb, hW⟩ := hπ.2.choose_spec.1.exists_homotopy_lifts (L := ℓ) (L' := ℓ')
    (by
      rw [← cancel_mono (underlying (MfldOp.proj.{u} n)).ι]
      exact hL.1.trans hL'.1.symm)
    (by rw [← cancel_mono (underlying p).ι]; exact hL.2.trans hL'.2.symm)
  let F' : (underlying p : SSet.{u+1}) ⟶ (underlying q : SSet.{u+1}) :=
    Subcomplex.lift ((underlying p).ι ≫ F)
      (range_le_fibre _ _ _ (by rw [Category.assoc, hF.1, fibre_ι_comp]))
  have hF' : F' ≫ (underlying q).ι = (underlying p).ι ≫ F := Subcomplex.lift_ι _ _
  have hc₀ : ℓ ≫ F' = c := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, hF', hcF, Category.assoc]
  have hc₁ : ℓ' ≫ F' = c' := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, hF', hcF', Category.assoc]
  refine exists_compStruct_of_isInvertibleTransformation (W := W ≫ F') (fun k => ?_) ?_ hcol hcol'
    ha ha' hc hc' hb hb' (by rw [reassoc_of% hW₀, hc₀]) (by rw [reassoc_of% hW₁, hc₁]) e e' he he'
  · refine isInvertibleEdge_of_edge_eq ?_ ((hW k).map F')
    exact (SSet.yonedaEquiv_comp _ F').symm
  · rw [reassoc_of% hWb, hc₀, hb, comp_const]

end General

section NoStructure

variable {n : ℕ} {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q]

/-- With no structure the lift of the preimages is the diagram of preimages itself. -/
theorem isPreimageLift_id_iff {M : Mfld.{u} n} {f : C(M, ℝ)}
    (L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ MfldOp.{u} n) :
    IsFramingTheory.IsPreimageLift n (𝟙 _) (MfldOp.pt M) f L ↔
      L = nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n := by
  refine ⟨fun h => (Category.comp_id L).symm.trans h.1, ?_⟩
  rintro rfl
  refine ⟨Category.comp_id _, ?_⟩
  rw [ι₁_nerveCocone_assoc]
  exact const_comp _ _

/-- For `B = BTop(n)` this is ⊗-excision of functors on all finitary manifolds. -/
theorem isFramedExcisive_id_iff (F : MfldOp.{u} n ⟶ V) :
    IsFramedExcisive n (MfldOp.proj n) (𝟙 _) q (isFramingTheory_id n) F ↔ IsExcisive n q F := by
  refine and_congr_right fun _ => ⟨fun h M f hf h₁ h₂ h₀ => ?_, ?_⟩
  · simpa only [Category.assoc] using h M (MfldOp.pt M) rfl f hf h₁ h₂ h₀ _
      ((isPreimageLift_id_iff _).2 rfl)
  · rintro h M Mf hMf f hf h₁ h₂ h₀ L hL
    obtain rfl : Mf = MfldOp.pt M := hMf
    obtain rfl := (isPreimageLift_id_iff L).1 hL
    simpa only [Category.assoc] using h M f hf h₁ h₂ h₀

/-- For `B = BTop(n)` the homology theories are those of all finitary manifolds. -/
theorem framedHomologyTheory_id :
    FramedHomologyTheory n (MfldOp.proj n) (𝟙 _) q (isFramingTheory_id n) = HomologyTheory n q := by
  have : {F : (FunTensor (MfldOp.proj.{u} n) q : SSet.{u+1}) _⦋0⦌ |
      IsFramedExcisive n (MfldOp.proj n) (𝟙 _) q (isFramingTheory_id n)
        ((homVertexEquiv _ V).symm F.1)} =
      {F | IsExcisive n q ((homVertexEquiv _ V).symm F.1)} :=
    Set.ext fun _ => isFramedExcisive_id_iff _
  unfold FramedHomologyTheory HomologyTheory
  congr! 3

/-- Example: being non-empty, with values in truth values under disjunction, is excisive. -/
theorem isFramedExcisive_nonempty (n : ℕ) :
    IsFramedExcisive n (MfldOp.proj n) (𝟙 _) PropFam.proj.{u+1}
      (isFramingTheory_id n) (MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
        fun _ _ g h => h.map fun x => g.1 x) :=
  (isFramedExcisive_id_iff _).2 (isExcisive_ofInvariant_nonempty n)

/-- Example: so it is a homology theory. -/
theorem FramedHomologyTheory.nonempty_nonempty (n : ℕ) :
    ∃ F : (FramedHomologyTheory n (MfldOp.proj.{u} n) (𝟙 _) PropFam.proj
        (isFramingTheory_id _)).obj _⦋0⦌,
      FramedHomologyTheory.toHom _ (MfldOp.proj _) (𝟙 _) _ (isFramingTheory_id _) F =
        MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
          fun _ _ g h => h.map fun x => g.1 x :=
  (FramedHomologyTheory.exists_eq_iff (isFramingTheory_id _) _).2 (isFramedExcisive_nonempty n)

/-- Non-example: admitting no injective real function is symmetric monoidal on `1`-manifolds,
but it is not excisive, as the circle cut into two arcs shows, so it is no homology theory. -/
theorem not_exists_framedHomologyTheory_noInjection :
    IsSymMonFunctor (MfldOp.proj 1) PropFam.proj.{1}
        (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
          fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) ∧
      ¬ ∃ F : (FramedHomologyTheory 1 (MfldOp.proj.{0} 1) (𝟙 _) PropFam.proj
          (isFramingTheory_id _)).obj _⦋0⦌,
        FramedHomologyTheory.toHom _ (MfldOp.proj _) (𝟙 _) _ (isFramingTheory_id _) F =
          MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
            fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩ :=
  ⟨isSymMonFunctor_and_not_isExcisive_ofInvariant_noInjection.1, fun h =>
    not_isExcisive_ofInvariant_noInjection
      ((isFramedExcisive_id_iff _).1
        ((FramedHomologyTheory.exists_eq_iff (isFramingTheory_id _) _).1 h))⟩

/-- Non-example: the property that every manifold has is compatible with the cocones of all
collar-gluings, but it is not symmetric monoidal, the empty manifold not being the unit "false",
so it is not excisive. -/
theorem not_isFramedExcisive_true (n : ℕ) :
    ∃ hπ : IsFramingTheory n (MfldOp.proj.{u} n) (𝟙 _),
      ¬ IsFramedExcisive n (MfldOp.proj n) (𝟙 _) PropFam.proj.{u+1} hπ
        (MfldOp.ofInvariant (fun _ : Mfld.{u} n => True) fun _ _ _ _ => trivial) :=
  ⟨isFramingTheory_id n, fun h => AlgDisk.not_exists_toHom_eq_ι_comp_ofInvariant_true n
    (AlgDisk.exists_toHom_eq n PropFam.proj ⟨by rw [Category.assoc, h.1.1],
      fun e he => h.1.2 _ ((isSymMonFunctor_diskOp_ι n).2 e he)⟩)⟩

/-- Value: the circle cut into two arcs, for the symmetric monoidal property of admitting no
injective real function.  The circle has the property and no arc has it; the gluing morphism
exists and goes from "false", the relative tensor product of the arcs, to "true", the value on
the circle; the functor is not excisive and underlies no homology theory. -/
theorem exists_circle_gluing_values :
    ∃ (hπ : IsFramingTheory 1 (MfldOp.proj.{0} 1) (𝟙 _)) (M : Mfld.{0} 1) (f : C(M, ℝ)),
      IsCollarGluing 1 f ∧
      IsFinitaryManifold 1 (f ⁻¹' Set.Ico (-1 : ℝ) 1) ∧
      IsFinitaryManifold 1 (f ⁻¹' Set.Ioc (-1 : ℝ) 1) ∧
      IsFinitaryManifold 1 ((f ⁻¹' {(0 : ℝ)}) × ℝ) ∧
      ∃ (P : Mfld.{0} 1 → Prop) (hP : ∀ ⦃A B : Mfld.{0} 1⦄, (A ⟶ B) → P A → P B),
        IsSymMonFunctor (MfldOp.proj 1) PropFam.proj.{1} (MfldOp.ofInvariant P hP) ∧
        P M ∧ (∀ X, ¬ P ((IsExcisive.preimageFunctor 1 f).obj X)) ∧
        ¬ IsFramedExcisive 1 (MfldOp.proj 1) (𝟙 _) PropFam.proj hπ (MfldOp.ofInvariant P hP) ∧
        (¬ ∃ F : (FramedHomologyTheory 1 (MfldOp.proj.{0} 1) (𝟙 _) PropFam.proj hπ).obj _⦋0⦌,
          FramedHomologyTheory.toHom _ (MfldOp.proj _) (𝟙 _) _ hπ F = MfldOp.ofInvariant P hP) ∧
        (∃ (a b : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌) (g : Edge a b),
          IsGluingMorphism 1 (MfldOp.proj 1) (𝟙 _) PropFam.proj hπ (MfldOp.ofInvariant P hP)
            (MfldOp.pt M) f g) ∧
        ∀ (a b : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌) (g : Edge a b),
          IsGluingMorphism 1 (MfldOp.proj 1) (𝟙 _) PropFam.proj hπ (MfldOp.ofInvariant P hP)
            (MfldOp.pt M) f g → ¬ PropFam.val a ∧ PropFam.val b := by
  let S : Mfld.{0} 1 := ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩
  let f : C(S, ℝ) := circleHeight
  let P : Mfld.{0} 1 → Prop := fun M => ¬ ∃ g : C(M, ℝ), Function.Injective g
  have hP : ∀ ⦃A B : Mfld.{0} 1⦄, (A ⟶ B) → P A → P B :=
    fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩
  obtain ⟨h₁, h₂, h₀⟩ := isFinitaryManifold_circleHeight_preimage
  have hX : ∀ X, ¬ P ((IsExcisive.preimageFunctor 1 f).obj X) := by
    intro X hX
    obtain ⟨t, ht, htU⟩ : ∃ t ∈ Set.Icc (-1 : ℝ) 1, t ∉ X.down.1 := by
      by_contra hall
      exact IsExcisive.DiscLikeIndex.ne_Icc 1 f X (Set.Subset.antisymm X.down.2.1.subset_Icc
        fun t ht => by_contra fun htU => hall ⟨t, ht, htU⟩)
    obtain ⟨x, hx⟩ := exists_circleHeight_eq ht
    obtain ⟨g, hg⟩ := exists_isEmbedding_compl_singleton x
    have hmem : ∀ y : f ⁻¹' X.down.1,
        (y : AddCircle (1 : ℝ)) ∈ ({x}ᶜ : Set (AddCircle (1 : ℝ))) :=
      fun y hy => htU (by rw [← hx, ← Set.mem_singleton_iff.1 hy]; exact y.2)
    refine hX ⟨⟨fun y => g ⟨y.1, hmem y⟩, g.continuous.comp (by fun_prop)⟩, fun y z hyz => ?_⟩
    exact Subtype.ext (congrArg (fun q : ({x}ᶜ : Set (AddCircle (1 : ℝ))) => q.1)
      (hg.injective hyz))
  have hM : P S := not_exists_injective_addCircle
  have hs : IsSymMonFunctor (MfldOp.proj 1) PropFam.proj.{1} (MfldOp.ofInvariant P hP) :=
    isSymMonFunctor_ofInvariant_noInjection 1
  have hne : ¬ IsFramedExcisive 1 (MfldOp.proj 1) (𝟙 _) PropFam.proj
      (isFramingTheory_id 1) (MfldOp.ofInvariant P hP) := fun h =>
    not_isExcisive_ofInvariant_noInjection ((isFramedExcisive_id_iff _).1 h)
  have hcol : HasColimitsOfShape (nerve (IsExcisive.DiscLikeIndex 1 f))
      (underlying PropFam.proj.{1} : SSet.{1}) := fun D => by
    obtain ⟨h, h', hc⟩ := (PropFam.exists_isColimitCocone_iff D
      ((PropFam.lift (X := (Δ[0] : SSet.{1}))
        (fun _ => ∃ k : (nerve (IsExcisive.DiscLikeIndex 1 f)) _⦋0⦌, PropFam.val (D.app _ k))
        fun _ hk => hk).app _ (stdSimplex.obj₀Equiv.symm 0))).2 (PropFam.val_lift_app _ _ _)
    exact ⟨h, _, h', hc⟩
  refine ⟨isFramingTheory_id 1, S, f, isCollarGluing_circleHeight.1, h₁, h₂, h₀, P, hP, hs, hM,
    hX, hne,
    fun h => hne ((FramedHomologyTheory.exists_eq_iff (isFramingTheory_id _) _).1 h), ?_, ?_⟩
  · obtain ⟨a, b, g, hg, -⟩ := exists_isGluingMorphism (isFramingTheory_id 1) hs
      (Mf := MfldOp.pt S) rfl (f := f) isCollarGluing_circleHeight.1 h₁ h₂ h₀ hcol
    exact ⟨a, b, g, hg⟩
  · rintro a b g ⟨-, -, -, -, -, -, L, h, c, ha, hc, hb, hL, hcF, hh, -⟩
    obtain rfl := (isPreimageLift_id_iff L).1 hL
    rw [Category.assoc] at hcF
    obtain ⟨X, -⟩ := IsExcisive.DiscLikeIndex.exists_eq_empty 1 f
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := ((PropFam.isColimitCocone_iff h a).1 hh).2 hv
      rw [← hc] at hk
      exact hX _ ((val_ι₀_app_of_comp_eq P hP _ c hcF k).1 hk)
    · have := (val_ι₁_app_of_comp_eq P hP _ c hcF (nerveEquiv.symm X)).2 hM
      exact (congrArg PropFam.val ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm X))
        hb).trans (InfinityCat.const_app_vertex _ _))).mp this

/-- Example with values in sets under disjoint union, which are no poset: connected components
are excisive in every dimension, so they are a homology theory. -/
theorem FramedHomologyTheory.exists_eq_components (n : ℕ) :
    ∃ F : (FramedHomologyTheory n (MfldOp.proj.{0} n) (𝟙 _) TypeFam.proj
        (isFramingTheory_id _)).obj _⦋0⦌,
      FramedHomologyTheory.toHom _ (MfldOp.proj _) (𝟙 _) _ (isFramingTheory_id _) F =
        MfldOp.components n :=
  (FramedHomologyTheory.exists_eq_iff (isFramingTheory_id _) _).2
    ((isFramedExcisive_id_iff _).2 (isExcisive_components n))

/-- Example with values in sets under the cartesian product, where the relative tensor product
of two modules is no pushout: for a commutative monoid `A` the finitely supported `A`-valued
functions on components are a homology theory. -/
theorem FramedHomologyTheory.exists_eq_components_free (n : ℕ) (A : Type) [AddCommMonoid A] :
    ∃ F : (FramedHomologyTheory n (MfldOp.proj.{0} n) (𝟙 _) TypeProd.proj
        (isFramingTheory_id _)).obj _⦋0⦌,
      FramedHomologyTheory.toHom _ (MfldOp.proj _) (𝟙 _) _ (isFramingTheory_id _) F =
        MfldOp.components n ≫ nerveMap (TypeProd.free A) :=
  (FramedHomologyTheory.exists_eq_iff (isFramingTheory_id _) _).2
    ((isFramedExcisive_id_iff _).2 (isExcisive_components_free n A))

/-- Example: the unit theory, for the trivial monoid: a homology theory in sets under the
cartesian product whose value at every manifold has exactly one element, that is the unit. -/
theorem FramedHomologyTheory.exists_eq_unit (n : ℕ) :
    (∃ F : (FramedHomologyTheory n (MfldOp.proj.{0} n) (𝟙 _) TypeProd.proj
        (isFramingTheory_id _)).obj _⦋0⦌,
      FramedHomologyTheory.toHom _ (MfldOp.proj _) (𝟙 _) _ (isFramingTheory_id _) F =
        MfldOp.components n ≫ nerveMap (TypeProd.free PUnit)) ∧
      ∀ M : Mfld.{0} n, Nonempty ((ConnectedComponents M →₀ PUnit) ≃ PUnit) :=
  ⟨exists_eq_components_free n PUnit, fun _ =>
    ⟨⟨fun _ => PUnit.unit, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩⟩⟩

/-- Value, in sets under disjoint union: two points cut between them.  There is a gluing
morphism from the relative tensor product of the two components to the two components of the
union; it is a bijection, and a constant map with the same ends is no gluing morphism: the
gluing morphism is the map that commutes with the inclusions, not any map. -/
theorem exists_isGluingMorphism_and_not_isGluingMorphism :
    ∃ (hπ : IsFramingTheory 0 (MfldOp.proj.{0} 0) (𝟙 _)) (F : MfldOp.{0} 0 ⟶ nerve TypeFam)
      (M : Mfld.{0} 0) (f : C(M, ℝ)) (a b : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌)
      (g g' : Edge a b),
      IsGluingMorphism 0 (MfldOp.proj 0) (𝟙 _) TypeFam.proj hπ F (MfldOp.pt M) f g ∧
        IsInvertibleEdge g ∧
        ¬ IsGluingMorphism 0 (MfldOp.proj 0) (𝟙 _) TypeFam.proj hπ F (MfldOp.pt M) f g' := by
  have hfin : ∀ U : Set twoPoints, IsFinitaryManifold 0 U := fun U =>
    isFinitaryManifold_zero_iff.2 ⟨inferInstanceAs (Finite {x : Bool // x ∈ U}),
      inferInstanceAs (DiscreteTopology {x : Bool // x ∈ U})⟩
  have hfin₀ : IsFinitaryManifold 0 ((twoPointsCut ⁻¹' {(0 : ℝ)}) × ℝ) := by
    have : IsEmpty (twoPointsCut ⁻¹' {(0 : ℝ)}) := ⟨fun x => by
      have h : twoPointsCut x.1 = 0 := x.2
      rcases twoPointsCut_eq x.1 with h' | h' <;> rw [h'] at h <;> norm_num at h⟩
    exact isFinitaryManifold_of_isEmpty 0 _
  have hF := isExcisive_components 0
  have hF' := (isFramedExcisive_id_iff (q := TypeFam.proj) _).2 hF
  obtain ⟨c, b, hcF, hcol⟩ := hF.2 twoPoints twoPointsCut isCollarGluing_twoPointsCut
    (hfin _) (hfin _) hfin₀
  obtain ⟨hb, -⟩ := id hcol
  obtain ⟨ha, ⟨e⟩⟩ := hcol.exists_edge_coconeVertexOf rfl hb
  let L : nerve (IsExcisive.DiscLikeIndex 0 twoPointsCut) ⊗ Δ[1] ⟶ MfldOp.{0} 0 :=
    nerveCocone (IsExcisive.preimageCocone 0 twoPointsCut) ≫ MfldOp.ofNerve 0
  have hL : IsFramingTheory.IsPreimageLift 0 (𝟙 _) (MfldOp.pt twoPoints) twoPointsCut L :=
    (isPreimageLift_id_iff L).2 rfl
  have hcL : c ≫ (underlying TypeFam.proj).ι = L ≫ MfldOp.components 0 :=
    hcF.trans (Category.assoc _ _ _).symm
  have ea : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertex c b ha) = b :=
    yonedaEquiv_const _
  have eb : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertexOf c b rfl hb) = b :=
    yonedaEquiv_const _
  let g : Edge b b := Edge.mk ((altSlice.forget (ι₀ ≫ c)).app _ e.edge)
    ((e.map (altSlice.forget (ι₀ ≫ c))).src_eq.trans ea)
    ((e.map (altSlice.forget (ι₀ ≫ c))).tgt_eq.trans eb)
  have hg : IsGluingMorphism 0 (MfldOp.proj 0) (𝟙 _) TypeFam.proj (isFramingTheory_id 0)
      (MfldOp.components 0) (MfldOp.pt twoPoints) twoPointsCut g :=
    ⟨hF.1, rfl, isCollarGluing_twoPointsCut, hfin _, hfin _, hfin₀, L, c, c, ha, rfl, hb, hL,
      hcL, hcol, e, rfl⟩
  -- a constant map of the two components
  let A := ConnectedComponents twoPoints
  let A₀ : (nerve Type) _⦋0⦌ := nerveEquiv.symm A
  have hbA : b = TypeFam.underlyingIso.hom.app _ A₀ := by
    refine Subtype.ext ((hL.val_eq hb hcL).trans ((MfldOp.components_app_pt 0 twoPoints).trans ?_))
    exact ComposableArrows.ext₀ rfl
  let x : A := ConnectedComponents.mk (show twoPoints from true)
  let k : Edge A₀ A₀ := nerve.edgeMk (↾fun _ : A => x)
  let g' : Edge b b := (k.map TypeFam.underlyingIso.hom).ofEq hbA.symm hbA.symm
  refine ⟨isFramingTheory_id 0, MfldOp.components 0, twoPoints, twoPointsCut, b, b, g, g', hg,
    hF'.isInvertibleEdge _ hg, fun hg' => ?_⟩
  have hi : IsInvertibleEdge k := by
    have h1 := (hF'.isInvertibleEdge _ hg').map TypeFam.underlyingIso.inv
    refine isInvertibleEdge_of_edge_eq ?_ h1
    exact congrArg (fun φ => φ.app _ k.edge) TypeFam.underlyingIso.hom_inv_id
  have hiso := (isInvertibleEdge_iff_isIso_homEquiv k).1 hi
  rw [nerve.homEquiv_edgeMk] at hiso
  have hinj := ((isIso_iff_bijective (↾fun _ : A => x)).1 hiso).1
  let y : A := ConnectedComponents.mk (show twoPoints from false)
  have hxy : x = y := hinj (a₁ := x) (a₂ := y) rfl
  have : DiscreteTopology twoPoints := inferInstanceAs (DiscreteTopology Bool)
  have hxy' := ConnectedComponents.coe_eq_coe'.1 hxy
  rw [connectedComponent_eq_singleton] at hxy'
  exact Bool.noConfusion (show true = false from hxy')

/-- The framed manifolds of a lift lie over the preimages: at the disc-like set `X` the lift has
the manifold `f ⁻¹' X`. -/
theorem IsFramingTheory.IsPreimageLift.π_app_eq {D : SSet.{u+1}} {π : D ⟶ MfldOp.{u} n}
    {M : Mfld.{u} n} {Mf : D _⦋0⦌} {f : C(M, ℝ)}
    {L : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ D}
    (hL : IsFramingTheory.IsPreimageLift n π Mf f L) (X : IsExcisive.DiscLikeIndex n f) :
    π.app _ ((ι₀ ≫ L).app (op ⦋0⦌) (nerveEquiv.symm X)) =
      MfldOp.pt ((IsExcisive.preimageFunctor n f).obj X) := by
  have h := congrArg (fun φ => (ι₀ ≫ φ).app (op ⦋0⦌) (nerveEquiv.symm X)) hL.1
  simp only [ι₀_nerveCocone_assoc] at h
  exact h.trans (congrArg ((MfldOp.ofNerve n).app _) (ComposableArrows.ext₀ rfl))

/-- A lift has a framed manifold over the preimage of every disc-like set with finitary preimage,
unions of several intervals and the empty set included. -/
theorem IsFramingTheory.IsPreimageLift.exists_app_eq :
    ∀ {D : SSet.{u+1}} {π : D ⟶ MfldOp.{u} n} {M : Mfld.{u} n} {Mf : D _⦋0⦌} {f : C(M, ℝ)}
      {L}, IsFramingTheory.IsPreimageLift n π Mf f L →
      ∀ (U : Set ℝ), IsExcisive.IsDiscLike U → ∀ hU : IsFinitaryManifold n (f ⁻¹' U),
        ∃ k, π.app (op ⦋0⦌) ((ι₀ ≫ L).app (op ⦋0⦌) k) =
          MfldOp.pt ⟨TopCat.of (f ⁻¹' U), hU⟩ :=
  fun hL U hd hU => ⟨nerveEquiv.symm ⟨⟨U, hd, hU⟩⟩, hL.π_app_eq ⟨⟨U, hd, hU⟩⟩⟩

/-- The relative tensor product is taken over all finite disjoint unions of ends and open
intervals, not over single intervals only: for a collar-gluing with finitary pieces and collar
the two ends `[-1, 0) ∪ (0, 1]` are a disc-like set of the index, and `[-1, 1]` is none. -/
theorem exists_index_Ico_union_Ioc {M : Mfld.{u} n} {f : C(M, ℝ)} (hf : IsCollarGluing n f)
    (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    (∃ X : IsExcisive.DiscLikeIndex n f, X.down.1 = Set.Ico (-1 : ℝ) 0 ∪ Set.Ioc 0 1) ∧
      ∀ X : IsExcisive.DiscLikeIndex n f, X.down.1 ≠ Set.Icc (-1 : ℝ) 1 :=
  haveI : T2Space M := M.2.t2Space
  ⟨⟨⟨⟨_, IsExcisive.isDiscLike_Ico_union_Ioc,
      hf.isFinitaryManifold_preimage_of_isDiscLike h₁ h₂ h₀ IsExcisive.isDiscLike_Ico_union_Ioc⟩⟩,
    rfl⟩, IsExcisive.DiscLikeIndex.ne_Icc n f⟩

/-- Example with values in sets under the cartesian product, for every commutative monoid `A`:
the `A`-valued functions on components satisfy ⊗-excision. -/
theorem isFramedExcisive_components_free (m : ℕ) (A : Type) [AddCommMonoid A] :
    IsFramedExcisive m (MfldOp.proj.{0} m) (𝟙 _) TypeProd.proj (isFramingTheory_id m)
      (MfldOp.components m ≫ nerveMap (TypeProd.free A)) :=
  (isFramedExcisive_id_iff _).2 (isExcisive_components_free m A)

/-- Example with values in sets under disjoint union: connected components satisfy
⊗-excision. -/
theorem isFramedExcisive_components (m : ℕ) :
    IsFramedExcisive m (MfldOp.proj.{0} m) (𝟙 _) TypeFam.proj (isFramingTheory_id m)
      (MfldOp.components m) :=
  (isFramedExcisive_id_iff _).2 (isExcisive_components m)

/-- **The relative tensor product over an empty collar is the tensor product.**  In sets under
the cartesian product, for the functions to `ℤ/2` on components and two points cut between
them: a gluing morphism exists, it is a bijection, and its source, the relative tensor product,
has the four pairs of values, where each point alone has two.  The colimit over single
intervals would have three. -/
theorem exists_twoPoints_gluing_prod :
    let F := MfldOp.components 0 ≫ nerveMap (TypeProd.free (ZMod 2))
    ∃ (hπ : IsFramingTheory 0 (MfldOp.proj.{0} 0) (𝟙 _)),
      (∃ (a b : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) (g : Edge a b),
        IsGluingMorphism 0 (MfldOp.proj 0) (𝟙 _) TypeProd.proj hπ F (MfldOp.pt twoPoints)
          twoPointsCut g ∧ IsInvertibleEdge g) ∧
      ∀ (a b : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) (g : Edge a b),
        IsGluingMorphism 0 (MfldOp.proj 0) (𝟙 _) TypeProd.proj hπ F (MfldOp.pt twoPoints)
            twoPointsCut g →
          Nat.card (nerveEquiv (TypeProd.underlyingIso.inv.app (op ⦋0⦌) a)) = 4 := by
  intro F
  have hF := isExcisive_components_free 0 (ZMod 2)
  have hF' := isFramedExcisive_components_free 0 (ZMod 2)
  have hfin : ∀ U : Set twoPoints, IsFinitaryManifold 0 U := fun U =>
    isFinitaryManifold_zero_iff.2 ⟨inferInstanceAs (Finite {x : Bool // x ∈ U}),
      inferInstanceAs (DiscreteTopology {x : Bool // x ∈ U})⟩
  have hfin₀ : IsFinitaryManifold 0 ((twoPointsCut ⁻¹' {(0 : ℝ)}) × ℝ) := by
    have : IsEmpty (twoPointsCut ⁻¹' {(0 : ℝ)}) := ⟨fun x => by
      have h : twoPointsCut x.1 = 0 := x.2
      rcases twoPointsCut_eq x.1 with h' | h' <;> rw [h'] at h <;> norm_num at h⟩
    exact isFinitaryManifold_of_isEmpty 0 _
  refine ⟨isFramingTheory_id 0, ?_, fun a b g hg => ?_⟩
  · obtain ⟨c, b, hcF, hcol⟩ := hF.2 twoPoints twoPointsCut isCollarGluing_twoPointsCut
      (hfin _) (hfin _) hfin₀
    obtain ⟨hb, -⟩ := id hcol
    obtain ⟨ha, ⟨e⟩⟩ := hcol.exists_edge_coconeVertexOf rfl hb
    have ea : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertex c b ha) = b :=
      yonedaEquiv_const _
    have eb : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertexOf c b rfl hb) = b :=
      yonedaEquiv_const _
    let g : Edge b b := Edge.mk ((altSlice.forget (ι₀ ≫ c)).app _ e.edge)
      ((e.map (altSlice.forget (ι₀ ≫ c))).src_eq.trans ea)
      ((e.map (altSlice.forget (ι₀ ≫ c))).tgt_eq.trans eb)
    have hg : IsGluingMorphism 0 (MfldOp.proj 0) (𝟙 _) TypeProd.proj (isFramingTheory_id 0) F
        (MfldOp.pt twoPoints) twoPointsCut g :=
      ⟨hF.1, rfl, isCollarGluing_twoPointsCut, hfin _, hfin _, hfin₀, _, c, c, ha, rfl, hb,
        (isPreimageLift_id_iff _).2 rfl, hcF.trans (Category.assoc _ _ _).symm, hcol, e, rfl⟩
    exact ⟨b, b, g, hg, hF'.isInvertibleEdge _ hg⟩
  · have hb : b = TypeProd.underlyingIso.hom.app (op ⦋0⦌)
        (nerveEquiv.symm (ConnectedComponents twoPoints →₀ ZMod 2)) :=
      Subtype.ext ((hg.tgt_eq_app (isFramingTheory_id 0)).trans
        ((components_comp_nerveMap_free_app_pt 0 (ZMod 2) twoPoints).trans
          (ComposableArrows.ext₀ rfl)))
    have h1 := (hF'.isInvertibleEdge _ hg).map TypeProd.underlyingIso.inv
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 h1
    have e := (asIso (nerve.homEquiv (g.map TypeProd.underlyingIso.inv))).toEquiv
    refine (Nat.card_congr e).trans ?_
    let x : (nerve Type) _⦋0⦌ := nerveEquiv.symm (ConnectedComponents twoPoints →₀ ZMod 2)
    have hid : TypeProd.underlyingIso.inv.app _ (TypeProd.underlyingIso.hom.app _ x) = x :=
      congrArg (fun φ => φ.app _ x) TypeProd.underlyingIso.hom_inv_id
    rw [hb, hid]
    change Nat.card (ConnectedComponents twoPoints →₀ ZMod 2) = 4
    let eB : Bool ≃ ConnectedComponents twoPoints := Equiv.ofBijective ConnectedComponents.mk
      ⟨fun _ _ h => twoPoints_mk_injective h, ConnectedComponents.surjective_coe⟩
    rw [Nat.card_congr (Finsupp.equivFunOnFinite.symm.trans
      (Finsupp.domCongr (M := ZMod 2) eB).toEquiv).symm, Nat.card_fun, Nat.card_zmod]
    simp

/-- Value on a circle cut into two arcs, whose collar is two intervals, in sets under disjoint
union: the relative tensor product of the two arcs over the collar is a single point, the one
component of the circle, although the collar has two components; the gluing morphism exists
and is a bijection. -/
theorem exists_circle_gluing_components :
    ∃ (hπ : IsFramingTheory 1 (MfldOp.proj.{0} 1) (𝟙 _)) (M : Mfld.{0} 1) (f : C(M, ℝ)),
      Nat.card (ConnectedComponents ((f ⁻¹' {(0 : ℝ)}) × ℝ)) = 2 ∧
      (∃ (a b : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌) (g : Edge a b),
        IsGluingMorphism 1 (MfldOp.proj 1) (𝟙 _) TypeFam.proj hπ (MfldOp.components 1)
          (MfldOp.pt M) f g ∧ IsInvertibleEdge g) ∧
      ∀ (a b : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌) (g : Edge a b),
        IsGluingMorphism 1 (MfldOp.proj 1) (𝟙 _) TypeFam.proj hπ (MfldOp.components 1)
            (MfldOp.pt M) f g →
          Nat.card (nerveEquiv (TypeFam.underlyingIso.inv.app (op ⦋0⦌) a)) = 1 := by
  let S : Mfld.{0} 1 := ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩
  let f : C(S, ℝ) := circleHeight
  obtain ⟨h₁, h₂, h₀⟩ := isFinitaryManifold_circleHeight_preimage
  obtain ⟨hS, -, -, h2⟩ := card_connectedComponents_circle
  have hF := isExcisive_components 1
  have hF' := isFramedExcisive_components 1
  refine ⟨isFramingTheory_id 1, S, f, h2, ?_, fun a b g hg => ?_⟩
  · obtain ⟨c, b, hcF, hcol⟩ := hF.2 S f isCollarGluing_circleHeight.1 h₁ h₂ h₀
    obtain ⟨hb, -⟩ := id hcol
    obtain ⟨ha, ⟨e⟩⟩ := hcol.exists_edge_coconeVertexOf rfl hb
    have ea : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertex c b ha) = b :=
      yonedaEquiv_const _
    have eb : (altSlice.forget (ι₀ ≫ c)).app _ (altSlice.coconeVertexOf c b rfl hb) = b :=
      yonedaEquiv_const _
    let g : Edge b b := Edge.mk ((altSlice.forget (ι₀ ≫ c)).app _ e.edge)
      ((e.map (altSlice.forget (ι₀ ≫ c))).src_eq.trans ea)
      ((e.map (altSlice.forget (ι₀ ≫ c))).tgt_eq.trans eb)
    have hg : IsGluingMorphism 1 (MfldOp.proj 1) (𝟙 _) TypeFam.proj (isFramingTheory_id 1)
        (MfldOp.components 1) (MfldOp.pt S) f g :=
      ⟨hF.1, rfl, isCollarGluing_circleHeight.1, h₁, h₂, h₀, _, c, c, ha, rfl, hb,
        (isPreimageLift_id_iff _).2 rfl, hcF.trans (Category.assoc _ _ _).symm, hcol, e, rfl⟩
    exact ⟨b, b, g, hg, hF'.isInvertibleEdge _ hg⟩
  · have hb : b = TypeFam.underlyingIso.hom.app (op ⦋0⦌)
        (nerveEquiv.symm (ConnectedComponents S)) :=
      Subtype.ext ((hg.tgt_eq_app (isFramingTheory_id 1)).trans
        ((MfldOp.components_app_pt 1 S).trans (ComposableArrows.ext₀ rfl)))
    have h1 := (hF'.isInvertibleEdge _ hg).map TypeFam.underlyingIso.inv
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 h1
    refine (Nat.card_congr
      (asIso (nerve.homEquiv (g.map TypeFam.underlyingIso.inv))).toEquiv).trans ?_
    let x : (nerve Type) _⦋0⦌ := nerveEquiv.symm (ConnectedComponents S)
    have hid : TypeFam.underlyingIso.inv.app _ (TypeFam.underlyingIso.hom.app _ x) = x :=
      congrArg (fun φ => φ.app _ x) TypeFam.underlyingIso.hom_inv_id
    rw [hb, hid]
    exact hS

end NoStructure

/-- Non-example: a single manifold, Euclidean space, without its open subsets: it maps to
manifolds as a symmetric monoidal functor does, but its framing does not restrict to the empty
open subset, so it presents no framed manifolds. -/
theorem not_isFramingFunctor_euclidean (n : ℕ) :
    ¬ IsFramingFunctor n (SSet.const (NFin.pt.{u+1} 1) : (Δ[0] : SSet.{u+1}) ⟶ NFin.{u+1})
      (SSet.const (MfldOp.pt (Mfld.euclidean.{u} n)) : (Δ[0] : SSet.{u+1}) ⟶ MfldOp.{u} n) := by
  intro h
  let f : C(Mfld.euclidean.{u} n, ℝ) := ContinuousMap.const _ 0
  obtain ⟨L, hL, -⟩ := IsFramingFunctor.exists_isPreimageLift h
    (stdSimplex.obj₀Equiv.symm 0) (InfinityCat.const_app_vertex _ _) f
  obtain ⟨X, hX⟩ := IsExcisive.DiscLikeIndex.exists_eq_empty n f
  rw [comp_const] at hL
  have h1 := congrArg (fun φ => (ι₀ ≫ φ).app (op ⦋0⦌) (nerveEquiv.symm X)) hL
  simp only [ι₀_nerveCocone_assoc] at h1
  have h2 := congrArg MfldOp.family h1
  have h3 : MfldOp.Fam.singleObj (Mfld.euclidean.{u} n) =
      MfldOp.Fam.singleObj ((IsExcisive.preimageFunctor n f).obj X) := h2
  have h4 : Mfld.euclidean.{u} n = (IsExcisive.preimageFunctor n f).obj X :=
    congrFun (eq_of_heq (Sigma.mk.inj h3).2) 0
  have h5 : IsEmpty ((IsExcisive.preimageFunctor n f).obj X) :=
    ⟨fun x => by
      have hx : f x.1 ∈ X.down.1 := x.2
      simp [hX] at hx⟩
  rw [← h4] at h5
  exact h5.false (ULift.up 0)

section Coloured

/-- The truth value of an object of the ∞-category of truth values. -/
theorem val_iff_of_eq {P : Prop} {x : (underlying PropFam.proj.{u+1} : SSet.{u+1}) _⦋0⦌}
    (h : x.1 = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P)) : PropFam.val x ↔ P := by
  rw [PropFam.val, h, Equiv.apply_symm_apply]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

variable {n : ℕ} {S : Type u}

/-- **Excision with a tangential structure.** -/
theorem isFramedExcisive_hasColour (s : S) :
    IsFramedExcisive n (ColouredMfld.proj n S) (ColouredMfld.toMfldOp n S) PropFam.proj
      ColouredMfld.isFramingTheory (ColouredMfld.hasColour s) := by
  refine ⟨ColouredMfld.isSymMonFunctor_hasColour s, fun M Mf hM f hf h₁ h₂ _ L hL => ?_⟩
  obtain ⟨h, x, hh, hx, hxF⟩ := hL.exists_underlying ColouredMfld.isFramingTheory
    (ColouredMfld.isSymMonFunctor_hasColour s) hM
  obtain ⟨c, rfl⟩ := ColouredMfld.toMfldOp_app_eq_pt_iff.1 hM
  refine ⟨h, x, hh, (PropFam.isColimitCocone_iff h x).2 ⟨hx, fun hv => ?_⟩⟩
  obtain ⟨y, hy⟩ := (val_iff_of_eq (hxF.trans (OperadicNerve.ofInvariant_app_pt _ _ _))).1 hv
  have key (X : IsExcisive.DiscLikeIndex n f) (hX : f y ∈ X.down.1) :
      ∃ k : (nerve (IsExcisive.DiscLikeIndex n f)) _⦋0⦌, PropFam.val ((ι₀ ≫ h).app _ k) := by
    let k : (nerve (IsExcisive.DiscLikeIndex n f)) _⦋0⦌ := nerveEquiv.symm X
    have h' : ((ι₀ ≫ h).app _ k).1 =
        (ColouredMfld.hasColour s).app _ ((ι₀ ≫ L).app (op ⦋0⦌) k) :=
      congrArg (fun φ => (ι₀ ≫ φ).app _ k) hh
    rw [ColouredMfld.app_of_isPreimageLift hL X] at h'
    exact ⟨k, (val_iff_of_eq (h'.trans (OperadicNerve.ofInvariant_app_pt _ _ _))).2 ⟨⟨y, hX⟩, hy⟩⟩
  rcases lt_or_ge (f y) 1 with hlt | hge
  · exact key ⟨⟨_, IsExcisive.isDiscLike_Ico, h₁⟩⟩ ⟨(hf.2.1 y).1, hlt⟩
  · exact key ⟨⟨_, IsExcisive.isDiscLike_Ioc, h₂⟩⟩
      ⟨lt_of_lt_of_le (by norm_num) hge, (hf.2.1 y).2⟩

/-- **Example of a tangential structure**, `BTop(n) × S` for a set `S`.  A framing of a manifold is
a locally constant colouring by `S`, and for every colour `s` the property that some point has it
satisfies ⊗-excision. -/
theorem exists_isFramingTheory_coloured (n : ℕ) (S : Type u) :
    ∃ (D : SSet.{u+1}) (p : D ⟶ NFin.{u+1}) (π : D ⟶ MfldOp.{u} n) (hπ : IsFramingTheory n p π)
      (colour : ∀ M : Mfld.{u} n,
        {Mf : D _⦋0⦌ // π.app _ Mf = MfldOp.pt M} ≃ LocallyConstant M S),
      ∀ s : S, ∃ F : D ⟶ nerve PropFam.{u+1}, IsFramedExcisive n p π PropFam.proj hπ F ∧
        ∀ M Mf, F.app _ Mf.1 =
          nerveEquiv.symm (PropFam.of fun _ : Fin 1 => ∃ x, colour M Mf x = s) := by
  have hpt (M : Mfld.{u} n) : Function.Bijective fun c : LocallyConstant M S =>
      (⟨OperadicNerve.pt _ _ ⟨⟨M.1, M.2⟩, c⟩, ColouredMfld.toMfldOp_app_eq_pt_iff.2 ⟨c, rfl⟩⟩ :
        {Mf : (ColouredMfld.Op n S) _⦋0⦌ //
          (ColouredMfld.toMfldOp n S).app _ Mf = MfldOp.pt M}) := by
    refine ⟨fun c c' h => ?_, fun Mf => ?_⟩
    · have h' := OperadicNerve.vertex_injective (congrArg Subtype.val h)
      have h'' : (⟨⟨M.1, M.2⟩, c⟩ : ColouredMfld n S) = ⟨⟨M.1, M.2⟩, c'⟩ :=
        congrFun (eq_of_heq (Sigma.mk.inj h').2) 0
      exact eq_of_heq (ColouredMfld.mk.inj h'').2
    · obtain ⟨c, hc⟩ := ColouredMfld.toMfldOp_app_eq_pt_iff.1 Mf.2
      exact ⟨c, Subtype.ext hc.symm⟩
  refine ⟨_, ColouredMfld.proj n S, ColouredMfld.toMfldOp n S, ColouredMfld.isFramingTheory,
    fun M => (Equiv.ofBijective _ (hpt M)).symm, fun s =>
      ⟨ColouredMfld.hasColour s, isFramedExcisive_hasColour s, fun M Mf => ?_⟩⟩
  obtain ⟨c, rfl⟩ := (Equiv.ofBijective _ (hpt M)).surjective Mf
  rw [Equiv.symm_apply_apply]
  exact OperadicNerve.ofInvariant_app_pt _ _ _

/-- **The framing enters.**  Two points, cut between them, have a colouring by two colours for which
the gluing morphism of one functor is an equivalence with value "true", and one for which it is an
equivalence with value "false". -/
theorem exists_isGluingMorphism_coloured :
    ∃ (D : SSet.{1}) (p : D ⟶ NFin.{1}) (π : D ⟶ MfldOp.{0} 0) (hπ : IsFramingTheory 0 p π)
      (F : D ⟶ nerve PropFam.{1}) (Mf Mf' : D _⦋0⦌)
      (a b a' b' : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌) (g : Edge a b) (g' : Edge a' b'),
      IsGluingMorphism 0 p π PropFam.proj hπ F Mf twoPointsCut g ∧ IsInvertibleEdge g ∧
        PropFam.val b ∧
      IsGluingMorphism 0 p π PropFam.proj hπ F Mf' twoPointsCut g' ∧ IsInvertibleEdge g' ∧
        ¬ PropFam.val b' := by
  have hfin : ∀ U : Set twoPoints, IsFinitaryManifold 0 U := fun U =>
    isFinitaryManifold_zero_iff.2 ⟨inferInstanceAs (Finite {x : Bool // x ∈ U}),
      inferInstanceAs (DiscreteTopology {x : Bool // x ∈ U})⟩
  have hfin₀ : IsFinitaryManifold 0 ((twoPointsCut ⁻¹' {(0 : ℝ)}) × ℝ) := by
    have : IsEmpty (twoPointsCut ⁻¹' {(0 : ℝ)}) := ⟨fun x => by
      have h : twoPointsCut x.1 = 0 := x.2
      rcases twoPointsCut_eq x.1 with h' | h' <;> rw [h'] at h <;> norm_num at h⟩
    exact isFinitaryManifold_of_isEmpty 0 _
  obtain ⟨D, p, π, hπ, colour, H⟩ := exists_isFramingTheory_coloured.{0} 0 Bool
  obtain ⟨F, hF, hval⟩ := H true
  have key (c : LocallyConstant twoPoints Bool) := hF.exists_isGluingMorphism hπ
    ((colour twoPoints).symm c).2 isCollarGluing_twoPointsCut (hfin _) (hfin _) hfin₀
  obtain ⟨a, b, g, hg, hi, hb⟩ := key (LocallyConstant.const _ true)
  obtain ⟨a', b', g', hg', hi', hb'⟩ := key (LocallyConstant.const _ false)
  refine ⟨D, p, π, hπ, F, _, _, a, b, a', b', g, g', hg, hi, ?_, hg', hi', ?_⟩
  · rw [val_iff_of_eq (hb.trans (hval _ _)), Equiv.apply_symm_apply]
    exact ⟨(true : Bool), rfl⟩
  · rw [val_iff_of_eq (hb'.trans (hval _ _)), Equiv.apply_symm_apply]
    exact fun ⟨_, h⟩ => Bool.noConfusion h

end Coloured

end FactorizationHomology
