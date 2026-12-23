import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionHomology
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TorsorStack
import Canon.Lemmas.InfinityCat.LeftFibrationComposite

/-!
# The classifying stack has no ample sheaf

The points of a prestack with an ample sheaf over a field have no automorphisms.  The trivial torsor
under an affine group scheme has its points as automorphisms, so the classifying stack of a group
with a point other than the unit has no ample sheaf.

## Main results

* `DerivedGeometry.Prestack.IsAmpleOnClassicalPoints.homEquiv_loop`: points of a prestack with an
  ample sheaf have no automorphisms.
* `DerivedGeometry.not_isAmpleOnClassicalPoints_classifyingStack`: **no sheaf on the classifying
  stack is ample**.
-/

universe v w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat HopfAlgebra
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.DerivedFoundations

noncomputable section

namespace SSet

/-- Under a commutative square, an edge over a degenerate edge has degenerate image. -/
theorem Edge.map_map_eq_id_of_comp_eq {A B C D : SSet.{u}} {F : A ⟶ B} {q : B ⟶ C} {p : A ⟶ D}
    {r : D ⟶ C} (h : F ≫ q = p ≫ r) {a : A _⦋0⦌} (e : SSet.Edge a a)
    (he : p.app _ e.edge = D.σ 0 (p.app _ a)) : (e.map F).map q = SSet.Edge.id _ := by
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge
  refine SSet.Edge.ext (h₁.trans ?_)
  refine (congrArg (r.app _) he).trans ?_
  exact (SSet.σ_naturality_apply r 0 (p.app _ a)).trans
    (congrArg (fun z => C.σ 0 z) h₀.symm)

/-- Let `F` read the edges of a left fibration as morphisms of a category.  If it sends the loops
over identities at the points over `b` to identities, it does so at every point whose image is
equivalent to `b`. -/
theorem leftFibrations.homEquiv_loop_eq_id {X B : SSet.{max v w}} [Quasicategory B] {q : X ⟶ B}
    (hq : leftFibrations q) {D : Type w} [Category.{v} D] (F : X ⟶ nerve D) {b : B _⦋0⦌}
    (h : ∀ (y : X _⦋0⦌), q.app _ y = b → ∀ e : Edge y y,
      q.app _ e.edge = B.σ 0 (q.app _ y) → nerve.homEquiv (e.map F) = 𝟙 _)
    {x : X _⦋0⦌} {α : Edge (q.app _ x) b} (hα : InfinityCat.IsInvertibleEdge α) (e : Edge x x)
    (he : q.app _ e.edge = B.σ 0 (q.app _ x)) : nerve.homEquiv (e.map F) = 𝟙 _ := by
  obtain ⟨a, rfl, hqa⟩ := hq.exists_lift_edge x α.edge α.src_eq
  let a₀ : Edge (X.δ 1 a) (X.δ 0 a) := Edge.mk' a
  have hb : q.app _ (X.δ 0 a) = b := (δ_naturality_apply q 0 a).trans
    ((congrArg (B.δ 0) hqa).trans α.tgt_eq)
  obtain ⟨I⟩ := hq.isInvertibleEdge_of_map (hqa.symm ▸ (isInvertibleEdge_iff_edge α).1 hα)
  have he' : e.map q = Edge.id _ := Edge.ext he
  obtain ⟨a₁, ha₁, ⟨t₁⟩⟩ := hq.exists_comparison e a₀ (b := a₀.map q)
    (he' ▸ Edge.CompStruct.idComp _)
  have ha₁' : a₁.map q = a₀.map q := Edge.ext ha₁
  obtain ⟨e₁, he₁, ⟨t₂⟩⟩ := hq.exists_comparison a₁ a₀ (b := Edge.id _)
    (ha₁' ▸ Edge.CompStruct.compId _)
  have h₁ := nerve.homEquiv_comp (t₁.map F)
  have h₂ := nerve.homEquiv_comp (t₂.map F)
  rw [h _ hb e₁ he₁, Category.comp_id] at h₂
  rw [h₂] at h₁
  have := (isInvertibleEdge_iff_isIso_homEquiv (a₀.map F)).1
    ⟨_, _, ⟨(I.map F).homInvId⟩, ⟨(I.map F).invHomId⟩⟩
  exact (cancel_mono (nerve.homEquiv (a₀.map F))).1 (h₁.trans (Category.id_comp _).symm)

end SSet

namespace DerivedGeometry

section Ample

variable {k : Type u} [CommRing k]

variable [Algebra ℚ k]

/-- The points of a prestack with an ample sheaf have no automorphisms. -/
theorem Prestack.IsAmpleOnClassicalPoints.homEquiv_loop {Y : Prestack k}
    {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints Y L)
    {T : ClassicalPrestack k} {Ψ : Y.points ⟶ nerve T.obj}
    (hΨ : Ψ ≫ nerveMap T.p = Y.proj ≫ animatedAlgebras.piZero k)
    {R : (DGAlgebra k) _⦋0⦌} (hR : ∀ i : ℤ, i ≠ 0 →
      (DGModule.self (algebraOf R).1.obj).HomologyVanishes i)
    (hf : IsField (algebraOf R).1.zeroHomology) {y : Y.points _⦋0⦌}
    (hy : Y.proj.app _ y = (toAnimated k).app _ R) (e : SSet.Edge y y)
    (he : Y.proj.app _ e.edge = (animatedAlgebras k).σ 0 (Y.proj.app _ y)) :
    nerve.homEquiv (e.map Ψ) = 𝟙 _ := by
  obtain ⟨-, m, n, s, -, haff, hcov⟩ := hL
  let b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(y, R), hy⟩
  let c : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨b, (vertex_mem_fullSubcomplex_iff _).2 hR⟩
  obtain ⟨U, ⟨v, hv⟩, hU⟩ : ∃ U, IsAffineSubprestack U ∧ c ∈ U :=
    have ⟨j, hj⟩ := hcov c hf
    ⟨_, haff j, hj⟩
  let w : (InfinityCat.fullSubcomplex (classicalDGPoints Y : SSet.{u + 1}) U : SSet.{u + 1}) _⦋0⦌ :=
    ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hU⟩
  have he' : Y.proj.app _ e.edge = (toAnimated k).app _ (SSet.Edge.id R).edge :=
    he.trans ((congrArg _ hy).trans (SSet.σ_naturality_apply (toAnimated k) 0 R).symm)
  let E : SSet.Edge b b := SSet.Edge.mk ⟨(e.edge, (SSet.Edge.id R).edge), he'⟩
    (Subtype.ext (Prod.ext e.src_eq (SSet.Edge.id R).src_eq))
    (Subtype.ext (Prod.ext e.tgt_eq (SSet.Edge.id R).tgt_eq))
  obtain ⟨E₁, hE₁⟩ := exists_map_ι_eq (x := c) (y := c) E
  obtain ⟨E₂, hE₂⟩ := exists_map_ι_eq (x := w) (y := w) E₁
  obtain ⟨f⟩ := hv.nonempty_edge w
  let F : (InfinityCat.fullSubcomplex (classicalDGPoints Y : SSet.{u + 1}) U : SSet.{u + 1}) ⟶
      Y.points := (InfinityCat.fullSubcomplex _ U).ι ≫ (classicalDGPoints Y).ι ≫
        (dgPoints Y).ι ≫ fst _ _
  have hE : F.app _ E₂.edge = e.edge :=
    congrArg (((classicalDGPoints Y).ι ≫ (dgPoints Y).ι ≫ fst _ _).app _)
      (congrArg SSet.Edge.edge hE₂) |>.trans (congrArg (((dgPoints Y).ι ≫ fst _ _).app _)
        (congrArg SSet.Edge.edge hE₁))
  have key := homEquiv_map_comp_of_isStronglyInitial F Ψ hv f E₂ f (f.map F) e (f.map F) rfl hE rfl
  refine T.eq_id_of_comp_eq ?_ key
  refine (homEquiv_map_nerveMap T.p (e.map Ψ)).symm.trans ?_
  exact (congrArg nerve.homEquiv (e.map_map_eq_id_of_comp_eq hΨ he)).trans (nerve.homEquiv_id _)

end Ample

section Main

variable {k : Type u} [Field k]

variable (k) in
/-- The ground dg algebra has no homology off degree zero. -/
theorem homologyVanishes_algebraOf_ground (i : ℤ) (hi : i ≠ 0) :
    (DGModule.self (algebraOf (algebraVertex (groundSemifree k))).1.obj).HomologyVanishes i := by
  intro (x : k) hx
  have : x = 0 := eq_zero_of_mem_groundDeg k hi hx.1
  rw [this]
  exact zero_mem _

variable (k) in
/-- The homology of the ground dg algebra of a field in degree zero is a field. -/
theorem isField_zeroHomology_algebraOf_ground :
    IsField (algebraOf (algebraVertex (groundSemifree k))).1.zeroHomology := by
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    ⟨1, 0, one_ne_zero_zeroHomology_groundSemifree⟩
  let e := RingEquiv.ofBijective (algebraMap k (groundSemifree k).1.zeroHomology)
    ⟨(algebraMap k _).injective, algebraMap_zeroHomology_groundSemifree_surjective⟩
  exact MulEquiv.isField (Field.toIsField k) e.symm.toMulEquiv

variable [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- **The classifying stack of a group with a nontrivial point has no ample sheaf.** -/
theorem not_isAmpleOnClassicalPoints_classifyingStack (hη : IsClassifyingStack k H η)
    {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) (L : (Prestack.QCoh BG : SSet.{u + 1}) _⦋0⦌) :
    ¬ Prestack.IsAmpleOnClassicalPoints BG L := by
  intro hL
  have := animatedAlgebras.quasicategory k
  obtain ⟨Ψ, hΨ, N, hN₀, hN₁, hN⟩ := hη.exists_torsorReading
  let a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  let l : a ⟶ a := ⟨𝟙 _, g, rfl⟩
  let e : SSet.Edge (trivialTorsor k H) (trivialTorsor k H) := nerve.edgeMk l
  have hx : BG.proj.app _ (η.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) (trivialTorsor k H)
  have he : BG.proj.app _ (e.map η.left).edge =
      (animatedAlgebras k).σ 0 (BG.proj.app _ (η.left.app _ (trivialTorsor k H))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) e.edge).trans ?_
    refine Eq.trans ?_ (congrArg ((animatedAlgebras k).σ 0) hx).symm
    refine Eq.trans ?_ (SSet.σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _)
    refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  have hini : IsStronglyInitial (BG.proj.app _ (η.left.app _ (trivialTorsor k H))) :=
    hx ▸ isStronglyInitial_ofAlgebraFunctor_ground k
  obtain ⟨α⟩ := hini.nonempty_edge ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  have hα := hini.isInvertibleEdge (isStronglyInitial_toAnimated_ground k) α
  have key : nerve.homEquiv ((e.map η.left).map Ψ) = 𝟙 _ :=
    leftFibrations.homEquiv_loop_eq_id BG.property Ψ (fun y hy e he =>
      hL.homEquiv_loop hΨ (homologyVanishes_algebraOf_ground k)
        (isField_zeroHomology_algebraOf_ground k) hy e he)
      (α := α) hα _ he
  have hc := (isInvertibleEdge_iff_isIso_homEquiv (componentEdge N hN₀ hN₁ (trivialTorsor k H))).1
    (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _)
      (component_eq_app_σ N (trivialTorsor k H)) (hN (trivialTorsor k H)))
  have nat := homEquiv_map_comp_componentEdge N hN₀ hN₁ e
  have hl : (componentTorsors k H ⋙ torsorClassifyingFunctor k H).map l =
      (componentTorsors k H ⋙ torsorClassifyingFunctor k H).map (𝟙 a) := by
    refine (nerve.homEquiv_edgeMk_map_nerveMap l _).symm.trans ?_
    refine Eq.trans ?_ ((componentTorsors k H ⋙ torsorClassifyingFunctor k H).map_id a).symm
    refine (cancel_epi (nerve.homEquiv (componentEdge N hN₀ hN₁ (trivialTorsor k H)))).1 ?_
    exact nat.symm.trans ((congrArg (· ≫ _) key).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have := (fullyFaithfulClassifyingFunctor k H).faithful
  exact hg (congrArg ActedFunctor.QuotientPoint.Hom.elem
    ((componentTorsors k H ⋙ torsorClassifyingFunctor k H).map_injective hl))

end Main

end DerivedGeometry
