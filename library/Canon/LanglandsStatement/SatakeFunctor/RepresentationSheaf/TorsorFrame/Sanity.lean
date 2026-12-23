import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.TorsorFrame
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Components
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Frames
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Generators
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Scalars
import Canon.Lemmas.LanglandsStatement.UnitTupleClasses
import Mathlib.Algebra.Algebra.Rat

/-!
# Tests for frames at dg points and free generators

* On two copies of the point the second has no frame; every algebra has a frame that identifies it
  with the components, and the ground frame does.
* Coordinate vectors generate a plane freely; one vector, a repeated one, or the degree-zero part
  of a complex with homology in degree one do not.
* One free generator is a frame; frames exist, a change of frames changes the map to the
  components by its map of algebras, and the scalars of a frame act in exactly one way: at a
  rational point by the values there, and for some frames through an isomorphism.
-/

namespace LanglandsStatement.RepresentationSheafSanity

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory DerivedGeometry CommDGAlgCat InfinityCat SSet
open UnitTupleClasses
open scoped TensorProduct

noncomputable section

section Sheaves

variable {k : Type u} [Field k]

/-- One cycle generates freely exactly when it is a frame. -/
theorem isFreelyGenerated_single_iff_isFrame {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
    (v : N.cycles 0) : IsFreelyGenerated N ![v] ↔ IsFrame N v := by
  have hs : ∀ r : Fin 1 → R.obj.carrier, ∑ i, r i • (![v] i).1 = r 0 • v.1 := fun r => by simp
  refine forall_congr' fun n => and_congr ?_ ?_
  · refine forall₂_congr fun z _ => ⟨fun ⟨r, hr, h⟩ => ⟨r 0, (hr 0).1, (hr 0).2, hs r ▸ h⟩,
      fun ⟨r, hr, hd, h⟩ => ⟨fun _ => r, fun _ => ⟨hr, hd⟩, (hs fun _ => r) ▸ h⟩⟩
  · refine ⟨fun h r hr hd hb => h (fun _ => r) (fun _ => ⟨hr, hd⟩) ((hs fun _ => r) ▸ hb) 0,
      fun h r hr hb i => Fin.fin_one_eq_zero i ▸ h (r 0) (hr 0).1 (hr 0).2 (hs r ▸ hb)⟩



/-- The element one of the forms on the interval, as a cycle. -/
def formsOne : (DGModule.self ((polynomialForms ℚ).obj (op ⦋1⦌)).obj).cycles 0 :=
  ⟨(1 : ((polynomialForms ℚ).obj (op ⦋1⦌)).obj.carrier),
    show (1 : ((polynomialForms ℚ).obj (op ⦋1⦌)).obj.carrier) ∈
      ((polynomialForms ℚ).obj (op ⦋1⦌)).obj.deg 0 from SetLike.one_mem_graded _,
    show ((polynomialForms ℚ).obj (op ⦋1⦌)).obj.d 1 = 0 from DGAlgCat.d_unit _⟩

/-- The forms on the interval are freely generated over themselves by one, although some of their
cycles are boundaries. -/
theorem isFreelyGenerated_formsOne :
    IsFreelyGenerated (DGModule.self ((polynomialForms ℚ).obj (op ⦋1⦌)).obj) ![formsOne] := by
  have e : ∀ z : ((polynomialForms ℚ).obj (op ⦋1⦌)).obj.carrier, z • formsOne.1 = z :=
    fun z => mul_one z
  exact (isFreelyGenerated_single_iff_isFrame _ _).2 fun n =>
    ⟨fun z hz => ⟨z, hz.1, hz.2, (sub_eq_zero.2 (e z)).symm ▸ zero_mem _⟩,
      fun r _ _ hb => (e r) ▸ hb⟩

/-- The extension by scalars takes `r ⊗ v` to `c r • φ v`. -/
theorem scalarExtension_tmul {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    {N : Type u} [AddCommGroup N] [Module A N] {W : Type u} [AddCommGroup W] [Module k W]
    (c : R →ₐ[k] A) (φ : W →+ N) (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    (r : R) (v : W) : scalarExtension c φ hφ (r ⊗ₜ[k] v) = c r • φ v :=
  rfl

/-- The extension takes `1 ⊗ v` to the value at `v`. -/
theorem scalarExtension_one_tmul {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    {N : Type u} [AddCommGroup N] [Module A N] {W : Type u} [AddCommGroup W] [Module k W]
    (c : R →ₐ[k] A) (φ : W →+ N) (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v)
    {z : R ⊗[k] W} {v : W} (hz : z = 1 ⊗ₜ[k] v) : scalarExtension c φ hφ z = φ v := by
  rw [hz, scalarExtension_tmul, map_one, one_smul]

/-- A cycle with the class of a unit multiple of a frame is a free generator. -/
theorem isFreelyGenerated_of_isFrame {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
    {v : N.cycles 0} (hv : IsFrame N v) {m : ℕ} (hm : m = 1) (w : Fin m → N.cycles 0)
    (a : Fin m → k) (ha : ∀ i, a i ≠ 0)
    (hw : ∀ i, (QuotientAddGroup.mk (w i) : N.homology 0) =
      algebraMap k R.zeroHomology (a i) • QuotientAddGroup.mk v) :
    IsFreelyGenerated N w := by
  subst hm
  rw [show w = ![w 0] from funext fun i => by simp [Fin.fin_one_eq_zero i],
    isFreelyGenerated_single_iff_isFrame]
  exact isFrame_of_mk_eq N hv (w 0) (a 0) (ha 0) (hw 0)

section Scalars

variable [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
  {η : powerClassifying k H n ⟶ Y.obj} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
  {M : SemifreeTuple k} {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- The algebra of a frame acts on the homology at the point in exactly one way. -/
theorem existsUnique_isScalars (e : TorsorFrame η y)
    (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M) : ∃! c, e.IsScalars hM c := by
  have hA : M.alg.1 = (simplexAlgebra y.1.2 0).1 := by
    rw [← hM]
    exact congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap Y E).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra E) _) y)
  let F := (degreeZeroCycles (k := k))
  have hback : ∀ a : zeroCycles M.alg.1,
      (F.map (eqToHom hA.symm)).hom (tupleCycle E y hM a) = a := fun a => by
    change (F.map (eqToHom hA.symm)).hom ((F.map (eqToHom hA)).hom a) = a
    have h := congrArg (fun φ => φ.hom a) (F.map_comp (eqToHom hA) (eqToHom hA.symm)).symm
    rw [eqToHom_trans, eqToHom_refl, F.map_id] at h
    exact h
  have hsymm : ∀ b, (zeroHomologyEquiv y.1.2 0).symm (piZeroClass y.1.2 0 b) =
      toZeroHomology _ b := fun b => by
    rw [← zeroHomologyEquiv_toZeroHomology, AlgEquiv.symm_apply_apply]
  let ι := eqToHom hA.symm ≫ (constIncl M.alg.1).app (op ⦋0⦌)
  let c₀ := (zeroHomologyMap ι).comp
    ((zeroHomologyEquiv y.1.2 0).symm.toAlgHom.comp e.toComponents.hom)
  have hc₀ : ∀ r b, piZeroClass y.1.2 0 b = e.toComponents.hom r →
      c₀ r = CommDGAlgCat.toZeroHomology _ (zeroCyclesMap ι b) := fun r b hb => by
    change zeroHomologyMap ι ((zeroHomologyEquiv y.1.2 0).symm (e.toComponents.hom r)) = _
    rw [← hb, hsymm, zeroHomologyMap_toZeroHomology]
  have hsat : ∀ r a, (show (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 from
        π₀.mk (componentPoint (a := ⟨1⟩)
          (MvPolynomial.aeval fun _ => tupleCycle E y hM a : MvPolynomial (Fin 1) k →ₐ[k] _))) =
        e.toComponents.hom r →
      c₀ r = CommDGAlgCat.toZeroHomology _
        ((F.map ((constIncl M.alg.1).app (op ⦋0⦌))).hom a) := fun r a ha => by
    refine (hc₀ r (tupleCycle E y hM a) ?_).trans
      (congrArg (CommDGAlgCat.toZeroHomology _)
      (congrArg (zeroCyclesMap ((constIncl M.alg.1).app (op ⦋0⦌))) (hback a)))
    exact Eq.trans (piZeroClass_apply y.1.2 0 _) ha
  have htot : ∀ r, ∃ a, (show (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 from
        π₀.mk (componentPoint (a := ⟨1⟩)
          (MvPolynomial.aeval fun _ => tupleCycle E y hM a : MvPolynomial (Fin 1) k →ₐ[k] _))) =
        e.toComponents.hom r := fun r => by
    obtain ⟨b, hb⟩ := surjective_piZeroClass y.1.2 0 (e.toComponents.hom r)
    refine ⟨(F.map (eqToHom hA.symm)).hom b, ?_⟩
    have hab : tupleCycle E y hM ((F.map (eqToHom hA.symm)).hom b) = b := by
      change (F.map (eqToHom hA)).hom ((F.map (eqToHom hA.symm)).hom b) = b
      have h := congrArg (fun φ => φ.hom b) (F.map_comp (eqToHom hA.symm) (eqToHom hA)).symm
      rw [eqToHom_trans, eqToHom_refl, F.map_id] at h
      exact h
    exact (piZeroClass_apply y.1.2 0 _).symm.trans ((congrArg (piZeroClass y.1.2 0) hab).trans hb)
  refine ⟨c₀, fun r => ⟨?_, hsat r⟩, fun c hc => ?_⟩
  · obtain ⟨a, ha⟩ := htot r
    exact ⟨a, ha, hsat r a ha⟩
  · refine AlgHom.ext fun r => ?_
    obtain ⟨a, ha, h⟩ := (hc r).1
    exact h.trans (hsat r a ha).symm

omit [Algebra ℚ k] in
/-- The edge of a map of nerves given by a functor is that of the image. -/
theorem homEquiv_edgeMk_map {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (φ : (nerve C : SSet.{u + 1}) ⟶ nerve D) (F : C ⥤ D) (hφ : φ = nerveMap F) {a b : C}
    (m : a ⟶ b) :
    nerve.homEquiv ((nerve.edgeMk m).map φ) =
      eqToHom (by subst hφ; rfl) ≫ F.map m ≫ eqToHom (by subst hφ; rfl) := by
  subst hφ
  rw [nerve.homEquiv_edgeMk_map_nerveMap]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Algebra ℚ k] in
/-- A square and a triangle over casts compose. -/
theorem comp_change_eq {C : Type (u + 1)} [Category.{u} C] {o o' A A' B B' X Z : C} (i : o ⟶ A)
    (i' : o' ⟶ A') (m : o ⟶ o') (f : A ⟶ A') (p₁ : A = B) (p₁' : A' = B') (e : B ⟶ X)
    (e' : B' ⟶ X) (p₂ : X = Z) (q₁ : B = A) (q₂ : A' = B')
    (he : (eqToHom q₁ ≫ f ≫ eqToHom q₂) ≫ e' = e) (hn : m ≫ i' = i ≫ f) :
    i ≫ eqToHom p₁ ≫ e ≫ eqToHom p₂ = m ≫ i' ≫ eqToHom p₁' ≫ e' ≫ eqToHom p₂ := by
  subst he p₁ p₁' p₂
  simp [reassoc_of% hn]

omit [Algebra ℚ k] in
/-- A change of frames changes the map to the components by its map of algebras. -/
theorem toComponents_change (e e' : TorsorFrame η y) (m : e.torsor ⟶ e'.torsor)
    (h : Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge e.edge)) :
    e.toComponents = m.base ≫ e'.toComponents := by
  obtain ⟨c⟩ := h
  let F := (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
    (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙ AlgebraPresheaf.toAlgebra k
  have hG : η.left ≫ Y.proj ≫ animatedAlgebras.piZero k =
      nerveMap ((ClassicalPrestack.classifying (powerGroup k H n)).p ⋙ F) := by
    refine Eq.trans ?_ (rfl : (ClassicalPrestack.classifying (powerGroup k H n)).pointsProjection ≫
      nerveMap F = _)
    rw [← ofAlgebraFunctor_piZero, ← Category.assoc η.left, ← Category.assoc _ (animatedAlgebras.ofAlgebraFunctor k)]
    exact congrArg (· ≫ animatedAlgebras.piZero k) (Over.w η)
  have hm := homEquiv_edgeMk_map (η.left ≫ Y.proj ≫ animatedAlgebras.piZero k) _ hG m
  have hc := nerve.homEquiv_comp (c.map (Y.proj ≫ animatedAlgebras.piZero k))
  have hq : ((nerve.edgeMk m).map η.left).map (Y.proj ≫ animatedAlgebras.piZero k) = (nerve.edgeMk m).map (η.left ≫ Y.proj ≫ animatedAlgebras.piZero k) :=
    SSet.Edge.ext rfl
  rw [hq] at hc
  exact comp_change_eq _ _ _ _ _ _ _ _ _ _ _ ((congrArg (· ≫ nerve.homEquiv
    (e'.edge.map (Y.proj ≫ animatedAlgebras.piZero k))) hm).symm.trans hc)
      (componentsAlgebraIso.inv.naturality m.base)

/-- The scalars of a changed frame are those of the frame after the map of algebras of the
change. -/
theorem isScalars_change (e e' : TorsorFrame η y) (m : e.torsor ⟶ e'.torsor)
    (h : Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge e.edge))
    {hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M}
    {c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    {c' : e'.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (hc : e.IsScalars hM c) (hc' : e'.IsScalars hM c') : c = c'.comp m.base.hom := by
  refine AlgHom.ext fun r => ?_
  have ht : e.toComponents.hom r = e'.toComponents.hom (m.base.hom r) := by
    rw [toComponents_change e e' m h, CommAlgCat.hom_comp, AlgHom.comp_apply]
  rw [AlgHom.comp_apply]
  unfold TorsorFrame.IsScalars at hc hc'
  have hr := hc r
  have hr' := hc' (m.base.hom r)
  rw [ht] at hr
  obtain ⟨a, ha, hca⟩ := hr.1
  exact hca.trans (hr'.2 a ha).symm

end Scalars

section NonExample

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A nonzero scalar is no boundary in the forms on a point over the ground field. -/
theorem eq_zero_of_ground_boundary {a : k}
    {b : ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌)).obj.carrier}
    (h : ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌)).obj.d b = algebraMap k _ a) : a = 0 := by
  have ha : constForms (groundSemifree k).1 (op ⦋0⦌) a = algebraMap k _ a :=
    AlgHom.commutes ((constIncl (groundSemifree k).1).app (op ⦋0⦌)).hom.toAlgHom a
  obtain ⟨_, -, hc⟩ := exists_primitive_of_constForms (S := (groundSemifree k).1)
    (by simp [groundSemifree, groundAlgebra, groundDeg]) (ha.trans h.symm)
  exact hc.symm

omit [Algebra ℚ k] in
/-- Free generators have no relation with scalar coefficients, over the ground field. -/
theorem coeff_eq_zero (N : DGModule ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌)).obj) {m : ℕ}
    {w : Fin m → N.cycles 0} (hw : IsFreelyGenerated N w) (a : Fin m → k)
    (h : ∑ i, algebraMap k ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌)).zeroHomology (a i) •
      (QuotientAddGroup.mk (w i) : N.homology 0) = 0) (i : Fin m) : a i = 0 := by
  simp_rw [algebraMap_smul_mk] at h
  have hb : (∑ i, scaled N (a i) (w i) : N.cycles 0) ∈ (N.boundaries 0).addSubgroupOf (N.cycles 0) :=
    (QuotientAddGroup.eq_zero_iff _).1
      ((map_sum (QuotientAddGroup.mk' ((N.boundaries 0).addSubgroupOf (N.cycles 0)))
        (fun i => scaled N (a i) (w i)) Finset.univ).trans h)
  let A := ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌)).obj.carrier
  have hb' : ∑ i, algebraMap k A (a i) • (w i).1 ∈ N.boundaries 0 := by
    have e : (∑ i, scaled N (a i) (w i)).1 = ∑ i, algebraMap k A (a i) • (w i).1 :=
      map_sum (N.cycles 0).subtype _ _
    exact e ▸ hb
  obtain ⟨c, -, hd⟩ := (hw 0).2 (fun i => algebraMap k A (a i))
    (fun i => ⟨(algebraMap k (zeroCycles ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌))) (a i)).2.1,
      (algebraMap k (zeroCycles ((tensorForms (groundSemifree k).1).obj (op ⦋0⦌))) (a i)).2.2⟩) hb' i
  exact eq_zero_of_ground_boundary hd

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
  (η : powerClassifying k H n ⟶ Y.obj)

/-- The trivial torsor over `k`. -/
abbrev groundTorsor (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (n : ℕ) :
    PowerTorsor k H n :=
  ⟨CommAlgCat.of k k, PUnit.unit⟩

omit [Algebra ℚ k] in
/-- Some dg point over the ground algebra has a frame over `k`. -/
theorem exists_torsorFrame : ∃ (p : Y.points _⦋0⦌)
    (_ : Y.proj.app _ p = (toAnimated k).app _ (algebraVertex (groundSemifree k))),
      Nonempty (SSet.Edge (η.left.app _ (ComposableArrows.mk₀ (groundTorsor k H n))) p) := by
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  have hw : Y.proj.app (op ⦋0⦌) (η.left.app _ (ComposableArrows.mk₀ (groundTorsor k H n))) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨d, hd₁, hd⟩ := InfinityCat.exists_edge_from Y.property _ e.edge (e.src_eq.trans hw.symm)
  exact ⟨Y.points.δ 0 d, (SSet.δ_naturality_apply Y.proj 0 d).trans
    ((congrArg _ hd).trans e.tgt_eq), ⟨SSet.Edge.mk d hd₁ rfl⟩⟩

omit [Algebra ℚ k] in
/-- An automorphism of a torsor over the identity gives a degenerate edge of algebras. -/
theorem hom_loop {o : PowerTorsor k H n} (m : o ⟶ o) (hm : m.base = 𝟙 _) :
    (powerClassifying k H n).hom.app (op ⦋1⦌) (nerve.edgeMk m).edge =
      (animatedAlgebras k).σ 0
        ((powerClassifying k H n).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ o)) := by
  refine Eq.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_)
    (SSet.σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) (0 : Fin 1)
      ((ClassicalPrestack.classifying (powerGroup k H n)).pointsProjection.app (op ⦋0⦌)
        (ComposableArrows.mk₀ o)))
  refine (nerveMap_app_mk₁ (ClassicalPrestack.classifying (powerGroup k H n)).p m).trans ?_
  refine Eq.trans ?_ ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
    (ComposableArrows.ext₀ rfl : _ = ComposableArrows.mk₀ o.base)).trans (nerve.σ₀_mk₀_eq _)).symm
  exact congrArg ComposableArrows.mk₁ hm

omit [Algebra ℚ k] in
/-- Every map from the classifying prestack has a frame at some dg point. -/
theorem nonempty_torsorFrame :
    ∃ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (TorsorFrame η y) := by
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_torsorFrame η
  exact ⟨⟨(p, algebraVertex (groundSemifree k)), hp⟩, ⟨⟨_, e⟩⟩⟩

end NonExample

end Sheaves

section Generators

open LanglandsTheory.FreeGenerators

variable (P : Type) [Field P]

/-- The coordinate vectors generate the plane freely. -/
theorem isFreelyGenerated_plane :
    IsFreelyGenerated (R := groundAlgebra P) (ranked P plane)
      (fun i => vectorCycle (Pi.single i (1 : P))) :=
  LanglandsTheory.FreeGenerators.isFreelyGenerated_plane

/-- One vector does not generate the plane, and a vector repeated is not free. -/
theorem not_isFreelyGenerated_plane (v : Fin (plane 0) → P) :
    ¬ IsFreelyGenerated (R := groundAlgebra P) (ranked P plane)
        (fun _ : Fin 1 => vectorCycle v) ∧
      ¬ IsFreelyGenerated (R := groundAlgebra P) (ranked P plane)
        (fun _ : Fin 2 => vectorCycle v) :=
  ⟨not_isFreelyGenerated_plane_single v, not_isFreelyGenerated_repeated v⟩

/-- Generators of the degree-zero homology alone are not enough: homology in degree one fails. -/
theorem not_isFreelyGenerated_degree_one :
    ¬ IsFreelyGenerated (R := groundAlgebra P) (ranked P twoLines)
      (fun i => vectorCycle (Pi.single i (1 : P))) :=
  not_isFreelyGenerated_twoLines

/-- No family in degree zero generates a graded space that is non-zero in some negative degree. -/
theorem not_isFreelyGenerated_negative {r : ℤ → ℕ} {d : ℤ} (hd : d < 0) (hr : r d ≠ 0) {m : ℕ}
    (v : Fin m → Fin (r 0) → P) :
    ¬ IsFreelyGenerated (R := groundAlgebra P) (ranked P r) (fun i => vectorCycle (v i)) :=
  fun h => hr (((isFreelyGenerated_ranked_iff v).1 h).1 d hd.ne)

end Generators

section Frames

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}

omit [Algebra ℚ k] in
/-- A map of torsors into that of a frame gives a frame on its source, changed by that map. -/
theorem exists_changedFrame {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e' : TorsorFrame η y) {o : PowerTorsor k H n} (m : o ⟶ e'.torsor) :
    ∃ e : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ o)) y.1.1,
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk m).map η.left) e'.edge e) :=
  LanglandsTheory.Frames.exists_changed_frame e' m

omit [Algebra ℚ k] in
/-- Every torsor with a map into that of a frame is the torsor of a frame. -/
theorem exists_frame_of_hom {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e' : TorsorFrame η y) {o : PowerTorsor k H n} (m : o ⟶ e'.torsor) :
    ∃ e : TorsorFrame η y, e.torsor = o :=
  let ⟨e, _⟩ := exists_changedFrame e' m
  ⟨⟨o, e⟩, rfl⟩

omit [Algebra ℚ k] in
/-- **Non-example**: on two copies of the point some point has no frame. -/
theorem exists_point_without_frame :
    ∃ y : (Prestack.dgPoints (LanglandsTheory.Frames.twoPoints k) : SSet.{u + 1}) _⦋0⦌,
      y.1.2 = algebraVertex (groundSemifree k) ∧
        IsEmpty (TorsorFrame (LanglandsTheory.Frames.toFirst k H n) y) :=
  let y : (Prestack.dgPoints (LanglandsTheory.Frames.twoPoints k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(((toAnimated k).app _ (algebraVertex (groundSemifree k)), ComposableArrows.mk₀ ⟨⟨true⟩⟩),
      algebraVertex (groundSemifree k)), rfl⟩
  ⟨y, rfl, LanglandsTheory.Frames.isEmpty_torsorFrame_twoPoints y rfl⟩

/-- Every algebra has a frame that identifies it with the components at some point. -/
theorem exists_frame_identifying (η : powerClassifying k H n ⟶ Y.obj) (R : CommAlgCat.{u} k) :
    ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
      e.torsor = ⟨R, PUnit.unit⟩ ∧ Function.Bijective e.toComponents.hom := by
  obtain ⟨y, e, h, hi⟩ := LanglandsTheory.Frames.exists_frame_isIso η R
  exact ⟨y, e, h, ((forget (CommAlgCat.{u} k)).mapIso (asIso e.toComponents)).toEquiv.bijective⟩

/-- At the ground point a frame over the ground field identifies it with the components. -/
theorem toComponents_groundFrame {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : y.1.2 = algebraVertex (groundSemifree k)) (e : TorsorFrame η y)
    (he : e.torsor = ⟨CommAlgCat.of k k, PUnit.unit⟩) :
    Function.Bijective e.toComponents.hom :=
  LanglandsTheory.Frames.bijective_toComponents_ground hy e he

/-- **At a rational point of its algebra a frame acts by the values there**: at a point over the
ground algebra the frame that differs by `χ : R ⟶ k` from one over `k` makes `r` act as `χ r`. -/
theorem exists_frame_acting_by_values (η : powerClassifying k H n ⟶ Y.obj) (R : CommAlgCat.{u} k)
    (χ : R ⟶ CommAlgCat.of k k) :
    ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (d : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ (groundTorsor k H n))) y.1.1)
      (d' : SSet.Edge
        (η.left.app _ (ComposableArrows.mk₀ (⟨R, PUnit.unit⟩ : PowerTorsor k H n))) y.1.1),
      y.1.2 = algebraVertex (groundSemifree k) ∧
      Nonempty (SSet.Edge.CompStruct ((nerve.edgeMk (⟨χ, 1, rfl⟩ :
        (⟨R, PUnit.unit⟩ : PowerTorsor k H n) ⟶ groundTorsor k H n)).map η.left) d d') ∧
      ∀ (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
        (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M),
        ∃ c, (⟨_, d'⟩ : TorsorFrame η y).IsScalars hM c ∧
          ∀ r : R, c r = algebraMap k _ (χ.hom r) := by
  obtain ⟨p, hp, ⟨d⟩⟩ := exists_torsorFrame η
  let y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(p, algebraVertex (groundSemifree k)), hp⟩
  let m : (⟨R, PUnit.unit⟩ : PowerTorsor k H n) ⟶ groundTorsor k H n := ⟨χ, 1, rfl⟩
  obtain ⟨d', h⟩ := exists_changedFrame (⟨_, d⟩ : TorsorFrame η y) m
  refine ⟨y, d, d', rfl, h, fun E M hM => ?_⟩
  obtain ⟨c, hc, -⟩ := existsUnique_isScalars (⟨_, d'⟩ : TorsorFrame η y) hM
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_isScalars (⟨_, d⟩ : TorsorFrame η y) hM
  refine ⟨c, hc, fun r => ?_⟩
  exact (AlgHom.congr_fun (isScalars_change ⟨_, d'⟩ ⟨_, d⟩ m h hc hc₀) r).trans (c₀.commutes _)

/-- So for every rational point of an algebra some frame acts by the values there. -/
theorem exists_frame_acting_by_character (η : powerClassifying k H n ⟶ Y.obj) (R : CommAlgCat.{u} k)
    (χ : R ⟶ CommAlgCat.of k k) :
    ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (d : SSet.Edge
        (η.left.app _ (ComposableArrows.mk₀ (⟨R, PUnit.unit⟩ : PowerTorsor k H n))) y.1.1),
      ∀ (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
        (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M),
        ∃ c, (⟨_, d⟩ : TorsorFrame η y).IsScalars hM c ∧ ∀ r : R, c r = algebraMap k _ (χ.hom r) :=
  have ⟨y, _, d, _, _, h⟩ := exists_frame_acting_by_values η R χ
  ⟨y, d, h⟩

/-- Every algebra has a frame that acts through an isomorphism with the homology. -/
theorem exists_frame_acting_bijectively (η : powerClassifying k H n ⟶ Y.obj)
    (R : CommAlgCat.{u} k) :
    ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
      e.torsor = ⟨R, PUnit.unit⟩ ∧
      ∀ (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
        (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M),
        ∃ c, e.IsScalars hM c ∧ Function.Bijective c := by
  obtain ⟨y, e, he, hb⟩ := exists_frame_identifying η R
  refine ⟨y, e, he, fun E M hM => ?_⟩
  obtain ⟨c, hc, -⟩ := existsUnique_isScalars e hM
  exact ⟨c, hc, LanglandsTheory.Frames.bijective_of_isScalars e hM hc hb⟩

end Frames

end

end LanglandsStatement.RepresentationSheafSanity
