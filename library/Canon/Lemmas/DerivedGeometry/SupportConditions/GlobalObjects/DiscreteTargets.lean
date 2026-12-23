import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors

/-!
# Edges to points over discrete algebras

In a prestack an edge `a` has a map of algebras of components, `Sends a f`.  Edges from one point
to points over one discrete algebra with one map differ by a vertical edge, and such edges are
equal in the homotopy category as soon as they become equal after an edge before them.

## Main definitions and results

* `DerivedGeometry.Prestack.Sends a f`.
* `DerivedGeometry.Prestack.exists_edge_sends`: every map is that of an edge.
* `DerivedGeometry.Prestack.exists_vertical_comp`: edges with one map differ by a vertical edge.
* `DerivedGeometry.Prestack.homMk_eq_of_comp_eq`: cancellation.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W : Prestack k}

/-- The map of algebras of components of an edge is `f`. -/
def Sends {y z : W.points _⦋0⦌} (a : Edge y z) {P Q : CommAlgCat.{u} k} (f : P ⟶ Q) : Prop :=
  (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌) a.edge = ComposableArrows.mk₁ f

/-- The algebra of components of a discrete animated algebra. -/
abbrev discreteComponents (R : CommAlgCat.{u} k) : CommAlgCat.{u} k :=
  pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R)

variable {x y z : W.points _⦋0⦌} {P Q Q' R : CommAlgCat.{u} k}

theorem Sends.unique {a : Edge y z} {f g : P ⟶ Q} (hf : Sends a f) (hg : Sends a g) : f = g :=
  InfinityCat.mk₁_injective (hf.symm.trans hg)

theorem Sends.source {a : Edge y z} {f : P ⟶ Q} (hf : Sends a f) :
    (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) y = nerveEquiv.symm P :=
  (congrArg ((W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌)) a.src_eq.symm).trans
    ((δ_naturality_apply _ 1 a.edge).trans
      ((congrArg ((nerve (CommAlgCat.{u} k)).δ 1) hf).trans (ComposableArrows.ext₀ rfl)))

theorem Sends.target {a : Edge y z} {f : P ⟶ Q} (hf : Sends a f) :
    (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) z = nerveEquiv.symm Q :=
  (congrArg ((W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌)) a.tgt_eq.symm).trans
    ((δ_naturality_apply _ 0 a.edge).trans
      ((congrArg ((nerve (CommAlgCat.{u} k)).δ 0) hf).trans (ComposableArrows.ext₀ rfl)))

/-- Every edge has a map. -/
theorem exists_sends (a : Edge y z)
    (hy : (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) y = nerveEquiv.symm P)
    (hz : (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) z = nerveEquiv.symm Q) :
    ∃ f : P ⟶ Q, Sends a f :=
  InfinityCat.exists_eq_mk₁ _ ((a.map _).src_eq.trans hy) ((a.map _).tgt_eq.trans hz)

theorem Sends.of_homMk_eq [Quasicategory W.points] {a b : Edge y z} {f : P ⟶ Q} (hf : Sends a f)
    (h : homMk a.toTruncated = homMk b.toTruncated) : Sends b f :=
  (InfinityCat.app_edge_eq_of_homMk_eq _ h).symm.trans hf

theorem Sends.comp [Quasicategory W.points] {a : Edge x y} {b : Edge y z} {c : Edge x z}
    {f : P ⟶ Q} {g : Q ⟶ Q'} (hf : Sends a f) (hg : Sends b g)
    (h : homMk a.toTruncated ≫ homMk b.toTruncated = homMk c.toTruncated) : Sends c (f ≫ g) := by
  obtain ⟨e, he⟩ := exists_sends c hf.source hg.target
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  have key : f ≫ g = e := (nerve.nonempty_compStruct_iff f g e).1
    ⟨(t.map (W.proj ≫ animatedAlgebras.piZero k)).ofEq hf hg he⟩
  exact he.trans (congrArg ComposableArrows.mk₁ key.symm)

theorem Sends.map {V : Prestack k} (s : W ⟶ V) {a : Edge y z} {f : P ⟶ Q} (hf : Sends a f) :
    Sends (W := V) (a.map (Hom.points s)) f := by
  refine Eq.trans ?_ hf
  exact congrArg ((animatedAlgebras.piZero k).app (op ⦋1⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Hom.points_proj s) (op ⦋1⦌)) a.edge)

/-- The map of a flat edge is flat. -/
theorem Sends.flat {a : Edge y z} {f : P ⟶ Q} (hf : Sends a f)
    (h : animatedAlgebras.IsFlat (W.proj.app (op ⦋1⦌) a.edge)) : f.hom.toRingHom.Flat := by
  have key : ∀ c : ComposableArrows (CommAlgCat.{u} k) 1, c = ComposableArrows.mk₁ f →
      (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom.Flat → f.hom.toRingHom.Flat := by
    rintro c rfl h
    exact h
  exact key _ hf h.1

/-- A point over a discrete algebra has its algebra of components. -/
theorem piZero_of_discreteVertex (hz : W.proj.app (op ⦋0⦌) z = discreteVertex R) :
    (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) z =
      nerveEquiv.symm (discreteComponents R) :=
  (congrArg ((animatedAlgebras.piZero k).app (op ⦋0⦌)) hz).trans
    (nerveEquiv.symm_apply_apply _).symm

/-- An edge over a degenerate one sends the identity. -/
theorem sends_id_of_vertical {w : Edge y z} (hy : W.proj.app (op ⦋0⦌) y = discreteVertex R)
    (hw : W.proj.app (op ⦋1⦌) w.edge = (animatedAlgebras k).σ 0 (discreteVertex R)) :
    Sends w (𝟙 (discreteComponents R)) := by
  change (animatedAlgebras.piZero k).app (op ⦋1⦌) (W.proj.app (op ⦋1⦌) w.edge) = _
  rw [hw, ← hy, σ_naturality_apply]
  exact (congrArg ((nerve (CommAlgCat.{u} k)).σ 0) (piZero_of_discreteVertex hy)).trans
    ((congrArg Edge.edge (nerve.edgeMk_id (discreteComponents R))).trans (Edge.id_edge _)).symm

/-- **Every map to the components of a discrete algebra is that of an edge** to a point over it. -/
theorem exists_edge_sends (hy : (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) y =
      nerveEquiv.symm P) (f : P ⟶ discreteComponents R) :
    ∃ (z : W.points _⦋0⦌) (_ : W.proj.app (op ⦋0⦌) z = discreteVertex R) (a : Edge y z),
      Sends a f := by
  have hP : pointRing (animatedAlgebras.piZero k) W.proj y = P :=
    (congrArg nerveEquiv hy).trans (nerveEquiv.apply_symm_apply _)
  obtain ⟨z, hz, a, ha⟩ := exists_edge_discretePoint W.property y
    (eqToHom hP ≫ f ≫ (discreteRingIso R).hom)
  refine ⟨z, hz, a, ?_⟩
  obtain ⟨g, hg⟩ := exists_sends a hy (piZero_of_discreteVertex hz)
  suffices g = f from hg.trans (congrArg ComposableArrows.mk₁ this)
  have key : ∀ {u v : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌} {P Q : CommAlgCat.{u} k}
      (E : Edge u v) (g : P ⟶ Q) (hu : u = nerveEquiv.symm P) (hv : v = nerveEquiv.symm Q),
      E.edge = ComposableArrows.mk₁ g →
      nerve.homEquiv E = eqToHom ((congrArg nerveEquiv hu).trans (nerveEquiv.apply_symm_apply _)) ≫
        g ≫ eqToHom ((congrArg nerveEquiv hv).trans (nerveEquiv.apply_symm_apply _)).symm := by
    intro u v P Q E g hu hv h
    subst hu hv
    exact (InfinityCat.mk₁_injective (((nerve.mk₁_homEquiv_apply E).trans
      (ComposableArrows.mk₁_hom _)).trans h)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hQ : discreteComponents R = pointRing (animatedAlgebras.piZero k) W.proj z :=
    ((congrArg nerveEquiv (piZero_of_discreteVertex hz)).trans (nerveEquiv.apply_symm_apply _)).symm
  have e : pointMap (animatedAlgebras.piZero k) W.proj a = eqToHom hP ≫ g ≫ eqToHom hQ :=
    key (a.map (W.proj ≫ animatedAlgebras.piZero k)) g hy (piZero_of_discreteVertex hz) hg
  have gen : ∀ {A A' B C D : CommAlgCat.{u} k} (h₁ : A = A') (h₂ : B = C) (h₃ : C = B) (j : B ≅ D)
      (g f : A' ⟶ B), (eqToHom h₁ ≫ g ≫ eqToHom h₂) ≫ (eqToIso h₃ ≪≫ j).hom =
        eqToHom h₁ ≫ f ≫ j.hom → g = f := by
    intro A A' B C D h₁ h₂ h₃ j g f h
    subst h₁ h₂
    simpa [cancel_mono] using h
  exact gen hP hQ hQ.symm (discreteRingIso R) g f ((congrArg (· ≫ _) e).symm.trans ha)

/-- **Edges with one map differ by a vertical edge.** -/
theorem exists_vertical_comp [Quasicategory W.points] {z' : W.points _⦋0⦌}
    (hz : W.proj.app (op ⦋0⦌) z = discreteVertex R)
    (hz' : W.proj.app (op ⦋0⦌) z' = discreteVertex R) (a : Edge y z) (a' : Edge y z')
    {f : P ⟶ Q} (hf : Sends a f) (hf' : Sends a' f) :
    ∃ w : Edge z z',
      W.proj.app (op ⦋1⦌) w.edge = (animatedAlgebras k).σ 0 (discreteVertex R) ∧
        homMk a.toTruncated ≫ homMk w.toTruncated = homMk a'.toTruncated := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  let sl := altSlice.forget (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ W.points)
  have hq : leftFibrations (sl ≫ W.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _)
      W.property
  have hi := HomInitial.isStronglyInitial_identity (X := W.points) y
  let i := altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ W.points))
    (SSet.const y) y (SSet.comp_const _ _) (SSet.comp_const _ _)
  obtain ⟨D, hD, hDe⟩ := exists_slicePointEdge_eq a
  obtain ⟨D', hD', hDe'⟩ := exists_slicePointEdge_eq a'
  obtain ⟨E⟩ := hi.nonempty_edge D
  obtain ⟨E'⟩ := hi.nonempty_edge D'
  -- an edge from the identity has the map of the edge of its end
  have hEf : ∀ {D : (altSlice (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ W.points)) _⦋0⦌}
      {z : W.points _⦋0⦌} (E : Edge i D) (b : Edge y z), sl.app _ D = z →
      (slicePointEdge D).edge = b.edge → Sends b f →
        (W.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌) (forgetEdge E).edge =
          ComposableArrows.mk₁ f := by
    intro D z E b hD hb hs
    obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge E
    have hid : (slicePointEdge i).edge = (Edge.id y).edge :=
      (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans
        (congrArg (fun φ => W.points.map φ y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
    let b' : Edge y z := (forgetEdge E).ofEq (SSet.yonedaEquiv_const y) hD
    have ht : homMk (Edge.id y).toTruncated ≫ homMk b'.toTruncated = homMk b.toTruncated :=
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.ofEq hid rfl hb⟩
    have H : homMk b.toTruncated = homMk b'.toTruncated :=
      ht.symm.trans ((congrArg (· ≫ homMk b'.toTruncated)
        (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
    exact Sends.of_homMk_eq (b := b') hs H
  obtain ⟨w, hw⟩ := adj.exists_edge_of_pointHom_eq (q := sl ≫ W.proj) hq hi E E'
    (b := nerveEquiv.symm R) ((congrArg (W.proj.app _) hD).trans hz)
    ((congrArg (W.proj.app _) hD').trans hz') (congrArg (· ≫ adj.counitHom _) (congrArg
      NerveEdge.hom (Edge.ext ((hEf E a hD hDe hf).trans (hEf E' a' hD' hDe' hf').symm))))
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge w
  exact ⟨(forgetEdge w).ofEq hD hD', hw,
    (TwoCells.nonempty_compStruct_iff a _ a').1 ⟨t.ofEq hDe rfl hDe'⟩⟩

/-- **Cancellation**: edges to a point over a discrete algebra with one map, equal after an edge
before them, are equal. -/
theorem homMk_eq_of_comp_eq [Quasicategory W.points]
    (hz : W.proj.app (op ⦋0⦌) z = discreteVertex R) (m : Edge x y) (a a' : Edge y z)
    {f : P ⟶ Q} (hf : Sends a f) (hf' : Sends a' f)
    (h : homMk m.toTruncated ≫ homMk a.toTruncated =
      homMk m.toTruncated ≫ homMk a'.toTruncated) :
    homMk a.toTruncated = homMk a'.toTruncated := by
  obtain ⟨w, hw, hwa⟩ := exists_vertical_comp hz hz a a' hf hf'
  suffices homMk w.toTruncated = 𝟙 _ by rw [← hwa, this, Category.comp_id]
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  let sl := altSlice.forget (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ W.points)
  have hs : leftFibrations sl := altSlice.leftFibrations_forget _
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (homMk m.toTruncated ≫ homMk a.toTruncated)
  obtain ⟨D, E, hD, hE⟩ := hs.exists_edge_lift (altSlice.coconeVertexOf
    (p := (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ W.points)) (SSet.const x) x
    (SSet.comp_const _ _) (SSet.comp_const _ _)) (b.ofEq (SSet.yonedaEquiv_const x).symm rfl)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff b w b).2 (by
    rw [hb, Category.assoc, hwa]
    exact h.symm)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hs.exists_triangle E.edge E.edge τ.simplex rfl
    (τ.d₂.trans hE.symm) (τ.d₁.trans hE.symm)
  let K : Edge D D := Edge.mk ((altSlice _).δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg ((altSlice _).δ 0) hσ₂).trans E.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg ((altSlice _).δ 0) hσ₁).trans E.tgt_eq))
  have hK : sl.app _ K.edge = w.edge := by
    change sl.app _ ((altSlice _).δ 0 σ) = _
    rw [δ_naturality_apply, hσ, τ.d₀]
  have hDz : (sl ≫ W.proj).app (op ⦋0⦌) D = discreteVertex R :=
    (congrArg (W.proj.app _) hD).trans hz
  obtain ⟨T⟩ := InfinityCat.Adjunction.nonempty_compStruct_of_vertical adj
    (q := sl ≫ W.proj) (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hs W.property)
    (HomInitial.isStronglyInitial_identity (X := W.points) x) K (Edge.id D)
    (b := nerveEquiv.symm R) hDz hDz ((congrArg (W.proj.app _) hK).trans hw)
    (by rw [Edge.id_edge, σ_naturality_apply, hDz])
  have T' : Edge.CompStruct w (Edge.id z) (Edge.id z) := (T.map sl).ofEq hK
    ((congrArg Edge.edge (Edge.map_id _ _)).trans (congrArg (fun v => (Edge.id v).edge) hD))
    ((congrArg Edge.edge (Edge.map_id _ _)).trans (congrArg (fun v => (Edge.id v).edge) hD))
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans
      (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨T'⟩).trans
        (SSet.Truncated.HomotopyCategory.homMk_id _)))

end DerivedGeometry.Prestack
