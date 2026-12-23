/-
The planar algebras of formal complexes of cobordisms, and the Khovanov bracket as a morphism of
planar algebras.
-/
import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.ActOriented
import Canon.Lemmas.BarNatan.WiringAlgebra
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.WireAct

/-!
# The planar algebras of formal complexes

A planar arc diagram `D` acts on formal complexes of cobordisms by
`BarNatan.complexOperation (D.coblOp hD)`.  This file shows that these operations satisfy the laws
of a planar algebra up to isomorphism of complexes, that they respect homotopy equivalence, and
that the Khovanov bracket of a composite tangle diagram is the operation applied to the brackets
of the pieces (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Theorem 2).

## Main definitions

* `BarNatan.komPlanarAlgebra`: the planar algebra of the isomorphism classes of formal complexes.
* `BarNatan.komHPlanarAlgebra`: the planar algebra of the isomorphism classes of formal complexes
  modulo homotopy.
* `BarNatan.komWiringAlgebra`, `BarNatan.komHWiringAlgebra`: the operations of the planar wiring
  diagrams through which these planar algebras act.

## Main results

* `BarNatan.ArcDiagram.IsDrawable.exists_nested_iso_reindex_subst`: for planar diagrams, placing
  smoothings and cobordisms in two stages is the same, up to natural isomorphisms of `Cob3l`, as
  placing them into the substituted diagram.
* `BarNatan.ArcDiagram.nonempty_complexOperation_coblOp_radial`,
  `BarNatan.ArcDiagram.nonempty_complexOperation_coblOp_subst`: the unit and associativity laws for
  the operations on formal complexes.
* `BarNatan.ArcDiagram.nonempty_bracket_wireActOriented_coblOp_iso`: the bracket of a composite diagram
  is the operation applied to the brackets of the pieces.
* `BarNatan.ArcDiagram.nonempty_komH_iso_complexOperation_coblOp`: the operations respect
  isomorphism modulo homotopy.
* `BarNatan.exists_bracket_class`, `BarNatan.isMorphism_bracket`: the bracket is a morphism of
  planar algebras, given its invariance.
-/

open CategoryTheory

namespace BarNatan

section Planar

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- For planar arc diagrams `E i` placed into the holes of a planar arc diagram `D`, placing
smoothings and cobordisms in two stages is, through isomorphisms of `Cob3l` natural in the
cobordisms, the same as placing them into the holes of the substituted diagram with renamed
holes. -/
theorem ArcDiagram.IsDrawable.exists_nested_iso_reindex_subst {D : ArcDiagram ι ks k}
    {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') :
    ∃ ψ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cob3l.of (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩) ≅
          Cob3l.of (((D.subst E).reindex e).smoothing fun c => O (e.symm c)),
      ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
        (ψ O).hom ≫ Cob3l.homMk (((D.subst E).reindex e).map fun c => C (e.symm c)) =
          Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩) ≫ (ψ O').hom :=
  D.exists_nested_iso_reindex_subst E e (D.exists_subst_map_iso E hD hE)
    (ArcDiagram.exists_reindex_map_iso e (D.subst E)
      fun P q => (hD.subst hE).smoothing_pair P q)

end Planar

section Laws

/-- The radial diagram acts as the identity on formal complexes, up to isomorphism. -/
theorem ArcDiagram.nonempty_complexOperation_coblOp_radial (k : ℕ)
    (h : (ArcDiagram.radial k).IsDrawable) (Ω : Kom (Mat_ (Cob3l k))) :
    Nonempty (complexOperation ((ArcDiagram.radial k).coblOp h) (fun _ => Ω) ≅ Ω) :=
  ArcDiagram.nonempty_complexOperation_radial_iso ((ArcDiagram.radial k).isSlotAdditive_coblOp h)
    (fun _ => Iso.refl _)
    (fun _ _ C => (Category.comp_id _).trans
      (((ArcDiagram.radial k).coblOp_map h C).trans (Category.id_comp _).symm)) Ω

/-- The operations of planar arc diagrams on formal complexes are associative, up to
isomorphism. -/
theorem ArcDiagram.nonempty_complexOperation_coblOp_subst {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i))
    (hE : ∀ i, (E i).IsDrawable) (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (Ω : ∀ i j, Kom (Mat_ (Cob3l (ls i j)))) :
    Nonempty (complexOperation (((D.subst E).reindex finSigmaFinEquiv).coblOp h)
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      complexOperation (D.coblOp hD) fun i => complexOperation ((E i).coblOp (hE i)) (Ω i)) := by
  obtain ⟨ψ, hψ⟩ := hD.exists_nested_iso_reindex_subst hE finSigmaFinEquiv
  exact D.nonempty_complexOperation_subst_iso E finSigmaFinEquiv
    (fun i i' j j' hi => finSigmaFinEquiv_lt_of_fst_lt i i' j j' hi)
    (fun i j j' hj => finSigmaFinEquiv_lt_of_snd_lt i j j' hj)
    (fun _ => Iso.refl _)
    (fun _ _ C => (Category.comp_id _).trans ((D.coblOp_map hD C).trans (Category.id_comp _).symm))
    (fun _ _ => Iso.refl _)
    (fun i _ _ C => (Category.comp_id _).trans
      (((E i).coblOp_map (hE i) C).trans (Category.id_comp _).symm))
    (fun _ => Iso.refl _)
    (fun _ _ C => (Category.comp_id _).trans
      ((((D.subst E).reindex finSigmaFinEquiv).coblOp_map h C).trans (Category.id_comp _).symm))
    ψ hψ (D.isSlotAdditive_coblOp hD) (fun i => (E i).isSlotAdditive_coblOp (hE i))
    (((D.subst E).reindex finSigmaFinEquiv).isSlotAdditive_coblOp h) Ω

end Laws

section TangleB

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- **The bracket of a composite tangle diagram is the operation of the arc diagram applied to
the brackets of the pieces**, up to isomorphism of formal complexes and for all the auxiliary
orders: here `D` is an oriented planar arc diagram and the `T i` are oriented tangle diagrams in
disks. -/
theorem ArcDiagram.nonempty_bracket_wireActOriented_coblOp_iso
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty (bracket (D.wireActOriented hD hO T) lo so ≅
      complexOperation (D.coblOp hD) fun i => bracket (T i) (lo' i) (so' i)) := by
  obtain ⟨ψ, hψ⟩ := hD.exists_nested_iso_reindex_subst (E := fun i => (T i).arcs)
    (fun i => (T i).planar) finSigmaFinEquiv
  exact D.nonempty_bracket_wireActOriented_iso hD hO T (D.coblOp hD) (fun _ => Iso.refl _)
    (fun _ _ C => (Category.comp_id _).trans ((D.coblOp_map hD C).trans (Category.id_comp _).symm))
    ψ hψ (D.isSlotAdditive_coblOp hD)
    (fun i => (T i).toTangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable.1)
    (fun i => (T i).toTangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable.2) lo so lo' so'

end TangleB

section Algebra

/-- The operations of the planar wiring diagrams on formal complexes of cobordisms: the
isomorphism classes of the formal complexes over the additive closures of the categories
`Cob3l k`, with the operations that the planar arc diagrams induce on complexes. -/
noncomputable def komWiringAlgebra :
    WiringAlgebra fun k => Quotient (isIsomorphicSetoid (Kom (Mat_ (Cob3l k)))) where
  op D hD x := Quotient.mk _ (complexOperation (D.coblOp hD) fun i => (x i).out)
  op_radial k h x := (Quotient.sound
    (ArcDiagram.nonempty_complexOperation_coblOp_radial k h x.out)).trans x.out_eq
  op_subst D hD _ _ E hE h x := by
    obtain ⟨a⟩ := D.nonempty_complexOperation_coblOp_subst hD E hE h fun i j => (x i j).out
    have b : ∀ i, Nonempty ((Quotient.mk (isIsomorphicSetoid _)
        (complexOperation ((E i).coblOp (hE i)) fun j => (x i j).out)).out ≅
        complexOperation ((E i).coblOp (hE i)) fun j => (x i j).out) := fun i =>
      Quotient.mk_out (s := isIsomorphicSetoid (Kom (Mat_ (Cob3l _)))) _
    exact Quotient.sound ⟨a ≪≫ (complexOperationIso (D.isSlotAdditive_coblOp hD)
      fun i => Classical.choice (b i)).symm⟩

/-- The operations of the planar wiring diagrams on formal complexes, on the classes of
complexes. -/
theorem komWiringAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    komWiringAlgebra.op D hD (fun i => Quotient.mk _ (Ω i)) =
      Quotient.mk _ (complexOperation (D.coblOp hD) Ω) :=
  Quotient.sound ⟨complexOperationIso (D.isSlotAdditive_coblOp hD)
    fun i => Classical.choice
      (Quotient.mk_out (s := isIsomorphicSetoid (Kom (Mat_ (Cob3l _)))) (Ω i))⟩

/-- The operation of a planar arc diagram sends families of formal complexes that are isomorphic
modulo homotopy, hole by hole, to complexes that are isomorphic modulo homotopy. -/
theorem ArcDiagram.nonempty_komH_iso_complexOperation_coblOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) (Ω Ω' : ∀ i, Kom (Mat_ (Cob3l (ks i))))
    (h : ∀ i, Nonempty ((⟨Ω i⟩ : KomH (Mat_ (Cob3l (ks i)))) ≅ ⟨Ω' i⟩)) :
    Nonempty ((⟨complexOperation (D.coblOp hD) Ω⟩ : KomH (Mat_ (Cob3l k))) ≅
      ⟨complexOperation (D.coblOp hD) Ω'⟩) :=
  (KomH.nonempty_iso_iff _ _).2 (nonempty_homotopyEquiv_complexOperation
    (D.isSlotAdditive_coblOp hD) fun i => Classical.choice ((KomH.nonempty_iso_iff _ _).1 (h i)))

/-- The operations of the planar wiring diagrams on formal complexes of cobordisms modulo
homotopy: the isomorphism classes of the objects of the categories of formal complexes modulo
homotopy, with the operations that the planar arc diagrams induce on complexes. -/
noncomputable def komHWiringAlgebra :
    WiringAlgebra fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l k)))) where
  op D hD x := Quotient.mk _ ⟨complexOperation (D.coblOp hD) fun i => (x i).out.as⟩
  op_radial k h x := by
    obtain ⟨a⟩ := ArcDiagram.nonempty_complexOperation_coblOp_radial k h x.out.as
    exact (Quotient.sound ((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a))).trans x.out_eq
  op_subst D hD _ _ E hE h x := by
    obtain ⟨a⟩ := D.nonempty_complexOperation_coblOp_subst hD E hE h fun i j => (x i j).out.as
    refine Quotient.sound (((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a)).elim fun a' => ?_)
    obtain ⟨c⟩ := D.nonempty_komH_iso_complexOperation_coblOp hD
      (fun i => (Quotient.mk (isIsomorphicSetoid (KomH (Mat_ (Cob3l _))))
        ⟨complexOperation ((E i).coblOp (hE i)) fun j => (x i j).out.as⟩).out.as)
      (fun i => complexOperation ((E i).coblOp (hE i)) fun j => (x i j).out.as)
      (fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (Cob3l _))))
        ⟨complexOperation ((E i).coblOp (hE i)) fun j => (x i j).out.as⟩)
    exact ⟨a' ≪≫ c.symm⟩

/-- The operations of the planar wiring diagrams on formal complexes modulo homotopy, on the
classes of complexes. -/
theorem komHWiringAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    komHWiringAlgebra.op D hD (fun i => Quotient.mk _ ⟨Ω i⟩) =
      Quotient.mk _ ⟨complexOperation (D.coblOp hD) Ω⟩ :=
  Quotient.sound (D.nonempty_komH_iso_complexOperation_coblOp hD _ _
    fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (Cob3l _)))) ⟨Ω i⟩)

/-- The planar algebra of formal complexes of cobordisms: the isomorphism classes of the formal
complexes over the additive closures of the categories `Cob3l k`, on which a planar arc diagram
acts through its wiring diagram, by the operation that it induces on complexes. -/
noncomputable def komPlanarAlgebra :
    PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (Kom (Mat_ (Cob3l k)))) :=
  komWiringAlgebra.toPlanarAlgebraB

/-- The operations of the planar algebra of formal complexes, on the classes of complexes. -/
theorem komPlanarAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    komPlanarAlgebra.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (D.complexOp Ω) :=
  komWiringAlgebra_op D.toArcDiagram D.planar Ω

/-- The planar algebra of formal complexes of cobordisms modulo homotopy: the isomorphism
classes of the objects of the categories of formal complexes modulo homotopy, on which a planar
arc diagram acts through its wiring diagram, by the operation that it induces on complexes. -/
noncomputable def komHPlanarAlgebra :
    PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l k)))) :=
  komHWiringAlgebra.toPlanarAlgebraB

/-- The operations of the planar algebra of formal complexes modulo homotopy, on the classes of
complexes. -/
theorem komHPlanarAlgebra_op {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    komHPlanarAlgebra.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.complexOp Ω⟩ :=
  komHWiringAlgebra_op D.toArcDiagram D.planar Ω

end Algebra

section Morphism

/-- If the brackets of oriented tangle diagrams that represent the same oriented tangle are
isomorphic modulo homotopy, then the bracket induces a map from the oriented tangles to the
isomorphism classes of formal complexes modulo homotopy, which sends the tangle of a diagram to
the class of the bracket of the diagram, for all auxiliary orders. -/
theorem exists_bracket_class
    (hinv : ∀ (s : List Bool) (T T' : OrientedTangleDiagram s),
      (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T' →
      ∀ (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool))
        (lo' : LinearOrder (Fin T'.numCrossings))
        (so' : LinearOrder (Fin T'.numCrossings → Bool)),
        Nonempty ((⟨bracket T lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅ ⟨bracket T' lo' so'⟩)) :
    ∃ Φ : ∀ s, OrientedTangle s →
        Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l s.length)))),
      ∀ (s : List Bool) (T : OrientedTangleDiagram s)
        (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        Φ s (Quot.mk _ T) = Quotient.mk _ ⟨bracket T lo so⟩ :=
  ⟨fun _ x => Quotient.mk _ ⟨bracket x.out inferInstance
      (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))⟩,
    fun s T lo so => Quotient.sound (hinv s _ T (Quot.out_eq _) _ _ lo so)⟩

/-- **The Khovanov bracket is a morphism of planar algebras**: let `Φ` send the tangle of every
oriented tangle diagram to the class modulo homotopy of its bracket.  Then `Φ` is a morphism from
the oriented planar algebra of tangles to the planar algebra of formal complexes modulo homotopy,
regarded as an oriented planar algebra. -/
theorem isMorphism_bracket (C : OrientedPlanarAlgebra OrientedTangle)
    (hC : OrientedTangle.IsPlanarAlgebra C)
    (Φ : ∀ s, OrientedTangle s → Quotient (isIsomorphicSetoid (KomH (Mat_ (Cob3l s.length)))))
    (hΦ : ∀ (s : List Bool) (T : OrientedTangleDiagram s)
      (lo : LinearOrder (Fin T.numCrossings)) (so : LinearOrder (Fin T.numCrossings → Bool)),
      Φ s (Quot.mk _ T) = Quotient.mk _ ⟨bracket T lo so⟩) :
    C.IsMorphism komHPlanarAlgebra.toOriented Φ := by
  intro d ss s D x
  obtain ⟨D₀, rfl⟩ := D.exists_mk
  obtain ⟨U, hU⟩ := D₀.exists_isActOriented fun i => (x i).out
  have hx : x = fun i => OrientedTangle.mk (x i).out := funext fun i => (Quot.out_eq (x i)).symm
  have hx' : (fun i => Φ (ss i) (x i)) = fun i =>
      Quotient.mk (isIsomorphicSetoid (KomH (Mat_ (Cob3l (ss i).length))))
        ⟨bracket (x i).out inferInstance
          (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))⟩ :=
    funext fun i => (congrArg (Φ (ss i)) (Quot.out_eq (x i)).symm).trans
      (hΦ (ss i) (x i).out _ _)
  rw [hx']
  have hop : C.op (OrientedPlanarArcDiagram.mk D₀) x = OrientedTangle.mk U := by
    conv_lhs => rw [hx]
    exact hC.op_mk hU
  rw [hop]
  have hD := (OrientedPlanarArcDiagram.mk D₀).planar
  have hD' := (OrientedPlanarArcDiagram.mk D₀).oriented
  refine (hΦ s U inferInstance (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))).trans ?_
  refine Eq.trans ?_ (komHWiringAlgebra_op (OrientedPlanarArcDiagram.mk D₀).toArcDiagram hD
    fun i => bracket (x i).out inferInstance
      (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))).symm
  obtain ⟨a⟩ := (OrientedPlanarArcDiagram.mk D₀).toArcDiagram.nonempty_bracket_wireActOriented_coblOp_iso
    hD hD' (fun i => (x i).out) inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) (fun _ => inferInstance)
    (fun _ => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))
  obtain ⟨b⟩ := nonempty_bracket_iso_of_codeIso hU.codeIso inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) inferInstance
    (LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _))
  refine Quotient.sound ⟨b ≪≫ ?_⟩
  exact Classical.choice ((KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a))

end Morphism

end BarNatan
