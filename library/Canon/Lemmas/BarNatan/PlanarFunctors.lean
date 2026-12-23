/-
Planar algebras of formal complexes from functors of planar arc diagrams.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.BarNatan.OperationLaws

/-!
# Planar algebras of formal complexes

Let the planar arc diagrams act on preadditive categories `A k` by functors that are additive in
every hole.  Then they act on the formal complexes over the additive closures of these categories,
and the isomorphism classes of complexes, also modulo homotopy, form planar algebras.

## Main definitions

* `BarNatan.PlanarFunctors A`: functors of the planar arc diagrams on the categories `A k`.
* `BarNatan.PlanarFunctors.kom`, `BarNatan.PlanarFunctors.komH`: the planar algebras of the
  isomorphism classes of formal complexes and of formal complexes modulo homotopy.
-/

open CategoryTheory

namespace BarNatan

universe v u

/-- Functors by which the planar arc diagrams act on the preadditive categories `A k`.  They are
additive in every hole, the radial diagrams act as identities, and if diagrams are placed into the
holes of a diagram, then the functor of the result is the composite of the functors, up to natural
isomorphism. -/
structure PlanarFunctors (A : ℕ → Type u) [∀ k, Category.{v} (A k)] [∀ k, Preadditive (A k)] where
  /-- The functor of a planar arc diagram. -/
  functor : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}, PlanarArcDiagram (Fin d) ks k →
    ((∀ i, A (ks i)) ⥤ A k)
  isSlotAdditive : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k),
    IsSlotAdditive (functor D)
  radial : ∀ (k : ℕ) (D : PlanarArcDiagram (Fin 1) (fun _ => k) k),
    D.toArcDiagram = ArcDiagram.radial k →
      Nonempty (functor D ≅ Pi.eval (fun _ : Fin 1 => A k) default)
  subst : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
    (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
    D.IsSubst E finSigmaFinEquiv F →
      Nonempty (slotComp (C := fun x : Σ i, Fin (e i) => A (ls x.1 x.2)) finSigmaFinEquiv.symm
          (functor F) ≅
        sigmaComp (C := fun x : Σ i, Fin (e i) => A (ls x.1 x.2)) (Equiv.refl _)
          (fun i => functor (E i)) (functor D))

namespace PlanarFunctors

variable {A : ℕ → Type u} [∀ k, Category.{v} (A k)] [∀ k, Preadditive (A k)] (P : PlanarFunctors A)

/-- The radial diagrams act as identities on formal complexes. -/
theorem nonempty_complexOperation_radial_iso {k : ℕ} {D : PlanarArcDiagram (Fin 1) (fun _ => k) k}
    (hD : D.toArcDiagram = ArcDiagram.radial k) (Ω : Kom (Mat_ (A k))) :
    Nonempty (complexOperation (P.functor D) (fun _ => Ω) ≅ Ω) := by
  obtain ⟨α⟩ := P.radial k D hD
  exact ⟨complexOperationCongr (P.isSlotAdditive D) isSlotAdditive_eval α (fun _ => Ω) ≪≫
    complexOperationUnitIso Ω⟩

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)

/-- The operations on formal complexes are associative. -/
theorem nonempty_complexOperation_subst_iso {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
    (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (h : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (A (ls i j)))) :
    Nonempty (complexOperation (P.functor F)
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      complexOperation (P.functor D) fun i => complexOperation (P.functor (E i)) (Ω i)) := by
  obtain ⟨α⟩ := P.subst D E F h
  let lo : LinearOrder (Σ i, Fin (e i)) := sigmaLexOrder fun i => inferInstance
  let C : (Σ i, Fin (e i)) → Type u := fun x => A (ls x.1 x.2)
  let Ω' : ∀ x, Kom (Mat_ (C x)) := fun x => Ω x.1 x.2
  have hF := isSlotAdditive_slotComp (C := C) finSigmaFinEquiv.symm (P.isSlotAdditive F)
  have hD := isSlotAdditive_sigmaComp (C := C) (D := fun i => A (ks i)) (Equiv.refl _)
    (fun i => P.isSlotAdditive (E i)) (P.isSlotAdditive D)
  have a₁ := complexOperationSlotIso (C := C) finSigmaFinEquiv.symm
    (sigmaLexOrder_symm_lt finSigmaFinEquiv
      (fun i i' j j' hi => finSigmaFinEquiv_lt_of_fst_lt i i' j j' hi)
      (fun i j j' hj => finSigmaFinEquiv_lt_of_snd_lt i j j' hj)) (P.isSlotAdditive F) Ω'
  have a₂ := complexOperationCongr hF hD α Ω'
  have a₃ := complexOperationSigmaIso (C := C) (D := fun i => A (ks i)) (Equiv.refl _)
    (fun i i' j j' h => sigmaLexOrder_lt_of_lt (fun i => (inferInstance : LinearOrder (Fin (e i))))
      i i' j j' h)
    (fun i j j' h => (sigmaLexOrder_lt_iff (fun i => (inferInstance : LinearOrder (Fin (e i))))
      i j j').2 h) (fun i => P.isSlotAdditive (E i)) (P.isSlotAdditive D) Ω'
  exact ⟨a₁.symm ≪≫ a₂ ≪≫ a₃⟩

/-- The operations respect isomorphism modulo homotopy. -/
theorem nonempty_komH_iso {Ω Ω' : ∀ i, Kom (Mat_ (A (ks i)))}
    (h : ∀ i, Nonempty ((⟨Ω i⟩ : KomH (Mat_ (A (ks i)))) ≅ ⟨Ω' i⟩)) :
    Nonempty ((⟨complexOperation (P.functor D) Ω⟩ : KomH (Mat_ (A k))) ≅
      ⟨complexOperation (P.functor D) Ω'⟩) :=
  (KomH.nonempty_iso_iff _ _).2 (nonempty_homotopyEquiv_complexOperation (P.isSlotAdditive D)
    fun i => Classical.choice ((KomH.nonempty_iso_iff _ _).1 (h i)))

/-- The planar algebra of the isomorphism classes of formal complexes. -/
noncomputable def kom :
    PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (Kom (Mat_ (A k)))) where
  op D x := Quotient.mk _ (complexOperation (P.functor D) fun i => (x i).out)
  op_radial k D h x :=
    (Quotient.sound (P.nonempty_complexOperation_radial_iso h x.out)).trans x.out_eq
  op_subst D _ _ E F h x := by
    obtain ⟨a⟩ := P.nonempty_complexOperation_subst_iso D E F h fun i j => (x i j).out
    have b : ∀ i, Nonempty ((Quotient.mk (isIsomorphicSetoid _)
        (complexOperation (P.functor (E i)) fun j => (x i j).out)).out ≅
        complexOperation (P.functor (E i)) fun j => (x i j).out) := fun i =>
      Quotient.mk_out (s := isIsomorphicSetoid (Kom (Mat_ (A _)))) _
    exact Quotient.sound ⟨a ≪≫ (complexOperationIso (P.isSlotAdditive D)
      fun i => Classical.choice (b i)).symm⟩

theorem kom_op (Ω : ∀ i, Kom (Mat_ (A (ks i)))) :
    P.kom.op D (fun i => Quotient.mk _ (Ω i)) =
      Quotient.mk _ (complexOperation (P.functor D) Ω) :=
  Quotient.sound ⟨complexOperationIso (P.isSlotAdditive D) fun i => Classical.choice
    (Quotient.mk_out (s := isIsomorphicSetoid (Kom (Mat_ (A _)))) (Ω i))⟩

/-- The planar algebra of the isomorphism classes of formal complexes modulo homotopy. -/
noncomputable def komH :
    PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (A k)))) where
  op D x := Quotient.mk _ ⟨complexOperation (P.functor D) fun i => (x i).out.as⟩
  op_radial k D h x := by
    obtain ⟨a⟩ := P.nonempty_complexOperation_radial_iso h x.out.as
    exact (Quotient.sound ((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a))).trans x.out_eq
  op_subst D _ _ E F h x := by
    obtain ⟨a⟩ := P.nonempty_complexOperation_subst_iso D E F h fun i j => (x i j).out.as
    refine Quotient.sound (((KomH.nonempty_iso_iff _ _).2
      (Kom.nonempty_homotopyEquiv_of_iso a)).elim fun a' => ?_)
    obtain ⟨c⟩ := P.nonempty_komH_iso D
      (Ω := fun i => (Quotient.mk (isIsomorphicSetoid (KomH (Mat_ (A _))))
        ⟨complexOperation (P.functor (E i)) fun j => (x i j).out.as⟩).out.as)
      (Ω' := fun i => complexOperation (P.functor (E i)) fun j => (x i j).out.as)
      (fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (A _))))
        ⟨complexOperation (P.functor (E i)) fun j => (x i j).out.as⟩)
    exact ⟨a' ≪≫ c.symm⟩

theorem komH_op (Ω : ∀ i, Kom (Mat_ (A (ks i)))) :
    P.komH.op D (fun i => Quotient.mk _ ⟨Ω i⟩) =
      Quotient.mk _ ⟨complexOperation (P.functor D) Ω⟩ :=
  Quotient.sound (P.nonempty_komH_iso D
    fun i => Quotient.mk_out (s := isIsomorphicSetoid (KomH (Mat_ (A _)))) ⟨Ω i⟩)

end PlanarFunctors

end BarNatan
