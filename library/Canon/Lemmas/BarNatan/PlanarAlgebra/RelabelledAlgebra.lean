/-
Planar algebras of formal complexes up to relabelling.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.PlanarAlgebra.Relabelling

/-!
# Planar algebras of formal complexes up to relabelling

Let functors on categories `E k` be given for the planar arc diagrams.  Let them satisfy the laws of
a planar algebra up to isomorphisms of given classes `W k`.  Then the formal complexes over the
categories `E k` form a planar algebra, if they are taken up to the order of their summands and the
isomorphisms in `W k` between these.

## Main results

* `RefinedNotions.isRelabelled_complexOperation_finSigma`: associativity.
* `RefinedNotions.exists_planarAlgebra_of_isRelabelled`: the planar algebra.
-/

open CategoryTheory BarNatan

namespace RefinedNotions

universe v v' v'' u u' u''

section Subst

variable {d : ℕ} {n : Fin d → ℕ} {C : (Σ i, Fin (n i)) → Type u} [∀ x, Category.{v} (C x)]
  [∀ x, Preadditive (C x)] {D : Fin d → Type u'} [∀ i, Category.{v'} (D i)]
  [∀ i, Preadditive (D i)] {E : Type u''} [Category.{v''} E] [Preadditive E]
  {V : ∀ x, MorphismProperty (C x)} [∀ x, (V x).ContainsIdentities]
  {W : ∀ i, MorphismProperty (D i)} [∀ i, (W i).ContainsIdentities] {W' : MorphismProperty E}
  [W'.IsMultiplicative]

/-- **Associativity** of the operations on complexes, up to relabelling: one step may be replaced by
two steps, if the functors allow it. -/
theorem isRelabelled_complexOperation_finSigma {F : ∀ i, (∀ j, C ⟨i, j⟩) ⥤ D i}
    {G : (∀ i, D i) ⥤ E} {H : (∀ c, C (finSigmaFinEquiv.symm c)) ⥤ E}
    (hF : ∀ i, IsSlotAdditive (F i)) (hG : IsSlotAdditive G) (hH : IsSlotAdditive H)
    (hGW : ∀ (X Y : ∀ i, D i) (f : X ⟶ Y), (∀ i, W i (f i)) → W' (G.map f))
    (hHW : ∀ (X Y : ∀ c, C (finSigmaFinEquiv.symm c)) (f : X ⟶ Y),
      (∀ c, V (finSigmaFinEquiv.symm c) (f c)) → W' (H.map f))
    (hV : ∀ x {X Y : C x} (e : X ≅ Y), V x e.hom → V x e.inv)
    (hW' : ∀ {X Y : E} (e : X ≅ Y), W' e.hom → W' e.inv)
    (hC : ∀ x (X : C x), ¬Limits.IsZero X) (hD : ∀ i (X : D i), ¬Limits.IsZero X)
    (α : sigmaComp (Equiv.refl _) F G ≅ slotComp finSigmaFinEquiv.symm H)
    (hα : ∀ X, W' (α.hom.app X)) (Ω : ∀ x, Kom (Mat_ (C x))) :
    IsRelabelled W' (complexOperation H fun c => Ω (finSigmaFinEquiv.symm c))
      (complexOperation G fun i => complexOperation (F i) fun j => Ω ⟨i, j⟩) := by
  let lf : ∀ i, LinearOrder (Fin (n i)) := fun i => inferInstance
  let lo : LinearOrder (Σ i, Fin (n i)) := sigmaLexOrder lf
  have s1 := isRelabelled_complexOperation_slotComp (W := V) finSigmaFinEquiv.symm
    (sigmaLexOrder_symm_lt finSigmaFinEquiv
      (fun i i' j j' hi => finSigmaFinEquiv_lt_of_fst_lt i i' j j' hi)
      fun i j j' hj => finSigmaFinEquiv_lt_of_snd_lt i j j' hj) hH hHW hV hC Ω
  have s2 := isRelabelled_complexOperation_of_iso
    (isSlotAdditive_sigmaComp (Equiv.refl (Σ i, Fin (n i))) hF hG)
    (isSlotAdditive_slotComp finSigmaFinEquiv.symm hH) α hα Ω
  have s3 := isRelabelled_complexOperation_sigmaComp (Equiv.refl (Σ i, Fin (n i)))
    (sigmaLexOrder_lt_of_lt lf) (fun i j j' => (sigmaLexOrder_lt_iff lf i j j').2) hF hG hGW hD Ω
  exact (s1.symm hW').trans ((s2.symm hW').trans s3)

end Subst

section Algebra

variable {E : ℕ → Type u} [∀ k, Category.{v} (E k)] [∀ k, Preadditive (E k)]
  {W : ∀ k, MorphismProperty (E k)} [∀ k, (W k).IsMultiplicative]

/-- **The formal complexes form a planar algebra up to relabelling.**  Let `IsOp D F` say that the
functor `F` is an operation of the planar arc diagram `D`.  Let every diagram have an operation, and
only one up to isomorphisms in the given classes, let radial diagrams act as identities, and let the
operations be compatible with placing diagrams into the holes of a diagram.  Then the operations
induce a planar algebra. -/
theorem exists_planarAlgebra_of_isRelabelled
    (hW : ∀ k {X Y : E k} (e : X ≅ Y), W k e.hom → W k e.inv)
    (hE : ∀ k (X : E k), ¬Limits.IsZero X)
    (IsOp : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
      PlanarArcDiagram (Fin d) ks k → ((∀ i, E (ks i)) ⥤ E k) → Prop)
    (hne : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k), ∃ F, IsOp D F)
    (hadd : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k}
      {F : (∀ i, E (ks i)) ⥤ E k}, IsOp D F → IsSlotAdditive F)
    (hmap : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k}
      {F : (∀ i, E (ks i)) ⥤ E k}, IsOp D F → ∀ (X Y : ∀ i, E (ks i)) (f : X ⟶ Y),
        (∀ i, W (ks i) (f i)) → W k (F.map f))
    (huniq : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k}
      {F F' : (∀ i, E (ks i)) ⥤ E k}, IsOp D F → IsOp D F' →
        ∃ α : F ≅ F', ∀ X, W k (α.hom.app X))
    (hradial : ∀ (k : ℕ) (D : PlanarArcDiagram (Fin 1) (fun _ => k) k),
      D.toArcDiagram = ArcDiagram.radial k → ∃ F, IsOp D F ∧
        ∃ α : F ≅ Pi.eval (fun _ => E k) default, ∀ X, W k (α.hom.app X))
    (hsubst : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
      (D' : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i))
      (D'' : PlanarArcDiagram (Fin (∑ i, e i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
      D.IsSubst D' finSigmaFinEquiv D'' → ∃ (G : (∀ i, E (ks i)) ⥤ E k)
        (F : ∀ i, (∀ j, E (ls i j)) ⥤ E (ks i))
        (H : (∀ c, E (ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)) ⥤ E k),
        IsOp D G ∧ (∀ i, IsOp (D' i) (F i)) ∧ IsOp D'' H ∧
        ∃ α : sigmaComp (C := fun x : Σ i, Fin (e i) => E (ls x.1 x.2)) (Equiv.refl _) F G ≅
          slotComp (C := fun x : Σ i, Fin (e i) => E (ls x.1 x.2)) finSigmaFinEquiv.symm H,
          ∀ X, W k (α.hom.app X)) :
    ∃ A : PlanarAlgebraB fun k => Quot (IsRelabelled (W k)),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (F : (∀ i, E (ks i)) ⥤ E k), IsOp D F → ∀ Ω : ∀ i, Kom (Mat_ (E (ks i))),
        A.op D (fun i => Quot.mk _ (Ω i)) = Quot.mk _ (complexOperation F Ω) := by
  let s : ∀ k, Setoid (Kom (Mat_ (E k))) := fun k =>
    ⟨IsRelabelled (W k), .refl, fun h => h.symm (hW k), .trans⟩
  have hout : ∀ {k : ℕ} (K : Kom (Mat_ (E k))),
      IsRelabelled (W k) (Quotient.mk (s k) K).out K := fun K => Quotient.mk_out (s := s _) K
  have hcongr : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k}
      {F F' : (∀ i, E (ks i)) ⥤ E k}, IsOp D F → IsOp D F' → ∀ {Ω Ω' : ∀ i, Kom (Mat_ (E (ks i)))},
      (∀ i, IsRelabelled (W (ks i)) (Ω i) (Ω' i)) →
      IsRelabelled (W k) (complexOperation F Ω) (complexOperation F' Ω') :=
    fun {d ks k D F F'} hF hF' {Ω Ω'} h => by
      obtain ⟨α, hα⟩ := huniq hF hF'
      exact (IsRelabelled.complexOperation (hadd hF) (hmap hF) (fun i => hE (ks i)) h).trans
        (isRelabelled_complexOperation_of_iso (hadd hF) (hadd hF') α hα Ω')
  choose op hop using @hne
  let A : PlanarAlgebraB fun k => Quotient (s k) :=
    { op := fun D x => Quotient.mk _ (complexOperation (op D) fun i => (x i).out)
      op_radial := fun k D h x => by
        obtain ⟨F, hF, α, hα⟩ := hradial k D h
        exact (Quotient.sound (s := s k) ((hcongr (hop D) hF fun _ => .refl _).trans
          ((isRelabelled_complexOperation_of_iso (hadd hF) isSlotAdditive_eval α hα _).trans
            ((isRelabelled_complexOperation_eval (hE k) x.out).symm (hW k))))).trans x.out_eq
      op_subst := fun {_ ks k} D {e ls} D' D'' h x => by
        obtain ⟨G, F, H, hG, hF, hH, α, hα⟩ := hsubst D D' D'' h
        have h1 := isRelabelled_complexOperation_finSigma
          (V := fun y : Σ i, Fin (e i) => W (ls y.1 y.2)) (W := fun i => W (ks i))
          (fun i => hadd (hF i)) (hadd hG) (hadd hH) (hmap hG) (hmap hH) (fun _ => hW _) (hW k)
          (fun _ => hE _) (fun _ => hE _) α hα fun y => (x y.1 y.2).out
        exact Quotient.sound (s := s k) ((hcongr (hop D'') hH fun _ => .refl _).trans (h1.trans
          (hcongr hG (hop D) fun i => (hcongr (hF i) (hop (D' i)) fun _ => .refl _).trans
            ((hout _).symm (hW _))))) }
  exact ⟨A, fun D F hF Ω => Quotient.sound (s := s _) (hcongr (hop D) hF fun i => hout (Ω i))⟩

end Algebra

end RefinedNotions
