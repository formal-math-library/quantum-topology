import Canon.Lemmas.CobordismProgram.HalfDualizable.Structure
import Canon.Lemmas.CobordismProgram.TwoObjectsMap
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.PathIsomorphisms

/-!
# Right adjoints and isomorphisms of their ends

A levelwise weak equivalence of 2-uple simplicial spaces preserves and reflects right adjoints.  In
a complete target every isomorphism is the start of an isomorphism of paths that ends at an
identity, and both ends of a path are levelwise weak equivalences.  So right adjoints may be
conjugated by isomorphisms of their ends, and half dualizability and Serre automorphisms read the
same in every symmetric monoidal structure induced by the `Γ`-object.

## Main results

* `CobordismProgram.isRightAdjointHom_map_iff`: levelwise weak equivalences.
* `CobordismProgram.isRightAdjointHom_conj_iso`: isomorphisms of the ends.
* `CobordismProgram.isSerreAutomorphism_iff_induced`,
  `CobordismProgram.isHalfDualizable_iff_induced`: the symmetric monoidal structure.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMap pathUple kanComplex_pathUple)

noncomputable section

namespace CobordismProgram

section Map

variable {Y Y' : NUpleSimplicialSpace.{0} (1 + 1)} (f : Y ⟶ Y')
  {a b : ((truncation 1 1).obj Y).Obj} {l l' : (((truncation 1 1).obj Y).homSpace a b).Obj}
  {r r' : (((truncation 1 1).obj Y).homSpace b a).Obj}

/-- A map of 2-uple simplicial spaces preserves right adjoints. -/
theorem IsRightAdjointArrow.map (h : IsRightAdjointArrow Y l r) :
    IsRightAdjointArrow Y' (objMap (homSpaceMap ((truncation 1 1).map f) a b) l)
      (objMap (homSpaceMap ((truncation 1 1).map f) b a) r) := by
  have e : ∀ p : Fin 2, objMap ((truncation 1 1).map f) (![a, b] p) =
      ![objMap ((truncation 1 1).map f) a, objMap ((truncation 1 1).map f) b] p :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  exact (congrArg₂ (AdmitsAdjoints.IsAdjointPair _) (twoObjectsMap_labelledArrow f e 0 1 l)
    (twoObjectsMap_labelledArrow f e 1 0 r)).mp (CobordismLow.DualLink.isAdjointPair_map _ h)

variable (kY : ∀ M, SSet.KanComplex (Y.obj M))

include kY

/-- A levelwise weak equivalence reflects right adjoints. -/
theorem IsRightAdjointArrow.of_map (kY' : ∀ M, SSet.KanComplex (Y'.obj M))
    (hf : ∀ M, IsWeakEquivalence (f.app M))
    (h : IsRightAdjointArrow Y' (objMap (homSpaceMap ((truncation 1 1).map f) a b) l)
      (objMap (homSpaceMap ((truncation 1 1).map f) b a) r)) : IsRightAdjointArrow Y l r := by
  have e : ∀ p : Fin 2, objMap ((truncation 1 1).map f) (![a, b] p) =
      ![objMap ((truncation 1 1).map f) a, objMap ((truncation 1 1).map f) b] p :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  exact Bridge.isAdjointPair_of_map _ (kanComplex_twoObjects kY _) (kanComplex_twoObjects kY' _)
    (isWeakEquivalence_twoObjectsMap f _ kY kY' hf)
    ((congrArg₂ (AdmitsAdjoints.IsAdjointPair _) (twoObjectsMap_labelledArrow f e 0 1 l)
      (twoObjectsMap_labelledArrow f e 1 0 r)).mpr h)

/-- Being a right adjoint only depends on the path components of the two arrows. -/
theorem IsRightAdjointArrow.of_π₀_eq (hl : SSet.π₀.mk l = SSet.π₀.mk l')
    (hr : SSet.π₀.mk r = SSet.π₀.mk r') (h : IsRightAdjointArrow Y l r) :
    IsRightAdjointArrow Y l' r' := by
  refine Bridge.isAdjointPair_of_π₀_eq (kanComplex_twoObjects kY _ _) ?_ ?_ h
  · exact (SSet.mapπ₀_mk _ l).symm.trans ((congrArg (SSet.mapπ₀ _) hl).trans (SSet.mapπ₀_mk _ l'))
  · exact (SSet.mapπ₀_mk _ r).symm.trans ((congrArg (SSet.mapπ₀ _) hr).trans (SSet.mapπ₀_mk _ r'))

/-- A levelwise weak equivalence preserves and reflects right adjoints in the homotopy
categories. -/
theorem isRightAdjointHom_map_iff (kY' : ∀ M, SSet.KanComplex (Y'.obj M))
    (hf : ∀ M, IsWeakEquivalence (f.app M))
    (hY : IsSegalSpace ((truncation 1 1).obj Y).zeroSlice)
    (hY' : IsSegalSpace ((truncation 1 1).obj Y').zeroSlice)
    {a b : hoCat ((truncation 1 1).obj Y)} (p : a ⟶ b) (q : b ⟶ a) :
    IsRightAdjointHom Y' ((hoCat.map ((truncation 1 1).map f)).map p)
      ((hoCat.map ((truncation 1 1).map f)).map q) ↔ IsRightAdjointHom Y p q := by
  constructor
  · rintro ⟨l', r', hl, hr, h⟩
    obtain ⟨l, rfl⟩ := hoCat.exists_homMk_eq hY (x := a.as) (y := b.as) p
    obtain ⟨r, rfl⟩ := hoCat.exists_homMk_eq hY (x := b.as) (y := a.as) q
    exact ⟨l, r, rfl, rfl, .of_map f kY kY' hf (h.of_π₀_eq kY'
      (hoCat.π₀_mk_eq_of_homMk_eq hY' (hl.trans (hoCat.map_map_homMk _ l)))
      (hoCat.π₀_mk_eq_of_homMk_eq hY' (hr.trans (hoCat.map_map_homMk _ r))))⟩
  · rintro ⟨l, r, rfl, rfl, h⟩
    exact ⟨_, _, (hoCat.map_map_homMk _ l).symm, (hoCat.map_map_homMk _ r).symm, h.map f⟩

end Map

section Conjugation

universe v v' u u'

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v'} D'] (E₀ E₁ : D ⥤ D')
  [E₀.Full] (R : ∀ {a b : D'}, (a ⟶ b) → (b ⟶ a) → Prop)
  (hR : ∀ {a b : D} (p : a ⟶ b) (q : b ⟶ a), R (E₀.map p) (E₀.map q) ↔ R (E₁.map p) (E₁.map q))

include hR

/-- Let a relation between opposite morphisms hold for the images under one functor exactly when it
holds for those under another.  It is stable under composition at the source with the images,
under the first functor, of isomorphisms that the second one carries to an identity. -/
theorem rel_map_hom_comp {γ δ β : D} (k : γ ≅ δ) (e : E₁.obj γ = E₁.obj δ)
    (hk : E₁.map k.hom = eqToHom e) {f : E₀.obj δ ⟶ E₀.obj β} {g : E₀.obj β ⟶ E₀.obj δ}
    (h : R f g) : R (E₀.map k.hom ≫ f) (g ≫ E₀.map k.inv) := by
  obtain ⟨φ, rfl⟩ := E₀.map_surjective f
  obtain ⟨ψ, rfl⟩ := E₀.map_surjective g
  have hk' : E₁.map k.inv = eqToHom e.symm := by
    rw [← IsIso.Iso.inv_hom, Functor.map_inv]
    simp [hk]
  have key : ∀ {u v w : D'} (e : u = v) {p : v ⟶ w} {q : w ⟶ v}, R p q →
      R (eqToHom e ≫ p) (q ≫ eqToHom e.symm) := by
    rintro _ _ _ rfl p q h
    simpa using h
  rw [← E₀.map_comp, ← E₀.map_comp, hR, E₁.map_comp, E₁.map_comp, hk, hk']
  exact key e ((hR φ ψ).1 h)

/-- The same at the target. -/
theorem rel_comp_map_hom {γ δ β : D} (k : γ ≅ δ) (e : E₁.obj γ = E₁.obj δ)
    (hk : E₁.map k.hom = eqToHom e) {f : E₀.obj β ⟶ E₀.obj γ} {g : E₀.obj γ ⟶ E₀.obj β}
    (h : R f g) : R (f ≫ E₀.map k.hom) (E₀.map k.inv ≫ g) := by
  refine rel_map_hom_comp E₀ E₁ (fun p q => R q p) (fun p q => hR q p) k.symm e.symm ?_ h
  rw [Iso.symm_hom, ← IsIso.Iso.inv_hom, Functor.map_inv]
  simp [hk]

end Conjugation

/-- **Isomorphisms of the ends.** In a 2-uple simplicial space whose truncation is complete right
adjoints may be conjugated by isomorphisms of their ends. -/
theorem isRightAdjointHom_conj_iso {X : NUpleSimplicialSpace.{0} 2}
    (kX : ∀ M, SSet.KanComplex (X.obj M))
    (hX : IsCompleteSegalSpace ((truncation 1 1).obj X).zeroSlice)
    {a b a' b' : hoCat ((truncation 1 1).obj X)} (i : a' ≅ a) (j : b ≅ b') {f : a ⟶ b} {g : b ⟶ a}
    (h : IsRightAdjointHom X f g) :
    IsRightAdjointHom X (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) := by
  let T := (truncation 1 1).obj X
  have kT : ∀ M, SSet.KanComplex (T.obj M) := fun _ => kX _
  let E (n : Fin 2) : hoCat (pathUple T) ⥤ hoCat T := hoCat.map (pathUple.ev T n)
  have := isEquivalence_hoCatMap_pathUple_ev kT hX.1
  have hE : ∀ n {a b : hoCat (pathUple T)} (p : a ⟶ b) (q : b ⟶ a),
      IsRightAdjointHom X ((E n).map p) ((E n).map q) ↔ IsRightAdjointHom (pathUple X) p q :=
    fun n {_ _} p q => isRightAdjointHom_map_iff (pathUple.ev X n) (kanComplex_pathUple kX) kX
      (fun M => have := kX M; isWeakEquivalence_pathSpace_ev (X.obj M) n)
      (isSegalSpace_pathUple kT hX.1) hX.1 p q
  have hR := fun {a b : hoCat (pathUple T)} (p : a ⟶ b) (q : b ⟶ a) =>
    (hE 0 p q).trans (hE 1 p q).symm
  have const : ∀ c : hoCat T, ∃ β, (E 0).obj β = c := fun c =>
    ⟨hoCat.mk (objMap (pathUple.const T) c.as), congrArg (fun t => hoCat.mk (objMap t c.as))
      (pathUple.const_ev T 0)⟩
  have left : ∀ {c c' d : hoCat T} (i : c' ≅ c) {p : c ⟶ d} {q : d ⟶ c},
      IsRightAdjointHom X p q → IsRightAdjointHom X (i.hom ≫ p) (q ≫ i.inv) := by
    intro c c' d i p q h
    obtain ⟨γ, δ, k, rfl, rfl, e, hk, hk'⟩ := exists_iso_pathUple kT hX i
    obtain ⟨β, rfl⟩ := const d
    obtain rfl : (E 0).mapIso k = i := by simpa using hk
    exact rel_map_hom_comp (E 0) (E 1) (IsRightAdjointHom X) hR k e hk' h
  have right : ∀ {c d d' : hoCat T} (j : d ≅ d') {p : c ⟶ d} {q : d ⟶ c},
      IsRightAdjointHom X p q → IsRightAdjointHom X (p ≫ j.hom) (j.inv ≫ q) := by
    intro c d d' j p q h
    obtain ⟨γ, δ, k, rfl, rfl, e, hk, hk'⟩ := exists_iso_pathUple kT hX j
    obtain ⟨β, rfl⟩ := const c
    obtain rfl : (E 0).mapIso k = j := by simpa using hk
    exact rel_comp_map_hom (E 0) (E 1) (IsRightAdjointHom X) hR k e hk' h
  simpa using left i (right j h)

/-- In a symmetric monoidal complete 2-fold Segal space right adjoints may be conjugated by
isomorphisms of their ends. -/
theorem IsSymmetricMonoidalComplete.isRightAdjointHom_conj_iso
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
    {a b a' b' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b')
    {f : a ⟶ b} {g : b ⟶ a} (h : IsRightAdjointHom (C.obj (1 : ℕ)) f g) :
    IsRightAdjointHom (C.obj (1 : ℕ)) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) :=
  CobordismProgram.isRightAdjointHom_conj_iso (fun _ => (hC.2 _).2.1 _)
    (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice
      ((isSymmetricMonoidalComplete_truncationOne hC).2 (1 : ℕ))) i j h

/-- In a symmetric monoidal complete 2-fold Segal space the Serre automorphisms of an object are the
same in every symmetric monoidal structure that the `Γ`-object induces on the homotopy category. -/
theorem isSerreAutomorphism_iff_induced {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C)
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj)
    (S : (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x) : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) ⟶
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsSerreAutomorphism hC x S ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S ▷ y) :=
  isSerreAutomorphism_iff_of_inducedComparisons hC
    (IsSymmetricMonoidalComplete.isRightAdjointHom_conj_iso hC) h x S

/-- In a symmetric monoidal complete 2-fold Segal space half dualizability reads the same in every
symmetric monoidal structure that the `Γ`-object induces on the homotopy category. -/
theorem isHalfDualizable_iff_induced {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C)
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) :=
  isHalfDualizable_iff_of_inducedComparisons hC
    (IsSymmetricMonoidalComplete.isRightAdjointHom_conj_iso hC) h x

end CobordismProgram
