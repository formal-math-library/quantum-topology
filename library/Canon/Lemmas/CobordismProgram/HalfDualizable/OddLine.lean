import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlusTarget
import Canon.Lemmas.CobordismProgram.HalfDualizable.OddLine.Tuples
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerveComplete

/-!
# The odd line

Among even and odd lines the odd one is its own dual, with invertible evaluation, and the Koszul
sign is its self-braiding.  So the circle made by any pairing of it is not the identity: its
dimension is `-1`.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.oddLine`: the object.
* `CobordismProgram.HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma`
* `CobordismProgram.HalfDualizableTarget.exists_exactPairing_oddLine_isIso_evaluation`
* `CobordismProgram.HalfDualizableTarget.circle_oddLine_ne_id`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram.HalfDualizableTarget

section Circle

variable {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D]

/-- An invertible pairing whose circle is the identity has trivial self-braiding. -/
theorem braiding_eq_id_of_circle {x y : D} (p : ExactPairing x y) [IsIso p.evaluation']
    [IsIso p.coevaluation'] (h : p.coevaluation' ≫ (β_ x y).hom ≫ p.evaluation' = 𝟙 (𝟙_ D)) :
    (β_ x x).hom = 𝟙 (x ⊗ x) := by
  have he : p.evaluation' ≫ p.coevaluation' = (β_ y x).hom := by
    rw [← cancel_epi (β_ x y).hom, SymmetricCategory.symmetry, ← cancel_epi p.coevaluation',
      reassoc_of% h, Category.comp_id]
  have hn := BraidedCategory.braiding_naturality_left p.coevaluation' x
  have hh := BraidedCategory.hexagon_reverse x y x
  rw [← he, Iso.inv_comp_eq, Iso.comp_inv_eq] at hh
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hh
  rw [hh, reassoc_of% p.evaluation_coevaluation', braiding_tensorUnit_left] at hn
  rw [Category.assoc, cancel_epi, cancel_epi] at hn
  have hy : (β_ x x).hom ▷ y = 𝟙 _ := by
    conv_rhs at hn => rw [← Category.comp_id (x ◁ p.coevaluation')]
    rw [cancel_epi, Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_comp_inv, Iso.hom_inv_id] at hn
    exact hn
  have hw := whisker_exchange (β_ x x).hom p.evaluation'
  rw [whiskerRight_tensor, hy, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    Category.id_comp] at hw
  have hu : (β_ x x).hom ▷ 𝟙_ D = 𝟙 _ := by
    rw [← cancel_epi ((x ⊗ x) ◁ p.evaluation'), Category.comp_id]
    exact hw
  exact (whiskerRight_iff _ _).1 (hu.trans (id_whiskerRight _ _).symm)

/-- A morphism that compares two values of a comparison out of a tensor product is the identity
when the two values agree. -/
theorem eq_id_of_tensor_app {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    {F G H : D ⥤ C} (τ : F.prod' G ⋙ tensor C ≅ H) {S' S : D} {X Q : C} (a' : X = F.obj S')
    (b' : X = G.obj S') (c' : H.obj S' = Q) (a : X = F.obj S) (b : X = G.obj S)
    (c : H.obj S = Q) {w : Q ⟶ Q}
    (n : (eqToHom (a'.symm.trans a) ⊗ₘ eqToHom (b'.symm.trans b)) ≫ τ.hom.app S =
      τ.hom.app S' ≫ eqToHom c' ≫ w ≫ eqToHom c.symm)
    (e : (eqToHom a' ⊗ₘ eqToHom b') ≫ τ.hom.app S' ≫ eqToHom c' =
      (eqToHom a ⊗ₘ eqToHom b) ≫ τ.hom.app S ≫ eqToHom c) : w = 𝟙 Q := by
  have k := congrArg (fun t => (eqToHom a' ⊗ₘ eqToHom b') ≫ t ≫ eqToHom c) n
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] at k
  rw [← e] at k
  rw [cancel_epi, cancel_epi] at k
  exact (cancel_epi (eqToHom c')).1 (k.symm.trans (Category.comp_id _).symm)

end Circle

/-- The target of lines is a symmetric monoidal complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_lineTupleGamma :
    IsSymmetricMonoidalComplete (lineTupleGamma ⋙ orderedNerve) :=
  ⟨isSymmetricMonoidal_lineTupleGamma, fun _ => isCompleteNFoldSegal_orderedNerve _⟩

/-- The odd line as a one-element tuple. -/
def oddTuple : LineTuple 1 := LineTuple.ofParities ![0, 1]

/-- Two odd lines. -/
def oddPair : LineTuple 2 := LineTuple.ofParities ![0, 1, 1]

/-- The tuples in the homotopy categories. -/
abbrev lineHoFunctor (m : ℕ) :
    LineTuple m ⥤ hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj m) :=
  orderedHoFunctor (LineTuple.ordered m)

/-- The functors of the diagram take products. -/
theorem lineHoFunctor_map_obj {m n : ℕ} (f : @Quiver.Hom SegalGamma _ m n) {c : LineTuple m}
    {d : LineTuple n} (h : c.push f.hom.toFun f.hom.map_point = d) :
    (hoCat.map (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).map f)).obj
        ((lineHoFunctor m).obj c) = (lineHoFunctor n).obj d :=
  (Functor.congr_obj (orderedHoFunctor_comp_map (lineTupleGamma.map f)) c).trans
    (congrArg (lineHoFunctor n).obj h)

/-- The images of morphisms of tuples. -/
theorem lineHoFunctor_map_map {m n : ℕ} (f : @Quiver.Hom SegalGamma _ m n) {c c' : LineTuple m}
    (u : c ⟶ c') {d d' : LineTuple n} (h : c.push f.hom.toFun f.hom.map_point = d)
    (h' : c'.push f.hom.toFun f.hom.map_point = d') (g : d ⟶ d')
    (hg : ∀ S, u.sign (ColourSet.preimage f.hom.toFun f.hom.map_point S) = g.sign S) :
    (hoCat.map (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).map f)).map
        ((lineHoFunctor m).map u) =
      eqToHom (lineHoFunctor_map_obj f h) ≫ (lineHoFunctor n).map g ≫
        eqToHom (lineHoFunctor_map_obj f h').symm := by
  subst h h'
  refine (Functor.congr_hom (orderedHoFunctor_comp_map (lineTupleGamma.map f)) u).trans ?_
  rw [show g = (lineTupleGamma.map f).functor.map u from
    LineTuple.Hom.ext (funext fun S => (hg S).symm)]
  rfl

instance (m : ℕ) : (lineHoFunctor m).Full :=
  (fun C => (inferInstance : (orderedHoFunctor C).Full)) (LineTuple.ordered m)

instance (m : ℕ) : (lineHoFunctor m).Faithful :=
  (fun C => (inferInstance : (orderedHoFunctor C).Faithful)) (LineTuple.ordered m)

/-- All morphisms between lines are invertible. -/
theorem isIso_lineHom
    {a b : hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ))} (f : a ⟶ b) :
    IsIso f := by
  obtain ⟨a, rfl⟩ := (orderedHoFunctor_obj_bijective (LineTuple.ordered 1)).2 a
  obtain ⟨b, rfl⟩ := (orderedHoFunctor_obj_bijective (LineTuple.ordered 1)).2 b
  obtain ⟨g, rfl⟩ := (lineHoFunctor 1).map_surjective f
  exact ((lineHoFunctor 1).mapIso (LineTuple.isoOfHom g)).isIso_hom

/-- The exchange of the two odd lines of a pair: the sign of their union is `-1`. -/
def oddSwap : oddPair.push (SegalGamma.ofFun (m' := 2) ![2, 1]).hom.toFun rfl ⟶ oddPair where
  sign S := if S.1 1 && S.1 2 then 1 else 0
  parity_eq := by decide +kernel
  sign_split := by
    unfold ColourSet.IsAdditiveUpTo
    decide +kernel

/-- The exchange on the union of the two odd lines. -/
def oddSwapUnion : oddPair.push (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl ⟶
    oddPair.push (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl where
  sign S := oddSwap.sign (ColourSet.preimage (SegalGamma.ofFun ![1, 1]).hom.toFun rfl S)
  parity_eq := rfl
  sign_split := by
    unfold ColourSet.IsAdditiveUpTo
    decide +kernel

/-- The exchange changes the sign of the union. -/
theorem oddSwapUnion_ne_id : oddSwapUnion ≠ 𝟙 _ := fun h =>
  absurd (congrArg (fun v => LineTuple.Hom.sign v (ColourSet.single 0)) h :
    oddSwap.sign (ColourSet.preimage (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl
      (ColourSet.single 0)) = 0) (by decide +kernel)

/-- The pushes of the pair. -/
theorem push_oddPair :
    (∀ β : Fin 2, oddPair.push (n := 1) (SegalGamma.segalMorphism 2 β).hom.toFun
        (SegalGamma.segalMorphism 2 β).hom.map_point = oddTuple) ∧
      (∀ β : Fin 2, (oddPair.push (SegalGamma.ofFun (m' := 2) ![2, 1]).hom.toFun rfl).push (n := 1)
        (SegalGamma.segalMorphism 2 β).hom.toFun
        (SegalGamma.segalMorphism 2 β).hom.map_point = oddTuple) ∧
      (oddPair.push (SegalGamma.ofFun (m' := 2) ![2, 1]).hom.toFun rfl).push (n := 1)
        (SegalGamma.ofFun ![1, 1]).hom.toFun rfl =
      oddPair.push (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl := by
  refine ⟨fun β => ?_, fun β => ?_, ?_⟩
  all_goals apply LineTuple.ext
  · revert β; decide +kernel
  · revert β; decide +kernel
  · revert β; decide +kernel
  · revert β; decide +kernel
  · decide +kernel
  · decide +kernel

/-- The odd line as an object of the target. -/
def oddLine : ((lineTupleGamma ⋙ orderedNerve).obj (1 : ℕ)).Obj :=
  (((lineTupleGamma ⋙ orderedNerve).obj (1 : ℕ)).map (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)))).app (op ⦋0⦌)
    ((lineHoFunctor 1).obj oddTuple).as

/-- In the homotopy category of the truncation the odd line is its tuple. -/
theorem mk_oddLine :
    hoCat.mk ((((lineTupleGamma ⋙ orderedNerve).obj (1 : ℕ)).map
      (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) oddLine) =
      (lineHoFunctor 1).obj oddTuple :=
  congrArg hoCat.mk (relabel_objects ((lineTupleGamma ⋙ orderedNerve).obj (1 : ℕ))
    ((lineHoFunctor 1).obj oddTuple).as)

section Monoidal

variable [MonoidalCategory (hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))]
  (h : InducedComparisons ((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1))

include h

/-- The square of the odd line is the unit. -/
theorem nonempty_square_oddTuple :
    Nonempty ((lineHoFunctor 1).obj oddTuple ⊗ (lineHoFunctor 1).obj oddTuple ≅ 𝟙_ _) := by
  let c₀ : LineTuple 0 := LineTuple.ofParities 0
  have hp : (oddPair.push (n := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun rfl).parity =
      (c₀.push (n := 1) (SegalGamma.unitHom (1 : ℕ)).hom.toFun
        (SegalGamma.unitHom (1 : ℕ)).hom.map_point).parity := by decide +kernel
  obtain ⟨g, -⟩ := LineTuple.exists_hom hp 0
  exact ⟨(eqToIso (lineHoFunctor_map_obj _ (push_oddPair.1 0)).symm ⊗ᵢ
      eqToIso (lineHoFunctor_map_obj _ (push_oddPair.1 1)).symm) ≪≫
    h.tensorIso.app ((lineHoFunctor 2).obj oddPair) ≪≫
    eqToIso (lineHoFunctor_map_obj (SegalGamma.ofFun ![1, 1]) rfl) ≪≫
    (lineHoFunctor 1).mapIso (LineTuple.isoOfHom g) ≪≫
    eqToIso (lineHoFunctor_map_obj _ rfl).symm ≪≫
    (h.unitIso.app ((lineHoFunctor 0).obj c₀)).symm⟩

/-- **The self-braiding of the odd line is the sign.** -/
theorem braiding_oddTuple_ne_id :
    (β_ ((lineHoFunctor 1).obj oddTuple) ((lineHoFunctor 1).obj oddTuple)).hom ≠ 𝟙 _ := by
  intro hβ
  obtain ⟨h₀, h₁, hfold⟩ := push_oddPair
  let swap : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![2, 1]
  let fold : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1]
  have n := h.tensorIso.hom.naturality ((lineHoFunctor 2).map oddSwap)
  let A := (lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1
  change ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map _ ⊗ₘ
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map _) ≫ _ =
      _ ≫ (hoCat.map (A.map fold)).map _ at n
  rw [lineHoFunctor_map_map (SegalGamma.segalMorphism 2 0) oddSwap (h₁ 0) (h₀ 0) (𝟙 _)
      (by decide +kernel),
    lineHoFunctor_map_map (SegalGamma.segalMorphism 2 1) oddSwap (h₁ 1) (h₀ 1) (𝟙 _)
      (by decide +kernel),
    lineHoFunctor_map_map fold oddSwap hfold rfl oddSwapUnion fun _ => rfl] at n
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans] at n
  have hb := braiding_of_eq (lineHoFunctor_map_obj _ (h₀ 0)).symm
    (lineHoFunctor_map_obj _ (h₀ 1)).symm (lineHoFunctor_map_obj fold rfl).symm _ _
    (h.braiding_eq ((lineHoFunctor 2).obj oddPair))
  rw [hβ, Category.id_comp] at hb
  simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom, Iso.app_hom,
    Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_trans,
    tensorHom_comp_tensorHom_assoc] at hb
  exact oddSwapUnion_ne_id ((lineHoFunctor 1).map_injective
    ((eq_id_of_tensor_app h.tensorIso (lineHoFunctor_map_obj _ (h₁ 0)).symm
      (lineHoFunctor_map_obj _ (h₁ 1)).symm (lineHoFunctor_map_obj fold hfold)
      (lineHoFunctor_map_obj _ (h₀ 0)).symm (lineHoFunctor_map_obj _ (h₀ 1)).symm
      (lineHoFunctor_map_obj fold rfl) n
      ((tensor_app_of_eq h.tensorIso (lineHoFunctor_map_obj swap rfl).symm _ _ _ _ _ _).trans
        hb)).trans ((lineHoFunctor 1).map_id _).symm))

end Monoidal

/-- **The odd line has a dual with invertible evaluation.** -/
theorem exists_exactPairing_oddLine_isIso_evaluation :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      isSymmetricMonoidal_lineTupleGamma)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      isSymmetricMonoidal_lineTupleGamma)).2
    let x' : hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk ((((lineTupleGamma ⋙ orderedNerve).obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) oddLine)
    ∃ (y : hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))
      (p : ExactPairing x' y), IsIso p.evaluation' := by
  let hA := isSymmetricMonoidal_truncationOne isSymmetricMonoidal_lineTupleGamma
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  intro x'
  obtain ⟨i⟩ := nonempty_square_oddTuple h
  have hx : x' = (lineHoFunctor 1).obj oddTuple := mk_oddLine
  obtain ⟨p, -, hp⟩ := ExactPairing.exists_of_tensorIso (X := x') (Y := x') (hx ▸ i.symm) (hx ▸ i)
  exact ⟨x', p, hp⟩

/-- **The dimension of the odd line is not `1`.**  For every dual the coevaluation followed by
the braiding and the evaluation is not the identity of the unit. -/
theorem circle_oddLine_ne_id :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      isSymmetricMonoidal_lineTupleGamma)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne
      isSymmetricMonoidal_lineTupleGamma)).2
    let x' : hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk ((((lineTupleGamma ⋙ orderedNerve).obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) oddLine)
    ∀ (y : hoCat (((lineTupleGamma ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)))
      (p : ExactPairing x' y),
      p.coevaluation' ≫ (β_ x' y).hom ≫ p.evaluation' ≠ 𝟙 _ := by
  let hA := isSymmetricMonoidal_truncationOne isSymmetricMonoidal_lineTupleGamma
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  intro x' y p hc
  have hx : x' = (lineHoFunctor 1).obj oddTuple := mk_oddLine
  have := isIso_lineHom p.evaluation'
  have := isIso_lineHom p.coevaluation'
  have hb := braiding_eq_id_of_circle p hc
  rw [hx] at hb
  exact braiding_oddTuple_ne_id h hb

end CobordismProgram.HalfDualizableTarget

end
