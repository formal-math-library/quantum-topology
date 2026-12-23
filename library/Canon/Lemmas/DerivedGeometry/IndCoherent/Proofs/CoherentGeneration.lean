import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyGenerators
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentSmall
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure

/-!
# Coherent sheaves generate quasi-coherent sheaves

Suppose the evaluations of quasi-coherent sheaves at finitely many affine open points have fully
faithful right adjoints that preserve coproducts, as in `CoherentSmall`, and the modules over
each point and those of them killed at others have compact generators.  Then quasi-coherent
sheaves have compact generators.  If moreover the modules over each affine open point have
compact generators that are coherent, as the algebra is when it is discrete and Noetherian, a
compact sheaf is coherent on every affine open, and so coherent.  So the coherent sheaves detect
zero objects and lie in no proper localising subcategory.

See more: Bondal–Van den Bergh, *Generators and representability of functors in commutative and
noncommutative geometry*, Theorem 3.1.1; Gaitsgory–Rozenblyum, *A study in derived algebraic
geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.isTriangulated_coherentValues`: coherent modules form a thick subcategory;
* `DerivedGeometry.Prestack.coherentValues_evaluation_of_compact`: compact sheaves are coherent
  on affine opens;
* `DerivedGeometry.Prestack.isZero_of_forall_coherent`: coherent sheaves detect zero objects;
* `DerivedGeometry.Prestack.prop_of_forall_coherent`: coherent sheaves generate.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
  InfinityFoundations InfinityCat
open scoped ZeroObject
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums prop_of_factorsFiniteSums)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

section Module

variable (v : (DGAlgebra k) _⦋0⦌)

/-- The modules over a vertex all of whose entries are coherent, in the homotopy category. -/
def coherentValues : ObjectProperty (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) :=
  fun X => ∀ a, ((tupleOf X.as.as.1.1).obj a).toDGModule.IsCoherent

variable {v}

/-- An object isomorphic to a coherent module is coherent. -/
theorem isClosedUnderIsomorphisms_coherentValues : (coherentValues v).IsClosedUnderIsomorphisms :=
  ⟨fun {X Y} e hX =>
    forall_tupleOf_of_retract (x := Y.as.as) (y := X.as.as) ⟨e.inv, e.hom, e.inv_hom_id⟩
      (fun M => M.IsCoherent) (fun g h hgh hN => hN.of_maps g h hgh) hX⟩

/-- A retract of a coherent module is coherent. -/
theorem isStableUnderRetracts_coherentValues : (coherentValues v).IsStableUnderRetracts :=
  ⟨fun {X Y} r hY => forall_tupleOf_of_retract (x := X.as.as) (y := Y.as.as) r
    (fun M => M.IsCoherent) (fun g h hgh hN => hN.of_maps g h hgh) hY⟩

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
  [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
    (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]

/-- **The coherent modules form a triangulated subcategory.** -/
theorem isTriangulated_coherentValues
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T) :
    (coherentValues v).IsTriangulated := by
  have hM := isStableCategory_underlying_modProj (v := v)
  have := hM.quasicategory
  have := isClosedUnderIsomorphisms_coherentValues (v := v)
  let P := coherentValues v
  -- in a triangle the two outer terms determine the third
  have key : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      T ∈ distTriang _ → (P T.obj₁ → P T.obj₂ → P T.obj₃) ∧
        (P T.obj₂ → P T.obj₃ → P T.obj₁) := fun T hT => by
    obtain ⟨D, hD, ⟨e⟩⟩ := (hdist T).1 hT
    have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
        D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
      refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
      fin_cases a <;> rfl
    have hz := (congrArg (IsZeroVertex _) (hv 0 1)).mpr hD.isZero_lower
    have iX : T.obj₁ ≅ hoObj ((cofiberShapeSquare D 2).app _ (unitSquareVertex 0 0)) :=
      Triangle.π₁.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 0 0).symm)
    have iS : T.obj₂ ≅ hoObj ((cofiberShapeSquare D 2).app _ (unitSquareVertex 1 0)) :=
      Triangle.π₂.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 0).symm)
    have iY : T.obj₃ ≅ hoObj ((cofiberShapeSquare D 2).app _ (unitSquareVertex 1 1)) :=
      Triangle.π₃.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 1).symm)
    exact ⟨fun h₁ h₂ => P.prop_of_iso iY.symm
        (isCoherent_of_isPushoutSquare_fibre (z := cofiberShapeSquare D 2) hz hD.isPushout_left
          (P.prop_of_iso iX h₁) (P.prop_of_iso iS h₂)),
      fun h₂ h₃ => P.prop_of_iso iX.symm
        (isCoherent_source_of_isPushoutSquare_fibre (z := cofiberShapeSquare D 2) hz
          hD.isPushout_left (P.prop_of_iso iS h₂) (P.prop_of_iso iY h₃))⟩
  obtain ⟨z, hz⟩ := hM.exists_zero
  have h0 : P.ContainsZero :=
    ⟨⟨hoObj z, isZero_hoObj_of_isZeroVertex hz,
      (homologyVanishes_and_isCoherent_of_isZeroVertex hz).2⟩⟩
  -- so it is closed under shifts
  have hsucc : ∀ X, P (X⟦(1 : ℤ)⟧) ↔ P X := fun X => by
    have hT := rot_of_distTriang _ (contractible_distinguished X)
    have h₀ : P (0 : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) :=
      P.prop_of_isZero (isZero_zero _)
    exact ⟨fun h => (key _ hT).2 h₀ h, fun h => (key _ hT).1 h h₀⟩
  have hshift : ∀ (n : ℤ) X, P X → P (X⟦n⟧) := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun X hX => P.prop_of_iso ((shiftFunctorZero _ ℤ).app X).symm hX
    | succ n ih =>
      exact fun X hX => P.prop_of_iso ((shiftFunctorAdd' _ (n : ℤ) 1 _ rfl).app X).symm
        ((hsucc _).2 (ih X hX))
    | pred n ih =>
      exact fun X hX => (hsucc _).1 (P.prop_of_iso
        ((shiftFunctorAdd' _ (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by omega)).app X) (ih X hX))
  have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX => hshift n X hX⟩⟩
  have : P.IsTriangulatedClosed₃ := .mk' fun T hT => (key T hT).1
  have : P.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  exact { exists_zero := h0.exists_zero }

end Module

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]

section Point

variable {p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  [HasShift (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}))]
  [CategoryTheory.IsTriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}))]

omit [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ] in
/-- A compact sheaf is coherent at an affine open point, if pushforward from it preserves
coproducts and the modules over it have coherent compact generators. -/
theorem coherentValues_evaluation_of_compact
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hp : IsAffineOpenPoint Z p.1.1)
    (φ : SuspensionIso (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {R : hoFunctor.obj (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh Z : SSet.{u + 1})}
    (adj : (hoFunctor.map (underlyingEvaluation Z p)).toFunctor ⊣ R) [R.Additive]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) R]
    (hgen : ∃ (γ : Type u) (G : γ → hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1})),
      (∀ a, factorsFiniteSums.{u} _ (G a) ∧ coherentValues _ (G a)) ∧
      ∀ b, (∀ (a : γ) (n : ℤ) (f : (G a)⟦n⟧ ⟶ b), f = 0) → IsZero b)
    {X : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hX : factorsFiniteSums.{u} _ X) :
    coherentValues _ ((hoFunctor.map (underlyingEvaluation Z p)).toFunctor.obj X) := by
  have := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hZ p hp
  have := locallySmall_underlying_modProj ((dgPoints.algebra Z).app _ p)
  have := isTriangulated_coherentValues φ hdist
  have := isClosedUnderIsomorphisms_coherentValues (v := (dgPoints.algebra Z).app _ p)
  have := isStableUnderRetracts_coherentValues (v := (dgPoints.algebra Z).app _ p)
  obtain ⟨γ, G, hG, hdet⟩ := hgen
  exact prop_of_factorsFiniteSums G (coherentValues _) (fun a => (hG a).1) (fun a => (hG a).2)
    hdet (factorsFiniteSums_obj adj hX)

end Point

omit [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))] in
/-- A compact sheaf is coherent, if it is coherent on each affine open and boundedness on all of
them is seen on those of some family. -/
theorem mem_coherentObjects_of_compact {κ : Type w} {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hloc : ∀ p, IsAffineOpenPoint Z p.1.1 → ∀ X, factorsFiniteSums.{u} _ X →
      coherentValues _ ((hoFunctor.map (underlyingEvaluation Z p)).toFunctor.obj X))
    (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1)
    (hbound : ∀ X, (∀ i, coherentValues _
        ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X)) →
      ∃ b c : ℤ, ∀ p, IsAffineOpenPoint Z p.1.1 → ∀ a, ∀ n : ℤ, n < b ∨ c < n →
        ((valueTuple Z X.as.as p).obj a).toDGModule.HomologyVanishes n)
    {X : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hX : factorsFiniteSums.{u} _ X) :
    X.as.as ∈ coherentObjects Z :=
  ⟨hbound X fun i => hloc (y i) (hy i) X hX, fun p hp a => (hloc p hp X hX a).2⟩

variable {κ : Type w} [Finite κ] {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  [∀ i, HasShift (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1})) ℤ]
  [∀ i, Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i, HasZeroObject (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i (n : ℤ), (shiftFunctor (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1})) n).Additive]
  [∀ i, Pretriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i, CategoryTheory.IsTriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i, HasCoproducts.{u} (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]
  [∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.CommShift ℤ]
  [∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.IsTriangulated]
  [CategoryTheory.IsTriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {r : ∀ i, hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Z : SSet.{u + 1})}
  [∀ i, (r i).Full] [∀ i, (r i).Faithful] [∀ i, (r i).CommShift ℤ] [∀ i, (r i).IsTriangulated]
  [∀ i, ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (r i)]
  (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor ⊣ r i)
  (hzero : ∀ X, (∀ i, IsZero ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X)) →
    IsZero X)
  (hcomm : ∀ i j X, IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj X) →
    IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj
      ((r i).obj ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X))))
  (hgen : ∀ i, ∃ (γ : Type u) (G : γ → hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1})),
    (∀ a, factorsFiniteSums.{u} _ (G a)) ∧
    ∀ b, (∀ (a : γ) (n : ℤ) (f : (G a)⟦n⟧ ⟶ b), f = 0) → IsZero b)
  (hker : ∀ (i : κ) (s : Finset κ), ∃ (β : Type u) (Q : β → hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1})),
    (∀ a, factorsFiniteSums.{u} _ (Q a)) ∧
    (∀ a, ∀ j ∈ s, IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj
      ((r i).obj (Q a)))) ∧
    ∀ b, (∀ j ∈ s, IsZero ((hoFunctor.map (underlyingEvaluation Z (y j))).toFunctor.obj
        ((r i).obj b))) →
      (∀ (a : β) (n : ℤ) (f : (Q a)⟦n⟧ ⟶ b), f = 0) → IsZero b)
  (hloc : ∀ p, IsAffineOpenPoint Z p.1.1 → ∀ X, factorsFiniteSums.{u} _ X →
    coherentValues _ ((hoFunctor.map (underlyingEvaluation Z p)).toFunctor.obj X))
  (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1)
  (hbound : ∀ X, (∀ i, coherentValues _
      ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X)) →
    ∃ b c : ℤ, ∀ p, IsAffineOpenPoint Z p.1.1 → ∀ a, ∀ n : ℤ, n < b ∨ c < n →
      ((valueTuple Z X.as.as p).obj a).toDGModule.HomologyVanishes n)

include adj hzero hcomm hgen hker hloc hy hbound

/-- **Coherent sheaves detect zero objects.** -/
theorem isZero_of_forall_coherent (Y : hoFunctor.obj (QCoh Z : SSet.{u + 1}))
    (hY : ∀ s ∈ coherentObjects Z, ∀ f : hoObj s ⟶ Y, f = 0) : IsZero Y := by
  have := fun i => locallySmall_underlying_modProj ((dgPoints.algebra Z).app _ (y i))
  obtain ⟨β, E, hE, hdet⟩ := exists_compact_generators_of_family adj hcomm hgen hker hzero
  exact hdet Y fun a n f => hY _ (mem_coherentObjects_of_compact hloc hy hbound
    ((factorsFiniteSums.{u} _).le_shift n _ (hE a))) f

/-- **Coherent sheaves generate**: a localising subcategory that contains them is everything. -/
theorem prop_of_forall_coherent (P : ObjectProperty (hoFunctor.obj (QCoh Z : SSet.{u + 1})))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hP : ∀ s ∈ coherentObjects Z, P (hoObj s)) (X : hoFunctor.obj (QCoh Z : SSet.{u + 1})) :
    P X := by
  have := locallySmall_qcoh_of_cover adj hzero hcomm
  have := fun i => locallySmall_underlying_modProj ((dgPoints.algebra Z).app _ (y i))
  obtain ⟨β, E, hE, hdet⟩ := exists_compact_generators_of_family adj hcomm hgen hker hzero
  refine CompactLocalizing.prop_of_compact_generators P E (fun a n J Y f => ?_)
    (fun a => hP _ (mem_coherentObjects_of_compact hloc hy hbound (hE a))) hdet X
  obtain ⟨s, hs⟩ := (factorsFiniteSums.{u} _).le_shift n _ (hE a) Y f
  refine ⟨s, hs.symm.trans ?_⟩
  rw [CompactThick.sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm

end Prestack

end DerivedGeometry

end
