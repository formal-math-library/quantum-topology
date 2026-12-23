/-
A collar and a split marked cube against the tube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarBesideSplit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.CollarIsotopy

/-!
# A collar beside a split marked cube, into the tube

The tube and the marked cube are equivalent pieces.  So composition with a collar map into the
tube given by rectilinear coordinates is, in the cube, a homotopy equivalence on plain split
cubes, and the morphisms of a split marked cube into the tube form a contractible space.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_comp_collarToTube`: the homotopy equivalence.
* `FieldTheoryResults.DefectTriple.contractibleSpace_splitCubeToTube`: the split component is no choice.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- A morphism with an inverse up to paths of morphisms composes to a homotopy equivalence. -/
theorem exists_homotopyEquiv_comp_of_joined {D : Type*} [Category D]
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {Y Z : D} (v : Y ⟶ Z)
    (w : Z ⟶ Y) (hvw : Joined (v ≫ w) (𝟙 Y)) (hwv : Joined (w ≫ v) (𝟙 Z)) (X : D) :
    ∃ E : ContinuousMap.HomotopyEquiv (X ⟶ Y) (X ⟶ Z), ∀ f, E.toFun f = f ≫ v := by
  let post : ∀ {A B : D}, (A ⟶ B) → C(X ⟶ A, X ⟶ B) := fun u =>
    ⟨fun f => f ≫ u, (hD _ _ _).comp (continuous_id.prodMk continuous_const)⟩
  have key : ∀ {A : D} (u : A ⟶ A), Joined u (𝟙 A) →
      (post u).Homotopic (ContinuousMap.id _) := fun u ⟨γ⟩ =>
    ⟨{ toFun := fun q => q.2 ≫ γ q.1
       continuous_toFun := (hD _ _ _).comp
         (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
       map_zero_left := fun f => congrArg (f ≫ ·) γ.source
       map_one_left := fun f => (congrArg (f ≫ ·) γ.target).trans (Category.comp_id f) }⟩
  refine ⟨⟨post v, post w, ?_, ?_⟩, fun _ => rfl⟩
  · rw [show (post w).comp (post v) = post (v ≫ w) from
      ContinuousMap.ext fun f => Category.assoc f v w]
    exact key _ hvw
  · rw [show (post v).comp (post w) = post (w ≫ v) from
      ContinuousMap.ext fun f => Category.assoc f w v]
    exact key _ hwv

/-- A morphism of one piece composes as one of formal unions. -/
theorem onePieceHom_comp {X Y Z : DefectPiece d n} (v : X ⟶ Y) (w : Y ⟶ Z) :
    onePieceHom (v ≫ w) = onePieceHom v ≫ onePieceHom w :=
  rfl

/-- Morphisms of pieces are continuously morphisms of formal unions. -/
theorem continuous_onePieceHom (X Y : DefectPiece d n) :
    Continuous (onePieceHom : (X ⟶ Y) → (onePiece X ⟶ onePiece Y)) :=
  Continuous.subtype_mk (continuous_pi fun _ =>
    (continuous_sigmaMk (σ := fun _ : Fin 1 => X ⟶ Y) (i := 0))) _

/-- Morphisms inverse up to paths stay so as morphisms of formal unions. -/
theorem joined_onePieceHom {X Y : DefectPiece d n} {v : X ⟶ Y} {w : Y ⟶ X}
    (hvw : Joined (v ≫ w) (𝟙 X)) : Joined (onePieceHom v ≫ onePieceHom w) (𝟙 (onePiece X)) := by
  rw [← onePieceHom_comp]
  have e : onePieceHom (𝟙 X) = 𝟙 (onePiece X) := Subtype.ext (funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rfl)
  exact e ▸ hvw.map (continuous_onePieceHom X X)

variable (h : d < n)

/-- Out of any union, composition with the tube in the cube is a homotopy equivalence. -/
theorem exists_homotopyEquiv_comp_tubeToCube (a : DefectUnion d n) :
    ∃ E : ContinuousMap.HomotopyEquiv (a ⟶ onePiece (tubePiece h))
        (a ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom (tubeToCube h) :=
  exists_homotopyEquiv_comp_of_joined
    (FormalUnion.continuous_comp (UA := DefectPiece.points d n) DefectPiece.continuous_comp)
    (onePieceHom (tubeToCube h)) (onePieceHom (cubeToTube h))
    (joined_onePieceHom (joined_tubeToCube_comp_cubeToTube h))
    (joined_onePieceHom (joined_cubeToTube_comp_tubeToCube h)) a

/-- **The morphisms of a split marked cube into the tube form a contractible space.** -/
theorem contractibleSpace_splitCubeToTube :
    ContractibleSpace (DefectPiece.cube d n true true ⟶ tubePiece h) := by
  have := contractibleSpace_markedOne d n
  let e : (DefectPiece.cube d n true true ⟶ DefectPiece.cube d n true false) ≃ₜ
      (markedOne d n ⟶ markedOne d n) :=
    { toFun := fun v => ⟨v.1, v.2.1, v.2.2.1⟩
      invFun := fun v => ⟨v.1, v.2.1, v.2.2, fun hf => absurd hf Bool.false_ne_true⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have : ContractibleSpace
      (DefectPiece.cube d n true true ⟶ DefectPiece.cube d n true false) := e.contractibleSpace
  obtain ⟨E, -⟩ := exists_homotopyEquiv_comp_of_joined DefectPiece.continuous_comp (tubeToCube h)
    (cubeToTube h) (joined_tubeToCube_comp_cubeToTube h) (joined_cubeToTube_comp_tubeToCube h)
    (DefectPiece.cube d n true true)
  exact E.contractibleSpace

/-- The collar in the cube through the tube is a homotopy equivalence on plain split cubes. -/
theorem exists_homotopyEquiv_comp_collarToTube (ρ : AtomMap d false true) (M : MarkedCubes d n)
    (hM : ∀ i, M.marked i = false) :
    ∃ E : ContinuousMap.HomotopyEquiv (splitCubes M ⟶ onePiece (DefectPiece.collarPiece h))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom (atomHom h false true ρ ≫ tubeToCube h) :=
  exists_homotopyEquiv_comp_collar (c := atomHom h false true ρ ≫ tubeToCube h)
    (exists_homotopyEquiv_collarToTube h ρ) M hM

end FieldTheoryResults.DefectTriple

end
