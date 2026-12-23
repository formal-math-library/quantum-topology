/-
Tests of the operations with duals of a defect theory.
-/
import Canon.DefectTQFT.Gray.DualEvaluation
import Canon.DefectTQFT.Gray.DualPresentation.Sanity
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.Examples.Plane.Theory
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevComp
import Canon.Lemmas.DefectTQFT.Gray.DualsOfPieces
import Canon.Lemmas.DefectTQFT.Gray.NoSurfaces
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.DualPresentationIndependence
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Canon.Lemmas.DefectTQFT.Gray.Slide.HalfTurn
import Canon.Lemmas.FurtherTheory.DefectColours.Values
import Canon.Lemmas.FurtherTheory.DefectTQFT.DualBalls
import Mathlib.Tactic.NormNum

/-!
The duals of cells and the values on the balls of the duals. Two presentations give the same
operations up to linear isomorphisms of the spaces of 3-morphisms, whatever spheres and balls they
choose. For a braided theory the operations form a linear Gray category with duals; in particular
evaluation and coevaluation obey both Zorro moves. For the constant theory the evaluations,
coevaluations and triangulators are the scalar one. In the theory that colours the lines the
evaluation of a line is the canonical pairing of the colours at the two feet of its arch.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace DefectTQFT.DualEvaluationSanity

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} (P : DualPresentation A) {k : Type v}
  [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal] {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The dual of a 1-morphism is the list read backwards with flipped orientations. -/
theorem sharp_letters :
    ((P.dualOperations Z).sharp f).letters = (f.letters.map fun x => (x.1, -x.2)).reverse :=
  rfl

/-- The dual of a single surface is the same surface with the opposite orientation. -/
theorem sharp_single (x : D.Label 2 × ℤˣ) :
    ((P.dualOperations Z).sharp (SurfaceWord.single (D := A.data) x)).letters = [(x.1, -x.2)] :=
  rfl

/-- The 3-morphisms are those of the Gray operations for the diagrams with folds. -/
theorem toGrayOperations_eq :
    (P.dualOperations Z).toGrayOperations = P.toPresentation.cellOperations Z :=
  rfl

/-- The dual of one line is one line with the same label and the opposite orientation. -/
theorem dagger_line (s : Step FoldedLabel f g) (v : LineVertex s.src s.tgt)
    (h : s.gen = .inl (.inl v)) :
    StepSequence.gens (G := FoldedLabel)
        ((P.dualOperations Z).dagger (StepSequence.single s)) =
      [⟨(s.start, s.finish), s.tgt, s.src, .inl (.inr v)⟩] := by
  change StepSequence.gens (FoldedSequence.dagger (StepSequence.single s)) = _
  simp [FoldedSequence.dagger, StepSequence.single, StepSequence.comp, StepSequence.gens,
    Step.dagger, FoldedLabel.dagger, h]

/-- The fold of a single surface is one bend, born from the empty word. -/
theorem fold_single (x : D.Label 2 × ℤˣ) :
    (StepSequence.gens (G := FoldedLabel)
        ((P.dualOperations Z).fold (SurfaceWord.single (D := A.data) x))).map
        (fun e => (e.2.1.letters, e.2.2.1.letters)) = [([], [(x.1, -x.2), x])] :=
  rfl

/-- The evaluation is the value on the arch, a vector on the sphere of `X` followed by its dagger
below and the identity above. -/
theorem ev_eq (X : FoldedSequence f g) :
    (P.dualOperations Z).ev X = Z.map (P.evBall X).toHom (ε Z (1 : k)) :=
  rfl

/-- The coevaluation is the value on the valley. -/
theorem coev_eq (X : FoldedSequence f g) :
    (P.dualOperations Z).coev X = Z.map (P.coevBall X).toHom (ε Z (1 : k)) :=
  rfl

/-- The triangulator is the value on the straightening ball, from the Z to the straight
surfaces. -/
theorem triangulator_eq :
    (P.dualOperations Z).triangulator f = Z.map (P.triangulatorBall f).toHom (ε Z (1 : k)) :=
  rfl

/-- The structure does not depend on the balls of the duals: two presentations with the same
spheres and balls of compositions give the same evaluations, coevaluations and triangulators. -/
theorem dualOperations_independent (P' : DualPresentation A)
    (h : P'.toPresentation = P.toPresentation) : P'.dualOperations Z = P.dualOperations Z := by
  obtain ⟨p, e, he, c, hc, t, ht⟩ := P
  obtain ⟨p', e', he', c', hc', t', ht'⟩ := P'
  change p' = p at h
  subst h
  let P₀ : DualPresentation A := ⟨p', e, @he, c, @hc, t, @ht⟩
  unfold DualPresentation.dualOperations
  dsimp only
  congr 1
  · funext a b f g X
    exact congrArg (TensorValue.vec Z) (DualPresentationSanity.evBall_unique P₀ X (he' X))
  · funext a b f g X
    exact congrArg (TensorValue.vec Z) (DualPresentationSanity.coevBall_unique P₀ X (hc' X))
  · funext a b f
    exact congrArg (TensorValue.vec Z)
      (DualPresentationSanity.straighteningBall_unique P₀ f (ht' f))

/-- The maps `e` between the spaces of 3-morphisms of the structure of `Z` for `P` and of that of
`Z'` for `P'` carry each operation of the first to that of the second. With the identity on the
cells of dimension below three they are a functor of Gray categories with duals. -/
structure IsFunctor (P P' : DualPresentation A) (Z Z' : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Monoidal] [Z'.Monoidal]
    (e : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g),
      Z.obj (P.sphere X Y) →ₗ[k] Z'.obj (P'.sphere X Y)) : Prop where
  id₃ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    e X X ((P.dualOperations Z).id₃ X) = (P'.dualOperations Z').id₃ X
  comp₃ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : FoldedSequence f g)
    (φ : Z.obj (P.sphere X Y)) (ψ : Z.obj (P.sphere Y W)),
    e X W ((P.dualOperations Z).comp₃ φ ψ) = (P'.dualOperations Z').comp₃ (e X Y φ) (e Y W ψ)
  hcomp₃ : ∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : FoldedSequence f g)
    (Y Y' : FoldedSequence g h) (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
    e (X.comp Y) (X'.comp Y') ((P.dualOperations Z).hcomp₃ φ ψ) =
      (P'.dualOperations Z').hcomp₃ (e X X' φ) (e Y Y' ψ)
  box₃ : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X X' : FoldedSequence f f') (Y Y' : FoldedSequence g g')
    (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
    e (X.box Y) (X'.box Y') ((P.dualOperations Z).box₃ φ ψ) =
      (P'.dualOperations Z').box₃ (e X X' φ) (e Y Y' ψ)
  tensorator : ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X : FoldedSequence f f') (Y : FoldedSequence g g'),
    e _ _ ((P.dualOperations Z).tensorator X Y) = (P'.dualOperations Z').tensorator X Y
  ev : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    e _ _ ((P.dualOperations Z).ev X) = (P'.dualOperations Z').ev X
  coev : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
    e _ _ ((P.dualOperations Z).coev X) = (P'.dualOperations Z').coev X
  triangulator : ∀ {a b : A.data.D3} (f : SurfaceWord A.data a b),
    e _ _ ((P.dualOperations Z).triangulator f) = (P'.dualOperations Z').triangulator f

/-- The structure does not depend on the choice of spheres and balls: the choices form a direct
system of isomorphisms between their spheres, and every theory carries the operations of each
choice along them to those of the others. -/
theorem exists_directSystem (A : AdjacencyReading D) :
    ∃ t : ∀ (P P' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g), P.sphere X Y ≅ P'.sphere X Y,
      (∀ (P : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g), (t P P X Y).hom = 𝟙 (P.sphere X Y)) ∧
      (∀ (P P' P'' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
        (X Y : FoldedSequence f g),
        (t P P' X Y).hom ≫ (t P' P'' X Y).hom = (t P P'' X Y).hom) ∧
      ∀ (P P' : DualPresentation A) {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
        [Z.Monoidal], IsFunctor P P' Z Z fun X Y => (Z.map (t P P' X Y).hom).hom := by
  obtain ⟨t, ht, hid, hcomp⟩ := FurtherTheory.DualBalls.exists_transitions A
  have hlt : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  refine ⟨t, hid, hcomp, fun P P' k _ Z _ => ?_⟩
  exact
    { id₃ := fun X => (TensorValue.vec_comp Z _ _).symm.trans (congrArg (TensorValue.vec Z)
        (P.toPresentation.idBall_comp_transfer _ hlt X (ht ..)))
      comp₃ := fun X Y W φ ψ => TensorValue.map_bilin_eq Z
        (P.toPresentation.vcomp_comp_transfer _ hlt X Y W (ht ..) (ht ..) (ht ..)) φ ψ
      hcomp₃ := fun X X' Y Y' φ ψ => TensorValue.map_bilin_eq Z
        (P.toPresentation.hcomp_comp_transfer _ hlt X X' Y Y' (ht ..) (ht ..) (ht ..)) φ ψ
      box₃ := fun X X' Y Y' φ ψ => TensorValue.map_bilin_eq Z
        (P.toPresentation.box_comp_transfer _ hlt X X' Y Y' (ht ..) (ht ..) (ht ..)) φ ψ
      tensorator := fun X Y => (TensorValue.vec_comp Z _ _).symm.trans
        (congrArg (TensorValue.vec Z) (P.toPresentation.crossing_comp_transfer _ hlt X Y (ht ..)))
      ev := fun X => (TensorValue.vec_comp Z _ _).symm.trans (congrArg (TensorValue.vec Z)
        ((FurtherTheory.DualBalls.evBall_determined P X).2 P' _ (ht ..)))
      coev := fun X => (TensorValue.vec_comp Z _ _).symm.trans (congrArg (TensorValue.vec Z)
        ((FurtherTheory.DualBalls.coevBall_determined P X).2 P' _ (ht ..)))
      triangulator := fun f => (TensorValue.vec_comp Z _ _).symm.trans
        (congrArg (TensorValue.vec Z)
          ((FurtherTheory.DualBalls.triangulatorBall_determined P f).2 P' _ (ht ..))) }

section Functoriality

variable {Z} {Z' : DefectObj D ⥤ ModuleCat.{v} k} [Z'.Monoidal] (η : Z ⟶ Z')
  [NatTrans.IsMonoidal η]

omit [Z.Monoidal] [Z'.Monoidal] [NatTrans.IsMonoidal η] in
theorem app_map {M N : DefectObj D} (β : M ⟶ N) (x : Z.obj M) :
    η.app N (Z.map β x) = Z'.map β (η.app M x) :=
  congrArg (fun q => q x) (η.naturality β)

theorem app_vec {N : DefectObj D} (β : 𝟙_ (DefectObj D) ⟶ N) :
    η.app N (TensorValue.vec Z β) = TensorValue.vec Z' β :=
  (app_map η β _).trans (congrArg (Z'.map β)
    (congrArg (fun q => q (1 : k)) (NatTrans.IsMonoidal.unit (τ := η))))

theorem app_bilin {M M' N : DefectObj D} (β : M ⊗ M' ⟶ N) (x : Z.obj M) (y : Z.obj M') :
    η.app N (TensorValue.bilin Z β x y) = TensorValue.bilin Z' β (η.app M x) (η.app M' y) :=
  (app_map η β _).trans (congrArg (Z'.map β)
    (congrArg (fun q => q (x ⊗ₜ[k] y)) (NatTrans.IsMonoidal.tensor (τ := η) M M')))

/-- The structure is functorial in the theory: a monoidal transformation `η : Z ⟶ Z'` gives, by its
values on the spheres, a functor of Gray categories with duals. -/
theorem isFunctor_app : IsFunctor P P Z Z' fun X Y => (η.app (P.sphere X Y)).hom where
  id₃ _ := app_vec η _
  comp₃ _ _ _ φ ψ := app_bilin η _ φ ψ
  hcomp₃ _ _ _ _ φ ψ := app_bilin η _ φ ψ
  box₃ _ _ _ _ φ ψ := app_bilin η _ φ ψ
  tensorator _ _ := app_vec η _
  ev _ := app_vec η _
  coev _ := app_vec η _
  triangulator _ := app_vec η _

end Functoriality

/-- The operations of a braided theory are those of a linear Gray category with duals: every
dagger is a strictly pivotal adjoint with the given evaluation and coevaluation, and the folds and
triangulators obey the axioms of duals. -/
theorem isLinearGrayCategoryWithDuals (T : DefectObj D ⥤ ModuleCat.{v} k) [T.Braided] :
    (P.dualOperations T).IsLinearGrayCategoryWithDuals :=
  P.isLinearGrayCategoryWithDuals_of (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph)
    (fun X Y => P.coevBall_comp X Y) (fun hB _ _ _ _ X Y => P.isTurnedShell_mate hB X Y) T

/-- The Gray product of two 2-morphisms is the composite of its two whiskerings, the front factor
first. -/
theorem box₂_eq {c : A.data.D3} {p q : SurfaceWord A.data b c} (X : FoldedSequence f g)
    (Y : FoldedSequence p q) :
    (P.dualOperations Z).box₂ X Y =
      (P.dualOperations Z).comp₂ ((P.dualOperations Z).box₂ X ((P.dualOperations Z).id₂ p))
        ((P.dualOperations Z).box₂ ((P.dualOperations Z).id₂ g) Y) :=
  StepSequence.box_eq X Y

/-- The 3-morphisms from an identity 2-morphism to itself form a commutative algebra, on which
horizontal and vertical composition agree. -/
theorem end_id_comm (T : DefectObj D ⥤ ModuleCat.{v} k) [T.Braided]
    (φ ψ : T.obj (P.sphere (StepSequence.nil (f := f)) .nil)) :
    (P.dualOperations T).hcomp₃ φ ψ = (P.dualOperations T).comp₃ φ ψ ∧
      (P.dualOperations T).comp₃ φ ψ = (P.dualOperations T).comp₃ ψ φ := by
  let O := P.dualOperations T
  have h := (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph).operations (Z := T)
  let i := O.id₃ (StepSequence.nil (f := f))
  have hl : ∀ χ : T.obj (P.sphere (StepSequence.nil (f := f)) .nil), O.hcomp₃ i χ = χ :=
    fun χ => eq_of_heq (h.id_hcomp₃ χ)
  have hr : ∀ χ : T.obj (P.sphere (StepSequence.nil (f := f)) .nil), O.hcomp₃ χ i = χ :=
    fun χ => eq_of_heq (h.hcomp₃_id χ)
  have h₁ : O.hcomp₃ φ ψ = O.comp₃ φ ψ :=
    (congrArg₂ (fun x y => O.hcomp₃ x y) (h.comp₃_id φ).symm (h.id_comp₃ ψ).symm).trans
      ((h.interchange φ i i ψ).trans (congrArg₂ (fun x y => O.comp₃ x y) (hr φ) (hl ψ)))
  exact ⟨h₁, h₁.symm.trans
    ((congrArg₂ (fun x y => O.hcomp₃ x y) (h.id_comp₃ φ).symm (h.comp₃_id ψ).symm).trans
      ((h.interchange i φ ψ i).trans (congrArg₂ (fun x y => O.comp₃ x y) (hl ψ) (hr φ))))⟩

section NoSurfaces

variable [IsEmpty (D.Label 2)]

/-- Without surface labels there are only the identity 1-morphisms. -/
theorem hom₁_of_isEmpty : (Nonempty ((P.dualOperations Z).Hom₁ a b) ↔ a = b) ∧
    Subsingleton ((P.dualOperations Z).Hom₁ a b) := by
  have key : ∀ g : SurfaceWord A.data a b, g.letters = [] := fun g =>
    List.eq_nil_iff_forall_not_mem.2 fun x _ => isEmptyElim (α := D.Label 2) x.1
  refine ⟨⟨fun ⟨g⟩ => ?_, ?_⟩, ⟨fun g g' => SurfaceWord.ext' ((key g).trans (key g').symm)⟩⟩
  · have := g.isChain
    rwa [key g] at this
  · rintro rfl
    exact ⟨SurfaceWord.id a⟩

/-- Without surface labels the 2-morphisms from an identity to itself are the finite sequences of
lines alone in the bulk. -/
theorem hom₂_of_isEmpty : Function.Bijective (StepSequence.ofList :
    List (FoldedLabel (SurfaceWord.id (D := A.data) a) (SurfaceWord.id a)) →
      (P.dualOperations Z).Hom₂ (SurfaceWord.id a) (SurfaceWord.id a)) :=
  have : IsEmpty A.data.D2 := inferInstanceAs (IsEmpty (D.Label 2))
  StepSequence.ofList_bijective

end NoSurfaces

/-- The vector of a ball with rewritten ends is the rewritten vector. -/
theorem vec_castBall (B : GrayBordisms (DefectObj D)) {a b : B.Obj} {f g : B.Hom₁ a b}
    {X Y X' Y' : B.Hom₂ f g} (hX : X = X') (hY : Y = Y')
    (u : 𝟙_ (DefectObj D) ⟶ B.sphere X Y) :
    TensorValue.vec Z (B.castBall hX hY u) =
      cast (congrArg (fun S => (Z.obj S : Type v)) (congrArg₂ B.sphere hX hY))
        (TensorValue.vec Z u) := by
  subst hX hY
  simp [GrayBordisms.castBall]

/-- The Zorro move: a coevaluation beside `X` followed by an evaluation beside `X` is the identity
of `X`, after reassociating and dropping the identity 2-morphisms. -/
theorem zorro_move (X : FoldedSequence f g)
    (e : StepSequence.comp (StepSequence.comp X (FoldedSequence.dagger X)) X =
      StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X))
    (e₀ : StepSequence.comp X .nil = X) (e₁ : StepSequence.comp .nil X = X) :
    cast (congrArg₂ (P.dualOperations Z).Hom₃ e₀ e₁)
      ((P.dualOperations Z).comp₃
        ((P.dualOperations Z).hcomp₃ ((P.dualOperations Z).id₃ X) ((P.dualOperations Z).coev X))
        (cast (congrArg₂ (P.dualOperations Z).Hom₃ e rfl)
          ((P.dualOperations Z).hcomp₃ ((P.dualOperations Z).ev X)
            ((P.dualOperations Z).id₃ X)))) = (P.dualOperations Z).id₃ X := by
  let B := P.dualGrayBordisms.toGrayBordisms
  refine Eq.trans (congrArg (cast _) ?_) ((vec_castBall Z B e₀ e₁ _).symm.trans
    (congrArg (TensorValue.vec Z) (P.zigzag_eq X e e₀ e₁)))
  exact (congrArg₂ (fun u v => TensorValue.bilin Z B.vcomp u v) (TensorValue.bilin_vec_vec Z _ _ _)
    ((congrArg (cast _) (TensorValue.bilin_vec_vec Z _ _ _)).trans
      (vec_castBall Z B e rfl _).symm)).trans (TensorValue.bilin_vec_vec Z _ _ _)

/-- The other Zorro move, of the dagger. -/
theorem zorro_move_dagger (X : FoldedSequence f g)
    (e : StepSequence.comp (FoldedSequence.dagger X)
        (StepSequence.comp X (FoldedSequence.dagger X)) =
      StepSequence.comp (StepSequence.comp (FoldedSequence.dagger X) X) (FoldedSequence.dagger X))
    (e₀ : StepSequence.comp .nil (FoldedSequence.dagger X) = FoldedSequence.dagger X)
    (e₁ : StepSequence.comp (FoldedSequence.dagger X) .nil = FoldedSequence.dagger X) :
    cast (congrArg₂ (P.dualOperations Z).Hom₃ e₀ e₁)
      ((P.dualOperations Z).comp₃
        ((P.dualOperations Z).hcomp₃ ((P.dualOperations Z).coev X)
          ((P.dualOperations Z).id₃ ((P.dualOperations Z).dagger X)))
        (cast (congrArg₂ (P.dualOperations Z).Hom₃ e rfl)
          ((P.dualOperations Z).hcomp₃ ((P.dualOperations Z).id₃ ((P.dualOperations Z).dagger X))
            ((P.dualOperations Z).ev X)))) =
      (P.dualOperations Z).id₃ ((P.dualOperations Z).dagger X) := by
  let B := P.dualGrayBordisms.toGrayBordisms
  refine Eq.trans (congrArg (cast _) ?_) ((vec_castBall Z B e₀ e₁ _).symm.trans
    (congrArg (TensorValue.vec Z) (P.zigzag_dagger_eq X e e₀ e₁)))
  exact (congrArg₂ (fun u v => TensorValue.bilin Z B.vcomp u v) (TensorValue.bilin_vec_vec Z _ _ _)
    ((congrArg (cast _) (TensorValue.bilin_vec_vec Z _ _ _)).trans
      (vec_castBall Z B e rfl _).symm)).trans (TensorValue.bilin_vec_vec Z _ _ _)

/-- The triangulator of a unit is the identity. -/
theorem triangulator_id (a : A.data.D3) :
    (P.dualOperations Z).triangulator (SurfaceWord.id (D := A.data) a) =
      (P.dualOperations Z).id₃ (FoldedSequence.straight (SurfaceWord.id (D := A.data) a)) :=
  congrArg (TensorValue.vec Z) (DualPresentationSanity.triangulatorBall_id P a)

/-- The triangulator is invertible: what pulls the Z straight can be undone. -/
theorem triangulator_invertible (f : SurfaceWord A.data a b) :
    ∃ φ : (P.dualOperations Z).Hom₃ ((P.dualOperations Z).straight f)
        ((P.dualOperations Z).zorro f),
      (P.dualOperations Z).comp₃ ((P.dualOperations Z).triangulator f) φ =
          (P.dualOperations Z).id₃ ((P.dualOperations Z).zorro f) ∧
        (P.dualOperations Z).comp₃ φ ((P.dualOperations Z).triangulator f) =
          (P.dualOperations Z).id₃ ((P.dualOperations Z).straight f) := by
  obtain ⟨t, -, ht, ht'⟩ := (DualPresentation.isCell_triangulator (P := P) f).exists_inverse
    (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph)
  exact ⟨TensorValue.vec Z t,
    (TensorValue.bilin_vec_vec Z _ _ _).trans (congrArg (TensorValue.vec Z) ht),
    (TensorValue.bilin_vec_vec Z _ _ _).trans (congrArg (TensorValue.vec Z) ht')⟩

/-- The Gray product of two identities is an identity. -/
theorem box₃_id {c : A.data.D3} {p q : SurfaceWord A.data b c} (X : FoldedSequence f g)
    (Y : FoldedSequence p q) :
    (P.dualOperations Z).box₃ ((P.dualOperations Z).id₃ X) ((P.dualOperations Z).id₃ Y) =
      (P.dualOperations Z).id₃ ((P.dualOperations Z).box₂ X Y) :=
  (TensorValue.bilin_vec_vec Z _ _ _).trans (congrArg (TensorValue.vec Z)
    ((P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph).box_idBall X Y))

/-- Sharp is an involution that reverses composites and fixes units, and the fold of a unit is
straight. -/
theorem sharp_laws {a b c : A.data.D3} (f : SurfaceWord A.data a b)
    (g : SurfaceWord A.data b c) :
    (P.dualOperations Z).sharp ((P.dualOperations Z).sharp f) = f ∧
      (P.dualOperations Z).sharp (f.comp g) =
        SurfaceWord.comp ((P.dualOperations Z).sharp g) ((P.dualOperations Z).sharp f) ∧
      (P.dualOperations Z).sharp (SurfaceWord.id (D := A.data) a) = SurfaceWord.id a ∧
      (P.dualOperations Z).fold (SurfaceWord.id (D := A.data) a) = StepSequence.nil :=
  ⟨SurfaceWord.reverse_reverse f, SurfaceWord.reverse_comp f g, rfl, rfl⟩

/-- Turning a cell round twice gives it back. -/
theorem dagger_twice {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (X : FoldedSequence f g) :
    (P.dualOperations Z).dagger ((P.dualOperations Z).dagger X) = X :=
  FoldedSequence.dagger_dagger X

/-- In the constant theory evaluation and coevaluation are the scalar one. -/
theorem constant_ev_coev (X : FoldedSequence f g) :
    (P.dualOperations (ConstantTheory.theory D k)).ev X = (1 : k) ∧
      (P.dualOperations (ConstantTheory.theory D k)).coev X = (1 : k) :=
  ⟨ConstantTheory.map_ε (P.evBall X).toHom, ConstantTheory.map_ε (P.coevBall X).toHom⟩

/-- In the constant theory the triangulator is the scalar one. -/
theorem constant_triangulator :
    (P.dualOperations (ConstantTheory.theory D k)).triangulator f = (1 : k) :=
  ConstantTheory.map_ε (P.triangulatorBall f).toHom

/-- In the constant theory the tensorator is the scalar one. -/
theorem constant_tensorator {c : A.data.D3} {p q : SurfaceWord A.data b c}
    (X : FoldedSequence f g) (Y : FoldedSequence p q) :
    (P.dualOperations (ConstantTheory.theory D k)).tensorator X Y = (1 : k) :=
  ConstantTheory.map_ε (P.crossing X Y).toHom

/-- An example: the constant theory on the defects with one wall gives a linear Gray category
with duals whose evaluation of an empty diagram is not zero. -/
theorem exists_example : ∃ (A : AdjacencyReading SingleWall.wall) (P : DualPresentation A),
    (P.dualOperations (ConstantTheory.theory SingleWall.wall ℚ)).IsLinearGrayCategoryWithDuals ∧
      ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        (P.dualOperations (ConstantTheory.theory SingleWall.wall ℚ)).ev X ≠ (0 : ℚ) := by
  obtain ⟨A, -, -⟩ := SingleWall.exists_reading
  obtain ⟨P⟩ := nonempty_dualPresentation A
  refine ⟨A, P, isLinearGrayCategoryWithDuals P (ConstantTheory.theory SingleWall.wall ℚ),
    fun X h => ?_⟩
  exact one_ne_zero (α := ℚ) ((constant_ev_coev (k := ℚ) P X).1.symm.trans h)

theorem gens_copy
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {f g f' g' : SurfaceWord A.data a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    (X.copy hf hg).gens = X.gens := by
  subst hf; subst hg; rfl

/-- The straight cell has no step. -/
theorem straight_gens :
    StepSequence.gens (G := FoldedLabel) ((P.dualOperations Z).straight f) = [] :=
  (gens_copy (G := FoldedLabel) (StepSequence.nil (f := f.comp (SurfaceWord.id b))) rfl
    f.comp_id).trans rfl

theorem copy_heq
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {f g f' g' : SurfaceWord A.data a b} (X : StepSequence G f g) (hf : f = f') (hg : g = g') :
    HEq (X.copy hf hg) X := by
  subst hf; subst hg; rfl

/-- The triangulator goes from the Z to the identity 2-morphism of `f`. -/
theorem straight_heq_id :
    HEq ((P.dualOperations Z).straight f) ((P.dualOperations Z).id₂ f) :=
  (copy_heq (G := FoldedLabel) (StepSequence.nil (f := f.comp (SurfaceWord.id b))) rfl
    f.comp_id).trans (congr_arg_heq (fun w => StepSequence.nil (f := w)) f.comp_id)

/-- Zorro's Z of a single surface has two bends, one opened and one closed. -/
theorem zorro_single (x : D.Label 2 × ℤˣ) :
    (StepSequence.gens (G := FoldedLabel)
      ((P.dualOperations Z).zorro (SurfaceWord.single (D := A.data) x))).map
        (fun e => (e.2.1.letters.length, e.2.2.1.letters.length)) = [(0, 2), (2, 0)] := by
  obtain ⟨l, s⟩ := x
  rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

/-- The operations are there for all defect data: source, target and folding maps can be read off
the spheres of the data, for every such reading there is a choice of spheres and balls, and with any
braided theory its operations are those of a linear Gray category with duals. -/
theorem exists_choice (D : DefectData.{u} 3) :
    Nonempty (AdjacencyReading D) ∧ ∀ A : AdjacencyReading D, ∃ P : DualPresentation A,
      ∀ {k : Type v} [Field k] (T : DefectObj D ⥤ ModuleCat.{v} k) [T.Braided],
        (P.dualOperations T).IsLinearGrayCategoryWithDuals := by
  refine ⟨exists_adjacencyReading D, fun A => ?_⟩
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact ⟨P, fun T _ => isLinearGrayCategoryWithDuals P T⟩

/-- The evaluation is the value on any ball with the picture of the arch on the sphere of the
operations, whether chosen in `P` or not. -/
theorem ev_eq_of_isBall (X : FoldedSequence f g)
    {W : DefectBordism (DefectObj.empty D) (P.sphere (X.comp (FoldedSequence.dagger X)) .nil)}
    (hW : W.IsBall (evMark X) ![1, 1, 1] (P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil)) :
    (P.dualOperations Z).ev X = Z.map W.toHom (ε Z (1 : k)) :=
  (congrArg (TensorValue.vec Z) (DualPresentationSanity.evBall_unique P X hW)).symm

/-- So is the coevaluation on any valley. -/
theorem coev_eq_of_isBall (X : FoldedSequence f g)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere .nil (StepSequence.comp (FoldedSequence.dagger X) X))}
    (hW : W.IsBall (coevMark X) ![1, 1, 1]
      (P.sphereChart .nil (StepSequence.comp (FoldedSequence.dagger X) X))) :
    (P.dualOperations Z).coev X = Z.map W.toHom (ε Z (1 : k)) :=
  (congrArg (TensorValue.vec Z) (DualPresentationSanity.coevBall_unique P X hW)).symm

/-- So is the triangulator on any straightening ball. -/
theorem triangulator_eq_of_isBall (f : SurfaceWord A.data a b)
    {W : DefectBordism (DefectObj.empty D)
      (P.sphere (FoldedSequence.zorro f) (FoldedSequence.straight f))}
    (hW : W.IsStraighteningBall f
      (P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f))) :
    (P.dualOperations Z).triangulator f = Z.map W.toHom (ε Z (1 : k)) :=
  (congrArg (TensorValue.vec Z) (DualPresentationSanity.straighteningBall_unique P f hW)).symm

omit [Z.Monoidal] in
/-- Each choice stands for the limit: for a system of isomorphisms between the spheres of the
choices a family of vectors, one on the sphere of each choice, that the system carries to one
another is the same as its member at any one choice. -/
theorem limit_bijective
    (t : ∀ (P P' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
      (X Y : FoldedSequence f g), P.sphere X Y ≅ P'.sphere X Y)
    (hid : ∀ (P : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
      (X Y : FoldedSequence f g), (t P P X Y).hom = 𝟙 (P.sphere X Y))
    (hcomp : ∀ (P P' P'' : DualPresentation A) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
      (X Y : FoldedSequence f g), (t P P' X Y).hom ≫ (t P' P'' X Y).hom = (t P P'' X Y).hom)
    (X Y : FoldedSequence f g) :
    Function.Bijective fun v : {v : ∀ Q : DualPresentation A, Z.obj (Q.sphere X Y) //
        ∀ Q Q', Z.map (t Q Q' X Y).hom (v Q) = v Q'} => v.1 P := by
  refine ⟨fun v w h => Subtype.ext (funext fun Q => ?_), fun x => ?_⟩
  · rw [← v.2 P Q, ← w.2 P Q]
    exact congrArg (Z.map (t P Q X Y).hom) h
  · refine ⟨⟨fun Q => Z.map (t P Q X Y).hom x, fun Q Q' => ?_⟩, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun m => Z.map m x) (hcomp P Q Q' X Y)
    · show Z.map (t P P X Y).hom x = x
      rw [hid P X Y, CategoryTheory.Functor.map_id]
      rfl

section Colours

open ColourModel FurtherTheory.DefectColours Set StratifiedComplex TensorValue

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} (P : DualPresentation A)
  {a b : D.Label 3} {f g : SurfaceWord A.data a b}

theorem lt_two_stackMark {L : Fin 4 → Type u} (s t : L 2 → L 3) (c : L 3)
    (l : List ((L 2 × ℤˣ) × ℝ)) (x : ℝ) : 1 < ((stackMark s t c l x).stratum.1 : ℕ) := by
  simp only [stackMark]
  split <;> simp [Mark.stratum]

/-- The only low strata of the arch over one step are at the height of its tip and at the distance
of its middle. -/
theorem arch_low (s : Step FoldedLabel f g) (q : Fin 3 → ℝ)
    (h : ((evMark (StepSequence.single s) q).stratum.1 : ℕ) ≤ 1) :
    q 0 = BendPicturesSanity.tipHeight s ∧ |2 * q 1 - 1| + innerClamp q 2 = 1 / 2 := by
  have key : ∀ x y, ((StepSequence.single s).drawing FoldedLabel.glyph x y).stratum.1.val ≤ 1 →
      x = BendPicturesSanity.tipHeight s ∧ y = 1 / 2 := by
    intro x y hxy
    rw [BendPicturesSanity.single_drawing] at hxy
    simp only [Step.drawing] at hxy
    split_ifs at hxy with h₁ h₂
    · exact ⟨h₁.2, by linarith [h₁.1]⟩
    · exact absurd hxy (not_le.2 (lt_two_stackMark _ _ _ _ _))
    · exact absurd hxy (not_le.2 (lt_two_stackMark _ _ _ _ _))
  refine key _ _ ?_
  simp only [evMark, archMark] at h
  split_ifs at h with hy
  · exact h
  · revert h
    cases (StepSequence.single s).drawing FoldedLabel.glyph (q 0)
      (|2 * q 1 - 1| + innerClamp q 2) <;> exact id

/-- Where the middle of a line passes, the arch shows the line. -/
theorem arch_line (s : Step FoldedLabel f g) {X : D.Label 1} {σ : ℤˣ}
    (hl : FoldedLabel.glyph s.gen = .line X σ) (y z : ℝ)
    (h : |2 * y - 1| + max 0 (min 1 (2 * z - 1 / 2)) = 1 / 2) :
    (evMark (StepSequence.single s) ![BendPicturesSanity.tipHeight s, y, z]).stratum =
      ⟨1, X⟩ := by
  have h' : |2 * y - 1| + innerClamp ![BendPicturesSanity.tipHeight s, y, z] 2 = 1 / 2 := by
    simpa [innerClamp, innerCoord] using h
  simp only [evMark, archMark, Matrix.cons_val_zero, Matrix.cons_val_one, h',
    BendPicturesSanity.drawing_single_tip, hl]
  split_ifs <;> rfl

/-- The path along the arch from one foot of the line to the other. -/
def archY (t : ℝ) : ℝ :=
  max (1 / 4) (min (3 / 4) t)

/-- The height along that path. -/
def archZ (t : ℝ) : ℝ :=
  1 / 4 + (1 / 2 - |2 * archY t - 1|) / 2 - max 0 (1 / 4 - t) - max 0 (t - 3 / 4)

theorem arch_path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |2 * archY t - 1| + max 0 (min 1 (2 * archZ t - 1 / 2)) = 1 / 2 ∧
      archY t ∈ Icc (0 : ℝ) 1 ∧ archZ t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ht0, ht1⟩ := ht
  simp only [archZ, archY, mem_Icc]
  rcases le_total t (1 / 4) with h | h
  · rw [max_eq_left (min_le_of_right_le h), max_eq_right (by linarith : (0 : ℝ) ≤ 1 / 4 - t),
      max_eq_left (by linarith : t - 3 / 4 ≤ 0)]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  rcases le_total t (3 / 4) with h' | h'
  · rw [min_eq_right h', max_eq_right h, max_eq_left (by linarith : 1 / 4 - t ≤ 0),
      max_eq_left (by linarith : t - 3 / 4 ≤ 0)]
    have h₁ : |2 * t - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h₂ := abs_nonneg (2 * t - 1)
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    exact ⟨by ring, ⟨ht0, ht1⟩, by linarith, by linarith⟩
  · rw [min_eq_left h', max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
      max_eq_left (by linarith : 1 / 4 - t ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) ≤ t - 3 / 4)]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Every point of the arch over a line is on that path. -/
theorem exists_arch_param {y z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (h : |2 * y - 1| + max 0 (min 1 (2 * z - 1 / 2)) = 1 / 2) :
    ∃ t ∈ Icc (0 : ℝ) 1, archY t = y ∧ archZ t = z := by
  have h₁ := abs_nonneg (2 * y - 1)
  rcases le_total z (1 / 4) with hz' | hz'
  · rw [max_eq_left (min_le_of_right_le (by linarith)), add_zero] at h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
    · refine ⟨1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
      have hy : archY (1 - z) = 3 / 4 := by
        rw [archY, min_eq_left (by linarith), max_eq_right (by norm_num)]
      rw [archZ, hy, max_eq_left (by linarith), max_eq_right (by linarith)]
      norm_num
      constructor <;> linarith
    · refine ⟨z, hz, ?_⟩
      have hy : archY z = 1 / 4 := by
        rw [archY, max_eq_left (min_le_of_right_le hz')]
      rw [archZ, hy, max_eq_right (by linarith), max_eq_left (by linarith)]
      norm_num
      linarith
  · have hlt : 2 * z - 1 / 2 ≤ 1 := by
      by_contra hgt
      rw [min_eq_left (not_le.1 hgt).le, max_eq_right zero_le_one] at h
      linarith
    rw [min_eq_right hlt, max_eq_right (by linarith)] at h
    obtain ⟨h₂, h₃⟩ := abs_le.1 (show |2 * y - 1| ≤ 1 / 2 by linarith)
    have hy : archY y = y := by
      rw [archY, min_eq_right (by linarith), max_eq_right (by linarith)]
    refine ⟨y, ⟨by linarith, by linarith⟩, hy, ?_⟩
    rw [archZ, hy, max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

/-- A point of the realisation whose simplex is one vertex is that vertex. -/
theorem eq_single_of_support {n c : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c}
    (x : K.Space) {v : ℕ} (h : K.support x.1 = {v}) : x.1 = Pi.single v 1 := by
  funext w
  rcases eq_or_ne w v with rfl | hw
  · have := sum_eq_one K x (s := {w}) (h ▸ Finset.filter_subset _ _) (subset_of_eq h)
    rw [Finset.sum_singleton] at this
    rw [this, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hw]
    exact eq_zero_of_support_subset x (subset_of_eq h) (by simpa using hw)

/-- The height of the tip is strictly between the bottom and the top. -/
theorem tipHeight_mem (s : Step FoldedLabel f g) :
    BendPicturesSanity.tipHeight s ∈ Ioo (0 : ℝ) 1 := by
  have h : ((s.left.letters.length : ℕ) : ℝ) + 1 <
      (s.left.letters.length + 1 + s.right.letters.length : ℕ) + 1 := by
    exact_mod_cast (by omega)
  have hN := (by positivity : (0 : ℝ) <
    (s.left.letters.length + 1 + s.right.letters.length : ℕ) + 1)
  have h₁ := (div_lt_one hN).2 h
  have h₂ : 0 < ((s.left.letters.length : ℕ) + 1 : ℝ) /
    ((s.left.letters.length + 1 + s.right.letters.length : ℕ) + 1) := by positivity
  constructor <;> unfold BendPicturesSanity.tipHeight slot <;> linarith

/-- On the boundary of the cube the arch over one step has its low strata at two feet only. -/
theorem arch_feet (s : Step FoldedLabel f g) {q : Fin 3 → ℝ} (hq : q ∈ cubeBoundary)
    (h : ((evMark (StepSequence.single s) q).stratum.1 : ℕ) ≤ 1) :
    q = ![BendPicturesSanity.tipHeight s, 1 / 4, 0] ∨
      q = ![BendPicturesSanity.tipHeight s, 3 / 4, 0] := by
  obtain ⟨h0, h1⟩ := arch_low s q h
  have ht := tipHeight_mem s
  have hc : 0 ≤ innerClamp q 2 := le_max_left _ _
  have ha := abs_nonneg (2 * q 1 - 1)
  have h2 : q 2 = 0 := by
    obtain ⟨-, i, hi⟩ := hq
    fin_cases i
    · rcases hi with hi | hi <;> simp only [Fin.zero_eta] at hi <;> linarith [ht.1, ht.2]
    · rcases hi with hi | hi <;> simp only [Fin.mk_one] at hi <;> norm_num [hi] at h1 <;> linarith
    · rcases hi with hi | hi
      · exact hi
      · simp only [Fin.reduceFinMk] at hi
        norm_num [innerClamp, innerCoord, hi] at h1
        linarith
  have hin : innerClamp q 2 = 0 := by simp [innerClamp, innerCoord, h2]
  rw [hin, add_zero] at h1
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h1 with h1 | h1
  · right
    funext i
    fin_cases i <;> simp [h0, h2]
    linarith
  · left
    funext i
    fin_cases i <;> simp [h0, h2]
    linarith

/-- The theory that colours the lines by the elements of a finite set gives the sphere of a line
next to its dagger the functions of two colours, one for each foot of the arch, and the evaluation
of the line is the canonical pairing: one if the two colours agree and zero otherwise. -/
theorem colour_ev_line {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type} [Field K]
    (s : Step FoldedLabel f g) {l : D.Label 1} {σ : ℤˣ}
    (hl : FoldedLabel.glyph s.gen = .line l σ) :
    let X := StepSequence.single (G := FoldedLabel) s
    let S := P.sphere (X.comp (FoldedSequence.dagger X)) .nil
    ∃ v v' : ℕ, v ≠ v' ∧ (∀ u, IsLow S.complex {u} ↔ u = v ∨ u = v') ∧
      ∀ θ : State S Γ, open Classical in
        coeff (N := S) ((P.dualOperations (colours D Γ K)).ev X) θ =
          if θ.toFun v = θ.toFun v' then 1 else 0 := by
  intro X S
  let W := P.evBall X
  obtain ⟨φ, -⟩ := P.evBall_isBall X
  set ψ := P.sphereChart (X.comp (FoldedSequence.dagger X)) .nil
  have htip := Ioo_subset_Icc_self (tipHeight_mem s)
  -- the feet of the line on the sphere
  have foot : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 → |2 * y - 1| = 1 / 2 →
      ∃ v : ℕ, IsLow S.complex {v} ∧ ∀ x : S.complex.Space,
        (ψ.toHomeomorph x).1 = ![BendPicturesSanity.tipHeight s, y, 0] ↔ x.1 = Pi.single v 1 := by
    intro y hy habs
    let q : Fin 3 → ℝ := ![BendPicturesSanity.tipHeight s, y, 0]
    have hq : q ∈ cubeBoundary := ⟨fun i => by fin_cases i <;> simp [q] <;>
      first | exact htip | exact hy, 2, .inl rfl⟩
    set x := ψ.toHomeomorph.symm ⟨q, hq⟩
    have hx : (ψ.toHomeomorph x).1 = q := by simp [x]
    have hlab : S.complex.labelAt x = some ⟨1, l⟩ := by
      rw [ψ.labelAt_eq, hx, ← eqOn_evMark X hq]
      exact congrArg some (arch_line s hl y 0 (by rw [habs]; norm_num))
    have hlow : IsLow S.complex (S.complex.support x.1) := ⟨_, hlab, le_rfl⟩
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_isLow hlow
    have hxv := eq_single_of_support x hv
    refine ⟨v, hv ▸ hlow, fun x' => ⟨fun hx' => ?_, fun hx' => ?_⟩⟩
    · rw [ψ.toHomeomorph.injective (Subtype.ext (hx'.trans hx.symm)), hxv]
    · rw [Subtype.ext (hx'.trans hxv.symm), hx]
  obtain ⟨v, hv, hvq⟩ := foot (1 / 4) (by constructor <;> norm_num) (by norm_num)
  obtain ⟨v', hv', hvq'⟩ := foot (3 / 4) (by constructor <;> norm_num) (by norm_num)
  have hne : v ≠ v' := by
    rintro rfl
    have := congrFun (((hvq (vertexPoint hv.mem_vertices)).2 rfl).symm.trans ((hvq' _).2 rfl)) 1
    norm_num at this
  have hall : ∀ u, IsLow S.complex {u} ↔ u = v ∨ u = v' := by
    refine fun u => ⟨fun hu => ?_, by rintro (rfl | rfl) <;> assumption⟩
    set x := vertexPoint hu.mem_vertices
    obtain ⟨o, ho, ho1⟩ := hu
    have hlab : S.complex.labelAt x = some o := (congrArg _ (support_vertexPoint _)).trans ho
    have hst : ((evMark X (ψ.toHomeomorph x).1).stratum.1 : ℕ) ≤ 1 := by
      rw [ψ.labelAt_eq, ← eqOn_evMark X (ψ.toHomeomorph x).2] at hlab
      rwa [Option.some.inj hlab]
    have hsingle : ∀ {w : ℕ}, x.1 = Pi.single w 1 → u = w := fun {w} h => by
      by_contra huw
      have h' : (1 : ℝ) = Pi.single (M := fun _ => ℝ) w 1 u := by
        rw [← h]
        exact (Pi.single_eq_same (M := fun _ => ℝ) u 1).symm
      rw [Pi.single_eq_of_ne huw] at h'
      exact one_ne_zero h'
    exact (arch_feet s (ψ.toHomeomorph x).2 hst).imp (fun h => hsingle ((hvq x).1 h))
      fun h => hsingle ((hvq' x).1 h)
  -- colours are constant along the arch
  let γ : unitInterval → W.complex.Space := fun t => φ.toHomeomorph.symm
    ⟨![BendPicturesSanity.tipHeight s, archY t, archZ t],
      DualPresentationSanity.mem_box htip (arch_path t.2).2.1 (arch_path t.2).2.2⟩
  have hγ : Continuous γ := φ.toHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i <;> simp [archY, archZ] <;> fun_prop) _)
  have hlowγ : ∀ t, IsLow W.complex (W.complex.support (γ t).1) := fun t => by
    refine ⟨⟨1, l⟩, ?_, le_rfl⟩
    show W.complex.labelAt (γ t) = _
    rw [φ.labelAt_eq]
    simp only [γ, Homeomorph.apply_symm_apply]
    exact congrArg some (arch_line s hl _ _ (arch_path t.2).1)
  have hcover : ∀ r : W.complex.Space, IsLow W.complex (W.complex.support r.1) →
      ∃ t, r = γ t := by
    rintro r ⟨o, ho, ho1⟩
    have hst : ((evMark X (φ.toHomeomorph r).1).stratum.1 : ℕ) ≤ 1 := by
      have : some (evMark X (φ.toHomeomorph r).1).stratum = some o :=
        (φ.labelAt_eq r).symm.trans ho
      rwa [Option.some.inj this]
    obtain ⟨h0, hm⟩ := arch_low s _ hst
    obtain ⟨t, ht, hty, htz⟩ := exists_arch_param (by
      have := (φ.toHomeomorph r).2.1 2
      simpa using this) hm
    refine ⟨⟨t, ht⟩, φ.toHomeomorph.injective (Subtype.ext (funext fun i => ?_))⟩
    simp only [γ, Homeomorph.apply_symm_apply]
    fin_cases i <;> simp [h0, hty, htz]
  have hagree : ∀ (c : Colouring W.complex Γ) {u u' : ℕ}, IsLow W.complex {u} →
      IsLow W.complex {u'} → c.toFun u = c.toFun u' := by
    intro c
    have hconst : IsLocallyConstant fun t => c.valueAt (γ t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
        (hγ.continuousAt.eventually (c.eventually_valueAt_eq _)).mono fun u hu => hu (hlowγ u)
    have hval : ∀ {u : ℕ}, IsLow W.complex {u} → ∃ t, c.valueAt (γ t) = c.toFun u := by
      intro u hu
      have hs := support_vertexPoint hu.mem_vertices
      obtain ⟨t, ht⟩ := hcover (vertexPoint hu.mem_vertices) (by rwa [hs])
      exact ⟨t, by rw [← ht]; exact c.valueAt_eq (by rwa [hs]) (by rw [hs]; simp)⟩
    intro u u' hu hu'
    obtain ⟨t, ht⟩ := hval hu
    obtain ⟨t', ht'⟩ := hval hu'
    rw [← ht, ← ht']
    exact hconst.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ t')
  have hW : ∀ {u : ℕ}, IsLow S.complex {u} → IsLow W.complex {W.outMap u} := fun {u} hu =>
    (isLow_congr (by rw [← Finset.image_singleton W.outMap, W.label_out _ hu.mem_faces])).2 hu
  refine ⟨v, v', hne, hall, fun θ => ?_⟩
  show coeff (N := S) (vec (colours D Γ K) W.toHom) θ = _
  rw [coeff_vec]
  split_ifs with hθ
  · refine (congrArg Nat.cast (Nat.card_eq_one_iff_unique.2 ⟨⟨fun F F' => ?_⟩, ?_⟩)).trans
      Nat.cast_one
    · refine Subtype.ext (Colouring.ext_low fun u hu => ?_)
      have hF : ∀ F : {F : Colouring W.complex Γ //
          State.ofFun S (fun u => F.toFun (W.outMap u)) = θ}, F.1.toFun u = θ.toFun v := fun F => by
        rw [hagree F.1 hu (hW hv), ← State.ofFun_apply (fun u => F.1.toFun (W.outMap u)) hv, F.2]
      rw [hF, hF]
    · classical
      refine ⟨⟨⟨fun u => if IsLow W.complex {u} then θ.toFun v else default, fun u hu => if_neg hu,
        fun t ht u hu u' hu' => by
          rw [if_pos (ht.singleton W.frontier hu), if_pos (ht.singleton W.frontier hu')]⟩,
        Colouring.ext_low fun u hu => ?_⟩⟩
      rw [State.ofFun_apply _ hu]
      refine (if_pos (hW hu)).trans ?_
      rcases (hall u).1 hu with rfl | rfl
      exacts [rfl, hθ]
  · refine (congrArg Nat.cast (@Nat.card_of_isEmpty _ ⟨fun F => hθ ?_⟩)).trans Nat.cast_zero
    rw [← F.2, State.ofFun_apply _ hv, State.ofFun_apply _ hv', hagree F.1 (hW hv) (hW hv')]

/-- On the data of three walls around a line such a line occurs: the evaluation has the
coefficient one at some state of the colours `true` and `false` and zero at another. -/
theorem exists_colour_example :
    ∃ (A : AdjacencyReading ThreeWalls.data) (P : DualPresentation A) (a : A.data.D3)
      (g : SurfaceWord A.data a a) (X : FoldedSequence (SurfaceWord.id (D := A.data) a) g)
      (θ θ' : State (P.sphere (StepSequence.comp X (FoldedSequence.dagger X)) .nil) Bool),
      let e := (P.dualOperations (colours ThreeWalls.data Bool ℚ)).ev X
      coeff (N := P.sphere (StepSequence.comp X (FoldedSequence.dagger X)) .nil) e θ = 1 ∧
        coeff (N := P.sphere (StepSequence.comp X (FoldedSequence.dagger X)) .nil) e θ' = 0 := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  obtain ⟨P⟩ := nonempty_dualPresentation A
  let w := SurfaceWord.id (D := A.data) a
  let x : LineVertex w g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  let s : Step (FoldedLabel (D := A.data)) w g :=
    ⟨a, a, w, w, g, w, .inl (.inl x), rfl, (SurfaceWord.comp_id g).symm⟩
  obtain ⟨v, v', hne, hlow, he⟩ := colour_ev_line (Γ := Bool) (K := ℚ) P s rfl
  refine ⟨A, P, a, g, StepSequence.single s, .ofFun _ fun _ => true,
    .ofFun _ fun u => decide (u = v), (he _).trans (if_pos ?_), (he _).trans (if_neg ?_)⟩ <;>
    rw [State.ofFun_apply _ ((hlow v).2 (.inl rfl)), State.ofFun_apply _ ((hlow v').2 (.inr rfl))]
  simp [hne.symm]

end Colours

end DefectTQFT.DualEvaluationSanity

end
