import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.AlgebraicTopology.Quasicategory.Operad.BarConstruction
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.Lemmas.ComplementaryLemmas.Operad.FoldAlgebras
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.Square
import Canon.Lemmas.SSet.FunctorComplexVertex

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C M P : SSet.{u}} (q : C ⟶ assNerve.{u})

/-- Every edge is coCartesian for an identity map. -/
private theorem isCocartesianEdge_id' {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ
            fac_left := by simpa only [Category.comp_id] using sq.w.symm
            fac_right := by simp only [Category.comp_id] }⟩⟩

/-- A functor over `S` for the identity of `S` is the identity. -/
private theorem toHom_eq_id {S : SSet.{u}} (v : (relativeFunctorSpace (𝟙 S) (𝟙 S)) _⦋0⦌) :
    relativeFunctorSpace.toHom v = 𝟙 S := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom S).map (𝟙 S)) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst S Δ[0] ≫ 𝟙 S)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  have h : relativeFunctorSpace.toHom v ≫ 𝟙 S = 𝟙 S := by
    rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
      SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      uncurry_curry, lift_fst_assoc, Category.id_comp]
  simpa only [Category.comp_id] using h

/-- Membership of a vertex in a full simplicial subset. -/
private lemma mem_fullSubcomplex_zero' {X : SSet.{u}} (R : X _⦋0⦌ → Prop) (v : X _⦋0⦌) :
    v ∈ (X.fullSubcomplex R).obj _ ↔ R v := by
  change (∀ f : ⦋0⦌ ⟶ ⦋0⦌, R (X.map f.op v)) ↔ R v
  refine ⟨fun h => by simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h (𝟙 _),
    fun h f => ?_⟩
  obtain rfl : f = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h

/-- A constant map takes the value `y` at every vertex. -/
theorem const_app_vertex' {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, Y.map g.op y = y := fun g ↦ by
    rw [Subsingleton.elim g (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

/-- Evaluation at a vertex `k` of a vertex `F` of `Fun(C, D)` is `F(k)`. -/
theorem evalAt_app_vertex' {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (k : C _⦋0⦌) :
    (evalAt D k).app (op ⦋0⦌) F = (homOfVertex F).app (op ⦋0⦌) k := by
  have h : homOfVertex F = lift (𝟙 C) (const F) ≫ (ihom.ev C).app D := by
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [h]
  change ((ihom.ev C).app D).app _ ((const k).app _ F, F) =
    ((ihom.ev C).app D).app _ (k, (const F).app _ k)
  rw [const_app_vertex', const_app_vertex']

/-- The constant-arrow map is natural. -/
theorem constArrow_comp_map {X Y : SSet.{u}} (g : X ⟶ Y) :
    constArrow X ≫ (ihom Δ[1]).map g = g ≫ constArrow Y := by
  simp only [constArrow, ← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

/-- The source of the edge named by a vertex of `Fun(Δ¹, O)` is its value at `0`. -/
theorem edgeOfArrowVertex_δ_one' {O : SSet.{u}} (v : ((ihom Δ[1]).obj O) _⦋0⦌) :
    O.δ 1 (edgeOfArrowVertex v) = (evalArrow O 0).app _ v := by
  conv_rhs => rw [← yonedaEquiv.apply_symm_apply v]
  rw [edgeOfArrowVertex, ← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp]
  congr 1
  rw [stdSimplex.δ_one_eq_const, evalArrow, uncurry_eq]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_lift,
      Category.comp_id, IsTerminal.comp_from, IsTerminal.from_self, yonedaEquiv_symm_zero,
      lift_whiskerLeft, Category.id_comp, lift_fst, comp_const]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, Category.comp_id]
    rw [← Category.assoc]
    convert Category.id_comp _
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Test, degenerate case: in the trivial monoidal ∞-category every arrow of `Alg(C)` is an
augmentation (its only algebra is the unit `1`, and `(1, id)` is augmented); fails if the unit
algebra asked for inert rather than coCartesian images of the edges out of `⟨0⟩`.
Catalogue: ht-def-augmented-algebra-3. -/
theorem augmentedAssocAlgebras_id : augmentedAssocAlgebras (𝟙 assNerve.{u}) = ⊤ :=
  top_le_iff.1 fun _ _ _ _ _ _ => isCocartesianEdge_id' _

/-- Agreement: the unit algebra is HA 3.2.1.7's trivial `Assoc`-algebra; fails if the edges
*into* `⟨0⟩` were tested.
Catalogue: ht-def-augmented-algebra-3. -/
theorem isUnitAlgebra_iff_isTrivialAlgebra (A : assNerve.{u} ⟶ C) :
    IsUnitAlgebra q A ↔ IsTrivialAlgebra q assProj A :=
  Iff.rfl

/-- Agreement: `Alg^aug(C)` is HA 5.4.4.9's `Alg^aug_{/Assoc}(C)`; fails if the source of the
arrow were tested, or every arrow accepted.
Catalogue: ht-not-category-of-augmented-algebra-objects-alg-aug-c. -/
theorem augmentedAssocAlgebras_eq_augmentedAlgebras :
    augmentedAssocAlgebras q = augmentedAlgebras q assProj :=
  rfl

/-- Characterisation: an arrow `ε : A → A₀` of `Alg(C)` is augmented iff its TARGET is a unit
algebra.
Catalogue: ht-not-category-of-augmented-algebra-objects-alg-aug-c. -/
theorem mem_augmentedAssocAlgebras_iff (f : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌) :
    f ∈ (augmentedAssocAlgebras q).obj (op ⦋0⦌) ↔ IsUnitAlgebra q
      (relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ ((evalArrow _ 1).app _ f))) :=
  mem_fullSubcomplex_zero' _ f

/-- Evaluating the constant arrow `id_x` at either end gives back `x` (as in
`…SymmetricMonoidal.Basic.Sanity`). -/
theorem constArrow_evalArrow' (X : SSet.{u}) (i : Fin 2) :
    constArrow X ≫ evalArrow X i = 𝟙 X := by
  rw [evalArrow, comp_lift_assoc, show lift (constArrow X ≫ const (stdSimplex.obj₀Equiv.symm i))
    (constArrow X ≫ 𝟙 _) = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (Δ[1] ◁ constArrow X) by simp only [constArrow, Nat.reduceAdd,
        stdSimplex.obj₀Equiv_symm_apply, comp_const, Category.comp_id, lift_whiskerLeft,
        Category.id_comp], Category.assoc, constArrow,
    whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- Evaluation of arrows at an end is natural. -/
theorem evalArrow_naturality {X Y : SSet.{u}} (g : X ⟶ Y) (i : Fin 2) :
    (ihom Δ[1]).map g ≫ evalArrow Y i = evalArrow X i ≫ g := by
  rw [evalArrow, evalArrow, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const (stdSimplex.obj₀Equiv.symm i)) ((ihom Δ[1]).map g) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (Δ[1] ◁ (ihom Δ[1]).map g) by
        simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, lift_whiskerLeft,
          Category.id_comp],
    Category.assoc, ihom.ev_naturality, Category.assoc]

/-- The constant arrow at `x` has both ends `x`. -/
theorem evalArrow_constArrow {X : SSet.{u}} (i : Fin 2) (x : X _⦋0⦌) :
    (evalArrow X i).app _ ((constArrow X).app _ x) = x :=
  congrArg (fun φ => φ.app (op ⦋0⦌) x) (constArrow_evalArrow' X i)

/-- Test (general): a unit algebra `1` with `ε = id_1` is an augmented algebra.
Catalogue: ht-def-augmented-algebra-3. -/
theorem test_unit_id_augmented (A : (assocAlgebras q : SSet.{u}) _⦋0⦌)
    (hA : IsUnitAlgebra q (relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ A))) :
    IsAugmentation q ((constArrow _).app _ A) := by
  unfold IsAugmentation
  rw [evalArrow_constArrow]
  exact hA

/-- The identity arrow `id_A` is an augmentation exactly when `A` is a unit algebra; fails if
every arrow were accepted or the unit condition were dropped.
Catalogue: ht-def-augmented-algebra-3. -/
theorem isAugmentation_constArrow_iff (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    IsAugmentation q ((constArrow _).app _ A) ↔
      IsUnitAlgebra q (relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ A)) := by
  unfold IsAugmentation
  rw [evalArrow_constArrow]

/-- Agreement: `IsAugmentation` is membership in HA 5.4.4.9's `Alg^aug_{/Assoc}(C)`; fails if the
SOURCE of the arrow were tested.
Catalogue: ht-def-augmented-algebra-3. -/
theorem isAugmentation_iff_mem (ε : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌) :
    IsAugmentation q ε ↔ ε ∈ (augmentedAssocAlgebras q).obj (op ⦋0⦌) :=
  (mem_fullSubcomplex_zero' _ ε).symm

/-- The identity arrow of a unit algebra lies in `Alg^aug(C)`.
Catalogue: ht-not-category-of-augmented-algebra-objects-alg-aug-c. -/
theorem constArrow_mem_augmentedAssocAlgebras (A : (assocAlgebras q : SSet.{u}) _⦋0⦌)
    (hA : IsUnitAlgebra q (relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ A))) :
    (constArrow _).app _ A ∈ (augmentedAssocAlgebras q).obj (op ⦋0⦌) :=
  (isAugmentation_iff_mem q _).1 (test_unit_id_augmented q A hA)

/-- Exclusion: an arrow whose TARGET is not a unit algebra is not in `Alg^aug(C)`, whatever its
source; fails for `Alg^aug(C) = Fun(Δ¹, Alg(C))` or a source-tested slice.
Catalogue: ht-not-category-of-augmented-algebra-objects-alg-aug-c. -/
theorem not_mem_augmentedAssocAlgebras
    (ε : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌)
    (h : ¬ IsUnitAlgebra q (relativeFunctorSpace.toHom
      ((assocAlgebras q).ι.app _ ((evalArrow _ 1).app _ ε)))) :
    ε ∉ (augmentedAssocAlgebras q).obj (op ⦋0⦌) :=
  fun hm => h ((isAugmentation_iff_mem q ε).2 hm)

/-- The source of the augmented algebra `id_A : A → A` is `A`.
Catalogue: ht-not-category-of-augmented-algebra-objects-alg-aug-c. -/
theorem augmentedSource_constArrow (A : (assocAlgebras q : SSet.{u}) _⦋0⦌)
    (h : (constArrow _).app _ A ∈ (augmentedAssocAlgebras q).obj (op ⦋0⦌)) :
    augmentedSource q ⟨(constArrow _).app _ A, h⟩ = A :=
  evalArrow_constArrow 0 A

/-- Separation: the algebra of an augmented algebra `ε : A → 1` is the SOURCE of the edge `ε` of
`Alg(C)`, not its target; fails if `augmentedSource` read the target (`augmentedSource_constArrow`
cannot see this, since a constant arrow has equal ends).
Catalogue: ht-not-category-of-augmented-algebra-objects-alg-aug-c. -/
theorem augmentedSource_eq_δ_one (f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌) :
    augmentedSource q f = (assocAlgebras q : SSet.{u}).δ 1
      (edgeOfArrowVertex ((augmentedAssocAlgebras q).ι.app _ f)) :=
  (edgeOfArrowVertex_δ_one' _).symm

variable {m : M ⟶ assNerve.{u}} {ι : P ⟶ M} {c : M _⦋0⦌}
  {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}

/-- `ρ` preserves underlying MAPS: `ρ` followed by evaluation at the module colour `c` is the
inclusion `C → C^⊗` on simplices of every dimension; fails if `ρ` were pinned on vertices only
(then `φ ≫ ρ` would qualify for any vertex-fixing `φ : C → C`).
Catalogue: ht-con-forgetful-functor-induced-by-an-augmentation. -/
theorem ScalarRestriction.ρ_comp_moduleEval (R : ScalarRestriction q m ι c f) :
    R.ρ ≫ (pullback.fst _ _ : modulesOver q m ι (augmentedSource q f) ⟶
      (moduleObjects q m : SSet.{u})) ≫ moduleEval q m c = underlyingι (q ≫ assProj) := by
  rw [← Category.assoc, ← R.restrictArrow_src, Category.assoc, ← evalArrow_naturality,
    ← Category.assoc, R.restrictArrow_at, Category.assoc, constArrow_evalArrow',
    Category.comp_id]

/-- `ρ` keeps underlying objects: `ρ(X)` has value `X` at the module colour `c`.
Catalogue: ht-con-forgetful-functor-induced-by-an-augmentation. -/
theorem ScalarRestriction.ρ_at (R : ScalarRestriction q m ι c f)
    (X : (underlyingCategory (q ≫ assProj)) _⦋0⦌) :
    moduleAt q c (R.ρ.app _ X) = (underlyingι (q ≫ assProj)).app _ X :=
  (evalAt_app_vertex' _ _).symm.trans (congrArg (fun φ => φ.app (op ⦋0⦌) X) R.ρ_comp_moduleEval)

/-- In the trivial model, `ρ(X)` has underlying object `X`: the module colour is `X` for every
object `X` of `C`; fails if `ρ` need not preserve underlying objects.
Catalogue: ht-con-forgetful-functor-induced-by-an-augmentation. -/
theorem ScalarRestriction.colour_eq_underlying {c : assNerve.{u} _⦋0⦌}
    {f : (augmentedAssocAlgebras (𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌}
    (R : ScalarRestriction (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) c f)
    (X : (underlyingCategory (𝟙 assNerve.{u} ≫ assProj)) _⦋0⦌) :
    c = (underlyingι (𝟙 assNerve.{u} ≫ assProj)).app _ X := by
  have h := ScalarRestriction.ρ_at (𝟙 assNerve.{u}) R X
  simp only [moduleAt, toHom_eq_id] at h
  exact h

/-- `ρ` restricts along `ε`: the target of `ρ(−) → (−)` restricts, on the algebra colours, to the
TARGET of `ε` (the unit algebra), not to `A`, for every simplex of `C`; fails if `ρ` ignored `ε`.
Catalogue: ht-con-forgetful-functor-induced-by-an-augmentation. -/
theorem ScalarRestriction.restrictArrow_tgt_alg (R : ScalarRestriction q m ι c f) :
    R.restrictArrow ≫ evalArrow _ 1 ≫ moduleRestriction q m ι =
      const ((assocAlgebraRestriction q m ι).app _
        ((evalArrow _ 1).app _ ((augmentedAssocAlgebras q).ι.app _ f))) := by
  rw [← evalArrow_naturality, ← Category.assoc, R.restrictArrow_alg, const_comp]
  exact congrArg const (congrArg (fun φ => φ.app (op ⦋0⦌) ((augmentedAssocAlgebras q).ι.app _ f))
    (evalArrow_naturality (assocAlgebraRestriction q m ι) 1))

/-- The target of `ρ(−) → (−)` is, at the module colour, the inclusion `C → C^⊗`: each `X` as a
module over `1`.
Catalogue: ht-con-forgetful-functor-induced-by-an-augmentation. -/
theorem ScalarRestriction.restrictArrow_tgt_at (R : ScalarRestriction q m ι c f) :
    R.restrictArrow ≫ evalArrow _ 1 ≫ moduleEval q m c = underlyingι (q ≫ assProj) := by
  rw [← evalArrow_naturality, ← Category.assoc, R.restrictArrow_at, Category.assoc,
    constArrow_evalArrow', Category.comp_id]

/-- Characterisation: `(X, f)` exhibits `X` as `Bar(A)` iff every mapping space OUT of it in
`A ↓ ρ` is contractible (initial, not terminal).
Catalogue: ht-def-exhibiting-an-object-as-the-bar-construction-on-an-augmented. -/
theorem isBarConstruction_iff (R : ScalarRestriction q m ι c f)
    (v : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌) :
    IsBarConstruction R v ↔ ∀ w, trivialFibrations (toUnit (homSpace _ v w)) :=
  Iff.rfl

/-- `Bar(A)` carries its universal arrow, which is initial in `A ↓ ρ`; fails for a carrier
recording an arbitrary arrow `A → ρ(X)`.
Catalogue: ht-def-bar-construction-of-an-augmented-algebra. -/
theorem BarConstruction.isHomInitial {R : ScalarRestriction q m ι c f} (B : BarConstruction R) :
    IsHomInitial _ B.unit :=
  B.isBar

/-- `Fr*(X)` is initial in `X ↓ U`; fails for a carrier recording an arbitrary algebra under `X`.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
theorem PointedFreeAlgebra.isHomInitial {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}
    {U : AlgebraUnitForget q one} {X : (underSlice one) _⦋0⦌} (F : PointedFreeAlgebra q U X) :
    IsHomInitial _ F.unit :=
  F.isInitial

/-- The forgetful functor `Alg(C) → C_{1/}` keeps the underlying object of an algebra.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
theorem AlgebraUnitForget.proj_eq {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}
    (U : AlgebraUnitForget q one) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    (underlyingι (q ≫ assProj)).app _ ((underSlice.proj one).app _ (U.toFun.app _ A)) =
      algebraUnderlying q A :=
  congrArg (fun φ => φ.app (op ⦋0⦌) A) U.toFun_proj

/-- `U` preserves underlying MAPS: on an edge `g : A → B` of `Alg(C)`, `U(g)` has underlying edge
`θ(g)` in `C^⊗`; fails if `U` were pinned on vertices only.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
theorem AlgebraUnitForget.proj_edge {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}
    (U : AlgebraUnitForget q one) (g : (assocAlgebras q : SSet.{u}) _⦋1⦌) :
    (underlyingι (q ≫ assProj)).app _ ((underSlice.proj one).app _ (U.toFun.app _ g)) =
      (monoidalι q).app _ ((assocAlgebraForget q).app _ g) :=
  congrArg (fun φ => φ.app (op ⦋1⦌) g) U.toFun_proj

end SSet

namespace SSet.BarSanity

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

variable {X : SSet.{u}}

/-- Two maps into a product of terminal simplicial sets agree. -/
theorem hom_ext_tensor_of_isTerminal {A B W : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun W => lift (hA.from W) (hB.from W))
    (fun _ _ => hom_ext_tensor_of_isTerminal hA hB _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor_of_isTerminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Exponentials of a terminal simplicial set are terminal. -/
def isTerminalIhom (hX : IsTerminal X) (K : SSet.{u}) : IsTerminal ((ihom K).obj X) :=
  hX.isTerminalObj (ihom K) X

/-- The path spaces of a terminal simplicial set are terminal. -/
def isTerminalHomSpace (hX : IsTerminal X) (a b : X _⦋0⦌) : IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (isTerminalIhom hX _) stdSimplex.isTerminalObj₀ hX hX

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal (hX : IsTerminal X) (v : X _⦋0⦌) : IsHomInitial X v :=
  fun w =>
    have := isIso_of_isTerminal (isTerminalHomSpace hX v w) isTerminalTensorUnit (toUnit _)
    MorphismProperty.rlp_of_isIso _ _

/-- A terminal simplicial set has at most one vertex. -/
theorem vertex_eq_of_isTerminal (hX : IsTerminal X) (a b : X _⦋0⦌) : a = b :=
  yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- A terminal simplicial set has at most one `n`-simplex. -/
theorem simplex_eq_of_isTerminal {n : ℕ} (hX : IsTerminal X) (a b : X _⦋n⦌) : a = b :=
  yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- Two maps out of a terminal simplicial set agree if they agree on vertices. -/
theorem hom_ext_of_isTerminal_vertex {Z : SSet.{u}} (hX : IsTerminal X) (a b : X ⟶ Z)
    (h : ∀ x : X _⦋0⦌, a.app _ x = b.app _ x) : a = b := by
  have : IsIso (hX.from Δ[0]) := isIso_of_isTerminal stdSimplex.isTerminalObj₀ hX _
  refine (cancel_epi (hX.from Δ[0])).1 (yonedaEquiv.injective ?_)
  rw [yonedaEquiv_comp, yonedaEquiv_comp]
  exact h _

/-- A simplicial set with a vertex, into which any two maps agree, is terminal. -/
def isTerminalOfVertex (x : X _⦋0⦌) (h : ∀ {Z : SSet.{u}} (a b : Z ⟶ X), a = b) :
    IsTerminal X :=
  IsTerminal.ofUniqueHom (fun _ => const x) (fun _ _ => h _ _)

/-- The top simplicial subset of a terminal simplicial set is terminal. -/
def isTerminalSubcomplex (hX : IsTerminal X) (A : X.Subcomplex) (hA : A = ⊤) :
    IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Z => Subcomplex.lift (hX.from Z) (by rw [hA]; exact le_top))
    (fun _ _ => (cancel_mono A.ι).1 (hX.hom_ext _ _))

/-- The fibre of a map out of a terminal simplicial set over the image of its vertex
is a point. -/
def isTerminalFiber {C Y : SSet.{u}} (hC : IsTerminal C) (g : C ⟶ Y) (y : Y _⦋0⦌)
    (hy : hC.from Δ[0] ≫ g = const y) : IsTerminal (fiber g y) :=
  IsTerminal.ofUniqueHom
    (fun Z => pullback.lift (hC.from Z) (stdSimplex.isTerminalObj₀.from Z) (by
      rw [← hC.comp_from (stdSimplex.isTerminalObj₀.from Z), Category.assoc, hy, comp_const]))
    (fun _ _ => pullback.hom_ext (hC.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The first leg of the fibre of an identity-like map is constant. -/
theorem fiber_fst_of_eq_id {Y : SSet.{u}} (g : Y ⟶ Y) (hg : g = 𝟙 Y) (y : Y _⦋0⦌) :
    pullback.fst g (const (X := Δ[0]) y) = pullback.snd _ _ ≫ const y := by
  subst hg
  have h := pullback.condition (f := 𝟙 Y) (g := const (X := Δ[0]) y)
  rwa [Category.comp_id] at h

/-- The fibre of an identity-like map is a point. -/
def isTerminalFiberOfEqId {Y : SSet.{u}} (g : Y ⟶ Y) (hg : g = 𝟙 Y) (y : Y _⦋0⦌) :
    IsTerminal (fiber g y) :=
  IsTerminal.ofUniqueHom
    (fun Z => pullback.lift (const y) (stdSimplex.isTerminalObj₀.from Z) (by
      rw [hg, Category.comp_id, comp_const]))
    (fun _ m => pullback.hom_ext (by
      rw [pullback.lift_fst, fiber_fst_of_eq_id g hg, ← Category.assoc, comp_const])
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- `Fun_{Assoc^⊗}(Assoc^⊗, Assoc^⊗)` is a point. -/
def isTerminalRelFunId : IsTerminal (relativeFunctorSpace (𝟙 assNerve.{u}) (𝟙 assNerve.{u})) :=
  isTerminalFiberOfEqId _ (CategoryTheory.Functor.map_id _ _) _

/-- In the trivial model every functor over `Assoc^⊗` preserves inert edges. -/
theorem inertPreservingFunctors_id (IA : assNerve.{u} _⦋1⦌ → Prop) :
    edgePreservingFunctors (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) IA IA = ⊤ :=
  top_le_iff.1 (le_sSup fun v _ e he => by rwa [toHom_eq_id])

/-- `Alg(C)` of the trivial model is a point (its only algebra is the unit). -/
def isTerminalAlg : IsTerminal (edgePreservingFunctors (𝟙 assNerve.{u}) (𝟙 assNerve.{u})
    (IsInertOver assProj) (IsInertOver (𝟙 assNerve.{u} ≫ assProj)) : SSet.{u}) :=
  isTerminalSubcomplex isTerminalRelFunId _ (by
    rw [Category.id_comp]; exact inertPreservingFunctors_id _)

/-- `Alg^aug(C)` of the trivial model is a point. -/
def isTerminalAug : IsTerminal (augmentedAssocAlgebras (𝟙 assNerve.{u}) : SSet.{u}) :=
  isTerminalSubcomplex (isTerminalIhom isTerminalAlg _) _ augmentedAssocAlgebras_id

/-- `Mod(C)` of the trivial model (`m = 𝟙`) is a point. -/
def isTerminalModuleObjects :
    IsTerminal (moduleObjects (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) : SSet.{u}) :=
  isTerminalSubcomplex isTerminalRelFunId _ (inertPreservingFunctors_id _)

/-- The modules over any algebra of the trivial model form a point. -/
def isTerminalModulesOver (A : (edgePreservingFunctors (𝟙 assNerve.{u}) (𝟙 assNerve.{u})
    (IsInertOver assProj) (IsInertOver (𝟙 assNerve.{u} ≫ assProj)) : SSet.{u}) _⦋0⦌) :
    IsTerminal (modulesOver (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) A) :=
  isTerminalFiber isTerminalModuleObjects _ _ (by
    refine Eq.trans ?_ ((yonedaEquiv_symm_comp A _).trans (yonedaEquiv_symm_zero _))
    simp only [moduleRestriction, assocAlgebraRestriction, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id]
    simp only [← Category.assoc]
    exact congrArg (· ≫ pullback.fst _ _) (isTerminalRelFunId.hom_ext
      (isTerminalModuleObjects.from Δ[0] ≫ (moduleObjects _ _).ι)
      (yonedaEquiv.symm A ≫ (assocAlgebras (𝟙 assNerve.{u})).ι)))

/-- A map into `N(Assoc^⊗)` over the vertex `⟨1⟩` of `N(Fin∗)` is constant at `⟨1⟩`. -/
theorem eq_const_of_comp_assProj {Z : SSet.{u}} (a : Z ⟶ assNerve.{u})
    (h : a ≫ assProj = const (finStarVertex 1)) : a = const (assVertex 1) :=
  ComplementaryLemmas.Retract.eq_const_of_comp_assProj a h

/-- The underlying ∞-category of the trivial model sits at `⟨1⟩`. -/
theorem underlyingι_id_eq : underlyingι (𝟙 assNerve.{u} ≫ assProj) = const (assVertex 1) :=
  eq_const_of_comp_assProj _ ((congrArg (underlyingι (𝟙 assNerve.{u} ≫ assProj) ≫ ·)
    (Category.id_comp assProj).symm).trans (pullback.condition.trans (comp_const _ _)))

/-- The vertex `⟨1⟩` of the underlying ∞-category of the trivial model. -/
def oneVertex : (underlyingCategory (𝟙 assNerve.{u} ≫ assProj)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (const (assVertex 1)) (𝟙 Δ[0]) (by
    rw [Category.id_comp, const_comp, Category.id_comp]
    rfl))

/-- The underlying ∞-category of the trivial model is a point. -/
def isTerminalUnderlying : IsTerminal (underlyingCategory (𝟙 assNerve.{u} ≫ assProj)) :=
  isTerminalOfVertex oneVertex fun a b => pullback.hom_ext (by
    change a ≫ underlyingι _ = b ≫ underlyingι _
    rw [underlyingι_id_eq, comp_const, comp_const]) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Every object of the trivial model is `⟨1⟩`. -/
theorem underlyingι_id_app (x : (underlyingCategory (𝟙 assNerve.{u} ≫ assProj)) _⦋0⦌) :
    (underlyingι (𝟙 assNerve.{u} ≫ assProj)).app _ x = assVertex 1 := by
  rw [underlyingι_id_eq]
  rfl

/-- Every algebra of the trivial model has underlying object `⟨1⟩`. -/
theorem algebraUnderlying_id (A : (edgePreservingFunctors (𝟙 assNerve.{u}) (𝟙 assNerve.{u})
    (IsInertOver assProj) (IsInertOver (𝟙 assNerve.{u} ≫ assProj)) : SSet.{u}) _⦋0⦌) :
    algebraUnderlying (𝟙 assNerve.{u}) A = assVertex 1 := by
  show (pullback.fst (𝟙 assNerve.{u}) (const (X := Δ[0]) (assVertex 1))).app _ _ = _
  rw [fiber_fst_of_eq_id _ rfl]
  rfl

/-- A module of the trivial model has value `c` at the colour `c`. -/
theorem moduleAt_id {A : (edgePreservingFunctors (𝟙 assNerve.{u}) (𝟙 assNerve.{u})
    (IsInertOver assProj) (IsInertOver (𝟙 assNerve.{u} ≫ assProj)) : SSet.{u}) _⦋0⦌}
    (c : assNerve.{u} _⦋0⦌)
    (N : (modulesOver (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) A) _⦋0⦌) :
    moduleAt (𝟙 assNerve.{u}) c N = c := by
  simp only [moduleAt, toHom_eq_id]
  rfl

/-- The slice `X_{x/}` of a terminal simplicial set is a point. -/
def isTerminalUnderSlice (hX : IsTerminal X) (x : X _⦋0⦌) : IsTerminal (underSlice x) :=
  isTerminalOfVertex ⟨const x, comp_const _ _⟩ fun a b => by
    ext n z
    exact Subtype.ext (hX.hom_ext _ _)

/-- A comma of maps between terminal simplicial sets is a point. -/
def isTerminalComma {E F B : SSet.{u}} (hE : IsTerminal E) (hF : IsTerminal F)
    (hB : IsTerminal B) (p : E ⟶ B) (q : F ⟶ B) : IsTerminal (comma p q) :=
  isTerminalPullback _ _ (isTerminalIhom hB _) (isTerminalTensor hE hF) (isTerminalIhom hB _)
    (isTerminalIhom hB _)

/-- The unique augmented algebra `id : 1 → 1` of the trivial model. -/
def trivialAug : (augmentedAssocAlgebras (𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  yonedaEquiv (isTerminalAug.from Δ[0])

/-- In the trivial model, evaluation of a module at the colour `c` is constant at `c`. -/
theorem moduleEval_id (c : assNerve.{u} _⦋0⦌) :
    moduleEval (𝟙 assNerve.{u}) (𝟙 assNerve.{u}) c = const c :=
  hom_ext_of_isTerminal_vertex isTerminalModuleObjects _ _ fun x => by
    refine ((evalAt_app_vertex' _ _).trans ?_).trans (const_app_vertex' _ _).symm
    change (relativeFunctorSpace.toHom ((moduleObjects _ _).ι.app _ x)).app _ c = c
    rw [toHom_eq_id]
    rfl

/-- In the trivial model, the forgetful functor `θ : Alg(C) → C^⊗` is constant at `⟨1⟩`. -/
theorem forget_id :
    assocAlgebraForget (𝟙 assNerve.{u}) ≫ monoidalι _ = const (assVertex 1) :=
  hom_ext_of_isTerminal_vertex isTerminalAlg _ _ fun A =>
    (algebraUnderlying_id A).trans (const_app_vertex' _ _).symm

/-- Degenerate witness: the forgetful functor `Alg(C) → C_{1/}` of the trivial monoidal
∞-category, from a point to a point.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
def trivialUnitForget : AlgebraUnitForget.{0} (𝟙 assNerve) oneVertex where
  toFun := (isTerminalUnderSlice isTerminalUnderlying _).from _
  toFun_proj := hom_ext_of_isTerminal_vertex isTerminalAlg _ _ fun A =>
    (underlyingι_id_app _).trans (algebraUnderlying_id A).symm
  unitAlg := yonedaEquiv (isTerminalAlg.from Δ[0])
  unitAlg_isUnit _ _ := by rw [toHom_eq_id]; exact isCocartesianEdge_id' _
  toFun_unitAlg := vertex_eq_of_isTerminal (isTerminalUnderSlice isTerminalUnderlying _) _ _

/-- The unique pointed object `id : 1 → 1` of the trivial model. -/
def onePointed : (underSlice (oneVertex.{u})) _⦋0⦌ :=
  yonedaEquiv ((isTerminalUnderSlice isTerminalUnderlying _).from Δ[0])

/-- Degenerate witness: `Fr*(1) = 1` in the trivial monoidal ∞-category; the comma `1 ↓ U` is a
point, so its vertex is initial.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
def trivialPointedFree : PointedFreeAlgebra (𝟙 assNerve) trivialUnitForget
    onePointed where
  unit := yonedaEquiv ((isTerminalComma stdSimplex.isTerminalObj₀ isTerminalAlg
    (isTerminalUnderSlice isTerminalUnderlying _) _ _).from Δ[0])
  isInitial := isHomInitial_of_isTerminal (isTerminalComma stdSimplex.isTerminalObj₀
    isTerminalAlg (isTerminalUnderSlice isTerminalUnderlying _) _ _) _

/-- Degenerate witness: restriction of scalars along `id : 1 → 1` in the trivial monoidal
∞-category (`m = ι = 𝟙`, colour `⟨1⟩`), from a point to a point.
Catalogue: ht-con-forgetful-functor-induced-by-an-augmentation. -/
def trivialScalarRestriction :
    ScalarRestriction (𝟙 assNerve.{0}) (𝟙 assNerve) (𝟙 assNerve) (assVertex 1) trivialAug where
  ρ := (isTerminalModulesOver _).from _
  inert_m _ h := h
  restrictArrow := (isTerminalIhom isTerminalModuleObjects Δ[1]).from _
  restrictArrow_src := isTerminalModuleObjects.hom_ext _ _
  restrictArrow_alg := hom_ext_of_isTerminal_vertex isTerminalUnderlying _ _ fun x => by
    have hr := vertex_eq_of_isTerminal (isTerminalIhom isTerminalModuleObjects Δ[1])
      (((isTerminalIhom isTerminalModuleObjects Δ[1]).from
        (underlyingCategory (𝟙 assNerve.{0} ≫ assProj))).app _ x)
      ((constArrow _).app _ (yonedaEquiv (isTerminalModuleObjects.from Δ[0])))
    have hf := vertex_eq_of_isTerminal (isTerminalIhom isTerminalAlg Δ[1])
      ((augmentedAssocAlgebras (𝟙 assNerve.{0})).ι.app _ trivialAug)
      ((constArrow _).app _ (yonedaEquiv (isTerminalAlg.from Δ[0])))
    rw [const_app_vertex', hf]
    change ((ihom Δ[1]).map _).app _ (((isTerminalIhom isTerminalModuleObjects Δ[1]).from
      (underlyingCategory (𝟙 assNerve.{0} ≫ assProj))).app _ x) = _
    rw [hr]
    change ((constArrow _ ≫ (ihom Δ[1]).map _).app _ _) =
      ((constArrow _ ≫ (ihom Δ[1]).map _).app _ _)
    rw [constArrow_comp_map, constArrow_comp_map]
    change (constArrow _).app _ _ = (constArrow _).app _ _
    congr 1
  restrictArrow_at := hom_ext_of_isTerminal_vertex isTerminalUnderlying _ _ fun x => by
    rw [moduleEval_id]
    have hr := vertex_eq_of_isTerminal (isTerminalIhom isTerminalModuleObjects Δ[1])
      (((isTerminalIhom isTerminalModuleObjects Δ[1]).from
        (underlyingCategory (𝟙 assNerve.{0} ≫ assProj))).app _ x)
      ((constArrow _).app _ (yonedaEquiv (isTerminalModuleObjects.from Δ[0])))
    change ((ihom Δ[1]).map _).app _ (((isTerminalIhom isTerminalModuleObjects Δ[1]).from
      (underlyingCategory (𝟙 assNerve.{0} ≫ assProj))).app _ x) = _
    rw [hr]
    change ((constArrow _ ≫ (ihom Δ[1]).map _).app _ _) = (constArrow _).app _
      ((underlyingι _).app _ x)
    rw [constArrow_comp_map, underlyingι_id_app]
    change (constArrow _).app _ ((const _).app _ _) = _
    rw [const_app_vertex']

/-- Degenerate witness: `Bar(1) = 1` in the trivial monoidal ∞-category; the comma `1 ↓ ρ` is a
point, so its vertex is initial.
Catalogue: ht-def-bar-construction-of-an-augmented-algebra. -/
def trivialBar : BarConstruction trivialScalarRestriction where
  unit := yonedaEquiv ((isTerminalComma stdSimplex.isTerminalObj₀ isTerminalUnderlying
    (isTerminalModulesOver _) _ _).from Δ[0])
  isBar := isHomInitial_of_isTerminal (isTerminalComma stdSimplex.isTerminalObj₀
    isTerminalUnderlying (isTerminalModulesOver _) _ _) _

/-- Degenerate case `Bar(1) = 1`: the bar construction of `id : 1 → 1` in the trivial monoidal
∞-category is the unit object `⟨1⟩`.
Catalogue: ht-def-bar-construction-of-an-augmented-algebra. -/
theorem trivialBar_obj : trivialBar.obj = oneVertex :=
  vertex_eq_of_isTerminal isTerminalUnderlying _ _

section Iso

variable {C M P : SSet.{u}}

/-- The fibre of an isomorphism is a point. -/
def isTerminalFiberOfIsIso {Y Z : SSet.{u}} (g : Y ⟶ Z) [IsIso g] (y : Z _⦋0⦌) :
    IsTerminal (fiber g y) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd g (const (X := Δ[0]) y))).symm

/-- Every edge is coCartesian for an isomorphism. -/
theorem isCocartesianEdge_of_isIso {Y Z : SSet.{u}} (g : Y ⟶ Z) [IsIso g] (e : Y _⦋1⦌) :
    IsCocartesianEdge g e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ ≫ inv g
            fac_left := by
              rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- An edge is coCartesian for `g ≫ r`, with `g` an isomorphism, when its image under `g`
is coCartesian for `r`. -/
theorem isCocartesianEdge_isIso_comp {Y Z W : SSet.{u}} (g : Y ⟶ Z) [IsIso g] (r : Z ⟶ W)
    {e : Y _⦋1⦌} (h : IsCocartesianEdge r (g.app _ e)) : IsCocartesianEdge (g ≫ r) e := by
  intro n σ τ hσ sq
  have sq' : CommSq (σ ≫ g) Λ[n + 2, 0].ι r τ := ⟨by rw [Category.assoc]; exact sq.w⟩
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ g) τ (by rw [← hσ]; rfl) sq'
  exact ⟨⟨{ l := l.l ≫ inv g
            fac_left := by
              rw [← Category.assoc, l.fac_left, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            fac_right := by rw [Category.assoc, IsIso.inv_hom_id_assoc, l.fac_right] }⟩⟩

/-- The functor named by a vertex of `Fun_S(A, C)` lies over `S`. -/
theorem toHom_comp {A S : SSet.{u}} {f : A ⟶ S} {g : C ⟶ S} (v : (relativeFunctorSpace f g) _⦋0⦌) :
    relativeFunctorSpace.toHom v ≫ g = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map g) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

variable (q : C ⟶ assNerve.{u}) [IsIso q] (m : M ⟶ assNerve.{u})

/-- An inert edge of `M` goes to an inert edge of the trivial monoidal ∞-category. -/
theorem isInertOver_of_isIso (F : M ⟶ C) (hF : F ≫ q = m) {e : M _⦋1⦌}
    (he : IsInertOver (m ≫ assProj) e) : IsInertOver (q ≫ assProj) (F.app _ e) := by
  subst hF
  exact ⟨he.1, isCocartesianEdge_isIso_comp _ _ (AssCocartesian.isCocartesianEdge_assProj _ he.1)⟩

/-- The modules of the trivial monoidal ∞-category over all algebras form a point. -/
def isTerminalModuleObjectsIso : IsTerminal (moduleObjects q m : SSet.{u}) :=
  isTerminalSubcomplex (isTerminalFiberOfIsIso _ _) _ (top_le_iff.1 (le_sSup fun v _ _ he =>
    isInertOver_of_isIso q m _ (toHom_comp v) he))

/-- The trivial monoidal ∞-category has one algebra. -/
def isTerminalAlgIso : IsTerminal (assocAlgebras q : SSet.{u}) :=
  isTerminalSubcomplex (isTerminalFiberOfIsIso _ _) _ (top_le_iff.1 (le_sSup fun v _ _ he =>
    isInertOver_of_isIso q (𝟙 _) _ (toHom_comp v) (by rwa [Category.id_comp])))

/-- The trivial monoidal ∞-category has one augmented algebra. -/
def isTerminalAugIso : IsTerminal (augmentedAssocAlgebras q : SSet.{u}) :=
  isTerminalSubcomplex (isTerminalIhom (isTerminalAlgIso q) _) _
    (top_le_iff.1 fun _ _ _ _ _ _ => isCocartesianEdge_of_isIso q _)

/-- A map to `N(Assoc^⊗)` keeps inert edges. -/
theorem inert_of_over {e : M _⦋1⦌} (he : IsInertOver (m ≫ assProj) e) :
    IsInertOver assProj (m.app _ e) :=
  ⟨he.1, AssCocartesian.isCocartesianEdge_assProj _ he.1⟩

/-- The modules of the trivial monoidal ∞-category over one algebra form a point. -/
def isTerminalModulesOverIso (ι : P ⟶ M) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    IsTerminal (modulesOver q m ι A) :=
  isTerminalOfVertex (regularModule q m ι (fun _ => inert_of_over m) A) fun _ _ =>
    pullback.hom_ext ((isTerminalModuleObjectsIso q m).hom_ext _ _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

omit [IsIso q] in
/-- The objects of the trivial monoidal ∞-category lie over `⟨1⟩`. -/
theorem underlyingι_comp : underlyingι (q ≫ assProj) ≫ q = const (assVertex 1) :=
  eq_const_of_comp_assProj _ (((Category.assoc _ _ _).trans pullback.condition).trans
    (comp_const _ _))

/-- The underlying ∞-category of the trivial monoidal ∞-category is a point. -/
def isTerminalUnderlyingIso : IsTerminal (underlyingCategory (q ≫ assProj)) :=
  isTerminalOfVertex (yonedaEquiv (pullback.lift (const (assVertex 1) ≫ inv q) (𝟙 Δ[0]) (by
    rw [Category.assoc, IsIso.inv_hom_id_assoc, const_comp, Category.id_comp]
    rfl))) fun a b => pullback.hom_ext ((cancel_mono q).1 (by
      change (a ≫ underlyingι _) ≫ q = (b ≫ underlyingι _) ≫ q
      rw [Category.assoc, Category.assoc, underlyingι_comp, comp_const, comp_const]))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

omit [IsIso q] in
/-- The restriction functor from algebras to modules agrees with restriction to the
algebra colours. -/
theorem restrict_comp_moduleRestriction (ι : P ⟶ M) :
    edgePreservingFunctors.restrict q m (Category.comp_id m) (fun _ => inert_of_over m) ≫
      moduleRestriction q m ι = assocAlgebraRestriction q m ι := by
  unfold moduleRestriction assocAlgebraRestriction
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ pullback.fst _ _ ≫ (pre ι).app C) (Subcomplex.lift_ι _ _)).trans ?_
  simp only [Category.assoc, pullback.lift_fst_assoc]
  rfl

/-- A module of the trivial monoidal ∞-category has value `⟨1⟩` at a colour over `⟨1⟩`. -/
theorem moduleEval_app {c : M _⦋0⦌} (hc : m.app _ c = assVertex 1)
    (v : (moduleObjects q m : SSet.{u}) _⦋0⦌) (x : (underlyingCategory (q ≫ assProj)) _⦋0⦌) :
    (moduleEval q m c).app _ v = (underlyingι (q ≫ assProj)).app _ x := by
  have hv₀ : (moduleEval q m c).app _ v =
      (relativeFunctorSpace.toHom ((moduleObjects q m).ι.app _ v)).app _ c :=
    evalAt_app_vertex' ((pullback.fst _ _ : relativeFunctorSpace m q ⟶ _).app _
      ((moduleObjects q m).ι.app _ v)) c
  have hv : q.app _ ((moduleEval q m c).app _ v) = assVertex 1 := by
    rw [hv₀]
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) c) (toHom_comp ((moduleObjects q m).ι.app _ v))).trans
      hc
  have hx : q.app _ ((underlyingι (q ≫ assProj)).app _ x) = assVertex 1 :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) x) (underlyingι_comp q)).trans (const_app_vertex' _ _)
  have h := congrArg ((inv q).app _) (hv.trans hx.symm)
  have key (z : C _⦋0⦌) : (inv q).app _ (q.app _ z) = z :=
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (IsIso.hom_inv_id q)
  rwa [key, key] at h

/-- Degenerate example: restriction of scalars along `id : 1 → 1` in the trivial monoidal
∞-category, from a point to a point. -/
def scalarRestrictionIso (ι : P ⟶ M) {c : M _⦋0⦌} (hc : m.app _ c = assVertex 1)
    (f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌) : ScalarRestriction q m ι c f where
  ρ := (isTerminalModulesOverIso q m ι _).from _
  inert_m _ := inert_of_over m
  restrictArrow := (isTerminalIhom (isTerminalModuleObjectsIso q m) Δ[1]).from _
  restrictArrow_src := (isTerminalModuleObjectsIso q m).hom_ext _ _
  restrictArrow_alg := by
    have h := (ihom Δ[1]).map_comp (edgePreservingFunctors.restrict q m (Category.comp_id m)
      (fun _ => inert_of_over m)) (moduleRestriction q m ι)
    rw [restrict_comp_moduleRestriction] at h
    refine Eq.trans ?_ (congrArg (fun φ => const (φ.app _ ((augmentedAssocAlgebras q).ι.app _ f)))
      h).symm
    refine Eq.trans ?_ (const_comp _ ((ihom Δ[1]).map (moduleRestriction q m ι)))
    exact congrArg (· ≫ _) ((isTerminalIhom (isTerminalModuleObjectsIso q m) Δ[1]).hom_ext _ _)
  restrictArrow_at := hom_ext_of_isTerminal_vertex (isTerminalUnderlyingIso q) _ _ fun x => by
    have hr := vertex_eq_of_isTerminal (isTerminalIhom (isTerminalModuleObjectsIso q m) Δ[1])
      (((isTerminalIhom (isTerminalModuleObjectsIso q m) Δ[1]).from
        (underlyingCategory (q ≫ assProj))).app _ x)
      ((constArrow _).app _ (yonedaEquiv ((isTerminalModuleObjectsIso q m).from Δ[0])))
    change ((ihom Δ[1]).map _).app _ (((isTerminalIhom (isTerminalModuleObjectsIso q m) Δ[1]).from
      (underlyingCategory (q ≫ assProj))).app _ x) = _
    rw [hr]
    change ((constArrow _ ≫ (ihom Δ[1]).map _).app _ _) = (constArrow _).app _
      ((underlyingι _).app _ x)
    rw [constArrow_comp_map]
    exact congrArg ((constArrow C).app _) (moduleEval_app q m hc _ x)

/-- Degenerate example: `Bar(1) = 1` in the trivial monoidal ∞-category. -/
def barIso {ι : P ⟶ M} {c : M _⦋0⦌} {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}
    (R : ScalarRestriction q m ι c f) : BarConstruction R where
  unit := yonedaEquiv ((isTerminalComma stdSimplex.isTerminalObj₀ (isTerminalUnderlyingIso q)
    (isTerminalModulesOverIso q m ι _) _ _).from Δ[0])
  isBar := isHomInitial_of_isTerminal (isTerminalComma stdSimplex.isTerminalObj₀
    (isTerminalUnderlyingIso q) (isTerminalModulesOverIso q m ι _) _ _) _

end Iso

/-- The module colour of `BM^⊗` lies over `⟨1⟩`. -/
theorem bmToAss_moduleColour : bmToAss.{u}.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀
    (⟨1, fun _ => 0, fun _ => 1, fun _ => by decide⟩ : BM)) : bmNerve.{u} _⦋0⦌) = assVertex 1 :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

end SSet.BarSanity

namespace SSet

variable {C M P : SSet.{u}} {q : C ⟶ assNerve.{u}} {m : M ⟶ assNerve.{u}} {ι : P ⟶ M}
  {c : M _⦋0⦌} {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}

/-- A simplicial set whose map to the point is a trivial fibration has a vertex. -/
theorem nonempty_of_trivialFibrations {X : SSet.{u}} (h : trivialFibrations (toUnit X)) :
    Nonempty (X _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit X) (toUnit Δ[0]) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- An initial vertex has a map to every vertex. -/
theorem IsHomInitial.nonempty_hom {Q : SSet.{u}} {v : Q _⦋0⦌} (hv : IsHomInitial Q v)
    (w : Q _⦋0⦌) : Nonempty ((homSpace Q v w) _⦋0⦌) :=
  nonempty_of_trivialFibrations (hv w)

/-- A vertex exhibiting `X` as `Bar(A)` maps to every `(D, A → ρ(D))`; fails for the terminal
reading (maps INTO the vertex).
Catalogue: ht-def-exhibiting-an-object-as-the-bar-construction-on-an-augmented. -/
theorem IsBarConstruction.nonempty_hom {R : ScalarRestriction q m ι c f}
    {v : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌} (h : IsBarConstruction R v)
    (w : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌) :
    Nonempty ((homSpace _ v w) _⦋0⦌) :=
  IsHomInitial.nonempty_hom h w

/-- When the comma `A ↓ ρ` is a point, its vertex exhibits the bar
construction.
Catalogue: ht-def-exhibiting-an-object-as-the-bar-construction-on-an-augmented. -/
theorem isBarConstruction_of_isTerminal {R : ScalarRestriction q m ι c f}
    (hT : IsTerminal (comma (const (X := Δ[0]) R.regular) R.ρ))
    (v : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌) : IsBarConstruction R v :=
  BarSanity.isHomInitial_of_isTerminal hT v

/-- The universal arrow of `Bar(A)` maps to every `(D, A → ρ(D))`; fails for a carrier recording
an arbitrary arrow or a terminal one.
Catalogue: ht-def-bar-construction-of-an-augmented-algebra. -/
theorem BarConstruction.nonempty_hom {R : ScalarRestriction q m ι c f} (B : BarConstruction R)
    (w : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌) :
    Nonempty ((homSpace _ B.unit w) _⦋0⦌) :=
  IsHomInitial.nonempty_hom B.isBar w

/-- Uniqueness: two bar constructions of the same `R` map to each other in `A ↓ ρ`; fails for a
carrier without the universal property.
Catalogue: ht-def-bar-construction-of-an-augmented-algebra. -/
theorem BarConstruction.nonempty_hom_both {R : ScalarRestriction q m ι c f}
    (B B' : BarConstruction R) :
    Nonempty ((homSpace _ B.unit B'.unit) _⦋0⦌) ∧ Nonempty ((homSpace _ B'.unit B.unit) _⦋0⦌) :=
  ⟨B.nonempty_hom _, B'.nonempty_hom _⟩

section Coalgebra

variable {D : SSet.{u}} {p : D ⟶ assNerve.{u}.op} {K : (augmentedCoalgebraObjects p) _⦋0⦌}
  {R : ScalarCorestriction K}

/-- `coAlg(C) = Alg(C^op)^op`: the source of an edge of `coAlg(C)` is the TARGET of the
corresponding edge of `Alg(C^op)`; fails without the outer `op`.
Catalogue: ht-not-coalgebra-object. -/
theorem coalgebraObjects_δ_one (e : (coalgebraObjects p) _⦋1⦌) :
    (coalgebraObjects p).δ 1 e =
      opObjEquiv.symm ((assocAlgebras (oppositeTensor p) : SSet.{u}).δ 0 (opObjEquiv e)) := by
  simp only [coalgebraObjects, SSet.op_δ]
  rfl

/-- The vertices of `coAlg(C)` are the algebras of `C^op` read through `opObjEquiv`: each
coalgebra is `opObjEquiv.symm A` for exactly one algebra `A`; fails without the outer `op`.
Catalogue: ht-not-coalgebra-object. -/
theorem coalgebraObjects_vertex (v : (coalgebraObjects p) _⦋0⦌) :
    ∃! A : (assocAlgebras (oppositeTensor p) : SSet.{u}) _⦋0⦌, opObjEquiv.symm A = v :=
  ⟨opObjEquiv v, opObjEquiv.symm_apply_apply v, fun A h => by rw [← h, Equiv.apply_symm_apply]⟩

/-- The coalgebra of an augmented coalgebra object is the TARGET of its coaugmentation `1 → K`, an
edge of `coAlg(C)`; fails if source and target were exchanged.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
theorem augmentedCoalgebraObjects_δ_zero (K : (augmentedCoalgebraObjects p) _⦋0⦌) :
    (coalgebraObjects p).δ 0 (opObjEquiv.symm (edgeOfArrowVertex
      ((augmentedAssocAlgebras (oppositeTensor p)).ι.app _ (opObjEquiv K)))) =
      opObjEquiv.symm (augmentedSource (oppositeTensor p) (opObjEquiv K)) := by
  simp only [coalgebraObjects, SSet.op_δ, Equiv.apply_symm_apply]
  rw [augmentedSource_eq_δ_one]
  rfl

/-- The terminal objects of `X^op` are the initial objects of `X`. -/
theorem isHomTerminal_op_iff {X : SSet.{u}} (v : X.op _⦋0⦌) :
    IsHomTerminal X.op v ↔ IsHomInitial X (opObjEquiv v) :=
  ⟨fun h w => (trivialFibrations_toUnit_op_iff _).1 ((trivialFibrations_toUnit_iff_of_iso
    (homSpaceOpIso X (opObjEquiv v) w)).2 (h (opObjEquiv.symm w))), fun h w =>
      (trivialFibrations_toUnit_iff_of_iso (homSpaceOpIso X (opObjEquiv v) (opObjEquiv w))).1
        ((trivialFibrations_toUnit_op_iff _).2 (h (opObjEquiv w)))⟩

/-- The cobar constructions on an augmented coalgebra object of `C` are the bar constructions, in
`C^op`, on the augmented algebra object that it is there.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
def CobarConstruction.equivBar : CobarConstruction R ≃ BarConstruction R where
  toFun B := ⟨opObjEquiv B.counit, (isHomTerminal_op_iff _).1 B.isTerminal⟩
  invFun B := ⟨opObjEquiv.symm B.unit, (isHomTerminal_op_iff _).2 B.isBar⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The object `Cobar(K)` of `C` is `Bar(K)` in `C^op`.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
theorem CobarConstruction.equivBar_obj (B : CobarConstruction R) :
    B.equivBar.obj = opObjEquiv B.obj :=
  rfl

/-- Every object `Y` of `C` with a map of bicomodules `ρ(Y) → K` maps to `Cobar(K)`; fails for an
initial pair.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
theorem CobarConstruction.nonempty_hom (B : CobarConstruction R) (w : R.over _⦋0⦌) :
    Nonempty ((homSpace R.over w B.counit) _⦋0⦌) :=
  nonempty_of_trivialFibrations (B.isTerminal w)

/-- Two cobar constructions on the same coalgebra map to each other.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
theorem CobarConstruction.nonempty_hom_both (B B' : CobarConstruction R) :
    Nonempty ((homSpace R.over B.counit B'.counit) _⦋0⦌) ∧
      Nonempty ((homSpace R.over B'.counit B.counit) _⦋0⦌) :=
  ⟨B'.nonempty_hom _, B.nonempty_hom _⟩

end Coalgebra

/-- The trivial monoidal ∞-category is its own opposite. -/
instance : IsIso (oppositeTensor (𝟙 assNerve.{u}.op)) := by
  unfold oppositeTensor
  infer_instance

/-- Degenerate example: in the trivial monoidal ∞-category `coAlg(C)` is a point.
Catalogue: ht-not-coalgebra-object. -/
def isTerminalCoalgebraObjects : IsTerminal (coalgebraObjects (𝟙 assNerve.{u}.op)) :=
  (BarSanity.isTerminalAlgIso (oppositeTensor (𝟙 assNerve.{u}.op))).isTerminalObj opFunctor _

/-- Degenerate example: corestriction along `id : 1 → 1` in the trivial monoidal ∞-category.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
def trivialCorestriction (K : (augmentedCoalgebraObjects (𝟙 assNerve.{u}.op)) _⦋0⦌) :
    ScalarCorestriction K :=
  BarSanity.scalarRestrictionIso _ _ _ BarSanity.bmToAss_moduleColour _

/-- Degenerate example: the cobar construction on `id : 1 → 1` in the trivial monoidal ∞-category.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
def trivialCobar (K : (augmentedCoalgebraObjects (𝟙 assNerve.{u}.op)) _⦋0⦌) :
    CobarConstruction (trivialCorestriction K) :=
  CobarConstruction.equivBar.symm (BarSanity.barIso _ _ _)

variable {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}

/-- The identity pointed object `id : 1 → 1` lies over `1`. -/
theorem underSlice.proj_const :
    (underSlice.proj one).app _ (⟨const one, comp_const _ _⟩ : (underSlice one) _⦋0⦌) = one := by
  change yonedaEquiv (_ ≫ const one) = one
  refine (congrArg yonedaEquiv (comp_const _ one)).trans ?_
  rw [← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- `U` sends the unit algebra to a pointed object over `1`; fails if `U(1)` were unpinned.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
theorem AlgebraUnitForget.proj_unitAlg (U : AlgebraUnitForget q one) :
    (underSlice.proj one).app _ (U.toFun.app _ U.unitAlg) = one :=
  (congrArg ((underSlice.proj one).app _) U.toFun_unitAlg).trans underSlice.proj_const

/-- The underlying object of the unit algebra is `1`: `one` is pinned as the unit object.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
theorem AlgebraUnitForget.unitAlg_underlying (U : AlgebraUnitForget q one) :
    algebraUnderlying q U.unitAlg = (underlyingι (q ≫ assProj)).app _ one :=
  (AlgebraUnitForget.proj_eq q U U.unitAlg).symm.trans
    (congrArg ((underlyingι (q ≫ assProj)).app _) U.proj_unitAlg)

/-- `Fr*(X)` maps to every `(B, X → U(B))`; fails for a carrier without initiality.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
theorem PointedFreeAlgebra.nonempty_hom {U : AlgebraUnitForget q one} {X : (underSlice one) _⦋0⦌}
    (F : PointedFreeAlgebra q U X) (w : (comma (const (X := Δ[0]) X) U.toFun) _⦋0⦌) :
    Nonempty ((homSpace _ F.unit w) _⦋0⦌) :=
  IsHomInitial.nonempty_hom F.isInitial w

section Square

variable {C M P : SSet.{u}} {q : C ⟶ assNerve.{u}} {m : M ⟶ assNerve.{u}} {ι : P ⟶ M} {c : M _⦋0⦌}
  {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌} {U : AlgebraUnitForget q one}
  {X : (underSlice one) _⦋0⦌} {F : PointedFreeAlgebra q U X}

/-- The object of a corner of `σ_X` is the end of the map from `X` to that corner. -/
theorem AugmentedPointedSquare.moduleAt_square (S : AugmentedPointedSquare q m ι c F)
    (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : moduleAt q c (S.square.app _ x) =
      (underlyingι (q ≫ assProj)).app _ (S.gen.app _ (x, stdSimplex.obj₀Equiv.symm 1)) :=
  ((evalAt_app_vertex' _ _).symm.trans
    (congrArg (fun φ => φ.app (op ⦋0⦌) (S.square.app _ x)) S.forget_eq).symm).trans
      (congrArg ((underlyingι (q ≫ assProj)).app _)
        (congrArg (fun φ => φ.app (op ⦋0⦌) x) S.gen_one).symm)

/-- The corner `(0, 1)` of `σ_X` has the object `Fr*(X)`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.corner_zero_one (S : AugmentedPointedSquare q m ι c F) :
    moduleAt q c (S.square.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) =
      algebraUnderlying q F.alg :=
  (S.moduleAt_square _).trans ((congrArg ((underlyingι (q ≫ assProj)).app _)
    ((congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      S.gen_ext).trans (congrArg ((underSlice.proj one).app _) ((congrArg (fun φ =>
        φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) S.ext_one).trans (congrArg (U.toFun.app _)
          ((yonedaEquiv_symm_app_vertex_zero _).trans S.eps.src_eq)))))).trans
            (AlgebraUnitForget.proj_eq q U F.alg))

/-- The edge of `σ_X` from the corner `(0, 1)` to the corner `(1, 1)` is, in `C`, the algebra map
`ε : Fr*(X) ⟶ 1`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.edge_eq_eps (S : AugmentedPointedSquare q m ι c F) :
    ι₁ ≫ S.square ≫ S.forget ≫ underlyingι (q ≫ assProj) =
      yonedaEquiv.symm S.eps.edge ≫ assocAlgebraForget q ≫ monoidalι q := by
  rw [← U.toFun_proj, ← Category.assoc S.square, ← S.gen_one, ← Category.assoc (yonedaEquiv.symm _),
    ← S.ext_one, Category.assoc, Category.assoc, ← ι₁_comp_assoc, ← Category.assoc (ι₁ ▷ _),
    S.gen_ext, Category.assoc]

/-- The corner `(1, 1)` of `σ_X` has the object `1`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.corner_one_one (S : AugmentedPointedSquare q m ι c F) :
    moduleAt q c (S.square.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) =
      (underlyingι (q ≫ assProj)).app _ one := by
  refine (S.moduleAt_square _).trans (congrArg ((underlyingι (q ≫ assProj)).app _) ?_)
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1,
    stdSimplex.obj₀Equiv.symm 1)) S.gen_ext).trans ?_
  refine (congrArg ((underSlice.proj one).app _) ((congrArg (fun φ =>
    φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) S.ext_one).trans
      (congrArg (U.toFun.app _) ?_))).trans U.proj_unitAlg
  exact (yonedaEquiv_symm_app_vertex_one _).trans S.eps.tgt_eq

/-- The corners `(1, 0)` and `(0, 1)` of `σ_X` are the same module.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.corner_symm (S : AugmentedPointedSquare q m ι c F) :
    S.square.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
      S.square.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) :=
  congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) S.square_edge

/-- The corner `(1, 0)` of `σ_X` has the object `Fr*(X)`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.corner_one_zero (S : AugmentedPointedSquare q m ι c F) :
    moduleAt q c (S.square.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) =
      algebraUnderlying q F.alg :=
  (congrArg (moduleAt q c) S.corner_symm).trans S.corner_zero_one

/-- The corner `(0, 1)` of `σ_X` is the algebra `Fr*(X)` as a module over itself.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.corner_regular (S : AugmentedPointedSquare q m ι c F) :
    S.square.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
      regularModule q m ι S.inert_m F.alg := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) S.square_eps
  have h₂ := congrArg (fun φ => φ S.module)
    (SimplicialObject.δ_comp_δ_self (moduleObjects q m : SSet.{u}) (i := (1 : Fin 2)))
  have h₃ : (yonedaEquiv.symm ((moduleObjects q m : SSet.{u}).δ 2 S.module)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = (edgePreservingFunctors.restrict q m (Category.comp_id m)
        S.inert_m).app _ F.alg := by
    refine (yonedaEquiv_symm_app_vertex_zero _).trans (h₂.symm.trans ?_)
    refine (congrArg ((moduleObjects q m : SSet.{u}).δ 1) S.module_eps).trans ?_
    exact (δ_naturality_apply _ 1 S.eps.edge).symm.trans (congrArg _ S.eps.src_eq)
  rw [yonedaEquiv_symm_comp]
  refine (congrArg yonedaEquiv.symm (h₁.trans h₃)).trans ?_
  rw [regularModule, Equiv.symm_apply_apply, pullback.lift_fst]
  exact (yonedaEquiv_symm_comp _ _).symm

/-- The corner `(0, 0)` of `σ_X` is a free module on `X`: with its map from `X` it is initial among
the modules with a map from `X`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.corner_zero_zero [Quasicategory (underlyingCategory (q ≫ assProj))]
    (S : AugmentedPointedSquare q m ι c F) [Quasicategory (modulesOver q m ι F.alg)] :
    ∃ v : (comma (const (X := Δ[0]) ((underSlice.proj one).app _ X)) S.forget) _⦋0⦌,
      IsHomInitial _ v ∧ (comma.toProd _ _ ≫ snd _ _).app _ v =
        S.square.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨e, -, he⟩ := S.gen_free
  obtain ⟨v, hv, hv', -⟩ := ComplementaryLemmas.Retract.exists_isHomInitial_comma S.forget e he
  exact ⟨v, hv, hv'⟩

/-- The map from `X` to the corner `(0, 1)` of `σ_X` is the canonical map `X ⟶ Fr*(X)`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.gen_zero_one (S : AugmentedPointedSquare q m ι c F) :
    yonedaEquiv (lift (const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      (𝟙 Δ[1]) ≫ S.gen) = (underSlice.proj one).app _
        (edgeOfSHomVertex ((comma.toArrow _ _).app _ F.unit)) := by
  have h := congrArg (fun φ => yonedaEquiv (φ ≫ underSlice.proj one)) S.ext_src
  beta_reduce at h
  rw [Category.assoc, ← S.gen_ext, ← Category.assoc, lift_whiskerRight, yonedaEquiv_comp
    (yonedaEquiv.symm _), Equiv.apply_symm_apply] at h
  exact h

/-- The map from `X` to the corner `(1, 0)` of `σ_X` goes through the augmentation `X ⟶ 1`; fails
for a square that uses the multiplication twice.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem AugmentedPointedSquare.exists_through_one (S : AugmentedPointedSquare q m ι c F) :
    ∃ t : (underlyingCategory (q ≫ assProj)) _⦋2⦌,
      (underlyingCategory (q ≫ assProj)).δ 2 t = (underSlice.proj one).app _ S.aug.edge ∧
      (underlyingCategory (q ≫ assProj)).δ 1 t = yonedaEquiv (lift (const (X := Δ[1])
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S.gen) := by
  refine ⟨yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[2]) ≫ S.thru ≫
    underSlice.proj one), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      show stdSimplex.δ 2 ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[2]) =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ 2) from by
          simp only [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp],
      Category.assoc, ← Category.assoc (Δ[1] ◁ _), S.thru_aug, Category.assoc, lift_snd_assoc,
      Category.id_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      show stdSimplex.δ 1 ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[2]) =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ (Δ[1] ◁ stdSimplex.δ 1) from by
          simp only [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp],
      Category.assoc, ← S.gen_thru, ← Category.assoc, lift_whiskerRight]
    congr 3

end Square

section Iterated

variable {C : SSet.{u}} {r : C ⟶ finPointedNerve.{u}} {k : ℕ}

/-- An object of the underlying ∞-category lies over `⟨1⟩`. -/
theorem underlyingι_app_over {E : SSet.{u}} (p : E ⟶ finPointedNerve.{u})
    (x : (underlyingCategory p) _⦋0⦌) : p.app _ ((underlyingι p).app _ x) = finStarVertex 1 :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) x) (pullback.condition (f := p)
    (g := const (X := Δ[0]) (finStarVertex 1)))).trans (const_app_vertex' _ _)

/-- The same for the monoidal ∞-category of a symmetric monoidal one. -/
theorem fst_underlyingι_app_over {E : SSet.{u}} (p : E ⟶ finPointedNerve.{u})
    (x : (underlyingCategory (pullback.snd p assProj ≫ assProj)) _⦋0⦌) :
    p.app _ ((pullback.fst p assProj).app _ ((underlyingι _).app _ x)) = finStarVertex 1 :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) ((underlyingι _).app _ x)) (pullback.condition (f := p)
    (g := assProj))).trans (underlyingι_app_over _ x)

/-- A `(k + 1)`-fold associative algebra is an associative algebra in the ∞-category of `k`-fold
ones: its functor out of `N(Assoc^⊗)` lies over `N(Fin∗)`.
Catalogue: ht-con-iterated-bar-construction. -/
theorem foldFunctor_comp
    (A : (underlyingCategory (ComplementaryLemmas.foldAlgebras r (k + 1)).hom) _⦋0⦌) :
    ComplementaryLemmas.foldFunctor r A ≫ (ComplementaryLemmas.foldAlgebras r k).hom = assProj :=
  ComplementaryLemmas.FoldAlgebras.homOfVertex_comp_eq_assProj _ (underlyingι_app_over _ A)

/-- Every object of `C` has a map to the unit object.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.nonempty_hom_unit (B : IteratedBarConstruction r k)
    (x : (underlyingCategory r) _⦋0⦌) :
    Nonempty ((homSpace (underlyingCategory r) x B.unit) _⦋0⦌) :=
  nonempty_of_trivialFibrations (B.isFinal x)

/-- The unit object comes from the fibre over `⟨0⟩`, so that this fibre has an object.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.exists_over_zero (B : IteratedBarConstruction r k) :
    ∃ x : C _⦋0⦌, r.app _ x = finStarVertex 0 := by
  obtain ⟨e, -, he, -⟩ := B.isUnit
  refine ⟨C.δ 1 e, (δ_naturality_apply r 1 e).trans
    ((congrArg (finPointedNerve.{u}.δ 1) he).trans ?_)⟩
  exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- `Bar^(0)(A)` is `A`.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.obj_zero (B : IteratedBarConstruction r 0) :
    B.obj = B.stage (Fin.last 0) :=
  rfl

/-- `Bar^(k + 1)(A)` is the bar construction on the associative algebra `Bar^(k)(A)`.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.obj_succ (B : IteratedBarConstruction r (k + 1)) :
    (underlyingι r).app _ B.obj =
      (pullback.fst r assProj).app _ ((underlyingι _).app _ (B.bar 0).obj) :=
  B.stage_eq 0

/-- An iterated bar construction on the `k`-fold algebra `Bar(A)`, for a `(k + 1)`-fold algebra `A`.
Catalogue: ht-con-iterated-bar-construction. -/
def IteratedBarConstruction.tail (B : IteratedBarConstruction r (k + 1)) :
    IteratedBarConstruction r k where
  unit := B.unit
  isUnit := B.isUnit
  isFinal := B.isFinal
  stage i := B.stage i.castSucc
  algebra i := B.algebra i.castSucc
  algebra_eq i := B.algebra_eq i.castSucc
  restriction i := B.restriction i.castSucc
  bar i := B.bar i.castSucc
  stage_eq i := B.stage_eq i.castSucc

/-- `Bar^(k)(Bar(A)) = Bar^(k + 1)(A)`.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.tail_obj (B : IteratedBarConstruction r (k + 1)) :
    B.tail.obj = B.obj :=
  rfl

/-- `Bar(A)` is the bar construction on `A` in the ∞-category of `k`-fold algebras.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.tail_stage_last (B : IteratedBarConstruction r (k + 1)) :
    (underlyingι _).app _ (B.tail.stage (Fin.last k)) =
      (pullback.fst (ComplementaryLemmas.foldAlgebras r k).hom assProj).app _
        ((underlyingι _).app _ (B.bar (Fin.last k)).obj) :=
  B.stage_eq (Fin.last k)

/-- `Bar^(1)(A)` is the bar construction on `A` with its own multiplication, and not on another
algebra with the same underlying object.
Catalogue: ht-con-iterated-bar-construction. -/
theorem IteratedBarConstruction.algebra_app (B : IteratedBarConstruction r 1)
    (e : assNerve.{u} _⦋1⦌) :
    (relativeFunctorSpace.toHom ((assocAlgebras _).ι.app _ (augmentedSource _ (B.algebra 0))) ≫
      pullback.fst r assProj).app _ e = (ComplementaryLemmas.foldFunctor r (B.stage 1)).app _ e :=
  congrArg (fun φ => φ.app (op ⦋1⦌) e) (B.algebra_eq 0)

end Iterated

end SSet

namespace SSet.BarSanity

section Iso

variable {C M P : SSet.{u}} (q : C ⟶ assNerve.{u}) [IsIso q] (m : M ⟶ assNerve.{u})

/-- An edge between two given vertices of a terminal simplicial set. -/
def edgeOfIsTerminal {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) : Edge x y :=
  ⟨yonedaEquiv (hX.from Δ[1]), vertex_eq_of_isTerminal hX _ _, vertex_eq_of_isTerminal hX _ _⟩

/-- A terminal simplicial set is an ∞-category. -/
theorem quasicategory_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : Quasicategory X where
  hornFilling' _ _ _ _ _ := ⟨hX.from _, hX.hom_ext _ _⟩

/-- Degenerate example: the square `σ_1` of the augmented pointed object `id : 1 → 1` in the trivial
monoidal ∞-category.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
def pointedSquareIso (ι : P ⟶ M) {c : M _⦋0⦌} (hc : m.app _ c = assVertex 1)
    {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌} {U : AlgebraUnitForget q one}
    {X : (underSlice one) _⦋0⦌} (F : PointedFreeAlgebra q U X) :
    AugmentedPointedSquare q m ι c F :=
  let T := isTerminalUnderSlice (isTerminalUnderlyingIso q) one
  let A := isTerminalModuleObjectsIso q m
  { aug := edgeOfIsTerminal T _ _
    eps := edgeOfIsTerminal (isTerminalAlgIso q) _ _
    ext := T.from _
    ext_zero := T.hom_ext _ _
    ext_one := T.hom_ext _ _
    ext_src := T.hom_ext _ _
    ext_tgt := T.hom_ext _ _
    thru := T.from _
    thru_aug := T.hom_ext _ _
    thru_eps := T.hom_ext _ _
    thru_tgt := T.hom_ext _ _
    inert_m := fun _ => inert_of_over m
    module := yonedaEquiv (A.from _)
    module_eps := simplex_eq_of_isTerminal A _ _
    module_alg := by
      rw [← restrict_comp_moduleRestriction]
      exact congrArg ((moduleRestriction q m ι).app _) (simplex_eq_of_isTerminal A _ _)
    module_at := by
      rw [← σ_naturality_apply]
      exact congrArg ((moduleEval q m c).app _) (simplex_eq_of_isTerminal A _ _)
    forget := (isTerminalUnderlyingIso q).from _
    forget_eq := hom_ext_of_isTerminal_vertex (isTerminalModulesOverIso q m ι _) _ _ fun x =>
      (moduleEval_app q m hc _ _).symm
    square := (isTerminalModulesOverIso q m ι _).from _
    square_eps := A.hom_ext _ _
    square_edge := (isTerminalModulesOverIso q m ι _).hom_ext _ _
    gen := (isTerminalUnderlyingIso q).from _
    gen_zero := (isTerminalUnderlyingIso q).hom_ext _ _
    gen_one := (isTerminalUnderlyingIso q).hom_ext _ _
    gen_free := by
      have := quasicategory_of_isTerminal (isTerminalUnderlyingIso q)
      have : IsIso ((isTerminalUnderlyingIso q).from (modulesOver q m ι F.alg)) :=
        isIso_of_isTerminal (isTerminalModulesOverIso q m ι _) (isTerminalUnderlyingIso q) _
      exact ⟨edgeOfIsTerminal (isTerminalUnderlyingIso q) _ _,
        simplex_eq_of_isTerminal (isTerminalUnderlyingIso q) _ _,
        ComplementaryLemmas.Retract.isUniversalArrow_of_isIso _ _
          (simplex_eq_of_isTerminal (isTerminalUnderlyingIso q) _ _)⟩
    gen_ext := (isTerminalUnderlyingIso q).hom_ext _ _
    gen_thru := (isTerminalUnderlyingIso q).hom_ext _ _ }

end Iso

/-- Degenerate example: the square `σ_1` of left modules over `1` in the trivial monoidal
∞-category.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
def trivialPointedSquare : AugmentedPointedSquare (𝟙 assNerve) lmToAss assToLM
    (lmVertex (LM.ofColor .m)) trivialPointedFree :=
  pointedSquareIso _ _ _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) _

section Retract

open ComplementaryLemmas.Retract

/-- In the product of the associative operad with the category of an object `X` and a zero
object `0`, every object is an algebra, and an object under `0`. -/
def retractForget : AlgebraUnitForget assFst zero where
  toFun := toPointed
  toFun_proj := toPointed_comp
  unitAlg := algebraOf (vertex false)
  unitAlg_isUnit := isTrivialAlgebra_algebraOf _
  toFun_unitAlg := toPointed_algebraOf

/-- Example: in the product of the associative operad with the category of an object `X` and a zero
object `0`, where every object is an algebra, `Fr*(X)` is `X`.
Catalogue: ht-con-pointed-free-algebra-functor-fr. -/
def retractFree : PointedFreeAlgebra assFst retractForget object where
  unit := exists_free.choose
  isInitial := exists_free.choose_spec.1

/-- The algebra `Fr*(X)` is `X`. -/
theorem retractFree_alg : retractFree.alg = algebraOf (vertex true) :=
  exists_free.choose_spec.2.1

/-- The canonical map `X ⟶ Fr*(X)` is the identity. -/
theorem retractFree_arrow : edgeOfSHomVertex ((comma.toArrow _ _).app _ retractFree.unit) =
    (underSlice zero).σ 0 object :=
  exists_free.choose_spec.2.2

/-- Example: the square `σ_X` in the product of the associative operad with the category of an
object `X` and a zero object `0`, where the modules over no algebra are the objects. Its edges are
`X = X`, `X ⟶ 0 ⟶ X` and twice `X ⟶ 0`. This product is not a monoidal ∞-category.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
def retractSquare : AugmentedPointedSquare assFst (𝟙 _) noColour (assVertex 1) retractFree where
  aug := edgeIn pointed pointed_object pointed_const
  eps := edgeIn eval (by rw [retractFree_alg, eval_algebraOf]) (eval_algebraOf _)
  thru := thruLabel ≫ inv pointed
  thru_aug := by
    rw [← Category.assoc, δ_comp_thruLabel, Category.assoc, arrow_comp_inv_pointed]
  thru_eps := by
    rw [← Category.assoc, last_comp_thruLabel]
    exact arrow_comp_inv_pointed_eq _ _
  thru_tgt := by
    rw [← Category.assoc, tgt_comp_thruLabel, Category.assoc, arrow_comp_inv_pointed]
  ext := extLabel ≫ inv pointed
  ext_zero := by rw [← Category.assoc, ι₀_comp_extLabel, const_comp_inv_pointed]
  ext_one := by
    rw [← Category.assoc, ι₁_comp_extLabel]
    exact arrow_comp_inv_pointed_eq _ _
  ext_src := by
    rw [← Category.assoc, src_comp_extLabel, retractFree_arrow, const_comp_inv_pointed,
      ← yonedaEquiv_const_one, Equiv.symm_apply_apply]
  ext_tgt := by rw [← Category.assoc, tgt_comp_extLabel, arrow_comp_inv_pointed]
  inert_m e he := by rwa [Category.id_comp] at he
  module := zeroModule
  module_eps := δ_one_zeroModule _ _ _
  module_alg := SSet.yonedaEquiv.symm.injective ((isTerminalNoColours _).hom_ext _ _)
  module_at := app_zeroModule _
  forget := forgetOf _
  forget_eq := forgetOf_comp _
  square := squareOf _ genLabel
  square_eps := squareOf_eps _ ι₁_comp_ι₁_comp_genLabel
  square_edge := squareOf_edge _ ι₁_comp_ι₁_comp_genLabel tgt_comp_ι₁_comp_genLabel
  gen := genLabel ≫ inv under
  gen_zero := by rw [← Category.assoc, comp_inv_under ι₀_comp_genLabel]
  gen_one := squareOf_comp _
  gen_free := exists_free_corner _ corner_comp_genLabel
  gen_ext := by rw [← Category.assoc, ι₁_comp_genLabel, Category.assoc, inv_pointed_proj]
  gen_thru := by
    rw [← Category.assoc, tgt_comp_genLabel, Category.assoc, Category.assoc, inv_pointed_proj]

/-- The two edges of that square out of the corner `(0, 0)` differ: one is `X = X` and the other
`X ⟶ 0 ⟶ X`.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
theorem retractSquare_ne :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ retractSquare.square ≠
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ retractSquare.square := by
  intro h
  have key (f : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) :
      (f ≫ squareOf retractFree.alg genLabel) ≫ objectOf _ = f ≫ ι₁ ≫ genLabel := by
    simp only [squareOf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h' := congrArg (fun φ => value (yonedaEquiv φ)) ((key _).symm.trans
    ((congrArg (· ≫ objectOf retractFree.alg) h).trans (key _)))
  exact absurd (show true = false from h') (by decide)

end Retract

section Iterated

variable {C : SSet.{u}} (r : C ⟶ finPointedNerve.{u}) [IsIso r]

/-- The trivial symmetric monoidal ∞-category has one algebra over each object. -/
theorem isIso_proj : IsIso (relativeAlgebraOperad.proj
    (assProj ▷ finPointedNerve.{u} ≫ Preoperad.finPointedSmash) r assProj (𝟙 _)) := by
  have : IsIso (ComplementaryLemmas.FoldAlgebras.algebraOperad r).ι := by
    rw [ComplementaryLemmas.FoldAlgebras.algebraOperad_eq_top (MorphismProperty.rlp_of_isIso _ _)]
    infer_instance
  unfold relativeAlgebraOperad.proj
  infer_instance

/-- The trivial symmetric monoidal ∞-category has one `k`-fold algebra over each object. -/
instance (k : ℕ) : IsIso (ComplementaryLemmas.foldAlgebras r k).hom := by
  induction k with
  | zero => exact (inferInstance : IsIso r)
  | succ k ih => exact isIso_proj (ComplementaryLemmas.foldAlgebras r k).hom

/-- Every vertex of a terminal simplicial set is terminal. -/
theorem isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w => isHomInitial_of_isTerminal hX w v

omit [IsIso r] in
/-- A vertex is determined by its value under an isomorphism. -/
theorem vertex_injective {X Y : SSet.{u}} (g : X ⟶ Y) [IsIso g] {x y : X _⦋0⦌}
    (h : g.app _ x = g.app _ y) : x = y := by
  have key (z : X _⦋0⦌) : (inv g).app _ (g.app _ z) = z :=
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (IsIso.hom_inv_id g)
  rw [← key x, h, key]

/-- Degenerate example: the iterated bar constructions in the trivial symmetric monoidal ∞-category,
whose only object is the unit.
Catalogue: ht-con-iterated-bar-construction. -/
def trivialIteratedBar (k : ℕ) : IteratedBarConstruction r k where
  unit := yonedaEquiv ((isTerminalFiberOfIsIso r _).from Δ[0])
  isUnit := by
    have h : r.app _ ((inv r).app _ (finStarEdge (FinPointed.fold 0))) = _ :=
      congrArg (fun φ => φ.app (op ⦋1⦌) (finStarEdge (FinPointed.fold 0))) (IsIso.inv_hom_id r)
    refine ⟨_, isCocartesianEdge_of_isIso r _, h, vertex_injective r ?_⟩
    rw [underlyingι_app_over, δ_naturality_apply r, h]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  isFinal := isHomTerminal_of_isTerminal (isTerminalFiberOfIsIso r _) _
  stage i := yonedaEquiv ((isTerminalFiberOfIsIso _ _).from Δ[0])
  algebra i := yonedaEquiv ((isTerminalAugIso _).from Δ[0])
  algebra_eq i := (cancel_mono (ComplementaryLemmas.foldAlgebras r i).hom).1 (by
    rw [foldFunctor_comp, Category.assoc, pullback.condition, ← Category.assoc, toHom_comp,
      Category.id_comp])
  restriction _ := scalarRestrictionIso _ _ _ bmToAss_moduleColour _
  bar _ := barIso _ _ _
  stage_eq i := vertex_injective (ComplementaryLemmas.foldAlgebras r i).hom (by
    exact (underlyingι_app_over _ _).trans (fst_underlyingι_app_over _ _).symm)

end Iterated

end SSet.BarSanity
