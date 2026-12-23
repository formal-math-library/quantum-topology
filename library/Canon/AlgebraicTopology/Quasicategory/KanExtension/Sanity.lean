import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for Kan extensions along a functor of quasi-categories

* The unit of a left Kan extension runs from `Φ` to `Ψ ∘ F`, the counit of a right Kan extension
  from `Ψ ∘ F` to `Φ`.
* Along `∅ ⟶ Δ⁰`, where a left Kan extension is a colimit of the empty diagram and a right Kan
  extension a limit of it: into `Δ¹` the vertex `0` is the left Kan extension and the vertex `1`
  the right one, and not the other way round.
* Along the identity of `Δ⁰` into `Δ¹`: the vertex `1` is its own left Kan extension and the
  vertex `0` its own right Kan extension; a unit with the right ends that is not universal is
  refused.
* Along the inclusion of the vertex `0` of `Δ¹`, which is no identity: the left Kan extension of
  the vertex `1` of `Δ¹` is the constant functor `Δ¹ ⟶ Δ¹` at `1` with the constant unit, and no
  other functor or unit; the identity of `Δ¹` is refused.  Along the inclusion of the vertex `1`
  the right Kan extension of the vertex `0` is the constant functor at `0`, and no other.
* Along the functor `Δ¹ ⟶ Δ⁰` to the point, for the identity of `Δ¹`, a diagram with two
  objects: the left Kan extension is its colimit, the vertex `1`, and the right Kan extension its
  limit, the vertex `0`; each value is forced, and the other vertex is refused.
* Into the point `Δ⁰` every pair is a left and a right Kan extension.
* Nothing is a Kan extension when one of the three simplicial sets is the inner horn `Λ[2, 1]`,
  which is not a quasi-category.
* Outside preorders, along `∅ ⟶ Δ⁰` into any quasi-category `E`: the left Kan extensions of the
  empty diagram are the initial vertices of `E` and the right ones the terminal vertices.  In the
  nerve of a category these are the initial and the terminal objects.  So in the nerve of the
  category of types the one-point type is a right Kan extension and `Bool`, to which every type
  maps, is not; and the point of the classifying space of a non-trivial monoid, which has an edge
  to and from every vertex, is neither a left nor a right Kan extension.
* For all functors: the vertex of a left Kan extension in the comma has an edge to every vertex,
  two such edges are homotopic, and the space of them is a Kan complex in which every sphere
  bounds; dually for right Kan extensions.  Two left, or two right, Kan extensions of one functor
  are joined by natural transformations in both directions.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

namespace KanExtensionSanity

/-- Restriction of exponentials is precomposition. -/
private theorem curry_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- `curry_eHomWhiskerRight`, followed by a map. -/
private theorem curry_eHomWhiskerRight_assoc {A A' W B Z : SSet.{u}} (f : A' ⟶ A)
    (k : A ⊗ W ⟶ B) (h : sHom A' B ⟶ Z) :
    curry k ≫ eHomWhiskerRight SSet f B ≫ h = curry (f ▷ W ≫ k) ≫ h := by
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (curry_eHomWhiskerRight f k))

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
private theorem toEHomStdSimplexZero_eq (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- Composing with the constant map `B ⟶ B^{Δ⁰}`. -/
private theorem comp_curry_snd {X B : SSet.{u}} (g : X ⟶ B) :
    g ≫ curry (snd Δ[0] B) = curry (snd Δ[0] X ≫ g) := by
  rw [← curry_natural_left, whiskerLeft_snd]

/-- Restricting an uncurried unit along a vertex `c` of `Δ¹`. -/
private theorem restrict_unit {D E : SSet.{u}} (c : Δ[0] ⟶ Δ[1]) (η : Δ[1] ⊗ D ⟶ E) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ D ◁ c ▷ Δ[0] ≫
      lift (snd D (Δ[1] ⊗ Δ[0]) ≫ fst Δ[1] Δ[0]) (fst D (Δ[1] ⊗ Δ[0])) ≫ η = c ▷ D ≫ η := by
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- Restricting the uncurried `Φ`. -/
private theorem restrict_snd {D E : SSet.{u}} (Φ : D ⟶ E) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ D ◁ snd Δ[0] Δ[0] ≫ fst D Δ[0] ≫ Φ =
      snd Δ[0] D ≫ Φ := by
  simp

/-- Restricting the uncurried `Ψ ∘ F`. -/
private theorem restrict_snd_F {C D E : SSet.{u}} (F : D ⟶ C) (Ψ : C ⟶ E) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫ D ◁ snd Δ[0] Δ[0] ≫ F ▷ Δ[0] ≫ fst C Δ[0] ≫ Ψ =
      snd Δ[0] D ≫ F ≫ Ψ := by
  simp

/-- A map to the point from a terminal simplicial set is a trivial fibration. -/
private theorem trivialFibrations_toUnit_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal hX isTerminalTensorUnit (toUnit X)
  MorphismProperty.rlp_of_isIso _ _

/-- Restricting the uncurried `Φ`, before simplification. -/
private theorem restrict_snd' {D E : SSet.{u}} (Φ : D ⟶ E) :
    lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫
      uncurry (uncurry (curry (snd Δ[0] Δ[0] ≫ curry (fst D Δ[0] ≫ Φ)))) = snd Δ[0] D ≫ Φ := by
  simp [uncurry_natural_left]

/-- The two equations of a vertex of a comma. -/
private theorem comma_condition {E' F' B : SSet.{u}} {p : E' ⟶ B} {q : F' ⟶ B}
    (x : Δ[0] ⟶ comma p q) :
    x ≫ comma.toArrow p q ≫ B.evVertex 0 =
        x ≫ comma.toProd p q ≫ fst _ _ ≫ p ≫ B.toEHomStdSimplexZero ∧
      x ≫ comma.toArrow p q ≫ B.evVertex 1 =
        x ≫ comma.toProd p q ≫ snd _ _ ≫ q ≫ B.toEHomStdSimplexZero := by
  constructor
  · rw [← lift_fst (B.evVertex 0) (B.evVertex 1), ← tensorHom_fst (p ≫ _) (q ≫ _)]
    exact x ≫= pullback.condition_assoc _
  · rw [← lift_snd (B.evVertex 0) (B.evVertex 1), ← tensorHom_snd (p ≫ _) (q ≫ _)]
    exact x ≫= pullback.condition_assoc _

/-- The vertex `i` of `Δ[1]`. -/
private noncomputable abbrev vtx (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- A map into a standard simplex is determined by its values on vertices. -/
private theorem hom_ext_stdSimplex {Y : SSet.{u}} {n : ℕ} {f g : Y ⟶ Δ[n]}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y
  induction d using Opposite.rec with | op d => ?_
  apply stdSimplex.ext
  intro k
  have := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => s 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

/-- The vertices `(vtx i, w)` of `Δ[1] × W` are the values of `lift (const (vtx i)) (𝟙 W)`. -/
private theorem vertex_prod_eq {W : SSet.{u}} (i : Fin 2) (w : W _⦋0⦌) :
    ((stdSimplex.obj₀Equiv.symm i, w) : ((Δ[1] : SSet.{u}) ⊗ W) _⦋0⦌) =
      (lift (const (vtx i)) (𝟙 W)).app _ w := by
  refine Prod.ext (stdSimplex.ext _ _ fun k => ?_) rfl
  fin_cases k
  rfl

/-- Evaluating a family of edges at a vertex of `Δ¹` is precomposing its uncurried form. -/
private theorem comp_eval {W X : SSet.{u}} (g : W ⟶ (ihom Δ[1]).obj X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- A vertex of a path space of `Δ[1]`, composed with evaluation at `vtx i`. -/
private theorem homSpace_eval {W : SSet.{u}} {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (z : W ⟶ homSpace Δ[1] a b) :
    lift (const (vtx 0)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const a ∧
      lift (const (vtx 1)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const b := by
  rw [← comp_eval, ← comp_eval]
  exact ⟨z ≫= pullback.condition_assoc (fst _ _), z ≫= pullback.condition_assoc (snd _ _)⟩

/-- Two maps into a path space of `Δ[1]` agree. -/
private theorem homSpace_hom_ext {W : SSet.{u}} {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (x y : W ⟶ homSpace Δ[1] a b) : x = y := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply hom_ext_stdSimplex
  rintro ⟨p, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  rw [vertex_prod_eq]
  fin_cases i
  · exact congrArg (fun f => f.app _ w) ((homSpace_eval x).1.trans (homSpace_eval y).1.symm)
  · exact congrArg (fun f => f.app _ w) ((homSpace_eval x).2.trans (homSpace_eval y).2.symm)

/-- The constant self-map of `Δ[1]` at `vtx i` sends every vertex to `vtx i`. -/
private theorem const_app_vtx (i j : Fin 2) :
    (const (vtx i)).app _ (vtx j) = (vtx i : (Δ[1] : SSet.{u}) _⦋0⦌) :=
  stdSimplex.ext _ _ fun k => by fin_cases k; rfl

/-- A map into a path space of `Δ[1]` from a self-map of `Δ[1]` with the given endpoints. -/
private noncomputable def homSpaceLift (W : SSet.{u}) {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (m : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (h0 : m.app _ (vtx 0) = a) (h1 : m.app _ (vtx 1) = b) :
    W ⟶ homSpace Δ[1] a b :=
  pullback.lift (curry (fst _ _ ≫ m)) (stdSimplex.isTerminalObj₀.from W) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const, comp_eval, uncurry_curry,
        lift_fst_assoc, const_comp, h0]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const, comp_eval, uncurry_curry,
        lift_fst_assoc, const_comp, h1])

/-- The vertex `0` of `Δ[1]` is initial. -/
private theorem isHomInitial_vtx_zero : IsHomInitial (Δ[1] : SSet.{u}) (vtx 0) := by
  intro w
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases j
  · exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
      (fun W => homSpaceLift W (const (vtx 0)) (const_app_vtx _ _) (const_app_vtx _ _))
      (fun _ _ => homSpace_hom_ext _ _))
  · exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
      (fun W => homSpaceLift W (𝟙 _) rfl rfl) (fun _ _ => homSpace_hom_ext _ _))

/-- The vertex `1` of `Δ[1]` is terminal. -/
private theorem isHomTerminal_vtx_one (w : (Δ[1] : SSet.{u}) _⦋0⦌) :
    trivialFibrations (toUnit (homSpace Δ[1] w (vtx 1))) := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases j
  · exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
      (fun W => homSpaceLift W (𝟙 _) rfl rfl) (fun _ _ => homSpace_hom_ext _ _))
  · exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
      (fun W => homSpaceLift W (const (vtx 1)) (const_app_vtx _ _) (const_app_vtx _ _))
      (fun _ _ => homSpace_hom_ext _ _))

/-- Two maps into a product of terminal simplicial sets agree. -/
private theorem hom_ext_tensor_of_isTerminal {A B W : SSet.{u}} (hA : IsTerminal A)
    (hB : IsTerminal B) (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A product of terminal simplicial sets is terminal. -/
private noncomputable def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A)
    (hB : IsTerminal B) : IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun W => lift (hA.from W) (hB.from W))
    (fun _ _ => hom_ext_tensor_of_isTerminal hA hB _ _)

/-- Evaluation of a family of maps `A ⟶ X` along `t`. -/
private theorem comp_lift_ev {A W X : SSet.{u}} (g : W ⟶ (ihom A).obj X)
    (t : (ihom A).obj X ⟶ A) :
    g ≫ lift t (𝟙 _) ≫ (ihom.ev A).app X = lift (g ≫ t) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluation at the vertex of `Δ⁰`, `X^{Δ⁰} ⟶ X`. -/
private noncomputable abbrev evZero (X : SSet.{u}) : (ihom Δ[0]).obj X ⟶ X :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app X

/-- Evaluation of an uncurried family at the vertex of `Δ⁰`. -/
private theorem comp_evZero {W X : SSet.{u}} (g : Δ[0] ⊗ W ⟶ X) :
    curry g ≫ evZero X = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 W) ≫ g := by
  rw [evZero, comp_lift_ev, uncurry_curry]
  congr 2

/-- Evaluation at the vertex of `Δ⁰` is an isomorphism `X^{Δ⁰} ≅ X`. -/
private noncomputable def evZeroIso (X : SSet.{u}) : (ihom Δ[0]).obj X ≅ X where
  hom := evZero X
  inv := curry (snd _ _)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev, evZero,
      ← Category.assoc]
    conv_rhs => rw [← Category.id_comp ((ihom.ev Δ[0]).app X)]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
  inv_hom_id := by
    rw [comp_evZero, lift_snd]

/-- `Δ⁰ × X ⟶ X` is an isomorphism. -/
private instance (X : SSet.{u}) : IsIso (snd (Δ[0] : SSet.{u}) X) :=
  ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl, rfl⟩

/-- `X × Δ⁰ ⟶ X` is an isomorphism. -/
private instance (X : SSet.{u}) : IsIso (fst X (Δ[0] : SSet.{u})) :=
  ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _),
    CartesianMonoidalCategory.hom_ext _ _ rfl (stdSimplex.isTerminalObj₀.hom_ext _ _), rfl⟩

/-- Over a terminal `B`, the projection of a comma to the product of its legs is an iso. -/
private theorem isIso_comma_toProd {X Y B : SSet.{u}} (hB : IsTerminal B) (p : X ⟶ B) (q : Y ⟶ B) :
    IsIso (comma.toProd p q) := by
  have : IsIso (lift (B.evVertex 0) (B.evVertex 1)) :=
    isIso_of_isTerminal (hB.isTerminalObj (ihom Δ[1]) B)
      (isTerminalTensor (hB.isTerminalObj (ihom Δ[0]) B) (hB.isTerminalObj (ihom Δ[0]) B)) _
  unfold comma.toProd comma
  infer_instance

/-- A map `f : X ⟶ Y` induces maps of path spaces. -/
private noncomputable def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

/-- An isomorphism induces isomorphisms of path spaces. -/
private instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) :
    IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- Contractible path spaces are carried along an isomorphism. -/
private theorem contractible_of_iso {P Q : SSet.{u}} (e : P ≅ Q) (a b : P _⦋0⦌)
    (h : trivialFibrations (toUnit (homSpace Q (e.hom.app _ a) (e.hom.app _ b)))) :
    trivialFibrations (toUnit (homSpace P a b)) := by
  rw [show toUnit (homSpace P a b) = homSpaceMap e.hom a b ≫ toUnit _ from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Contractible path spaces are carried forward along an isomorphism. -/
private theorem contractible_map_of_iso {P Q : SSet.{u}} (e : P ≅ Q) (a b : P _⦋0⦌)
    (h : trivialFibrations (toUnit (homSpace P a b))) :
    trivialFibrations (toUnit (homSpace Q (e.hom.app _ a) (e.hom.app _ b))) := by
  rw [show toUnit (homSpace Q (e.hom.app _ a) (e.hom.app _ b)) =
    inv (homSpaceMap e.hom a b) ≫ toUnit _ from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Initial vertices are carried along an isomorphism. -/
private theorem isHomInitial_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial Q (e.hom.app _ v)) : IsHomInitial P v := fun w =>
  contractible_of_iso e v w (h _)

/-- A contractible simplicial set has a vertex. -/
private theorem nonempty_of_contractible {H : SSet.{u}} (h : trivialFibrations (toUnit H)) :
    Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- `Hom_{Δ[1]}(1, 0)` is not contractible: `Δ[1]` has no edge `1 → 0`. -/
private theorem not_contractible_homSpace_one_zero :
    ¬ trivialFibrations (toUnit (homSpace (Δ[1] : SSet.{u}) (vtx 1) (vtx 0))) := fun h => by
  obtain ⟨z⟩ := nonempty_of_contractible h
  obtain ⟨h0, h1⟩ := homSpace_eval (yonedaEquiv.symm z)
  set g := uncurry (yonedaEquiv.symm z ≫ pullback.fst _ _)
  let p : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) _⦋1⦌ :=
    (stdSimplex.objMk OrderHom.id, stdSimplex.const 0 0 _)
  have key (i : Fin 2) : (g.app _ p) i = i.rev := by
    have e : ((Δ[1] : SSet.{u}) ⊗ Δ[0]).map (SimplexCategory.δ i.rev).op p =
        (lift (const (vtx i)) (𝟙 Δ[0])).app _ (stdSimplex.const 0 0 _) :=
      Prod.ext (stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl)
        (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
    have n := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0)
      (NatTrans.naturality_apply g (SimplexCategory.δ i.rev).op p)
    rw [e] at n
    have h3 : (g.app _ p) i =
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ i.rev).op (g.app _ p)) 0 := by
      fin_cases i <;> rfl
    rw [h3, ← n]
    fin_cases i
    · exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
        (f.app (Opposite.op ⦋0⦌) (stdSimplex.const 0 0 _)) 0) h0
    · exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
        (f.app (Opposite.op ⦋0⦌) (stdSimplex.const 0 0 _)) 0) h1
  have hmono : (g.app _ p) 0 ≤ (g.app _ p) 1 :=
    stdSimplex.monotone_apply (g.app _ p) (show (0 : Fin 2) ≤ 1 by decide)
  rw [key 0, key 1] at hmono
  exact absurd hmono (by decide)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
private noncomputable def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B)
    (g : Q ⟶ A ⊗ B) (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A)
    (hB : IsTerminal B) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor_of_isTerminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Every vertex of a terminal simplicial set is initial. -/
private theorem isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v := fun _ =>
  trivialFibrations_toUnit_of_isTerminal
    (isTerminalPullback _ _ (hX.isTerminalObj (ihom Δ[1]) X) stdSimplex.isTerminalObj₀ hX hX)

/-- The empty simplicial set. -/
private abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- Exponentials out of the empty simplicial set are terminal. -/
private noncomputable def isTerminalIhomEmpty (Y : SSet.{u}) :
    IsTerminal ((ihom emptySSet).obj Y) :=
  IsTerminal.ofIso isTerminalTensorUnit
    (powZero (C := SSet.{u}) (B := Y) Subcomplex.isInitialBot).symm

/-- The standard simplex `Δⁿ`, the nerve of a finite chain, is a quasi-category. -/
private theorem quasicategory_stdSimplex (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} n).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve.{u} n).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- The empty simplicial set is a quasi-category: no horn maps to it. -/
private theorem quasicategory_emptySSet : Quasicategory emptySSet.{u} where
  hornFilling' n i σ₀ _ _ := (σ₀.app _ (horn.const n i 0 (Opposite.op ⦋0⦌))).2.elim

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a retraction of `Δ²` onto it would send the
top simplex to a simplex of the horn with all three vertices. -/
private theorem not_quasicategory_horn : ¬ Quasicategory (Λ[2, 1] : SSet.{u}) := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

variable {C D E : SSet.{u}}

/-- Over a terminal `E^D`, the vertex `(Ψ, η)` of `Φ ↓ F^*`. -/
private noncomputable def leftVertex (hB : IsTerminal ((ihom D).obj E)) (F : D ⟶ C)
    (Φ : D ⟶ E) (Ψ : C ⟶ E) (η : Δ[1] ⊗ D ⟶ E) :
    (comma (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E) (eHomWhiskerRight SSet F E)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)))
    (lift (𝟙 _) (curry (fst C Δ[0] ≫ Ψ)))
    (hom_ext_tensor_of_isTerminal (hB.isTerminalObj (ihom Δ[0]) _)
      (hB.isTerminalObj (ihom Δ[0]) _) _ _))

/-- Over a terminal `E^D`, `(Ψ, η)` is a left Kan extension once its vertex is initial. -/
private theorem isLeftKanExtension_of_leftVertex (hC : Quasicategory C)
    (hD : Quasicategory D) (hE : Quasicategory E) (hB : IsTerminal ((ihom D).obj E))
    (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E) (η : Δ[1] ⊗ D ⟶ E)
    (h : IsHomInitial _ (leftVertex hB F Φ Ψ η)) : IsLeftKanExtension F Φ Ψ η :=
  ⟨hC, hD, hE, _, (by rw [leftVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _),
    (by rw [leftVertex]; erw [Equiv.symm_apply_apply]
        exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)), h⟩

/-- Over a terminal `E^D`, the vertex `(Ψ, ε)` of `F^* ↓ Φ`. -/
private noncomputable def rightVertex (hB : IsTerminal ((ihom D).obj E)) (F : D ⟶ C)
    (Φ : D ⟶ E) (Ψ : C ⟶ E) (ε : Δ[1] ⊗ D ⟶ E) :
    (comma (eHomWhiskerRight SSet F E) (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)))
    (lift (curry (fst C Δ[0] ≫ Ψ)) (𝟙 _))
    (hom_ext_tensor_of_isTerminal (hB.isTerminalObj (ihom Δ[0]) _)
      (hB.isTerminalObj (ihom Δ[0]) _) _ _))

/-- Over a terminal `E^D`, `(Ψ, ε)` is a right Kan extension once its vertex is terminal. -/
private theorem isRightKanExtension_of_rightVertex (hC : Quasicategory C)
    (hD : Quasicategory D) (hE : Quasicategory E) (hB : IsTerminal ((ihom D).obj E))
    (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E) (ε : Δ[1] ⊗ D ⟶ E)
    (h : ∀ w, trivialFibrations (toUnit (homSpace _ w (rightVertex hB F Φ Ψ ε)))) :
    IsRightKanExtension F Φ Ψ ε :=
  ⟨hC, hD, hE, _,
    (by rw [rightVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _),
    (by rw [rightVertex]; erw [Equiv.symm_apply_apply]
        exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)), h⟩

/-- The image in `E` of a vertex of a comma whose functor component is `Ψ : Δ⁰ ⟶ E`. -/
private theorem app_vertex {Q X : SSet.{u}} (r : Q ⟶ (ihom Δ[0]).obj X) (v : Q _⦋0⦌)
    (Ψ : Δ[0] ⟶ X) (h : yonedaEquiv.symm v ≫ r = curry (fst Δ[0] Δ[0] ≫ Ψ)) :
    (r ≫ evZero X).app _ v = yonedaEquiv Ψ := by
  rw [← Equiv.apply_symm_apply yonedaEquiv v, ← yonedaEquiv_comp, reassoc_of% h, comp_evZero,
    lift_fst_assoc,
    show stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]

end KanExtensionSanity

open KanExtensionSanity

variable {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E)

/-- Characterisation: the unit `η` of a left Kan extension runs from `Φ` (vertex `0` of `Δ¹`) to
`Ψ ∘ F` (vertex `1`). -/
theorem IsLeftKanExtension.unit {Ψ : C ⟶ E} {η : Δ[1] ⊗ D ⟶ E}
    (h : IsLeftKanExtension F Φ Ψ η) :
    stdSimplex.δ 1 ▷ D ≫ η = snd _ _ ≫ Φ ∧ stdSimplex.δ 0 ▷ D ≫ η = snd _ _ ≫ F ≫ Ψ := by
  obtain ⟨-, -, -, v, hA, hP, -⟩ := h
  obtain ⟨c0, c1⟩ := comma_condition (yonedaEquiv.symm v)
  rw [reassoc_of% hA, evVertex, toEHomStdSimplexZero_eq] at c0 c1
  erw [curry_eHomWhiskerRight] at c0 c1
  rw [reassoc_of% hP] at c1
  erw [curry_eHomWhiskerRight_assoc] at c1
  have ht : yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [reassoc_of% ht] at c0
  erw [comp_curry_snd] at c0 c1
  replace c0 := congrArg (fun g => uncurry (uncurry g)) c0
  replace c1 := congrArg (fun g => uncurry (uncurry g)) c1
  simp only [uncurry_curry, uncurry_natural_left] at c0 c1
  rw [← stdSimplex.δ_one_eq_const] at c0
  rw [← stdSimplex.δ_zero_eq_const] at c1
  refine ⟨?_, ?_⟩
  · simpa only [restrict_unit, restrict_snd] using lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= c0
  · simpa only [restrict_unit, restrict_snd_F] using
      lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= c1

/-- Characterisation: the counit `ε` of a right Kan extension runs from `Ψ ∘ F` (vertex `0` of `Δ¹`)
to `Φ` (vertex `1`). -/
theorem IsRightKanExtension.counit {Ψ : C ⟶ E} {ε : Δ[1] ⊗ D ⟶ E}
    (h : IsRightKanExtension F Φ Ψ ε) :
    stdSimplex.δ 0 ▷ D ≫ ε = snd _ _ ≫ Φ ∧ stdSimplex.δ 1 ▷ D ≫ ε = snd _ _ ≫ F ≫ Ψ := by
  obtain ⟨-, -, -, v, hA, hP, -⟩ := h
  obtain ⟨c0, c1⟩ := comma_condition (yonedaEquiv.symm v)
  rw [reassoc_of% hA, evVertex, toEHomStdSimplexZero_eq] at c0 c1
  erw [curry_eHomWhiskerRight] at c0 c1
  rw [reassoc_of% hP] at c0
  erw [curry_eHomWhiskerRight_assoc] at c0
  have ht : yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [reassoc_of% ht] at c1
  erw [comp_curry_snd] at c0 c1
  replace c0 := congrArg (fun g => uncurry (uncurry g)) c0
  replace c1 := congrArg (fun g => uncurry (uncurry g)) c1
  simp only [uncurry_curry, uncurry_natural_left] at c0 c1
  rw [← stdSimplex.δ_one_eq_const] at c0
  rw [← stdSimplex.δ_zero_eq_const] at c1
  refine ⟨?_, ?_⟩
  · have := lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= c1
    exact this.trans (restrict_snd' Φ)
  · simpa only [restrict_unit, restrict_snd_F] using
      lift (snd _ _) (lift (fst _ _) (fst _ _)) ≫= c0

/-- Degenerate: into the terminal quasi-category `Δ⁰` every pair `(Ψ, η)` is a left Kan
extension. -/
theorem isLeftKanExtension_of_terminal [hC : Quasicategory C] [hD : Quasicategory D]
    (Φ : D ⟶ Δ[0]) (Ψ : C ⟶ Δ[0]) (η : Δ[1] ⊗ D ⟶ Δ[0]) :
    IsLeftKanExtension F Φ Ψ η := by
  have hB := stdSimplex.isTerminalObj₀.isTerminalObj (ihom D) Δ[0]
  refine isLeftKanExtension_of_leftVertex hC hD (quasicategory_stdSimplex 0) hB F Φ Ψ η
    (isHomInitial_of_isTerminal ?_ _)
  have := isIso_comma_toProd hB (curry (fst D Δ[0] ≫ Φ)) (eHomWhiskerRight SSet F Δ[0])
  exact IsTerminal.ofIso (isTerminalTensor stdSimplex.isTerminalObj₀
    (stdSimplex.isTerminalObj₀.isTerminalObj (ihom C) Δ[0]))
    (asIso (comma.toProd (curry (fst D Δ[0] ≫ Φ)) (eHomWhiskerRight SSet F Δ[0]))).symm

/-- Along `∅ → Δ⁰` into `Δ¹`, the vertex `0` (the initial object of `Δ¹`) is a left Kan extension
of the empty diagram, whatever the (empty) unit. -/
theorem isLeftKanExtension_vertex_zero (F : emptySSet.{u} ⟶ Δ[0]) (Φ : emptySSet.{u} ⟶ Δ[1])
    (η : Δ[1] ⊗ emptySSet.{u} ⟶ Δ[1]) : IsLeftKanExtension F Φ (stdSimplex.δ 1) η := by
  have hB := isTerminalIhomEmpty.{u} Δ[1]
  refine isLeftKanExtension_of_leftVertex (quasicategory_stdSimplex 0) quasicategory_emptySSet
    (quasicategory_stdSimplex 1) hB F Φ _ η ?_
  have := isIso_comma_toProd hB (curry (fst _ Δ[0] ≫ Φ)) (eHomWhiskerRight SSet F Δ[1])
  let e := asIso (comma.toProd (curry (fst _ Δ[0] ≫ Φ)) (eHomWhiskerRight SSet F Δ[1])) ≪≫
    asIso (snd _ _) ≪≫ evZeroIso Δ[1]
  refine isHomInitial_of_iso e ?_
  have hP : yonedaEquiv.symm (leftVertex hB F Φ (stdSimplex.δ 1) η) ≫ comma.toProd _ _ ≫
      snd _ _ = curry (fst _ Δ[0] ≫ stdSimplex.δ 1) := by
    rw [leftVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)
  have hv : e.hom.app _ (leftVertex hB F Φ (stdSimplex.δ 1) η) = vtx 0 := by
    refine (app_vertex (comma.toProd _ _ ≫ snd _ _) _ (stdSimplex.δ 1) ?_).trans ?_
    · exact hP
    · rw [stdSimplex.δ_one_eq_const, yonedaEquiv_const]
  rw [hv]
  exact isHomInitial_vtx_zero

/-- Along `∅ → Δ⁰` into `Δ¹`, the vertex `1` (the terminal object of `Δ¹`) is a right Kan
extension of the empty diagram. -/
theorem isRightKanExtension_vertex_one (F : emptySSet.{u} ⟶ Δ[0]) (Φ : emptySSet.{u} ⟶ Δ[1])
    (ε : Δ[1] ⊗ emptySSet.{u} ⟶ Δ[1]) : IsRightKanExtension F Φ (stdSimplex.δ 0) ε := by
  have hB := isTerminalIhomEmpty.{u} Δ[1]
  refine isRightKanExtension_of_rightVertex (quasicategory_stdSimplex 0) quasicategory_emptySSet
    (quasicategory_stdSimplex 1) hB F Φ _ ε fun w => ?_
  have hI := isIso_comma_toProd hB (eHomWhiskerRight SSet F Δ[1])
    (curry (fst _ Δ[0] ≫ Φ) : Δ[0] ⟶ sHom _ Δ[1])
  let e := @asIso _ _ _ _ _ hI ≪≫
    asIso (fst _ _) ≪≫ evZeroIso Δ[1]
  refine contractible_of_iso e _ _ ?_
  have hP : yonedaEquiv.symm (rightVertex hB F Φ (stdSimplex.δ 0) ε) ≫ comma.toProd _ _ ≫
      fst _ _ = curry (fst _ Δ[0] ≫ stdSimplex.δ 0) := by
    rw [rightVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)
  have hv : e.hom.app _ (rightVertex hB F Φ (stdSimplex.δ 0) ε) = vtx 1 := by
    refine (app_vertex (comma.toProd _ _ ≫ fst _ _) _ (stdSimplex.δ 0) ?_).trans ?_
    · exact hP
    · rw [stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
  rw [hv]
  exact isHomTerminal_vtx_one _

/-- Non-instance: along `∅ → Δ⁰` into `Δ¹`, the vertex `1` is not a left Kan extension (it is not
initial). -/
theorem not_isLeftKanExtension_vertex_one (F : emptySSet.{u} ⟶ Δ[0])
    (Φ : emptySSet.{u} ⟶ Δ[1]) (η : Δ[1] ⊗ emptySSet.{u} ⟶ Δ[1]) :
    ¬ IsLeftKanExtension F Φ (stdSimplex.δ 0) η := by
  rintro ⟨-, -, -, v, -, hP, hv⟩
  have := isIso_comma_toProd (isTerminalIhomEmpty.{u} Δ[1]) (curry (fst _ Δ[0] ≫ Φ))
    (eHomWhiskerRight SSet F Δ[1])
  let e := asIso (comma.toProd (curry (fst _ Δ[0] ≫ Φ)) (eHomWhiskerRight SSet F Δ[1])) ≪≫
    asIso (snd _ _) ≪≫ evZeroIso Δ[1]
  have hv1 : e.hom.app _ v = vtx 1 := by
    refine (app_vertex (comma.toProd _ _ ≫ snd _ _) _ (stdSimplex.δ 0) ?_).trans ?_
    · exact hP
    · rw [stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
  apply not_contractible_homSpace_one_zero.{u}
  refine contractible_of_iso e.symm _ _ ?_
  rw [← hv1, Iso.symm_hom, Iso.hom_inv_id_app_apply]
  exact hv _

/-- Non-instance: along `∅ → Δ⁰` into `Δ¹`, the vertex `0` is not a right Kan extension (it is
not terminal). -/
theorem not_isRightKanExtension_vertex_zero (F : emptySSet.{u} ⟶ Δ[0])
    (Φ : emptySSet.{u} ⟶ Δ[1]) (ε : Δ[1] ⊗ emptySSet.{u} ⟶ Δ[1]) :
    ¬ IsRightKanExtension F Φ (stdSimplex.δ 1) ε := by
  rintro ⟨-, -, -, v, -, hP, hv⟩
  have hI := isIso_comma_toProd (isTerminalIhomEmpty.{u} Δ[1]) (eHomWhiskerRight SSet F Δ[1])
    (curry (fst _ Δ[0] ≫ Φ) : Δ[0] ⟶ sHom _ Δ[1])
  let e := @asIso _ _ _ _ _ hI ≪≫
    asIso (fst _ _) ≪≫ evZeroIso Δ[1]
  have hv0 : e.hom.app _ v = vtx 0 := by
    refine (app_vertex (comma.toProd _ _ ≫ fst _ _) _ (stdSimplex.δ 1) ?_).trans ?_
    · exact hP
    · rw [stdSimplex.δ_one_eq_const, yonedaEquiv_const]
  apply not_contractible_homSpace_one_zero.{u}
  have h := contractible_map_of_iso e _ _ (hv (e.inv.app _ (vtx 1)))
  rw [hv0, Iso.inv_hom_id_app_apply] at h
  exact h

/-- Non-instance: along `𝟙 : Δ⁰ → Δ⁰`, for `Φ` the vertex `1` of `Δ¹`, the edge `0 → 1` is not the
unit of a left Kan extension `Ψ = 0`: it does not start at `Φ`. -/
theorem not_isLeftKanExtension_wrong_unit :
    ¬ IsLeftKanExtension (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ 0) (stdSimplex.δ 1)
      (fst Δ[1] Δ[0]) := fun h => by
  have := congrArg (fun f : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ Δ[1] =>
    (f.app (Opposite.op ⦋0⦌) (stdSimplex.const 0 0 _, stdSimplex.const 0 0 _)) 0) h.unit.1
  exact absurd this (by decide +kernel)

/-- Non-instance: along `𝟙 : Δ⁰ → Δ⁰`, for `Φ` the vertex `0` of `Δ¹`, the edge `0 → 1` is not the
counit of a right Kan extension `Ψ = 1`: it does not end at `Φ`. -/
theorem not_isRightKanExtension_wrong_counit :
    ¬ IsRightKanExtension (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ 1) (stdSimplex.δ 0)
      (fst Δ[1] Δ[0]) := fun h => by
  have := congrArg (fun f : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ Δ[1] =>
    (f.app (Opposite.op ⦋0⦌) (stdSimplex.const 0 0 _, stdSimplex.const 0 0 _)) 0) h.counit.1
  exact absurd this (by decide +kernel)

/-- The colimit of the empty diagram, with the empty simplicial set written out: along `∅ → Δ⁰`
into `Δ¹`, the vertex `0` is a left Kan extension. It is the initial object of `Δ¹`; it is not a
terminal one, `Δ¹` having no edge `1 → 0`. -/
theorem isLeftKanExtension_vertex_zero_bot
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[1])
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[1]) :
    IsLeftKanExtension F Φ (stdSimplex.δ 1) η :=
  isLeftKanExtension_vertex_zero F Φ η

/-- The limit of the empty diagram, with the empty simplicial set written out: along `∅ → Δ⁰`
into `Δ¹`, the vertex `1` is a right Kan extension. It is the terminal object of `Δ¹`; it is not
an initial one, `Δ¹` having no edge `1 → 0`. -/
theorem isRightKanExtension_vertex_one_bot
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[1])
    (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[1]) :
    IsRightKanExtension F Φ (stdSimplex.δ 0) ε :=
  isRightKanExtension_vertex_one F Φ ε

/-- Degenerate: into the terminal quasi-category `Δ⁰` every pair `(Ψ, ε)` is a right Kan
extension. -/
theorem isRightKanExtension_of_terminal [hC : Quasicategory C] [hD : Quasicategory D]
    (Φ : D ⟶ Δ[0]) (Ψ : C ⟶ Δ[0]) (ε : Δ[1] ⊗ D ⟶ Δ[0]) :
    IsRightKanExtension F Φ Ψ ε := by
  have hB := stdSimplex.isTerminalObj₀.isTerminalObj (ihom D) Δ[0]
  refine isRightKanExtension_of_rightVertex hC hD (quasicategory_stdSimplex 0) hB F Φ Ψ ε
    fun w => ?_
  have hI := isIso_comma_toProd hB (eHomWhiskerRight SSet F Δ[0])
    (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D Δ[0])
  have hQ : IsTerminal (comma (eHomWhiskerRight SSet F Δ[0])
      (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D Δ[0])) :=
    IsTerminal.ofIso (isTerminalTensor (stdSimplex.isTerminalObj₀.isTerminalObj (ihom C) Δ[0])
      stdSimplex.isTerminalObj₀) (@asIso _ _ _ _ _ hI).symm
  exact trivialFibrations_toUnit_of_isTerminal
    (isTerminalPullback _ _ (hQ.isTerminalObj (ihom Δ[1]) _) stdSimplex.isTerminalObj₀ hQ hQ)

/-! ### Outside quasi-categories

The inner horn `Λ[2, 1]` is not a quasi-category.  In each test below the universal property holds
for every pair (the comma is a point), so the statements fail once a hypothesis is dropped. -/

/-- Outside the source's setting: no functor out of the horn `Λ[2, 1]` has a left Kan extension,
even into the point `Δ⁰`. -/
theorem not_isLeftKanExtension_of_horn_domain (F : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0])
    (Φ : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0]) (Ψ : (Δ[0] : SSet.{u}) ⟶ Δ[0])
    (η : Δ[1] ⊗ (Λ[2, 1] : SSet.{u}) ⟶ Δ[0]) : ¬ IsLeftKanExtension F Φ Ψ η :=
  fun h => not_quasicategory_horn h.2.1

/-- Outside the source's setting: there is no left Kan extension along a map to the horn
`Λ[2, 1]`, even into the point `Δ⁰`. -/
theorem not_isLeftKanExtension_of_horn_codomain (F : (Δ[0] : SSet.{u}) ⟶ Λ[2, 1])
    (Φ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) (Ψ : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0])
    (η : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ Δ[0]) : ¬ IsLeftKanExtension F Φ Ψ η :=
  fun h => not_quasicategory_horn h.1

/-- Outside the source's setting: there is no left Kan extension with values in the horn
`Λ[2, 1]`, even for the empty diagram along the identity of `∅`. -/
theorem not_isLeftKanExtension_of_horn_target
    (Φ Ψ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Λ[2, 1])
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Λ[2, 1]) :
    ¬ IsLeftKanExtension (𝟙 _) Φ Ψ η :=
  fun h => not_quasicategory_horn h.2.2.1

/-- Outside the source's setting: no functor out of the horn `Λ[2, 1]` has a right Kan extension,
even into the point `Δ⁰`. -/
theorem not_isRightKanExtension_of_horn_domain (F : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0])
    (Φ : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0]) (Ψ : (Δ[0] : SSet.{u}) ⟶ Δ[0])
    (ε : Δ[1] ⊗ (Λ[2, 1] : SSet.{u}) ⟶ Δ[0]) : ¬ IsRightKanExtension F Φ Ψ ε :=
  fun h => not_quasicategory_horn h.2.1

/-- Outside the source's setting: there is no right Kan extension along a map to the horn
`Λ[2, 1]`, even into the point `Δ⁰`. -/
theorem not_isRightKanExtension_of_horn_codomain (F : (Δ[0] : SSet.{u}) ⟶ Λ[2, 1])
    (Φ : (Δ[0] : SSet.{u}) ⟶ Δ[0]) (Ψ : (Λ[2, 1] : SSet.{u}) ⟶ Δ[0])
    (ε : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ Δ[0]) : ¬ IsRightKanExtension F Φ Ψ ε :=
  fun h => not_quasicategory_horn h.1

/-- Outside the source's setting: there is no right Kan extension with values in the horn
`Λ[2, 1]`, even for the empty diagram along the identity of `∅`. -/
theorem not_isRightKanExtension_of_horn_target
    (Φ Ψ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Λ[2, 1])
    (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Λ[2, 1]) :
    ¬ IsRightKanExtension (𝟙 _) Φ Ψ ε :=
  fun h => not_quasicategory_horn h.2.2.1

namespace KanExtensionIdComma

/-- Restriction of exponentials is precomposition. -/
theorem curry_comp_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq_curry (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- Composing with the constant map `B ⟶ B^{Δ⁰}`. -/
theorem comp_curry_snd' {X B : SSet.{u}} (g : X ⟶ B) :
    g ≫ curry (snd Δ[0] B) = curry (snd Δ[0] X ≫ g) := by
  rw [← curry_natural_left, whiskerLeft_snd]

/-- Maps that factor through `Δ⁰` by the same map agree. -/
theorem comp_eq_comp_of_stdSimplexZero {X Y : SSet.{u}} (f g : X ⟶ Δ[0]) (c : Δ[0] ⟶ Y) :
    f ≫ c = g ≫ c :=
  congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The pullback condition for the vertex of `c ↓ (𝟙 Δ⁰)^*` with constant unit at `c`. -/
theorem leftCond (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ≫
        lift ((sHom Δ[0] Δ[1]).evVertex 0) ((sHom Δ[0] Δ[1]).evVertex 1) =
      lift (𝟙 _) (curry (fst Δ[0] Δ[0] ≫ c)) ≫
        ((curry (fst Δ[0] Δ[0] ≫ c) ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero) ⊗ₘ
          (eHomWhiskerRight SSet (𝟙 Δ[0]) Δ[1] ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    erw [lift_fst, tensorHom_fst, lift_fst_assoc]
    rw [Category.id_comp, evVertex, toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd', curry_comp_eHomWhiskerRight]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_curry]
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    exact comp_eq_comp_of_stdSimplexZero _ _ c
  · rw [Category.assoc, Category.assoc, tensorHom_snd, lift_snd_assoc]
    erw [lift_snd]
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd', curry_comp_eHomWhiskerRight]

/-- The vertex `(c, constant unit at c)` of `c ↓ (𝟙 Δ⁰)^*`. -/
noncomputable def leftIdVertex (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    (comma (curry (fst Δ[0] Δ[0] ≫ c) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (𝟙 Δ[0]) Δ[1])) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (leftCond c))

/-- The components of `leftIdVertex`. -/
theorem leftIdVertex_spec (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    yonedaEquiv.symm (leftIdVertex c) ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ∧
      yonedaEquiv.symm (leftIdVertex c) ≫ comma.toProd _ _ ≫ snd _ _ =
        curry (fst Δ[0] Δ[0] ≫ c) := by
  refine ⟨?_, ?_⟩
  · rw [leftIdVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · rw [leftIdVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

/-- The vertex `i` of `Δ[1]`. -/
noncomputable abbrev pt (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- A map into a standard simplex is determined by its values on vertices. -/
theorem hom_ext_of_vertices {Y : SSet.{u}} {n : ℕ} {f g : Y ⟶ Δ[n]}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y
  induction d using Opposite.rec with | op d => ?_
  apply stdSimplex.ext
  intro k
  have := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => s 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

/-- Both faces of the degenerate edge on a vertex are that vertex. -/
theorem face_degen {W : SSet.{u}} (w : W _⦋0⦌) (i : Fin 2) :
    W.map (SimplexCategory.δ i).op (W.map (SimplexCategory.σ 0).op w) = w := by
  have e : SimplexCategory.δ i ≫ SimplexCategory.σ 0 = 𝟙 _ := by
    fin_cases i
    · exact SimplexCategory.δ_comp_σ_self
    · exact SimplexCategory.δ_comp_σ_succ
  change (W.map (SimplexCategory.σ 0).op ≫ W.map (SimplexCategory.δ i).op) w = w
  rw [← W.map_comp, ← op_comp, e, op_id, W.map_id]
  rfl

/-- A map `Δ⁰ × (Δ¹ × W) ⟶ Δ¹` that is constant at `1` on `Δ⁰ × ({0} × W)` is constant at `1`:
`Δ¹` has no edge `1 → 0`. -/
theorem eq_const_one {W : SSet.{u}} (G : Δ[0] ⊗ (Δ[1] ⊗ W) ⟶ Δ[1])
    (H : Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W) ≫ G = const (pt 1)) : G = const (pt 1) := by
  have h0 (a : (Δ[0] : SSet.{u}) _⦋0⦌) (w : W _⦋0⦌) :
      (G.app _ (a, (pt 0, w))) 0 = 1 := by
    have := congrArg (fun f => (f.app _ (a, (a, w))) 0) H
    have e0 : ((Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W)).app _ (a, (a, w)) :
        ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ W)) _⦋0⦌) = (a, (pt 0, w)) :=
      Prod.ext rfl (Prod.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl) rfl)
    change (G.app _ ((Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W)).app _ (a, (a, w)))) 0 = _ at this
    rw [e0] at this
    exact this.trans rfl
  apply hom_ext_of_vertices
  rintro ⟨a, p, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  apply stdSimplex.ext
  intro k
  fin_cases k
  fin_cases i
  · exact h0 a w
  · let z : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ W)) _⦋1⦌ :=
      ((Δ[0] : SSet.{u}).map (SimplexCategory.σ 0).op a,
        (stdSimplex.objMk OrderHom.id, W.map (SimplexCategory.σ 0).op w))
    have face (j : Fin 2) : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ W)).map (SimplexCategory.δ j.rev).op z =
        (a, (pt j, w)) :=
      Prod.ext (face_degen a _) (Prod.ext
        (stdSimplex.ext _ _ fun l => by fin_cases j <;> fin_cases l <;> rfl) (face_degen w _))
    have key (j : Fin 2) : (G.app _ z) j = (G.app _ (a, (pt j, w))) 0 := by
      have n := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0)
        (NatTrans.naturality_apply G (SimplexCategory.δ j.rev).op z)
      rw [face] at n
      refine Eq.trans ?_ n.symm
      fin_cases j <;> rfl
    have hmono : (G.app _ z) 0 ≤ (G.app _ z) 1 :=
      stdSimplex.monotone_apply (G.app _ z) (show (0 : Fin 2) ≤ 1 by decide)
    rw [key 0, key 1, h0 a w] at hmono
    have e1 : ∀ x : Fin 2, 1 ≤ x → x = 1 := by decide
    exact (e1 _ hmono).trans rfl

/-- The two equations of a family of vertices of a comma. -/
theorem comma_cond {E' F' B W : SSet.{u}} {p : E' ⟶ B} {q : F' ⟶ B} (x : W ⟶ comma p q) :
    x ≫ comma.toArrow p q ≫ B.evVertex 0 =
        x ≫ comma.toProd p q ≫ fst _ _ ≫ p ≫ B.toEHomStdSimplexZero ∧
      x ≫ comma.toArrow p q ≫ B.evVertex 1 =
        x ≫ comma.toProd p q ≫ snd _ _ ≫ q ≫ B.toEHomStdSimplexZero := by
  constructor
  · rw [← lift_fst (B.evVertex 0) (B.evVertex 1), ← tensorHom_fst (p ≫ _) (q ≫ _)]
    exact x ≫= pullback.condition_assoc _
  · rw [← lift_snd (B.evVertex 0) (B.evVertex 1), ← tensorHom_snd (p ≫ _) (q ≫ _)]
    exact x ≫= pullback.condition_assoc _

/-- Restriction along `𝟙` does nothing. -/
theorem comp_eHomWhiskerRight_id {W A X : SSet.{u}} (k : W ⟶ sHom A X) :
    k ≫ eHomWhiskerRight SSet (𝟙 A) X = k := by
  erw [← curry_uncurry k, curry_comp_eHomWhiskerRight]
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Maps into `X^{Δ⁰}` are told apart after restriction along `𝟙` and the constant map. -/
theorem cancel_restrict_id {W X : SSet.{u}} (g h : W ⟶ sHom Δ[0] X)
    (e : g ≫ eHomWhiskerRight SSet (𝟙 Δ[0]) X ≫ (sHom Δ[0] X).toEHomStdSimplexZero =
      h ≫ eHomWhiskerRight SSet (𝟙 Δ[0]) X ≫ (sHom Δ[0] X).toEHomStdSimplexZero) : g = h := by
  rw [← Category.assoc, ← Category.assoc, comp_eHomWhiskerRight_id, comp_eHomWhiskerRight_id,
    toEHomStdSimplexZero_eq_curry] at e
  erw [comp_curry_snd', comp_curry_snd'] at e
  have e2 : snd Δ[0] W ≫ g = snd Δ[0] W ≫ h := curry_injective (by exact e)
  have e' := lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫= e2
  simpa only [lift_snd_assoc, Category.id_comp] using e'

/-- In `c ↓ (𝟙 Δ⁰)^*` with `c` the vertex `1` of `Δ¹`, every family of arrows is constant. -/
theorem leftIdComma_toArrow {W : SSet.{u}}
    (x : W ⟶ comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (𝟙 Δ[0]) Δ[1])) :
    x ≫ comma.toArrow _ _ = curry (curry (const (pt 1))) := by
  have c0 := (comma_cond x).1
  simp only [← Category.assoc] at c0
  rw [evVertex, toEHomStdSimplexZero_eq_curry] at c0
  erw [← curry_uncurry (x ≫ comma.toArrow _ _), curry_comp_eHomWhiskerRight, comp_curry_snd']
    at c0
  replace c0 := congrArg uncurry (curry_injective c0)
  simp only [uncurry_natural_left, uncurry_curry] at c0
  have e1 {Y : SSet.{u}} (f : Y ⟶ Δ[0]) : f ≫ stdSimplex.δ 0 = const (pt 1) := by
    rw [stdSimplex.δ_zero_eq_const, comp_const]
  have c1 : Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W) ≫ uncurry (uncurry (x ≫ comma.toArrow _ _)) =
      const (pt 1) := by
    refine c0.trans ?_
    simp only [← Category.assoc]
    exact e1 _
  have h2 := congrArg (fun g => curry (curry g)) (eq_const_one _ c1)
  simp only [curry_uncurry] at h2
  exact h2

/-- In `c ↓ (𝟙 Δ⁰)^*` with `c` the vertex `1` of `Δ¹`, any two families of vertices agree. -/
theorem leftIdComma_hom_ext {W : SSet.{u}}
    (x y : W ⟶ comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (𝟙 Δ[0]) Δ[1])) : x = y := by
  have hA : x ≫ comma.toArrow _ _ = y ≫ comma.toArrow _ _ :=
    (leftIdComma_toArrow x).trans (leftIdComma_toArrow y).symm
  refine pullback.hom_ext hA
    (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  have cx := (comma_cond x).2
  rw [reassoc_of% hA, (comma_cond y).2] at cx
  apply cancel_restrict_id
  simp only [Category.assoc]
  exact cx.symm

/-- `c ↓ (𝟙 Δ⁰)^*` with `c` the vertex `1` of `Δ¹` is a point. -/
noncomputable def isTerminal_leftIdComma :
    IsTerminal (comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (𝟙 (Δ[0] : SSet.{u})) Δ[1])) :=
  IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫
      yonedaEquiv.symm (leftIdVertex (stdSimplex.δ 0)))
    (fun _ _ => leftIdComma_hom_ext _ _)

/-- A map to the point from a terminal simplicial set is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_terminal {X : SSet.{u}} (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal hX isTerminalTensorUnit (toUnit X)
  MorphismProperty.rlp_of_isIso _ _

/-- Two maps into a product of terminal simplicial sets agree. -/
theorem tensor_hom_ext_of_terminal {A B W : SSet.{u}} (hA : IsTerminal A)
    (hB : IsTerminal B) (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
noncomputable def isTerminal_pullback_of_terminal {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B)
    (g : Q ⟶ A ⊗ B) (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A)
    (hB : IsTerminal B) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (tensor_hom_ext_of_terminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_terminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v := fun _ =>
  trivialFibrations_toUnit_of_terminal
    (isTerminal_pullback_of_terminal _ _ (hX.isTerminalObj (ihom Δ[1]) X)
      stdSimplex.isTerminalObj₀ hX hX)

/-- The pullback condition for the vertex of `(𝟙 Δ⁰)^* ↓ c` with constant counit at `c`. -/
theorem rightCond (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ≫
        lift ((sHom Δ[0] Δ[1]).evVertex 0) ((sHom Δ[0] Δ[1]).evVertex 1) =
      lift (curry (fst Δ[0] Δ[0] ≫ c)) (𝟙 _) ≫
        ((eHomWhiskerRight SSet (𝟙 Δ[0]) Δ[1] ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero) ⊗ₘ
          (curry (fst Δ[0] Δ[0] ≫ c) ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, tensorHom_fst, lift_fst_assoc]
    erw [lift_fst]
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd', curry_comp_eHomWhiskerRight]
    all_goals (
      apply uncurry_injective
      rw [uncurry_curry, uncurry_curry]
      apply uncurry_injective
      simp only [uncurry_natural_left, uncurry_curry]
      simp only [← Category.assoc]
      exact comp_eq_comp_of_stdSimplexZero _ _ c)
  · rw [Category.assoc, Category.assoc, tensorHom_snd]
    erw [lift_snd_assoc (curry (fst Δ[0] Δ[0] ≫ c)) (𝟙 Δ[0]), Category.id_comp]
    erw [lift_snd ((sHom Δ[0] Δ[1]).evVertex 0) ((sHom Δ[0] Δ[1]).evVertex 1)]
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd', curry_comp_eHomWhiskerRight]
    all_goals (
      apply uncurry_injective
      rw [uncurry_curry, uncurry_curry]
      apply uncurry_injective
      simp only [uncurry_natural_left, uncurry_curry]
      simp only [← Category.assoc]
      exact comp_eq_comp_of_stdSimplexZero _ _ c)

/-- The vertex `(c, constant counit at c)` of `(𝟙 Δ⁰)^* ↓ c`. -/
noncomputable def rightIdVertex (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    (comma (eHomWhiskerRight SSet (𝟙 Δ[0]) Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ c) : Δ[0] ⟶ sHom Δ[0] Δ[1])) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (rightCond c))

/-- The components of `rightIdVertex`. -/
theorem rightIdVertex_spec (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
    yonedaEquiv.symm (rightIdVertex c) ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ∧
      yonedaEquiv.symm (rightIdVertex c) ≫ comma.toProd _ _ ≫ fst _ _ =
        curry (fst Δ[0] Δ[0] ≫ c) := by
  refine ⟨?_, ?_⟩
  · rw [rightIdVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · rw [rightIdVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)

/-- Evaluation of a family of maps `A ⟶ X` along `t`. -/
theorem comp_lift_ev' {A W X : SSet.{u}} (g : W ⟶ (ihom A).obj X)
    (t : (ihom A).obj X ⟶ A) :
    g ≫ lift t (𝟙 _) ≫ (ihom.ev A).app X = lift (g ≫ t) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluation at the vertex of `Δ⁰`, `X^{Δ⁰} ⟶ X`. -/
noncomputable abbrev evPt (X : SSet.{u}) : (ihom Δ[0]).obj X ⟶ X :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app X

/-- Evaluation of an uncurried family at the vertex of `Δ⁰`. -/
theorem comp_evPt {W X : SSet.{u}} (g : Δ[0] ⊗ W ⟶ X) :
    curry g ≫ evPt X = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 W) ≫ g := by
  rw [evPt, comp_lift_ev', uncurry_curry]
  congr 2

/-- The image in `X` of a vertex whose component in `X^{Δ⁰}` is `Ψ : Δ⁰ ⟶ X`. -/
theorem app_vertex' {Q X : SSet.{u}} (r : Q ⟶ (ihom Δ[0]).obj X) (v : Q _⦋0⦌)
    (Ψ : Δ[0] ⟶ X) (h : yonedaEquiv.symm v ≫ r = curry (fst Δ[0] Δ[0] ≫ Ψ)) :
    (r ≫ evPt X).app _ v = yonedaEquiv Ψ := by
  rw [← Equiv.apply_symm_apply yonedaEquiv v, ← yonedaEquiv_comp, reassoc_of% h, comp_evPt,
    lift_fst_assoc,
    show stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]

/-- A simplicial set whose map to the point is a trivial fibration has a vertex. -/
theorem nonempty_of_trivialFibration {H : SSet.{u}} (h : trivialFibrations (toUnit H)) :
    Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- Evaluating a family of edges at a vertex of `Δ¹` is precomposing its uncurried form. -/
theorem comp_eval' {W X : SSet.{u}} (g : W ⟶ (ihom Δ[1]).obj X)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The ends of a family of points of a mapping space `Hom_X(a, b)`. -/
theorem homSpace_ends {X W : SSet.{u}} {a b : X _⦋0⦌} (z : W ⟶ homSpace X a b) :
    lift (const (pt 0)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const a ∧
      lift (const (pt 1)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const b := by
  rw [← comp_eval', ← comp_eval']
  exact ⟨z ≫= pullback.condition_assoc (fst _ _), z ≫= pullback.condition_assoc (snd _ _)⟩

/-- `Δ¹` has no edge `1 → 0`. -/
theorem no_edge_one_zero (g : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ Δ[1])
    (h0 : lift (const (pt 0)) (𝟙 Δ[0]) ≫ g = const (pt 1))
    (h1 : lift (const (pt 1)) (𝟙 Δ[0]) ≫ g = const (pt 0)) : False := by
  let p : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) _⦋1⦌ :=
    (stdSimplex.objMk OrderHom.id, stdSimplex.const 0 0 _)
  have key (i : Fin 2) : (g.app _ p) i = i.rev := by
    have e : ((Δ[1] : SSet.{u}) ⊗ Δ[0]).map (SimplexCategory.δ i.rev).op p =
        (lift (const (pt i)) (𝟙 Δ[0])).app _ (stdSimplex.const 0 0 _) :=
      Prod.ext (stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl)
        (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
    have n := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0)
      (NatTrans.naturality_apply g (SimplexCategory.δ i.rev).op p)
    rw [e] at n
    have h3 : (g.app _ p) i =
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ i.rev).op (g.app _ p)) 0 := by
      fin_cases i <;> rfl
    rw [h3, ← n]
    fin_cases i
    · exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
        (f.app (Opposite.op ⦋0⦌) (stdSimplex.const 0 0 _)) 0) h0
    · exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
        (f.app (Opposite.op ⦋0⦌) (stdSimplex.const 0 0 _)) 0) h1
  have hmono : (g.app _ p) 0 ≤ (g.app _ p) 1 :=
    stdSimplex.monotone_apply (g.app _ p) (show (0 : Fin 2) ≤ 1 by decide)
  rw [key 0, key 1] at hmono
  exact absurd hmono (by decide)

end KanExtensionIdComma

open KanExtensionIdComma

/-- A non-empty diagram and a non-terminal target: along `𝟙 : Δ⁰ → Δ⁰` into `Δ¹`, for `Φ` the
vertex `1`, the vertex `1` with the constant unit is a left Kan extension: the comma `Φ ↓ F^*` is
the coslice `Δ¹_{1/}`, a point, so its one vertex is initial. Initiality in `Fun(C, E)` would fail
here, the vertex `1` of `Δ¹` not being initial. -/
theorem isLeftKanExtension_id_vertex_one :
    IsLeftKanExtension (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ 0) (stdSimplex.δ 0)
      (snd Δ[1] Δ[0] ≫ stdSimplex.δ 0) :=
  ⟨quasicategory_stdSimplex 0, quasicategory_stdSimplex 0, quasicategory_stdSimplex 1,
    leftIdVertex _, (leftIdVertex_spec _).1, (leftIdVertex_spec _).2,
    isHomInitial_of_terminal isTerminal_leftIdComma _⟩

/-- Non-instance, endpoints right: along `𝟙 : Δ⁰ → Δ⁰` into `Δ¹`, for `Φ` the vertex `0`, the
vertex `1` with the unit `0 → 1` is not a left Kan extension. Its unit runs from `Φ` to `Ψ ∘ F`,
but in the comma `Φ ↓ F^* ≅ Δ¹_{0/}` it has no edge to the vertex `(0, id)`: only the initiality
clause fails. -/
theorem not_isLeftKanExtension_id_unit_edge :
    ¬ IsLeftKanExtension (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ 1) (stdSimplex.δ 0)
      (fst Δ[1] Δ[0]) := by
  rintro ⟨-, -, -, v, -, hP, hv⟩
  obtain ⟨z⟩ := nonempty_of_trivialFibration (hv (leftIdVertex (stdSimplex.δ 1)))
  obtain ⟨e0, e1⟩ := homSpace_ends (yonedaEquiv.symm z)
  have pv : ((comma.toProd _ _ ≫ snd _ _) ≫ evPt Δ[1]).app _ v = pt 1 := by
    refine (app_vertex' (comma.toProd _ _ ≫ snd _ _) _ (stdSimplex.δ 0) hP).trans ?_
    rw [stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
  have pw : ((comma.toProd _ _ ≫ snd _ _) ≫ evPt Δ[1]).app _
      (leftIdVertex (stdSimplex.δ 1)) = pt 0 := by
    refine (app_vertex' (comma.toProd _ _ ≫ snd _ _) _ (stdSimplex.δ 1)
      (leftIdVertex_spec _).2).trans ?_
    rw [stdSimplex.δ_one_eq_const, yonedaEquiv_const]
  refine no_edge_one_zero (uncurry (yonedaEquiv.symm z ≫ pullback.fst _ _) ≫
    (comma.toProd _ _ ≫ snd _ _) ≫ evPt Δ[1]) ?_ ?_
  · rw [reassoc_of% e0, const_comp]
    exact congrArg (fun t => const t) pv
  · rw [reassoc_of% e1, const_comp]
    exact congrArg (fun t => const t) pw

/-- Non-instance, endpoints right: along `𝟙 : Δ⁰ → Δ⁰` into `Δ¹`, for `Φ` the vertex `1`, the
vertex `0` with the counit `0 → 1` is not a right Kan extension. Its counit runs from `Ψ ∘ F` to
`Φ`, but in the comma `F^* ↓ Φ ≅ Δ¹_{/1}` the vertex `(1, id)` has no edge to it: only the
terminality clause fails. -/
theorem not_isRightKanExtension_id_counit_edge :
    ¬ IsRightKanExtension (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ 0) (stdSimplex.δ 1)
      (fst Δ[1] Δ[0]) := by
  rintro ⟨-, -, -, v, -, hP, hv⟩
  obtain ⟨z⟩ := nonempty_of_trivialFibration (hv (rightIdVertex (stdSimplex.δ 0)))
  obtain ⟨e0, e1⟩ := homSpace_ends (yonedaEquiv.symm z)
  have pv : ((comma.toProd _ _ ≫ fst _ _) ≫ evPt Δ[1]).app _ v = pt 0 := by
    refine (app_vertex' (comma.toProd _ _ ≫ fst _ _) _ (stdSimplex.δ 1) hP).trans ?_
    rw [stdSimplex.δ_one_eq_const, yonedaEquiv_const]
  have pw : ((comma.toProd _ _ ≫ fst _ _) ≫ evPt Δ[1]).app _
      (rightIdVertex (stdSimplex.δ 0)) = pt 1 := by
    refine (app_vertex' (comma.toProd _ _ ≫ fst _ _) _ (stdSimplex.δ 0)
      (rightIdVertex_spec _).2).trans ?_
    rw [stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
  refine no_edge_one_zero (uncurry (yonedaEquiv.symm z ≫ pullback.fst _ _) ≫
    (comma.toProd _ _ ≫ fst _ _) ≫ evPt Δ[1]) ?_ ?_
  · rw [reassoc_of% e0, const_comp]
    exact congrArg (fun t => const t) pw
  · rw [reassoc_of% e1, const_comp]
    exact congrArg (fun t => const t) pv

/-! ### Along a vertex of `Δ¹`: left Kan extensions -/

namespace KanExtensionVertexComma

open KanExtensionIdComma

/-- The pullback condition for the vertex `(Ψ, constant unit at c)` of `c ↓ F^*`, for a vertex
`F` of `C` and a functor `Ψ : C ⟶ Δ¹` with value `c` at `F`. -/
theorem leftCond {C : SSet.{u}} (F : Δ[0] ⟶ C) (Ψ : C ⟶ Δ[1]) (c : Δ[0] ⟶ (Δ[1] : SSet.{u}))
    (h : F ≫ Ψ = c) :
    curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ≫
        lift ((sHom Δ[0] Δ[1]).evVertex 0) ((sHom Δ[0] Δ[1]).evVertex 1) =
      lift (𝟙 _) (curry (fst C Δ[0] ≫ Ψ)) ≫
        ((curry (fst Δ[0] Δ[0] ≫ c) ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero) ⊗ₘ
          (eHomWhiskerRight SSet F Δ[1] ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    erw [lift_fst, tensorHom_fst, lift_fst_assoc]
    rw [Category.id_comp, evVertex, toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd', curry_comp_eHomWhiskerRight]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_curry]
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    exact comp_eq_comp_of_stdSimplexZero _ _ c
  · rw [Category.assoc, Category.assoc, tensorHom_snd, lift_snd_assoc]
    erw [lift_snd]
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    have h1 : curry (fst C Δ[0] ≫ Ψ) ≫ eHomWhiskerRight SSet F Δ[1] =
        curry (fst Δ[0] Δ[0] ≫ c) := by
      erw [curry_comp_eHomWhiskerRight]
      rw [whiskerRight_fst_assoc, h]
    have hR : curry (fst C Δ[0] ≫ Ψ) ≫ eHomWhiskerRight SSet F Δ[1] ≫
        curry (snd Δ[0] (sHom Δ[0] Δ[1])) = curry (snd Δ[0] Δ[0] ≫ curry (fst Δ[0] Δ[0] ≫ c)) := by
      refine (Category.assoc _ _ _).symm.trans ?_
      erw [h1, comp_curry_snd']
      rfl
    have hL : curry (curry (fst Δ[0] (Δ[1] ⊗ Δ[0]) ≫ c)) ≫
        eHomWhiskerRight SSet (const (stdSimplex.obj₀Equiv.symm 1)) (sHom Δ[0] Δ[1]) =
          curry (snd Δ[0] Δ[0] ≫ curry (fst Δ[0] Δ[0] ≫ c)) := by
      erw [curry_comp_eHomWhiskerRight]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_curry]
      apply uncurry_injective
      simp only [uncurry_natural_left, uncurry_curry]
      simp only [← Category.assoc]
      exact comp_eq_comp_of_stdSimplexZero _ _ c
    refine hL.trans ?_
    erw [lift_snd_assoc]
    exact hR.symm

/-- The vertex `(Ψ, constant unit at c)` of `c ↓ F^*`. -/
noncomputable def leftVertex {C : SSet.{u}} (F : Δ[0] ⟶ C) (Ψ : C ⟶ Δ[1])
    (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) (h : F ≫ Ψ = c) :
    (comma (curry (fst Δ[0] Δ[0] ≫ c) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet F Δ[1])) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (leftCond F Ψ c h))

/-- The components of `leftVertex`. -/
theorem leftVertex_spec {C : SSet.{u}} (F : Δ[0] ⟶ C) (Ψ : C ⟶ Δ[1])
    (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) (h : F ≫ Ψ = c) :
    yonedaEquiv.symm (leftVertex F Ψ c h) ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ∧
      yonedaEquiv.symm (leftVertex F Ψ c h) ≫ comma.toProd _ _ ≫ snd _ _ =
        curry (fst C Δ[0] ≫ Ψ) := by
  refine ⟨?_, ?_⟩
  · rw [leftVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · rw [leftVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

/-- In `c ↓ F^*` with `c` the vertex `1` of `Δ¹`, every family of arrows is constant: `Δ¹` has
no edge out of `1` but the identity. -/
theorem leftComma_toArrow {C W : SSet.{u}} (F : Δ[0] ⟶ C)
    (x : W ⟶ comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet F Δ[1])) :
    x ≫ comma.toArrow _ _ = curry (curry (const (pt 1))) := by
  have c0 := (comma_cond x).1
  simp only [← Category.assoc] at c0
  rw [evVertex, toEHomStdSimplexZero_eq_curry] at c0
  erw [← curry_uncurry (x ≫ comma.toArrow _ _), curry_comp_eHomWhiskerRight, comp_curry_snd']
    at c0
  replace c0 := congrArg uncurry (curry_injective c0)
  simp only [uncurry_natural_left, uncurry_curry] at c0
  have e1 {Y : SSet.{u}} (f : Y ⟶ Δ[0]) : f ≫ stdSimplex.δ 0 = const (pt 1) := by
    rw [stdSimplex.δ_zero_eq_const, comp_const]
  have c1 : Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W) ≫ uncurry (uncurry (x ≫ comma.toArrow _ _)) =
      const (pt 1) := by
    refine c0.trans ?_
    simp only [← Category.assoc]
    exact e1 _
  have h2 := congrArg (fun g => curry (curry g)) (eq_const_one _ c1)
  simp only [curry_uncurry] at h2
  exact h2

/-- A map `Δ¹ × W ⟶ Δ¹` that is constant at `1` on `{0} × W` is constant at `1`. -/
theorem eq_const_one_of_zero {W : SSet.{u}} (G : Δ[1] ⊗ W ⟶ Δ[1])
    (H : const (X := Δ[0]) (pt 0) ▷ W ≫ G = const (pt 1)) : G = const (pt 1) := by
  have h := eq_const_one (snd Δ[0] (Δ[1] ⊗ W) ≫ G) (by
    rw [whiskerLeft_snd_assoc, H, comp_const])
  have h' := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫= h
  rwa [lift_snd_assoc, Category.id_comp, comp_const] at h'

/-- A family of functors `Δ¹ ⟶ Δ¹` whose values at `0` are the ends of constant arrows at `1` is
constant at the constant functor `1`. -/
theorem eq_curry_const_one {W : SSet.{u}} (g : W ⟶ sHom Δ[1] Δ[1])
    (hg : curry (curry (const (pt 1))) ≫ (sHom Δ[0] Δ[1]).evVertex 1 =
      g ≫ eHomWhiskerRight SSet (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1] ≫
        (sHom Δ[0] Δ[1]).toEHomStdSimplexZero) : g = curry (const (pt 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = curry k := ⟨uncurry g, (curry_uncurry g).symm⟩
  rw [evVertex, toEHomStdSimplexZero_eq_curry] at hg
  have hR : curry k ≫ eHomWhiskerRight SSet (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1] ≫
      curry (snd Δ[0] (sHom Δ[0] Δ[1])) =
        curry (snd Δ[0] W ≫ curry (stdSimplex.δ 1 ▷ W ≫ k)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [curry_comp_eHomWhiskerRight, comp_curry_snd']
    rfl
  erw [curry_comp_eHomWhiskerRight] at hg
  replace hg := congrArg uncurry (curry_injective (hg.trans hR))
  simp only [uncurry_natural_left, uncurry_curry] at hg
  congr 1
  apply eq_const_one_of_zero
  have hs : Δ[0] ◁ lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫ Δ[0] ◁ snd Δ[0] W = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, lift_snd, MonoidalCategory.whiskerLeft_id]
  have h' := (Δ[0] ◁ lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)) ≫= hg
  rw [comp_const, comp_const, reassoc_of% hs, stdSimplex.δ_one_eq_const] at h'
  exact h'.symm

/-- In `c ↓ F^*` with `F` the vertex `0` of `Δ¹` and `c` the vertex `1` of `Δ¹`, every family of
functors `Δ¹ ⟶ Δ¹` is constant at the constant functor `1`: its value at `0` receives an edge
from `1`. -/
theorem leftComma_toProd {W : SSet.{u}}
    (x : W ⟶ comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1])) :
    x ≫ comma.toProd _ _ ≫ snd _ _ = curry (const (pt 1)) := by
  have c1 := (comma_cond x).2
  rw [reassoc_of% (leftComma_toArrow _ x)] at c1
  exact eq_curry_const_one _ c1

/-- In `c ↓ F^*` with `F` the vertex `0` of `Δ¹` and `c` the vertex `1` of `Δ¹`, any two families of
vertices agree. -/
theorem leftComma_hom_ext {W : SSet.{u}}
    (x y : W ⟶ comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1])) : x = y :=
  pullback.hom_ext ((leftComma_toArrow _ x).trans (leftComma_toArrow _ y).symm)
    (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((Category.assoc _ _ _).trans ((leftComma_toProd x).trans
        ((leftComma_toProd y).symm.trans (Category.assoc _ _ _).symm))))

/-- The constant functor `1` has the value `1` at the vertex `0`. -/
theorem δ_one_comp_const_one :
    (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ const (pt 1) = stdSimplex.δ 0 := by
  rw [comp_const, stdSimplex.δ_zero_eq_const]

/-- `c ↓ F^*` with `F` the vertex `0` of `Δ¹` and `c` the vertex `1` of `Δ¹` is a point. -/
noncomputable def isTerminal_leftComma :
    IsTerminal (comma (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 0) : Δ[0] ⟶ sHom Δ[0] Δ[1])
      (eHomWhiskerRight SSet (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1])) :=
  IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫
      yonedaEquiv.symm (leftVertex _ _ _ δ_one_comp_const_one))
    (fun _ _ => leftComma_hom_ext _ _)

end KanExtensionVertexComma

open KanExtensionVertexComma

/-- Along a functor that is no identity, the inclusion `F` of the vertex `0` of `Δ¹`: for `Φ` the
vertex `1` of the target `Δ¹`, the constant functor `Δ¹ ⟶ Δ¹` at `1` with the constant unit is a
left Kan extension. A functor `Ψ'` with an arrow from `Φ` to `Ψ' ∘ F` has the value `1` at `0`,
so is constant at `1`: the comma `Φ ↓ F^*` is a point. -/
theorem isLeftKanExtension_along_vertex_zero :
    IsLeftKanExtension (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1)) := by
  have h : IsLeftKanExtension (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.δ 0)
      (const (stdSimplex.obj₀Equiv.symm 1)) (snd Δ[1] Δ[0] ≫ stdSimplex.δ 0) :=
    ⟨quasicategory_stdSimplex 1, quasicategory_stdSimplex 0, quasicategory_stdSimplex 1,
      leftVertex _ _ _ δ_one_comp_const_one, (leftVertex_spec _ _ _ _).1,
      (leftVertex_spec _ _ _ _).2, isHomInitial_of_terminal isTerminal_leftComma _⟩
  rwa [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, comp_const] at h

/-- The value is forced: along the inclusion `F` of the vertex `0` of `Δ¹`, a left Kan extension
of the vertex `1` of the target `Δ¹` is the constant functor at `1`, with the constant unit. The
restriction `Ψ ∘ F` is the value of `Ψ` at `0`, and it receives the unit from `1`; so the
identity of `Δ¹`, whose restriction is the vertex `0`, is no left Kan extension. -/
theorem IsLeftKanExtension.eq_const_of_along_vertex_zero {Ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    {η : Δ[1] ⊗ Δ[0] ⟶ Δ[1]}
    (h : IsLeftKanExtension (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Ψ η) :
    Ψ = const (stdSimplex.obj₀Equiv.symm 1) ∧ η = const (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨h0, h1⟩ := IsLeftKanExtension.unit _ _ h
  have hη : η = const (pt 1) := eq_const_one_of_zero η (by
    rw [← stdSimplex.δ_one_eq_const, h0, comp_const])
  refine ⟨?_, hη⟩
  rw [hη, comp_const] at h1
  have h2 := lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫= h1
  rw [comp_const, lift_snd_assoc, Category.id_comp] at h2
  have h3 := eq_const_one_of_zero (fst Δ[1] Δ[0] ≫ Ψ) (by
    rw [whiskerRight_fst_assoc, ← h2, comp_const])
  have h4 := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫= h3
  rwa [lift_fst_assoc, Category.id_comp, comp_const] at h4

/-- Non-instance: along the inclusion of the vertex `0` of `Δ¹`, the identity of `Δ¹` is no left
Kan extension of the vertex `1`, whatever the unit. -/
theorem not_isLeftKanExtension_along_vertex_zero_id (η : Δ[1] ⊗ Δ[0] ⟶ Δ[1]) :
    ¬ IsLeftKanExtension (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (𝟙 Δ[1]) η := fun h => by
  have h1 := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] => (f.app _ (pt 0)) 0)
    (IsLeftKanExtension.eq_const_of_along_vertex_zero h).1
  exact absurd h1 (by decide)

/-! ### Along a vertex of `Δ¹`: right Kan extensions -/

namespace KanExtensionVertexComma

/-- A map `Δ⁰ × (Δ¹ × W) ⟶ Δ¹` that is constant at `0` on `Δ⁰ × ({1} × W)` is constant at `0`:
`Δ¹` has no edge `1 → 0`. -/
theorem eq_const_zero {W : SSet.{u}} (G : Δ[0] ⊗ (Δ[1] ⊗ W) ⟶ Δ[1])
    (H : Δ[0] ◁ (const (X := Δ[0]) (pt 1) ▷ W) ≫ G = const (pt 0)) : G = const (pt 0) := by
  have h1 (a : (Δ[0] : SSet.{u}) _⦋0⦌) (w : W _⦋0⦌) :
      (G.app _ (a, (pt 1, w))) 0 = 0 := by
    have := congrArg (fun f => (f.app _ (a, (a, w))) 0) H
    have e0 : ((Δ[0] ◁ (const (X := Δ[0]) (pt 1) ▷ W)).app _ (a, (a, w)) :
        ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ W)) _⦋0⦌) = (a, (pt 1, w)) :=
      Prod.ext rfl (Prod.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl) rfl)
    change (G.app _ ((Δ[0] ◁ (const (X := Δ[0]) (pt 1) ▷ W)).app _ (a, (a, w)))) 0 = _ at this
    rw [e0] at this
    exact this.trans rfl
  apply hom_ext_of_vertices
  rintro ⟨a, p, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  apply stdSimplex.ext
  intro k
  fin_cases k
  fin_cases i
  · let z : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ W)) _⦋1⦌ :=
      ((Δ[0] : SSet.{u}).map (SimplexCategory.σ 0).op a,
        (stdSimplex.objMk OrderHom.id, W.map (SimplexCategory.σ 0).op w))
    have face (j : Fin 2) : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ W)).map (SimplexCategory.δ j.rev).op z =
        (a, (pt j, w)) :=
      Prod.ext (face_degen a _) (Prod.ext
        (stdSimplex.ext _ _ fun l => by fin_cases j <;> fin_cases l <;> rfl) (face_degen w _))
    have key (j : Fin 2) : (G.app _ z) j = (G.app _ (a, (pt j, w))) 0 := by
      have n := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0)
        (NatTrans.naturality_apply G (SimplexCategory.δ j.rev).op z)
      rw [face] at n
      refine Eq.trans ?_ n.symm
      fin_cases j <;> rfl
    have hmono : (G.app _ z) 0 ≤ (G.app _ z) 1 :=
      stdSimplex.monotone_apply (G.app _ z) (show (0 : Fin 2) ≤ 1 by decide)
    rw [key 0, key 1, h1 a w] at hmono
    have e1 : ∀ x : Fin 2, x ≤ 0 → x = 0 := by decide
    exact (e1 _ hmono).trans rfl
  · exact h1 a w

/-- A map `Δ¹ × W ⟶ Δ¹` that is constant at `0` on `{1} × W` is constant at `0`. -/
theorem eq_const_zero_of_one {W : SSet.{u}} (G : Δ[1] ⊗ W ⟶ Δ[1])
    (H : const (X := Δ[0]) (pt 1) ▷ W ≫ G = const (pt 0)) : G = const (pt 0) := by
  have h := eq_const_zero (snd Δ[0] (Δ[1] ⊗ W) ≫ G) (by
    rw [whiskerLeft_snd_assoc, H, comp_const])
  have h' := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫= h
  rwa [lift_snd_assoc, Category.id_comp, comp_const] at h'

/-- The pullback condition for the vertex `(Ψ, constant counit at c)` of `F^* ↓ c`, for a vertex
`F` of `C` and a functor `Ψ : C ⟶ Δ¹` with value `c` at `F`. -/
theorem rightCond {C : SSet.{u}} (F : Δ[0] ⟶ C) (Ψ : C ⟶ Δ[1]) (c : Δ[0] ⟶ (Δ[1] : SSet.{u}))
    (h : F ≫ Ψ = c) :
    curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ≫
        lift ((sHom Δ[0] Δ[1]).evVertex 0) ((sHom Δ[0] Δ[1]).evVertex 1) =
      lift (curry (fst C Δ[0] ≫ Ψ)) (𝟙 _) ≫
        ((eHomWhiskerRight SSet F Δ[1] ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero) ⊗ₘ
          (curry (fst Δ[0] Δ[0] ≫ c) ≫ (sHom Δ[0] Δ[1]).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, tensorHom_fst, lift_fst_assoc]
    erw [lift_fst]
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    have h1 : curry (fst C Δ[0] ≫ Ψ) ≫ eHomWhiskerRight SSet F Δ[1] =
        curry (fst Δ[0] Δ[0] ≫ c) := by
      erw [curry_comp_eHomWhiskerRight]
      rw [whiskerRight_fst_assoc, h]
    have hR : curry (fst C Δ[0] ≫ Ψ) ≫ eHomWhiskerRight SSet F Δ[1] ≫
        curry (snd Δ[0] (sHom Δ[0] Δ[1])) = curry (snd Δ[0] Δ[0] ≫ curry (fst Δ[0] Δ[0] ≫ c)) := by
      refine (Category.assoc _ _ _).symm.trans ?_
      erw [h1, comp_curry_snd']
      rfl
    have hL : curry (curry (lift (snd Δ[0] (Δ[1] ⊗ Δ[0]) ≫ fst Δ[1] Δ[0])
        (fst Δ[0] (Δ[1] ⊗ Δ[0])) ≫ snd Δ[1] Δ[0] ≫ c)) ≫
          eHomWhiskerRight SSet (const (stdSimplex.obj₀Equiv.symm 0)) (sHom Δ[0] Δ[1]) =
        curry (snd Δ[0] Δ[0] ≫ curry (fst Δ[0] Δ[0] ≫ c)) := by
      erw [curry_comp_eHomWhiskerRight]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_curry]
      apply uncurry_injective
      simp only [uncurry_natural_left, uncurry_curry]
      simp only [← Category.assoc]
      exact comp_eq_comp_of_stdSimplexZero _ _ c
    exact hL.trans hR.symm
  · rw [Category.assoc, Category.assoc, tensorHom_snd]
    erw [lift_snd_assoc (curry (fst C Δ[0] ≫ Ψ)) (𝟙 Δ[0]), Category.id_comp]
    erw [lift_snd ((sHom Δ[0] Δ[1]).evVertex 0) ((sHom Δ[0] Δ[1]).evVertex 1)]
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd', curry_comp_eHomWhiskerRight]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_curry]
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    exact comp_eq_comp_of_stdSimplexZero _ _ c

/-- The vertex `(Ψ, constant counit at c)` of `F^* ↓ c`. -/
noncomputable def rightVertex {C : SSet.{u}} (F : Δ[0] ⟶ C) (Ψ : C ⟶ Δ[1])
    (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) (h : F ≫ Ψ = c) :
    (comma (eHomWhiskerRight SSet F Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ c) : Δ[0] ⟶ sHom Δ[0] Δ[1])) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (rightCond F Ψ c h))

/-- The components of `rightVertex`. -/
theorem rightVertex_spec {C : SSet.{u}} (F : Δ[0] ⟶ C) (Ψ : C ⟶ Δ[1])
    (c : Δ[0] ⟶ (Δ[1] : SSet.{u})) (h : F ≫ Ψ = c) :
    yonedaEquiv.symm (rightVertex F Ψ c h) ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ (snd Δ[1] Δ[0] ≫ c))) ∧
      yonedaEquiv.symm (rightVertex F Ψ c h) ≫ comma.toProd _ _ ≫ fst _ _ =
        curry (fst C Δ[0] ≫ Ψ) := by
  refine ⟨?_, ?_⟩
  · rw [rightVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · rw [rightVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)

/-- A constant family of constant arrows stays one after reindexing. -/
theorem comp_curry_curry_const {X Y A B : SSet.{u}} (f : X ⟶ Y) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    f ≫ curry (curry (const v : B ⊗ (A ⊗ Y) ⟶ Δ[1])) = curry (curry (const v)) := by
  rw [← curry_natural_left, ← curry_natural_left, comp_const]

/-- In `F^* ↓ c` with `c` the vertex `0` of `Δ¹`, every family of arrows is constant: `Δ¹` has
no edge into `0` but the identity. -/
theorem rightComma_toArrow {C W : SSet.{u}} (F : Δ[0] ⟶ C)
    (x : W ⟶ comma (eHomWhiskerRight SSet F Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1])) :
    x ≫ comma.toArrow _ _ = curry (curry (const (pt 0))) := by
  obtain ⟨K, hK⟩ : ∃ K, x ≫ comma.toArrow _ _ = curry K := ⟨uncurry _, (curry_uncurry _).symm⟩
  rw [hK]
  have c0 := (comma_cond x).2
  rw [reassoc_of% hK] at c0
  have hq : (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1]) ≫
      (sHom Δ[0] Δ[1]).toEHomStdSimplexZero = curry (curry (const (pt 0))) := by
    rw [toEHomStdSimplexZero_eq_curry]
    erw [comp_curry_snd']
    congr 1
    rw [← curry_natural_left, stdSimplex.δ_one_eq_const, comp_const, comp_const]
  have c0' : curry K ≫ eHomWhiskerRight SSet (const (X := Δ[0]) (pt 1)) (sHom Δ[0] Δ[1]) =
      curry (curry (const (pt 0))) := by
    refine c0.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (_ ≫ ·) hq).trans (comp_curry_curry_const _ _)
  erw [curry_comp_eHomWhiskerRight] at c0'
  have c1 : Δ[0] ◁ (const (X := Δ[0]) (pt 1) ▷ W) ≫ uncurry K = const (pt 0) :=
    (uncurry_natural_left _ _).symm.trans
      ((congrArg uncurry (curry_injective c0')).trans (uncurry_curry _))
  have h2 := eq_const_zero _ c1
  congr 1
  exact (curry_uncurry K).symm.trans (congrArg curry h2)

/-- A family of functors `Δ¹ ⟶ Δ¹` whose values at `1` are the ends of constant arrows at `0` is
constant at the constant functor `0`. -/
theorem eq_curry_const_zero {W : SSet.{u}} (g : W ⟶ sHom Δ[1] Δ[1])
    (hg : curry (curry (const (pt 0))) ≫ (sHom Δ[0] Δ[1]).evVertex 0 =
      g ≫ eHomWhiskerRight SSet (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1] ≫
        (sHom Δ[0] Δ[1]).toEHomStdSimplexZero) : g = curry (const (pt 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = curry k := ⟨uncurry g, (curry_uncurry g).symm⟩
  rw [evVertex, toEHomStdSimplexZero_eq_curry] at hg
  have hR : curry k ≫ eHomWhiskerRight SSet (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1] ≫
      curry (snd Δ[0] (sHom Δ[0] Δ[1])) =
        curry (snd Δ[0] W ≫ curry (stdSimplex.δ 0 ▷ W ≫ k)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [curry_comp_eHomWhiskerRight, comp_curry_snd']
    rfl
  erw [curry_comp_eHomWhiskerRight] at hg
  replace hg := congrArg uncurry (curry_injective (hg.trans hR))
  simp only [uncurry_natural_left, uncurry_curry] at hg
  congr 1
  apply eq_const_zero_of_one
  have hs : Δ[0] ◁ lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫ Δ[0] ◁ snd Δ[0] W = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, lift_snd, MonoidalCategory.whiskerLeft_id]
  have h' := (Δ[0] ◁ lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)) ≫= hg
  rw [comp_const, comp_const, reassoc_of% hs, stdSimplex.δ_zero_eq_const] at h'
  exact h'.symm

/-- In `F^* ↓ c` with `F` the vertex `1` of `Δ¹` and `c` the vertex `0` of `Δ¹`, every family of
functors `Δ¹ ⟶ Δ¹` is constant at the constant functor `0`: its value at `1` has an edge to
`0`. -/
theorem rightComma_toProd {W : SSet.{u}}
    (x : W ⟶ comma (eHomWhiskerRight SSet (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1])) :
    x ≫ comma.toProd _ _ ≫ fst _ _ = curry (const (pt 0)) := by
  have c1 := (comma_cond x).1
  rw [reassoc_of% (rightComma_toArrow _ x)] at c1
  exact eq_curry_const_zero _ c1

/-- In `F^* ↓ c` with `F` the vertex `1` of `Δ¹` and `c` the vertex `0` of `Δ¹`, any two families of
vertices agree. -/
theorem rightComma_hom_ext {W : SSet.{u}}
    (x y : W ⟶ comma (eHomWhiskerRight SSet (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1])) : x = y :=
  pullback.hom_ext ((rightComma_toArrow _ x).trans (rightComma_toArrow _ y).symm)
    (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((rightComma_toProd x).trans
        ((rightComma_toProd y).symm.trans (Category.assoc _ _ _).symm)))
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The constant functor `0` has the value `0` at the vertex `1`. -/
theorem δ_zero_comp_const_zero :
    (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ const (pt 0) = stdSimplex.δ 1 := by
  rw [comp_const, stdSimplex.δ_one_eq_const]

/-- `F^* ↓ c` with `F` the vertex `1` of `Δ¹` and `c` the vertex `0` of `Δ¹` is a point. -/
noncomputable def isTerminal_rightComma :
    IsTerminal (comma (eHomWhiskerRight SSet (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1])) :=
  IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫
      yonedaEquiv.symm (rightVertex _ _ _ δ_zero_comp_const_zero))
    (fun _ _ => rightComma_hom_ext _ _)

/-- In `(𝟙 Δ⁰)^* ↓ c` with `c` the vertex `0` of `Δ¹`, any two families of vertices agree. -/
theorem rightIdComma_hom_ext {W : SSet.{u}}
    (x y : W ⟶ comma (eHomWhiskerRight SSet (𝟙 (Δ[0] : SSet.{u})) Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1])) : x = y := by
  have hA : x ≫ comma.toArrow _ _ = y ≫ comma.toArrow _ _ :=
    (rightComma_toArrow _ x).trans (rightComma_toArrow _ y).symm
  refine pullback.hom_ext hA
    (CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have cx := (comma_cond x).1
  rw [reassoc_of% hA, (comma_cond y).1] at cx
  apply cancel_restrict_id
  simp only [Category.assoc]
  exact cx.symm

/-- `(𝟙 Δ⁰)^* ↓ c` with `c` the vertex `0` of `Δ¹` is a point. -/
noncomputable def isTerminal_rightIdComma :
    IsTerminal (comma (eHomWhiskerRight SSet (𝟙 (Δ[0] : SSet.{u})) Δ[1])
      (curry (fst Δ[0] Δ[0] ≫ stdSimplex.δ 1) : Δ[0] ⟶ sHom Δ[0] Δ[1])) :=
  IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫
      yonedaEquiv.symm (rightIdVertex (stdSimplex.δ 1)))
    (fun _ _ => rightIdComma_hom_ext _ _)

end KanExtensionVertexComma

/-- Along a functor that is no identity, the inclusion `F` of the vertex `1` of `Δ¹`: for `Φ` the
vertex `0` of the target `Δ¹`, the constant functor `Δ¹ ⟶ Δ¹` at `0` with the constant counit is
a right Kan extension. A functor `Ψ'` with an arrow from `Ψ' ∘ F` to `Φ` has the value `0` at `1`,
so is constant at `0`: the comma `F^* ↓ Φ` is a point. -/
theorem isRightKanExtension_along_vertex_one :
    IsRightKanExtension (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0)) := by
  have h : IsRightKanExtension (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.δ 1)
      (const (stdSimplex.obj₀Equiv.symm 0)) (snd Δ[1] Δ[0] ≫ stdSimplex.δ 1) :=
    ⟨quasicategory_stdSimplex 1, quasicategory_stdSimplex 0, quasicategory_stdSimplex 1,
      rightVertex _ _ _ δ_zero_comp_const_zero, (rightVertex_spec _ _ _ _).1,
      (rightVertex_spec _ _ _ _).2, fun _ => trivialFibrations_toUnit_of_terminal
        (isTerminal_pullback_of_terminal _ _ (isTerminal_rightComma.isTerminalObj (ihom Δ[1]) _)
          stdSimplex.isTerminalObj₀ isTerminal_rightComma isTerminal_rightComma)⟩
  rwa [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, comp_const] at h

/-- The value is forced: along the inclusion `F` of the vertex `1` of `Δ¹`, a right Kan extension
of the vertex `0` of the target `Δ¹` is the constant functor at `0`, with the constant counit. The
restriction `Ψ ∘ F` is the value of `Ψ` at `1`, and the counit runs from it to `0`; so the
identity of `Δ¹`, whose restriction is the vertex `1`, is no right Kan extension. -/
theorem IsRightKanExtension.eq_const_of_along_vertex_one {Ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    {ε : Δ[1] ⊗ Δ[0] ⟶ Δ[1]}
    (h : IsRightKanExtension (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) Ψ ε) :
    Ψ = const (stdSimplex.obj₀Equiv.symm 0) ∧ ε = const (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨h0, h1⟩ := IsRightKanExtension.counit _ _ h
  have hε : ε = const (pt 0) := eq_const_zero_of_one ε (by
    rw [← stdSimplex.δ_zero_eq_const, h0, comp_const])
  refine ⟨?_, hε⟩
  rw [hε, comp_const] at h1
  have h2 := lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫= h1
  rw [comp_const, lift_snd_assoc, Category.id_comp] at h2
  have h3 := eq_const_zero_of_one (fst Δ[1] Δ[0] ≫ Ψ) (by
    rw [whiskerRight_fst_assoc, ← h2, comp_const])
  have h4 := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫= h3
  rwa [lift_fst_assoc, Category.id_comp, comp_const] at h4

/-- Non-instance: along the inclusion of the vertex `1` of `Δ¹`, the identity of `Δ¹` is no right
Kan extension of the vertex `0`, whatever the counit. -/
theorem not_isRightKanExtension_along_vertex_one_id (ε : Δ[1] ⊗ Δ[0] ⟶ Δ[1]) :
    ¬ IsRightKanExtension (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (𝟙 Δ[1]) ε := fun h => by
  have h1 := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] => (f.app _ (pt 1)) 0)
    (IsRightKanExtension.eq_const_of_along_vertex_one h).1
  exact absurd h1 (by decide)

/-- Along `𝟙 : Δ⁰ → Δ⁰` into `Δ¹`, for `Φ` the vertex `0`, the vertex `0` with the constant counit
is a right Kan extension: the comma `F^* ↓ Φ` is the slice `Δ¹_{/0}`, a point, so its one vertex
is terminal. Terminality in `Fun(C, E)` would fail here, the vertex `0` of `Δ¹` not being
terminal. -/
theorem isRightKanExtension_id_vertex_zero :
    IsRightKanExtension (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ 1) (stdSimplex.δ 1)
      (snd Δ[1] Δ[0] ≫ stdSimplex.δ 1) :=
  ⟨quasicategory_stdSimplex 0, quasicategory_stdSimplex 0, quasicategory_stdSimplex 1,
    rightIdVertex _, (rightIdVertex_spec _).1, (rightIdVertex_spec _).2,
    fun _ => trivialFibrations_toUnit_of_terminal
      (isTerminal_pullback_of_terminal _ _ (isTerminal_rightIdComma.isTerminalObj (ihom Δ[1]) _)
        stdSimplex.isTerminalObj₀ isTerminal_rightIdComma isTerminal_rightIdComma)⟩

/-! ### Along the functor to the point: a colimit and a limit -/

namespace KanExtensionPointComma

/-- Swapping the factors and restricting to a vertex of `Δ¹`. -/
theorem whisker_swap {D E : SSet.{u}} (c : Δ[0] ⟶ Δ[1]) (η : Δ[1] ⊗ D ⟶ E) :
    D ◁ (c ▷ Δ[0]) ≫ lift (snd D (Δ[1] ⊗ Δ[0]) ≫ fst Δ[1] Δ[0]) (fst D (Δ[1] ⊗ Δ[0])) ≫ η =
      lift (snd D (Δ[0] ⊗ Δ[0]) ≫ fst Δ[0] Δ[0]) (fst D (Δ[0] ⊗ Δ[0])) ≫ c ▷ D ≫ η := by
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- The pullback condition for the vertex `(Ψ, η)` of `Φ ↓ F^*`, for a unit `η` with the ends `Φ`
and `Ψ ∘ F`. -/
theorem unitCond {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E) (η : Δ[1] ⊗ D ⟶ E)
    (h0 : stdSimplex.δ 1 ▷ D ≫ η = snd _ _ ≫ Φ) (h1 : stdSimplex.δ 0 ▷ D ≫ η = snd _ _ ≫ F ≫ Ψ) :
    curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)) ≫
        lift ((sHom D E).evVertex 0) ((sHom D E).evVertex 1) =
      lift (𝟙 _) (curry (fst C Δ[0] ≫ Ψ)) ≫
        ((curry (fst D Δ[0] ≫ Φ) ≫ (sHom D E).toEHomStdSimplexZero) ⊗ₘ
          (eHomWhiskerRight SSet F E ≫ (sHom D E).toEHomStdSimplexZero)) := by
  have a0 : curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)) ≫ (sHom D E).evVertex 0 =
      curry (fst D Δ[0] ≫ Φ) ≫ (sHom D E).toEHomStdSimplexZero := by
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    refine (curry_comp_eHomWhiskerRight _ _).trans ((congrArg curry ?_).trans
      (comp_curry_snd' _).symm)
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← stdSimplex.δ_one_eq_const, whisker_swap, h0]
    simp
  have a1 : curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)) ≫ (sHom D E).evVertex 1 =
      curry (fst C Δ[0] ≫ Ψ) ≫ eHomWhiskerRight SSet F E ≫ (sHom D E).toEHomStdSimplexZero := by
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    refine (curry_comp_eHomWhiskerRight _ _).trans ((congrArg curry ?_).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ curry (snd Δ[0] (sHom D E))) (curry_comp_eHomWhiskerRight F _))).trans
          (comp_curry_snd' _)).symm)
    apply uncurry_injective
    refine (uncurry_natural_left _ _).trans (Eq.trans ?_ (uncurry_natural_left _ _).symm)
    rw [uncurry_curry, uncurry_curry, ← stdSimplex.δ_zero_eq_const, whisker_swap, h1]
    simp
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans a0)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans ?_))
    exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans a1)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans ?_))
    exact lift_snd_assoc _ _ _

/-- The vertex `(Ψ, η)` of `Φ ↓ F^*`, for a unit `η` with the ends `Φ` and `Ψ ∘ F`. -/
noncomputable def unitVertex {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E)
    (η : Δ[1] ⊗ D ⟶ E) (h0 : stdSimplex.δ 1 ▷ D ≫ η = snd _ _ ≫ Φ)
    (h1 : stdSimplex.δ 0 ▷ D ≫ η = snd _ _ ≫ F ≫ Ψ) :
    (comma (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E) (eHomWhiskerRight SSet F E)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (unitCond F Φ Ψ η h0 h1))

/-- The components of `unitVertex`. -/
theorem unitVertex_spec {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E)
    (η : Δ[1] ⊗ D ⟶ E) (h0 : stdSimplex.δ 1 ▷ D ≫ η = snd _ _ ≫ Φ)
    (h1 : stdSimplex.δ 0 ▷ D ≫ η = snd _ _ ≫ F ≫ Ψ) :
    yonedaEquiv.symm (unitVertex F Φ Ψ η h0 h1) ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)) ∧
      yonedaEquiv.symm (unitVertex F Φ Ψ η h0 h1) ≫ comma.toProd _ _ ≫ snd _ _ =
        curry (fst C Δ[0] ≫ Ψ) := by
  refine ⟨?_, ?_⟩
  · rw [unitVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · rw [unitVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

/-- Maps `X × (Δ¹ × W) ⟶ Δⁿ` that agree over both vertices of `Δ¹` agree. -/
theorem hom_ext_of_ends {X W : SSet.{u}} {n : ℕ} {G G' : X ⊗ (Δ[1] ⊗ W) ⟶ Δ[n]}
    (h : ∀ i : Fin 2, X ◁ (const (X := Δ[0]) (pt i) ▷ W) ≫ G =
      X ◁ (const (X := Δ[0]) (pt i) ▷ W) ≫ G') : G = G' := by
  apply hom_ext_of_vertices
  rintro ⟨a, p, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  have e0 : ((X ◁ (const (X := Δ[0]) (pt i) ▷ W)).app _
      (a, ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌), w)) :
        (X ⊗ (Δ[1] ⊗ W)) _⦋0⦌) = (a, (pt i, w)) :=
    Prod.ext rfl (Prod.ext (stdSimplex.ext _ _ fun k => by fin_cases k; rfl) rfl)
  have := congrArg (fun f => f.app _ (a, ((stdSimplex.obj₀Equiv.symm 0 :
    (Δ[0] : SSet.{u}) _⦋0⦌), w))) (h i)
  change G.app _ ((X ◁ (const (X := Δ[0]) (pt i) ▷ W)).app _ _) =
    G'.app _ ((X ◁ (const (X := Δ[0]) (pt i) ▷ W)).app _ _) at this
  rwa [e0] at this

/-- Families of arrows of `Fun(D, Δⁿ)` with the same sources and the same targets agree. -/
theorem arrow_hom_ext {D W : SSet.{u}} {n : ℕ} {a b : W ⟶ sHom Δ[1] (sHom D Δ[n])}
    (h : ∀ i : Fin 2, a ≫ (sHom D Δ[n]).evVertex i = b ≫ (sHom D Δ[n]).evVertex i) : a = b := by
  have key (i : Fin 2) : D ◁ (const (X := Δ[0]) (pt i) ▷ W) ≫ uncurry (uncurry a) =
      D ◁ (const (X := Δ[0]) (pt i) ▷ W) ≫ uncurry (uncurry b) := by
    have hi := h i
    rw [evVertex] at hi
    have c : curry (const (X := Δ[0]) (pt i) ▷ W ≫ uncurry a) =
        curry (const (X := Δ[0]) (pt i) ▷ W ≫ uncurry b) :=
      ((curry_comp_eHomWhiskerRight _ _).symm.trans
        (((congrArg (· ≫ eHomWhiskerRight SSet (const (pt i)) (sHom D Δ[n]))
          (curry_uncurry a)).trans hi).trans
            (congrArg (· ≫ eHomWhiskerRight SSet (const (pt i)) (sHom D Δ[n]))
              (curry_uncurry b)).symm)).trans (curry_comp_eHomWhiskerRight _ _)
    exact ((uncurry_natural_left _ _).symm.trans (congrArg uncurry (curry_injective c))).trans
      (uncurry_natural_left _ _)
  exact uncurry_injective (uncurry_injective (hom_ext_of_ends key))

/-- The two equations of a family of vertices of a comma over `Fun(D, E)`, uncurried. -/
theorem comma_cond_uncurry {E' F' D E W : SSet.{u}} {p : E' ⟶ sHom D E} {q : F' ⟶ sHom D E}
    (x : W ⟶ comma p q) :
    D ◁ (const (X := Δ[0]) (pt 0) ▷ W) ≫ uncurry (uncurry (x ≫ comma.toArrow p q)) =
        D ◁ snd Δ[0] W ≫ uncurry (x ≫ comma.toProd p q ≫ fst _ _ ≫ p) ∧
      D ◁ (const (X := Δ[0]) (pt 1) ▷ W) ≫ uncurry (uncurry (x ≫ comma.toArrow p q)) =
        D ◁ snd Δ[0] W ≫ uncurry (x ≫ comma.toProd p q ≫ snd _ _ ≫ q) := by
  have key (i : Fin 2) (A : W ⟶ sHom Δ[1] (sHom D E)) (P : W ⟶ sHom D E)
      (c : A ≫ (sHom D E).evVertex i = P ≫ (sHom D E).toEHomStdSimplexZero) :
      D ◁ (const (X := Δ[0]) (pt i) ▷ W) ≫ uncurry (uncurry A) =
        D ◁ snd Δ[0] W ≫ uncurry P := by
    rw [evVertex, toEHomStdSimplexZero_eq_curry] at c
    have c' : curry (const (X := Δ[0]) (pt i) ▷ W ≫ uncurry A) = curry (snd Δ[0] W ≫ P) :=
      ((curry_comp_eHomWhiskerRight _ _).symm.trans
        ((congrArg (· ≫ eHomWhiskerRight SSet (const (pt i)) (sHom D E))
          (curry_uncurry A)).trans c)).trans (comp_curry_snd' P)
    exact ((uncurry_natural_left _ _).symm.trans (congrArg uncurry (curry_injective c'))).trans
      (uncurry_natural_left _ _)
  obtain ⟨c0, c1⟩ := comma_cond x
  have e {X Y Z V : SSet.{u}} (f : comma p q ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z) (l : Z ⟶ V) :
      (x ≫ f ≫ g ≫ k) ≫ l = x ≫ f ≫ g ≫ k ≫ l := by
    simp only [Category.assoc]
  exact ⟨key 0 _ _ ((Category.assoc _ _ _).trans (c0.trans (e _ _ _ _).symm)),
    key 1 _ _ ((Category.assoc _ _ _).trans (c1.trans (e _ _ _ _).symm))⟩

/-- In `Φ ↓ F^*` with `F : Δ¹ ⟶ Δ⁰` and `Φ` the identity of `Δ¹`, every family of vertices of
`Δ¹` is constant at `1`: such a vertex receives an arrow from the vertex `1`. -/
theorem colimComma_toProd {W : SSet.{u}} {p : Δ[0] ⟶ sHom Δ[1] Δ[1]}
    (hp : uncurry p = fst Δ[1] Δ[0])
    (x : W ⟶ comma p (eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1])) :
    x ≫ comma.toProd _ _ ≫ snd _ _ = curry (const (pt 1)) := by
  obtain ⟨c0, c1⟩ := comma_cond_uncurry x
  obtain ⟨k, hk⟩ : ∃ k, x ≫ comma.toProd _ _ ≫ snd _ _ = curry k :=
    ⟨uncurry _, (curry_uncurry _).symm⟩
  have r0 : uncurry (x ≫ comma.toProd _ _ ≫ fst _ _ ≫ p) = fst Δ[1] W :=
    (congrArg uncurry ((Category.assoc _ _ _).trans
      (congrArg (x ≫ ·) (Category.assoc _ _ _))).symm).trans
        ((uncurry_natural_left _ _).trans ((congrArg (_ ◁ _ ≫ ·) hp).trans (whiskerLeft_fst _ _)))
  have r1 : uncurry (x ≫ comma.toProd _ _ ≫ snd _ _ ≫
      eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1]) =
        stdSimplex.σ 0 ▷ W ≫ k :=
    (congrArg uncurry ((((Category.assoc _ _ _).trans
      (congrArg (x ≫ ·) (Category.assoc _ _ _))).symm.trans
        (congrArg (· ≫ eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1])
          hk)).trans (curry_comp_eHomWhiskerRight _ _))).trans (uncurry_curry _)
  replace c0 := c0.trans (congrArg (Δ[1] ◁ snd Δ[0] W ≫ ·) r0)
  replace c1 := c1.trans (congrArg (Δ[1] ◁ snd Δ[0] W ≫ ·) r1)
  have H : Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W) ≫ (stdSimplex.δ 0 ▷ (Δ[1] ⊗ W) ≫
      uncurry (uncurry (x ≫ comma.toArrow _ _))) = const (pt 1) := by
    rw [whisker_exchange_assoc, c0, whiskerLeft_fst, whiskerRight_fst,
      stdSimplex.δ_zero_eq_const, comp_const]
  have H1 := (Δ[0] ◁ (const (X := Δ[0]) (pt 1) ▷ W)) ≫= eq_const_one _ H
  rw [comp_const, whisker_exchange_assoc, c1] at H1
  have hs : lift (fst Δ[0] W) (𝟙 _) ≫ stdSimplex.δ 0 ▷ (Δ[0] ⊗ W) ≫ Δ[1] ◁ snd Δ[0] W ≫
      stdSimplex.σ 0 ▷ W = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  have H2 := lift (fst Δ[0] W) (𝟙 _) ≫= H1
  rw [comp_const, reassoc_of% hs] at H2
  rw [hk, H2]

/-- In `𝟙 ↓ F^*` with `F : Δ¹ ⟶ Δ⁰`, any two families of vertices agree. -/
theorem colimComma_hom_ext {W : SSet.{u}} {p : Δ[0] ⟶ sHom Δ[1] Δ[1]}
    (hp : uncurry p = fst Δ[1] Δ[0])
    (x y : W ⟶ comma p
      (eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1])) : x = y := by
  have hP : x ≫ comma.toProd _ _ = y ≫ comma.toProd _ _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((Category.assoc _ _ _).trans ((colimComma_toProd hp x).trans
        ((colimComma_toProd hp y).symm.trans (Category.assoc _ _ _).symm)))
  have hP' {Z : SSet.{u}} (r : _ ⟶ Z) : x ≫ comma.toProd _ _ ≫ r = y ≫ comma.toProd _ _ ≫ r :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hP).trans (Category.assoc _ _ _))
  refine pullback.hom_ext (arrow_hom_ext fun i => ?_) hP
  fin_cases i
  · exact (Category.assoc _ _ _).trans (((comma_cond x).1.trans (hP' _)).trans
      (((comma_cond y).1).symm.trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans (((comma_cond x).2.trans (hP' _)).trans
      (((comma_cond y).2).symm.trans (Category.assoc _ _ _).symm))

/-- The larger of two coordinates, a map `Δ¹ × Δ¹ ⟶ Δ¹`. -/
def supMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    (stdSimplex.objMk (n := ⦋1⦌) (m := m)
      ⟨fun k => max (stdSimplex.asOrderHom x.1 k) (stdSimplex.asOrderHom x.2 k), fun _ _ h =>
        max_le_max ((stdSimplex.asOrderHom x.1).monotone h)
          ((stdSimplex.asOrderHom x.2).monotone h)⟩ : (Δ[1] : SSet.{u}).obj m)
  naturality _ _ _ := rfl

/-- `supMap` runs from the identity of `Δ¹`. -/
theorem δ_one_whiskerRight_supMap :
    stdSimplex.δ 1 ▷ Δ[1] ≫ supMap.{u} = snd _ _ ≫ 𝟙 Δ[1] := by
  apply hom_ext_of_vertices
  rintro ⟨a, p⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  apply stdSimplex.ext
  intro k
  fin_cases k
  fin_cases j
  fin_cases i <;> rfl

/-- `supMap` runs to the constant functor at `1`. -/
theorem δ_zero_whiskerRight_supMap :
    stdSimplex.δ 0 ▷ Δ[1] ≫ supMap.{u} = snd _ _ ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 0 := by
  apply hom_ext_of_vertices
  rintro ⟨a, p⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  apply stdSimplex.ext
  intro k
  fin_cases k
  fin_cases j
  fin_cases i <;> rfl

/-- `𝟙 ↓ F^*` with `F : Δ¹ ⟶ Δ⁰` is a point. -/
noncomputable def isTerminal_colimComma :
    IsTerminal (comma (curry (fst Δ[1] Δ[0] ≫ 𝟙 Δ[1]) : Δ[0] ⟶ sHom Δ[1] Δ[1])
      (eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1])) :=
  IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫ yonedaEquiv.symm (unitVertex _ _ _ supMap
      δ_one_whiskerRight_supMap δ_zero_whiskerRight_supMap))
    (fun _ _ => colimComma_hom_ext (by rw [uncurry_curry, Category.comp_id]) _ _)

/-- The pullback condition for the vertex `(Ψ, ε)` of `F^* ↓ Φ`, for a counit `ε` with the ends
`Ψ ∘ F` and `Φ`. -/
theorem counitCond {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E) (ε : Δ[1] ⊗ D ⟶ E)
    (h0 : stdSimplex.δ 0 ▷ D ≫ ε = snd _ _ ≫ Φ) (h1 : stdSimplex.δ 1 ▷ D ≫ ε = snd _ _ ≫ F ≫ Ψ) :
    curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)) ≫
        lift ((sHom D E).evVertex 0) ((sHom D E).evVertex 1) =
      lift (curry (fst C Δ[0] ≫ Ψ)) (𝟙 _) ≫
        ((eHomWhiskerRight SSet F E ≫ (sHom D E).toEHomStdSimplexZero) ⊗ₘ
          (curry (fst D Δ[0] ≫ Φ) ≫ (sHom D E).toEHomStdSimplexZero)) := by
  have a0 : curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)) ≫ (sHom D E).evVertex 0 =
      curry (fst C Δ[0] ≫ Ψ) ≫ eHomWhiskerRight SSet F E ≫ (sHom D E).toEHomStdSimplexZero := by
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    refine (curry_comp_eHomWhiskerRight _ _).trans ((congrArg curry ?_).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ curry (snd Δ[0] (sHom D E))) (curry_comp_eHomWhiskerRight F _))).trans
          (comp_curry_snd' _)).symm)
    apply uncurry_injective
    refine (uncurry_natural_left _ _).trans (Eq.trans ?_ (uncurry_natural_left _ _).symm)
    rw [uncurry_curry, uncurry_curry, ← stdSimplex.δ_one_eq_const, whisker_swap, h1]
    simp
  have a1 : curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)) ≫ (sHom D E).evVertex 1 =
      curry (fst D Δ[0] ≫ Φ) ≫ (sHom D E).toEHomStdSimplexZero := by
    rw [evVertex, toEHomStdSimplexZero_eq_curry]
    refine (curry_comp_eHomWhiskerRight _ _).trans ((congrArg curry ?_).trans
      (comp_curry_snd' _).symm)
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← stdSimplex.δ_zero_eq_const, whisker_swap, h0]
    simp
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans a0)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_fst _ _)).trans ?_))
    exact lift_fst_assoc _ _ _
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans a1)).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans ?_))
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)

/-- The vertex `(Ψ, ε)` of `F^* ↓ Φ`, for a counit `ε` with the ends `Ψ ∘ F` and `Φ`. -/
noncomputable def counitVertex {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E)
    (ε : Δ[1] ⊗ D ⟶ E) (h0 : stdSimplex.δ 0 ▷ D ≫ ε = snd _ _ ≫ Φ)
    (h1 : stdSimplex.δ 1 ▷ D ≫ ε = snd _ _ ≫ F ≫ Ψ) :
    (comma (eHomWhiskerRight SSet F E) (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift _ _ (counitCond F Φ Ψ ε h0 h1))

/-- The components of `counitVertex`. -/
theorem counitVertex_spec {C D E : SSet.{u}} (F : D ⟶ C) (Φ : D ⟶ E) (Ψ : C ⟶ E)
    (ε : Δ[1] ⊗ D ⟶ E) (h0 : stdSimplex.δ 0 ▷ D ≫ ε = snd _ _ ≫ Φ)
    (h1 : stdSimplex.δ 1 ▷ D ≫ ε = snd _ _ ≫ F ≫ Ψ) :
    yonedaEquiv.symm (counitVertex F Φ Ψ ε h0 h1) ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)) ∧
      yonedaEquiv.symm (counitVertex F Φ Ψ ε h0 h1) ≫ comma.toProd _ _ ≫ fst _ _ =
        curry (fst C Δ[0] ≫ Ψ) := by
  refine ⟨?_, ?_⟩
  · rw [counitVertex]; erw [Equiv.symm_apply_apply]; exact pullback.lift_fst _ _ _
  · rw [counitVertex]; erw [Equiv.symm_apply_apply]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)

/-- In `F^* ↓ Φ` with `F : Δ¹ ⟶ Δ⁰` and `Φ` the identity of `Δ¹`, every family of vertices of
`Δ¹` is constant at `0`: such a vertex has an arrow to the vertex `0`. -/
theorem limComma_toProd {W : SSet.{u}} {p : Δ[0] ⟶ sHom Δ[1] Δ[1]}
    (hp : uncurry p = fst Δ[1] Δ[0])
    (x : W ⟶ comma (eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1]) p) :
    x ≫ comma.toProd _ _ ≫ fst _ _ = curry (const (pt 0)) := by
  obtain ⟨c0, c1⟩ := comma_cond_uncurry x
  obtain ⟨k, hk⟩ : ∃ k, x ≫ comma.toProd _ _ ≫ fst _ _ = curry k :=
    ⟨uncurry _, (curry_uncurry _).symm⟩
  have r0 : uncurry (x ≫ comma.toProd _ _ ≫ fst _ _ ≫
      eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1]) =
        stdSimplex.σ 0 ▷ W ≫ k :=
    (congrArg uncurry ((((Category.assoc _ _ _).trans
      (congrArg (x ≫ ·) (Category.assoc _ _ _))).symm.trans
        (congrArg (· ≫ eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1])
          hk)).trans (curry_comp_eHomWhiskerRight _ _))).trans (uncurry_curry _)
  have r1 : uncurry (x ≫ comma.toProd _ _ ≫ snd _ _ ≫ p) = fst Δ[1] W :=
    (congrArg uncurry ((Category.assoc _ _ _).trans
      (congrArg (x ≫ ·) (Category.assoc _ _ _))).symm).trans
        ((uncurry_natural_left _ _).trans ((congrArg (_ ◁ _ ≫ ·) hp).trans (whiskerLeft_fst _ _)))
  replace c0 := c0.trans (congrArg (Δ[1] ◁ snd Δ[0] W ≫ ·) r0)
  replace c1 := c1.trans (congrArg (Δ[1] ◁ snd Δ[0] W ≫ ·) r1)
  have H : Δ[0] ◁ (const (X := Δ[0]) (pt 1) ▷ W) ≫ (stdSimplex.δ 1 ▷ (Δ[1] ⊗ W) ≫
      uncurry (uncurry (x ≫ comma.toArrow _ _))) = const (pt 0) := by
    rw [whisker_exchange_assoc, c1, whiskerLeft_fst, whiskerRight_fst,
      stdSimplex.δ_one_eq_const, comp_const]
  have H1 := (Δ[0] ◁ (const (X := Δ[0]) (pt 0) ▷ W)) ≫= eq_const_zero _ H
  rw [comp_const, whisker_exchange_assoc, c0] at H1
  have hs : lift (fst Δ[0] W) (𝟙 _) ≫ stdSimplex.δ 1 ▷ (Δ[0] ⊗ W) ≫ Δ[1] ◁ snd Δ[0] W ≫
      stdSimplex.σ 0 ▷ W = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  have H2 := lift (fst Δ[0] W) (𝟙 _) ≫= H1
  rw [comp_const, reassoc_of% hs] at H2
  rw [hk, H2]

/-- In `F^* ↓ Φ` with `F : Δ¹ ⟶ Δ⁰` and `Φ` the identity of `Δ¹`, any two families of vertices
agree. -/
theorem limComma_hom_ext {W : SSet.{u}} {p : Δ[0] ⟶ sHom Δ[1] Δ[1]}
    (hp : uncurry p = fst Δ[1] Δ[0])
    (x y : W ⟶ comma
      (eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1]) p) : x = y := by
  have hP : x ≫ comma.toProd _ _ = y ≫ comma.toProd _ _ :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((limComma_toProd hp x).trans
        ((limComma_toProd hp y).symm.trans (Category.assoc _ _ _).symm)))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hP' {Z : SSet.{u}} (r : _ ⟶ Z) : x ≫ comma.toProd _ _ ≫ r = y ≫ comma.toProd _ _ ≫ r :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hP).trans (Category.assoc _ _ _))
  refine pullback.hom_ext (arrow_hom_ext fun i => ?_) hP
  fin_cases i
  · exact (Category.assoc _ _ _).trans (((comma_cond x).1.trans (hP' _)).trans
      (((comma_cond y).1).symm.trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans (((comma_cond x).2.trans (hP' _)).trans
      (((comma_cond y).2).symm.trans (Category.assoc _ _ _).symm))

/-- The smaller of two coordinates, a map `Δ¹ × Δ¹ ⟶ Δ¹`. -/
def infMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    (stdSimplex.objMk (n := ⦋1⦌) (m := m)
      ⟨fun k => min (stdSimplex.asOrderHom x.1 k) (stdSimplex.asOrderHom x.2 k), fun _ _ h =>
        min_le_min ((stdSimplex.asOrderHom x.1).monotone h)
          ((stdSimplex.asOrderHom x.2).monotone h)⟩ : (Δ[1] : SSet.{u}).obj m)
  naturality _ _ _ := rfl

/-- `infMap` runs to the identity of `Δ¹`. -/
theorem δ_zero_whiskerRight_infMap :
    stdSimplex.δ 0 ▷ Δ[1] ≫ infMap.{u} = snd _ _ ≫ 𝟙 Δ[1] := by
  apply hom_ext_of_vertices
  rintro ⟨a, p⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  apply stdSimplex.ext
  intro k
  fin_cases k
  fin_cases j
  fin_cases i <;> rfl

/-- `infMap` runs from the constant functor at `0`. -/
theorem δ_one_whiskerRight_infMap :
    stdSimplex.δ 1 ▷ Δ[1] ≫ infMap.{u} = snd _ _ ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 := by
  apply hom_ext_of_vertices
  rintro ⟨a, p⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  apply stdSimplex.ext
  intro k
  fin_cases k
  fin_cases j
  fin_cases i <;> rfl

/-- `F^* ↓ 𝟙` with `F : Δ¹ ⟶ Δ⁰` is a point. -/
noncomputable def isTerminal_limComma :
    IsTerminal (comma (eHomWhiskerRight SSet (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) Δ[1])
      (curry (fst Δ[1] Δ[0] ≫ 𝟙 Δ[1]) : Δ[0] ⟶ sHom Δ[1] Δ[1])) :=
  IsTerminal.ofUniqueHom
    (fun W => stdSimplex.isTerminalObj₀.from W ≫ yonedaEquiv.symm (counitVertex _ _ _ infMap
      δ_zero_whiskerRight_infMap δ_one_whiskerRight_infMap))
    (fun _ _ => limComma_hom_ext (by rw [uncurry_curry, Category.comp_id]) _ _)

end KanExtensionPointComma

open KanExtensionPointComma

/-- A colimit as a left Kan extension along the functor to the point, for a diagram with two
objects: `F` is the functor `Δ¹ ⟶ Δ⁰` and `Φ` the identity of `Δ¹`. The vertex `1`, the colimit
of `Φ`, is a left Kan extension of `Φ` along `F`; its unit runs from `Φ` to the constant functor
at `1`. A vertex with an arrow from `Φ` receives an arrow from `1`, so is `1`: the comma
`Φ ↓ F^*` is a point. -/
theorem exists_isLeftKanExtension_id_along_toPoint :
    ∃ η : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1],
      IsLeftKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1])
        (const (stdSimplex.obj₀Equiv.symm 1)) η := by
  have h : IsLeftKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1])
      (stdSimplex.δ 0) supMap :=
    ⟨quasicategory_stdSimplex 0, quasicategory_stdSimplex 1, quasicategory_stdSimplex 1,
      unitVertex _ _ _ supMap δ_one_whiskerRight_supMap δ_zero_whiskerRight_supMap,
      (unitVertex_spec _ _ _ _ _ _).1, (unitVertex_spec _ _ _ _ _ _).2,
      isHomInitial_of_terminal isTerminal_colimComma _⟩
  rw [stdSimplex.δ_zero_eq_const] at h
  exact ⟨_, h⟩

/-- The value is forced: a left Kan extension of the identity of `Δ¹` along `Δ¹ ⟶ Δ⁰` is the
vertex `1`. The unit has an arrow from the vertex `1`, the value of `Φ` at `1`, to the value of
`Ψ`. -/
theorem IsLeftKanExtension.eq_const_of_id_along_toPoint {Ψ : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
    {η : Δ[1] ⊗ Δ[1] ⟶ Δ[1]}
    (h : IsLeftKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1]) Ψ η) :
    Ψ = const (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨h0, h1⟩ := IsLeftKanExtension.unit _ _ h
  have he : Δ[1] ◁ (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ η = const (pt 1) :=
    eq_const_one_of_zero _ (by
      rw [← stdSimplex.δ_one_eq_const, ← whisker_exchange_assoc, h0, whiskerLeft_snd_assoc,
        Category.comp_id, stdSimplex.δ_zero_eq_const, comp_const])
  have h2 := (stdSimplex.δ 0 ▷ Δ[0]) ≫= he
  rw [← whisker_exchange_assoc, h1, whiskerLeft_snd_assoc, comp_const] at h2
  have hσ : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [reassoc_of% hσ] at h2
  have h3 := lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫= h2
  rwa [comp_const, lift_snd_assoc, Category.id_comp] at h3

/-- Non-instance: the vertex `0` of `Δ¹`, the limit of the identity of `Δ¹`, is no left Kan
extension of it along `Δ¹ ⟶ Δ⁰`, whatever the unit. -/
theorem not_isLeftKanExtension_id_along_toPoint_vertex_zero (η : Δ[1] ⊗ Δ[1] ⟶ Δ[1]) :
    ¬ IsLeftKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0)) η := fun h => by
  have h1 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    (f.app _ (stdSimplex.obj₀Equiv.symm 0)) 0) (IsLeftKanExtension.eq_const_of_id_along_toPoint h)
  exact absurd h1 (by decide)

/-- A limit as a right Kan extension along the functor to the point, for a diagram with two
objects: `F` is the functor `Δ¹ ⟶ Δ⁰` and `Φ` the identity of `Δ¹`. The vertex `0`, the limit of
`Φ`, is a right Kan extension of `Φ` along `F`; its counit runs from the constant functor at `0`
to `Φ`. A vertex with an arrow to `Φ` has an arrow to `0`, so is `0`: the comma `F^* ↓ Φ` is a
point. -/
theorem exists_isRightKanExtension_id_along_toPoint :
    ∃ ε : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1],
      IsRightKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1])
        (const (stdSimplex.obj₀Equiv.symm 0)) ε := by
  have h : IsRightKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1])
      (stdSimplex.δ 1) infMap :=
    ⟨quasicategory_stdSimplex 0, quasicategory_stdSimplex 1, quasicategory_stdSimplex 1,
      counitVertex _ _ _ infMap δ_zero_whiskerRight_infMap δ_one_whiskerRight_infMap,
      (counitVertex_spec _ _ _ _ _ _).1, (counitVertex_spec _ _ _ _ _ _).2,
      fun _ => trivialFibrations_toUnit_of_terminal
        (isTerminal_pullback_of_terminal _ _ (isTerminal_limComma.isTerminalObj (ihom Δ[1]) _)
          stdSimplex.isTerminalObj₀ isTerminal_limComma isTerminal_limComma)⟩
  rw [stdSimplex.δ_one_eq_const] at h
  exact ⟨_, h⟩

/-- The value is forced: a right Kan extension of the identity of `Δ¹` along `Δ¹ ⟶ Δ⁰` is the
vertex `0`. The counit has an arrow from the value of `Ψ` to the vertex `0`, the value of `Φ` at
`0`. -/
theorem IsRightKanExtension.eq_const_of_id_along_toPoint {Ψ : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
    {ε : Δ[1] ⊗ Δ[1] ⟶ Δ[1]}
    (h : IsRightKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1]) Ψ ε) :
    Ψ = const (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨h0, h1⟩ := IsRightKanExtension.counit _ _ h
  have he : Δ[1] ◁ (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ε = const (pt 0) :=
    eq_const_zero_of_one _ (by
      rw [← stdSimplex.δ_zero_eq_const, ← whisker_exchange_assoc, h0, whiskerLeft_snd_assoc,
        Category.comp_id, stdSimplex.δ_one_eq_const, comp_const])
  have h2 := (stdSimplex.δ 1 ▷ Δ[0]) ≫= he
  rw [← whisker_exchange_assoc, h1, whiskerLeft_snd_assoc, comp_const] at h2
  have hσ : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [reassoc_of% hσ] at h2
  have h3 := lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫= h2
  rwa [comp_const, lift_snd_assoc, Category.id_comp] at h3

/-- Non-instance: the vertex `1` of `Δ¹`, the colimit of the identity of `Δ¹`, is no right Kan
extension of it along `Δ¹ ⟶ Δ⁰`, whatever the counit. -/
theorem not_isRightKanExtension_id_along_toPoint_vertex_one (ε : Δ[1] ⊗ Δ[1] ⟶ Δ[1]) :
    ¬ IsRightKanExtension (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (𝟙 Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1)) ε := fun h => by
  have h1 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    (f.app _ (stdSimplex.obj₀Equiv.symm 0)) 0)
      (IsRightKanExtension.eq_const_of_id_along_toPoint h)
  exact absurd h1 (by decide)

/-! ### The empty diagram: general quasi-categories and nerves of arbitrary categories -/

section EmptyDiagram

variable {E : SSet.{u}}

/-- Along `∅ ⟶ Δ⁰` the comma `Φ ↓ F^*` is `E` itself. -/
private noncomputable def leftCommaIso
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) :
    comma (curry (fst _ Δ[0] ≫ Φ) : Δ[0] ⟶ sHom _ E) (eHomWhiskerRight SSet F E) ≅ E :=
  have := isIso_comma_toProd (isTerminalIhomEmpty.{u} E) (curry (fst _ Δ[0] ≫ Φ))
    (eHomWhiskerRight SSet F E)
  asIso (comma.toProd (curry (fst _ Δ[0] ≫ Φ)) (eHomWhiskerRight SSet F E)) ≪≫
    asIso (snd _ _) ≪≫ evZeroIso E

/-- Along `∅ ⟶ Δ⁰` into a quasi-category `E`, the left Kan extensions of the empty diagram are the
initial vertices of `E`, whatever the (empty) unit. -/
theorem isLeftKanExtension_empty_iff [hE : Quasicategory E]
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) (Ψ : Δ[0] ⟶ E)
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) :
    IsLeftKanExtension F Φ Ψ η ↔ IsHomInitial E (yonedaEquiv Ψ) := by
  have hB := isTerminalIhomEmpty.{u} E
  constructor
  · rintro ⟨-, -, -, v, -, hP, hv⟩ w
    have hv1 : (leftCommaIso F Φ).hom.app _ v = yonedaEquiv Ψ :=
      app_vertex (comma.toProd _ _ ≫ snd _ _) _ Ψ hP
    have h := contractible_map_of_iso (leftCommaIso F Φ) _ _
      (hv ((leftCommaIso F Φ).inv.app _ w))
    rwa [hv1, Iso.inv_hom_id_app_apply] at h
  · intro h
    refine isLeftKanExtension_of_leftVertex (quasicategory_stdSimplex 0) quasicategory_emptySSet
      hE hB F Φ Ψ η (isHomInitial_of_iso (leftCommaIso F Φ) ?_)
    have hP : yonedaEquiv.symm (KanExtensionSanity.leftVertex hB F Φ Ψ η) ≫
        comma.toProd _ _ ≫ snd _ _ = curry (fst _ Δ[0] ≫ Ψ) := by
      rw [KanExtensionSanity.leftVertex]; erw [Equiv.symm_apply_apply]
      exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)
    have hv : (leftCommaIso F Φ).hom.app _ (KanExtensionSanity.leftVertex hB F Φ Ψ η) =
        yonedaEquiv Ψ :=
      app_vertex (comma.toProd _ _ ≫ snd _ _) _ Ψ hP
    rw [hv]
    exact h

/-- Along `∅ ⟶ Δ⁰` the comma `F^* ↓ Φ` is `E` itself. -/
private noncomputable def rightCommaIso
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) :
    comma (eHomWhiskerRight SSet F E) (curry (fst _ Δ[0] ≫ Φ) : Δ[0] ⟶ sHom _ E) ≅ E :=
  have hI := isIso_comma_toProd (isTerminalIhomEmpty.{u} E) (eHomWhiskerRight SSet F E)
    (curry (fst _ Δ[0] ≫ Φ) : Δ[0] ⟶ sHom _ E)
  @asIso _ _ _ _ _ hI ≪≫ asIso (fst _ _) ≪≫ evZeroIso E

/-- Along `∅ ⟶ Δ⁰` into a quasi-category `E`, the right Kan extensions of the empty diagram are
the terminal vertices of `E`, those to which every mapping space is contractible, whatever the
(empty) counit. -/
theorem isRightKanExtension_empty_iff [hE : Quasicategory E]
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) (Ψ : Δ[0] ⟶ E)
    (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) :
    IsRightKanExtension F Φ Ψ ε ↔
      ∀ w : E _⦋0⦌, trivialFibrations (toUnit (homSpace E w (yonedaEquiv Ψ))) := by
  have hB := isTerminalIhomEmpty.{u} E
  constructor
  · rintro ⟨-, -, -, v, -, hP, hv⟩ w
    have hv1 : (rightCommaIso F Φ).hom.app _ v = yonedaEquiv Ψ :=
      app_vertex (comma.toProd _ _ ≫ fst _ _) _ Ψ hP
    have h := contractible_map_of_iso (rightCommaIso F Φ) _ _
      (hv ((rightCommaIso F Φ).inv.app _ w))
    rwa [hv1, Iso.inv_hom_id_app_apply] at h
  · intro h
    refine isRightKanExtension_of_rightVertex (quasicategory_stdSimplex 0) quasicategory_emptySSet
      hE hB F Φ Ψ ε fun w => contractible_of_iso (rightCommaIso F Φ) _ _ ?_
    have hP : yonedaEquiv.symm (KanExtensionSanity.rightVertex hB F Φ Ψ ε) ≫
        comma.toProd _ _ ≫ fst _ _ = curry (fst _ Δ[0] ≫ Ψ) := by
      rw [KanExtensionSanity.rightVertex]; erw [Equiv.symm_apply_apply]
      exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)
    have hv : (rightCommaIso F Φ).hom.app _ (KanExtensionSanity.rightVertex hB F Φ Ψ ε) =
        yonedaEquiv Ψ :=
      app_vertex (comma.toProd _ _ ≫ fst _ _) _ Ψ hP
    rw [hv]
    exact h _

end EmptyDiagram

section EmptyDiagramNerve

universe v w

variable {D : Type w} [Category.{v} D]

/-- Agreement with ordinary categories: along `∅ ⟶ Δ⁰` into the nerve of a category `D`, an
object `x` of `D` is a left Kan extension of the empty diagram exactly when `x` is an initial
object of `D`. -/
theorem isLeftKanExtension_empty_nerve_iff
    (F : ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex) : SSet.{max w v}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex) : SSet.{max w v}) ⟶ nerve D) (x : D)
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex) : SSet.{max w v}) ⟶ nerve D) :
    IsLeftKanExtension F Φ (const (nerveEquiv.symm x)) η ↔ Nonempty (IsInitial x) := by
  have hc : yonedaEquiv (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max w v}) ⟶ nerve D) =
      nerveEquiv.symm x := yonedaEquiv_const _
  rw [isLeftKanExtension_empty_iff, hc]
  constructor
  · intro h
    have h' := fun y => (trivialFibrations_toUnit_homSpace_nerve_iff_unique x y).1 (h _)
    exact ⟨IsInitial.ofUniqueHom (fun y => (h' y).some.default) fun y m => (h' y).some.uniq m⟩
  · rintro ⟨h⟩ w
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff_unique x y).2
      ⟨⟨⟨h.to y⟩, fun m => h.hom_ext m _⟩⟩

/-- Agreement with ordinary categories: along `∅ ⟶ Δ⁰` into the nerve of a category `D`, an
object `x` of `D` is a right Kan extension of the empty diagram exactly when `x` is a terminal
object of `D`. -/
theorem isRightKanExtension_empty_nerve_iff
    (F : ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex) : SSet.{max w v}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex) : SSet.{max w v}) ⟶ nerve D) (x : D)
    (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{max w v}).Subcomplex) : SSet.{max w v}) ⟶ nerve D) :
    IsRightKanExtension F Φ (const (nerveEquiv.symm x)) ε ↔ Nonempty (IsTerminal x) := by
  have hc : yonedaEquiv (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max w v}) ⟶ nerve D) =
      nerveEquiv.symm x := yonedaEquiv_const _
  rw [isRightKanExtension_empty_iff, hc]
  constructor
  · intro h
    have h' := fun y => (trivialFibrations_toUnit_homSpace_nerve_iff_unique y x).1 (h _)
    exact ⟨IsTerminal.ofUniqueHom (fun y => (h' y).some.default) fun y m => (h' y).some.uniq m⟩
  · rintro ⟨h⟩ w
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff_unique y x).2
      ⟨⟨⟨h.from y⟩, fun m => h.hom_ext m _⟩⟩

/-- In the nerve of the category of types the one-point type, the terminal object, is a right Kan
extension of the empty diagram along `∅ ⟶ Δ⁰`. -/
theorem isRightKanExtension_empty_nerve_type_punit
    (F : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ nerve Type)
    (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ nerve Type) :
    IsRightKanExtension F Φ (const (nerveEquiv.symm (PUnit : Type))) ε :=
  (isRightKanExtension_empty_nerve_iff F Φ _ ε).2 ⟨Types.isTerminalPUnit⟩

/-- Non-instance, outside preorders: in the nerve of the category of types every vertex has an
edge to the type `Bool`, which is weakly terminal, but `Bool` is not a right Kan extension of the
empty diagram along `∅ ⟶ Δ⁰`: the one-point type has two maps to it. -/
theorem not_isRightKanExtension_empty_nerve_type_bool :
    (∀ w : (nerve Type) _⦋0⦌, Nonempty (Edge w (nerveEquiv.symm (Bool : Type)))) ∧
      ∀ (F : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ Δ[0])
        (Φ : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ nerve Type)
        (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ nerve Type),
        ¬ IsRightKanExtension F Φ (const (nerveEquiv.symm (Bool : Type))) ε := by
  refine ⟨fun w => ?_, fun F Φ ε h => ?_⟩
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective w
    exact ⟨nerve.edgeMk (TypeCat.ofHom fun _ : X => true)⟩
  · obtain ⟨t⟩ := (isRightKanExtension_empty_nerve_iff F Φ _ ε).1 h
    exact Bool.noConfusion (congrArg (fun f : (PUnit : Type) ⟶ Bool => f PUnit.unit)
      (t.hom_ext (TypeCat.ofHom fun _ => true) (TypeCat.ofHom fun _ => false)))

/-- In the nerve of the category of types the empty type, the initial object, is a left Kan
extension of the empty diagram along `∅ ⟶ Δ⁰`, and the one-point type is not. -/
theorem isLeftKanExtension_empty_nerve_type_pempty
    (F : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ nerve Type)
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) ⟶ nerve Type) :
    IsLeftKanExtension F Φ (const (nerveEquiv.symm (PEmpty : Type))) η ∧
      ¬ IsLeftKanExtension F Φ (const (nerveEquiv.symm (PUnit : Type))) η := by
  refine ⟨(isLeftKanExtension_empty_nerve_iff F Φ _ η).2 ⟨Types.isInitialPEmpty⟩, fun h => ?_⟩
  obtain ⟨t⟩ := (isLeftKanExtension_empty_nerve_iff F Φ _ η).1 h
  exact Bool.noConfusion (congrArg (fun f : (PUnit : Type) ⟶ Bool => f PUnit.unit)
    (t.hom_ext (TypeCat.ofHom fun _ => true) (TypeCat.ofHom fun _ => false)))

/-- Outside preorders: in the classifying space of a monoid `G`, the nerve of the category with
one object and endomorphisms `G`, the point is a left Kan extension of the empty diagram along
`∅ ⟶ Δ⁰` exactly when `G` is trivial. -/
theorem isLeftKanExtension_empty_nerve_singleObj_iff (G : Type v) [Monoid G]
    (F : ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ nerve (SingleObj G))
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ nerve (SingleObj G)) :
    IsLeftKanExtension F Φ (const (nerveEquiv.symm (SingleObj.star G))) η ↔ Subsingleton G := by
  rw [isLeftKanExtension_empty_nerve_iff]
  constructor
  · rintro ⟨t⟩
    exact ⟨fun a b => t.hom_ext (show SingleObj.star G ⟶ SingleObj.star G from a) b⟩
  · intro hG
    exact ⟨IsInitial.ofUniqueHom (fun _ => (1 : G)) fun _ m => Subsingleton.elim (α := G) m 1⟩

/-- Outside preorders: in the classifying space of a monoid `G` the point is a right Kan extension
of the empty diagram along `∅ ⟶ Δ⁰` exactly when `G` is trivial. -/
theorem isRightKanExtension_empty_nerve_singleObj_iff (G : Type v) [Monoid G]
    (F : ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ nerve (SingleObj G))
    (ε : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ nerve (SingleObj G)) :
    IsRightKanExtension F Φ (const (nerveEquiv.symm (SingleObj.star G))) ε ↔ Subsingleton G := by
  rw [isRightKanExtension_empty_nerve_iff]
  constructor
  · rintro ⟨t⟩
    exact ⟨fun a b => t.hom_ext (show SingleObj.star G ⟶ SingleObj.star G from a) b⟩
  · intro hG
    exact ⟨IsTerminal.ofUniqueHom (fun _ => (1 : G)) fun _ m => Subsingleton.elim (α := G) m 1⟩

/-- Non-instance, outside preorders: the point of the classifying space of a non-trivial monoid
`G`, such as the group with two elements, is neither a left nor a right Kan extension of the empty
diagram along `∅ ⟶ Δ⁰`, although it has an edge to and from every vertex: its mapping space to
itself is not empty, but is the discrete set `G`. -/
theorem not_isLeftKanExtension_empty_nerve_singleObj (G : Type v) [Monoid G] [Nontrivial G]
    (F : ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ Δ[0])
    (Φ : ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ nerve (SingleObj G))
    (η : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v}) ⟶ nerve (SingleObj G)) :
    (∀ w : (nerve (SingleObj G)) _⦋0⦌,
        Nonempty (Edge (nerveEquiv.symm (SingleObj.star G)) w) ∧
          Nonempty (Edge w (nerveEquiv.symm (SingleObj.star G)))) ∧
      ¬ IsLeftKanExtension F Φ (const (nerveEquiv.symm (SingleObj.star G))) η ∧
      ¬ IsRightKanExtension F Φ (const (nerveEquiv.symm (SingleObj.star G))) η := by
  refine ⟨fun w => ?_,
    fun h => not_subsingleton G ((isLeftKanExtension_empty_nerve_singleObj_iff _ F Φ η).1 h),
    fun h => not_subsingleton G ((isRightKanExtension_empty_nerve_singleObj_iff _ F Φ η).1 h)⟩
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
  exact ⟨⟨nerve.edgeMk (show SingleObj.star G ⟶ y from (1 : G))⟩,
    ⟨nerve.edgeMk (show y ⟶ SingleObj.star G from (1 : G))⟩⟩

end EmptyDiagramNerve

/-! ### The universal property and the comparison of two Kan extensions, for all functors -/

section Universal

/-- Two edges `e`, `e'` from `x` to `y` with a contractible mapping space are homotopic: some edge
`d` is a composite of the degenerate edge at `x` with `e'` and of `e` with the degenerate edge
at `y`. -/
private theorem exists_compStruct_of_contractible {X : SSet.{u}} {x y : X _⦋0⦌}
    (h : trivialFibrations (toUnit (homSpace X x y))) (e e' : Edge x y) :
    ∃ d : Edge x y, Nonempty (Edge.CompStruct (Edge.id x) e' d) ∧
      Nonempty (Edge.CompStruct e (Edge.id y) d) := by
  have hv : ∀ φ : Edge x y, ∃ k : (Δ[0] : SSet.{u}) ⟶ homSpace X x y,
      homSpaceCylinder k = fst _ _ ≫ yonedaEquiv.symm φ.edge := fun φ =>
    exists_homSpaceCylinder_eq _
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  obtain ⟨k, hk⟩ := hv e
  obtain ⟨k', hk'⟩ := hv e'
  obtain ⟨p⟩ := nonempty_edge_of_trivialFibrations_toUnit h (yonedaEquiv k) (yonedaEquiv k')
  have hd0 : const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm p.edge = k := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_zero p)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hd1 : const (stdSimplex.obj₀Equiv.symm 1) ≫ yonedaEquiv.symm p.edge = k' := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_one p)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hI : (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = yonedaEquiv (𝟙 _) :=
    stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hE : ∀ φ : Edge x y, (yonedaEquiv.symm φ.edge).app _
      (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = φ.edge := fun φ => by
    rw [hI]; exact yonedaEquiv_symm_app_id _
  have h₀ := homSpaceCylinder_app_of_const_comp _ k _ hd0 _ hk (stdSimplex.objMk₁ 1)
  have h₁ := homSpaceCylinder_app_of_const_comp _ k' _ hd1 _ hk' (stdSimplex.objMk₁ 1)
  rw [hE] at h₀ h₁
  exact exists_compStruct_of_homSpace_edge (yonedaEquiv.symm p.edge) e e'
    (h₀.symm.trans (congrArg (fun t => (homSpaceCylinder (yonedaEquiv.symm p.edge)).app
      (Opposite.op ⦋1⦌) (stdSimplex.objMk₁ 1, t))
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
    (h₁.symm.trans (congrArg (fun t => (homSpaceCylinder (yonedaEquiv.symm p.edge)).app
      (Opposite.op ⦋1⦌) (stdSimplex.objMk₁ 1, t))
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))

/-- The universal property of a left Kan extension, for all functors: its vertex `(Ψ, η)` of the
comma `Φ ↓ F^*` has an edge to every vertex `w` of the comma; two such edges are homotopic; and
the space of them is a Kan complex in which every sphere bounds. -/
theorem IsLeftKanExtension.exists_vertex {Ψ : C ⟶ E} {η : Δ[1] ⊗ D ⟶ E}
    (h : IsLeftKanExtension F Φ Ψ η) :
    ∃ v : (comma (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E) (eHomWhiskerRight SSet F E)) _⦋0⦌,
      yonedaEquiv.symm v ≫ comma.toArrow _ _ =
          curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ η)) ∧
        yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = curry (fst C Δ[0] ≫ Ψ) ∧
        ∀ w, Nonempty (Edge v w) ∧
          (∀ e e' : Edge v w, ∃ d : Edge v w, Nonempty (Edge.CompStruct (Edge.id v) e' d) ∧
            Nonempty (Edge.CompStruct e (Edge.id w) d)) ∧
          KanComplex (homSpace _ v w) ∧
          ∀ (n : ℕ) (s : (∂Δ[n] : SSet.{u}) ⟶ homSpace _ v w),
            ∃ d : Δ[n] ⟶ homSpace _ v w, ∂Δ[n].ι ≫ d = s := by
  obtain ⟨-, -, -, v, hA, hP, hv⟩ := h
  refine ⟨v, hA, hP, fun w => ⟨?_, exists_compStruct_of_contractible (hv w),
    kanComplex_of_trivialFibrations_toUnit (hv w),
    (trivialFibrations_toUnit_iff_boundary _).1 (hv w)⟩⟩
  obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv w)
  exact nonempty_edge_of_homSpace _ _ _ k

/-- The universal property of a right Kan extension, for all functors: its vertex `(Ψ, ε)` of the
comma `F^* ↓ Φ` has an edge from every vertex `w` of the comma; two such edges are homotopic; and
the space of them is a Kan complex in which every sphere bounds. -/
theorem IsRightKanExtension.exists_vertex {Ψ : C ⟶ E} {ε : Δ[1] ⊗ D ⟶ E}
    (h : IsRightKanExtension F Φ Ψ ε) :
    ∃ v : (comma (eHomWhiskerRight SSet F E) (curry (fst D Δ[0] ≫ Φ) : Δ[0] ⟶ sHom D E)) _⦋0⦌,
      yonedaEquiv.symm v ≫ comma.toArrow _ _ =
          curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ ε)) ∧
        yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = curry (fst C Δ[0] ≫ Ψ) ∧
        ∀ w, Nonempty (Edge w v) ∧
          (∀ e e' : Edge w v, ∃ d : Edge w v, Nonempty (Edge.CompStruct (Edge.id w) e' d) ∧
            Nonempty (Edge.CompStruct e (Edge.id v) d)) ∧
          KanComplex (homSpace _ w v) ∧
          ∀ (n : ℕ) (s : (∂Δ[n] : SSet.{u}) ⟶ homSpace _ w v),
            ∃ d : Δ[n] ⟶ homSpace _ w v, ∂Δ[n].ι ≫ d = s := by
  obtain ⟨-, -, -, v, hA, hP, hv⟩ := h
  refine ⟨v, hA, hP, fun w => ⟨?_, exists_compStruct_of_contractible (hv w),
    kanComplex_of_trivialFibrations_toUnit (hv w),
    (trivialFibrations_toUnit_iff_boundary _).1 (hv w)⟩⟩
  obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv w)
  exact nonempty_edge_of_homSpace _ _ _ k

/-- Exchanging the factors, then restricting along a vertex of `Δ¹`. -/
private theorem whiskerRight_lift_snd_fst (c : Δ[0] ⟶ Δ[1]) (C : SSet.{u}) :
    c ▷ C ≫ lift (snd Δ[1] C) (fst Δ[1] C) = lift (snd Δ[0] C) (fst Δ[0] C) ≫ C ◁ c := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Comparison of two left Kan extensions, for all functors: if `Ψ` and `Ψ'` are left Kan
extensions of `Φ` along `F`, some natural transformation `Δ¹ ⊗ C ⟶ E` runs from `Ψ` (at the
vertex `0`) to `Ψ'` (at the vertex `1`); exchanging the two, one runs back. -/
theorem IsLeftKanExtension.exists_natTrans {Ψ Ψ' : C ⟶ E} {η η' : Δ[1] ⊗ D ⟶ E}
    (h : IsLeftKanExtension F Φ Ψ η) (h' : IsLeftKanExtension F Φ Ψ' η') :
    ∃ H : Δ[1] ⊗ C ⟶ E, stdSimplex.δ 1 ▷ C ≫ H = snd _ _ ≫ Ψ ∧
      stdSimplex.δ 0 ▷ C ≫ H = snd _ _ ≫ Ψ' := by
  obtain ⟨-, -, -, v, -, hP, hv⟩ := h
  obtain ⟨-, -, -, v', -, hP', -⟩ := h'
  obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv v')
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ k
  have h1 : stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm v := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have h0 : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm v' := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  refine ⟨lift (snd _ _) (fst _ _) ≫
    uncurry (yonedaEquiv.symm e.edge ≫ comma.toProd _ _ ≫ snd _ _), ?_, ?_⟩
  · rw [reassoc_of% whiskerRight_lift_snd_fst, ← uncurry_natural_left, reassoc_of% h1]
    refine (congrArg (fun g => lift (snd _ _) (fst _ _) ≫ uncurry g) hP).trans ?_
    rw [uncurry_curry, lift_fst_assoc]
  · rw [reassoc_of% whiskerRight_lift_snd_fst, ← uncurry_natural_left, reassoc_of% h0]
    refine (congrArg (fun g => lift (snd _ _) (fst _ _) ≫ uncurry g) hP').trans ?_
    rw [uncurry_curry, lift_fst_assoc]

/-- Comparison of two right Kan extensions, for all functors: if `Ψ` and `Ψ'` are right Kan
extensions of `Φ` along `F`, some natural transformation `Δ¹ ⊗ C ⟶ E` runs from `Ψ` (at the
vertex `0`) to `Ψ'` (at the vertex `1`); exchanging the two, one runs back. -/
theorem IsRightKanExtension.exists_natTrans {Ψ Ψ' : C ⟶ E} {ε ε' : Δ[1] ⊗ D ⟶ E}
    (h : IsRightKanExtension F Φ Ψ ε) (h' : IsRightKanExtension F Φ Ψ' ε') :
    ∃ H : Δ[1] ⊗ C ⟶ E, stdSimplex.δ 1 ▷ C ≫ H = snd _ _ ≫ Ψ ∧
      stdSimplex.δ 0 ▷ C ≫ H = snd _ _ ≫ Ψ' := by
  obtain ⟨-, -, -, v, -, hP, -⟩ := h
  obtain ⟨-, -, -, v', -, hP', hv'⟩ := h'
  obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv' v)
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ k
  have h1 : stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm v := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have h0 : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm v' := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  refine ⟨lift (snd _ _) (fst _ _) ≫
    uncurry (yonedaEquiv.symm e.edge ≫ comma.toProd _ _ ≫ fst _ _), ?_, ?_⟩
  · rw [reassoc_of% whiskerRight_lift_snd_fst, ← uncurry_natural_left, reassoc_of% h1]
    refine (congrArg (fun g => lift (snd _ _) (fst _ _) ≫ uncurry g) hP).trans ?_
    rw [uncurry_curry, lift_fst_assoc]
  · rw [reassoc_of% whiskerRight_lift_snd_fst, ← uncurry_natural_left, reassoc_of% h0]
    refine (congrArg (fun g => lift (snd _ _) (fst _ _) ≫ uncurry g) hP').trans ?_
    rw [uncurry_curry, lift_fst_assoc]

end Universal

end SSet
