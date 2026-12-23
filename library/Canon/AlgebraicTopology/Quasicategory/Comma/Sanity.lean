/-
Tests for the comma object of two maps of simplicial sets.
-/
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.SSet.MappingSpaceVertex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Tests for `SSet.comma` and the maps around it

* `B ⟶ B ^ Δ[0]` is an isomorphism, sending a vertex `b` to the map `Δ[0] ⟶ B` at `b`; in every
  degree its value at the only simplex of `Δ[0]` is the simplex itself, pulled back; it keeps the
  three edges of `Δ[1]` apart; it is the only natural family of maps `B ⟶ B ^ Δ[0]`, and the
  transpose of the projection `Δ[0] ⊗ B ⟶ B`.
* The evaluation `B ^ Δ[1] ⟶ B ^ Δ[0]` at the vertex `i` sends a map `g : Δ[1] ⟶ B` to its
  `i`-th vertex; on `Δ[1]` the two evaluations differ.
* The vertices of `p ↓ q` are the triples `(e, f, g)` of a vertex `e` of `E`, a vertex `f` of `F`
  and an arrow `g` of `B` from `p e` to `q f`.
* `p ↓ q` is the pullback of the restriction to the endpoints `B ^ Δ[1] ⟶ B ⊗ B` along `p ⊗ₘ q`.
* For a quasi-category `B` the projection of `p ↓ q` to `E ⊗ F` is an inner fibration; if `E` and
  `F` are quasi-categories too, so is `p ↓ q`.
* The comma object of the identity of `B` with itself is `B ^ Δ[1]`.
* In `Δ[1]` the comma object of the vertex `0` over the vertex `1` has a vertex, and that of the
  vertex `1` over the vertex `0` has none.
* `SSet.hoEHomMap` is functorial; on objects it composes a map `A ⟶ X` with `f`, on the class of
  an edge of `X ^ A` it composes the edge with `f`, and for `A = Δ[0]` it is the functor that `f`
  induces on homotopy categories, read through `B ≅ B ^ Δ[0]`.
-/

namespace SSet.CommaSanity

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open Opposite

variable {B : SSet.{u}}

/-- The vertex of `B ^ Δ[1]` given by a map `g : Δ[1] ⟶ B` is sent by the evaluation at the
vertex `i` to the vertex of `B ^ Δ[0]` given by the `i`-th vertex of `g`. -/
theorem evVertex_app_homEquiv' (g : Δ[1] ⟶ B) (i : Fin 2) :
    (B.evVertex i).app (op ⦋0⦌) (homEquiv' Δ[1] B g) =
      homEquiv' Δ[0] B (const (stdSimplex.obj₀Equiv.symm i) ≫ g) :=
  eHomWhiskerRight_app_homEquiv' _ g

/-- The canonical map `B ⟶ B ^ Δ[0]` sends a vertex `b` to the vertex given by the map
`Δ[0] ⟶ B` that picks `b`. -/
theorem toEHomStdSimplexZero_app_vertex (b : B _⦋0⦌) :
    B.toEHomStdSimplexZero.app (op ⦋0⦌) b = homEquiv' Δ[0] B (const b) := by
  refine Functor.functorHom_ext fun Y f => ?_
  ext x
  obtain ⟨Y⟩ := Y
  have hf : f = (SimplexCategory.const Y ⦋0⦌ 0).op := by
    apply Quiver.Hom.unop_inj
    ext j : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  subst hf
  rfl

/-- The canonical map `B ⟶ B ^ Δ[0]` is an isomorphism. -/
theorem isIso_toEHomStdSimplexZero (B : SSet.{u}) : IsIso B.toEHomStdSimplexZero := by
  have : ∀ n, IsIso (B.toEHomStdSimplexZero.app n) := fun n => by
    have hs := subsingleton_stdSimplex_zero.{u}
    rw [isIso_iff_bijective]
    constructor
    · intro b b' h
      have h' := congrArg (fun φ : (sHom Δ[0] B).obj n =>
        φ.app n (𝟙 n) (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))) h
      have h'' : B.map (𝟙 n) b = B.map (𝟙 n) b' := h'
      simpa using h''
    · intro h
      refine ⟨h.app n (𝟙 n) (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)), ?_⟩
      refine Functor.functorHom_ext fun Y f => ?_
      ext x
      have hn := ConcreteCategory.congr_hom (h.naturality f (𝟙 n))
        (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))
      have hx : x = (Δ[0] : SSet.{u}).map f
          (stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)) :=
        (hs Y).elim _ _
      subst hx
      have hf : (ConcreteCategory.hom ((unop (coyoneda.rightOp.obj n)).map f)) (𝟙 n) = f := by
        simp
      rw [hf] at hn
      exact hn.symm
  exact NatIso.isIso_of_isIso_app _

/-- In every degree: the image of an `n`-simplex `b`, read at `f : ⦋m⦌ ⟶ ⦋n⦌` and the only
`m`-simplex of `Δ[0]`, is the `m`-simplex `b ∘ f`; in particular at `f = 𝟙` it is `b` itself. -/
theorem toEHomStdSimplexZero_app_apply (n m : SimplexCategoryᵒᵖ) (b : B.obj n) (f : n ⟶ m)
    (x : (Δ[0] : SSet.{u}).obj m) :
    (B.toEHomStdSimplexZero.app n b).app m f x = B.map f b :=
  rfl

/-- Edges. In `Δ[1]` the non-degenerate edge `01` goes to an edge of `Δ[1] ^ Δ[0]` that differs
from the images of the two degenerate edges `00` and `11`. -/
theorem toEHomStdSimplexZero_app_edge (i : Fin 2) :
    (Δ[1] : SSet.{u}).toEHomStdSimplexZero.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) ≠
      (Δ[1] : SSet.{u}).toEHomStdSimplexZero.app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ i)) := by
  intro h
  have hi := isIso_toEHomStdSimplexZero (Δ[1] : SSet.{u})
  have hb : Function.Bijective ((Δ[1] : SSet.{u}).toEHomStdSimplexZero.app (op ⦋1⦌)) :=
    (isIso_iff_bijective _).1 inferInstance
  have h1 := stdSimplex.objEquiv.symm.injective (hb.1 h)
  have h2 : ∀ j : Fin 2, j = i := fun j => congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom j) h1
  exact absurd ((h2 0).trans (h2 1).symm) (by decide)

/-- A natural family of self-maps of all simplicial sets is the identity: on `Δ[n]` it fixes the
`n + 1` vertices, hence every simplex. -/
theorem natural_endomorphism_eq_id (ε : ∀ X : SSet.{u}, X ⟶ X)
    (hε : ∀ (X Y : SSet.{u}) (φ : X ⟶ Y), ε X ≫ φ = φ ≫ ε Y) (X : SSet.{u}) : ε X = 𝟙 X := by
  have h0 : ∀ φ : (Δ[0] : SSet.{u}) ⟶ Δ[0], φ = 𝟙 _ := fun φ =>
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hstd : ∀ n : ℕ, ε (Δ[n] : SSet.{u}) = 𝟙 _ := by
    intro n
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun i => ?_)
    have hv := hε Δ[0] Δ[n] (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
    rw [h0 (ε Δ[0]), Category.id_comp] at hv
    have h := congrArg yonedaEquiv hv
    have he : ∀ ψ : (Δ[n] : SSet.{u}) ⟶ Δ[n],
        yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ ψ) =
          (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (yonedaEquiv ψ) :=
      fun ψ => (yonedaEquiv_naturality _ _).symm
    have h' := (he (ε Δ[n])).symm.trans
      (h.symm.trans ((congrArg yonedaEquiv (Category.comp_id _)).symm.trans (he (𝟙 _))))
    exact congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ => z 0) h'
  ext n x
  obtain ⟨⟨n⟩⟩ := n
  have h := hε Δ[n] X (yonedaEquiv.symm x)
  rw [hstd, Category.id_comp] at h
  have h2 := congrArg yonedaEquiv h
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
  exact h2.symm

/-- The canonical map is the only natural family of maps `B ⟶ B ^ Δ[0]`. -/
theorem toEHomStdSimplexZero_unique (η : ∀ X : SSet.{u}, X ⟶ sHom Δ[0] X)
    (hη : ∀ (X Y : SSet.{u}) (φ : X ⟶ Y),
      η X ≫ eHomWhiskerLeft SSet Δ[0] φ = φ ≫ η Y) (X : SSet.{u}) :
    η X = X.toEHomStdSimplexZero := by
  have hi : ∀ X : SSet.{u}, IsIso X.toEHomStdSimplexZero := isIso_toEHomStdSimplexZero
  have h := natural_endomorphism_eq_id (fun X => η X ≫ inv X.toEHomStdSimplexZero)
    (fun X Y φ => by
      rw [Category.assoc, ← Category.assoc φ, ← hη X Y φ, Category.assoc]
      congr 1
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      ext n b
      refine Functor.functorHom_ext fun m g => ?_
      ext x
      exact (NatTrans.naturality_apply φ g b).symm) X
  rwa [IsIso.comp_inv_eq, Category.id_comp] at h

/-- Under the adjunction between `Δ[0] ⊗ -` and the internal hom, the canonical map `B ⟶ B ^ Δ[0]`
is the transpose of the projection `Δ[0] ⊗ B ⟶ B`. -/
theorem uncurry_toEHomStdSimplexZero (B : SSet.{u}) :
    MonoidalClosed.uncurry (A := (Δ[0] : SSet.{u})) (X := B) (B.toEHomStdSimplexZero) =
      snd (Δ[0] : SSet.{u}) B := by
  ext n ⟨p, b⟩
  exact ConcreteCategory.congr_hom (B.map_id n) b

/-- In `Δ[1]` the image of the edge `0 ⟶ 1` is not the image of the degenerate edge at a vertex. -/
theorem toEHomStdSimplexZero_edge_ne_degenerate (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (Δ[1] : SSet.{u}).toEHomStdSimplexZero.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) ≠
      (Δ[1] : SSet.{u}).toEHomStdSimplexZero.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 v) := by
  intro h
  have hi := isIso_toEHomStdSimplexZero (Δ[1] : SSet.{u})
  have hb : Function.Bijective ((Δ[1] : SSet.{u}).toEHomStdSimplexZero.app (op ⦋1⦌)) :=
    (isIso_iff_bijective _).1 inferInstance
  have h1 := congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom)
    (congrArg stdSimplex.objEquiv (hb.1 h))
  rw [Equiv.apply_symm_apply] at h1
  have e := congrArg (fun g : Fin 2 →o Fin 2 => g 0) h1
  have e' := congrArg (fun g : Fin 2 →o Fin 2 => g 1) h1
  exact absurd (e.trans e'.symm) (by decide)

/-- The evaluations of `Δ[1] ^ Δ[1]` at the two vertices differ: on the identity of `Δ[1]` they
give the vertices `0` and `1`. -/
theorem evVertex_zero_ne_one :
    (Δ[1] : SSet.{u}).evVertex 0 ≠ (Δ[1] : SSet.{u}).evVertex 1 := by
  intro h
  have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) (homEquiv' Δ[1] Δ[1] (𝟙 _))) h
  simp only [evVertex_app_homEquiv', Category.comp_id] at h1
  have h2 := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    stdSimplex.obj₀Equiv (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    ((homEquiv' Δ[0] Δ[1]).injective h1)
  simp only [const_app_vertex, Equiv.apply_symm_apply] at h2
  exact absurd h2 (by decide)

open HigherCat in
/-- Evaluation at the vertex `i` of `Δ[1]` is the `i`-th end of a path, read in `B ^ Δ[0]`. -/
theorem pathSpace_ev_comp (i : Fin 2) :
    pathSpace.ev B i ≫ B.toEHomStdSimplexZero = B.evVertex i := by
  ext n x
  refine Functor.functorHom_ext fun m g => ?_
  ext y
  have h := ConcreteCategory.congr_hom (x.naturality g (𝟙 n))
    ((const (stdSimplex.obj₀Equiv.symm i) : B ⟶ (Δ[1] : SSet.{u})).app n
      ((pathSpace.ev B i).app n x))
  have hg : (ConcreteCategory.hom ((unop (coyoneda.rightOp.obj n)).map g)) (𝟙 n) = g := by simp
  rw [hg] at h
  exact h.symm

open HigherCat in
/-- For a quasi-category `B` the restriction of `B ^ Δ[1]` to the two ends is an inner
fibration. -/
theorem innerFibration_ends (B : SSet.{u}) [Quasicategory B] :
    InnerFibration (lift (pathSpace.ev B 0) (pathSpace.ev B 1)) := by
  rw [innerFibration_iff]
  intro _ _ j hj
  let r := (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app B
  have hr := mem_innerFibrations r _ hj
  refine ⟨fun {a b} sq => ?_⟩
  have w₀ := congrArg (· ≫ fst _ _) sq.w
  have w₁ := congrArg (· ≫ snd _ _) sq.w
  simp only [Category.assoc, lift_fst, lift_snd, pathSpace.comp_ev] at w₀ w₁
  let c := MonoidalClosed.curry (boundaryOneTensorDesc (b ≫ fst _ _) (b ≫ snd _ _))
  have sq' : CommSq a j r c := ⟨MonoidalClosed.uncurry_injective (by
    refine (MonoidalClosed.uncurry_pre_app _ a _).trans ((boundary_ι_whiskerRight_comp _).trans ?_)
    rw [w₀, w₁]
    exact ((MonoidalClosed.uncurry_natural_left j c).trans
      (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _))).symm)⟩
  have h := (MonoidalClosed.uncurry_pre_app _ sq'.lift _).symm.trans
    ((congrArg MonoidalClosed.uncurry sq'.fac_right).trans (MonoidalClosed.uncurry_curry _))
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h
  refine ⟨⟨sq'.lift, sq'.fac_left, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩
  · rw [Category.assoc, lift_fst, pathSpace.comp_ev, e₀]
  · rw [Category.assoc, lift_snd, pathSpace.comp_ev, e₁]

section Comma

variable {E F : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- The square defining the comma object commutes. -/
theorem comma_condition :
    comma.toArrow p q ≫ lift (B.evVertex 0) (B.evVertex 1) =
      comma.toProd p q ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) :=
  pullback.condition

/-- The comma object, with its projections to `B ^ Δ[1]` and to `E ⊗ F`, is universal among the
squares over the restriction to the endpoints and `p × q`. -/
theorem comma_isPullback :
    IsPullback (comma.toArrow p q) (comma.toProd p q) (lift (B.evVertex 0) (B.evVertex 1))
      ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) :=
  IsPullback.of_hasPullback _ _

/-- The comma object is the pullback along `p ⊗ₘ q` of the restriction to the two endpoints
`B ^ Δ[1] ⟶ B ⊗ B`, read through the isomorphism `B ≅ B ^ Δ[0]`. -/
theorem comma_isPullback_prod :
    haveI := isIso_toEHomStdSimplexZero B
    IsPullback (comma.toArrow p q) (comma.toProd p q)
      (lift (B.evVertex 0 ≫ inv B.toEHomStdSimplexZero)
        (B.evVertex 1 ≫ inv B.toEHomStdSimplexZero))
      (p ⊗ₘ q) := by
  have := isIso_toEHomStdSimplexZero B
  refine IsPullback.of_iso (comma_isPullback p q) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (B.toEHomStdSimplexZero ⊗ₘ B.toEHomStdSimplexZero)).symm ?_ ?_ ?_ ?_
  · simp
  · simp
  · ext <;> simp
  · ext <;> simp

open HigherCat in
/-- **The square of the source**: `p ↓ q` is the pullback of the ends of paths in `B` along
`p ⊗ₘ q`. -/
theorem comma_isPullback_pathSpace : IsPullback (comma.toArrow p q) (comma.toProd p q)
    (lift (pathSpace.ev B 0) (pathSpace.ev B 1)) (p ⊗ₘ q) := by
  have := isIso_toEHomStdSimplexZero B
  have e : ∀ i, B.evVertex i ≫ inv B.toEHomStdSimplexZero = pathSpace.ev B i := fun i =>
    (IsIso.comp_inv_eq _).2 (pathSpace_ev_comp i).symm
  have h := comma_isPullback_prod p q
  rwa [e, e] at h

/-- For a quasi-category `B` the projection of the comma object to `E ⊗ F` is an inner
fibration. -/
theorem innerFibration_comma_toProd [Quasicategory B] : InnerFibration (comma.toProd p q) :=
  ⟨innerFibrations.of_isPullback (comma_isPullback_pathSpace p q) (innerFibration_ends B).mem⟩

/-- **The comma object of quasi-categories is a quasi-category**, with no condition on `p` and
`q`. -/
theorem quasicategory_comma [Quasicategory E] [Quasicategory F] [Quasicategory B] :
    Quasicategory (comma p q) := by
  have := innerFibration_comma_toProd p q
  have : InnerFibration (fst E F) := ⟨innerFibrations.of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct E F) terminalIsTerminal).flip
    (mem_innerFibrations (terminal.from F))⟩
  have := quasicategory_of_innerFibration (fst E F)
  exact quasicategory_of_innerFibration (comma.toProd p q)

/-- The arrow of `B` carried by a vertex of the comma object. -/
noncomputable def arrowOf (x : (comma p q) _⦋0⦌) : Δ[1] ⟶ B :=
  (homEquiv' Δ[1] B).symm ((comma.toArrow p q).app (op ⦋0⦌) x)

/-- The arrow carried by a vertex of `p ↓ q` starts at the image under `p` of its component in
`E`. -/
theorem arrowOf_source (x : (comma p q) _⦋0⦌) :
    (arrowOf p q x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      p.app (op ⦋0⦌) ((comma.toProd p q).app (op ⦋0⦌) x).1 := by
  have h := congrArg (fun φ => (φ.app (op ⦋0⦌) x).1) (comma_condition p q)
  have h' : (B.evVertex 0).app (op ⦋0⦌) ((comma.toArrow p q).app (op ⦋0⦌) x) =
      B.toEHomStdSimplexZero.app (op ⦋0⦌) (p.app (op ⦋0⦌) ((comma.toProd p q).app (op ⦋0⦌) x).1) := h
  rw [← (homEquiv' Δ[1] B).apply_symm_apply ((comma.toArrow p q).app (op ⦋0⦌) x),
    evVertex_app_homEquiv', toEHomStdSimplexZero_app_vertex, const_comp] at h'
  have h2 := (homEquiv' Δ[0] B).injective h'
  have h3 := congrArg (fun φ : Δ[0] ⟶ B => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h2
  simpa only [const_app_vertex, arrowOf] using h3

/-- The arrow carried by a vertex of `p ↓ q` ends at the image under `q` of its component in
`F`. -/
theorem arrowOf_target (x : (comma p q) _⦋0⦌) :
    (arrowOf p q x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      q.app (op ⦋0⦌) ((comma.toProd p q).app (op ⦋0⦌) x).2 := by
  have h := congrArg (fun φ => (φ.app (op ⦋0⦌) x).2) (comma_condition p q)
  have h' : (B.evVertex 1).app (op ⦋0⦌) ((comma.toArrow p q).app (op ⦋0⦌) x) =
      B.toEHomStdSimplexZero.app (op ⦋0⦌) (q.app (op ⦋0⦌) ((comma.toProd p q).app (op ⦋0⦌) x).2) := h
  rw [← (homEquiv' Δ[1] B).apply_symm_apply ((comma.toArrow p q).app (op ⦋0⦌) x),
    evVertex_app_homEquiv', toEHomStdSimplexZero_app_vertex, const_comp] at h'
  have h2 := (homEquiv' Δ[0] B).injective h'
  have h3 := congrArg (fun φ : Δ[0] ⟶ B => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h2
  simpa only [const_app_vertex, arrowOf] using h3

/-- The vertices of `p ↓ q` are the triples of a vertex `e` of `E`, a vertex `f` of `F` and an
arrow of `B` from `p e` to `q f`. -/
theorem comma_vertex_existsUnique (e : E _⦋0⦌) (f : F _⦋0⦌) (g : Δ[1] ⟶ B)
    (h0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) e)
    (h1 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = q.app (op ⦋0⦌) f) :
    ∃! x : (comma p q) _⦋0⦌, (comma.toProd p q).app (op ⦋0⦌) x = (e, f) ∧ arrowOf p q x = g := by
  have cond : eHomEquiv SSet g ≫ lift (B.evVertex 0) (B.evVertex 1) =
      lift (E.unitHomEquiv.symm e) (F.unitHomEquiv.symm f) ≫
        ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
      apply (sHom Δ[0] B).unitHomEquiv.injective
      rw [unitHomEquiv_symm_comp, Equiv.apply_symm_apply]
      show (B.evVertex 0).app (op ⦋0⦌) (homEquiv' Δ[1] B g) =
        B.toEHomStdSimplexZero.app (op ⦋0⦌) (p.app (op ⦋0⦌) e)
      rw [evVertex_app_homEquiv', toEHomStdSimplexZero_app_vertex, const_comp, h0]
    · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
      apply (sHom Δ[0] B).unitHomEquiv.injective
      rw [unitHomEquiv_symm_comp, Equiv.apply_symm_apply]
      show (B.evVertex 1).app (op ⦋0⦌) (homEquiv' Δ[1] B g) =
        B.toEHomStdSimplexZero.app (op ⦋0⦌) (q.app (op ⦋0⦌) f)
      rw [evVertex_app_homEquiv', toEHomStdSimplexZero_app_vertex, const_comp, h1]
  refine ⟨(comma p q).unitHomEquiv (pullback.lift _ _ cond), ⟨?_, ?_⟩, ?_⟩
  · show ((pullback.lift _ _ cond ≫ comma.toProd p q).app (op ⦋0⦌)) PUnit.unit = (e, f)
    rw [comma.toProd, pullback.lift_snd]
    refine Prod.ext ?_ ?_
    · show ((lift (E.unitHomEquiv.symm e) (F.unitHomEquiv.symm f) ≫ fst E F).app (op ⦋0⦌))
        PUnit.unit = e
      rw [lift_fst]
      exact E.unitHomEquiv.apply_symm_apply e
    · show ((lift (E.unitHomEquiv.symm e) (F.unitHomEquiv.symm f) ≫ snd E F).app (op ⦋0⦌))
        PUnit.unit = f
      rw [lift_snd]
      exact F.unitHomEquiv.apply_symm_apply f
  · have h : (comma.toArrow p q).app (op ⦋0⦌)
        ((comma p q).unitHomEquiv (pullback.lift _ _ cond)) = homEquiv' Δ[1] B g := by
      show ((pullback.lift _ _ cond ≫ comma.toArrow p q).app (op ⦋0⦌)) PUnit.unit = _
      rw [comma.toArrow, pullback.lift_fst]
      rfl
    rw [arrowOf, h, Equiv.symm_apply_apply]
  · rintro y ⟨hy1, hy2⟩
    have key : (comma p q).unitHomEquiv.symm y = pullback.lift _ _ cond := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        refine (unitHomEquiv_symm_comp y (comma.toArrow p q)).trans ?_
        apply (sHom Δ[1] B).unitHomEquiv.injective
        rw [Equiv.apply_symm_apply]
        rw [arrowOf, Equiv.symm_apply_eq] at hy2
        exact hy2
      · rw [pullback.lift_snd]
        refine (unitHomEquiv_symm_comp y (comma.toProd p q)).trans ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, unitHomEquiv_symm_comp]
          congr 1
          exact congrArg Prod.fst hy1
        · rw [lift_snd, unitHomEquiv_symm_comp]
          congr 1
          exact congrArg Prod.snd hy1
    rw [← key, Equiv.apply_symm_apply]

/-- The comma object of the identity of `B` with itself is the arrow object `B ^ Δ[1]`. -/
theorem isIso_comma_toArrow_id (B : SSet.{u}) : IsIso (comma.toArrow (𝟙 B) (𝟙 B)) := by
  have := isIso_toEHomStdSimplexZero B
  have h : IsIso ((𝟙 B ≫ B.toEHomStdSimplexZero) ⊗ₘ (𝟙 B ≫ B.toEHomStdSimplexZero)) :=
    inferInstance
  exact pullback_fst_iso_of_right_iso _ _

/-- In the comma object of the identity of `Δ[1]` with itself, the first component of the
projection to the product is the source of the arrow. -/
theorem comma_toProd_id_source (x : (comma (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)) _⦋0⦌) :
    ((homEquiv' Δ[1] (Δ[1] : SSet.{0})).symm
        ((comma.toArrow (𝟙 _) (𝟙 _)).app (op ⦋0⦌) x)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      ((comma.toProd (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)).app (op ⦋0⦌) x).1 :=
  arrowOf_source (𝟙 _) (𝟙 _) x

/-- In the comma object of the identity of `Δ[1]` with itself, the second component of the
projection to the product is the target of the arrow. -/
theorem comma_toProd_id_target (x : (comma (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)) _⦋0⦌) :
    ((homEquiv' Δ[1] (Δ[1] : SSet.{0})).symm
        ((comma.toArrow (𝟙 _) (𝟙 _)).app (op ⦋0⦌) x)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      ((comma.toProd (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)).app (op ⦋0⦌) x).2 :=
  arrowOf_target (𝟙 _) (𝟙 _) x

/-- The identity arrow of `Δ[1]` is a vertex of the identity comma object over the two different
vertices `0` and `1`, in this order. -/
theorem comma_toProd_id_exists_ne :
    ∃ x : (comma (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)) _⦋0⦌,
      ((comma.toProd (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)).app (op ⦋0⦌) x).1 =
          stdSimplex.obj₀Equiv.symm 0 ∧
        ((comma.toProd (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)).app (op ⦋0⦌) x).2 =
          stdSimplex.obj₀Equiv.symm 1 ∧
        ((comma.toProd (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)).app (op ⦋0⦌) x).1 ≠
          ((comma.toProd (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)).app (op ⦋0⦌) x).2 := by
  obtain ⟨x, ⟨hx, -⟩, -⟩ := comma_vertex_existsUnique (𝟙 (Δ[1] : SSet.{0})) (𝟙 _)
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) (𝟙 _) rfl rfl
  refine ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx, ?_⟩
  rw [congrArg Prod.fst hx, congrArg Prod.snd hx]
  exact fun h => absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- In every dimension the two components of the projection are the ends of the arrow: this
determines them in the comma object of an identity with itself. -/
theorem comma_toProd_id_ends (B : SSet.{u}) :
    (comma.toArrow (𝟙 B) (𝟙 B) ≫ B.evVertex 0 =
        comma.toProd (𝟙 B) (𝟙 B) ≫ fst B B ≫ B.toEHomStdSimplexZero) ∧
      comma.toArrow (𝟙 B) (𝟙 B) ≫ B.evVertex 1 =
        comma.toProd (𝟙 B) (𝟙 B) ≫ snd B B ≫ B.toEHomStdSimplexZero := by
  have h := comma_condition (𝟙 B) (𝟙 B)
  constructor
  · simpa using congrArg (fun φ => φ ≫ fst _ _) h
  · simpa using congrArg (fun φ => φ ≫ snd _ _) h

/-- In `Δ[1]` there is an arrow from the vertex `0` to the vertex `1`: the comma object of the
vertex `0` over the vertex `1` has a vertex. -/
theorem comma_vertex_zero_one :
    Nonempty ((comma (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) := by
  obtain ⟨x, -, -⟩ := comma_vertex_existsUnique
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 0) (𝟙 _)
    (by rw [const_app_vertex]; rfl) (by rw [const_app_vertex]; rfl)
  exact ⟨x⟩

/-- In `Δ[1]` there is no arrow from the vertex `1` to the vertex `0`: the comma object of the
vertex `1` over the vertex `0` has no vertex. -/
theorem comma_vertex_one_zero :
    IsEmpty ((comma (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) := by
  refine ⟨fun x => ?_⟩
  have h0 := arrowOf_source _ _ x
  have h1 := arrowOf_target _ _ x
  rw [const_app_vertex] at h0 h1
  have h := stdSimplex.obj₀Equiv_app_le (arrowOf _ _ x)
  rw [h0, h1] at h
  simp only [Equiv.apply_symm_apply] at h
  exact absurd h (by decide)

end Comma

section Ho

variable (A : SSet.{u}) {X Y Z : SSet.{u}}

/-- Composition with the identity induces the identity functor on homotopy categories. -/
theorem hoEHomMap_id (X : SSet.{u}) : hoEHomMap A (𝟙 X) = 𝟭 _ := by
  simp [hoEHomMap]

/-- Composition with `f ≫ g` induces the composite of the functors induced by `f` and `g`. -/
theorem hoEHomMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    hoEHomMap A (f ≫ g) = hoEHomMap A f ⋙ hoEHomMap A g := by
  simp [hoEHomMap]

/-- On objects, that is on maps `g : A ⟶ X`, the functor induced by `f` is `g ↦ g ≫ f`. -/
theorem hoEHomMap_obj (f : X ⟶ Y) (g : A ⟶ X) :
    hoFunctor.obj.equiv _ ((hoEHomMap A f).obj
      ((hoFunctor.obj.equiv _).symm (homEquiv' A X g))) = homEquiv' A Y (g ≫ f) := by
  rw [← eHomWhiskerLeft_app_homEquiv']
  rfl

open SimplicialObject.Truncated in
/-- On arrows: the class of an edge `e` of `X ^ A` is sent to the class of the edge of `Y ^ A`
obtained from `e` by composing with `f`. -/
theorem hoEHomMap_map_homMk (f : X ⟶ Y)
    {x₀ x₁ : ((truncation 2).obj (sHom A X)) _⦋0⦌₂} (e : Truncated.Edge x₀ x₁) :
    (hoEHomMap A f).map (Truncated.HomotopyCategory.homMk e) =
      Truncated.HomotopyCategory.homMk (e.map ((truncation 2).map (eHomWhiskerLeft SSet A f))) :=
  rfl

/-- The canonical map `B ⟶ B ^ Δ[0]` is natural in `B`. -/
theorem toEHomStdSimplexZero_naturality (f : X ⟶ Y) :
    X.toEHomStdSimplexZero ≫ eHomWhiskerLeft SSet Δ[0] f = f ≫ Y.toEHomStdSimplexZero := by
  ext n b
  refine Functor.functorHom_ext fun m g => ?_
  ext x
  exact NatTrans.naturality_apply f g b

/-- For `A = Δ[0]`, under the isomorphisms `X ≅ X ^ Δ[0]` and `Y ≅ Y ^ Δ[0]`, the functor induced
by `f` on mapping spaces is the functor that `f` induces on homotopy categories. -/
theorem hoEHomMap_stdSimplex_zero (f : X ⟶ Y) :
    (hoFunctor.map X.toEHomStdSimplexZero).toFunctor ⋙ hoEHomMap Δ[0] f =
      (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map Y.toEHomStdSimplexZero).toFunctor := by
  rw [hoEHomMap, ← Cat.Hom.comp_toFunctor, ← Functor.map_comp, toEHomStdSimplexZero_naturality,
    Functor.map_comp, Cat.Hom.comp_toFunctor]

end Ho

end SSet.CommaSanity
