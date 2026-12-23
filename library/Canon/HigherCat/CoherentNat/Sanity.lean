import Canon.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.CategoryTheory.Action

/-!
# Tests for homotopy coherent natural transformations

* Natural transformations give homotopy coherent ones, injectively, and evaluation, precomposition
  and postcomposition act on them as expected.
* A homotopy coherent transformation has a component at every object, a homotopy for every
  arrow that restricts to the two composites at its ends, and constant homotopies on identity
  arrows.
* Between the constant diagram at a point and the constant diagram at `Y`, the homotopy coherent
  transformations are the maps from the nerve of the index category to `Y`, and evaluation at an
  object is the value on the corresponding vertex of the nerve.  Over the ordered set `{0 < 1}`
  this gives a transformation that is not natural.
* Into a diagram of sets, seen as discrete simplicial sets, the values of a homotopy coherent
  transformation are strictly natural; from the point, the transformations are the sections of the
  diagram, so that the homotopy limit of a diagram of sets is its limit, and the homotopy fixed
  points of a monoid acting on a set are its fixed points.
* Transformations into the point are unique, and there are none into an empty target.
* The homotopy coherent Yoneda lemma: out of the diagram of discrete simplicial sets corepresented
  by an object `c`, evaluation at the identity of `c` is a weak homotopy equivalence onto the
  value at `c`.
-/

namespace HigherCat

namespace CoherentNatSanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

variable {D : Type} [SmallCategory D]

/-! ### Natural transformations -/

set_option backward.isDefEq.respectTransparency false in
/-- Distinct natural transformations give distinct homotopy coherent transformations. -/
theorem ofNatTrans_injective (F G : D ⥤ SSet.{u}) :
    Function.Injective (coherentNat.ofNatTrans : (F ⟶ G) → (coherentNat F G) _⦋0⦌) := by
  intro α β h
  ext d : 2
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) (ComposableArrows.mk₀ d)
  have h2 := congrArg (fun t => lift (𝟙 (F.obj d))
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ t) h1
  simp only [coherentNat.ofNatTrans, CoherentFamily.ofNatTrans] at h2
  erw [lift_fst_assoc, lift_fst_assoc, F.map_id, Category.id_comp, Category.id_comp,
    Category.id_comp] at h2
  exact h2

/-- Evaluating the transformation of a natural transformation `α` at a vertex `x` gives the
vertex `α x`. -/
theorem evalAt_ofNatTrans_apply {F G : D ⥤ SSet.{u}} (α : F ⟶ G) (d : D) (x : F.obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) (coherentNat.ofNatTrans α) = (α.app d).app (op ⦋0⦌) x :=
  coherentNat.evalAt_ofNatTrans α d x

/-- Precomposition sends the transformation of `α` to that of the composite. -/
theorem precomp_ofNatTrans_apply {F F' G : D ⥤ SSet.{u}} (β : F' ⟶ F) (α : F ⟶ G) :
    (coherentNat.precomp β G).app (op ⦋0⦌) (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (β ≫ α) :=
  coherentNat.precomp_ofNatTrans β α

/-- Postcomposition sends the transformation of `α` to that of the composite. -/
theorem postcomp_ofNatTrans_apply {F G G' : D ⥤ SSet.{u}} (α : F ⟶ G) (β : G ⟶ G') :
    (coherentNat.postcomp F β).app (op ⦋0⦌) (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (α ≫ β) :=
  coherentNat.postcomp_ofNatTrans α β

/-! ### Functoriality -/

/-- Precomposition with an identity is the identity. -/
theorem precomp_identity (F G : D ⥤ SSet.{u}) : coherentNat.precomp (𝟙 F) G = 𝟙 _ :=
  coherentNat.precomp_id F G

/-- Precomposition turns composites around. -/
theorem precomp_composite {F F' F'' : D ⥤ SSet.{u}} (α : F'' ⟶ F') (β : F' ⟶ F)
    (G : D ⥤ SSet.{u}) :
    coherentNat.precomp (α ≫ β) G = coherentNat.precomp β G ≫ coherentNat.precomp α G :=
  coherentNat.precomp_comp α β G

/-- Postcomposition with an identity is the identity. -/
theorem postcomp_identity (F G : D ⥤ SSet.{u}) : coherentNat.postcomp F (𝟙 G) = 𝟙 _ :=
  coherentNat.postcomp_id F G

/-- Postcomposition respects composites. -/
theorem postcomp_composite (F : D ⥤ SSet.{u}) {G G' G'' : D ⥤ SSet.{u}} (β : G ⟶ G')
    (γ : G' ⟶ G'') :
    coherentNat.postcomp F (β ≫ γ) = coherentNat.postcomp F β ≫ coherentNat.postcomp F γ :=
  coherentNat.postcomp_comp F β γ

/-- Precomposition and postcomposition commute. -/
theorem precomp_postcomp_comm {F F' G G' : D ⥤ SSet.{u}} (α : F' ⟶ F) (β : G ⟶ G') :
    coherentNat.postcomp F β ≫ coherentNat.precomp α G' =
      coherentNat.precomp α G ≫ coherentNat.postcomp F' β :=
  coherentNat.precomp_postcomp α β

/-- Evaluation after precomposition is evaluation at the image vertex. -/
theorem precomp_evalAt_eq {F F' G : D ⥤ SSet.{u}} (β : F' ⟶ F) (d : D) (x : F'.obj d _⦋0⦌) :
    coherentNat.precomp β G ≫ coherentNat.evalAt d x =
      coherentNat.evalAt d ((β.app d).app (op ⦋0⦌) x) :=
  coherentNat.precomp_evalAt β d x

/-- Evaluation is natural in the target diagram. -/
theorem postcomp_evalAt_eq {F G G' : D ⥤ SSet.{u}} (β : G ⟶ G') (d : D) (x : F.obj d _⦋0⦌) :
    coherentNat.postcomp F β ≫ coherentNat.evalAt d x = coherentNat.evalAt d x ≫ β.app d :=
  coherentNat.postcomp_evalAt β d x

/-! ### The data of a homotopy coherent transformation -/

/-- Transport of a component of a family along an equality of chains. -/
theorem family_congr {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (φ : CoherentFamily F G K) {n : ℕ}
    {σ τ : ComposableArrows D n} (e : σ = τ) :
    φ n σ = eqToHom (by rw [e]) ≫ φ n τ ≫ eqToHom (by rw [e]) := by
  subst e
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The homotopy that a homotopy coherent transformation assigns to an arrow `f : d ⟶ d'` starts
at the component at `d` followed by `G(f)`. -/
theorem edge_source {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) {d d' : D} (f : d ⟶ d') :
    F.obj d ◁ (SSet.stdSimplex.δ 1 ▷ Δ[0]) ≫ φ.1 1 (ComposableArrows.mk₁ f) =
      φ.1 0 (ComposableArrows.mk₀ d) ≫ G.map f := by
  have h := φ.2 0 1 (SimplexCategory.δ 1) (ComposableArrows.mk₁ f)
  have h1 : (nerve D).map (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₀ d := ComposableArrows.ext₀ rfl
  rw [family_congr φ.1 h1] at h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have e1 : (ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0))) = 𝟙 d := rfl
  have e2 : (ComposableArrows.mk₁ f).map (homOfLE (Fin.le_last
      ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.last 0)))) = f := rfl
  rw [e1, e2] at h
  erw [F.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The homotopy that a homotopy coherent transformation assigns to an arrow `f : d ⟶ d'` ends
at `F(f)` followed by the component at `d'`. -/
theorem edge_target {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) {d d' : D} (f : d ⟶ d') :
    F.obj d ◁ (SSet.stdSimplex.δ 0 ▷ Δ[0]) ≫ φ.1 1 (ComposableArrows.mk₁ f) =
      F.map f ▷ (Δ[0] ⊗ Δ[0]) ≫ φ.1 0 (ComposableArrows.mk₀ d') := by
  have h := φ.2 0 1 (SimplexCategory.δ 0) (ComposableArrows.mk₁ f)
  have h1 : (nerve D).map (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₀ d' := ComposableArrows.ext₀ rfl
  rw [family_congr φ.1 h1] at h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have e1 : (ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0))) = f := rfl
  have e2 : (ComposableArrows.mk₁ f).map (homOfLE (Fin.le_last
      ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.last 0)))) = 𝟙 d' := rfl
  rw [e1, e2] at h
  erw [G.map_id, Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- On the identity arrow of an object `d`, the homotopy of a homotopy coherent transformation is
the constant homotopy at its component at `d`. -/
theorem identity_chain {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) (d : D) :
    φ.1 1 (ComposableArrows.mk₁ (𝟙 d)) =
      F.obj d ◁ (SSet.stdSimplex.σ 0 ▷ Δ[0]) ≫ φ.1 0 (ComposableArrows.mk₀ d) := by
  have h := φ.2 1 0 (SimplexCategory.σ 0) (ComposableArrows.mk₀ d)
  have h1 : (nerve D).map (SimplexCategory.σ (0 : Fin 1)).op (ComposableArrows.mk₀ d) =
      ComposableArrows.mk₁ (𝟙 d) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp
    rfl
  rw [family_congr φ.1 h1] at h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  have e1 : (ComposableArrows.mk₀ d).map (homOfLE (Fin.zero_le
      ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 0))) = 𝟙 d := rfl
  rw [e1] at h
  erw [F.map_id, G.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
    at h
  exact h

/-! ### Constant diagrams: maps from the nerve -/

/-- The inclusion of the simplex as the middle factor of its product with two points. -/
def sec (n : ℕ) : (Δ[n] : SSet.{0}) ⟶ Δ[0] ⊗ Δ[n] ⊗ Δ[0] :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))

/-- The inclusion followed by the projection to the middle factor is the identity. -/
theorem sec_proj (n : ℕ) : sec n ≫ snd _ _ ≫ fst _ _ = 𝟙 _ := by
  simp [sec]

/-- The inclusion followed by the projection to the middle factor and a further map is that
map. -/
theorem sec_proj_comp {n : ℕ} {Z : SSet.{0}} (h : Δ[n] ⟶ Z) :
    sec n ≫ snd _ _ ≫ fst _ _ ≫ h = h := by
  have e := congrArg (fun t => t ≫ h) (sec_proj n)
  simpa using e

/-- The projection to the middle factor followed by the inclusion is the identity. -/
theorem proj_sec (n : ℕ) : snd (Δ[0] : SSet.{0}) (Δ[n] ⊗ Δ[0]) ≫ fst _ _ ≫ sec n = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [sec]
    · ext

/-- The inclusions of the middle factor are compatible with simplicial operators. -/
theorem sec_map {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    sec k ≫ (Δ[0] : SSet.{0}) ◁ (SSet.stdSimplex.map θ ▷ Δ[0]) =
      SSet.stdSimplex.map θ ≫ sec n := by
  apply CartesianMonoidalCategory.hom_ext
  · ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [sec]
    · ext

set_option backward.isDefEq.respectTransparency false in
/-- A map from the nerve of `D` to `Y` gives a homotopy coherent transformation from the constant
diagram at a point to the constant diagram at `Y`: on a chain `σ` it is the simplex that the map
assigns to `σ`. -/
theorem exists_of_nerve_map (Y : SSet.{0}) (g : nerve D ⟶ Y) :
    ∃ φ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) ((Functor.const D).obj Y)) _⦋0⦌,
      ∀ (n : ℕ) (σ : ComposableArrows D n),
        φ.1 n σ = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (g.app (op ⦋n⦌) σ) := by
  refine ⟨⟨fun n σ => snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (g.app (op ⦋n⦌) σ), ?_⟩,
    fun n σ => rfl⟩
  intro k n θ σ
  have hg : g.app (op ⦋k⦌) ((nerve D).map θ.op σ) = Y.map θ.op (g.app (op ⦋n⦌) σ) :=
    congrFun (congrArg (fun t => (ConcreteCategory.hom t : _ → _)) (g.naturality θ.op)) σ
  simp only [Functor.const_obj_obj, Functor.const_obj_map]
  rw [hg, ← SSet.yonedaEquiv_symm_naturality_left]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Every homotopy coherent transformation from the constant diagram at a point to the constant
diagram at `Y` comes from exactly one map from the nerve of `D` to `Y`: the homotopy limit of a
constant diagram is the space of maps out of the nerve. -/
theorem exists_unique_nerve_map (Y : SSet.{0})
    (φ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) ((Functor.const D).obj Y)) _⦋0⦌) :
    ∃! g : nerve D ⟶ Y, ∀ (n : ℕ) (σ : ComposableArrows D n),
      φ.1 n σ = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (g.app (op ⦋n⦌) σ) := by
  have key : ∀ (k n : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n),
      φ.1 k ((nerve D).map θ.op σ) = Δ[0] ◁ (SSet.stdSimplex.map θ ▷ Δ[0]) ≫ φ.1 n σ := by
    intro k n θ σ
    have h := φ.2 k n θ σ
    simp only [Functor.const_obj_obj, Functor.const_obj_map] at h
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id] at h
    exact h
  let g : nerve D ⟶ Y :=
    { app := fun Δ => ↾fun (σ : ComposableArrows D Δ.unop.len) =>
        SSet.yonedaEquiv (sec Δ.unop.len ≫ φ.1 Δ.unop.len σ)
      naturality := fun Δ Δ' f => by
        ext σ
        change SSet.yonedaEquiv (sec Δ'.unop.len ≫ φ.1 Δ'.unop.len ((nerve D).map f σ)) =
          Y.map f (SSet.yonedaEquiv (sec Δ.unop.len ≫ φ.1 Δ.unop.len σ))
        refine Eq.trans ?_ (SSet.yonedaEquiv_naturality f.unop _).symm
        refine congrArg SSet.yonedaEquiv ?_
        rw [← Category.assoc, ← sec_map, Category.assoc]
        exact congrArg (fun t => sec _ ≫ t) (key _ _ f.unop σ) }
  refine ⟨g, fun n σ => ?_, fun g' hg' => ?_⟩
  · change φ.1 n σ =
      snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (sec n ≫ φ.1 n σ))
    rw [Equiv.symm_apply_apply]
    have h := congrArg (fun t => t ≫ φ.1 n σ) (proj_sec n)
    simp only [Category.assoc, Category.id_comp] at h
    exact h.symm
  · ext Δ σ
    change g'.app Δ σ = SSet.yonedaEquiv (sec Δ.unop.len ≫ φ.1 Δ.unop.len σ)
    have h : sec Δ.unop.len ≫ φ.1 Δ.unop.len σ = SSet.yonedaEquiv.symm (g'.app Δ σ) :=
      (congrArg (fun t => sec Δ.unop.len ≫ t) (hg' Δ.unop.len σ)).trans (sec_proj_comp _)
    exact ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The value at an object `d` of the transformation given by a map from the nerve is the image
of the vertex `d` of the nerve. -/
theorem evalAt_of_nerve_map (Y : SSet.{0}) (g : nerve D ⟶ Y)
    (φ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) ((Functor.const D).obj Y)) _⦋0⦌)
    (h : ∀ (n : ℕ) (σ : ComposableArrows D n),
      φ.1 n σ = snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm (g.app (op ⦋n⦌) σ)) (d : D) :
    (coherentNat.evalAt d (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) φ =
      g.app (op ⦋0⦌) (ComposableArrows.mk₀ d) := by
  change SSet.yonedaEquiv (CoherentFamily.evalAt d _ φ.1) = _
  rw [CoherentFamily.evalAt, h 0 (ComposableArrows.mk₀ d)]
  erw [lift_snd_assoc, lift_fst_assoc]
  have e : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[0]) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  erw [e, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- Over the category of the ordered set `{0 < 1}` there is a homotopy coherent transformation,
between constant diagrams, that is not given by any natural transformation: the one of the
identity map of the nerve, whose values at the two objects differ. -/
theorem exists_not_ofNatTrans :
    ∃ φ : (coherentNat ((Functor.const (Fin 2)).obj (Δ[0] : SSet.{0}))
        ((Functor.const (Fin 2)).obj (nerve (Fin 2)))) _⦋0⦌,
      ∀ α, φ ≠ coherentNat.ofNatTrans α := by
  obtain ⟨φ, hφ⟩ := exists_of_nerve_map (D := Fin 2) (nerve (Fin 2)) (𝟙 _)
  refine ⟨φ, fun α h => ?_⟩
  have h0 := evalAt_of_nerve_map (nerve (Fin 2)) (𝟙 _) φ hφ 0
  have h1 := evalAt_of_nerve_map (nerve (Fin 2)) (𝟙 _) φ hφ 1
  rw [h, coherentNat.evalAt_ofNatTrans] at h0 h1
  have hα := α.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    Category.comp_id] at hα
  rw [hα] at h1
  have h2 := h0.symm.trans h1
  have h3 := congrArg (fun (τ : ComposableArrows (Fin 2) 0) => τ.obj 0) h2
  exact absurd h3 (by decide)

/-! ### Diagrams of sets: the homotopy limit is the limit -/

/-- Into a diagram of discrete simplicial sets all homotopies are constant, so the values of a
homotopy coherent transformation are strictly natural: its value at the image of a vertex `x`
under an arrow `g` is the image under `g` of its value at `x`. -/
theorem evalAt_map_discrete {F : D ⥤ SSet.{u}} (P : D ⥤ Type u) {d d' : D} (g : d ⟶ d')
    (x : F.obj d _⦋0⦌) (φ : (coherentNat F (P ⋙ discrete)) _⦋0⦌) :
    (coherentNat.evalAt d' ((F.map g).app _ x)).app (op ⦋0⦌) φ =
      P.map g ((coherentNat.evalAt d x).app (op ⦋0⦌) φ) := by
  have h := coherentNat.evalAt_map (F := F) (G := P ⋙ discrete) g (hasConstantPaths_discrete _) x
  rw [h]
  rfl

/-- The values of a homotopy coherent transformation from the point to a diagram of sets form a
section of the diagram: the homotopy limit of a diagram of sets lies in its limit. For a group
acting on a set these are fixed points. -/
theorem evalAt_mem_sections (P : D ⥤ Type)
    (φ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) (P ⋙ discrete)) _⦋0⦌) :
    (fun d => (coherentNat.evalAt (F := (Functor.const D).obj (Δ[0] : SSet.{0}))
      (G := P ⋙ discrete) d (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) φ) ∈
        P.sections := by
  intro d d' g
  have h := evalAt_map_discrete P g (F := (Functor.const D).obj (Δ[0] : SSet.{0}))
    (SSet.stdSimplex.obj₀Equiv.symm 0) φ
  exact h.symm

/-- A map from a simplex to a discrete simplicial set is determined by its restriction to one
vertex. -/
theorem discrete_hom_ext_of_vertex {S : Type} {n : ℕ} (θ : ⦋0⦌ ⟶ ⦋n⦌)
    {g g' : (Δ[n] : SSet.{0}) ⟶ discrete.obj S}
    (h : SSet.stdSimplex.map θ ≫ g = SSet.stdSimplex.map θ ≫ g') : g = g' := by
  apply SSet.yonedaEquiv.injective
  have e : ∀ t : (Δ[n] : SSet.{0}) ⟶ discrete.obj S,
      SSet.yonedaEquiv t = SSet.yonedaEquiv (SSet.stdSimplex.map θ ≫ t) := by
    intro t
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    have e1 : SSet.yonedaEquiv t = t.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) := rfl
    have e2 : (Δ[n] : SSet.{0}).map θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 _)) =
        SSet.stdSimplex.objEquiv.symm θ :=
      (SSet.stdSimplex.map_objEquiv_symm _ _).trans
        (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id θ))
    rw [e1, ← e2]
    exact (discrete_app_map t θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm
  rw [e g, e g', h]

set_option backward.isDefEq.respectTransparency false in
/-- A homotopy coherent transformation from the point to a diagram of sets is determined by its
values at the objects. -/
theorem eq_of_evalAt_eq (P : D ⥤ Type)
    (φ φ' : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) (P ⋙ discrete)) _⦋0⦌)
    (h : ∀ d, (coherentNat.evalAt (F := (Functor.const D).obj (Δ[0] : SSet.{0}))
        (G := P ⋙ discrete) d (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) φ =
      (coherentNat.evalAt (F := (Functor.const D).obj (Δ[0] : SSet.{0}))
        (G := P ⋙ discrete) d (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) φ') :
    φ = φ' := by
  have hsec : ∀ (ψ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) (P ⋙ discrete)) _⦋0⦌)
      (d : D), sec 0 ≫ ψ.1 0 (ComposableArrows.mk₀ d) =
        CoherentFamily.evalAt d (SSet.stdSimplex.obj₀Equiv.symm 0) ψ.1 := by
    intro ψ d
    rw [CoherentFamily.evalAt]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply CartesianMonoidalCategory.hom_ext <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h0 : ∀ d, sec 0 ≫ φ.1 0 (ComposableArrows.mk₀ d) =
      sec 0 ≫ φ'.1 0 (ComposableArrows.mk₀ d) := by
    intro d
    rw [hsec, hsec]
    exact SSet.yonedaEquiv.injective (h d)
  have key : ∀ (ψ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) (P ⋙ discrete)) _⦋0⦌)
      (n : ℕ) (σ : ComposableArrows D n),
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ sec n ≫ ψ.1 n σ =
        sec 0 ≫ ψ.1 0 (ComposableArrows.mk₀ σ.right) := by
    intro ψ n σ
    have hc := ψ.2 0 n (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) σ
    have h1 : (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op σ =
        ComposableArrows.mk₀ σ.right := ComposableArrows.ext₀ rfl
    rw [family_congr ψ.1 h1] at hc
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.const_obj_obj,
      Functor.const_obj_map] at hc
    have e2 : σ.map (homOfLE (Fin.le_last ((SimplexCategory.const ⦋0⦌ ⦋n⦌
        (Fin.last n)).toOrderHom (Fin.last 0)))) = 𝟙 _ := by
      rw [← σ.map_id]
      rfl
    rw [e2] at hc
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, (P ⋙ discrete).map_id,
      Category.comp_id] at hc
    rw [← Category.assoc, ← sec_map, Category.assoc]
    exact congrArg (fun t => sec 0 ≫ t) hc.symm
  refine Subtype.ext ?_
  funext n σ
  have h2 : sec n ≫ φ.1 n σ = sec n ≫ φ'.1 n σ :=
    discrete_hom_ext_of_vertex (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
      ((key φ n σ).trans ((h0 σ.right).trans (key φ' n σ).symm))
  have h3 := congrArg (fun t => snd (Δ[0] : SSet.{0}) (Δ[n] ⊗ Δ[0]) ≫ fst _ _ ≫ t) h2
  have p1 := congrArg (fun t => t ≫ φ.1 n σ) (proj_sec n)
  have p2 := congrArg (fun t => t ≫ φ'.1 n σ) (proj_sec n)
  simp only [Category.assoc, Category.id_comp] at p1 p2
  exact p1.symm.trans (h3.trans p2)

set_option backward.isDefEq.respectTransparency false in
/-- The homotopy limit of a diagram of sets is its limit: every section of the diagram is the
family of values of exactly one homotopy coherent transformation from the point. -/
theorem existsUnique_evalAt_eq_of_mem_sections (P : D ⥤ Type) {s : ∀ d, P.obj d}
    (hs : s ∈ P.sections) :
    ∃! φ : (coherentNat ((Functor.const D).obj (Δ[0] : SSet.{0})) (P ⋙ discrete)) _⦋0⦌,
      ∀ d, (coherentNat.evalAt (F := (Functor.const D).obj (Δ[0] : SSet.{0}))
        (G := P ⋙ discrete) d (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) φ = s d := by
  let α : (Functor.const D).obj (Δ[0] : SSet.{0}) ⟶ P ⋙ discrete :=
    { app := fun d => SSet.const (Y := discrete.obj (P.obj d)) (s d)
      naturality := fun d d' g => by
        rw [SSet.const_comp]
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        exact congrArg (fun y => SSet.const (Y := discrete.obj (P.obj d')) y) (hs g).symm }
  refine ⟨coherentNat.ofNatTrans α, fun d => coherentNat.evalAt_ofNatTrans α d _, fun φ hφ => ?_⟩
  exact eq_of_evalAt_eq P φ _
    (fun d => (hφ d).trans (coherentNat.evalAt_ofNatTrans α d _).symm)

/-- For a monoid acting on a set, an element is the value of a homotopy coherent transformation
from the point to the action, and then of exactly one, if and only if it is a fixed point: the
homotopy fixed points of a set are its fixed points. -/
theorem existsUnique_evalAt_eq_iff_mem_fixedPoints (M X : Type) [Monoid M] [MulAction M X]
    (x : X) :
    (∃! φ : (coherentNat ((Functor.const (SingleObj M)).obj (Δ[0] : SSet.{0}))
        (actionAsFunctor M X ⋙ discrete)) _⦋0⦌,
      (coherentNat.evalAt (F := (Functor.const (SingleObj M)).obj (Δ[0] : SSet.{0}))
        (G := actionAsFunctor M X ⋙ discrete) (SingleObj.star M)
          (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) φ = x) ↔
      x ∈ MulAction.fixedPoints M X := by
  constructor
  · rintro ⟨φ, rfl, -⟩ m
    exact evalAt_mem_sections (actionAsFunctor M X) φ (j := SingleObj.star M)
      (j' := SingleObj.star M) m
  · intro hx
    have hs : (fun _ : SingleObj M => x) ∈ (actionAsFunctor M X).sections := fun m => hx m
    obtain ⟨φ, hφ, huniq⟩ := existsUnique_evalAt_eq_of_mem_sections (actionAsFunctor M X) hs
    exact ⟨φ, hφ (SingleObj.star M), fun ψ hψ => huniq ψ fun _ => hψ⟩

/-! ### Extreme targets -/

/-- Every set of simplices of the transformations into the constant diagram at a point has
exactly one element. -/
theorem unique_to_point (F : D ⥤ SSet.{u}) (Δ : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((coherentNat F ((Functor.const D).obj (Δ[0] : SSet.{u}))).obj Δ)) := by
  let α : F ⟶ (Functor.const D).obj (Δ[0] : SSet.{u}) :=
    { app := fun d => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  refine ⟨⟨⟨⟨CoherentFamily.ofNatTrans α _, CoherentFamily.ofNatTrans_isCoherent α _⟩⟩,
    fun φ => Subtype.ext ?_⟩⟩
  funext n σ
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- If `F(d)` has a vertex and `G(d)` has none, there is no homotopy coherent transformation
from `F` to `G`. -/
theorem isEmpty_of_isEmpty {F G : D ⥤ SSet.{u}} (d : D) (x : F.obj d _⦋0⦌)
    [IsEmpty (G.obj d _⦋0⦌)] : IsEmpty ((coherentNat F G) _⦋0⦌) :=
  ⟨fun φ => IsEmpty.false ((coherentNat.evalAt d x).app (op ⦋0⦌) φ)⟩

/-! ### The homotopy coherent Yoneda lemma -/

/-- The identity of `c` is a universal element of the functor corepresented by `c`. -/
def coyonedaUniversalElement (c : D) : UniversalElement (coyoneda.obj (op c)) c where
  elt := 𝟙 c
  arrow p := p
  map_arrow p := Category.id_comp p
  arrow_map f := Category.id_comp f

/-- The homotopy coherent Yoneda lemma: evaluation at the identity of `c` is a weak homotopy
equivalence from the homotopy coherent natural transformations out of the diagram of discrete
simplicial sets corepresented by `c` to the value at `c`. -/
theorem isWeakEquivalence_evalAt_coyoneda (c : D) (G : D ⥤ SSet.{0}) :
    IsWeakEquivalence
      (coherentNat.evalAt (F := coyoneda.obj (op c) ⋙ discrete) (G := G) c (𝟙 c)) :=
  (coyonedaUniversalElement c).isWeakEquivalence_evalAt G

end CoherentNatSanity

end HigherCat
