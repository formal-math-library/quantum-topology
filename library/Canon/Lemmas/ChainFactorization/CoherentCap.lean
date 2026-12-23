/-
Capping simplices of a coherent nerve by strict cocones.
-/
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# Capping simplices of a coherent nerve by strict cocones

Let `h : L ⟶ N C` be a map to the coherent nerve of a simplicial category and let morphisms to
an object `X` be given on the vertices of every simplex of `h`, strictly compatible with its
values.  For a map `τ : L ⟶ Δ[1]` it is enough to have them on the vertices over `1`: then
replacing these vertices by `X`, and composing the values into them with the morphisms, gives a
map to the coherent nerve that is constant at `X` over `1` and is `h` over `0`.

## Main definitions

* `ChainFactorization.StrictCocone σ X`: morphisms to `X` from the vertices of the simplices of
  `σ`, with which every value of `σ` composes to the morphism at its source.
* `ChainFactorization.TopCocone h τ X`: the same on the vertices over `1` alone.
* `ChainFactorization.TopCocone.nerveMap`: the capped map.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve

namespace ChainFactorization

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

variable {L L' : SSet.{max u v}}

/-- Morphisms to `X` from the vertices of the simplices of a map `σ` to a coherent nerve,
compatible with the simplicial operators, with which every value of `σ` composes to the morphism
at its source. -/
@[ext]
structure StrictCocone (σ : L ⟶ SimplicialNerve C) (X : C) where
  /-- The morphism at a vertex of a simplex. -/
  leg : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a : ULift.{v} (Fin (d.unop.len + 1))),
    (σ.app d x).obj ⟨a⟩ ⟶ X
  leg_map : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : L.obj d) a,
    (⟨_, leg d' (L.map θ x) a⟩ : Σ A : C, A ⟶ X) =
      ⟨_, leg d x (θ.unop.toOrderHom.uliftMap a)⟩
  comm : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
    (d' : SimplexCategoryᵒᵖ) (w : (Chains a b).obj d'),
    sComp (((σ.app d x).map ⟨a⟩ ⟨b⟩).app d' w) (constSimplex (leg d x b) d') =
      constSimplex (leg d x a) d'

/-- The cocone pulled back along a map into the source. -/
def StrictCocone.comap {σ : L ⟶ SimplicialNerve C} {X : C} (c : StrictCocone σ X) (f : L' ⟶ L) :
    StrictCocone (f ≫ σ) X where
  leg d x a := c.leg d (f.app d x) a
  leg_map {d d'} θ x a := by
    refine Eq.trans ?_ (c.leg_map θ (f.app d x) a)
    exact congrArg (fun y => (⟨_, c.leg d' y a⟩ : Σ A : C, A ⟶ X)) (NatTrans.naturality_apply f θ x)
  comm d x := c.comm d (f.app d x)

/-- Morphisms to `X` from the vertices over `1` of the simplices of a map `h` to a coherent
nerve, compatible with the simplicial operators, with which every value of `h` between two such
vertices composes to the morphism at its source. -/
structure TopCocone (h : L ⟶ SimplicialNerve C) (τ : L ⟶ Δ[1]) (X : C) where
  /-- The morphism at a vertex over `1` of a simplex. -/
  leg : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a : ULift.{v} (Fin (d.unop.len + 1))),
    thr.{v, max u v} τ x a = 1 → ((h.app d x).obj ⟨a⟩ ⟶ X)
  leg_map : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : L.obj d) a ha ha',
    (⟨_, leg d' (L.map θ x) a ha⟩ : Σ A : C, A ⟶ X) =
      ⟨_, leg d x (θ.unop.toOrderHom.uliftMap a) ha'⟩
  comm : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1))) ha hb
    (d' : SimplexCategoryᵒᵖ) (w : (Chains a b).obj d'),
    sComp (((h.app d x).map ⟨a⟩ ⟨b⟩).app d' w) (constSimplex (leg d x b hb) d') =
      constSimplex (leg d x a ha) d'

/-- A simplex of the mapping objects with its new ends: a value into a vertex marked `1` is
followed by the morphism to `X`, and between two marked vertices it is the identity of `X`. -/
noncomputable def capApp {X : C} : ∀ (ε ε' : Fin 2), ε ≤ ε' → ∀ {x y : C},
    (ε' = 1 → (y ⟶ X)) → ∀ {d : SimplexCategoryᵒᵖ}, (sHom x y).obj d →
      (sHom (ApexTransfer.apexObj X ε x) (ApexTransfer.apexObj X ε' y)).obj d
  | 0, 0, _, _, _, _, _, w => w
  | 0, 1, _, _, _, g, d, w => sComp w (constSimplex (g rfl) d)
  | 1, 0, h, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, d, _ => sId X d

theorem capApp_id {X : C} : ∀ (ε : Fin 2) {x : C} (g : ε = 1 → (x ⟶ X)) (d : SimplexCategoryᵒᵖ),
    capApp ε ε le_rfl g (sId x d) = sId (ApexTransfer.apexObj X ε x) d
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl

theorem capApp_map {X : C} : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε') {x y : C} (g : ε' = 1 → (y ⟶ X))
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : (sHom x y).obj d),
    capApp ε ε' hle g ((sHom x y).map θ w) =
      (sHom (ApexTransfer.apexObj X ε x) (ApexTransfer.apexObj X ε' y)).map θ
        (capApp ε ε' hle g w)
  | 0, 0, _, _, _, _, _, _, _, _ => rfl
  | 0, 1, _, _, _, g, _, d', θ, w => by
    change sComp _ (constSimplex (g rfl) d') = (sHom _ X).map θ (sComp w (constSimplex (g rfl) _))
    rw [sComp_map, map_constSimplex]
  | 1, 0, h, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, _, _, _, _, _, d', θ, _ => by
    change sId X d' = _
    rw [← constSimplex_id, ← map_constSimplex (𝟙 X) θ, constSimplex_id]
    rfl

theorem capApp_comp {X : C} : ∀ (ε₁ ε₂ ε₃ : Fin 2) (h₁₂ : ε₁ ≤ ε₂) (h₂₃ : ε₂ ≤ ε₃) {x y z : C}
    (g₂ : ε₂ = 1 → (y ⟶ X)) (g₃ : ε₃ = 1 → (z ⟶ X)) {d : SimplexCategoryᵒᵖ}
    (w₁ : (sHom x y).obj d) (w₂ : (sHom y z).obj d)
    (_ : ∀ (e₂ : ε₂ = 1) (e₃ : ε₃ = 1),
      sComp w₂ (constSimplex (g₃ e₃) d) = constSimplex (g₂ e₂) d),
    capApp ε₁ ε₃ (h₁₂.trans h₂₃) g₃ (sComp w₁ w₂) =
      sComp (capApp ε₁ ε₂ h₁₂ g₂ w₁) (capApp ε₂ ε₃ h₂₃ g₃ w₂)
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | 0, 0, 1, _, _, _, _, _, _, _, _, w₁, w₂, _ => sComp_assoc w₁ w₂ _
  | 0, 1, 1, _, _, _, _, _, g₂, g₃, d, w₁, w₂, h => by
    change sComp (sComp w₁ w₂) (constSimplex (g₃ rfl) d) =
      sComp (sComp w₁ (constSimplex (g₂ rfl) d)) (sId X d)
    rw [sComp_id, sComp_assoc, h rfl rfl]
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, _, _ => (sId_comp _).symm
  | 0, 1, 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 0, _, h, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (by decide)

namespace TopCocone

variable {X : C} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]} (c : TopCocone h τ X)

/-- The capped values on one simplex. -/
noncomputable def diagram {d : SimplexCategoryᵒᵖ} (x : L.obj d) :
    Diagram fun a => ApexTransfer.apexObj X (thr.{v, max u v} τ x a) ((h.app d x).obj ⟨a⟩) where
  app a b d' v := capApp _ _
    ((thr.{v, max u v} τ x).monotone
      (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
    (c.leg d x b) (((h.app d x).map ⟨a⟩ ⟨b⟩).app d' v)
  app_map a b d₁ d₂ θ v := by
    refine Eq.trans ?_ (capApp_map _ _ _ (c.leg d x b) θ _)
    exact congrArg (capApp _ _ _ _) (NatTrans.naturality_apply ((h.app d x).map ⟨a⟩ ⟨b⟩) θ v)
  app_id a d' := by
    refine Eq.trans ?_ (capApp_id (thr.{v, max u v} τ x a) (c.leg d x a) d')
    exact congrArg (capApp _ _ _ _) (map_app_id _ a d')
  app_comp a e b d' v w := by
    refine (congrArg (capApp _ _ _ _) (map_app_comp _ v w)).trans ?_
    exact capApp_comp _ _ _
      ((thr.{v, max u v} τ x).monotone
        (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)))
      ((thr.{v, max u v} τ x).monotone
        (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)))
      (c.leg d x e) (c.leg d x b) _ _ fun he hb => c.comm d x e b he hb d' w

/-- The capped simplex. -/
noncomputable def simplex {d : SimplexCategoryᵒᵖ} (x : L.obj d) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C :=
  (c.diagram x).toFunctor

theorem sigma_capApp_congr {X : C} {ε₁ ε₂ ε₁' ε₂' : Fin 2} (e₁ : ε₁' = ε₁) (e₂ : ε₂' = ε₂)
    (h₁₂ : ε₁ ≤ ε₂) (h₁₂' : ε₁' ≤ ε₂') {x y x' y' : C} (g : ε₂ = 1 → (y ⟶ X))
    (g' : ε₂' = 1 → (y' ⟶ X)) {d : SimplexCategoryᵒᵖ} (w : (sHom x y).obj d)
    (w' : (sHom x' y').obj d)
    (hw : (⟨x', y', w'⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, y, w⟩)
    (hg : ∀ e e', (⟨y', g' e'⟩ : Σ A : C, A ⟶ X) = ⟨y, g e⟩) :
    (⟨_, _, capApp ε₁' ε₂' h₁₂' g' w'⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨_, _, capApp ε₁ ε₂ h₁₂ g w⟩ := by
  subst e₁ e₂
  have hx : x' = x := congrArg Sigma.fst hw
  subst hx
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw
  obtain ⟨hy, hw⟩ := hw
  subst hy
  cases hw
  obtain rfl : g' = g := funext fun e => by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hg e e
  rfl

/-- The map to the coherent nerve with the vertices over `1` replaced by `X`. -/
noncomputable def nerveMap : L ⟶ SimplicialNerve C where
  app _ := ↾fun x => c.simplex x
  naturality d d' θ := by
    ext x
    refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d'' w => ?_
    exact sigma_capApp_congr
      (congrArg (fun f : _ →o Fin 2 => f a) (thr_map.{v, max u v, v} τ θ x))
      (congrArg (fun f : _ →o Fin 2 => f b) (thr_map.{v, max u v, v} τ θ x)) _ _ _ _ _ _
      (congrArg (fun F : EnrichedFunctor SSet.{v}
          (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) C =>
            (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d'' w⟩ : Σ A B : C, (sHom A B).obj d''))
        (NatTrans.naturality_apply h θ x))
      (fun e e' => c.leg_map.{v, u} θ x b e' e)

theorem nerveMap_app_of_one {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 1) :
    c.nerveMap.app d x =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf X) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine Eq.trans ?_ (vertexOf_sigma X _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm
  have key : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε'), ε = 1 → ε' = 1 → ∀ {x y : C}
      (g : ε' = 1 → (y ⟶ X)) (v : (sHom x y).obj d'),
      (⟨_, _, capApp ε ε' hle g v⟩ : Σ A B : C, (sHom A B).obj d') = ⟨X, X, sId X d'⟩ := by
    rintro _ _ _ rfl rfl x y g v
    rfl
  exact key _ _ _ (hx i) (hx j) _ _

theorem nerveMap_app_of_zero {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 0) : c.nerveMap.app d x = h.app d x := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  have key : ∀ (ε ε' : Fin 2) (hle : ε ≤ ε'), ε = 0 → ε' = 0 → ∀ {x y : C}
      (g : ε' = 1 → (y ⟶ X)) (v : (sHom x y).obj d'),
      (⟨_, _, capApp ε ε' hle g v⟩ : Σ A B : C, (sHom A B).obj d') = ⟨x, y, v⟩ := by
    rintro _ _ _ rfl rfl x y g v
    rfl
  exact key _ _ _ (hx i) (hx j) _ _

end TopCocone

/-- Every `0`-simplex of a coherent nerve is the vertex of its object. -/
theorem eq_vertexOf (S : (SimplicialNerve C) _⦋0⦌) :
    S = vertexOf ((show EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin 1))) C from S).obj ⟨⟨0⟩⟩) := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_
  refine Eq.trans ?_ (vertexOf_sigma _ i j w).symm
  have : Subsingleton (ULift.{v} (Fin 1)) := ⟨fun a b => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : w = Chains.id _ d := Chains.ext fun k => by
    rw [Chains.id_obj]
    ext z
    exact ⟨fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim (⟨0⟩ : ULift.{v} (Fin 1)) z ▸ (w.obj k).left⟩
  exact congrArg (fun z => (⟨_, _, z⟩ : Σ A B : C, (sHom A B).obj d)) (map_app_id _ _ d)

end ChainFactorization
