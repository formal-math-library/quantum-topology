import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# 2-cells and transformations with coCartesian or Cartesian components

Let `p : E ⟶ S` be an inner fibration of quasicategories such that maps to `S` are determined by
their values at the vertices, for example `S = Δ[n]`.  A transformation with coCartesian
components has the universal property of a coCartesian edge among the 2-cells of the homotopy
2-category of quasicategories: a 2-cell with the same source factors through it, in one way.
Dually for Cartesian components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComplementaryLemmas.CartesianCells

open InfinityCat InfinityCat.TwoCells

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- Maps to `S` are determined by their values at the vertices. -/
def IsThin (S : SSet.{u}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ ⦃f g : K ⟶ S⦄, (∀ v : K _⦋0⦌, f.app _ v = g.app _ v) → f = g

/-- Three prisms on the sides of a family of tetrahedra, two of them with one first side with
coCartesian components, are sides of a family of tetrahedra over any given one of the base. -/
theorem exists_tetrahedron_of_coCartesian [Quasicategory S] (hq : InnerFibration q)
    (b : K ⊗ Δ[1] ⟶ X)
    (hb : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (σ₁ σ₂ σ₃ : K ⊗ Δ[2] ⟶ X) (h₃ : K ◁ stdSimplex.δ 2 ≫ σ₃ = b)
    (h₂₃ : K ◁ stdSimplex.δ 2 ≫ σ₂ = b)
    (h₁₃ : K ◁ stdSimplex.δ 2 ≫ σ₁ = K ◁ stdSimplex.δ 1 ≫ σ₃)
    (h₁₂ : K ◁ stdSimplex.δ 1 ≫ σ₁ = K ◁ stdSimplex.δ 1 ≫ σ₂) (τ : K ⊗ Δ[3] ⟶ S)
    (hτ₁ : K ◁ stdSimplex.δ 1 ≫ τ = σ₁ ≫ q) (hτ₂ : K ◁ stdSimplex.δ 2 ≫ τ = σ₂ ≫ q)
    (hτ₃ : K ◁ stdSimplex.δ 3 ≫ τ = σ₃ ≫ q) :
    ∃ ρ : K ⊗ Δ[3] ⟶ X, K ◁ stdSimplex.δ 1 ≫ ρ = σ₁ ∧ K ◁ stdSimplex.δ 2 ≫ ρ = σ₂ ∧
      K ◁ stdSimplex.δ 3 ≫ ρ = σ₃ ∧ ρ ≫ q = τ := by
  have key : ∀ {n : ℕ} (i : Fin (n + 2)) (f : K ⊗ Δ[n + 1] ⟶ X) (g : K ⊗ Δ[n] ⟶ X),
      ((ihom K).obj X).δ i (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
        SSet.yonedaEquiv (MonoidalClosed.curry g) ↔ K ◁ stdSimplex.δ i ≫ f = g := fun i f g => by
    rw [δ_yonedaEquiv_curry]
    exact ⟨fun h => MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective h),
      fun h => by rw [h]⟩
  obtain ⟨r, hr₁, hr₂, hr₃, hrq⟩ := (isCoCartesianEdge_ihom_map hq
      (SSet.yonedaEquiv (MonoidalClosed.curry b))
      fun k => by rw [ev_app_yonedaEquiv_curry]; exact hb k).exists_three_simplex
    (SSet.yonedaEquiv (MonoidalClosed.curry σ₁)) (SSet.yonedaEquiv (MonoidalClosed.curry σ₂))
    (SSet.yonedaEquiv (MonoidalClosed.curry σ₃)) ((key 2 σ₃ b).2 h₃)
    (((key 2 σ₂ b).2 h₂₃).trans ((key 2 σ₃ b).2 h₃).symm)
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₃])
    (by rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, h₁₂])
    (SSet.yonedaEquiv (MonoidalClosed.curry τ))
    (by rw [δ_yonedaEquiv_curry, hτ₁, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, hτ₂, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, hτ₃, ihom_map_yonedaEquiv_curry])
  obtain ⟨ρ, rfl⟩ : ∃ ρ, SSet.yonedaEquiv (MonoidalClosed.curry ρ) = r :=
    ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm r), by
      rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
  rw [ihom_map_yonedaEquiv_curry] at hrq
  exact ⟨ρ, (key 1 ρ σ₁).1 hr₁, (key 2 ρ σ₂).1 hr₂, (key 3 ρ σ₃).1 hr₃,
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hrq)⟩

/-- Three prisms on the sides of a family of tetrahedra, two of them with one last side with
Cartesian components, are sides of a family of tetrahedra over any given one of the base. -/
theorem exists_tetrahedron_of_cartesian [Quasicategory S] (hq : InnerFibration q)
    (b : K ⊗ Δ[1] ⟶ X)
    (hb : ∀ k : K _⦋0⦌,
      SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (σ₀ σ₁ σ₂ : K ⊗ Δ[2] ⟶ X) (h₀ : K ◁ stdSimplex.δ 0 ≫ σ₀ = b)
    (h₁₀ : K ◁ stdSimplex.δ 0 ≫ σ₁ = b)
    (h₂₀ : K ◁ stdSimplex.δ 0 ≫ σ₂ = K ◁ stdSimplex.δ 1 ≫ σ₀)
    (h₂₁ : K ◁ stdSimplex.δ 1 ≫ σ₂ = K ◁ stdSimplex.δ 1 ≫ σ₁) (τ : K ⊗ Δ[3] ⟶ S)
    (hτ₀ : K ◁ stdSimplex.δ 0 ≫ τ = σ₀ ≫ q) (hτ₁ : K ◁ stdSimplex.δ 1 ≫ τ = σ₁ ≫ q)
    (hτ₂ : K ◁ stdSimplex.δ 2 ≫ τ = σ₂ ≫ q) :
    ∃ ρ : K ⊗ Δ[3] ⟶ X, K ◁ stdSimplex.δ 0 ≫ ρ = σ₀ ∧ K ◁ stdSimplex.δ 1 ≫ ρ = σ₁ ∧
      K ◁ stdSimplex.δ 2 ≫ ρ = σ₂ ∧ ρ ≫ q = τ := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have := hq
  have face : ∀ {n : ℕ} {Y : SSet.{u}} (i : Fin (n + 2)) (f : K ⊗ Δ[n + 1] ⟶ Y),
      K.op ◁ stdSimplex.δ i ≫ opStdFamily K ⦋n + 1⦌ ≫ opFunctor.map f =
        opStdFamily K ⦋n⦌ ≫ opFunctor.map (K ◁ stdSimplex.δ i.rev ≫ f) := fun i f => by
    rw [reassoc_of% whiskerLeft_δ_opStdFamily, ← Functor.map_comp]
  obtain ⟨ρ', hρ₁, hρ₂, hρ₃, hρq⟩ := exists_tetrahedron_of_coCartesian
    (SSet.JoyalHorn.innerFibration_op (F := q))
    (opStdFamily K ⦋1⦌ ≫ opFunctor.map b)
    (fun k => by
      obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
      exact cast (congrArg (IsCoCartesianEdge _) (component_opStdFamily b k).symm)
        ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 (hb k)))
    (opStdFamily K ⦋2⦌ ≫ opFunctor.map σ₂) (opStdFamily K ⦋2⦌ ≫ opFunctor.map σ₁)
    (opStdFamily K ⦋2⦌ ≫ opFunctor.map σ₀)
    (by rw [face, show (2 : Fin 3).rev = 0 from rfl, h₀])
    (by rw [face, show (2 : Fin 3).rev = 0 from rfl, h₁₀])
    (by rw [face, face, show (2 : Fin 3).rev = 0 from rfl, show (1 : Fin 3).rev = 1 from rfl, h₂₀])
    (by rw [face, face, show (1 : Fin 3).rev = 1 from rfl, h₂₁])
    (opStdFamily K ⦋3⦌ ≫ opFunctor.map τ)
    (by rw [face, show (1 : Fin 4).rev = 2 from rfl, hτ₂, Functor.map_comp, Category.assoc])
    (by rw [face, show (2 : Fin 4).rev = 1 from rfl, hτ₁, Functor.map_comp, Category.assoc])
    (by rw [face, show (3 : Fin 4).rev = 0 from rfl, hτ₀, Functor.map_comp, Category.assoc])
  obtain ⟨ρ, rfl⟩ := exists_opStdFamily_comp_eq (A := K) (B := X) ρ'
  rw [face] at hρ₁ hρ₂ hρ₃
  refine ⟨ρ, opStdFamily_comp_injective hρ₃, opStdFamily_comp_injective hρ₂,
    opStdFamily_comp_injective hρ₁, opStdFamily_comp_injective ?_⟩
  rw [Functor.map_comp, ← Category.assoc, hρq]

/-- Prisms that agree on two of their sides agree at the vertices. -/
theorem app_vertex_eq {Y : SSet.{u}} {f g : K ⊗ Δ[2] ⟶ Y} {i j : Fin 3} (hij : i ≠ j)
    (hi : K ◁ stdSimplex.δ i ≫ f = K ◁ stdSimplex.δ i ≫ g)
    (hj : K ◁ stdSimplex.δ j ≫ f = K ◁ stdSimplex.δ j ≫ g) (v : (K ⊗ Δ[2] : SSet.{u}) _⦋0⦌) :
    f.app _ v = g.app _ v := by
  obtain ⟨d, t⟩ := v
  have key : ∀ (l : Fin 3), K ◁ stdSimplex.δ l ≫ f = K ◁ stdSimplex.δ l ≫ g →
      ∀ s : (Δ[1] : SSet.{u}) _⦋0⦌, (stdSimplex.δ l : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ s = t →
        f.app _ (d, t) = g.app _ (d, t) := by
    rintro l hl s rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌))
      ((d, s) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
  obtain ⟨l, hl, r, hr⟩ : ∃ l : Fin 3, (l = i ∨ l = j) ∧ ∃ r : Fin 2, l.succAbove r =
      stdSimplex.obj₀Equiv t := by
    exact (by decide : ∀ i j : Fin 3, i ≠ j → ∀ s : Fin 3, ∃ l : Fin 3, (l = i ∨ l = j) ∧
      ∃ r : Fin 2, l.succAbove r = s) i j hij _
  refine key l (by rcases hl with rfl | rfl <;> assumption) (stdSimplex.obj₀Equiv.symm r) ?_
  refine stdSimplex.obj₀Equiv.injective (Eq.trans ?_ hr)
  rfl

/-! ### Simplicial identities between standard simplices -/

/-- Composites of maps between standard simplices are determined by their vertices. -/
theorem stdSimplex_hom_ext {m n : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    (h : ∀ l : Fin (m + 1), SSet.yonedaEquiv f l = SSet.yonedaEquiv g l) : f = g :=
  SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ h)

/-- The degeneracy that repeats the last vertex of a triangle, at the last face. -/
theorem δ_three_σ_two :
    (stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ 2 : (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 3, Fin.predAbove 2 ((3 : Fin 4).succAbove r) = r)

/-- The degeneracy that repeats the last vertex of a triangle, at the face before the last. -/
theorem δ_two_σ_two :
    (stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ 2 : (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 3, Fin.predAbove 2 ((2 : Fin 4).succAbove r) = r)

/-- The degeneracy that repeats the last vertex of a triangle, at the face opposite to `1`. -/
theorem δ_one_σ_two :
    (stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ 2 : (Δ[2] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.σ 1 ≫ stdSimplex.δ 1 :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 3, Fin.predAbove 2 ((1 : Fin 4).succAbove r) =
      (1 : Fin 3).succAbove (Fin.predAbove 1 r))

/-- The degeneracy that repeats the end of an edge, at the last face. -/
theorem δ_two_σ_one :
    (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((2 : Fin 3).succAbove r) = r)

/-- The degeneracy that repeats the end of an edge, at the face opposite to `1`. -/
theorem δ_one_σ_one :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((1 : Fin 3).succAbove r) = r)

/-- The degeneracy that repeats the start of an edge, at the first face. -/
theorem δ_zero_σ_zero :
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((0 : Fin 3).succAbove r) = r)

/-- The degeneracy that repeats the start of an edge, at the face opposite to `1`. -/
theorem δ_one_σ_zero :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((1 : Fin 3).succAbove r) = r)

/-- The degeneracy that repeats the first vertex of a triangle, at the first face. -/
theorem δ_zero_σ_zero' :
    (stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ 0 : (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 3, Fin.predAbove 0 ((0 : Fin 4).succAbove r) = r)

/-- The degeneracy that repeats the first vertex of a triangle, at the face opposite to `1`. -/
theorem δ_one_σ_zero' :
    (stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ 0 : (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 3, Fin.predAbove 0 ((1 : Fin 4).succAbove r) = r)

/-- The degeneracy that repeats the first vertex of a triangle, at the face opposite to `2`. -/
theorem δ_two_σ_zero :
    (stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ 0 : (Δ[2] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.σ 0 ≫ stdSimplex.δ 1 :=
  stdSimplex_hom_ext
    (by decide : ∀ r : Fin 3, Fin.predAbove 0 ((2 : Fin 4).succAbove r) =
      (1 : Fin 3).succAbove (Fin.predAbove 0 r))

/-- A family of edges that repeats the end of a homotopy is constant at the end. -/
theorem whiskerLeft_δ_zero_σ_one {Y : SSet.{u}} (c : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ 1 ≫ c = fst K Δ[1] ≫ ι₁ ≫ c := by
  have h : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
    stdSimplex_hom_ext
      (by decide : ∀ r : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove r) = (1 : Fin 2))
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, ← Category.assoc]
  refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [whiskerLeft_snd, comp_const, Category.assoc, ι₁_snd, comp_const]

/-- A family of edges that repeats the start of a homotopy is constant at the start. -/
theorem whiskerLeft_δ_two_σ_zero {Y : SSet.{u}} (c : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 2 ≫ K ◁ stdSimplex.σ 0 ≫ c = fst K Δ[1] ≫ ι₀ ≫ c := by
  have h : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex_hom_ext
      (by decide : ∀ r : Fin 2, Fin.predAbove 0 ((2 : Fin 3).succAbove r) = (0 : Fin 2))
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, ← Category.assoc]
  refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [whiskerLeft_snd, comp_const, Category.assoc, ι₀_snd, comp_const]

/-- A family of tetrahedra has the same family of edges on two of its faces. -/
theorem whiskerLeft_δ_δ {Y : SSet.{u}} {n : ℕ} (ρ : K ⊗ Δ[n + 2] ⟶ Y) {i j : Fin (n + 2)}
    {i' j' : Fin (n + 3)} (h : ∀ l : Fin (n + 1), j'.succAbove (i.succAbove l) =
      i'.succAbove (j.succAbove l)) :
    K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.δ j' ≫ ρ =
      K ◁ stdSimplex.δ j ≫ K ◁ stdSimplex.δ i' ≫ ρ := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun t => K ◁ t ≫ ρ) (stdSimplex_hom_ext h)

/-- Two sides of a prism agree at an end that they share. -/
theorem end_whiskerLeft_δ {Y : SSet.{u}} (ρ : K ⊗ Δ[2] ⟶ Y) {i j : Fin 3} {s t : Fin 2}
    (h : i.succAbove s = j.succAbove t) :
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm s)) ≫ K ◁ stdSimplex.δ i ≫ ρ =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ K ◁ stdSimplex.δ j ≫ ρ := by
  have e : (stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ (stdSimplex.obj₀Equiv.symm s) =
      (stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ (stdSimplex.obj₀Equiv.symm t) :=
    stdSimplex.obj₀Equiv.injective h
  rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft, const_comp,
    const_comp, e]

/-! ### 2-cells -/

attribute [local instance] homCategoryQCat

variable {D E : SSet.QCat.{u}} {u v w : D ⟶ E} {p : E.obj ⟶ S}

/-- A 2-cell out of the source of a transformation with coCartesian components factors through
it in at most one way. -/
theorem eq_of_comp_eq_of_coCartesian [Quasicategory S] (hS : IsThin S) (hp : InnerFibration p)
    (b : D.obj ⊗ Δ[1] ⟶ E.obj) (b₀ : ι₀ ≫ b = u.hom) (b₁ : ι₁ ≫ b = v.hom)
    (hb : ∀ k : D.obj _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    {m m' : v ⟶ w} (h : twoCell b b₀ b₁ ≫ m = twoCell b b₀ b₁ ≫ m') : m = m' := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m
  obtain ⟨a', a₀', a₁', rfl⟩ := exists_twoCell_eq m'
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (twoCell b b₀ b₁ ≫ twoCell a a₀ a₁)
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (twoCell_comp_twoCell_iff b a c b₀ b₁ a₀ a₁ c₀ c₁).1 hc.symm
  obtain ⟨σ', hσ'₂, hσ'₀, hσ'₁⟩ :=
    (twoCell_comp_twoCell_iff b a' c b₀ b₁ a₀' a₁' c₀ c₁).1 (h.symm.trans hc.symm)
  have hσp : σ' ≫ p = σ ≫ p := hS fun v => congrArg (p.app _)
    (app_vertex_eq (i := 2) (j := 1) (by decide) (hσ'₂.trans hσ₂.symm) (hσ'₁.trans hσ₁.symm) v)
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := exists_tetrahedron_of_coCartesian hp b hb
    (D.obj ◁ stdSimplex.σ 1 ≫ c) σ' σ hσ₂ hσ'₂
    (by rw [hσ₁, ← MonoidalCategory.whiskerLeft_comp_assoc, δ_two_σ_one,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [hσ'₁, ← MonoidalCategory.whiskerLeft_comp_assoc, δ_one_σ_one,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (D.obj ◁ stdSimplex.σ 2 ≫ σ ≫ p)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, δ_one_σ_two,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hσ₁, Category.assoc])
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, δ_two_σ_two,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hσp])
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, δ_three_σ_two,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
  have key := (twoCell_comp_twoCell_iff a (fst D.obj Δ[1] ≫ w.hom) a' a₀ a₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) a₀' a₁').2 ⟨D.obj ◁ stdSimplex.δ 0 ≫ ρ, ?_, ?_, ?_⟩
  · rwa [twoCell_fst, Category.comp_id] at key
  · rw [whiskerLeft_δ_δ ρ (j := 0) (i' := 3) (by decide), hρ₃, hσ₀]
  · rw [whiskerLeft_δ_δ ρ (j := 0) (i' := 1) (by decide), hρ₁, whiskerLeft_δ_zero_σ_one, c₁]
  · rw [whiskerLeft_δ_δ ρ (j := 0) (i' := 2) (by decide), hρ₂, hσ'₀]

/-- A 2-cell to the end of a transformation with Cartesian components factors through it in at
most one way. -/
theorem eq_of_comp_eq_of_cartesian [Quasicategory S] (hS : IsThin S) (hp : InnerFibration p)
    (b : D.obj ⊗ Δ[1] ⟶ E.obj) (b₀ : ι₀ ≫ b = v.hom) (b₁ : ι₁ ≫ b = w.hom)
    (hb : ∀ k : D.obj _⦋0⦌,
      SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    {m m' : u ⟶ v} (h : m ≫ twoCell b b₀ b₁ = m' ≫ twoCell b b₀ b₁) : m = m' := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m
  obtain ⟨a', a₀', a₁', rfl⟩ := exists_twoCell_eq m'
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁)
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (twoCell_comp_twoCell_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  obtain ⟨σ', hσ'₂, hσ'₀, hσ'₁⟩ :=
    (twoCell_comp_twoCell_iff a' b c a₀' a₁' b₀ b₁ c₀ c₁).1 (h.symm.trans hc.symm)
  have hσp : σ' ≫ p = σ ≫ p := hS fun v => congrArg (p.app _)
    (app_vertex_eq (i := 0) (j := 1) (by decide) (hσ'₀.trans hσ₀.symm) (hσ'₁.trans hσ₁.symm) v)
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, -⟩ := exists_tetrahedron_of_cartesian hp b hb
    σ σ' (D.obj ◁ stdSimplex.σ 0 ≫ c) hσ₀ hσ'₀
    (by rw [hσ₁, ← MonoidalCategory.whiskerLeft_comp_assoc, δ_zero_σ_zero,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [hσ'₁, ← MonoidalCategory.whiskerLeft_comp_assoc, δ_one_σ_zero,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (D.obj ◁ stdSimplex.σ 0 ≫ σ ≫ p)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, δ_zero_σ_zero',
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, δ_one_σ_zero',
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hσp])
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, δ_two_σ_zero,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hσ₁, Category.assoc])
  have key := (twoCell_comp_twoCell_iff (fst D.obj Δ[1] ≫ u.hom) a a' (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) a₀ a₁ a₀' a₁').2 ⟨D.obj ◁ stdSimplex.δ 3 ≫ ρ, ?_, ?_, ?_⟩
  · rwa [twoCell_fst, Category.id_comp] at key
  · rw [whiskerLeft_δ_δ ρ (j := 2) (i' := 2) (by decide), hρ₂, whiskerLeft_δ_two_σ_zero, c₀]
  · rw [whiskerLeft_δ_δ ρ (j := 2) (i' := 0) (by decide), hρ₀, hσ₂]
  · rw [whiskerLeft_δ_δ ρ (j := 2) (i' := 1) (by decide), hρ₁, hσ'₂]

/-- Homotopies to a thin simplicial set with the same ends are equal. -/
theorem IsThin.eq_of_ends (hS : IsThin S) {f g : K ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ f = ι₀ ≫ g)
    (h₁ : ι₁ ≫ f = ι₁ ≫ g) : f = g := by
  refine hS fun v => ?_
  obtain ⟨d, t⟩ := v
  have key : ∀ l : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm l)) ≫ f =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm l)) ≫ g → stdSimplex.obj₀Equiv t = l →
        f.app _ (d, t) = g.app _ (d, t) := by
    rintro l hl rfl
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) d
    rw [Equiv.symm_apply_apply] at h
    have ht : (SSet.const t : K ⟶ Δ[1]).app (op ⦋0⦌) d = t := const_app_zero _ _
    have e : (lift (𝟙 K) (SSet.const t)).app (op ⦋0⦌) d = (d, t) := Prod.ext rfl ht
    exact (congrArg (f.app _) e.symm).trans (h.trans (congrArg (g.app _) e))
  have two : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  rcases two (stdSimplex.obj₀Equiv t) with ht | ht
  · exact key 0 h₀ ht
  · exact key 1 h₁ ht

/-- A map to `S` lies below another one if there is a homotopy from the first to the second. -/
def Below (f g : K ⟶ S) : Prop :=
  ∃ h : K ⊗ Δ[1] ⟶ S, ι₀ ≫ h = f ∧ ι₁ ≫ h = g

/-- Two composable homotopies of a thin quasicategory are two sides of a prism, whose third side
is any homotopy with the right ends. -/
theorem IsThin.exists_prism [Quasicategory S] [Quasicategory K] (hS : IsThin S)
    (a b c : K ⊗ Δ[1] ⟶ S) (hab : ι₁ ≫ a = ι₀ ≫ b) (hac : ι₀ ≫ a = ι₀ ≫ c)
    (hbc : ι₁ ≫ b = ι₁ ≫ c) :
    ∃ π : K ⊗ Δ[2] ⟶ S, K ◁ stdSimplex.δ 2 ≫ π = a ∧ K ◁ stdSimplex.δ 0 ≫ π = b ∧
      K ◁ stdSimplex.δ 1 ≫ π = c := by
  let K' : SSet.QCat.{u} := ⟨K, inferInstance⟩
  let S' : SSet.QCat.{u} := ⟨S, inferInstance⟩
  let f : K' ⟶ S' := ObjectProperty.homMk (ι₀ ≫ a)
  let g : K' ⟶ S' := ObjectProperty.homMk (ι₀ ≫ b)
  let h : K' ⟶ S' := ObjectProperty.homMk (ι₁ ≫ b)
  obtain ⟨d, d₀, d₁, hd⟩ := exists_twoCell_eq
    (twoCell (f := f) (g := g) a rfl hab ≫ twoCell (f := g) (g := h) b rfl rfl)
  obtain ⟨π, hπ₂, hπ₀, hπ₁⟩ :=
    (twoCell_comp_twoCell_iff (f := f) (g := g) (k := h) a b d rfl hab rfl rfl d₀ d₁).1 hd.symm
  exact ⟨π, hπ₂, hπ₀, hπ₁.trans (hS.eq_of_ends (d₀.trans hac) (d₁.trans hbc))⟩

/-- A 2-cell from the start of a transformation with coCartesian components factors through it,
if there is a homotopy between the images in the base. -/
theorem exists_comp_eq_of_coCartesian [Quasicategory S] (hS : IsThin S) (hp : InnerFibration p)
    (b : D.obj ⊗ Δ[1] ⟶ E.obj) (b₀ : ι₀ ≫ b = u.hom) (b₁ : ι₁ ≫ b = v.hom)
    (hb : ∀ k : D.obj _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (h : Below (v.hom ≫ p) (w.hom ≫ p)) (m : u ⟶ w) :
    ∃ m' : v ⟶ w, twoCell b b₀ b₁ ≫ m' = m := by
  have := D.property
  obtain ⟨c, c₀, c₁, rfl⟩ := exists_twoCell_eq m
  obtain ⟨h, h₀, h₁⟩ := h
  obtain ⟨π, hπ₂, -, hπ₁⟩ := hS.exists_prism (b ≫ p) h (c ≫ p)
    (by rw [reassoc_of% b₁, h₀]) (by rw [reassoc_of% b₀, reassoc_of% c₀])
    (by rw [reassoc_of% c₁, h₁])
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := exists_prism_of_coCartesian hp b c (b₀.trans c₀.symm) hb π hπ₂ hπ₁
  have a₀ : ι₀ ≫ D.obj ◁ stdSimplex.δ 0 ≫ σ = v.hom :=
    (end_whiskerLeft_δ σ (i := 0) (j := 2) (s := 0) (t := 1) (by decide)).trans
      ((congrArg (ι₁ ≫ ·) hσ₂).trans b₁)
  have a₁ : ι₁ ≫ D.obj ◁ stdSimplex.δ 0 ≫ σ = w.hom :=
    (end_whiskerLeft_δ σ (i := 0) (j := 1) (s := 1) (t := 1) (by decide)).trans
      ((congrArg (ι₁ ≫ ·) hσ₁).trans c₁)
  exact ⟨twoCell (D.obj ◁ stdSimplex.δ 0 ≫ σ) a₀ a₁,
    (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, hσ₂, rfl, hσ₁⟩⟩

/-- A 2-cell to the end of a transformation with Cartesian components factors through it, if
there is a homotopy between the images in the base. -/
theorem exists_comp_eq_of_cartesian [Quasicategory S] (hS : IsThin S) (hp : InnerFibration p)
    (b : D.obj ⊗ Δ[1] ⟶ E.obj) (b₀ : ι₀ ≫ b = v.hom) (b₁ : ι₁ ≫ b = w.hom)
    (hb : ∀ k : D.obj _⦋0⦌,
      SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (h : Below (u.hom ≫ p) (v.hom ≫ p)) (m : u ⟶ w) :
    ∃ m' : u ⟶ v, m' ≫ twoCell b b₀ b₁ = m := by
  have := D.property
  have := hp
  obtain ⟨c, c₀, c₁, rfl⟩ := exists_twoCell_eq m
  obtain ⟨h, h₀, h₁⟩ := h
  obtain ⟨π, -, hπ₀, hπ₁⟩ := hS.exists_prism h (b ≫ p) (c ≫ p)
    (by rw [reassoc_of% b₀, h₁]) (by rw [reassoc_of% c₀, h₀])
    (by rw [reassoc_of% b₁, reassoc_of% c₁])
  obtain ⟨σ, hσ₀, hσ₁, -⟩ := exists_prism_of_cartesian (SSet.JoyalHorn.innerFibration_op (F := p))
    b c (b₁.trans c₁.symm) (fun k => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (hb k))
    π hπ₀ hπ₁
  have a₀ : ι₀ ≫ D.obj ◁ stdSimplex.δ 2 ≫ σ = u.hom :=
    (end_whiskerLeft_δ σ (i := 2) (j := 1) (s := 0) (t := 0) (by decide)).trans
      ((congrArg (ι₀ ≫ ·) hσ₁).trans c₀)
  have a₁ : ι₁ ≫ D.obj ◁ stdSimplex.δ 2 ≫ σ = v.hom :=
    (end_whiskerLeft_δ σ (i := 2) (j := 0) (s := 1) (t := 0) (by decide)).trans
      ((congrArg (ι₀ ≫ ·) hσ₀).trans b₀)
  exact ⟨twoCell (D.obj ◁ stdSimplex.δ 2 ≫ σ) a₀ a₁,
    (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, rfl, hσ₀, hσ₁⟩⟩

/-- Two maps to `S` that agree lie below one another. -/
theorem Below.of_eq {f g : K ⟶ S} (h : f = g) : Below f g :=
  ⟨fst _ _ ≫ f, ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans h⟩

/-- Composing with a transformation with Cartesian components is bijective on 2-cells, if there is
a homotopy between the images in the base. -/
theorem bijective_comp_of_cartesian [Quasicategory S] (hS : IsThin S) (hp : InnerFibration p)
    (b : D.obj ⊗ Δ[1] ⟶ E.obj) (b₀ : ι₀ ≫ b = v.hom) (b₁ : ι₁ ≫ b = w.hom)
    (hb : ∀ k : D.obj _⦋0⦌,
      SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (h : Below (u.hom ≫ p) (v.hom ≫ p)) :
    Function.Bijective fun m : u ⟶ v => m ≫ twoCell b b₀ b₁ :=
  ⟨fun _ _ e => eq_of_comp_eq_of_cartesian hS hp b b₀ b₁ hb e,
    exists_comp_eq_of_cartesian hS hp b b₀ b₁ hb h⟩

/-- Composing with a transformation with coCartesian components is bijective on 2-cells, if there
is a homotopy between the images in the base. -/
theorem bijective_comp_of_coCartesian [Quasicategory S] (hS : IsThin S) (hp : InnerFibration p)
    (b : D.obj ⊗ Δ[1] ⟶ E.obj) (b₀ : ι₀ ≫ b = u.hom) (b₁ : ι₁ ≫ b = v.hom)
    (hb : ∀ k : D.obj _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (h : Below (v.hom ≫ p) (w.hom ≫ p)) :
    Function.Bijective fun m : v ⟶ w => twoCell b b₀ b₁ ≫ m :=
  ⟨fun _ _ e => eq_of_comp_eq_of_coCartesian hS hp b b₀ b₁ hb e,
    exists_comp_eq_of_coCartesian hS hp b b₀ b₁ hb h⟩

end ComplementaryLemmas.CartesianCells
