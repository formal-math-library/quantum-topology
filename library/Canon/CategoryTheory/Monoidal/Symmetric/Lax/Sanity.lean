import Canon.CategoryTheory.InfinityTwo.Basic.Sanity
import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.SSet.CodiscreteMaps
import Canon.Lemmas.SSet.IsofibrationExamples
import Canon.Models.CommFunctorSpace

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory

open CategoryTheory.FinPointed SSet CategoryTheory.SimplicialObject

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

/-- `ofPartial f` acts by `Option.bind`. -/
theorem ofPartial_apply {m n : ℕ} (f : Fin m → Option (Fin n)) (x : Option (Fin m)) :
    (ofPartial f).hom.toFun x = x.bind f := rfl

/-- The unit map `⟨0⟩ → ⟨1⟩`. -/
def unitMap : of 0 ⟶ of 1 := ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1))

/-- The identity of `⟨n⟩` is inert. -/
theorem inert_id (n : ℕ) : inert (𝟙 (of n)) := fun j => ⟨some j, rfl, fun _ h => h⟩

/-- The projections `ρⁱ : ⟨n⟩ → ⟨1⟩` are inert. -/
theorem inert_proj (n : ℕ) (i : Fin n) : inert (proj n i) := by
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨some i, by simp [proj, ofPartial_apply], fun x hx => ?_⟩
  cases x with
  | none => simp [proj, ofPartial_apply] at hx
  | some k =>
    by_cases hk : k = i
    · rw [hk]
    · simp [proj, ofPartial_apply, hk] at hx

/-- Non-instance: the unit map `⟨0⟩ → ⟨1⟩` is not inert (`1` has no preimage). -/
theorem not_inert_unitMap : ¬ inert unitMap := fun h => by
  obtain ⟨x, hx, -⟩ := h 0
  cases x with
  | none => simp [unitMap, ofPartial_apply] at hx
  | some k => exact k.elim0

/-- Degenerate case: the unit map `⟨0⟩ → ⟨1⟩` is idle. -/
theorem idle_unitMap : idle unitMap := by
  intro j x _ hx _
  cases x with
  | none => simp [unitMap, ofPartial_apply] at hx
  | some k => exact k.elim0

/-- Non-instance: the fold map `⟨2⟩ → ⟨1⟩` is not idle (`1` has two preimages). -/
theorem not_idle_fold : ¬ idle (fold 2) := fun h =>
  absurd (Option.some.inj (h 0 (some 0) (some 1) rfl rfl)) (by decide)

/-- Characterisation: inert maps are idle. -/
theorem idle_of_inert {a b : FinPointed} {f : a ⟶ b} (hf : inert f) : idle f :=
  fun j _ _ hi hi' => (hf j).unique hi hi'

/-- Characterisation: a map sending everything to the base point (e.g. out of `⟨0⟩`) is idle. -/
theorem idle_of_eq_none {a b : FinPointed} {f : a ⟶ b} (hf : ∀ i, f.hom.toFun i = none) :
    idle f :=
  fun _ i _ hi _ => by simp [hf i] at hi

variable {C₁ C₂ X : SSet.{u}}

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id _ }⟩⟩

/-- Every edge is Cartesian for an identity map. -/
theorem isCartesianEdge_id (e : X _⦋1⦌) : IsCartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id _ }⟩⟩

/-- Agreement: the structure map `C^{⊗,Fin∗} → Fin∗` is a symmetric monoidal functor to the unit
symmetric monoidal ∞-category (encoded by `𝟙 : N(Fin∗) → N(Fin∗)`). -/
theorem isSymmetricMonoidalFunctor_structureMap (q : C₁ ⟶ finPointedNerve) :
    IsSymmetricMonoidalFunctor q (𝟙 _) q :=
  ⟨Category.comp_id q, fun _ _ _ => isCocartesianEdge_id _⟩

/-- The vertex `⟨k⟩` of `N(Fin∗)`. -/
def vertex (k : ℕ) : finPointedNerve.{u} _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (of k) : ComposableArrows FinPointed 0)

/-- Value, the direction of the edges of `N(Fin∗)`: the edge of a map `f : ⟨m⟩ → ⟨n⟩` has first
face `d₁` the source `⟨m⟩` and zeroth face `d₀` the target `⟨n⟩`. For the unit map `⟨0⟩ → ⟨1⟩` the
two differ, so the nerve of the opposite category (vertices of each simplex in reverse order)
fails this. -/
theorem finPointedNerve_δ_mk₁ {m n : ℕ} (f : of m ⟶ of n) :
    finPointedNerve.{u}.δ 1 (ULift.up (ComposableArrows.mk₁ f) : finPointedNerve.{u} _⦋1⦌) =
        ULift.up (ComposableArrows.mk₀ (of m) : ComposableArrows FinPointed 0) ∧
      finPointedNerve.{u}.δ 0 (ULift.up (ComposableArrows.mk₁ f) : finPointedNerve.{u} _⦋1⦌) =
        ULift.up (ComposableArrows.mk₀ (of n) : ComposableArrows FinPointed 0) :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- Characterisation: `N(Fin∗)` is a quasi-category: it is the nerve of the category of finite
pointed sets, moved to the universe `u`, and the nerve of a category is strictly Segal. -/
theorem quasicategory_finPointedNerve : Quasicategory finPointedNerve.{u} :=
  inferInstanceAs (Quasicategory ((SSet.uliftFunctor.{u, 0}).obj (nerve FinPointed)))

/-- Value: the vertices of `N(Fin∗)` are the finite pointed sets `⟨k⟩`, one for each `k`. -/
theorem finPointedNerve_vertex_existsUnique (x : finPointedNerve.{u} _⦋0⦌) :
    ∃! k : ℕ, x = ULift.up (ComposableArrows.mk₀ (of k) : ComposableArrows FinPointed 0) := by
  obtain ⟨k, hk⟩ := ComposableArrows.mk₀_surjective x.down
  refine ⟨k, ULift.ext _ _ hk, fun j hj => ?_⟩
  have h := congrArg (fun y : finPointedNerve.{u} _⦋0⦌ => (y.down.obj 0 : ℕ)) hj
  rw [hk] at h
  exact h.symm

/-- Value: the edges of `N(Fin∗)` are the maps of finite pointed sets: every edge is the edge of
a map `⟨m⟩ → ⟨n⟩`. -/
theorem finPointedNerve_edge_exists (e : finPointedNerve.{u} _⦋1⦌) :
    ∃ (m n : ℕ) (f : of m ⟶ of n), e = ULift.up (ComposableArrows.mk₁ f) := by
  obtain ⟨m, n, f, hf⟩ := ComposableArrows.mk₁_surjective e.down
  exact ⟨m, n, f, ULift.ext _ _ hf⟩

/-- Value: two maps `⟨m⟩ → ⟨n⟩` with the same edge in `N(Fin∗)` are equal. -/
theorem finPointedNerve_mk₁_injective {m n : ℕ} (f g : of m ⟶ of n)
    (h : (ULift.up (ComposableArrows.mk₁ f) : finPointedNerve.{u} _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ g)) : f = g := by
  have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := congrArg ULift.down h
  exact eq_of_heq (congr_arg_heq (fun F : ComposableArrows FinPointed 1 => F.hom) h')

/-- Value, composition: the triangle of two composable maps `f : ⟨a⟩ → ⟨b⟩`, `g : ⟨b⟩ → ⟨c⟩` has
the faces `d₂ = f`, `d₀ = g` and `d₁ = g ∘ f`. -/
theorem finPointedNerve_δ_mk₂ {a b c : ℕ} (f : of a ⟶ of b) (g : of b ⟶ of c) :
    finPointedNerve.{u}.δ 2 (ULift.up (ComposableArrows.mk₂ f g) : finPointedNerve.{u} _⦋2⦌) =
        ULift.up (ComposableArrows.mk₁ f) ∧
      finPointedNerve.{u}.δ 0 (ULift.up (ComposableArrows.mk₂ f g) : finPointedNerve.{u} _⦋2⦌) =
        ULift.up (ComposableArrows.mk₁ g) ∧
      finPointedNerve.{u}.δ 1 (ULift.up (ComposableArrows.mk₂ f g) : finPointedNerve.{u} _⦋2⦌) =
        ULift.up (ComposableArrows.mk₁ (f ≫ g)) :=
  ⟨ULift.ext _ _ (nerve.δ₂_mk₂_eq f g), ULift.ext _ _ (nerve.δ₀_mk₂_eq f g),
    ULift.ext _ _ (nerve.δ₁_mk₂_eq f g)⟩

/-- Non-instance: the identity of `⟨1⟩` and the map `⟨1⟩ → ⟨1⟩` that sends everything to the base
point are two different edges of `N(Fin∗)` with the same two faces, so `N(Fin∗)` is not the
nerve of a preorder. -/
theorem finPointedNerve_mk₁_id_ne :
    (ULift.up (ComposableArrows.mk₁ (𝟙 (of 1))) : finPointedNerve.{u} _⦋1⦌) ≠
      ULift.up (ComposableArrows.mk₁ (ofPartial fun _ : Fin 1 => (none : Option (Fin 1)))) := by
  intro h
  have h1 := finPointedNerve_mk₁_injective _ _ h
  have h2 := congrArg (fun φ : of 1 ⟶ of 1 => φ.hom.toFun (some 0)) h1
  exact absurd h2 (by simp [ofPartial])

/-- Non-instance: the constant map at `⟨0⟩` preserves all coCartesian edges of `𝟙 : N(Fin∗)` but is
not a functor over `Fin∗`, hence not symmetric monoidal. -/
theorem not_isSymmetricMonoidalFunctor_const :
    ¬ IsSymmetricMonoidalFunctor (𝟙 finPointedNerve.{u}) (𝟙 _) (const (vertex 0)) := by
  rintro ⟨h, -⟩
  have := congrArg (fun g : finPointedNerve.{u} ⟶ finPointedNerve.{u} =>
    ((g.app (op ⦋0⦌) (vertex 1)).down.obj 0 : ℕ)) h
  change (0 : ℕ) = 1 at this
  omega

/-- Characterisation: a symmetric monoidal functor is right-lax. -/
theorem IsSymmetricMonoidalFunctor.isRightLax {q₁ : C₁ ⟶ finPointedNerve}
    {q₂ : C₂ ⟶ finPointedNerve} {F : C₁ ⟶ C₂} (h : IsSymmetricMonoidalFunctor q₁ q₂ F) :
    IsRightLaxSymmetricMonoidalFunctor q₁ q₂ F :=
  ⟨h.1, fun e _ he => h.2 e trivial he⟩

/-- Characterisation (units are strict): a right-lax symmetric monoidal functor preserves
coCartesian edges over maps collapsing everything to the base point, e.g. `⟨0⟩ → ⟨1⟩`. -/
theorem IsRightLaxSymmetricMonoidalFunctor.preserves_of_eq_none {q₁ : C₁ ⟶ finPointedNerve}
    {q₂ : C₂ ⟶ finPointedNerve} {F : C₁ ⟶ C₂} (h : IsRightLaxSymmetricMonoidalFunctor q₁ q₂ F)
    (e : C₁ _⦋1⦌) (he : ∀ i, (q₁.app _ e).down.hom.hom.toFun i = none)
    (hc : IsCocartesianEdge q₁ e) : IsCocartesianEdge q₂ (F.app _ e) :=
  h.2 e (idle_of_eq_none he) hc

/-- Agreement: the structure map `C^{⊗,Fin∗ᵒᵖ} → Fin∗ᵒᵖ` is non-unital left-lax to the unit. -/
theorem isNonUnitalLeftLax_structureMap (q : C₁ ⟶ finPointedOpNerve) :
    IsNonUnitalLeftLaxSymmetricMonoidalFunctor q (𝟙 _) q :=
  ⟨Category.comp_id q, fun _ _ _ => isCartesianEdge_id _⟩

/-- Degenerate case `⟨0⟩`: the Segal condition at `n = 0` makes `S^{⟨0⟩} ≃ ∗`, so `S^{⟨0⟩}` has an
object. -/
theorem nonempty_unit (S : SymmetricMonoidalInfinityTwoCategory.{u}) :
    Nonempty (((S.toGammaObject.obj (of 0)) _⦋0⦌) _⦋0⦌) := by
  let f := (S.toGammaObject.segalMap 0).app (op ⦋0⦌)
  have : (hoEHomMap Δ[0] f).IsEquivalence := S.segal 0 (op ⦋0⦌) Δ[0]
  let g : (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶
      ∏ᶜ fun _ : Fin 0 => S.toGammaObject.obj (of 1) := Pi.lift fun i => i.elim0
  let Y : SSet.{u} := (∏ᶜ fun _ : Fin 0 => S.toGammaObject.obj (of 1)).obj (op ⦋0⦌)
  let y : Y _⦋0⦌ := (g.app (op ⦋0⦌)).app (op ⦋0⦌) (stdSimplex.const 0 0 (op ⦋0⦌))
  let o : hoFunctor.obj (sHom Δ[0] Y) :=
    (hoFunctor.obj.equiv (sHom Δ[0] Y)).symm ((SSet.toEHomStdSimplexZero Y).app (op ⦋0⦌) y)
  let v := hoFunctor.obj.equiv _ ((hoEHomMap Δ[0] f).objPreimage o)
  exact ⟨(v : Δ[0].HomObj _ (coyoneda.obj (op (op ⦋0⦌)))).app (op ⦋0⦌) (𝟙 _)
    (stdSimplex.const 0 0 (op ⦋0⦌))⟩

/-- Consequence: every symmetric monoidal (∞,2)-category `S^{⟨1⟩}` has an object (the unit). -/
theorem nonempty_obj_one (S : SymmetricMonoidalInfinityTwoCategory.{u}) :
    Nonempty (((S.toGammaObject.obj (of 1)) _⦋0⦌) _⦋0⦌) := by
  obtain ⟨x⟩ := nonempty_unit S
  exact ⟨((S.toGammaObject.map unitMap).app (op ⦋0⦌)).app (op ⦋0⦌) x⟩

variable {E₁ E₂ : SimplicialObject SSet.{u}}

/-- Agreement: the structure map `S^{⊗,Fin∗} → Fin∗` of a Joyal–Reedy fibrant presentation is
non-unital right-lax to the unit (`toInfinityTwo N(Fin∗)` assumed Reedy fibrant). -/
theorem isNonUnitalRightLaxTwo_structureMap (p : E₁ ⟶ toInfinityTwo finPointedNerve)
    (hE : E₁.IsJoyalReedyFibrant) (hB : (toInfinityTwo finPointedNerve.{u}).IsJoyalReedyFibrant) :
    IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor p (𝟙 _) p :=
  ⟨Category.comp_id p, fun _ _ _ => by rw [Functor.map_id]; exact isCocartesianEdge_id _⟩

/-- `J[0]` has one simplex in each degree. -/
instance (n : SimplexCategoryᵒᵖ) : Unique ((codiscreteSimplex.{u}.obj ⦋0⦌).obj n) :=
  letI : Unique (ULift.{u} (Fin 1)) :=
    ⟨⟨⟨0⟩⟩, fun ⟨_⟩ => congrArg ULift.up (Subsingleton.elim _ _)⟩
  @Equiv.unique _ (Fin (n.unop.len + 1) → ULift.{u} (Fin 1)) Pi.unique Codiscrete.equivFun

/-- The map `A ⟶ J[0]`. -/
def toCodiscreteZero (A : SSet.{u}) : A ⟶ codiscreteSimplex.obj ⦋0⦌ where
  app _ := TypeCat.ofHom fun _ => default
  naturality _ _ _ := by ext; exact Subsingleton.elim _ _

/-- Maps into `J[0]` are equal. -/
theorem codiscreteZero_hom_ext {A : SSet.{u}} (f g : A ⟶ codiscreteSimplex.obj ⦋0⦌) : f = g := by
  ext; exact Subsingleton.elim _ _

/-- `A × J[0] ≅ A` via the first projection. -/
theorem fst_lift_toCodiscreteZero (A : SSet.{u}) :
    fst A (codiscreteSimplex.obj ⦋0⦌) ≫ lift (𝟙 A) (toCodiscreteZero A) = 𝟙 _ := by
  ext1
  · simp
  · exact codiscreteZero_hom_ext _ _

/-- `k`-simplices of the first row of `toInfinityTwo C` are `k`-simplices of `C`. -/
noncomputable def firstRowEquiv (C : SSet.{u}) (k : SimplexCategory) :
    (SSet.stdSimplex.obj k ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ C) ≃ C.obj (op k) where
  toFun α := SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫ α)
  invFun c := fst _ _ ≫ SSet.yonedaEquiv.symm c
  left_inv α := by
    simp only [Equiv.symm_apply_apply, ← Category.assoc, fst_lift_toCodiscreteZero,
      Category.id_comp]
  right_inv c := by simp

/-- The first row of `toInfinityTwo C` is `C`, by restriction to `Δ[n] × {0}`. -/
noncomputable def firstRowToInfinityTwoIso (C : SSet.{u}) :
    firstRowFunctor.obj (toInfinityTwo C) ≅ C :=
  NatIso.ofComponents (fun n => (firstRowEquiv C n.unop).toIso)
    (fun {n m} g => by
      ext α
      change SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫
        (SSet.stdSimplex.map g.unop ⊗ₘ codiscreteSimplex.map (𝟙 ⦋0⦌)) ≫ α) =
          C.map g (SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫ α))
      rw [← Quiver.Hom.op_unop g, SSet.yonedaEquiv_naturality]
      congr 1)

theorem firstRowToInfinityTwoIso_hom_naturality {C D : SSet.{u}} (f : C ⟶ D) :
    firstRowFunctor.map (toInfinityTwoFunctor.map f) ≫ (firstRowToInfinityTwoIso D).hom =
      (firstRowToInfinityTwoIso C).hom ≫ f := by
  ext n α
  rfl

/-- CoCartesian edges are invariant under isomorphism of arrows. -/
theorem isCocartesianEdge_of_iso {C C' Y Y' : SSet.{u}} (i : C ≅ C') (j : Y ≅ Y') {q : C ⟶ Y}
    {q' : C' ⟶ Y'} (w : q ≫ j.hom = i.hom ≫ q') {e : C _⦋1⦌} (h : IsCocartesianEdge q e) :
    IsCocartesianEdge q' (i.hom.app _ e) := by
  intro n σ τ hσ sq
  have w' : i.inv ≫ q = q' ≫ j.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ i.inv) (τ ≫ j.inv)
    (by simp [hσ]) ⟨by rw [Category.assoc, w', ← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨CommSq.LiftStruct.mk (l.l ≫ i.hom)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by rw [Category.assoc, ← w, ← Category.assoc, l.fac_right, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])⟩⟩

/-- Non-instance: the unit map `⟨0⟩ → ⟨1⟩` is not inert (`1` has no preimage). This rules out
a reading of `inert` that does not require every element to have a preimage.
Catalogue: rt-def-inert-morphism-fin. -/
theorem not_inert_ofPartial_elim0 : ¬ inert (ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1))) :=
  not_inert_unitMap

/-- Degenerate case, fixture written out: the unit map `⟨0⟩ → ⟨1⟩` is idle. Catches `idle` read
as ⸢exactly one preimage⸣.
Catalogue: rt-def-inert-morphism-fin. -/
theorem idle_ofPartial_elim0 : idle (ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1))) :=
  idle_unitMap

/-- Non-instance, fixture written out: the constant map at `⟨0⟩` is not a functor over `Fin∗`.
Catches a symmetric monoidal functor not required to lie over `Fin∗`.
Catalogue: rt-def-symmetric-monoidal-functor. -/
theorem not_isSymmetricMonoidalFunctor_const_zero :
    ¬ IsSymmetricMonoidalFunctor (𝟙 finPointedNerve.{u}) (𝟙 _)
      (const (ULift.up (ComposableArrows.mk₀ (of 0) : ComposableArrows FinPointed 0) :
        finPointedNerve.{u} _⦋0⦌)) :=
  not_isSymmetricMonoidalFunctor_const

/-- Non-instance: the 1-morphism of `Fin∗` (as an (∞,2)-category) over the unit map `⟨0⟩ → ⟨1⟩`
is not an inert 1-morphism. Catches `finPointedEdges` forgetting which 1-morphism it tests.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem not_finPointedEdges_inert_unit :
    ¬ finPointedEdges inert (fst _ _ ≫ SSet.yonedaEquiv.symm
      (ULift.up (ComposableArrows.mk₁ (ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1)))) :
        finPointedNerve.{u} _⦋1⦌) :
      stdSimplex.obj ⦋1⦌ ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ finPointedNerve.{u}) := by
  rintro ⟨e, he, hα⟩
  have h := (firstRowEquiv finPointedNerve.{u} ⦋1⦌).symm.injective hα
  subst h
  exact not_inert_ofPartial_elim0 he

/-- Characterisation: into an identity every edge is Cartesian, so `Δ[1] ⟶ Δ[0]` preserves
Cartesian edges into `𝟙 Δ[0]`, although the edge `0 → 1` of `Δ[1]` is not Cartesian over the point.
Catches preservation read as reflection.
Catalogue: rt-def-left-lax-symmetric-monoidal-functor. -/
theorem preservesCartesianEdgesOver_terminal :
    PreservesCartesianEdgesOver (fun _ => True)
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  fun _ _ _ => isCartesianEdge_id _

/-- The levelwise-discrete bisimplicial set on `X`: `E_n` is constant at `X_n`. -/
def levelwiseDiscrete (X : SSet.{u}) : SimplicialObject SSet.{u} :=
  ((SimplicialObject.whiskering (Type u) SSet.{u}).obj
    (Functor.const SimplexCategoryᵒᵖ)).obj X

/-- Every simplicial operator of a matching object of `levelwiseDiscrete X` is
injective, the matching object being a limit of constant simplicial sets. -/
theorem matchingObject_map_injective (X : SSet.{u}) (n : ℕ) {k k' : SimplexCategoryᵒᵖ}
    (g : k ⟶ k') :
    Function.Injective ((matchingObject n (levelwiseDiscrete X)).map g) := by
  intro s t h
  let F := CategoryOfElements.π (∂Δ[n] : SSet.{0}) ⋙ levelwiseDiscrete X
  change (limit F).obj k at s t
  have key : ∀ (j : (∂Δ[n] : SSet.{0}).Elements) (s : (limit F).obj k),
      (limit.π F j).app k s = (limit.π F j).app k' ((limit F).map g s) := by
    intro j s
    rw [NatTrans.naturality_apply]
    rfl
  apply (limitObjIsoLimitCompEvaluation F k).toEquiv.injective
  apply Types.limit_ext
  intro j
  change ((limitObjIsoLimitCompEvaluation F k).hom ≫ limit.π _ j) s =
    ((limitObjIsoLimitCompEvaluation F k).hom ≫ limit.π _ j) t
  rw [limitObjIsoLimitCompEvaluation_hom_π]
  rw [key j s, key j t]
  exact congrArg _ h

/-- Maps `Δ[N] ⟶ M_n (levelwiseDiscrete X)` agreeing on vertices are equal. -/
theorem matchingObject_hom_ext (X : SSet.{u}) (n N : ℕ)
    (f f' : Δ[N] ⟶ matchingObject n (levelwiseDiscrete X))
    (h : ∀ v : Δ[N] _⦋0⦌, f.app _ v = f'.app _ v) : f = f' := by
  ext k y
  apply matchingObject_map_injective X n (SimplexCategory.const ⦋0⦌ k.unop 0).op
  have e1 := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ k.unop 0).op) y
  have e2 := ConcreteCategory.congr_hom (f'.naturality (SimplexCategory.const ⦋0⦌ k.unop 0).op) y
  simp only [ConcreteCategory.comp_apply] at e1 e2
  exact e1.symm.trans ((h _).trans e2)

/-- Every vertex of `Δ[m + 2]` lies in every horn `Λ[m + 2, k]`. -/
theorem vertex_mem_horn (m : ℕ) (k : Fin (m + 3)) (v : Δ[m + 2] _⦋0⦌) :
    v ∈ (horn.{u} (m + 2) k).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ j : Fin (m + 3), j ∈ Set.range v → j = v 0 := by
    rintro j ⟨i, rfl⟩
    exact congrArg v (Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega))
  by_cases h0 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ k ∧ (⟨0, by omega⟩ : Fin (m + 3)) ≠ v 0
  · exact ⟨_, h0.1, fun hm => h0.2 (hr _ hm)⟩
  by_cases h1 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ k ∧ (⟨1, by omega⟩ : Fin (m + 3)) ≠ v 0
  · exact ⟨_, h1.1, fun hm => h1.2 (hr _ hm)⟩
  refine ⟨⟨2, by omega⟩, ?_, fun hm => ?_⟩
  · intro h2
    simp only [ne_eq, not_and_or, not_not, Fin.ext_iff] at h0 h1 h2
    omega
  · have h2 := congrArg Fin.val (hr _ hm)
    simp only [ne_eq, not_and_or, not_not, Fin.ext_iff] at h0 h1 h2
    omega

/-- The map `levelwiseDiscrete C ⟶ toInfinityTwo C`, `x ↦ (Δ[n] ⊗ J[m] → Δ[n] → C)`. -/
noncomputable def levelwiseDiscreteToInfinityTwo (C : SSet.{u}) :
    levelwiseDiscrete C ⟶ toInfinityTwo C where
  app n :=
    { app := fun m => TypeCat.ofHom fun x =>
        (fst _ _ ≫ SSet.yonedaEquiv.symm x :
          SSet.stdSimplex.obj n.unop ⊗ codiscreteSimplex.obj m.unop ⟶ C)
      naturality := fun m m' g => by
        ext x
        change _ = (SSet.stdSimplex.map (𝟙 n.unop) ⊗ₘ codiscreteSimplex.map g.unop) ≫
          fst _ _ ≫ SSet.yonedaEquiv.symm x
        rw [tensorHom_fst_assoc]
        have h := SSet.yonedaEquiv_symm_naturality_left (X := C) (𝟙 n.unop) x
        rw [op_id, Functor.map_id] at h
        exact congrArg (fun k => fst _ _ ≫ k) h.symm }
  naturality n n' f := by
    ext m x
    change fst _ _ ≫ SSet.yonedaEquiv.symm (C.map f x) =
      (SSet.stdSimplex.map f.unop ⊗ₘ codiscreteSimplex.map (𝟙 m.unop)) ≫
        fst _ _ ≫ SSet.yonedaEquiv.symm x
    rw [tensorHom_fst_assoc]
    have h := SSet.yonedaEquiv_symm_naturality_left (X := C) f.unop x
    exact congrArg (fun k => fst _ _ ≫ k) h.symm

/-- For the inclusion of a subcomplex `S`, a left horn over `τ` lifts as soon as `τ` lies
in `S`. -/
theorem isCocartesianEdge_subcomplex_ι (S : X.Subcomplex) (e : S _⦋1⦌)
    (hS : ∀ (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ S) (t : X _⦋n + 2⦌),
      σ ≫ S.ι = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm t →
      X.map (stdSimplex.objEquiv.{u} (stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _))).op t = e.1 →
      t ∈ S.obj _) : IsCocartesianEdge S.ι e := by
  intro n σ τ he sq
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  have h01 := congrArg (fun g : (Λ[n + 2, 0] : SSet.{u}) ⟶ X => g.app _
    (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega)))) sq.w
  have hr : Subcomplex.range (SSet.yonedaEquiv.symm t) ≤ S := by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact hS n σ t sq.w (by rw [← he]; exact h01.symm)
  exact ⟨⟨{ l := Subcomplex.lift _ hr
            fac_left := by rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, sq.w]
            fac_right := Subcomplex.lift_ι _ _ }⟩⟩

/-- An edge of `Δ[n + 2]` missing a vertex `j ≠ 0` lies in `Λ[n + 2, 0]`, so a horn in a
subcomplex `S` over `τ` puts that edge of `τ` in `S`. -/
theorem subcomplex_edge_mem (S : X.Subcomplex) (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ S)
    (t : X _⦋n + 2⦌) (hw : σ ≫ S.ι = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm t)
    (a b j : Fin (n + 3)) (hab : a ≤ b) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b) :
    X.map (stdSimplex.objEquiv.{u} (stdSimplex.edge (n + 2) a b hab)).op t ∈ S.obj _ := by
  have hmem : stdSimplex.edge (n + 2) a b hab ∈ Λ[n + 2, 0].obj _ := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj0, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    · exact hja hk.symm
    · exact hjb hk.symm
  have := congrArg (fun g : (Λ[n + 2, 0] : SSet.{u}) ⟶ X => g.app _ ⟨_, hmem⟩) hw
  convert (σ.app _ ⟨_, hmem⟩).2 using 1
  exact this.symm

/-- For the inclusion of a subcomplex `S`, a right horn over `τ` lifts as soon as `τ` lies
in `S`. -/
theorem isCartesianEdge_subcomplex_ι (S : X.Subcomplex) (e : S _⦋1⦌)
    (hS : ∀ (n : ℕ) (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ S) (t : X _⦋n + 2⦌),
      σ ≫ S.ι = Λ[n + 2, Fin.last (n + 2)].ι ≫ SSet.yonedaEquiv.symm t →
      X.map (stdSimplex.objEquiv.{u} (stdSimplex.edge (n + 2) (Fin.last (n + 1)).castSucc
        (Fin.last (n + 2)) (Fin.le_last _))).op t = e.1 →
      t ∈ S.obj _) : IsCartesianEdge S.ι e := by
  intro n σ τ he sq
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  have h01 := congrArg (fun g : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X => g.app _
    (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
      (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega)))) sq.w
  have hr : Subcomplex.range (SSet.yonedaEquiv.symm t) ≤ S := by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff]
    exact hS n σ t sq.w (by rw [← he]; exact h01.symm)
  exact ⟨⟨{ l := Subcomplex.lift _ hr
            fac_left := by rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, sq.w]
            fac_right := Subcomplex.lift_ι _ _ }⟩⟩

/-- An edge of `Δ[n + 2]` missing a vertex `j ≠ n + 2` lies in `Λ[n + 2, n + 2]`, so a
right horn in a subcomplex `S` over `τ` puts that edge of `τ` in `S`. -/
theorem subcomplex_edge_mem_last (S : X.Subcomplex) (n : ℕ)
    (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ S) (t : X _⦋n + 2⦌)
    (hw : σ ≫ S.ι = Λ[n + 2, Fin.last (n + 2)].ι ≫ SSet.yonedaEquiv.symm t)
    (a b j : Fin (n + 3)) (hab : a ≤ b) (hj : j ≠ Fin.last (n + 2)) (hja : j ≠ a)
    (hjb : j ≠ b) :
    X.map (stdSimplex.objEquiv.{u} (stdSimplex.edge (n + 2) a b hab)).op t ∈ S.obj _ := by
  have hmem : stdSimplex.edge (n + 2) a b hab ∈ Λ[n + 2, Fin.last (n + 2)].obj _ := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    · exact hja hk.symm
    · exact hjb hk.symm
  have := congrArg (fun g : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X => g.app _ ⟨_, hmem⟩) hw
  convert (σ.app _ ⟨_, hmem⟩).2 using 1
  exact this.symm

/-- Characterisation, test objects written out: let `T₁ ⊆ N(Fin∗ᵒᵖ)` be the full subcomplex on
`⟨0⟩, ⟨1⟩` and `T₂` the subcomplex of simplices with no edge `⟨1⟩ → ⟨n⟩` of `Fin∗ᵒᵖ`, `n ≥ 2`.
The inclusion `T₁ ⊆ T₂` is non-unital left-lax: every edge of `T₁` is Cartesian in `T₂`, since a
right horn meets `⟨1⟩ → ⟨n⟩` only through an edge of the horn. The edge of `T₁` over the inert
map `⟨1⟩ → ⟨0⟩` is not coCartesian in `T₂` (the left horn `(⟨0⟩ → ⟨1⟩, ⟨0⟩ → ⟨2⟩)` has no
filler), so this fails when non-unital left-lax asks for coCartesian arrows.
Catalogue: rt-def-left-lax-symmetric-monoidal-functor. -/
theorem isNonUnitalLeftLax_opSubcomplex_inclusion :
    IsNonUnitalLeftLaxSymmetricMonoidalFunctor
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @LE.le ℕ _ ((finPointedOpNerve.{u}.map f.op x).down.obj 1).unop 1}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedOpNerve.{u}.Subcomplex).ι
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @Eq ℕ ((finPointedOpNerve.{u}.map f.op x).down.obj 0).unop 1 →
              @LE.le ℕ _ ((finPointedOpNerve.{u}.map f.op x).down.obj 1).unop 1}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedOpNerve.{u}.Subcomplex).ι
      (Subcomplex.homOfLE fun _ _ hx f _ => hx f) := by
  refine ⟨Subcomplex.homOfLE_ι _, fun e _ _ => isCartesianEdge_subcomplex_ι _ _ ?_⟩
  intro n σ t hw he01 f
  have hL : (Fin.last (n + 1)).castSucc ≠ Fin.last (n + 2) := (Fin.castSucc_lt_last _).ne
  have ht0 : @Eq ℕ (t.down.obj (Fin.last (n + 1)).castSucc).unop (e.1.down.obj 0).unop :=
    congrArg (fun x : finPointedOpNerve.{u} _⦋1⦌ => ((x.down.obj 0).unop : ℕ)) he01
  have ht1 : @Eq ℕ (t.down.obj (Fin.last (n + 2))).unop (e.1.down.obj 1).unop :=
    congrArg (fun x : finPointedOpNerve.{u} _⦋1⦌ => ((x.down.obj 1).unop : ℕ)) he01
  have ha : @LE.le ℕ _ (e.1.down.obj 0).unop 1 := e.2 (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  have hb : @LE.le ℕ _ (e.1.down.obj 1).unop 1 := e.2 (𝟙 _)
  have hpq : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
  change @Eq ℕ (t.down.obj (f.toOrderHom 0)).unop 1 →
    @LE.le ℕ _ (t.down.obj (f.toOrderHom 1)).unop 1
  intro hp1
  by_cases hq : f.toOrderHom 1 = (Fin.last (n + 1)).castSucc
  · rw [hq, ht0]; exact ha
  by_cases hq' : f.toOrderHom 1 = Fin.last (n + 2)
  · rw [hq', ht1]; exact hb
  have hp : f.toOrderHom 0 ≠ (Fin.last (n + 1)).castSucc := fun hp => by
    rw [hp] at hpq
    have h2 : (f.toOrderHom 1).val ≤ n + 2 := Nat.lt_succ_iff.1 (f.toOrderHom 1).isLt
    have h3 : (f.toOrderHom 1).val ≠ n + 1 := fun h => hq (Fin.ext (by simpa using h))
    have h4 : (f.toOrderHom 1).val ≠ n + 2 := fun h => hq' (Fin.ext (by simpa using h))
    have h5 : n + 1 ≤ (f.toOrderHom 1).val := hpq
    omega
  exact subcomplex_edge_mem_last _ n σ t hw _ _ _ hpq hL (Ne.symm hp) (Ne.symm hq) (𝟙 _) hp1

end CategoryTheory.SymmetricMonoidalLax.Sanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  SimplicialCategory Opposite FinPointed

namespace RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax

/-- The discrete simplicial set on `S`: every simplex set is `S`, every operator the identity. -/
abbrev discreteSSet (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- Isomorphisms of simplicial sets are categorical equivalences. -/
theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsCategoricalEquivalence f := fun A => by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨eHomWhiskerLeft SSet A (inv f),
      by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso (asIso (SSet.hoFunctor.map (eHomWhiskerLeft SSet A f))))
    |>.isEquivalence_functor

/-- Degenerate edges `s₀x` are invertible. -/
theorem isInvertibleEdge_σ (X : SSet.{u}) (x : X _⦋0⦌) : X.IsInvertibleEdge (X.σ 0 x) :=
  ⟨(SSet.Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- Degenerate points `s₀x` of `E₁` are invertible. -/
theorem isInvertiblePoint_σ (E : SimplicialObject SSet.{u}) (x : (E _⦋0⦌) _⦋0⦌) :
    E.IsInvertiblePoint ((E.σ 0).app _ x) := by
  have a : (E.δ 0).app _ ((E.σ 0).app _ x) = x := by
    simpa only [Fin.isValue, Nat.reduceAdd, NatTrans.comp_app, NatTrans.id_app,
      ConcreteCategory.comp_apply, types_id_apply] using
      congr_arg (fun k => k.app (op ⦋0⦌) x) (E.δ_comp_σ_self' (j := 0) (i := 0) rfl)
  have b := congr_arg (fun k => k.app (op ⦋0⦌) ((E.σ 0).app _ x))
    (E.δ_comp_σ_self' (j := 1) (i := 1) rfl)
  have c := congr_arg (fun k => k.app (op ⦋0⦌) ((E.σ 0).app _ x))
    (E.δ_comp_σ_succ' (j := 2) (i := 1) rfl)
  have d := congr_arg (fun k => k.app (op ⦋0⦌) ((E.σ 0).app _ x))
    (E.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl)
  simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    types_id_apply, a] at b c d
  refine ⟨(E.σ 0).app _ x, (E.σ 1).app _ ((E.σ 0).app _ x), (E.σ 1).app _ ((E.σ 0).app _ x),
    x, x, ?_⟩
  have d' : (E.δ 0).app _ ((E.σ 1).app _ ((E.σ 0).app _ x)) = (E.σ 0).app _ x := d
  rw [b, c, d']
  exact ⟨⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
    ⟨Iso.refl _⟩⟩

theorem app_map_discrete {X : SSet.{u}} {S : Type u} (ψ : X ⟶ discreteSSet S)
    {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (x : X.obj m) :
    ψ.app n (X.map g x) = ψ.app m x :=
  ConcreteCategory.congr_hom (ψ.naturality g) x

/-- The value of a map `Δ[m] ⟶ S` into a discrete simplicial set. -/
def stdSimplexVal {S : Type u} {m : ℕ} (ψ : Δ[m] ⟶ discreteSSet S) : S := SSet.yonedaEquiv ψ

/-- The constant map `Δ[m] ⟶ S` at `c`. -/
def stdSimplexConst (S : Type u) (m : ℕ) (c : S) : Δ[m] ⟶ discreteSSet S :=
  SSet.yonedaEquiv.symm c

/-- A map `Δ[m] ⟶ S` into a discrete simplicial set is constant. -/
theorem app_stdSimplex_discrete {S : Type u} {m : ℕ} (ψ : Δ[m] ⟶ discreteSSet S)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) :
    ψ.app k y = stdSimplexVal ψ := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply ψ]
  rfl

/-- The discrete simplicial set is a Kan complex. -/
instance kanComplex_discreteSSet (S : Type u) : (discreteSSet S).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  refine ⟨stdSimplexConst S (n + 1) (stdSimplexVal (f j₀ hj₀)), fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete, stdSimplexVal, stdSimplexConst,
    SSet.yonedaEquiv.apply_symm_apply]
  change stdSimplexVal (f j₀ hj₀) = stdSimplexVal (f j hj)
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    rcases lt_trichotomy j₀ j with h | h | h
    · have := congrArg SSet.yonedaEquiv (hf j₀ j hj₀ hj h)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, app_stdSimplex_discrete,
        app_stdSimplex_discrete] at this
      exact this
    · subst h; rfl
    · have := congrArg SSet.yonedaEquiv (hf j j₀ hj hj₀ h)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, app_stdSimplex_discrete,
        app_stdSimplex_discrete] at this
      exact this.symm

/-- A map `Δ¹ × T ⟶ S` into a discrete simplicial set agrees at the two ends of `Δ¹`. -/
theorem app_tensor_vertex_discrete {T : SSet.{u}} {S : Type u} (k : Δ[1] ⊗ T ⟶ discreteSSet S)
    (x : T _⦋0⦌) :
    k.app (op ⦋0⦌) ((SSet.stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌), x) =
      k.app (op ⦋0⦌) ((SSet.stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌), x) := by
  let e : (Δ[1] ⊗ T : SSet.{u}) _⦋1⦌ :=
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), T.σ 0 x)
  have h (i : Fin 2) : (Δ[1] ⊗ T : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e =
      ((SSet.stdSimplex.obj₀Equiv.symm i : Δ[1] _⦋0⦌), x) := by
    refine Prod.ext ?_ ?_
    · rfl
    · change T.map _ (T.map _ x) = x
      rw [← Functor.map_comp_apply, ← op_comp,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ from
          SimplexCategory.isTerminalZero.hom_ext _ _]
      simp
  rw [← h 1, ← h 0, app_map_discrete, app_map_discrete]

/-- A map `Δ¹ × T ⟶ S` into a discrete simplicial set depends only on the `T` coordinate. -/
theorem app_tensor_discrete {T : SSet.{u}} {S : Type u} (k : Δ[1] ⊗ T ⟶ discreteSSet S)
    {n : SimplexCategoryᵒᵖ} (a b : Δ[1].obj n) (t : T.obj n) :
    k.app n (a, t) = k.app n (b, t) := by
  have key (a : Δ[1].obj n) : k.app n (a, t) = k.app (op ⦋0⦌)
      ((SSet.stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌),
        T.map (SimplexCategory.const ⦋0⦌ n.unop 0).op t) := by
    rw [← app_map_discrete k (SimplexCategory.const ⦋0⦌ n.unop 0).op (a, t)]
    change k.app _ (Δ[1].map _ a, T.map _ t) = _
    obtain ⟨j, hj⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective
      (Δ[1].map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)
    rw [← hj]
    fin_cases j
    · rfl
    · exact app_tensor_vertex_discrete k _
  rw [key a, key b]

/-- A map `Δ¹ × T ⟶ S` into a discrete simplicial set factors through the end `0` of `Δ¹`. -/
theorem eq_snd_comp_discrete {T : SSet.{u}} {S : Type u} (k : Δ[1] ⊗ T ⟶ discreteSSet S) :
    k = snd Δ[1] T ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ k := by
  ext n ⟨a, t⟩
  exact app_tensor_discrete k a _ t

/-- Restriction of exponentials `C^{Δ¹} ⟶ C^{Δ⁰}` to the vertex `i` is precomposition. -/
theorem curry_comp_evVertex {W C : SSet.{u}} (k : Δ[1] ⊗ W ⟶ C) (i : Fin 2) :
    MonoidalClosed.curry k ≫ C.evVertex i =
      MonoidalClosed.curry (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- Into `S^{Δ¹}` for discrete `S`, evaluation at either vertex of `Δ¹` agrees. -/
theorem comp_evVertex_discrete {W : SSet.{u}} {S : Type u}
    (f : W ⟶ sHom Δ[1] (discreteSSet S)) (i : Fin 2) :
    f ≫ (discreteSSet S).evVertex i = f ≫ (discreteSSet S).evVertex 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : Δ[1] ⊗ W ⟶ discreteSSet S, MonoidalClosed.curry k = f :=
    ⟨MonoidalClosed.uncurry f, MonoidalClosed.curry_uncurry f⟩
  erw [curry_comp_evVertex, curry_comp_evVertex]
  rw [eq_snd_comp_discrete k]
  simp only [whiskerRight_snd_assoc]
  rfl

/-- Into `S^{Δ¹}` for discrete `S`, evaluation at the vertex `0` is a monomorphism. -/
theorem cancel_evVertex_zero_discrete {W : SSet.{u}} {S : Type u}
    {f g : W ⟶ sHom Δ[1] (discreteSSet S)}
    (h : f ≫ (discreteSSet S).evVertex 0 = g ≫ (discreteSSet S).evVertex 0) : f = g := by
  obtain ⟨k, rfl⟩ : ∃ k : Δ[1] ⊗ W ⟶ discreteSSet S, MonoidalClosed.curry k = f :=
    ⟨MonoidalClosed.uncurry f, MonoidalClosed.curry_uncurry f⟩
  obtain ⟨k', rfl⟩ : ∃ k : Δ[1] ⊗ W ⟶ discreteSSet S, MonoidalClosed.curry k = g :=
    ⟨MonoidalClosed.uncurry g, MonoidalClosed.curry_uncurry g⟩
  erw [curry_comp_evVertex, curry_comp_evVertex] at h
  have h' := MonoidalClosed.curry_injective h
  have hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[1]) (𝟙 W) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[0]) (𝟙 W) ≫
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ▷ W := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [eq_snd_comp_discrete k, eq_snd_comp_discrete k', hl]
  simp only [Category.assoc, h']
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is a monomorphism. -/
theorem cancel_toEHomStdSimplexZero {W B : SSet.{u}} {f g : W ⟶ B}
    (h : f ≫ B.toEHomStdSimplexZero = g ≫ B.toEHomStdSimplexZero) : f = g := by
  have e : B.toEHomStdSimplexZero = MonoidalClosed.curry (snd Δ[0] B) := by
    ext n x
    rfl
  rw [e] at h
  erw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left] at h
  have h' := MonoidalClosed.curry_injective h
  simp only [whiskerLeft_snd] at h'
  have := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[0]) (𝟙 W) ≫= h'
  simpa using this

/-- The constant path `B ⟶ B^{Δ¹}`, through `B ≅ B^{Δ⁰}`. -/
noncomputable def constPath (S : Type u) : discreteSSet S ⟶ sHom Δ[1] (discreteSSet S) :=
  (discreteSSet S).toEHomStdSimplexZero ≫
    eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _

/-- Both ends of the constant path are the constant map. -/
theorem constPath_evVertex (S : Type u) (i : Fin 2) :
    constPath S ≫ (discreteSSet S).evVertex i = (discreteSSet S).toEHomStdSimplexZero := by
  rw [constPath, SSet.evVertex, Category.assoc, ← eHomWhiskerRight_comp,
    show SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 Δ[0] from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, eHomWhiskerRight_id, Category.comp_id]

/-- The Segal map `S ⟶ S ↓ S` of the constant bisimplicial set at `S`: `x ↦ (x, x, id_x)`. -/
noncomputable def segalMap (S : Type u) :
    discreteSSet S ⟶ SSet.comma (𝟙 (discreteSSet S)) (𝟙 (discreteSSet S)) :=
  pullback.lift (constPath S) (lift (𝟙 _) (𝟙 _)) (by
    apply CartesianMonoidalCategory.hom_ext <;> simp [constPath_evVertex])

theorem segalMap_toArrow (S : Type u) :
    segalMap S ≫ SSet.comma.toArrow _ _ = constPath S :=
  pullback.lift_fst _ _ _

theorem segalMap_toProd (S : Type u) :
    segalMap S ≫ SSet.comma.toProd _ _ = lift (𝟙 (discreteSSet S)) (𝟙 (discreteSSet S)) :=
  pullback.lift_snd _ _ _

theorem comma_hom_ext {W E F B : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {f g : W ⟶ SSet.comma p q}
    (h₁ : f ≫ SSet.comma.toArrow p q = g ≫ SSet.comma.toArrow p q)
    (h₂ : f ≫ SSet.comma.toProd p q = g ≫ SSet.comma.toProd p q) : f = g :=
  pullback.hom_ext h₁ h₂

theorem comma_toArrow_evVertex {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) :
    SSet.comma.toArrow p q ≫ B.evVertex 0 =
        SSet.comma.toProd p q ≫ fst E F ≫ p ≫ B.toEHomStdSimplexZero ∧
      SSet.comma.toArrow p q ≫ B.evVertex 1 =
        SSet.comma.toProd p q ≫ snd E F ≫ q ≫ B.toEHomStdSimplexZero := by
  have cond := pullback.condition (f := lift (B.evVertex 0) (B.evVertex 1))
    (g := (p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero))
  have c0 := cond =≫ fst _ _
  have c1 := cond =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd] at c0 c1
  exact ⟨c0, c1⟩

/-- For discrete `S` the Segal map `S ⟶ S ↓ S` is an isomorphism. -/
theorem isIso_segalMap (S : Type u) : IsIso (segalMap S) := by
  obtain ⟨c0, c1⟩ := comma_toArrow_evVertex (𝟙 (discreteSSet S)) (𝟙 (discreteSSet S))
  simp only [Category.id_comp] at c0 c1
  rw [comp_evVertex_discrete, c0] at c1
  have hfs := cancel_toEHomStdSimplexZero (by simpa only [← Category.assoc] using c1)
  refine ⟨⟨SSet.comma.toProd _ _ ≫ fst _ _, ?_, ?_⟩⟩
  · rw [← Category.assoc, segalMap_toProd, lift_fst]
  · apply comma_hom_ext
    · apply cancel_evVertex_zero_discrete
      simp only [Category.assoc, Category.id_comp]
      rw [reassoc_of% segalMap_toArrow, constPath_evVertex]
      exact c0.symm
    · rw [Category.assoc, Category.assoc, segalMap_toProd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id]
        exact hfs

/-- The constant bisimplicial set at a discrete simplicial set is an (∞,2)-category. -/
theorem isInfinityTwoCategory_const_discrete (S : Type u) :
    SimplicialObject.IsInfinityTwoCategory
      ((Functor.const SimplexCategoryᵒᵖ).obj (discreteSSet S)) :=
  { quasicategory := fun _ => inferInstanceAs (discreteSSet S).Quasicategory
    kanComplex_zero := kanComplex_discreteSSet S
    segal := fun n₁ n₂ => by
      have := isIso_segalMap S
      refine ⟨segalMap S, ?_, ?_, isCategoricalEquivalence_of_isIso _⟩
      · exact segalMap_toProd S
      · exact (segalMap_toArrow S).trans (Category.id_comp _).symm
    complete := by
      let E : SimplicialObject SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (discreteSSet S)
      have hmem (U : SimplexCategoryᵒᵖ) (x : S) : x ∈ E.invertibleOneMorphisms.obj U := by
        intro f
        exact ⟨isInvertiblePoint_σ E _,
          isInvertibleEdge_σ (discreteSSet S) _⟩
      let g : discreteSSet S ⟶ E.invertibleOneMorphisms.toSSet :=
        SSet.Subcomplex.lift (𝟙 _) (by rintro U _ ⟨x, rfl⟩; exact hmem U x)
      have : IsIso g := ⟨E.invertibleOneMorphisms.ι, SSet.Subcomplex.lift_ι _ _,
        (cancel_mono E.invertibleOneMorphisms.ι).1 (by
          simp only [g, Category.assoc, Category.id_comp]
          erw [SSet.Subcomplex.lift_ι, Category.comp_id])⟩
      exact ⟨g, SSet.Subcomplex.lift_ι _ _, isCategoricalEquivalence_of_isIso g⟩ }

section Gamma

variable (M : Type u) [AddCommMonoid M]

/-- Segal's Γ-set of `M` on maps: `f : ⟨a⟩ → ⟨b⟩` sends `x ∈ Mᵃ` to `j ↦ ∑_{f(i) = j} xᵢ`. -/
def gammaMap {a b : FinPointed} (f : a ⟶ b) (x : Fin a → M) : Fin b → M :=
  fun j => ∑ i, if f.hom.toFun (some i) = some j then x i else 0

theorem gammaMap_id (a : FinPointed) (x : Fin a → M) : gammaMap M (𝟙 a) x = x := by
  funext j
  simp [gammaMap]

/-- A pointed map sends the base point to the base point. -/
theorem hom_none {a b : FinPointed} (g : a ⟶ b) : g.hom.toFun none = none := g.hom.map_point

theorem gammaMap_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (x : Fin a → M) :
    gammaMap M (f ≫ g) x = gammaMap M g (gammaMap M f x) := by
  funext k
  simp only [gammaMap]
  have h (j : Fin b) : (if g.hom.toFun (some j) = some k then
      ∑ i, (if f.hom.toFun (some i) = some j then x i else 0) else 0) =
      ∑ i, if g.hom.toFun (some j) = some k then
        (if f.hom.toFun (some i) = some j then x i else 0) else 0 := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some k then x i else 0) = _
  rcases hf : f.hom.toFun (some i) with _ | j₀
  · simp [hom_none]
  · rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp

/-- Segal's Γ-set `⟨n⟩ ↦ Mⁿ` of the commutative monoid `M`. -/
def gammaSet : FinPointed ⥤ Type u where
  obj a := Fin a → M
  map f := TypeCat.ofHom (gammaMap M f)
  map_id a := by ext x; simp [gammaMap_id]
  map_comp f g := by ext x; simp [gammaMap_comp]

/-- The projection `ρⁱ : ⟨n⟩ → ⟨1⟩` acts as the `i`-th coordinate. -/
theorem gammaMap_proj (n : ℕ) (i : Fin n) (x : Fin n → M) (t : Fin 1) :
    gammaMap M (proj n i) x t = x i := by
  obtain rfl : t = 0 := Subsingleton.elim _ _
  simp [gammaMap, proj, ofPartial]

/-- The fold map `⟨2⟩ → ⟨1⟩` acts as the addition of `M`. -/
theorem gammaMap_fold_two (a b : M) : gammaMap M (fold 2) ![a, b] 0 = a + b := by
  simp [gammaMap, fold, ofPartial, Fin.sum_univ_two]

/-- The Γ-object `⟨n⟩ ↦ Mⁿ`, each level a constant bisimplicial set on a discrete set. -/
def gammaObject : GammaObject (SimplicialObject SSet.{u}) :=
  gammaSet M ⋙ (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u}) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- The fan `Mⁿ → M` (components `ρⁱ`) is a product in bisimplicial sets. -/
def isLimitFan (n : ℕ) :
    IsLimit (Fan.mk ((gammaObject M).obj (of n)) fun i => (gammaObject M).map (proj n i)) :=
  evaluationJointlyReflectsLimits _ fun _ => evaluationJointlyReflectsLimits _ fun _ =>
    { lift := fun s => TypeCat.ofHom fun y i => s.π.app ⟨i⟩ y 0
      fac := by
        rintro s ⟨i⟩
        ext y
        funext t
        exact (gammaMap_proj M n i (fun i' => s.π.app ⟨i'⟩ y 0) t).trans
          (congrArg (s.π.app ⟨i⟩ y) (Subsingleton.elim 0 t))
      uniq := by
        intro s m hm
        ext y
        funext i
        have := congr_fun (ConcreteCategory.congr_hom (hm ⟨i⟩) y) 0
        exact (gammaMap_proj M n i (m y) 0).symm.trans this }

/-- The Segal maps of `⟨n⟩ ↦ Mⁿ` are isomorphisms. -/
theorem isIso_gammaSegalMap (n : ℕ) : IsIso ((gammaObject M).segalMap n) := by
  have e : (gammaObject M).segalMap n =
      ((isLimitFan M n).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply limit.hom_ext
    rintro ⟨i⟩
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
  rw [e]
  infer_instance

/-- A commutative monoid `M` as a symmetric monoidal (∞,2)-category (only identity 1- and
2-morphisms): Segal's Γ-set `⟨n⟩ ↦ Mⁿ`, levelwise constant and discrete. -/
def ofAddCommMonoid : SymmetricMonoidalInfinityTwoCategory.{u} where
  toGammaObject := gammaObject M
  isInfinityTwoCategory n := isInfinityTwoCategory_const_discrete (Fin n → M)
  segal n _ := by
    have := isIso_gammaSegalMap M n
    exact isCategoricalEquivalence_of_isIso _

end Gamma

/-- the commutative monoid `(ℕ, +, 0)` as a symmetric monoidal (∞,2)-category with only
identity 1- and 2-morphisms: `⟨n⟩ ↦ ℕⁿ` (Segal's Γ-set of `ℕ`), levelwise the constant
bisimplicial set on the discrete set `ℕⁿ`; the tensor product `⟨2⟩ → ⟨1⟩` is addition. -/
def natSymmetricMonoidal : SymmetricMonoidalInfinityTwoCategory.{0} := ofAddCommMonoid ℕ

/-- Non-degeneracy: the objects of `S⟨1⟩` are `ℕ`, which has two distinct elements. -/
theorem not_subsingleton_natSymmetricMonoidal :
    ¬ Subsingleton (((natSymmetricMonoidal.toGammaObject.obj (of 1)) _⦋0⦌) _⦋0⦌) :=
  fun h => zero_ne_one (congr_fun (h.elim (fun _ => (0 : ℕ)) fun _ => 1) 0)

/-- The tensor product of the model is addition: `⊗ : S⟨2⟩ → S⟨1⟩` sends `(a, b)` to `a + b`. -/
theorem natSymmetricMonoidal_fold (a b : ℕ) :
    ((natSymmetricMonoidal.toGammaObject.map (fold 2)).app (op ⦋0⦌)).app (op ⦋0⦌) ![a, b] 0 =
      a + b :=
  gammaMap_fold_two ℕ a b

end RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

/-- Instance, hypothesis-free: the levelwise-discrete bisimplicial set on any simplicial set `X`
is Joyal–Reedy fibrant. Each `E_n` is the discrete (Kan) simplicial set on `X_n`, so horns lift;
the matching object is a limit of discrete simplicial sets, on which maps out of `Δ[N]` are fixed
by their vertices, and invertible edges lift to degenerate ones. Its first row is `X`, so
fibrancy alone does not make the first row a quasi-category.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem levelwiseDiscrete_isJoyalReedyFibrant (X : SSet.{u}) :
    (levelwiseDiscrete X).IsJoyalReedyFibrant := by
  intro n
  have hK : KanComplex ((levelwiseDiscrete X).obj (op ⦋n⦌)) :=
    RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.kanComplex_discreteSSet _
  refine ⟨?_, ?_⟩
  · intro A B i hi
    obtain @⟨m, k, h0, hn⟩ := hi
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨l, hl⟩ := KanComplex.hornFilling (n := m + 1) a
    refine ⟨⟨{ l := l, fac_left := hl.symm, fac_right := ?_ }⟩⟩
    apply matchingObject_hom_ext
    intro v
    subst hl
    exact congrArg (fun g => g.app _ (⟨v, vertex_mem_horn _ k v⟩ :
      (Λ[_, k] : SSet.{u}).obj _)) sq.w
  · intro x e he hi
    refine ⟨((levelwiseDiscrete X).obj (op ⦋n⦌)).σ 0 x, rfl, ?_,
      RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.isInvertibleEdge_σ _ x⟩
    apply matchingObject_map_injective X n (SimplexCategory.δ (1 : Fin 2)).op
    rw [← NatTrans.naturality_apply]
    exact he.symm

/-- Instance, hypothesis-free: the identity of `N(Fin∗)` is an isofibration.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isIsofibration_id_finPointedNerve :
    SSet.IsIsofibration (𝟙 SSet.finPointedNerve.{u}) :=
  ⟨innerFibrations.id_mem _, fun _ e he hi => ⟨e, he, rfl, hi⟩⟩

end CategoryTheory.SymmetricMonoidalLax.Sanity

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

/-- Test for `inert`, on three explicit pointed maps. The map `⟨3⟩ → ⟨2⟩` sending `1 ↦ 2`,
`2 ↦ ∗`, `3 ↦ 1` gives each of `1, 2` exactly one preimage, so it is inert. The fold map
`⟨2⟩ → ⟨1⟩` gives `1` the two preimages `1, 2`, so it is not. The map `⟨2⟩ → ⟨2⟩` sending
`1 ↦ 2`, `2 ↦ ∗` leaves `1` without a preimage, so it is not inert either. A definition that
always holds fails the second clause, one that never holds the first, and one weakened to
"at most one preimage" (`idle`) fails the third.
Catalogue: rt-def-inert-morphism-fin. -/
theorem inert_test_three_two :
    inert (ofPartial (![some 1, none, some 0] : Fin 3 → Option (Fin 2))) ∧
      ¬ inert (fold 2) ∧ ¬ inert (ofPartial (![some 1, none] : Fin 2 → Option (Fin 2))) := by
  refine ⟨fun j => ?_, fun h => ?_, fun h => ?_⟩
  · fin_cases j
    · refine ⟨some 2, rfl, fun y hy => ?_⟩
      rcases y with _ | k
      · simp [ofPartial_apply] at hy
      · fin_cases k
        · simp [ofPartial_apply] at hy
        · simp [ofPartial_apply] at hy
        · rfl
    · refine ⟨some 0, rfl, fun y hy => ?_⟩
      rcases y with _ | k
      · simp [ofPartial_apply] at hy
      · fin_cases k <;> simp_all [ofPartial_apply]
  · obtain ⟨x, -, hu⟩ := h 0
    exact absurd (Option.some.inj ((hu (some 0) rfl).trans (hu (some 1) rfl).symm)) (by decide)
  · obtain ⟨x, hx, -⟩ := h 0
    rcases x with _ | k
    · simp [ofPartial_apply] at hx
    · fin_cases k <;> simp_all [ofPartial_apply]

/-- Test for `idle`, on two explicit pointed maps. The map `⟨2⟩ → ⟨2⟩` sending `1 ↦ 2`,
`2 ↦ ∗` gives `2` one preimage and `1` none, so it is idle (and, `1` having no preimage, not
inert). The fold map `⟨2⟩ → ⟨1⟩` gives `1` the two preimages `1, 2`, so it is not idle. A
definition that always holds fails the second clause, one that never holds or that asks for
exactly one preimage (inert) fails the first.
Catalogue: rt-def-inert-morphism-fin. -/
theorem idle_test_two_two :
    idle (ofPartial (![some 1, none] : Fin 2 → Option (Fin 2))) ∧ ¬ idle (fold 2) := by
  refine ⟨fun j i i' hi hi' => ?_, fun h => ?_⟩
  · rcases i with _ | k
    · simp [ofPartial_apply] at hi
    rcases i' with _ | k'
    · simp [ofPartial_apply] at hi'
    fin_cases k <;> fin_cases k' <;> simp [ofPartial_apply] at hi hi' ⊢
  · exact absurd (Option.some.inj (h 0 (some 0) (some 1) rfl rfl)) (by decide)

/-- Test for `PreservesCocartesianEdgesOver`, over `Δ[1]`, with the projection
`c : Δ[2] ⟶ Δ[1]` with vertices `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`. The map `c`, from `(Δ[2], c)` to
`(Δ[1], 𝟙)`, preserves coCartesian edges: every edge is coCartesian for an identity. Its section
`Δ[1] ⟶ Δ[2]` along the edge `0 → 2`, from `(Δ[1], 𝟙)` to `(Δ[2], c)`, does not: the edge
`0 → 1` of `Δ[1]` is coCartesian for `𝟙`, but `0 → 2` is not coCartesian over `c`, since the
left horn `(0 → 2, 0 → 1)` over `c` would need an edge `2 → 1` of `Δ[2]`. A definition that
always holds fails the second clause; one that never holds, the first.
Catalogue: rt-def-symmetric-monoidal-functor. -/
theorem preservesCocartesianEdgesOver_collapse :
    PreservesCocartesianEdgesOver (fun _ => True)
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 1 1 (by decide) (by decide)) :
          (Δ[2] : SSet.{u}) ⟶ Δ[1])
        (𝟙 (Δ[1] : SSet.{u}))
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 1 1 (by decide) (by decide))) ∧
      ¬ PreservesCocartesianEdgesOver (fun _ => True) (𝟙 (Δ[1] : SSet.{u}))
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 1 1 (by decide) (by decide)) :
          (Δ[2] : SSet.{u}) ⟶ Δ[1])
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.edge 2 0 2 (by decide))) := by
  refine ⟨fun _ _ _ => isCocartesianEdge_id _, fun hP => ?_⟩
  have h := hP (SSet.yonedaEquiv (𝟙 _)) trivial (isCocartesianEdge_id _)
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply] at h
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 2 0 2 (by decide)) =
      SSet.stdSimplex.{u}.δ 1 ≫
        SSet.yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 2 0 1 (by decide)) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (by decide)
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) =
      SSet.yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have hsq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι
      (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 1 1 (by decide) (by decide)))
      (SSet.yonedaEquiv.symm
        (SSet.stdSimplex.triangle (n := 1) 0 1 1 (by decide) (by decide))) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, ← Category.assoc, horn.ι_ι,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.stdSimplex.ext _ _ (by decide))
    · rw [horn₂₀.isPushout.inr_desc_assoc, ← Category.assoc, horn.ι_ι,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.stdSimplex.ext _ _ (by decide))⟩
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 (horn₂₀.isPushout.desc _ _ hw) _
    (by rw [he, ← SSet.yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]) hsq
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective l
  have h₁ := horn₂₀.isPushout.inl_desc _ _ hw
  have h₂ := horn₂₀.isPushout.inr_desc _ _ hw
  rw [← hl, ← Category.assoc, horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂
  have a₁ := congr_arg (fun t => t 1) (SSet.yonedaEquiv.symm.injective h₁)
  have a₂ := congr_arg (fun t => t 1) (SSet.yonedaEquiv.symm.injective h₂)
  change s 1 = 2 at a₁
  change s 2 = 1 at a₂
  have := SSet.stdSimplex.monotone_apply s (show (1 : Fin 3) ≤ 2 by decide)
  simp only [a₁, a₂] at this
  exact absurd this (by decide)

/-- Test for `PreservesCartesianEdgesOver`, over `Δ[1]`, with the projection
`c : Δ[2] ⟶ Δ[1]` with vertices `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`. The map `c`, from `(Δ[2], c)` to
`(Δ[1], 𝟙)`, preserves Cartesian edges: every edge is Cartesian for an identity. Its section
`Δ[1] ⟶ Δ[2]` along the edge `0 → 2`, from `(Δ[1], 𝟙)` to `(Δ[2], c)`, does not: the edge
`0 → 1` of `Δ[1]` is Cartesian for `𝟙`, but `0 → 2` is not Cartesian over `c`, since the right
horn `(1 → 2, 0 → 2)` over `c` would need an edge `1 → 0` of `Δ[2]`. A definition that always
holds fails the second clause; one that never holds, the first.
Catalogue: rt-def-left-lax-symmetric-monoidal-functor. -/
theorem preservesCartesianEdgesOver_collapse :
    PreservesCartesianEdgesOver (fun _ => True)
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 0 1 (by decide) (by decide)) :
          (Δ[2] : SSet.{u}) ⟶ Δ[1])
        (𝟙 (Δ[1] : SSet.{u}))
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 0 1 (by decide) (by decide))) ∧
      ¬ PreservesCartesianEdgesOver (fun _ => True) (𝟙 (Δ[1] : SSet.{u}))
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 0 1 (by decide) (by decide)) :
          (Δ[2] : SSet.{u}) ⟶ Δ[1])
        (SSet.yonedaEquiv.symm (SSet.stdSimplex.edge 2 0 2 (by decide))) := by
  refine ⟨fun _ _ _ => isCartesianEdge_id _, fun hP => ?_⟩
  have h := hP (SSet.yonedaEquiv (𝟙 _)) trivial (isCartesianEdge_id _)
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply] at h
  have hw : SSet.stdSimplex.{u}.δ (0 : Fin 2) ≫
      SSet.yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 2 1 2 (by decide)) =
      SSet.stdSimplex.{u}.δ 0 ≫
        SSet.yonedaEquiv.symm (SSet.stdSimplex.edge.{u} 2 0 2 (by decide)) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (by decide)
  have he : ∀ x, x = SSet.yonedaEquiv horn₂₂.ι₁₂ →
      (horn₂₂.isPushout.desc _ _ hw).app _ x = SSet.stdSimplex.edge 2 0 2 (by decide) := by
    rintro _ rfl
    rw [← SSet.yonedaEquiv_comp, horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply]
  have hsq : CommSq (horn₂₂.isPushout.desc _ _ hw) Λ[2, 2].ι
      (SSet.yonedaEquiv.symm (SSet.stdSimplex.triangle (n := 1) 0 0 1 (by decide) (by decide)))
      (SSet.yonedaEquiv.symm
        (SSet.stdSimplex.triangle (n := 1) 0 0 1 (by decide) (by decide))) := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [horn₂₂.isPushout.inl_desc_assoc, ← Category.assoc]
      erw [horn.ι_ι]
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.stdSimplex.ext _ _ (by decide))
    · rw [horn₂₂.isPushout.inr_desc_assoc, ← Category.assoc]
      erw [horn.ι_ι]
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ (SSet.stdSimplex.ext _ _ (by decide))⟩
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 (horn₂₂.isPushout.desc _ _ hw) _
    (he _ (Subtype.ext (SSet.stdSimplex.ext _ _ (by decide)))) hsq
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective l
  have h₁ := horn₂₂.isPushout.inl_desc _ _ hw
  have h₂ := horn₂₂.isPushout.inr_desc _ _ hw
  rw [← hl, ← Category.assoc] at h₁ h₂
  erw [horn.ι_ι] at h₁ h₂
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂
  have a₁ := congr_arg (fun t => t 0) (SSet.yonedaEquiv.symm.injective h₁)
  have a₂ := congr_arg (fun t => t 0) (SSet.yonedaEquiv.symm.injective h₂)
  change s 0 = 1 at a₁
  change s 1 = 0 at a₂
  have := SSet.stdSimplex.monotone_apply s (show (0 : Fin 3) ≤ 1 by decide)
  simp only [a₁, a₂] at this
  exact absurd this (by decide)

/-- Test for `IsIsofibration`: the identity of `Δ[1]` is an isofibration (an inner fibration,
and every invertible edge lifts to itself), while the inclusion of the inner horn
`Λ[2, 1] ⊆ Δ[2]` is not, not even an inner fibration: lifting the identity of `Λ[2, 1]` against
itself over `𝟙 Δ[2]` would put the 2-simplex `0 → 1 → 2` into the horn, which holds only its
faces `0 → 1` and `1 → 2`. A definition that always holds fails the second clause; one that never
holds, the first.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isIsofibration_test_horn :
    IsIsofibration (𝟙 (Δ[1] : SSet.{u})) ∧ ¬ IsIsofibration (horn.{u} 2 1).ι := by
  refine ⟨⟨innerFibrations.id_mem _, fun _ e he hi => ⟨e, he, rfl, hi⟩⟩, fun h => ?_⟩
  have hmem : innerHornInclusions (horn.{u} 2 1).ι :=
    horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide)
  have := h.1 _ hmem
  have sq : CommSq (𝟙 _) (horn.{u} 2 1).ι (horn.{u} 2 1).ι (𝟙 _) := ⟨by simp⟩
  have hr := sq.fac_right
  have hm := (sq.lift.app _ (SSet.yonedaEquiv (𝟙 Δ[2]))).2
  have hv : (sq.lift.app _ (SSet.yonedaEquiv (𝟙 Δ[2]))).1 = SSet.yonedaEquiv (𝟙 Δ[2]) := by
    have := congrArg (fun g => g.app _ (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u})))) hr
    exact this
  rw [hv, mem_horn_iff_notMem_range] at hm
  obtain ⟨j, -, hj⟩ := hm
  exact hj ⟨j, rfl⟩

/-- Test for `IsSymmetricMonoidalFunctor`. The projection `N(Fin∗) × Δ[1] ⟶ N(Fin∗)`, as the
structure map of its source and as a map to the unit (encoded by `𝟙 N(Fin∗)`), is a symmetric
monoidal functor: it lies over `Fin∗` and every edge is coCartesian for the identity. The
constant map at `⟨2⟩` from `(N(Fin∗), 𝟙)` to itself is not: it sends the vertex `⟨1⟩` to `⟨2⟩`,
so it does not lie over `Fin∗`. A definition that always holds fails the second clause; one that
never holds, the first.
Catalogue: rt-def-symmetric-monoidal-functor. -/
theorem isSymmetricMonoidalFunctor_test_fst :
    IsSymmetricMonoidalFunctor (fst finPointedNerve.{u} Δ[1]) (𝟙 _)
        (fst finPointedNerve.{u} Δ[1]) ∧
      ¬ IsSymmetricMonoidalFunctor (𝟙 finPointedNerve.{u}) (𝟙 _)
        (const (ULift.up (ComposableArrows.mk₀ (of 2) : ComposableArrows FinPointed 0) :
          finPointedNerve.{u} _⦋0⦌)) := by
  refine ⟨⟨Category.comp_id _, fun _ _ _ => isCocartesianEdge_id _⟩, ?_⟩
  rintro ⟨h, -⟩
  have := congrArg (fun g : finPointedNerve.{u} ⟶ finPointedNerve.{u} =>
    ((g.app (op ⦋0⦌) (vertex 1)).down.obj 0 : ℕ)) h
  change (2 : ℕ) = 1 at this
  omega

end CategoryTheory.SymmetricMonoidalLax.Sanity

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

/-- Test for `IsRightLaxSymmetricMonoidalFunctor`. The projection `N(Fin∗) × Δ[2] ⟶ N(Fin∗)`,
as the structure map of its source and as a map to the unit (encoded by `𝟙 N(Fin∗)`), is
right-lax: it lies over `Fin∗`, and every edge is coCartesian for the identity. The constant map
at `⟨3⟩` from `(N(Fin∗), 𝟙)` to itself is not: it sends the vertex `⟨1⟩` to `⟨3⟩`, so it does not
lie over `Fin∗`. A definition that always holds fails the second clause; one that never holds,
the first.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor-2. -/
theorem isRightLax_test_fst :
    IsRightLaxSymmetricMonoidalFunctor (fst finPointedNerve.{u} Δ[2]) (𝟙 _)
        (fst finPointedNerve.{u} Δ[2]) ∧
      ¬ IsRightLaxSymmetricMonoidalFunctor (𝟙 finPointedNerve.{u}) (𝟙 _)
        (const (ULift.up (ComposableArrows.mk₀ (of 3) : ComposableArrows FinPointed 0) :
          finPointedNerve.{u} _⦋0⦌)) := by
  refine ⟨⟨Category.comp_id _, fun _ _ _ => isCocartesianEdge_id _⟩, ?_⟩
  rintro ⟨h, -⟩
  have := congrArg (fun g : finPointedNerve.{u} ⟶ finPointedNerve.{u} =>
    ((g.app (op ⦋0⦌) (vertex 1)).down.obj 0 : ℕ)) h
  change (3 : ℕ) = 1 at this
  omega

/-- Test for `IsNonUnitalLeftLaxSymmetricMonoidalFunctor`. The projection
`N(Fin∗ᵒᵖ) × Δ[2] ⟶ N(Fin∗ᵒᵖ)`, as the structure map of its source and as a map to the unit
(encoded by `𝟙 N(Fin∗ᵒᵖ)`), is non-unital left-lax: it lies over `Fin∗ᵒᵖ`, and every edge is
Cartesian for the identity. The constant map at `⟨3⟩` from `(N(Fin∗ᵒᵖ), 𝟙)` to itself is not:
it sends the vertex `⟨1⟩` to `⟨3⟩`, so it does not lie over `Fin∗ᵒᵖ`. A definition that always
holds fails the second clause; one that never holds, the first.
Catalogue: rt-def-left-lax-symmetric-monoidal-functor. -/
theorem isNonUnitalLeftLax_test_fst :
    IsNonUnitalLeftLaxSymmetricMonoidalFunctor (fst finPointedOpNerve.{u} Δ[2]) (𝟙 _)
        (fst finPointedOpNerve.{u} Δ[2]) ∧
      ¬ IsNonUnitalLeftLaxSymmetricMonoidalFunctor (𝟙 finPointedOpNerve.{u}) (𝟙 _)
        (const (ULift.up (ComposableArrows.mk₀ (op (of 3)) : ComposableArrows FinPointedᵒᵖ 0) :
          finPointedOpNerve.{u} _⦋0⦌)) := by
  refine ⟨⟨Category.comp_id _, fun _ _ _ => isCartesianEdge_id _⟩, ?_⟩
  rintro ⟨h, -⟩
  have := congrArg (fun g : finPointedOpNerve.{u} ⟶ finPointedOpNerve.{u} =>
    (((g.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ (op (of 1)) :
      ComposableArrows FinPointedᵒᵖ 0))).down.obj 0).unop : ℕ)) h
  change (3 : ℕ) = 1 at this
  omega

/-- Test for `firstRowFunctor`, on two bisimplicial sets built from `Δ[1]`. The first row `n ↦ (E_n)₀` of the levelwise-discrete bisimplicial set on `Δ[1]` (`E_n` constant at
`Δ[1]_n`) is `Δ[1]`, so it has an edge, `0 → 1`, whose two faces differ; the first row of the
constant bisimplicial set at `Δ[1]` (every `E_n = Δ[1]`) is the constant simplicial set on the two
vertices of `Δ[1]`, so the two faces of each of its edges agree, and among any three of its
vertices two agree. The column `n ↦ (E₀)_n` fails the first clause, the diagonal `n ↦ (E_n)_n`
the second, the row `n ↦ (E_n)₁` the third (the edges `0 → 0`, `0 → 1`, `1 → 1` of `Δ[1]` are
three distinct points), and a constant functor the first or second.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem firstRowFunctor_test_discrete :
    (∃ x : (firstRowFunctor.obj (levelwiseDiscrete (Δ[1] : SSet.{u}))) _⦋1⦌,
      (firstRowFunctor.obj (levelwiseDiscrete (Δ[1] : SSet.{u}))).δ 0 x ≠
        (firstRowFunctor.obj (levelwiseDiscrete (Δ[1] : SSet.{u}))).δ 1 x) ∧
      (∀ x : (firstRowFunctor.obj ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u})))
          _⦋1⦌,
        (firstRowFunctor.obj ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))).δ 0 x =
          (firstRowFunctor.obj ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u}))).δ 1
            x) ∧
      ∀ x y z : (firstRowFunctor.obj ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{u})))
          _⦋0⦌, x = y ∨ y = z ∨ x = z := by
  refine ⟨⟨(SSet.stdSimplex.edge 1 0 1 (by decide) : (Δ[1] : SSet.{u}) _⦋1⦌), fun h => ?_⟩,
    fun _ => rfl, ?_⟩
  · have h' : (Δ[1] : SSet.{u}).δ 0 (SSet.stdSimplex.edge 1 0 1 (by decide)) =
        (Δ[1] : SSet.{u}).δ 1 (SSet.stdSimplex.edge 1 0 1 (by decide)) := h
    have := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0) h'
    exact absurd this (by decide)
  · show ∀ x y z : (Δ[1] : SSet.{u}) _⦋0⦌, x = y ∨ y = z ∨ x = z
    intro x y z
    have key : ∀ a b : (Δ[1] : SSet.{u}) _⦋0⦌, a 0 = b 0 → a = b := fun a b h =>
      SSet.stdSimplex.ext a b (fun i => by fin_cases i; exact h)
    have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases two (x 0) with hx | hx <;> rcases two (y 0) with hy | hy <;>
      rcases two (z 0) with hz | hz <;>
      first
        | exact Or.inl (key _ _ (hx.trans hy.symm))
        | exact Or.inr (Or.inl (key _ _ (hy.trans hz.symm)))
        | exact Or.inr (Or.inr (key _ _ (hx.trans hz.symm)))

/-- Test for `finPointedEdges`, over the class of idle maps, on two 1-morphisms of `Fin∗` seen
as an (∞,2)-category: the one over the projection `ρ¹ : ⟨2⟩ → ⟨1⟩` (inert, hence idle) lies in
the class; the one over the fold map `⟨2⟩ → ⟨1⟩` (whose point `1` has two preimages, so not idle)
does not, a 1-morphism of the first row fixing the map of `Fin∗` it lies over. A definition that
always holds fails the second clause, one that never holds the first, and one that forgets which
1-morphism it tests (asking only for some idle map) the second.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem finPointedEdges_test_idle :
    finPointedEdges idle (fst _ _ ≫ SSet.yonedaEquiv.symm
      (ULift.up (ComposableArrows.mk₁ (proj 2 0)) : finPointedNerve.{u} _⦋1⦌) :
        stdSimplex.obj ⦋1⦌ ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ finPointedNerve.{u}) ∧
      ¬ finPointedEdges idle (fst _ _ ≫ SSet.yonedaEquiv.symm
        (ULift.up (ComposableArrows.mk₁ (fold 2)) : finPointedNerve.{u} _⦋1⦌) :
          stdSimplex.obj ⦋1⦌ ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ finPointedNerve.{u}) := by
  refine ⟨⟨_, idle_of_inert (inert_proj 2 0), rfl⟩, ?_⟩
  rintro ⟨e, he, hα⟩
  have h := (firstRowEquiv finPointedNerve.{u} ⦋1⦌).symm.injective hα
  subst h
  exact not_idle_fold he

/-- Test for `IsJoyalReedyFibrant`, on two bisimplicial sets built from the inner horn
`Λ[2, 1]` (vertices `0, 1, 2`, edges `0 → 1`, `1 → 2`, no edge `0 → 2`). The
levelwise-discrete one (`E_n` the discrete simplicial set on `Λ[2, 1]_n`) is Joyal–Reedy fibrant,
as every levelwise-discrete bisimplicial set is. The constant one (every `E_n = Λ[2, 1]`) is not:
its matching object at `0` is a limit over the simplices of `∂Δ[0]`, of which there are none, so
it is a point, and its matching map `Λ[2, 1] ⟶ ∗` is not an inner fibration: the identity of
`Λ[2, 1]` would extend along `Λ[2, 1] ⊆ Δ[2]`, and the image of the top simplex would have the
three vertices `0, 1, 2`, which no simplex of the horn has. A definition that always holds fails
the second clause; one that never holds, the first; one that drops the matching map at `0` (the
demand that `E_0` be a quasi-category), the second.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isJoyalReedyFibrant_test_horn :
    (levelwiseDiscrete (Λ[2, 1] : SSet.{u})).IsJoyalReedyFibrant ∧
      ¬ IsJoyalReedyFibrant ((Functor.const SimplexCategoryᵒᵖ).obj (Λ[2, 1] : SSet.{u})) := by
  refine ⟨levelwiseDiscrete_isJoyalReedyFibrant _, fun h => ?_⟩
  have hM : ∀ (f g : (Λ[2, 1] : SSet.{u}) ⟶ matchingObject 0
      ((Functor.const SimplexCategoryᵒᵖ).obj (Λ[2, 1] : SSet.{u}))), f = g := by
    intro f g
    ext k y
    let F := CategoryOfElements.π (∂Δ[0] : SSet.{0}) ⋙
      (Functor.const SimplexCategoryᵒᵖ).obj (Λ[2, 1] : SSet.{u})
    change (f.app k y : (limit F).obj k) = g.app k y
    apply (limitObjIsoLimitCompEvaluation F k).toEquiv.injective
    apply Types.limit_ext
    intro j
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range _).1 j.2.2
    exact absurd ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩ hi
  have hmem : innerHornInclusions (horn.{u} 2 1).ι :=
    horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide)
  have hL := (h 0).1 _ hmem
  let v : (Λ[2, 1] : SSet.{u}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    rw [horn_obj_zero]; trivial⟩
  have sq : CommSq (𝟙 (Λ[2, 1] : SSet.{u})) (horn.{u} 2 1).ι
      (matchingMap 0 ((Functor.const SimplexCategoryᵒᵖ).obj (Λ[2, 1] : SSet.{u})))
      ((SSet.const v : (Δ[2] : SSet.{u}) ⟶ Λ[2, 1]) ≫
        matchingMap 0 ((Functor.const SimplexCategoryᵒᵖ).obj (Λ[2, 1] : SSet.{u}))) :=
    ⟨hM _ _⟩
  have hσ : (horn.{u} 2 1).ι ≫ sq.lift = 𝟙 _ := sq.fac_left
  let id₂ : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((sq.lift.app _ id₂).1 : (Δ[2] : SSet.{u}) _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : (Δ[2] : SSet.{u}).map f id₂ ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : sq.lift.app _ ((Δ[2] : SSet.{u}).map f id₂) = ⟨_, hm⟩ :=
      congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : (Δ[2] : SSet.{u}) _⦋0⦌) 0)
      ((NatTrans.naturality_apply sq.lift f id₂).symm.trans h1)
  exact (sq.lift.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, hv j⟩)

/-- Test for `IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor`. Let `E₁`, `E₂` be the
levelwise-discrete bisimplicial sets on `N(Fin∗) × Δ[1]` and on `N(Fin∗)` (both Joyal–Reedy
fibrant), `p₂` the map `E₂ ⟶ toInfinityTwo N(Fin∗)`, `x ↦ (Δ[n] × J[m] → Δ[n] → N(Fin∗))`, and
`p₁` the projection to `N(Fin∗)` followed by `p₂`. Not proved here: the map `E₁ ⟶ E₂` induced
by the projection `N(Fin∗) × Δ[1] → N(Fin∗)` is non-unital right-lax: it lies over `Fin∗`, and on
first rows `p₂` is an isomorphism onto the first row `N(Fin∗)` of `toInfinityTwo N(Fin∗)`, so
every 1-morphism of the first row of `E₂` is coCartesian. The map induced by the constant map at
`⟨3⟩` is not: it sends the object `(⟨1⟩, 0)` to `⟨3⟩`, which lies over `⟨3⟩`, not over `⟨1⟩`, so
it does not lie over `Fin∗`. A definition that always holds fails the second clause; one that
never holds, the first.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isNonUnitalTwo_test_fst :
    IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor
        (((SimplicialObject.whiskering (Type u) SSet.{u}).obj
          (Functor.const SimplexCategoryᵒᵖ)).map (fst finPointedNerve.{u} Δ[1]) ≫
            levelwiseDiscreteToInfinityTwo finPointedNerve.{u})
        (levelwiseDiscreteToInfinityTwo finPointedNerve.{u})
        (((SimplicialObject.whiskering (Type u) SSet.{u}).obj
          (Functor.const SimplexCategoryᵒᵖ)).map (fst finPointedNerve.{u} Δ[1])) ∧
      ¬ IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor
        (((SimplicialObject.whiskering (Type u) SSet.{u}).obj
          (Functor.const SimplexCategoryᵒᵖ)).map (fst finPointedNerve.{u} Δ[1]) ≫
            levelwiseDiscreteToInfinityTwo finPointedNerve.{u})
        (levelwiseDiscreteToInfinityTwo finPointedNerve.{u})
        (((SimplicialObject.whiskering (Type u) SSet.{u}).obj
          (Functor.const SimplexCategoryᵒᵖ)).map
            (SSet.const (ULift.up (ComposableArrows.mk₀ (of 3) : ComposableArrows FinPointed 0) :
              finPointedNerve.{u} _⦋0⦌) : finPointedNerve.{u} ⊗ Δ[1] ⟶ finPointedNerve.{u})) := by
  have hall : ∀ β : (firstRowFunctor.obj (levelwiseDiscrete finPointedNerve.{u})) _⦋1⦌,
      IsCocartesianEdge (firstRowFunctor.map (levelwiseDiscreteToInfinityTwo finPointedNerve.{u}))
        β := fun β =>
    isCocartesianEdge_of_iso (Iso.refl finPointedNerve.{u})
      (firstRowToInfinityTwoIso finPointedNerve.{u}).symm (by ext n x; rfl)
      (isCocartesianEdge_id (X := finPointedNerve.{u}) β)
  refine ⟨⟨rfl, fun α _ _ => hall _⟩, ?_⟩
  rintro ⟨h, -⟩
  have h' := congrArg (fun g : levelwiseDiscrete (finPointedNerve.{u} ⊗ Δ[1]) ⟶
      toInfinityTwo finPointedNerve.{u} => (g.app (op ⦋0⦌)).app (op ⦋0⦌)
        ((vertex 1, SSet.stdSimplex.obj₀Equiv.symm 0) : (finPointedNerve.{u} ⊗ Δ[1]) _⦋0⦌)) h
  have h'' := (firstRowEquiv finPointedNerve.{u} ⦋0⦌).symm.injective (a₁ := vertex 3)
    (a₂ := vertex 1) h'
  have := congrArg (fun x : finPointedNerve.{u} _⦋0⦌ => (x.down.obj 0 : ℕ)) h''
  change (3 : ℕ) = 1 at this
  omega

end CategoryTheory.SymmetricMonoidalLax.Sanity

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

/-- The map from the constant bisimplicial set on `X` to `toInfinityTwo C` sending
every simplex to the constant map `Δ[n] ⊗ J[m] → C` at the vertex `v`. -/
noncomputable def constToInfinityTwoVertex (X C : SSet.{u}) (v : C _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).obj X ⟶ toInfinityTwo C where
  app n :=
    { app := fun m => TypeCat.ofHom fun _ =>
        (SSet.const v : SSet.stdSimplex.obj n.unop ⊗ codiscreteSimplex.obj m.unop ⟶ C)
      naturality := fun m m' g => by
        ext x
        rfl }
  naturality n n' f := by
    ext m x
    rfl

/-- Instance, for every presentation: the identity of any bisimplicial set `E₁` over any map
`p : E₁ ⟶ toInfinityTwo N(Fin∗)` is non-unital right-lax symmetric monoidal; no fibrancy of `E₁`
is asked.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isNonUnitalRightLaxTwo_id {E₁ : SimplicialObject SSet.{u}}
    (p : E₁ ⟶ toInfinityTwo finPointedNerve) :
    IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor p p (𝟙 E₁) :=
  ⟨Category.id_comp p, fun _ _ h => by rw [Functor.map_id]; exact h⟩

/-- An example off the fibrant presentations: on the constant bisimplicial set `E`
on the inner horn `Λ[2, 1]`, which is not Joyal–Reedy fibrant
(`isJoyalReedyFibrant_test_horn`), over the map `p : E ⟶ toInfinityTwo N(Fin∗)` through the
vertex `⟨1⟩`, the identity of `E` is non-unital right-lax symmetric monoidal. A definition that
asks Joyal–Reedy fibrancy of `E₁, E₂` fails on this example.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isNonUnitalTwo_id_constHorn :
    ∃ p : (Functor.const SimplexCategoryᵒᵖ).obj (Λ[2, 1] : SSet.{u}) ⟶
        toInfinityTwo finPointedNerve.{u},
      IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor p p (𝟙 _) :=
  ⟨constToInfinityTwoVertex _ _ (vertex 1), isNonUnitalRightLaxTwo_id _⟩

end CategoryTheory.SymmetricMonoidalLax.Sanity

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- In a discrete simplicial set, isomorphic vertices of the homotopy category are equal. -/
theorem eq_of_vertexIso_discrete {S : Type u} {a b : (discreteSSet S) _⦋0⦌}
    (h : (discreteSSet S).VertexIso a b) : a = b := by
  obtain ⟨i⟩ := h
  let G : hoFunctor.obj (discreteSSet S) ⥤ Discrete S :=
    SSet.Truncated.HomotopyCategory.lift (V := (truncation 2).obj (discreteSSet S))
      (fun x => Discrete.mk x)
      (fun {x y} e => eqToHom (by
        have hs : (e.edge : S) = x := e.src_eq
        have ht : (e.edge : S) = y := e.tgt_eq
        exact congr_arg Discrete.mk (hs.symm.trans ht)))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  exact Discrete.eq_of_hom (G.map i.hom)

section Poset

variable (P : Type u) [PartialOrder P]

/-- The nerve of the partially ordered set `P`: its `n`-simplices are the chains
`p₀ ≤ p₁ ≤ … ≤ pₙ`, and simplicial operators act by reindexing. -/
def chains : SSet.{u} where
  obj n := Fin (n.unop.len + 1) →o P
  map g := TypeCat.ofHom fun c => c.comp g.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- An invertible 1-morphism of a partially ordered set is an identity: a chain `p₀ ≤ p₁` with
a two-sided inverse up to isomorphism has `p₀ = p₁`. -/
theorem eq_of_isInvertiblePoint_chains (α : Fin (1 + 1) →o P)
    (h : (levelwiseDiscrete (chains P)).IsInvertiblePoint α) : α 0 = α 1 := by
  obtain ⟨β, σ, τ, x, y, h1, -, h3, -, -, -⟩ := h
  have e1 := eq_of_vertexIso_discrete (S := Fin (1 + 1) →o P) h1
  have e3 := eq_of_vertexIso_discrete (S := Fin (1 + 1) →o P) h3
  let s : Fin (2 + 1) →o P := σ
  let x0 : Fin (0 + 1) →o P := x
  have a0 : s 0 = α 0 := congr_arg (fun c : Fin (1 + 1) →o P => c 0) e1
  have a1 : s 1 = α 1 := congr_arg (fun c : Fin (1 + 1) →o P => c 1) e1
  have b0 : s 0 = x0 0 := congr_arg (fun c : Fin (1 + 1) →o P => c 0) e3
  have b1 : s 2 = x0 0 := congr_arg (fun c : Fin (1 + 1) →o P => c 1) e3
  have m : s 1 ≤ s 2 := s.monotone (by decide)
  rw [← a0, ← a1]
  exact le_antisymm (s.monotone (by decide)) (by rw [b0, ← b1]; exact m)

variable {P}

/-- Concatenation of a chain `c₁` of length `n₁` and a chain `c₂` of length `n₂` whose ends
meet (`c₁ n₁ = c₂ 0`); the constant chain at `c₁ 0` when they do not meet. -/
noncomputable def glueChain {n₁ n₂ : ℕ} (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P) :
    Fin (n₁ + n₂ + 1) →o P :=
  haveI := Classical.propDecidable (c₁ (Fin.last n₁) = c₂ 0)
  if h : c₁ (Fin.last n₁) = c₂ 0 then
    { toFun := fun i => if hi : (i : ℕ) ≤ n₁ then c₁ ⟨i, by omega⟩ else c₂ ⟨i - n₁, by omega⟩
      monotone' := by
        intro i j hij
        have hij' : (i : ℕ) ≤ j := hij
        dsimp only
        split_ifs with h1 h2 h2
        · exact c₁.monotone hij'
        · exact (c₁.monotone (Fin.le_last _)).trans (h ▸ c₂.monotone (Fin.zero_le _))
        · omega
        · exact c₂.monotone (show (i : ℕ) - n₁ ≤ j - n₁ by omega) }
  else OrderHom.const _ (c₁ 0)

/-- The first `n₁ + 1` terms of a chain of length `n₁ + n₂`. -/
def frontChain (n₁ n₂ : ℕ) (c : Fin (n₁ + n₂ + 1) →o P) : Fin (n₁ + 1) →o P :=
  c.comp ⟨Fin.castLE (by omega), fun _ _ h => h⟩

/-- The last `n₂ + 1` terms of a chain of length `n₁ + n₂`. -/
def backChain (n₁ n₂ : ℕ) (c : Fin (n₁ + n₂ + 1) →o P) : Fin (n₂ + 1) →o P :=
  c.comp ⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩

/-- The first `n₁ + 1` terms of a concatenation are those of the first chain. -/
theorem glueChain_apply_of_le {n₁ n₂ : ℕ} (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P)
    (h : c₁ (Fin.last n₁) = c₂ 0) (i : Fin (n₁ + n₂ + 1)) (hi : (i : ℕ) ≤ n₁) :
    glueChain c₁ c₂ i = c₁ ⟨i, by omega⟩ := by
  rw [glueChain, dif_pos h]
  exact dif_pos hi

/-- The later terms of a concatenation are those of the second chain. -/
theorem glueChain_apply_of_lt {n₁ n₂ : ℕ} (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P)
    (h : c₁ (Fin.last n₁) = c₂ 0) (i : Fin (n₁ + n₂ + 1)) (hi : n₁ < (i : ℕ)) :
    glueChain c₁ c₂ i = c₂ ⟨i - n₁, by omega⟩ := by
  rw [glueChain, dif_pos h]
  exact dif_neg (by omega)

/-- A chain is the concatenation of its front and its back. -/
theorem glueChain_front_back (n₁ n₂ : ℕ) (c : Fin (n₁ + n₂ + 1) →o P) :
    glueChain (frontChain n₁ n₂ c) (backChain n₁ n₂ c) = c := by
  have h : frontChain n₁ n₂ c (Fin.last n₁) = backChain n₁ n₂ c 0 :=
    congr_arg c (Fin.ext rfl)
  ext i
  by_cases hi : (i : ℕ) ≤ n₁
  · rw [glueChain_apply_of_le _ _ h i hi]
    exact congr_arg c (Fin.ext rfl)
  · rw [glueChain_apply_of_lt _ _ h i (by omega)]
    exact congr_arg c (Fin.ext (show n₁ + ((i : ℕ) - n₁) = i by omega))

/-- The front of a concatenation of chains whose ends meet is the first chain. -/
theorem frontChain_glueChain {n₁ n₂ : ℕ} (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P)
    (h : c₁ (Fin.last n₁) = c₂ 0) : frontChain n₁ n₂ (glueChain c₁ c₂) = c₁ := by
  ext i
  exact (glueChain_apply_of_le c₁ c₂ h (Fin.castLE (by omega) i) (show (i : ℕ) ≤ n₁ by omega)).trans
    (congr_arg c₁ (Fin.ext rfl))

/-- The back of a concatenation of chains whose ends meet is the second chain. -/
theorem backChain_glueChain {n₁ n₂ : ℕ} (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P)
    (h : c₁ (Fin.last n₁) = c₂ 0) : backChain n₁ n₂ (glueChain c₁ c₂) = c₂ := by
  ext i
  by_cases hi : (i : ℕ) = 0
  · refine (glueChain_apply_of_le c₁ c₂ h (Fin.natAdd n₁ i)
      (show n₁ + (i : ℕ) ≤ n₁ by omega)).trans ?_
    have hi' : i = 0 := Fin.ext (by simpa using hi)
    subst hi'
    exact (congr_arg c₁ (Fin.ext (by simp))).trans h
  · exact (glueChain_apply_of_lt c₁ c₂ h (Fin.natAdd n₁ i)
      (show n₁ < n₁ + (i : ℕ) by omega)).trans
        (congr_arg c₂ (Fin.ext (show n₁ + (i : ℕ) - n₁ = i by omega)))

variable (P)

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- The Segal condition for a partially ordered set: a chain of length `n₁ + n₂` is a chain of
length `n₁` followed by a chain of length `n₂` starting where the first ends, so the Segal map
into the comma object is an isomorphism. -/
theorem segal_posetTwo (n₁ n₂ : ℕ) :
    ∃ s : (levelwiseDiscrete (chains P)) _⦋n₁ + n₂⦌ ⟶ SSet.comma
        ((levelwiseDiscrete (chains P)).map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op)
          ((levelwiseDiscrete (chains P)).map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op),
      s ≫ SSet.comma.toProd _ _ = lift
        ((levelwiseDiscrete (chains P)).map
          (SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
          Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))).op)
        ((levelwiseDiscrete (chains P)).map (SimplexCategory.mkHom
          (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
            Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))).op) ∧
      s ≫ SSet.comma.toArrow _ _ =
        (levelwiseDiscrete (chains P)).map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫
          ((levelwiseDiscrete (chains P)) _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _ ∧
      SSet.IsCategoricalEquivalence s := by
  let E := levelwiseDiscrete (chains P)
  let p := E.map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op
  let q := E.map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op
  let front := E.map (SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
          Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))).op
  let back := E.map (SimplexCategory.mkHom
          (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
            Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))).op
  let mid := E.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌ (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op
  have hfp : front ≫ p = mid := by
    ext m x
    rfl
  have hbq : back ≫ q = mid := by
    ext m x
    rfl
  let S0 : Type u := Fin (0 + 1) →o P
  let cp : E _⦋0⦌ ⟶ sHom Δ[1] (E _⦋0⦌) := (E _⦋0⦌).toEHomStdSimplexZero ≫
    eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _
  have cp_ev (i : Fin 2) : cp ≫ (E _⦋0⦌).evVertex i = (E _⦋0⦌).toEHomStdSimplexZero :=
    constPath_evVertex S0 i
  have cancel_ev {W : SSet.{u}} {f g : W ⟶ sHom Δ[1] (E _⦋0⦌)}
      (h : f ≫ (E _⦋0⦌).evVertex 0 = g ≫ (E _⦋0⦌).evVertex 0) : f = g :=
    cancel_evVertex_zero_discrete (S := S0) h
  have cancel_pt {W : SSet.{u}} {f g : W ⟶ E _⦋0⦌}
      (h : f ≫ (E _⦋0⦌).toEHomStdSimplexZero = g ≫ (E _⦋0⦌).toEHomStdSimplexZero) : f = g :=
    cancel_toEHomStdSimplexZero h
  let s : E _⦋n₁ + n₂⦌ ⟶ SSet.comma p q :=
    pullback.lift (mid ≫ cp) (lift front back) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
        rw [cp_ev, ← hfp, Category.assoc]
      · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
        rw [cp_ev, ← hbq, Category.assoc])
  have s_toProd : s ≫ SSet.comma.toProd p q = lift front back := pullback.lift_snd _ _ _
  have s_toArrow : s ≫ SSet.comma.toArrow p q = mid ≫ cp := pullback.lift_fst _ _ _
  obtain ⟨c0, c1⟩ := comma_toArrow_evVertex p q
  have c1' : SSet.comma.toArrow p q ≫ (E _⦋0⦌).evVertex 1 =
      SSet.comma.toArrow p q ≫ (E _⦋0⦌).evVertex 0 :=
    comp_evVertex_discrete (S := S0) (SSet.comma.toArrow p q) 1
  have hmatch : SSet.comma.toProd p q ≫ fst _ _ ≫ p = SSet.comma.toProd p q ≫ snd _ _ ≫ q :=
    cancel_pt (by simpa only [Category.assoc] using c0.symm.trans (c1'.symm.trans c1))
  have hmatch' (m : SimplexCategoryᵒᵖ) (x : (SSet.comma p q).obj m)
      (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P)
      (hx : (SSet.comma.toProd p q).app m x = (c₁, c₂)) : c₁ (Fin.last n₁) = c₂ 0 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hmatch m) x
    have h' : (p.app m ((SSet.comma.toProd p q).app m x).1 : S0) =
        q.app m ((SSet.comma.toProd p q).app m x).2 := h
    rw [hx] at h'
    exact congr_arg (fun c : S0 => c 0) h'
  let glue : E _⦋n₁⦌ ⊗ E _⦋n₂⦌ ⟶ E _⦋n₁ + n₂⦌ :=
    { app := fun _ => TypeCat.ofHom fun x => glueChain x.1 x.2
      naturality := fun _ _ _ => rfl }
  have hsi : IsIso s := by
    refine ⟨⟨SSet.comma.toProd p q ≫ glue, ?_, ?_⟩⟩
    · rw [← Category.assoc, s_toProd]
      ext m x
      exact glueChain_front_back n₁ n₂ x
    · have key1 : SSet.comma.toProd p q ≫ glue ≫ mid = SSet.comma.toProd p q ≫ fst _ _ ≫ p := by
        ext m x
        obtain ⟨c₁, c₂, hx⟩ : ∃ (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P),
            (SSet.comma.toProd p q).app m x = (c₁, c₂) := ⟨_, _, rfl⟩
        have hm := hmatch' m x c₁ c₂ hx
        change (mid.app m (glueChain ((SSet.comma.toProd p q).app m x).1
          ((SSet.comma.toProd p q).app m x).2) : S0) = p.app m ((SSet.comma.toProd p q).app m x).1
        rw [hx]
        refine OrderHom.ext _ _ (funext fun j => ?_)
        exact (glueChain_apply_of_le c₁ c₂ hm (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))
          (show n₁ + ((0 : Fin (n₂ + 1)) : ℕ) ≤ n₁ by simp)).trans
          (congr_arg c₁ (Fin.ext (by simp)))
      apply comma_hom_ext
      · apply cancel_ev
        have e1 : ((SSet.comma.toProd p q ≫ glue) ≫ s) ≫ SSet.comma.toArrow p q =
            (SSet.comma.toProd p q ≫ glue) ≫ mid ≫ cp := by
          rw [Category.assoc, s_toArrow]
        rw [e1, Category.id_comp, c0]
        simp only [Category.assoc]
        rw [cp_ev, reassoc_of% key1]
      · rw [Category.assoc, s_toProd, Category.id_comp]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, lift_fst]
          ext m x
          obtain ⟨c₁, c₂, hx⟩ : ∃ (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P),
              (SSet.comma.toProd p q).app m x = (c₁, c₂) := ⟨_, _, rfl⟩
          have hm := hmatch' m x c₁ c₂ hx
          change frontChain n₁ n₂ (glueChain ((SSet.comma.toProd p q).app m x).1
              ((SSet.comma.toProd p q).app m x).2) = ((SSet.comma.toProd p q).app m x).1
          rw [hx]
          exact frontChain_glueChain c₁ c₂ hm
        · rw [Category.assoc, Category.assoc, lift_snd]
          ext m x
          obtain ⟨c₁, c₂, hx⟩ : ∃ (c₁ : Fin (n₁ + 1) →o P) (c₂ : Fin (n₂ + 1) →o P),
              (SSet.comma.toProd p q).app m x = (c₁, c₂) := ⟨_, _, rfl⟩
          have hm := hmatch' m x c₁ c₂ hx
          change backChain n₁ n₂ (glueChain ((SSet.comma.toProd p q).app m x).1
              ((SSet.comma.toProd p q).app m x).2) = ((SSet.comma.toProd p q).app m x).2
          rw [hx]
          exact backChain_glueChain c₁ c₂ hm
  exact ⟨s, s_toProd, s_toArrow, isCategoricalEquivalence_of_isIso s⟩

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- Completeness for a partially ordered set: the invertible 1-morphisms are the identities, so
the degeneracy from the objects onto them is an isomorphism. -/
theorem complete_posetTwo :
    ∃ g : (levelwiseDiscrete (chains P)) _⦋0⦌ ⟶
        (levelwiseDiscrete (chains P)).invertibleOneMorphisms.toSSet,
      g ≫ (levelwiseDiscrete (chains P)).invertibleOneMorphisms.ι =
        (levelwiseDiscrete (chains P)).σ 0 ∧ SSet.IsCategoricalEquivalence g := by
  let E := levelwiseDiscrete (chains P)
  have hmem (U : SimplexCategoryᵒᵖ) (x : Fin (0 + 1) →o P) :
      (E.σ 0).app U x ∈ E.invertibleOneMorphisms.obj U := by
    intro f
    exact ⟨isInvertiblePoint_σ E x, isInvertibleEdge_σ (discreteSSet (Fin (1 + 1) →o P)) _⟩
  let g : E _⦋0⦌ ⟶ E.invertibleOneMorphisms.toSSet :=
    SSet.Subcomplex.lift (E.σ 0) (by rintro U _ ⟨x, rfl⟩; exact hmem U x)
  have hg : g ≫ E.invertibleOneMorphisms.ι = E.σ 0 := SSet.Subcomplex.lift_ι _ _
  have hδσ : E.σ (0 : Fin 1) ≫ E.δ (1 : Fin 2) = 𝟙 (E _⦋0⦌) :=
    E.δ_comp_σ_succ' (n := 0) (j := 1) (i := 0) rfl
  have : IsIso g := by
    refine ⟨E.invertibleOneMorphisms.ι ≫ E.δ 1, ?_, ?_⟩
    · rw [← Category.assoc, hg, hδσ]
    · apply (cancel_mono E.invertibleOneMorphisms.ι).1
      rw [Category.assoc, Category.assoc, hg, Category.id_comp]
      ext U ⟨α, hα⟩
      have h := eq_of_isInvertiblePoint_chains P α
        (hα (SimplexCategory.const ⦋1⦌ U.unop 0)).1
      let a : Fin (1 + 1) →o P := α
      change ((a.comp (SimplexCategory.δ (1 : Fin 2)).toOrderHom).comp
        (SimplexCategory.σ (0 : Fin 1)).toOrderHom : Fin (1 + 1) →o P) = a
      refine OrderHom.ext _ _ (funext fun j => ?_)
      fin_cases j
      · rfl
      · exact h
  exact ⟨g, hg, isCategoricalEquivalence_of_isIso g⟩

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- A partially ordered set `P` is an (∞,2)-category: the bisimplicial set whose `n`-th row is
the discrete simplicial set on the chains `p₀ ≤ … ≤ pₙ` satisfies the Segal and completeness
conditions. Its 1-morphisms are the relations `p ≤ q`, which are not invertible unless
`p = q`. -/
theorem isInfinityTwoCategory_levelwiseDiscrete_chains :
    (levelwiseDiscrete (chains P)).IsInfinityTwoCategory :=
  { quasicategory := fun n =>
      inferInstanceAs (discreteSSet ((chains P).obj n)).Quasicategory
    kanComplex_zero := kanComplex_discreteSSet _
    segal := segal_posetTwo P
    complete := complete_posetTwo P }

end Poset

section OrderedMonoid

variable (Q : Type u) [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- The action of a pointed map on tuples of an ordered commutative monoid is monotone. -/
theorem gammaMap_mono {a b : FinPointed} (f : a ⟶ b) : Monotone (gammaMap Q f) := by
  intro x y hxy j
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact hxy i
  · exact le_rfl

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- Segal's Γ-object of an ordered commutative monoid `Q`, as categories: `⟨n⟩ ↦ N(Qⁿ)`, the
nerve of the product order, a pointed map acting on chains termwise by `gammaMap`. -/
def chainsGamma : FinPointed ⥤ SSet.{u} where
  obj a := chains (Fin a → Q)
  map {a b} f :=
    { app := fun n => TypeCat.ofHom fun c =>
        (⟨gammaMap Q f, gammaMap_mono Q f⟩ : (Fin a → Q) →o (Fin b → Q)).comp c
      naturality := fun _ _ _ => rfl }
  map_id a := by
    ext n c
    exact OrderHom.ext _ _ (funext fun j => gammaMap_id Q a _)
  map_comp f g := by
    ext n c
    exact OrderHom.ext _ _ (funext fun j => gammaMap_comp Q f g _)

/-- The Γ-object `⟨n⟩ ↦ Qⁿ` of an ordered commutative monoid in bisimplicial sets: the `m`-th
row of the level `⟨n⟩` is the discrete simplicial set on the chains of length `m` in `Qⁿ`. -/
def orderedGammaObject : GammaObject (SimplicialObject SSet.{u}) :=
  chainsGamma Q ⋙ (SimplicialObject.whiskering (Type u) SSet.{u}).obj
    (Functor.const SimplexCategoryᵒᵖ)

/-- The level `⟨a⟩` of `orderedGammaObject Q` is the levelwise discrete bisimplicial
set on the nerve of `Qᵃ`. -/
theorem orderedGammaObject_obj (a : FinPointed) :
    (orderedGammaObject Q).obj a = levelwiseDiscrete (chains (Fin a → Q)) := rfl

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- The fan `Qⁿ → Q` (components `ρⁱ`) is a product in bisimplicial sets: a chain in `Qⁿ` is
an `n`-tuple of chains in `Q`. -/
def isLimitOrderedFan (n : ℕ) :
    IsLimit (Fan.mk ((orderedGammaObject Q).obj (of n))
      fun i => (orderedGammaObject Q).map (proj n i)) :=
  evaluationJointlyReflectsLimits _ fun k => evaluationJointlyReflectsLimits _ fun _ =>
    { lift := fun s => TypeCat.ofHom fun y =>
        (⟨fun j i => (show Fin (k.unop.len + 1) →o (Fin 1 → Q) from s.π.app ⟨i⟩ y) j 0,
          fun j j' h i =>
            (show Fin (k.unop.len + 1) →o (Fin 1 → Q) from s.π.app ⟨i⟩ y).monotone h 0⟩ :
          Fin (k.unop.len + 1) →o (Fin n → Q))
      fac := by
        rintro s ⟨i⟩
        ext y
        refine OrderHom.ext _ _ (funext fun j => funext fun t => ?_)
        exact (gammaMap_proj Q n i _ t).trans
          (congrArg ((show Fin (k.unop.len + 1) →o (Fin 1 → Q) from s.π.app ⟨i⟩ y) j)
            (Subsingleton.elim 0 t))
      uniq := by
        intro s m hm
        ext y
        refine OrderHom.ext _ _ (funext fun j => funext fun i => ?_)
        have := congr_fun (congr_fun (congr_arg
          (fun c : Fin (k.unop.len + 1) →o (Fin 1 → Q) => (c : Fin (k.unop.len + 1) → Fin 1 → Q))
          (ConcreteCategory.congr_hom (hm ⟨i⟩) y)) j) 0
        exact (gammaMap_proj Q n i _ 0).symm.trans this }

/-- The Segal maps of `⟨n⟩ ↦ Qⁿ` are isomorphisms. -/
theorem isIso_orderedGammaSegalMap (n : ℕ) : IsIso ((orderedGammaObject Q).segalMap n) := by
  have e : (orderedGammaObject Q).segalMap n =
      ((isLimitOrderedFan Q n).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply limit.hom_ext
    rintro ⟨i⟩
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
  rw [e]
  infer_instance

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- An ordered commutative monoid `Q` as a symmetric monoidal (∞,2)-category: a symmetric
monoidal category whose objects are the elements of `Q`, with a single 1-morphism `p ⟶ q`
exactly when `p ≤ q` and only identity 2-morphisms; the tensor product is the addition. -/
def ofOrderedAddCommMonoid : SymmetricMonoidalInfinityTwoCategory.{u} where
  toGammaObject := orderedGammaObject Q
  isInfinityTwoCategory n := isInfinityTwoCategory_levelwiseDiscrete_chains (Fin n → Q)
  segal n k := by
    have := isIso_orderedGammaSegalMap Q n
    exact isCategoricalEquivalence_of_isIso _

/-- The object of `ofOrderedAddCommMonoid Q` given by an element `p` of `Q`. -/
def orderedObj (p : Q) : (((ofOrderedAddCommMonoid Q).toGammaObject.obj (of 1)) _⦋0⦌) _⦋0⦌ :=
  (OrderHom.const (Fin (0 + 1)) (fun _ : Fin 1 => p) : Fin (0 + 1) →o (Fin 1 → Q))

/-- The 1-morphisms of `ofOrderedAddCommMonoid Q` are the order relations of `Q`: there is a
1-morphism with source `p` and target `q` exactly when `p ≤ q`. -/
theorem exists_oneMorphism_ofOrderedAddCommMonoid_iff (p q : Q) :
    (∃ α : (((ofOrderedAddCommMonoid Q).toGammaObject.obj (of 1)) _⦋1⦌) _⦋0⦌,
      (((ofOrderedAddCommMonoid Q).toGammaObject.obj (of 1)).δ 1).app _ α = orderedObj Q p ∧
      (((ofOrderedAddCommMonoid Q).toGammaObject.obj (of 1)).δ 0).app _ α = orderedObj Q q) ↔
      p ≤ q := by
  constructor
  · rintro ⟨α, h1, h0⟩
    let a : Fin (1 + 1) →o (Fin 1 → Q) := α
    have e1 : a 0 0 = p := congr_fun (congr_arg
      (fun c : Fin (0 + 1) →o (Fin 1 → Q) => c 0) h1) 0
    have e0 : a 1 0 = q := congr_fun (congr_arg
      (fun c : Fin (0 + 1) →o (Fin 1 → Q) => c 0) h0) 0
    rw [← e1, ← e0]
    exact a.monotone (show (0 : Fin 2) ≤ 1 by decide) 0
  · intro h
    refine ⟨(⟨fun j _ => if j = 0 then p else q, ?_⟩ : Fin (1 + 1) →o (Fin 1 → Q)), ?_, ?_⟩
    · intro j j' hj _
      dsimp only
      split_ifs with h0 h1 h1
      · exact le_rfl
      · exact h
      · subst h1
        exact absurd (le_antisymm hj (Fin.zero_le _)) h0
      · exact le_rfl
    · refine OrderHom.ext _ _ (funext fun j => funext fun _ => ?_)
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · refine OrderHom.ext _ _ (funext fun j => funext fun _ => ?_)
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- A 1-morphism `p ≤ q` of `ofOrderedAddCommMonoid Q` is invertible only if `p = q`. -/
theorem eq_of_isInvertiblePoint_ofOrderedAddCommMonoid
    (α : Fin (1 + 1) →o (Fin 1 → Q))
    (h : ((ofOrderedAddCommMonoid Q).toGammaObject.obj (of 1)).IsInvertiblePoint α) :
    α 0 = α 1 :=
  eq_of_isInvertiblePoint_chains (Fin 1 → Q) α h

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- The tensor product `⟨2⟩ → ⟨1⟩` of `ofOrderedAddCommMonoid Q` is the addition of `Q`, on
objects (`m = 0`), on 1-morphisms (`m = 1`) and on chains of any length. -/
theorem ofOrderedAddCommMonoid_fold {m : ℕ} (c : Fin (m + 1) →o (Fin 2 → Q)) :
    (((ofOrderedAddCommMonoid Q).toGammaObject.map (fold 2)).app (op ⦋m⦌)).app (op ⦋0⦌) c =
      (⟨fun j _ => c j 0 + c j 1, fun _ _ h _ =>
        add_le_add (c.monotone h 0) (c.monotone h 1)⟩ : Fin (m + 1) →o (Fin 1 → Q)) := by
  refine OrderHom.ext _ _ (funext fun j => funext fun t => ?_)
  obtain rfl : t = 0 := Subsingleton.elim _ _
  change gammaMap Q (fold 2) (c j) 0 = c j 0 + c j 1
  simp [gammaMap, fold, ofPartial, Fin.sum_univ_two]

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- The unit `⟨0⟩ → ⟨1⟩` of `ofOrderedAddCommMonoid Q` is the zero of `Q`. -/
theorem ofOrderedAddCommMonoid_unit (f : of 0 ⟶ of 1) (c : Fin (0 + 1) →o (Fin 0 → Q)) :
    (((ofOrderedAddCommMonoid Q).toGammaObject.map f).app (op ⦋0⦌)).app (op ⦋0⦌) c =
      orderedObj Q 0 := by
  refine OrderHom.ext _ _ (funext fun j => funext fun t => ?_)
  change gammaMap Q f (c j) t = 0
  simp [gammaMap]

end OrderedMonoid

/-- The ordered commutative monoid `(ℕ, ≤, +, 0)` as a symmetric monoidal
(∞,2)-category. It is a symmetric monoidal category in the ordinary sense, with a 1-morphism
`p ⟶ q` exactly when `p ≤ q`; none of them is invertible unless `p = q`. -/
def natOrderedSymmetricMonoidal : SymmetricMonoidalInfinityTwoCategory.{0} :=
  ofOrderedAddCommMonoid ℕ

/-- In the model `(ℕ, ≤, +)` there is a 1-morphism from `0` to `1` and none from `1` to `0`. -/
theorem natOrderedSymmetricMonoidal_oneMorphism :
    (∃ α : ((natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)) _⦋1⦌) _⦋0⦌,
      ((natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)).δ 1).app _ α = orderedObj ℕ 0 ∧
      ((natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)).δ 0).app _ α = orderedObj ℕ 1) ∧
    ¬ ∃ α : ((natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)) _⦋1⦌) _⦋0⦌,
      ((natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)).δ 1).app _ α = orderedObj ℕ 1 ∧
      ((natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)).δ 0).app _ α = orderedObj ℕ 0 :=
  ⟨(exists_oneMorphism_ofOrderedAddCommMonoid_iff ℕ 0 1).2 zero_le_one,
    fun h => absurd ((exists_oneMorphism_ofOrderedAddCommMonoid_iff ℕ 1 0).1 h) (by decide)⟩

/-- In the model `(ℕ, ≤, +)` the 1-morphism `0 ≤ 1` is not invertible: a symmetric monoidal
(∞,2)-category need not be a groupoid. -/
theorem natOrderedSymmetricMonoidal_not_isInvertiblePoint :
    ¬ (natOrderedSymmetricMonoidal.toGammaObject.obj (of 1)).IsInvertiblePoint
      (⟨fun j _ => (j : ℕ), fun _ _ h _ => h⟩ : Fin (1 + 1) →o (Fin 1 → ℕ)) := fun h =>
  absurd (congr_fun (eq_of_isInvertiblePoint_ofOrderedAddCommMonoid ℕ _ h) 0) (by decide)

/-- In the model `(ℕ, ≤, +)` the tensor product of the 1-morphisms `1 ≤ 4` and `2 ≤ 3` is
the 1-morphism `3 ≤ 7`. -/
theorem natOrderedSymmetricMonoidal_fold :
    ((natOrderedSymmetricMonoidal.toGammaObject.map (fold 2)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (⟨![![1, 2], ![4, 3]], by
          intro j j' h i
          fin_cases j <;> fin_cases j' <;> fin_cases i <;>
            first | decide | exact absurd h (by decide)⟩ : Fin (1 + 1) →o (Fin 2 → ℕ)) =
      (⟨![fun _ => 3, fun _ => 7], by
          intro j j' h i
          fin_cases j <;> fin_cases j' <;> fin_cases i <;>
            first | decide | exact absurd h (by decide)⟩ : Fin (1 + 1) →o (Fin 1 → ℕ)) :=
  (ofOrderedAddCommMonoid_fold ℕ _).trans
    (OrderHom.ext _ _ (funext fun j => funext fun _ => by fin_cases j <;> rfl))

/-- Evaluation of `Y^{Δ⁰}` at the point of `Δ⁰`. -/
noncomputable def evPoint (Y : SSet.{u}) : sHom Δ[0] Y ⟶ Y where
  app n := TypeCat.ofHom fun v =>
    (v : Δ[0].HomObj Y (coyoneda.obj (op n))).app n (𝟙 _) (stdSimplex.const 0 0 n)
  naturality n m g := by
    ext v
    have := ConcreteCategory.congr_hom
      ((v : Δ[0].HomObj Y (coyoneda.obj (op n))).naturality g (𝟙 _)) (stdSimplex.const 0 0 n)
    exact this

/-- Evaluating the constant map at a simplex gives the simplex back. -/
theorem toEHomStdSimplexZero_evPoint (Y : SSet.{u}) :
    Y.toEHomStdSimplexZero ≫ evPoint Y = 𝟙 Y := by
  ext n y
  change Y.map (𝟙 n) y = y
  simp

/-- The inclusion of constant maps `Y ⟶ Y^{Δ⁰}` is natural in `Y`. -/
theorem toEHomStdSimplexZero_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    X.toEHomStdSimplexZero ≫ eHomWhiskerLeft SSet Δ[0] f = f ≫ Y.toEHomStdSimplexZero := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  exact ConcreteCategory.congr_hom (f.naturality g) x

/-- A labelling of the vertices of `X` in a preorder that is monotone along every edge induces a
functor from the homotopy category of `X` to the preorder. -/
noncomputable def hoLabel (X : SSet.{u}) {P : Type*} [Preorder P] (ℓ : X _⦋0⦌ → P)
    (hℓ : ∀ e : X _⦋1⦌, ℓ (X.δ 1 e) ≤ ℓ (X.δ 0 e)) : hoFunctor.obj X ⥤ P :=
  SSet.Truncated.HomotopyCategory.lift (V := (truncation 2).obj X) ℓ
    (fun {x y} e => homOfLE (by
      have h := hℓ e.edge
      have hs : X.δ 1 e.edge = x := e.src_eq
      have ht : X.δ 0 e.edge = y := e.tgt_eq
      rwa [hs, ht] at h))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)

/-- On objects `hoLabel` is the labelling. -/
theorem hoLabel_obj (X : SSet.{u}) {P : Type*} [Preorder P] (ℓ : X _⦋0⦌ → P)
    (hℓ : ∀ e : X _⦋1⦌, ℓ (X.δ 1 e) ≤ ℓ (X.δ 0 e)) (x : X _⦋0⦌) :
    (hoLabel X ℓ hℓ).obj (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x) =
      ℓ x := rfl

/-- A categorical equivalence cannot identify two vertices that a labelling monotone along
edges separates: if `f a = f b` then the labels of `a` and `b` are comparable both ways. -/
theorem le_of_isCategoricalEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) {P : Type*} [Preorder P] (ℓ : X _⦋0⦌ → P)
    (hℓ : ∀ e : X _⦋1⦌, ℓ (X.δ 1 e) ≤ ℓ (X.δ 0 e)) {a b : X _⦋0⦌}
    (h : f.app _ a = f.app _ b) : ℓ a ≤ ℓ b := by
  have : (hoEHomMap Δ[0] f).IsEquivalence := hf Δ[0]
  let ℓ' : (sHom Δ[0] X) _⦋0⦌ → P := fun v => ℓ ((evPoint X).app _ v)
  have hℓ' : ∀ e : (sHom Δ[0] X) _⦋1⦌,
      ℓ' ((sHom Δ[0] X).δ 1 e) ≤ ℓ' ((sHom Δ[0] X).δ 0 e) := by
    intro e
    have h1 : (evPoint X).app _ ((sHom Δ[0] X).δ 1 e) = X.δ 1 ((evPoint X).app _ e) :=
      ConcreteCategory.congr_hom ((evPoint X).naturality (SimplexCategory.δ 1).op) e
    have h0 : (evPoint X).app _ ((sHom Δ[0] X).δ 0 e) = X.δ 0 ((evPoint X).app _ e) :=
      ConcreteCategory.congr_hom ((evPoint X).naturality (SimplexCategory.δ 0).op) e
    change ℓ _ ≤ ℓ _
    rw [h1, h0]
    exact hℓ _
  let G := hoLabel (sHom Δ[0] X) ℓ' hℓ'
  let A : hoFunctor.obj (sHom Δ[0] X) :=
    SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Δ[0] X))
      (X.toEHomStdSimplexZero.app _ a)
  let B : hoFunctor.obj (sHom Δ[0] X) :=
    SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Δ[0] X))
      (X.toEHomStdSimplexZero.app _ b)
  have key (x : X _⦋0⦌) : (eHomWhiskerLeft SSet Δ[0] f).app _ (X.toEHomStdSimplexZero.app _ x) =
      Y.toEHomStdSimplexZero.app _ (f.app _ x) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (toEHomStdSimplexZero_naturality f) (op ⦋0⦌)) x
  have hAB : (hoEHomMap Δ[0] f).obj A = (hoEHomMap Δ[0] f).obj B := by
    change SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Δ[0] Y)) _ =
      SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Δ[0] Y)) _
    congr 1
    exact (key a).trans ((congr_arg _ h).trans (key b).symm)
  let i : A ≅ B := (hoEHomMap Δ[0] f).preimageIso (eqToIso hAB)
  have hle := leOfHom (G.map i.hom)
  have ev (x : X _⦋0⦌) : (evPoint X).app _ (X.toEHomStdSimplexZero.app _ x) = x :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (toEHomStdSimplexZero_evPoint X) (op ⦋0⦌)) x
  have hA : G.obj A = ℓ a := (hoLabel_obj _ ℓ' hℓ' _).trans (congr_arg ℓ (ev a))
  have hB : G.obj B = ℓ b := (hoLabel_obj _ ℓ' hℓ' _).trans (congr_arg ℓ (ev b))
  rwa [hA, hB] at hle

/-- Along every edge of `Δ[1]` the index of the vertex does not decrease. -/
theorem stdSimplexOne_index_le (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 e) ≤
      stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 e) :=
  (stdSimplex.objEquiv e).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)

/-- No map from `Δ[1]` to a simplicial set with at most one vertex is a categorical
equivalence: the arrow category is not equivalent to a point, although `Δ[1]` is contractible. -/
theorem not_isCategoricalEquivalence_stdSimplexOne {Y : SSet.{u}} (f : Δ[1] ⟶ Y)
    (hY : Subsingleton (Y _⦋0⦌)) : ¬ IsCategoricalEquivalence f := fun hf => by
  have h := le_of_isCategoricalEquivalence hf (fun v => stdSimplex.obj₀Equiv v)
    stdSimplexOne_index_le (a := stdSimplex.obj₀Equiv.symm 1) (b := stdSimplex.obj₀Equiv.symm 0)
    (Subsingleton.elim _ _)
  simp only [Equiv.apply_symm_apply] at h
  exact absurd h (by decide)

/-- The constant Γ-object at the constant bisimplicial set on the arrow `Δ[1]`. -/
def constArrowGamma : GammaObject (SimplicialObject SSet.{u}) :=
  (Functor.const FinPointed).obj ((Functor.const SimplexCategoryᵒᵖ).obj Δ[1])

/-- The empty product of bisimplicial sets has at most one vertex in each row. -/
theorem subsingleton_emptyProduct (E : SimplicialObject SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((∏ᶜ fun _ : Fin 0 => E).obj k) _⦋0⦌) := by
  have hT : IsTerminal (∏ᶜ fun _ : Fin 0 => E) :=
    IsTerminal.ofUniqueHom (fun X => Pi.lift fun i => i.elim0)
      (fun X m => limit.hom_ext fun ⟨i⟩ => i.elim0)
  have h1 : IsTerminal ((∏ᶜ fun _ : Fin 0 => E).obj k) :=
    hT.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj k) _
  have h2 : IsTerminal (((∏ᶜ fun _ : Fin 0 => E).obj k).obj (op ⦋0⦌)) :=
    h1.isTerminalObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) _
  refine ⟨fun a b => ?_⟩
  have := h2.hom_ext (TypeCat.ofHom fun _ : PUnit.{u + 1} => a) (TypeCat.ofHom fun _ => b)
  exact ConcreteCategory.congr_hom this PUnit.unit

/-- Non-example: in the constant Γ-object at the arrow `Δ[1]` the Segal map for `n = 0`,
`Δ[1] ⟶ ∗`, is not a categorical equivalence in any row. -/
theorem not_isCategoricalEquivalence_segalMap_constArrowGamma (k : SimplexCategoryᵒᵖ) :
    ¬ IsCategoricalEquivalence ((constArrowGamma.{u}.segalMap 0).app k) :=
  not_isCategoricalEquivalence_stdSimplexOne _ (subsingleton_emptyProduct _ k)

/-- The contraction `Δ[1] × Δ[1] ⟶ Δ[1]`, `(s, t) ↦ min s t`, of the arrow onto its vertex `0`. -/
def minArrow : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app n := TypeCat.ofHom fun x => stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i => min (stdSimplex.objEquiv x.1 i) (stdSimplex.objEquiv x.2 i), fun i j h =>
      min_le_min ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality n m g := by
    ext x
    rfl

/-- Contrast with `not_isCategoricalEquivalence_segalMap_constArrowGamma`: the same Segal map
`Δ[1] ⟶ ∗` is a simplicial homotopy equivalence (it has a section `g`, and `min` is a homotopy
from the constant map at the vertex `0` to the identity of `Δ[1]`), hence a weak homotopy
equivalence and a bijection on components. So the Segal clause of a symmetric monoidal
(∞,2)-category asks for an equivalence of (∞,2)-categories, not of underlying spaces. -/
theorem exists_homotopyInverse_segalMap_constArrowGamma (k : SimplexCategoryᵒᵖ) :
    ∃ (g : (∏ᶜ fun _ : Fin 0 => constArrowGamma.{u}.obj (of 1)).obj k ⟶ Δ[1])
      (H : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1]),
      g ≫ (constArrowGamma.{u}.segalMap 0).app k = 𝟙 _ ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H =
        (constArrowGamma.{u}.segalMap 0).app k ≫ g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ H = 𝟙 Δ[1] := by
  have hT : IsTerminal (∏ᶜ fun _ : Fin 0 => constArrowGamma.{u}.obj (of 1)) :=
    IsTerminal.ofUniqueHom (fun X => Pi.lift fun i => i.elim0)
      (fun X m => limit.hom_ext fun ⟨i⟩ => i.elim0)
  have h1 : IsTerminal ((∏ᶜ fun _ : Fin 0 => constArrowGamma.{u}.obj (of 1)).obj k) :=
    hT.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj k) _
  refine ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), minArrow, h1.hom_ext _ _, ?_, ?_⟩
  · ext n x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    change min (0 : Fin 2) _ = 0
    exact min_eq_left (Fin.zero_le _)
  · ext n x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    change min (1 : Fin 2) (stdSimplex.objEquiv x i) = stdSimplex.objEquiv x i
    exact min_eq_right (Fin.le_last _)

/-- Non-example: no symmetric monoidal (∞,2)-category has the constant Γ-object at the arrow
`Δ[1]` as its underlying Γ-object. -/
theorem not_exists_toGammaObject_eq_constArrowGamma :
    ¬ ∃ S : SymmetricMonoidalInfinityTwoCategory.{u}, S.toGammaObject = constArrowGamma := by
  rintro ⟨S, hS⟩
  have := S.segal 0 (op ⦋0⦌)
  rw [hS] at this
  exact not_isCategoricalEquivalence_segalMap_constArrowGamma _ this

/-- The constant Γ-object at the (∞,2)-category of the partially ordered set `P`. -/
def constPosetGamma (P : Type u) [PartialOrder P] : GammaObject (SimplicialObject SSet.{u}) :=
  (Functor.const FinPointed).obj (levelwiseDiscrete (chains P))

/-- In the constant Γ-object at a partially ordered set with two distinct elements the Segal
map for `n = 0`, `P ⟶ ∗`, is not a categorical equivalence in any row. -/
theorem not_isCategoricalEquivalence_segalMap_constPosetGamma (P : Type u) [PartialOrder P]
    {p q : P} (h : p ≠ q) (k : SimplexCategoryᵒᵖ) :
    ¬ IsCategoricalEquivalence (((constPosetGamma P).segalMap 0).app k) := fun hf => by
  have := subsingleton_emptyProduct ((constPosetGamma P).obj (of 1)) k
  have key (a b : Fin (k.unop.len + 1) →o P) : a 0 ≤ b 0 :=
    le_of_isCategoricalEquivalence hf (fun c : Fin (k.unop.len + 1) →o P => c 0)
      (fun _ => le_rfl) (a := a) (b := b) (Subsingleton.elim _ _)
  exact h (le_antisymm (key (OrderHom.const _ p) (OrderHom.const _ q))
    (key (OrderHom.const _ q) (OrderHom.const _ p)))

/-- Non-example: every level of the constant Γ-object at a partially ordered set `P` with two
distinct elements is an (∞,2)-category, yet it underlies no symmetric monoidal
(∞,2)-category, its Segal map for `n = 0` not being an equivalence: the Segal clause is not a
consequence of the levels being (∞,2)-categories. -/
theorem constPosetGamma_levels_and_not_exists (P : Type u) [PartialOrder P] [Nontrivial P] :
    (∀ n : FinPointed, ((constPosetGamma P).obj n).IsInfinityTwoCategory) ∧
      ¬ ∃ S : SymmetricMonoidalInfinityTwoCategory.{u}, S.toGammaObject = constPosetGamma P := by
  refine ⟨fun _ => isInfinityTwoCategory_levelwiseDiscrete_chains P, ?_⟩
  rintro ⟨S, hS⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  have := S.segal 0 (op ⦋0⦌)
  rw [hS] at this
  exact not_isCategoricalEquivalence_segalMap_constPosetGamma P hpq _ this

/-- Instance, the unit: the 1-morphism of `Fin∗` (as an (∞,2)-category) over the unit map
`⟨0⟩ → ⟨1⟩` is an idle 1-morphism, nothing but the base point lying in `⟨0⟩`, although it is not
an inert one (`not_finPointedEdges_inert_unit`). So a right-lax symmetric monoidal functor of
(∞,2)-categories has to preserve the coCartesian 1-morphisms over the unit map, which a
non-unital one need not. Fails when `idle` asks for exactly one preimage. -/
theorem finPointedEdges_idle_unit :
    finPointedEdges idle (fst _ _ ≫ SSet.yonedaEquiv.symm
      (ULift.up (ComposableArrows.mk₁ (ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1)))) :
        finPointedNerve.{u} _⦋1⦌) :
      stdSimplex.obj ⦋1⦌ ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ finPointedNerve.{u}) :=
  ⟨_, idle_ofPartial_elim0, rfl⟩

section ToInfinityTwo

variable {C₁ C₂ X : SSet.{u}}

/-- The inverse of `firstRowToInfinityTwoIso` is natural. -/
theorem firstRowToInfinityTwoIso_inv_naturality {C D : SSet.{u}} (f : C ⟶ D) :
    (firstRowToInfinityTwoIso C).inv ≫ firstRowFunctor.map (toInfinityTwoFunctor.map f) =
      f ≫ (firstRowToInfinityTwoIso D).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← firstRowToInfinityTwoIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Along `toInfinityTwo`, preservation of the coCartesian edges over the maps of `Fin∗`
in a class `W` is the same condition on the first rows as on the quasicategories themselves. -/
theorem preservesCocartesianEdgesOver_toInfinityTwo_iff (W : MorphismProperty FinPointed)
    {q₁ : C₁ ⟶ finPointedNerve} {q₂ : C₂ ⟶ finPointedNerve} {F : C₁ ⟶ C₂} :
    PreservesCocartesianEdgesOver (finPointedEdges W)
        (firstRowFunctor.map (toInfinityTwoFunctor.map q₁))
        (firstRowFunctor.map (toInfinityTwoFunctor.map q₂))
        (firstRowFunctor.map (toInfinityTwoFunctor.map F)) ↔
      PreservesCocartesianEdgesOver (fun e : finPointedNerve.{u} _⦋1⦌ => W e.down.hom)
        q₁ q₂ F := by
  constructor
  · intro h e he hc
    have hc₁ : IsCocartesianEdge (firstRowFunctor.map (toInfinityTwoFunctor.map q₁))
        ((firstRowToInfinityTwoIso C₁).inv.app _ e) :=
      isCocartesianEdge_of_iso (firstRowToInfinityTwoIso C₁).symm
        (firstRowToInfinityTwoIso finPointedNerve).symm
        (firstRowToInfinityTwoIso_inv_naturality q₁).symm hc
    have hW : finPointedEdges W ((firstRowFunctor.map (toInfinityTwoFunctor.map q₁)).app _
        ((firstRowToInfinityTwoIso C₁).inv.app _ e)) := by
      refine ⟨q₁.app _ e, he, ?_⟩
      rw [← NatTrans.comp_app_apply, firstRowToInfinityTwoIso_inv_naturality,
        NatTrans.comp_app_apply]
      rfl
    have hF := h _ hW hc₁
    have h₂ := isCocartesianEdge_of_iso (firstRowToInfinityTwoIso C₂)
      (firstRowToInfinityTwoIso finPointedNerve) (firstRowToInfinityTwoIso_hom_naturality q₂) hF
    have key : (firstRowToInfinityTwoIso C₂).hom.app _
        ((firstRowFunctor.map (toInfinityTwoFunctor.map F)).app _
          ((firstRowToInfinityTwoIso C₁).inv.app _ e)) = F.app _ e := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
        firstRowToInfinityTwoIso_hom_naturality, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    rwa [key] at h₂
  · intro h α ⟨e, he, hα⟩ hc
    have hc₁ := isCocartesianEdge_of_iso (firstRowToInfinityTwoIso C₁)
      (firstRowToInfinityTwoIso finPointedNerve) (firstRowToInfinityTwoIso_hom_naturality q₁) hc
    have hq : q₁.app _ ((firstRowToInfinityTwoIso C₁).hom.app _ α) = e := by
      rw [← NatTrans.comp_app_apply, ← firstRowToInfinityTwoIso_hom_naturality,
        NatTrans.comp_app_apply, hα]
      change SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫ fst _ _ ≫
        SSet.yonedaEquiv.symm e) = e
      simp
    have hF := h _ (by rw [hq]; exact he) hc₁
    have := isCocartesianEdge_of_iso (firstRowToInfinityTwoIso C₂).symm
      (firstRowToInfinityTwoIso finPointedNerve).symm (by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
          ← firstRowToInfinityTwoIso_hom_naturality, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]) hF
    have key : firstRowFunctor.map (toInfinityTwoFunctor.map F) =
        (firstRowToInfinityTwoIso C₁).hom ≫ F ≫ (firstRowToInfinityTwoIso C₂).inv := by
      rw [← Category.assoc, ← firstRowToInfinityTwoIso_hom_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [key]
    exact this

/-- `toInfinityTwo` reflects commutative triangles, the first row of `toInfinityTwo C`
being `C`. -/
theorem comp_eq_of_toInfinityTwo_comp_eq {q₁ : C₁ ⟶ X} {q₂ : C₂ ⟶ X} {F : C₁ ⟶ C₂}
    (h : toInfinityTwoFunctor.map F ≫ toInfinityTwoFunctor.map q₂ = toInfinityTwoFunctor.map q₁) :
    F ≫ q₂ = q₁ := by
  have h' := congrArg (fun g => firstRowFunctor.map g) h
  simp only [Functor.map_comp] at h'
  have e₁ : F ≫ q₂ = (firstRowToInfinityTwoIso C₁).inv ≫
      (firstRowFunctor.map (toInfinityTwoFunctor.map F) ≫
        firstRowFunctor.map (toInfinityTwoFunctor.map q₂)) ≫
      (firstRowToInfinityTwoIso X).hom := by
    rw [Category.assoc, firstRowToInfinityTwoIso_hom_naturality, ← Category.assoc,
      ← Category.assoc, firstRowToInfinityTwoIso_inv_naturality, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc]
  rw [e₁, h', firstRowToInfinityTwoIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Non-instance that commutes with the maps to the base, test objects written out. Let
`S₁ ⊆ N(Fin∗)` hold the simplices all of whose edges end in `⟨0⟩` or `⟨1⟩`, and `S₂ ⊇ S₁` those
whose edges out of `⟨1⟩` do; the inclusion `S₁ ⊆ S₂` is not right-lax. The edge of
`S₁` over the unit map `⟨0⟩ → ⟨1⟩`, which is idle and not inert, is coCartesian in `S₁`; in `S₂`
the left horn of the triangle `⟨0⟩ → ⟨1⟩ → ⟨2⟩` on it has no filler, the edge `⟨1⟩ → ⟨2⟩` being
absent from `S₂`. The failure
is in the preservation clause, not in the triangle over `N(Fin∗)`.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem not_isRightLax_subcomplex_inclusion :
    ¬ IsRightLaxSymmetricMonoidalFunctor
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 1}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @Eq ℕ ((finPointedNerve.{u}.map f.op x).down.obj 0) 1 →
              @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 1}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      (Subcomplex.homOfLE fun _ _ hx f _ => hx f) := by
  rintro ⟨-, hp⟩
  let X : SSet.{u} := finPointedNerve.{u}
  let S₁ : X.Subcomplex :=
    { obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop, @LE.le ℕ _ ((X.map f.op x).down.obj 1) 1}
      map := fun {U V} g x hx f => by
        have := hx (f ≫ g.unop)
        simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using this }
  let S₂ : X.Subcomplex :=
    { obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop, @Eq ℕ ((X.map f.op x).down.obj 0) 1 →
        @LE.le ℕ _ ((X.map f.op x).down.obj 1) 1}
      map := fun {U V} g x hx f => by
        have := hx (f ≫ g.unop)
        simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using this }
  have hS₁ : ∀ x : X _⦋1⦌, x ∈ S₁.obj _ → @LE.le ℕ _ (x.down.obj 1) 1 := fun x hx => hx (𝟙 _)
  have h10 : ∀ n : ℕ, (1 : Fin (n + 3)) ≠ 0 := fun n h => by simp at h
  have h20 : ∀ n : ℕ, (⟨2, by omega⟩ : Fin (n + 3)) ≠ 0 := fun n h => by simp [Fin.ext_iff] at h
  have hc₁ : ∀ e : S₁ _⦋1⦌, IsCocartesianEdge S₁.ι e := by
    intro e
    refine isCocartesianEdge_subcomplex_ι _ _ ?_
    intro n σ t hw _ f
    change @LE.le ℕ _ (t.down.obj (f.toOrderHom 1)) 1
    by_cases hq : f.toOrderHom 1 = 1
    · exact hS₁ _ (subcomplex_edge_mem S₁ n σ t hw _ _ ⟨2, by omega⟩ le_rfl (h20 n)
        (fun h => by simpa [Fin.ext_iff] using congrArg Fin.val (h.trans hq))
        (fun h => by simpa [Fin.ext_iff] using congrArg Fin.val (h.trans hq)))
    · exact hS₁ _ (subcomplex_edge_mem S₁ n σ t hw _ _ 1 le_rfl (h10 n) (Ne.symm hq) (Ne.symm hq))
  let τ₀ : X _⦋2⦌ := ULift.up (ComposableArrows.mk₂
    (ofPartial (Fin.elim0 : Fin 0 → Option (Fin 1)))
    (ofPartial (fun _ => none : Fin 1 → Option (Fin 2))))
  have hτ₀ : ∀ k : Fin 3, @Eq ℕ (τ₀.down.obj k) k.val := by
    intro k; fin_cases k <;> rfl
  let τ : Δ[2] ⟶ X := SSet.yonedaEquiv.symm τ₀
  let e₁ : X _⦋1⦌ :=
    X.map (stdSimplex.objEquiv.{u} (stdSimplex.edge 2 0 1 (Fin.zero_le _))).op τ₀
  have he₁ : e₁ ∈ S₁.obj _ := by
    intro f
    change @LE.le ℕ _ (τ₀.down.obj ((stdSimplex.objEquiv.{u}
      (stdSimplex.edge 2 0 1 (Fin.zero_le _))).toOrderHom (f.toOrderHom 1))) 1
    rw [hτ₀]
    generalize f.toOrderHom 1 = k
    fin_cases k
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have hσ : Subcomplex.range (Λ[2, 0].ι ≫ τ) ≤ S₂ := by
    rintro m _ ⟨x, rfl⟩ f h1
    change @Eq ℕ (τ₀.down.obj ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 0))) 1 at h1
    change @LE.le ℕ _ (τ₀.down.obj ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 1))) 1
    rw [hτ₀] at h1 ⊢
    by_contra h2
    refine (mem_horn_iff 0 x.1).1 x.2 (Set.eq_univ_of_forall fun j => ?_)
    fin_cases j
    · exact Or.inr rfl
    · exact Or.inl ⟨f.toOrderHom 0, Fin.ext h1⟩
    · refine Or.inl ⟨f.toOrderHom 1, Fin.ext ?_⟩
      have h3 : ¬ ((stdSimplex.asOrderHom x.1) (f.toOrderHom 1)).val ≤ 1 := h2
      have h4 := ((stdSimplex.asOrderHom x.1) (f.toOrderHom 1)).isLt
      change ((stdSimplex.asOrderHom x.1) (f.toOrderHom 1)).val = 2
      omega
  have hidle : idle (S₁.ι.app _ ⟨e₁, he₁⟩).down.hom := idle_ofPartial_elim0
  have key := hp ⟨e₁, he₁⟩ hidle (hc₁ _)
  obtain ⟨⟨l⟩⟩ := key 0 (Subcomplex.lift _ hσ) τ rfl ⟨Subcomplex.lift_ι _ _⟩
  have hl : S₂.ι.app _ (SSet.yonedaEquiv l.l) = τ₀ := by
    have := congrArg SSet.yonedaEquiv l.fac_right
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  have hm : τ₀ ∈ S₂.obj _ := hl ▸ (SSet.yonedaEquiv l.l).2
  have h12 := hm (stdSimplex.objEquiv.{u} (stdSimplex.edge 2 1 2 (Nat.le_succ 1))) rfl
  exact Nat.not_succ_le_self 1 h12

/-- Non-instance that commutes with the maps to the base, test objects written out: the
inclusion `S₁ ⊆ S₂` of `not_isRightLax_subcomplex_inclusion` is not symmetric monoidal, a
symmetric monoidal functor being right-lax (`IsSymmetricMonoidalFunctor.isRightLax`) and this
one not. Its triangle over `N(Fin∗)` commutes; the coCartesian edge over the unit map
`⟨0⟩ → ⟨1⟩` is not kept. Fails for a definition that asks preservation over no map.
Catalogue: rt-def-symmetric-monoidal-functor. -/
theorem not_isSymmetricMonoidalFunctor_subcomplex_inclusion :
    ¬ IsSymmetricMonoidalFunctor
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 1}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @Eq ℕ ((finPointedNerve.{u}.map f.op x).down.obj 0) 1 →
              @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 1}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      (Subcomplex.homOfLE fun _ _ hx f _ => hx f) :=
  fun h => not_isRightLax_subcomplex_inclusion (IsSymmetricMonoidalFunctor.isRightLax h)

/-- Carried to bisimplicial sets by `toInfinityTwo`, an inclusion of subcomplexes of `X`
lies over `toInfinityTwo X`. -/
theorem toInfinityTwo_map_homOfLE_ι {S T : X.Subcomplex} (h : S ≤ T) :
    toInfinityTwoFunctor.map (Subcomplex.homOfLE h) ≫ toInfinityTwoFunctor.map T.ι =
      toInfinityTwoFunctor.map S.ι := by
  rw [← Functor.map_comp, Subcomplex.homOfLE_ι]

/-- Idle maps compose. -/
theorem idle_comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c} (hf : idle f) (hg : idle g) :
    idle (f ≫ g) := by
  intro j i i' hi hi'
  have hi₁ : g.hom.toFun (f.hom.toFun i) = some j := hi
  have hi₂ : g.hom.toFun (f.hom.toFun i') = some j := hi'
  have h := hg j _ _ hi₁ hi₂
  cases hk : f.hom.toFun i with
  | none =>
    rw [hk] at hi₁
    exact absurd (hi₁.symm.trans (Pointed.Hom.map_point _)) (Option.some_ne_none _)
  | some k => exact hf k i i' hk (h.symm.trans hk)

/-- The map `⟨1⟩ → ⟨3⟩` onto the first point is idle. -/
theorem idle_ofPartial_some_zero :
    idle (ofPartial (fun _ => some 0 : Fin 1 → Option (Fin 3))) := by
  intro j i i' hi hi'
  rcases i with _ | i
  · simp [ofPartial_apply] at hi
  rcases i' with _ | i'
  · simp [ofPartial_apply] at hi'
  · exact congrArg some (Subsingleton.elim i i')

/-- In a simplex of `N(Fin∗)`, the edge from `a` to `c` carries the composite of the maps
of the edges from `a` to `b` and from `b` to `c`, so it is idle when both are. -/
theorem idle_edge_trans {m : ℕ} (t : finPointedNerve.{u} _⦋m⦌) (a b c : Fin (m + 1))
    (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : idle (finPointedNerve.{u}.map
      (stdSimplex.objEquiv.{u} (stdSimplex.edge m a b hab)).op t).down.hom)
    (h₂ : idle (finPointedNerve.{u}.map
      (stdSimplex.objEquiv.{u} (stdSimplex.edge m b c hbc)).op t).down.hom) :
    idle (finPointedNerve.{u}.map
      (stdSimplex.objEquiv.{u} (stdSimplex.edge m a c (hab.trans hbc))).op t).down.hom := by
  have h₁' : idle (t.down.map (homOfLE hab)) := h₁
  have h₂' : idle (t.down.map (homOfLE hbc)) := h₂
  have e : t.down.map (homOfLE hab ≫ homOfLE hbc) =
      t.down.map (homOfLE hab) ≫ t.down.map (homOfLE hbc) := t.down.map_comp _ _
  have h : idle (t.down.map (homOfLE hab ≫ homOfLE hbc)) := by
    rw [e]
    exact idle_comp h₁' h₂'
  exact h

/-- The edge of a simplex of `N(Fin∗)` along `f : [1] → [m]` is its edge from `f 0` to
`f 1`. -/
theorem idle_edge_of_map {m : ℕ} (t : finPointedNerve.{u} _⦋m⦌) (f : ⦋1⦌ ⟶ ⦋m⦌)
    (a b : Fin (m + 1)) (hab : a ≤ b) (ha : f.toOrderHom 0 = a) (hb : f.toOrderHom 1 = b)
    (h : idle (finPointedNerve.{u}.map f.op t).down.hom) :
    idle (finPointedNerve.{u}.map
      (stdSimplex.objEquiv.{u} (stdSimplex.edge m a b hab)).op t).down.hom := by
  subst ha hb
  exact h

/-- Instance that tells right-lax from symmetric monoidal, test objects written out: let
`V₁ ⊆ N(Fin∗)` be the full subcomplex on `⟨0⟩, ⟨1⟩, ⟨2⟩` and `V₂` the subcomplex of simplices
with no edge over an idle map from one of `⟨0⟩, ⟨1⟩, ⟨2⟩` to some `⟨n⟩`, `n ≥ 3`. The inclusion
`V₁ ⊆ V₂` is right-lax: a left horn in `V₂` whose first edge is an idle edge of `V₁` only meets
such an edge through its composite with the first edge, which is idle again.
Catalogue: rt-def-right-lax-symmetric-monoidal-functor. -/
theorem isRightLax_subcomplex_inclusion_fold :
    IsRightLaxSymmetricMonoidalFunctor
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 2}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            idle (finPointedNerve.{u}.map f.op x).down.hom →
            @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 0) 2 →
              @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 2}
         map := fun g x hx f => hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      (Subcomplex.homOfLE fun _ _ hx f _ _ => hx f) := by
  refine ⟨Subcomplex.homOfLE_ι _, fun e hi _ => isCocartesianEdge_subcomplex_ι _ _ ?_⟩
  intro n σ t hw he01 f hidle hsrc
  have h10 : (1 : Fin (n + 3)) ≠ 0 := fun h => by simp at h
  have ha : @LE.le ℕ _ (e.1.down.obj 0) 2 := e.2 (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  have hb : @LE.le ℕ _ (e.1.down.obj 1) 2 := e.2 (𝟙 _)
  have ht0 : @Eq ℕ (t.down.obj 0) (e.1.down.obj 0) :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => (x.down.obj 0 : ℕ)) he01
  have ht1 : @Eq ℕ (t.down.obj 1) (e.1.down.obj 1) :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => (x.down.obj 1 : ℕ)) he01
  change @LE.le ℕ _ (t.down.obj (f.toOrderHom 1)) 2
  by_cases hq : f.toOrderHom 1 = 1
  · rw [hq, ht1]; exact hb
  by_cases hp : f.toOrderHom 0 = 1
  · have h01 : idle (finPointedNerve.{u}.map
        (stdSimplex.objEquiv.{u} (stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _))).op t).down.hom := by
      rw [he01]; exact hi
    have h1b : (1 : Fin (n + 3)) ≤ f.toOrderHom 1 := hp ▸ f.toOrderHom.monotone (Fin.zero_le 1)
    have h0b := idle_edge_trans t 0 1 (f.toOrderHom 1) (Fin.zero_le _) h1b h01
      (idle_edge_of_map t f 1 (f.toOrderHom 1) h1b hp rfl hidle)
    exact subcomplex_edge_mem _ n σ t hw 0 _ 1 (Fin.zero_le _) h10 h10 (Ne.symm hq) (𝟙 _)
      h0b (ht0.trans_le ha)
  · exact subcomplex_edge_mem _ n σ t hw _ _ 1 (f.toOrderHom.monotone (Fin.zero_le 1)) h10
      (Ne.symm hp) (Ne.symm hq) (𝟙 _) hidle hsrc

/-- Non-instance that commutes with the maps to the base, test objects written out: the
inclusion `V₁ ⊆ V₂` of `isRightLax_subcomplex_inclusion_fold` is not symmetric monoidal. The
edge of `V₁` over the fold map `⟨2⟩ → ⟨1⟩`, which is not idle (`not_idle_fold`), is coCartesian
in `V₁`; in `V₂` the left horn of the triangle `⟨2⟩ → ⟨1⟩ → ⟨3⟩` on it, whose second map sends
the point of `⟨1⟩` to the first point of `⟨3⟩`, has no filler: the composite `⟨2⟩ → ⟨3⟩` is not
idle and lies in `V₂`, the idle edge `⟨1⟩ → ⟨3⟩` does not. So symmetric monoidal is strictly
stronger than right-lax, and the difference is a coCartesian edge over a map that is not idle.
Catalogue: rt-def-symmetric-monoidal-functor. -/
theorem not_isSymmetricMonoidalFunctor_subcomplex_inclusion_fold :
    ¬ IsSymmetricMonoidalFunctor
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 2}
         map := fun g x hx f => by
           simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
             hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      ({ obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop,
            idle (finPointedNerve.{u}.map f.op x).down.hom →
            @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 0) 2 →
              @LE.le ℕ _ ((finPointedNerve.{u}.map f.op x).down.obj 1) 2}
         map := fun g x hx f => hx (f ≫ g.unop) } : finPointedNerve.{u}.Subcomplex).ι
      (Subcomplex.homOfLE fun _ _ hx f _ _ => hx f) := by
  rintro ⟨-, hp⟩
  let X : SSet.{u} := finPointedNerve.{u}
  let V₁ : X.Subcomplex :=
    { obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop, @LE.le ℕ _ ((X.map f.op x).down.obj 1) 2}
      map := fun {U V} g x hx f => by
        have := hx (f ≫ g.unop)
        simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using this }
  let V₂ : X.Subcomplex :=
    { obj := fun U => {x | ∀ f : ⦋1⦌ ⟶ U.unop, idle (X.map f.op x).down.hom →
        @LE.le ℕ _ ((X.map f.op x).down.obj 0) 2 → @LE.le ℕ _ ((X.map f.op x).down.obj 1) 2}
      map := fun {U V} g x hx f => hx (f ≫ g.unop) }
  have hV₁ : ∀ x : X _⦋1⦌, x ∈ V₁.obj _ → @LE.le ℕ _ (x.down.obj 1) 2 := fun x hx => hx (𝟙 _)
  have h10 : ∀ n : ℕ, (1 : Fin (n + 3)) ≠ 0 := fun n h => by simp at h
  have h20 : ∀ n : ℕ, (⟨2, by omega⟩ : Fin (n + 3)) ≠ 0 := fun n h => by simp [Fin.ext_iff] at h
  have hc₁ : ∀ e : V₁ _⦋1⦌, IsCocartesianEdge V₁.ι e := by
    intro e
    refine isCocartesianEdge_subcomplex_ι _ _ ?_
    intro n σ t hw _ f
    change @LE.le ℕ _ (t.down.obj (f.toOrderHom 1)) 2
    by_cases hq : f.toOrderHom 1 = 1
    · exact hV₁ _ (subcomplex_edge_mem V₁ n σ t hw _ _ ⟨2, by omega⟩ le_rfl (h20 n)
        (fun h => by simpa [Fin.ext_iff] using congrArg Fin.val (h.trans hq))
        (fun h => by simpa [Fin.ext_iff] using congrArg Fin.val (h.trans hq)))
    · exact hV₁ _ (subcomplex_edge_mem V₁ n σ t hw _ _ 1 le_rfl (h10 n) (Ne.symm hq) (Ne.symm hq))
  let τ₀ : X _⦋2⦌ := ULift.up (ComposableArrows.mk₂ (fold 2)
    (ofPartial (fun _ => some 0 : Fin 1 → Option (Fin 3))))
  have hv2 : ∀ k : Fin 3, ¬ @LE.le ℕ _ (τ₀.down.obj k) 2 → k = 2 := by
    intro k hk
    fin_cases k
    · exact absurd (Nat.le_refl 2) hk
    · exact absurd (Nat.le_succ 1) hk
    · rfl
  have h02 : ∀ (a b : Fin 3) (hab : a ≤ b), a = 0 → b = 2 →
      ¬ idle (τ₀.down.map (homOfLE hab)) := by
    rintro a b hab rfl rfl h
    have h01 : (0 : Fin 2) = 1 :=
      Option.some.inj (h (0 : Fin 3) (some (0 : Fin 2)) (some (1 : Fin 2)) rfl rfl)
    exact absurd h01 (by decide)
  have hk3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  let τ : Δ[2] ⟶ X := SSet.yonedaEquiv.symm τ₀
  let e₁ : X _⦋1⦌ :=
    X.map (stdSimplex.objEquiv.{u} (stdSimplex.edge 2 0 1 (Fin.zero_le _))).op τ₀
  have he₁ : e₁ ∈ V₁.obj _ := by
    intro f
    change @LE.le ℕ _ (τ₀.down.obj ((stdSimplex.objEquiv.{u}
      (stdSimplex.edge 2 0 1 (Fin.zero_le _))).toOrderHom (f.toOrderHom 1))) 2
    generalize f.toOrderHom 1 = k
    fin_cases k
    · exact Nat.le_refl _
    · exact Nat.le_succ 1
  have hσ : Subcomplex.range (Λ[2, 0].ι ≫ τ) ≤ V₂ := by
    rintro m _ ⟨x, rfl⟩ f hidle hsrc
    change @LE.le ℕ _
      (τ₀.down.obj ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 0))) 2 at hsrc
    change @LE.le ℕ _ (τ₀.down.obj ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 1))) 2
    by_contra h2
    have hb2 := hv2 _ h2
    rcases hk3 ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 0)) with hk0 | hk0 | hk0
    · exact h02 ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 0))
        ((stdSimplex.objEquiv.{u} x.1).toOrderHom (f.toOrderHom 1))
        ((stdSimplex.objEquiv.{u} x.1).toOrderHom.monotone
          (f.toOrderHom.monotone (Fin.zero_le 1))) hk0 hb2 hidle
    · refine (mem_horn_iff 0 x.1).1 x.2 (Set.eq_univ_of_forall fun j => ?_)
      fin_cases j
      · exact Or.inr rfl
      · exact Or.inl ⟨f.toOrderHom 0, hk0⟩
      · exact Or.inl ⟨f.toOrderHom 1, hb2⟩
    · rw [hk0] at hsrc
      exact Nat.not_succ_le_self 2 hsrc
  have key := hp ⟨e₁, he₁⟩ trivial (hc₁ _)
  obtain ⟨⟨l⟩⟩ := key 0 (Subcomplex.lift _ hσ) τ rfl ⟨Subcomplex.lift_ι _ _⟩
  have hl : V₂.ι.app _ (SSet.yonedaEquiv l.l) = τ₀ := by
    have := congrArg SSet.yonedaEquiv l.fac_right
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  have hm : τ₀ ∈ V₂.obj _ := hl ▸ (SSet.yonedaEquiv l.l).2
  have h12 := hm (stdSimplex.objEquiv.{u} (stdSimplex.edge 2 1 2 (Nat.le_succ 1)))
    idle_ofPartial_some_zero (Nat.le_succ 1)
  exact Nat.not_succ_le_self 2 h12

/-- Instance, for every quasicategory over `N(Fin∗)`: the identity of `C₁` over any map
`q : C₁ ⟶ N(Fin∗)` is symmetric monoidal, whether or not the edges of `C₁` are coCartesian for
`q` (for the inclusion `V₂ ⊆ N(Fin∗)` of `not_isSymmetricMonoidalFunctor_subcomplex_inclusion_fold`
the edge over the fold map is not). The notion asks that coCartesian edges go to coCartesian
edges, not that every edge does.
Catalogue: rt-def-symmetric-monoidal-functor. -/
theorem isSymmetricMonoidalFunctor_id (q : C₁ ⟶ finPointedNerve) :
    IsSymmetricMonoidalFunctor q q (𝟙 C₁) :=
  ⟨Category.id_comp q, fun _ _ h => h⟩

end ToInfinityTwo

section Words

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax

/-- The Γ-set of words: `⟨n⟩ ↦` the words in the letters `1, …, n`, a pointed map `f` renaming
the letters of a word and dropping those it sends to the base point. These are the free
monoids; their multiplication, concatenation, is not commutative. -/
def wordGammaSet : FinPointed ⥤ Type u where
  obj a := ULift.{u} (List (Fin a))
  map f := TypeCat.ofHom fun w => ⟨w.down.filterMap fun i => f.hom.toFun (some i)⟩
  map_id a := by
    ext w : 3
    exact congrArg ULift.up (List.filterMap_some)
  map_comp f g := by
    ext w : 3
    refine congrArg ULift.up ?_
    change _ = List.filterMap _ (List.filterMap _ w.down)
    rw [List.filterMap_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    change g.hom.toFun (f.hom.toFun (some i)) = _
    rcases f.hom.toFun (some i) with _ | j
    · exact g.hom.map_point
    · rfl

/-- The Γ-object of words, each level a constant bisimplicial set on a discrete set. -/
def wordGamma : GammaObject (SimplicialObject SSet.{u}) :=
  wordGammaSet ⋙ (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u}) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- The projection `ρ¹ : ⟨1⟩ → ⟨1⟩` is the identity, so it acts as the identity on
words. -/
theorem wordGamma_map_proj_one : wordGamma.{u}.map (proj 1 0) = 𝟙 _ := by
  have h : proj 1 0 = 𝟙 (of 1) := by
    ext x
    cases x with
    | none => rfl
    | some j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  rw [h, Functor.map_id]

/-- The Segal map of the words for `n = 1` is an isomorphism, as for every Γ-object. -/
theorem isIso_wordGamma_segalMap_one : IsIso (wordGamma.{u}.segalMap 1) := by
  have h : wordGamma.{u}.segalMap 1 ≫ Pi.π (fun _ : Fin 1 => wordGamma.{u}.obj (of 1)) default =
      𝟙 _ := (limit.lift_π _ _).trans wordGamma_map_proj_one
  have h₁ : IsIso (Pi.π (fun _ : Fin 1 => wordGamma.{u}.obj (of 1)) default) := by
    rw [← productUniqueIso_hom]
    infer_instance
  have h₂ : IsIso (wordGamma.{u}.segalMap 1 ≫
      Pi.π (fun _ : Fin 1 => wordGamma.{u}.obj (of 1)) default) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Pi.π (fun _ : Fin 1 => wordGamma.{u}.obj (of 1)) default)

/-- The Segal map of the words for `n = 0` is an isomorphism, the empty word being the
only word without letters. -/
theorem isIso_wordGamma_segalMap_zero : IsIso (wordGamma.{u}.segalMap 0) := by
  have hT : IsTerminal (∏ᶜ fun _ : Fin 0 => wordGamma.{u}.obj (of 1)) :=
    IsTerminal.ofUniqueHom (fun X => Pi.lift fun i => i.elim0)
      (fun X m => limit.hom_ext fun ⟨i⟩ => i.elim0)
  have hS : IsTerminal (wordGamma.{u}.obj (of 0)) :=
    IsTerminal.ofUniqueHom
      (fun X => { app := fun k => { app := fun m => TypeCat.ofHom fun _ => ⟨[]⟩ } })
      (fun X m => by
        ext k j x : 6
        exact Subsingleton.elim (α := ULift.{u} (List (Fin 0))) _ _)
  exact ⟨hS.from _, hS.hom_ext _ _, hT.hom_ext _ _⟩

/-- The Segal map `S⟨2⟩ → S⟨1⟩ × S⟨1⟩` of the words sends the two words `12` and `21` to the
same pair `(1, 1)`: each projection `ρⁱ` keeps one letter and forgets the order. -/
theorem wordGamma_segalMap_two_eq (k : SimplexCategoryᵒᵖ) :
    ((wordGamma.{u}.segalMap 2).app k).app (op ⦋0⦌) (⟨[0, 1]⟩ : ULift.{u} (List (Fin 2))) =
      ((wordGamma.{u}.segalMap 2).app k).app (op ⦋0⦌) (⟨[1, 0]⟩ : ULift.{u} (List (Fin 2))) := by
  have hlim := isLimitOfPreserves ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj k ⋙
    (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    (limit.isLimit (Discrete.functor fun _ : Fin 2 => wordGamma.{u}.obj (of 1)))
  have hπ (i : Fin 2) (w : ULift.{u} (List (Fin 2))) :
      ((Pi.π (fun _ : Fin 2 => wordGamma.{u}.obj (of 1)) i).app k).app (op ⦋0⦌)
        (((wordGamma.{u}.segalMap 2).app k).app (op ⦋0⦌) w) =
      ((wordGamma.{u}.map (proj 2 i)).app k).app (op ⦋0⦌) w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (limit.lift_π _ _ : wordGamma.{u}.segalMap 2 ≫ Pi.π _ i = _) k) (op ⦋0⦌)) w
  have := hlim.hom_ext
    (f := TypeCat.ofHom fun _ : PUnit.{u + 1} =>
      ((wordGamma.{u}.segalMap 2).app k).app (op ⦋0⦌) (⟨[0, 1]⟩ : ULift.{u} (List (Fin 2))))
    (f' := TypeCat.ofHom fun _ =>
      ((wordGamma.{u}.segalMap 2).app k).app (op ⦋0⦌) (⟨[1, 0]⟩ : ULift.{u} (List (Fin 2))))
    (by
      rintro ⟨i⟩
      ext x : 3
      refine (hπ i _).trans (Eq.trans ?_ (hπ i _).symm)
      fin_cases i <;> rfl)
  exact ConcreteCategory.congr_hom this PUnit.unit

/-- Non-example, products: every level of the Γ-object of words is an (∞,2)-category and its
Segal maps for `n = 0` (the unit) and `n = 1` are equivalences, yet it underlies no symmetric
monoidal (∞,2)-category. Its Segal map `S⟨2⟩ → S⟨1⟩ × S⟨1⟩` sends the distinct objects `12` and
`21` to the same pair (`wordGamma_segalMap_two_eq`), so it is no equivalence: the words in two
letters are the free product of two copies of `S⟨1⟩ = ℕ`, not their product. So the Segal
clause for `n = 2` is not a consequence of the clauses for `n ≤ 1`. -/
theorem wordGamma_levels_segal_and_not_exists :
    (∀ n : FinPointed, (wordGamma.{u}.obj n).IsInfinityTwoCategory) ∧
      (∀ n ≤ 1, ∀ k : SimplexCategoryᵒᵖ,
        IsCategoricalEquivalence ((wordGamma.{u}.segalMap n).app k)) ∧
      ¬ ∃ S : SymmetricMonoidalInfinityTwoCategory.{u}, S.toGammaObject = wordGamma := by
  refine ⟨fun n => isInfinityTwoCategory_const_discrete _, fun n hn k => ?_, ?_⟩
  · have : IsIso (wordGamma.{u}.segalMap n) := by
      interval_cases n
      · exact isIso_wordGamma_segalMap_zero
      · exact isIso_wordGamma_segalMap_one
    exact isCategoricalEquivalence_of_isIso _
  · rintro ⟨S, hS⟩
    have hseg := S.segal 2 (op ⦋0⦌)
    rw [hS] at hseg
    have h := le_of_isCategoricalEquivalence hseg
      (fun w : ULift.{u} (List (Fin 2)) => w = ⟨[0, 1]⟩) (fun _ => le_rfl)
      (a := ⟨[0, 1]⟩) (b := ⟨[1, 0]⟩) (wordGamma_segalMap_two_eq _)
    exact absurd (congrArg ULift.down (h rfl)) (by decide)

end Words

section SymmetricMonoidalInfinityCategories

open InfinityCat

/-- Value of the comparison used below: the isomorphism `InfinityCat.nfinIso` from the nerve
`InfinityCat.NFin` of pointed finite sets with partial functions as maps, over which the
symmetric monoidal ∞-categories of `InfinityCat.SymmetricMonoidalInfinityCategory` live, to
`N(Fin∗)` sends the vertex `⟨n⟩` to the vertex `⟨n⟩` and the edge of a partial function `f` from
`{1, …, m}` to `{1, …, k}` to the edge of the pointed map `ofPartial f` that extends it. -/
theorem nfinIso_hom_app_pt_and_mk₁ (n : ℕ) {m k : ℕ} (f : Fin m → Option (Fin k)) :
    nfinIso.{u}.hom.app _ (NFin.pt n) = vertex n ∧
      nfinIso.{u}.hom.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (show FinPtd.of.{u} m ⟶ FinPtd.of k from f)) =
        ULift.up (ComposableArrows.mk₁ (ofPartial f)) :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)⟩

/-- Agreement of the coCartesian edges: for a map `p` to the nerve of pointed finite sets with
partial functions as maps, an edge is coCartesian for `p` read over `N(Fin∗)`, in the sense of
`SSet.IsCocartesianEdge`, exactly when it is `p`-coCartesian in the sense of
`InfinityCat.IsCoCartesianEdge`. -/
theorem isCocartesianEdge_comp_nfinIso_iff {C : SSet.{u}} (p : C ⟶ NFin.{u}) (e : C _⦋1⦌) :
    IsCocartesianEdge (p ≫ nfinIso.hom) e ↔ IsCoCartesianEdge p e :=
  ⟨fun h => InfinityCat.isCoCartesianEdge_of_iso (Iso.refl C) nfinIso (Category.id_comp _) h,
    fun h => InfinityCat.isCocartesianEdge_of_iso (Iso.refl C) nfinIso (Category.id_comp _) h⟩

/-- Agreement with the source's notion, on all symmetric monoidal ∞-categories: let `V` and `W` be
symmetric monoidal ∞-categories, that is coCartesian fibrations `V.proj`, `W.proj` over the nerve
of pointed finite sets that satisfy the Segal condition, read over `N(Fin∗)` through the
isomorphism `InfinityCat.nfinIso` of the two nerves of pointed finite sets. A map `F` of their
total spaces is a symmetric monoidal functor in the sense of `IsSymmetricMonoidalFunctor` exactly
when it is a symmetric monoidal functor from `V` to `W`. -/
theorem isSymmetricMonoidalFunctor_iff_infinityCat
    (V W : SymmetricMonoidalInfinityCategory.{u}) (F : V.total ⟶ W.total) :
    IsSymmetricMonoidalFunctor (V.proj ≫ nfinIso.hom) (W.proj ≫ nfinIso.hom) F ↔
      V.IsSymmetricMonoidalFunctor W F := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun e he => (isCocartesianEdge_comp_nfinIso_iff _ _).1
      (h2 e trivial ((isCocartesianEdge_comp_nfinIso_iff _ _).2 he))⟩
    rw [← cancel_mono nfinIso.hom, Category.assoc]
    exact h1
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← Category.assoc, h1], fun e _ he => (isCocartesianEdge_comp_nfinIso_iff _ _).2
      (h2 e ((isCocartesianEdge_comp_nfinIso_iff _ _).1 he))⟩

/-- Value, the coCartesian edges of the example used below: for a partial order `L` with finite
joins, `InfinityCat.JoinFam.proj L` is the nerve of the category of finite families of elements of
`L` over the nerve of pointed finite sets; a morphism `f` from a family `X` to a family `Y` is a
pointed map of the index sets with `X.mem a ≤ Y.mem b` whenever `a` is sent to `b`. Read over
`N(Fin∗)`, its edge is coCartesian exactly when every member of `Y` is at most the join of the
members of `X` sent to it, so that it is that join: over the fold map `⟨2⟩ → ⟨1⟩` the coCartesian
edges from `(x, y)` end in `x ⊔ y`, and over `⟨0⟩ → ⟨1⟩` in the least element. The tensor product
is the join and the unit is the least element. -/
theorem isCocartesianEdge_joinFam_iff {L : Type u} [SemilatticeSup L] [OrderBot L]
    {X Y : JoinFam L} (f : X ⟶ Y) :
    IsCocartesianEdge (JoinFam.proj L ≫ nfinIso.hom) (ComposableArrows.mk₁ f) ↔
      ∀ b, Y.mem b ≤ (Finset.univ.filter fun a => f.1 a = some b).sup X.mem :=
  (isCocartesianEdge_comp_nfinIso_iff _ _).trans (JoinFam.isCoCartesianEdge_iff f)

/-- Characterisation on symmetric monoidal ∞-categories that are not the unit one: for a partial
order `L` with finite joins, `InfinityCat.JoinFam.proj L` is the symmetric monoidal ∞-category of
`L` with the join as tensor product and the least element as unit (the nerve of the category of
finite families of elements of `L` over the nerve of pointed finite sets). Every monotone map
`φ : L → L'` gives a functor over `N(Fin∗)`; it is a symmetric monoidal functor exactly when `φ`
preserves the unit and the tensor products, that is the least element and the joins of two
elements. -/
theorem isSymmetricMonoidalFunctor_mapMonotone_iff {L L' : Type u} [SemilatticeSup L]
    [OrderBot L] [SemilatticeSup L'] [OrderBot L'] (φ : L →o L') :
    IsSymmetricMonoidalFunctor (JoinFam.proj L ≫ nfinIso.hom) (JoinFam.proj L' ≫ nfinIso.hom)
        (nerveMap (JoinFam.mapMonotone φ)) ↔
      φ ⊥ = ⊥ ∧ ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y :=
  (isSymmetricMonoidalFunctor_iff_infinityCat ⟨_, JoinFam.proj L, inferInstance⟩
    ⟨_, JoinFam.proj L', inferInstance⟩ _).trans
    (JoinFam.isSymMonFunctor_nerveMap_mapMonotone_iff φ)

/-- Doubling, as a monotone map of the natural numbers. -/
def doubleHom : ℕ →o ℕ where
  toFun x := 2 * x
  monotone' _ _ h := Nat.mul_le_mul_left 2 h

/-- Instance on a symmetric monoidal ∞-category that is not the unit one: on the natural numbers
with the maximum as tensor product and `0` as unit, doubling is a symmetric monoidal functor
(`2 · 0 = 0` and `2 · max x y = max (2x) (2y)`); it is not the identity. -/
theorem isSymmetricMonoidalFunctor_mapMonotone_doubleHom :
    IsSymmetricMonoidalFunctor (JoinFam.proj ℕ ≫ nfinIso.hom) (JoinFam.proj ℕ ≫ nfinIso.hom)
      (nerveMap (JoinFam.mapMonotone doubleHom)) :=
  (isSymmetricMonoidalFunctor_mapMonotone_iff doubleHom).2
    ⟨rfl, fun x y => (Nat.mul_max_mul_left 2 x y).symm⟩

/-- Instance: on the natural numbers with the maximum as tensor product, the constant map `0` is a
symmetric monoidal functor, although it forgets the order. -/
theorem isSymmetricMonoidalFunctor_mapMonotone_const_zero :
    IsSymmetricMonoidalFunctor (JoinFam.proj ℕ ≫ nfinIso.hom) (JoinFam.proj ℕ ≫ nfinIso.hom)
      (nerveMap (JoinFam.mapMonotone (OrderHom.const ℕ (0 : ℕ)))) :=
  (isSymmetricMonoidalFunctor_mapMonotone_iff _).2 ⟨rfl, fun _ _ => rfl⟩

/-- Non-instance: on the natural numbers with the maximum as tensor product, the constant map `1`
gives a functor over `N(Fin∗)` that preserves the tensor products (`max 1 1 = 1`) and not the unit
(`1 ≠ 0`): it is not a symmetric monoidal functor. -/
theorem not_isSymmetricMonoidalFunctor_mapMonotone_const_one :
    nerveMap (JoinFam.mapMonotone (OrderHom.const ℕ (1 : ℕ))) ≫ JoinFam.proj ℕ ≫ nfinIso.hom =
        JoinFam.proj ℕ ≫ nfinIso.hom ∧
      ¬ IsSymmetricMonoidalFunctor (JoinFam.proj ℕ ≫ nfinIso.hom) (JoinFam.proj ℕ ≫ nfinIso.hom)
        (nerveMap (JoinFam.mapMonotone (OrderHom.const ℕ (1 : ℕ)))) :=
  ⟨rfl, fun h => absurd ((isSymmetricMonoidalFunctor_mapMonotone_iff _).1 h).1 (by decide)⟩

/-- Non-instance: the conjunction, from the pairs of propositions to the propositions with the
disjunction as tensor product and the false proposition as unit, gives a functor over `N(Fin∗)`
that preserves the unit and not the tensor products (`(True, False) ∨ (False, True)` goes to
`True`, the two pairs go to `False`): it is not a symmetric monoidal functor. -/
theorem not_isSymmetricMonoidalFunctor_mapMonotone_andHom :
    nerveMap (JoinFam.mapMonotone JoinFam.andHom) ≫ JoinFam.proj Prop ≫ nfinIso.hom =
        JoinFam.proj (Prop × Prop) ≫ nfinIso.hom ∧
      JoinFam.andHom ⊥ = ⊥ ∧
      ¬ IsSymmetricMonoidalFunctor (JoinFam.proj (Prop × Prop) ≫ nfinIso.hom)
        (JoinFam.proj Prop ≫ nfinIso.hom) (nerveMap (JoinFam.mapMonotone JoinFam.andHom)) :=
  ⟨rfl, JoinFam.andHom_bot, fun h => JoinFam.andHom_sup_ne
    (((isSymmetricMonoidalFunctor_mapMonotone_iff _).1 h).2 _ _)⟩

/-- Value: the natural numbers with the maximum as tensor product are a symmetric monoidal
∞-category (a coCartesian fibration over the nerve of pointed finite sets that satisfies the Segal
condition), and not the unit one, whose map to `N(Fin∗)` is the identity: the families `(0)` and
`(1)` with one member are two different objects over `⟨1⟩`. -/
theorem isSymmetricMonoidal_joinFam_nat_and_not_injective :
    IsSymmetricMonoidal (JoinFam.proj ℕ) ∧
      ¬ Function.Injective ((JoinFam.proj ℕ ≫ nfinIso.hom).app (op ⦋0⦌)) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have h01 := @h (ComposableArrows.mk₀ (⟨1, fun _ => 0⟩ : JoinFam ℕ))
    (ComposableArrows.mk₀ (⟨1, fun _ => 1⟩ : JoinFam ℕ)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have h' := congrArg (fun x : ComposableArrows (JoinFam ℕ) 0 => x.obj 0) h01
  have h'' : (⟨1, fun _ => 0⟩ : JoinFam ℕ) = ⟨1, fun _ => 1⟩ := h'
  rw [JoinFam.mk.injEq] at h''
  exact absurd (congrFun (eq_of_heq h''.2) 0) (by decide)

end SymmetricMonoidalInfinityCategories

section Isofibrations

/-- Agreement with the isofibrations of ∞-categories: between quasi-categories `C` and `D`, a
map `F` is an isofibration exactly when it is an isofibration of ∞-categories in the sense of
`InfinityCat.IsIsofibration`: an inner fibration such that every invertible edge of `D` whose
source is the image of a vertex `x` of `C` is the image of an invertible edge of `C` with
source `x`. -/
theorem isIsofibration_iff_infinityCat_isIsofibration {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (F : C ⟶ D) : IsIsofibration F ↔ InfinityCat.IsIsofibration F :=
  SSet.isIsofibration_iff_infinityCat F

/-- Value over a point: a map to a terminal simplicial set is an isofibration exactly when its
source is a quasi-category. The only edge of a point is degenerate, and it lifts to a degenerate
edge, so only the inner horns matter. -/
theorem isIsofibration_iff_quasicategory_of_isTerminal {X T : SSet.{u}} (hT : IsTerminal T)
    (f : X ⟶ T) : IsIsofibration f ↔ Quasicategory X :=
  SSet.isIsofibration_iff_quasicategory_of_isTerminal hT f

/-- Properties: every isomorphism of simplicial sets is an isofibration, and the composite of two
isofibrations is an isofibration. -/
theorem isIsofibration_of_isIso_and_comp {C D E : SSet.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    (IsIso F → IsIsofibration F) ∧
      (IsIsofibration F → IsIsofibration G → IsIsofibration (F ≫ G)) :=
  ⟨fun _ => SSet.isIsofibration_of_isIso F, fun hF hG => hF.comp hG⟩

/-- Characterisation on the wide subcategories of `Fin∗`: let `W` be a class of maps of finite
pointed sets that contains the identities and is closed under composition, and
`SSet.arrowsSubcomplex W` the simplicial subset of `N(Fin∗)` of the simplices all of whose
arrows lie in `W`, the nerve of the subcategory with the maps of `W`. Its inclusion into
`N(Fin∗)` is always an inner fibration; it is an isofibration exactly when `W` contains every
isomorphism. So the isofibrations among these inclusions are those of the replete
subcategories. -/
theorem isIsofibration_arrowsSubcomplex_ι_iff {W : MorphismProperty FinPointed}
    (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    innerFibrations (arrowsSubcomplex.{u} W).ι ∧
      (IsIsofibration (arrowsSubcomplex.{u} W).ι ↔
        ∀ {a b : FinPointed} (f : a ⟶ b), IsIso f → W f) :=
  ⟨arrowsSubcomplex.innerFibrations_ι hid hcomp, arrowsSubcomplex.isIsofibration_ι_iff hid hcomp⟩

/-- Instance: the inclusion into `N(Fin∗)` of the nerve of the subcategory of the inert maps is
an isofibration: an isomorphism of finite pointed sets is inert. -/
theorem isIsofibration_arrowsSubcomplex_inert_ι :
    IsIsofibration (arrowsSubcomplex.{u} inert).ι :=
  (arrowsSubcomplex.isIsofibration_ι_iff FinPointed.inert_id FinPointed.inert_comp).2
    fun f _ => FinPointed.inert_of_isIso f

/-- Non-instance that is an inner fibration: let `X` be a simplicial set with a vertex and `B` a
type with two different points `b` and `b'`, and `N(B̃)` the nerve of the category with the
points of `B` as objects and exactly one map between any two of them. The map
`x ↦ (x, b) : X ⟶ X × N(B̃)` is an inner fibration and not an isofibration: the edge from
`(x₀, b)` to `(x₀, b')`, degenerate in `X`, is invertible and starts in the image, and no edge of
the image lies over it. So the lifting of invertible edges is not a consequence of the lifting
against inner horns. -/
theorem innerFibrations_and_not_isIsofibration_lift_id_const {X : SSet.{u}} (x₀ : X _⦋0⦌)
    {B : Type u} {b b' : B} (hb : b ≠ b') :
    innerFibrations (lift (𝟙 X) (const (ComposableArrows.mk₀ (Codiscrete.mk b))) :
        X ⟶ X ⊗ nerve (Codiscrete B)) ∧
      ¬ IsIsofibration (lift (𝟙 X) (const (ComposableArrows.mk₀ (Codiscrete.mk b))) :
        X ⟶ X ⊗ nerve (Codiscrete B)) :=
  ⟨innerFibrations_lift_id_const X _, not_isIsofibration_lift_id_const x₀ hb⟩

/-- Non-instance in which every edge lifts: the parity functor from the ordered set of natural
numbers to the category with two objects, `false` and `true`, and exactly one map between any two
of them, whose nerve is `SSet.coherentIso`. Its nerve is an inner fibration, and every edge of
the target whose source is the parity of a number `x` is the image of an edge with source `x`:
the edge from `x` to `x` or to `x + 1`. It is not an isofibration: the edge from `false` to
`true` is invertible, and its lifts, the edges from an even number to a larger odd one, are not
invertible. So an isofibration lifts invertible edges to invertible edges, not merely to
edges. -/
theorem innerFibrations_and_not_isIsofibration_nerveMap_parity :
    innerFibrations
        (nerveMap (Codiscrete.functor fun n : ℕ => ULift.up n.bodd : ℕ ⥤ WalkingIso.{0})) ∧
      (∀ (x : (nerve ℕ) _⦋0⦌) (e : coherentIso.{0} _⦋1⦌),
        coherentIso.{0}.δ 1 e =
            (nerveMap (Codiscrete.functor fun n : ℕ => ULift.up n.bodd :
              ℕ ⥤ WalkingIso.{0})).app _ x →
          ∃ e' : (nerve ℕ) _⦋1⦌, (nerve ℕ).δ 1 e' = x ∧
            (nerveMap (Codiscrete.functor fun n : ℕ => ULift.up n.bodd :
              ℕ ⥤ WalkingIso.{0})).app _ e' = e) ∧
      ¬ IsIsofibration
        (nerveMap (Codiscrete.functor fun n : ℕ => ULift.up n.bodd : ℕ ⥤ WalkingIso.{0})) :=
  ⟨innerFibrations_nerveMap_parity, exists_edge_lift_nerveMap_parity,
    not_isIsofibration_nerveMap_parity⟩

/-- The matching maps of a Joyal–Reedy fibrant simplicial object `E` at the levels `0` and `1`.
The boundary of the `0`-simplex is empty, so the matching object of level `0` is a point and the
condition at level `0` says that `E_0` is a quasi-category. The boundary of the `1`-simplex is
two points, so the matching object of level `1` is `E_0 × E_0`, with the matching map the pair
of the source and the target, and the condition at level `1` says that
`(d₁, d₀) : E_1 ⟶ E_0 × E_0` is an isofibration. -/
theorem isJoyalReedyFibrant_zero_one (E : SimplicialObject SSet.{u})
    (h : E.IsJoyalReedyFibrant) :
    Quasicategory (E.obj (op ⦋0⦌)) ∧
      IsIsofibration (lift (E.δ 1) (E.δ 0) : E.obj (op ⦋1⦌) ⟶ E.obj (op ⦋0⦌) ⊗ E.obj (op ⦋0⦌)) :=
  ⟨(isIsofibration_matchingMap_zero_iff E).1 (h 0), (isIsofibration_matchingMap_one_iff E).1 (h 1)⟩

/-- Non-instance with every level fibrant: the constant simplicial object on the nerve
`SSet.coherentIso` of the category with two objects and exactly one map between any two of
them. Each level is that nerve, a quasi-category, so its map to the point is an isofibration,
and the matching map of level `0` is an isofibration. The matching map of level `1` is the
diagonal of the nerve, which is not an isofibration: the edge of the product that is degenerate
in the first factor and the isomorphism in the second is invertible and starts on the diagonal,
and no edge of the diagonal lies over it. So the constant simplicial object is not Joyal–Reedy
fibrant: the condition is on the matching maps of all levels, not on the levels alone. -/
theorem not_isJoyalReedyFibrant_const_coherentIso :
    IsIsofibration (terminal.from coherentIso.{u}) ∧
      IsIsofibration (matchingMap 0 ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u})) ∧
      ¬ IsIsofibration (matchingMap 1 ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u})) ∧
      ¬ IsJoyalReedyFibrant ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u}) :=
  ⟨(SSet.isIsofibration_iff_quasicategory_of_isTerminal terminalIsTerminal _).2 inferInstance,
    (isIsofibration_matchingMap_zero_iff _).2
      (inferInstance : Quasicategory coherentIso.{u}),
    not_isIsofibration_matchingMap_one_const_coherentIso,
    fun h => not_isIsofibration_matchingMap_one_const_coherentIso (h 1)⟩

end Isofibrations

end CategoryTheory.SymmetricMonoidalLax.Sanity

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

section Codiscrete

/-- A simplicial set is codiscrete in the sense of maps: a map into it is the same as a labelling
of the vertices of its source. -/
structure HasVertexMaps (X : SSet.{u}) : Prop where
  ext {B : SSet.{u}} {f g : B ⟶ X} (h : ∀ b : B _⦋0⦌, f.app _ b = g.app _ b) : f = g
  exists_map {B : SSet.{u}} (h : B _⦋0⦌ → X _⦋0⦌) :
    ∃ f : B ⟶ X, ∀ b : B _⦋0⦌, f.app _ b = h b

/-- Maps agreeing at a vertex still agree there after composition. -/
theorem comp_app_congr {B X Y : SSet.{u}} {f g : B ⟶ X} (q : X ⟶ Y) {b : B _⦋0⦌}
    (h : f.app _ b = g.app _ b) : (f ≫ q).app _ b = (g ≫ q).app _ b :=
  congrArg (fun x => q.app (op ⦋0⦌) x) h

/-- The vertex picked by a composite is the image of the vertex. -/
theorem yonedaEquiv_symm_comp_eq {X Y : SSet.{u}} (x : X _⦋0⦌) (q : X ⟶ Y) :
    SSet.yonedaEquiv.symm x ≫ q = SSet.yonedaEquiv.symm (q.app _ x) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change q.app _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- Maps into `codisc T` are labellings of vertices. -/
theorem hasVertexMaps_codisc (T : Type u) : HasVertexMaps (codisc T) where
  ext h := codisc.hom_ext fun b => congrFun (h b) 0
  exists_map {B} h := ⟨codisc.ofVertices B fun b => h b 0, fun b => by
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact codisc.ofVertices_app_zero _ _ b⟩

/-- Two maps into `X ^ A` are equal once their values at pairs of vertices are. -/
theorem HasVertexMaps.vertex_ext {A X : SSet.{u}} (hX : HasVertexMaps X) {B : SSet.{u}}
    {f g : B ⟶ sHom A X}
    (h : ∀ (b : B _⦋0⦌) (a : A _⦋0⦌),
      ((f.app _ b : sHom A X _⦋0⦌) : A.HomObj X (coyoneda.obj (op (op ⦋0⦌)))).app _ (𝟙 _) a =
      ((g.app _ b : sHom A X _⦋0⦌) : A.HomObj X (coyoneda.obj (op (op ⦋0⦌)))).app _ (𝟙 _) a) :
    f = g :=
  MonoidalClosed.uncurry_injective (hX.ext fun x => h x.2 x.1)

/-- Mapping spaces into such a simplicial set are of the same kind. -/
theorem HasVertexMaps.sHom {X : SSet.{u}} (hX : HasVertexMaps X) (A : SSet.{u}) :
    HasVertexMaps (sHom A X) where
  ext h := hX.vertex_ext fun b a => by rw [h b]
  exists_map {B} h := by
    obtain ⟨k, hk⟩ := hX.exists_map (B := A ⊗ B) fun x =>
      ((h x.2 : SimplicialCategory.sHom A X _⦋0⦌) :
        A.HomObj X (coyoneda.obj (op (op ⦋0⦌)))).app _ (𝟙 _) x.1
    refine ⟨MonoidalClosed.curry k, fun b => ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    refine hX.vertex_ext fun v a => ?_
    obtain rfl : v = stdSimplex.objEquiv.symm (𝟙 _) :=
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    erw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    have e : ∀ F : B ⟶ SimplicialCategory.sHom A X,
        ((F.app _ b : SimplicialCategory.sHom A X _⦋0⦌) :
          A.HomObj X (coyoneda.obj (op (op ⦋0⦌)))).app _ (𝟙 _) a =
          (MonoidalClosed.uncurry F).app _ (a, b) := fun _ => rfl
    have e' : ∀ v : SimplicialCategory.sHom A X _⦋0⦌,
        (SimplicialCategory.sHom A X).map (𝟙 ⦋0⦌).op v = v := fun v => by simp
    erw [e', e']
    exact (e _).trans ((congrArg (fun q : A ⊗ B ⟶ X => q.app (op ⦋0⦌) (a, b))
      (MonoidalClosed.uncurry_curry k)).trans (hk (a, b)))

/-- The homotopy category of `codisc T` has exactly one morphism between any two objects. -/
theorem subsingleton_hom_ho_codisc (T : Type u) (x y : hoFunctor.obj (codisc T)) :
    Subsingleton (x ⟶ y) ∧ Nonempty (x ⟶ y) := by
  let V := (truncation 2).obj (codisc T)
  let ed : ∀ a b : (codisc T) _⦋0⦌, Truncated.Edge (X := V) a b := fun a b =>
    (Edge.mk (X := codisc T) (x₀ := a) (x₁ := b) (codisc.mk ![(a : Fin 1 → T) 0, (b : Fin 1 → T) 0])
      (funext fun j => by fin_cases j; rfl) (funext fun j => by fin_cases j; rfl)).toTruncated
  have hed : ∀ {a b : (codisc T) _⦋0⦌} (e : Truncated.Edge (X := V) a b), e = ed a b := by
    intro a b e
    apply Truncated.Edge.ext
    funext j
    fin_cases j
    · exact congrFun e.src_eq (0 : Fin 1)
    · exact congrFun e.tgt_eq (0 : Fin 1)
  let canon : ∀ x y : V.HomotopyCategory, x ⟶ y := fun x y =>
    Truncated.HomotopyCategory.homMk (ed x.as.as y.as.as)
  let W : MorphismProperty V.HomotopyCategory := fun x y f => f = canon x y
  have hid (x : V.HomotopyCategory) : canon x x = 𝟙 x := by
    change Truncated.HomotopyCategory.homMk (ed x.as.as x.as.as) = _
    rw [← hed (Truncated.Edge.id x.as.as)]
    exact Truncated.HomotopyCategory.homMk_id x.as.as
  have hcomp (x y z : V.HomotopyCategory) : canon x y ≫ canon y z = canon x z := by
    have c : Edge.CompStruct
        (Edge.ofTruncated (ed x.as.as y.as.as)) (Edge.ofTruncated (ed y.as.as z.as.as))
        (Edge.ofTruncated (ed x.as.as z.as.as)) :=
      Edge.CompStruct.mk (codisc.mk ![(x.as.as : Fin 1 → T) 0, (y.as.as : Fin 1 → T) 0,
        (z.as.as : Fin 1 → T) 0])
        (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
        (funext fun j => by fin_cases j <;> rfl)
    exact Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
  have : W.IsMultiplicative :=
    { id_mem := fun x => (hid x).symm
      comp_mem := fun {x y z} f g hf hg => by
        change f ≫ g = canon x z
        rw [show f = canon x y from hf, show g = canon y z from hg, hcomp] }
  have htop : W = ⊤ := Truncated.HomotopyCategory.morphismProperty_eq_top fun e => by
    change _ = Truncated.HomotopyCategory.homMk _
    exact congrArg Truncated.HomotopyCategory.homMk (hed e)
  have key : ∀ f : x ⟶ y, f = canon x y := fun f =>
    (congrFun (congrFun (congrFun htop x) y) f).mpr trivial
  exact ⟨⟨fun f g => (key f).trans (key g).symm⟩, ⟨canon x y⟩⟩

/-- The homotopy category of such a simplicial set has exactly one morphism between any two
objects. -/
theorem HasVertexMaps.subsingleton_hom_ho {X : SSet.{u}} (hX : HasVertexMaps X)
    (x y : hoFunctor.obj X) : Subsingleton (x ⟶ y) ∧ Nonempty (x ⟶ y) := by
  let φ : X ⟶ codisc (X _⦋0⦌) := codisc.ofVertices X id
  obtain ⟨ψ, hψ⟩ := hX.exists_map (B := codisc (X _⦋0⦌)) fun v => v 0
  have : IsIso φ := ⟨ψ, hX.ext fun a => (hψ _).trans (codisc.ofVertices_app_zero _ _ a),
    codisc.hom_ext fun v => (codisc.ofVertices_app_zero X id (ψ.app _ v)).trans (hψ v)⟩
  let F := Cat.equivOfIso (asIso (hoFunctor.map φ))
  obtain ⟨h1, ⟨f⟩⟩ := subsingleton_hom_ho_codisc _ (F.functor.obj x) (F.functor.obj y)
  exact ⟨⟨fun a b => F.functor.map_injective (Subsingleton.elim _ _)⟩, ⟨F.functor.preimage f⟩⟩

/-- Every map between such simplicial sets with nonempty source is a categorical equivalence. -/
theorem HasVertexMaps.isCategoricalEquivalence {X Y : SSet.{u}} (hX : HasVertexMaps X)
    (hY : HasVertexMaps Y) [Nonempty (X _⦋0⦌)] (f : X ⟶ Y) :
    SSet.IsCategoricalEquivalence f := fun A => by
  have hs := (hX.sHom A).subsingleton_hom_ho
  have ht := (hY.sHom A).subsingleton_hom_ho
  exact
    { faithful := ⟨fun {a b} _ _ _ => (hs a b).1.elim _ _⟩
      full := ⟨fun {a b} g => ⟨(hs a b).2.some, (ht _ _).1.elim _ _⟩⟩
      essSurj := ⟨fun d => by
        let c : hoFunctor.obj (SimplicialCategory.sHom A X) :=
          (hoFunctor.obj.equiv _).symm
            ((MonoidalClosed.curry (SSet.const (Classical.arbitrary (X _⦋0⦌))) :
              Δ[0] ⟶ SimplicialCategory.sHom A X).app _ (stdSimplex.objEquiv.symm (𝟙 _)))
        refine ⟨c, ⟨⟨(ht _ _).2.some, (ht _ _).2.some, ?_, ?_⟩⟩⟩ <;> exact (ht _ _).1.elim _ _⟩ }

/-- Products of such simplicial sets are of the same kind. -/
theorem HasVertexMaps.of_isLimit_fan {ι : Type*} {Y : ι → SSet.{u}} {c : Fan Y}
    (hc : IsLimit c) (hY : ∀ i, HasVertexMaps (Y i)) : HasVertexMaps c.pt where
  ext h := hc.hom_ext fun ⟨i⟩ => (hY i).ext fun b => by
    exact comp_app_congr _ (h b)
  exists_map {B} h := by
    choose g hg using fun i => (hY i).exists_map (B := B) fun b => (c.proj i).app _ (h b)
    refine ⟨Fan.IsLimit.lift hc g, fun b => SSet.yonedaEquiv.symm.injective
      (hc.hom_ext fun ⟨i⟩ => ?_)⟩
    have e := congrArg (fun q => q.app (op ⦋0⦌) b) (Fan.IsLimit.fac hc g i)
    erw [yonedaEquiv_symm_comp_eq, yonedaEquiv_symm_comp_eq]
    exact congrArg _ (e.trans (hg i b))

/-- The comma object of two identities of such a simplicial set is of the same kind. -/
theorem HasVertexMaps.comma {X : SSet.{u}} (hX : HasVertexMaps X) :
    HasVertexMaps (SSet.comma (𝟙 X) (𝟙 X)) where
  ext h := pullback.hom_ext ((hX.sHom _).ext fun b => by
      exact comp_app_congr _ (h b))
    (CartesianMonoidalCategory.hom_ext _ _
      (hX.ext fun b => comp_app_congr _ (comp_app_congr _ (h b)))
      (hX.ext fun b => comp_app_congr _ (comp_app_congr _ (h b))))
  exists_map {B} h := by
    obtain ⟨f, hf⟩ := (hX.sHom Δ[1]).exists_map (B := B) fun b =>
      (SSet.comma.toArrow (𝟙 X) (𝟙 X)).app _ (h b)
    obtain ⟨g₁, hg₁⟩ := hX.exists_map (B := B) fun b =>
      ((SSet.comma.toProd (𝟙 X) (𝟙 X)).app _ (h b)).1
    obtain ⟨g₂, hg₂⟩ := hX.exists_map (B := B) fun b =>
      ((SSet.comma.toProd (𝟙 X) (𝟙 X)).app _ (h b)).2
    have hfg : ∀ b, (lift g₁ g₂).app _ b = (SSet.comma.toProd (𝟙 X) (𝟙 X)).app _ (h b) :=
      fun b => Prod.ext (hg₁ b) (hg₂ b)
    have cond := pullback.condition (f := lift (X.evVertex 0) (X.evVertex 1))
      (g := (𝟙 X ≫ X.toEHomStdSimplexZero) ⊗ₘ (𝟙 X ≫ X.toEHomStdSimplexZero))
    have w : f ≫ lift (X.evVertex 0) (X.evVertex 1) =
        lift g₁ g₂ ≫ ((𝟙 X ≫ X.toEHomStdSimplexZero) ⊗ₘ (𝟙 X ≫ X.toEHomStdSimplexZero)) := by
      have hb : ∀ b : B _⦋0⦌,
          (f ≫ lift (X.evVertex 0) (X.evVertex 1)).app _ b =
          (lift g₁ g₂ ≫ ((𝟙 X ≫ X.toEHomStdSimplexZero) ⊗ₘ
            (𝟙 X ≫ X.toEHomStdSimplexZero))).app _ b := by
        intro b
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
          ConcreteCategory.comp_apply, hfg, hf]
        exact congrArg (fun q => q.app (op ⦋0⦌) (h b)) cond
      apply CartesianMonoidalCategory.hom_ext
      · exact (hX.sHom _).ext fun b => comp_app_congr _ (hb b)
      · exact (hX.sHom _).ext fun b => comp_app_congr _ (hb b)
    refine ⟨pullback.lift f (lift g₁ g₂) w, fun b => SSet.yonedaEquiv.symm.injective
      (pullback.hom_ext ?_ ?_)⟩
    · erw [yonedaEquiv_symm_comp_eq, yonedaEquiv_symm_comp_eq]
      exact congrArg _ <| (congrArg (fun q => q.app (op ⦋0⦌) b) (pullback.lift_fst f (lift g₁ g₂) w)).trans (hf b)
    · erw [yonedaEquiv_symm_comp_eq, yonedaEquiv_symm_comp_eq]
      exact congrArg _ <| (congrArg (fun q => q.app (op ⦋0⦌) b) (pullback.lift_snd f (lift g₁ g₂) w)).trans (hfg b)

/-- The codiscrete simplicial set on two vertices. -/
abbrev twoPoints : SSet.{u} := codisc (ULift.{u} Bool)

/-- The constant bisimplicial set at two vertices joined by an isomorphism is an (∞,2)-category:
its Segal maps are equivalences and all its 1-morphisms are invertible. -/
theorem isInfinityTwoCategory_const_twoPoints :
    SimplicialObject.IsInfinityTwoCategory
      ((Functor.const SimplexCategoryᵒᵖ).obj twoPoints.{u}) := by
  have hK : KanComplex twoPoints.{u} := codisc.kanComplex _
  have hJ := hasVertexMaps_codisc (ULift.{u} Bool)
  have : Nonempty (twoPoints.{u} _⦋0⦌) := ⟨codisc.mk fun _ => ⟨true⟩⟩
  let cp : twoPoints.{u} ⟶ SimplicialCategory.sHom Δ[1] twoPoints :=
    twoPoints.toEHomStdSimplexZero ≫
      eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _
  have hcp (i : Fin 2) : cp ≫ twoPoints.{u}.evVertex i = twoPoints.toEHomStdSimplexZero := by
    rw [SSet.evVertex, Category.assoc, ← eHomWhiskerRight_comp,
      show SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 Δ[0] from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, eHomWhiskerRight_id, Category.comp_id]
  refine
    { quasicategory := fun _ => inferInstanceAs (Quasicategory twoPoints.{u})
      kanComplex_zero := hK
      segal := fun n₁ n₂ => ?_
      complete := ?_ }
  · refine ⟨pullback.lift cp (lift (𝟙 _) (𝟙 _)) ?_, pullback.lift_snd _ _ _,
      (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm,
      hJ.isCategoricalEquivalence hJ.comma _⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [hcp]
  · let E : SimplicialObject SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj twoPoints
    have hall (U : SimplexCategoryᵒᵖ) (x : twoPoints.{u}.obj U) :
        x ∈ E.invertibleOneMorphisms.obj U := by
      intro f
      refine ⟨?_, ?_⟩
      · let α : twoPoints.{u} _⦋0⦌ := (twoPoints.δ 1) (twoPoints.map f.op x)
        exact ⟨α, α, α, α, α, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
          ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
      · let w : Fin 2 → ULift.{u} Bool := codisc.vertices (twoPoints.map f.op x)
        exact ⟨{
          inv := Edge.mk (codisc.mk ![w 1, w 0]) (funext fun j => by fin_cases j; rfl)
            (funext fun j => by fin_cases j; rfl)
          homInvId := Edge.CompStruct.mk (codisc.mk ![w 0, w 1, w 0])
            (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
            (funext fun j => by fin_cases j <;> rfl)
          invHomId := Edge.CompStruct.mk (codisc.mk ![w 1, w 0, w 1])
            (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
            (funext fun j => by fin_cases j <;> rfl) }⟩
    let g : E _⦋0⦌ ⟶ E.invertibleOneMorphisms.toSSet :=
      SSet.Subcomplex.lift (𝟙 _) (by rintro U _ ⟨x, rfl⟩; exact hall U x)
    have : IsIso g := ⟨E.invertibleOneMorphisms.ι, SSet.Subcomplex.lift_ι _ _,
      (cancel_mono E.invertibleOneMorphisms.ι).1 (by
        simp only [g, Category.assoc, Category.id_comp]
        erw [SSet.Subcomplex.lift_ι, Category.comp_id])⟩
    exact ⟨g, SSet.Subcomplex.lift_ι _ _,
      RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.isCategoricalEquivalence_of_isIso g⟩

/-- Example, with Segal maps that are not isomorphisms: a contractible groupoid with two objects
in every level `⟨n⟩`, constant in the Γ-direction. The Segal map compares it with its `n`-th
power, an equivalence for every `n` and an isomorphism for `n = 1` alone. -/
def twoPointsSymmetricMonoidal : SymmetricMonoidalInfinityTwoCategory.{u} where
  toGammaObject := (Functor.const FinPointed).obj ((Functor.const SimplexCategoryᵒᵖ).obj twoPoints)
  isInfinityTwoCategory _ := isInfinityTwoCategory_const_twoPoints
  segal n k := by
    have : Nonempty (twoPoints.{u} _⦋0⦌) := ⟨codisc.mk fun _ => ⟨true⟩⟩
    refine (hasVertexMaps_codisc _).isCategoricalEquivalence ?_ _
    exact HasVertexMaps.of_isLimit_fan (isLimitFanMkObjOfIsLimit
      ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj k) _ _
      (productIsProduct fun _ : Fin n => (Functor.const SimplexCategoryᵒᵖ).obj twoPoints.{u}))
      fun _ => hasVertexMaps_codisc _

/-- A symmetric monoidal (∞,2)-category need not be strict: in the model with two isomorphic
objects `S⟨0⟩` has two objects and the empty product one, so that this Segal map is no
isomorphism. -/
theorem exists_segalMap_not_isIso :
    ∃ S : SymmetricMonoidalInfinityTwoCategory.{u},
      ¬ IsIso ((S.toGammaObject.segalMap 0).app (op ⦋0⦌)) := by
  refine ⟨twoPointsSymmetricMonoidal, fun h => ?_⟩
  have hs := subsingleton_emptyProduct
    ((Functor.const SimplexCategoryᵒᵖ).obj twoPoints.{u}) (op ⦋0⦌)
  have hb := ((isIso_iff_bijective _).1
    ((NatTrans.isIso_iff_isIso_app _).1 h (op ⦋0⦌))).1
      (a₁ := codisc.mk fun _ => ⟨true⟩) (a₂ := codisc.mk fun _ => ⟨false⟩) (@Subsingleton.elim _ hs _ _)
  exact absurd (congrArg ULift.down (congrFun hb (0 : Fin 1))) (by decide)

end Codiscrete

section Sparse

/-- Tuples of natural numbers, ordered so that two distinct tuples compare only if the larger one
has at most one nonzero entry. -/
structure SparseTuple (a : FinPointed) where
  entry : Fin a → ℕ

instance (a : FinPointed) : PartialOrder (SparseTuple a) where
  le x y := x = y ∨ ((∀ i, x.entry i ≤ y.entry i) ∧
    ∀ i j, y.entry i ≠ 0 → y.entry j ≠ 0 → i = j)
  le_refl x := Or.inl rfl
  le_trans x y z := by
    rintro (rfl | ⟨h, h'⟩) (rfl | ⟨k, k'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, k'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inr ⟨fun i => (h i).trans (k i), k'⟩
  le_antisymm x y := by
    rintro (rfl | ⟨h, -⟩) (h₁ | ⟨k, -⟩)
    · rfl
    · rfl
    · exact h₁.symm
    · cases x; cases y; congr; funext i; exact le_antisymm (h i) (k i)

/-- A pointed map adds up the entries over each fibre. -/
def sparsePush {a b : FinPointed} (f : a ⟶ b) : SparseTuple a →o SparseTuple b where
  toFun x := ⟨fun j => ∑ i, if f.hom.toFun (some i) = some j then x.entry i else 0⟩
  monotone' x y := by
    rintro (rfl | ⟨h, h'⟩)
    · exact le_rfl
    refine Or.inr ⟨fun j => ?_, fun j j' hj hj' => ?_⟩
    · dsimp only
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact h i
      · exact le_rfl
    · dsimp only at hj hj'
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      obtain ⟨i', -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
      rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hi hi'
      obtain rfl := h' i i' hi.2 hi'.2
      exact Option.some.inj (hi.1.symm.trans hi'.1)

/-- The identity adds nothing. -/
theorem sparsePush_id (a : FinPointed) (x : SparseTuple a) : sparsePush (𝟙 a) x = x := by
  cases x
  simp [sparsePush]

/-- Adding up over fibres is functorial. -/
theorem sparsePush_comp {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c) (x : SparseTuple a) :
    sparsePush (f ≫ g) x = sparsePush g (sparsePush f x) :=
  congrArg SparseTuple.mk
    (RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.gammaMap_comp ℕ f g x.entry)

/-- The Γ-object `⟨n⟩ ↦ ℕⁿ` in which a chain may increase only towards tuples with at most one
nonzero entry; each row is discrete. -/
def sparseGamma : GammaObject (SimplicialObject SSet.{0}) where
  obj a := ((SimplicialObject.whiskering (Type 0) SSet.{0}).obj
    (Functor.const SimplexCategoryᵒᵖ)).obj
      { obj := fun n => Fin (n.unop.len + 1) →o SparseTuple a
        map := fun g => TypeCat.ofHom fun c => c.comp g.unop.toOrderHom }
  map f := ((SimplicialObject.whiskering (Type 0) SSet.{0}).obj
    (Functor.const SimplexCategoryᵒᵖ)).map
      { app := fun _ => TypeCat.ofHom fun c => (sparsePush f).comp c }
  map_id a := by
    ext n m c
    exact OrderHom.ext _ _ (funext fun j => sparsePush_id a _)
  map_comp f g := by
    ext n m c
    exact OrderHom.ext _ _ (funext fun j => sparsePush_comp f g _)

/-- The levels of `sparseGamma` are the (∞,2)-categories of partially ordered sets. -/
theorem isInfinityTwoCategory_sparseGamma (n : FinPointed) :
    (sparseGamma.obj n).IsInfinityTwoCategory :=
  isInfinityTwoCategory_levelwiseDiscrete_chains (SparseTuple n)

/-- In the row `0` the Segal maps of `sparseGamma` are isomorphisms. -/
theorem isCategoricalEquivalence_segalMap_sparseGamma_zero (n : ℕ) :
    IsCategoricalEquivalence ((sparseGamma.segalMap n).app (op ⦋0⦌)) := by
  have entry_proj : ∀ (i : Fin n) (x : SparseTuple (of n)) (t : Fin 1),
      (sparsePush (proj n i) x).entry t = x.entry i := fun i x t =>
    RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.gammaMap_proj ℕ n i x.entry t
  let c : Fan fun _ : Fin n => (sparseGamma.obj (of 1)).obj (op ⦋0⦌) :=
    Fan.mk ((sparseGamma.obj (of n)).obj (op ⦋0⦌)) fun i =>
      (sparseGamma.map (proj n i)).app (op ⦋0⦌)
  have hc : IsLimit c := evaluationJointlyReflectsLimits _ fun m =>
    { lift := fun s => TypeCat.ofHom fun y =>
        (OrderHom.const (Fin 1) (⟨fun i =>
          ((show Fin 1 →o SparseTuple (of 1) from s.π.app ⟨i⟩ y) 0).entry 0⟩ :
            SparseTuple (of n)) : Fin 1 →o SparseTuple (of n))
      fac := by
        rintro s ⟨i⟩
        ext y
        refine OrderHom.ext _ _ (funext fun (j : Fin 1) => ?_)
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact congrArg SparseTuple.mk (funext fun t => (entry_proj i _ t).trans
          (congrArg ((show Fin 1 →o SparseTuple (of 1) from s.π.app ⟨i⟩ y) 0).entry
            (Subsingleton.elim _ t)))
      uniq := by
        intro s f hf
        ext y
        refine OrderHom.ext _ _ (funext fun (j : Fin 1) => ?_)
        obtain rfl : j = 0 := Subsingleton.elim _ _
        refine congrArg SparseTuple.mk (funext fun i => ?_)
        have h := ConcreteCategory.congr_hom (hf ⟨i⟩) y
        exact (entry_proj i _ 0).symm.trans
          (congrArg (fun q : Fin 1 →o SparseTuple (of 1) => (q 0).entry 0) h) }
  have e : (sparseGamma.segalMap n).app (op ⦋0⦌) = (hc.conePointUniqueUpToIso
      (isLimitFanMkObjOfIsLimit ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌)) _ _
        (productIsProduct fun _ : Fin n => sparseGamma.obj (of 1)))).hom := by
    apply (isLimitFanMkObjOfIsLimit ((evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌)) _ _
      (productIsProduct fun _ : Fin n => sparseGamma.obj (of 1))).hom_ext
    rintro ⟨i⟩
    rw [IsLimit.conePointUniqueUpToIso_hom_comp]
    exact NatTrans.congr_app
      (limit.lift_π _ _ : sparseGamma.segalMap n ≫ Pi.π _ i = sparseGamma.map (proj n i))
      (op ⦋0⦌)
  rw [e]
  exact RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.isCategoricalEquivalence_of_isIso _

/-- A categorical equivalence reaches every vertex up to a labelling monotone along edges. -/
theorem exists_label_le_of_isCategoricalEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) {P : Type*} [Preorder P] (ℓ : Y _⦋0⦌ → P)
    (hℓ : ∀ e : Y _⦋1⦌, ℓ (Y.δ 1 e) ≤ ℓ (Y.δ 0 e)) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, ℓ (f.app _ x) ≤ ℓ y ∧ ℓ y ≤ ℓ (f.app _ x) := by
  have : (hoEHomMap Δ[0] f).IsEquivalence := hf Δ[0]
  let ℓ' : (sHom Δ[0] Y) _⦋0⦌ → P := fun v => ℓ ((evPoint Y).app _ v)
  have hℓ' : ∀ e : (sHom Δ[0] Y) _⦋1⦌,
      ℓ' ((sHom Δ[0] Y).δ 1 e) ≤ ℓ' ((sHom Δ[0] Y).δ 0 e) := by
    intro e
    have h1 : (evPoint Y).app _ ((sHom Δ[0] Y).δ 1 e) = Y.δ 1 ((evPoint Y).app _ e) :=
      ConcreteCategory.congr_hom ((evPoint Y).naturality (SimplexCategory.δ 1).op) e
    have h0 : (evPoint Y).app _ ((sHom Δ[0] Y).δ 0 e) = Y.δ 0 ((evPoint Y).app _ e) :=
      ConcreteCategory.congr_hom ((evPoint Y).naturality (SimplexCategory.δ 0).op) e
    change ℓ _ ≤ ℓ _
    rw [h1, h0]
    exact hℓ _
  let G := hoLabel (sHom Δ[0] Y) ℓ' hℓ'
  let o : hoFunctor.obj (sHom Δ[0] Y) :=
    SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Δ[0] Y))
      (Y.toEHomStdSimplexZero.app _ y)
  obtain ⟨v, hv⟩ := SSet.Truncated.HomotopyCategory.mk_surjective
    ((hoEHomMap Δ[0] f).objPreimage o)
  let i := (hoEHomMap Δ[0] f).objObjPreimageIso o
  rw [← hv] at i
  have hy : G.obj o = ℓ y := (hoLabel_obj _ ℓ' hℓ' _).trans (congrArg ℓ
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (toEHomStdSimplexZero_evPoint Y) (op ⦋0⦌)) y))
  have hx : G.obj ((hoEHomMap Δ[0] f).obj (SSet.Truncated.HomotopyCategory.mk v)) =
      ℓ (f.app _ ((evPoint X).app _ v)) := rfl
  have hl := leOfHom (G.map i.hom)
  have hr := leOfHom (G.map i.inv)
  exact ⟨(evPoint X).app _ v, by rwa [hy, hx] at hl, by rwa [hy, hx] at hr⟩

/-- In row `1` the Segal map at `⟨2⟩` is no equivalence: the pair of chains `0 ≤ 1`, `0 ≤ 1`
comes from no chain of `⟨2⟩`, as `(1, 1)` has two nonzero entries. -/
theorem not_isCategoricalEquivalence_segalMap_sparseGamma_one :
    ¬ IsCategoricalEquivalence ((sparseGamma.segalMap 2).app (op ⦋1⦌)) := by
  intro hf
  let Y : SSet.{0} := (∏ᶜ fun _ : Fin 2 => sparseGamma.obj (of 1)).obj (op ⦋1⦌)
  let π (i : Fin 2) : Y ⟶ (sparseGamma.obj (of 1)).obj (op ⦋1⦌) :=
    (Pi.π (fun _ : Fin 2 => sparseGamma.obj (of 1)) i).app (op ⦋1⦌)
  let ℓ : Y _⦋0⦌ → Fin 2 → (Fin (1 + 1) →o SparseTuple (of 1)) := fun v i => (π i).app _ v
  have hℓ : ∀ e : Y _⦋1⦌, ℓ (Y.δ 1 e) ≤ ℓ (Y.δ 0 e) := fun e i => le_of_eq
    ((ConcreteCategory.congr_hom ((π i).naturality (SimplexCategory.δ 1).op) e).trans
      (ConcreteCategory.congr_hom ((π i).naturality (SimplexCategory.δ 0).op) e).symm)
  let up : Fin (1 + 1) →o SparseTuple (of 1) :=
    ⟨fun j => ⟨fun _ => (j : ℕ)⟩, fun j j' h =>
      Or.inr ⟨fun _ => h, fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩⟩
  let F := (evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋1⦌) ⋙
    (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  have hY := isLimitFanMkObjOfIsLimit F _ _
    (productIsProduct fun _ : Fin 2 => sparseGamma.obj (of 1))
  let y : Y _⦋0⦌ := Fan.IsLimit.lift hY
    (fun _ => TypeCat.ofHom fun _ : PUnit.{1} => (up : Fin (1 + 1) →o SparseTuple (of 1))) PUnit.unit
  obtain ⟨x, h₁, h₂⟩ := exists_label_le_of_isCategoricalEquivalence hf ℓ hℓ y
  let x' : Fin (1 + 1) →o SparseTuple (of 2) := x
  have hy (i : Fin 2) : (ℓ y i : Fin (1 + 1) →o SparseTuple (of 1)) = up :=
    ConcreteCategory.congr_hom (Fan.IsLimit.fac hY
      (fun _ => TypeCat.ofHom fun _ : PUnit.{1} => (up : Fin (1 + 1) →o SparseTuple (of 1))) i)
      PUnit.unit
  have hx (i : Fin 2) : ℓ (((sparseGamma.segalMap 2).app (op ⦋1⦌)).app _ x) i =
      (sparsePush (proj 2 i)).comp x' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (limit.lift_π _ _ : sparseGamma.segalMap 2 ≫ Pi.π _ i = _) (op ⦋1⦌)) (op ⦋0⦌)) x
  have key (i j : Fin 2) : (x' j).entry i = j := by
    have h := le_antisymm (h₁ i) (h₂ i)
    rw [hx, hy] at h
    exact (RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax.gammaMap_proj ℕ 2 i _ 0).symm.trans
      (congrArg (fun q : Fin (1 + 1) →o SparseTuple (of 1) => (q j).entry 0) h)
  rcases x'.monotone (show (0 : Fin 2) ≤ 1 by decide) with h | ⟨-, h⟩
  · exact absurd ((key 0 0).symm.trans ((congrArg (fun q => SparseTuple.entry q 0) h).trans (key 0 1)))
      (by decide)
  · exact absurd (h 0 1 (by rw [key]; decide) (by rw [key]; decide)) (by decide)

/-- Non-example: the levels of `sparseGamma` are (∞,2)-categories and its Segal maps are
equivalences on objects (row `0`), yet it underlies no symmetric monoidal (∞,2)-category, since
1-morphisms do not multiply: the Segal condition is on every row. -/
theorem sparseGamma_levels_segal_zero_and_not_exists :
    (∀ n : FinPointed, (sparseGamma.obj n).IsInfinityTwoCategory) ∧
      (∀ n : ℕ, IsCategoricalEquivalence ((sparseGamma.segalMap n).app (op ⦋0⦌))) ∧
      ¬ ∃ S : SymmetricMonoidalInfinityTwoCategory.{0}, S.toGammaObject = sparseGamma := by
  refine ⟨isInfinityTwoCategory_sparseGamma, isCategoricalEquivalence_segalMap_sparseGamma_zero,
    ?_⟩
  rintro ⟨S, hS⟩
  have := S.segal 2 (op ⦋1⦌)
  rw [hS] at this
  exact not_isCategoricalEquivalence_segalMap_sparseGamma_one this

end Sparse

end CategoryTheory.SymmetricMonoidalLax.Sanity

namespace CategoryTheory.SymmetricMonoidalLax.Sanity

open HigherCat RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax SimplicialCategory

section TwoCells

variable (Q : Type u) [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- The homomorphism `Qᵃ → Qᵇ` of a pointed map `f : ⟨a⟩ → ⟨b⟩`, summing over its fibres,
written multiplicatively. -/
def fibreSumHom {a b : FinPointed} (f : a ⟶ b) :
    Multiplicative (Fin a → Q) →* Multiplicative (Fin b → Q) :=
  AddMonoidHom.toMultiplicative
    { toFun := gammaMap Q f
      map_zero' := by funext j; simp [gammaMap]
      map_add' := fun x y => by
        funext j
        simp only [gammaMap, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp }

/-- The homomorphism of a pointed map is monotone. -/
theorem fibreSumHom_monotone {a b : FinPointed} (f : a ⟶ b) : Monotone (fibreSumHom Q f) :=
  fun _ _ h => gammaMap_mono Q f h

/-- The Γ-object `⟨n⟩ ↦ Qⁿ` of an ordered commutative monoid, each `Qⁿ` read as a one-object
2-category: its 1-morphisms are the elements, composed by addition, with a 2-morphism `p ⟶ q`
when `p ≤ q`. The row `k` is the nerve of the preorder of strings of `k` elements, so the
2-morphisms lie in the inner direction. -/
def oneObjectGamma : GammaObject (SimplicialObject SSet.{u}) where
  obj a := monoidChainNerve (Multiplicative (Fin a → Q))
  map {a b} f :=
    { app := fun k => nerveMap
        (MonoidChain.mapHom (fibreSumHom Q f) (fibreSumHom_monotone Q f) k.unop.len).monotone.functor
      naturality := fun _ _ _ => rfl }
  map_id a := by
    ext k l c
    refine nerve.ext_of_isThin (funext fun t => Subtype.ext (funext fun i => funext fun j => ?_))
    exact gammaMap_id Q a _
  map_comp f g := by
    ext k l c
    refine nerve.ext_of_isThin (funext fun t => Subtype.ext (funext fun i => funext fun j => ?_))
    exact gammaMap_comp Q f g _

/-- The fan `Qⁿ → Q` is a product in bisimplicial sets: a string in `Qⁿ` is an `n`-tuple of
strings in `Q`, compared coordinatewise. -/
def isLimitOneObjectFan (n : ℕ) :
    IsLimit (Fan.mk ((oneObjectGamma Q).obj (of n))
      fun i => (oneObjectGamma Q).map (proj n i)) :=
  evaluationJointlyReflectsLimits _ fun k => evaluationJointlyReflectsLimits _ fun l =>
    { lift := fun s => TypeCat.ofHom fun y =>
        (Monotone.functor (f := fun t : Fin (l.unop.len + 1) =>
          (⟨fun i j => Multiplicative.ofAdd fun r : Fin n => Multiplicative.toAdd
              (((show Fin (l.unop.len + 1) ⥤ MonoidChain (Multiplicative (Fin 1 → Q)) k.unop.len
                from s.π.app ⟨r⟩ y).obj t).1 i j) 0,
            fun i j h => by
              refine congrArg Multiplicative.ofAdd (funext fun r => ?_)
              rw [((show Fin (l.unop.len + 1) ⥤ MonoidChain (Multiplicative (Fin 1 → Q)) k.unop.len
                from s.π.app ⟨r⟩ y).obj t).2.1 i j h]
              rfl,
            fun i j m h h' => by
              refine congrArg Multiplicative.ofAdd (funext fun r => ?_)
              exact congr_fun (congrArg Multiplicative.toAdd
                (((show Fin (l.unop.len + 1) ⥤ MonoidChain (Multiplicative (Fin 1 → Q)) k.unop.len
                from s.π.app ⟨r⟩ y).obj t).2.2 i j m h h')) 0⟩ :
            MonoidChain (Multiplicative (Fin n → Q)) k.unop.len))
          fun t t' h i j r => (leOfHom ((show Fin (l.unop.len + 1) ⥤
            MonoidChain (Multiplicative (Fin 1 → Q)) k.unop.len
              from s.π.app ⟨r⟩ y).map (homOfLE h))) i j 0)
      fac := by
        rintro s ⟨r⟩
        ext y
        refine nerve.ext_of_isThin (funext fun t => Subtype.ext (funext fun i => funext fun j =>
          congrArg Multiplicative.ofAdd (funext fun z => ?_)))
        exact (gammaMap_proj Q n r _ z).trans (congrArg _ (Subsingleton.elim 0 z))
      uniq := by
        intro s m hm
        ext y
        refine nerve.ext_of_isThin (funext fun t => Subtype.ext (funext fun i => funext fun j =>
          congrArg Multiplicative.ofAdd (funext fun r => ?_)))
        have h := congrArg (fun c => Multiplicative.toAdd ((c : Fin (l.unop.len + 1) ⥤
          MonoidChain (Multiplicative (Fin 1 → Q)) k.unop.len).obj t).1 i j 0)
          (ConcreteCategory.congr_hom (hm ⟨r⟩) y)
        exact (gammaMap_proj Q n r _ 0).symm.trans h }

/-- The Segal maps of `oneObjectGamma Q` are isomorphisms. -/
theorem isIso_oneObjectSegalMap (n : ℕ) : IsIso ((oneObjectGamma Q).segalMap n) := by
  have e : (oneObjectGamma Q).segalMap n =
      ((isLimitOneObjectFan Q n).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply limit.hom_ext
    rintro ⟨i⟩
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
  rw [e]
  infer_instance

/-- An ordered commutative monoid without non-zero units as a symmetric monoidal
(∞,2)-category with one object, its 2-morphisms the order relations. -/
def ofOrderedOneObject (hQ : ∀ a b : Q, a + b = 0 → a = 0) :
    SymmetricMonoidalInfinityTwoCategory.{u} where
  toGammaObject := oneObjectGamma Q
  isInfinityTwoCategory n :=
    (SSet.Sanity.isInfinityTwoCategory_monoidChainNerve_iff _).2 fun a ha => by
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
      exact congrArg Multiplicative.ofAdd
        (funext fun i => hQ _ _ (congr_fun (congrArg Multiplicative.toAdd hb) i))
  segal n k := by
    have := isIso_oneObjectSegalMap Q n
    exact isCategoricalEquivalence_of_isIso _

/-- The tensor product of `ofOrderedOneObject` adds strings of 1-morphisms entrywise, hence
also the 2-morphisms between them. -/
theorem oneObjectGamma_fold {k l : SimplexCategoryᵒᵖ}
    (c : (nerve (MonoidChain (Multiplicative (Fin 2 → Q)) k.unop.len)).obj l)
    (t : Fin (l.unop.len + 1)) (i j : Fin (k.unop.len + 1)) :
    Multiplicative.toAdd (((show Fin (l.unop.len + 1) ⥤
        MonoidChain (Multiplicative (Fin 1 → Q)) k.unop.len from
      (((oneObjectGamma Q).map (fold 2)).app k).app l c).obj t).1 i j) 0 =
      Multiplicative.toAdd ((c.obj t).1 i j) 0 + Multiplicative.toAdd ((c.obj t).1 i j) 1 := by
  change gammaMap Q (fold 2) _ 0 = _
  simp [gammaMap, fold, ofPartial, Fin.sum_univ_two]

end TwoCells

/-- MODEL: `(ℕ, +, ≤)` as a symmetric monoidal (∞,2)-category with one object: its 1-morphisms
are the natural numbers, with a 2-morphism `p ⟶ q` exactly when `p ≤ q`. -/
def natOneObjectSymmetricMonoidal : SymmetricMonoidalInfinityTwoCategory.{0} :=
  ofOrderedOneObject ℕ fun _ _ h => (Nat.add_eq_zero_iff.1 h).1

/-- The string of one step `p` in the model. -/
def natOneStep (p : ℕ) : MonoidChain (Multiplicative (Fin 1 → ℕ)) 1 :=
  MonoidChain.ofList [Multiplicative.ofAdd fun _ => p] 1

/-- In the model the strings of one step are ordered as the natural numbers. -/
theorem natOneStep_le_iff (p q : ℕ) : natOneStep p ≤ natOneStep q ↔ p ≤ q := by
  refine (MonoidChain.le_iff_one _ _).trans ?_
  simp only [natOneStep, MonoidChain.ofList_one_entry, Multiplicative.ofAdd_le, Pi.le_def]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- The model has a non-invertible 2-morphism `0 ⟶ 1`: an edge of the quasicategory of
1-morphisms of `S⟨1⟩` that is not invertible. So that quasicategory is no Kan complex, and the
rows of a symmetric monoidal (∞,2)-category are (∞,1)-categories, not spaces. -/
theorem natOneObjectSymmetricMonoidal_noninvertible_twoCell :
    (∃ e : ((natOneObjectSymmetricMonoidal.toGammaObject.obj (of 1)) _⦋1⦌) _⦋1⦌,
      ¬ ((natOneObjectSymmetricMonoidal.toGammaObject.obj (of 1)) _⦋1⦌).IsInvertibleEdge e) ∧
    ¬ ((natOneObjectSymmetricMonoidal.toGammaObject.obj (of 1)) _⦋1⦌).KanComplex := by
  have h : ¬ (nerve (MonoidChain (Multiplicative (Fin 1 → ℕ)) 1)).IsInvertibleEdge
      (nerve.edgeMk (homOfLE ((natOneStep_le_iff 0 1).2 zero_le_one))).edge := by
    rw [SSet.Sanity.isInvertibleEdge_nerve_iff]
    intro hi
    exact absurd ((natOneStep_le_iff 1 0).1 (leOfHom
      (inv (homOfLE ((natOneStep_le_iff 0 1).2 zero_le_one))))) (by decide)
  refine ⟨⟨_, h⟩, fun hK => h ?_⟩
  have : (nerve (MonoidChain (Multiplicative (Fin 1 → ℕ)) 1)).KanComplex := hK
  exact isInvertibleEdge_of_kanComplex _ _

/-- Some symmetric monoidal (∞,2)-category has a level `1` that is not a Kan complex: it is not
the same notion as a symmetric monoidal (∞,1)-category in Segal spaces. -/
theorem exists_level_not_kanComplex :
    ∃ S : SymmetricMonoidalInfinityTwoCategory.{0},
      ¬ ((S.toGammaObject.obj (of 1)) _⦋1⦌).KanComplex :=
  ⟨_, natOneObjectSymmetricMonoidal_noninvertible_twoCell.2⟩

/-- Non-example: `(ℤ, +, ≤)` with one object has the Segal maps of a symmetric monoidal
(∞,2)-category as isomorphisms, but it underlies none: each of its 1-morphisms is invertible
without being an identity, so the value at `⟨1⟩` is not complete. -/
theorem oneObjectGamma_int_segal_and_not_exists :
    (∀ n : ℕ, IsIso ((oneObjectGamma ℤ).segalMap n)) ∧
      ¬ ∃ S : SymmetricMonoidalInfinityTwoCategory.{0}, S.toGammaObject = oneObjectGamma ℤ := by
  refine ⟨fun n => isIso_oneObjectSegalMap ℤ n, ?_⟩
  rintro ⟨S, hS⟩
  have h := S.isInfinityTwoCategory (of 1)
  rw [hS] at h
  have h1 := (SSet.Sanity.isInfinityTwoCategory_monoidChainNerve_iff _).1 h
    (Multiplicative.ofAdd fun _ : Fin 1 => (1 : ℤ)) (Group.isUnit _)
  exact absurd (congr_fun (congrArg Multiplicative.toAdd h1) 0) (one_ne_zero (α := ℤ))

end CategoryTheory.SymmetricMonoidalLax.Sanity
