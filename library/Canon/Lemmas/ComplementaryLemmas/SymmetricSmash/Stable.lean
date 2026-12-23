import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Omega

/-!
# Smash products of stable equivalences

The smash product with a symmetric spectrum whose morphisms lift through the equivariant trivial
fibrations preserves stable equivalences, and level equivalences are stable equivalences.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.isStableEquivalence_smashWhiskerLeft`
* `ComplementaryLemmas.SymmetricSmash.isStableEquivalence_of_level`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {A X Y E : SSet.SymmetricSpectrum.{u}}

/-- Homotopy classes of maps out of a smash product are those of the adjoint maps. -/
theorem mk_curry_eq_iff {f g : smash A X ⟶ E} :
    (Quot.mk _ (curry f) : HomotopyClasses X (homSpectrum A E)) = Quot.mk _ (curry g) ↔
      (Quot.mk _ f : HomotopyClasses (smash A X) E) = Quot.mk _ g := by
  constructor
  · intro h
    have h' := congrArg (Quot.map (rb := fun f g : smash A X ⟶ E => Nonempty (Homotopy f g)) uncurry
      fun a b h => nonempty_homotopy_curry_iff.1 (by rwa [curry_uncurry, curry_uncurry])) h
    change Quot.mk _ (uncurry (curry f)) = Quot.mk _ (uncurry (curry g)) at h'
    rwa [uncurry_curry, uncurry_curry] at h'
  · exact fun h => congrArg (Quot.map (rb := fun f g : X ⟶ homSpectrum A E =>
      Nonempty (Homotopy f g)) curry fun _ _ h => nonempty_homotopy_curry_iff.2 h) h

/-- The smash product with a spectrum whose morphisms lift through the equivariant trivial
fibrations preserves stable equivalences. -/
theorem isStableEquivalence_smashWhiskerLeft (hA : HasEquivariantLifts A) {f : X ⟶ Y}
    (hf : IsStableEquivalence f) : IsStableEquivalence (smashWhiskerLeft A f) := by
  intro E hE hE'
  obtain ⟨h₁, h₂⟩ := hf (homSpectrum A E) (isInjective_homSpectrum hA hE)
    (isOmegaSpectrum_homSpectrum A hE hE')
  refine ⟨fun a => ?_, fun b b' h => ?_⟩
  · obtain ⟨b, hb⟩ := h₁ (curry a)
    refine ⟨uncurry b, mk_curry_eq_iff.1 ?_⟩
    rwa [curry_whiskerLeft, curry_uncurry]
  · refine mk_curry_eq_iff.1 (h₂ _ _ ?_)
    rw [← curry_whiskerLeft, ← curry_whiskerLeft]
    exact mk_curry_eq_iff.2 h

/-! ### Level equivalences -/

/-- The simplices of the boundary of the interval are degenerate on its vertices. -/
theorem eq_vertex_of_mem_boundary {k : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj k}
    (ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : t = vertex 0 k ∨ t = vertex 1 k := by
  induction k using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ d =>
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range t).1 ht
  have h (i : Fin (d + 1)) : t i ≠ j := fun h => hj ⟨i, h⟩
  fin_cases j
  · exact .inr (SSet.stdSimplex.ext _ _ fun i => Fin.eq_one_of_ne_zero _ (h i))
  · exact .inl (SSet.stdSimplex.ext _ _ fun i =>
      not_not.1 fun h' => h i (Fin.eq_one_of_ne_zero _ h'))

/-- The two vertices of the interval differ. -/
theorem vertex_zero_ne_one (k : SimplexCategoryᵒᵖ) : vertex.{u} 0 k ≠ vertex 1 k := by
  induction k using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ d =>
  intro h
  have : (0 : Fin 2) = 1 := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋d⦌ => t 0) h
  exact absurd this (by decide)

open Classical in
/-- The map of the boundary of the interval into the spectrum of maps that is given by two
morphisms. -/
def ends (c₀ c₁ : Y ⟶ E) : (∂Δ[1] : SSet.{u}) ⟶ (homSpectrum Y E).X 0 :=
  mapOf (fun m k y t => if t.1 = vertex 0 k then (Hom.app c₀ m).app k y else (Hom.app c₁ m).app k y)
    (fun m k k' θ y t => by
      have h : ((Δ[1] : SSet.{u}).map θ t.1 = vertex 0 k') ↔ t.1 = vertex 0 k := by
        refine ⟨fun h => ?_, fun h => h ▸ map_vertex 0 θ⟩
        refine (eq_vertex_of_mem_boundary t.2).resolve_right fun h' => ?_
        exact vertex_zero_ne_one k' (h.symm.trans (h' ▸ map_vertex 1 θ))
      refine (apply_ite ((E.X m).map θ) _ _ _).trans ?_
      exact (congrArg₂ (ite _) (map_app (Hom.app c₀ m) θ y) (map_app (Hom.app c₁ m) θ y)).trans
        (if_congr h.symm rfl rfl))
    (fun m k t => by
      rw [hom_pt, hom_pt, ite_self]
      rfl)
    (fun m k δ y t => by
      rw [hom_mv, hom_mv, blk_zero]
      exact (apply_ite (mv δ) _ _ _).symm)
    (fun m k y t s => by
      rw [hom_st, hom_st, turn_zero]
      exact (apply_ite (fun z => st z s) _ _ _).symm.trans (mv_refl _).symm)

/-- The vertices lie in the boundary of the interval. -/
theorem vertex_mem_boundary (i : Fin 2) (k : SimplexCategoryᵒᵖ) :
    vertex i k ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := by
  induction k using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ d =>
  refine (SSet.mem_boundary_iff_notMem_range _).2 ⟨i + 1, ?_⟩
  rintro ⟨j, hj⟩
  have h : i = i + 1 := hj
  fin_cases i <;> exact absurd h (by decide)

open Classical in
/-- The values of the map of the boundary. -/
theorem eval_ends (c₀ c₁ : Y ⟶ E) {m : ℕ} {k : SimplexCategoryᵒᵖ} (y : (Y.X m).obj k)
    (t : (∂Δ[1] : SSet.{u}).obj k) : eval (ends c₀ c₁) y t =
      if t.1 = vertex 0 k then (Hom.app c₀ m).app k y else (Hom.app c₁ m).app k y :=
  congrArg (fun t : (∂Δ[1] : SSet.{u}).obj k =>
    if t.1 = vertex 0 k then (Hom.app c₀ m).app k y else (Hom.app c₁ m).app k y)
      (Functor.map_id_apply (∂Δ[1] : SSet.{u}) k t)

/-- The first of the two morphisms. -/
theorem eval_ends_zero (c₀ c₁ : Y ⟶ E) {m : ℕ} {k : SimplexCategoryᵒᵖ} (y : (Y.X m).obj k)
    (t : (∂Δ[1] : SSet.{u}).obj k) (ht : t.1 = vertex 0 k) :
    eval (ends c₀ c₁) y t = (Hom.app c₀ m).app k y :=
  (eval_ends c₀ c₁ y t).trans (if_pos ht)

/-- The second of the two morphisms. -/
theorem eval_ends_one (c₀ c₁ : Y ⟶ E) {m : ℕ} {k : SimplexCategoryᵒᵖ} (y : (Y.X m).obj k)
    (t : (∂Δ[1] : SSet.{u}).obj k) (ht : t.1 = vertex 1 k) :
    eval (ends c₀ c₁) y t = (Hom.app c₁ m).app k y :=
  (eval_ends c₀ c₁ y t).trans (if_neg fun h => vertex_zero_ne_one k (h.symm.trans ht))

/-- Homotopies of maps to an injective spectrum extend along an injective level equivalence. -/
theorem nonempty_homotopy_of_comp (hE : IsInjective E) (i : X ⟶ Y) (hi : ∀ n, Mono (Hom.app i n))
    (hi' : ∀ n, SSet.IsWeakEquivalence (Hom.app i n)) {c₀ c₁ : Y ⟶ E}
    (h : Nonempty (Homotopy (i ≫ c₀) (i ≫ c₁))) : Nonempty (Homotopy c₀ c₁) := by
  obtain ⟨h, h₀, h₁⟩ := nonempty_homotopy_iff.1 h
  obtain ⟨l, h₂, -⟩ := exists_extension_of_mono (i := i) (j := (∂Δ[1] : SSet.Subcomplex Δ[1]).ι)
    (f := ends c₀ c₁) (g := ofCotensor h) hE hi (fun m => by
      have := hi m
      exact isWeakEquivalence_unionProd_left _ (hi' m) _) (eval_ext fun m k x t => by
        refine Eq.trans ?_ (eval_ofCotensor h x t.1).symm
        change eval (ends c₀ c₁) ((Hom.app i m).app k x) t = _
        rcases eq_vertex_of_mem_boundary t.2 with ht | ht
        · rw [eval_ends_zero _ _ _ _ ht, ht]
          exact (app_eq (congrArg (fun f => Hom.app f m) h₀) k x).symm
        · rw [eval_ends_one _ _ _ _ ht, ht]
          exact (app_eq (congrArg (fun f => Hom.app f m) h₁) k x).symm)
  have hl (k : SimplexCategoryᵒᵖ) (x : (Δ[1] : SSet.{u}).obj k)
      (hx : x ∈ (⊥ : (Δ[1] : SSet.{u}).Subcomplex).obj k) :
      l.app k x = pt (homSpectrum Y E) 0 k := hx.elim
  refine nonempty_homotopy_iff.2 ⟨toCotensor l hl, hom_ext_app fun m k y => ?_,
    hom_ext_app fun m k y => ?_⟩
  · refine (coval_toCotensor l hl y (vertex 0 k)).trans ?_
    let t : (∂Δ[1] : SSet.{u}).obj k := ⟨vertex 0 k, vertex_mem_boundary 0 k⟩
    exact (congrArg (fun f => eval f y t) h₂).trans (eval_ends_zero c₀ c₁ y t rfl)
  · refine (coval_toCotensor l hl y (vertex 1 k)).trans ?_
    let t : (∂Δ[1] : SSet.{u}).obj k := ⟨vertex 1 k, vertex_mem_boundary 1 k⟩
    exact (congrArg (fun f => eval f y t) h₂).trans (eval_ends_one c₀ c₁ y t rfl)

/-- Every morphism is homotopic to itself. -/
theorem nonempty_homotopy_refl (f : X ⟶ E) : Nonempty (Homotopy f f) :=
  ⟨{ app n := Cone.homotopyOf (fst _ _ ≫ Hom.app f n) rfl rfl
     base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => hom_pt f n k)
     act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => hom_mv f γ x.1)
     σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      (hom_st f x.1.1 x.2).symm) }⟩

/-- Restriction along an injective level equivalence is injective on homotopy classes of maps to an
injective spectrum. -/
theorem mk_eq_of_comp (hE : IsInjective E) (i : X ⟶ Y) (hi : ∀ n, Mono (Hom.app i n))
    (hi' : ∀ n, SSet.IsWeakEquivalence (Hom.app i n)) {c c' : Y ⟶ E}
    (h : (Quot.mk _ (i ≫ c) : HomotopyClasses X E) = Quot.mk _ (i ≫ c')) :
    (Quot.mk _ c : HomotopyClasses Y E) = Quot.mk _ c' := by
  suffices key : ∀ f f' : X ⟶ E, Relation.EqvGen (fun f g => Nonempty (Homotopy f g)) f f' →
      ∀ c c' : Y ⟶ E, i ≫ c = f → i ≫ c' = f' →
        (Quot.mk _ c : HomotopyClasses Y E) = Quot.mk _ c' from
    key _ _ (Quot.eqvGen_exact h) c c' rfl rfl
  intro f f' h
  induction h with
  | rel f f' h =>
    rintro c c' rfl rfl
    exact Quot.sound (nonempty_homotopy_of_comp hE i hi hi' h)
  | refl f =>
    rintro c c' rfl h
    exact Quot.sound (nonempty_homotopy_of_comp hE i hi hi' (h ▸ nonempty_homotopy_refl _))
  | symm f f' _ ih => exact fun c c' h h' => (ih c' c h' h).symm
  | trans f g f' _ _ ih ih' =>
    intro c c' h h'
    obtain ⟨d, hd⟩ := hE i hi hi' g
    exact (ih c d h hd).trans (ih' d c' hd h')

/-- Level equivalences are stable equivalences. -/
theorem isStableEquivalence_of_level (p : X ⟶ Y) (hp : ∀ n, SSet.IsWeakEquivalence (Hom.app p n)) :
    IsStableEquivalence p := by
  intro E hE _
  refine ⟨fun a => ?_, fun b b' h => ?_⟩
  · obtain ⟨b, hb⟩ := exists_homotopy_comp p hp hE a
    exact ⟨b, Quot.sound hb⟩
  · let r : Cone.total X Y ⟶ Y := homOf (fun _ _ x => x.1) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    have h' := mk_eq_of_comp (c := r ≫ b) (c' := r ≫ b') hE (Cone.incl p) (Cone.mono_incl p)
      (fun n => Cone.isWeakEquivalence_incl p n (hp n)) h
    exact congrArg (Quot.map (rb := fun f g : Y ⟶ E => Nonempty (Homotopy f g))
      (fun f => Cone.base X Y ≫ f) fun f g H => by
        obtain ⟨h, rfl, rfl⟩ := nonempty_homotopy_iff.1 H
        exact nonempty_homotopy_iff.2 ⟨Cone.base X Y ≫ h, rfl, rfl⟩) h'

end ComplementaryLemmas.SymmetricSmash
