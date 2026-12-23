import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Basic
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.KanExtension.GlueFamily

/-!
# Families of bimodules as maps of two variables

A family of bimodules between two algebras `A` and `B`, parametrised by a simplicial set `T`, is a
map from the product of the objects over the interval and `T`, which is prescribed at the two ends
of the interval.  So a family given on a simplicial subset `R` of `T` extends to `T` as soon as a
map extends from the union of the part over `R` and the two ends.

## Main definitions and results

* `Checks.MoritaMapping.family`: the map of two variables
* `Checks.MoritaMapping.exists_family`: which maps are families of bimodules
* `Checks.MoritaMapping.exists_extension_of_family`: extending a family of bimodules
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {T T' : SSet.{u}}

/-- A family of bimodules as a map of two variables. -/
def family (g : T ⟶ (deltaBimodules p A B : SSet.{u})) : interval.{u} ⊗ T ⟶ C :=
  MonoidalClosed.uncurry (g ≫ (deltaBimodules p A B).ι ≫ fst _ _)

/-- The restriction of a family of bimodules. -/
theorem family_precomp (h : T' ⟶ T) (g : T ⟶ (deltaBimodules p A B : SSet.{u})) :
    family (h ≫ g) = interval.{u} ◁ h ≫ family g := by
  rw [family, Category.assoc, MonoidalClosed.uncurry_natural_left, family]

/-- A family of bimodules lies over the objects of `Δᵐ⁺¹` with the given coordinates. -/
theorem family_comp (g : T ⟶ (deltaBimodules p A B : SSet.{u})) :
    family g ≫ p = interval.{u} ◁ (g ≫ deltaBimodules.proj p A B) ≫ intervalBase.{u} m := by
  have h : (deltaBimodules p A B).ι ≫ fst _ _ ≫ (ihom interval.{u}).map p =
      (deltaBimodules p A B).ι ≫ snd _ _ ≫ MonoidalClosed.curry (intervalBase.{u} m) := by
    ext d ⟨x, hx⟩
    exact hx.1.1.1
  rw [family, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc, h,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc, deltaBimodules.proj]

/-- A family of bimodules is given by the two algebras at the ends of the interval. -/
theorem endpoint_family (g : T ⟶ (deltaBimodules p A B : SSet.{u})) (v : Fin 2) :
    NDelta.endpoint.{u} v ▷ T ≫ family g =
      NDelta.{u} 1 ◁ (g ≫ deltaBimodules.proj p A B) ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v := by
  have h : (deltaBimodules p A B).ι ≫ fst _ _ ≫
      (MonoidalClosed.pre (NDelta.endpoint.{u} v)).app C =
        (deltaBimodules p A B).ι ≫ snd _ _ ≫
          MonoidalClosed.curry (inv (NDelta.split.{u} m) ≫ ![A, B] v) := by
    ext d ⟨x, hx⟩
    fin_cases v
    exacts [hx.1.1.2, hx.1.2]
  rw [family, ← MonoidalClosed.uncurry_pre_app, Category.assoc, Category.assoc, h,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc, deltaBimodules.proj]

/-- A family of bimodules sends inert edges over the interval to coCartesian edges. -/
theorem isCoCartesianEdge_family (g : T ⟶ (deltaBimodules p A B : SSet.{u}))
    {e : interval.{u} _⦋1⦌} (he : NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e))
    (t : T _⦋0⦌) : IsCoCartesianEdge p ((family g).app _ (e, T.σ 0 t)) := by
  have h : IsCoCartesianEdge p (((homVertexEquiv _ C).symm
      ((g ≫ (deltaBimodules p A B).ι ≫ fst _ _).app _ t)).app _ e) :=
    (vertex_mem_fullSubcomplex_iff _).1 (g.app _ t).2.2 e he
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
    lift_id_const_app_one] at h
  exact h

/-- Families of bimodules are determined by their maps of two variables and their projections. -/
theorem hom_deltaBimodules_ext {g g' : T ⟶ (deltaBimodules p A B : SSet.{u})}
    (h : family g = family g')
    (h' : g ≫ deltaBimodules.proj p A B = g' ≫ deltaBimodules.proj p A B) : g = g' := by
  rw [← cancel_mono (deltaBimodules p A B).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact MonoidalClosed.uncurry_injective h
  · rw [Category.assoc, Category.assoc]
    exact h'

/-- A map of two variables with the two algebras at the ends of the interval, which sends inert
edges over the interval to coCartesian edges, is a family of bimodules. -/
theorem exists_family (G : interval.{u} ⊗ T ⟶ C) (τ : T ⟶ NDelta.{u} m)
    (h : G ≫ p = interval.{u} ◁ τ ≫ intervalBase.{u} m)
    (hv : ∀ v : Fin 2, NDelta.endpoint.{u} v ▷ T ≫ G =
      NDelta.{u} 1 ◁ τ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v)
    (he : ∀ (e : interval.{u} _⦋1⦌) (t : T _⦋0⦌),
      NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e) →
        IsCoCartesianEdge p (G.app _ (e, T.σ 0 t))) :
    ∃ g : T ⟶ (deltaBimodules p A B : SSet.{u}),
      family g = G ∧ g ≫ deltaBimodules.proj p A B = τ := by
  have hfull : ∀ t : T _⦋0⦌, (MonoidalClosed.curry G).app _ t ∈
      ({x | ∀ e : interval.{u} _⦋1⦌, NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e) →
        IsCoCartesianEdge p (((homVertexEquiv _ C).symm x).app _ e)} :
        Set (((ihom interval.{u}).obj C) _⦋0⦌)) := fun t e hi => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      NatTrans.comp_app_apply, lift_id_const_app_one]
    exact he e t hi
  have hp : MonoidalClosed.curry G ≫ (ihom interval.{u}).map p =
      τ ≫ MonoidalClosed.curry (intervalBase.{u} m) := by
    rw [← MonoidalClosed.curry_natural_right, h, MonoidalClosed.curry_natural_left]
  have hends : ∀ v : Fin 2, MonoidalClosed.curry G ≫
      (MonoidalClosed.pre (NDelta.endpoint.{u} v)).app C =
        τ ≫ MonoidalClosed.curry (inv (NDelta.split.{u} m) ≫ ![A, B] v) := fun v => by
    rw [MonoidalClosed.curry_pre_app, hv, MonoidalClosed.curry_natural_left]
  have hmem : Subcomplex.range (lift (MonoidalClosed.curry G) τ) ≤ deltaBimodules p A B := by
    rintro d _ ⟨t, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, range_le_fullSubcomplex (MonoidalClosed.curry G) hfull d ⟨t, rfl⟩⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp d) t :)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hends 0) d) t :)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hends 1) d) t :)
  refine ⟨Subcomplex.lift _ hmem, ?_, ?_⟩
  · rw [family, Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  · rw [deltaBimodules.proj, Subcomplex.lift_ι_assoc, lift_snd]

/-- The two ends of the interval are disjoint, and each is a simplicial subset. -/
theorem endpoint_app_inj {v v' : Fin 2} {d : SimplexCategoryᵒᵖ} {x x' : (NDelta.{u} 1).obj d}
    (h : (NDelta.endpoint.{u} v).app d x = (NDelta.endpoint.{u} v').app d x') :
    v = v' ∧ x = x' := by
  obtain rfl : x = x' := congrArg ((NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌).app d) h
  refine ⟨?_, rfl⟩
  have h₀ : (DeltaN.endpointFunctor.{u} v).obj (x.obj 0).unop =
      (DeltaN.endpointFunctor.{u} v').obj (x.obj 0).unop :=
    congrArg Opposite.unop (Functor.congr_obj h 0)
  injection h₀ with _ _ h₁
  exact congrArg (fun φ : (x.obj 0).unop ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌ =>
    (φ 0).toOrderHom 0) h₁

/-- The part of a map of two variables which is prescribed when a family of bimodules is extended
from a simplicial subset `R`: the part over `R` and the two ends of the interval. -/
def familyBoundary (R : T.Subcomplex) : (interval.{u} ⊗ T).Subcomplex :=
  R.preimage (snd _ _) ⊔ ⨆ v : Fin 2, Subcomplex.range (NDelta.endpoint.{u} v ▷ T)

/-- **Extending a family of bimodules.**  A family of bimodules given on a simplicial subset `R` of
`T` defines, with the two algebras at the ends of the interval, a map `G`.  The family extends to
`T` as soon as `G` extends to a map of two variables. -/
theorem exists_extension_of_family (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _) (R : T.Subcomplex)
    (g : (R : SSet.{u}) ⟶ (deltaBimodules p A B : SSet.{u})) (τ : T ⟶ NDelta.{u} m)
    (hg : g ≫ deltaBimodules.proj p A B = R.ι ≫ τ) :
    ∃ G : (familyBoundary R : SSet.{u}) ⟶ C,
      G ≫ p = (familyBoundary R).ι ≫ interval.{u} ◁ τ ≫ intervalBase.{u} m ∧
      (∀ (d : SimplexCategoryᵒᵖ) (x : (interval.{u} ⊗ T).obj d) (hx : x.2 ∈ R.obj d),
        G.app d ⟨x, Or.inl hx⟩ = (family g).app d (x.1, ⟨x.2, hx⟩)) ∧
      (∀ (v : Fin 2) (d : SimplexCategoryᵒᵖ) (x : (NDelta.{u} 1 ⊗ T).obj d)
        (hx : (NDelta.endpoint.{u} v ▷ T).app d x ∈ (familyBoundary R).obj d),
        G.app d ⟨_, hx⟩ = (NDelta.{u} 1 ◁ τ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v).app d x) ∧
      ∀ F : interval.{u} ⊗ T ⟶ C, (familyBoundary R).ι ≫ F = G →
        F ≫ p = interval.{u} ◁ τ ≫ intervalBase.{u} m →
        (∀ (e : interval.{u} _⦋1⦌) (t : T _⦋0⦌), t ∉ R.obj _ →
          NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e) →
            IsCoCartesianEdge p (F.app _ (e, T.σ 0 t))) →
        ∃ f : T ⟶ (deltaBimodules p A B : SSet.{u}),
          family f = F ∧ R.ι ≫ f = g ∧ f ≫ deltaBimodules.proj p A B = τ := by
  have hAB : ∀ v : Fin 2, ![A, B] v ≫ p = 𝟙 _ := fun v => by
    fin_cases v
    exacts [hA, hB]
  let j : (R.preimage (snd interval.{u} T) : SSet.{u}) ⟶ interval.{u} ⊗ (R : SSet.{u}) :=
    lift ((R.preimage (snd _ _)).ι ≫ fst _ _) (R.fromPreimage (snd _ _))
  have hj : j ≫ interval.{u} ◁ R.ι = (R.preimage (snd interval.{u} T)).ι := rfl
  obtain ⟨G, hG, hGv, hGp⟩ := exists_glue_family (R.preimage (snd interval.{u} T))
    (fun v : Fin 2 => NDelta.endpoint.{u} v ▷ T) (j ≫ family g)
    (fun v => NDelta.{u} 1 ◁ τ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v) p
    (interval.{u} ◁ τ ≫ intervalBase.{u} m)
    (by rw [Category.assoc, family_comp, hg, whiskerLeft_comp_assoc, ← Category.assoc, hj])
    (fun v => by
      rw [Category.assoc, Category.assoc, hAB, Category.comp_id, intervalBase,
        ← whisker_exchange_assoc]
      rfl)
    (fun v d x hx => by
      have h := endpoint_family g v
      rw [hg] at h
      exact (congrArg
        (fun φ : NDelta.{u} 1 ⊗ (R : SSet.{u}) ⟶ C => φ.app d (x.1, ⟨x.2, hx⟩)) h).symm)
    (fun v v' d x x' _ h => by
      have h' : ((NDelta.endpoint.{u} v).app d x.1, x.2) =
        ((NDelta.endpoint.{u} v').app d x'.1, x'.2) := h
      obtain ⟨rfl, h₁⟩ := endpoint_app_inj (Prod.mk.inj h').1
      exact congrArg (Sigma.mk v) (Prod.ext h₁ (Prod.mk.inj h').2))
  have hGR : ∀ (d : SimplexCategoryᵒᵖ) (x : (interval.{u} ⊗ T).obj d) (hx : x.2 ∈ R.obj d),
      G.app d ⟨x, Or.inl hx⟩ = (family g).app d (x.1, ⟨x.2, hx⟩) := fun d x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨x, hx⟩
  refine ⟨G, hGp, hGR, fun v d x _ => ConcreteCategory.congr_hom (NatTrans.congr_app (hGv v) d) x,
    fun F hF hFp hFe => ?_⟩
  have hFR : interval.{u} ◁ R.ι ≫ F = family g := by
    ext d x
    exact (congrArg (fun φ : (familyBoundary R : SSet.{u}) ⟶ C =>
      φ.app d ⟨(x.1, x.2.1), Or.inl x.2.2⟩) hF).trans (hGR d (x.1, x.2.1) x.2.2)
  obtain ⟨f, hf, hfτ⟩ := exists_family (A := A) (B := B) F τ hFp (fun v => by
    rw [← hGv, ← hF]
    rfl) fun e t hi => by
    by_cases ht : t ∈ R.obj _
    · have h := isCoCartesianEdge_family g hi ⟨t, ht⟩
      rw [← hFR] at h
      exact h
    · exact hFe e t ht hi
  refine ⟨f, hf, hom_deltaBimodules_ext ?_ ?_, hfτ⟩
  · rw [family_precomp, hf, hFR]
  · rw [Category.assoc, hfτ, hg]

end Checks.MoritaMapping

end
