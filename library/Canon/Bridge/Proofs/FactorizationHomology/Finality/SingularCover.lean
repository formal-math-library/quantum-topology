import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexCover

/-!
# Singular simplices in members of an open cover

The singular simplices with values in a subset of a space form a Kan subcomplex. An inclusion of
subsets is a weak equivalence on them when every compact part of the larger subset is moved into
the smaller one by a homotopy from the identity which keeps both. A family of open subsets whose
parts of the index on the members containing a given set are weakly contractible models the
singular simplicial set of their union by its mapping simplex.

## Main definitions

* `TopCat.singPart`

## Main results

* `TopCat.isWeakEquivalence_singPart_of_deformations`
* `TopCat.isWeakEquivalence_snd_singPart_cover`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Limits
open CartesianMonoidalCategory (fst snd)
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- The singular simplices with values in a subset. -/
def singPart (s : Set X) : (toSSet.obj X).Subcomplex where
  obj L := {σ | ∀ p, toSSetObjEquiv X L σ p ∈ s}
  map _ _ hσ _ := hσ _

variable {X}

theorem singPart_mono {s t : Set X} (h : s ⊆ t) : singPart X s ≤ singPart X t :=
  fun _ _ hσ p => h (hσ p)

/-- The singular simplices in a subset are those of the subspace. -/
def singPartIso (s : Set X) : toSSet.obj (TopCat.of s) ≅ (singPart X s : SSet.{u}) where
  hom :=
    { app := fun L => ↾fun σ => ⟨(toSSetObjEquiv X L).symm
        ⟨fun p => (toSSetObjEquiv (TopCat.of s) L σ p).1,
          continuous_subtype_val.comp (toSSetObjEquiv (TopCat.of s) L σ).continuous⟩,
        fun p => by
          rw [Equiv.apply_symm_apply]
          exact (toSSetObjEquiv (TopCat.of s) L σ p).2⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun L => ↾fun σ => (toSSetObjEquiv (TopCat.of s) L).symm
        ⟨fun p => ⟨toSSetObjEquiv X L σ.1 p, σ.2 p⟩,
          (toSSetObjEquiv X L σ.1).continuous.subtype_mk σ.2⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

instance kanComplex_singPart (s : Set X) : SSet.KanComplex (singPart X s : SSet.{u}) :=
  HomotopicalAlgebra.isFibrant_of_fibration (singPartIso s).inv

/-- The time at a point of a simplex of the interval. -/
def timeAt {L : SimplexCategory} (e : L ⟶ ⦋1⦌) : C(stdSimplex ℝ (Fin (L.len + 1)), unitInterval) :=
  ⟨fun p => ⟨(stdSimplex.map e.toOrderHom p) 1,
    (stdSimplex.map e.toOrderHom p).2.1 _, stdSimplex.le_one _ _⟩,
    (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).comp
      (stdSimplex.continuous_map e.toOrderHom)).subtype_mk _⟩

theorem timeAt_const (L : SimplexCategory) (i : Fin 2) (p : stdSimplex ℝ (Fin (L.len + 1))) :
    (timeAt (SimplexCategory.const L ⦋1⦌ i) p : ℝ) = if i = 0 then 0 else 1 := by
  show FunOnFinite.linearMap ℝ ℝ (fun _ => i) p.1 (1 : Fin 2) = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases i <;> simp [p.2.2]

variable {V : Set X} (H : C(unitInterval × X, X)) (hV : ∀ t x, x ∈ V → H (t, x) ∈ V)

/-- The deformation of the simplices in a subset given by a homotopy keeping it. -/
def singDeformation :
    (singPart X V : SSet.{u}) ⊗ Δ[1] ⟶ (singPart X V : SSet.{u}) where
  app L := ↾fun z => ⟨(toSSetObjEquiv X L).symm (H.comp
      ((timeAt (SSet.stdSimplex.objEquiv z.2)).prodMk (toSSetObjEquiv X L z.1.1))),
    fun p => by
      rw [Equiv.apply_symm_apply]
      exact hV _ _ (z.1.2 p)⟩
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <|
    (toSSetObjEquiv X L').injective <| by
      refine ((toSSetObjEquiv X L').apply_symm_apply _).trans (ContinuousMap.ext fun p => ?_)
      show H (timeAt (u.unop ≫ SSet.stdSimplex.objEquiv z.2) p, _) =
        H (timeAt (SSet.stdSimplex.objEquiv z.2) (stdSimplex.map u.unop p), _)
      refine congrArg H (Prod.ext (Subtype.ext ?_) rfl)
      exact congrArg (fun q : stdSimplex ℝ (Fin 2) => q 1)
        (stdSimplex.map_comp_apply u.unop.toOrderHom
          (SSet.stdSimplex.objEquiv z.2).toOrderHom p).symm

theorem singDeformation_apply {L : SimplexCategoryᵒᵖ}
    (z : ((singPart X V : SSet.{u}) ⊗ Δ[1]).obj L) (p) :
    toSSetObjEquiv X L ((singDeformation H hV).app L z).1 p =
      H (timeAt (SSet.stdSimplex.objEquiv z.2) p, toSSetObjEquiv X L z.1.1 p) :=
  DFunLike.congr_fun ((toSSetObjEquiv X L).apply_symm_apply _) p

/-- Inclusions of subsets are weak equivalences on singular simplices when every compact part of
the larger one is moved into the smaller one by a homotopy from the identity keeping both. -/
theorem isWeakEquivalence_singPart_of_deformations {s t : Set X} (hst : s ⊆ t)
    (h : ∀ K, IsCompact K → K ⊆ t → ∃ H : C(unitInterval × X, X), (∀ x, H (0, x) = x) ∧
      (∀ a x, x ∈ s → H (a, x) ∈ s) ∧ (∀ a x, x ∈ t → H (a, x) ∈ t) ∧
        ∀ x ∈ K, H (1, x) ∈ s) :
    Canon.IsWeakEquivalence (Subfunctor.homOfLe (singPart_mono hst)) := by
  refine Canon.isWeakEquivalence_homOfLe_of_deformations _ fun l σ => ?_
  obtain ⟨H, h₀, hs, ht, h₁⟩ := h (range (toSSetObjEquiv X (op ⦋l⦌) σ.1))
    (isCompact_range (toSSetObjEquiv X (op ⦋l⦌) σ.1).continuous) (range_subset_iff.2 σ.2)
  refine ⟨singDeformation H ht, ?_, fun m z hz p => ?_, fun p => ?_⟩
  · refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <|
      (toSSetObjEquiv X L).injective <| ContinuousMap.ext fun p => ?_
    show toSSetObjEquiv X L ((singDeformation H ht).app L (SSet.ι₀.app L z)).1 p = _
    rw [singDeformation_apply]
    have h0 : timeAt (SSet.stdSimplex.objEquiv
        ((SSet.ι₀ (X := (singPart X t : SSet.{u}))).app L z).2) p = 0 :=
      Subtype.ext ((timeAt_const L.unop 0 p).trans (if_pos rfl))
    rw [h0]
    exact h₀ _
  · rw [singDeformation_apply]
    exact hs _ _ (hz p)
  · show toSSetObjEquiv X (op ⦋l⦌) ((singDeformation H ht).app _
      (SSet.ι₁.app (op ⦋l⦌) σ)).1 p ∈ s
    rw [singDeformation_apply]
    have h1 : timeAt (SSet.stdSimplex.objEquiv
        ((SSet.ι₁ (X := (singPart X t : SSet.{u}))).app (op ⦋l⦌) σ).2) p = 1 :=
      Subtype.ext ((timeAt_const ⦋l⦌ 1 p).trans (if_neg one_ne_zero))
    rw [h1]
    exact h₁ _ ⟨p, rfl⟩

/-- Open subsets with weakly contractible parts of the index on the members containing a set
model the singular simplicial set of the space they cover. -/
theorem isWeakEquivalence_snd_singPart_cover {T : SSet.{u}} (O : T _⦋0⦌ → Set X)
    (hO : ∀ t, IsOpen (O t)) (hcover : ∀ x, ∃ t, x ∈ O t)
    (hcontr : ∀ K : Set X, IsCompact K → (∃ t, K ⊆ O t) →
      Canon.IsWeakEquivalence
        (terminal.from (T.fullSubcomplex_o fun t => K ⊆ O t : SSet.{u}))) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t => singPart X (O t)).ι ≫
      snd T (toSSet.obj X)) := by
  have h := SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover
    (fun {a b} v σ => (toSSetObjEquiv X (op ⦋a⦌)).symm ((toSSetObjEquiv X (op ⦋b⦌) σ).comp v))
    (fun _ _ => rfl)
    (fun v w σ => by
      simp only [Equiv.apply_symm_apply]
      rfl)
    (fun t => singPart X (O t)) ⊤ (fun _ => le_top) (fun _ _ _ => Set.mem_univ _)
    (fun t _ _ v σ hσ p => by
      rw [Equiv.apply_symm_apply]
      exact hσ (v p))
    (fun {m} σ _ x => ?_) fun {m} σ t hσ => ?_
  · have e : SSet.mappingSimplex.toUnion (fun t => singPart X (O t)) ⊤ (fun _ => le_top) ≫
        (⊤ : (toSSet.obj X).Subcomplex).ι =
        (SSet.mappingSimplex fun t => singPart X (O t)).ι ≫ snd T (toSSet.obj X) := rfl
    have : IsIso (⊤ : (toSSet.obj X).Subcomplex).ι :=
      ⟨SSet.Subcomplex.lift (𝟙 _) le_top, rfl, rfl⟩
    rw [← e]
    exact h.comp (Canon.IsWeakEquivalence.of_isIso _)
  · obtain ⟨t, ht⟩ := hcover (toSSetObjEquiv X (op ⦋m⦌) σ x)
    exact ⟨t, toSSetObjEquiv X (op ⦋m⦌) σ ⁻¹' O t,
      (hO t).preimage (toSSetObjEquiv X (op ⦋m⦌) σ).continuous, ht, fun v hv p => by
        rw [Equiv.apply_symm_apply]
        exact hv ⟨p, rfl⟩⟩
  · convert hcontr (range (toSSetObjEquiv X (op ⦋m⦌) σ))
      (isCompact_range (toSSetObjEquiv X (op ⦋m⦌) σ).continuous) ⟨t, range_subset_iff.2 hσ⟩
      using 5
    exact range_subset_iff.symm

end TopCat
