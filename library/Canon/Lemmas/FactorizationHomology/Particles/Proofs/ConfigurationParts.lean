import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskExchange
import Canon.Lemmas.FactorizationHomology.Particles.Configurations

/-!
# Configurations of the points of a subset

The configurations of the points of a subset of a space form a Kan complex.  An inclusion of subsets
is a weak equivalence on them if every compact part of the larger subset is moved into the smaller
one by a homotopy from the identity, which keeps both subsets and the relation.  Open subsets which
are closed under intersection and contain each finite subset of their union in a member model the
configurations of the points of the union.

## Main definition

* `TopCat.configurationsIn R A`: the configurations of the points of `A`.

## Main results

* `TopCat.isWeakEquivalence_configurationsIn_of_deformations`
* `TopCat.isModelledByCovers_configurationsIn`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Limits TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace TopCat

variable {X : TopCat.{u}} {R : X → X → Prop}

/-- The image of a configuration under a map of simplices that keeps the relation. -/
def configurations.image {d e : SimplexCategoryᵒᵖ} (f : (toSSet.obj X).obj d → (toSSet.obj X).obj e)
    (hf : ∀ σ τ, (∀ p, R (toSSetObjEquiv X d σ p) (toSSetObjEquiv X d τ p)) →
      ∀ p, R (toSSetObjEquiv X e (f σ) p) (toSSetObjEquiv X e (f τ) p))
    (S : (configurations X R).obj d) : (configurations X R).obj e :=
  ⟨f '' S.1, S.2.1.image f, by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ h
    exact hf _ _ (S.2.2 hσ hτ fun e => h (congrArg f e))⟩

variable (R) in
/-- The configurations of the points of a subset. -/
def configurationsIn (A : Set X) : (configurations X R).Subcomplex where
  obj d := {S | ∀ σ ∈ S.1, σ ∈ (singPart X A).obj d}
  map θ S hS := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (singPart X A).map θ (hS σ hσ)

/-- A larger subset has more configurations. -/
theorem configurationsIn_mono {A B : Set X} (h : A ⊆ B) :
    configurationsIn R A ≤ configurationsIn R B :=
  fun _ _ hS σ hσ => singPart_mono h _ (hS σ hσ)

/-- The configurations of the points of a subset are a Kan complex. -/
theorem kanComplex_configurationsIn (hR : ∀ x, ¬ R x x) (A : Set X) :
    SSet.KanComplex (configurationsIn R A : SSet.{u}) := by
  let j (d : SimplexCategoryᵒᵖ) (σ : (toSSet.obj (TopCat.of A)).obj d) : (toSSet.obj X).obj d :=
    ((singPartIso A).hom.app d σ).1
  have hj (d) : Function.Injective (j d) := fun σ τ h =>
    (isIso_iff_bijective ((singPartIso A).hom.app d)).1 inferInstance |>.1 (Subtype.ext h)
  have hj' {d} {σ : (toSSet.obj X).obj d} (hσ : σ ∈ (singPart X A).obj d) : σ ∈ range (j d) :=
    ⟨(singPartIso A).inv.app d ⟨σ, hσ⟩, rfl⟩
  let g : configurations (TopCat.of A) (fun x y => R x.1 y.1) ⟶ (configurationsIn R A : SSet.{u}) :=
    { app := fun d => ↾fun S => ⟨⟨j d '' S.1, S.2.1.image _, by
        rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ h
        exact S.2.2 hσ hτ fun e => h (congrArg (j d) e)⟩, by
          rintro _ ⟨σ, hσ, rfl⟩
          exact ((singPartIso A).hom.app d σ).2⟩
      naturality := fun d e θ => ConcreteCategory.hom_ext _ _ fun S => Subtype.ext (Subtype.ext (by
        refine (image_image (j e) _ S.1).trans (Eq.trans ?_ (image_image _ (j d) S.1).symm)
        rfl)) }
  have : IsIso g := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun d => (isIso_iff_bijective _).2 ⟨fun S T h => ?_, fun T => ?_⟩
    · exact Subtype.ext ((hj d).image_injective congr(($h).1.1))
    · refine ⟨⟨j d ⁻¹' T.1.1, T.1.2.1.preimage (hj d).injOn, fun σ hσ τ hτ h =>
        T.1.2.2 hσ hτ ((hj d).ne h)⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact image_preimage_eq_of_subset fun σ hσ => hj' (T.2 σ hσ)
  have := kanComplex_configurations (X := TopCat.of A) (R := fun x y => R x.1 y.1) fun x => hR x.1
  exact HomotopicalAlgebra.isFibrant_of_fibration (inv g)

section Deformations

variable {A B : Set X} (H : C(unitInterval × X, X))

/-- A singular simplex that moves along a homotopy. -/
def moveSimplex {L : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj L) (σ : (toSSet.obj X).obj L) :
    (toSSet.obj X).obj L :=
  (toSSetObjEquiv X L).symm (H.comp
    ((timeAt (SSet.stdSimplex.objEquiv e)).prodMk (toSSetObjEquiv X L σ)))

/-- Simplicial operators respect the motion of simplices. -/
theorem moveSimplex_map {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L') (e : (Δ[1] : SSet.{u}).obj L)
    (σ : (toSSet.obj X).obj L) : moveSimplex H ((Δ[1] : SSet.{u}).map u e)
      ((toSSet.obj X).map u σ) = (toSSet.obj X).map u (moveSimplex H e σ) := by
  refine (toSSetObjEquiv X L').injective (ContinuousMap.ext fun p => ?_)
  refine congrArg H (Prod.ext (Subtype.ext ?_) rfl)
  exact congrArg (fun q : stdSimplex ℝ (Fin 2) => q 1)
    (stdSimplex.map_comp_apply u.unop.toOrderHom
      (SSet.stdSimplex.objEquiv e).toOrderHom p).symm

/-- The motion at its beginning and at its end. -/
theorem moveSimplex_const {L : SimplexCategoryᵒᵖ} (i : Fin 2) (σ : (toSSet.obj X).obj L) (p) :
    toSSetObjEquiv X L (moveSimplex H (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const L.unop ⦋1⦌ i)) σ) p =
        H (if i = 0 then 0 else 1, toSSetObjEquiv X L σ p) := by
  refine congrArg H (Prod.ext (Subtype.ext ?_) rfl)
  refine (timeAt_const L.unop i p).trans ?_
  split_ifs <;> rfl

variable (hB : ∀ t x, x ∈ B → H (t, x) ∈ B) (hH : ∀ t x y, R x y → R (H (t, x)) (H (t, y)))

/-- The deformation of the configurations in a subset given by a homotopy keeping it. -/
def configurationDeformation :
    (configurationsIn R B : SSet.{u}) ⊗ Δ[1] ⟶ (configurationsIn R B : SSet.{u}) where
  app L := ↾fun z => ⟨configurations.image (moveSimplex H z.2) (fun σ τ h p => hH _ _ _ (h p))
    z.1.1, by
      rintro _ ⟨σ, hσ, rfl⟩ p
      exact hB _ _ (z.1.2 σ hσ p)⟩
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Subtype.ext (by
    refine (image_image _ ((toSSet.obj X).map u) z.1.1.1).trans (Eq.trans ?_
      (image_image ((toSSet.obj X).map u) _ z.1.1.1).symm)
    exact image_congr fun σ hσ => moveSimplex_map H u z.2 σ))

/-- **Inclusions of subsets** are weak equivalences on configurations if every compact part of the
larger one is moved into the smaller one by a homotopy from the identity, which keeps both and the
relation. -/
theorem isWeakEquivalence_configurationsIn_of_deformations (hR : ∀ x, ¬ R x x) (hAB : A ⊆ B)
    (h : ∀ K, IsCompact K → K ⊆ B → ∃ H : C(unitInterval × X, X), (∀ x, H (0, x) = x) ∧
      (∀ t x, x ∈ A → H (t, x) ∈ A) ∧ (∀ t x, x ∈ B → H (t, x) ∈ B) ∧
        (∀ t x y, R x y → R (H (t, x)) (H (t, y))) ∧ ∀ x ∈ K, H (1, x) ∈ A) :
    Canon.IsWeakEquivalence (Subfunctor.homOfLe (configurationsIn_mono (R := R) hAB)) := by
  have := kanComplex_configurationsIn hR A
  have := kanComplex_configurationsIn hR B
  refine Canon.isWeakEquivalence_homOfLe_of_deformations _ fun l S => ?_
  obtain ⟨H, h₀, hA, hB, hH, h₁⟩ := h (⋃ σ ∈ S.1.1, range (toSSetObjEquiv X (op ⦋l⦌) σ))
    (S.1.2.1.isCompact_biUnion fun σ _ => isCompact_range (toSSetObjEquiv X (op ⦋l⦌) σ).continuous)
    (iUnion₂_subset fun σ hσ => range_subset_iff.2 (S.2 σ hσ))
  refine ⟨configurationDeformation H hB hH, ?_, fun m z hz => ?_, ?_⟩
  · refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Subtype.ext ?_)
    refine (image_congr fun σ _ => (toSSetObjEquiv X L).injective
      (ContinuousMap.ext fun p => ?_)).trans (image_id z.1.1)
    exact (moveSimplex_const H 0 σ p).trans (h₀ _)
  · rintro _ ⟨σ, hσ, rfl⟩ p
    exact hA _ _ (hz σ hσ p)
  · rintro _ ⟨σ, hσ, rfl⟩ p
    exact (moveSimplex_const H 1 σ p).symm ▸ h₁ _ (mem_biUnion hσ ⟨p, rfl⟩)

end Deformations

/-- **Configurations are modelled by covers**: open subsets of `U` which are closed under
intersection and contain each finite subset of `U` in a member model the configurations of the
points over `U`. -/
theorem isModelledByCovers_configurationsIn {M : Type u} [TopologicalSpace M] (c : C(X, M)) :
    FactorizationHomology.IsModelledByCovers
      fun V : Opens M => configurationsIn R (c ⁻¹' (V : Set M)) := by
  have hmono : Monotone fun V : Opens M => configurationsIn R (c ⁻¹' (V : Set M)) :=
    fun V V' h => configurationsIn_mono (preimage_mono h)
  refine ⟨hmono, fun U 𝒮 hsub hmeet hfin => ⟨fun V hV => hmono (hsub V hV), ?_⟩⟩
  refine SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover (T := CategoryTheory.nerve 𝒮)
    (fun {a b} v S => configurations.image (fun σ => (toSSetObjEquiv X (op ⦋a⦌)).symm
      ((toSSetObjEquiv X (op ⦋b⦌) σ).comp v)) (fun σ τ h p => h (v p)) S) (fun _ _ => rfl)
    (fun v w S => Subtype.ext (image_image _ _ _)) _ _ _ (fun {m n} v S hS => ?_)
    (fun t {m n} v S hS => ?_) (fun {n} S hS x => ?_) fun {n} S t hS => ?_
  · rintro _ ⟨σ, hσ, rfl⟩ p
    exact hS σ hσ (v p)
  · rintro _ ⟨σ, hσ, rfl⟩ p
    exact hS σ hσ (v p)
  · obtain ⟨V, hV, hVx⟩ := hfin ((fun σ => c (toSSetObjEquiv X (op ⦋n⦌) σ x)) '' S.1)
      (S.2.1.image _) (image_subset_iff.2 fun σ hσ => hS σ hσ x)
    refine ⟨nerveEquiv.symm ⟨V, hV⟩, ⋂ σ ∈ S.1, toSSetObjEquiv X (op ⦋n⦌) σ ⁻¹' (c ⁻¹' V),
      S.2.1.isOpen_biInter fun σ _ => (V.2.preimage c.continuous).preimage
        (toSSetObjEquiv X (op ⦋n⦌) σ).continuous,
      mem_iInter₂.2 fun σ hσ => hVx ⟨σ, hσ, rfl⟩, fun {m} v hv => ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩ p
    exact mem_iInter₂.1 (hv ⟨p, rfl⟩) σ hσ
  · exact SSet.isWeakEquivalence_terminal_nerve_part
      (fun a : 𝒮 => S ∈ (configurationsIn R (c ⁻¹' (a.1 : Set M))).obj _)
      (fun a => ⟨a.1 ⊓ (t.obj 0).1, hmeet _ a.2 _ (t.obj 0).2⟩) (t.obj 0) hS
      (fun a ha => ⟨fun σ hσ p => ⟨ha σ hσ p, hS σ hσ p⟩, Subtype.coe_le_coe.1 inf_le_left,
        Subtype.coe_le_coe.1 inf_le_right⟩)
      fun a b _ _ hab => Subtype.coe_le_coe.1 (inf_le_inf_right _ hab)

end TopCat
