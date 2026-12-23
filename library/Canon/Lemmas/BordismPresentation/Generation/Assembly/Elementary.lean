/-
Handles of index zero and one between standard surfaces are values of paragraphs.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Surfaces
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Components

/-!
# Handles between standard surfaces

A handle of index zero is determined by the surface below it up to a diffeomorphism above, a
handle of index one by the components of its feet up to diffeomorphisms below and above.  As a
diffeomorphism brings the components of the feet to the front of a standard surface, one handle
for each of the three patterns is enough: a new sphere, two first components joined, a genus added
to the first component.

## Main results

* `BordismPresentation.Generation.exists_feet_front`: two points come to the front.
* `BordismPresentation.Generation.isParagraphValue_toClass_of_handleClasses`: handles between
  standard surfaces are values of paragraphs as soon as the three standard ones are.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB Set

noncomputable section

namespace BordismPresentation.Generation

variable {φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}

/-- An isomorphism of standard values brings a given point into the first component. -/
theorem exists_front_apply (hs : List ℕ)
    (z : (valueBordism φ.obj φ.hom (closedStandard hs)).carrier) :
    ∃ (a : ℕ) (rest : List ℕ) (q : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
        (valueBordism φ.obj φ.hom (closedStandard (a :: rest)))),
      ∃ v, q z = glueL (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard rest)) v := by
  obtain ⟨a, rest, v, q, -, hq⟩ := exists_front (t := φ.hom₂) hs z
  refine ⟨a, rest, q, v, ?_⟩
  obtain ⟨_, rfl, e⟩ | ⟨_, hw, -⟩ := (hq () z).1 rfl
  exacts [e, hw.elim]

/-- An isomorphism of standard values brings two given points into the first component, or the
first into the first and the second into the second component. -/
theorem exists_feet_front (hs : List ℕ)
    (z₀ z₁ : (valueBordism φ.obj φ.hom (closedStandard hs)).carrier) :
    (∃ (a : ℕ) (rest : List ℕ) (q : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
        (valueBordism φ.obj φ.hom (closedStandard (a :: rest)))),
      (∃ v, q z₀ = glueL (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard rest)) v) ∧
      ∃ v, q z₁ = glueL (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard rest)) v) ∨
    ∃ (a b : ℕ) (rest : List ℕ) (q : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
        (valueBordism φ.obj φ.hom (closedStandard (a :: b :: rest)))),
      (∃ v, q z₀ = glueL (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard (b :: rest))) v) ∧
      ∃ v, q z₁ = glueR (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard (b :: rest)))
        (glueL (valueBordism φ.obj φ.hom (closedComponentSentence b))
          (valueBordism φ.obj φ.hom (closedStandard rest)) v) := by
  obtain ⟨a, rest, q, v, hv⟩ := exists_front_apply hs z₀
  rcases glue_cases (valueBordism φ.obj φ.hom (closedComponentSentence a))
    (valueBordism φ.obj φ.hom (closedStandard rest)) (q z₁) with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact .inl ⟨a, rest, q, ⟨v, hv⟩, w, hw⟩
  · obtain ⟨b, rest', q', v', hv'⟩ := exists_front_apply rest w
    refine .inr ⟨a, b, rest', q.trans (glueDiffeo (CollarDiffeo.refl _) q'), ⟨v, ?_⟩, v', ?_⟩
    · exact (congrArg _ hv).trans (glueDiffeo_glueL _ q' v)
    · exact (congrArg _ hw).trans ((glueDiffeo_glueR _ q' w).trans (congrArg _ hv'))

/-- Two points of the image of a connected space lie in one component. -/
theorem mem_connectedComponent_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] {f : X → Y} (hf : Continuous f) {y y' : Y} (hy : ∃ v, y = f v)
    (hy' : ∃ v, y' = f v) : y' ∈ connectedComponent y :=
  let ⟨v, hv⟩ := hy
  let ⟨v', hv'⟩ := hy'
  (isPreconnected_range hf).subset_connectedComponent ⟨v, hv.symm⟩ ⟨v', hv'.symm⟩

variable (φ) in
/-- The class of a bordism between standard surfaces is the value of a paragraph. -/
abbrev IsStandardValue (hs hs' : List ℕ) (x : standardSurface φ hs ⟶ standardSurface φ hs') :
    Prop :=
  IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ (closedStandard hs) (closedStandard hs')
    (toClass x)

/-- Suppose that the standard components are connected, that diffeomorphisms between standard
surfaces are realised, that handles are unique in the stated sense and that one handle of each of
the three patterns is the value of a paragraph.  Then every handle of index zero or one between
standard surfaces is one. -/
theorem isParagraphValue_toClass_of_handleClasses
    (hconn : ∀ h, ConnectedSpace (valueBordism φ.obj φ.hom (closedComponentSentence h)).carrier)
    (hdiffeo : ∀ (hs hs' : List ℕ)
      (p : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
        (valueBordism φ.obj φ.hom (closedStandard hs'))),
      IsRealised φ.obj φ.hom φ.hom₂ (closedStandard hs) (closedStandard hs') p)
    (hzeroUnique : ∀ ⦃L M M' : ClosedOrientedManifold 2⦄ (W : BordismB L M) (W' : BordismB L M'),
      Handle.IsZeroHandle W → Handle.IsZeroHandle W' →
      ∃ q : M ⟶ M', diffeoClasses 2 q ∧ (Hom.mk W' : L ⟶ M') = (Hom.mk W : L ⟶ M) ≫ q)
    (honeUnique : ∀ ⦃L M M' : ClosedOrientedManifold 2⦄ (W : BordismB L M) (W' : BordismB L M')
      (d d' : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier),
      Handle.IsOneHandle W d → Handle.IsOneHandle W' d' →
      (∀ i, d' i 0 ∈ connectedComponent (d i 0)) →
      ∃ (p : L ⟶ L) (q : M ⟶ M'), diffeoClasses 2 p ∧ diffeoClasses 2 q ∧
        (Hom.mk W' : L ⟶ M') = p ≫ (Hom.mk W : L ⟶ M) ≫ q)
    (hzero : ∀ hs, ∃ W : BordismB (standardSurface φ hs) (standardSurface φ (0 :: hs)),
      Handle.IsZeroHandle W ∧ IsStandardValue φ hs (0 :: hs) (Hom.mk W))
    (hjoin : ∀ a b hs, ∃ (W : BordismB (standardSurface φ (a :: b :: hs))
        (standardSurface φ ((a + b) :: hs)))
        (d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ (a :: b :: hs)).carrier),
      Handle.IsOneHandle W d ∧
      (∃ v, d false 0 = surfaceEquiv _ (glueL (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard (b :: hs))) v)) ∧
      (∃ v, d true 0 = surfaceEquiv _ (glueR (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard (b :: hs)))
        (glueL (valueBordism φ.obj φ.hom (closedComponentSentence b))
          (valueBordism φ.obj φ.hom (closedStandard hs)) v))) ∧
      IsStandardValue φ _ _ (Hom.mk W))
    (hgenus : ∀ a hs, ∃ (W : BordismB (standardSurface φ (a :: hs))
        (standardSurface φ ((a + 1) :: hs)))
        (d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ (a :: hs)).carrier),
      Handle.IsOneHandle W d ∧
      (∀ i, ∃ v, d i 0 = surfaceEquiv _ (glueL
        (valueBordism φ.obj φ.hom (closedComponentSentence a))
        (valueBordism φ.obj φ.hom (closedStandard hs)) v)) ∧
      IsStandardValue φ _ _ (Hom.mk W))
    {hs hs' : List ℕ} {x : standardSurface φ hs ⟶ standardSurface φ hs'}
    (hx : handleClasses x) : IsStandardValue φ hs hs' x := by
  have := hconn
  have hcomp : ∀ {i j k : List ℕ} {u : standardSurface φ i ⟶ standardSurface φ j}
      {v : standardSurface φ j ⟶ standardSurface φ k},
      IsStandardValue φ i j u → IsStandardValue φ j k v → IsStandardValue φ i k (u ≫ v) :=
    fun {i j k u v} hu hv => (congrArg (IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ _ _)
      (toClass_comp u v)).mpr (hu.comp hv)
  have hD : ∀ {i j : List ℕ} {u : standardSurface φ i ⟶ standardSurface φ j},
      diffeoClasses 2 u → IsStandardValue φ i j u := fun {i j u} hu => by
    obtain ⟨f, hf, rfl⟩ := hu
    exact (congrArg (IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ _ _)
      (toClass_ofDiffeo f hf)).mpr (hdiffeo i j _).1
  obtain ⟨W, rfl, hW | ⟨d, hW⟩⟩ := hx
  · obtain ⟨W₀, hW₀, hv⟩ := hzero hs
    obtain ⟨q, hq, e⟩ := hzeroUnique W₀ W hW₀ hW
    exact e ▸ hcomp hv (hD hq)
  have key : ∀ (hs₁ hs₂ : List ℕ)
      (q : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
        (valueBordism φ.obj φ.hom (closedStandard hs₁)))
      (W₀ : BordismB (standardSurface φ hs₁) (standardSurface φ hs₂))
      (d₀ : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ hs₁).carrier),
      Handle.IsOneHandle W₀ d₀ → IsStandardValue φ hs₁ hs₂ (Hom.mk W₀) →
      (∀ i, surfaceDiffeo q (d i 0) ∈ connectedComponent (d₀ i 0)) →
      IsStandardValue φ hs hs' (Hom.mk W) := by
    intro hs₁ hs₂ q W₀ d₀ hW₀ hv hd
    let e := ClosedOrientedManifold.isoOfDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q)
    let r₀ := Diffeomorph.refl (𝓡 2) (standardSurface φ hs').carrier ∞
    obtain ⟨p, r, hp, hr, hpr⟩ := honeUnique W₀ _ d₀ _ hW₀
      (hW.relabel (surfaceDiffeo q).symm
        (BordismB.preserves_symm _ (preserves_surfaceDiffeo q)) r₀ (preserves_refl _)) hd
    refine property_of_translate (Z := standardSurface φ) (D := diffeoClasses 2)
      (P := IsStandardValue φ) hcomp hD hv (p := e.hom ≫ p) (q := r)
      ((diffeoClasses 2).comp_mem _ _ (diffeoClasses.ofDiffeo _ _) hp) hr ?_
    rw [Category.assoc, ← hpr, ← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo]
    exact ((congrArg (e.hom ≫ ·) (congrArg (e.inv ≫ ·) ((congrArg (Hom.mk W ≫ ·)
      (Hom.ofDiffeo_refl _)).trans (Category.comp_id _)))).trans (e.hom_inv_id_assoc _)).symm
  rcases exists_feet_front hs ((surfaceEquiv _).symm (d false 0))
      ((surfaceEquiv _).symm (d true 0)) with
    ⟨a, rest, q, h₀, h₁⟩ | ⟨a, b, rest, q, h₀, h₁⟩
  · obtain ⟨W₀, d₀, hW₀, hf, hv⟩ := hgenus a rest
    refine key _ _ q W₀ d₀ hW₀ hv fun i => mem_connectedComponent_range
      ((surfaceEquiv _).continuous.comp
        (isLocalDiffeomorph_glueL _ _).contMDiff.continuous) (hf i) ?_
    cases i
    exacts [h₀.imp fun v e => congrArg (surfaceEquiv _) e,
      h₁.imp fun v e => congrArg (surfaceEquiv _) e]
  · obtain ⟨W₀, d₀, hW₀, hf₀, hf₁, hv⟩ := hjoin a b rest
    refine key _ _ q W₀ d₀ hW₀ hv (Bool.rec ?_ ?_)
    · exact mem_connectedComponent_range ((surfaceEquiv _).continuous.comp
        (isLocalDiffeomorph_glueL _ _).contMDiff.continuous) hf₀
        (h₀.imp fun v e => congrArg (surfaceEquiv _) e)
    · exact mem_connectedComponent_range ((surfaceEquiv _).continuous.comp
        ((isLocalDiffeomorph_glueR _ _).contMDiff.continuous.comp
          (isLocalDiffeomorph_glueL _ _).contMDiff.continuous)) hf₁
        (h₁.imp fun v e => congrArg (surfaceEquiv _) e)

end BordismPresentation.Generation
