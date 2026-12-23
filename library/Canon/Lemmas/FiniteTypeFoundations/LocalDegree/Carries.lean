/-
Local orientations carried along maps of topological manifolds.
-/
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.TopManifold.PreservesOnOpen
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.Topology.EquivariantMap
import Canon.TopManifold.OrientationPreserving

/-!
# Local orientations along maps

An orientation of a manifold gives a class in the local homology of the manifold itself at each
point, zero off the interior.  Preservation of orientations by a map is then a condition at the
single points, which composes, depends on the germ of the map alone and, on a preconnected open
set, holds everywhere or nowhere.

* `Carries μ ν f x`: the germ of `f` at `x` carries `μ x` to `ν (f x)`.
* `LocalDegree.IsFamilyOn μ U`: on the open set `U` of charted points `μ` is a locally
  consistent family of generators.
* `LocalDegree.carries_or_carries_neg`: the dichotomy.
* `LocalDegree.localClass o`: the classes of an orientation.
* `LocalDegree.preservesOn_iff`: preservation of orientations read at the points.
-/

open AlgebraicTopology Set Filter Topology TopManifold

noncomputable section

universe u

namespace FiniteTypeFoundations.LocalDegree

variable {n : ℕ} {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- A family of classes of local homology in the degree `n`, one at each point. -/
abbrev ClassFamily (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  ∀ x : X, homologyAlong ℤ ({x} : Set X) n

/-- Near `x` the map `f` is continuous and injective, and it carries `μ x` to `ν (f x)`. -/
def Carries (μ : ClassFamily n X) (ν : ClassFamily n Y) (f : X → Y) (x : X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (p : U) (_ : (p : X) = x) (hc : ContinuousOn f U)
    (hi : InjOn f U) (α : homologyAlong ℤ ({p} : Set U) n),
    (homologyAlong.map ℤ (Subtype.val : U → X) continuous_subtype_val Subtype.val_injective
      p n).hom α = μ p ∧
      (homologyAlong.map ℤ (U.domRestrict f) hc.domRestrict hi.injective p n).hom α =
        ν (U.domRestrict f p)

variable {μ : ClassFamily n X} {ν ν' : ClassFamily n Y} {κ : ClassFamily n Z} {f f' : X → Y}
  {g : Y → Z} {x : X}

/-- Two equal injective maps induce the same map of local homology, read at equal images. -/
theorem map_eq_of_funext {f₁ f₂ : W → Y} (h : f₁ = f₂) (hc₁ : Continuous f₁)
    (hi₁ : Function.Injective f₁) (hc₂ : Continuous f₂) (hi₂ : Function.Injective f₂) (w : W)
    (α : homologyAlong ℤ ({w} : Set W) n) (ν : ClassFamily n Y) :
    ((homologyAlong.map ℤ f₁ hc₁ hi₁ w n).hom α = ν (f₁ w)) ↔
      (homologyAlong.map ℤ f₂ hc₂ hi₂ w n).hom α = ν (f₂ w) := by
  subst h
  exact Iff.rfl

/-- Carrying is shown by any open embedding around the point. -/
theorem Carries.intro {e : W → X} (he : IsOpenEmbedding e) (w : W) (hc : Continuous (f ∘ e))
    (hi : Function.Injective (f ∘ e)) (α : homologyAlong ℤ ({w} : Set W) n)
    (hα : (homologyAlong.map ℤ e he.continuous he.injective w n).hom α = μ (e w))
    (hfα : (homologyAlong.map ℤ (f ∘ e) hc hi w n).hom α = ν (f (e w))) :
    Carries μ ν f (e w) := by
  have hc' : ContinuousOn f (range e) := by
    rintro _ ⟨v, rfl⟩
    exact ((he.continuousAt_iff).1 hc.continuousAt).continuousWithinAt
  have hi' : InjOn f (range e) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact congrArg e (hi h)
  let r : W → range e := rangeFactorization e
  have hrc : Continuous r := he.continuous.subtype_mk _
  have hri : Function.Injective r := fun a b h => he.injective (congrArg Subtype.val h)
  refine ⟨range e, he.isOpen_range, r w, rfl, hc', hi',
    (homologyAlong.map ℤ r hrc hri w n).hom α, ?_, ?_⟩
  · exact (homologyAlong.map_map ℤ r hrc hri Subtype.val continuous_subtype_val
      Subtype.val_injective w n α).trans hα
  · exact (homologyAlong.map_map ℤ r hrc hri ((range e).domRestrict f) hc'.domRestrict
      hi'.injective w n α).trans hfα

/-- What a map carries is seen along every open embedding around the point. -/
theorem Carries.map_eq [T1Space X] {e : W → X} (he : IsOpenEmbedding e) {w : W}
    (h : Carries μ ν f (e w)) (hc : Continuous (f ∘ e)) (hi : Function.Injective (f ∘ e))
    (α : homologyAlong ℤ ({w} : Set W) n)
    (hα : (homologyAlong.map ℤ e he.continuous he.injective w n).hom α = μ (e w)) :
    (homologyAlong.map ℤ (f ∘ e) hc hi w n).hom α = ν (f (e w)) := by
  obtain ⟨U, hU, p, hp, hfc, hfi, β, hβ, hfβ⟩ := h
  obtain ⟨p, hpU⟩ := p
  change p = e w at hp
  subst hp
  have hx : e w ∈ U := hpU
  have : T1Space W := he.isEmbedding.t1Space
  let V : Set W := e ⁻¹' U
  have hV : IsOpen V := hU.preimage he.continuous
  obtain ⟨γ, hγ⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : V → W)
    hV.isOpenEmbedding_subtypeVal ⟨w, hx⟩ n).2 α
  let e' : V → U := fun v => ⟨e v.1, v.2⟩
  have he'c : Continuous e' := (he.continuous.comp continuous_subtype_val).subtype_mk _
  have he'i : Function.Injective e' :=
    fun a b hab => Subtype.ext (he.injective (congrArg Subtype.val hab))
  have hγβ : (homologyAlong.map ℤ e' he'c he'i ⟨w, hx⟩ n).hom γ = β := by
    apply (homologyAlong.bijective_map ℤ (Subtype.val : U → X) hU.isOpenEmbedding_subtypeVal
      ⟨e w, hx⟩ n).1
    refine Eq.trans ?_ hβ.symm
    rw [← hα, ← hγ]
    exact (homologyAlong.map_map ℤ e' he'c he'i Subtype.val continuous_subtype_val
      Subtype.val_injective ⟨w, hx⟩ n γ).trans
        (homologyAlong.map_map ℤ (Subtype.val : V → W) continuous_subtype_val
          Subtype.val_injective e he.continuous he.injective ⟨w, hx⟩ n γ).symm
  refine Eq.trans ?_ hfβ
  rw [← hγβ, ← hγ]
  exact (homologyAlong.map_map ℤ (Subtype.val : V → W) continuous_subtype_val
    Subtype.val_injective (f ∘ e) hc hi ⟨w, hx⟩ n γ).trans
      (homologyAlong.map_map ℤ e' he'c he'i (U.domRestrict f) hfc.domRestrict hfi.injective
        ⟨w, hx⟩ n γ).symm

/-- The identity carries every family to itself. -/
theorem Carries.self (μ : ClassFamily n X) (x : X) : Carries μ μ id x :=
  Carries.intro (f := id) (e := id) IsOpenEmbedding.id x continuous_id Function.injective_id (μ x)
    (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) μ x)
    (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) μ x)

/-- Carrying depends on the germ of the map alone. -/
theorem Carries.congr [T1Space X] (h : Carries μ ν f x) (hff : f =ᶠ[𝓝 x] f') :
    Carries μ ν f' x := by
  obtain ⟨U, hU, ⟨y, hx⟩, hy, hc, hi, -, -, -⟩ := id h
  change y = x at hy
  subst hy
  obtain ⟨V, hVf, hV, hxV⟩ := mem_nhds_iff.1 hff
  let e : ↥(U ∩ V) → X := Subtype.val
  have he : IsOpenEmbedding e := (hU.inter hV).isOpenEmbedding_subtypeVal
  have heq : f ∘ e = f' ∘ e := funext fun v => hVf v.2.2
  have hec : Continuous (f ∘ e) := (hc.mono inter_subset_left).domRestrict
  have hei : Function.Injective (f ∘ e) := (hi.mono inter_subset_left).injective
  have hec' : Continuous (f' ∘ e) := heq ▸ hec
  have hei' : Function.Injective (f' ∘ e) := heq ▸ hei
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ e he ⟨y, hx, hxV⟩ n).2 (μ y)
  exact Carries.intro he _ hec' hei' α hα
    ((map_eq_of_funext heq hec hei hec' hei' _ α ν).1 (h.map_eq he hec hei α hα))

/-- Carrying composes. -/
theorem Carries.comp [T1Space X] [T1Space Y] (hf : Carries μ ν f x) (hg : Carries ν κ g (f x)) :
    Carries μ κ (g ∘ f) x := by
  obtain ⟨U, hU, ⟨y, hx⟩, hy, hc, hi, -, -, -⟩ := id hf
  change y = x at hy
  subst hy
  obtain ⟨V, hV, ⟨z, hfx⟩, hz, hgc, hgi, β, hβ, hgβ⟩ := id hg
  change z = f y at hz
  subst hz
  let O : Set X := U ∩ f ⁻¹' V
  have hO : IsOpen O := hc.isOpen_inter_preimage hU hV
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : O → X)
    hO.isOpenEmbedding_subtypeVal ⟨y, hx, hfx⟩ n).2 (μ y)
  let f₀ : O → V := fun v => ⟨f v.1, v.2.2⟩
  have hf₀c : Continuous f₀ := (hc.mono inter_subset_left).domRestrict.subtype_mk _
  have hf₀i : Function.Injective f₀ :=
    fun a b hab => Subtype.ext (hi a.2.1 b.2.1 (congrArg Subtype.val hab))
  have h₀ : (homologyAlong.map ℤ f₀ hf₀c hf₀i ⟨y, hx, hfx⟩ n).hom α = β := by
    apply (homologyAlong.bijective_map ℤ (Subtype.val : V → Y) hV.isOpenEmbedding_subtypeVal
      ⟨f y, hfx⟩ n).1
    refine Eq.trans ?_ hβ.symm
    exact (homologyAlong.map_map ℤ f₀ hf₀c hf₀i Subtype.val continuous_subtype_val
      Subtype.val_injective ⟨y, hx, hfx⟩ n α).trans
        (hf.map_eq hO.isOpenEmbedding_subtypeVal
          (continuous_subtype_val.comp hf₀c) (Subtype.val_injective.comp hf₀i) α hα)
  refine Carries.intro hO.isOpenEmbedding_subtypeVal (⟨y, hx, hfx⟩ : O)
    (hgc.domRestrict.comp hf₀c) (hgi.injective.comp hf₀i) α hα ?_
  refine Eq.trans ?_ hgβ
  rw [← h₀]
  exact (homologyAlong.map_map ℤ f₀ hf₀c hf₀i (V.domRestrict g) hgc.domRestrict hgi.injective
    ⟨y, hx, hfx⟩ n α).symm

/-- The image class is unique. -/
theorem Carries.unique [T1Space X] (h : Carries μ ν f x) (h' : Carries μ ν' f x) :
    ν (f x) = ν' (f x) := by
  obtain ⟨U, hU, p, rfl, hc, hi, α, hα, hfα⟩ := h
  exact hfα.symm.trans (h'.map_eq hU.isOpenEmbedding_subtypeVal hc.domRestrict
    hi.injective α hα)

/-- If `g ∘ f` and the local homeomorphism `f` carry, then so does `g`. -/
theorem Carries.of_comp [T1Space X] {U : Set X} (hU : IsOpen U) (hx : x ∈ U)
    (hf : IsOpenEmbedding (U.domRestrict f)) (hfc : Carries μ ν f x)
    (hgf : Carries μ κ (g ∘ f) x) : Carries ν κ g (f x) := by
  obtain ⟨V, hV, ⟨y, hxV⟩, hy, hc, hi, -, -, -⟩ := id hgf
  change y = x at hy
  subst hy
  let e : ↥(U ∩ V) → X := Subtype.val
  have he : IsOpenEmbedding e := (hU.inter hV).isOpenEmbedding_subtypeVal
  have hincl : IsOpenEmbedding (inclusion (inter_subset_left : U ∩ V ⊆ U)) := by
    refine IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal ?_
    exact he
  have hfe : IsOpenEmbedding (f ∘ e) := hf.comp hincl
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ e he ⟨y, hx, hxV⟩ n).2 (μ y)
  have hgc : Continuous ((g ∘ f) ∘ e) := (hc.mono inter_subset_right).domRestrict
  have hgi : Function.Injective ((g ∘ f) ∘ e) := (hi.mono inter_subset_right).injective
  exact Carries.intro hfe _ hgc hgi α (hfc.map_eq he hfe.continuous hfe.injective α hα)
    (hgf.map_eq he hgc hgi α hα)

/-- Carrying is linear in the families. -/
theorem Carries.neg (h : Carries μ ν f x) : Carries (-μ) (-ν) f x := by
  obtain ⟨U, hU, p, hp, hc, hi, α, hα, hfα⟩ := h
  exact ⟨U, hU, p, hp, hc, hi, -α, by rw [map_neg, hα]; rfl, by rw [map_neg, hfα]; rfl⟩

/-- Only the values at the two points matter. -/
theorem Carries.congr_target (h : Carries μ ν f x) (hν : ν (f x) = ν' (f x)) :
    Carries μ ν' f x := by
  obtain ⟨U, hU, p, rfl, hc, hi, α, hα, hfα⟩ := h
  exact ⟨U, hU, p, rfl, hc, hi, α, hα, hfα.trans hν⟩

/-- An open embedding of an open set pushes every family forward. -/
theorem exists_carries [T1Space X] {U : Set X} (hU : IsOpen U)
    (hf : IsOpenEmbedding (U.domRestrict f)) (μ : ClassFamily n X) :
    ∃ ν : ClassFamily n Y, ∀ x ∈ U, Carries μ ν f x := by
  classical
  obtain ⟨α, hα⟩ := homologyAlong.exists_map_eq (R := ℤ) (Subtype.val : U → X)
    hU.isOpenEmbedding_subtypeVal μ
  let ν : ClassFamily n Y := fun y =>
    if h : ∃ a : U, U.domRestrict f a = y then
      h.choose_spec ▸ (homologyAlong.map ℤ (U.domRestrict f) hf.continuous hf.injective
        h.choose n).hom (α h.choose)
    else 0
  have key : ∀ (a a' : U) (h : U.domRestrict f a' = U.domRestrict f a),
      (h ▸ (homologyAlong.map ℤ (U.domRestrict f) hf.continuous hf.injective a' n).hom (α a') :
        homologyAlong ℤ ({U.domRestrict f a} : Set Y) n) =
      (homologyAlong.map ℤ (U.domRestrict f) hf.continuous hf.injective a n).hom (α a) := by
    intro a a' h
    obtain rfl := hf.injective h
    rfl
  refine ⟨ν, fun x hx => Carries.intro hU.isOpenEmbedding_subtypeVal (⟨x, hx⟩ : U) hf.continuous
    hf.injective (α ⟨x, hx⟩) (hα _) ?_⟩
  have hex : ∃ a : U, U.domRestrict f a = f x := ⟨⟨x, hx⟩, rfl⟩
  show _ = ν (f x)
  simp only [ν, dif_pos hex]
  exact (key ⟨x, hx⟩ _ hex.choose_spec).symm

/-- On the open set `U`, whose points have charts, the classes `μ` form a locally consistent
family of generators. -/
def IsFamilyOn (μ : ClassFamily n X) (U : Set X) : Prop :=
  IsOpen U ∧ (∀ x ∈ U, ∃ e : OpenPartialHomeomorph X (ULift.{u} (EuclideanSpace ℝ (Fin n))),
      x ∈ e.source) ∧
    ∃ ω : ClassFamily n U, IsLocallyConsistent ℤ n ω ∧
      (∀ p, Submodule.span ℤ {ω p} = ⊤) ∧
      ∀ p : U, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
        p n).hom (ω p) = μ p

/-- The points of a space with a chart of an open set have charts in it. -/
theorem exists_chart_subtype {U : Set X} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph X (ULift.{u} (EuclideanSpace ℝ (Fin n))),
      x ∈ e.source) (p : U) :
    ∃ e : OpenPartialHomeomorph U (ULift.{u} (EuclideanSpace ℝ (Fin n))), p ∈ e.source := by
  have : Nonempty U := ⟨p⟩
  obtain ⟨e, he⟩ := h p p.2
  refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, ?_⟩
  simpa using he

/-- Two generators of the local homology at a charted point agree up to sign. -/
theorem eq_or_eq_neg_of_span [T1Space X] {a b : homologyAlong ℤ ({x} : Set X) n}
    (e : OpenPartialHomeomorph X (ULift.{u} (EuclideanSpace ℝ (Fin n)))) (he : x ∈ e.source)
    (ha : Submodule.span ℤ {a} = ⊤) (hb : Submodule.span ℤ {b} = ⊤) : a = b ∨ a = -b := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
    (n := n) (by rw [(ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin n))).finrank_eq,
      finrank_euclideanSpace_fin])
  obtain ⟨u₁, rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ a).1 ha
  obtain ⟨u₂, rfl⟩ := (span_singleton_eq_top_iff_exists_units_smul h₀ b).1 hb
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;> rcases Int.units_eq_one_or u₂ with rfl | rfl <;>
    simp

/-- A family of generators is nowhere its own negative. -/
theorem IsFamilyOn.ne_neg [T1Space X] {U : Set X} (hμ : IsFamilyOn μ U) (hx : x ∈ U) :
    μ x ≠ -μ x := by
  obtain ⟨hU, hch, ω, -, hgen, hω⟩ := hμ
  obtain ⟨e, he⟩ := hch x hx
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
    (n := n) (by rw [(ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin n))).finrank_eq,
      finrank_euclideanSpace_fin])
  have hs : Submodule.span ℤ {μ x} = ⊤ := by
    rw [← hω ⟨x, hx⟩]
    exact (span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal _ n) _).2 (hgen _)
  exact (neg_ne_self_of_bijective_smul ((span_singleton_eq_top_iff_bijective_smul h₀ _).1 hs)
    (by norm_num)).symm

/-- The negatives of a family of generators form one. -/
theorem IsFamilyOn.neg {U : Set X} (hμ : IsFamilyOn μ U) : IsFamilyOn (-μ) U := by
  obtain ⟨hU, hch, ω, hc, hgen, hω⟩ := hμ
  refine ⟨hU, hch, fun p => -ω p, hc.neg, fun p => ?_, fun p => by rw [map_neg, hω p]; rfl⟩
  rw [← Set.neg_singleton, Submodule.span_neg]
  exact hgen p

/-- An open embedding carries a family of generators to one on the image. -/
theorem IsFamilyOn.image [T1Space X] [T1Space Y] {U : Set X} (hμ : IsFamilyOn μ U)
    (hf : IsOpenEmbedding (U.domRestrict f)) (h : ∀ x ∈ U, Carries μ ν f x) :
    IsFamilyOn ν (f '' U) := by
  obtain ⟨hU, hch, ω, hc, hgen, hω⟩ := hμ
  have hr : range (U.domRestrict f) = f '' U := range_domRestrict f U
  have hV : IsOpen (f '' U) := hr ▸ hf.isOpen_range
  let f₀ : U → ↥(f '' U) := fun p => ⟨f p.1, mem_image_of_mem f p.2⟩
  have hf₀ : IsOpenEmbedding f₀ := IsOpenEmbedding.of_comp _ hV.isOpenEmbedding_subtypeVal hf
  have hf₀s : Function.Surjective f₀ := fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩
  obtain ⟨π, hπ⟩ := homologyAlong.exists_map_eq (R := ℤ) (Subtype.val : ↥(f '' U) → Y)
    hV.isOpenEmbedding_subtypeVal ν
  have hπω : ∀ p, (homologyAlong.map ℤ f₀ hf₀.continuous hf₀.injective p n).hom (ω p) =
      π (f₀ p) := fun p => by
    apply (homologyAlong.bijective_map ℤ (Subtype.val : ↥(f '' U) → Y)
      hV.isOpenEmbedding_subtypeVal (f₀ p) n).1
    rw [hπ]
    exact (homologyAlong.map_map ℤ f₀ hf₀.continuous hf₀.injective Subtype.val
      continuous_subtype_val Subtype.val_injective p n (ω p)).trans
        ((h p p.2).map_eq hU.isOpenEmbedding_subtypeVal hf.continuous hf.injective (ω p) (hω p))
  refine ⟨hV, ?_, π, hc.of_map_eq_of_surjective f₀ hf₀ hf₀s hπω, fun q => ?_, hπ⟩
  · rintro _ ⟨x, hx, rfl⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    obtain ⟨e, he⟩ := exists_chart_subtype hU hch ⟨x, hx⟩
    refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp [hr]; exact ⟨x, hx, rfl⟩, ?_⟩
    rw [mem_preimage, show f x = U.domRestrict f ⟨x, hx⟩ from rfl,
      hf.toOpenPartialHomeomorph_left_inv]
    exact he
  · obtain ⟨p, rfl⟩ := hf₀s q
    rw [← hπω p]
    exact (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ f₀ hf₀ p n) _).2
      (hgen p)

/-- Being a family of generators is local. -/
theorem IsFamilyOn.of_local [T1Space X] {U : Set X}
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ V ⊆ U ∧ IsFamilyOn μ V) : IsFamilyOn μ U := by
  have hU : IsOpen U := isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨V, hxV, hVU, hV⟩ := h x hx
    exact ⟨V, hVU, hV.1, hxV⟩
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) (Subtype.val : U → X)
    hU.isOpenEmbedding_subtypeVal μ
  have key : ∀ {V : Set X}, IsFamilyOn μ V → ∀ hVU : V ⊆ U, ∀ q : V,
      ∃ π : ClassFamily n V, IsLocallyConsistent ℤ n π ∧ Submodule.span ℤ {π q} = ⊤ ∧
        ∃ hi : IsOpenEmbedding (inclusion hVU), ∀ v,
          (homologyAlong.map ℤ (inclusion hVU) hi.continuous hi.injective v n).hom (π v) =
            ω (inclusion hVU v) := by
    rintro V ⟨hV, -, π, hπc, hπg, hπ⟩ hVU q
    have hi : IsOpenEmbedding (inclusion hVU) :=
      IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
    refine ⟨π, hπc, hπg q, hi, fun v => ?_⟩
    apply (homologyAlong.bijective_map ℤ (Subtype.val : U → X) hU.isOpenEmbedding_subtypeVal
      (inclusion hVU v) n).1
    rw [hω]
    exact (homologyAlong.map_map ℤ (inclusion hVU) hi.continuous hi.injective Subtype.val
      continuous_subtype_val Subtype.val_injective v n (π v)).trans (hπ v)
  refine ⟨hU, fun x hx => ?_, ω, fun p => ?_, fun p => ?_, hω⟩
  · obtain ⟨V, hxV, hVU, hV⟩ := h x hx
    exact hV.2.1 x hxV
  · obtain ⟨V, hxV, hVU, hV⟩ := h p p.2
    obtain ⟨π, hπc, -, hi, hπ⟩ := key hV hVU ⟨p, hxV⟩
    exact hπc.exists_of_map_eq _ hi hπ ⟨p, hxV⟩
  · obtain ⟨V, hxV, hVU, hV⟩ := h p p.2
    obtain ⟨π, -, hπg, hi, hπ⟩ := key hV hVU ⟨p, hxV⟩
    have he := hπ ⟨p, hxV⟩
    rw [show p = inclusion hVU ⟨p, hxV⟩ from rfl, ← he]
    exact (span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ _ hi ⟨p, hxV⟩ n) _).2 hπg

/-- A family of generators on a smaller open set. -/
theorem IsFamilyOn.mono [T1Space X] [RegularSpace X] {U V : Set X} (hμ : IsFamilyOn μ U)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsFamilyOn μ V := by
  obtain ⟨hU, hch, ω, hc, hgen, hω⟩ := hμ
  have hi : IsOpenEmbedding (inclusion hVU) :=
    IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
  obtain ⟨π, hπ⟩ := homologyAlong.exists_map_eq (R := ℤ) (inclusion hVU) hi ω
  refine ⟨hV, fun x hx => hch x (hVU hx), π, hc.of_map_eq _ hi hπ, fun p => ?_, fun p => ?_⟩
  · refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hi p n) _).1 ?_
    rw [hπ]
    exact hgen _
  · rw [← hω (inclusion hVU p), ← hπ p]
    exact (homologyAlong.map_map ℤ (inclusion hVU) hi.continuous hi.injective Subtype.val
      continuous_subtype_val Subtype.val_injective p n (π p)).symm

/-- **The dichotomy**: between families of generators an open embedding of a preconnected open
set carries everywhere, or carries everywhere to the negatives. -/
theorem carries_or_carries_neg [T2Space X] [T1Space Y] [RegularSpace Y] {U : Set X} {V : Set Y}
    (hμ : IsFamilyOn μ U) (hν : IsFamilyOn ν V) (hUc : IsPreconnected U)
    (hf : IsOpenEmbedding (U.domRestrict f)) (hfV : MapsTo f U V) :
    (∀ x ∈ U, Carries μ ν f x) ∨ ∀ x ∈ U, Carries μ (-ν) f x := by
  obtain ⟨hU, hch, ω, hc, hgen, hω⟩ := hμ
  obtain ⟨hV, -, π, hπc, hπg, hπ⟩ := hν
  let f₀ : U → V := fun p => ⟨f p.1, hfV p.2⟩
  have hf₀ : IsOpenEmbedding f₀ := IsOpenEmbedding.of_comp _ hV.isOpenEmbedding_subtypeVal hf
  obtain ⟨ρ, hρ⟩ := homologyAlong.exists_map_eq (R := ℤ) f₀ hf₀ π
  have hρc : IsLocallyConsistent ℤ n ρ := hπc.of_map_eq f₀ hf₀ hρ
  have hρg : ∀ p, Submodule.span ℤ {ρ p} = ⊤ := fun p => by
    refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ f₀ hf₀ p n) _).1 ?_
    rw [hρ]
    exact hπg _
  -- what the family pulled back gives
  have key : ∀ p : U, (homologyAlong.map ℤ (f ∘ Subtype.val) hf.continuous hf.injective p n).hom
      (ρ p) = ν (f p) := fun p => by
    rw [← hπ (f₀ p), ← hρ p]
    exact (homologyAlong.map_map ℤ f₀ hf₀.continuous hf₀.injective Subtype.val
      continuous_subtype_val Subtype.val_injective p n (ρ p)).symm
  have hcases : ω = ρ ∨ ω = -ρ := by
    rcases isEmpty_or_nonempty U with hE | ⟨⟨p₀⟩⟩
    · exact .inl (funext fun p => (hE.false p).elim)
    have : PreconnectedSpace U := Subtype.preconnectedSpace hUc
    obtain ⟨e, he⟩ := exists_chart_subtype hU hch p₀
    rcases eq_or_eq_neg_of_span e he (hgen p₀) (hρg p₀) with h | h
    · exact .inl (funext (IsLocallyConsistent.eq_of_eq (exists_chart_subtype hU hch) hc hρc h))
    · exact .inr (funext (IsLocallyConsistent.eq_of_eq (exists_chart_subtype hU hch) hc hρc.neg h))
  rcases hcases with h | h
  · refine .inl fun x hx => Carries.intro hU.isOpenEmbedding_subtypeVal (⟨x, hx⟩ : U)
      hf.continuous hf.injective (ω ⟨x, hx⟩) (hω _) ?_
    rw [h]
    exact key _
  · refine .inr fun x hx => Carries.intro hU.isOpenEmbedding_subtypeVal (⟨x, hx⟩ : U)
      hf.continuous hf.injective (ω ⟨x, hx⟩) (hω _) ?_
    rw [h, Pi.neg_apply, map_neg, key]
    rfl

/-- In the dichotomy one point decides. -/
theorem carries_of_carries [T2Space X] [T1Space Y] [RegularSpace Y] {U : Set X} {V : Set Y}
    (hμ : IsFamilyOn μ U) (hν : IsFamilyOn ν V) (hUc : IsPreconnected U)
    (hf : IsOpenEmbedding (U.domRestrict f)) (hfV : MapsTo f U V) {x₀ : X} (hx₀ : x₀ ∈ U)
    (h : Carries μ ν f x₀) (hx : x ∈ U) : Carries μ ν f x := by
  rcases carries_or_carries_neg hμ hν hUc hf hfV with h' | h'
  · exact h' x hx
  · exact absurd (h.unique (h' x₀ hx₀)) (hν.ne_neg (hfV hx₀))

section Manifold

variable [NeZero n]

/-- A manifold is regular. -/
theorem regularSpace_of_manifold {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold n M) : RegularSpace M :=
  have := hM.t2Space
  have := hM.normalSpace
  inferInstance

/-- The interior of a manifold is open. -/
theorem isOpen_manifoldInterior {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold n M) : IsOpen (manifoldInterior n M) := by
  have h : manifoldInterior n M = (boundary n M)ᶜ :=
    Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩
  exact h ▸ hM.isClosed_boundary.isOpen_compl

variable (o : TopManifold.Orientation n X) (o' : TopManifold.Orientation n Y)

open Classical in
/-- The class of an orientation in the space itself; zero off the interior. -/
def localClass : ClassFamily n X := fun x =>
  if h : x ∈ manifoldInterior n X then
    (homologyAlong.map ℤ (Subtype.val : ↥(manifoldInterior n X) → X) continuous_subtype_val
      Subtype.val_injective ⟨x, h⟩ n).hom (o.toFun ⟨x, h⟩).val
  else 0

omit [NeZero n] in
/-- The class at an interior point. -/
theorem localClass_eq (p : ↥(manifoldInterior n X)) :
    (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective p n).hom
      (o.toFun p).val = localClass o p := by
  obtain ⟨x, hx⟩ := p
  unfold localClass
  split
  · rfl
  · contradiction

omit [NeZero n] in
/-- The classes of an orientation are locally consistent. -/
theorem isLocallyConsistent_orientation :
    IsLocallyConsistent ℤ n fun p => (o.toFun p).val := by
  intro p
  obtain ⟨e, hpe, het, r, hr, z, -, hz⟩ := o.locally_consistent p
  refine ⟨e.symm '' Metric.ball (e p) r, ?_, ⟨e p, Metric.mem_ball_self hr, e.left_inv hpe⟩, z,
    hz⟩
  exact e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by simp [het])

/-- The classes of an orientation are a family of generators on the interior. -/
theorem isFamilyOn_localClass (hX : IsTopologicalManifold n X) :
    IsFamilyOn (localClass o) (manifoldInterior n X) := by
  refine ⟨isOpen_manifoldInterior hX, fun x hx => ?_, _, isLocallyConsistent_orientation o,
    fun p => (o.toFun p).span_eq_top, localClass_eq o⟩
  rcases hX.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
  · exact ⟨Φ.trans Homeomorph.ulift.symm.toOpenPartialHomeomorph, by simpa using hΦ⟩
  · exact absurd ⟨Φ, hΦ, h0⟩ hx

omit [NeZero n] in
/-- An orientation from a family of generators on an interior which is Hausdorff. -/
theorem exists_orientation_of_t2Space [T2Space ↥(manifoldInterior n X)] {μ : ClassFamily n X}
    (h : IsFamilyOn μ (manifoldInterior n X)) :
    ∃ o : TopManifold.Orientation n X, ∀ x ∈ manifoldInterior n X, localClass o x = μ x := by
  obtain ⟨hI, hch, ω, hc, hgen, hω⟩ := h
  refine ⟨⟨fun p => ⟨ω p, hgen p⟩, fun p => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨e, he⟩ := exists_chart_subtype hI hch p
    obtain ⟨e₁, hpe₁, he₁⟩ := AlgebraicTopology.exists_chart_target_eq_univ e he
    obtain ⟨r, hr, z, hzgen, hz⟩ :=
      homologyAlong.exists_ball_of_isLocallyConsistent ℤ hc hgen e₁ hpe₁
    let L : ULift.{u} (EuclideanSpace ℝ (Fin n)) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.ulift
    refine ⟨e₁.transHomeomorph L, by simpa using hpe₁, by simp [he₁], r, hr, ?_⟩
    have hset : (e₁.transHomeomorph L).symm '' Metric.ball (e₁.transHomeomorph L p) r =
        e₁.symm '' Metric.ball (e₁ p) r := by
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨L.symm v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨L v, hv, by simp⟩
    have key : ∀ A : Set ↥(manifoldInterior n X), A = e₁.symm '' Metric.ball (e₁ p) r →
        ∃ μB : homologyAlong ℤ A n, Submodule.span ℤ {μB} = ⊤ ∧ ∀ y (hy : y ∈ A),
          (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) n).hom μB = ω y := by
      rintro A rfl
      exact ⟨z, hzgen, hz⟩
    exact key _ hset
  · exact (localClass_eq ⟨fun p => ⟨ω p, hgen p⟩, _⟩ ⟨x, hx⟩).symm.trans (hω ⟨x, hx⟩)

omit [NeZero n] in
/-- **An orientation from a family of generators** on the interior. -/
theorem exists_orientation (hX : IsTopologicalManifold n X) {μ : ClassFamily n X}
    (h : IsFamilyOn μ (manifoldInterior n X)) :
    ∃ o : TopManifold.Orientation n X, ∀ x ∈ manifoldInterior n X, localClass o x = μ x :=
  have := hX.t2Space
  exists_orientation_of_t2Space h

variable {o o'}

omit [NeZero n] in
/-- An open embedding of an open set respects the interior. -/
theorem mem_manifoldInterior_iff_of_embedding {U : Set X} (hU : IsOpen U)
    (hf : IsOpenEmbedding (U.domRestrict f)) (hx : x ∈ U) :
    f x ∈ manifoldInterior n Y ↔ x ∈ manifoldInterior n X :=
  ⟨fun h _ hb => h ((mem_boundary_iff_of_isOpenEmbedding hf ⟨x, hx⟩).2
      ((mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩).1 hb)),
    fun h _ hb => h ((mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩).2
      ((mem_boundary_iff_of_isOpenEmbedding hf ⟨x, hx⟩).1 hb))⟩

/-- **Preservation of orientations read at the points.** -/
theorem preservesOn_iff (hX : IsTopologicalManifold n X) (hY : IsTopologicalManifold n Y)
    {U : Set X} (hU : IsOpen U) (hf : IsOpenEmbedding (U.domRestrict f)) :
    o.PreservesOn o' f U ↔
      ∀ x ∈ U, x ∈ manifoldInterior n X → Carries (localClass o) (localClass o') f x := by
  have := hX.t2Space
  have := hY.t2Space
  have hI := isOpen_manifoldInterior hX
  let ι : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} → X := fun p => p.1.1
  have hι : IsOpenEmbedding ι :=
    hI.isOpenEmbedding_subtypeVal.comp
      (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  let κ : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} → U := fun p => ⟨ι p, p.2⟩
  have hfc : Continuous (f ∘ ι) := hf.continuous.comp (hι.continuous.subtype_mk fun p => p.2)
  have hfi : Function.Injective (f ∘ ι) :=
    hf.injective.comp fun p q h => hι.injective (congrArg Subtype.val h : (κ p : X) = κ q)
  rw [Orientation.preservesOn_iff_of_isOpen hU]
  constructor
  · rintro ⟨hm, hc, hi, hp⟩ x hxU hxI
    obtain ⟨α, hα, hgα⟩ := hp ⟨⟨x, hxI⟩, hxU⟩
    refine Carries.intro hι ⟨⟨x, hxI⟩, hxU⟩ hfc hfi α ?_ ?_
    · refine Eq.trans ?_ (localClass_eq o ⟨x, hxI⟩)
      rw [← hα]
      exact (homologyAlong.map_map ℤ (Subtype.val : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} →
        ↥(manifoldInterior n X)) continuous_subtype_val Subtype.val_injective Subtype.val
        continuous_subtype_val Subtype.val_injective ⟨⟨x, hxI⟩, hxU⟩ n α).symm
    · refine Eq.trans ?_ (localClass_eq o' ⟨f x, hm ⟨x, hxI⟩ hxU⟩)
      rw [← hgα]
      exact (homologyAlong.map_map ℤ _ hc hi Subtype.val continuous_subtype_val
        Subtype.val_injective ⟨⟨x, hxI⟩, hxU⟩ n α).symm
  · intro h
    have hm : ∀ p : ↥(manifoldInterior n X), (p : X) ∈ U → f p ∈ manifoldInterior n Y :=
      fun p hp => (mem_manifoldInterior_iff_of_embedding hU hf hp).2 p.2
    have hc : Continuous fun p : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} =>
        (⟨f p.1, hm p.1 p.2⟩ : ↥(manifoldInterior n Y)) := hfc.subtype_mk _
    have hi : Function.Injective fun p : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} =>
        (⟨f p.1, hm p.1 p.2⟩ : ↥(manifoldInterior n Y)) :=
      fun p q hpq => hfi (congrArg Subtype.val hpq)
    refine ⟨hm, hc, hi, fun p => ?_⟩
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ
      (Subtype.val : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} → ↥(manifoldInterior n X))
      (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal p n).2 (o.toFun p.1).val
    refine ⟨α, hα, ?_⟩
    apply (homologyAlong.bijective_map ℤ (Subtype.val : ↥(manifoldInterior n Y) → Y)
      (isOpen_manifoldInterior hY).isOpenEmbedding_subtypeVal ⟨f p.1, hm p.1 p.2⟩ n).1
    rw [localClass_eq]
    refine (homologyAlong.map_map ℤ _ hc hi Subtype.val continuous_subtype_val
      Subtype.val_injective p n α).trans ((h p.1 p.2 p.1.2).map_eq hι hfc hfi α ?_)
    refine Eq.trans ?_ (localClass_eq o p.1)
    rw [← hα]
    exact (homologyAlong.map_map ℤ (Subtype.val : {p : ↥(manifoldInterior n X) // (p : X) ∈ U} →
      ↥(manifoldInterior n X)) continuous_subtype_val Subtype.val_injective Subtype.val
      continuous_subtype_val Subtype.val_injective p n α).symm

end Manifold

end FiniteTypeFoundations.LocalDegree
