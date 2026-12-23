/-
The side collars of a cylinder `[0, 1] × W`: local diffeomorphisms onto `[0, 1] × (collar)`.
-/
import Canon.Bordism.SideCollar
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiffeomorphComp
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The side collars of a cylinder

Let `c : [0, ∞) × Y → W` be a map.  The map `BordismB.sideCollar c` from `[0, ∞) × ([0, 1] × Y)`
to `[0, 1] × W`, `(t, (u, y)) ↦ (u, c (t, y))`, is the product of the identity of `[0, 1]` with
`c`, after the rearrangement of the three factors.  It is a local diffeomorphism when `c` is,
injective when `c` is, its image is `[0, 1] × range c`, and the image of the points with
half-line coordinate `0` is `[0, 1] × c '' {t = 0}`.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace BordismB

section Rearrange

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA) (A : Type*) [TopologicalSpace A]
  [ChartedSpace HA A]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
  [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP) (P : Type*) [TopologicalSpace P]
  [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) (Y : Type*) [TopologicalSpace Y] [ChartedSpace G Y]

/-- The rearrangement `A × (P × Y) ≃ P × (A × Y)`, `(a, (p, y)) ↦ (p, (a, y))`, as a
diffeomorphism. -/
def prodLeftComm : (A × (P × Y)) ≃ₘ^∞⟮IA.prod (IP.prod J), IP.prod (IA.prod J)⟯ (P × (A × Y)) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))

/-- The rearrangement `A × (P × Y) ≃ P × (A × Y)` sends `(a, (p, y))` to `(p, (a, y))`. -/
theorem prodLeftComm_apply (q : A × (P × Y)) :
    prodLeftComm IA A IP P J Y q = (q.2.1, (q.1, q.2.2)) :=
  rfl

end Rearrange

section SideCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y]
  {c : EuclideanHalfSpace 1 × Y → W}

omit [TopologicalSpace W] in
/-- The side collar is the product of the identity of `[0, 1]` with the collar, after the
rearrangement of the factors. -/
theorem sideCollar_eq_prodMap_comp (c : EuclideanHalfSpace 1 × Y → W) :
    sideCollar c = Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) c ∘
      prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) J Y := by
  funext q
  rfl

/-- The side collar given by a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sideCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod I) ∞ (sideCollar c) := by
  rw [sideCollar_eq_prodMap_comp (J := J), Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff]
  exact IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph hc

omit [TopologicalSpace W] [ChartedSpace H W] [TopologicalSpace Y] [ChartedSpace G Y] in
/-- The side collar given by an injective map is injective. -/
theorem injective_sideCollar (hc : Function.Injective c) : Function.Injective (sideCollar c) := by
  rintro ⟨t, u, y⟩ ⟨t', u', y'⟩ h
  have h1 : u = u' := congrArg Prod.fst h
  have h2 : c (t, y) = c (t', y') := congrArg Prod.snd h
  have h3 := hc h2
  rw [Prod.mk.injEq] at h3
  rw [h1, h3.1, h3.2]

omit [TopologicalSpace W] [ChartedSpace H W] [TopologicalSpace Y] [ChartedSpace G Y] in
/-- The image of the side collar is the cylinder over the image of the collar. -/
theorem range_sideCollar (c : EuclideanHalfSpace 1 × Y → W) :
    range (sideCollar c) = (univ : Set (Icc (0 : ℝ) 1)) ×ˢ range c := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨mem_univ _, ⟨(p.1, p.2.2), rfl⟩⟩
  · rintro ⟨-, ⟨p, hp⟩⟩
    exact ⟨(p.1, (q.1, p.2)), Prod.ext rfl hp⟩

omit [TopologicalSpace W] [ChartedSpace H W] [TopologicalSpace Y] [ChartedSpace G Y] in
/-- The side collar sends the points with half-line coordinate `0` onto the cylinder over the
image of such points under the collar. -/
theorem image_sideCollar (c : EuclideanHalfSpace 1 × Y → W) :
    sideCollar c '' {p | p.1.1 0 = 0} =
      (univ : Set (Icc (0 : ℝ) 1)) ×ˢ (c '' {p | p.1.1 0 = 0}) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_univ _, ⟨(p.1, p.2.2), hp, rfl⟩⟩
  · rintro ⟨-, ⟨p, hp, hpq⟩⟩
    exact ⟨(p.1, (q.1, p.2)), hp, Prod.ext rfl hpq⟩

omit [TopologicalSpace W] [ChartedSpace H W] [TopologicalSpace Y] [ChartedSpace G Y] in
/-- Side collars given by collars with disjoint images have disjoint images. -/
theorem disjoint_range_sideCollar {Y' : Type} {c' : EuclideanHalfSpace 1 × Y' → W}
    (h : Disjoint (range c) (range c')) :
    Disjoint (range (sideCollar c)) (range (sideCollar c')) := by
  rw [range_sideCollar, range_sideCollar]
  exact Set.disjoint_prod.2 (Or.inr h)

end SideCollar

section Reparametrised

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type} [TopologicalSpace G']
  {K : ModelWithCorners ℝ F' G'} {Q : Type} [TopologicalSpace Q] [ChartedSpace G' Q]
  {c : EuclideanHalfSpace 1 × Y → W}

/-- The side collar read through a diffeomorphism `Φ` from a manifold `Q` onto the side
`[0, 1] × Y` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sideCollar_comp (Φ : Q ≃ₘ^∞⟮K, (𝓡∂ 1).prod J⟯ (Icc (0 : ℝ) 1 × Y))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod K) ((𝓡∂ 1).prod I) ∞
      (fun p : EuclideanHalfSpace 1 × Q => sideCollar c (p.1, Φ p.2)) := by
  intro p
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod K) ((𝓡∂ 1).prod ((𝓡∂ 1).prod J)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) Φ) p :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      Φ.isLocalDiffeomorph p
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod I) (Icc (0 : ℝ) 1 × W) h1
    (isLocalDiffeomorph_sideCollar hc _)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The side collar read through a diffeomorphism onto the side is injective when the collar
is. -/
theorem injective_sideCollar_comp (Φ : Q ≃ₘ^∞⟮K, (𝓡∂ 1).prod J⟯ (Icc (0 : ℝ) 1 × Y))
    (hc : Function.Injective c) :
    Function.Injective (fun p : EuclideanHalfSpace 1 × Q => sideCollar c (p.1, Φ p.2)) :=
  (injective_sideCollar hc).comp (Function.injective_id.prodMap Φ.injective)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The side collar read through a diffeomorphism onto the side has the same image. -/
theorem range_sideCollar_comp (Φ : Q ≃ₘ^∞⟮K, (𝓡∂ 1).prod J⟯ (Icc (0 : ℝ) 1 × Y))
    (c : EuclideanHalfSpace 1 × Y → W) :
    range (fun p : EuclideanHalfSpace 1 × Q => sideCollar c (p.1, Φ p.2)) =
      (univ : Set (Icc (0 : ℝ) 1)) ×ˢ range c := by
  rw [← range_sideCollar]
  exact (Function.surjective_id.prodMap Φ.surjective).range_comp (sideCollar c)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The side collar read through a diffeomorphism onto the side sends the points with
half-line coordinate `0` onto the cylinder over the image of such points under the collar. -/
theorem image_sideCollar_comp (Φ : Q ≃ₘ^∞⟮K, (𝓡∂ 1).prod J⟯ (Icc (0 : ℝ) 1 × Y))
    (c : EuclideanHalfSpace 1 × Y → W) :
    (fun p : EuclideanHalfSpace 1 × Q => sideCollar c (p.1, Φ p.2)) '' {p | p.1.1 0 = 0} =
      (univ : Set (Icc (0 : ℝ) 1)) ×ˢ (c '' {p | p.1.1 0 = 0}) := by
  rw [← image_sideCollar]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, Φ p.2), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, Φ.symm p.2), hp, by simp⟩

end Reparametrised

section Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The two ends `{0} × W` and `{1} × W` of the cylinder `[0, 1] × W` are the images of the
points with half-line coordinate `0` under its two collars. -/
theorem image_cylinderCollars_eq (W : Type) :
    cylinderInCollar W '' {p | p.1.1 0 = 0} ∪ cylinderOutCollar W '' {p | p.1.1 0 = 0} =
      ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set W) := by
  ext q
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨Or.inl (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff p).2 hp)), mem_univ _⟩
    · exact ⟨Or.inr (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff p).2 hp)), mem_univ _⟩
  · rintro ⟨hq, -⟩
    rcases hq with hq | hq
    · left
      refine ⟨(Manifold.halfLineMk 0, q.2), by simp [Manifold.halfLineMk], ?_⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderInCollar_fst]
      simp [collarProfile_zero, hq]
    · right
      refine ⟨(Manifold.halfLineMk 0, q.2), by simp [Manifold.halfLineMk], ?_⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderOutCollar_fst]
      have hq' : q.1 = ⊤ := hq
      simp [collarProfile_zero, hq']

/-- The boundary of the cylinder `[0, 1] × W` over a manifold whose boundary is covered by two
collars `c` and `c'`: the two ends of the cylinder together with the two sides over the
boundary of `W`. -/
theorem boundary_Icc_prod {Y Y' : Type} {c : EuclideanHalfSpace 1 × Y → W}
    {c' : EuclideanHalfSpace 1 × Y' → W}
    (hW : I.boundary W = c '' {p | p.1.1 0 = 0} ∪ c' '' {p | p.1.1 0 = 0}) :
    ((𝓡∂ 1).prod I).boundary (Icc (0 : ℝ) 1 × W) =
      (cylinderInCollar W '' {p | p.1.1 0 = 0} ∪ cylinderOutCollar W '' {p | p.1.1 0 = 0}) ∪
        (sideCollar c '' {p | p.1.1 0 = 0} ∪ sideCollar c' '' {p | p.1.1 0 = 0}) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc, hW, image_cylinderCollars_eq,
    image_sideCollar, image_sideCollar, ← Set.prod_union, Set.union_comm]
  rfl

end Boundary

end BordismB
