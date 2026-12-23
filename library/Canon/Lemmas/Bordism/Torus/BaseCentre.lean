import Canon.Lemmas.Bordism.Torus.BaseBirth
import Canon.Lemmas.Bordism.Torus.ComapHomotopy

/-!
# Structures on a product with a vector space

A structure on the product of some spheres and a vector space is determined, up to a path of
structures, by its values over the zero of the vector space.

## Main definitions

* `FurtherTheorems.TorusCircles.centreStr`: the structure that is everywhere the one over the zero.
* `FurtherTheorems.TorusCircles.IsCentrePath N N₀ N₁ g L`: over the zero the structures `N₀` and `N₁`
  are joined by structures pulled back from `N`.

## Main results

* `FurtherTheorems.TorusCircles.piZero_mk_cell_centreStr`: a structure and its values over the zero.
* `FurtherTheorems.TorusCircles.IsCentrePath.piZero_mk_cell_eq`: the cells of `N₀` and `N₁`.
* `FurtherTheorems.TorusCircles.IsCentrePath.axisInvertible`: the closed 1-morphisms of `N₀` and `N₁`.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.TorusCircles

variable {κ : Type} [Fintype κ] {b : κ → ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n p q : ℕ} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The tangent spaces of a product of spheres and a vector space do not depend on the vector. -/
theorem mem_tangentSpace_sphereProd_congr {x : (i : κ) → Fin (b i + 1) → ℝ} {w w' : W}
    {u : ((i : κ) → Fin (b i + 1) → ℝ) × W} (hx : x ∈ sphereProd b)
    (hu : u ∈ tangentSpace (sphereProd b ×ˢ (univ : Set W)) (x, w)) :
    u ∈ tangentSpace (sphereProd b ×ˢ (univ : Set W)) (x, w') :=
  (mem_tangentSpace_sphereProd (z := (x, w')) hx).2
    ((mem_tangentSpace_sphereProd (z := (x, w)) hx).1 hu)

/-- The structure that is at every point that over the zero of the vector space. -/
def centreStr (N : StructuredSubset F E n (((i : κ) → Fin (b i + 1) → ℝ) × W))
    (hN : N.carrier = sphereProd b ×ˢ univ) :
    StructuredSubset F E n (((i : κ) → Fin (b i + 1) → ℝ) × W) :=
  N.comap N.isSubmanifold (g := fun v => (v.1, 0)) (L := fun _ => ContinuousLinearMap.id ℝ _)
    (fun v hv => by rw [hN] at hv ⊢; exact ⟨hv.1, mem_univ _⟩)
    (fun v hv u hu => by
      rw [hN] at hv hu ⊢
      exact mem_tangentSpace_sphereProd_congr hv.1 hu)
    (fun _ _ _ _ h => h) (by fun_prop) (by fun_prop)

/-- Over the zero of the vector space the structures `N₀` and `N₁` are the ends of a path of
structures pulled back from `N` along the maps `g` and the linear maps `L`. -/
structure IsCentrePath (N : StructuredSubset F E n V')
    (N₀ N₁ : StructuredSubset F E n (((i : κ) → Fin (b i + 1) → ℝ) × W))
    (g : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → V')
    (L : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → ((i : κ) → Fin (b i + 1) → ℝ) × W →L[ℝ] V') :
    Prop where
  /-- The manifold of the first structure is the product. -/
  carrier_left : N₀.carrier = sphereProd b ×ˢ univ
  /-- The manifold of the second structure is the product. -/
  carrier_right : N₁.carrier = sphereProd b ×ˢ univ
  /-- The maps depend continuously on the time and the point. -/
  continuous_map : Continuous fun z : ℝ × ((i : κ) → Fin (b i + 1) → ℝ) => g z.1 z.2
  /-- The linear maps depend continuously on the time and the point. -/
  continuous_lin : Continuous fun z : ℝ × ((i : κ) → Fin (b i + 1) → ℝ) => L z.1 z.2
  /-- The maps lead to the manifold of `N`. -/
  mem : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphereProd b, g p x ∈ N.carrier
  /-- The linear maps lead to its tangent spaces. -/
  mem_tangentSpace : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphereProd b,
    ∀ u ∈ tangentSpace (sphereProd b ×ˢ (univ : Set W)) (x, 0),
      L p x u ∈ tangentSpace N.carrier (g p x)
  /-- The linear maps are injective on the tangent spaces. -/
  eq_zero : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphereProd b,
    ∀ u ∈ tangentSpace (sphereProd b ×ˢ (univ : Set W)) (x, 0), L p x u = 0 → u = 0
  /-- At time `0` this is the first structure. -/
  left : ∀ x u (hv : (x, 0) ∈ N₀.carrier) (hu : u ∈ tangentSpace N₀.carrier (x, 0))
    (hv' : g 0 x ∈ N.carrier) (hu' : L 0 x u ∈ tangentSpace N.carrier (g 0 x)),
      N₀.total ⟨(x, 0), hv⟩ ⟨u, hu⟩ = N.total ⟨_, hv'⟩ ⟨_, hu'⟩
  /-- At time `1` this is the second structure. -/
  right : ∀ x u (hv : (x, 0) ∈ N₁.carrier) (hu : u ∈ tangentSpace N₁.carrier (x, 0))
    (hv' : g 1 x ∈ N.carrier) (hu' : L 1 x u ∈ tangentSpace N.carrier (g 1 x)),
      N₁.total ⟨(x, 0), hv⟩ ⟨u, hu⟩ = N.total ⟨_, hv'⟩ ⟨_, hu'⟩

variable [FiniteDimensional ℝ V'] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **A structure on a product with a vector space is constant along it up to homotopy.** -/
theorem piZero_mk_cell_centreStr (N : StructuredSubset F E n (((i : κ) → Fin (b i + 1) → ℝ) × W))
    (hN : N.carrier = sphereProd b ×ˢ univ)
    {f : ((i : κ) → Fin (b i + 1) → ℝ) × W → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts p q} (h : N.Fits f I) (h' : (centreStr N hN).Fits f I) :
    SSet.π₀.mk (N.cell f hf I h) = SSet.π₀.mk ((centreStr N hN).cell f hf I h') := by
  refine N.piZero_mk_cell_eq_of_pullbacks N (centreStr N hN) rfl
    (g := fun p v => (v.1, (1 - p) • v.2)) (L := fun _ _ => ContinuousLinearMap.id ℝ _)
    ?_ (fun p _ v hv => by rw [hN] at hv ⊢; exact ⟨hv.1, mem_univ _⟩) continuous_const
    (fun p _ v hv u hu => by
      rw [hN] at hv hu ⊢
      exact mem_tangentSpace_sphereProd_congr hv.1 hu) (fun _ _ _ _ _ _ h => h)
    (fun v u hv hu hv' hu' => N.total_congr ?_ rfl)
    (fun v u hv hu hv' hu' => N.total_congr ?_ rfl) hf h h'
  · fun_prop
  · simp
  · simp

/-- **Translations of the vector space do not change the cells**, up to homotopy. -/
theorem exists_piZero_mk_cell_translate
    (N : StructuredSubset F E n (((i : κ) → Fin (b i + 1) → ℝ) × W))
    (hN : N.carrier = sphereProd b ×ˢ univ) (w : W)
    {f : ((i : κ) → Fin (b i + 1) → ℝ) × W → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ fun v => f (v.1, v.2 - w)) {I : Cuts p q} (h : N.Fits f I) :
    ∃ h', SSet.π₀.mk (N.cell f hf I h) = SSet.π₀.mk (N.cell _ hf' I h') := by
  have hk : ∀ {v : ((i : κ) → Fin (b i + 1) → ℝ) × W} (w' : W), v ∈ (centreStr N hN).carrier →
      (v.1, w') ∈ (centreStr N hN).carrier := fun {v} w' hv => by
    change v ∈ N.carrier at hv
    show (v.1, w') ∈ N.carrier
    rw [hN] at hv ⊢
    exact ⟨hv.1, mem_univ _⟩
  have h₀ : (centreStr N hN).Fits f I := h.congr_carrier rfl
  obtain ⟨h₁, e⟩ : ∃ h₁, SSet.π₀.mk ((centreStr N hN).cell f hf I h₀) =
      SSet.π₀.mk ((centreStr N hN).cell _ hf' I h₁) := by
    refine ⟨_, (centreStr N hN).piZero_mk_cell_eq_of_transport (centreStr N hN)
      (g := fun v => (v.1, v.2 + w)) (h := fun v => (v.1, v.2 - w)) (by fun_prop) (by fun_prop)
      (fun v hv => hk _ hv) (fun v hv => hk _ hv) (fun v _ => by simp) (fun v _ => by simp)
      (fun v u u' hu => N.total_congr rfl (hu.trans ?_)) hf hf' (fun v _ => by simp) h₀⟩
    rw [show (fun v : ((i : κ) → Fin (b i + 1) → ℝ) × W => (v.1, v.2 + w)) = fun v => v + (0, w)
      from funext fun v => by simp [Prod.ext_iff], fderiv_add_const, fderiv_fun_id]
    rfl
  have h' : N.Fits (fun v => f (v.1, v.2 - w)) I := h₁.congr_carrier rfl
  exact ⟨h', (piZero_mk_cell_centreStr N hN hf h h₀).trans
    (e.trans (piZero_mk_cell_centreStr N hN hf' h' h₁).symm)⟩

namespace IsCentrePath

variable {N : StructuredSubset F E n V'}

/-- **A structure on a product with a vector space is determined by its values over the zero**, up
to homotopy. -/
theorem piZero_mk_cell_eq {N₀ N₁ : StructuredSubset F E n (((i : κ) → Fin (b i + 1) → ℝ) × W)}
    {g : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → V'}
    {L : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → ((i : κ) → Fin (b i + 1) → ℝ) × W →L[ℝ] V'}
    (H : IsCentrePath N N₀ N₁ g L) {f : ((i : κ) → Fin (b i + 1) → ℝ) × W → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I : Cuts p q} (h₀ : N₀.Fits f I) (h₁ : N₁.Fits f I) :
    SSet.π₀.mk (N₀.cell f hf I h₀) = SSet.π₀.mk (N₁.cell f hf I h₁) := by
  have hN₀ := H.carrier_left
  have hN₁ := H.carrier_right
  have hc : ∀ {v : ((i : κ) → Fin (b i + 1) → ℝ) × W}, v ∈ N₀.carrier → v.1 ∈ sphereProd b :=
    fun hv => (hN₀ ▸ hv : _ ∈ sphereProd b ×ˢ univ).1
  have ht : ∀ {v u : ((i : κ) → Fin (b i + 1) → ℝ) × W}, v ∈ N₀.carrier →
      u ∈ tangentSpace N₀.carrier v → u ∈ tangentSpace (sphereProd b ×ˢ (univ : Set W)) (v.1, 0) :=
    fun {v u} hv hu => by
      rw [hN₀] at hu
      exact mem_tangentSpace_sphereProd_congr (hc hv) hu
  have hz : Continuous fun z : N₀.carrier × Icc (0 : ℝ) 1 => ((z.2 : ℝ), z.1.1.1) := by fun_prop
  have k₀ : (centreStr N₀ hN₀).Fits f I := h₀.congr_carrier rfl
  have k₁ : (centreStr N₁ hN₁).Fits f I := h₁.congr_carrier rfl
  refine (piZero_mk_cell_centreStr N₀ hN₀ hf h₀ k₀).trans
    (Eq.trans ?_ (piZero_mk_cell_centreStr N₁ hN₁ hf h₁ k₁).symm)
  exact N.piZero_mk_cell_eq_of_pullbacks (centreStr N₀ hN₀) (centreStr N₁ hN₁)
    (hN₁.trans hN₀.symm) (g := fun p v => g p v.1) (L := fun p v => L p v.1)
    (H.continuous_map.comp hz) (fun p hp v hv => H.mem p hp _ (hc hv)) (H.continuous_lin.comp hz)
    (fun p hp v hv u hu => H.mem_tangentSpace p hp _ (hc hv) u (ht hv hu))
    (fun p hp v hv u hu => H.eq_zero p hp _ (hc hv) u (ht hv hu))
    (fun v u hv hu hv' hu' => H.left _ _ _ _ _ _) (fun v u hv hu hv' hu' => H.right _ _ _ _ _ _)
    hf k₀ k₁

variable {N₀ N₁ : StructuredSubset F E n (LineSpace b)} {g : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → V'}
  {L : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → LineSpace b →L[ℝ] V'}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- Structures joined over the zero of the line give closed 1-morphisms with invertible values
together. -/
theorem axisInvertible (H : IsCentrePath N N₀ N₁ g L) (hC : IsSymmetricMonoidalComplete C) :
    AxisInvertible Z N₀ ↔ AxisInvertible Z N₁ :=
  have hc := H.carrier_right.trans H.carrier_left.symm
  ⟨fun h s hs m e I h₁ hm hI =>
      (invHor_congr hC (H.piZero_mk_cell_eq _ (h₁.congr_carrier hc.symm) h₁)).1
        (h s hs m e I _ hm hI),
    fun h s hs m e I h₀ hm hI =>
      (invHor_congr hC (H.piZero_mk_cell_eq _ h₀ (h₀.congr_carrier hc))).2 (h s hs m e I _ hm hI)⟩

end IsCentrePath

end FurtherTheorems.TorusCircles
