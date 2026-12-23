import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandard
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightTilt

/-!
# Natural straight data with two critical points deform to the long box

The paths of straight data with two critical points to the standard cubic over the cube times the
long box are natural in the parameters, so data natural in the simplices of a simplicial set give
a deformation of their map, through straight data with two critical points, the same framings and
colours, to the map of the boxes on the sides of their intervals.

## Main definitions

* `CobordismGeneral.Generation.StraightData.normalSweep`, `standardSweep`, `boxSweep`.

## Main results

* `CobordismGeneral.Generation.StraightData.isHomotopic_boxData`: the two maps are homotopic.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation.StraightData

variable {P P' Q Q' : Type} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Q]
  [TopologicalSpace Q'] {j i m : ℕ} {k : Fin (j + 2) → ℕ}

/-- Following new last two directions is natural in the parameters. -/
theorem retarget_grid_comap (X : StraightData P k m i) {Y : StraightData P' k m i} (ψ : C(P', P))
    (hI : Y.grid = X.grid.comap ψ) (hμ : ∀ x s, Y.profile (x, s) = X.profile (x, ψ s))
    (φ : C(Q, P)) {G : MovingGrid Q fun r ↦ k (lastDirections j r)} {ν : ℝ × Q → ℝ} {p q : C(Q, ℝ)}
    (hG : IsStraightFold G ν p q) (φ' : C(Q', P'))
    {G' : MovingGrid Q' fun r ↦ k (lastDirections j r)} {ν' : ℝ × Q' → ℝ} {p' q' : C(Q', ℝ)}
    (hG' : IsStraightFold G' ν' p' q') (χ : C(Q', Q)) (hχ : ∀ z, φ (χ z) = ψ (φ' z))
    (hG₁ : G' = G.comap χ) (hν : ∀ x z, ν' (x, z) = ν (x, χ z)) :
    (Y.retarget φ' hG').grid = (X.retarget φ hG).grid.comap χ :=
  X.straight.retargetGrid_comap φ hG Y.straight φ' hG' ψ χ hχ hI hμ hG₁ hν

variable (X : StraightData P k m i) {Y : StraightData P' k m i} (ψ : C(P', P))
  (hI : Y.grid = X.grid.comap ψ) (hμ : ∀ x s, Y.profile (x, s) = X.profile (x, ψ s))
  (hp : ∀ s, Y.left s = X.left (ψ s)) (hq : ∀ s, Y.right s = X.right (ψ s))
  (h2 : HasTwoCriticalPoints X.profile X.left X.right)
  (h2' : HasTwoCriticalPoints Y.profile Y.left Y.right)
include hI hμ hp hq

/-- The intervals and the fold of the path to the cubic are natural in the parameters. -/
theorem normalised_comap :
    (Y.normalised h2').grid =
        (X.normalised h2).grid.comap (ψ.prodMap (ContinuousMap.id I)) ∧
      ∀ x z, (Y.normalised h2').profile (x, z) =
        (X.normalised h2).profile (x, ψ.prodMap (ContinuousMap.id I) z) := by
  have hlo : ∀ r c s, (lastTwoGrid Y.grid).lo r c s = (lastTwoGrid X.grid).lo r c (ψ s) :=
    fun r c s ↦ by rw [hI]; rfl
  have hhi : ∀ r c s, (lastTwoGrid Y.grid).hi r c s = (lastTwoGrid X.grid).hi r c (ψ s) :=
    fun r c s ↦ by rw [hI]; rfl
  have hn := fun z ↦ X.straight.fold.normalProfile_comap h2 Y.straight.fold h2' ψ hμ hp hq z
  refine ⟨X.retarget_grid_comap ψ hI hμ _ _ _ _ _ (fun _ ↦ rfl) ?_ (fun x z ↦ (hn z).1 x),
    fun x z ↦ (hn z).1 x⟩
  refine MovingGrid.ext_ends (funext₂ fun r c ↦ ContinuousMap.ext fun z ↦ ?_)
    (funext₂ fun r c ↦ ContinuousMap.ext fun z ↦ ?_)
  · exact (X.straight.fold.normalGrid_comap h2 Y.straight.fold h2' ψ hμ hp hq hlo hhi z r c).1
  · exact (X.straight.fold.normalGrid_comap h2 Y.straight.fold h2' ψ hμ hp hq hlo hhi z r c).2

/-- The intervals and the fold of the way on are natural in the parameters. -/
theorem standardised_comap :
    (Y.standardised h2').grid =
        (X.standardised h2).grid.comap (ψ.prodMap (ContinuousMap.id I)) ∧
      ∀ x z, (Y.standardised h2').profile (x, z) =
        (X.standardised h2).profile (x, ψ.prodMap (ContinuousMap.id I) z) := by
  have hlo : ∀ r c s, (lastTwoGrid Y.grid).lo r c s = (lastTwoGrid X.grid).lo r c (ψ s) :=
    fun r c s ↦ by rw [hI]; rfl
  have hhi : ∀ r c s, (lastTwoGrid Y.grid).hi r c s = (lastTwoGrid X.grid).hi r c (ψ s) :=
    fun r c s ↦ by rw [hI]; rfl
  have hs := fun z ↦ X.straight.fold.standard_comap h2 Y.straight.fold h2' ψ hμ hp hq hlo hhi z
  obtain ⟨hg, hf⟩ := X.normalised_comap ψ hI hμ hp hq h2 h2'
  refine ⟨((X.normalised h2).comap (atTime 1)).retarget_grid_comap
    (Y := (Y.normalised h2').comap (atTime 1)) ψ ?_ (fun x s ↦ hf x (s, 1)) _ _ _ _ _
      (fun _ ↦ rfl) ?_ (fun x z ↦ (hs z).1 x), fun x z ↦ (hs z).1 x⟩
  · change (Y.normalised h2').grid.comap (atTime 1) = _
    rw [hg]
    rfl
  · refine MovingGrid.ext_ends (funext₂ fun r c ↦ ContinuousMap.ext fun z ↦ ?_)
      (funext₂ fun r c ↦ ContinuousMap.ext fun z ↦ ?_)
    · exact ((hs z).2.2.2 r c).1
    · exact ((hs z).2.2.2 r c).2

omit hp in
/-- The sides of the intervals do not change along maps of parameters. -/
theorem IsSideMap.eq_comap [Nonempty P']
    {θ θ' : ∀ r, Fin (k r + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}
    (hθ : X.IsSideMap h2 θ) (hθ' : Y.IsSideMap h2' θ') : θ' = θ := by
  obtain ⟨s⟩ := ‹Nonempty P'›
  have hlo : ∀ r c, Y.grid.lo r c s = X.grid.lo r c (ψ s) := fun r c ↦ by rw [hI]; rfl
  have key : ∀ r c, θ' r c = 1 ↔ θ r c = 1 := fun r c ↦ by
    induction r using lastTwoCases with
    | top₁ =>
      rw [hθ'.second c s, hθ.second c (ψ s), hμ, hlo,
        (X.straight.fold.critical_comap h2 Y.straight.fold h2' ψ hμ s).1]
    | top₀ => rw [hθ'.first c s, hθ.first c (ψ s), hlo, hq]
    | below r => rw [hθ'.lower _ r.2 c s, hθ.lower _ r.2 c (ψ s), hlo]
  refine funext fun r ↦ OrderHom.ext _ _ (funext fun c ↦ ?_)
  have h := key r c
  generalize θ' r c = e at h ⊢
  generalize θ r c = e' at h ⊢
  change Fin 2 at e e'
  fin_cases e <;> fin_cases e' <;> first | rfl | simp at h

section Sweep

omit hI hμ hp hq X Y ψ h2 h2'

variable {d : Local.Index (j + 2)} {K : SSet.{0}}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → StraightData (Canon.TopologicalSimplex L.unop.len)
    (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card i}
  (hT : IsNatural T)
  (h2 : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    HasTwoCriticalPoints (T x).profile (T x).left (T x).right)
include hT

/-- The deformation along the paths to the cubics. -/
def normalSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := ((T x).normalised (h2 x)).family (a := ⦋b⦌) w
  map_value _ x b _ α w := (((T x).normalised (h2 x)).family_comp_map (a := ⦋b⦌) w α).symm
  value_map _ _ f x _ w :=
    have h := (T x).normalised_comap (Y := T (K.map f x)) _ (hT.grid f x) (hT.profile f x)
      (hT.left f x) (hT.right f x) (h2 x) (h2 _)
    StraightData.family_eq_of_comap ((T x).normalised (h2 x))
      (Y := (T (K.map f x)).normalised (h2 _)) _ (hT.colour f x) h.1 h.2
      (fun s ↦ hT.framing f x s.1) w

/-- The deformation along the ways to the standard cubic. -/
def standardSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := ((T x).standardised (h2 x)).family (a := ⦋b⦌) w
  map_value _ x b _ α w := (((T x).standardised (h2 x)).family_comp_map (a := ⦋b⦌) w α).symm
  value_map _ _ f x _ w :=
    have h := (T x).standardised_comap (Y := T (K.map f x)) _ (hT.grid f x) (hT.profile f x)
      (hT.left f x) (hT.right f x) (h2 x) (h2 _)
    StraightData.family_eq_of_comap ((T x).standardised (h2 x))
      (Y := (T (K.map f x)).standardised (h2 _)) _ (hT.colour f x) h.1 h.2
      (fun s ↦ hT.framing f x s.1) w

variable {h2}
  {θ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}
  (hθ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (T x).IsSideMap (h2 x) (θ x))

/-- The deformation to the boxes. -/
def boxSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := ((T x).boxed (hθ x)).family (a := ⦋b⦌) w
  map_value _ x b _ α w := (((T x).boxed (hθ x)).family_comp_map (a := ⦋b⦌) w α).symm
  value_map _ L' f x _ w := by
    have : Nonempty (Canon.TopologicalSimplex L'.unop.len) := ⟨stdSimplex.vertex 0⟩
    have h := (T x).standardised_comap (Y := T (K.map f x)) _ (hT.grid f x) (hT.profile f x)
      (hT.left f x) (hT.right f x) (h2 x) (h2 _)
    have e := IsSideMap.eq_comap (T x) (Y := T (K.map f x)) _ (hT.grid f x) (hT.profile f x)
      (hT.right f x) (h2 x) (h2 _) (hθ x) (hθ _)
    refine StraightData.family_eq_of_comap ((T x).boxed (hθ x))
      (Y := (T (K.map f x)).boxed (hθ _)) ((Canon.TopologicalSimplex.map f.unop).prodMap
        (ContinuousMap.id I)) (hT.colour f x) ?_
      (fun _ _ ↦ rfl) (fun s ↦ hT.framing f x s.1) w
    refine MovingGrid.ext_ends (funext₂ fun r c ↦ ContinuousMap.ext fun z ↦ ?_)
      (funext₂ fun r c ↦ ContinuousMap.ext fun z ↦ ?_)
    all_goals
      simp only [boxed, MovingGrid.mix, MovingGrid.comap, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, h.1, e]
      simp [boxGrid, MovingGrid.reindex, atTime]
      first
        | exact Or.inl (longCubeGrid_eq _ _ _ _ _).1
        | exact Or.inl (longCubeGrid_eq _ _ _ _ _).2

include hθ in
/-- **Natural straight data with two critical points deform to the boxes**, inside any subcomplex
containing the straight data with two critical points which keep their framings and colours. -/
theorem isHomotopic_boxData (S : ((fieldBord (labelType (j + 2))).obj d).Subcomplex)
    (hS : ∀ {L : SimplexCategoryᵒᵖ} (x : K.obj L)
      (W : StraightData (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card i),
      (∀ s, W.framing s = (T x).framing s.1) → W.colour = (T x).colour →
        HasTwoCriticalPoints W.profile W.left W.right →
          ∀ (b : ℕ) (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
            W.family (a := ⦋b⦌) w ∈ S.obj (op ⦋b⦌))
    (u v : K ⟶ (S : SSet.{0}))
    (hu : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
      (u.app L x).1 = (T x).family (a := ⦋L.unop.len⦌) (ContinuousMap.id _))
    (hv : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
      (v.app L x).1 = ((T x).boxData (hθ x)).family (a := ⦋L.unop.len⦌) (ContinuousMap.id _)) :
    Canon.IsHomotopic u v := by
  let N := (normalSweep hT h2).lift S fun L x b w ↦
    hS x _ (fun _ ↦ rfl) rfl ((T x).hasTwoCriticalPoints_normalised (h2 x)) b w
  let M := (standardSweep hT h2).lift S fun L x b w ↦
    hS x _ (fun _ ↦ rfl) rfl ((T x).hasTwoCriticalPoints_standardised (h2 x)) b w
  let B := (boxSweep hT hθ).lift S fun L x b w ↦
    hS x _ (fun _ ↦ rfl) rfl ((T x).hasTwoCriticalPoints_boxed (hθ x)) b w
  refine ((N.isHomotopic_finish (u := u) fun L x ↦ Subtype.ext ?_).trans
    (M.isHomotopic (v := M.finish) (fun L x ↦ Subtype.ext ?_) fun _ _ ↦ rfl)).trans
      (B.isHomotopic (fun L x ↦ Subtype.ext ?_) fun L x ↦ Subtype.ext ?_)
  · exact ((T x).family_normalised_zero (ContinuousMap.id _)).trans (hu L x).symm
  · exact (T x).family_standardised_zero (ContinuousMap.id _)
  · exact (T x).family_boxed_zero (hθ x) (ContinuousMap.id _)
  · exact ((T x).family_boxed_one (hθ x) (ContinuousMap.id _)).trans (hv L x).symm

end Sweep

end CobordismGeneral.Generation.StraightData
