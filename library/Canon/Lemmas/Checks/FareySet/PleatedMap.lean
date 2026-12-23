/-
Shear-bend coordinates on a Farey set are the shear-bend parameters of a pleated surface.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Lemmas.Checks.FareySet.IsotopyClass
import Canon.Lemmas.Checks.PleatedSurface.IdealFace
import Canon.Lemmas.Checks.PleatedSurface.PleatingLocus
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.FaceCusps
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.FareySet.TaggedExchanges
import Canon.Lemmas.Hyperbolic.ShearBendIndependence
import Canon.Lemmas.Links3.Covering.DeckGroup

/-!
# Pleated surfaces and points at infinity

The shear-bend coordinates `FareySet.IdealTriangulation.IsShearBendCoordinates` of an ideal
triangulation `T` on a Farey set are stated for a homomorphism `r` to `PSL(2, ℂ)` and the points
`z c` at infinity of the cusps.  Let `T` be the lift of the ideal triangulation `mu` of the surface.
Then they are the exponential shear-bend parameters of a pleated surface, a map from the universal
cover to hyperbolic space, with pleating locus `mu` and holonomy `r`, which sends the cusps to the
points `z c`.

## Main definitions

* `Checks.FareySet.HasCuspPoints`: a map to hyperbolic space sends the cusps to points at infinity.

## Main results

* `Checks.FareySet.existsUnique_hasCuspPoints`: a pleated surface sends the cusps to points at
  infinity in exactly one way.
* `Checks.FareySet.isShearBendCoordinates_iff`: the coordinates as parameters.
* `Checks.FareySet.exists_isShearBendCoordinates_iff`: the same for a triangulation of the surface
  that is found for `T`.
-/

open Filter Topology Set Matrix Surface Teichmuller Hyperbolic
open scoped MatrixGroups OnePoint

noncomputable section

namespace Checks.FareySet

open _root_.FareySet _root_.FareySet.IdealTriangulation

universe u

variable {S : Type u} [TopologicalSpace S] {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X] {p : C(X, S)}
  {cusp : C → Filter X} {ι : Type*} {T : IdealTriangulation G p cusp ι} {n : ℕ}
  {mu : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

/-- The map `f` **sends the cusps to the points** `z c` at infinity: on a lifted face with a corner
at the cusp `c` it tends to `z c` at this corner. -/
def HasCuspPoints (mu : Surface.IdealTriangulation S (Fin n) ι) (p : X → S) (cusp : C → Filter X)
    (f : X → UpperHalfSpace) (z : C → OnePoint ℂ) : Prop :=
  ∀ (φ : Fin n) (J : idealTriangle → X), Teichmuller.IsFaceLift mu p φ J → ∀ (k : Fin 3) (c : C),
    Tendsto J (vertexFilter k) (cusp c) → HasIdealVertex (fun y => f (J y)) k (z c)

/-- A pleated surface has three different ideal vertices on every lifted face. -/
theorem exists_hasIdealVertex (hp : IsCoveringMap p) {f : X → UpperHalfSpace}
    (hf : Checks.PleatedSurface.IsPleatedAlong mu p f) {φ : Fin n} {J : idealTriangle → X}
    (hJ : Teichmuller.IsFaceLift mu p φ J) :
    ∃ w : Fin 3 → OnePoint ℂ, Function.Injective w ∧
      ∀ i, HasIdealVertex (fun y => f (J y)) i (w i) :=
  exists_injective_hasIdealVertex_of_isEmbedding ((hf φ J hJ).2.1.comp
    (Checks.PleatedSurface.isClosedEmbedding_of_isFaceLift mu hp
      hJ).isEmbedding.toHomeomorph.isEmbedding) (range_comp' f J ▸ (hf φ J hJ).2.2)

/-- **A pleated surface sends the cusps to points at infinity**, in exactly one way. -/
theorem existsUnique_hasCuspPoints (hπ : IsCornerMap G T.label mu.side π)
    (hL : HasFaceLifts p cusp T.label mu π) {f : X → UpperHalfSpace}
    (hf : Checks.PleatedSurface.IsPleatedAlong mu p f) :
    ∃! z : C → OnePoint ℂ, HasCuspPoints mu p cusp f z := by
  have := T.isFareyAction
  have hvert {φ : Fin n} {J : idealTriangle → X} (hJ : Teichmuller.IsFaceLift mu p φ J) :=
    exists_hasIdealVertex T.isQuotientCoveringMap.isCoveringMap hf hJ
  -- the vertex at the cusp `c` of the lifted face with the next cusp `a`
  let V (c a : C) (w : OnePoint ℂ) : Prop := ∃ (φ : Fin n) (J : idealTriangle → X) (k : Fin 3),
    Teichmuller.IsFaceLift mu p φ J ∧ Tendsto J (vertexFilter k) (cusp c) ∧
      Tendsto J (vertexFilter (k + 1)) (cusp a) ∧ HasIdealVertex (fun y => f (J y)) k w
  have huniq {c a : C} {w w' : OnePoint ℂ} : V c a w → V c a w' → w = w' := by
    rintro ⟨φ, J, k, hJ, h0, h1, hw⟩ ⟨φ', J', k', hJ', h0', h1', hw'⟩
    obtain ⟨rfl, rfl⟩ := eq_of_tendsto_corner hπ hL hJ hJ' h0 h1 h0' h1'
    exact hw.unique hw'
  have hex {c a b : C} (h : IsCorner T.label c a b) : ∃ w, V c a w := by
    obtain ⟨J, hJ, h0, h1, -⟩ := exists_isFaceLift_of_isCorner hL h
    obtain ⟨w, -, hw⟩ := hvert hJ
    exact ⟨_, _, J, _, hJ, h0, h1, hw _⟩
  have hstep {c a b d : C} {w w' : OnePoint ℂ} (h : IsCorner T.label c a b)
      (h' : IsCorner T.label c b d) (hw : V c a w) (hw' : V c b w') : w = w' := by
    obtain ⟨φ, φ', k, k', J, J', hne, -, hs, hJ, hJ', hag, hJv, hJv'⟩ :=
      exists_adjacent_isFaceLift hπ hL (isCorner_next (isCorner_next h)) h'
    obtain ⟨u, -, hu⟩ := hvert hJ
    obtain ⟨u', -, hu'⟩ := hvert hJ'
    have e1 : V c a (u (k + 1)) := ⟨φ, J, k + 1, hJ, hJv 1, add_assoc k 1 1 ▸ hJv 2, hu _⟩
    have e2 : V c b (u' k') := ⟨φ', J', k', hJ', add_zero k' ▸ hJv' 0, hJv' 1, hu' _⟩
    exact (huniq hw e1).trans ((HasIdealVertex.eq_of_adjacent hne hs hag (hu _) (hu' _)).trans
      (huniq e2 hw'))
  have hall {c a b a' b' : C} {w w' : OnePoint ℂ} (h : IsCorner T.label c a b)
      (h' : IsCorner T.label c a' b') (hw : V c a w) (hw' : V c a' w') : w = w' := by
    have hchain := reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses h h'
    suffices H : ∀ x : C × C, Relation.ReflTransGen (CornerAdj T.label c) (a, b) x →
      ∀ u, V c x.1 u → w = u from H _ hchain _ hw'
    intro x hx
    induction hx with
    | refl => exact fun u hu => huniq hw hu
    | tail _ hxy ih =>
      intro u hu
      obtain ⟨u', hu'⟩ := hex hxy.1
      obtain ⟨h1, h2, e | e⟩ := hxy
      · exact (ih _ hu').trans (hstep h1 (e ▸ h2) hu' (e ▸ hu))
      · exact (ih _ hu').trans (hstep h2 (e ▸ h1) hu (e ▸ hu')).symm
  have hc (c : C) : ∃ w a b, IsCorner T.label c a b ∧ V c a w := by
    obtain ⟨a, b, h⟩ := T.exists_isCorner c
    obtain ⟨w, hw⟩ := hex h
    exact ⟨w, a, b, h, hw⟩
  choose z a b hab hz using hc
  refine ⟨z, fun φ J hJ k c hk => ?_, fun z' hz' => funext fun c => ?_⟩
  · obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
    obtain ⟨w, -, hw⟩ := hvert hJ
    obtain rfl := T.eq_of_tendsto_vertexFilter (hv k) hk
    exact hall (hab _) (hc k).1 (hz _) ⟨φ, J, k, hJ, hk, hv _, hw k⟩ ▸ hw k
  · obtain ⟨φ, J, k, hJ, h0, -, hw⟩ := hz c
    exact (hz' φ J hJ k c h0).unique hw

/-! ### The pleated surface with given points at infinity -/

variable {r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z : C → OnePoint ℂ}
  {x : {i : ι // T.IsInnerEdge i} → ℂ}

/-- Shear-bend coordinates are not zero. -/
theorem ne_zero_of_isShearBendCoordinates (h : T.IsShearBendCoordinates r z x)
    (i : {i : ι // T.IsInnerEdge i}) : x i ≠ 0 := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i.1
  induction s using Sym2.ind with
  | _ a c =>
    obtain ⟨d, b, hq⟩ := i.2.exists_isLiftedSquare hs
    rw [h.2.2 i _ _ _ _ hq hs]
    obtain ⟨-, -, e12, e23, e34, e41, -⟩ := hq
    exact crossRatio_ne_zero (fun e => h.2.1 _ _ e41 e.symm) (fun e => h.2.1 _ _ e12 e)
      (fun e => h.2.1 _ _ e34 e) (fun e => h.2.1 _ _ e23 e.symm)

/-- The vertices of a lifted triangle go to three different points. -/
theorem injective_comp_isLiftedFace (h : T.IsShearBendCoordinates r z x) {φ : Fin n} {v : Fin 3 → C}
    (hv : T.IsLiftedFace π φ v) : Function.Injective (z ∘ v) := by
  have h1 k : z (v k) ≠ z (v (k + 1)) := h.2.1 _ _ (hv k).1.2.1
  have h01 := h1 0
  have h12 := h1 1
  have h20 := h1 2
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> first
    | exact hne rfl
    | exact h01 hij
    | exact h01 hij.symm
    | exact h12 hij
    | exact h12 hij.symm
    | exact h20 hij
    | exact h20 hij.symm

/-- **The map with given points at infinity** is, on every lifted face, the parametrised ideal
triangle with the points of the cusps of the face for vertices. -/
theorem exists_map_idealFace (hπ : IsCornerMap G T.label mu.side π)
    (hL : HasFaceLifts p cusp T.label mu π) (h : T.IsShearBendCoordinates r z x) :
    ∃ (κ : Fin n → Fin 3 → ℝ) (hκ : ∀ φ i, 0 < κ φ i) (f : X → UpperHalfSpace),
      ∀ (φ : Fin n) (J : idealTriangle → X), Teichmuller.IsFaceLift mu p φ J →
        ∀ v : Fin 3 → C, (∀ i, Tendsto J (vertexFilter i) (cusp (v i))) →
          ∀ (hw : Function.Injective (z ∘ v)) y, f (J y) = idealFace hw (hκ φ) y := by
  have hp := T.isQuotientCoveringMap.isCoveringMap
  let κ (φ : Fin n) (k : Fin 3) : ℝ := √‖extend x (mu.side φ k)‖
  have hκ φ i : 0 < κ φ i :=
    Real.sqrt_pos.2 (norm_pos_iff.2 (extend_ne_zero (ne_zero_of_isShearBendCoordinates h) _))
  have key {φ φ' : Fin n} {J J' : idealTriangle → X} (hJ : Teichmuller.IsFaceLift mu p φ J)
      (hJ' : Teichmuller.IsFaceLift mu p φ' J') {v v' : Fin 3 → C}
      (hv : ∀ i, Tendsto J (vertexFilter i) (cusp (v i)))
      (hv' : ∀ i, Tendsto J' (vertexFilter i) (cusp (v' i))) (hw : Function.Injective (z ∘ v))
      (hw' : Function.Injective (z ∘ v')) {y y' : idealTriangle} (hyy : J y = J' y') :
      idealFace hw (hκ φ) y = idealFace hw' (hκ φ') y' := by
    have hface : mu.faceMap φ y = mu.faceMap φ' y' := by rw [← hJ.2, ← hJ'.2, hyy]
    rcases mu.faceMap_eq_faceMap_iff.1 hface with ⟨rfl, rfl⟩ | ⟨k, l, hne, hs, hy, hy', e0, e1⟩
    · have e := hp.eq_of_comp_eq hJ.1 hJ'.1 (funext fun y => (hJ.2 y).trans (hJ'.2 y).symm) y hyy
      subst e
      obtain rfl : v = v' := funext fun i => T.eq_of_tendsto_vertexFilter (hv i) (hv' i)
      rfl
    · have hag := IsFaceLift.eq_along_side hp hne hs hJ hJ' hy hy' hyy
      obtain ⟨c0, c1⟩ := cusps_of_adjacent T hne hs hag hv hv'
      obtain ⟨v₀, hc, h₀⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
      obtain rfl : v₀ = v := funext fun i => T.eq_of_tendsto_vertexFilter (h₀ i) (hv i)
      obtain ⟨v₁, hc', h₁⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ'
      obtain rfl : v₁ = v' := funext fun i => T.eq_of_tendsto_vertexFilter (h₁ i) (hv' i)
      have hq := isLiftedSquare_of_adjacent (hc k).1 (hc' l).1 c0 c1
      have hi : T.label s(v₀ k, v₀ (k + 1)) = some (mu.side φ k) := by
        rw [hπ.label_eq _ _ _ (hc k).1, (hc k).2]
      have hin := isInnerEdge_of_isLiftedSquare hq hi
      refine idealFace_eq_idealFace hw (hκ φ) hw' (hκ φ') (congrArg z c0) (congrArg z c1) ?_ hy hy'
        e0 e1
      change √‖extend x (mu.side φ k)‖ * √‖extend x (mu.side φ' l)‖ = _
      rw [← hs, Real.mul_self_sqrt (norm_nonneg _), extend, dif_pos hin,
        h.2.2 ⟨_, hin⟩ _ _ _ _ hq hi]
      rfl
  have hex (e : X) : ∃ (φ : Fin n) (J : idealTriangle → X) (v : Fin 3 → C) (y : idealTriangle),
      Teichmuller.IsFaceLift mu p φ J ∧ (∀ i, Tendsto J (vertexFilter i) (cusp (v i))) ∧
      Function.Injective (z ∘ v) ∧ J y = e := by
    obtain ⟨φ, y, hy⟩ := mu.exists_faceMap_eq (p e)
    obtain ⟨J, hJ, hJy⟩ := exists_isFaceLift mu hp φ y hy.symm
    obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
    exact ⟨φ, J, v, y, hJ, hv, injective_comp_isLiftedFace h hc, hJy⟩
  choose φ J v y hJ hv hw hy using hex
  exact ⟨κ, hκ, fun e => idealFace (hw e) (hκ (φ e)) (y e), fun φ' J' hJ' v' hv' hw' y' =>
    key (hJ _) hJ' (hv _) hv' _ _ (hy _)⟩

/-- A map that is a parametrised ideal triangle on every lifted face is pleated along the edges. -/
theorem isPleatedAlong_of_idealFace (hp : IsCoveringMap p) {κ : Fin n → Fin 3 → ℝ}
    (hκ : ∀ φ i, 0 < κ φ i) {f : X → UpperHalfSpace}
    (hf : ∀ (φ : Fin n) (J : idealTriangle → X), Teichmuller.IsFaceLift mu p φ J →
      ∃ (w : Fin 3 → OnePoint ℂ) (hw : Function.Injective w),
        ∀ y, f (J y) = idealFace hw (hκ φ) y) :
    Checks.PleatedSurface.IsPleatedAlong mu p f := by
  intro φ J hJ
  obtain ⟨w, hw, h⟩ := hf φ J hJ
  have hemb := (Checks.PleatedSurface.isClosedEmbedding_of_isFaceLift mu hp hJ).isEmbedding
  have hr : IsEmbedding ((range J).domRestrict f) := by
    have e : (range J).domRestrict f = idealFace hw (hκ φ) ∘ hemb.toHomeomorph.symm := by
      funext x
      obtain ⟨y, rfl⟩ := hemb.toHomeomorph.surjective x
      rw [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact h y
    rw [e]
    exact (isEmbedding_idealFace hw (hκ φ)).comp hemb.toHomeomorph.symm.isEmbedding
  refine ⟨fun k => ⟨hr.comp (IsEmbedding.inclusion (image_subset_range J _)), ?_⟩, hr, ?_⟩
  · rw [image_image]
    simp only [h]
    exact isGeodesicLine_idealFace hw (hκ φ) k
  · rw [← range_comp' f J]
    simp only [h]
    exact isIdealTriangle_idealFace hw (hκ φ)

/-- A map that is pleated along the edges and equivariant for a homomorphism to `PSL(2, ℂ)` is a
pleated surface, for a homomorphism to `SL(2, ℂ)`. -/
theorem exists_isPleatedSurface (T : IdealTriangulation G p cusp ι) (e₀ : X)
    {f : X → UpperHalfSpace} (hf : Checks.PleatedSurface.IsPleatedAlong mu p f)
    (hr : ∀ g e, f (g • e) = pslIsometry (r g) (f e)) :
    ∃ ρ : FundamentalGroup S (p e₀) →* SL(2, ℂ), IsPleatedSurface mu p e₀ ρ f := by
  have hq := T.isQuotientCoveringMap
  let δ := (Published3.deckMulEquiv hq).symm.toMonoidHom.comp
    (Checks.PleatedSurface.deckAction mu hq.isCoveringMap e₀).toMonoidHom
  have key := (Checks.PleatedSurface.exists_isPleatedSurface_iff mu hq.isCoveringMap
    hq.surjective e₀ (r.comp δ) f).2 ⟨hf, fun γ x A hA => by
      have h1 : (Checks.PleatedSurface.deckAction mu hq.isCoveringMap e₀ γ).1 x = δ γ • x :=
        congrArg (fun D : deckTransformations (p : X → S) => D.1 x)
          ((Published3.deckMulEquiv hq).apply_symm_apply _).symm
      rw [h1, hr]
      change pslIsometry (r.comp δ γ) (f x) = _
      rw [← hA]
      rfl⟩
  exact key.imp fun _ h => h.2

/-! ### The coordinates as parameters -/

/-- **Shear-bend coordinates are shear-bend parameters.**  Let `T` be the lift of the ideal
triangulation `mu` of the surface.  The numbers `x i` are the shear-bend coordinates of the
homomorphism `r` and the points `z c` exactly when they are the exponential shear-bend parameters of
a pleated surface with pleating locus `mu` and holonomy `r` that sends the cusps to these points. -/
theorem isShearBendCoordinates_iff (hπ : IsCornerMap G T.label mu.side π)
    (hL : HasFaceLifts p cusp T.label mu π) (e₀ : X) :
    T.IsShearBendCoordinates r z x ↔
      ∃ (ρ : FundamentalGroup S (p e₀) →* SL(2, ℂ)) (f : X → UpperHalfSpace),
        IsPleatedSurface mu p e₀ ρ f ∧ (∀ g e, f (g • e) = pslIsometry (r g) (f e)) ∧
          HasCuspPoints mu p cusp f z ∧ ∀ i, IsShearBendParameter mu p e₀ ρ f i.1 (x i) := by
  have hq := T.isQuotientCoveringMap
  have hp := hq.isCoveringMap
  constructor
  · intro h
    obtain ⟨κ, hκ, f, hf⟩ := exists_map_idealFace hπ hL h
    have hr g e : f (g • e) = pslIsometry (r g) (f e) := by
      obtain ⟨φ, y, hy⟩ := mu.exists_faceMap_eq (p e)
      obtain ⟨J, hJ, rfl⟩ := exists_isFaceLift mu hp φ y hy.symm
      obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
      have hw := injective_comp_isLiftedFace h hc
      have hz i : z (g • v i) = pslBoundary (r g) (z (v i)) := h.1 g (v i)
      have hw' : Function.Injective (z ∘ fun i => g • v i) := fun i j hij =>
        hw ((pslBoundary (r g)).injective ((hz i).symm.trans (hij.trans (hz j))))
      rw [hf φ J hJ v hv hw, hf φ _ (isFaceLift_smul T hJ g) (fun i => g • v i)
        (fun i => T.tendsto_smul_cusp g (hv i)) hw']
      obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r g)
      rw [← hA] at hz ⊢
      exact idealFace_smul hw (hκ φ) hw' hz y
    have hcusp : HasCuspPoints mu p cusp f z := fun φ J hJ k c hk => by
      obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
      have hw := injective_comp_isLiftedFace h hc
      obtain rfl := T.eq_of_tendsto_vertexFilter hk (hv k)
      exact (hasIdealVertex_idealFace hw (hκ φ) k).congr (hf φ J hJ v hv hw)
    obtain ⟨ρ, hρ⟩ := exists_isPleatedSurface T e₀
      (isPleatedAlong_of_idealFace hp hκ fun φ J hJ => by
        obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
        exact ⟨_, injective_comp_isLiftedFace h hc, hf φ J hJ v hv _⟩) hr
    refine ⟨ρ, f, hρ, hr, hcusp, fun i => ⟨hρ,
      (T.forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map mu π hπ.label_eq hπ.rotate hπ.surj
        hπ.eq_iff i).1 i.2, ?_⟩⟩
    intro φ φ' k k' hne hs hs' J J' hJ hJ' hag
    obtain ⟨v, hc, hv⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ
    obtain ⟨v', hc', hv'⟩ := exists_isLiftedFace_of_isFaceLift hπ hL hJ'
    have hw := injective_comp_isLiftedFace h hc
    have hw' := injective_comp_isLiftedFace h hc'
    obtain ⟨c0, c1⟩ := cusps_of_adjacent T hne (hs.trans hs'.symm) hag hv hv'
    refine ⟨z (v k), z (v (k + 1)), z (v (k + 2)), z (v' (k' + 2)), hcusp φ J hJ _ _ (hv _),
      hcusp φ J hJ _ _ (hv _), hcusp φ J hJ _ _ (hv _), hcusp φ' J' hJ' _ _ (hv' _),
      hw.ne (show k + 2 ≠ k + 1 by fin_cases k <;> decide),
      hw.ne (show k + 2 ≠ k by fin_cases k <;> decide), ?_, ?_,
      h.2.2 i _ _ _ _ (isLiftedSquare_of_adjacent (hc k).1 (hc' k').1 c0 c1) ?_⟩
    · rw [← c0]
      exact hw'.ne (show k' + 2 ≠ k' by fin_cases k' <;> decide)
    · rw [← c1]
      exact hw'.ne (show k' + 2 ≠ k' + 1 by fin_cases k' <;> decide)
    · rw [hπ.label_eq _ _ _ (hc k).1, (hc k).2, hs]
  · rintro ⟨ρ, f, hf, hr, hz, hx⟩
    have := T.isFareyAction
    refine ⟨fun g c => ?_, fun a b hab => ?_, fun i v₁ v₂ v₃ v₄ hsq hi => ?_⟩
    · obtain ⟨a, b, hc⟩ := T.exists_isCorner c
      obtain ⟨J, hJ, h0, -⟩ := exists_isFaceLift_of_isCorner hL hc
      obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r g)
      have h1 := hz _ _ (isFaceLift_smul T hJ g) _ _ (T.tendsto_smul_cusp g h0)
      rw [← hA]
      refine h1.unique (((hz _ _ hJ _ _ h0).smul A).congr fun y => ?_)
      rw [hr, ← hA]
      rfl
    · have key {a b c : C} (hc : IsCorner T.label a b c) : z a ≠ z b := by
        obtain ⟨J, hJ, h0, h1, -⟩ := exists_isFaceLift_of_isCorner hL hc
        obtain ⟨w, hw, hwJ⟩ := exists_hasIdealVertex hp
          ((Checks.PleatedSurface.isPleatedSurface_iff mu hp hq.surjective e₀ ρ f).1 hf).1 hJ
        rw [(hz _ _ hJ _ _ h0).unique (hwJ _), (hz _ _ hJ _ _ h1).unique (hwJ _)]
        exact hw.ne (by generalize (π (a, b, c)).2 = k; fin_cases k <;> decide)
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hab
      obtain ⟨c, hc | hc⟩ := exists_isCorner_of_label hi
      exacts [key hc, (key hc).symm]
    · obtain ⟨hA, hB⟩ := isCorner_of_isLiftedSquare hsq
      obtain ⟨φ, φ', k, k', J, J', hne, hl, hs, hJ, hJ', hag, hv, hv'⟩ :=
        exists_adjacent_isFaceLift hπ hL hA hB
      have hki : mu.side φ k = i.1 := Option.some_injective _ (hl.symm.trans hi)
      obtain ⟨zm, zp, zl, zr, k0, k1, k2, k3, -, -, -, -, e⟩ :=
        (hx i).2.2 _ _ _ _ hne hki (hs.symm.trans hki) J J' hJ hJ' hag
      rw [e, k0.unique (hz _ _ hJ _ v₂ (add_zero k ▸ hv 0)), k1.unique (hz _ _ hJ _ v₄ (hv 1)),
        k2.unique (hz _ _ hJ _ v₁ (hv 2)), k3.unique (hz _ _ hJ' _ v₃ (hv' 2))]

/-- **Every ideal triangulation `T` on a Farey set is the lift of an ideal triangulation `mu` of the
surface whose pleated surfaces have the shear-bend coordinates of `T`** for their exponential
shear-bend parameters. -/
theorem exists_isShearBendCoordinates_iff (T : IdealTriangulation G p cusp ι) (e₀ : X) :
    ∃ (n : ℕ) (mu : Surface.IdealTriangulation S (Fin n) ι), T.IsGeometricLift mu ∧ ∀ r z x,
      T.IsShearBendCoordinates r z x ↔
        ∃ (ρ : FundamentalGroup S (p e₀) →* SL(2, ℂ)) (f : X → UpperHalfSpace),
          IsPleatedSurface mu p e₀ ρ f ∧ (∀ g e, f (g • e) = pslIsometry (r g) (f e)) ∧
            HasCuspPoints mu p cusp f z ∧ ∀ i, IsShearBendParameter mu p e₀ ρ f i.1 (x i) := by
  obtain ⟨n, mu, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  exact ⟨n, mu, ⟨n, mu, π, ⟨h1, h2, h3, h4⟩, hL, fun _ => rfl⟩, fun r z x =>
    isShearBendCoordinates_iff ⟨h1, h2, h3, h4⟩ hL e₀⟩

end Checks.FareySet
