/-
Subdivisions of decorated spheres by triangulations of space.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat
import Canon.Lemmas.DefectTQFT.Gray.Realise.PictureBordism
import Canon.Lemmas.DefectTQFT.Gray.Realise.Spheres
import Canon.Lemmas.DefectTQFT.PL.AffineImage
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine

/-!
# Subdivided spheres

A sphere with a chart, put into space by a piecewise affine homeomorphism, is subdivided by every
triangulation of space on whose open simplices a certain semilinear function is constant: the
simplices on the sphere form a decorated sphere with a linear chart, whose points are those of the
given one.

## Main results

* `DefectTQFT.exists_subdividedSphere`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {N : DefectObj D}

/-- A sphere with a chart, seated in space by `B`, is subdivided by the triangulations adapted to
a semilinear function. -/
theorem exists_subdividedSphere (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g)
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    {B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hB : IsPiecewiseAffine B.symm) :
    ∃ (α : Type u) (c : (Fin 3 → ℝ) → α), IsSemilinear c ∧
      ∀ T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), T.faces.Finite →
        B '' cubeBoundary ⊆ T.space →
        (∀ σ ∈ T.faces, ∀ w w' : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) → (∀ v ∈ σ, 0 < w' v) →
          ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
          c (∑ v ∈ σ, w v • v) = c (∑ v ∈ σ, w' v • v)) →
        ∃ (N' : DefectObj D)
          (φ : N'.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
          (gN : ℕ → Fin 3 → ℝ) (gE : ℕ → ℕ → ℝ) (e : N'.complex.Space ≃ N.complex.Space),
          InjOn gN N'.complex.vertices ∧ (∀ s ∈ N'.complex.faces, s.image gN ∈ T.faces) ∧
          (∀ p, {p} ∈ T.faces → p ∈ B '' cubeBoundary → p ∈ gN '' N'.complex.vertices) ∧
          (∀ x, (e x).1 = evalAt N'.complex gE x) ∧
          (∀ x, (ψ.toHomeomorph (e x)).1 = (φ.toHomeomorph x).1) ∧
          ∀ x, evalAt N'.complex gN x = B (φ.toHomeomorph x).1 := by
  classical
  set V := N.complex.vertexFinset
  have hS : ∀ q, q ∈ B '' cubeBoundary ↔ B.symm q ∈ cubeBoundary := fun q => by
    rw [Homeomorph.image_eq_preimage_symm]; rfl
  -- the coordinates of the point of the sphere below a point
  let coord : cubeBoundary → V → ℝ := fun p v => (ψ.toHomeomorph.symm p).1 v
  obtain ⟨hcont, Aψ, hAψ⟩ := isPiecewiseAffineOn_of_selection isCompact_cubeBoundary
    (f := fun q => if h : q ∈ cubeBoundary then coord ⟨q, h⟩ else 0) (g := coord)
    (continuous_pi fun v => (continuous_apply (v : ℕ)).comp
      (continuous_subtype_val.comp ψ.toHomeomorph.symm.continuous))
    (fun p => dif_pos p.2) fun p => by
      obtain ⟨U, hU, As, hAs⟩ := ψ.isPL_symm p
      refine ⟨U, hU, As.image fun a => (AffineMap.pi fun v : V =>
        (LinearMap.proj (v : ℕ)).toAffineMap.comp a), fun y hy => ?_⟩
      obtain ⟨a, ha, e⟩ := hAs y hy
      exact ⟨_, Finset.mem_image_of_mem _ ha, funext fun v => congrFun e (v : ℕ)⟩
  set F : (Fin 3 → ℝ) → V → ℝ := fun q =>
    if h : q ∈ cubeBoundary then coord ⟨q, h⟩ else 0
  obtain ⟨AB, hAB⟩ := hB.exists_finset
  let A₁ : Finset ((Fin 3 → ℝ) →ᵃ[ℝ] (V → ℝ)) := Finset.image₂ (fun p q => p.comp q) Aψ AB
  let H : Finset ((Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :=
    (AB ×ˢ AB ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p =>
      (LinearMap.proj p.2.2).toAffineMap.comp p.1 - (LinearMap.proj p.2.2).toAffineMap.comp p.2.1) ∪
    (A₁ ×ˢ A₁ ×ˢ (Finset.univ : Finset V)).image (fun p =>
      (LinearMap.proj p.2.2).toAffineMap.comp p.1 - (LinearMap.proj p.2.2).toAffineMap.comp p.2.1)
  refine ⟨Prop × (Mark D.Label × (Fin 3 → ℝ)) × (H → SignType),
    fun q => (q ∈ B '' cubeBoundary, (sphereMark glyph X X' (B.symm q), cubeOutward (B.symm q)),
      fun d => SignType.sign (d.1 q)), ?_, fun T hfin hsub hconst => ?_⟩
  · have h₁ : IsSemilinear fun q : Fin 3 → ℝ => q ∈ B '' cubeBoundary := by
      simpa only [hS] using isSemilinear_mem_cubeBoundary.comp hB
    have h₂ := ((isSemilinear_sphereMark glyph X X').map₂ isSemilinear_cubeOutward Prod.mk).comp hB
    have h₃ : IsSemilinear fun q : Fin 3 → ℝ => fun d : H => SignType.sign (d.1 q) :=
      ⟨H, fun x y h => funext fun d => h d.1 d.2⟩
    exact h₁.map₂ (h₂.map₂ h₃ Prod.mk) Prod.mk
  -- the simplices on the sphere
  obtain ⟨TS, hTS, hTSfin, hTSsp⟩ := exists_subcomplex_space_eq T hfin
    (isCompact_cubeBoundary.image B.continuous).isClosed hsub fun σ hσ w w' hw hw' h1 h1' =>
      Iff.of_eq (congrArg Prod.fst (hconst σ hσ w w' hw hw' h1 h1'))
  have hsign : ∀ σ ∈ TS.faces, ∀ d ∈ H, (∀ v ∈ σ, d v ≤ 0) ∨ ∀ v ∈ σ, 0 ≤ d v :=
    fun σ hσ d hd => d.forall_nonpos_or_forall_nonneg fun w w' hw hw' h1 h1' =>
      congrFun (congrArg (fun z => z.2.2) (hconst σ ((hTS σ).1 hσ).1 w w' hw hw' h1 h1')) ⟨d, hd⟩
  have hcomb : ∀ {W : Type} [Fintype W] (a : (Fin 3 → ℝ) →ᵃ[ℝ] (W → ℝ)) (σ : Finset (Fin 3 → ℝ))
      (w : (Fin 3 → ℝ) → ℝ), ∑ v ∈ σ, w v = 1 → a (∑ v ∈ σ, w v • v) = ∑ v ∈ σ, w v • a v := by
    intro W _ a σ w h1
    have e := Finset.map_affineCombination σ _root_.id w h1 a
    rw [σ.affineCombination_eq_linear_combination _ _ h1,
      σ.affineCombination_eq_linear_combination _ _ h1] at e
    simpa using e
  have hmemS : ∀ σ ∈ TS.faces, ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
      B.symm x ∈ cubeBoundary := fun σ hσ x hx => (hS x).1 (((hTS σ).1 hσ).2 hx)
  have haffB : ∀ σ ∈ TS.faces, ∀ w : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 ≤ w v) → ∑ v ∈ σ, w v = 1 →
      B.symm (∑ v ∈ σ, w v • v) = ∑ v ∈ σ, w v • B.symm v := by
    intro σ hσ w hw h1
    obtain ⟨a, -, ha⟩ := Geometry.SimplicialComplex.eqOn_convexHull_of_sameSign
      (TS.nonempty_of_mem_faces hσ) B.symm.continuous.continuousOn (fun x _ => hAB x)
      (A := AB) fun p hp q hq i => by
        refine (hsign σ hσ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, q, i),
          Finset.mem_product.2 ⟨hp, Finset.mem_product.2 ⟨hq, Finset.mem_univ i⟩⟩, rfl⟩))).imp
          (fun h v hv => ?_) fun h v hv => ?_
        all_goals simpa using h v hv
    rw [ha (Finset.mem_convexHull'.2 ⟨w, hw, h1, rfl⟩), hcomb a σ w h1]
    exact Finset.sum_congr rfl fun v hv => by rw [ha (subset_convexHull ℝ _ hv)]
  have haffF : ∀ σ ∈ TS.faces, ∀ w : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 ≤ w v) → ∑ v ∈ σ, w v = 1 →
      F (B.symm (∑ v ∈ σ, w v • v)) = ∑ v ∈ σ, w v • F (B.symm v) := by
    intro σ hσ w hw h1
    obtain ⟨a, -, ha⟩ := Geometry.SimplicialComplex.eqOn_convexHull_of_sameSign
      (f := fun x => F (B.symm x)) (TS.nonempty_of_mem_faces hσ)
      (hcont.comp B.symm.continuous.continuousOn (hmemS σ hσ))
      (A := A₁) (fun x hx => by
        obtain ⟨p, hp, ep⟩ := hAψ _ (hmemS σ hσ x hx)
        obtain ⟨q, hq, eq⟩ := hAB x
        exact ⟨p.comp q, Finset.mem_image₂_of_mem hp hq, ep.trans (congrArg p eq)⟩)
      fun p hp q hq i => by
        refine (hsign σ hσ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q, i),
          Finset.mem_product.2 ⟨hp, Finset.mem_product.2 ⟨hq, Finset.mem_univ i⟩⟩, rfl⟩))).imp
          (fun h v hv => ?_) fun h v hv => ?_
        all_goals simpa using h v hv
    refine (ha (Finset.mem_convexHull'.2 ⟨w, hw, h1, rfl⟩)).trans ?_
    rw [hcomb a σ w h1]
    exact Finset.sum_congr rfl fun v hv => congrArg _ (ha (subset_convexHull ℝ _ hv)).symm
  -- carried to the boundary of the cube
  set T' := TS.imageOfAffineOnFaces B.symm B.symm.injective.injOn haffB
  obtain ⟨N', φ, gP, hfaces, honto, hφ⟩ := exists_sphere_of_triangulation hglyph X X' T'
    (hTSfin.image _)
    (by
      rw [Geometry.SimplicialComplex.space_imageOfAffineOnFaces, hTSsp, ← image_comp]
      simp)
    (by
      rintro _ ⟨σ, hσ, rfl⟩ w w' hw hw' h1 h1'
      have hinj : InjOn B.symm (σ : Set (Fin 3 → ℝ)) := B.symm.injective.injOn
      rw [Finset.sum_image hinj] at h1 h1'
      have hw0 : ∀ v ∈ σ, 0 < w (B.symm v) := fun v hv => hw _ (Finset.mem_image_of_mem _ hv)
      have hw0' : ∀ v ∈ σ, 0 < w' (B.symm v) := fun v hv => hw' _ (Finset.mem_image_of_mem _ hv)
      have h := congrArg (fun z => z.2.1) (hconst σ ((hTS σ).1 hσ).1 (fun v => w (B.symm v))
        (fun v => w' (B.symm v)) hw0 hw0' h1 h1')
      rw [Finset.sum_image hinj, Finset.sum_image hinj,
        ← haffB σ hσ (fun v => w (B.symm v)) (fun v hv => (hw0 v hv).le) h1,
        ← haffB σ hσ (fun v => w' (B.symm v)) (fun v hv => (hw0' v hv).le) h1']
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
  -- the faces in space
  set gN : ℕ → Fin 3 → ℝ := fun v => B (gP v)
  have hspace : ∀ s ∈ N'.complex.faces, ∃ σ ∈ TS.faces, s.image gN = σ := fun s hs => by
    obtain ⟨σ, hσ, e⟩ := hfaces s hs
    refine ⟨σ, hσ, ?_⟩
    rw [show gN = B ∘ gP from rfl, ← Finset.image_image, ← e, Finset.image_image,
      show ⇑B ∘ ⇑B.symm = _root_.id from funext B.apply_symm_apply, Finset.image_id]
  have hsingle : ∀ v ∈ N'.complex.vertices, ∃ x : N'.complex.Space, x.1 = Pi.single v 1 :=
    fun v hv => ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
      (fun j => by by_cases h : j = v <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
  have hgP : ∀ v ∈ N'.complex.vertices, ∀ x : N'.complex.Space, x.1 = Pi.single v 1 →
      gP v = (φ.toHomeomorph x).1 := fun v _ x hx =>
    ((hφ x).trans (evalAt_single_point gP x hx)).symm
  have hinjP : InjOn gP N'.complex.vertices := fun u hu v hv huv => by
    obtain ⟨x, hx⟩ := hsingle u hu
    obtain ⟨y, hy⟩ := hsingle v hv
    rw [hgP u hu x hx, hgP v hv y hy] at huv
    exact single_injective (hx.symm.trans
      ((congrArg Subtype.val (φ.toHomeomorph.injective (Subtype.ext huv))).trans hy))
  -- a point as a mean of the vertices of a simplex on the sphere
  have hmean : ∀ x : N'.complex.Space, ∃ σ ∈ TS.faces, ∃ w : (Fin 3 → ℝ) → ℝ,
      (∀ v ∈ σ, 0 ≤ w v) ∧ ∑ v ∈ σ, w v = 1 ∧ B.symm (∑ v ∈ σ, w v • v) = (φ.toHomeomorph x).1 ∧
        ∑ v ∈ σ, w v • v = evalAt N'.complex gN x ∧
        ∀ (h : (Fin 3 → ℝ) → V → ℝ), ∑ v ∈ σ, w v • h v =
          ∑ v ∈ N'.complex.support x.1, x.1 v • h (gN v) := by
    intro x
    set s := N'.complex.support x.1 with hs
    have hsf : s ∈ N'.complex.faces := x.2.2.2.1
    obtain ⟨σ, hσ, e⟩ := hspace s hsf
    have hinj : InjOn gN s := fun u hu v hv h => hinjP (mem_vertices_of_mem hsf hu)
      (mem_vertices_of_mem hsf hv) (B.injective h)
    set w : (Fin 3 → ℝ) → ℝ := fun p => x.1 (Function.invFunOn gN (s : Set ℕ) p)
    have hw : ∀ v ∈ s, w (gN v) = x.1 v := fun v hv => by
      simp only [w, hinj.leftInvOn_invFunOn hv]
    subst e
    have hsum : ∑ v ∈ s, x.1 v = 1 := sum_eq_one N'.complex x (Finset.filter_subset _ _) subset_rfl
    have hsub' : s ⊆ N'.complex.vertexFinset := Finset.filter_subset _ _
    have heq : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (h : (Fin 3 → ℝ) → M),
        ∑ v ∈ s.image gN, w v • h v = ∑ v ∈ s, x.1 v • h (gN v) := fun h => by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun v hv => by rw [hw v hv]
    have h0 : ∀ v ∈ s.image gN, 0 ≤ w v := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      rw [hw u hu]; exact x.2.1 u
    have h1 : ∑ v ∈ s.image gN, w v = 1 := by
      rw [Finset.sum_image hinj, Finset.sum_congr rfl hw, hsum]
    refine ⟨_, hσ, w, h0, h1, ?_, ?_, fun h => heq h⟩
    · rw [haffB _ hσ w h0 h1, heq fun v => B.symm v, hφ,
        evalAt_eq_sum N'.complex gP x hsub' subset_rfl]
      simp only [gN, B.symm_apply_apply]
    · rw [heq fun v => v, evalAt_eq_sum N'.complex gN x hsub' subset_rfl]
  let gE : ℕ → ℕ → ℝ := fun v =>
    if h : gP v ∈ cubeBoundary then (ψ.toHomeomorph.symm ⟨gP v, h⟩).1 else 0
  refine ⟨N', φ, gN, gE, φ.toHomeomorph.toEquiv.trans ψ.toHomeomorph.symm.toEquiv,
    fun u hu v hv h => hinjP hu hv (B.injective h), fun s hs => ?_, fun p hp hpB => ?_,
    fun x => ?_, fun x => by simp, fun x => ?_⟩
  · obtain ⟨σ, hσ, e⟩ := hspace s hs
    exact e ▸ ((hTS σ).1 hσ).1
  · have hpS : {p} ∈ TS.faces := (hTS _).2 ⟨hp, by simpa using hpB⟩
    obtain ⟨s, hs, e⟩ := honto _ ⟨_, hpS, rfl⟩
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    refine ⟨v, mem_vertices_of_mem hs hv, ?_⟩
    have := Finset.mem_image_of_mem gP hv
    rw [e] at this
    simp only [Finset.image_singleton, Finset.mem_singleton] at this
    simp [gN, this]
  · obtain ⟨σ, hσ, w, h0, h1, hx, -, hh⟩ := hmean x
    have hF : ∀ p : cubeBoundary, F p.1 = coord p := fun p => dif_pos p.2
    have key := haffF σ hσ w h0 h1
    rw [hx, hF, hh fun v => F (B.symm v)] at key
    funext j
    simp only [evalAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsub' : N'.complex.support x.1 ⊆ N'.complex.vertexFinset := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub' fun v _ hv => by
      rw [← ne_zero_iff_mem_support, not_not] at hv
      rw [hv, zero_mul]]
    have hsupp : ∀ v (hv : v ∈ N'.complex.support x.1), gE v =
        (ψ.toHomeomorph.symm ⟨gP v, by
          obtain ⟨y, hy⟩ := hsingle v (mem_vertices_of_mem x.2.2.2.1 hv)
          rw [hgP v (mem_vertices_of_mem x.2.2.2.1 hv) y hy]
          exact (φ.toHomeomorph y).2⟩).1 := fun v hv => dif_pos _
    by_cases hj : j ∈ V
    · have := congrFun key ⟨j, hj⟩
      simp only [coord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      refine this.trans (Finset.sum_congr rfl fun v hv => ?_)
      rw [hsupp v hv]
      simp only [gN, B.symm_apply_apply, F]
      rw [dif_pos]
    · have hz : ∀ z : N.complex.Space, z.1 j = 0 := fun z => z.2.2.1 j hj
      refine (hz _).trans (Finset.sum_eq_zero fun v hv => ?_).symm
      rw [hsupp v hv, hz, mul_zero]
  · obtain ⟨σ, -, w, -, -, hx, hgN, -⟩ := hmean x
    rw [← hgN, ← hx, B.apply_symm_apply]

end DefectTQFT

end
