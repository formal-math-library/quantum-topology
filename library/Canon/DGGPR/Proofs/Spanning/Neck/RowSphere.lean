/-
A sphere component of a decorated surface as the sphere with a row of points.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.SingularCohomology.One
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedSphere

/-!
# Sphere components as spheres with a row of points

The marked points of the sphere with a row of `n` lie on the great circle `z = 0`, the `j`-th in
the direction `(legPlace n j - 1 / 2, -1, 0)`, framed by `(0, 0, -1)`: so radial ribbons over them
lie in one plane with the blackboard framing.  A decorated surface without
first real cohomology is, up to isomorphism, the disjoint union of a surface with one component
less and the sphere with a row, and the row has a projective colour when the component has one.

## Main definitions

* `DGGPR.Spanning.planePoint`: the central projection of the plane `y = -1` onto the sphere.
* `DGGPR.Spanning.rowSphere`: the sphere with a row of points.

## Main results

* `DGGPR.Spanning.exists_diffeomorph_sphere_vectors_of_subsingleton`: a connected surface without
  first real cohomology is the sphere, non-zero vectors at finitely many points prescribed.
* `DGGPR.Spanning.exists_surfaceIso_sum_rowSphere`: splitting off a sphere with a row.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set Metric

noncomputable section

universe u

namespace DGGPR.Spanning

/-- The squared length of `(a, -1, b)` is positive. -/
theorem planeNormSq_pos (p : ℝ × ℝ) : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity

/-- The central projection of the plane `y = -1` of space onto the sphere. -/
def planePoint (p : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨!₂[p.1 / √(1 + p.1 ^ 2 + p.2 ^ 2), -1 / √(1 + p.1 ^ 2 + p.2 ^ 2),
    p.2 / √(1 + p.1 ^ 2 + p.2 ^ 2)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, div_pow, Real.sq_sqrt (planeNormSq_pos p).le]
    field_simp [(planeNormSq_pos p).ne']
    ring⟩

/-- The central projection in coordinates. -/
theorem coe_planePoint (p : ℝ × ℝ) :
    (planePoint p).1 = !₂[p.1 / √(1 + p.1 ^ 2 + p.2 ^ 2), -1 / √(1 + p.1 ^ 2 + p.2 ^ 2),
      p.2 / √(1 + p.1 ^ 2 + p.2 ^ 2)] :=
  rfl

theorem contMDiff_planePoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ planePoint := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 ?_) fun p => (planePoint p).2
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => √(1 + p.1 ^ 2 + p.2 ^ 2) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 + p.1 ^ 2 + p.2 ^ 2).sqrt
      fun p => (planeNormSq_pos p).ne'
  have h0 : ∀ p : ℝ × ℝ, √(1 + p.1 ^ 2 + p.2 ^ 2) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (planeNormSq_pos p)).ne'
  rw [contDiff_piLp]
  intro i
  simp only [coe_planePoint]
  fin_cases i
  exacts [contDiff_fst.div hn h0, contDiff_const.div hn h0, contDiff_snd.div hn h0]

/-- The projection from the centre recovers the point of the plane. -/
theorem proj_planePoint (p : ℝ × ℝ) :
    ((planePoint p).1 0 / -(planePoint p).1 1, (planePoint p).1 2 / -(planePoint p).1 1) = p := by
  have h := (Real.sqrt_pos.2 (planeNormSq_pos p)).ne'
  rw [coe_planePoint]
  refine Prod.ext ?_ ?_ <;> simp <;> field_simp

theorem injective_planePoint : Function.Injective planePoint := fun p q h => by
  rw [← proj_planePoint p, h, proj_planePoint]

/-- The differential of the central projection is injective. -/
theorem injective_mfderiv_planePoint (p : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePoint p) := by
  have hd : -(planePoint p).1 1 ≠ 0 := by
    have h := (Real.sqrt_pos.2 (planeNormSq_pos p)).ne'
    rw [coe_planePoint]
    simpa using h
  let f : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun z => (z 0 / -z 1, z 2 / -z 1)
  have hc : ∀ i, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) => z i) (planePoint p).1 :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hden : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) => -z 1) (planePoint p).1 :=
    (hc 1).fun_neg
  have hf : DifferentiableAt ℝ f (planePoint p).1 := by
    refine DifferentiableAt.prodMk ?_ ?_
    · simp only [div_eq_mul_inv]; exact (hc 0).fun_mul (DifferentiableAt.fun_inv hden hd)
    · simp only [div_eq_mul_inv]; exact (hc 2).fun_mul (DifferentiableAt.fun_inv hden hd)
  have hs := contMDiff_planePoint.mdifferentiable (by simp) p
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      (planePoint p) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      ((f ∘ Subtype.val) ∘ planePoint) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [show (f ∘ Subtype.val) ∘ planePoint = id from funext proj_planePoint, mfderiv_id]
    rfl
  replace key := (mfderiv_comp p (hf.mdifferentiableAt.comp _ hv) hs).symm.trans key
  intro u v huv
  have hu := DFunLike.congr_fun key u
  have hv' := DFunLike.congr_fun key v
  exact hu.symm.trans ((congrArg _ huv).trans hv')

/-- The framing at the point `x` of the line of the row, normal to the line. -/
def rowVec (x : ℝ) : TangentSpace (𝓡 2) (planePoint (x, 0)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePoint (x, 0) ((0, -1) : ℝ × ℝ)

theorem rowVec_ne_zero (x : ℝ) : rowVec x ≠ 0 := fun h => by
  have := injective_mfderiv_planePoint (x, 0)
    (h.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePoint (x, 0))).symm)
  exact neg_ne_zero.2 (one_ne_zero (α := ℝ)) (congrArg Prod.snd this)

/-- The place in the square of the end `j` of a row of `n`. -/
def legPlace (n : ℕ) (j : Fin n) : ℝ := ((j : ℝ) + 1) / (n + 1)

theorem strictMono_legPlace (n : ℕ) : StrictMono (legPlace n) := fun i j h => by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h' : (i : ℝ) < j := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) hn

theorem legPlace_mem_Ioo (n : ℕ) (j : Fin n) : legPlace n j ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h' : (j : ℝ) < n := by exact_mod_cast j.2
  exact ⟨by unfold legPlace; positivity, (div_lt_one hn).2 (by linarith)⟩

variable {C : Type u}

/-- The point `j` of a row: at the projection of `(legPlace n j - 1 / 2, 0)`, framed normally to the
line of the row, with the colour and the sign of the entry. -/
def rowPoint (row : List (C × Bool)) (j : Fin row.length) :
    MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := planePoint (legPlace row.length j - 1 / 2, 0)
  positive := (row.get j).2
  vec := rowVec (legPlace row.length j - 1 / 2)
  vec_ne_zero := rowVec_ne_zero _
  colour := (row.get j).1

theorem injective_rowPoint_pt (row : List (C × Bool)) :
    Function.Injective fun j => (rowPoint row j).pt := fun _ _ h =>
  (strictMono_legPlace _).injective
    (sub_left_injective (congrArg Prod.fst (injective_planePoint h)))

/-- **The sphere with a row of points.** -/
def rowSphere (row : List (C × Bool)) : DecoratedSurface C where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥
  marks := range (rowPoint row)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [injective_rowPoint_pt row h]

section Sphere

variable (T : ClosedOrientedManifold 2) [ConnectedSpace T.carrier]
  [Subsingleton (singularCohomologyB ℝ T.carrier ℝ 1)]

/-- A connected surface without first real cohomology has genus zero. -/
theorem isSurfaceOfType_zero_of_subsingleton : Canon.IsSurfaceOfType 0 0 T.carrier := by
  have : ConnectedSpace T.toOther.carrier := ‹ConnectedSpace T.carrier›
  have : PathConnectedSpace T.carrier := by
    have : LocallyPathConnectedSpace T.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) T.carrier
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface T.toOther
  have hg : Canon.IsSurfaceOfType g 0 T.carrier :=
    (Canon.StandardSurface.isSurfaceOfType g).of_homeomorph e.toHomeomorph.symm
  obtain rfl | hpos := Nat.eq_zero_or_pos g
  · exact hg
  exfalso
  obtain ⟨x⟩ := (inferInstance : Nonempty T.carrier)
  obtain ⟨A⟩ := hg.firstHomology x
  let i₀ : Fin (2 * g + (0 - 1)) := ⟨0, by omega⟩
  let h : Additive (FundamentalGroup T.carrier x) →+ ℝ :=
    (Int.castAddHom ℝ).comp ((Pi.evalAddMonoidHom (fun _ => ℤ) i₀).comp
      (A.toAddMonoidHom.comp (MonoidHom.toAdditive Abelianization.of)))
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul (A.symm (Pi.single i₀ 1)))
  have h1 : h (Additive.ofMul γ) = 1 := by
    show ((A (Additive.ofMul (Abelianization.of γ)) i₀ : ℤ) : ℝ) = 1
    rw [show Additive.ofMul (Abelianization.of γ) = A.symm (Pi.single i₀ 1) from
      congrArg Additive.ofMul hγ, AddEquiv.apply_symm_apply, Pi.single_eq_same, Int.cast_one]
  have h0 : h = 0 := by
    have e := singularCohomologyOneEquivHom ℝ T.carrier ℝ x
    rw [← e.apply_symm_apply h, Subsingleton.elim (e.symm h) 0, map_zero]
  simp [h0] at h1

/-- A connected surface without first real cohomology is the sphere, with prescribed non-zero
vectors at finitely many points. -/
theorem exists_diffeomorph_sphere_vectors_of_subsingleton {ι : Type*} [Finite ι]
    {p : ι → TangentBundle (𝓡 2) T.carrier}
    {q : ι → TangentBundle (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier}
    (hp : Function.Injective fun i => (p i).proj) (hq : Function.Injective fun i => (q i).proj)
    (hp0 : ∀ i, ((p i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hq0 : ∀ i, ((q i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    ∃ D : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier,
      T.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation D ∧
        ∀ i, q i = ⟨D (p i).proj, mfderiv (𝓡 2) (𝓡 2) D (p i).proj (p i).2⟩ := by
  have hS : SimplyConnectedSpace (ClosedOrientedManifold.sphere 2).toOther.carrier :=
    Canon.simplyConnectedSpace_sphere (by simp)
  obtain ⟨e, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T.toOther
    (isSurfaceOfType_zero_of_subsingleton T)
  obtain ⟨e', -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType
    (ClosedOrientedManifold.sphere 2).toOther Canon.isSurfaceOfType_sphere
  have hT : SimplyConnectedSpace T.toOther.carrier :=
    (e.trans e'.symm).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨D₁, hD₁, h₁⟩ := T.toOther.exists_diffeomorph_sphere_vectors (p := p) (q := q) hp hq
    hp0 hq0
  obtain ⟨D₂, hD₂, h₂⟩ :=
    (ClosedOrientedManifold.sphere 2).toOther.exists_diffeomorph_sphere_vectors
    (p := q) (q := q) hq hq hq0 hq0
  refine ⟨D₁.trans D₂.symm, (Manifold.Orientation.preserves_toOther_iff _ _ _).1
    (hD₂.symm_diffeomorph.comp hD₁ (D₂.symm.mdifferentiable (by simp))
      (D₁.mdifferentiable (by simp))), fun i => ?_⟩
  have hpt : (D₁.trans D₂.symm) (p i).proj = (q i).proj := by
    show D₂.symm (D₁ (p i).proj) = (q i).proj
    have e1 : D₁ (p i).proj = D₂ (q i).proj :=
      ((congrArg Bundle.TotalSpace.proj (h₁ i)).symm.trans
        (congrArg Bundle.TotalSpace.proj (h₂ i)))
    rw [e1, D₂.symm_apply_apply]
  refine Bundle.TotalSpace.ext hpt.symm (heq_of_eq ?_)
  have hvec : (mfderiv (𝓡 2) (𝓡 2) D₁ (p i).proj (p i).2 : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡 2) D₂ (q i).proj (q i).2 :=
    eq_of_heq (Bundle.TotalSpace.ext_iff.1 ((h₁ i).symm.trans (h₂ i))).2
  have e1 : D₁ (p i).proj = D₂ (q i).proj :=
    (congrArg Bundle.TotalSpace.proj (h₁ i)).symm.trans (congrArg Bundle.TotalSpace.proj (h₂ i))
  show ((q i).2 : EuclideanSpace ℝ (Fin 2)) =
    mfderiv (𝓡 2) (𝓡 2) (⇑D₂.symm ∘ ⇑D₁) (p i).proj (p i).2
  rw [mfderiv_comp _ (D₂.symm.mdifferentiable (by simp) _) (D₁.mdifferentiable (by simp) _),
    ContinuousLinearMap.comp_apply, hvec, e1]
  have hid : mfderiv (𝓡 2) (𝓡 2) (⇑D₂.symm ∘ ⇑D₂) (q i).proj =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [show ⇑D₂.symm ∘ ⇑D₂ = id from funext D₂.symm_apply_apply, mfderiv_id]
    rfl
  rw [mfderiv_comp _ (D₂.symm.mdifferentiable (by simp) _) (D₂.mdifferentiable (by simp) _)] at hid
  exact (DFunLike.congr_fun hid (q i).2).symm

end Sphere

/-- The first cohomology of an open and closed part vanishes with that of the surface. -/
theorem subsingleton_restrictOpens {M : ClosedOrientedManifold 2}
    [Subsingleton (singularCohomologyB ℝ M.carrier ℝ 1)]
    (U : TopologicalSpace.Opens M.carrier) (hU : IsClosed (U : Set M.carrier)) :
    Subsingleton (singularCohomologyB ℝ (M.restrictOpens U hU).carrier ℝ 1) := by
  classical
  rcases isEmpty_or_nonempty U with h | ⟨⟨u₀⟩⟩
  · exact singularCohomologyB.subsingleton_of_isEmpty (X := U) ℝ ℝ 1
  let r : C(M.carrier, U) := ⟨fun x => ⟨if x ∈ U then x else u₀.1, by
      split_ifs with hx <;> [exact hx; exact u₀.2]⟩,
    Continuous.subtype_mk (Continuous.if (p := fun a => a ∈ U) (f := fun a => a)
      (g := fun _ => u₀.1) (fun a ha => by
        rw [show {a | a ∈ U} = (U : Set M.carrier) from rfl,
          IsClopen.frontier_eq ⟨hU, U.isOpen⟩] at ha
        exact ha.elim) continuous_id continuous_const) fun x => by
      split_ifs with hx <;> [exact hx; exact u₀.2]⟩
  let i : C(U, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hri : r.comp i = ContinuousMap.id U := ContinuousMap.ext fun x => by
    simp [r, i]
  refine ⟨fun a b => ?_⟩
  have key : ∀ c : singularCohomologyB ℝ U ℝ 1,
      c = singularCohomologyB.map ℝ ℝ 1 i (singularCohomologyB.map ℝ ℝ 1 r c) := fun c => by
    rw [map_map_singularCohomology, hri, singularCohomologyB.map_id, LinearMap.id_apply]
  exact (key a).trans ((congrArg _ (Subsingleton.elim _ _)).trans (key b).symm)

/-- A surface without first real cohomology with given marked points. -/
def pieceSurface (M : ClosedOrientedManifold 2) [Subsingleton (singularCohomologyB ℝ M.carrier ℝ 1)]
    (s : Set (MarkedPoint C M)) (hs : s.Finite) (hs' : InjOn MarkedPoint.pt s) :
    DecoratedSurface C where
  surface := M
  lagrangian := ⊥
  isLagrangian :=
    M.exists_isIntersectionForm_isLagrangian_of_subsingleton
      M.exists_isFundamentalCycle.choose_spec ⊥
  marks := s
  finite_marks := hs
  injOn_pt := hs'

theorem injective_inl {M N : ClosedOrientedManifold 2} :
    Function.Injective (MarkedPoint.inl : MarkedPoint C M → MarkedPoint C (M.sum N)) :=
  fun p q h => MarkedPoint.ext_of (Sum.inl_injective (congrArg MarkedPoint.pt h))
    (show p.inl.positive = q.inl.positive by rw [h]) (by injection h)
    (show p.inl.colour = q.inl.colour by rw [h])

theorem injective_inr {M N : ClosedOrientedManifold 2} :
    Function.Injective (MarkedPoint.inr : MarkedPoint C N → MarkedPoint C (M.sum N)) :=
  fun p q h => MarkedPoint.ext_of (Sum.inr_injective (congrArg MarkedPoint.pt h))
    (show p.inr.positive = q.inr.positive by rw [h]) (by injection h)
    (show p.inr.colour = q.inr.colour by rw [h])

theorem injective_map {M N : ClosedOrientedManifold 2}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) :
    Function.Injective (MarkedPoint.map (C := C) φ) :=
  Function.LeftInverse.injective (g := MarkedPoint.map φ.symm) fun p => by
    rw [← MarkedPoint.map_trans, φ.self_trans_symm, MarkedPoint.map_refl]

theorem finite_preimage_marks {M P N : ClosedOrientedManifold 2}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) {s : Set (MarkedPoint C N)} (hs : s.Finite)
    (g : MarkedPoint C P → MarkedPoint C M) (hg : Function.Injective g) :
    {p | MarkedPoint.map φ (g p) ∈ s}.Finite :=
  hs.preimage ((injective_map φ).comp hg).injOn

theorem injOn_preimage_marks {M P N : ClosedOrientedManifold 2}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) {s : Set (MarkedPoint C N)}
    (hs : InjOn MarkedPoint.pt s) (g : MarkedPoint C P → MarkedPoint C M)
    (hg : Function.Injective g) {h : P.carrier → M.carrier}
    (hpt : ∀ p, (g p).pt = h p.pt) :
    InjOn MarkedPoint.pt {p | MarkedPoint.map φ (g p) ∈ s} := fun a ha b hb hab =>
  hg (injective_map φ (hs ha hb (congrArg φ ((hpt a).trans ((congrArg h hab).trans (hpt b).symm)))))

/-- **Splitting off a sphere with a row.** -/
theorem exists_surfaceIso_sum_rowSphere [CategoryTheory.Category C] {S : DecoratedSurface C}
    (hP : HasProjectivePoints S) (hb : betti S = 0) (hne : Nonempty S.surface.carrier) :
    ∃ (S' : DecoratedSurface C) (row : List (C × Bool)),
      Nonempty (SurfaceIso (S'.sum (rowSphere row)) S) ∧ complexity S' < complexity S ∧
        ∃ a ∈ row, CategoryTheory.Projective a.1 := by
  classical
  obtain ⟨x₀⟩ := hne
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    Module.finrank_zero_iff.1 hb
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  have hK : IsClopen (connectedComponent x₀) := isClopen_connectedComponent
  let V : TopologicalSpace.Opens S.surface.carrier := ⟨connectedComponent x₀, hK.isOpen⟩
  let U : TopologicalSpace.Opens S.surface.carrier := ⟨(connectedComponent x₀)ᶜ, hK.compl.isOpen⟩
  let M := S.surface.restrictOpens U hK.compl.isClosed
  let T := S.surface.restrictOpens V hK.isClosed
  obtain ⟨φ, hφ⟩ := S.surface.exists_diffeomorph_sum_restrictOpens U V hK.compl.isClosed
    hK.isClosed (compl_compl _).symm
  have hTc : ConnectedSpace T.carrier :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : Subsingleton (singularCohomologyB ℝ M.carrier ℝ 1) := subsingleton_restrictOpens U _
  have : Subsingleton (singularCohomologyB ℝ T.carrier ℝ 1) := subsingleton_restrictOpens V _
  -- the two pieces with the points of the surface in them
  let M' := pieceSurface M {p | MarkedPoint.map φ p.inl ∈ S.marks}
    (finite_preimage_marks φ S.finite_marks _ injective_inl)
    (injOn_preimage_marks φ S.injOn_pt _ injective_inl (h := Sum.inl) fun _ => rfl)
  let T' := pieceSurface T {p | MarkedPoint.map φ p.inr ∈ S.marks}
    (finite_preimage_marks φ S.finite_marks _ injective_inr)
    (injOn_preimage_marks φ S.injOn_pt _ injective_inr (h := Sum.inr) fun _ => rfl)
  let iso₁ : SurfaceIso (M'.sum T') S :=
    { toDiffeomorph := φ
      preserves := hφ
      image_marks := by
        refine Subset.antisymm ?_ fun p hp => ?_
        · rintro _ ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
          · exact ha
          · exact ha
        · obtain ⟨q, rfl⟩ : ∃ q, MarkedPoint.map φ q = p :=
            ⟨MarkedPoint.map φ.symm p, by
              rw [← MarkedPoint.map_trans, φ.symm_trans_self, MarkedPoint.map_refl]⟩
          refine ⟨q, ?_, rfl⟩
          obtain ⟨pt, pos, vec, hvec, col⟩ := q
          cases pt with
          | inl a => exact Or.inl ⟨⟨a, pos, vec, hvec, col⟩, hp, rfl⟩
          | inr a => exact Or.inr ⟨⟨a, pos, vec, hvec, col⟩, hp, rfl⟩
      comap_lagrangian := Subsingleton.elim _ _ }
  -- the component is a sphere
  have : Fintype T'.marks := T'.finite_marks.fintype
  let l : List T'.marks := (Finset.univ : Finset T'.marks).toList
  let row : List (C × Bool) := l.map fun m => (m.1.colour, m.1.positive)
  have hlen : row.length = l.length := List.length_map _
  let e : Fin row.length ≃ T'.marks :=
    (finCongr hlen).trans ((Finset.nodup_toList _).getEquivOfForallMemList l fun m => by simp [l])
  have hrow : ∀ j, row.get j = ((e j).1.colour, (e j).1.positive) := fun j => by
    simp [row, e, List.get_eq_getElem]
  let p : Fin row.length → TangentBundle (𝓡 2) T.carrier := fun j => ⟨(e j).1.pt, (e j).1.vec⟩
  let q : Fin row.length → TangentBundle (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier :=
    fun j => ⟨(rowPoint row j).pt, (rowPoint row j).vec⟩
  obtain ⟨D, hD, hDq⟩ := exists_diffeomorph_sphere_vectors_of_subsingleton T (p := p) (q := q)
    (fun a b h => e.injective (Subtype.ext (T'.injOn_pt (e a).2 (e b).2 h)))
    (injective_rowPoint_pt row) (fun j => (e j).1.vec_ne_zero)
    fun j => (rowPoint row j).vec_ne_zero
  have hmap : ∀ j, MarkedPoint.map D (e j).1 = rowPoint row j := fun j =>
    MarkedPoint.ext_of (congrArg Bundle.TotalSpace.proj (hDq j)).symm
      (congrArg Prod.snd (hrow j)).symm (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hDq j)).2).symm
      (congrArg Prod.fst (hrow j)).symm
  have hrs : Subsingleton (singularCohomologyB ℝ (rowSphere row).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have iso₂ : SurfaceIso T' (rowSphere row) :=
    { toDiffeomorph := D
      preserves := hD
      image_marks := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨m, hm, rfl⟩
          exact ⟨e.symm ⟨m, hm⟩, by rw [← hmap, e.apply_symm_apply]; rfl⟩
        · rintro _ ⟨j, rfl⟩
          exact ⟨_, (e j).2, hmap j⟩
      comap_lagrangian := Subsingleton.elim _ _ }
  refine ⟨M', row, ⟨((SurfaceIso.refl M').sumCongr iso₂.symm).trans iso₁⟩, ?_, ?_⟩
  · have hM : betti M' = 0 := by
      have : Subsingleton (singularCohomologyB ℝ M'.surface.carrier ℝ 1) := ‹_›
      exact Module.finrank_zero_of_subsingleton
    have : Finite (ConnectedComponents S.surface.carrier) :=
      S.surface.finite_connectedComponents
    let c : ConnectedComponents (M.carrier ⊕ T.carrier) ≃ ConnectedComponents S.surface.carrier :=
      { toFun := φ.continuous.connectedComponentsMap
        invFun := φ.symm.continuous.connectedComponentsMap
        left_inv := fun z => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
          exact congrArg ConnectedComponents.mk (φ.symm_apply_apply x)
        right_inv := fun z => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
          exact congrArg ConnectedComponents.mk (φ.apply_symm_apply x) }
    have : Finite (ConnectedComponents (M.carrier ⊕ T.carrier)) := Finite.of_equiv _ c.symm
    have : Finite (ConnectedComponents M.carrier ⊕ ConnectedComponents T.carrier) :=
      Finite.of_equiv _ (ConnectedComponents.equivSum M.carrier T.carrier)
    have : Finite (ConnectedComponents M.carrier) := Finite.sum_left (ConnectedComponents T.carrier)
    have : Finite (ConnectedComponents T.carrier) :=
      Finite.sum_right (ConnectedComponents M.carrier)
    have hcard : numComponents S = numComponents M' + 1 := by
      show Nat.card (ConnectedComponents S.surface.carrier) =
        Nat.card (ConnectedComponents M.carrier) + 1
      rw [← Nat.card_congr c, Nat.card_congr (ConnectedComponents.equivSum M.carrier T.carrier),
        Nat.card_sum,
        (Nat.card_eq_one_iff_unique (α := ConnectedComponents T.carrier)).2
          ⟨inferInstance, inferInstance⟩]
    simp only [complexity, hb, hM, hcard]
    omega
  · obtain ⟨t₀⟩ := (inferInstance : Nonempty T.carrier)
    obtain ⟨m, hm, hmc, hproj⟩ := hP (φ (Sum.inr t₀))
    have hsub : connectedComponent (φ (Sum.inr t₀)) ⊆ φ '' range Sum.inr := by
      have hc : IsClopen (φ '' range (Sum.inr : T.carrier → M.carrier ⊕ T.carrier)) :=
        ⟨φ.toHomeomorph.isClosedMap _ isClopen_range_inr.1,
          φ.toHomeomorph.isOpenMap _ isClopen_range_inr.2⟩
      exact hc.connectedComponent_subset ⟨_, mem_range_self _, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hsub hmc
    obtain ⟨z, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hz⟩ := iso₁.image_marks.symm.le hm
    · have e : φ (Sum.inl a.pt) = φ (Sum.inr t) := (congrArg MarkedPoint.pt hz).trans ht.symm
      exact absurd (φ.injective e) Sum.inl_ne_inr
    · refine ⟨(a.colour, a.positive), List.mem_map.2 ⟨⟨a, ha⟩, by simp [l], rfl⟩, ?_⟩
      have hc : a.colour = m.colour := congrArg MarkedPoint.colour hz
      rwa [hc]

end DGGPR.Spanning

end
