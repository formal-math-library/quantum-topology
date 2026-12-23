/-
p₁-structures on gluings of bordisms.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Lemmas.Bordism.P1Cylinder
import Canon.Lemmas.Manifold.P1Structure
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing

/-!
# Gluing p₁-structures

The two normals of the middle surface of a gluing of bordisms have one image, so p₁-structures on
the pieces that restrict to one structure of the middle surface fit together to one of the gluing.

## Main results

* `BordismB.IsGluing.tangentMap_stableEndMap`: a vector of the sum of a line and the tangent bundle
  of the middle surface has the same image through both pieces.
* `BordismB.IsGluing.existsUnique_p1Structure`: the glued p₁-structure.
* `BordismB.IsGluing.continuous_p1Structure`: continuous families on the pieces glue to a continuous
  family.
-/

open Set Function Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.P1Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {k : ℕ}

/-- The value of a p₁-structure at a point is carried along by a map that preserves orientation
there, with its determinant condition. -/
theorem exists_push (α : P1Lift o k) {f : M → M'} {x : M} (hf : o.PreservesAt o' f x) :
    ∃ L : (Fin k → ℝ) × TangentSpace I' (f x) →ₗ[ℝ] (Fin 3 → ℂ),
      (∀ u, L (u.1, mfderiv I I' f x u.2) = α.toFun x u) ∧
      ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I' (f x)),
        ∃ r : ℝ, r ≠ 0 ∧ (0 < r ↔ b.orientation = o'.toFun (f x)) ∧
          (Matrix.of fun i j => L (stabilizedFrame α.add_finrank b j) i).det = (r : ℂ) := by
  obtain ⟨A, hA, ho⟩ := hf
  let L : (Fin k → ℝ) × TangentSpace I' (f x) →ₗ[ℝ] (Fin 3 → ℂ) :=
    α.toFun x ∘ₗ LinearMap.prodMap LinearMap.id A.symm.toLinearMap
  refine ⟨L, fun u => ?_, fun b => ?_⟩
  · show α.toFun x (u.1, A.symm (mfderiv I I' f x u.2)) = α.toFun x u
    rw [← hA, A.symm_apply_apply]
  · obtain ⟨r, hr, hiff, hdet⟩ := α.det_sign x (b.map A.symm)
    refine ⟨r, hr, hiff.trans ?_, ?_⟩
    · have hm : _root_.Orientation.map (Fin (finrank ℝ E)) A (b.map A.symm).orientation =
          b.orientation := by
        rw [← Basis.orientation_map]
        exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)
      have ho' : _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x) = o'.toFun (f x) := by
        rw [← ho]
        exact (_root_.Orientation.reindex_finCongr_rfl _ _).symm
      rw [← hm, ← ho', EquivLike.apply_eq_iff_eq]
    · rw [← hdet]
      congr 1
      ext i j
      refine congrArg (fun u => α.toFun x u i) ?_
      simp only [stabilizedFrame]
      generalize Fin.cast α.add_finrank.symm j = l
      cases l using Fin.addCases <;> simp

end Manifold.P1Lift

namespace BordismB.IsGluing

/-- A space covered by two closed pieces is a quotient of their disjoint union. -/
theorem isQuotientMap_sumElim {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {e₁ : A → C} {e₂ : B → C} (h₁ : IsClosedEmbedding e₁)
    (h₂ : IsClosedEmbedding e₂) (hr : range e₁ ∪ range e₂ = univ) :
    IsQuotientMap (Sum.elim e₁ e₂) :=
  (h₁.isClosedMap.sumElim h₂.isClosedMap).isQuotientMap (h₁.continuous.sumElim h₂.continuous)
    (range_eq_univ.1 (by rw [Sum.elim_range, hr]))

/-- Continuous maps on two closed pieces that agree where the pieces meet are restrictions of a
continuous map. -/
theorem exists_continuous_of_isClosedEmbedding {A B C Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Y] {e₁ : A → C} {e₂ : B → C}
    (h₁ : IsClosedEmbedding e₁) (h₂ : IsClosedEmbedding e₂) (hr : range e₁ ∪ range e₂ = univ)
    {f₁ : A → Y} {f₂ : B → Y} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ a b, e₁ a = e₂ b → f₁ a = f₂ b) :
    ∃ g : C → Y, Continuous g ∧ (∀ a, g (e₁ a) = f₁ a) ∧ ∀ b, g (e₂ b) = f₂ b := by
  let e : C(A ⊕ B, C) := ⟨Sum.elim e₁ e₂, h₁.continuous.sumElim h₂.continuous⟩
  let f : C(A ⊕ B, Y) := ⟨Sum.elim f₁ f₂, hf₁.sumElim hf₂⟩
  have hq : IsQuotientMap e := isQuotientMap_sumElim h₁ h₂ hr
  have hfac : FactorsThrough f e := by
    rintro (a | b) (a' | b') hab
    · exact congrArg f₁ (h₁.injective hab)
    · exact h a b' hab
    · exact (h a' b hab.symm).symm
    · exact congrArg f₂ (h₂.injective hab)
  have hg : ∀ c, hq.lift f hfac (e c) = f c := DFunLike.congr_fun (hq.lift_comp f hfac)
  exact ⟨hq.lift f hfac, (hq.lift f hfac).continuous, fun a => hg (.inl a), fun b => hg (.inr b)⟩

variable {M N P : ClosedOrientedManifold 2}

/-- A map that carries the collar `c` to the collar `c'` near the end carries a vector of the sum of
a line and the tangent bundle of the end to the same vector, read through `c` and through `c'`. -/
theorem tangentMap_stableEndMap_of_eq {Y A B : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 3) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 3) B] {c : EuclideanHalfSpace 1 × Y → A}
    {c' : EuclideanHalfSpace 1 × Y → B} {j : A → B}
    (hj : MDifferentiable (𝓡∂ 3) (𝓡∂ 3) j) (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y, p.1.1 0 < ε → j (c p) = c' p) (s : ℝ)
    (y : Y) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    tangentMap (𝓡∂ 3) (𝓡∂ 3) j ⟨c (halfLineMk 0, y), stableEndMap c s y u⟩ =
      ⟨c' (halfLineMk 0, y), stableEndMap c' s y u⟩ := by
  obtain ⟨ε, hε, he⟩ := he
  let q : EuclideanHalfSpace 1 × Y := (halfLineMk 0, y)
  have hq : q.1.1 0 < ε := by simpa [q, halfLineMk] using hε
  have hn : j ∘ c =ᶠ[𝓝 q] c' := Filter.eventually_of_mem ((isOpen_lt
    ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst))
    continuous_const).mem_nhds hq) he
  refine Bundle.TotalSpace.ext (he q hq) (heq_of_eq ?_)
  exact (DFunLike.congr_fun (mfderiv_comp q (hj _) (hc q)) _).symm.trans
    (DFunLike.congr_fun hn.mfderiv_eq _)

/-- Every vector at an outgoing end is the image of one of the sum of a line and the tangent bundle
of the end. -/
theorem surjective_stableEndMap_outCollar (W : BordismB M N) (y : N.carrier) :
    Surjective (stableEndMap W.outCollar (-1) y) := by
  intro u
  obtain ⟨⟨e, v⟩, rfl⟩ := ((W.isLocalDiffeomorph_outCollar (halfLineMk 0, y)
    ).mfderivToContinuousLinearEquiv (by simp)).surjective u
  refine ⟨(fun _ => -e 0, v), ?_⟩
  have he : EuclideanSpace.single (0 : Fin 1) (-1 * -e 0) = e := by
    ext i
    simp [Subsingleton.elim i 0]
  show mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.outCollar (halfLineMk 0, y)
    (EuclideanSpace.single (0 : Fin 1) (-1 * -e 0), v) = _
  rw [he]
  rfl

variable {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- A vector of the sum of a line and the tangent bundle of the middle surface has the same image in
the gluing through both pieces. -/
theorem tangentMap_stableEndMap (y : N.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁
        ⟨W₁.outCollar (halfLineMk 0, y), stableEndMap W₁.outCollar (-1) y u⟩ =
      tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂
        ⟨W₂.inCollar (halfLineMk 0, y), stableEndMap W₂.inCollar 1 y u⟩ := by
  let β := bicollar W₁ W₂ j₁ j₂
  have e₁ : j₁ ∘ W₁.outCollar = β ∘ fun p => (-halfLineCoord p.1, p.2) := comp_outCollar_eq
  have e₂ : j₂ ∘ W₂.inCollar = β ∘ fun p => (halfLineCoord p.1, p.2) := h.comp_inCollar_eq
  have hβ : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β :=
    h.isLocalDiffeomorph_bicollar.contMDiff.mdifferentiable (by simp)
  let q : EuclideanHalfSpace 1 × N.carrier := (halfLineMk 0, y)
  have hs : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanHalfSpace 1 × N.carrier => halfLineCoord p.1) q
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))) :=
    (P1Cylinder.hasMFDerivAt_halfLineCoord (halfLineMk 0)).comp q (hasMFDerivAt_fst q)
  have h0 : halfLineCoord q.1 = 0 := by simp [q]
  have hsnd := hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) q
  have hn : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanHalfSpace 1 × N.carrier => -halfLineCoord p.1) q
      (-((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))))) :=
    hs.neg
  have d₁ := ((hβ (-halfLineCoord q.1, q.2)).hasMFDerivAt.comp q (hn.prodMk hsnd)).mfderiv
  have d₂ := ((hβ (halfLineCoord q.1, q.2)).hasMFDerivAt.comp q (hs.prodMk hsnd)).mfderiv
  have hj₁ := mfderiv_comp q (h.contMDiff_left.mdifferentiable (by simp) _)
    (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) q)
  have hj₂ := mfderiv_comp q (h.contMDiff_right.mdifferentiable (by simp) _)
    (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) q)
  rw [e₁] at hj₁
  rw [e₂] at hj₂
  refine Bundle.TotalSpace.ext (h.seam y) (heq_of_eq ?_)
  refine (DFunLike.congr_fun (hj₁.symm.trans d₁)
    (EuclideanSpace.single (0 : Fin 1) (-1 * u.1 0), u.2)).trans
    (Eq.trans ?_ (DFunLike.congr_fun (hj₂.symm.trans d₂)
      (EuclideanSpace.single (0 : Fin 1) (1 * u.1 0), u.2)).symm)
  have hb : (-halfLineCoord q.1, q.2) = (halfLineCoord q.1, q.2) := by rw [h0, neg_zero]
  rw [hb]
  let D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) β (halfLineCoord q.1, q.2)
  let v : EuclideanSpace ℝ (Fin 2) := u.2
  show D (-EuclideanSpace.single (0 : Fin 1) (-1 * u.1 0) 0, v) =
    D (EuclideanSpace.single (0 : Fin 1) (1 * u.1 0) 0, v)
  simp

/-- The tangent vectors of a gluing at the points of the first piece come from this piece. -/
theorem range_tangentMap_left :
    range (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁) = Bundle.TotalSpace.proj ⁻¹' range j₁ := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨p.proj, rfl⟩) ?_
  rintro ⟨_, v⟩ ⟨w, rfl⟩
  obtain ⟨A, hA, -⟩ := h.preserves_left w
  exact ⟨⟨w, A.symm v⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ((hA _).symm.trans (by simp)))⟩

/-- The tangent vectors of a gluing at the points of the second piece come from this piece. -/
theorem range_tangentMap_right :
    range (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂) = Bundle.TotalSpace.proj ⁻¹' range j₂ := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨p.proj, rfl⟩) ?_
  rintro ⟨_, v⟩ ⟨w, rfl⟩
  obtain ⟨A, hA, -⟩ := h.preserves_right w
  exact ⟨⟨w, A.symm v⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ((hA _).symm.trans (by simp)))⟩

/-- The tangent bundle of the first piece is a closed part of that of a gluing. -/
theorem isClosedEmbedding_tangentMap_left : IsClosedEmbedding (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁) := by
  have hc := h.continuous_left.isClosedEmbedding h.injective_left
  refine ⟨isEmbedding_tangentMap hc.isEmbedding (h.contMDiff_left.of_le (by simp))
    h.injective_mfderiv_left, ?_⟩
  rw [h.range_tangentMap_left]
  exact hc.isClosed_range.preimage (FiberBundle.continuous_proj _ _)

/-- The tangent bundle of the second piece is a closed part of that of a gluing. -/
theorem isClosedEmbedding_tangentMap_right : IsClosedEmbedding (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂) := by
  have hc := h.continuous_right.isClosedEmbedding h.injective_right
  refine ⟨isEmbedding_tangentMap hc.isEmbedding (h.contMDiff_right.of_le (by simp))
    h.injective_mfderiv_right, ?_⟩
  rw [h.range_tangentMap_right]
  exact hc.isClosed_range.preimage (FiberBundle.continuous_proj _ _)

/-- The tangent bundles of the two pieces cover that of a gluing. -/
theorem range_tangentMap_union :
    range (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁) ∪ range (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂) = univ := by
  rw [h.range_tangentMap_left, h.range_tangentMap_right, ← preimage_union, h.range_union,
    preimage_univ]

/-- Two p₁-structures on the pieces that agree along the middle surface agree on all vectors that
have one image in the gluing. -/
theorem toFun_eq_of_tangentMap_eq {α₁ : P1Lift W₁.orientation 0}
    {α₂ : P1Lift W₂.orientation 0}
    (hα : ∀ (y : N.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
      α₁.toFun (W₁.outCollar (halfLineMk 0, y)) (0, stableEndMap W₁.outCollar (-1) y u) =
        α₂.toFun (W₂.inCollar (halfLineMk 0, y)) (0, stableEndMap W₂.inCollar 1 y u))
    (a : TangentBundle (𝓡∂ 3) W₁.carrier) (b : TangentBundle (𝓡∂ 3) W₂.carrier)
    (hab : tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁ a = tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂ b) :
    α₁.toFun a.proj (0, a.2) = α₂.toFun b.proj (0, b.2) := by
  obtain ⟨w₁, u₁⟩ := a
  obtain ⟨w₂, u₂⟩ := b
  obtain ⟨y, rfl, rfl⟩ := (h.eq_iff w₁ w₂).1 (congrArg Bundle.TotalSpace.proj hab)
  obtain ⟨u, rfl⟩ := surjective_stableEndMap_outCollar W₁ y u₁
  have hu := h.isClosedEmbedding_tangentMap_right.injective
    ((h.tangentMap_stableEndMap y u).symm.trans hab)
  obtain rfl := Bundle.TotalSpace.mk_injective _ hu
  exact hα y u

/-- **Gluing of p₁-structures.**  On a gluing of bordisms there is exactly one p₁-structure that
pulls back to given ones on the two pieces, when these agree along the middle surface. -/
theorem existsUnique_p1Structure (α₁ : P1Lift W₁.orientation 0)
    (α₂ : P1Lift W₂.orientation 0)
    (hα : ∀ (y : N.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
      α₁.toFun (W₁.outCollar (halfLineMk 0, y)) (0, stableEndMap W₁.outCollar (-1) y u) =
        α₂.toFun (W₂.inCollar (halfLineMk 0, y)) (0, stableEndMap W₂.inCollar 1 y u)) :
    ∃! β : P1Lift X.orientation 0,
      (∀ (w : W₁.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
        β.toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = α₁.toFun w u) ∧
      ∀ (w : W₂.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
        β.toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = α₂.toFun w u := by
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_continuous_of_isClosedEmbedding
    h.isClosedEmbedding_tangentMap_left h.isClosedEmbedding_tangentMap_right
    h.range_tangentMap_union
    (α₁.continuous_toFun.comp (continuous_const.prodMk continuous_id))
    (α₂.continuous_toFun.comp (continuous_const.prodMk continuous_id))
    (h.toFun_eq_of_tangentMap_eq hα)
  have hx : ∀ x : X.carrier, ∃ L : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x →ₗ[ℝ] (Fin 3 → ℂ),
      (∀ u, L u = g ⟨x, u.2⟩) ∧ ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) x), ∃ r : ℝ, r ≠ 0 ∧ (0 < r ↔ b.orientation = X.orientation.toFun x) ∧
          (Matrix.of fun i j => L (stabilizedFrame α₁.add_finrank b j) i).det = (r : ℂ) := by
    intro x
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ : x ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ x
    · obtain ⟨L, hL, hd⟩ := α₁.exists_push (h.preserves_left w)
      obtain ⟨A, hA, -⟩ := h.preserves_left w
      refine ⟨L, ?_, hd⟩
      rintro ⟨a, v⟩
      obtain ⟨u, rfl⟩ := A.surjective v
      obtain rfl := Subsingleton.elim a 0
      rw [hA]
      exact (hL (0, u)).trans (hg₁ ⟨w, u⟩).symm
    · obtain ⟨L, hL, hd⟩ := α₂.exists_push (h.preserves_right w)
      obtain ⟨A, hA, -⟩ := h.preserves_right w
      refine ⟨L, ?_, hd⟩
      rintro ⟨a, v⟩
      obtain ⟨u, rfl⟩ := A.surjective v
      obtain rfl := Subsingleton.elim a 0
      rw [hA]
      exact (hL (0, u)).trans (hg₂ ⟨w, u⟩).symm
  choose L hL hLd using hx
  refine ⟨⟨L, (hg.comp continuous_snd).congr fun q => (hL q.2.proj (q.1, q.2.2)).symm,
    α₁.add_finrank, hLd⟩, ⟨fun w u => ?_, fun w u => ?_⟩, ?_⟩
  · refine (hL _ _).trans ((hg₁ ⟨w, u.2⟩).trans ?_)
    rw [← Subsingleton.elim u.1 0]
    rfl
  · refine (hL _ _).trans ((hg₂ ⟨w, u.2⟩).trans ?_)
    rw [← Subsingleton.elim u.1 0]
    rfl
  · rintro β ⟨hβ₁, hβ₂⟩
    refine P1Lift.ext_toFun (funext fun x => LinearMap.ext fun u => ?_)
    refine Eq.trans ?_ (hL x u).symm
    obtain ⟨a, v⟩ := u
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ : x ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ x
    · obtain ⟨A, hA, -⟩ := h.preserves_left w
      obtain ⟨u, rfl⟩ := A.surjective v
      obtain rfl := Subsingleton.elim a 0
      rw [hA]
      exact (hβ₁ w (0, u)).trans (hg₁ ⟨w, u⟩).symm
    · obtain ⟨A, hA, -⟩ := h.preserves_right w
      obtain ⟨u, rfl⟩ := A.surjective v
      obtain rfl := Subsingleton.elim a 0
      rw [hA]
      exact (hβ₂ w (0, u)).trans (hg₂ ⟨w, u⟩).symm

/-- In a gluing a family of p₁-structures is continuous when its pull-backs to the two pieces
are. -/
theorem continuous_p1Structure {T : Type*} [TopologicalSpace T]
    {β : T → P1Lift X.orientation 0} {α₁ : T → P1Lift W₁.orientation 0}
    {α₂ : T → P1Lift W₂.orientation 0}
    (hα₁ : Continuous fun q : T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) W₁.carrier =>
      (α₁ q.1).toFun q.2.2.proj (q.2.1, q.2.2.2))
    (hα₂ : Continuous fun q : T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) W₂.carrier =>
      (α₂ q.1).toFun q.2.2.proj (q.2.1, q.2.2.2))
    (hβ₁ : ∀ (t : T) (w : W₁.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      (β t).toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = (α₁ t).toFun w u)
    (hβ₂ : ∀ (t : T) (w : W₂.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      (β t).toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = (α₂ t).toFun w u) :
    Continuous fun q : T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) X.carrier =>
      (β q.1).toFun q.2.2.proj (q.2.1, q.2.2.2) := by
  let e₁ : T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) W₁.carrier →
      T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) X.carrier :=
    Prod.map id (Prod.map id (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁))
  let e₂ : T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) W₂.carrier →
      T × (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) X.carrier :=
    Prod.map id (Prod.map id (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂))
  have h₁ : IsClosedEmbedding e₁ :=
    IsClosedEmbedding.id.prodMap (IsClosedEmbedding.id.prodMap h.isClosedEmbedding_tangentMap_left)
  have h₂ : IsClosedEmbedding e₂ :=
    IsClosedEmbedding.id.prodMap (IsClosedEmbedding.id.prodMap h.isClosedEmbedding_tangentMap_right)
  have hr : range e₁ ∪ range e₂ = univ := eq_univ_of_forall fun q => by
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ : q.2.2 ∈ range (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁) ∪
        range (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂) := h.range_tangentMap_union ▸ mem_univ _
    · exact Or.inl ⟨(q.1, q.2.1, a), Prod.ext rfl (Prod.ext rfl ha)⟩
    · exact Or.inr ⟨(q.1, q.2.1, a), Prod.ext rfl (Prod.ext rfl ha)⟩
  exact (isQuotientMap_sumElim h₁ h₂ hr).continuous_iff.2 (continuous_sum_dom.2
    ⟨hα₁.congr fun q => (hβ₁ q.1 q.2.2.proj (q.2.1, q.2.2.2)).symm,
      hα₂.congr fun q => (hβ₂ q.1 q.2.2.proj (q.2.1, q.2.2.2)).symm⟩)

/-- A p₁-structure on a gluing that pulls back to `α₁` on the first piece restricts to the incoming
end as `α₁` does. -/
theorem restricts_inCollar {α₁ : P1Lift W₁.orientation 0} {β : P1Lift X.orientation 0}
    (hβ : ∀ (w : W₁.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      β.toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = α₁.toFun w u)
    (y : M.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    β.toFun (X.inCollar (halfLineMk 0, y)) (0, stableEndMap X.inCollar 1 y u) =
      α₁.toFun (W₁.inCollar (halfLineMk 0, y)) (0, stableEndMap W₁.inCollar 1 y u) :=
  (congrArg (fun q : TangentBundle (𝓡∂ 3) X.carrier => β.toFun q.proj (0, q.2))
    (tangentMap_stableEndMap_of_eq (h.contMDiff_left.mdifferentiable (by simp))
      (W₁.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp)) h.exists_inCollar 1 y
      u).symm).trans (hβ _ (0, _))

/-- A p₁-structure on a gluing that pulls back to `α₂` on the second piece restricts to the outgoing
end as `α₂` does. -/
theorem restricts_outCollar {α₂ : P1Lift W₂.orientation 0} {β : P1Lift X.orientation 0}
    (hβ : ∀ (w : W₂.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      β.toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = α₂.toFun w u)
    (y : P.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    β.toFun (X.outCollar (halfLineMk 0, y)) (0, stableEndMap X.outCollar (-1) y u) =
      α₂.toFun (W₂.outCollar (halfLineMk 0, y)) (0, stableEndMap W₂.outCollar (-1) y u) :=
  (congrArg (fun q : TangentBundle (𝓡∂ 3) X.carrier => β.toFun q.proj (0, q.2))
    (tangentMap_stableEndMap_of_eq (h.contMDiff_right.mdifferentiable (by simp))
      (W₂.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp)) h.exists_outCollar (-1)
      y u).symm).trans (hβ _ (0, _))

end BordismB.IsGluing
