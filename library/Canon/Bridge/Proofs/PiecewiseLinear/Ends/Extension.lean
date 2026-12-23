import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Induction
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Initial
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates

/-!
# Extension over the cone points

A piecewise-affine bijection of finite polyhedra less cone points carries the link of each cone
point to a level in the star of the matching one.  When connected levels in these stars have
Euler characteristic at most that of the base, with equality only for cones, both links have one
characteristic, each side towards a cone point is a cone, and coning gives a piecewise-affine
bijection of the polyhedra which takes cone points to cone points.

* `Canon.Ends.IsPuncturedBijection.exists_level`: the level pulled back from a link.
* `Canon.Ends.IsPuncturedBijection.exists_extension`: the extension.
-/

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [LinearOrder F]
  [FiniteDimensional ℝ F] {X : SimplicialComplex ℝ E} {V : Finset E}
  {X' : SimplicialComplex ℝ F} {V' : Finset F} {f : E → F} {f' : F → E} {v : E} {v' : F}

/-- The affine map which carries a level of the coordinate at a vertex to the link. -/
noncomputable def toLink (v : E) (c : ℝ) : E →ᴬ[ℝ] E :=
  ((1 - c)⁻¹ • ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E (v - (1 - c)⁻¹ • v)

omit [LinearOrder E] [FiniteDimensional ℝ E] in
/-- Its values. -/
theorem toLink_apply (v : E) (c : ℝ) (y : E) : toLink v c y = v + (1 - c)⁻¹ • (y - v) := by
  simp only [toLink, ContinuousAffineMap.coe_add, Pi.add_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousAffineMap.coe_const, Function.const_apply,
    smul_sub]
  abel

omit [FiniteDimensional ℝ E] in
/-- A level of the coordinate goes onto the link. -/
theorem bijOn_toLink {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    BijOn (toLink v c) {y | y ∈ X.space ∧ bary X v y = c} (baseSet (starComplex X v) v) := by
  have hne : (1 - c) ≠ 0 := by linarith
  refine ⟨fun y ⟨hy, hyc⟩ ↦ ?_, fun y _ z _ he ↦ ?_, fun b hb ↦ ?_⟩
  · rw [toLink_apply]
    have := exists_base_of_bary (mem_starComplex_of_bary_pos hy (hyc ▸ hc)) (hyc ▸ hc1)
    rwa [hyc] at this
  · rw [toLink_apply, toLink_apply, add_right_inj, smul_right_inj (inv_ne_zero hne)] at he
    exact sub_left_injective he
  · obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := 1 - c) ⟨by linarith, by linarith⟩
    refine ⟨_, ⟨starComplex_space_subset hm, hbm.trans (by ring)⟩, ?_⟩
    rw [toLink_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul,
      add_sub_cancel]

/-- The conclusion needed of the levels in one star. -/
def StarConclusion (K₀ : SimplicialComplex ℝ E) (v : E) : Prop :=
  ∀ (hK₀ : IsConeOnSurface K₀ v) (K : SimplicialComplex ℝ E) (P : E → ℝ)
    (h : IsSignedSubdivision K₀ K v P True),
    TriangleSurface.IsConnected (levelSurface K P h.finite) →
      eulerChar (levelSurface K P h.finite) ≤ eulerChar (baseTriangles K₀ v hK₀.finite) ∧
      (eulerChar (levelSurface K P h.finite) = eulerChar (baseTriangles K₀ v hK₀.finite) →
        IsConeLike K v P)

omit [LinearOrder E] [FiniteDimensional ℝ E] in
/-- A piecewise-affine map is one near each point of a larger set. -/
theorem isPiecewiseAffineOn_of_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} {S W : Set E} {O : Set E} (hO : IsOpen O) (hW : IsOpen W) (hcov : S ⊆ O ∪ W)
    (h₁ : IsPiecewiseAffineOn g (S ∩ O)) (h₂ : IsPiecewiseAffineOn g (S ∩ W)) :
    IsPiecewiseAffineOn g S :=
  isPiecewiseAffineOn_of_locally fun _ hx ↦ (hcov hx).elim
    (fun hxO ↦ ⟨O, hO, hxO, h₁⟩) fun hxW ↦ ⟨W, hW, hxW, h₂⟩

namespace IsPuncturedBijection

variable (h : IsPuncturedBijection X V X' V' f f')
include h

/-- The link of the cone point `v'` pulls back to a level in the star of `v`. -/
theorem exists_level (hv : v ∈ V) (hv' : v' ∈ V') (hσ : TendsToEnd X V X' f v v')
    (hτ : TendsToEnd X' V' X f' v' v) :
    ∃ (K : SimplicialComplex ℝ E) (P : E → ℝ) (c : ℝ), 1 / 2 < c ∧ c < 1 ∧
      ∃ hP : IsSignedSubdivision (starComplex X v) K v P True,
        levelSet K P = {x | x ∈ X.space \ (V : Set E) ∧ bary X' v' (f x) = c} ∧
        nonposSet K P = insert v {x | x ∈ X.space \ (V : Set E) ∧ c ≤ bary X' v' (f x)} ∧
        TriangleSurface.IsConnected (levelSurface K P hP.finite) ∧
        eulerChar (levelSurface K P hP.finite) =
          eulerChar (baseTriangles (starComplex X' v') v' (h.target.isCone v' hv').finite) := by
  classical
  obtain ⟨c₀, hc₀, hτ₀⟩ := hτ (1 / 2) (by norm_num)
  set c₁ := max c₀ (1 / 2) with hc₁
  have hc₁0 : 0 < c₁ := lt_max_of_lt_right (by norm_num)
  have hc₁1 : c₁ < 1 := max_lt hc₀ (by norm_num)
  have hin : ∀ x ∈ X.space \ (V : Set E), c₁ ≤ bary X' v' (f x) → 1 / 2 < bary X v x :=
    fun x hx hle ↦ by
      have := hτ₀ (f x) (h.bijOn.mapsTo hx) ((le_max_left _ _).trans hle)
      rwa [h.invOn.1 hx] at this
  set ε := 1 - c₁ with hε
  set t₀ := 1 - ε / 2 with ht₀
  set δ := ε / 4 with hδ
  obtain ⟨c₂, hc₂, hnear⟩ := hσ (t₀ + δ) (by linarith)
  let G : E → ℝ := fun x ↦ if x ∈ V then -δ else max (t₀ - bary X' v' (f x)) (-δ)
  have hK₀ := h.source.isCone v hv
  set S := (starComplex X v).space
  have hSX : S ⊆ X.space := starComplex_space_subset
  have hSV : ∀ x ∈ S, x ∈ V → x = v := fun x hx hxV ↦ by
    by_contra hne
    have hb : bary X v x = 0 := le_antisymm (by
      have := bary_add_le_one (hSX hx) hne (v := x) (w := v)
      rw [bary_self (h.source.vertex_mem x hxV)] at this
      linarith) ((bary_spec (h.source.vertex_mem x hxV) (x := x) (by simp)).1 v)
    exact h.source.notMem_of_baseSet hv (starComplex_baseSet.superset ⟨hx, hb⟩) hxV
  have hbaryc : ContinuousOn (bary X v) S := (continuousOn_bary h.source.finite v).mono hSX
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hbaryc (Ioi c₂) isOpen_Ioi
  have hG : IsPiecewiseAffineOn G S := by
    refine isPiecewiseAffineOn_of_two hO (isOpen_compl_singleton (x := v)) (fun x hx ↦ ?_) ?_ ?_
    · by_cases hxv : x = v
      · exact .inl (hOeq.subset ⟨by
          show c₂ < bary X v x
          rw [hxv, bary_self (h.source.vertex_mem v hv)]; exact hc₂, hx⟩).1
      · exact .inr hxv
    · refine (isPiecewiseAffineOn_const (-δ) _).congr fun x ⟨hx, hxO⟩ ↦ ?_
      by_cases hxV : x ∈ V
      · simp [G, hxV]
      · have hlt : c₂ < bary X v x := (hOeq.superset ⟨hxO, hx⟩).1
        have := hnear x ⟨hSX hx, hxV⟩ hlt.le
        simp only [G, if_neg hxV]
        exact max_eq_right (by linarith)
    · have hsub : S ∩ {v}ᶜ ⊆ X.space \ (V : Set E) :=
        fun x hx ↦ ⟨hSX hx.1, fun hxV ↦ hx.2 (hSV x hx.1 hxV)⟩
      have hb : IsPiecewiseAffineOn (fun y ↦ bary X' v' y) X'.space :=
        (isPiecewiseAffineOn_vertexMap h.target.finite _).congr
          fun y hy ↦ bary_eq_vertexMap v' hy
      have hcomp := (hb.comp (h.piecewiseAffine.mono hsub)
        (fun x hx ↦ (h.bijOn.mapsTo (hsub hx)).1))
      have haff := (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ ℝ t₀ - ContinuousAffineMap.id ℝ ℝ) univ).comp hcomp
        (mapsTo_univ _ _)
      refine ((haff.max (isPiecewiseAffineOn_const (-δ) _))).congr fun x hx ↦ ?_
      simp [G, if_neg (show x ∉ V from (hsub hx).2)]
  have hGv : G v < 0 := by
    simp only [G, if_pos hv]
    linarith
  have hGbase : ∀ y ∈ baseSet (starComplex X v) v, 0 < G y := fun y hy ↦ by
    obtain ⟨hyS, hy0⟩ := starComplex_baseSet.subset hy
    have hyV : y ∉ V := h.source.notMem_of_baseSet hv hy
    have hlt : bary X' v' (f y) < c₁ := by
      by_contra hn
      have := hin y ⟨hSX hyS, hyV⟩ (not_lt.1 hn)
      linarith
    simp only [G, if_neg hyV]
    exact lt_max_of_lt_left (by linarith)
  obtain ⟨K, P, t, ht, hP, hPG⟩ :=
    exists_signedSubdivision hK₀ hG hGv hGbase (show 0 < δ by linarith)
  rw [abs_lt] at ht
  have hKS : K.space = S := hP.subdivision.space_eq
  have hstar : ∀ x ∈ X.space \ (V : Set E), t₀ - t ≤ bary X' v' (f x) → x ∈ S := fun x hx hle ↦
    mem_starComplex_of_bary_pos hx.1 (by linarith [hin x hx (by linarith)])
  have hval : ∀ x ∈ S, x ∈ V ∨ vertexMap K P x = max (t₀ - bary X' v' (f x)) (-δ) - t :=
    fun x hx ↦ by
      rw [hPG x (hKS.symm ▸ hx)]
      by_cases hxV : x ∈ V
      · exact .inl hxV
      · exact .inr (by simp [G, hxV])
  have hlevel : levelSet K P =
      {x | x ∈ X.space \ (V : Set E) ∧ bary X' v' (f x) = t₀ - t} := by
    refine Subset.antisymm (fun x ⟨hxK, hx0⟩ ↦ ?_) fun x ⟨hx, hxc⟩ ↦ ?_
    · have hxS : x ∈ S := hKS ▸ hxK
      rcases hval x hxS with hxV | he
      · rw [hPG x hxK] at hx0
        simp only [G, if_pos hxV] at hx0
        linarith
      · refine ⟨⟨hSX hxS, fun hxV ↦ ?_⟩, ?_⟩
        · rw [hPG x hxK] at hx0
          simp only [G, if_pos (show x ∈ V from hxV)] at hx0
          linarith
        · rw [he] at hx0
          rcases max_choice (t₀ - bary X' v' (f x)) (-δ) with hm | hm <;> rw [hm] at hx0 <;> linarith
    · have hxS := hstar x hx hxc.ge
      refine ⟨hKS.symm ▸ hxS, ?_⟩
      rw [(hval x hxS).resolve_left hx.2, hxc, max_eq_left (by linarith)]
      ring
  have hnonpos : nonposSet K P =
      insert v {x | x ∈ X.space \ (V : Set E) ∧ t₀ - t ≤ bary X' v' (f x)} := by
    refine Subset.antisymm (fun x ⟨hxK, hx0⟩ ↦ ?_) ?_
    · have hxS : x ∈ S := hKS ▸ hxK
      rcases hval x hxS with hxV | he
      · exact .inl (hSV x hxS hxV)
      · by_cases hxV : x ∈ V
        · exact .inl (hSV x hxS hxV)
        · refine .inr ⟨⟨hSX hxS, hxV⟩, ?_⟩
          rw [he] at hx0
          linarith [le_max_left (t₀ - bary X' v' (f x)) (-δ)]
    · rintro x (rfl | ⟨hx, hxc⟩)
      · have hvK : ({x} : Finset E) ∈ K.faces :=
          singleton_mem_of_isSubdivision hP.subdivision hK₀.vertex_mem
        exact ⟨K.convexHull_subset_space hvK (by simp),
          (vertexMap_vertex hvK (Finset.mem_singleton_self _) P).trans_le hP.vertex_neg.le⟩
      · have hxS := hstar x hx hxc
        refine ⟨hKS.symm ▸ hxS, ?_⟩
        rw [(hval x hxS).resolve_left hx.2]
        linarith [max_le (show t₀ - bary X' v' (f x) ≤ t by linarith)
          (show -δ ≤ t by linarith)]
  set c := t₀ - t with hc
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hlev' : f '' levelSet K P = {y | y ∈ X'.space ∧ bary X' v' y = c} := by
    rw [hlevel]
    refine Subset.antisymm ?_ fun y ⟨hy, hyc⟩ ↦ ?_
    · rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
      exact ⟨(h.bijOn.mapsTo hx).1, hxc⟩
    · have hyV : y ∈ X'.space \ (V' : Set F) := ⟨hy, fun hyV ↦ by
        rcases eq_or_ne y v' with rfl | hne
        · rw [bary_self (h.target.vertex_mem y hyV)] at hyc
          linarith
        · have := bary_add_le_one hy hne (v := y) (w := v')
          rw [bary_self (h.target.vertex_mem y hyV)] at this
          linarith⟩
      refine ⟨f' y, ⟨h.symm.bijOn.mapsTo hyV, ?_⟩, h.invOn.2 hyV⟩
      rw [h.invOn.2 hyV, hyc]
  have hsub : levelSet K P ⊆ X.space \ (V : Set E) := fun x hx ↦ (hlevel.subset hx).1
  have hbij : BijOn (toLink v' c ∘ f) (levelSet K P) (baseSet (starComplex X' v') v') := by
    refine (bijOn_toLink hc0 hc1).comp ?_
    rw [← hlev']
    exact (h.bijOn.injOn.mono hsub).bijOn_image
  have hpa : IsPiecewiseAffineOn (toLink v' c ∘ f) (levelSet K P) :=
    (isPiecewiseAffineOn_continuousAffineMap _ univ).comp (h.piecewiseAffine.mono hsub)
      (mapsTo_univ _ _)
  refine ⟨K, P, c, by linarith [le_max_right c₀ (1 / 2 : ℝ)], hc1, hP, hlevel, hnonpos, ?_, ?_⟩
  · rw [isConnected_levelSurface_iff hK₀ hP]
    have hback : levelSet K P = f' '' {y | y ∈ X'.space ∧ bary X' v' y = c} := by
      rw [← hlev', (h.invOn.1.mono hsub).image_image]
    have hinj := (bijOn_toLink (X := X') (v := v') hc0 hc1)
    have hcs : {y | y ∈ X'.space ∧ bary X' v' y = c} =
        (fun b ↦ v' + (1 - c) • (b - v')) '' baseSet (starComplex X' v') v' := by
      rw [← hinj.image_eq, image_image]
      refine Eq.trans (image_id _).symm (image_congr fun y _ ↦ ?_)
      rw [toLink_apply, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (by linarith), one_smul,
        add_sub_cancel]
      rfl
    rw [hback]
    refine IsConnected.image ?_ _ (h.piecewiseAffine'.1.mono fun y hy ↦ ?_)
    · rw [hcs]
      exact (isConnected_baseSet (h.target.isCone v' hv')).image _
        (by fun_prop : Continuous fun b : F ↦ v' + (1 - c) • (b - v')).continuousOn
    · obtain ⟨x, hx, rfl⟩ := hlev'.superset hy
      exact h.bijOn.mapsTo (hsub hx)
  · refine HasPLEulerChar.unique ?_ (hasPLEulerChar_baseSet (h.target.isCone v' hv'))
    rw [← hbij.image_eq]
    exact (hasPLEulerChar_levelSet hK₀ hP).image hpa hbij.injOn

/-- The extension over the cone points. -/
theorem exists_extension (hstar : ∀ v ∈ V, StarConclusion (starComplex X v) v)
    (hstar' : ∀ v' ∈ V', StarConclusion (starComplex X' v') v') :
    ∃ g : E → F, IsPiecewiseAffineBijOn g X.space X'.space ∧ g '' (V : Set E) = V' := by
  classical
  choose σ hσV hσ using fun v (hv : v ∈ V) ↦ h.exists_end hv
  choose τ hτV hτ using fun v' (hv' : v' ∈ V') ↦ h.symm.exists_end hv'
  have hτσ : ∀ v hv, τ (σ v hv) (hσV v hv) = v := fun v hv ↦
    h.eq_of_tendsToEnd hv (hσ v hv) (hτ _ _)
  have hστ : ∀ v' hv', σ (τ v' hv') (hτV v' hv') = v' := fun v' hv' ↦
    h.symm.eq_of_tendsToEnd hv' (hτ v' hv') (hσ _ _)
  have hback : ∀ v hv, TendsToEnd X' V' X f' (σ v hv) v := fun v hv ↦ by
    have := hτ (σ v hv) (hσV v hv)
    rwa [hτσ v hv] at this
  -- one characteristic
  have hone : ∀ v hv, ∃ (K : SimplicialComplex ℝ E) (P : E → ℝ) (c : ℝ), 1 / 2 < c ∧ c < 1 ∧
      ∃ _ : IsSignedSubdivision (starComplex X v) K v P True,
        levelSet K P = {x | x ∈ X.space \ (V : Set E) ∧ bary X' (σ v hv) (f x) = c} ∧
        nonposSet K P =
          insert v {x | x ∈ X.space \ (V : Set E) ∧ c ≤ bary X' (σ v hv) (f x)} ∧
        IsConeLike K v P := by
    intro v hv
    obtain ⟨K, P, c, hc0, hc1, hP, hl, hn, hconn, hχ⟩ :=
      h.exists_level hv (hσV v hv) (hσ v hv) (hback v hv)
    obtain ⟨K', P', c', -, -, hP', -, -, hconn', hχ'⟩ :=
      h.symm.exists_level (hσV v hv) hv (hback v hv) (hσ v hv)
    obtain ⟨hle, hcone⟩ := hstar v hv (h.source.isCone v hv) K P hP hconn
    have hle' := (hstar' _ (hσV v hv) (h.target.isCone _ (hσV v hv)) K' P' hP' hconn').1
    exact ⟨K, P, c, hc0, hc1, hP, hl, hn, hcone (by linarith)⟩
  choose K P c hch hc1 hP hlevel hnonpos hcone using hone
  have hc0 : ∀ v hv, 0 < c v hv := fun v hv ↦ by linarith [hch v hv]
  -- the maps on the sides
  have hside : ∀ v hv, ∃ q : E → F, IsPiecewiseAffineBijOn q (nonposSet (K v hv) (P v hv))
      {y | y ∈ X'.space ∧ c v hv ≤ bary X' (σ v hv) y} ∧
      EqOn q f (levelSet (K v hv) (P v hv)) ∧ q v = σ v hv := by
    intro v hv
    set v' := σ v hv
    set c := c v hv
    obtain ⟨q, hq, hql, hqv⟩ := hcone v hv
    have hsub : levelSet (K v hv) (P v hv) ⊆ X.space \ (V : Set E) :=
      fun x hx ↦ ((hlevel v hv).subset hx).1
    have hφ : IsPiecewiseAffineBijOn f (levelSet (K v hv) (P v hv))
        {y | y ∈ X'.space ∧ bary X' v' y = c} := by
      refine ⟨h.piecewiseAffine.mono hsub, fun x hx ↦ ⟨(h.bijOn.mapsTo (hsub hx)).1,
        ((hlevel v hv).subset hx).2⟩, h.bijOn.injOn.mono hsub, fun y ⟨hy, hyc⟩ ↦ ?_⟩
      have hyV : y ∈ X'.space \ (V' : Set F) := ⟨hy, fun hyV ↦ by
        rcases eq_or_ne y v' with rfl | hne
        · rw [bary_self (h.target.vertex_mem _ hyV)] at hyc
          linarith [hc1 v hv]
        · have := bary_add_le_one hy hne (v := y) (w := v')
          rw [bary_self (h.target.vertex_mem y hyV)] at this
          linarith [hc0 v hv]⟩
      refine ⟨f' y, (hlevel v hv).superset ⟨h.symm.bijOn.mapsTo hyV, ?_⟩, h.invOn.2 hyV⟩
      rw [h.invOn.2 hyV, hyc]
    obtain ⟨Φ, hΦ, hΦl, hΦa⟩ := exists_coneMap (isCompact_levelSet (hP v hv).finite) hφ
    let A : F × ℝ →ᴬ[ℝ] F := ((ContinuousLinearMap.fst ℝ F ℝ) +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight v').toContinuousAffineMap
    have hA : ∀ z : F, ∀ r : ℝ, A (z, r) = z + r • v' := fun z r ↦ by simp [A]
    set L := {y | y ∈ X'.space ∧ bary X' v' y = c} with hL
    have hpt : ∀ (z : F) (r : ℝ),
        (((0 : F), (1 : ℝ)) : F × ℝ) + r • ((z, 0) - ((0 : F), (1 : ℝ))) = (r • z, 1 - r) :=
      fun z r ↦ by ext <;> simp [sub_eq_add_neg]
    have hAv : ∀ (z : F) (r : ℝ), A (r • z, 1 - r) = v' + r • (z - v') := fun z r ↦ by
      rw [hA, sub_smul, one_smul, smul_sub]
      abel
    have hinto : BijOn A (coneOver (((0 : F), (1 : ℝ))) ((fun y ↦ (y, (0 : ℝ))) '' L))
        (coneOver v' L) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨⟨_, r⟩, ⟨⟨z, hz, rfl⟩, hr⟩, rfl⟩
        simp only [hpt, hAv]
        exact add_smul_mem_coneOver hz hr
      · rintro _ ⟨⟨_, r⟩, ⟨⟨y, hy, rfl⟩, hr⟩, rfl⟩ _ ⟨⟨_, r'⟩, ⟨⟨z, hz, rfl⟩, hr'⟩, rfl⟩ he
        simp only [hpt, hAv, add_right_inj] at he ⊢
        have hyz : ∀ {p : F}, p ∈ L → ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
            bary X' v' (v' + s • (p - v')) = 1 - s * (1 - c) := fun {p} hp {s} hs ↦ by
          have hb := (bijOn_toLink (X := X') (v := v') (hc0 v hv) (hc1 v hv)).mapsTo hp
          obtain ⟨-, hm⟩ := add_smul_mem_starComplex hb (t := s * (1 - c))
            ⟨mul_nonneg hs.1 (by linarith [hc1 v hv]),
              by nlinarith [hs.1, hs.2, hc0 v hv]⟩
          rw [toLink_apply, add_sub_cancel_left, smul_smul, mul_assoc,
            mul_inv_cancel₀ (by linarith [hc1 v hv]), mul_one] at hm
          exact hm
        have hrr : r = r' := by
          have := hyz hy hr
          rw [he, hyz hz hr'] at this
          have h1c : (1 : ℝ) - c ≠ 0 := by linarith [hc1 v hv]
          exact (mul_right_cancel₀ h1c (by linarith)).symm
        subst hrr
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · rw [smul_right_inj hr0] at he
          rw [sub_left_injective he]
      · rintro _ ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩
        exact ⟨_, ⟨((z, 0), r), ⟨mem_image_of_mem _ hz, hr⟩, rfl⟩, (congrArg A (hpt z r)).trans (hAv z r)⟩
    refine ⟨A ∘ Φ ∘ q, ?_, fun x hx ↦ ?_, ?_⟩
    · rw [setOf_le_bary (hc0 v hv) (hc1 v hv)
        (isConnected_baseSet (h.target.isCone v' (hσV v hv))).nonempty]
      exact (IsPiecewiseAffineBijOn.of_affine A hinto).comp (hΦ.comp hq)
    · simp only [Function.comp_apply, hql x hx, hΦl x hx, hA, zero_smul, add_zero]
    · have hne : (levelSet (K v hv) (P v hv)).Nonempty := by
        obtain ⟨b, hb⟩ := (isConnected_baseSet (h.target.isCone v' (hσV v hv))).nonempty
        obtain ⟨y, hy, -⟩ := (bijOn_toLink (hc0 v hv) (hc1 v hv)).surjOn hb
        obtain ⟨x, hx, -⟩ := hφ.bijOn.surjOn hy
        exact ⟨x, hx⟩
      simp only [Function.comp_apply, hqv, hΦa hne, hA, zero_add, one_smul]
  choose q hq hqf hqv using hside
  -- the glued map
  let N : {v // v ∈ V} → Set E := fun v ↦ nonposSet (K v.1 v.2) (P v.1 v.2)
  let g : E → F := fun x ↦
    if hx : ∃ v : {v // v ∈ V}, x ∈ N v then q hx.choose.1 hx.choose.2 x else f x
  have hNsub : ∀ v : {v // v ∈ V}, ∀ x ∈ N v, x ≠ v.1 →
      x ∈ X.space \ (V : Set E) ∧ c v.1 v.2 ≤ bary X' (σ v.1 v.2) (f x) := fun v x hx hne ↦
    ((hnonpos v.1 v.2).subset hx).resolve_left hne
  have hmemN : ∀ v : {v // v ∈ V}, ∀ x ∈ X.space \ (V : Set E),
      c v.1 v.2 ≤ bary X' (σ v.1 v.2) (f x) → x ∈ N v := fun v x hx hle ↦
    (hnonpos v.1 v.2).superset (.inr ⟨hx, hle⟩)
  have hvN : ∀ v : {v // v ∈ V}, v.1 ∈ N v := fun v ↦ (hnonpos v.1 v.2).superset (.inl rfl)
  -- the sides of two cone points are apart
  have hsep : ∀ v w : {v // v ∈ V}, ∀ y ∈ X'.space, c v.1 v.2 ≤ bary X' (σ v.1 v.2) y →
      c w.1 w.2 ≤ bary X' (σ w.1 w.2) y → v = w := fun v w y hy hv hw ↦ by
    by_contra hne
    have hσne : σ v.1 v.2 ≠ σ w.1 w.2 := fun he ↦ hne (Subtype.ext (by
      have h1 := hτσ v.1 v.2
      have h2 := hτσ w.1 w.2
      simp only [he] at h1
      exact h1.symm.trans h2))
    linarith [bary_add_le_one hy hσne, hch v.1 v.2, hch w.1 w.2]
  have hNdisj : ∀ v w : {v // v ∈ V}, ∀ x ∈ N v, x ∈ N w → v = w := fun v w x hv hw ↦ by
    by_cases hxV : x ∈ V
    · have e₁ : x = v.1 := by_contra fun hne ↦ (hNsub v x hv hne).1.2 hxV
      have e₂ : x = w.1 := by_contra fun hne ↦ (hNsub w x hw hne).1.2 hxV
      exact Subtype.ext (e₁.symm.trans e₂)
    · obtain ⟨hx, h₁⟩ := hNsub v x hv fun he ↦ hxV (he ▸ v.2)
      exact hsep v w (f x) (h.bijOn.mapsTo hx).1 h₁ (hNsub w x hw fun he ↦ hxV (he ▸ w.2)).2
  have hgN : ∀ v : {v // v ∈ V}, EqOn g (q v.1 v.2) (N v) := fun v x hx ↦ by
    have hex : ∃ w : {v // v ∈ V}, x ∈ N w := ⟨v, hx⟩
    show dite _ _ _ = _
    rw [dif_pos hex, hNdisj v hex.choose x hx hex.choose_spec]
  have hgout : ∀ x, (∀ v : {v // v ∈ V}, x ∉ N v) → g x = f x := fun x hx ↦
    dif_neg fun ⟨v, hv⟩ ↦ hx v hv
  -- the part away from the cone points
  let R' : Set F := {y | y ∈ X'.space ∧
    ∀ v : {v // v ∈ V}, bary X' (σ v.1 v.2) y ≤ c v.1 v.2}
  let R : Set E := f' '' R'
  have hR'V : R' ⊆ X'.space \ (V' : Set F) := fun y hy ↦ ⟨hy.1, fun hyV ↦ by
    have := hy.2 ⟨τ y hyV, hτV y hyV⟩
    simp only [hστ y hyV, bary_self (h.target.vertex_mem y hyV)] at this
    linarith [hc1 (τ y hyV) (hτV y hyV)]⟩
  have hX' : IsCompact X'.space :=
    h.target.finite.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hR'c : IsCompact R' := by
    have hsplit : R' = X'.space ∩
        ⋂ v : {v // v ∈ V}, (X'.space ∩ bary X' (σ v.1 v.2) ⁻¹' Iic (c v.1 v.2)) := by
      ext y
      simp only [R', mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun hy ↦ ⟨hy.1, fun v ↦ ⟨hy.1, hy.2 v⟩⟩, fun hy ↦ ⟨hy.1, fun v ↦ (hy.2 v).2⟩⟩
    rw [hsplit]
    exact hX'.inter_right (isClosed_iInter fun v ↦
      (continuousOn_bary h.target.finite _).preimage_isClosed_of_isClosed hX'.isClosed isClosed_Iic)
  have hRc : IsCompact R := hR'c.image_of_continuousOn (h.piecewiseAffine'.1.mono hR'V)
  have hRV : R ⊆ X.space \ (V : Set E) := image_subset_iff.2 fun y hy ↦
    h.symm.bijOn.mapsTo (hR'V hy)
  have hgR : EqOn g f R := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hex : ∃ v : {v // v ∈ V}, f' y ∈ N v
    · obtain ⟨v, hv⟩ := hex
      obtain ⟨hx, hle⟩ := hNsub v _ hv fun he ↦
        (hRV ⟨y, hy, rfl⟩).2 (by rw [he]; exact v.2)
      rw [hgN v hv]
      refine hqf v.1 v.2 ((hlevel v.1 v.2).superset ⟨hx, le_antisymm ?_ hle⟩)
      rw [h.invOn.2 (hR'V hy)]
      exact hy.2 v
    · exact hgout _ fun v hv ↦ hex ⟨v, hv⟩
  have hout : ∀ x ∈ X.space, (∀ v : {v // v ∈ V}, x ∉ N v) → x ∈ X.space \ (V : Set E) ∧
      ∀ v : {v // v ∈ V}, bary X' (σ v.1 v.2) (f x) < c v.1 v.2 := fun x hx hn ↦ by
    have hxV : x ∈ X.space \ (V : Set E) := ⟨hx, fun hV ↦ hn ⟨x, hV⟩ (hvN ⟨x, hV⟩)⟩
    exact ⟨hxV, fun v ↦ not_le.1 fun hle ↦ hn v (hmemN v x hxV hle)⟩
  have hNK : ∀ v : {v // v ∈ V}, N v ⊆ X.space := fun v x hx ↦
    starComplex_space_subset ((hP v.1 v.2).subdivision.space_eq ▸ hx.1)
  have hpa : IsPiecewiseAffineOn g X.space := by
    refine isPiecewiseAffineOn_of_finite_cover (ι := Option {v // v ∈ V})
      (s := fun o ↦ o.elim R N) (fun o ↦ ?_) (fun x hx ↦ mem_iUnion.2 ?_) fun o ↦ ?_
    · cases o with
      | none => exact hRc.isClosed
      | some v =>
        have hKc : IsClosed (K v.1 v.2).space :=
          ((hP v.1 v.2).finite.isCompact_biUnion fun s _ ↦
            s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
        exact (isPiecewiseAffineOn_vertexMap (hP v.1 v.2).finite _).1.preimage_isClosed_of_isClosed
          hKc (isClosed_Iic (a := (0 : ℝ)))
    · by_cases hex : ∃ v : {v // v ∈ V}, x ∈ N v
      · obtain ⟨v, hv⟩ := hex
        exact ⟨some v, hv⟩
      · obtain ⟨hxV, hlt⟩ := hout x hx fun v hv ↦ hex ⟨v, hv⟩
        exact ⟨none, f x, ⟨(h.bijOn.mapsTo hxV).1, fun v ↦ (hlt v).le⟩, h.invOn.1 hxV⟩
    · cases o with
      | none =>
        exact ((h.piecewiseAffine.mono hRV).congr hgR).mono inter_subset_right
      | some v =>
        exact ((hq v.1 v.2).isPiecewiseAffineOn.congr (hgN v)).mono inter_subset_right
  have hside : ∀ v : {v // v ∈ V}, ∀ x ∈ N v,
      g x ∈ X'.space ∧ c v.1 v.2 ≤ bary X' (σ v.1 v.2) (g x) := fun v x hx ↦ by
    rw [hgN v hx]
    exact (hq v.1 v.2).bijOn.mapsTo hx
  refine ⟨g, ⟨hpa, fun x hx ↦ ?_, fun x hx y hy he ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
  · by_cases hex : ∃ v : {v // v ∈ V}, x ∈ N v
    · obtain ⟨v, hv⟩ := hex
      exact (hside v x hv).1
    · have hn : ∀ v : {v // v ∈ V}, x ∉ N v := fun v hv ↦ hex ⟨v, hv⟩
      rw [hgout x hn]
      exact (h.bijOn.mapsTo (hout x hx hn).1).1
  · by_cases hex : ∃ v : {v // v ∈ V}, x ∈ N v
    · obtain ⟨v, hv⟩ := hex
      by_cases hey : ∃ w : {v // v ∈ V}, y ∈ N w
      · obtain ⟨w, hw⟩ := hey
        obtain rfl : v = w :=
          hsep v w (g x) (hside v x hv).1 (hside v x hv).2 (he ▸ (hside w y hw).2)
        rw [hgN v hv, hgN v hw] at he
        exact (hq v.1 v.2).bijOn.injOn hv hw he
      · have hn : ∀ w : {v // v ∈ V}, y ∉ N w := fun w hw ↦ hey ⟨w, hw⟩
        have := (hside v x hv).2
        rw [he, hgout y hn] at this
        linarith [(hout y hy hn).2 v]
    · have hnx : ∀ v : {v // v ∈ V}, x ∉ N v := fun v hv ↦ hex ⟨v, hv⟩
      by_cases hey : ∃ w : {v // v ∈ V}, y ∈ N w
      · obtain ⟨w, hw⟩ := hey
        have := (hside w y hw).2
        rw [← he, hgout x hnx] at this
        linarith [(hout x hx hnx).2 w]
      · have hny : ∀ w : {v // v ∈ V}, y ∉ N w := fun w hw ↦ hey ⟨w, hw⟩
        rw [hgout x hnx, hgout y hny] at he
        exact h.bijOn.injOn (hout x hx hnx).1 (hout y hy hny).1 he
  · by_cases hex : ∃ v : {v // v ∈ V}, c v.1 v.2 ≤ bary X' (σ v.1 v.2) y
    · obtain ⟨v, hv⟩ := hex
      obtain ⟨x, hx, hxy⟩ := (hq v.1 v.2).bijOn.surjOn (show y ∈ {y | y ∈ X'.space ∧
        c v.1 v.2 ≤ bary X' (σ v.1 v.2) y} from ⟨hy, hv⟩)
      exact ⟨x, hNK v hx, (hgN v hx).trans hxy⟩
    · push Not at hex
      have hyR : y ∈ R' := ⟨hy, fun v ↦ (hex v).le⟩
      refine ⟨f' y, (hRV ⟨y, hyR, rfl⟩).1, ?_⟩
      rw [hgR ⟨y, hyR, rfl⟩, h.invOn.2 (hR'V hyR)]
  · refine Subset.antisymm ?_ fun v' hv' ↦ ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [hgN ⟨v, hv⟩ (hvN ⟨v, hv⟩), hqv v hv]
      exact hσV v hv
    · exact ⟨τ v' hv', hτV v' hv', by
        rw [hgN ⟨_, hτV v' hv'⟩ (hvN ⟨_, hτV v' hv'⟩), hqv _ (hτV v' hv'), hστ v' hv']⟩

end IsPuncturedBijection

end Canon.Ends
