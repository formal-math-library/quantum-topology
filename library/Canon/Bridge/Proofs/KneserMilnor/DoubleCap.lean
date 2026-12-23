/-
The two-fold capping of a manifold cut along a nonseparating sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.SphereSum
import Canon.Bridge.Proofs.KneserMilnor.TopShrink
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Punctures
import Canon.Lemmas.TopManifold.Basic

/-!
# Cutting along a nonseparating sphere and capping

* `KneserMilnor.endLevel`: a reparametrisation of the line onto the positive reals which is a
  translation above `-1`.
* `KneserMilnor.exists_doubleCap`: the manifold less the sphere is a compact connected manifold
  less two points with coordinates.
* `KneserMilnor.exists_chart_two_balls`: two disjoint balls lie well inside a third one.
* `KneserMilnor.nonempty_homeomorph_sphere_doubleCap`: when separating spheres bound balls, a
  manifold cut along a sphere which bounds no ball and capped is a three-sphere.
-/

open Set Metric Filter Function Topology TopManifold

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- The line as the positive reals: exponential up to `-1`, a translation from there on. -/
def endLevel (t : ℝ) : ℝ := Real.exp (min (t + 1) 0) + max (t + 1) 0

/-- Above `-1` the level is a translation. -/
theorem endLevel_eq {t : ℝ} (ht : -1 ≤ t) : endLevel t = t + 2 := by
  rw [endLevel, min_eq_right (by linarith), max_eq_left (by linarith), Real.exp_zero]
  ring

/-- The inverse of the level. -/
def endLevelInv (s : ℝ) : ℝ := Real.log (min s 1) + max s 1 - 2

/-- The inverse of the level, on one side. -/
theorem endLevelInv_endLevel (t : ℝ) : endLevelInv (endLevel t) = t := by
  rcases le_total (t + 1) 0 with h | h
  · have h1 : endLevel t = Real.exp (t + 1) := by
      rw [endLevel, min_eq_left h, max_eq_right h, add_zero]
    rw [endLevelInv, h1, min_eq_left (Real.exp_le_one_iff.2 h),
      max_eq_right (Real.exp_le_one_iff.2 h), Real.log_exp]
    ring
  · rw [endLevelInv, endLevel_eq (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith), Real.log_one]
    ring

/-- The level is positive. -/
theorem endLevel_pos (t : ℝ) : 0 < endLevel t :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (le_max_right _ _)

/-- The inverse of the level, on the other side. -/
theorem endLevel_endLevelInv {s : ℝ} (hs : 0 < s) : endLevel (endLevelInv s) = s := by
  rcases le_total s 1 with h | h
  · have h1 : endLevelInv s = Real.log s - 1 := by
      rw [endLevelInv, min_eq_left h, max_eq_right h]
      ring
    rw [endLevel, h1, sub_add_cancel, min_eq_left (Real.log_nonpos hs.le h),
      max_eq_right (Real.log_nonpos hs.le h), Real.exp_log hs, add_zero]
  · have h1 : endLevelInv s = s - 2 := by
      rw [endLevelInv, min_eq_right h, max_eq_left h, Real.log_one, zero_add]
    rw [endLevel_eq (by rw [h1]; linarith), h1, sub_add_cancel]

/-- The level is an open embedding of the line. -/
theorem isOpenEmbedding_endLevel : IsOpenEmbedding endLevel :=
  OpenPartialHomeomorph.isOpenEmbedding
    { toFun := endLevel
      invFun := endLevelInv
      source := univ
      target := Ioi 0
      map_source' := fun t _ => endLevel_pos t
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun t _ => endLevelInv_endLevel t
      right_inv' := fun _ hs => endLevel_endLevelInv hs
      open_source := isOpen_univ
      open_target := isOpen_Ioi
      continuousOn_toFun := by unfold endLevel; fun_prop
      continuousOn_invFun := by
        refine ((Real.continuousOn_log.comp (by fun_prop) fun s hs => ?_).add
          (by fun_prop)).sub continuousOn_const
        exact (lt_min (mem_Ioi.1 hs) one_pos).ne' } rfl

/-- On the negative numbers the level is at most two. -/
theorem endLevel_le_two {t : ℝ} (ht : t ≤ 0) : endLevel t ≤ 2 := by
  rcases le_total (-1) t with h | h
  · rw [endLevel_eq h]
    linarith
  · rw [endLevel, max_eq_right (by linarith : t + 1 ≤ 0), add_zero]
    have : Real.exp (min (t + 1) 0) ≤ 1 := Real.exp_le_one_iff.2 (min_le_right _ _)
    linarith

/-- Levels up to two come from nonpositive numbers. -/
theorem endLevelInv_nonpos {s : ℝ} (hs : 0 < s) (h2 : s ≤ 2) : endLevelInv s ≤ 0 := by
  by_contra h
  rw [← endLevel_endLevelInv hs, endLevel_eq (by linarith)] at h2
  linarith

/-- Below two the level comes from negative numbers. -/
theorem endLevelInv_neg {s : ℝ} (hs : 0 < s) (h2 : s < 2) : endLevelInv s < 0 :=
  (endLevelInv_nonpos hs h2.le).lt_of_ne fun h => by
    have := endLevel_endLevelInv hs
    rw [h, endLevel_eq (by norm_num)] at this
    linarith

/-- Interior points have coordinates. -/
theorem exists_isOpenEmbedding_of_mem_manifoldInterior {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifold 3 X) {x : X} (hx : x ∈ manifoldInterior 3 X) :
    ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph X E3, x ∈ Ψ.source :=
    not_not.1 fun hn => hx ((hX.mem_boundary_iff x).2 hn)
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 Ψ.open_target _ (Ψ.map_source hΨ)
  let u := OpenPartialHomeomorph.univBall (Ψ x) r
  have hut : u.target = ball (Ψ x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source ..
  refine ⟨(u.trans Ψ.symm), OpenPartialHomeomorph.isOpenEmbedding _ ?_, 0, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hus, univ_inter, eq_univ_iff_forall]
    exact fun v => hrT (hut ▸ u.map_source (hus ▸ mem_univ v))
  · simp [u, Ψ.left_inv hΨ]

/-- Two disjoint balls with coordinates in a connected manifold lie well inside a third one. -/
theorem exists_chart_two_balls {X : Type u} [TopologicalSpace X] [PreconnectedSpace X]
    (hA : IsTopologicalManifold 3 X) {p q : E3 → X} (hp : IsOpenEmbedding p)
    (hq : IsOpenEmbedding q) (hpq : Disjoint (range p) (range q)) :
    ∃ D : E3 → X, IsOpenEmbedding D ∧
      (∀ x ∈ closedBall (0 : E3) 1, p x ∈ D '' closedBall 0 (7 / 8)) ∧
      ∀ x ∈ closedBall (0 : E3) 1, q x ∈ D '' closedBall 0 (7 / 8) := by
  have := hA.t2Space
  set U := manifoldInterior 3 X \ p '' closedBall 0 1
  have hUo : IsOpen U := (isOpen_manifoldInterior hA).sdiff
    ((isCompact_closedBall 0 1).image hp.continuous).isClosed
  have hUc : IsPreconnected U := by
    have : PreconnectedSpace (manifoldInterior 3 X) :=
      Subtype.preconnectedSpace (isPreconnected_manifoldInterior hA)
    let p' : E3 → manifoldInterior 3 X :=
      fun x => ⟨p x, mem_manifoldInterior_of_chart hp x⟩
    have hp' : IsOpenEmbedding p' :=
      IsOpenEmbedding.of_comp p' (isOpen_manifoldInterior hA).isOpenEmbedding_subtypeVal hp
    have := (Manifold3.isPreconnected_compl_image_closedBall one_lt_rank hp').image Subtype.val
      continuous_subtype_val.continuousOn
    rwa [show Subtype.val '' (p' '' closedBall 0 1)ᶜ = U from ?_] at this
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2, fun ⟨x, hx, hxb⟩ => hb ⟨x, hx, Subtype.ext hxb⟩⟩
    · rintro ⟨ha, ha'⟩
      exact ⟨⟨a, ha⟩, fun ⟨x, hx, hxa⟩ => ha' ⟨x, hx, congrArg Subtype.val hxa⟩, rfl⟩
  have hqU : q '' closedBall 0 1 ⊆ U := image_subset_iff.2 fun x _ =>
    ⟨mem_manifoldInterior_of_chart hq x, fun ⟨y, _, hy⟩ =>
      disjoint_left.1 hpq ⟨y, hy⟩ (mem_range_self x)⟩
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let w : E3 := (3 / 2 : ℝ) • (v₀ : E3)
  have hw : ‖w‖ = 3 / 2 := by simp [w, norm_smul]
  let u := OpenPartialHomeomorph.univBall w (1 / 4)
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source ..
  have hu : ∀ x, 1 < ‖u x‖ ∧ ‖u x‖ < 7 / 4 := fun x => by
    have h := u.map_source (x := x) (by simp [hus])
    rw [OpenPartialHomeomorph.univBall_target w (by norm_num), mem_ball, dist_eq_norm] at h
    constructor <;> linarith [norm_sub_norm_le w (u x), norm_sub_rev w (u x),
      norm_sub_norm_le (u x) w]
  have hk : IsOpenEmbedding (p ∘ u) := hp.comp (u.isOpenEmbedding hus)
  have hkU : range (p ∘ u) ⊆ U := range_subset_iff.2 fun x =>
    ⟨mem_manifoldInterior_of_chart hp _, fun ⟨y, hy, hyx⟩ => by
      rw [hp.injective hyx, mem_closedBall_zero_iff] at hy
      linarith [(hu x).1]⟩
  obtain ⟨g, hg, σ, hσ, hgq⟩ := exists_isMove_ball hUo hUc
    (fun x hx => exists_isOpenEmbedding_of_mem_manifoldInterior hA hx.1) hq hqU hk hkU
  -- a chart whose unit ball holds both balls well inside
  let D : E3 → X := fun x => g.symm (p ((2 : ℝ) • x))
  have hD : IsOpenEmbedding D := g.symm.isOpenEmbedding.comp
    (hp.comp (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding)
  have hpD : ∀ x ∈ closedBall (0 : E3) 1, p x ∈ D '' closedBall 0 (7 / 8) := fun x hx => by
    refine ⟨(1 / 2 : ℝ) • x, ?_, g.symm_apply_eq.2 ?_⟩
    · rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [hg.apply_of_notMem fun h => h.2 ⟨x, hx, rfl⟩, smul_smul]
      norm_num
  have hqD : ∀ x ∈ closedBall (0 : E3) 1, q x ∈ D '' closedBall 0 (7 / 8) := fun x hx => by
    refine ⟨(1 / 2 : ℝ) • u (σ • x), ?_, g.symm_apply_eq.2 ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [(hu (σ • x)).2]
    · rw [hgq x hx, smul_smul]
      norm_num
  exact ⟨D, hD, hpD, hqD⟩

/-- The open part of an embedded ball with open image is a coordinate space. -/
theorem exists_coordinates_of_ball {X : Type*} [TopologicalSpace X]
    {f : closedBall (0 : E3) 1 → X} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1})) :
    ∃ h : E3 → X, IsOpenEmbedding h ∧ range h = f '' {x | ‖(x : E3)‖ < 1} := by
  obtain ⟨b, hbs, hbt⟩ : ∃ b : OpenPartialHomeomorph E3 E3,
      b.source = univ ∧ b.target = ball 0 1 :=
    ⟨OpenPartialHomeomorph.univBall 0 1, OpenPartialHomeomorph.univBall_source ..,
      OpenPartialHomeomorph.univBall_target 0 one_pos⟩
  have hb : ∀ x, ‖b x‖ < 1 := fun x =>
    mem_ball_zero_iff.1 (hbt ▸ b.map_source (hbs ▸ mem_univ x))
  let h : E3 → X := fun x => f ⟨b x, mem_closedBall_zero_iff.2 (hb x).le⟩
  have hrh : range h = f '' {x | ‖(x : E3)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨⟨b y, _⟩, hb y, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have : (y : E3) ∈ b.target := hbt ▸ mem_ball_zero_iff.2 hy
      exact ⟨b.symm y, congrArg f (Subtype.ext (b.right_inv this))⟩
  have hbc : Continuous fun x => (⟨b x, mem_closedBall_zero_iff.2 (hb x).le⟩ :
      closedBall (0 : E3) 1) := (b.isOpenEmbedding hbs).continuous.subtype_mk _
  have hbe : IsEmbedding fun x => (⟨b x, mem_closedBall_zero_iff.2 (hb x).le⟩ :
      closedBall (0 : E3) 1) :=
    IsEmbedding.of_comp hbc continuous_subtype_val (b.isOpenEmbedding hbs).isEmbedding
  have he : IsEmbedding h := hf.comp hbe
  exact ⟨h, ⟨he, hrh.symm ▸ hfo⟩, hrh⟩

/-- If the complement of an open coordinate ball, seen through an embedding, is a ball, then the
space is a three-sphere. -/
theorem nonempty_homeomorph_sphere_of_image_ball {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {D : E3 → X} (hD : IsOpenEmbedding D) {W : Set X} {J : X → Y}
    (hJ : IsEmbedding (W.domRestrict J)) (hW : (D '' ball 0 1)ᶜ ⊆ W)
    {f : closedBall (0 : E3) 1 → Y} (hf : IsEmbedding f) (himg : J '' (D '' ball 0 1)ᶜ = range f)
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = J '' (D '' sphere 0 1)) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hJinj : InjOn J W := injOn_iff_injective.2 hJ.injective
  have hsph : D '' sphere 0 1 ⊆ W := fun a ⟨y, hy, hya⟩ => hW fun ⟨x, hx, hxa⟩ => by
    rw [hD.injective (hxa.trans hya.symm), mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hy] at hx
    exact lt_irrefl _ hx
  have hfJ : ∀ x, ∃ a ∈ (D '' ball 0 1)ᶜ, J a = f x := fun x => himg.ge (mem_range_self x)
  choose φ hφ hJφ using hfJ
  have hφe : IsEmbedding φ := by
    let φ' : closedBall (0 : E3) 1 → W := fun x => ⟨φ x, hW (hφ x)⟩
    have hfe : f = W.domRestrict J ∘ φ' := (funext hJφ).symm
    have hc' : Continuous φ' := hJ.isInducing.continuous_iff.2 (hfe ▸ hf.continuous)
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hc' hJ.continuous (hfe ▸ hf))
  refine Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball hD hφe ?_ ?_
  · refine subset_antisymm (range_subset_iff.2 hφ) fun a ha => ?_
    obtain ⟨x, hx⟩ := himg.le (mem_image_of_mem J ha)
    exact ⟨x, hJinj (hW (hφ x)) (hW ha) ((hJφ x).trans hx)⟩
  · ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨b, hb, hba⟩ := hfS.le (mem_image_of_mem f hx)
      rwa [hJinj (hW (hφ x)) (hsph hb) ((hJφ x).trans hba.symm)]
    · rintro ha
      obtain ⟨x, hx, hxa⟩ := hfS.ge (mem_image_of_mem J ha)
      exact ⟨x, hx, hJinj (hW (hφ x)) (hsph ha) ((hJφ x).trans hxa)⟩

variable {N : OrientedManifold.{u} 3} {c : S2 × ℝ → N.carrier}

/-- A manifold cut along a nonseparating sphere, capped by two balls. -/
theorem exists_doubleCap [CompactSpace N.carrier] (hc : IsOpenEmbedding c)
    (hcon : IsPreconnected (range fun v : S2 => c (v, 0))ᶜ) :
    ∃ (A : OrientedManifold.{u} 3) (p q : E3 → A.carrier) (J : A.carrier → N.carrier),
      CompactSpace A.carrier ∧ ConnectedSpace A.carrier ∧ IsOpenEmbedding p ∧ IsOpenEmbedding q ∧
        IsOpenEmbedding (({p 0, q 0}ᶜ : Set A.carrier).domRestrict J) ∧
        J '' {p 0, q 0}ᶜ = (range fun v : S2 => c (v, 0))ᶜ ∧ Disjoint (range p) (range q) ∧
        (∀ (v : S2) (t : ℝ), J (p (Real.exp t • (v : E3))) = c (v, endLevel t)) ∧
        ∀ (v : S2) (t : ℝ), J (q (Real.exp t • (v : E3))) = c (v, -endLevel t) := by
  classical
  have := N.isTopologicalManifold.t2Space
  set S := range fun v : S2 => c (v, 0)
  have hS : IsClosed S := (isCompact_range_middle hc.continuous).isClosed
  let cp : S2 × ℝ → N.carrier := fun x => c (x.1, endLevel x.2)
  have hcp : IsOpenEmbedding cp :=
    hc.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_endLevel)
  let cm : S2 × ℝ → N.carrier := fun x => c (x.1, -endLevel x.2)
  have hcm : IsOpenEmbedding cm :=
    hc.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.neg ℝ).isOpenEmbedding.comp isOpenEmbedding_endLevel))
  obtain ⟨κ, hκ, hκc⟩ := exists_polarChart hcp
  obtain ⟨μ, hμ, hμc⟩ := exists_polarChart hcm
  -- a closed half band meets the complement of the sphere in itself only
  have hend : ∀ (ε : ℝ) (ν : E3 → N.carrier), (ε = 1 ∨ ε = -1) →
      (∀ (v : S2) (t : ℝ), ν (Real.exp t • (v : E3)) = c (v, ε * endLevel t)) →
      closure (ν '' (closedBall 0 1 \ {0})) ∩ Sᶜ ⊆ ν '' (closedBall 0 1 \ {0}) := by
    intro ε ν hε hν
    have himg : ν '' (closedBall 0 1 \ {0}) =
        (fun x : S2 × ℝ => c (x.1, ε * endLevel x.2)) '' univ ×ˢ Iic 0 :=
      image_polarChart (c := fun x : S2 × ℝ => c (x.1, ε * endLevel x.2)) hν fun v t => by
        rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff, mem_Iic]
    have hK : IsClosed ((fun x : S2 × ℝ => c (x.1, ε * x.2)) '' univ ×ˢ Icc 0 2) :=
      ((isCompact_univ.prod isCompact_Icc).image
        (hc.continuous.comp (by fun_prop))).isClosed
    rintro x ⟨hx, hxS⟩
    rw [himg] at hx ⊢
    obtain ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩ := hK.closure_subset_iff.2 (by
      rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(v, endLevel t), ⟨trivial, (endLevel_pos t).le, endLevel_le_two ht⟩, rfl⟩) hx
    have hs0 : 0 < s := hs.1.lt_of_ne fun h => hxS ⟨v, by subst h; simp⟩
    exact ⟨(v, endLevelInv s), ⟨trivial, endLevelInv_nonpos hs0 hs.2⟩,
      by simp [endLevel_endLevelInv hs0]⟩
  have hsub : ∀ {ν : E3 → N.carrier} {d : S2 × ℝ → N.carrier},
      (∀ (v : S2) (t : ℝ), ν (Real.exp t • (v : E3)) = d (v, t)) →
      (∀ x, d x ∈ Sᶜ) → ν '' {0}ᶜ ⊆ Sᶜ := fun hν hd => by
    rw [image_polarChart_compl hν]
    exact range_subset_iff.2 hd
  have hpS : ∀ x, cp x ∈ Sᶜ := fun x => bicollar_notMem_middle hc.injective (endLevel_pos _).ne'
  have hmS : ∀ x, cm x ∈ Sᶜ := fun x =>
    bicollar_notMem_middle hc.injective (neg_lt_zero.2 (endLevel_pos _)).ne
  obtain ⟨A₁, i, j, hi, hj, hjW, hji, -⟩ := exists_capped (M := N) (W := Sᶜ) hS.isOpen_compl hκ
    (hsub hκc hpS) (hend 1 κ (.inl rfl) fun v t => by rw [hκc, one_mul])
  have hA₁ := A₁.isTopologicalManifold.t2Space
  have := connectedSpace_of_capped hi hj hjW hcon
  -- the other end, lifted
  have hμW : ∀ x : ({0}ᶜ : Set E3), μ x ∈ j '' {i 0}ᶜ := fun x =>
    hjW ▸ hsub hμc hmS ⟨x, x.2, rfl⟩
  choose lft hlft hjlft using hμW
  let μ' : E3 → A₁.carrier := fun x => if h : x ≠ 0 then lft ⟨x, h⟩ else i 0
  have hμ'j : ∀ x, x ≠ 0 → μ' x ∈ ({i 0}ᶜ : Set A₁.carrier) ∧ j (μ' x) = μ x := fun x hx => by
    simp only [μ', dif_pos hx]
    exact ⟨hlft _, hjlft _⟩
  have hμ' : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict μ') := by
    let l : ({0}ᶜ : Set E3) → ({i 0}ᶜ : Set A₁.carrier) := fun x => ⟨μ' x, (hμ'j x x.2).1⟩
    have hl : IsOpenEmbedding l := IsOpenEmbedding.of_comp l hj (by
      rw [show ({i 0}ᶜ : Set A₁.carrier).domRestrict j ∘ l = ({0}ᶜ : Set E3).domRestrict μ from
        funext fun x => (hμ'j x x.2).2]
      exact hμ)
    exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp hl
  have hneg : ∀ x, x ≠ 0 → ∃ v t, μ x = c (v, t) ∧ t < 0 := fun x hx => by
    obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hx
    exact ⟨v, _, by rw [hv, hμc], neg_lt_zero.2 (endLevel_pos _)⟩
  have hpos : ∀ x, x ≠ 0 → ∃ v t, κ x = c (v, t) ∧ 0 < t := fun x hx => by
    obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hx
    exact ⟨v, _, by rw [hv, hκc], endLevel_pos _⟩
  have hμi : ∀ x, x ≠ 0 → ∀ w, μ' x ≠ i w := fun x hx w h => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact (hμ'j x hx).1 h
    obtain ⟨v, t, hv, ht⟩ := hneg x hx
    obtain ⟨v', t', hv', ht'⟩ := hpos w hw
    have := congrArg Prod.snd (hc.injective
      (hv.symm.trans ((hμ'j x hx).2.symm.trans ((congrArg j h).trans ((hji w hw).trans hv')))))
    linarith
  have hend₁ : closure (μ' '' (closedBall 0 1 \ {0})) ∩ univ ⊆
      μ' '' (closedBall 0 1 \ {0}) := by
    rintro a ⟨ha, -⟩
    rcases eq_or_ne a (i 0) with rfl | ha0
    · obtain ⟨_, ⟨w, rfl⟩, x, ⟨-, hx⟩, hxw⟩ :=
        mem_closure_iff.1 ha _ hi.isOpen_range (mem_range_self 0)
      exact absurd hxw (hμi x hx w)
    · have hcont : ContinuousAt j a :=
        (continuousOn_iff_continuous_domRestrict.2 hj.continuous).continuousAt
          (isOpen_compl_singleton.mem_nhds ha0)
      have hja : j a ∈ closure (μ '' (closedBall 0 1 \ {0})) :=
        closure_mono (s := j '' (μ' '' (closedBall 0 1 \ {0}))) (by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, ((hμ'j x hx.2).2).symm⟩) (hcont.continuousWithinAt.mem_closure_image ha)
      obtain ⟨x, hx, hxa⟩ := hend (-1) μ (.inr rfl) (fun v t => by rw [hμc, neg_one_mul])
        ⟨hja, hjW ▸ mem_image_of_mem j ha0⟩
      exact ⟨x, hx, injOn_iff_injective.2 hj.injective (hμ'j x hx.2).1 ha0
        ((hμ'j x hx.2).2.trans hxa)⟩
  obtain ⟨A, q, l, hq, hl, hlW, hlq, -⟩ :=
    exists_capped (M := A₁) (W := univ) isOpen_univ hμ' (subset_univ _) hend₁
  have := connectedSpace_of_capped hq hl hlW isPreconnected_univ
  have hA := A.isTopologicalManifold.t2Space
  -- the first coordinates, lifted
  have hiW : ∀ x, ∃ a ∈ ({q 0}ᶜ : Set A.carrier), l a = i x := fun x => hlW.ge (mem_univ (i x))
  choose p hp0 hlp using hiW
  have hp : IsOpenEmbedding p := by
    let l' : E3 → ({q 0}ᶜ : Set A.carrier) := fun x => ⟨p x, hp0 x⟩
    have hl' : IsOpenEmbedding l' := IsOpenEmbedding.of_comp l' hl (by
      rw [show ({q 0}ᶜ : Set A.carrier).domRestrict l ∘ l' = i from funext hlp]
      exact hi)
    exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp hl'
  have hlinj : InjOn l {q 0}ᶜ := injOn_iff_injective.2 hl.injective
  have hZ : ∀ {a : A.carrier}, a ∈ ({p 0, q 0}ᶜ : Set A.carrier) ↔
      a ∈ ({q 0}ᶜ : Set A.carrier) ∧ l a ∈ ({i 0}ᶜ : Set A₁.carrier) := fun {a} => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => ⟨h.2, fun h' => h.1 (hlinj h.2 (hp0 0) (h'.trans (hlp 0).symm))⟩,
      fun h => ⟨fun h' => h.2 (by rw [h', hlp]), h.1⟩⟩
  set J := j ∘ l
  have hJ : IsOpenEmbedding (({p 0, q 0}ᶜ : Set A.carrier).domRestrict J) := by
    let l₁ : ({p 0, q 0}ᶜ : Set A.carrier) → ({i 0}ᶜ : Set A₁.carrier) := fun a =>
      ⟨l a, (hZ.1 a.2).2⟩
    have hl₁ : IsOpenEmbedding l₁ := IsOpenEmbedding.of_comp l₁
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (hl.comp (f := fun a : ({p 0, q 0}ᶜ : Set A.carrier) =>
          (⟨a.1, (hZ.1 a.2).1⟩ : ({q 0}ᶜ : Set A.carrier)))
        (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal
          ((toFinite _).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal)))
    exact hj.comp hl₁
  have hJW : J '' {p 0, q 0}ᶜ = Sᶜ := by
    refine hjW ▸ subset_antisymm (image_subset_iff.2 fun a ha =>
      mem_image_of_mem j (hZ.1 ha).2) ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hlW.ge (mem_univ b)
    exact ⟨a, hZ.2 ⟨ha, hb⟩, rfl⟩
  have hJp : ∀ (v : S2) (t : ℝ), J (p (Real.exp t • (v : E3))) = c (v, endLevel t) := fun v t => by
    rw [show J = j ∘ l from rfl, comp_apply, hlp, hji _ (exp_smul_ne_zero v t), hκc]
  have hJq : ∀ (v : S2) (t : ℝ), J (q (Real.exp t • (v : E3))) = c (v, -endLevel t) := fun v t => by
    rw [show J = j ∘ l from rfl, comp_apply, hlq _ (exp_smul_ne_zero v t),
      (hμ'j _ (exp_smul_ne_zero v t)).2, hμc]
  have hdisj : Disjoint (range p) (range q) := disjoint_left.2 fun a ⟨x, hx⟩ ⟨y, hy⟩ => by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact hp0 x (hx.trans hy.symm)
    · exact hμi y hy0 x (by rw [← hlq y hy0, hy, ← hx, hlp])
  refine ⟨A, p, q, J, ⟨?_⟩, inferInstance, hp, hq, hJ, hJW, hdisj, hJp, hJq⟩
  -- compactness
  set C := (c '' univ ×ˢ Ioo (-2 : ℝ) 2)ᶜ
  have hC : IsCompact C :=
    ((hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).isCompact
  have hCS : C ⊆ Sᶜ := fun x hx ⟨v, hv⟩ => hx ⟨(v, 0), ⟨trivial, by norm_num⟩, hv⟩
  have hC' : IsCompact (Subtype.val '' (({p 0, q 0}ᶜ : Set A.carrier).domRestrict J ⁻¹' C)) :=
    (hJ.isInducing.isCompact_preimage' hC fun x hx => by
      rw [range_domRestrict, hJW]; exact hCS hx).image continuous_subtype_val
  rw [show (univ : Set A.carrier) = p '' closedBall 0 1 ∪ q '' closedBall 0 1 ∪
    Subtype.val '' (({p 0, q 0}ᶜ : Set A.carrier).domRestrict J ⁻¹' C) from ?_]
  · exact (((isCompact_closedBall 0 1).image hp.continuous).union
      ((isCompact_closedBall 0 1).image hq.continuous)).union hC'
  refine (eq_univ_of_forall fun a => ?_).symm
  by_cases ha : a ∈ ({p 0, q 0}ᶜ : Set A.carrier)
  swap
  · rcases not_not.1 ha with rfl | rfl
    exacts [.inl (.inl ⟨0, by simp, rfl⟩), .inl (.inr ⟨0, by simp, rfl⟩)]
  by_cases haC : J a ∈ C
  · exact .inr ⟨⟨a, ha⟩, haC, rfl⟩
  obtain ⟨⟨v, s⟩, ⟨-, hs⟩, hva⟩ := not_not.1 haC
  have hJinj : InjOn J {p 0, q 0}ᶜ := injOn_iff_injective.2 hJ.injective
  have hs0 : s ≠ 0 := fun h => by
    subst h
    exact hJW.subset ⟨a, ha, rfl⟩ ⟨v, hva⟩
  rcases hs0.lt_or_gt with hs' | hs'
  · refine .inl (.inr ⟨Real.exp (endLevelInv (-s)) • (v : E3), ?_, hJinj ?_ ha ?_⟩)
    · rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
      exact endLevelInv_nonpos (by linarith) (by linarith [hs.1])
    · exact hZ.2 ⟨fun h => exp_smul_ne_zero _ _ (hq.injective h), by
        rw [hlq _ (exp_smul_ne_zero _ _)]; exact (hμ'j _ (exp_smul_ne_zero _ _)).1⟩
    · rw [hJq, endLevel_endLevelInv (by linarith), neg_neg, hva]
  · refine .inl (.inl ⟨Real.exp (endLevelInv s) • (v : E3), ?_, hJinj ?_ ha ?_⟩)
    · rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
      exact endLevelInv_nonpos hs' hs.2.le
    · exact hZ.2 ⟨hp0 _, by rw [hlp]; exact fun h => exp_smul_ne_zero _ _ (hi.injective h)⟩
    · rw [hJp, endLevel_endLevelInv hs', hva]

/-- When separating spheres bound balls, for a sphere which bounds no ball the manifold cut along
the sphere and capped is a three-sphere. -/
theorem nonempty_homeomorph_sphere_doubleCap [CompactSpace N.carrier] [ConnectedSpace N.carrier]
    (hN : ∀ d : S2 × ℝ → N.carrier, IsOpenEmbedding d →
      ¬IsPreconnected (range fun v : S2 => d (v, 0))ᶜ →
      Manifold3.BoundsBall (range fun v : S2 => d (v, 0)))
    (hc : IsOpenEmbedding c) (hball : ¬Manifold3.BoundsBall (range fun v : S2 => c (v, 0))) {A : OrientedManifold.{u} 3}
    [ConnectedSpace A.carrier] {p q : E3 → A.carrier} {J : A.carrier → N.carrier}
    (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hJ : IsOpenEmbedding (({p 0, q 0}ᶜ : Set A.carrier).domRestrict J))
    (hJW : J '' {p 0, q 0}ᶜ = (range fun v : S2 => c (v, 0))ᶜ) (hpq : Disjoint (range p) (range q))
    (hJp : ∀ (v : S2) (t : ℝ), J (p (Real.exp t • (v : E3))) = c (v, endLevel t))
    (hJq : ∀ (v : S2) (t : ℝ), J (q (Real.exp t • (v : E3))) = c (v, -endLevel t)) :
    Nonempty (A.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := N.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.t2Space
  have hA := A.isTopologicalManifold
  set S := range fun v : S2 => c (v, 0)
  set Z : Set A.carrier := {p 0, q 0}
  have hZo : IsOpen Zᶜ := (toFinite Z).isClosed.isOpen_compl
  obtain ⟨D, hD, hpD, hqD⟩ := exists_chart_two_balls hA hp hq hpq
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hDZ : ∀ x : E3, 7 / 8 < ‖x‖ → D x ∈ Zᶜ := fun x hx => by
    rintro (h | h)
    · obtain ⟨y, hy, hyx⟩ := hpD 0 (by simp)
      rw [hD.injective (h.trans hyx.symm)] at hx
      linarith [mem_closedBall_zero_iff.1 hy]
    · obtain ⟨y, hy, hyx⟩ := hqD 0 (by simp)
      rw [hD.injective ((mem_singleton_iff.1 h).trans hyx.symm)] at hx
      linarith [mem_closedBall_zero_iff.1 hy]
  -- its bicollared boundary sphere in the manifold
  let θ : ℝ → ℝ := fun t => Real.arctan t / 32
  have hθ : IsOpenEmbedding θ :=
    (Homeomorph.mulRight₀ (32⁻¹ : ℝ) (by norm_num)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  have hθ' : ∀ (v : S2) t, 7 / 8 < ‖Real.exp (θ t) • (v : E3)‖ := fun v t => by
    rw [norm_exp_smul]
    have := Real.neg_pi_div_two_lt_arctan t
    linarith [Real.add_one_le_exp (θ t), Real.pi_lt_four,
      show θ t = Real.arctan t / 32 from rfl]
  let d : S2 × ℝ → ↥(Zᶜ) := fun x =>
    ⟨D (Real.exp (θ x.2) • (x.1 : E3)), hDZ _ (hθ' _ _)⟩
  have hd : IsOpenEmbedding d := IsOpenEmbedding.of_comp d hZo.isOpenEmbedding_subtypeVal
    (hD.comp (Schoenflies.isOpenEmbedding_exp_smul.comp (IsOpenEmbedding.id.prodMap hθ)))
  let cD : S2 × ℝ → N.carrier := fun x => J (d x)
  have hcD : IsOpenEmbedding cD := hJ.comp hd
  have hJinj : InjOn J Zᶜ := injOn_iff_injective.2 hJ.injective
  have hJo : ∀ T, IsOpen T → T ⊆ Zᶜ → IsOpen (J '' T) := fun T hT hTZ => by
    convert hJ.isOpenMap _ (hT.preimage continuous_subtype_val) using 1
    ext x
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, hTZ ha⟩, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a.1, ha, h⟩⟩
  have hJc : ContinuousOn J Zᶜ := continuousOn_iff_continuous_domRestrict.2 hJ.continuous
  set σS := range fun v : S2 => cD (v, 0)
  have hσS : σS = J '' (D '' sphere 0 1) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨v, v.2, rfl⟩, by simp [cD, d, θ]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨v, hv⟩, by simp [cD, d, θ]⟩
  have hsphZ : D '' sphere 0 1 ⊆ Zᶜ := image_subset_iff.2 fun x hx =>
    hDZ x (by rw [mem_sphere_zero_iff_norm.1 hx]; norm_num)
  -- the two sides
  set B₁ := J '' (D '' ball 0 1 ∩ Zᶜ)
  set V₁ := B₁ ∪ c '' univ ×ˢ Ioo (-2 : ℝ) 2
  set V₂ := J '' (D '' closedBall 0 1)ᶜ
  have hband : ∀ v s, s ∈ Ioo (-2 : ℝ) 2 → c (v, s) ∈ S ∨ c (v, s) ∈ B₁ := fun v s hs => by
    rcases lt_trichotomy s 0 with h | h | h
    · have hx : Real.exp (endLevelInv (-s)) • (v : E3) ∈ closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
        exact endLevelInv_nonpos (by linarith) (by linarith [hs.1])
      refine .inr ⟨_, ⟨image_mono (closedBall_subset_ball (by norm_num)) (hqD _ hx), ?_⟩,
        by rw [hJq, endLevel_endLevelInv (by linarith), neg_neg]⟩
      rintro (h' | h')
      · exact disjoint_left.1 hpq ⟨0, h'.symm⟩ (mem_range_self _)
      · exact exp_smul_ne_zero _ _ (hq.injective (mem_singleton_iff.1 h'))
    · exact .inl ⟨v, by rw [h]⟩
    · have hx : Real.exp (endLevelInv s) • (v : E3) ∈ closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
        exact endLevelInv_nonpos h hs.2.le
      refine .inr ⟨_, ⟨image_mono (closedBall_subset_ball (by norm_num)) (hpD _ hx), ?_⟩,
        by rw [hJp, endLevel_endLevelInv h]⟩
      rintro (h' | h')
      · exact exp_smul_ne_zero _ _ (hp.injective h')
      · exact disjoint_left.1 hpq (mem_range_self _) ⟨0, (mem_singleton_iff.1 h').symm⟩
  have hV₁o : IsOpen V₁ := (hJo _ ((hD.isOpenMap _ isOpen_ball).inter hZo)
    inter_subset_right).union (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hVBclosed : IsClosed (D '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed
  have hVBZ : (D '' closedBall 0 1)ᶜ ⊆ Zᶜ := by
    refine compl_subset_compl.2 ?_
    rintro _ (rfl | rfl)
    · exact image_mono (closedBall_subset_closedBall (by norm_num)) (hpD 0 (by simp))
    · exact image_mono (closedBall_subset_closedBall (by norm_num)) (hqD 0 (by simp))
  have hV₂o : IsOpen V₂ := hJo _ hVBclosed.isOpen_compl hVBZ
  have hSJ : ∀ a ∈ Zᶜ, J a ∉ S := fun a ha => hJW.subset (mem_image_of_mem J ha)
  have hcD_out : ∀ a, a ∈ Zᶜ → a ∉ D '' sphere 0 1 → J a ∉ σS := by
    rw [hσS]
    rintro a ha hna ⟨b, hb, hba⟩
    exact hna (hJinj (hsphZ hb) ha hba ▸ hb)
  have hV₁σ : V₁ ⊆ σSᶜ := by
    have hB : B₁ ⊆ σSᶜ := image_subset_iff.2 fun a ⟨⟨x, hx, hxa⟩, ha⟩ =>
      hcD_out a ha fun ⟨y, hy, hya⟩ => by
        rw [hD.injective (hxa.trans hya.symm), mem_ball_zero_iff,
          mem_sphere_zero_iff_norm.1 hy] at hx
        exact lt_irrefl _ hx
    refine union_subset hB ?_
    rintro _ ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩
    rcases hband v s hs with h | h
    · rw [hσS]
      rintro ⟨b, hb, hbv⟩
      exact hSJ b (hsphZ hb) (hbv ▸ h)
    · exact hB h
  have hV₂σ : V₂ ⊆ σSᶜ := image_subset_iff.2 fun a ha =>
    hcD_out a (hVBZ ha) fun h => ha (image_mono sphere_subset_closedBall h)
  have hV₁₂ : Disjoint V₁ V₂ := by
    rw [disjoint_left]
    rintro x hx₁ ⟨a, ha, rfl⟩
    have hB : J a ∈ B₁ := by
      rcases hx₁ with h | ⟨⟨v, s⟩, ⟨-, hs⟩, hvs⟩
      · exact h
      · exact (hvs ▸ hband v s hs).resolve_left (hSJ a (hVBZ ha))
    obtain ⟨b, ⟨hb, hbZ⟩, hba⟩ := hB
    exact ha (hJinj hbZ (hVBZ ha) hba ▸ image_mono ball_subset_closedBall hb)
  have hcov : σSᶜ ⊆ V₁ ∪ V₂ := fun x hx => by
    by_cases hxS : x ∈ S
    · obtain ⟨v, rfl⟩ := hxS
      exact .inl (.inr ⟨(v, 0), ⟨trivial, by norm_num⟩, rfl⟩)
    obtain ⟨a, ha, rfl⟩ := hJW.ge hxS
    by_cases haB : a ∈ D '' closedBall 0 1
    · obtain ⟨y, hy, rfl⟩ := haB
      exact .inl (.inl ⟨_, ⟨⟨y, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).lt_of_ne
        fun h => hx (hσS ▸ ⟨_, ⟨y, mem_sphere_zero_iff_norm.2 h, rfl⟩, rfl⟩)), rfl⟩, ha⟩, rfl⟩)
    · exact .inr ⟨a, haB, rfl⟩
  have hV₂c : IsPreconnected V₂ :=
    (Manifold3.isPreconnected_compl_image_closedBall one_lt_rank hD).image J (hJc.mono hVBZ)
  have hV₁c : IsPreconnected V₁ := by
    have h1 : IsPreconnected (D '' ball 0 1 ∩ Zᶜ) := by
      rw [← Set.sdiff_eq]
      exact isPreconnected_diff_finite hA (hD.isOpenMap _ isOpen_ball)
        ((convex_ball 0 1).isPreconnected.image D hD.continuous.continuousOn) (toFinite Z)
    have : PreconnectedSpace S2 :=
      Subtype.preconnectedSpace (isPreconnected_sphere one_lt_rank 0 1)
    refine (h1.image J (hJc.mono inter_subset_right)).union (c (v₀, 1)) ?_ ?_
      ((isPreconnected_univ.prod isPreconnected_Ioo).image c hc.continuous.continuousOn)
    · refine (hband v₀ 1 (by norm_num)).resolve_left ?_
      exact bicollar_notMem_middle hc.injective one_ne_zero
    · exact ⟨(v₀, 1), ⟨trivial, by norm_num⟩, rfl⟩
  have hne₂ : V₂.Nonempty := ⟨_, mem_image_of_mem J (x := D ((2 : ℝ) • (v₀ : E3)))
    fun ⟨y, hy, hyx⟩ => by
      rw [hD.injective hyx, mem_closedBall_zero_iff, norm_smul] at hy
      norm_num at hy⟩
  have hne₁ : V₁.Nonempty := ⟨c (v₀, 0), .inr ⟨(v₀, 0), ⟨trivial, by norm_num⟩, rfl⟩⟩
  have hsep : ¬IsPreconnected σSᶜ := fun h => by
    obtain ⟨x, -, hx⟩ := h V₁ V₂ hV₁o hV₂o hcov
      (hne₁.mono fun x hx => ⟨hV₁σ hx, hx⟩) (hne₂.mono fun x hx => ⟨hV₂σ hx, hx⟩)
    exact disjoint_left.1 hV₁₂ hx.1 hx.2
  obtain ⟨f, hf, hfo, hfS⟩ := hN _ hcD hsep
  -- the open ball is one of the two sides
  set O := f '' {x | ‖(x : E3)‖ < 1}
  have hfr : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hrange : range f = O ∪ σS := by
    rw [show σS = f '' {x | ‖(x : E3)‖ = 1} from hfS.symm, ← image_union, ← image_univ]
    congr 1
    exact (eq_univ_of_forall fun x => (mem_closedBall_zero_iff.1 x.2).lt_or_eq).symm
  have hOσ : O ⊆ σSᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨y, hy, hyx⟩ := hfS.ge h
    rw [← hf.injective hyx] at hx
    exact hx.ne hy
  have hside : ∀ V, IsPreconnected V → V ⊆ σSᶜ → (V ∩ O).Nonempty → V ⊆ O := fun V hV hVσ hne =>
    hV.subset_left_of_subset_union hfo hfr.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (hrange ▸ mem_union_left _ hx))
      (fun x hx => (em (x ∈ range f)).imp
        (fun h => (hrange ▸ h : x ∈ O ∪ σS).resolve_right (hVσ hx)) id) hne
  by_cases hO₁ : (V₁ ∩ O).Nonempty
  · -- the ball would hold the sphere
    have h1 := hside V₁ hV₁c hV₁σ hO₁
    obtain ⟨h, hhe, hrh⟩ := exists_coordinates_of_ball hf hfo
    exact absurd (boundsBall_of_mapsTo_range hhe hc two_pos fun v t ht =>
      hrh ▸ h1 (.inr ⟨(v, t), ⟨trivial, abs_lt.1 ht⟩, rfl⟩)) hball
  -- the ball is the outside
  have hO₂ : O = V₂ := by
    have hO : O ⊆ V₂ := fun x hx => (hcov (hOσ hx)).resolve_left fun h => hO₁ ⟨x, h, hx⟩
    refine subset_antisymm hO (hside V₂ hV₂c hV₂σ ?_)
    obtain ⟨x, hx⟩ : O.Nonempty := ⟨_, mem_image_of_mem f
      (show ‖((⟨0, by simp⟩ : closedBall (0 : E3) 1) : E3)‖ < 1 by simp)⟩
    exact ⟨x, hO hx, hx⟩
  have hdiff : (D '' ball 0 1)ᶜ = (D '' closedBall 0 1)ᶜ ∪ D '' sphere 0 1 := by
    ext a
    constructor
    · intro ha
      refine or_iff_not_imp_left.2 fun h => ?_
      obtain ⟨y, hy, rfl⟩ := not_not.1 h
      exact ⟨y, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hy).eq_or_lt.resolve_right
        fun h => ha ⟨y, mem_ball_zero_iff.2 h, rfl⟩), rfl⟩
    · rintro (ha | ⟨y, hy, rfl⟩) ⟨x, hx, hxa⟩
      · exact ha ⟨x, ball_subset_closedBall hx, hxa⟩
      · rw [hD.injective hxa, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hy] at hx
        exact lt_irrefl _ hx
  have hsubZ : (D '' ball 0 1)ᶜ ⊆ Zᶜ := hdiff ▸ union_subset hVBZ hsphZ
  have himg : J '' (D '' ball 0 1)ᶜ = range f := by
    rw [hdiff, image_union, hrange, hO₂, hσS]
  exact nonempty_homeomorph_sphere_of_image_ball hD hJ.isEmbedding hsubZ hf himg (hfS.trans hσS)

end KneserMilnor
