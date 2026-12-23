import Canon.Geometry.Orbifold.Basic

namespace Orbifold.Widening

open Set TopologicalSpace

/-- Every open partial homeomorphism of `Bool` lies in `continuousGroupoid Bool`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem mem_continuousGroupoid_bool (e : OpenPartialHomeomorph Bool Bool) :
    e ∈ continuousGroupoid Bool :=
  mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩

/-- The swap `b ↦ !b` of `Ũ = Bool` (the whole model space, as an open set).
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def swapTop : (⊤ : Opens Bool) ≃ₜ (⊤ : Opens Bool) where
  toFun b := ⟨!b.1, Opens.mem_top _⟩
  invFun b := ⟨!b.1, Opens.mem_top _⟩
  left_inv b := Subtype.ext (Bool.not_not b.1)
  right_inv b := Subtype.ext (Bool.not_not b.1)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The swap is an involution.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem swapTop_mul : swapTop * swapTop = 1 :=
  Homeomorph.ext fun b => Subtype.ext (Bool.not_not b.1)

/-- The swap is not the identity.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem swapTop_ne_one : swapTop ≠ 1 := fun h => by
  have := congrArg Subtype.val (DFunLike.congr_fun h (⟨true, Opens.mem_top _⟩ : (⊤ : Opens Bool)))
  simp [swapTop] at this

/-- The local group `{1, swap} ≅ ℤ/2` of homeomorphisms of `Ũ = Bool`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def swapGroup : Subgroup ((⊤ : Opens Bool) ≃ₜ (⊤ : Opens Bool)) where
  carrier := {1, swapTop}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [swapTop_mul]
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right swapTop_mul]

/-- The chart `Bool/{1, swap} ≅ pt`, modelled on the discrete space `Bool` (not on `ℝⁿ`), with
the local group `ℤ/2` acting freely.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def boolChart : OrbifoldChart (continuousGroupoid Bool) Unit where
  source := ⊤
  group := swapGroup
  finite_group := ((Set.finite_singleton swapTop).insert 1).to_subtype
  group_mem g _ := ⟨(Homeomorph.Set.univ Bool).symm.trans (g.trans (Homeomorph.Set.univ Bool))
    |>.toOpenPartialHomeomorph, mem_continuousGroupoid_bool _, by simp, fun _ => rfl⟩
  interior_fixedPoints g hg hne := by
    rcases hg with rfl | rfl
    · exact absurd rfl hne
    · exact eq_empty_of_subset_empty (interior_subset.trans fun b hb =>
        Bool.not_ne_self b.1 (congrArg Subtype.val hb))
  proj _ := ()
  continuous_proj := continuous_const
  isOpenMap_proj _ _ := isOpen_discrete _
  proj_eq_proj_iff x y := by
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases x with ⟨a, ha⟩
    rcases y with ⟨b, hb⟩
    cases a <;> cases b
    exacts [⟨1, Or.inl rfl, rfl⟩, ⟨swapTop, Or.inr rfl, rfl⟩, ⟨swapTop, Or.inr rfl, rfl⟩,
      ⟨1, Or.inl rfl, rfl⟩]

/-- The identity map of charts of `boolChart` over `id`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def boolChartHomSelf : boolChart.Hom id boolChart where
  toFun := id
  mem := ⟨OpenPartialHomeomorph.refl Bool, mem_continuousGroupoid_bool _, by simp [boolChart],
    fun _ => rfl⟩
  hom := MonoidHom.id _
  map_apply _ _ := rfl
  proj_apply _ := rfl

/-- The one-chart orbifold atlas `{Bool/{1, swap}}` on a point, modelled on `Bool`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def boolAtlas : OrbifoldAtlas (continuousGroupoid Bool) Unit where
  atlas := {boolChart}
  t2Space := inferInstance
  covers _ := ⟨boolChart, rfl, ⟨⟨true, Opens.mem_top _⟩, rfl⟩⟩
  compatible c hc d hd := by
    rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hd]
    rintro x hx
    exact ⟨boolChart, rfl, hx.1, ⟨boolChartHomSelf⟩, ⟨boolChartHomSelf⟩⟩

/-- Fact (1), not degenerate: the chart's local group is not trivial (it holds the swap).
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem boolChart_group_ne_bot : boolChart.group ≠ ⊥ := fun h =>
  swapTop_ne_one (Subgroup.mem_bot.1 (h ▸ (Or.inr rfl : swapTop ∈ swapGroup)))

/-- Fact (1): the chart lies in the atlas and is a chart of its structure.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem boolAtlas_isChart : boolChart ∈ boolAtlas.atlas ∧ boolAtlas.IsChart boolChart :=
  ⟨rfl, fun d hd x hx =>
    let ⟨e, _, h⟩ := boolAtlas.compatible boolChart rfl d hd x hx
    ⟨e, trivial, h⟩⟩

/-- Fact (2), the dropped assumption negated at this instance: the chart's `Ũ = Bool` is
homeomorphic to no open subset of any `ℝⁿ` (Thurston: `Γᵢ` acts on an open subset `Ũᵢ` of
`ℝⁿ`). For `n = 0`, `ℝ⁰` is a point; for `n ≥ 1`, no point of `ℝⁿ` is isolated, while each
point of `Bool` is.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem boolChart_source_not_open_in_euclidean (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) :
    IsEmpty (boolChart.source ≃ₜ V) := by
  refine ⟨fun h => ?_⟩
  have hne : h ⟨true, Opens.mem_top _⟩ ≠ h ⟨false, Opens.mem_top _⟩ := fun e => by
    simpa using congrArg Subtype.val (h.injective e)
  rcases n with _ | k
  · exact hne (Subtype.ext (Subsingleton.elim _ _))
  · have hV : IsOpen ({(h ⟨true, Opens.mem_top _⟩ : EuclideanSpace ℝ (Fin (k + 1)))} :
        Set (EuclideanSpace ℝ (Fin (k + 1)))) := by
      have h1 : IsOpen (h '' {⟨true, Opens.mem_top _⟩}) := h.isOpenMap _ (isOpen_discrete _)
      have h2 := V.isOpen.isOpenMap_subtype_val _ h1
      rwa [image_singleton, image_singleton] at h2
    have : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) :=
      ⟨⟨EuclideanSpace.single 0 1, 0, fun h0 =>
        one_ne_zero ((PiLp.single_eq_zero_iff 2 0).1 h0)⟩⟩
    have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin (k + 1)))
      (h ⟨true, Opens.mem_top _⟩ : EuclideanSpace ℝ (Fin (k + 1)))
    exact not_isOpen_singleton _ hV

/-- Fact (2) at the level of the model space: `Bool` is homeomorphic to no `ℝⁿ`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem bool_not_homeomorph_euclidean (n : ℕ) : IsEmpty (Bool ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  ⟨fun h => (boolChart_source_not_open_in_euclidean n ⊤).false
    (((Homeomorph.Set.univ Bool).trans h).trans (Homeomorph.Set.univ _).symm)⟩

/-- The printed case back: Thurston's `n`-orbifold is the atlas structure at the model
`H = ℝⁿ` with `P = continuousGroupoid ℝⁿ`; the covering stays the local form (`gapAtlas`).
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem orbifold_eq_atlas (n : ℕ) (X : Type) [TopologicalSpace X] :
    Orbifold n X = OrbifoldAtlas (continuousGroupoid (EuclideanSpace ℝ (Fin n))) X :=
  rfl

/-- The restriction of the model chart of `H` to an open `V ⊆ H`: `Ũ = V`, `Γ = 1`, `π` the
inclusion.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def chartOn {H : Type} [TopologicalSpace H] (V : Opens H) :
    OrbifoldChart (continuousGroupoid H) H where
  source := V
  group := ⊥
  finite_group := inferInstance
  group_mem g hg := ⟨OpenPartialHomeomorph.ofSet V V.isOpen,
    mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl,
    fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
  interior_fixedPoints g hg hne := absurd (Subgroup.mem_bot.1 hg) hne
  proj := Subtype.val
  continuous_proj := continuous_subtype_val
  isOpenMap_proj := V.isOpen.isOpenMap_subtype_val
  proj_eq_proj_iff x y := ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
    fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩

/-- The image of `chartOn V` is `V`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem range_chartOn {H : Type} [TopologicalSpace H] (V : Opens H) :
    range (chartOn V).proj = V :=
  Subtype.range_coe

/-- The inclusion `chartOn U → chartOn V` over `id`, for `U ⊆ V`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def chartOnHom {H : Type} [TopologicalSpace H] {U V : Opens H} (hUV : U ≤ V) :
    (chartOn U).Hom id (chartOn V) where
  toFun x := ⟨x, hUV x.2⟩
  mem := ⟨OpenPartialHomeomorph.ofSet U U.isOpen,
    mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  hom := 1
  map_apply g x := by
    rw [Subgroup.mem_bot.1 g.2]
    rfl
  proj_apply _ := rfl

/-- The open set `A = ℝ¹ \ {0}`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def openA : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The open set `B = ℝ¹ \ {e₀}`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def openB : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{EuclideanSpace.single 0 1}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Points `t • e₀` of `ℝ¹` are distinct for distinct `t`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem single_ne {s t : ℝ} (h : s ≠ t) :
    (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 t :=
  fun e => h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) e)

/-- Every point `x` of an open `T ⊆ ℝ¹` lies in an open `U ⊆ T` other than `A ∩ B`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem exists_ne_inf (T : Opens (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1))
    (hx : x ∈ T) : ∃ U : Opens (EuclideanSpace ℝ (Fin 1)), U ≠ openA ⊓ openB ∧ x ∈ U ∧ U ≤ T := by
  by_cases hT : T = openA ⊓ openB
  · have mem : ∀ t : ℝ, t ≠ 0 → t ≠ 1 →
        (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) ∈ openA ⊓ openB := fun t h0 h1 =>
      ⟨fun e => h0 ((PiLp.single_eq_zero_iff 2 0).1 e), single_ne h1⟩
    obtain ⟨y, hyT, hyx⟩ : ∃ y ∈ T, y ≠ x := by
      by_cases h2 : x = EuclideanSpace.single 0 2
      · exact ⟨_, hT ▸ mem 3 (by norm_num) (by norm_num), h2 ▸ single_ne (by norm_num)⟩
      · exact ⟨_, hT ▸ mem 2 (by norm_num) (by norm_num), Ne.symm h2⟩
    refine ⟨⟨T \ {y}, T.isOpen.sdiff isClosed_singleton⟩, fun e => ?_, ⟨hx, Ne.symm hyx⟩,
      fun z hz => hz.1⟩
    have : y ∈ (T : Set (EuclideanSpace ℝ (Fin 1))) \ {y} := by
      change y ∈ ((⟨T \ {y}, T.isOpen.sdiff isClosed_singleton⟩ :
        Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))
      rw [e, ← hT]
      exact hyT
    exact this.2 rfl
  · exact ⟨T, hT, hx, le_rfl⟩

/-- The one-dimensional orbifold `ℝ¹` (trivial local groups) whose atlas is the set of
restrictions `chartOn U` of the model chart to every open `U` other than `A ∩ B`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
def gapAtlas : Orbifold 1 (EuclideanSpace ℝ (Fin 1)) where
  atlas := {c | ∃ U : Opens (EuclideanSpace ℝ (Fin 1)), U ≠ openA ⊓ openB ∧ c = chartOn U}
  t2Space := inferInstance
  covers x := by
    obtain ⟨U, hU, hxU, -⟩ := exists_ne_inf ⊤ x trivial
    exact ⟨chartOn U, ⟨U, hU, rfl⟩, (range_chartOn U).symm ▸ hxU⟩
  compatible := by
    rintro _ ⟨V, -, rfl⟩ _ ⟨W, -, rfl⟩ x ⟨hxV, hxW⟩
    rw [range_chartOn] at hxV hxW
    obtain ⟨U, hU, hxU, hUVW⟩ := exists_ne_inf (V ⊓ W) x ⟨hxV, hxW⟩
    exact ⟨chartOn U, ⟨U, hU, rfl⟩, (range_chartOn U).symm ▸ hxU,
      ⟨chartOnHom (hUVW.trans inf_le_left)⟩, ⟨chartOnHom (hUVW.trans inf_le_right)⟩⟩

/-- Fact (1): the charts on `A` and on `B`, which overlap, lie in the atlas of `gapAtlas`, an
`Orbifold 1` (the print's model `ℝ¹` and groupoid), and are compatible through it.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem gapAtlas_mem_A_B : chartOn openA ∈ gapAtlas.atlas ∧ chartOn openB ∈ gapAtlas.atlas ∧
    (range (chartOn openA).proj ∩ range (chartOn openB).proj).Nonempty ∧
    OrbifoldChart.Compatible gapAtlas.atlas (chartOn openA) (chartOn openB) := by
  have hA : openA ≠ openA ⊓ openB := fun e => by
    have : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈ openA ⊓ openB :=
      e ▸ (fun h => one_ne_zero ((PiLp.single_eq_zero_iff 2 0).1 h) : _ ∈ openA)
    exact this.2 rfl
  have hB : openB ≠ openA ⊓ openB := fun e => by
    have : (0 : EuclideanSpace ℝ (Fin 1)) ∈ openA ⊓ openB :=
      e ▸ (fun h => one_ne_zero ((PiLp.single_eq_zero_iff 2 0).1 h.symm) : _ ∈ openB)
    exact this.1 rfl
  have hA' : chartOn openA ∈ gapAtlas.atlas := ⟨openA, hA, rfl⟩
  have hB' : chartOn openB ∈ gapAtlas.atlas := ⟨openB, hB, rfl⟩
  refine ⟨hA', hB', ⟨EuclideanSpace.single 0 2, ?_⟩, gapAtlas.compatible _ hA' _ hB'⟩
  rw [range_chartOn, range_chartOn]
  exact ⟨fun e => two_ne_zero ((PiLp.single_eq_zero_iff 2 0).1 e), single_ne (by norm_num)⟩

/-- Fact (2), the dropped assumption negated at this instance: the images of the charts of
`gapAtlas` are not closed under finite intersections (Thurston: `X_O` has a covering by open
sets `{U_i}` closed under finite intersections): no atlas chart has image `A ∩ B`.
See more: Thurston, The geometry and topology of three-manifolds, §13.2, unnumbered (formal
definition of orbifold), p. 300.
Catalogue: qt-def-orbifold-2. -/
theorem gapAtlas_not_inter_closed : ¬ ∀ c ∈ gapAtlas.atlas, ∀ d ∈ gapAtlas.atlas,
    ∃ e ∈ gapAtlas.atlas, range e.proj = range c.proj ∩ range d.proj := by
  intro h
  obtain ⟨hA, hB, -, -⟩ := gapAtlas_mem_A_B
  obtain ⟨_, ⟨U, hU, rfl⟩, he⟩ := h _ hA _ hB
  rw [range_chartOn, range_chartOn, range_chartOn] at he
  exact hU (SetLike.coe_injective (he.trans (Opens.coe_inf openA openB).symm))

end Orbifold.Widening
