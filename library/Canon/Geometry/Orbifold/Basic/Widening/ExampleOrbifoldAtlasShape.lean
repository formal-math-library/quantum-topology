import Canon.Geometry.Orbifold.Basic

open Set TopologicalSpace

namespace Orbifold.AtlasShape

/-- A nested pair without a map of charts: an orbifold atlas on the discrete space `Bool` with
charts `c, d` whose images satisfy `U_c ⊆ U_d`, compatible through charts of the atlas, and no
map of charts `c → d` over the identity. Here `c` is `Bool/{1, swap}` over the point `true` and
`d` is the model chart of `Bool`; the atlas also holds the restricted chart on `{true}`.
Catalogue: qt-def-orbifold-2. -/
theorem nested_compatible_without_hom :
    ∃ A : OrbifoldAtlas (continuousGroupoid Bool) Bool, ∃ c ∈ A.atlas, ∃ d ∈ A.atlas,
      range c.proj ⊆ range d.proj ∧ OrbifoldChart.Compatible A.atlas c d ∧
        IsEmpty (c.Hom id d) := by
  have hP : ∀ e : OpenPartialHomeomorph Bool Bool, e ∈ continuousGroupoid Bool :=
    fun _ => mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩
  let σ : (⊤ : Opens Bool) ≃ₜ (⊤ : Opens Bool) :=
    { toFun := fun b => ⟨!b.1, Opens.mem_top _⟩
      invFun := fun b => ⟨!b.1, Opens.mem_top _⟩
      left_inv := fun b => Subtype.ext (Bool.not_not b.1)
      right_inv := fun b => Subtype.ext (Bool.not_not b.1)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hσ : σ * σ = 1 := Homeomorph.ext fun b => Subtype.ext (Bool.not_not b.1)
  let G : Subgroup ((⊤ : Opens Bool) ≃ₜ (⊤ : Opens Bool)) :=
    { carrier := {1, σ}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hσ]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right hσ] }
  let V : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  let t : OrbifoldChart (continuousGroupoid Bool) Bool :=
    { source := ⊤
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.refl Bool, hP _, by simp,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let u : OrbifoldChart (continuousGroupoid Bool) Bool :=
    { source := V
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let c : OrbifoldChart (continuousGroupoid Bool) Bool :=
    { source := ⊤
      group := G
      finite_group := ((Set.finite_singleton σ).insert 1).to_subtype
      group_mem := fun g _ => ⟨(Homeomorph.Set.univ Bool).symm.trans
        (g.trans (Homeomorph.Set.univ Bool)) |>.toOpenPartialHomeomorph, hP _, by simp,
        fun _ => rfl⟩
      interior_fixedPoints := fun g hg hne => by
        rcases hg with rfl | rfl
        · exact absurd rfl hne
        · exact eq_empty_of_subset_empty (interior_subset.trans fun b hb =>
            Bool.not_ne_self b.1 (congrArg Subtype.val hb))
      proj := fun _ => true
      continuous_proj := continuous_const
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => by
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases x with ⟨a, ha⟩
        rcases y with ⟨b, hb⟩
        cases a <;> cases b
        exacts [⟨1, Or.inl rfl, rfl⟩, ⟨σ, Or.inr rfl, rfl⟩, ⟨σ, Or.inr rfl, rfl⟩,
          ⟨1, Or.inl rfl, rfl⟩] }
  have hut : Nonempty (u.Hom id t) := ⟨
    { toFun := fun x => ⟨x.1, Opens.mem_top _⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun _ => rfl }⟩
  have huc : Nonempty (u.Hom id c) := ⟨
    { toFun := fun x => ⟨x.1, Opens.mem_top _⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun x => by
        have hx : (x : Bool) = true := x.2
        exact hx.symm }⟩
  have huu : Nonempty (u.Hom id u) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have htt : Nonempty (t.Hom id t) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet (⊤ : Opens Bool) (⊤ : Opens Bool).isOpen, hP _, rfl,
        fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have hU : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid Bool) Bool)),
      Nonempty (u.Hom id d) := by
    rintro d (rfl | rfl | rfl)
    exacts [hut, huu, huc]
  let A : OrbifoldAtlas (continuousGroupoid Bool) Bool :=
    { atlas := {t, u, c}
      t2Space := inferInstance
      covers := fun x => ⟨t, Or.inl rfl, ⟨x, Opens.mem_top _⟩, rfl⟩
      compatible := fun d₁ h₁ d₂ h₂ x hx => by
        by_cases hxt : x = true
        · exact ⟨u, Or.inr (Or.inl rfl), ⟨⟨true, rfl⟩, hxt.symm⟩, hU d₁ h₁, hU d₂ h₂⟩
        · have key : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid Bool) Bool)),
              x ∈ range d.proj → d = t := by
            rintro d (rfl | rfl | rfl) ⟨y, hy⟩
            · rfl
            · have hy1 : (y : Bool) = true := y.2
              exact absurd (hy.symm.trans hy1) hxt
            · exact absurd hy.symm hxt
          obtain rfl := key d₁ h₁ hx.1
          obtain rfl := key d₂ h₂ hx.2
          exact ⟨t, Or.inl rfl, hx.1, htt, htt⟩ }
  refine ⟨A, c, Or.inr (Or.inr rfl), t, Or.inl rfl, ?_,
    A.compatible c (Or.inr (Or.inr rfl)) t (Or.inl rfl), ⟨fun f => ?_⟩⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨⟨true, Opens.mem_top _⟩, rfl⟩
  · obtain ⟨e, -, hes, hef⟩ := f.mem
    have h1 : ∀ x, (f.toFun x : Bool) = true := fun x => f.proj_apply x
    have hmem : ∀ b : Bool, b ∈ e.source := fun b => by
      rw [hes]
      exact Opens.mem_top b
    exact Bool.false_ne_true (e.injOn (hmem false) (hmem true)
      (((hef ⟨false, Opens.mem_top _⟩).trans (h1 _)).trans
        ((hef ⟨true, Opens.mem_top _⟩).trans (h1 _)).symm))

/-- Two readings of the part of the orbifold definition that says which charts belong to the
structure: on the one-chart orbifold `Bool` (model chart, trivial local group) the chart
`c = Bool/{1, swap}` over the point `true` is a chart of the structure in the sense of `IsChart`,
and some atlas holds both the model chart and `c`; but the set formed by adding `c` to the atlas
is not itself compatible: at `true` no chart of that set maps into both `c` and the model chart.
Catalogue: qt-def-orbifold-2. -/
theorem isChart_readings_part :
    ∃ (A : OrbifoldAtlas (continuousGroupoid Bool) Bool)
      (c : OrbifoldChart (continuousGroupoid Bool) Bool),
      A.IsChart c ∧
        (∃ A' : OrbifoldAtlas (continuousGroupoid Bool) Bool, A.atlas ⊆ A'.atlas ∧ c ∈ A'.atlas) ∧
        ¬ ∀ d ∈ A.atlas, OrbifoldChart.Compatible (insert c A.atlas) c d := by
  have hP : ∀ e : OpenPartialHomeomorph Bool Bool, e ∈ continuousGroupoid Bool :=
    fun _ => mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩
  let σ : (⊤ : Opens Bool) ≃ₜ (⊤ : Opens Bool) :=
    { toFun := fun b => ⟨!b.1, Opens.mem_top _⟩
      invFun := fun b => ⟨!b.1, Opens.mem_top _⟩
      left_inv := fun b => Subtype.ext (Bool.not_not b.1)
      right_inv := fun b => Subtype.ext (Bool.not_not b.1)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hσ : σ * σ = 1 := Homeomorph.ext fun b => Subtype.ext (Bool.not_not b.1)
  let G : Subgroup ((⊤ : Opens Bool) ≃ₜ (⊤ : Opens Bool)) :=
    { carrier := {1, σ}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hσ]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right hσ] }
  let V : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  let t : OrbifoldChart (continuousGroupoid Bool) Bool :=
    { source := ⊤
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.refl Bool, hP _, by simp,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let u : OrbifoldChart (continuousGroupoid Bool) Bool :=
    { source := V
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let c : OrbifoldChart (continuousGroupoid Bool) Bool :=
    { source := ⊤
      group := G
      finite_group := ((Set.finite_singleton σ).insert 1).to_subtype
      group_mem := fun g _ => ⟨(Homeomorph.Set.univ Bool).symm.trans
        (g.trans (Homeomorph.Set.univ Bool)) |>.toOpenPartialHomeomorph, hP _, by simp,
        fun _ => rfl⟩
      interior_fixedPoints := fun g hg hne => by
        rcases hg with rfl | rfl
        · exact absurd rfl hne
        · exact eq_empty_of_subset_empty (interior_subset.trans fun b hb =>
            Bool.not_ne_self b.1 (congrArg Subtype.val hb))
      proj := fun _ => true
      continuous_proj := continuous_const
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => by
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases x with ⟨a, ha⟩
        rcases y with ⟨b, hb⟩
        cases a <;> cases b
        exacts [⟨1, Or.inl rfl, rfl⟩, ⟨σ, Or.inr rfl, rfl⟩, ⟨σ, Or.inr rfl, rfl⟩,
          ⟨1, Or.inl rfl, rfl⟩] }
  have hut : Nonempty (u.Hom id t) := ⟨
    { toFun := fun x => ⟨x.1, Opens.mem_top _⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun _ => rfl }⟩
  have huc : Nonempty (u.Hom id c) := ⟨
    { toFun := fun x => ⟨x.1, Opens.mem_top _⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun x => by
        have hx : (x : Bool) = true := x.2
        exact hx.symm }⟩
  have huu : Nonempty (u.Hom id u) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have htt : Nonempty (t.Hom id t) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet (⊤ : Opens Bool) (⊤ : Opens Bool).isOpen, hP _, rfl,
        fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have hU : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid Bool) Bool)),
      Nonempty (u.Hom id d) := by
    rintro d (rfl | rfl | rfl)
    exacts [hut, huu, huc]
  let A' : OrbifoldAtlas (continuousGroupoid Bool) Bool :=
    { atlas := {t, u, c}
      t2Space := inferInstance
      covers := fun x => ⟨t, Or.inl rfl, ⟨x, Opens.mem_top _⟩, rfl⟩
      compatible := fun d₁ h₁ d₂ h₂ x hx => by
        by_cases hxt : x = true
        · exact ⟨u, Or.inr (Or.inl rfl), ⟨⟨true, rfl⟩, hxt.symm⟩, hU d₁ h₁, hU d₂ h₂⟩
        · have key : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid Bool) Bool)),
              x ∈ range d.proj → d = t := by
            rintro d (rfl | rfl | rfl) ⟨y, hy⟩
            · rfl
            · have hy1 : (y : Bool) = true := y.2
              exact absurd (hy.symm.trans hy1) hxt
            · exact absurd hy.symm hxt
          obtain rfl := key d₁ h₁ hx.1
          obtain rfl := key d₂ h₂ hx.2
          exact ⟨t, Or.inl rfl, hx.1, htt, htt⟩ }
  let A : OrbifoldAtlas (continuousGroupoid Bool) Bool :=
    { atlas := {t}
      t2Space := inferInstance
      covers := fun x => ⟨t, rfl, ⟨x, Opens.mem_top _⟩, rfl⟩
      compatible := by
        rintro d₁ rfl d₂ rfl x hx
        exact ⟨t, rfl, hx.1, htt, htt⟩ }
  refine ⟨A, c, ?_, ⟨A', ?_, Or.inr (Or.inr rfl)⟩, fun h => ?_⟩
  · rintro d rfl x ⟨⟨y, hy⟩, -⟩
    exact ⟨u, trivial, ⟨⟨true, rfl⟩, hy⟩, huc, hut⟩
  · rintro d rfl
    exact Or.inl rfl
  · obtain ⟨e, he, -, ⟨f⟩, ⟨g⟩⟩ := h t rfl true
      ⟨⟨⟨true, Opens.mem_top _⟩, rfl⟩, ⟨⟨true, Opens.mem_top _⟩, rfl⟩⟩
    rcases he with rfl | rfl
    · obtain ⟨e', -, hes, hef⟩ := g.mem
      have h1 : ∀ x, (g.toFun x : Bool) = true := fun x => g.proj_apply x
      have hmem : ∀ b : Bool, b ∈ e'.source := fun b => by
        rw [hes]
        exact Opens.mem_top b
      exact Bool.false_ne_true (e'.injOn (hmem false) (hmem true)
        (((hef ⟨false, Opens.mem_top _⟩).trans (h1 _)).trans
          ((hef ⟨true, Opens.mem_top _⟩).trans (h1 _)).symm))
    · have h2 : true = false := f.proj_apply ⟨false, Opens.mem_top _⟩
      exact Bool.noConfusion h2

/-- An atlas whose images are not closed under intersection: on the discrete four-point space
`Bool × Bool`, the charts with trivial local group on `Wa = {x ≠ (true, false)}`,
`Wb = {x ≠ (false, false)}` and on every point form an orbifold atlas, while the nonempty
intersection `Wa ∩ Wb` is the image of no chart of the atlas.
Catalogue: qt-def-orbifold-2. -/
theorem atlas_not_inter_closed :
    ∃ A : OrbifoldAtlas (continuousGroupoid (Bool × Bool)) (Bool × Bool),
      ∃ c ∈ A.atlas, ∃ d ∈ A.atlas, (range c.proj ∩ range d.proj).Nonempty ∧
        ¬ ∃ e ∈ A.atlas, range e.proj = range c.proj ∩ range d.proj := by
  have hP : ∀ e : OpenPartialHomeomorph (Bool × Bool) (Bool × Bool),
      e ∈ continuousGroupoid (Bool × Bool) :=
    fun _ => mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩
  let ch : Opens (Bool × Bool) →
      OrbifoldChart (continuousGroupoid (Bool × Bool)) (Bool × Bool) := fun W =>
    { source := W
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.ofSet W W.isOpen, hP _, rfl,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := fun _ _ => isOpen_discrete _
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  have hrange : ∀ W, range (ch W).proj = (W : Set (Bool × Bool)) := fun _ => Subtype.range_coe
  have hhom : ∀ W₁ W₂ : Opens (Bool × Bool), (W₁ : Set (Bool × Bool)) ⊆ W₂ →
      Nonempty ((ch W₁).Hom id (ch W₂)) := fun W₁ W₂ h => ⟨
    { toFun := fun x => ⟨x.1, h x.2⟩
      mem := ⟨OpenPartialHomeomorph.ofSet W₁ W₁.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun _ => rfl }⟩
  let pt : Bool × Bool → Opens (Bool × Bool) := fun x => ⟨{x}, isOpen_discrete _⟩
  let Wa : Opens (Bool × Bool) := ⟨{x | x ≠ (true, false)}, isOpen_discrete _⟩
  let Wb : Opens (Bool × Bool) := ⟨{x | x ≠ (false, false)}, isOpen_discrete _⟩
  let S : Set (OrbifoldChart (continuousGroupoid (Bool × Bool)) (Bool × Bool)) :=
    {ch Wa, ch Wb} ∪ range fun x => ch (pt x)
  have hS : ∀ d ∈ S, ∃ W, d = ch W := by
    rintro d ((rfl | rfl) | ⟨y, rfl⟩)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  let A : OrbifoldAtlas (continuousGroupoid (Bool × Bool)) (Bool × Bool) :=
    { atlas := S
      t2Space := inferInstance
      covers := fun x => ⟨ch (pt x), Or.inr ⟨x, rfl⟩, ⟨x, rfl⟩, rfl⟩
      compatible := fun d₁ h₁ d₂ h₂ x hx => by
        obtain ⟨W₁, rfl⟩ := hS d₁ h₁
        obtain ⟨W₂, rfl⟩ := hS d₂ h₂
        have hx1 : x ∈ (W₁ : Set (Bool × Bool)) := by
          obtain ⟨y, rfl⟩ := hx.1
          exact y.2
        have hx2 : x ∈ (W₂ : Set (Bool × Bool)) := by
          obtain ⟨y, rfl⟩ := hx.2
          exact y.2
        have hp : ∀ y, y ∈ ((pt x : Opens (Bool × Bool)) : Set (Bool × Bool)) → y = x :=
          fun _ hy => hy
        exact ⟨ch (pt x), Or.inr ⟨x, rfl⟩, ⟨⟨x, rfl⟩, rfl⟩,
          hhom _ _ fun y hy => (hp y hy).symm ▸ hx1,
          hhom _ _ fun y hy => (hp y hy).symm ▸ hx2⟩ }
  have hq : ((false, true) : Bool × Bool) ∈ (Wa : Set (Bool × Bool)) ∩ Wb :=
    ⟨show ((false, true) : Bool × Bool) ≠ (true, false) by decide,
      show ((false, true) : Bool × Bool) ≠ (false, false) by decide⟩
  have hs : ((true, true) : Bool × Bool) ∈ (Wa : Set (Bool × Bool)) ∩ Wb :=
    ⟨show ((true, true) : Bool × Bool) ≠ (true, false) by decide,
      show ((true, true) : Bool × Bool) ≠ (false, false) by decide⟩
  refine ⟨A, ch Wa, Or.inl (Or.inl rfl), ch Wb, Or.inl (Or.inr rfl), ?_, ?_⟩
  · rw [hrange, hrange]
    exact ⟨_, hq⟩
  · rintro ⟨e, he, hre⟩
    rcases he with (rfl | rfl) | ⟨y, rfl⟩
    · simp only [hrange] at hre
      have h1 := Set.ext_iff.1 hre (false, false)
      exact (h1.1 (show ((false, false) : Bool × Bool) ≠ (true, false) by decide)).2 rfl
    · simp only [hrange] at hre
      have h1 := Set.ext_iff.1 hre (true, false)
      exact (h1.1 (show ((true, false) : Bool × Bool) ≠ (false, false) by decide)).1 rfl
    · simp only [hrange] at hre
      have h2 : ((false, true) : Bool × Bool) = y := (Set.ext_iff.1 hre _).2 hq
      have h3 : ((true, true) : Bool × Bool) = y := (Set.ext_iff.1 hre _).2 hs
      exact absurd (h2.trans h3.symm) (by decide)

/-- A nested pair without a map of charts, on the line: an orbifold atlas on `ℝ`, modelled on
`ℝ` with continuous transitions, holding the model chart `d` (`Ũ = ℝ`, `Γ = 1`), the restricted
chart on `(0, ∞)` and the chart `c = (ℝ ∖ {0})/{±1}` over `(0, ∞)` (`π = |·|`, a free action).
Then `U_c ⊆ U_d`, `c` and `d` are compatible through charts of the atlas, and no map of charts
`c → d` over the identity exists (Thurston's clause would ask an injective `ℤ/2 ↪ 1`).
Catalogue: qt-def-orbifold-2. -/
theorem nested_compatible_without_hom_real :
    ∃ A : OrbifoldAtlas (continuousGroupoid ℝ) ℝ, ∃ c ∈ A.atlas, ∃ d ∈ A.atlas,
      range c.proj ⊆ range d.proj ∧ OrbifoldChart.Compatible A.atlas c d ∧
        IsEmpty (c.Hom id d) := by
  have hP : ∀ e : OpenPartialHomeomorph ℝ ℝ, e ∈ continuousGroupoid ℝ :=
    fun _ => mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩
  let W : Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let V : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  let σ : W ≃ₜ W :=
    { toFun := fun y => ⟨-y.1, show -(y : ℝ) ≠ 0 from neg_ne_zero.2 (show (y : ℝ) ≠ 0 from y.2)⟩
      invFun := fun y => ⟨-y.1, show -(y : ℝ) ≠ 0 from neg_ne_zero.2 (show (y : ℝ) ≠ 0 from y.2)⟩
      left_inv := fun y => Subtype.ext (neg_neg y.1)
      right_inv := fun y => Subtype.ext (neg_neg y.1)
      continuous_toFun := continuous_subtype_val.neg.subtype_mk _
      continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
  have hσ : σ * σ = 1 := Homeomorph.ext fun y => Subtype.ext (neg_neg y.1)
  let G : Subgroup (W ≃ₜ W) :=
    { carrier := {1, σ}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hσ]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right hσ] }
  let t : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
    { source := ⊤
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.refl ℝ, hP _, by simp,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := (⊤ : Opens ℝ).isOpen.isOpenMap_subtype_val
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let u : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
    { source := V
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := V.isOpen.isOpenMap_subtype_val
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let c : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
    { source := W
      group := G
      finite_group := ((Set.finite_singleton σ).insert 1).to_subtype
      group_mem := fun g hg => by
        rcases hg with rfl | rfl
        · exact ⟨OpenPartialHomeomorph.ofSet W W.isOpen, hP _, rfl, fun _ => rfl⟩
        · exact ⟨(Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen W W.isOpen, hP _,
            by simp, fun _ => rfl⟩
      interior_fixedPoints := fun g hg hne => by
        rcases hg with rfl | rfl
        · exact absurd rfl hne
        · refine eq_empty_of_subset_empty (interior_subset.trans fun y hy => ?_)
          have h0 : -(y : ℝ) = y := congrArg Subtype.val hy
          have hy0 : (y : ℝ) ≠ 0 := y.2
          exact hy0 (by linarith)
      proj := fun y => |(y : ℝ)|
      continuous_proj := continuous_abs.comp continuous_subtype_val
      isOpenMap_proj := fun U hU => by
        have hU' : IsOpen (Subtype.val '' U : Set ℝ) := W.isOpen.isOpenMap_subtype_val U hU
        have key : (fun y : W => |(y : ℝ)|) '' U =
            (Subtype.val '' U ∩ Ioi 0) ∪ (Neg.neg ⁻¹' (Subtype.val '' U ∩ Iio 0)) := by
          ext r
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hy0 : (y : ℝ) ≠ 0 := y.2
            rcases lt_or_gt_of_ne hy0 with h | h
            · right
              refine ⟨⟨y, hy, ?_⟩, ?_⟩
              · show (y : ℝ) = -|(y : ℝ)|
                rw [abs_of_neg h, neg_neg]
              · show -|(y : ℝ)| < 0
                rw [abs_of_neg h, neg_neg]
                exact h
            · left
              exact ⟨⟨y, hy, (abs_of_pos h).symm⟩, abs_pos.2 hy0⟩
          · rintro (⟨⟨y, hy, rfl⟩, hr⟩ | ⟨⟨y, hy, hyr⟩, hr⟩)
            · exact ⟨y, hy, abs_of_pos hr⟩
            · have hr' : -r < 0 := hr
              refine ⟨y, hy, ?_⟩
              show |(y : ℝ)| = r
              rw [hyr, abs_neg, abs_of_pos (by linarith)]
        have hopen : IsOpen
            ((Subtype.val '' U ∩ Ioi 0) ∪ (Neg.neg ⁻¹' (Subtype.val '' U ∩ Iio 0))) :=
          (hU'.inter isOpen_Ioi).union ((hU'.inter isOpen_Iio).preimage continuous_neg)
        rw [← key] at hopen
        exact hopen
      proj_eq_proj_iff := fun x y => by
        constructor
        · intro h
          rcases abs_eq_abs.1 h with h' | h'
          · exact ⟨1, Or.inl rfl, Subtype.ext h'⟩
          · exact ⟨σ, Or.inr rfl, Subtype.ext (show -(x : ℝ) = y by rw [h', neg_neg])⟩
        · rintro ⟨g, hg, rfl⟩
          rcases hg with rfl | rfl
          · rfl
          · exact (abs_neg (x : ℝ)).symm }
  have hut : Nonempty (u.Hom id t) := ⟨
    { toFun := fun x => ⟨x.1, Opens.mem_top _⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun _ => rfl }⟩
  have huc : Nonempty (u.Hom id c) := ⟨
    { toFun := fun x => ⟨x.1, show (x : ℝ) ≠ 0 from (show (0 : ℝ) < x from x.2).ne'⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun x => abs_of_pos (show (0 : ℝ) < x from x.2) }⟩
  have huu : Nonempty (u.Hom id u) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have htt : Nonempty (t.Hom id t) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet (⊤ : Opens ℝ) (⊤ : Opens ℝ).isOpen, hP _, rfl,
        fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have hU : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid ℝ) ℝ)),
      Nonempty (u.Hom id d) := by
    rintro d (rfl | rfl | rfl)
    exacts [hut, huu, huc]
  let A : OrbifoldAtlas (continuousGroupoid ℝ) ℝ :=
    { atlas := {t, u, c}
      t2Space := inferInstance
      covers := fun x => ⟨t, Or.inl rfl, ⟨x, Opens.mem_top _⟩, rfl⟩
      compatible := fun d₁ h₁ d₂ h₂ x hx => by
        by_cases hx0 : 0 < x
        · exact ⟨u, Or.inr (Or.inl rfl), ⟨⟨x, hx0⟩, rfl⟩, hU d₁ h₁, hU d₂ h₂⟩
        · have key : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid ℝ) ℝ)),
              x ∈ range d.proj → d = t := by
            rintro d (rfl | rfl | rfl) ⟨y, hy⟩
            · rfl
            · have hy1 : (0 : ℝ) < y := y.2
              have hy2 : (y : ℝ) = x := hy
              exact absurd (hy2 ▸ hy1) hx0
            · have hy1 : (y : ℝ) ≠ 0 := y.2
              have hy2 : |(y : ℝ)| = x := hy
              exact absurd (hy2 ▸ abs_pos.2 hy1) hx0
          obtain rfl := key d₁ h₁ hx.1
          obtain rfl := key d₂ h₂ hx.2
          exact ⟨t, Or.inl rfl, hx.1, htt, htt⟩ }
  refine ⟨A, c, Or.inr (Or.inr rfl), t, Or.inl rfl, ?_,
    A.compatible c (Or.inr (Or.inr rfl)) t (Or.inl rfl), ⟨fun f => ?_⟩⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨⟨_, Opens.mem_top _⟩, rfl⟩
  · obtain ⟨e, -, hes, hef⟩ := f.mem
    have h1 : ∀ x, (f.toFun x : ℝ) = |(x : ℝ)| := fun x => f.proj_apply x
    have hmem : ∀ b : ℝ, b ≠ 0 → b ∈ e.source := fun b hb => by
      rw [hes]
      exact hb
    have hone : (1 : ℝ) ∈ W := show (1 : ℝ) ≠ 0 from one_ne_zero
    have hneg : (-1 : ℝ) ∈ W := show (-1 : ℝ) ≠ 0 by norm_num
    have key := e.injOn (hmem 1 one_ne_zero) (hmem (-1) (by norm_num))
      (((hef ⟨1, hone⟩).trans ((h1 _).trans (by norm_num : |(1 : ℝ)| = |(-1 : ℝ)|))).trans
        ((hef ⟨-1, hneg⟩).trans (h1 _)).symm)
    norm_num at key

/-- Two readings of the part of the orbifold definition that says which charts belong to the
structure, on the line: for the one-chart orbifold `ℝ` (model chart, trivial local group) the
chart `c = (ℝ ∖ {0})/{±1}` over `(0, ∞)` is a chart of the structure in the sense of `IsChart`,
and some atlas holds both the model chart and `c`; but the set formed by adding `c` to the atlas
is not itself compatible: at `1` no chart of that set maps into both `c` and the model chart.
Catalogue: qt-def-orbifold-2. -/
theorem isChart_readings_part_real :
    ∃ (A : OrbifoldAtlas (continuousGroupoid ℝ) ℝ) (c : OrbifoldChart (continuousGroupoid ℝ) ℝ),
      A.IsChart c ∧
        (∃ A' : OrbifoldAtlas (continuousGroupoid ℝ) ℝ, A.atlas ⊆ A'.atlas ∧ c ∈ A'.atlas) ∧
        ¬ ∀ d ∈ A.atlas, OrbifoldChart.Compatible (insert c A.atlas) c d := by
  have hP : ∀ e : OpenPartialHomeomorph ℝ ℝ, e ∈ continuousGroupoid ℝ :=
    fun _ => mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩
  let W : Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let V : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  let σ : W ≃ₜ W :=
    { toFun := fun y => ⟨-y.1, show -(y : ℝ) ≠ 0 from neg_ne_zero.2 (show (y : ℝ) ≠ 0 from y.2)⟩
      invFun := fun y => ⟨-y.1, show -(y : ℝ) ≠ 0 from neg_ne_zero.2 (show (y : ℝ) ≠ 0 from y.2)⟩
      left_inv := fun y => Subtype.ext (neg_neg y.1)
      right_inv := fun y => Subtype.ext (neg_neg y.1)
      continuous_toFun := continuous_subtype_val.neg.subtype_mk _
      continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
  have hσ : σ * σ = 1 := Homeomorph.ext fun y => Subtype.ext (neg_neg y.1)
  let G : Subgroup (W ≃ₜ W) :=
    { carrier := {1, σ}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hσ]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right hσ] }
  let t : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
    { source := ⊤
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.refl ℝ, hP _, by simp,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := (⊤ : Opens ℝ).isOpen.isOpenMap_subtype_val
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let u : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
    { source := V
      group := ⊥
      finite_group := inferInstance
      group_mem := fun g hg => ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl,
        fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
      interior_fixedPoints := fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne
      proj := Subtype.val
      continuous_proj := continuous_subtype_val
      isOpenMap_proj := V.isOpen.isOpenMap_subtype_val
      proj_eq_proj_iff := fun x y => ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext h⟩,
        fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩ }
  let c : OrbifoldChart (continuousGroupoid ℝ) ℝ :=
    { source := W
      group := G
      finite_group := ((Set.finite_singleton σ).insert 1).to_subtype
      group_mem := fun g hg => by
        rcases hg with rfl | rfl
        · exact ⟨OpenPartialHomeomorph.ofSet W W.isOpen, hP _, rfl, fun _ => rfl⟩
        · exact ⟨(Homeomorph.neg ℝ).toOpenPartialHomeomorph.restrOpen W W.isOpen, hP _,
            by simp, fun _ => rfl⟩
      interior_fixedPoints := fun g hg hne => by
        rcases hg with rfl | rfl
        · exact absurd rfl hne
        · refine eq_empty_of_subset_empty (interior_subset.trans fun y hy => ?_)
          have h0 : -(y : ℝ) = y := congrArg Subtype.val hy
          have hy0 : (y : ℝ) ≠ 0 := y.2
          exact hy0 (by linarith)
      proj := fun y => |(y : ℝ)|
      continuous_proj := continuous_abs.comp continuous_subtype_val
      isOpenMap_proj := fun U hU => by
        have hU' : IsOpen (Subtype.val '' U : Set ℝ) := W.isOpen.isOpenMap_subtype_val U hU
        have key : (fun y : W => |(y : ℝ)|) '' U =
            (Subtype.val '' U ∩ Ioi 0) ∪ (Neg.neg ⁻¹' (Subtype.val '' U ∩ Iio 0)) := by
          ext r
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hy0 : (y : ℝ) ≠ 0 := y.2
            rcases lt_or_gt_of_ne hy0 with h | h
            · right
              refine ⟨⟨y, hy, ?_⟩, ?_⟩
              · show (y : ℝ) = -|(y : ℝ)|
                rw [abs_of_neg h, neg_neg]
              · show -|(y : ℝ)| < 0
                rw [abs_of_neg h, neg_neg]
                exact h
            · left
              exact ⟨⟨y, hy, (abs_of_pos h).symm⟩, abs_pos.2 hy0⟩
          · rintro (⟨⟨y, hy, rfl⟩, hr⟩ | ⟨⟨y, hy, hyr⟩, hr⟩)
            · exact ⟨y, hy, abs_of_pos hr⟩
            · have hr' : -r < 0 := hr
              refine ⟨y, hy, ?_⟩
              show |(y : ℝ)| = r
              rw [hyr, abs_neg, abs_of_pos (by linarith)]
        have hopen : IsOpen
            ((Subtype.val '' U ∩ Ioi 0) ∪ (Neg.neg ⁻¹' (Subtype.val '' U ∩ Iio 0))) :=
          (hU'.inter isOpen_Ioi).union ((hU'.inter isOpen_Iio).preimage continuous_neg)
        rw [← key] at hopen
        exact hopen
      proj_eq_proj_iff := fun x y => by
        constructor
        · intro h
          rcases abs_eq_abs.1 h with h' | h'
          · exact ⟨1, Or.inl rfl, Subtype.ext h'⟩
          · exact ⟨σ, Or.inr rfl, Subtype.ext (show -(x : ℝ) = y by rw [h', neg_neg])⟩
        · rintro ⟨g, hg, rfl⟩
          rcases hg with rfl | rfl
          · rfl
          · exact (abs_neg (x : ℝ)).symm }
  have hut : Nonempty (u.Hom id t) := ⟨
    { toFun := fun x => ⟨x.1, Opens.mem_top _⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun _ => rfl }⟩
  have huc : Nonempty (u.Hom id c) := ⟨
    { toFun := fun x => ⟨x.1, show (x : ℝ) ≠ 0 from (show (0 : ℝ) < x from x.2).ne'⟩
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := 1
      map_apply := fun g x => by rw [Subgroup.mem_bot.1 g.2]; rfl
      proj_apply := fun x => abs_of_pos (show (0 : ℝ) < x from x.2) }⟩
  have huu : Nonempty (u.Hom id u) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, hP _, rfl, fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have htt : Nonempty (t.Hom id t) := ⟨
    { toFun := id
      mem := ⟨OpenPartialHomeomorph.ofSet (⊤ : Opens ℝ) (⊤ : Opens ℝ).isOpen, hP _, rfl,
        fun _ => rfl⟩
      hom := MonoidHom.id _
      map_apply := fun _ _ => rfl
      proj_apply := fun _ => rfl }⟩
  have hU : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid ℝ) ℝ)),
      Nonempty (u.Hom id d) := by
    rintro d (rfl | rfl | rfl)
    exacts [hut, huu, huc]
  let A' : OrbifoldAtlas (continuousGroupoid ℝ) ℝ :=
    { atlas := {t, u, c}
      t2Space := inferInstance
      covers := fun x => ⟨t, Or.inl rfl, ⟨x, Opens.mem_top _⟩, rfl⟩
      compatible := fun d₁ h₁ d₂ h₂ x hx => by
        by_cases hx0 : 0 < x
        · exact ⟨u, Or.inr (Or.inl rfl), ⟨⟨x, hx0⟩, rfl⟩, hU d₁ h₁, hU d₂ h₂⟩
        · have key : ∀ d ∈ ({t, u, c} : Set (OrbifoldChart (continuousGroupoid ℝ) ℝ)),
              x ∈ range d.proj → d = t := by
            rintro d (rfl | rfl | rfl) ⟨y, hy⟩
            · rfl
            · have hy1 : (0 : ℝ) < y := y.2
              have hy2 : (y : ℝ) = x := hy
              exact absurd (hy2 ▸ hy1) hx0
            · have hy1 : (y : ℝ) ≠ 0 := y.2
              have hy2 : |(y : ℝ)| = x := hy
              exact absurd (hy2 ▸ abs_pos.2 hy1) hx0
          obtain rfl := key d₁ h₁ hx.1
          obtain rfl := key d₂ h₂ hx.2
          exact ⟨t, Or.inl rfl, hx.1, htt, htt⟩ }
  let A : OrbifoldAtlas (continuousGroupoid ℝ) ℝ :=
    { atlas := {t}
      t2Space := inferInstance
      covers := fun x => ⟨t, rfl, ⟨x, Opens.mem_top _⟩, rfl⟩
      compatible := by
        rintro d₁ rfl d₂ rfl x hx
        exact ⟨t, rfl, hx.1, htt, htt⟩ }
  have hone : (1 : ℝ) ∈ W := show (1 : ℝ) ≠ 0 from one_ne_zero
  refine ⟨A, c, ?_, ⟨A', ?_, Or.inr (Or.inr rfl)⟩, fun h => ?_⟩
  · rintro d rfl x ⟨⟨y, hy⟩, -⟩
    have hy1 : (y : ℝ) ≠ 0 := y.2
    have hy2 : |(y : ℝ)| = x := hy
    have hx0 : 0 < x := hy2 ▸ abs_pos.2 hy1
    exact ⟨u, trivial, ⟨⟨x, hx0⟩, rfl⟩, huc, hut⟩
  · rintro d rfl
    exact Or.inl rfl
  · obtain ⟨e, he, -, ⟨f⟩, ⟨g⟩⟩ := h t rfl 1
      ⟨⟨⟨1, hone⟩, abs_one⟩, ⟨⟨1, Opens.mem_top _⟩, rfl⟩⟩
    rcases he with rfl | rfl
    · obtain ⟨e', -, hes, hef⟩ := g.mem
      have h1 : ∀ x, (g.toFun x : ℝ) = |(x : ℝ)| := fun x => g.proj_apply x
      have hmem : ∀ b : ℝ, b ≠ 0 → b ∈ e'.source := fun b hb => by
        rw [hes]
        exact hb
      have hneg : (-1 : ℝ) ∈ W := show (-1 : ℝ) ≠ 0 by norm_num
      have key := e'.injOn (hmem 1 one_ne_zero) (hmem (-1) (by norm_num))
        (((hef ⟨1, hone⟩).trans ((h1 _).trans (by norm_num : |(1 : ℝ)| = |(-1 : ℝ)|))).trans
          ((hef ⟨-1, hneg⟩).trans (h1 _)).symm)
      norm_num at key
    · have h2 : |((f.toFun ⟨-1, Opens.mem_top _⟩ : W) : ℝ)| = -1 :=
        f.proj_apply ⟨-1, Opens.mem_top _⟩
      linarith [abs_nonneg ((f.toFun ⟨-1, Opens.mem_top _⟩ : W) : ℝ)]

end Orbifold.AtlasShape
