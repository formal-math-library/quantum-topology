import Canon.AlgebraicGeometry.Spectral.MappingSpace

/-!
# Maps to a relative mapping space

Let `X`, `Y : C ⟶ M` be functors and `f : T ⟶ C`.  A lift of `f` to the relative mapping space
of `X` and `Y` is the same as a transformation from `X` to `Y` on the arrows of `C` that start in
`T`.

## Main definitions

* `ComplementaryLemmas.RelativeMappingSpace.arrowsFrom f`: the arrows of `C` that start in `T`.
* `ComplementaryLemmas.RelativeMappingSpace.transformation l`: the transformation of a lift `l`.
* `ComplementaryLemmas.RelativeMappingSpace.ofTransformation θ`: the lift of a transformation `θ`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.RelativeMappingSpace

variable {C M T T' : SSet.{u}}

/-- The arrows of `C` that start in `T`, for `f : T ⟶ C`: the pairs of a simplex of `T` and a
map `Δᵏ × Δ¹ ⟶ C` that begins with its image. -/
def arrowsFrom (f : T ⟶ C) : SSet.{u} where
  obj k := {p : T.obj k × (stdSimplex.obj k.unop ⊗ Δ[1] ⟶ C) //
    ι₀ ≫ p.2 = SSet.yonedaEquiv.symm (f.app _ p.1)}
  map b := ↾fun p ↦ ⟨(T.map b p.1.1, (SSet.stdSimplex.{u}).map b.unop ▷ Δ[1] ≫ p.1.2), by
    rw [ι₀_comp_assoc, p.2, yonedaEquiv_symm_naturality_left, NatTrans.naturality_apply]; rfl⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext
    (Functor.map_id_apply T k p.1.1) (by
      refine (congrArg (· ▷ Δ[1] ≫ p.1.2) ((SSet.stdSimplex.{u}).map_id k.unop)).trans ?_
      exact (congrArg (· ≫ p.1.2) (id_whiskerRight _ _)).trans (Category.id_comp _)))
  map_comp a b := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext
    (Functor.map_comp_apply T a b p.1.1) (by
      refine (congrArg (· ▷ Δ[1] ≫ p.1.2) ((SSet.stdSimplex.{u}).map_comp b.unop a.unop)).trans ?_
      exact (congrArg (· ≫ p.1.2) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)))

/-- The simplex of `T` at which an arrow starts. -/
def arrowsFrom.start (f : T ⟶ C) : arrowsFrom f ⟶ T where
  app _ := ↾fun p ↦ p.1.1

/-- The end of an arrow. -/
def arrowsFrom.target (f : T ⟶ C) : arrowsFrom f ⟶ C where
  app _ := ↾fun p ↦ SSet.yonedaEquiv (ι₁ ≫ p.1.2)
  naturality k j b := ConcreteCategory.hom_ext _ _ fun p ↦ by
    change SSet.yonedaEquiv (ι₁ ≫ (SSet.stdSimplex.{u}).map b.unop ▷ Δ[1] ≫ p.1.2) =
      C.map b (SSet.yonedaEquiv (ι₁ ≫ p.1.2))
    rw [ι₁_comp_assoc]
    exact (SSet.yonedaEquiv_naturality b.unop _).symm

/-- Arrows are carried along a map of the sources. -/
def arrowsFrom.map (g : T' ⟶ T) (f : T ⟶ C) : arrowsFrom (g ≫ f) ⟶ arrowsFrom f where
  app _ := ↾fun p ↦ ⟨(g.app _ p.1.1, p.1.2), p.2⟩
  naturality k j b := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact NatTrans.naturality_apply g b p.1.1

variable {X Y : C ⟶ M}

/-- A point of the relative mapping space has a value on each arrow that starts at it. -/
theorem isSome_of_mem {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) {k : SimplexCategoryᵒᵖ}
    (p : (arrowsFrom f).obj k) : ((l.app _ p.1.1).1.2 k.unop (𝟙 _) p.1.2).isSome := by
  refine ((l.app _ p.1.1).2.1 _ _ _).2 (p.2.trans ?_)
  subst hl
  refine ((congrArg (· ≫ (l.app _ p.1.1).1.1) ((SSet.stdSimplex.{u}).map_id k.unop)).trans
    (Category.id_comp _) |>.trans ?_).symm
  exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm

/-- The value of a lift at an arrow: a homotopy between the values of the two functors. -/
def component {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) {k : SimplexCategoryᵒᵖ}
    (p : (arrowsFrom f).obj k) : SSet.stdSimplex.obj k.unop ⊗ Δ[1] ⟶ M :=
  ((l.app _ p.1.1).1.2 k.unop (𝟙 _) p.1.2).get (isSome_of_mem hl p)

theorem component_eq_some {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) {k : SimplexCategoryᵒᵖ}
    (p : (arrowsFrom f).obj k) :
    (l.app _ p.1.1).1.2 k.unop (𝟙 _) p.1.2 = some (component hl p) :=
  (Option.some_get _).symm

/-- The values of a lift are natural. -/
theorem component_map {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) {k j : SimplexCategoryᵒᵖ} (b : k ⟶ j)
    (p : (arrowsFrom f).obj k) :
    component hl ((arrowsFrom f).map b p) =
      (SSet.stdSimplex.{u}).map b.unop ▷ Δ[1] ≫ component hl p := by
  refine Option.some.inj ((component_eq_some hl _).symm.trans ?_)
  refine Eq.trans ?_ ((l.app _ p.1.1).2.2.1 _ _ b.unop _ _ _ (component_eq_some hl p))
  change (l.app _ (T.map b p.1.1)).1.2 j.unop (𝟙 _) _ = _
  rw [NatTrans.naturality_apply]
  change (l.app _ p.1.1).1.2 j.unop (𝟙 _ ≫ b.unop) _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- The transformation of a lift to the relative mapping space, on the arrows that start in the
source of the lift. -/
def transformation {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) : arrowsFrom f ⊗ Δ[1] ⟶ M where
  app k := ↾fun q ↦ (component hl q.1).app k (SSet.yonedaEquiv (𝟙 _), q.2)
  naturality k j b := ConcreteCategory.hom_ext _ _ fun q ↦ by
    change (component hl ((arrowsFrom f).map b q.1)).app j
      (SSet.yonedaEquiv (𝟙 _), (Δ[1] : SSet.{u}).map b q.2) =
        M.map b ((component hl q.1).app k (SSet.yonedaEquiv (𝟙 _), q.2))
    rw [component_map]
    refine Eq.trans (congrArg ((component hl q.1).app j) (Prod.ext ?_ rfl))
      (NatTrans.naturality_apply (component hl q.1) b
        ((SSet.yonedaEquiv (𝟙 _), q.2) : (SSet.stdSimplex.obj k.unop ⊗ Δ[1] : SSet.{u}).obj k))
    exact (SSet.yonedaEquiv_comp (𝟙 _) ((SSet.stdSimplex.{u}).map b.unop)).symm.trans
      ((congrArg SSet.yonedaEquiv ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (SSet.yonedaEquiv_naturality b.unop (𝟙 _)).symm)

/-- The transformation of a lift, on a simplex of arrows. -/
theorem symm_whiskerRight_transformation {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) {k : SimplexCategoryᵒᵖ}
    (p : (arrowsFrom f).obj k) :
    SSet.yonedaEquiv.symm p ▷ Δ[1] ≫ transformation hl = component hl p := by
  ext j ⟨a, s⟩
  change (component hl ((arrowsFrom f).map _ p)).app j (SSet.yonedaEquiv (𝟙 _), s) = _
  rw [component_map]
  refine congrArg ((component hl p).app j) (Prod.ext ?_ rfl)
  exact SSet.stdSimplex.ext _ _ fun i ↦ rfl

theorem ι₀_transformation {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) :
    ι₀ ≫ transformation hl = arrowsFrom.target f ≫ X := by
  ext k p
  have h := ((l.app _ p.1.1).2.2.2 _ _ _ _ (component_eq_some hl p)).1
  exact (congrArg SSet.yonedaEquiv h :)

theorem ι₁_transformation {l : T ⟶ relativeMappingSpace X Y} {f : T ⟶ C}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) :
    ι₁ ≫ transformation hl = arrowsFrom.target f ≫ Y := by
  ext k p
  have h := ((l.app _ p.1.1).2.2.2 _ _ _ _ (component_eq_some hl p)).2
  exact (congrArg SSet.yonedaEquiv h :)

section Lift

variable {f : T ⟶ C} (θ : arrowsFrom f ⊗ Δ[1] ⟶ M)

/-- The arrow given by a map `Δʲ × Δ¹ ⟶ C` that begins with a simplex of a simplex of `T`. -/
def arrow {k : SimplexCategoryᵒᵖ} (t : T.obj k) {j : SimplexCategory} (a : j ⟶ k.unop)
    {τ : SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ C}
    (h : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k t)) :
    (arrowsFrom f).obj (op j) :=
  ⟨(T.map a.op t, τ), h.trans ((yonedaEquiv_symm_naturality_left _ _).trans
    (congrArg SSet.yonedaEquiv.symm (NatTrans.naturality_apply f a.op t).symm))⟩

/-- The values of a lift at all the arrows that start at a simplex. -/
theorem eq_some_component {l : T ⟶ relativeMappingSpace X Y}
    (hl : l ≫ relativeMappingSpace.proj X Y = f) {k : SimplexCategoryᵒᵖ} (t : T.obj k)
    {j : SimplexCategory} (a : j ⟶ k.unop) {τ : SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ C}
    (h : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k t)) :
    (l.app k t).1.2 j a τ = some (component hl (arrow t a h)) := by
  rw [← component_eq_some hl (arrow t a h)]
  change _ = (l.app _ (T.map a.op t)).1.2 j (𝟙 _) τ
  rw [NatTrans.naturality_apply]
  exact congrArg ((l.app k t).1.2 j · τ) (Category.id_comp a).symm

open Classical in
/-- The values of the lift of `f` given by a transformation. -/
def value {k : SimplexCategoryᵒᵖ} (t : T.obj k) (j : SimplexCategory) (a : j ⟶ k.unop)
    (τ : SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ C) : Option (SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ M) :=
  if h : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k t) then
    some (SSet.yonedaEquiv.symm (arrow t a h) ▷ Δ[1] ≫ θ) else none

theorem value_eq_some_iff {k : SimplexCategoryᵒᵖ} {t : T.obj k} {j : SimplexCategory}
    {a : j ⟶ k.unop} {τ : SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ C}
    {ρ : SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ M} : value θ t j a τ = some ρ ↔
      ∃ h : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k t),
        SSet.yonedaEquiv.symm (arrow t a h) ▷ Δ[1] ≫ θ = ρ := by
  rw [value]
  split_ifs with h
  · exact ⟨fun e ↦ ⟨h, Option.some.inj e⟩, fun e ↦ congrArg some e.2⟩
  · exact ⟨fun e ↦ (nomatch e), fun e ↦ absurd e.1 h⟩

theorem symm_arrow_target {k : SimplexCategoryᵒᵖ} (t : T.obj k) {j : SimplexCategory}
    (a : j ⟶ k.unop) {τ : SSet.stdSimplex.obj j ⊗ Δ[1] ⟶ C}
    (h : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k t)) :
    SSet.yonedaEquiv.symm (arrow t a h) ≫ arrowsFrom.target f = ι₁ ≫ τ :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (Equiv.symm_apply_apply _ _)

/-- The lift of `f` to the relative mapping space given by a transformation. -/
def ofTransformation (h₀ : ι₀ ≫ θ = arrowsFrom.target f ≫ X)
    (h₁ : ι₁ ≫ θ = arrowsFrom.target f ≫ Y) : T ⟶ relativeMappingSpace X Y where
  app k := ↾fun t ↦ ⟨(SSet.yonedaEquiv.symm (f.app k t), value θ t), by
    intro j a τ
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨_, h⟩ ↦ ((value_eq_some_iff θ).1 h).1,
      fun h ↦ ⟨_, (value_eq_some_iff θ).2 ⟨h, rfl⟩⟩⟩, by
    intro j i b a τ ρ e
    obtain ⟨h, rfl⟩ := (value_eq_some_iff θ).1 e
    have h' : ι₀ ≫ (SSet.stdSimplex.{u}).map b ▷ Δ[1] ≫ τ =
        (SSet.stdSimplex.{u}).map (b ≫ a) ≫ SSet.yonedaEquiv.symm (f.app k t) := by
      rw [ι₀_comp_assoc]
      refine (congrArg _ h).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ _) ((SSet.stdSimplex.{u}).map_comp b a)).symm
    refine (value_eq_some_iff θ).2 ⟨h', ?_⟩
    have e : arrow t (b ≫ a) h' = (arrowsFrom f).map b.op (arrow t a h) := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact Functor.map_comp_apply T a.op b.op t
    rw [e, ← SSet.yonedaEquiv_symm_naturality_left, comp_whiskerRight, Category.assoc], by
    intro j a τ ρ e
    obtain ⟨h, rfl⟩ := (value_eq_some_iff θ).1 e
    rw [ι₀_comp_assoc, ι₁_comp_assoc, h₀, h₁]
    exact ⟨((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X) (symm_arrow_target t a h))).trans
      (Category.assoc _ _ _), ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Y) (symm_arrow_target t a h))).trans (Category.assoc _ _ _)⟩⟩
  naturality k j b := ConcreteCategory.hom_ext _ _ fun t ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg SSet.yonedaEquiv.symm (NatTrans.naturality_apply f b t)).trans
        (SSet.yonedaEquiv_symm_naturality_left _ _).symm
    · funext i a τ
      refine Option.ext fun ρ ↦ ?_
      refine (value_eq_some_iff θ).trans (Iff.trans ?_ (value_eq_some_iff θ).symm)
      have e₁ : (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app j (T.map b t)) =
          (SSet.stdSimplex.{u}).map (a ≫ b.unop) ≫ SSet.yonedaEquiv.symm (f.app k t) := by
        refine (congrArg (_ ≫ ·) ((congrArg SSet.yonedaEquiv.symm
          (NatTrans.naturality_apply f b t)).trans
            (SSet.yonedaEquiv_symm_naturality_left b.unop _).symm)).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((SSet.stdSimplex.{u}).map_comp a b.unop)).symm
      have e₂ (h : ι₀ ≫ τ = _) (h' : ι₀ ≫ τ = _) :
          arrow (f := f) (T.map b t) a h = arrow t (a ≫ b.unop) h' := by
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Functor.map_comp_apply T b a.op t).symm
      have e₃ (h) (h') := congrArg (SSet.yonedaEquiv.symm · ▷ Δ[1] ≫ θ) (e₂ h h')
      exact ⟨fun ⟨h, e⟩ ↦ ⟨h.trans e₁, (e₃ h _).symm.trans e⟩,
        fun ⟨h, e⟩ ↦ ⟨h.trans e₁.symm, (e₃ _ h).trans e⟩⟩

theorem ofTransformation_proj (h₀ : ι₀ ≫ θ = arrowsFrom.target f ≫ X)
    (h₁ : ι₁ ≫ θ = arrowsFrom.target f ≫ Y) :
    ofTransformation θ h₀ h₁ ≫ relativeMappingSpace.proj X Y = f := by
  ext k t
  exact Equiv.apply_symm_apply SSet.yonedaEquiv _

/-- Lifts given by transformations are determined by the transformation along a map of the
sources. -/
theorem comp_ofTransformation (g : T' ⟶ T) (h₀ : ι₀ ≫ θ = arrowsFrom.target f ≫ X)
    (h₁ : ι₁ ≫ θ = arrowsFrom.target f ≫ Y) {l : T' ⟶ relativeMappingSpace X Y}
    (hl : l ≫ relativeMappingSpace.proj X Y = g ≫ f)
    (h : arrowsFrom.map g f ▷ Δ[1] ≫ θ = transformation hl) :
    g ≫ ofTransformation θ h₀ h₁ = l := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
  have h₂ : SSet.yonedaEquiv (l.app k t).1.1 = f.app k (g.app k t) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hl k) t
  refine Prod.ext (SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
    h₂.symm)) ?_
  funext i a τ
  have key (h' : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k (g.app k t))) :
      (l.app k t).1.2 i a τ = some (SSet.yonedaEquiv.symm (arrow (g.app k t) a h') ▷ Δ[1] ≫ θ) := by
    refine (eq_some_component hl t a h').trans (congrArg some ?_)
    have e : arrow (g.app k t) a h' = (arrowsFrom.map g f).app _ (arrow t a h') := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact (NatTrans.naturality_apply g a.op t).symm
    rw [← symm_whiskerRight_transformation, ← h, e, ← SSet.yonedaEquiv_symm_comp,
      comp_whiskerRight, Category.assoc]
  refine Option.ext fun ρ ↦ ?_
  refine (value_eq_some_iff θ).trans
    ⟨fun ⟨h', e⟩ ↦ (key h').trans (congrArg some e), fun e ↦ ?_⟩
  have h' : ι₀ ≫ τ = (SSet.stdSimplex.{u}).map a ≫ SSet.yonedaEquiv.symm (f.app k (g.app k t)) :=
    (((l.app k t).2.1 i a τ).1 (Option.isSome_iff_exists.2 ⟨ρ, e⟩)).trans
      (congrArg (_ ≫ ·) ((Equiv.symm_apply_eq _).2 h₂.symm).symm)
  exact ⟨h', Option.some.inj ((key h').symm.trans e)⟩

end Lift

end ComplementaryLemmas.RelativeMappingSpace
