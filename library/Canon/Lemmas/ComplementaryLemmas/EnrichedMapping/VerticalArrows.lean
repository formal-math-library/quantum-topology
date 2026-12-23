import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# The arrows that are invertible in the fibres

For a coCartesian fibration `q : V ⟶ B` the arrows of `V` that are invertible in the fibres of `q`
form a simplicial set over `B`, a path object of `V` over `B`: its projections to the source and to
the target are trivial fibrations.

## Main definitions and results

* `ComplementaryLemmas.verticalArrows q`: the simplicial set.
* `ComplementaryLemmas.verticalArrows.homotopy`: the universal vertical homotopy, on it.
* `ComplementaryLemmas.verticalArrows.trivialFibrations_source`,
  `ComplementaryLemmas.verticalArrows.trivialFibrations_target`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.Straightening

noncomputable section

namespace ComplementaryLemmas

variable {V B K L : SSet.{u}} {q : V ⟶ B}

/-- The homotopy that a map to the simplicial set of arrows of `V` describes. -/
abbrev arrowHomotopy (f : K ⟶ (ihom Δ[1]).obj V) : K ⊗ Δ[1] ⟶ V :=
  lift (snd _ _) (fst _ _) ≫ uncurry f

theorem whiskerRight_arrowHomotopy (g : L ⟶ K) (f : K ⟶ (ihom Δ[1]).obj V) :
    g ▷ Δ[1] ≫ arrowHomotopy f = arrowHomotopy (g ≫ f) := by
  rw [arrowHomotopy, arrowHomotopy, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

theorem arrowHomotopy_curry (H : K ⊗ Δ[1] ⟶ V) :
    arrowHomotopy (curry (lift (snd _ _) (fst _ _) ≫ H)) = H := by
  rw [arrowHomotopy, uncurry_curry, ← Category.assoc]
  exact (congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ (𝟙 _) (by simp) (by simp))).trans
    (Category.id_comp H)

theorem curry_arrowHomotopy (f : K ⟶ (ihom Δ[1]).obj V) :
    curry (lift (snd _ _) (fst _ _) ≫ arrowHomotopy f) = f := by
  rw [arrowHomotopy, ← Category.assoc]
  exact (congrArg (fun φ => curry (φ ≫ uncurry f)) (CartesianMonoidalCategory.hom_ext _ (𝟙 _)
    (by simp) (by simp))).trans (by rw [Category.id_comp, curry_uncurry])

/-- The homotopy of a simplex of arrows, restricted. -/
theorem arrowHomotopy_symm_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : ((ihom (Δ[1] : SSet.{u})).obj V).obj d) :
    arrowHomotopy (yonedaEquiv.symm (((ihom Δ[1]).obj V).map θ s)) =
      SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ arrowHomotopy (yonedaEquiv.symm s) :=
  (congrArg arrowHomotopy (uliftYonedaEquiv_symm_map θ s)).trans
    (whiskerRight_arrowHomotopy _ _).symm

variable (q) in
/-- The arrows of `V` that are invertible in the fibres of `q`. -/
def verticalArrows : ((ihom (Δ[1] : SSet.{u})).obj V).Subcomplex where
  obj _ := {s | ∃ b, IsVerticalHomotopy q b (arrowHomotopy (yonedaEquiv.symm s))}
  map θ s := fun ⟨b, hb⟩ => ⟨SSet.stdSimplex.map θ.unop ≫ b,
    (congrArg (IsVerticalHomotopy q _) (arrowHomotopy_symm_map θ s)).mpr (hb.whiskerRight _)⟩

namespace verticalArrows

/-- The map to the simplicial set of vertical arrows that a vertical homotopy describes. -/
def ofHomotopy {b : K ⟶ B} (H : K ⊗ Δ[1] ⟶ V) (h : IsVerticalHomotopy q b H) :
    K ⟶ (verticalArrows q : SSet.{u}) :=
  Subcomplex.lift (curry (lift (snd _ _) (fst _ _) ≫ H)) (by
    rintro d _ ⟨k, rfl⟩
    refine ⟨yonedaEquiv.symm k ≫ b, (congrArg (IsVerticalHomotopy q _) ?_).mpr
      (h.whiskerRight (yonedaEquiv.symm k))⟩
    refine (congrArg arrowHomotopy (yonedaEquiv_symm_comp k _).symm).trans ?_
    rw [← whiskerRight_arrowHomotopy, arrowHomotopy_curry])

variable (q) in
/-- The universal vertical homotopy. -/
def homotopy : (verticalArrows q : SSet.{u}) ⊗ Δ[1] ⟶ V :=
  arrowHomotopy (verticalArrows q).ι

theorem whiskerRight_homotopy (f : K ⟶ (verticalArrows q : SSet.{u})) :
    f ▷ Δ[1] ≫ homotopy q = arrowHomotopy (f ≫ (verticalArrows q).ι) :=
  whiskerRight_arrowHomotopy _ _

@[reassoc (attr := simp)]
theorem ofHomotopy_homotopy {b : K ⟶ B} (H : K ⊗ Δ[1] ⟶ V) (h : IsVerticalHomotopy q b H) :
    ofHomotopy H h ▷ Δ[1] ≫ homotopy q = H := by
  rw [whiskerRight_homotopy]
  exact (congrArg arrowHomotopy (Subcomplex.lift_ι _ _)).trans (arrowHomotopy_curry H)

theorem hom_ext {f g : K ⟶ (verticalArrows q : SSet.{u})}
    (h : f ▷ Δ[1] ≫ homotopy q = g ▷ Δ[1] ≫ homotopy q) : f = g := by
  rw [whiskerRight_homotopy, whiskerRight_homotopy] at h
  rw [← cancel_mono (verticalArrows q).ι, ← curry_arrowHomotopy (f ≫ _), h, curry_arrowHomotopy]

variable (q) in
/-- The source of a vertical arrow. -/
def source : (verticalArrows q : SSet.{u}) ⟶ V :=
  ι₀ ≫ homotopy q

variable (q) in
/-- The target of a vertical arrow. -/
def target : (verticalArrows q : SSet.{u}) ⟶ V :=
  ι₁ ≫ homotopy q

/-- The universal vertical homotopy is vertical. -/
theorem isVerticalHomotopy_homotopy :
    IsVerticalHomotopy q (source q ≫ q) (homotopy q) := by
  have key {d : ℕ} (w : (verticalArrows q : SSet.{u}) _⦋d⦌) :
      IsVerticalHomotopy q (yonedaEquiv.symm w ≫ source q ≫ q)
        (yonedaEquiv.symm w ▷ Δ[1] ≫ homotopy q) := by
    obtain ⟨b, hb⟩ := w.2
    have e : yonedaEquiv.symm w ▷ Δ[1] ≫ homotopy q =
        arrowHomotopy (yonedaEquiv.symm w.1) := by
      rw [whiskerRight_homotopy, yonedaEquiv_symm_comp]
      rfl
    rw [← e] at hb
    have hb' : yonedaEquiv.symm w ≫ source q ≫ q = b := hb.ι₀_comp
    rwa [hb']
  refine ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_, fun w => ?_⟩
  · obtain ⟨w, t⟩ := x
    have h := congrArg (fun φ => φ.app d (stdSimplex.objEquiv.symm (𝟙 d.unop), t))
      (key (d := d.unop.len) w).comp_eq
    change q.app d ((homotopy q).app d (yonedaEquiv (yonedaEquiv.symm w), t)) =
      q.app d ((source q).app d (yonedaEquiv (yonedaEquiv.symm w))) at h
    rwa [Equiv.apply_symm_apply] at h
  · have h := (key w).component (stdSimplex.objEquiv.symm (𝟙 _))
    rw [lift_whiskerRight_assoc, const_comp] at h
    exact (congrArg (fun z => IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const z) (𝟙 Δ[1]) ≫ homotopy q))) (yonedaEquiv.apply_symm_apply w)).mp h

/-- The homotopy of a map to the simplicial set of vertical arrows is vertical. -/
theorem isVerticalHomotopy_whiskerRight (f : K ⟶ (verticalArrows q : SSet.{u})) :
    IsVerticalHomotopy q (f ≫ source q ≫ q) (f ▷ Δ[1] ≫ homotopy q) :=
  isVerticalHomotopy_homotopy.whiskerRight f

variable (q) in
/-- The target of a vertical arrow lies over the same simplex of the base as the source. -/
theorem target_comp : target q ≫ q = source q ≫ q :=
  isVerticalHomotopy_homotopy.ι₁_comp

@[reassoc (attr := simp)]
theorem ofHomotopy_source {b : K ⟶ B} (H : K ⊗ Δ[1] ⟶ V) (h : IsVerticalHomotopy q b H) :
    ofHomotopy H h ≫ source q = ι₀ ≫ H := by
  rw [source, ← ι₀_comp_assoc, ofHomotopy_homotopy]

@[reassoc (attr := simp)]
theorem ofHomotopy_target {b : K ⟶ B} (H : K ⊗ Δ[1] ⟶ V) (h : IsVerticalHomotopy q b H) :
    ofHomotopy H h ≫ target q = ι₁ ≫ H := by
  rw [target, ← ι₁_comp_assoc, ofHomotopy_homotopy]

/-- The source of a vertical arrow is a trivial fibration. -/
theorem trivialFibrations_source (hq : IsCoCartesianFibration q) :
    SSet.trivialFibrations (source q) := by
  intro L K i (hi : Mono i)
  refine ⟨fun {f a} sq => ?_⟩
  have hf := isVerticalHomotopy_whiskerRight f
  have hf₀ : ι₀ ≫ f ▷ Δ[1] ≫ homotopy q = i ≫ a := by rw [ι₀_comp_assoc]; exact sq.w
  have hb : f ≫ source q ≫ q = i ≫ a ≫ q := by rw [← Category.assoc, sq.w, Category.assoc]
  rw [hb] at hf
  obtain ⟨G, hG, hGi, hG₀⟩ := IsVerticalHomotopy.extend_zero hq i a _ hf hf₀
  exact ⟨⟨⟨ofHomotopy G hG, hom_ext (by
    rw [comp_whiskerRight_assoc, ofHomotopy_homotopy, hGi]), by rw [ofHomotopy_source, hG₀]⟩⟩⟩

/-- The target of a vertical arrow is a trivial fibration. -/
theorem trivialFibrations_target (hq : IsCoCartesianFibration q) :
    SSet.trivialFibrations (target q) := by
  intro L K i (hi : Mono i)
  refine ⟨fun {f a} sq => ?_⟩
  have hf := isVerticalHomotopy_whiskerRight f
  have hf₁ : ι₁ ≫ f ▷ Δ[1] ≫ homotopy q = i ≫ a := by rw [ι₁_comp_assoc]; exact sq.w
  have hb : f ≫ source q ≫ q = i ≫ a ≫ q := by
    rw [← target_comp, ← Category.assoc, sq.w, Category.assoc]
  rw [hb] at hf
  obtain ⟨G, hG, hGi, hG₁⟩ := IsVerticalHomotopy.extend_one hq i a _ hf hf₁
  exact ⟨⟨⟨ofHomotopy G hG, hom_ext (by
    rw [comp_whiskerRight_assoc, ofHomotopy_homotopy, hGi]), by rw [ofHomotopy_target, hG₁]⟩⟩⟩

/-- The constant homotopy is vertical. -/
theorem isVerticalHomotopy_fst (hq : IsCoCartesianFibration q) :
    IsVerticalHomotopy q q (fst V Δ[1]) :=
  ⟨rfl, fun z => by
    rw [lift_fst]
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_degenerateEdge hq z)
    exact congrArg (fun φ => V.map (Quiver.Hom.op φ) z)
      (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))⟩

/-- The degenerate vertical arrows. -/
def constant (hq : IsCoCartesianFibration q) : V ⟶ (verticalArrows q : SSet.{u}) :=
  ofHomotopy (fst V Δ[1]) (isVerticalHomotopy_fst hq)

@[reassoc (attr := simp)]
theorem constant_source (hq : IsCoCartesianFibration q) : constant hq ≫ source q = 𝟙 V := by
  rw [constant, ofHomotopy_source, ι₀_fst]

@[reassoc (attr := simp)]
theorem constant_target (hq : IsCoCartesianFibration q) : constant hq ≫ target q = 𝟙 V := by
  rw [constant, ofHomotopy_target, ι₁_fst]

end verticalArrows

end ComplementaryLemmas

end
