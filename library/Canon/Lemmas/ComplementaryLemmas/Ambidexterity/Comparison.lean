import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FiberTwoCells

/-!
# The comparisons of the pullback functors exist and are unique

Let `q : C ⟶ X` be an inner fibration and let `f^*`, `g^*` and `h^*` be functors defined by homotopies
with Cartesian components over the edges of a 2-simplex of `X`.  There is exactly one comparison
`h^* ⟶ f^* g^*`, and it is an isomorphism: both sides are transported to the identity of the fibre by
homotopies with Cartesian components.  The same holds for `id^* ⟶ id`.

## Main results

* `ComplementaryLemmas.IsPullbackComparison.unique`, `ComplementaryLemmas.exists_isPullbackComparison`.
* `ComplementaryLemmas.IsPullbackUnit.unique`, `ComplementaryLemmas.exists_isPullbackUnit`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatPullback (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] {x y z : X _⦋0⦌} {f : Edge x y}
  {g : Edge y z} {h : Edge x z}

/-- **The comparison of a 2-simplex is unique.** -/
theorem IsPullbackComparison.unique {τ : Edge.CompStruct f g h} {F : FiberAdjunction q f}
    {G : FiberAdjunction q g} {H : FiberAdjunction q h} {φ φ' : H.pull ⟶ G.pull ≫ F.pull}
    (hφ : IsPullbackComparison τ F G H φ) (hφ' : IsPullbackComparison τ F G H φ') : φ = φ' := by
  obtain ⟨w, e, hw, he, hH⟩ := hφ
  obtain ⟨w', e', hw', he', hH'⟩ := hφ'
  have h₀ : ι₀ ≫ w = H.pull.hom := ((isHomotopyClass_iff _ _).1 hw).choose
  rw [← show X.δ 1 τ.simplex = h.edge from τ.d₁] at hH hH'
  have key := isCompositeOver_of_comp_comp_eq
    ((congrArg (X.δ 1) (show X.δ 2 τ.simplex = f.edge from τ.d₂)).trans f.src_eq) (fun k => by
    rw [component_whiskerRight]
    exact F.pullHomotopy_cartesian _) G.pullHomotopy_cartesian he he' hH hH'
  rw [reassoc_of% h₀] at key
  exact (eq_of_isCompositeOver hw' hw key).symm

/-- The homotopy that defines `f^*` starts at `f^*`. -/
theorem ι₀_pullHomotopy (F : FiberAdjunction q f) :
    ι₀ ≫ F.pullHomotopy = F.pull.hom ≫ pullback.fst _ _ := F.pullHomotopy_zero

/-- The homotopy that defines `f^*` ends at the inclusion of the fibre. -/
theorem ι₁_pullHomotopy (F : FiberAdjunction q f) :
    ι₁ ≫ F.pullHomotopy = pullback.fst _ _ := F.pullHomotopy_one

/-- The homotopies over `f` and `g` that define `f^*` and `g^*` have a composite over a 2-simplex. -/
theorem exists_composite_pullHomotopy (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f)
    (G : FiberAdjunction q g) : ∃ e : fiber q z ⊗ Δ[1] ⟶ C,
      IsCompositeOver q τ.simplex (G.pull.hom ▷ Δ[1] ≫ F.pullHomotopy) G.pullHomotopy e := by
  refine exists_isCompositeOver (q := q) τ.simplex ?_ ?_ ?_
  · rw [ι₁_comp_assoc, ι₁_pullHomotopy, ι₀_pullHomotopy]
  · rw [Category.assoc, F.pullHomotopy_over, whiskerRight_snd_assoc,
      show X.δ 2 τ.simplex = f.edge from τ.d₂]
  · rw [G.pullHomotopy_over, show X.δ 0 τ.simplex = g.edge from τ.d₀]

/-- The homotopy that defines `h^*` factors through the composite of those of `f` and `g`. -/
theorem exists_comparison (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f)
    (G : FiberAdjunction q g) (H : FiberAdjunction q h) {e : fiber q z ⊗ Δ[1] ⟶ C}
    (he : IsCompositeOver q τ.simplex (G.pull.hom ▷ Δ[1] ≫ F.pullHomotopy) G.pullHomotopy e) :
    ∃ (φ : H.pull ⟶ G.pull ≫ F.pull) (v : fiber q z ⊗ Δ[1] ⟶ fiber q x),
      IsHomotopyClass v φ.base ∧
        IsCompositeOver q (X.σ 0 h.edge) (v ≫ pullback.fst _ _) e H.pullHomotopy := by
  obtain ⟨u, hu⟩ := exists_isCompositeOver_right (q := q) τ.simplex (c := G.pullHomotopy)
    (e := H.pullHomotopy) G.pullHomotopy_cartesian
    ((ι₁_pullHomotopy H).trans (ι₁_pullHomotopy G).symm) he.comp_eq.2.1
    (by rw [H.pullHomotopy_over, show X.δ 1 τ.simplex = h.edge from τ.d₁])
  obtain ⟨w, hw⟩ := exists_isCompositeOver_right (q := q) (X.σ 0 (X.δ 2 τ.simplex))
    (c := G.pull.hom ▷ Δ[1] ≫ F.pullHomotopy) (e := u)
    (fun k => by rw [component_whiskerRight]; exact F.pullHomotopy_cartesian _)
    (hu.ι₁_eq_ι₀.trans he.ι₁_eq_ι₀.symm) (by rw [he.comp_eq.1, δ_zero_σ_zero])
    (by rw [hu.comp_eq.1, δ_one_σ_zero])
  have hwe := (IsCompositeOver.assoc₀ τ.simplex hw he).1 hu
  rw [show X.δ 1 τ.simplex = h.edge from τ.d₁] at hwe
  obtain ⟨φ, v, hv, rfl⟩ := exists_isHomotopyClass (x := x) (a := H.pull) (b := G.pull ≫ F.pull)
    (w := w) (by rw [hwe.comp_eq.1, δ_two_σ_zero, h.src_eq])
    (by rw [← hwe.ι₀_comp, ι₀_pullHomotopy])
    (by rw [hwe.ι₁_eq_ι₀, he.ι₀_comp, ι₀_comp_assoc, ι₀_pullHomotopy, hom_comp, Category.assoc])
  exact ⟨φ, v, hv, hwe⟩

/-- The composite of the homotopies of `f` and `g` factors through the one that defines `h^*`. -/
theorem exists_comparison_inv (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f)
    (G : FiberAdjunction q g) (H : FiberAdjunction q h) {e : fiber q z ⊗ Δ[1] ⟶ C}
    (he : IsCompositeOver q τ.simplex (G.pull.hom ▷ Δ[1] ≫ F.pullHomotopy) G.pullHomotopy e) :
    ∃ (ψ : G.pull ≫ F.pull ⟶ H.pull) (v : fiber q z ⊗ Δ[1] ⟶ fiber q x),
      IsHomotopyClass v ψ.base ∧
        IsCompositeOver q (X.σ 0 h.edge) (v ≫ pullback.fst _ _) H.pullHomotopy e := by
  obtain ⟨w, hw⟩ := exists_isCompositeOver_right (q := q) (X.σ 0 h.edge)
    H.pullHomotopy_cartesian (e := e)
    (he.ι₁_comp.trans ((ι₁_pullHomotopy G).trans (ι₁_pullHomotopy H).symm))
    (by rw [H.pullHomotopy_over, δ_zero_σ_zero])
    (by rw [he.comp_eq.2.2, δ_one_σ_zero, show X.δ 1 τ.simplex = h.edge from τ.d₁])
  obtain ⟨ψ, v, hv, rfl⟩ := exists_isHomotopyClass (x := x) (a := G.pull ≫ F.pull) (b := H.pull)
    (w := w) (by rw [hw.comp_eq.1, δ_two_σ_zero, h.src_eq])
    (by rw [← hw.ι₀_comp, he.ι₀_comp, ι₀_comp_assoc, ι₀_pullHomotopy, hom_comp, Category.assoc])
    (by rw [hw.ι₁_eq_ι₀, ι₀_pullHomotopy])
  exact ⟨ψ, v, hv, hw⟩

/-- **The comparison of a 2-simplex exists**, and it is an isomorphism. -/
theorem exists_isPullbackComparison (τ : Edge.CompStruct f g h) (F : FiberAdjunction q f)
    (G : FiberAdjunction q g) (H : FiberAdjunction q h) :
    ∃ φ : H.pull ≅ G.pull ≫ F.pull, IsPullbackComparison τ F G H φ.hom := by
  obtain ⟨e, he⟩ := exists_composite_pullHomotopy τ F G
  obtain ⟨φ, v, hv, hve⟩ := exists_comparison τ F G H he
  obtain ⟨ψ, v', hv', hve'⟩ := exists_comparison_inv τ F G H he
  refine ⟨⟨φ, ψ, ?_, ?_⟩, v, e, hv, he, hve⟩
  · obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom (φ ≫ ψ)
    have hc := (comp_eq_iff_isCompositeOver hv hv' hm).1 rfl
    refine eq_id_of_isCompositeOver hm ?_
    have h₁ := (IsCompositeOver.assoc_edge h.src_eq hc hve').2 hve
    have h₂ := isCompositeOver_const_left H.pullHomotopy_over
    have := isCompositeOver_of_comp_eq h.src_eq H.pullHomotopy_cartesian h₁ h₂ h₂
    rwa [ι₀_pullHomotopy] at this
  · obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom (ψ ≫ φ)
    have hc := (comp_eq_iff_isCompositeOver hv' hv hm).1 rfl
    refine eq_id_of_isCompositeOver hm ?_
    have h₁ := (IsCompositeOver.assoc_edge h.src_eq hc hve).2 hve'
    have h₂ := isCompositeOver_const_left (show e ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm h.edge by
      rw [he.comp_eq.2.2, show X.δ 1 τ.simplex = h.edge from τ.d₁])
    rw [← show X.δ 1 τ.simplex = h.edge from τ.d₁] at h₁ h₂
    have := isCompositeOver_of_comp_comp_eq
      ((congrArg (X.δ 1) (show X.δ 2 τ.simplex = f.edge from τ.d₂)).trans f.src_eq)
      (fun k => by rw [component_whiskerRight]; exact F.pullHomotopy_cartesian _)
      G.pullHomotopy_cartesian he he h₁ h₂
    have h₀ : ι₀ ≫ m = (G.pull ≫ F.pull).hom := ((isHomotopyClass_iff _ _).1 hm).choose
    rwa [reassoc_of% h₀, he.ι₀_comp, ι₀_comp_assoc, ι₀_pullHomotopy, ← Category.assoc G.pull.hom,
      ← hom_comp] at this

/-- **The comparison `id^* ⟶ id` is unique.** -/
theorem IsPullbackUnit.unique {F : FiberAdjunction q (.id x)} {φ φ' : F.pull ⟶ 𝟙 _}
    (hφ : IsPullbackUnit F φ) (hφ' : IsPullbackUnit F φ') : φ = φ' := by
  obtain ⟨w, hw, hφ⟩ := hφ
  obtain ⟨w', hw', hφ'⟩ := hφ'
  obtain rfl : w = w' := fiber_hom_ext (hw.trans hw'.symm)
  obtain ⟨_, _, rfl⟩ := (isHomotopyClass_iff _ _).1 hφ
  obtain ⟨_, _, rfl⟩ := (isHomotopyClass_iff _ _).1 hφ'
  rfl

/-- **The comparison `id^* ⟶ id` exists**, and it is an isomorphism. -/
theorem exists_isPullbackUnit (F : FiberAdjunction q (.id x)) :
    ∃ φ : F.pull ≅ 𝟙 _, IsPullbackUnit F φ.hom := by
  have hx : X.δ 1 (X.σ 0 x) = x := δ_comp_σ_succ_apply 0 x
  have hx' : X.δ 0 (X.σ 0 x) = x := δ_comp_σ_self_apply 0 x
  have hF : F.pullHomotopy ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (X.σ 0 x) := F.pullHomotopy_over
  obtain ⟨φ, v, hv, hvF⟩ := exists_isHomotopyClass (x := x) (a := F.pull) (b := 𝟙 _) hF
    (ι₀_pullHomotopy F) (ι₁_pullHomotopy F)
  -- the constant homotopy factors through the one that defines `id^*`
  obtain ⟨w', hw'⟩ := exists_isCompositeOver_right (q := q) (X.σ 0 (X.σ 0 x))
    F.pullHomotopy_cartesian (e := fst _ _ ≫ pullback.fst _ _)
    (by rw [ι₁_fst_assoc, ι₁_pullHomotopy]) (by rw [hF, δ_zero_σ_zero]) (by
      rw [Category.assoc, pullback.condition, δ_one_σ_zero, yonedaEquiv_symm_σ_zero, comp_const,
        comp_const, comp_const])
  obtain ⟨ψ, v', hv', rfl⟩ := exists_isHomotopyClass (x := x) (a := 𝟙 _) (b := F.pull)
    (w := w') (by rw [hw'.comp_eq.1, δ_two_σ_zero, hx])
    (by rw [← hw'.ι₀_comp, ι₀_fst_assoc]; rfl) (by rw [hw'.ι₁_eq_ι₀, ι₀_pullHomotopy])
  refine ⟨⟨φ, ψ, ?_, ?_⟩, v, hvF, hv⟩
  · obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom (φ ≫ ψ)
    have hc := (comp_eq_iff_isCompositeOver hv hv' hm).1 rfl
    refine eq_id_of_isCompositeOver hm ?_
    have h₁ := isCompositeOver_const_right hF
    rw [ι₁_pullHomotopy, ← show X.σ 0 (X.σ 0 x) = X.σ 1 (X.σ 0 x) from
      σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl x] at h₁
    have h₂ := (IsCompositeOver.assoc_edge hx hc hw').2 (by rwa [hvF])
    have h₃ := isCompositeOver_const_left hF
    have := isCompositeOver_of_comp_eq hx F.pullHomotopy_cartesian h₂ h₃ h₃
    rwa [ι₀_pullHomotopy] at this
  · refine (comp_eq_iff_isCompositeOver hv' hv (isHomotopyClass_id _)).2 ?_
    rw [hvF]
    exact hw'

end ComplementaryLemmas
