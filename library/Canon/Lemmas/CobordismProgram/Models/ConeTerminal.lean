import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.Lemmas.CobordismProgram.Models.DiscreteCones
import Canon.Lemmas.CobordismProgram.Models.LocalisationProducts
import Canon.Lemmas.CobordismProgram.Models.TriangleHomotopy
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# A criterion for products in a quasicategory

Let `c` be a cone with apex `p` and legs `π i` over a discrete diagram `x` in a quasicategory.
If every family of transformations to the constant maps at the values of `x` factors through the
legs by a transformation to the constant map at `p`, and if in the homotopy category an
endomorphism of `p` over the legs is the identity, then `c` is a limit.  In a localisation of
the nerve of a category with finite products at a class stable under them this gives the limit
cones of products.

## Main results

* `InfinityCat.ProductLocalization.isLimitOfDiagram_of_exists_lift`: the criterion.
* `InfinityCat.ProductLocalization.exists_isLimitOfDiagram_of_mem`: products up to the class
  become limit cones.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet CobordismGeneral.Localisation HomotopicalAlgebra modelCategoryQuillen

noncomputable section

namespace InfinityCat.ProductLocalization

variable {C : SSet.{u}} [Quasicategory C] {ι : Type u} {x : ι → C _⦋0⦌}

/-- A cylinder on an inner horn with extensions of its two ends extends over the simplex. -/
theorem exists_cylinder_extension {n : ℕ} {i : Fin (n + 3)} (h₀ : 0 < i) (hn : i < Fin.last _)
    (h : Δ[1] ⊗ (Λ[n + 2, i] : SSet.{u}) ⟶ C) (f₀ f₁ : (Δ[n + 2] : SSet.{u}) ⟶ C)
    (e₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h = Λ[n + 2, i].ι ≫ f₀)
    (e₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ h = Λ[n + 2, i].ι ≫ f₁) :
    ∃ H : Δ[1] ⊗ Δ[n + 2] ⟶ C, Δ[1] ◁ Λ[n + 2, i].ι ≫ H = h ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = f₀ ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = f₁ := by
  let B := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd Λ[n + 2, i])
  let f : (B : SSet.{u}) ⟶ C :=
    (Subcomplex.unionProd.isPushout _ _).desc h (HomSpaceKan.ends f₀ f₁) (by
      ext m ⟨t, b⟩
      obtain ⟨j, hj⟩ := HomSpaceKan.exists_boundary_eq t
      change h.app m (t.1, b) =
        if SSet.stdSimplex.asOrderHom t.1 0 = 0 then f₀.app m b.1 else f₁.app m b.1
      fin_cases j
      · refine Eq.trans ?_ (if_pos (hj 0)).symm
        exact (congrArg (fun z => h.app m (z, b)) (HomSpaceKan.eq_const_app t.1 0 hj b)).trans
          (congrArg (fun φ => φ.app m b) e₀)
      · refine Eq.trans ?_ (if_neg fun h => absurd ((hj 0).symm.trans h) (by decide)).symm
        exact (congrArg (fun z => h.app m (z, b)) (HomSpaceKan.eq_const_app t.1 1 hj b)).trans
          (congrArg (fun φ => φ.app m b) e₁))
  have := innerAnodyneExtensions_unionProd_ι (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) Λ[n + 2, i]
    (innerAnodyneExtensions.horn_ι h₀ hn) _
    ((innerFibration_iff _).1 ((quasicategory_iff_innerFibration C).1 inferInstance))
  have sq : CommSq f B.ι (terminal.from C) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc, sq.fac_left]
    exact IsPushout.inl_desc _ _ _ _
  have hend : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[n + 2] ≫ sq.lift =
      HomSpaceKan.ends f₀ f₁ := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, sq.fac_left]
    exact IsPushout.inr_desc _ _ _ _
  have he : ∀ (j : Fin 2) (m : SimplexCategoryᵒᵖ) (z : (Δ[n + 2] : SSet.{u}).obj m),
      sq.lift.app m
          ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)
              : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app m z, z) =
        if j = 0 then f₀.app m z else f₁.app m z := fun j m z =>
    congrArg (fun φ => φ.app m
      ((⟨(SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app m z,
        fun h => by
          obtain ⟨l, hl⟩ := h (1 - j)
          exact absurd (show j = 1 - j from hl) (by omega)⟩ : (∂Δ[1] : SSet.{u}).obj m), z)) hend
  exact ⟨by ext m z; exact (he 0 m z).trans (if_pos rfl),
    by ext m z; exact (he 1 m z).trans (if_neg (by decide))⟩

/-- An inner horn in the complex of cones over a discrete diagram has a filler with any given
filler of its apex. -/
theorem exists_filler_coneSpace {n : ℕ} {i : Fin (n + 3)} (h₀ : 0 < i) (hn : i < Fin.last _)
    (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ coneSpace (discreteDiagram x))
    (w : (Δ[n + 2] : SSet.{u}) ⟶ C) (hw : Λ[n + 2, i].ι ≫ w = σ ≫ pullback.snd _ _) :
    ∃ φ : Δ[n + 2] ⟶ coneSpace (discreteDiagram x),
      Λ[n + 2, i].ι ≫ φ = σ ∧ φ ≫ pullback.snd _ _ = w := by
  choose H hH hH₀ hH₁ using fun j : ι => exists_cylinder_extension h₀ hn
    (coneLeg σ (point j)) w (SSet.const (x j)) ((coneLeg_zero σ _).trans hw.symm)
    ((coneLeg_one σ _).trans (by rw [discreteDiagram_app_point, SSet.comp_const]))
  obtain ⟨φ, hφ, hl⟩ := exists_lift_coneSpace_discrete w H hH₀ hH₁
  exact ⟨φ, coneSpace_discrete_hom_ext (by rw [Category.assoc, hφ, hw])
    fun j => by rw [coneLeg_comp, hl, hH], hφ⟩

/-- Cones over a discrete diagram in a quasicategory form a quasicategory. -/
theorem quasicategory_coneSpace_discrete : Quasicategory (coneSpace (discreteDiagram x)) where
  hornFilling' n i σ h₀ hn := by
    obtain ⟨w, hw⟩ := Quasicategory.hornFilling h₀ hn (σ ≫ pullback.snd _ _)
    obtain ⟨φ, hφ, -⟩ := exists_filler_coneSpace h₀ hn σ w hw.symm
    exact ⟨φ, hφ.symm⟩

/-! ### Edges over a constant apex -/

variable {p : C _⦋0⦌}

omit [Quasicategory C] in
/-- A family of simplices of the mapping spaces from `p` gives a simplex of cones with constant
apex `p`. -/
theorem exists_lift_of_components {T : SSet.{u}} (k : ∀ j, T ⟶ homSpace C p (x j)) :
    ∃ φ : T ⟶ coneSpace (discreteDiagram x),
      φ ≫ pullback.snd _ _ = SSet.const p ∧ ∀ j, coneLeg φ (point j) = homSpaceCylinder (k j) :=
  exists_lift_coneSpace_discrete (SSet.const p) _
    (fun j => lift_const_zero_homSpaceCylinder (k j))
    fun j => lift_const_one_homSpaceCylinder (k j)

variable {c : (coneSpace (discreteDiagram x)) _⦋0⦌}

omit [Quasicategory C] in
/-- A family of triangles of the mapping spaces from `p` gives a triangle of cones over a constant
apex `p`. -/
theorem nonempty_compStruct_of_components {q : ∀ j, (homSpace C p (x j)) _⦋0⦌} {f g h : Edge c c}
    {F G H : ∀ j, Edge (q j) (q j)} (s : ∀ j, Edge.CompStruct (F j) (G j) (H j))
    (af : SSet.yonedaEquiv.symm f.edge ≫ pullback.snd _ _ = SSet.const p)
    (ag : SSet.yonedaEquiv.symm g.edge ≫ pullback.snd _ _ = SSet.const p)
    (ah : SSet.yonedaEquiv.symm h.edge ≫ pullback.snd _ _ = SSet.const p)
    (lf : ∀ j, coneLeg (SSet.yonedaEquiv.symm f.edge) (point j) =
      homSpaceCylinder (SSet.yonedaEquiv.symm (F j).edge))
    (lg : ∀ j, coneLeg (SSet.yonedaEquiv.symm g.edge) (point j) =
      homSpaceCylinder (SSet.yonedaEquiv.symm (G j).edge))
    (lh : ∀ j, coneLeg (SSet.yonedaEquiv.symm h.edge) (point j) =
      homSpaceCylinder (SSet.yonedaEquiv.symm (H j).edge)) :
    Nonempty (Edge.CompStruct f g h) := by
  obtain ⟨φ, hφ, lφ⟩ := exists_lift_of_components fun j => SSet.yonedaEquiv.symm (s j).simplex
  have face : ∀ (l : Fin 3) (a : Edge c c) (A : ∀ j, Edge (q j) (q j)),
      SSet.yonedaEquiv.symm a.edge ≫ pullback.snd _ _ = SSet.const p →
      (∀ j, coneLeg (SSet.yonedaEquiv.symm a.edge) (point j) =
        homSpaceCylinder (SSet.yonedaEquiv.symm (A j).edge)) →
      (∀ j, (homSpace C p (x j)).δ l (s j).simplex = (A j).edge) →
      (coneSpace (discreteDiagram x)).δ l (SSet.yonedaEquiv φ) = a.edge := fun l a A aa la hA => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv.eq_symm_apply]
    refine coneSpace_discrete_hom_ext (by rw [Category.assoc, hφ, aa, SSet.comp_const])
      fun j => ?_
    rw [coneLeg_comp, lφ, ← homSpaceCylinder_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hA, la]
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv φ) (face 2 f F af lf fun j => (s j).d₂)
    (face 0 g G ag lg fun j => (s j).d₀) (face 1 h H ah lh fun j => (s j).d₁)⟩

/-- An endomorphism of a cone whose apex is degenerate is an isomorphism. -/
theorem isIso_homMk_of_apex_eq (e : Edge c c)
    (he : SSet.yonedaEquiv.symm e.edge ≫ pullback.snd _ _ = SSet.const p) :
    IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have := quasicategory_coneSpace_discrete (x := x)
  choose k hk using fun j : ι => exists_homSpaceCylinder_eq (x := p) (y := x j)
    (coneLeg (SSet.yonedaEquiv.symm e.edge) (point j)) ((coneLeg_zero _ _).trans he)
    ((coneLeg_one _ _).trans (by rw [discreteDiagram_app_point]))
  let q : ∀ j, (Δ[0] : SSet.{u}) ⟶ homSpace C p (x j) := fun j => SSet.stdSimplex.δ 1 ≫ k j
  have hv₁ : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm c := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have hv₀ : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm c := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  have hq : ∀ j, homSpaceCylinder (q j) = coneLeg (SSet.yonedaEquiv.symm c) (point j) := fun j => by
    rw [homSpaceCylinder_comp, hk, ← coneLeg_comp, hv₁]
  have hq₀ : ∀ j, SSet.stdSimplex.δ 0 ≫ k j = q j := fun j => homSpaceCylinder_injective (by
    rw [homSpaceCylinder_comp, hk, ← coneLeg_comp, hv₀, hq])
  let E : ∀ j, Edge (SSet.yonedaEquiv (q j)) (SSet.yonedaEquiv (q j)) := fun j =>
    Edge.mk (SSet.yonedaEquiv (k j)) (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm
      ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hq₀ j)))
  let I := fun j => (HomSpaceKan.nonempty_invStruct (E j)).some
  obtain ⟨ψ, hψ, lψ⟩ := exists_lift_of_components fun j => SSet.yonedaEquiv.symm (I j).inv.edge
  have hψv : ∀ (l : Fin 2), (∀ j, SSet.stdSimplex.δ l ≫ SSet.yonedaEquiv.symm (I j).inv.edge =
      q j) →
      SSet.stdSimplex.δ l ≫ ψ = SSet.yonedaEquiv.symm c := fun l h =>
    coneSpace_discrete_hom_ext (by
      rw [Category.assoc, hψ, ← hv₁, Category.assoc, he, SSet.comp_const, SSet.comp_const])
      fun j => by rw [coneLeg_comp, lψ, ← homSpaceCylinder_comp, h, hq]
  let J : Edge c c := Edge.mk (SSet.yonedaEquiv ψ)
    ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hψv 1 fun j => by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, (I j).inv.src_eq, Equiv.symm_apply_apply])).trans
        (Equiv.apply_symm_apply _ _)))
    ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hψv 0 fun j => by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, (I j).inv.tgt_eq, Equiv.symm_apply_apply])).trans
        (Equiv.apply_symm_apply _ _)))
  have hJ : SSet.yonedaEquiv.symm J.edge ≫ pullback.snd _ _ = SSet.const p := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv ψ) ≫ _ = _
    rw [Equiv.symm_apply_apply, hψ]
  have lJ : ∀ j, coneLeg (SSet.yonedaEquiv.symm J.edge) (point j) =
      homSpaceCylinder (SSet.yonedaEquiv.symm (I j).inv.edge) := fun j => by
    change coneLeg (SSet.yonedaEquiv.symm (SSet.yonedaEquiv ψ)) _ = _
    rw [Equiv.symm_apply_apply, lψ]
  have le : ∀ j, coneLeg (SSet.yonedaEquiv.symm e.edge) (point j) =
      homSpaceCylinder (SSet.yonedaEquiv.symm (E j).edge) := fun j => by
    change _ = homSpaceCylinder (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (k j)))
    rw [Equiv.symm_apply_apply, hk]
  have hid : SSet.yonedaEquiv.symm (Edge.id c).edge =
      SSet.stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm c := by
    rw [Edge.id_edge]
    exact (SSet.stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm
  have aid : SSet.yonedaEquiv.symm (Edge.id c).edge ≫ pullback.snd _ _ = SSet.const p := by
    rw [hid, ← hv₁, Category.assoc, Category.assoc, he, SSet.comp_const, SSet.comp_const]
  have lid : ∀ j, coneLeg (SSet.yonedaEquiv.symm (Edge.id c).edge) (point j) =
      homSpaceCylinder (SSet.yonedaEquiv.symm (Edge.id (SSet.yonedaEquiv (q j))).edge) :=
        fun j => by
    rw [hid, coneLeg_comp, ← hq, ← homSpaceCylinder_comp]
    refine congrArg homSpaceCylinder (SSet.yonedaEquiv.injective ?_)
    rw [SSet.stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply, Edge.id_edge]
  obtain ⟨s₁⟩ := nonempty_compStruct_of_components (fun j => (I j).homInvId) he hJ aid le lJ lid
  obtain ⟨s₂⟩ := nonempty_compStruct_of_components (fun j => (I j).invHomId) hJ he aid lJ le lid
  exact ⟨⟨Truncated.HomotopyCategory.homMk J.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj _) _),
    (Truncated.HomotopyCategory.homMk_comp_homMk s₂.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj _) _)⟩⟩

/-- An endomorphism of a cone whose apex is the identity in the homotopy category is an
isomorphism. -/
theorem isIso_homMk_of_homMk_apex_eq_id (e : Edge c c)
    (he : Truncated.HomotopyCategory.homMk (e.map (pullback.snd _ _)).toTruncated = 𝟙 _) :
    IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have := quasicategory_coneSpace_discrete (x := x)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (E := C) (e.map (pullback.snd _ _)) (Edge.id _)
    (Edge.id _)).2 (by
      rw [he]
      exact Category.id_comp _)
  let σ : (Λ[2, 1] : SSet.{u}) ⟶ coneSpace (discreteDiagram x) :=
    horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm e.edge)
        (SSet.yonedaEquiv.symm (Edge.id c).edge) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
          e.tgt_eq,
        (Edge.id c).src_eq])
  have hσ₂ : horn₂₁.ι₀₁ ≫ σ = SSet.yonedaEquiv.symm e.edge := IsPushout.inl_desc _ _ _ _
  have hσ₀ : horn₂₁.ι₁₂ ≫ σ = SSet.yonedaEquiv.symm (Edge.id c).edge := IsPushout.inr_desc _ _ _ _
  obtain ⟨φ, hφ, hw⟩ := exists_filler_coneSpace (i := 1) (by decide) (by decide) σ
    (SSet.yonedaEquiv.symm τ.simplex) (by
      refine horn₂₁.isPushout.hom_ext ?_ ?_
      · rw [← Category.assoc, horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂,
          ← Category.assoc, hσ₂]
        exact (yonedaEquiv_symm_comp _ _).symm
      · rw [← Category.assoc, horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀,
          ← Category.assoc, hσ₀, yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm
            (congrArg Edge.edge (Edge.map_id c (pullback.snd _ _))).symm)
  have f₂ : (coneSpace (discreteDiagram x)).δ 2 (SSet.yonedaEquiv φ) = e.edge := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 2 (by decide), Category.assoc, hφ, hσ₂,
      Equiv.apply_symm_apply]
  have f₀ : (coneSpace (discreteDiagram x)).δ 0 (SSet.yonedaEquiv φ) = (Edge.id c).edge := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 0 (by decide), Category.assoc, hφ, hσ₀,
      Equiv.apply_symm_apply]
  let T := Edge.CompStruct.mk (SSet.yonedaEquiv φ) f₂ f₀
    (e₀₂ := Edge.mk ((coneSpace (discreteDiagram x)).δ 1 (SSet.yonedaEquiv φ))
      ((ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (coneSpace (discreteDiagram x))
          (i := 1) (j := 1) le_rfl) (SSet.yonedaEquiv φ)).symm.trans
        ((congrArg ((coneSpace (discreteDiagram x)).δ 1) f₂).trans e.src_eq))
      ((ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (coneSpace (discreteDiagram x))
          (i := 0) (j := 0) le_rfl) (SSet.yonedaEquiv φ)).trans
        ((congrArg ((coneSpace (discreteDiagram x)).δ 0) f₀).trans (Edge.id c).tgt_eq))) rfl
  have h := Truncated.HomotopyCategory.homMk_comp_homMk T.toTruncated
  rw [show Truncated.HomotopyCategory.homMk (Edge.id c).toTruncated = 𝟙 _ from
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj _) _, Category.comp_id] at h
  rw [h]
  refine isIso_homMk_of_apex_eq _ (p := coneApex c) ?_
  change SSet.yonedaEquiv.symm ((coneSpace (discreteDiagram x)).δ 1 (SSet.yonedaEquiv φ)) ≫ _ = _
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply, Category.assoc, hw,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₁, Edge.id_edge]
  exact (SSet.stdSimplex.σ_comp_yonedaEquiv_symm _ _).symm.trans
    (by rw [yonedaEquiv_symm_zero, SSet.comp_const]; rfl)

/-! ### The criterion -/

/-- The collapse of the square restricts to the first edge at the end `0` of the first factor. -/
theorem lift_const_zero_comp_foldSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ foldSquare =
      SSet.stdSimplex.δ 2 :=
  SSet.yonedaEquiv.injective (by
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl)

/-- The collapse of the square is constant at the end `1` of the first factor. -/
theorem lift_const_one_comp_foldSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ foldSquare =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ SSet.stdSimplex.δ 0 :=
  SSet.yonedaEquiv.injective (by
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl)

/-- The collapse of the square restricts to the long edge at the end `0` of the second factor. -/
theorem lift_id_const_zero_comp_foldSquare :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ foldSquare =
      SSet.stdSimplex.δ 1 :=
  SSet.yonedaEquiv.injective (by
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl)

/-- The collapse of the square restricts to the last edge at the end `1` of the second factor. -/
theorem lift_id_const_one_comp_foldSquare :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ foldSquare =
      SSet.stdSimplex.δ 0 :=
  SSet.yonedaEquiv.injective (by
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl)

variable (π : ∀ j, Edge p (x j))

/-- **The criterion**: a cone through whose legs transformations factor, and with no nontrivial
endomorphism over its legs in the homotopy category, is a limit. -/
theorem isLimitOfDiagram_of_exists_lift (hc : coneApex c = p)
    (hπ : ∀ j, coneLeg (SSet.yonedaEquiv.symm c) (point j) =
        fst _ _ ≫ SSet.yonedaEquiv.symm (π j).edge)
    (hex : ∀ {S : SSet.{u}} (P : S ⟶ C) (ℓ : ι → (S ⊗ Δ[1] ⟶ C)), (∀ j, ι₀ ≫ ℓ j = P) →
      (∀ j, ι₁ ≫ ℓ j = SSet.const (x j)) → ∃ g : S ⊗ Δ[1] ⟶ C, ι₀ ≫ g = P ∧
        ι₁ ≫ g = SSet.const p ∧ ∀ j, IsComposite g (edgeTransformation S (π j)) (ℓ j))
    (huniq : ∀ g : Edge p p, (∀ j, Truncated.HomotopyCategory.homMk g.toTruncated ≫
        Truncated.HomotopyCategory.homMk (π j).toTruncated =
      Truncated.HomotopyCategory.homMk (π j).toTruncated) →
      Truncated.HomotopyCategory.homMk g.toTruncated = 𝟙 _) :
    IsLimitOfDiagram (discreteDiagram x) c := by
  have := quasicategory_coneSpace_discrete (x := x)
  subst hc
  let Q := coneSpace (discreteDiagram x)
  let t : Q ⟶ C := pullback.snd _ _
  let ℓ : ι → (Q ⊗ Δ[1] ⟶ C) := fun j => (β_ Q Δ[1]).hom ≫ coneLeg (𝟙 Q) (point j)
  have hβ : ∀ l : Fin 2, lift (𝟙 Q) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) ≫
      (β_ Q Δ[1]).hom =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) (𝟙 Q) :=
    fun l => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hℓ₀ : ∀ j, ι₀ ≫ ℓ j = t := fun j => by
    rw [ι₀_eq_lift, ← Category.assoc, hβ, coneLeg_zero, Category.id_comp]
  have hℓ₁ : ∀ j, ι₁ ≫ ℓ j = SSet.const (x j) := fun j => by
    rw [ι₁_eq_lift, ← Category.assoc, hβ, coneLeg_one, discreteDiagram_app_point]
  obtain ⟨g, g₀, g₁, hg⟩ := hex t ℓ hℓ₀ hℓ₁
  choose σ hσ₂ hσ₀ hσ₁ using hg
  -- the transformation from the identity to the constant map at `c`
  let h : ι → (Δ[1] ⊗ (Q ⊗ Δ[1]) ⟶ C) := fun j =>
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ foldSquare) ≫ σ j
  have hh₀ : ∀ j, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Q ⊗ Δ[1])) ≫ h j = g := by
    intro j
    rw [← hσ₂ j, ← Category.assoc]
    refine congrArg (· ≫ σ j) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, lift_snd, whiskerLeft_snd, ← lift_const_zero_comp_foldSquare,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ foldSquare) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [SSet.comp_const]
  have hh₁ : ∀ j, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Q ⊗ Δ[1])) ≫ h j =
      SSet.const (x j) := by
    intro j
    have h1 : fst Q Δ[1] ≫ ι₁ ≫ edgeTransformation Q (π j) = SSet.const (x j) := by
      rw [ι₁_edgeTransformation, SSet.comp_const]
    rw [← h1, ι₁_eq_lift, ← hσ₀ j, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ j) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      ← Category.assoc, Category.assoc (fst Q Δ[1]), lift_snd, SSet.comp_const]
    refine Eq.trans ?_ (congrArg (SSet.const (X := Q ⊗ Δ[1]) _ ≫ ·) rfl)
    calc _ = snd Q Δ[1] ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        foldSquare := by
          rw [← Category.assoc]
          refine congrArg (· ≫ foldSquare) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
            simp [SSet.comp_const]
      _ = _ := by rw [lift_const_one_comp_foldSquare, ← Category.assoc, SSet.comp_const]
  obtain ⟨Φ, Φap, Φleg⟩ := exists_lift_coneSpace_discrete g h hh₀ hh₁
  have hside : ∀ (l : Fin 2) (d : (Δ[1] : SSet.{u}) ⟶ Δ[2]) (j : ι),
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) ≫ foldSquare = d →
      Δ[1] ◁ lift (𝟙 Q) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) ≫ h j =
        (β_ Δ[1] Q).hom ≫ (Q ◁ d) ≫ σ j := by
    intro l d j hd
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ j) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [Category.assoc, lift_snd, Category.assoc, whiskerLeft_snd, ← hd, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ foldSquare) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [SSet.comp_const]
  have Φ₀ : ι₀ ≫ Φ = 𝟙 Q := by
    refine coneSpace_discrete_hom_ext (by rw [Category.assoc, Φap, g₀, Category.id_comp])
      fun j => ?_
    rw [coneLeg_comp, Φleg, ι₀_eq_lift, hside 0 _ j lift_id_const_zero_comp_foldSquare, hσ₁]
    exact SymmetricCategory.symmetry_assoc _ _ _
  have Φ₁ : ι₁ ≫ Φ = SSet.const c := by
    rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Q) c, ← yonedaEquiv_symm_zero c]
    refine coneSpace_discrete_hom_ext ?_ fun j => ?_
    · rw [Category.assoc, Φap, g₁, yonedaEquiv_symm_zero, SSet.comp_const, SSet.const_comp]
      rfl
    · rw [coneLeg_comp, coneLeg_comp, Φleg, ι₁_eq_lift,
        hside 1 _ j lift_id_const_one_comp_foldSquare, hσ₀, hπ, whiskerLeft_fst_assoc,
        edgeTransformation, ← Category.assoc]
      exact congrArg (· ≫ SSet.yonedaEquiv.symm (π j).edge) (by simp)
  -- its component at `c` is invertible
  let ev : Q _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ Q ⊗ Δ[1]) := fun v => lift (SSet.const v) (𝟙 _)
  have hev₁ : ∀ v, SSet.stdSimplex.δ 1 ≫ ev v = SSet.yonedaEquiv.symm v ≫ ι₀ := fun v => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, ι₀_fst, lift_fst, SSet.comp_const, Category.comp_id,
        yonedaEquiv_symm_zero]
    · rw [Category.assoc, Category.assoc, ι₀_snd, lift_snd, Category.comp_id, SSet.comp_const,
        SSet.stdSimplex.δ_one_eq_const]
  have hev₀ : ∀ v, SSet.stdSimplex.δ 0 ≫ ev v = SSet.yonedaEquiv.symm v ≫ ι₁ := fun v => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, ι₁_fst, lift_fst, SSet.comp_const, Category.comp_id,
        yonedaEquiv_symm_zero]
    · rw [Category.assoc, Category.assoc, ι₁_snd, lift_snd, Category.comp_id, SSet.comp_const,
        SSet.stdSimplex.δ_zero_eq_const]
  have hevδ : ∀ l : Fin 3, ev c ≫ (Q ◁ SSet.stdSimplex.δ l) =
      lift (SSet.const c) (SSet.stdSimplex.δ l) := fun l =>
    CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst])
      (by rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, lift_snd])
  let e : Edge c c := Edge.mk (SSet.yonedaEquiv (ev c ≫ Φ))
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hev₁, Category.assoc, Φ₀,
      Category.comp_id, Equiv.apply_symm_apply])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hev₀, Category.assoc, Φ₁,
      SSet.comp_const, yonedaEquiv_const])
  have hap : SSet.yonedaEquiv.symm (e.map t).edge = ev c ≫ g := by
    change SSet.yonedaEquiv.symm (t.app _ (SSet.yonedaEquiv (ev c ≫ Φ))) = _
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc, Φap]
  have h0 : ∀ j, ev c ≫ edgeTransformation Q (π j) = SSet.yonedaEquiv.symm (π j).edge := fun j => by
    rw [edgeTransformation, lift_snd_assoc, Category.id_comp]
  have h1 : ∀ j, ev c ≫ ℓ j = SSet.yonedaEquiv.symm (π j).edge := fun j => by
    have hc' : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ Q) = SSet.yonedaEquiv.symm c ≫ 𝟙 Q := by
      rw [Category.comp_id, yonedaEquiv_symm_zero]
    calc ev c ≫ ℓ j = lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          Δ[1] ◁ (SSet.yonedaEquiv.symm c ≫ 𝟙 Q) ≫ coneLeg (𝟙 Q) (point j) := by
          rw [← hc', ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ coneLeg (𝟙 Q) (point j))
            (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [ev, SSet.comp_const]
      _ = _ := by
          rw [← coneLeg_comp, Category.comp_id, Category.comp_id, hπ, lift_fst_assoc,
            Category.id_comp]
  have heid : Truncated.HomotopyCategory.homMk (e.map t).toTruncated = 𝟙 _ := by
    refine huniq _ fun j => (TwoCells.nonempty_compStruct_iff (E := C) _ _ _).1
      ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[2]) ≫ σ j)) ?_ ?_ ?_⟩
    all_goals
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv.eq_symm_apply, ← Category.assoc,
        comp_lift, SSet.comp_const, Category.comp_id]
      refine (congrArg (· ≫ σ j) (hevδ _).symm).trans ((Category.assoc _ _ _).trans ?_)
    · exact (congrArg (ev c ≫ ·) (hσ₂ j)).trans hap.symm
    · exact (congrArg (ev c ≫ ·) (hσ₀ j)).trans (h0 j)
    · exact (congrArg (ev c ≫ ·) (hσ₁ j)).trans (h1 j)
  obtain ⟨E⟩ := nonempty_invStruct_of_isIso_homMk e (isIso_homMk_of_homMk_apex_eq_id e heid)
  -- hence the mapping spaces into `c` are contractible
  intro w
  have := kanComplex_homSpace_of_quasicategory (X := Q) w c
  let H := homSpace Q w c
  let U : H ⊗ Δ[1] ⟶ Q := (β_ H Δ[1]).hom ≫ homSpaceCylinder (𝟙 H)
  have hβH : ∀ l : Fin 2, lift (𝟙 H) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) ≫
      (β_ H Δ[1]).hom =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l)) (𝟙 H) :=
    fun l => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have U₀ : ι₀ ≫ U = SSet.const w := by
    rw [ι₀_eq_lift, ← Category.assoc, hβH, lift_const_zero_homSpaceCylinder]
  have U₁ : ι₁ ≫ U = SSet.const c := by
    rw [ι₁_eq_lift, ← Category.assoc, hβH, lift_const_one_homSpaceCylinder]
  obtain ⟨d, hd₁, hd₂⟩ := exists_interchange U Φ U₀ U₁ Φ₀ Φ₁
  let a : Edge w c := Edge.mk (SSet.yonedaEquiv (ev w ≫ Φ))
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hev₁, Category.assoc, Φ₀,
      Category.comp_id, Equiv.apply_symm_apply])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hev₀, Category.assoc, Φ₁,
      SSet.comp_const, yonedaEquiv_const])
  rw [Category.comp_id, whiskerRight_const_comp c Φ e rfl] at hd₁
  rw [whiskerRight_const_comp w Φ a rfl, SSet.comp_const] at hd₂
  have hd₃ : IsComposite (edgeTransformation H a) (fst H Δ[1] ≫ SSet.const c) d := by
    rw [SSet.comp_const]
    exact hd₂
  have hU : IsComposite U (edgeTransformation H e) (edgeTransformation H a) :=
    hd₁.congr (Homotopic.refl _) (Homotopic.refl _)
      (hd₃.homotopic (isComposite_fst_right _ (ι₁_edgeTransformation _ _)))
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := Q)
    (Truncated.HomotopyCategory.homMk a.toTruncated ≫
      Truncated.HomotopyCategory.homMk E.inv.toTruncated)
  obtain ⟨sb⟩ := (TwoCells.nonempty_compStruct_iff (E := Q) a E.inv b).2 hb.symm
  have hid : IsComposite (edgeTransformation H e) (edgeTransformation H E.inv)
      (fst H Δ[1] ≫ SSet.const c) := by
    rw [← edgeTransformation_id]
    exact isComposite_edgeTransformation H E.homInvId
  have hUb : IsComposite U (fst H Δ[1] ≫ SSet.const c) (edgeTransformation H b) :=
    (IsComposite.assoc hU hid _).2 (isComposite_edgeTransformation H sb)
  obtain ⟨T, T₂, T₀, T₁⟩ := hUb
  obtain ⟨v, hv⟩ := exists_homSpaceCylinder_eq (x := w) (y := c) (Z := (Δ[0] : SSet.{u}))
    (fst _ _ ≫ SSet.yonedaEquiv.symm b.edge)
    (by rw [← Category.assoc, lift_fst, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, b.src_eq, yonedaEquiv_symm_zero])
    (by rw [← Category.assoc, lift_fst, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, b.tgt_eq, yonedaEquiv_symm_zero])
  have hbraid : ∀ l : Fin 3, (SSet.stdSimplex.δ l ▷ H : Δ[1] ⊗ H ⟶ _) ≫ (β_ Δ[2] H).hom ≫ T =
      (β_ Δ[1] H).hom ≫ (H ◁ SSet.stdSimplex.δ l) ≫ T :=
    fun l => BraidedCategory.braiding_naturality_left_assoc _ _ _
  obtain ⟨K, K₀, K₁⟩ := exists_homotopy_of_triangle (X := Q) (x := w) (y := c) (𝟙 H)
    (SSet.stdSimplex.isTerminalObj₀.from H ≫ v) ((β_ Δ[2] H).hom ≫ T)
    ((hbraid 2).trans (by rw [T₂]; exact SymmetricCategory.symmetry_assoc _ _ _))
    ((hbraid 1).trans (by
      rw [T₁, edgeTransformation]
      refine Eq.trans ?_ (homSpaceCylinder_comp (SSet.stdSimplex.isTerminalObj₀.from H) v).symm
      rw [hv, whiskerLeft_fst_assoc, ← Category.assoc]
      exact congrArg (· ≫ SSet.yonedaEquiv.symm b.edge) (by simp)))
    ((hbraid 0).trans (by
      rw [T₀, ← Category.assoc]
      exact congrArg (· ≫ SSet.const c) (by simp)))
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  refine (exists_extension_iff_of_homotopy (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
    (f := s) (g := SSet.stdSimplex.isTerminalObj₀.from _ ≫ v)
    { h := (s ▷ Δ[1]) ≫ K
      h₀ := by
        refine (ι₀_whiskerRight s K).trans ?_
        rw [K₀]
        exact Category.comp_id _
      h₁ := by
        refine (ι₁_whiskerRight s K).trans ((congrArg (s ≫ ·) K₁).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ?_
        exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rel := ?_ }).2 ⟨SSet.stdSimplex.isTerminalObj₀.from _ ≫ v, ?_⟩
  · ext m ⟨⟨a, ha⟩, b⟩
    exact ha.elim
  · rw [← Category.assoc]
    exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The edge of the leg of a cone at an index is the edge of its cylinder. -/
theorem edgeOfArrowVertex_evalAt_coneLegs {X : SSet.{u}} {κ : Type u} {y : κ → X _⦋0⦌}
    (c : (coneSpace (discreteDiagram y)) _⦋0⦌) (j : κ) {b : X _⦋0⦌} (e : Edge b (y j))
    (he : coneLeg (SSet.yonedaEquiv.symm c) (point j) = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge) :
    edgeOfArrowVertex ((evalAt ((ihom Δ[1]).obj X) (point j)).app _ (coneLegs c)) = e.edge := by
  have hL : SSet.yonedaEquiv.symm ((evalAt ((ihom Δ[1]).obj X) (point j)).app _ (coneLegs c)) =
      SSet.yonedaEquiv.symm c ≫ pullback.fst _ _ ≫ evalAt ((ihom Δ[1]).obj X) (point j) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [edgeOfArrowVertex, hL]
  change SSet.yonedaEquiv (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    coneLeg (SSet.yonedaEquiv.symm c) (point j)) = _
  rw [he, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

section Products

variable {A : Type (u + 1)} [Category.{u} A] [HasFiniteProducts A] {W : MorphismProperty A}
  [W.ContainsIdentities] [W.IsStableUnderFiniteProducts] {C : SSet.{u + 1}} [Quasicategory C]
  {L : nerve A ⟶ C}

/-- **Products in a localisation**: the image of an object with morphisms to the factors whose
map to the product is in the class is a limit of the images of the factors. -/
theorem exists_isLimitOfDiagram_of_mem
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) {m : ℕ} {a : Fin m → A}
    {z : A} (p : ∀ i, z ⟶ a i) (hp : W (Pi.lift p)) :
    ∃ c : ConeOver (discreteDiagram fun i : ULift.{u + 1} (Fin m) =>
        L.app (op ⦋0⦌) (nerveEquiv.symm (a i.down))),
      IsLimitOfDiagram _ c ∧ coneApex c = L.app (op ⦋0⦌) (nerveEquiv.symm z) ∧
        ∀ β : Fin m, edgeOfArrowVertex ((evalAt ((ihom Δ[1]).obj C) (point (ULift.up β))).app _
          (coneLegs c)) = (imageEdge L (p β)).edge := by
  obtain ⟨c, hc, hl⟩ := exists_cone
    (x := fun i : ULift.{u + 1} (Fin m) => L.app (op ⦋0⦌) (nerveEquiv.symm (a i.down)))
    (L.app (op ⦋0⦌) (nerveEquiv.symm z)) fun i => imageEdge L (p i.down)
  refine ⟨c, isLimitOfDiagram_of_exists_lift (fun i => imageEdge L (p i.down)) hc hl ?_ ?_, hc,
    fun β => edgeOfArrowVertex_evalAt_coneLegs c _ _ (hl _)⟩
  · intro S P ℓ s t
    obtain ⟨g, g₀, g₁, hg⟩ := exists_lift_of_mem hL p hp P (fun i => ℓ (ULift.up i))
      (fun i => s _) fun i => t _
    exact ⟨g, g₀, g₁, fun j => hg j.down⟩
  · exact fun g hg => eq_id_of_comp_eq hL p hp g fun i => hg (ULift.up i)

end Products

end InfinityCat.ProductLocalization

end
