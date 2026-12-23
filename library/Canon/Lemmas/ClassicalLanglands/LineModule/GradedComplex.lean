import Canon.Lemmas.ClassicalLanglands.LineModule.Graded

/-!
# The graded complex of a direct image along the projective line
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

/-- Homology of maps that correspond under isomorphisms. -/
def LinearMap.homologyEquiv {S A B C A' B' : Type*} [Ring S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] [AddCommGroup A'] [Module S A']
    [AddCommGroup B'] [Module S B'] {f : A →ₗ[S] B} {g : B →ₗ[S] C} {f' : A' →ₗ[S] B'}
    {g' : B' →ₗ[S] C} (e : B ≃ₗ[S] B') (hg : ∀ x, g' (e x) = g x)
    (hf : (LinearMap.range f).map e.toLinearMap = LinearMap.range f') :
    f.Homology g ≃ₗ[S] f'.Homology g' :=
  Submodule.Quotient.equiv _ _ (e.ofSubmodules (LinearMap.ker g) (LinearMap.ker g') (by
      ext y
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
        LinearMap.mem_ker, hg])) (by
    ext ⟨y, hy⟩
    rw [Submodule.mem_map_equiv]
    change e.symm y ∈ LinearMap.range f ↔ y ∈ LinearMap.range f'
    rw [← hf, Submodule.mem_map_equiv])

namespace LineSheaf.FormMap.LineFiltration

variable {R D M₀ M₁ M : Type*} [CommRing R] [Ring D] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  {L : LineSheaf D M₀ M₁ M} {f : L.FormMap} {Φ : DifferentialFrame R D n} (F : f.LineFiltration Φ)

/-- The filtration of pairs of sections over the charts. -/
abbrev source : Φ.Filtration (M₀ × M₁) := F.fil₀.raise.prod F.fil₁.raise

/-- The filtration of forms over the charts and sections over the intersection. -/
abbrev middle : Φ.Filtration (M₀ × M₁ × M) := F.fil₀.prod (F.fil₁.prod F.fil.raise)

/-- The graded module of the sections over the charts. -/
def grSource : F.source.Gr ≃ₗ[MvPolynomial (Fin n) R] F.fil₀.Gr × F.fil₁.Gr :=
  (grProd _ _).trans (F.fil₀.grRaise.symm.prodCongr F.fil₁.grRaise.symm)

/-- The graded module of the forms over the charts and the sections over the intersection. -/
def grMiddle : F.middle.Gr ≃ₗ[MvPolynomial (Fin n) R] F.fil₀.Gr × F.fil₁.Gr × F.fil.Gr :=
  (grProd _ _).trans ((LinearEquiv.refl _ _).prodCongr
    ((grProd _ _).trans ((LinearEquiv.refl _ _).prodCongr F.fil.grRaise.symm)))

theorem d_mem : ∀ j, ∀ x ∈ F.source.level j, f.d x ∈ F.middle.level j := by
  intro j x hx
  have hx := mem_prod_level.1 hx
  refine mem_prod_level.2 ⟨F.op₀_mem _ _ hx.1, mem_prod_level.2 ⟨F.op₁_mem _ _ hx.2, ?_⟩⟩
  exact sub_mem (F.res₀_mem _ _ hx.1) (F.res₁_mem _ _ hx.2)

theorem e_mem : ∀ j, ∀ x ∈ F.middle.level j, f.e x ∈ F.fil.level j := by
  intro j x hx
  have hx := mem_prod_level.1 hx
  have hx' := mem_prod_level.1 hx.2
  rw [e_apply]
  exact add_mem (F.res₀_mem _ _ hx.1) (sub_mem (F.coord_symm_mem _ _ (F.coord_symm_mem _ _
    (F.res₁_mem _ _ hx'.1))) (F.op_mem _ _ hx'.2))

theorem grSource_cls (j : ℕ) (x : F.source.level (j + 1)) : F.grSource (F.source.cls j x) =
    (F.fil₀.grRaise.symm (F.fil₀.raise.cls j ⟨x.1.1, (mem_prod_level.1 x.2).1⟩),
      F.fil₁.grRaise.symm (F.fil₁.raise.cls j ⟨x.1.2, (mem_prod_level.1 x.2).2⟩)) :=
  congrArg (F.fil₀.grRaise.symm.prodCongr F.fil₁.grRaise.symm) (grProd_cls _ _ j x)

theorem grMiddle_cls (j : ℕ) (x : F.middle.level (j + 1)) : F.grMiddle (F.middle.cls j x) =
    (F.fil₀.cls j ⟨x.1.1, (mem_prod_level.1 x.2).1⟩,
      F.fil₁.cls j ⟨x.1.2.1, (mem_prod_level.1 (mem_prod_level.1 x.2).2).1⟩,
      F.fil.grRaise.symm (F.fil.raise.cls j
        ⟨x.1.2.2, (mem_prod_level.1 (mem_prod_level.1 x.2).2).2⟩)) := by
  refine (congrArg (fun z => (z.1, (grProd F.fil₁ F.fil.raise z.2).1,
    F.fil.grRaise.symm (grProd F.fil₁ F.fil.raise z.2).2)) (grProd_cls _ _ j x)).trans ?_
  exact congrArg (fun z => (_, z.1, F.fil.grRaise.symm z.2)) (grProd_cls F.fil₁ F.fil.raise j
    ⟨x.1.2, (mem_prod_level.1 x.2).2⟩)

theorem raise_res₀_mem : ∀ j, ∀ x ∈ F.fil₀.raise.level j, L.res₀ x ∈ F.fil.raise.level j :=
  fun j => F.res₀_mem (j - 1)

theorem raise_res₁_mem : ∀ j, ∀ x ∈ F.fil₁.raise.level j, L.res₁ x ∈ F.fil.raise.level j :=
  fun j => F.res₁_mem (j - 1)

theorem grCoord_symm_cls (j : ℕ) (x : F.fil.level (j + 1)) :
    F.grCoord.symm (F.fil.cls j x) = F.fil.cls j ⟨L.coord.symm x, F.coord_symm_mem _ _ x.2⟩ :=
  grMap_cls _ _ _ _ _ _

/-- The graded map of the second differential. -/
theorem symbol_e_grMiddle (y : F.middle.Gr) :
    F.symbol.e (F.grMiddle y) = grMap _ _ _ F.e_mem y := by
  refine LinearMap.congr_fun (f := F.symbol.e ∘ₗ F.grMiddle.toLinearMap)
    (gr_linearMap_ext fun j x => ?_) y
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, grMiddle_cls, e_apply, grMap_cls]
  have h0 : F.symbol.op (F.fil.grRaise.symm (F.fil.raise.cls j
      ⟨x.1.2.2, (mem_prod_level.1 (mem_prod_level.1 x.2).2).2⟩)) = F.fil.cls j
        ⟨f.op x.1.2.2, F.op_mem _ _ (mem_prod_level.1 (mem_prod_level.1 x.2).2).2⟩ := by
    refine (congrArg (grMap _ _ _ F.op_mem) (F.fil.grRaise.apply_symm_apply _)).trans ?_
    exact grMap_cls _ _ _ _ _ _
  have h1 : F.gr.coord.symm (F.gr.coord.symm (F.gr.res₁ (F.fil₁.cls j
      ⟨x.1.2.1, (mem_prod_level.1 (mem_prod_level.1 x.2).2).1⟩))) = F.fil.cls j
        ⟨L.coord.symm (L.coord.symm (L.res₁ x.1.2.1)), F.coord_symm_mem _ _ (F.coord_symm_mem _ _
          (F.res₁_mem _ _ (mem_prod_level.1 (mem_prod_level.1 x.2).2).1))⟩ := by
    refine (congrArg (fun z => F.grCoord.symm (F.grCoord.symm z)) (F.grRes₁_cls _ _)).trans ?_
    rw [grCoord_symm_cls, grCoord_symm_cls]
  rw [h0, h1, show F.gr.res₀ _ = _ from F.grRes₀_cls _ _, ← map_sub, ← map_add]
  exact F.fil.cls_congr rfl (e_apply f x.1).symm

/-- The graded map of the first differential. -/
theorem symbol_d_grSource (y : F.source.Gr) :
    F.symbol.d (F.grSource y) = F.grMiddle (grMap _ _ _ F.d_mem y) := by
  refine LinearMap.congr_fun (f := F.symbol.d ∘ₗ F.grSource.toLinearMap)
    (g := F.grMiddle.toLinearMap ∘ₗ grMap _ _ _ F.d_mem) (gr_linearMap_ext fun j x => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    grSource_cls, grMap_cls, grMiddle_cls, d_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg (grMap _ _ _ F.op₀_mem) (F.fil₀.grRaise.apply_symm_apply _)).trans
      (grMap_cls _ _ _ _ _ _)
  · exact (congrArg (grMap _ _ _ F.op₁_mem) (F.fil₁.grRaise.apply_symm_apply _)).trans
      (grMap_cls _ _ _ _ _ _)
  · refine F.fil.grRaise.injective ?_
    have h0 := grRaise_grMap _ _ _ F.res₀_mem F.raise_res₀_mem (F.fil₀.grRaise.symm
      (F.fil₀.raise.cls j ⟨x.1.1, (mem_prod_level.1 x.2).1⟩))
    have h1 := grRaise_grMap _ _ _ F.res₁_mem F.raise_res₁_mem (F.fil₁.grRaise.symm
      (F.fil₁.raise.cls j ⟨x.1.2, (mem_prod_level.1 x.2).2⟩))
    rw [LinearEquiv.apply_symm_apply, grMap_cls] at h0 h1
    rw [LinearEquiv.apply_symm_apply]
    refine (map_sub _ _ _).trans ((congrArg₂ (· - ·) h0 h1).trans ?_)
    rw [← map_sub]
    rfl

/-- The kernel of the graded complex. -/
def grKer : LinearMap.ker (grMap _ _ _ F.d_mem) ≃ₗ[MvPolynomial (Fin n) R]
    LinearMap.ker F.symbol.d :=
  F.grSource.ofSubmodules _ _ (by
    ext y
    obtain ⟨y, rfl⟩ := F.grSource.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker,
      symbol_d_grSource, LinearEquiv.map_eq_zero_iff])

/-- The homology of the graded complex. -/
def grHomology : (grMap _ _ _ F.d_mem).Homology (grMap _ _ _ F.e_mem) ≃ₗ[MvPolynomial (Fin n) R]
    F.symbol.d.Homology F.symbol.e :=
  LinearMap.homologyEquiv F.grMiddle (fun y => F.symbol_e_grMiddle y) (by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨F.grSource x, F.symbol_d_grSource x⟩
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨F.grSource.symm x, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, ← symbol_d_grSource, LinearEquiv.apply_symm_apply])

theorem range_grMap_e : LinearMap.range (grMap _ _ _ F.e_mem) = LinearMap.range F.symbol.e := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, F.symbol_e_grMiddle x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨F.grMiddle.symm x, by rw [← symbol_e_grMiddle, LinearEquiv.apply_symm_apply]⟩

end LineSheaf.FormMap.LineFiltration
