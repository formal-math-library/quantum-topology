import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Tate
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Sierpinski

/-!
# The affine line as a toric variety

The cones `{0}` and `{a | a ≥ 0}` of `ℤ` form a fan. If a ring spectrum `R` has monoid algebras
`R[q]` and `R[q, q⁻¹]`, the affine line `Spec R[q]` with its open subscheme `Spec R[q, q⁻¹]` is a
toric variety of this fan.

## Main results

* `ComplementaryLemmas.SpectralScheme.AffineLine.exists_fan`: the fan of the affine line.
* `ComplementaryLemmas.SpectralScheme.AffineLine.toricVariety`: the affine line as a toric variety.
-/

open CategoryTheory Opposite TopologicalSpace FurtherNotions AlgebraicGeometry PointedCone
open AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme.AffineLine

open Sierpinski

/-- The origin is a face of the cone `{a | a ≥ 0}`. -/
theorem bot_isFaceOf : (⊥ : PointedCone ℤ ℤ).IsFaceOf (positive ℤ ℤ) :=
  ⟨bot_le, fun {x y c} hx hy hc h => by
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    have h' : c * x + y = 0 := h
    have h₀ := mul_nonneg hc.le hx'
    exact (mul_eq_zero.1 (by linarith : c * x = 0)).resolve_left hc.ne'⟩

theorem one_mem_positive : (1 : ℤ) ∈ positive ℤ ℤ :=
  show (0 : ℤ) ≤ 1 from zero_le_one

theorem positive_ne_bot : positive ℤ ℤ ≠ ⊥ := fun h =>
  one_ne_zero (α := ℤ) (h.le one_mem_positive)

/-- A cone that contains the generator contains the cone `{a | a ≥ 0}`. -/
theorem positive_le {σ : PointedCone ℤ ℤ} (h : 1 ∈ σ) : positive ℤ ℤ ≤ σ := fun v hv => by
  have h' : v • 1 ∈ σ := PointedCone.smul_mem σ hv h
  rwa [smul_eq_mul, mul_one] at h'

/-- **The fan of the affine line** consists of the cones `{0}` and `{a | a ≥ 0}`. -/
theorem exists_fan : ∃ F : RationalPolyhedralFan ℤ, F.cones = {⊥, positive ℤ ℤ} :=
  ⟨{ cones := {⊥, positive ℤ ℤ}
     fg := by
       rintro _ (rfl | rfl)
       · exact Submodule.fg_bot
       · exact ⟨{1}, le_antisymm (Submodule.span_le.2 fun v hv => by
           obtain rfl := Finset.mem_singleton.1 hv
           exact one_mem_positive) fun v hv => positive_le (Submodule.subset_span (by simp)) hv⟩
     saturated := by
       rintro _ (rfl | rfl) n v hn hv
       · exact (smul_eq_zero.1 ((Submodule.mem_bot _).1 hv)).resolve_left hn
       · exact (nsmul_nonneg_iff hn).1 (show 0 ≤ n • v from hv)
     salient := by
       rintro _ (rfl | rfl) v hv hv'
       · exact hv
       · exact le_antisymm (neg_nonneg.1 hv') hv
     face_mem := by
       rintro _ (rfl | rfl) τ hτ
       · exact Or.inl (le_bot_iff.1 hτ.le)
       · refine or_iff_not_imp_left.2 fun hne => le_antisymm hτ.le (positive_le ?_)
         obtain ⟨v, hv, h₀⟩ := (Submodule.ne_bot_iff τ).1 hne
         refine hτ.mem_of_smul_add_mem (a := v) (y := 0) one_mem_positive (zero_mem _)
           (lt_of_le_of_ne (hτ.le hv) h₀.symm) ?_
         rwa [add_zero, smul_eq_mul, mul_one]
     inf_isFaceOf := by
       rintro _ (rfl | rfl) _ (rfl | rfl)
       · rw [inf_idem]
         exact .refl _
       · rw [bot_inf_eq]
         exact .refl _
       · rw [inf_bot_eq]
         exact bot_isFaceOf
       · rw [inf_idem]
         exact .refl _ }, rfl⟩

/-- The dual cone of a smaller cone comes from that of a larger one by inverting an element. -/
theorem exists_mem_latticeDual {σ τ : PointedCone ℤ ℤ} (hσ : σ = ⊥ ∨ σ = positive ℤ ℤ)
    (hτ : τ = ⊥ ∨ τ = positive ℤ ℤ) (h : σ ≤ τ) : ∃ q ∈ latticeDual τ, -q ∈ latticeDual σ ∧
      ∀ u ∈ latticeDual σ, ∃ n : ℕ, n • q + u ∈ latticeDual τ := by
  obtain rfl | hne := eq_or_ne σ τ
  · exact ⟨0, zero_mem _, neg_zero (G := Module.Dual ℤ ℤ) ▸ zero_mem _, fun u hu =>
      ⟨0, by rwa [zero_smul, zero_add]⟩⟩
  · have hτ' : τ = positive ℤ ℤ := hτ.resolve_left fun h' => hne (h'.symm ▸ le_bot_iff.1 (h' ▸ h))
    have hσ' : σ = ⊥ := hσ.resolve_right fun h' => hne (h'.trans hτ'.symm)
    subst hτ' hσ'
    refine ⟨LinearMap.id, fun v hv => hv, fun v hv => ?_, fun u _ => ⟨(u 1).natAbs, fun v hv => ?_⟩⟩
    · obtain rfl : v = 0 := hv
      exact le_rfl
    · have hv' : 0 ≤ v := hv
      have hu : u v = v * u 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      change 0 ≤ (u 1).natAbs • v + u v
      rw [hu, nsmul_eq_mul, mul_comm, ← mul_add]
      exact mul_nonneg hv' (by omega)

variable {R : CommutativeRingSpectrum} {F : RationalPolyhedralFan ℤ}
  (hF : F.cones = {⊥, positive ℤ ℤ})

/-- The two cones, as a functor on truth values. -/
def cone : Prop ⥤ F.cones :=
  Monotone.functor (f := fun c => ⟨⨆ _ : c, positive ℤ ℤ, by
    rw [hF]
    by_cases h : c
    · exact Or.inr (iSup_pos h)
    · exact Or.inl (iSup_neg h)⟩) fun _ _ h => Subtype.mk_le_mk.2 (iSup_const_mono h)

variable {G : F.conesᵒᵖ ⥤ Under R} {χ : dualMonoids F.cones ⟶ G ⋙ Under.forget R ⋙ strictPoints}
  (h : ∀ σ, IsMonoidAlgebra (G.obj σ).hom (χ.app σ).hom)

include hF h

theorem exists_inverts {σ τ : F.cones} (i : σ ⟶ τ) : ∃ q, Inverts (G.map i.op).right q := by
  obtain ⟨q, hq, hq', hn⟩ := exists_mem_latticeDual (hF.le σ.2) (hF.le τ.2) (leOfHom i)
  refine ⟨_, inverts_of_isMonoidAlgebra (φ := (G.obj (op τ)).hom) (χ := (χ.app (op τ)).hom)
    (χ' := (χ.app (op σ)).hom) (ι := ((dualMonoids F.cones).map i.op).hom)
    (fun m => (ConcreteCategory.congr_hom (χ.naturality i.op) m).symm) (h _) ?_ ?_
    (q := Multiplicative.ofAdd ⟨q, hq⟩) ?_ ?_⟩
  · exact (congrArg (IsMonoidAlgebra · _) (Under.w _)).mpr (h _)
  · exact fun a b hab => Subtype.ext
      (congrArg (Subtype.val (p := (· ∈ latticeDual (σ : PointedCone ℤ ℤ)))) hab)
  · exact .of_mul_eq_one (Multiplicative.ofAdd ⟨-q, hq'⟩) (Subtype.ext (add_neg_cancel q))
  · intro u
    obtain ⟨n, hn⟩ := hn u.toAdd.1 u.toAdd.2
    exact ⟨n, Multiplicative.ofAdd ⟨_, hn⟩, Subtype.ext rfl⟩

omit h in
theorem ne_bot_iff {ρ σ τ : F.cones} (e : (ρ : PointedCone ℤ ℤ) = ↑σ ⊓ ↑τ) :
    (ρ : PointedCone ℤ ℤ) ≠ ⊥ ↔ (σ : PointedCone ℤ ℤ) ≠ ⊥ ∧ (τ : PointedCone ℤ ℤ) ≠ ⊥ := by
  rw [e]
  refine ⟨fun h => ⟨fun h' => h (by rw [h', bot_inf_eq]), fun h' => h (by rw [h', inf_bot_eq])⟩,
    fun h => ?_⟩
  rw [(hF.le σ.2).resolve_left h.1, (hF.le τ.2).resolve_left h.2, inf_idem]
  exact positive_ne_bot

omit hF h in
/-- The open sets of the space `Prop` for the cones: the open point for `{0}`, and everything for
the other cone. -/
def chart (F : RationalPolyhedralFan ℤ) : F.cones ⥤ Opens Prop :=
  Monotone.functor (f := fun σ => ⟨{p | p ∨ (σ : PointedCone ℤ ℤ) ≠ ⊥},
    (isOpen_iff_continuous_mem.2 continuous_id).union isOpen_const⟩)
    fun _ _ h _ hp => hp.imp_right fun hσ => ne_bot_of_le_ne_bot hσ h

omit h in
/-- The open set of a cone determines the cone. -/
theorem cone_chart (σ : F.cones) : (cone hF).obj (closedPoint.obj ((chart F).obj σ)) = σ := by
  obtain ⟨σ, hσ⟩ := σ
  refine Subtype.ext ?_
  obtain rfl | rfl := hF.le hσ
  · exact iSup_neg fun h => h.elim id fun h => h rfl
  · exact iSup_pos (Or.inr positive_ne_bot)

omit hF in
theorem isMonoidAlgebra_eqToHom {σ τ : F.cones} (e : σ = τ) : IsMonoidAlgebra (G.obj (op σ)).hom
    (χ.app (op τ) ≫ (G ⋙ Under.forget R ⋙ strictPoints).map (eqToHom e).op).hom := by
  subst e
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  exact h _

/-- **The affine line** over a ring spectrum `R` as a toric variety. -/
def toricVariety : ToricVariety R F :=
  have : ∀ c, IsOpenImmersion (Spec.map (restriction ((cone hF).op ⋙ G ⋙ Under.forget R) c)) :=
    fun c => (exists_inverts hF h _).choose_spec.isOpenImmersion
  { total := CostructuredArrow.mk (S := functions)
      (Y := specPair ((cone hF).op ⋙ G ⋙ Under.forget R) fun i =>
        (exists_inverts hF h _).choose_spec.isFlatMap)
      (G.obj (op ((cone hF).obj (closedPoint.obj ⊤)))).hom.op
    chart := chart F
    isAffineFor σ := isAffineFor_toPairSpace _ ⟨True, Or.inl trivial⟩
    iSup_chart := top_le_iff.1 (le_trans (fun p _ => Or.inr positive_ne_bot)
      (le_iSup (chart F).obj ⟨positive ℤ ℤ, hF.ge (Or.inr rfl)⟩))
    chart_inf ρ σ τ e := Opens.ext (Set.ext fun p =>
      (or_congr_right (ne_bot_iff hF e)).trans or_and_left)
    character :=
      { app σ := χ.app σ ≫ (G ⋙ Under.forget R ⋙ strictPoints).map
          (eqToHom (cone_chart hF σ.unop)).op
        naturality σ τ f := by
          let H := G ⋙ Under.forget R ⋙ strictPoints
          refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (χ.naturality f)).trans ?_)
          refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
            (Category.assoc _ _ _).symm)
          exact (H.map_comp _ _).symm.trans (H.map_comp (eqToHom (cone_chart hF σ.unop)).op
            ((cone hF).map (closedPoint.map ((chart F).map f.unop))).op) }
    isMonoidAlgebra σ := (congrArg (IsMonoidAlgebra · _) (Under.w _)).mpr
      (isMonoidAlgebra_eqToHom h (cone_chart hF σ)) }

end ComplementaryLemmas.SpectralScheme.AffineLine
