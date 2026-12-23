import Canon.AlgebraicTopology.Spectrum.Diagram.StableModel
import Mathlib.Topology.Connected.TotallyDisconnected
import Canon.Models.SpectrumSmashPlus

section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra OnePoint

universe u

namespace MatrixGroupSpectrum.StableModelSanity

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

theorem isWeakHomotopyEquiv_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ⟩ := Quotient.exact h
    exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
  · rintro ⟨y⟩
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      exact ContinuousMap.ext fun t => hgf _
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
      congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩

theorem homotopyGroupMap_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(B, C)) (k : ℕ) (a : A) :
    (g.comp f).homotopyGroupMap k a = g.homotopyGroupMap k (f a) ∘ f.homotopyGroupMap k a := by
  funext x
  obtain ⟨p⟩ := x
  rfl

theorem isWeakHomotopyEquiv_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : C(A, B)} {g : C(B, C)} (hf : f.IsWeakHomotopyEquiv)
    (hg : g.IsWeakHomotopyEquiv) : (g.comp f).IsWeakHomotopyEquiv := by
  refine ⟨?_, fun k a => ?_⟩
  · convert hg.1.comp hf.1 using 1
    funext x
    obtain ⟨x⟩ := x
    rfl
  · change Function.Bijective ((g.comp f).homotopyGroupMap k a)
    rw [homotopyGroupMap_comp]
    exact (hg.2 k (f a)).comp (hf.2 k a)

/-- A map between spaces with at most one point, the source nonempty, is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquiv_of_allEq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (hA : ∀ a b : A, a = b) (hB : ∀ a b : B, a = b) (f : C(A, B)) (a : A) :
    f.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_inverse f (ContinuousMap.const _ a) (fun _ => hA _ _) fun _ => hB _ _

/-- A map to a space with at most one point from a space with two points in different path
components is not a weak homotopy equivalence (not injective on `π₀`). -/
theorem not_isWeakHomotopyEquiv_of_allEq {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (hB : ∀ a b : B, a = b) (a b : A) (φ : C(A, Bool))
    (ha : φ a = true) (hb : φ b = false) : ¬ f.IsWeakHomotopyEquiv := fun h => by
  have hq : ZerothHomotopy.mk a = ZerothHomotopy.mk b :=
    h.1.1 (congrArg ZerothHomotopy.mk (hB (f a) (f b)))
  obtain ⟨γ⟩ := Quotient.exact hq
  have := PreconnectedSpace.constant inferInstance (f := fun t : unitInterval => φ (γ t))
    (φ.continuous.comp γ.continuous) (x := 0) (y := 1)
  exact Bool.noConfusion (ha.symm.trans ((congrArg φ γ.source.symm).trans
    (this.trans ((congrArg φ γ.target).trans hb))))

/-- The level spaces: `Bool` at level `0`, the point `{false}` above. -/
abbrev LevelZero (n : ℕ) : Type := {b : Bool // n = 0 ∨ b = false}

theorem levelZero_eq {n : ℕ} (hn : n ≠ 0) (a b : LevelZero n) : a = b :=
  Subtype.ext ((a.2.resolve_left hn).trans (b.2.resolve_left hn).symm)

open scoped Classical in
/-- `X₀ = Bool` based at `false`, `Xₙ = ∗` for `n > 0`, trivial actions; the only nonconstant
structure map is `σ : X₀ ∧ S⁰ → X₀`, `x ∧ v ↦ x` (`v ≠ ∞`). -/
def levelZeroSpectrum (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) :
    MatrixGroupSpectrum.{0} ℝ G where
  X := LevelZero
  base _ := ⟨false, Or.inr rfl⟩
  act _ _ x := x
  σ _ _ k _ x v := ⟨x.1 && decide (k = 0) && decide (v ≠ ∞), by
    by_cases hk : k = 0 <;> simp [hk]⟩
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hk : k = 0
    · obtain rfl : m = 0 := by omega
      exact continuous_of_discreteTopology
    · convert continuous_const (y := (⟨false, Or.inr rfl⟩ : LevelZero k)) using 1
      funext p
      exact Subtype.ext (by simp [hk])
  σ_base _ _ _ _ _ := Subtype.ext (by simp)
  σ_infty _ _ _ _ _ := Subtype.ext (by simp)
  σ_zero n x := Subtype.ext (by
    rcases x with ⟨b, rfl | rfl⟩ <;> simp)
  σ_assoc n m p k l h₁ h₂ x a b := Subtype.ext (by
    by_cases hl : l = 0
    · have hk : k = 0 := by omega
      simp [hl, hk]
    · simp [hl])
  σ_equivariant _ _ _ _ _ _ _ _ x v := Subtype.ext (by
    induction v using OnePoint.rec <;> simp)

/-- The point `true ∈ X₀` and the test map `X₀ → Bool`. -/
def levelZeroTrue : LevelZero 0 := ⟨true, Or.inl rfl⟩

section Classes

end Classes

section GeneratingSet

variable (T : SpaceTensor.{u} G) (P : ∀ n, FreeOnSphere.{u} G (n + 1) 1)
  (Q : ∀ n, FreeOnSphere.{u} G n 0) (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G)
  (adj : ∀ n, F n ⊣ spaceEval n)

/-- `FJ ⊆ K`. Catches `K` taken as the maps `kₙ □ i` alone.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem relativeGenerating_le_stableGenerating (Igen Jgen : MorphismProperty TopCat.{u}) :
    generatingMapsOn (fun n : ℕ => spaceEval n) Set.univ F adj Jgen ≤
      stableGeneratingAcyclicQCofibrations T P Q F adj Igen Jgen :=
  le_sup_left

/-- Degenerate `I = ∅`: then every `Kₙ` is empty and `K = FJ`. Catches `Kₙ` built from all maps
of spaces rather than from `I`.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem stableGenerating_bot_le (Jgen : MorphismProperty TopCat.{u}) :
    stableGeneratingAcyclicQCofibrations T P Q F adj ⊥ Jgen ≤
      generatingMapsOn (fun n : ℕ => spaceEval n) Set.univ F adj Jgen := by
  rintro _ _ f (hf | ⟨n, M, inl, inr, _, A, B, i, hi, _⟩)
  · exact hf
  · exact (hi : False).elim

/-- The constructor of `K`, restated: `kₙ □ i ∈ K` for `kₙ` the free end
(`1`) of a mapping cylinder glued at `0` along `λₙ`.
Catches `kₙ` taken at the glued end (where it is `λₙ` followed by `FₙS⁰ → Mλₙ`).
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem pushoutProduct_mem (Igen Jgen : MorphismProperty TopCat.{u}) (n : ℕ)
    (M : MatrixGroupSpectrum.{u} ℝ G) (inl : _ ⟶ M) (inr : (Q n).obj ⟶ M)
    (h : IsPushout (T.endInclusion (P n).obj 0) (lambda (P n) (Q n)) inl inr) {A B : TopCat.{u}}
    (i : A ⟶ B) (hi : Igen i) (po : T.obj.PushoutObjObj (T.endInclusion (P n).obj 1 ≫ inl) i) :
    stableGeneratingAcyclicQCofibrations T P Q F adj Igen Jgen po.ι :=
  Or.inr ⟨n, M, inl, inr, h, A, B, i, hi, po, rfl⟩

/-- The end inclusion is `x ↦ x ∧ t` levelwise (through the identification `(X ∧ A₊)ₘ ≅ Xₘ ∧ A₊`).
Catches an end inclusion not at `t`, or a smash with spaces not identified levelwise.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem levelHomeo_endInclusion (X : MatrixGroupSpectrum.{u} ℝ G) (t : unitInterval) (m : ℕ)
    (x : X.X m) :
    T.levelHomeo X _ m ((T.endInclusion X t).f m x) =
      SmashProduct.mk _ _ x (Sum.inl (ULift.up t)) := by
  change T.levelHomeo X _ m (((T.obj.obj X).map _).f m ((T.unit.hom.app X).f m x)) = _
  rw [T.levelHomeo_mapRight, T.levelHomeo_unit]
  rfl

/-- `F_m(𝔻ᵐ → 𝔻ᵐ × I, x ↦ (x, 0)) ∈ K` for every `m` (level = disk dimension; diagonal
members of `FJ`). Catches `J` left empty (or free).
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem freeDiskCylinder_mem_ofDisks (m : ℕ) :
    stableGeneratingAcyclicQCofibrationsOfDisks T P Q F adj
      ((F m).map (TopCat.ofHom (Y := TopCat.of (TopCat.disk.{u} m × unitInterval))
        ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩)) :=
  Or.inl ⟨m, Set.mem_univ m, MorphismProperty.strictMap.map (MorphismProperty.ofHoms.mk m)⟩

/-- `kₙ □ (∂𝔻ᵐ → 𝔻ᵐ) ∈ K` for every `n`, `m`, every mapping cylinder glued at `0` along `λₙ` and
every Leibniz pushout. Catches `I` left empty (or free).
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem pushoutProduct_diskBoundary_mem_ofDisks (n m : ℕ) (M : MatrixGroupSpectrum.{u} ℝ G)
    (inl : _ ⟶ M) (inr : (Q n).obj ⟶ M)
    (h : IsPushout (T.endInclusion (P n).obj 0) (lambda (P n) (Q n)) inl inr)
    (po : T.obj.PushoutObjObj (T.endInclusion (P n).obj 1 ≫ inl)
      (TopCat.diskBoundaryInclusion.{u} m)) :
    stableGeneratingAcyclicQCofibrationsOfDisks T P Q F adj po.ι :=
  Or.inr ⟨n, M, inl, inr, h, _, _, _, MorphismProperty.ofHoms.mk m, po, rfl⟩

/-- `K` at the source's `I`, `J` is the least of the auxiliary classes at `Igen ⊇ I`, `Jgen ⊇ J`.
Catches `I` or `J` taken larger than the source's sets.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem stableGeneratingOfDisks_le (Igen Jgen : MorphismProperty TopCat.{u})
    (hI : ∀ m : ℕ, Igen (TopCat.diskBoundaryInclusion.{u} m))
    (hJ : ∀ m : ℕ, Jgen (TopCat.ofHom (Y := TopCat.of (TopCat.disk.{u} m × unitInterval))
      ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩)) :
    stableGeneratingAcyclicQCofibrationsOfDisks T P Q F adj ≤
      stableGeneratingAcyclicQCofibrations T P Q F adj Igen Jgen := by
  rintro _ _ f (⟨d, hd, hf⟩ | ⟨n, M, inl, inr, h, A, B, i, hi, po, hpo⟩)
  · cases hf with
    | map hj =>
      cases hj with
      | mk m => exact Or.inl ⟨d, hd, MorphismProperty.strictMap.map (hJ m)⟩
  · cases hi with
    | mk m => exact Or.inr ⟨n, M, inl, inr, h, _, _, _, hI m, po, hpo⟩

/-- The identification `(X ∧ A₊)ₘ ≅ Xₘ ∧ A₊` sends the base point to the base point (read off
`σ(w, ∞) = ∗`). Catches an identification that moves the base point.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem levelHomeo_base (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) (m : ℕ) :
    T.levelHomeo X A m (((T.obj.obj X).obj A).base m) = SmashProduct.base _ _ := by
  have h := T.levelHomeo_σ X A m 0 (((T.obj.obj X).obj A).base m) ∞
  rw [MatrixGroupSpectrum.σ_infty] at h
  refine h.trans ?_
  generalize T.levelHomeo X A m _ = w
  obtain ⟨q⟩ := w
  exact SpectrumSmashPlus.smash_sound (Or.inl (X.σ_infty m 0 _ rfl q.1)) (Or.inl rfl)

/-- For every `T : SpaceTensor G`, a map `X ∧ A₊ → Y` is determined by its restrictions along
`x ↦ x ∧ a`, `a ∈ A` (the injective half of MMSS (1.2) (stated there for D-spaces), for `A₊`).
Catches a tensor whose levels hold points other than the `x ∧ a`.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem hom_ext_of_pointInclusion {X Y : MatrixGroupSpectrum.{u} ℝ G} {A : TopCat.{u}}
    (φ ψ : (T.obj.obj X).obj A ⟶ Y)
    (h : ∀ a : A, T.unit.hom.app X ≫
        (T.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ a)) ≫ φ =
      T.unit.hom.app X ≫ (T.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ a)) ≫ ψ) :
    φ = ψ := by
  refine SpectrumSmashPlus.hom_ext (funext fun m => funext fun w => ?_)
  obtain ⟨w, rfl⟩ := (T.levelHomeo X A m).symm.surjective w
  obtain ⟨x, a | a⟩ := w
  · have e : (T.levelHomeo X A m).symm (SmashProduct.mk _ _ x (Sum.inl a)) =
        (T.unit.hom.app X ≫ (T.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ a))).f m x := by
      apply (T.levelHomeo X A m).injective
      refine ((T.levelHomeo X A m).apply_symm_apply _).trans ?_
      change _ = T.levelHomeo X A m (((T.obj.obj X).map _).f m ((T.unit.hom.app X).f m x))
      rw [T.levelHomeo_mapRight, T.levelHomeo_unit]
      rfl
    exact (congrArg (φ.f m) e).trans ((congrArg (fun χ : X ⟶ Y => χ.f m x) (h a)).trans
      (congrArg (ψ.f m) e).symm)
  · have e : (T.levelHomeo X A m).symm (SmashProduct.mk _ _ x (Sum.inr a)) =
        ((T.obj.obj X).obj A).base m := by
      apply (T.levelHomeo X A m).injective
      refine ((T.levelHomeo X A m).apply_symm_apply _).trans ?_
      rw [levelHomeo_base]
      exact SpectrumSmashPlus.smash_sound (Or.inr rfl) (Or.inl rfl)
    exact (congrArg (φ.f m) e).trans (((φ.f_base m).trans (ψ.f_base m).symm).trans
      (congrArg (ψ.f m) e).symm)

/-- For every `T : SpaceTensor G`, the two ends `x ↦ x ∧ s` and `x ↦ x ∧ t` of `X ∧ I₊` differ
when `X` has a point `x ≠ ∗` and `s ≠ t`. Catches a tensor that ignores the space.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem endInclusion_ne (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (x : X.X m)
    (hx : x ≠ X.base m) {s t : unitInterval} (hst : s ≠ t) :
    T.endInclusion X s ≠ T.endInclusion X t := fun h =>
  SpectrumSmashPlus.smash_mk_inl_ne hx (fun e => hst (congrArg ULift.down e))
    ((levelHomeo_endInclusion T X s m x).symm.trans
      ((congrArg (fun φ => T.levelHomeo X _ m (φ.f m x)) h).trans
        (levelHomeo_endInclusion T X t m x)))

end GeneratingSet

section LoopComparison

open Topology Topology.Homotopy unitInterval

theorem norm_equivUnitCircle_infty : ‖Complex.orthonormalBasisOneI.repr.symm
    (OnePoint.equivUnitCircle (∞ : OnePoint (Fin 1 → ℝ)) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_eq_of_mem_sphere _

theorem equivUnitCircle_suspensionCoordinate (t : I) :
    OnePoint.equivUnitCircle (suspensionCoordinate.1 t) =
      ⟨Complex.orthonormalBasisOneI.repr ((Circle.exp (2 * Real.pi * t) : ℂ) *
        Complex.orthonormalBasisOneI.repr.symm (OnePoint.equivUnitCircle ∞)), by
          simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_mul,
            Circle.norm_coe, norm_eq_of_mem_sphere, one_mul]⟩ := by
  simp [suspensionCoordinate]

theorem exp_eq_of_suspensionCoordinate_eq {s t : I}
    (h : suspensionCoordinate.1 s = suspensionCoordinate.1 t) :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) := by
  have h' := congrArg (fun p => ((OnePoint.equivUnitCircle p : _) : EuclideanSpace ℝ (Fin 2))) h
  simp only [equivUnitCircle_suspensionCoordinate] at h'
  have hw : Complex.orthonormalBasisOneI.repr.symm
      (OnePoint.equivUnitCircle (∞ : OnePoint (Fin 1 → ℝ)) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have := norm_equivUnitCircle_infty
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact Circle.ext (mul_right_cancel₀ hw (Complex.orthonormalBasisOneI.repr.injective h'))

/-- `c` identifies only the two ends of `I`. -/
theorem suspensionCoordinate_fiber {s t : I}
    (h : suspensionCoordinate.1 s = suspensionCoordinate.1 t) :
    s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_eq_of_suspensionCoordinate_eq h)
  have hst : (s : ℝ) = t + m := by
    have := Real.pi_pos
    field_simp at hm
    nlinarith [hm]
  have hs := s.2
  have ht := t.2
  simp only [Set.mem_Icc] at hs ht
  have hm1 : -1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1 := ⟨by linarith, by linarith⟩
  have : m = -1 ∨ m = 0 ∨ m = 1 := by
    have h1 : (-1 : ℤ) ≤ m := by exact_mod_cast hm1.1
    have h2 : m ≤ 1 := by exact_mod_cast hm1.2
    omega
  rcases this with rfl | rfl | rfl
  · right; constructor
    · left; exact Subtype.ext (show (s : ℝ) = 0 by push_cast at hst; linarith)
    · right; exact Subtype.ext (show (t : ℝ) = 1 by push_cast at hst; linarith)
  · left; exact Subtype.ext (by simpa using hst)
  · right; constructor
    · right; exact Subtype.ext (show (s : ℝ) = 1 by push_cast at hst; linarith)
    · left; exact Subtype.ext (show (t : ℝ) = 0 by push_cast at hst; linarith)

theorem suspensionCoordinate_surjective : Function.Surjective suspensionCoordinate.1 := by
  intro p
  set w : ℂ := Complex.orthonormalBasisOneI.repr.symm
    (OnePoint.equivUnitCircle (∞ : OnePoint (Fin 1 → ℝ)))
  set q : ℂ := Complex.orthonormalBasisOneI.repr.symm (OnePoint.equivUnitCircle p)
  have hq : ‖q‖ = 1 := by
    simp only [q, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere _
  have hw : ‖w‖ = 1 := norm_equivUnitCircle_infty
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  let u : Circle := ⟨q / w, by simp [Submonoid.unitSphere, hq, hw]⟩
  set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg (u : ℂ))
  have hθ := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (u : ℂ))
  simp only [zero_add, Set.mem_Ico] at hθ
  have hexp : Circle.exp θ = u := by
    rw [← Circle.exp_arg u]
    exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (u : ℂ)), by
      simp only [θ, toIcoMod, Int.cast_neg, neg_mul, zsmul_eq_mul]; ring⟩
  refine ⟨⟨θ / (2 * Real.pi), by
    constructor
    · exact div_nonneg hθ.1 (by positivity)
    · rw [div_le_one (by positivity)]; exact hθ.2.le⟩, ?_⟩
  apply OnePoint.equivUnitCircle.injective
  rw [equivUnitCircle_suspensionCoordinate]
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr _ = _
  have : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  simp only [this, hexp]
  change Complex.orthonormalBasisOneI.repr (q / w * w) = _
  rw [div_mul_cancel₀ _ hw0, LinearIsometryEquiv.apply_symm_apply]

/-- `id × c : Z × I → Z × S¹` is a quotient map (`c` is proper and surjective). -/
theorem isQuotientMap_prodMap_suspensionCoordinate (Z : Type*) [TopologicalSpace Z] :
    IsQuotientMap (Prod.map (id : Z → Z) suspensionCoordinate.1) :=
  IsClosedMap.isQuotientMap
    (isProperMap_id.prodMap (suspensionCoordinate.1.continuous.isProperMap)).isClosedMap
    (continuous_id.prodMap suspensionCoordinate.1.continuous)
    (Function.surjective_id.prodMap suspensionCoordinate_surjective)

variable {Y : Type u} [TopologicalSpace Y] (y : Y)

/-- Precomposition with the suspension coordinate: `Map_*(S¹, Y) → ΩY`, `ω ↦ ω ∘ c`. -/
def sphereLoopToGenLoop : C(SphereLoopSpace 1 y, Ω^ (Fin 1) Y y) :=
  ⟨fun ω => ⟨ω.1.comp (suspensionCoordinate.1.comp ⟨fun v : Fin 1 → I => v 0, by fun_prop⟩),
    fun v ⟨i, hi⟩ => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rcases hi with hi | hi <;>
        simp [hi, suspensionCoordinate.2.1, suspensionCoordinate.2.2, ω.2]⟩,
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _⟩

/-- A chosen preimage under `c`. -/
def suspensionCoordinateInv (p : OnePoint (Fin 1 → ℝ)) : I :=
  (suspensionCoordinate_surjective p).choose

theorem genLoop_suspensionCoordinateInv (γ : Ω^ (Fin 1) Y y) (t : I) :
    γ (fun _ => suspensionCoordinateInv (suspensionCoordinate.1 t)) = γ (fun _ => t) := by
  rcases suspensionCoordinate_fiber (suspensionCoordinate_surjective
      (suspensionCoordinate.1 t)).choose_spec with h | ⟨h₁, h₂⟩
  · rw [suspensionCoordinateInv, h]
  · have hb (s : I) (hs : s = 0 ∨ s = 1) : γ (fun _ => s) = y := γ.2 _ ⟨0, hs⟩
    rw [hb _ h₂]
    exact hb _ h₁

theorem continuous_genLoopEval : Continuous fun p : Ω^ (Fin 1) Y y × OnePoint (Fin 1 → ℝ) =>
    p.1 fun _ => suspensionCoordinateInv p.2 := by
  refine (isQuotientMap_prodMap_suspensionCoordinate (Ω^ (Fin 1) Y y)).continuous_iff.2 ?_
  have : (fun p : Ω^ (Fin 1) Y y × OnePoint (Fin 1 → ℝ) =>
      p.1 fun _ => suspensionCoordinateInv p.2) ∘ Prod.map id suspensionCoordinate.1 =
        fun p => p.1 fun _ => p.2 := by
    funext p
    exact genLoop_suspensionCoordinateInv y p.1 p.2
  rw [this]
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_pi fun _ => continuous_snd))

/-- `(γ, p) ↦ γ(c⁻¹ p)`, well defined as `γ` is a loop. -/
def genLoopEval : C(Ω^ (Fin 1) Y y × OnePoint (Fin 1 → ℝ), Y) := ⟨_, continuous_genLoopEval y⟩

theorem genLoopEval_infty (γ : Ω^ (Fin 1) Y y) : genLoopEval y (γ, ∞) = y := by
  have h0 := genLoop_suspensionCoordinateInv y γ 0
  rw [suspensionCoordinate.2.1] at h0
  exact h0.trans (γ.2 _ ⟨0, Or.inl rfl⟩)

/-- The inverse `ΩY → Map_*(S¹, Y)`, through the quotient `c : I → S¹`. -/
def genLoopToSphereLoop : C(Ω^ (Fin 1) Y y, SphereLoopSpace 1 y) :=
  ⟨fun γ => ⟨(genLoopEval y).curry γ, genLoopEval_infty y γ⟩,
    (genLoopEval y).curry.continuous.subtype_mk _⟩

theorem sphereLoopToGenLoop_isWeakHomotopyEquiv :
    (sphereLoopToGenLoop y).IsWeakHomotopyEquiv := by
  refine isWeakHomotopyEquiv_of_inverse _ (genLoopToSphereLoop y) (fun ω => ?_) fun γ => ?_
  · refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    change ω.1 (suspensionCoordinate.1 (suspensionCoordinateInv p)) = ω.1 p
    rw [suspensionCoordinateInv, (suspensionCoordinate_surjective p).choose_spec]
  · refine GenLoop.ext _ _ fun v => ?_
    change γ (fun _ => suspensionCoordinateInv (suspensionCoordinate.1 (v 0))) = γ v
    rw [genLoop_suspensionCoordinateInv]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

end LoopComparison

/-- The level spaces: `Bool` at level `1`, the point `{false}` elsewhere. -/
abbrev LevelOne (n : ℕ) : Type := {b : Bool // n = 1 ∨ b = false}

theorem levelOne_eq {n : ℕ} (hn : n ≠ 1) (a b : LevelOne n) : a = b :=
  Subtype.ext ((a.2.resolve_left hn).trans (b.2.resolve_left hn).symm)

open scoped Classical in
/-- `X₁ = Bool` based at `false`, `Xₙ = ∗` for `n ≠ 1`, trivial actions; the only nonconstant
structure map is `σ : X₁ ∧ S⁰ → X₁`, `x ∧ v ↦ x` (`v ≠ ∞`). -/
def levelOneSpectrum (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) :
    MatrixGroupSpectrum.{0} ℝ G where
  X := LevelOne
  base _ := ⟨false, Or.inr rfl⟩
  act _ _ x := x
  σ _ _ k _ x v := ⟨x.1 && decide (k = 1) && decide (v ≠ ∞), by
    by_cases hk : k = 1 <;> simp [hk]⟩
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hn : n = 1
    · subst hn
      by_cases hm : m = 0
      · subst hm
        exact continuous_of_discreteTopology
      · convert continuous_const (y := (⟨false, Or.inr rfl⟩ : LevelOne k)) using 1
        funext p
        exact Subtype.ext (by simp [show k ≠ 1 by omega])
    · convert continuous_const (y := (⟨false, Or.inr rfl⟩ : LevelOne k)) using 1
      funext p
      exact Subtype.ext (by simp [p.1.2.resolve_left hn])
  σ_base _ _ _ _ _ := Subtype.ext (by simp)
  σ_infty _ _ _ _ _ := Subtype.ext (by simp)
  σ_zero n x := Subtype.ext (by
    rcases x with ⟨b, rfl | rfl⟩ <;> simp)
  σ_assoc n m p k l h₁ h₂ x a b := Subtype.ext (by
    rcases x with ⟨x, hx | rfl⟩
    · by_cases hl : l = 1
      · have hk : k = 1 := by omega
        simp [hl, hk]
      · simp [hl]
    · simp)
  σ_equivariant _ _ _ _ _ _ _ _ x v := Subtype.ext (by
    induction v using OnePoint.rec <;> simp)

/-- The point `true ∈ X₁`. -/
def levelOneTrue : LevelOne 1 := ⟨true, Or.inl rfl⟩

end MatrixGroupSpectrum.StableModelSanity

namespace OrthogonalSpectrum.StableModelSanity

open MatrixGroupSpectrum.StableModelSanity

/-- The orthogonal test spectrum. -/
abbrev levelZero : OrthogonalSpectrum.{0} :=
  levelZeroSpectrum fun n => Matrix.orthogonalGroup (Fin n) ℝ

/-- `levelZero` (`X₀ = Bool`, a point above) is a positive global Ω-spectrum (a degenerate
positive instance: every positive level is a point), while
`σ̃ : X₀ → map_*(S¹, X₁)` (`W = 0`, `V = ℝ`, trivial group) is not a weak equivalence. Catches
the positivity dropped (`W = 0` allowed) or moved to `V`.
Catalogue: ht-def-positive-spectrum. -/
theorem levelZero_isPositiveGlobal :
    levelZero.IsPositiveGlobalOmegaSpectrum ∧
      ¬ (levelZero.fixedAdjointStructureMap 0 1 ⊤ 1).IsWeakHomotopyEquiv := by
  refine ⟨fun n m hn K _ ρ _ => ?_, ?_⟩
  · exact isWeakHomotopyEquiv_of_allEq (fun a b => Subtype.ext (levelZero_eq hn.ne' _ _))
      (fun a b => Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ =>
        levelZero_eq (n := n + m) (by omega) _ _))) _ ⟨levelZero.base n, fun _ => rfl⟩
  · exact not_isWeakHomotopyEquiv_of_allEq _ (fun a b => Subtype.ext (Subtype.ext
      (ContinuousMap.ext fun _ => levelZero_eq (n := 1) one_ne_zero _ _)))
      ⟨levelZeroTrue, fun _ => rfl⟩ ⟨⟨false, Or.inl rfl⟩, fun _ => rfl⟩
      ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩ rfl rfl

/-- Agreement: a positive global Ω-spectrum is a positive Ω-spectrum (`ht-def-spectrum-10`; the
trivial group, `W = ℝⁿ`, `n > 0`): its adjoint structure maps `σ̃ : Xₙ → ΩᵐXₙ₊ₘ` are weak
homotopy equivalences for `n > 0`. Catches fixed points or conjugation taken so that the trivial
group does not recover `σ̃`.
Catalogue: ht-def-positive-spectrum. -/
theorem IsPositiveGlobalOmegaSpectrum.adjointStructureMap_isWeakHomotopyEquiv
    {X : OrthogonalSpectrum.{u}} (h : X.IsPositiveGlobalOmegaSpectrum) (n m : ℕ) (hn : 0 < n) :
    (X.adjointStructureMap n m).IsWeakHomotopyEquiv := by
  have hW := h n m hn ⊥ (by simp) 1 continuous_const
  have hbot (k : (⊥ : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))) :
      (k : Matrix.orthogonalGroup (Fin n) ℝ) = 1 := Subgroup.mem_bot.1 k.2
  let e₁ : C(X.X n, {x : X.X n // ∀ k : (⊥ : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
      X.act n k x = x}) :=
    ⟨fun x => ⟨x, fun k => by rw [hbot k]; exact X.act_one n x⟩,
      continuous_id.subtype_mk _⟩
  have he₁ : e₁.IsWeakHomotopyEquiv :=
    isWeakHomotopyEquiv_of_inverse e₁ ⟨Subtype.val, continuous_subtype_val⟩ (fun _ => rfl)
      fun _ => rfl
  have he₂ : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(_, SphereLoopSpace m (X.base (n + m)))).IsWeakHomotopyEquiv (X := {ω : SphereLoopSpace m
        (X.base (n + m)) // ∀ (k : (⊥ : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)))
        (C : Matrix.orthogonalGroup (Fin (n + m)) ℝ), C.1 = MatrixGroupSpectrum.blockMatrix rfl
          (k : Matrix.orthogonalGroup (Fin n) ℝ).1
          ((1 : (⊥ : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) →*
            Matrix.orthogonalGroup (Fin m) ℝ) k).1 →
        ∀ v, ω.1 (OnePoint.map ((1 : (⊥ : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) →*
          Matrix.orthogonalGroup (Fin m) ℝ) k).1.mulVec v) = X.act (n + m) C (ω.1 v)}) := by
    refine isWeakHomotopyEquiv_of_inverse _
      ⟨fun ω => ⟨ω, fun k C hC v => ?_⟩, continuous_id.subtype_mk _⟩ (fun _ => rfl) fun _ => rfl
    have hC1 : C = 1 := Subtype.ext (by
      rw [hC, hbot k]
      simp [MatrixGroupSpectrum.blockMatrix, Matrix.fromBlocks_one])
    subst hC1
    rw [X.act_one]
    congr 1
    induction v using OnePoint.rec <;> simp
  exact (isWeakHomotopyEquiv_comp (isWeakHomotopyEquiv_comp he₁ hW) he₂ :)

/-- A weakening, by the definition: the absolute condition (every `n`, `W = 0` allowed), i.e. a
global Ω-spectrum read in the skeleton, implies the positive one. Catches positivity imposed as an
extra condition rather than as dropping `W = 0` (e.g. a condition at `n > 0` that the absolute
notion does not imply).
Catalogue: ht-def-positive-spectrum. -/
theorem isPositiveGlobalOmegaSpectrum_of_forall (X : OrthogonalSpectrum.{u})
    (h : ∀ n m (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)),
      IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) →
      ∀ ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ, Continuous ρ →
        (X.fixedAdjointStructureMap n m K ρ).IsWeakHomotopyEquiv) :
    X.IsPositiveGlobalOmegaSpectrum :=
  fun n m _ K hK ρ hρ => h n m K hK ρ hρ

/-- The orthogonal spectrum with `X₁ = Bool`, a point elsewhere. -/
abbrev levelOne : OrthogonalSpectrum.{0} :=
  levelOneSpectrum fun n => Matrix.orthogonalGroup (Fin n) ℝ

/-- Non-example: `levelOne` (`X₁ = Bool`, a point elsewhere) is not a positive global
Ω-spectrum (at `K = 1`, `X₁ → ΩX₂ = ∗` is not injective on `π₀`). Catches a definition that
admits every orthogonal spectrum, or positivity read as `n > 1`.
Catalogue: ht-def-positive-spectrum. -/
theorem levelOne_not_isPositiveGlobal : ¬ levelOne.IsPositiveGlobalOmegaSpectrum := fun h =>
  not_isWeakHomotopyEquiv_of_allEq (levelOne.adjointStructureMap 1 1)
    (fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => levelOne_eq (n := 2) (by omega) _ _))
    levelOneTrue ⟨false, Or.inl rfl⟩ ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl
    (IsPositiveGlobalOmegaSpectrum.adjointStructureMap_isWeakHomotopyEquiv h 1 1 one_pos)

end OrthogonalSpectrum.StableModelSanity

namespace MatrixGroupSpectrum.StableModelSanity

/-- The smash `X ∧ A₊` of an orthogonal spectrum `X` with a space `A`: level `m` is the smash
product `Xₘ ∧ A₊` (`A₊ = A ⊕ ∗`, quotient topology), identified with itself; `σ` and `O(m)` act on
the first factor, a map `A → B` acts on the second; `X ≅ X ∧ ∗₊` is `x ↦ x ∧ ∗`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, before (1.2)
(printed p. 7, pdf p. 7), where the levelwise smash product is defined for D-spaces and a based
space `A`; here it is read for orthogonal spectra and `A₊`. It is used for the cylinder of
Definition 9.3 (printed p. 29, pdf p. 29); the source does not write `X ∧ I₊` there explicitly.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
def orthogonalSpaceTensor : SpaceTensor.{u} fun n => Matrix.orthogonalGroup (Fin n) ℝ where
  obj := SpectrumSmashPlus.orthogonalBifunctor
  levelHomeo _ _ _ := Homeomorph.refl _
  levelHomeo_mapLeft _ _ _ _ := rfl
  levelHomeo_mapRight _ _ _ _ _ _ := rfl
  levelHomeo_σ _ _ _ _ _ _ := rfl
  levelHomeo_act _ _ _ _ _ := rfl
  unit := SpectrumSmashPlus.orthogonalUnit
  levelHomeo_unit _ _ _ := rfl

/-- Half of the adjunction property of the tensor from MMSS (1.2) (printed p. 7, pdf p. 7),
stated there for D-spaces; here the injective half, for `A₊`, at `orthogonalSpaceTensor`: a map
`X ∧ A₊ → Y` is determined by its restrictions along `x ↦ x ∧ a`, `a ∈ A`. Injectivity only;
the bijection is `orthogonalSpaceTensor_homBijection`. Holds at every `T : SpaceTensor G`; it
does not single out this term. A corollary of `hom_ext_of_pointInclusion`.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem orthogonalSpaceTensor_hom_ext {X Y : OrthogonalSpectrum.{u}} {A : TopCat.{u}}
    (φ ψ : (orthogonalSpaceTensor.obj.obj X).obj A ⟶ Y)
    (h : ∀ a : A, orthogonalSpaceTensor.unit.hom.app X ≫
        (orthogonalSpaceTensor.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ a)) ≫ φ =
      orthogonalSpaceTensor.unit.hom.app X ≫
        (orthogonalSpaceTensor.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ a)) ≫ ψ) :
    φ = ψ :=
  hom_ext_of_pointInclusion orthogonalSpaceTensor φ ψ h

/-- The adjunction property of MMSS (1.2) (printed p. 7, pdf p. 7), stated there for D-spaces,
read uncurried and as sets for `A₊` at `orthogonalSpaceTensor`: restricting
`Φ : X ∧ A₊ → Y` along `x ↦ x ∧ a` gives a family `a ↦ Φ_a : X → Y` with `(a, x) ↦ Φ_a(x)`
continuous on each `A × Xₘ`, and every such family is the restriction of exactly one `Φ`.
No topology on the maps `X → Y` is used. Uniqueness holds at every `T : SpaceTensor G`
(`hom_ext_of_pointInclusion`); existence is proved here from the construction
(`SpectrumSmashPlus.homEquiv`).
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem orthogonalSpaceTensor_homBijection {X Y : OrthogonalSpectrum.{u}} {A : TopCat.{u}} :
    (∀ (Φ : (orthogonalSpaceTensor.obj.obj X).obj A ⟶ Y) (m : ℕ),
      Continuous fun p : A × X.X m => (orthogonalSpaceTensor.unit.hom.app X ≫
        (orthogonalSpaceTensor.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ p.1)) ≫
          Φ).f m p.2) ∧
    ∀ (φ : A → (X ⟶ Y)), (∀ m, Continuous fun p : A × X.X m => (φ p.1).f m p.2) →
      ∃! Φ : (orthogonalSpaceTensor.obj.obj X).obj A ⟶ Y, ∀ a : A,
        orthogonalSpaceTensor.unit.hom.app X ≫
          (orthogonalSpaceTensor.obj.obj X).map (TopCat.ofHom (ContinuousMap.const _ a)) ≫ Φ =
            φ a :=
  ⟨fun Φ => (SpectrumSmashPlus.homEquiv X Y A Φ).2, fun φ hφ =>
    ⟨SpectrumSmashPlus.lift (hG := SpectrumSmashPlus.locallyCompactSpace_orthogonalGroup) φ hφ,
      fun _ => SpectrumSmashPlus.hom_ext rfl, fun _ hΦ =>
        hom_ext_of_pointInclusion orthogonalSpaceTensor _ _ fun a =>
          (hΦ a).trans (SpectrumSmashPlus.hom_ext rfl)⟩⟩

/-- Separation: on the test spectrum (`X₀ = Bool`, a point above) the two ends
`X → X ∧ I₊`, `x ↦ x ∧ 0` and `x ↦ x ∧ 1`, differ. A functor that ignores the space
(`X ∧ A₊ := X`) has equal ends, but it has no `levelHomeo` and is no term of `SpaceTensor`; the
inequality holds at every `T : SpaceTensor G`, every `G` (by `levelHomeo_endInclusion`; here a
corollary of `endInclusion_ne`): it screens the definition, not this term.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem orthogonalSpaceTensor_endInclusion_ne :
    orthogonalSpaceTensor.endInclusion
        (levelZeroSpectrum fun n => Matrix.orthogonalGroup (Fin n) ℝ) 0 ≠
      orthogonalSpaceTensor.endInclusion
        (levelZeroSpectrum fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 :=
  endInclusion_ne orthogonalSpaceTensor _ 0 levelZeroTrue
    (fun e => Bool.noConfusion (congrArg Subtype.val e : levelZeroTrue.1 = false)) zero_ne_one

/-- The level spaces of `signSpectrum`: `Bool × Bool` at level `1`, the point `(false, false)`
elsewhere. -/
abbrev LevelSign (n : ℕ) : Type := {p : Bool × Bool // n = 1 ∨ p = (false, false)}

/-- Away from level `1` the level space of `signSpectrum` is a point. -/
theorem levelSign_eq {n : ℕ} (hn : n ≠ 1) (a b : LevelSign n) : a = b :=
  Subtype.ext ((a.2.resolve_left hn).trans (b.2.resolve_left hn).symm)

/-- An orthogonal matrix has determinant `1` or `-1`. -/
theorem det_orthogonal_eq {n : ℕ} (B : Matrix.orthogonalGroup (Fin n) ℝ) :
    (B : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (B : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 B.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The sign of `B ∈ O(n)`: `true` when `det B < 0`. -/
def orthSign {n : ℕ} (B : Matrix.orthogonalGroup (Fin n) ℝ) : Bool :=
  decide ((B : Matrix (Fin n) (Fin n) ℝ).det < 0)

/-- The sign is multiplicative: `sign (AB) = sign A xor sign B`. -/
theorem orthSign_mul {n : ℕ} (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthSign (A * B) = (orthSign A ^^ orthSign B) := by
  have hm : ((A * B : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
      (A : Matrix (Fin n) (Fin n) ℝ).det * (B : Matrix (Fin n) (Fin n) ℝ).det :=
    Matrix.det_mul _ _
  unfold orthSign
  rw [hm]
  rcases det_orthogonal_eq A with hA | hA <;> rcases det_orthogonal_eq B with hB | hB <;>
    rw [hA, hB] <;> norm_num

/-- The sign `O(n) → Bool` is continuous (locally constant: the determinant is `±1`). -/
theorem continuous_orthSign (n : ℕ) :
    Continuous (orthSign : Matrix.orthogonalGroup (Fin n) ℝ → Bool) := by
  have hd : Continuous fun B : Matrix.orthogonalGroup (Fin n) ℝ =>
      (B : Matrix (Fin n) (Fin n) ℝ).det :=
    continuous_subtype_val.matrix_det
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : orthSign ⁻¹' {false} =
        {B : Matrix.orthogonalGroup (Fin n) ℝ | 0 < (B : Matrix (Fin n) (Fin n) ℝ).det} := by
      ext B
      rcases det_orthogonal_eq B with h | h <;>
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, orthSign, h,
          decide_eq_false_iff_not] <;> norm_num
    rw [this]
    exact isOpen_lt continuous_const hd
  · have : orthSign ⁻¹' {true} =
        {B : Matrix.orthogonalGroup (Fin n) ℝ | (B : Matrix (Fin n) (Fin n) ℝ).det < 0} := by
      ext B
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, orthSign,
        decide_eq_true_iff]
    rw [this]
    exact isOpen_lt hd continuous_const

/-- `B ∈ O(n)` acts on `LevelSign n` by swapping the two coordinates when `det B < 0`. -/
def signAct {n : ℕ} (B : Matrix.orthogonalGroup (Fin n) ℝ) (x : LevelSign n) : LevelSign n :=
  bif orthSign B then ⟨x.1.swap, x.2.imp id fun h => by rw [h]; rfl⟩ else x

open scoped Classical in
/-- The structure maps of `signSpectrum`: `x ∧ v ↦ x` into level `1` for `v ≠ ∞`, else `∗`. -/
def signσ (n m k : ℕ) (x : LevelSign n) (v : OnePoint (Fin m → ℝ)) : LevelSign k :=
  if h : k = 1 ∧ v ≠ ∞ then ⟨x.1, Or.inl h.1⟩ else ⟨(false, false), Or.inr rfl⟩

/-- `det (A ⊕ B) = det A · det B` for the block matrix. -/
theorem det_blockMatrix {p q n : ℕ} (h : p + q = n) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) : (MatrixGroupSpectrum.blockMatrix h A B).det = A.det * B.det :=
  (Matrix.det_reindex_self _ _).trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)

/-- `σ` of `signSpectrum` at `v = 0 ∈ S⁰` is the identity. -/
theorem signσ_zero (n : ℕ) (x : LevelSign n) :
    signσ n 0 n x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = x := by
  unfold signσ
  by_cases hn : n = 1
  · exact (dif_pos ⟨hn, OnePoint.coe_ne_infty _⟩).trans (Subtype.ext rfl)
  · exact (dif_neg fun h => hn h.1).trans (levelSign_eq hn _ _)

/-- `σ` of `signSpectrum` is associative. -/
theorem signσ_assoc {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (x : LevelSign n)
    (a : Fin m → ℝ) (b : Fin p → ℝ) :
    signσ k p l (signσ n m k x a) b = signσ n (m + p) l x (Fin.append a b : Fin (m + p) → ℝ) := by
  unfold signσ
  by_cases hl : l = 1
  · have hb : l = 1 ∧ (b : OnePoint (Fin p → ℝ)) ≠ ∞ := ⟨hl, OnePoint.coe_ne_infty b⟩
    have hab : l = 1 ∧ ((Fin.append a b : Fin (m + p) → ℝ) : OnePoint (Fin (m + p) → ℝ)) ≠ ∞ :=
      ⟨hl, OnePoint.coe_ne_infty _⟩
    rw [dif_pos hb, dif_pos hab]
    refine Subtype.ext ?_
    dsimp only
    by_cases hk : k = 1
    · rw [dif_pos (show k = 1 ∧ (a : OnePoint (Fin m → ℝ)) ≠ ∞ from ⟨hk, OnePoint.coe_ne_infty a⟩)]
    · rw [dif_neg (show ¬(k = 1 ∧ (a : OnePoint (Fin m → ℝ)) ≠ ∞) from fun h => hk h.1)]
      exact (x.2.resolve_left (by omega)).symm
  · rw [dif_neg (show ¬(l = 1 ∧ (b : OnePoint (Fin p → ℝ)) ≠ ∞) from fun h => hl h.1),
      dif_neg (show ¬(l = 1 ∧ ((Fin.append a b : Fin (m + p) → ℝ) : OnePoint (Fin (m + p) → ℝ))
        ≠ ∞) from fun h => hl h.1)]

/-- `σ` of `signSpectrum` is equivariant for `A ⊕ B ∈ O(n + m)`. -/
theorem signσ_equivariant {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = MatrixGroupSpectrum.blockMatrix h A B)
    (x : LevelSign n) (v : OnePoint (Fin m → ℝ)) :
    signσ n m k (signAct A x) (OnePoint.map (B : Matrix (Fin m) (Fin m) ℝ).mulVec v) =
      signAct C (signσ n m k x v) := by
  induction v using OnePoint.rec with
  | infty =>
    unfold signσ
    rw [OnePoint.map_infty, dif_neg fun h' => h'.2 rfl, dif_neg fun h' => h'.2 rfl]
    unfold signAct
    cases orthSign C <;> rfl
  | coe w =>
    rw [OnePoint.map_some]
    by_cases hk : k = 1
    · unfold signσ
      rw [dif_pos ⟨hk, OnePoint.coe_ne_infty _⟩, dif_pos ⟨hk, OnePoint.coe_ne_infty _⟩]
      by_cases hn : n = 1
      · obtain rfl : m = 0 := by omega
        have hs : orthSign C = orthSign A := by
          unfold orthSign
          rw [hC, det_blockMatrix, Matrix.det_isEmpty (A := (B : Matrix (Fin 0) (Fin 0) ℝ)),
            mul_one]
        unfold signAct
        rw [hs]
        cases orthSign A <;> rfl
      · obtain rfl : x = ⟨(false, false), Or.inr rfl⟩ := levelSign_eq hn _ _
        unfold signAct
        cases orthSign A <;> cases orthSign C <;> rfl
    · unfold signσ
      rw [dif_neg fun h' => hk h'.1, dif_neg fun h' => hk h'.1]
      unfold signAct
      cases orthSign C <;> rfl

/-- `X₁ = Bool × Bool` based at `(false, false)`, a point elsewhere; `B ∈ O(1)` swaps the two
coordinates when `det B < 0`; the only nonconstant structure map is `σ : X₁ ∧ S⁰ → X₁`,
`x ∧ v ↦ x` (`v ≠ ∞`). -/
def signSpectrum : OrthogonalSpectrum.{0} where
  X := LevelSign
  base _ := ⟨(false, false), Or.inr rfl⟩
  act _ B x := signAct B x
  σ n m k _ x v := signσ n m k x v
  act_one n x := by
    have h1 : orthSign (1 : Matrix.orthogonalGroup (Fin n) ℝ) = false :=
      decide_eq_false (by rw [Submonoid.coe_one, Matrix.det_one]; exact not_lt.2 zero_le_one)
    show signAct 1 x = x
    unfold signAct
    rw [h1]
    rfl
  act_mul n A B x := by
    show signAct (A * B) x = signAct A (signAct B x)
    unfold signAct
    rw [orthSign_mul]
    cases orthSign A <;> cases orthSign B <;> rfl
  act_base n B := by
    show signAct B _ = _
    unfold signAct
    cases orthSign B <;> rfl
  continuous_act n := by
    have : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × LevelSign n => signAct p.1 p.2) =
        (fun q : Bool × LevelSign n => bif q.1 then
          (⟨q.2.1.swap, q.2.2.imp id fun h => by rw [h]; rfl⟩ : LevelSign n) else q.2) ∘
          fun p => (orthSign p.1, p.2) := rfl
    exact this ▸ continuous_of_discreteTopology.comp
      (((continuous_orthSign n).comp continuous_fst).prodMk continuous_snd)
  continuous_σ n m k h := by
    by_cases hk : k = 1
    · subst hk
      by_cases hn : n = 1
      · obtain rfl : m = 0 := by omega
        subst hn
        exact continuous_of_discreteTopology
      · convert continuous_const (y := (⟨(false, false), Or.inr rfl⟩ : LevelSign 1)) using 1
        funext p
        show signσ n m 1 p.1 p.2 = _
        unfold signσ
        split_ifs
        · exact Subtype.ext (p.1.2.resolve_left hn)
        · rfl
    · convert continuous_const (y := (⟨(false, false), Or.inr rfl⟩ : LevelSign k)) using 1
      funext p
      exact dif_neg fun h' => hk h'.1
  σ_base n m k h v := by
    show signσ n m k _ v = _
    unfold signσ
    split_ifs <;> rfl
  σ_infty n m k h x := dif_neg fun h' => h'.2 rfl
  σ_zero n x := signσ_zero n x
  σ_assoc n m p k l h₁ h₂ x a b := signσ_assoc h₁ h₂ x a b
  σ_equivariant n m k h A B C hC x v := signσ_equivariant h A B C hC x v

/-- `-1 ∈ O(1)`. -/
def orthNegOne : Matrix.orthogonalGroup (Fin 1) ℝ := ⟨-1, by
  rw [Matrix.mem_orthogonalGroup_iff _ _, Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg,
    mul_one]⟩

/-- The point `(true, false) ∈ X₁` of `signSpectrum`. -/
def signTrueFalse : LevelSign 1 := ⟨(true, false), Or.inl rfl⟩

/-- `-1 ∈ O(1)` swaps the coordinates of `(true, false) ∈ X₁`. -/
theorem signSpectrum_act_negOne :
    signSpectrum.act 1 orthNegOne signTrueFalse = ⟨(false, true), Or.inl rfl⟩ := by
  have hneg : orthSign orthNegOne = true := decide_eq_true (by
    show (-1 : Matrix (Fin 1) (Fin 1) ℝ).det < 0
    rw [Matrix.det_unique, Matrix.neg_apply, Matrix.one_apply_eq]
    exact neg_one_lt_zero)
  show signAct orthNegOne signTrueFalse = _
  unfold signAct
  rw [hneg]
  rfl

/-- At `orthogonalSpaceTensor`, `-1 ∈ O(1)` moves a point of `(X ∧ A₊)₁` for `X = signSpectrum`
(`X₁ = Bool × Bool`, `-1` swapping the coordinates) and any `a ∈ A`: through `levelHomeo_act` it
sends `x ∧ a` to `(-1)x ∧ a ≠ x ∧ a`, `x = (true, false)`. Catches a tensor on which `O(m)` acts
trivially, or on the space factor instead of the spectrum factor. Such a tensor has no
`levelHomeo_act` and is no `SpaceTensor`; the inequality holds at every `T : SpaceTensor` over
`O(n)` (the proof uses only `levelHomeo_act`): it screens the definition, not this term.
Catalogue: ht-con-the-set-k-of-generating-acyclic-q-cofibrations-for-the-stabl. -/
theorem orthogonalSpaceTensor_act_ne {A : TopCat.{0}} (a : A) :
    ((orthogonalSpaceTensor.obj.obj signSpectrum).obj A).act 1 orthNegOne
        ((orthogonalSpaceTensor.levelHomeo signSpectrum A 1).symm
          (SmashProduct.mk _ _ signTrueFalse (Sum.inl a))) ≠
      (orthogonalSpaceTensor.levelHomeo signSpectrum A 1).symm
        (SmashProduct.mk _ _ signTrueFalse (Sum.inl a)) := fun h => by
  have e := congrArg (orthogonalSpaceTensor.levelHomeo signSpectrum A 1) h
  rw [orthogonalSpaceTensor.levelHomeo_act, Homeomorph.apply_symm_apply] at e
  have e' : SmashProduct.mk (signSpectrum.base 1) (Sum.inr PUnit.unit : A ⊕ PUnit.{1})
      (signSpectrum.act 1 orthNegOne signTrueFalse) (Sum.inl a) =
      SmashProduct.mk (signSpectrum.base 1) (Sum.inr PUnit.unit : A ⊕ PUnit.{1}) signTrueFalse
        (Sum.inl a) := e
  rw [signSpectrum_act_negOne] at e'
  exact SpectrumSmashPlus.smash_mk_inl_ne_of_left
    (fun e => Bool.noConfusion (congrArg (fun q : LevelSign 1 => q.1.2) e))
    (fun e => Bool.noConfusion (congrArg (fun q : LevelSign 1 => q.1.1) e)) a a e'

end MatrixGroupSpectrum.StableModelSanity

end
end
