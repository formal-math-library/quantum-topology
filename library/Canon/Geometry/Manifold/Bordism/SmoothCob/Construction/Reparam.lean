import Canon.Geometry.Manifold.Bordism.SmoothCob
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv


open Set Topology CategoryTheory Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace SmoothCob

variable {n : ℕ}

theorem orientation_eq_neg_iff {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin k) ℝ V) (o : Orientation ℝ V (Fin k)) :
    b.orientation = -o ↔ b.orientation ≠ o := by
  have := Module.Finite.of_basis b
  have h := Orientation.eq_or_eq_neg b.orientation o (Module.finrank_eq_card_basis b).symm
  exact ⟨fun h₁ h₂ => Module.Ray.ne_neg_self o (h₂.symm.trans h₁), h.resolve_left⟩

structure OrientedDiffeo (Y Y' : ClosedOrientedManifold.{u} n) where
  toDiffeo : Diffeomorph (𝓡 n) (𝓡 n) Y Y' ∞
  isPreservedBy : Y.orientation.IsPreservedBy Y'.orientation toDiffeo
  isPreservedBy_symm : Y'.orientation.IsPreservedBy Y.orientation toDiffeo.symm

theorem isPreservedBy_comp {X Y Z : ClosedOrientedManifold.{u} n}
    (f : Diffeomorph (𝓡 n) (𝓡 n) X Y ∞) (g : Diffeomorph (𝓡 n) (𝓡 n) Y Z ∞)
    (hf : X.orientation.IsPreservedBy Y.orientation f)
    (hg : Y.orientation.IsPreservedBy Z.orientation g) :
    X.orientation.IsPreservedBy Z.orientation (g ∘ f) := by
  intro x b b' hb
  let D := f.mfderivToContinuousLinearEquiv (by simp) x
  let m : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (f x)) := b.map D.toLinearEquiv
  have hm : ∀ i, m i = mfderiv (𝓡 n) (𝓡 n) f x (b i) := fun i => rfl
  refine (hf x b m hm).trans (hg (f x) m b' fun i => ?_)
  rw [hb i, hm i, mfderiv_comp x ((g.contMDiff (f x)).mdifferentiableAt (by simp))
    ((f.contMDiff x).mdifferentiableAt (by simp))]
  rfl

def OrientedDiffeo.refl (Y : ClosedOrientedManifold.{u} n) : OrientedDiffeo Y Y where
  toDiffeo := Diffeomorph.refl (𝓡 n) Y ∞
  isPreservedBy x b b' hb := by
    have : b' = b := Basis.eq_of_apply_eq fun i => by
      rw [hb i]
      exact congrArg (fun L => L (b i)) (mfderiv_id (I := 𝓡 n) (x := x))
    rw [this]
    rfl
  isPreservedBy_symm x b b' hb := by
    have : b' = b := Basis.eq_of_apply_eq fun i => by
      rw [hb i]
      exact congrArg (fun L => L (b i)) (mfderiv_id (I := 𝓡 n) (x := x))
    rw [this]
    rfl

def OrientedDiffeo.symm {Y Y' : ClosedOrientedManifold.{u} n} (g : OrientedDiffeo Y Y') :
    OrientedDiffeo Y' Y where
  toDiffeo := g.toDiffeo.symm
  isPreservedBy := g.isPreservedBy_symm
  isPreservedBy_symm := g.isPreservedBy

def OrientedDiffeo.trans {X Y Z : ClosedOrientedManifold.{u} n} (f : OrientedDiffeo X Y)
    (g : OrientedDiffeo Y Z) : OrientedDiffeo X Z where
  toDiffeo := f.toDiffeo.trans g.toDiffeo
  isPreservedBy := isPreservedBy_comp _ _ f.isPreservedBy g.isPreservedBy
  isPreservedBy_symm := isPreservedBy_comp _ _ g.isPreservedBy_symm f.isPreservedBy_symm

theorem OrientedDiffeo.range_eq {Y Y' : ClosedOrientedManifold.{u} n} (g : OrientedDiffeo Y Y') :
    range ⇑g.toDiffeo = univ :=
  range_eq_univ.2 g.toDiffeo.toEquiv.surjective

def SmoothEmbeddingCompDiffeo (n : ℕ) : Prop :=
  ∀ (Y Y' : ClosedOrientedManifold.{u} n) {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    (ι : Y → W) (g : Diffeomorph (𝓡 n) (𝓡 n) Y' Y ∞),
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ (ι ∘ g)

theorem isBoundaryOrientation_comp {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) 1 W] {Y Y' : ClosedOrientedManifold.{u} n}
    (o : TangentOrientation (𝓑 n) W (n + 1)) {ι : Y → W}
    (hι : ContMDiff (𝓡 n) (𝓑 n) ∞ ι) (g : Diffeomorph (𝓡 n) (𝓡 n) Y' Y ∞)
    {σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    {σ' : ∀ y : Y', Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (hg : ∀ y (b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y))
      (b' : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (g y))),
      (∀ i, b' i = mfderiv (𝓡 n) (𝓡 n) g y (b i)) →
        (b.orientation = σ' y ↔ b'.orientation = σ (g y)))
    (h : o.IsBoundaryOrientation ι σ) : o.IsBoundaryOrientation (ι ∘ g) σ' := by
  intro y c e hc hn
  let D := g.mfderivToContinuousLinearEquiv (by simp) y
  let e' : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (g y)) := e.map D.toLinearEquiv
  have hD : ∀ i, e' i = mfderiv (𝓡 n) (𝓡 n) g y (e i) := fun i => rfl
  have hc' : ∀ i, c i.castSucc = mfderiv (𝓡 n) (𝓑 n) ι (g y) (e' i) := by
    intro i
    rw [hc i, hD i, mfderiv_comp y ((hι (g y)).mdifferentiableAt (by simp))
      ((g.contMDiff y).mdifferentiableAt (by simp))]
    rfl
  exact (h (g y) c e' hc' hn).trans (hg y e e' hD).symm

theorem neg_iff_neg {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (b : Basis (Fin n) ℝ V) (b' : Basis (Fin n) ℝ V')
    (o : Orientation ℝ V (Fin n)) (o' : Orientation ℝ V' (Fin n))
    (h : b.orientation = o ↔ b'.orientation = o') :
    b.orientation = -o ↔ b'.orientation = -o' := by
  rw [orientation_eq_neg_iff, orientation_eq_neg_iff]; exact not_congr h

def repar (hE : SmoothEmbeddingCompDiffeo.{u} n) {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) (g₀ : OrientedDiffeo Y₀' Y₀) (g₁ : OrientedDiffeo Y₁' Y₁) :
    Cobordism Y₀' Y₁' where
  W := W.W
  orientation := W.orientation
  inclIn := W.inclIn ∘ g₀.toDiffeo
  inclOut := W.inclOut ∘ g₁.toDiffeo
  isSmoothEmbedding_inclIn := hE _ _ _ _ W.isSmoothEmbedding_inclIn
  isSmoothEmbedding_inclOut := hE _ _ _ _ W.isSmoothEmbedding_inclOut
  disjoint_range := by
    rw [range_comp, range_comp, g₀.range_eq,
      g₁.range_eq, image_univ, image_univ]
    exact W.disjoint_range
  range_union := by
    rw [range_comp, range_comp, g₀.range_eq,
      g₁.range_eq, image_univ, image_univ]
    exact W.range_union
  isBoundaryOrientation_in := isBoundaryOrientation_comp _
    W.isSmoothEmbedding_inclIn.contMDiff g₀.toDiffeo
    (fun y b b' hb => neg_iff_neg b b' _ _ (g₀.isPreservedBy y b b' hb))
    W.isBoundaryOrientation_in
  isBoundaryOrientation_out := isBoundaryOrientation_comp _
    W.isSmoothEmbedding_inclOut.contMDiff g₁.toDiffeo g₁.isPreservedBy
    W.isBoundaryOrientation_out

variable (hE : SmoothEmbeddingCompDiffeo.{u} n)
  {Y₀ Y₁ Y₂ Y₀' Y₁' Y₂' : ClosedOrientedManifold.{u} n}
  {X₀ X₁ X₂ X₀' X₁' X₂' : SmoothCob.{u} n}

theorem isGluing_repar {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {V : Cobordism Y₀ Y₂}
    (h : W₁.IsGluing W₂ V) (g₀ : OrientedDiffeo Y₀' Y₀) (g₁ : OrientedDiffeo Y₁' Y₁)
    (g₂ : OrientedDiffeo Y₂' Y₂) :
    (repar hE W₁ g₀ g₁).IsGluing (repar hE W₂ g₁ g₂) (repar hE V g₀ g₂) := by
  obtain ⟨j₁, j₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  refine ⟨j₁, j₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, ?_, ?_, ?_, ?_⟩
  · change range j₁ ∩ range j₂ = range ((j₁ ∘ W₁.inclOut) ∘ g₁.toDiffeo)
    rw [range_comp, g₁.range_eq, image_univ, h₁₀]
  · change (j₁ ∘ W₁.inclOut) ∘ g₁.toDiffeo = (j₂ ∘ W₂.inclIn) ∘ g₁.toDiffeo
    rw [h₁₁]
  · change (j₁ ∘ W₁.inclIn) ∘ g₀.toDiffeo = V.inclIn ∘ g₀.toDiffeo
    rw [h₁₂]
  · change (j₂ ∘ W₂.inclOut) ∘ g₂.toDiffeo = V.inclOut ∘ g₂.toDiffeo
    rw [h₁₃]

theorem diffeomorphic_repar {W W' : Cobordism Y₀ Y₁} (h : W.Diffeomorphic W')
    (g₀ : OrientedDiffeo Y₀' Y₀) (g₁ : OrientedDiffeo Y₁' Y₁) :
    (repar hE W g₀ g₁).Diffeomorphic (repar hE W' g₀ g₁) := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  refine ⟨φ, hφ, ?_, ?_⟩
  · change ⇑φ ∘ W.inclIn ∘ g₀.toDiffeo = W'.inclIn ∘ g₀.toDiffeo
    rw [← Function.comp_assoc, hin]
  · change ⇑φ ∘ W.inclOut ∘ g₁.toDiffeo = W'.inclOut ∘ g₁.toDiffeo
    rw [← Function.comp_assoc, hout]

def reparClass (g₀ : OrientedDiffeo X₀'.toManifold X₀.toManifold)
    (g₁ : OrientedDiffeo X₁'.toManifold X₁.toManifold) (a : X₀ ⟶ X₁) : X₀' ⟶ X₁' :=
  Quot.lift (fun W => (repar hE W g₀ g₁).toClass)
    (fun _ _ h => Quot.sound (diffeomorphic_repar hE h g₀ g₁)) a

variable {hE}

theorem comp_reparClass (g₀ : OrientedDiffeo X₀'.toManifold X₀.toManifold)
    (g₁ : OrientedDiffeo X₁'.toManifold X₁.toManifold)
    (g₂ : OrientedDiffeo X₂'.toManifold X₂.toManifold) (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) :
    reparClass hE g₀ g₁ a ≫ reparClass hE g₁ g₂ b = reparClass hE g₀ g₂ (a ≫ b) := by
  obtain ⟨W₁, rfl⟩ := Quot.exists_rep a
  obtain ⟨W₂, rfl⟩ := Quot.exists_rep b
  obtain ⟨V, hV, hc⟩ := exists_isGluing (X := X₀) (Y := X₁) (Z := X₂) W₁ W₂
  exact (comp_eq_of_isGluing (isGluing_repar hE hV g₀ g₁ g₂)).trans
    (congrArg (reparClass hE g₀ g₂) hc.symm)

theorem isPreservedBy_id (W : Cobordism Y₀ Y₁) : W.orientation.IsPreservedBy W.orientation id := by
  intro x b b' hb
  have : b' = b := Basis.eq_of_apply_eq fun i => by
    rw [hb i]
    exact congrArg (fun L => L (b i)) (mfderiv_id (I := 𝓑 n) (x := x))
  rw [this]
  rfl

theorem diffeomorphic_repar_of_eq (W : Cobordism Y₀ Y₁) {g₀ g₀' : OrientedDiffeo Y₀' Y₀}
    {g₁ g₁' : OrientedDiffeo Y₁' Y₁} (h₀ : ∀ y, g₀.toDiffeo y = g₀'.toDiffeo y)
    (h₁ : ∀ y, g₁.toDiffeo y = g₁'.toDiffeo y) :
    (repar hE W g₀ g₁).Diffeomorphic (repar hE W g₀' g₁') :=
  ⟨Diffeomorph.refl _ _ _, isPreservedBy_id W, funext fun y => congrArg W.inclIn (h₀ y),
    funext fun y => congrArg W.inclOut (h₁ y)⟩

theorem diffeomorphic_repar_refl (W : Cobordism Y₀ Y₁) :
    (repar hE W (.refl Y₀) (.refl Y₁)).Diffeomorphic W :=
  ⟨Diffeomorph.refl _ _ _, isPreservedBy_id W, rfl, rfl⟩

theorem diffeomorphic_repar_repar (W : Cobordism Y₀ Y₁) (g₀ : OrientedDiffeo Y₀' Y₀)
    (g₁ : OrientedDiffeo Y₁' Y₁) {Y₀'' Y₁'' : ClosedOrientedManifold.{u} n}
    (g₀' : OrientedDiffeo Y₀'' Y₀') (g₁' : OrientedDiffeo Y₁'' Y₁') :
    (repar hE (repar hE W g₀ g₁) g₀' g₁').Diffeomorphic
      (repar hE W (g₀'.trans g₀) (g₁'.trans g₁)) :=
  ⟨Diffeomorph.refl _ _ _, isPreservedBy_id W, rfl, rfl⟩

theorem reparClass_congr {g₀ g₀' : OrientedDiffeo X₀'.toManifold X₀.toManifold}
    {g₁ g₁' : OrientedDiffeo X₁'.toManifold X₁.toManifold}
    (h₀ : ∀ y, g₀.toDiffeo y = g₀'.toDiffeo y) (h₁ : ∀ y, g₁.toDiffeo y = g₁'.toDiffeo y)
    (a : X₀ ⟶ X₁) : reparClass hE g₀ g₁ a = reparClass hE g₀' g₁' a := by
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  exact Quot.sound (diffeomorphic_repar_of_eq W h₀ h₁)

theorem reparClass_refl (a : X₀ ⟶ X₁) :
    reparClass hE (.refl X₀.toManifold) (.refl X₁.toManifold) a = a := by
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  exact Quot.sound (diffeomorphic_repar_refl W)

theorem reparClass_reparClass (g₀ : OrientedDiffeo X₀'.toManifold X₀.toManifold)
    (g₁ : OrientedDiffeo X₁'.toManifold X₁.toManifold) {X₀'' X₁'' : SmoothCob.{u} n}
    (g₀' : OrientedDiffeo X₀''.toManifold X₀'.toManifold)
    (g₁' : OrientedDiffeo X₁''.toManifold X₁'.toManifold) (a : X₀ ⟶ X₁) :
    reparClass hE g₀' g₁' (reparClass hE g₀ g₁ a) =
      reparClass hE (g₀'.trans g₀) (g₁'.trans g₁) a := by
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  exact Quot.sound (diffeomorphic_repar_repar W g₀ g₁ g₀' g₁')

theorem reparClass_symm (g₀ : OrientedDiffeo X₀'.toManifold X₀.toManifold)
    (g₁ : OrientedDiffeo X₁'.toManifold X₁.toManifold) (a : X₀ ⟶ X₁) :
    reparClass hE g₀.symm g₁.symm (reparClass hE g₀ g₁ a) = a := by
  rw [reparClass_reparClass, reparClass_congr (g₀' := .refl X₀.toManifold)
    (g₁' := .refl X₁.toManifold)
    (fun y => g₀.toDiffeo.apply_symm_apply y) (fun y => g₁.toDiffeo.apply_symm_apply y),
    reparClass_refl]

theorem reparClass_id (ψ : OrientedDiffeo X₀'.toManifold X₀.toManifold) :
    reparClass hE ψ ψ (𝟙 X₀) = 𝟙 X₀' := by
  have hl : ∀ {Z : SmoothCob.{u} n} (a : X₀' ⟶ Z), reparClass hE ψ ψ (𝟙 X₀) ≫ a = a := by
    intro Z a
    have ha : reparClass hE ψ (.refl Z.toManifold)
        (reparClass hE ψ.symm (.refl Z.toManifold) a) = a := by
      rw [reparClass_reparClass, reparClass_congr (g₀ := ψ.trans ψ.symm)
        (g₀' := .refl X₀'.toManifold) (g₁ := (OrientedDiffeo.refl Z.toManifold).trans (.refl _))
        (g₁' := .refl Z.toManifold) (fun y => ψ.toDiffeo.symm_apply_apply y) (fun _ => rfl),
        reparClass_refl]
    conv_lhs => rw [← ha]
    rw [comp_reparClass, Category.id_comp]
    exact ha
  have := hl (𝟙 X₀')
  rwa [Category.comp_id] at this

variable (hE) in
def cylClass (ψ : OrientedDiffeo X₀'.toManifold X₀.toManifold) : X₀ ⟶ X₀' :=
  reparClass hE (.refl X₀.toManifold) ψ (𝟙 X₀)

theorem comp_cylClass (ψ : OrientedDiffeo X₁'.toManifold X₁.toManifold) (a : X₀ ⟶ X₁) :
    a ≫ cylClass hE ψ = reparClass hE (.refl X₀.toManifold) ψ a := by
  conv_lhs => rw [← reparClass_refl (hE := hE) a]
  rw [cylClass, comp_reparClass, Category.comp_id]

theorem cylClass_comp (ψ : OrientedDiffeo X₀'.toManifold X₀.toManifold) (b : X₀' ⟶ X₂) :
    cylClass hE ψ ≫ b = reparClass hE ψ.symm (.refl X₂.toManifold) b := by
  have hb : reparClass hE ψ (.refl X₂.toManifold)
      (reparClass hE ψ.symm (.refl X₂.toManifold) b) = b := by
    rw [reparClass_reparClass, reparClass_congr (g₀ := ψ.trans ψ.symm)
      (g₀' := .refl X₀'.toManifold) (g₁ := (OrientedDiffeo.refl X₂.toManifold).trans (.refl _))
      (g₁' := .refl X₂.toManifold) (fun y => ψ.toDiffeo.symm_apply_apply y) (fun _ => rfl),
      reparClass_refl]
  conv_lhs => rw [← hb]
  rw [cylClass, comp_reparClass, Category.id_comp, reparClass_refl]

theorem cylClass_comp_reparClass (φ : OrientedDiffeo X₀'.toManifold X₀.toManifold)
    (ψ : OrientedDiffeo X₁'.toManifold X₁.toManifold) (a : X₀ ⟶ X₁) :
    cylClass hE φ ≫ reparClass hE φ ψ a = a ≫ cylClass hE ψ := by
  rw [cylClass_comp, comp_cylClass, reparClass_reparClass]
  exact reparClass_congr (fun y => φ.toDiffeo.apply_symm_apply y) (fun _ => rfl) a

theorem cylClass_comp_cylClass (ψ : OrientedDiffeo X₁.toManifold X₀.toManifold)
    (χ : OrientedDiffeo X₂.toManifold X₁.toManifold) :
    cylClass hE ψ ≫ cylClass hE χ = cylClass hE (χ.trans ψ) := by
  rw [comp_cylClass]
  unfold cylClass
  rw [reparClass_reparClass]
  exact reparClass_congr (fun _ => rfl) (fun _ => rfl) _

theorem cylClass_refl (X : SmoothCob.{u} n) :
    cylClass hE (.refl X.toManifold) = 𝟙 X :=
  reparClass_refl _

theorem cylClass_comp_cylClass_symm (ψ : OrientedDiffeo X₁.toManifold X₀.toManifold) :
    cylClass hE ψ ≫ cylClass hE ψ.symm = 𝟙 X₀ := by
  rw [cylClass_comp_cylClass, ← cylClass_refl (hE := hE)]
  exact reparClass_congr (fun _ => rfl) (fun y => ψ.toDiffeo.apply_symm_apply y) _

theorem isMappingCylinderFun_repar {U : Cobordism Y₀ Y₀} (hU : U.IsMappingCylinderFun id)
    (ψ : OrientedDiffeo Y₀' Y₀) :
    (repar hE U (.refl Y₀) ψ).IsMappingCylinderFun ψ.toDiffeo.symm := by
  obtain ⟨F, h0, h1⟩ := hU
  exact ⟨F, h0, fun y => (h1 y).trans (congrArg U.inclOut (ψ.toDiffeo.apply_symm_apply y).symm)⟩

theorem idIsCylinder (X : SmoothCob.{u} n) :
    ∃ U : Cobordism X.toManifold X.toManifold, U.IsMappingCylinderFun id ∧
      (U.toClass : X ⟶ X) = 𝟙 X := by
  obtain ⟨U, hF, hU⟩ := id_eq_cylinder X
  exact ⟨U, hF, hU⟩

theorem exists_isMappingCylinderFun_cylClass (ψ : OrientedDiffeo X₀'.toManifold X₀.toManifold) :
    ∃ V : Cobordism X₀.toManifold X₀'.toManifold, V.IsMappingCylinderFun ψ.toDiffeo.symm ∧
      cylClass hE ψ = (V.toClass : X₀ ⟶ X₀') := by
  obtain ⟨U, hU, hUC⟩ := idIsCylinder X₀
  exact ⟨_, isMappingCylinderFun_repar hU ψ, by rw [cylClass, ← hUC]; rfl⟩

end SmoothCob
