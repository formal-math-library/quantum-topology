import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic.Sanity

open CategoryTheory CoordinateFree OnePoint

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The levelwise square `X × X` of a `G`-prespectrum, `G` acting diagonally. -/
def sqPre (X : GPrespectrum.{0, 0, 0} 𝒰) : GPrespectrum.{0, 0, 0} 𝒰 where
  space V := X.space V × X.space V
  base V := (X.base V, X.base V)
  structureMap V W h :=
    ⟨fun p => (X.structureMap V W h (p.1.1, p.2), X.structureMap V W h (p.1.2, p.2)),
      ((X.structureMap V W h).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      ((X.structureMap V W h).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  structureMap_base V W h a :=
    Prod.ext (X.structureMap_base V W h a) (X.structureMap_base V W h a)
  structureMap_infty V W h x :=
    Prod.ext (X.structureMap_infty V W h x.1) (X.structureMap_infty V W h x.2)
  structureMap_self V x := Prod.ext (X.structureMap_self V x.1) (X.structureMap_self V x.2)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
    Prod.ext (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.1 a b)
      (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.2 a b)
  act V g p := (X.act V g p.1, X.act V g p.2)
  continuous_act V :=
    ((X.continuous_act V).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((X.continuous_act V).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  act_one V p := Prod.ext (X.act_one V p.1) (X.act_one V p.2)
  act_mul V g h p := Prod.ext (X.act_mul V g h p.1) (X.act_mul V g h p.2)
  act_base V g := Prod.ext (X.act_base V g) (X.act_base V g)
  structureMap_act V W h g x a b hab :=
    Prod.ext (X.structureMap_act V W h g x.1 a b hab) (X.structureMap_act V W h g x.2 a b hab)

/-- The object `X × X` of `𝒫_G`. -/
def sqObj (X : GPrespectrumArrows 𝒰) : GPrespectrumArrows 𝒰 := sqPre X

/-- `f × f : X × X → Y × Y` for an arrow `f` of `𝒫_G`. -/
def sqMap {X Y : GPrespectrumArrows 𝒰} (f : X ⟶ Y) : sqObj X ⟶ sqObj Y :=
  Prespectrum.Hom.mk (fun V => ⟨fun p => (f.map V p.1, f.map V p.2),
    ((f.map V).continuous.comp continuous_fst).prodMk ((f.map V).continuous.comp continuous_snd)⟩)
    (fun V => Prod.ext (f.map_base V) (f.map_base V))
    (fun V W h p =>
      Prod.ext (f.map_structureMap V W h (p.1.1, p.2)) (f.map_structureMap V W h (p.1.2, p.2)))

/-- The functor `X ↦ X × X` on `𝒫_G`. -/
def sqFunctor : GPrespectrumArrows 𝒰 ⥤ GPrespectrumArrows 𝒰 where
  obj X := sqObj X
  map f := sqMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The diagonal `X → X × X`. -/
def diag (X : GPrespectrumArrows 𝒰) : X ⟶ sqObj X :=
  Prespectrum.Hom.mk (fun _ => ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩)
    (fun _ => rfl) (fun _ _ _ _ => rfl)

/-- The product `(X × X) × (X × X) → X × X`, `((a, b), (c, d)) ↦ (a, d)`. -/
def outer (X : GPrespectrumArrows 𝒰) : sqObj (sqObj X) ⟶ sqObj X :=
  Prespectrum.Hom.mk (fun _ => ⟨fun p => (p.1.1, p.2.2),
    (continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)⟩)
    (fun _ => rfl) (fun _ _ _ _ => rfl)

/-- The cotensor monad `X ↦ X × X` on `𝒫_G`. -/
def sqMonad : Monad (GPrespectrumArrows 𝒰) where
  toFunctor := sqFunctor
  η := { app := diag, naturality _ _ _ := rfl }
  μ := { app := outer, naturality _ _ _ := rfl }
  assoc _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl

/-- The cotensor `G`-monad `X ↦ X × X` on `𝒫_G`: a `G`-functor (conjugation is computed
coordinatewise) whose unit (the diagonal) and product are `G`-maps. -/
def sqGMonad : GMonad G (GPrespectrumArrows 𝒰) where
  toMonad := sqMonad
  map_smul _ _ := rfl
  smul_η g X :=
    (SModuleSanity.smul_eq_self_iff (diag X)).2 (fun _ _ _ => rfl) g
  smul_μ g X :=
    (SModuleSanity.smul_eq_self_iff (outer X)).2 (fun _ _ _ => rfl) g

section Z

variable {U' : Type} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] (𝒱 : GUniverse ℤˣ U')

theorem subsingleton_diff {V W : 𝒱.indexingSet} (hVW : V.1 = W.1) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ c : ↥(W.1 ⊓ V.1ᗮ), (c : U') = 0 := fun c => by
    have hc : (c : U') ∈ V.1 ⊓ V.1ᗮ := ⟨hVW.ge c.2.1, c.2.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hc
    exact (Submodule.mem_bot ℝ).1 hc
  rw [key a, key b]

theorem discrete_diff {V W : 𝒱.indexingSet} (hVW : V.1 = W.1) :
    DiscreteTopology (ℤ × OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have := subsingleton_diff 𝒱 hVW
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

open scoped Classical in
/-- `i_{V,W} : ℤ ∧ S^{W-V} → ℤ`: the identification `ℤ ∧ S⁰ = ℤ` when `V = W`, else `∗`. -/
def zStr (V W : 𝒱.indexingSet) : C(ℤ × OnePoint ↥(W.1 ⊓ V.1ᗮ), ℤ) :=
  ⟨fun p => if V.1 = W.1 then p.2.elim 0 fun _ => p.1 else 0, by
    by_cases hVW : V.1 = W.1
    · have := discrete_diff 𝒱 hVW
      exact continuous_of_discreteTopology
    · simp only [hVW, ↓reduceIte]
      exact continuous_const⟩

theorem zStr_pos {V W : 𝒱.indexingSet} (hVW : V.1 = W.1) (p) :
    zStr 𝒱 V W p = p.2.elim 0 fun _ => p.1 := if_pos hVW

theorem zStr_neg {V W : 𝒱.indexingSet} (hVW : ¬ V.1 = W.1) (p) : zStr 𝒱 V W p = 0 :=
  if_neg hVW

theorem zStr_zero (V W : 𝒱.indexingSet) (a) : zStr 𝒱 V W (0, a) = 0 := by
  by_cases hVW : V.1 = W.1
  · rw [zStr_pos 𝒱 hVW]; cases a <;> rfl
  · exact zStr_neg 𝒱 hVW _

/-- The `ℤˣ`-prespectrum `Z`: `Z_V = ℤ`, basepoint `0`, `u · n = u n`, `i_{V,V}` the
identification `ℤ ∧ S⁰ = ℤ` and `i_{V,W} = ∗` for `V < W`. -/
def zPre : GPrespectrum.{0, 0, 0} 𝒱 where
  space _ := ℤ
  base _ := 0
  structureMap V W _ := zStr 𝒱 V W
  structureMap_base V W _ a := zStr_zero 𝒱 V W a
  structureMap_infty V W _ x := by
    by_cases hVW : V.1 = W.1
    · rw [zStr_pos 𝒱 hVW]; rfl
    · exact zStr_neg 𝒱 hVW _
  structureMap_self V x := by rw [zStr_pos 𝒱 rfl]; rfl
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    by_cases e₁₂ : V₁.1 = V₂.1
    · rw [zStr_pos 𝒱 e₁₂]
      by_cases e₂₃ : V₂.1 = V₃.1
      · rw [zStr_pos 𝒱 e₂₃, zStr_pos 𝒱 (e₁₂.trans e₂₃)]; rfl
      · rw [zStr_neg 𝒱 e₂₃, zStr_neg 𝒱 (fun e => e₂₃ (e₁₂.symm.trans e))]
    · have e₁₃ : ¬ V₁.1 = V₃.1 := fun e => e₁₂ (le_antisymm h₁₂ (e ▸ h₂₃))
      rw [zStr_neg 𝒱 e₁₂, zStr_neg 𝒱 e₁₃, zStr_zero]
  act _ u n := (u : ℤ) * n
  continuous_act _ := continuous_of_discreteTopology
  act_one _ n := one_mul n
  act_mul _ u v n := by rw [Units.val_mul, mul_assoc]
  act_base _ u := mul_zero _
  structureMap_act V W _ u x a b _ := by
    by_cases hVW : V.1 = W.1
    · rw [zStr_pos 𝒱 hVW, zStr_pos 𝒱 hVW]; rfl
    · rw [zStr_neg 𝒱 hVW, zStr_neg 𝒱 hVW, mul_zero]

/-- `Z` as an object of `𝒫_{ℤˣ}`. -/
def zObj : GPrespectrumArrows 𝒱 := zPre 𝒱

/-- The first projection `Z × Z → Z`. -/
def zFst : sqObj (zObj 𝒱) ⟶ zObj 𝒱 :=
  Prespectrum.Hom.mk (fun _ => ⟨fun p => p.1, continuous_fst⟩) (fun _ => rfl)
    (fun _ _ _ _ => rfl)

end Z

/-- The cotensor `ℤˣ`-monad `X ↦ F({1, 2}₊, X) = X × X` on `𝒫_{ℤˣ}` over `ℝ^∞` with the trivial
action: a genuine `G`-monad on the source's `𝒫_G`, not `𝕃 = ℒ(1) ⋉ −`. -/
def sqGMonadR : GMonad ℤˣ (GPrespectrumArrows SModuleSanity.Closed.univR) := sqGMonad

/-- The algebra `(Z, pr₁ : Z × Z → Z)` of the cotensor `ℤˣ`-monad over `ℝ^∞`, `Z` the
`ℤˣ`-prespectrum with every level `ℤ` (`u · n = u n`); `pr₁` is a `ℤˣ`-map. -/
def zAlgebraR : sqGMonadR.Algebra where
  A := zObj SModuleSanity.Closed.univR
  a := zFst SModuleSanity.Closed.univR
  unit := rfl
  assoc := rfl
  smul_a g := (SModuleSanity.smul_eq_self_iff (zFst SModuleSanity.Closed.univR)).2
    (fun _ _ _ => rfl) g

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
