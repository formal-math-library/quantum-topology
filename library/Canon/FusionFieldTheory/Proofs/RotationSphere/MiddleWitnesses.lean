/-
Composition witnesses with a moving middle object.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.FusionFieldTheory.ClosedCells.Lift
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Composition witnesses with a moving middle object

In a Segal space `Y` the triangles from `a` to `c` with a free middle object are, by a weak
homotopy equivalence over the middle object, the pairs of an arrow out of `a` and an arrow into
`c` that share that object. So if arrows out of `a` move over a cylinder, their targets following
a family that lifts to arrows into `c`, the composites at the two ends are homotopic.

## Main results

* `FusionFieldTheory.RotationSphere.isWeakEquivalence_toArrowPair`: the comparison with pairs.
* `FusionFieldTheory.RotationSphere.mk_compositeArrow_eq`: the two composites are homotopic.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat

/-- Homotopic pairs of maps into Kan complexes are homotopic. -/
theorem mk_lift_congr {K A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] {f f' : K ⟶ A}
    {g g' : K ⟶ B} (hf : HomotopyClass.mk f = HomotopyClass.mk f')
    (hg : HomotopyClass.mk g = HomotopyClass.mk g') :
    HomotopyClass.mk (lift f g) = HomotopyClass.mk (lift f' g') := by
  obtain ⟨F⟩ := HigherCat.nonempty_homotopy_of_mk_eq hf
  obtain ⟨G⟩ := HigherCat.nonempty_homotopy_of_mk_eq hg
  exact HomotopyClass.mk_eq_of_homotopy
    { h := lift F.h G.h
      h₀ := by rw [comp_lift, F.h₀, G.h₀]; rfl
      h₁ := by rw [comp_lift, F.h₁, G.h₁]; rfl
      rel := by ext _ ⟨⟨_, hx⟩, _⟩ <;> simp at hx }

/-- The product of two fibres over a point is the fibre of the fibre product. -/
theorem isPullback_lift_tensor {P₁ P₂ Q₁ Q₂ B : SSet.{u}} {k₁ : P₁ ⟶ Q₁} {k₂ : P₂ ⟶ Q₂}
    {r₁ : P₁ ⟶ Δ[0]} {r₂ : P₂ ⟶ Δ[0]} {p₁ : Q₁ ⟶ B} {p₂ : Q₂ ⟶ B} {pt : Δ[0] ⟶ B}
    (sq₁ : IsPullback k₁ r₁ p₁ pt) (sq₂ : IsPullback k₂ r₂ p₂ pt) :
    IsPullback
      (pullback.lift (fst P₁ P₂ ≫ k₁) (snd P₁ P₂ ≫ k₂) (by
        rw [Category.assoc, sq₁.w, Category.assoc, sq₂.w, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ pt) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) :
        P₁ ⊗ P₂ ⟶ pullback p₁ p₂)
      (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.fst p₁ p₂ ≫ p₁) pt := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun t => lift
      (sq₁.lift (t.fst ≫ pullback.fst _ _) t.snd (by rw [Category.assoc]; exact t.condition))
      (sq₂.lift (t.fst ≫ pullback.snd _ _) t.snd
        (by rw [Category.assoc, ← pullback.condition]; exact t.condition))) ?_ ?_ ?_⟩⟩
  · rw [pullback.lift_fst_assoc, Category.assoc, sq₁.w, ← Category.assoc]
    exact congrArg (· ≫ pt) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro t
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, lift_fst_assoc, IsPullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, IsPullback.lift_fst]
  · exact fun t => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro t m hm _
    ext : 1
    · refine sq₁.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [lift_fst, IsPullback.lift_fst, Category.assoc]
      rw [← hm, Category.assoc, pullback.lift_fst]
    · refine sq₂.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [lift_snd, IsPullback.lift_fst, Category.assoc]
      rw [← hm, Category.assoc, pullback.lift_snd]

variable (Y : SimplicialObject SSet.{u}) (a c : (Y _⦋0⦌) _⦋0⦌)

/-- The two ends of an arrow. -/
abbrev arrowEnds : Y _⦋1⦌ ⟶ Y _⦋0⦌ ⊗ Y _⦋0⦌ :=
  lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The three vertices of a triangle. -/
abbrev triangleVertices : Y _⦋2⦌ ⟶ Y _⦋0⦌ ⊗ (Y _⦋0⦌ ⊗ Y _⦋0⦌) :=
  lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

/-- The arrows out of `a`. -/
abbrev arrowsFrom : SSet.{u} :=
  hoPullback (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌)))

/-- The arrows into `c`. -/
abbrev arrowsInto : SSet.{u} :=
  hoPullback (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))

/-- The triangles from `a` to `c` with a free middle object. -/
abbrev middleWitnesses : SSet.{u} :=
  hoPullback (triangleVertices Y) (lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))

/-- The first side of a triangle with free middle. -/
def middleFirst : middleWitnesses Y a c ⟶ arrowsFrom Y a :=
  hoPullback.map (Y.δ 2) (𝟙 _) (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (by ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The second side of a triangle with free middle. -/
def middleSecond : middleWitnesses Y a c ⟶ arrowsInto Y c :=
  hoPullback.map (Y.δ 0) (𝟙 _) (snd _ _)
    (by ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The long side of a triangle with free middle. -/
def middleComposite : middleWitnesses Y a c ⟶ mapSpace Y a c :=
  hoPullback.map (Y.δ 1) (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (by ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp [SSet.comp_const])

/-- Both short sides have the middle object as free end. -/
theorem middleSides_snd :
    middleFirst Y a c ≫ hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))) =
      middleSecond Y a c ≫ hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)) := by
  rw [middleFirst, middleSecond, hoPullback.map_snd, hoPullback.map_snd]

/-- A triangle with free middle as a pair of arrows with a common free end. -/
def toArrowPair : middleWitnesses Y a c ⟶
    pullback (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
      (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))) :=
  pullback.lift (middleFirst Y a c) (middleSecond Y a c) (middleSides_snd Y a c)

variable (b : (Y _⦋0⦌) _⦋0⦌)

/-- An arrow from `a` to `b` as an arrow out of `a`. -/
def targetIncl : mapSpace Y a b ⟶ arrowsFrom Y a :=
  hoPullback.map (𝟙 _) (SSet.const b) (𝟙 _) (by simp) (by ext : 1 <;> simp [SSet.comp_const])

/-- An arrow from `b` to `c` as an arrow into `c`. -/
def sourceIncl : mapSpace Y b c ⟶ arrowsInto Y c :=
  hoPullback.map (𝟙 _) (SSet.const b) (𝟙 _) (by simp) (by ext : 1 <;> simp [SSet.comp_const])

/-- An arrow to `b` has free end `b`. -/
theorem targetIncl_snd : targetIncl Y a b ≫
    hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))) = SSet.const b :=
  (hoPullback.map_snd _ _ _ _ _).trans (SSet.comp_const _ _)

/-- An arrow from `b` has free end `b`. -/
theorem sourceIncl_snd : sourceIncl Y c b ≫
    hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)) = SSet.const b :=
  (hoPullback.map_snd _ _ _ _ _).trans (SSet.comp_const _ _)

/-- A witness over three objects as a triangle with free middle. -/
def middleIncl : compSpace Y a b c ⟶ middleWitnesses Y a c :=
  hoPullback.map (𝟙 _) (SSet.const b) (𝟙 _) (by simp)
    (by ext : 1 <;> [skip; ext : 1] <;> simp [SSet.comp_const])

/-- The first side of a witness. -/
theorem middleIncl_first :
    middleIncl Y a c b ≫ middleFirst Y a c = compSpace.first Y a b c ≫ targetIncl Y a b := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  congr 1

/-- The second side of a witness. -/
theorem middleIncl_second :
    middleIncl Y a c b ≫ middleSecond Y a c = compSpace.second Y a b c ≫ sourceIncl Y c b := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  congr 1

/-- The long side of a witness. -/
theorem middleIncl_composite :
    middleIncl Y a c b ≫ middleComposite Y a c = compSpace.composite Y a b c := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  unfold compSpace.composite
  congr 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Triangles with free middle are pairs of arrows.** -/
theorem isWeakEquivalence_toArrowPair (hY : IsSegalSpace Y) :
    HigherCat.IsWeakEquivalence (toArrowPair Y a c) := by
  have := hY.1 0
  have := hY.1 1
  have := hY.1 2
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  have := fibration_hoPullback_snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌)))
  have := fibration_hoPullback_snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))
  have := fibration_hoPullback_snd (triangleVertices Y)
    (lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))
  have := kanComplex_hoPullback (triangleVertices Y)
    (lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))
  have := kanComplex_hoPullback (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌)))
  have sqP := IsPullback.of_hasPullback
    (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
    (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))
  have : Fibration (pullback.fst
      (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
      (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))) :=
    fibration_of_isPullback sqP.flip
  have := isFibrant_of_fibration (pullback.fst
    (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
    (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))))
  refine isWeakEquivalence_of_isWeakEquivalence_fibres
    (p := hoPullback.snd (triangleVertices Y)
      (lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))))
    (q := pullback.fst _ _ ≫
      hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
    (by rw [toArrowPair, pullback.lift_fst_assoc, middleFirst, hoPullback.map_snd,
      Category.comp_id]) fun x => ⟨x, rfl, ?_⟩
  let k₁ := targetIncl Y a x
  let k₂ := sourceIncl Y c x
  have sq : IsPullback (middleIncl Y a c x) (hoPullback.snd _ _)
      (hoPullback.snd (triangleVertices Y)
        (lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))))
      (SSet.const x) :=
    isPullback_hoPullback_map_snd_of_eq _ _ _ _
  have sq₁ : IsPullback k₁ (hoPullback.snd _ _)
      (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌)))) (SSet.const x) :=
    isPullback_hoPullback_map_snd_of_eq _ _ _ _
  have sq₂ : IsPullback k₂ (hoPullback.snd _ _)
      (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))) (SSet.const x) :=
    isPullback_hoPullback_map_snd_of_eq _ _ _ _
  have sq' := isPullback_lift_tensor sq₁ sq₂
  refine ⟨_, _, _, _, _, _, lift (compSpace.first Y a x c) (compSpace.second Y a x c),
    sq, sq', ?_, isWeakEquivalence_lift_hoPullback_map_δ Y
      hY.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k₁) (lift_fst _ _))).trans
        ((middleIncl_first Y a c x).symm.trans ((congrArg (_ ≫ ·)
            (pullback.lift_fst _ _ _)).symm.trans
          (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k₂) (lift_snd _ _))).trans
        ((middleIncl_second Y a c x).symm.trans ((congrArg (_ ≫ ·)
            (pullback.lift_snd _ _ _)).symm.trans
          (Category.assoc _ _ _).symm))))

variable {Y a b c}

/-- **A moving arrow with lifted target has homotopic composites.** The first arrows move over
the cylinder on `K` from `φ` to `φ'`, their targets follow `s ≫ v`, and `Φ` lifts `v` to arrows
into `c`, with `r` over the base parameter: witnesses of composition of `φ` and of `φ'` with `r`
have homotopic long sides. -/
theorem mk_compositeArrow_eq (hY : IsSegalSpace Y) {K W : SSet.{u}} {v : W ⟶ Y _⦋0⦌}
    {Φ : W ⟶ arrowsInto Y c} (hΦ : Φ ≫ hoPullback.snd _ _ = v) {w₀ : W _⦋0⦌}
    (s : K ⊗ Δ[1] ⟶ W) (hs₀ : SSet.ι₀ ≫ s = SSet.const w₀) (hs₁ : SSet.ι₁ ≫ s = SSet.const w₀)
    (H : K ⊗ Δ[1] ⟶ arrowsFrom Y a) (hH : H ≫ hoPullback.snd _ _ = s ≫ v)
    {φ φ' : K ⟶ mapSpace Y a b} (h₀ : SSet.ι₀ ≫ H = φ ≫ targetIncl Y a b)
    (h₁ : SSet.ι₁ ≫ H = φ' ≫ targetIncl Y a b) {r : (mapSpace Y b c) _⦋0⦌}
    (hr : (sourceIncl Y c b).app (op ⦋0⦌) r = Φ.app (op ⦋0⦌) w₀) {ω ω' : K ⟶ compSpace Y a b c}
    (hω₁ : HomotopyClass.mk (ω ≫ compSpace.first Y a b c) = HomotopyClass.mk φ)
    (hω₂ : HomotopyClass.mk (ω ≫ compSpace.second Y a b c) = HomotopyClass.mk (SSet.const r))
    (hω₁' : HomotopyClass.mk (ω' ≫ compSpace.first Y a b c) = HomotopyClass.mk φ')
    (hω₂' : HomotopyClass.mk (ω' ≫ compSpace.second Y a b c) = HomotopyClass.mk (SSet.const r)) :
    HomotopyClass.mk (ω ≫ compSpace.composite Y a b c) =
      HomotopyClass.mk (ω' ≫ compSpace.composite Y a b c) := by
  have := hY.1 0
  have := hY.1 1
  have := hY.1 2
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback (triangleVertices Y)
    (lift (SSet.const a) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))
  have := kanComplex_hoPullback (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌)))
  have := kanComplex_hoPullback (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))
  have : SSet.KanComplex (mapSpace Y a b) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (mapSpace Y b c) := kanComplex_hoPullback _ _
  have := kanComplex_hoPullback
    (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
    (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))
  have := fibration_hoPullback_snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))
  let j : mapSpace Y a b ⊗ mapSpace Y b c ⟶
      hoPullback (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
        (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))) :=
    hoPullback.lift (a := fst _ _ ≫ targetIncl Y a b) (b := snd _ _ ≫ sourceIncl Y c b)
      (by rw [Category.assoc, targetIncl_snd, Category.assoc, sourceIncl_snd, SSet.comp_const,
        SSet.comp_const])
  let θ : middleWitnesses Y a c ⟶
      hoPullback (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
        (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c))) :=
    hoPullback.lift (middleSides_snd Y a c)
  have hθ : HigherCat.IsWeakEquivalence θ := by
    have e := (isWeakEquivalence_toArrowPair Y a c hY).comp
      (isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback
        (hoPullback.snd (arrowEnds Y) (lift (SSet.const a) (𝟙 (Y _⦋0⦌))))
        (hoPullback.snd (arrowEnds Y) (lift (𝟙 (Y _⦋0⦌)) (SSet.const c)))).flip)
    rw [hoPullback.comp_lift] at e
    exact (congrArg HigherCat.IsWeakEquivalence
      (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))).mp e
  have key : ∀ (ι : K ⟶ K ⊗ Δ[1]) (ψ : K ⟶ mapSpace Y a b) (η : K ⟶ compSpace Y a b c),
      HomotopyClass.mk (η ≫ compSpace.first Y a b c) = HomotopyClass.mk ψ →
      HomotopyClass.mk (η ≫ compSpace.second Y a b c) = HomotopyClass.mk (SSet.const r) →
      ι ≫ H = ψ ≫ targetIncl Y a b → ι ≫ s = SSet.const w₀ →
      HomotopyClass.mk ((η ≫ middleIncl Y a c b) ≫ θ) = HomotopyClass.mk
        (ι ≫ hoPullback.lift (a := H) (b := s ≫ Φ) (by rw [hH, Category.assoc, hΦ])) := by
    intro ι ψ η h₁ h₂ hι hιs
    have e : (η ≫ middleIncl Y a c b) ≫ θ =
        lift (η ≫ compSpace.first Y a b c) (η ≫ compSpace.second Y a b c) ≫ j := by
      simp only [θ, j, Category.assoc, hoPullback.comp_lift, middleIncl_first, middleIncl_second]
      exact hoPullback.lift_congr _ (by simp) (by simp)
    rw [e]
    refine (HomotopyClass.mk_comp_congr_left (mk_lift_congr h₁ h₂) j).trans
      (congrArg HomotopyClass.mk ?_)
    simp only [j, hoPullback.comp_lift]
    refine hoPullback.lift_congr _ ?_ ?_
    · simp [hι]
    · rw [← Category.assoc, lift_snd, SSet.const_comp, hr, ← Category.assoc, hιs,
        SSet.const_comp]
  have := mk_composite_eq hθ (middleComposite Y a c) hΦ s H hH
    (w := ω ≫ middleIncl Y a c b) (w' := ω' ≫ middleIncl Y a c b)
    (key _ φ ω hω₁ hω₂ h₀ hs₀) (key _ φ' ω' hω₁' hω₂' h₁ hs₁)
  simpa only [Category.assoc, middleIncl_composite] using this

end FusionFieldTheory.RotationSphere
