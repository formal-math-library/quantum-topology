import Canon.CobordismProgram.BaseChange.Proofs.FieldLift
import Canon.CobordismLow.Structured.Proofs.Opens.Deform
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.CobordismProgram.BaseChange.Proofs.Sides
import Canon.Lemmas.MilnorJoin.HigherHomotopy
import Canon.Models.WeakEquivalence.SimplexHelp
import Mathlib.Topology.LocalAtTarget

/-!
# Classes of frames under a change of base along a weak equivalence

An equivariant map of spaces with an action of the orthogonal group induces a map of classes of
points and vectors.  For a map of principal bundles over a weak equivalence of the bases it
induces weak equivalences of the bordisms with fields of classes: it factors through the space of
paths starting at an image, equivariantly equivalent to the source, whose evaluation at the end
has cube lifts.

## Main definitions

* `CobordismProgram.BaseChange.classMap φ hφ`: the map of classes.
* `CobordismProgram.BaseChange.pathSpace φ hφ`: the paths starting at an image.

## Main results

* `CobordismProgram.BaseChange.isWeakEquivalence_fieldBordMap_classMap`: the theorem.
-/

open CategoryTheory Set Topology Canon Canon.Bordism HigherCat
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

open CobordismLow.Opens (fieldBord fieldBordMap atTime)

variable {n : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Q]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q]

variable (φ : C(Q, P))
  (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (q : Q), φ (g • q) = g • φ q)

/-- An equivariant map on classes of points and tuples of vectors. -/
def classMap (φ : C(Q, P))
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) q, φ (g • q) = g • φ q) :
    C((structureClassType n Q).Value, (structureClassType n P).Value) where
  toFun := Quotient.map (fun x => (φ x.1, x.2)) fun x y ⟨g, h₁, h₂⟩ =>
    ⟨g, by rw [← hφ, h₁], h₂⟩
  continuous_toFun :=
    continuous_quotient_mk'.comp (φ.continuous.prodMap continuous_id) |>.quotient_lift _

/-- The class of the image. -/
theorem classMap_mk (q : Q) (w : Fin n → Ambient n) :
    classMap φ hφ (Quotient.mk (structureClassSetoid (n := n) Q) (q, w)) =
      Quotient.mk (structureClassSetoid (n := n) P) (φ q, w) :=
  rfl

/-- Maps of classes keep admissibility. -/
theorem classMap_isAdmissible (W : Submodule ℝ (Ambient n)) (c : (structureClassType n Q).Value)
    (hc : (structureClassType n Q).IsAdmissible W c) :
    (structureClassType n P).IsAdmissible W (classMap φ hφ c) := by
  induction c using Quotient.inductionOn with | _ x =>
  intro u v h
  obtain ⟨g, -, h₂⟩ := Quotient.exact (s := structureClassSetoid (n := n) P) h
  exact hc (g • x.1) v (Quotient.sound ⟨g, rfl, h₂⟩)

/-- Maps of classes reflect admissibility. -/
theorem isAdmissible_of_classMap (W : Submodule ℝ (Ambient n))
    (c : (structureClassType n Q).Value)
    (hc : (structureClassType n P).IsAdmissible W (classMap φ hφ c)) :
    (structureClassType n Q).IsAdmissible W c :=
  fun u v h => hc (φ u) v ((congrArg (classMap φ hφ) h).trans (classMap_mk φ hφ u v))

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] in
include hφ in
/-- The representatives over a given lift of the images form a continuous family. -/
theorem exists_representative {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {π : P → X}
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    (a : C(Z, Quotient (structureClassSetoid (n := n) Q))) (s : C(Z, P))
    (hs : ∀ z q w, a z = Quotient.mk _ (q, w) → π (φ q) = π (s z)) :
    ∃ r : C(Z, Q × (Fin n → Ambient n)),
      (∀ z, Quotient.mk (structureClassSetoid (n := n) Q) (r z) = a z) ∧
        ∀ z, φ (r z).1 = s z := by
  let T : Z × (Q × (Fin n → Ambient n)) → Z × Quotient (structureClassSetoid (n := n) Q) :=
    Prod.map id (Quotient.mk _)
  let S : Set (Z × Quotient (structureClassSetoid (n := n) Q)) := {w | a w.1 = w.2}
  have hT : IsOpenQuotientMap T := IsOpenQuotientMap.id.prodMap isOpenQuotientMap_class
  have hT' : IsOpenQuotientMap (S.restrictPreimage T) :=
    ⟨hT.surjective.restrictPreimage S, hT.continuous.restrictPreimage,
      IsOpenMap.restrictPreimage hT.isOpenMap S⟩
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h
    (φ.comp ⟨fun w : T ⁻¹' S => w.1.2.1, by fun_prop⟩)
    (s.comp ⟨fun w : T ⁻¹' S => w.1.1, by fun_prop⟩) fun w => hs _ _ w.1.2.2 w.2
  let R : T ⁻¹' S → Q × (Fin n → Ambient n) := fun w =>
    (g w • w.1.2.1, frameSMul (g w) w.1.2.2)
  have hR : Continuous R := by
    refine ((g.continuous.smul (by fun_prop))).prodMk (continuous_pi fun j => ?_)
    have hgc : Continuous fun w => (g w : Matrix (Fin n) (Fin n) ℝ) :=
      continuous_subtype_val.comp g.continuous
    simp only [frameSMul]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ((continuous_apply j).comp
      hgc)).smul (by fun_prop)
  have hmk : ∀ w : T ⁻¹' S,
      Quotient.mk (structureClassSetoid (n := n) Q) (R w) = a w.1.1 := fun w =>
    (Quotient.sound (s := structureClassSetoid (n := n) Q) ⟨g w, rfl, rfl⟩ :
      Quotient.mk _ w.1.2 = Quotient.mk _ (R w)).symm.trans
      w.2.symm
  have hφR : ∀ w, φ (R w).1 = s w.1.1 := fun w => (hφ _ _).trans (hg w)
  have hconst : ∀ w w' : T ⁻¹' S, w.1.1 = w'.1.1 → R w = R w' := fun w w' e => by
    obtain ⟨k, h₁, h₂⟩ := Quotient.exact (s := structureClassSetoid (n := n) Q)
      ((hmk w).trans ((congrArg a e).trans (hmk w').symm))
    have : k = 1 := h.eq_one_of_smul_eq (p := φ (R w).1) <| by
      rw [← hφ, h₁, hφR, hφR, e]
    subst this
    exact Prod.ext ((one_smul _ _).symm.trans h₁) ((frameSMul_one _).symm.trans h₂)
  choose pre hpre using fun z : Z => hT'.surjective ⟨(z, a z), rfl⟩
  have hz : ∀ z, (pre z).1.1 = z := fun z => congrArg (fun w : S => w.1.1) (hpre z)
  have hR' : Continuous fun w : S => R (pre w.1.1) := by
    refine hT'.continuous_comp_iff.1 (hR.congr fun w => hconst _ _ ?_)
    exact (hz _).symm
  refine ⟨⟨fun z => R (pre z), hR'.comp
    ((continuous_id.prodMk a.continuous).subtype_mk (p := (· ∈ S)) fun z => rfl)⟩,
    fun z => (hmk _).trans (congrArg a (hz z)), fun z => (hφR _).trans (congrArg s (hz z))⟩

/-- The paths starting at an image, with the point imaged. -/
def pathSpace (φ : C(Q, P))
    (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) q, φ (g • q) = g • φ q) :
    SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) (Q × C(I, P)) where
  carrier := {z | z.2 0 = φ z.1}
  smul_mem' g z hz := show g • z.2 0 = φ (g • z.1) by rw [hφ, ← hz.out]

instance continuousSMul_pathSpace :
    ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) (pathSpace φ hφ) := by
  refine ⟨Continuous.subtype_mk ((continuous_fst.smul ?_).prodMk ?_) _⟩
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_fst.comp continuous_fst).smul (continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd))

/-- The end of a path. -/
def pathEnd : C(pathSpace φ hφ, P) :=
  ⟨fun z => z.1.2 1, (continuous_eval_const (1 : I)).comp
    (continuous_snd.comp continuous_subtype_val)⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q] in
/-- The end is equivariant. -/
theorem pathEnd_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : pathSpace φ hφ) :
    pathEnd φ hφ (g • z) = g • pathEnd φ hφ z :=
  rfl

/-- A point as a constant path. -/
def pathConst : C(Q, pathSpace φ hφ) :=
  ⟨fun q => ⟨(q, ContinuousMap.const I (φ q)), show φ q = φ q from rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp φ.continuous)).subtype_mk _⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q] in
/-- Constant paths are equivariant. -/
theorem pathConst_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (q : Q) :
    pathConst φ hφ (g • q) = g • pathConst φ hφ q :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => hφ g q))

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] in
/-- A map of a cube into the base of a principal bundle lifts. -/
theorem exists_cube_lift {X : Type} [TopologicalSpace X] {π : P → X}
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
    {k : ℕ} (b : C(Fin k → I, X)) : ∃ L : C(Fin k → I, P), ∀ z, π (L z) = b z := by
  obtain ⟨p, hp⟩ := h.surjective (b 0)
  obtain ⟨M, hM, -, -⟩ := Bundle.exists_lift (fun x => (h x).imp fun e he => he.1)
    (⟨fun q : (Fin k → I) × I => b fun i => q.2 * q.1 i, by fun_prop⟩ :
      C((Fin k → I) × I, X))
    (ContinuousMap.const _ p) fun y => hp.trans (congrArg b (funext fun i => (zero_mul _).symm))
  exact ⟨M.comp ⟨fun y => (y, 1), by fun_prop⟩,
    fun z => (hM z 1).trans (congrArg b (funext fun i => one_mul _))⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : P → X} {ρ : Q → Y}
  {f : C(Y, X)} (hP : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
  (hQ : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) ρ)
  (hf : ∀ q, π (φ q) = f (ρ q)) (hw : f.IsWeakHomotopyEquiv)

include hP hQ hf hw in
/-- The end of paths has cube lifts on classes. -/
theorem hasCubeLifts_classMap_pathEnd :
    HasCubeLifts (classMap (pathEnd φ hφ) (pathEnd_smul φ hφ)) := by
  intro k b a hab
  let πc : C(Quotient (structureClassSetoid (n := n) P), X) :=
    ⟨Quotient.lift (fun x => π x.1) (fun x y ⟨g, hg, _⟩ => by rw [← hg, hP.map_smul]),
      (hP.continuous.comp continuous_fst).quotient_lift _⟩
  obtain ⟨s₀, hs₀⟩ := exists_cube_lift hP (πc.comp b)
  obtain ⟨sec, hsb, hss⟩ := exists_representative (ContinuousMap.id P) (fun _ _ => rfl)
    hP b s₀
    fun z q w e => ((hs₀ z).trans (congrArg πc e)).symm
  let s : C(Fin k → I, P) := ⟨fun z => (sec z).1, sec.continuous.fst⟩
  have hbs : ∀ z, b z = Quotient.mk _ (s z, (sec z).2) := fun z => (hsb z).symm
  obtain ⟨r, hra, hrs⟩ := exists_representative (pathEnd φ hφ) (pathEnd_smul φ hφ) hP a
    (s.comp ⟨Subtype.val, continuous_subtype_val⟩) fun z q w e => by
      have e' := (hab z).symm.trans (congrArg (classMap _ (pathEnd_smul φ hφ)) e)
      exact ((hs₀ z.1).trans (congrArg πc e')).symm.trans
        (congrArg π (hss z.1)).symm
  have hvec : ∀ z, (r z).2 = (sec z.1).2 := fun z => by
    obtain ⟨g, h₁, h₂⟩ := Quotient.exact
      (((congrArg (classMap _ (pathEnd_smul φ hφ)) (hra z)).trans (hab z)).trans (hbs z.1))
    have : g = 1 := hP.eq_one_of_smul_eq (h₁.trans (hrs z).symm)
    subst this
    exact (frameSMul_one _).symm.trans h₂
  let u : C(Cube.boundary (Fin k) × I, P) := ⟨fun q => (r q.1).1.1.2 q.2,
    continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
      (r.continuous.fst))).comp continuous_fst).prodMk continuous_snd)⟩
  have hπu : ∀ z, π (u (z, 0)) = f (ρ (r z).1.1.1) := fun z =>
    (congrArg π (r z).1.2).trans (hf _)
  have hHelp := WeakEquivalence.HelpHomotopy.of_homeomorph
    (exists_simplex_homeomorph_cube k).choose.symm
    (fun x => by
      conv_lhs => rw [← (exists_simplex_homeomorph_cube k).choose.apply_symm_apply x]
      exact ((exists_simplex_homeomorph_cube k).choose_spec _).symm)
    (WeakEquivalence.helpHomotopy_simplex hw k)
  obtain ⟨c, Γ, hc, hΓ₀, hΓ₁, hΓ⟩ := hHelp
    ⟨fun z => ρ (r z).1.1.1, hQ.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp r.continuous.fst))⟩
    ⟨fun z => π (s z), hP.continuous.comp s.continuous⟩
    ⟨fun q => π (u q), hP.continuous.comp u.continuous⟩
    hπu fun z => congrArg π (hrs z)
  -- the track over the cube, lifted from its end and corrected on the boundary
  obtain ⟨M, hM, hM₀, -⟩ := Bundle.exists_lift (fun x => (hP x).imp fun e he => he.1)
    (Γ.comp ⟨fun q : (Fin k → I) × I => (q.1, unitInterval.symm q.2), by fun_prop⟩) s
    fun y => by
      simpa using (hΓ₁ y).symm
  let L : C((Fin k → I) × I, P) :=
    M.comp ⟨fun q => (q.1, unitInterval.symm q.2), by fun_prop⟩
  have hL : ∀ y t, π (L (y, t)) = Γ (y, t) := fun y t => by
    refine (hM y (unitInterval.symm t)).trans ?_
    simp
  have hL₁ : ∀ y, L (y, 1) = s y := fun y => by simpa [L] using hM₀ y
  obtain ⟨g₁, hg₁⟩ := CobordismLow.exists_continuous_smul_eq hP
    (L.comp ⟨fun q : Cube.boundary (Fin k) × I => (q.1.1, q.2), by fun_prop⟩) u
    fun q => (hL _ _).trans (hΓ q.1 q.2)
  obtain ⟨e, hes, het⟩ := exists_extension_sides_top g₁ (ContinuousMap.const _ 1) fun z =>
    hP.eq_one_of_smul_eq (p := s z.1) <| (congrArg (g₁ (z, 1) • ·) (hL₁ z.1)).symm.trans
      ((hg₁ (z, 1)).trans (hrs z))
  let track : C(Fin k → I, C(I, P)) :=
    ContinuousMap.curry ⟨fun p => e p • L p, e.continuous.smul L.continuous⟩
  have htrack : ∀ y t, π (track y t) = Γ (y, t) := fun y t => (hP.map_smul _ _).trans (hL y t)
  -- the starting point
  obtain ⟨q₀, hq₀⟩ := exists_cube_lift hQ c
  obtain ⟨g₀, hg₀⟩ := CobordismLow.exists_continuous_smul_eq hP (φ.comp q₀)
    ⟨fun y => track y 0, (continuous_eval_const (0 : I)).comp track.continuous⟩ fun y =>
      ((hf _).trans (congrArg f (hq₀ y))).trans ((htrack y 0).trans (hΓ₀ y)).symm
  let q : C(Fin k → I, pathSpace φ hφ) :=
    ⟨fun y => ⟨(g₀ y • q₀ y, track y), ((hφ _ _).trans (hg₀ y)).symm⟩,
      ((g₀.continuous.smul q₀.continuous).prodMk track.continuous).subtype_mk _⟩
  refine ⟨⟨fun y => Quotient.mk _ (q y, (sec y).2),
    continuous_quotient_mk'.comp (q.continuous.prodMk sec.continuous.snd)⟩,
    fun z => ?_, fun y => ?_⟩
  · refine (congrArg (Quotient.mk _) (Prod.ext ?_ (hvec z).symm)).trans (hra z)
    have ht : track z.1 = (r z).1.1.2 := ContinuousMap.ext fun t => by
      change e (z.1, t) • L (z.1, t) = u (z, t)
      rw [hes z t]
      exact hg₁ (z, t)
    refine Subtype.ext (Prod.ext ?_ ht)
    have hρ : ρ (r z).1.1.1 = ρ (g₀ z.1 • q₀ z.1) := by
      rw [hQ.map_smul, hq₀]
      exact (hc z).symm
    obtain ⟨g, hg⟩ := hQ.exists_smul_eq hρ
    have : g = 1 := hP.eq_one_of_smul_eq (p := φ (r z).1.1.1) <| by
      rw [← hφ, hg, hφ, ← (r z).1.2, ← ht]
      exact hg₀ z.1
    subst this
    exact (hg.symm.trans (one_smul _ _))
  · have he : pathEnd φ hφ (q y) = s y := by
      change e (y, 1) • L (y, 1) = s y
      rw [het, ContinuousMap.const_apply, one_smul, hL₁]
    refine (classMap_mk _ _ _ _).trans (Eq.trans ?_ (hbs y).symm)
    rw [he]

/-- The map shrinking paths to a time. -/
def shrinkAt (t : I) : C(pathSpace φ hφ, pathSpace φ hφ) :=
  ⟨fun z => ⟨(z.1.1, z.1.2.comp ⟨fun u => t * u, by fun_prop⟩),
    show z.1.2 (t * 0) = _ from (congrArg z.1.2 (mul_zero _)).trans z.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk ((ContinuousMap.continuous_precomp _).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q] in
/-- Shrinking is equivariant. -/
theorem shrinkAt_smul (t : I) (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : pathSpace φ hφ) :
    shrinkAt φ hφ t (g • z) = g • shrinkAt φ hφ t z :=
  rfl

/-- Shrinking of paths, as a family of maps of classes. -/
def pathShrink : C(I × (structureClassType n (pathSpace φ hφ)).Value,
    (structureClassType n (pathSpace φ hφ)).Value) where
  toFun p := classMap (shrinkAt φ hφ p.1) (shrinkAt_smul φ hφ p.1) p.2
  continuous_toFun := by
    refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_class).continuous_comp_iff.1 ?_
    refine continuous_quotient_mk'.comp (Continuous.prodMk (Continuous.subtype_mk
      (Continuous.prodMk (by fun_prop) ?_) _) (by fun_prop))
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))))).prodMk
        ((continuous_fst.comp continuous_fst).mul continuous_snd))

include hP hQ hf hw in
/-- **Invariance in the base.** A map of principal bundles over a weak equivalence induces weak
equivalences of bordisms with fields of classes at every index. -/
theorem isWeakEquivalence_fieldBordMap_classMap (d : CobordismLow.Local.Index n) :
    HigherCat.IsWeakEquivalence
      ((fieldBordMap (classMap φ hφ) (classMap_isAdmissible φ hφ)).app d) := by
  let i := classMap (pathConst φ hφ) (pathConst_smul φ hφ)
  let p : C(pathSpace φ hφ, Q) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let r := classMap p fun (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : pathSpace φ hφ) =>
    show (g • z).1.1 = g • z.1.1 from rfl
  let v := pathShrink φ hφ
  have hv : ∀ t W x, (structureClassType n (pathSpace φ hφ)).IsAdmissible W x →
      (structureClassType n (pathSpace φ hφ)).IsAdmissible W (atTime v t x) := fun t =>
    classMap_isAdmissible (shrinkAt φ hφ t) (shrinkAt_smul φ hφ t)
  let F := (fieldBordMap i (classMap_isAdmissible _ _)).app d
  let G := (fieldBordMap r (classMap_isAdmissible _ _)).app d
  let E := (fieldBordMap (classMap (pathEnd φ hφ) (pathEnd_smul φ hφ))
    (classMap_isAdmissible _ _)).app d
  have hri : ∀ c, r (i c) = c := fun c => Quotient.inductionOn c fun x => rfl
  have h₀ : ∀ c, atTime v 0 c = i (r c) := fun c => Quotient.inductionOn c fun x =>
    congrArg (Quotient.mk _) (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
      (congrArg x.1.1.2 (zero_mul t)).trans x.1.2))) rfl)
  have h₁ : ∀ c, atTime v 1 c = c := fun c => Quotient.inductionOn c fun x =>
    congrArg (Quotient.mk _) (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
      congrArg x.1.1.2 (one_mul t)))) rfl)
  have hE : ∀ c, classMap (pathEnd φ hφ) (pathEnd_smul φ hφ) (i c) = classMap φ hφ c :=
    fun c => Quotient.inductionOn c fun x => rfl
  have hFG : F ≫ G = 𝟙 _ := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' => hri _
  have hGF : HomotopyClass.mk (G ≫ F) = HomotopyClass.mk (𝟙 _) := by
    have e₀ : (fieldBordMap (atTime v 0) (hv 0)).app d = G ≫ F :=
      SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x =>
        by
          refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' => h₀ _
          rfl
    have e₁ : (fieldBordMap (atTime v 1) (hv 1)).app d = 𝟙 _ :=
      SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x =>
        by
          refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' => h₁ _
          rfl
    rw [← e₀, ← e₁]
    exact CobordismLow.Opens.homotopyClass_fieldBordMap_eq v hv d
  have e : (fieldBordMap (classMap φ hφ) (classMap_isAdmissible φ hφ)).app d = F ≫ E :=
    SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x =>
      by
        refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' => (hE _).symm
        rfl
  rw [e]
  exact IsWeakEquivalence.comp
    (isWeakEquivalence_of_homotopyInverse F G (congrArg HomotopyClass.mk hFG) hGF)
    (isWeakEquivalence_fieldBordMap_of_hasCubeLifts (isAdmissible_of_classMap _ _)
      (hasCubeLifts_classMap_pathEnd φ hφ hP hQ hf hw) d)

end CobordismProgram.BaseChange
