import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Level

/-!
# Function spectra for maps tested on compact Hausdorff spaces

Let `T` be a space over the linear isometries `Uⁿ⁺¹ → U`, `X₁, …, Xₙ` prespectra and `Y` a spectrum.
The maps `T ⋉ (− ∧ X₁ ∧ ⋯ ∧ Xₙ) → Y`, continuous along compact Hausdorff spaces over `T` and the
levels of the `Xᵢ`, form a spectrum. Its topology is the initial one for the spectra of sections
over these compact Hausdorff spaces.

## Main definitions

* `ComplementaryLemmas.FunctionSpectrum.Point`: the points of a level.
* `ComplementaryLemmas.FunctionSpectrum.functionSpectrum`: the spectrum.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (imageLevel piLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.FunctionSpectrum

section Initial

variable {ι : Type*} {F : Type*} {S : ι → Type*} [hF : TopologicalSpace F]
  [∀ i, TopologicalSpace (S i)] {e : ∀ i, F → S i}

/-- A map to a space with an initial topology is continuous when its components are. -/
theorem continuous_of_initial (h : hF = ⨅ i, .induced (e i) inferInstance) {A : Type*}
    [TopologicalSpace A] {φ : A → F} (hφ : ∀ i, Continuous fun a => e i (φ a)) : Continuous φ := by
  subst h
  exact continuous_iInf_rng.2 fun i => continuous_induced_rng.2 (hφ i)

/-- The components of an initial topology are continuous. -/
theorem continuous_component (h : hF = ⨅ i, .induced (e i) inferInstance) (i : ι) :
    Continuous (e i) := by
  subst h
  exact continuous_iInf_dom continuous_induced_dom

/-- For a space `F` with the initial topology of maps to spaces `Sᵢ`, and likewise `F'` and `S'ᵢ`, a
bijection of `F` with the based maps `K → F'` is a homeomorphism when it lies over homeomorphisms of
the `Sᵢ` with the based maps `K → S'ᵢ`. -/
theorem isHomeomorph_of_initial {K F' : Type*} {S' : ι → Type*}
    [TopologicalSpace K] [LocallyCompactSpace K] (k₀ : K) [hF' : TopologicalSpace F']
    [∀ i, TopologicalSpace (S' i)] {e' : ∀ i, F' → S' i}
    (h : hF = ⨅ i, .induced (e i) inferInstance) (h' : hF' = ⨅ i, .induced (e' i) inferInstance)
    (f₀ : F') {s₀ : ∀ i, S' i} (hs : ∀ i, e' i f₀ = s₀ i)
    (σ : F → ContinuousMap.BasedMap k₀ f₀)
    (ρ : ∀ i, S i ≃ₜ ContinuousMap.BasedMap k₀ (s₀ i))
    (hρ : ∀ i x k, e' i ((σ x).1 k) = (ρ i (e i x)).1 k) (hσ : Function.Bijective σ) :
    IsHomeomorph σ := by
  have hc : Continuous σ := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_of_initial h' fun i => ?_)
    refine (continuous_eval.comp ((continuous_subtype_val.comp ((ρ i).continuous.comp
      ((continuous_component h i).comp continuous_fst))).prodMk continuous_snd)).congr fun p => ?_
    exact (hρ i p.1 p.2).symm
  refine (Homeomorph.isHomeomorph
    { Equiv.ofBijective σ hσ with
      continuous_toFun := hc
      continuous_invFun := continuous_of_initial h fun i => ?_ } : IsHomeomorph σ)
  have key : Continuous fun g : ContinuousMap.BasedMap k₀ f₀ => (ρ i).symm
      ⟨(⟨e' i, continuous_component h' i⟩ : C(F', S' i)).comp g.1,
        (congrArg (e' i) g.2).trans (hs i)⟩ :=
    (ρ i).symm.continuous.comp (((ContinuousMap.continuous_postcomp _).comp
      continuous_subtype_val).subtype_mk _)
  refine key.congr fun g => ?_
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext (ContinuousMap.ext fun k => ?_)
  refine Eq.trans ?_ (hρ i _ k)
  exact congrArg (fun g' : ContinuousMap.BasedMap k₀ f₀ => e' i (g'.1 k))
    ((Equiv.ofBijective σ hσ).apply_symm_apply g).symm

end Initial

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}

/-- A compact Hausdorff space over `T` and over the product of the levels `Vᵢ` of the `Xᵢ`. -/
structure Test (T : Type u) [TopologicalSpace T]
    (X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) where
  /-- The space. -/
  P : Type u
  [top : TopologicalSpace P]
  [compact : CompactSpace P]
  [t2 : T2Space P]
  /-- The map to `T`. -/
  t : C(P, T)
  /-- The levels. -/
  V : Fin n → (IndexingSet.univ : IndexingSet U)
  /-- The map to the product of the levels. -/
  x : C(P, ∀ i, (X i).space (V i))

section Test

variable {T : Type u} [TopologicalSpace T]
  {X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (τ : Test T X)

instance : TopologicalSpace τ.P := τ.top

instance : CompactSpace τ.P := τ.compact

instance : T2Space τ.P := τ.t2

end Test

variable {T : Type u} [TopologicalSpace T]
  (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin (n + 1) => U) U))
  (X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U))
  (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))

/-- The levels `(V, V'₁, …, V'ₙ)`. -/
abbrev levels (V : (IndexingSet.univ : IndexingSet U))
    (V' : Fin n → (IndexingSet.univ : IndexingSet U)) :
    Fin (n + 1) → (IndexingSet.univ : IndexingSet U) :=
  Fin.cons V V'

variable {X} in
/-- The sections over the test space. -/
abbrev Sec (τ : Test T X) (V : (IndexingSet.univ : IndexingSet U)) : Type u :=
  ThomSection.Level (ξ.comp τ.t) Y (piLevel (levels V τ.V))

variable {ξ X Y} in
/-- The value of a section at a point of the test space. -/
abbrev Sec.eval {τ : Test T X} {V : (IndexingSet.univ : IndexingSet U)} (s : Sec ξ Y τ V)
    (p : τ.P) : Y.obj.space (imageLevel (ξ (τ.t p)) (levels V τ.V)) :=
  ThomSection.evalLevel (ξ.comp τ.t) Y (piLevel (levels V τ.V)) p s

/-- A point of the level `V` of the function spectrum: the maps `X₁(V₁) × ⋯ × Xₙ(Vₙ) → Y(W)`, `W`
the image of `V ⊕ V₁ ⊕ ⋯ ⊕ Vₙ` under the isometry of `t`. -/
@[ext]
structure Point (V : (IndexingSet.univ : IndexingSet U)) where
  /-- The map of `t`. -/
  val : ∀ (t : T) (V' : Fin n → (IndexingSet.univ : IndexingSet U)),
    (∀ i, (X i).space (V' i)) → Y.obj.space (imageLevel (ξ t) (levels V V'))
  /-- It is based in each variable. -/
  map_base : ∀ t V' x i, x i = (X i).base (V' i) → val t V' x = Y.obj.base _
  /-- It is compatible with the structure maps. -/
  map_structureMap : ∀ t (V' V'' : Fin n → (IndexingSet.univ : IndexingSet U))
    (h : ∀ i, (V' i).1 ≤ (V'' i).1)
    (h' : (imageLevel (ξ t) (levels V V')).1 ≤ (imageLevel (ξ t) (levels V V'')).1)
    (x : ∀ i, (X i).space (V' i)) (a : ∀ i, ↥((V'' i).1 ⊓ (V' i).1ᗮ))
    (b : ↥((imageLevel (ξ t) (levels V V'')).1 ⊓ (imageLevel (ξ t) (levels V V')).1ᗮ)),
    (b : U) = ξ t (toLp 2 (Fin.cons 0 fun i => (a i : U))) →
      val t V'' (fun i => (X i).structureMap _ _ (h i) (x i, OnePoint.some (a i))) =
        Y.obj.structureMap _ _ h' (val t V' x, OnePoint.some b)
  /-- Over a compact Hausdorff space the values form a continuous section. -/
  exists_section : ∀ τ : Test T X, ∃ s : Sec ξ Y τ V, ∀ p, s.eval p = val (τ.t p) τ.V (τ.x p)

variable {ξ X Y} {V V₁ : (IndexingSet.univ : IndexingSet U)}

/-- The section that a point gives over a test space. -/
def Point.sec (f : Point ξ X Y V) (τ : Test T X) : Sec ξ Y τ V :=
  (f.exists_section τ).choose

/-- The values of the section of a point. -/
theorem Point.eval_sec (f : Point ξ X Y V) (τ : Test T X) (p : τ.P) :
    (f.sec τ).eval p = f.val (τ.t p) τ.V (τ.x p) :=
  (f.exists_section τ).choose_spec p

/-- The topology of the level `V`: the initial one of the sections over all test spaces. -/
instance : TopologicalSpace (Point ξ X Y V) :=
  ⨅ τ : Test T X, .induced (fun f => f.sec τ) inferInstance

/-- Maps to a level of the function spectrum are continuous when their sections are. -/
theorem continuous_point {A : Type*} [TopologicalSpace A] {φ : A → Point ξ X Y V}
    (h : ∀ τ : Test T X, Continuous fun a => (φ a).sec τ) : Continuous φ :=
  continuous_of_initial rfl h

/-- The section of a point depends continuously on the point. -/
theorem continuous_sec (τ : Test T X) : Continuous fun f : Point ξ X Y V => f.sec τ :=
  continuous_component (e := fun τ (f : Point ξ X Y V) => f.sec τ) rfl τ

/-- Sections with the same values are equal. -/
theorem sec_ext {τ : Test T X} {s s' : Sec ξ Y τ V} (h : ∀ p, s.eval p = s'.eval p) : s = s' :=
  ThomSection.level_ext _ _ h

/-- The sphere of `V₁ - V` as the sphere of `(V₁, V') - (V, V')`. -/
def incl (V V₁ : (IndexingSet.univ : IndexingSet U))
    (V' : Fin n → (IndexingSet.univ : IndexingSet U)) :
    OnePoint ↥(V₁.1 ⊓ V.1ᗮ) ≃ₜ
      OnePoint ↥((piLevel (levels V₁ V')).1 ⊓ (piLevel (levels V V')).1ᗮ) :=
  (inclusion V V₁ V').onePointCongr

/-- The structure map of a prespectrum over `Uⁿ⁺¹` in the first variable. -/
def firstMap
    (Z : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet (PiLp 2 fun _ : Fin (n + 1) => U)))
    (h : V.1 ≤ V₁.1) (V' : Fin n → (IndexingSet.univ : IndexingSet U))
    (z : Z.space (piLevel (levels V V'))) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) :
    Z.space (piLevel (levels V₁ V')) :=
  Z.structureMap _ _ (piLevel_mono (cons_mono h fun _ => le_rfl)) (z, incl V V₁ V' a)

/-- Structure maps in the first variable commute with those in the others. -/
theorem firstMap_comm (h : V.1 ≤ V₁.1) (t : T) {V' V'' : Fin n → (IndexingSet.univ : IndexingSet U)}
    (h' : (imageLevel (ξ t) (levels V V')).1 ≤ (imageLevel (ξ t) (levels V V'')).1)
    (h₁ : (imageLevel (ξ t) (levels V₁ V')).1 ≤ (imageLevel (ξ t) (levels V₁ V'')).1)
    (y : Y.obj.space (imageLevel (ξ t) (levels V V'))) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ))
    (b : ↥((imageLevel (ξ t) (levels V V'')).1 ⊓ (imageLevel (ξ t) (levels V V')).1ᗮ))
    (b₁ : ↥((imageLevel (ξ t) (levels V₁ V'')).1 ⊓ (imageLevel (ξ t) (levels V₁ V')).1ᗮ))
    (hb : (b : U) = b₁) :
    firstMap (Y.obj.pullback (ξ t).toLinearIsometry) h V''
        (Y.obj.structureMap _ _ h' (y, OnePoint.some b)) a =
      Y.obj.structureMap _ _ h₁
        (firstMap (Y.obj.pullback (ξ t).toLinearIsometry) h V' y a, OnePoint.some b₁) := by
  induction a using OnePoint.rec with
  | infty =>
    refine ((Y.obj.pullback (ξ t).toLinearIsometry).structureMap_infty _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun y => Y.obj.structureMap _ _ h₁ (y, OnePoint.some b₁))
      ((Y.obj.pullback (ξ t).toLinearIsometry).structureMap_infty _ _ _ _)).symm
    exact (Y.obj.structureMap_base _ _ _ _).symm
  | coe a =>
    refine (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (Y.obj.structureMap_trans _ _ _ _ _ _ _ _).symm
    refine congrArg (fun c => Y.obj.structureMap _ _ _ (y, OnePoint.some c)) (Subtype.ext ?_)
    change (b : U) + _ = _ + (b₁ : U)
    rw [hb, add_comm]
    rfl

/-- Points of `Y` with the same images under the structure maps in the first variable are equal. -/
theorem firstMap_ext (h : V.1 ≤ V₁.1) (t : T) {V' : Fin n → (IndexingSet.univ : IndexingSet U)}
    {y y' : Y.obj.space (imageLevel (ξ t) (levels V V'))}
    (e : ∀ a, firstMap (Y.obj.pullback (ξ t).toLinearIsometry) h V' y a =
      firstMap (Y.obj.pullback (ξ t).toLinearIsometry) h V' y' a) : y = y' := by
  refine (((Spectrum.pullback (ξ t).toLinearIsometry).obj Y).property _ _
    (piLevel_mono (cons_mono h fun _ => le_rfl))).injective
    (Subtype.ext (ContinuousMap.ext fun c => ?_))
  obtain ⟨a, rfl⟩ := (incl V V₁ V').surjective c
  exact e a

/-- The values of the structure map of the sections. -/
theorem eval_firstMap (h : V.1 ≤ V₁.1) {τ : Test T X} (s : Sec ξ Y τ V)
    (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) (p : τ.P) :
    Sec.eval (firstMap (ThomSection.sectionsObj (ξ.comp τ.t) Y) h τ.V s a : Sec ξ Y τ V₁) p =
      firstMap (Y.obj.pullback (ξ (τ.t p)).toLinearIsometry) h τ.V (s.eval p) a :=
  (ThomSection.eval (ξ.comp τ.t) Y p).map_structureMap _ _ _ _

/-- The structure map of the function spectrum. -/
def Point.suspend (h : V.1 ≤ V₁.1) (f : Point ξ X Y V) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) :
    Point ξ X Y V₁ where
  val t V' x := firstMap (Y.obj.pullback (ξ t).toLinearIsometry) h V' (f.val t V' x) a
  map_base t V' x i hx := by
    rw [f.map_base t V' x i hx]
    exact (Y.obj.pullback (ξ t).toLinearIsometry).structureMap_base _ _ _ _
  map_structureMap t V' V'' hV h₁ x c b hb := by
    have h' := imageLevel_mono (ξ t) (cons_mono (le_refl V.1) hV)
    have hm : (b : U) ∈ (imageLevel (ξ t) (levels V V'')).1 ⊓
        (imageLevel (ξ t) (levels V V')).1ᗮ := by
      rw [hb]
      exact apply_mem_imageLevel _ (Fin.cases ⟨V.1.zero_mem, V.1ᗮ.zero_mem⟩ fun i => (c i).2)
    rw [f.map_structureMap t V' V'' hV h' x c ⟨b, hm⟩ hb]
    exact firstMap_comm h t h' h₁ _ a ⟨b, hm⟩ b rfl
  exists_section τ := ⟨firstMap (ThomSection.sectionsObj (ξ.comp τ.t) Y) h τ.V (f.sec τ) a, fun p =>
    (eval_firstMap h (f.sec τ) a p).trans (congrArg (fun y =>
      firstMap (Y.obj.pullback (ξ (τ.t p)).toLinearIsometry) h τ.V y a) (f.eval_sec τ p))⟩

/-- The section of the structure map. -/
theorem Point.sec_suspend (h : V.1 ≤ V₁.1) (f : Point ξ X Y V) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ))
    (τ : Test T X) : (f.suspend h a).sec τ =
      firstMap (ThomSection.sectionsObj (ξ.comp τ.t) Y) h τ.V (f.sec τ) a :=
  sec_ext fun p => ((f.suspend h a).eval_sec τ p).trans ((eval_firstMap h (f.sec τ) a p).trans
    (congrArg (fun y => firstMap (Y.obj.pullback (ξ (τ.t p)).toLinearIsometry) h τ.V y a)
      (f.eval_sec τ p))).symm

variable (ξ X Y) in
/-- The base point of the function spectrum, the constant map. -/
def Point.base (V : (IndexingSet.univ : IndexingSet U)) : Point ξ X Y V where
  val _ _ _ := Y.obj.base _
  map_base _ _ _ _ _ := rfl
  map_structureMap _ _ _ _ _ _ _ _ _ := (Y.obj.structureMap_base _ _ _ _).symm
  exists_section τ := ⟨(ThomSection.sectionsObj (ξ.comp τ.t) Y).base _,
    fun p => (ThomSection.eval (ξ.comp τ.t) Y p).map_base _⟩

/-- The section of the base point. -/
theorem Point.sec_base (τ : Test T X) : (Point.base ξ X Y V).sec τ =
    (ThomSection.sectionsObj (ξ.comp τ.t) Y).base (piLevel (levels V τ.V)) :=
  sec_ext fun p => ((Point.base ξ X Y V).eval_sec τ p).trans
    ((ThomSection.eval (ξ.comp τ.t) Y p).map_base _).symm

/-- The structure map of the function spectrum is continuous. -/
theorem continuous_suspend (h : V.1 ≤ V₁.1) :
    Continuous fun p : Point ξ X Y V × OnePoint ↥(V₁.1 ⊓ V.1ᗮ) => p.1.suspend h p.2 :=
  continuous_point fun τ => by
    simp only [Point.sec_suspend]
    exact ((ThomSection.sectionsObj (ξ.comp τ.t) Y).structureMap _ _ _).continuous.comp
      (((continuous_sec τ).comp continuous_fst).prodMk
        ((incl V V₁ τ.V).continuous.comp continuous_snd))

variable (ξ X Y) in
/-- The prespectrum of the maps `T ⋉ (− ∧ X₁ ∧ ⋯ ∧ Xₙ) → Y`. -/
def functionObj : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U) where
  space := Point ξ X Y
  base := Point.base ξ X Y
  structureMap _ _ h := ⟨_, continuous_suspend h⟩
  structureMap_base _ _ h a := Point.ext (funext fun t => funext fun V' => funext fun x =>
    (Y.obj.pullback (ξ t).toLinearIsometry).structureMap_base _ _ _ _)
  structureMap_infty _ _ h f := Point.ext (funext fun t => funext fun V' => funext fun x =>
    (Y.obj.pullback (ξ t).toLinearIsometry).structureMap_infty _ _ _ _)
  structureMap_self V f := Point.ext (funext fun t => funext fun V' => funext fun x => by
    refine Eq.trans ?_ ((Y.obj.pullback (ξ t).toLinearIsometry).structureMap_self _ (f.val t V' x))
    refine congrArg (fun c => (Y.obj.pullback (ξ t).toLinearIsometry).structureMap _ _ _
      (f.val t V' x, OnePoint.some c)) (Subtype.ext (PiLp.ext (Fin.cases rfl fun _ => rfl))))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ f a b := Point.ext (funext fun t => funext fun V' =>
    funext fun x => by
      refine ((Y.obj.pullback (ξ t).toLinearIsometry).structureMap_trans _ _ _ _ _ _ _ _).trans ?_
      refine congrArg (fun c => (Y.obj.pullback (ξ t).toLinearIsometry).structureMap _ _ _
        (f.val t V' x, OnePoint.some c)) (Subtype.ext (PiLp.ext (Fin.cases rfl fun i => ?_)))
      exact add_zero (0 : U))

/-- The sections over a test space in the first variable: the adjoint structure map. -/
def adjointSec (h : V.1 ≤ V₁.1) (τ : Test T X) :
    Sec ξ Y τ V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V₁.1 ⊓ V.1ᗮ))
      ((ThomSection.sectionsObj (ξ.comp τ.t) Y).base (piLevel (levels V₁ τ.V))) :=
  (ThomSection.isSpectrum_sectionsObj (ξ.comp τ.t) Y _ _
      (piLevel_mono (cons_mono h fun _ => le_rfl))).homeomorph.trans
    (Homeomorph.subtype ((incl V V₁ τ.V).symm.arrowCongr (Homeomorph.refl _)) fun _ => Iff.rfl)

/-- The adjoint structure map of the sections is the structure map in the first variable. -/
theorem adjointSec_apply (h : V.1 ≤ V₁.1) (τ : Test T X) (s : Sec ξ Y τ V)
    (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) : (adjointSec h τ s).1 a =
      firstMap (ThomSection.sectionsObj (ξ.comp τ.t) Y) h τ.V s a :=
  rfl

/-- The test space with one point. -/
def Test.single (t : T) (V' : Fin n → (IndexingSet.univ : IndexingSet U))
    (x : ∀ i, (X i).space (V' i)) : Test T X where
  P := PUnit
  t := .const _ t
  V := V'
  x := .const _ x

section Surjective

variable (h : V.1 ≤ V₁.1) (g : ContinuousMap.BasedMap (∞ : OnePoint ↥(V₁.1 ⊓ V.1ᗮ))
  (Point.base ξ X Y V₁))

/-- The sections of a based map to the level `V₁`, at the level `V`. -/
def loopSec (τ : Test T X) : Sec ξ Y τ V :=
  (adjointSec h τ).symm ⟨(⟨_, continuous_sec τ⟩ : C(Point ξ X Y V₁, Sec ξ Y τ V₁)).comp g.1,
    (congrArg (fun f : Point ξ X Y V₁ => f.sec τ) g.2).trans (Point.sec_base τ)⟩

/-- The structure map takes the sections of a based map to its values. -/
theorem firstMap_loopSec (τ : Test T X) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) :
    firstMap (ThomSection.sectionsObj (ξ.comp τ.t) Y) h τ.V (loopSec h g τ) a = (g.1 a).sec τ := by
  rw [← adjointSec_apply, loopSec, Homeomorph.apply_symm_apply]
  rfl

/-- The structure map takes the values of the sections of a based map to those of the map. -/
theorem firstMap_eval_loopSec (τ : Test T X) (p : τ.P) (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) :
    firstMap (Y.obj.pullback (ξ (τ.t p)).toLinearIsometry) h τ.V ((loopSec h g τ).eval p) a =
      (g.1 a).val (τ.t p) τ.V (τ.x p) := by
  rw [← eval_firstMap h, firstMap_loopSec]
  exact (g.1 a).eval_sec τ p

/-- The point of the level `V` of a based map to the level `V₁`. -/
def ofLoop : Point ξ X Y V where
  val t V' x := (loopSec h g (Test.single t V' x)).eval PUnit.unit
  map_base t V' x i hx := firstMap_ext h t fun a => by
    refine (firstMap_eval_loopSec h g (Test.single t V' x) PUnit.unit a).trans ?_
    refine ((g.1 a).map_base t V' x i hx).trans ?_
    exact ((Y.obj.pullback (ξ t).toLinearIsometry).structureMap_base _ _ _ _).symm
  map_structureMap t V' V'' hV h' x c b hb := firstMap_ext h t fun a => by
    have h₁ := imageLevel_mono (ξ t) (cons_mono (le_refl V₁.1) hV)
    have hm : (b : U) ∈ (imageLevel (ξ t) (levels V₁ V'')).1 ⊓
        (imageLevel (ξ t) (levels V₁ V')).1ᗮ := by
      rw [hb]
      exact apply_mem_imageLevel _ (Fin.cases ⟨V₁.1.zero_mem, V₁.1ᗮ.zero_mem⟩ fun i => (c i).2)
    refine (firstMap_eval_loopSec h g (Test.single t V'' _) PUnit.unit a).trans ?_
    refine ((g.1 a).map_structureMap t V' V'' hV h₁ x c ⟨b, hm⟩ hb).trans ?_
    refine Eq.trans ?_ (firstMap_comm h t h' h₁ _ a b ⟨b, hm⟩ rfl).symm
    exact congrArg (fun y => Y.obj.structureMap _ _ h₁ (y, OnePoint.some ⟨(b : U), hm⟩))
      (firstMap_eval_loopSec h g (Test.single t V' x) PUnit.unit a).symm
  exists_section τ := ⟨loopSec h g τ, fun p => firstMap_ext h (τ.t p) fun a =>
    (firstMap_eval_loopSec h g τ p a).trans
      (firstMap_eval_loopSec h g (Test.single (τ.t p) τ.V (τ.x p)) PUnit.unit a).symm⟩

/-- The based map of the point of a based map. -/
theorem suspend_ofLoop (a : OnePoint ↥(V₁.1 ⊓ V.1ᗮ)) : (ofLoop h g).suspend h a = g.1 a :=
  Point.ext (funext fun t => funext fun V' => funext fun x =>
    firstMap_eval_loopSec h g (Test.single t V' x) PUnit.unit a)

end Surjective

variable (ξ X Y) in
/-- The maps `T ⋉ (− ∧ X₁ ∧ ⋯ ∧ Xₙ) → Y` form a spectrum. -/
theorem isSpectrum_functionObj : Prespectrum.IsSpectrum (functionObj ξ X Y) := by
  intro V V₁ h
  have : FiniteDimensional ℝ V₁.1 := V₁.2
  have : FiniteDimensional ℝ ↥(V₁.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  refine isHomeomorph_of_initial ∞ rfl rfl (Point.base ξ X Y V₁) (fun τ => Point.sec_base τ) _
    (adjointSec h) (fun τ f a => f.sec_suspend h a τ) ⟨fun f f' e => ?_, fun g => ?_⟩
  · refine Point.ext (funext fun t => funext fun V' => funext fun x => firstMap_ext h t fun a => ?_)
    exact congrArg (fun g : ContinuousMap.BasedMap _ (Point.base ξ X Y V₁) => (g.1 a).val t V' x) e
  · exact ⟨ofLoop h g, Subtype.ext (ContinuousMap.ext (suspend_ofLoop h g))⟩

variable (ξ X Y) in
/-- The spectrum of the maps `T ⋉ (− ∧ X₁ ∧ ⋯ ∧ Xₙ) → Y`. -/
def functionSpectrum : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) :=
  ⟨functionObj ξ X Y, isSpectrum_functionObj ξ X Y⟩

end ComplementaryLemmas.FunctionSpectrum
