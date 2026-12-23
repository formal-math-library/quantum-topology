/-
The balance of a field of space against its opposite and its change under homotopies of fields.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer

/-!
# The balance of a field

A field of space which along the boundary of a spanning chain is constant in the frames of the
new solid tori has a balance: the degree on the chain of the field less that of the opposite
field, closed by the turns along the boundary.  A homotopy of sections of the result of surgery
changes the balance by twice the change of the degree on the meridian disc, up to twice the
meridian terms.

## Main definitions

* `Canon.Link.IsSurgeryGluing.rimArc`, `Canon.Link.IsSurgeryGluing.IsRimConstant`,
  `Canon.Link.IsSurgeryGluing.HasBalance`

## Main results

* `Canon.Link.IsSurgeryGluing.exists_balance_sub`
* `Canon.Link.IsSurgeryGluing.hasBalance_neg`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Metric Function Filter

namespace Canon

open FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace FieldDegree

/-- The plane retracted radially onto the closed unit disc. -/
def discRetract : C(ℂ, ℂ) :=
  ⟨fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z,
    ((continuous_const.max continuous_norm).inv₀ fun _ =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id⟩

theorem norm_discRetract_le (z : ℂ) : ‖discRetract z‖ ≤ 1 := by
  show ‖((max 1 ‖z‖)⁻¹ : ℝ) • z‖ ≤ 1
  have h : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h.le), inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem discRetract_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) : discRetract z = z := by
  show ((max 1 ‖z‖)⁻¹ : ℝ) • z = z
  rw [max_eq_left hz, inv_one, one_smul]

/-- The degrees of the opposite field are the negated ones. -/
theorem degreeClass_fieldPush_neg {E : Set E3} {f : E3 → E3} (hf : ContinuousOn f E)
    {S : singularChains E3 2} (hS : S ∈ chainsWithin E 2) :
    degreeClass (fieldPush (fun x => -f x) 2 S) = negClass (degreeClass (fieldPush f 2 S)) := by
  obtain ⟨S', rfl⟩ := exists_pushChain_eq hS
  rw [negClass_degreeClass, fieldPush_eq_pushChain (g := fun x => -f x) hf.neg,
    fieldPush_eq_pushChain hf,
    ← pushChain_comp]
  rfl

end FieldDegree

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
  (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r)
include g

/-- The class of paths along the boundary of a spanning chain, in the turned frame on the
longitude and the frames on the meridians. -/
def rimArc (ρ ρ' : E3) : DegreeClass :=
  arcClass (twisted (g.longFrame i hr)) ρ ρ' circleCycle +
    ∑ j, c j • arcClass (g.merFrame j hr) ρ ρ' circleCycle

/-- The field is constant on the boundary in the frames. -/
def IsRimConstant (f : E3 → E3) (ρ : E3) : Prop :=
  (∀ i a, f (g.longPoint i r a) = twisted (g.longFrame i hr) (a, ρ)) ∧
    ∀ j a, f (g.merPoint j r a) = g.merFrame j hr (a, ρ)

/-- The degree on the chain of the field less that of its opposite, closed along the boundary by
the turns of the constant value over, is `n`. -/
def HasBalance (f : E3 → E3) (S : singularChains E3 2) (ρ : E3) (n : ℤ) : Prop :=
  HasDegree (degreeClass (fieldPush f 2 S) - degreeClass (fieldPush (fun x => -f x) 2 S) +
    g.rimArc i c hr ρ (-ρ)) n

theorem rimArc_trans {a b d : E3} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    g.rimArc i c hr a b + g.rimArc i c hr b d = g.rimArc i c hr a d := by
  simp only [rimArc, ← arcClass_trans (isFrame_twisted (g.isFrame_longFrame i hr)) ha hb hd
    singularBoundary_circleCycle, ← arcClass_trans (g.isFrame_merFrame _ hr) ha hb hd
    singularBoundary_circleCycle, smul_add, Finset.sum_add_distrib]
  abel

theorem rimArc_self {a : E3} (ha : a ≠ 0) : g.rimArc i c hr a a = 0 := by
  have h := g.rimArc_trans i c hr ha ha ha
  rwa [add_eq_left] at h

theorem negClass_rimArc {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0) :
    negClass (g.rimArc i c hr a b) = g.rimArc i c hr (-a) (-b) := by
  simp only [rimArc, map_add, map_sum, map_zsmul,
    negClass_arcClass (isFrame_twisted (g.isFrame_longFrame i hr)) ha hb
      singularBoundary_circleCycle,
    negClass_arcClass (g.isFrame_merFrame _ hr) ha hb singularBoundary_circleCycle]

/-- The opposite field has the opposite balance. -/
theorem hasBalance_neg {f : E3 → E3} {S : singularChains E3 2} {ρ : E3} (hρ : ρ ≠ 0) {n : ℤ}
    (h : g.HasBalance i c hr f S ρ n) : g.HasBalance i c hr (fun x => -f x) S (-ρ) (-n) := by
  unfold HasBalance at h ⊢
  convert h.neg using 1
  have e := g.rimArc_trans i c hr hρ (neg_ne_zero.2 hρ) hρ
  rw [g.rimArc_self i c hr hρ] at e
  simp only [neg_neg]
  rw [eq_neg_of_add_eq_zero_right e]
  abel

/-- The coordinates of a section are continuous where it is. -/
theorem continuousAt_coordField {Z : Type*} [TopologicalSpace Z] {q : Z → ℝ × ℂ} {V : Z → E3}
    {z : Z} (hq : ContinuousAt q z)
    (hV : ContinuousAt (fun a => (⟨σ i (q a), V a⟩ : TangentBundle (𝓡 3) M)) z) :
    ContinuousAt (fun a => UnknotTube.splitEquiv.symm
      ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (q a)).inverse (V a))) z := by
  let e := UnknotTube.splitEquiv
  let f : E3 → M := σ i ∘ e
  have hf : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M) (e.toDiffeomorph.isLocalDiffeomorph x)
      (g.solid_localDiffeomorph i (e x))
  have h := continuousAt_inverse_differential (f := f) (y := fun a => e.symm (q a))
    (W := fun a => (⟨σ i (q a), V a⟩ : TangentBundle (𝓡 3) M))
    (e.symm.continuous.continuousAt.comp hq) hV
    (fun a => congrArg (σ i) (e.apply_symm_apply (q a)).symm) (hf _)
  refine h.congr (Eventually.of_forall fun a => ?_)
  refine pullVector_eq_of_differential (s := fun _ => V a) (hf _) ?_
  have hd : differential (𝓡 3) (𝓡 3) f (e.symm (q a)) =
      (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (q a)).comp (e : E3 →L[ℝ] ℝ × ℂ) := by
    have hcomp := differential_comp (I := 𝓡 3) (J := 𝓘(ℝ, ℝ × ℂ)) (K := 𝓡 3)
      (g := σ i) (f := e) (x := e.symm (q a))
      ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp))
      (e : E3 →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
    rw [e.apply_symm_apply, show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) e (e.symm (q a)) =
      (e : E3 →L[ℝ] ℝ × ℂ) from (e : E3 →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt.mfderiv] at hcomp
    exact hcomp
  rw [hd]
  show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (q a) (e (e.symm _)) = V a
  rw [e.apply_symm_apply, g.differential_solid_inverse]

omit [IsManifold (𝓡 3) ∞ M] g i in
/-- The coordinates of the opposite section are opposite. -/
theorem coordField_neg {i : Fin L.numComponents} (X : ∀ x : M, TangentSpace (𝓡 3) x) (p : ℝ × ℂ) :
    coordField (σ i) (fun x => -X x) p = -coordField (σ i) X p := by
  simp only [coordField]
  exact (congrArg UnknotTube.splitEquiv.symm (map_neg
    (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p).inverse (X (σ i p)))).trans (map_neg _ _)

omit i c in
/-- **A homotopy of sections changes the balance by twice the change on the meridian disc, up to
twice the meridian terms.** -/
theorem exists_balance_sub {A : Set M} {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    (h : AreHomotopicOn A X Y) (hdisc : ∀ i (z : ℂ), ‖z‖ ≤ r → σ i (0, z) ∈ A)
    (hmer : ∀ j t, σ j (t, (r : ℂ)) ∈ A) {ρ ρ' : E3} (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0)
    (hX : g.IsRimConstant hr (pullVector (ψ ∘ toSphereThree) X) ρ)
    (hY : g.IsRimConstant hr (pullVector (ψ ∘ toSphereThree) Y) ρ') :
    ∃ d : Fin L.numComponents → ℤ, ∀ (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ)
      (S : singularChains E3 2), S ∈ chainsWithin (g.spaceDomain A) 2 →
      singularBoundary E3 1 S = tubeBoundary g.tubes i c r → ∀ (k k' δ δ' : ℤ) (W W' : C(ℂ, E3)),
        (∀ z : ℂ, ‖z‖ ≤ 1 → W z = coordField (σ i) X (0, (r : ℂ) * z)) →
        (∀ z : ℂ, ‖z‖ ≤ 1 → W' z = coordField (σ i) Y (0, (r : ℂ) * z)) →
        HasDiscDegree (g.longFrame i hr) W ρ δ → HasDiscDegree (g.longFrame i hr) W' ρ' δ' →
        g.HasBalance i c hr (pullVector (ψ ∘ toSphereThree) X) S ρ k →
        g.HasBalance i c hr (pullVector (ψ ∘ toSphereThree) Y) S ρ' k' →
        k' - k = 2 * (δ' - δ + ∑ j, c j * d j) := by
  classical
  obtain ⟨H, G, hc, hne, h0, h1, hG⟩ := g.exists_familyMap h
  have hG0 : ∀ p, G p ≠ 0 := fun p hp => hne (projIcc 0 1 zero_le_one p.2) ⟨_, p.1.2.2⟩ <| by
    have := differential_pullVector (s := fun _ => H (projIcc 0 1 zero_le_one p.2) ⟨_, p.1.2.2⟩)
      (g.isLocalDiffeomorphAt_exterior p.1.2.1)
    exact this.symm.trans ((congrArg (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) p.1)
      ((hG p.1 p.2).symm.trans hp)).trans (map_zero _))
  have hGX : ∀ x : (g.spaceDomain A), G (x, 0) = pullVector (ψ ∘ toSphereThree) X x := fun x => by
    rw [hG, projIcc_left]
    exact congrArg _ (h0 _)
  have hGY : ∀ x : (g.spaceDomain A), G (x, 1) = pullVector (ψ ∘ toSphereThree) Y x := fun x => by
    rw [hG, projIcc_right]
    exact congrArg _ (h1 _)
  have hmerU : ∀ j a, g.merPoint j r a ∈ (g.spaceDomain A) := fun j a => ⟨g.merPoint_notMem j hr a, by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
    rw [← g.merPoint_eq j hr, show θ = 2 * π * (θ / (2 * π)) by field_simp]
    show onSolidTorus (σ j) (tubeCover (θ / (2 * π), (r : ℂ))) ∈ A
    rw [onSolidTorus_tubeCover (g.solid_periodic j)]
    exact hmer j _⟩
  let jm : Fin L.numComponents → C(Circle, (g.spaceDomain A)) := fun j =>
    ⟨fun a => ⟨g.merPoint j r a, hmerU j a⟩, (g.merPoint j r).continuous.subtype_mk _⟩
  -- the meridians
  have hm : ∀ j, ∃ n, HasDegree (cylinderClass (G.comp ((jm j).prodMap (ContinuousMap.id ℝ)))
      circleCycle - arcClass (g.merFrame j hr) ρ ρ' circleCycle) n := fun j =>
    exists_hasDegree_sub_arcClass (g.isFrame_merFrame j hr) (fun p => hG0 _) hρ hρ'
      (fun a => (hGX (jm j a)).trans (hX.2 j a)) (fun a => (hGY (jm j a)).trans (hY.2 j a))
      singularBoundary_circleCycle
  choose d hd using hm
  refine ⟨d, fun i c S hS hSb k k' δ δ' W W' hW hW' hδ hδ' hk hk' => ?_⟩
  obtain ⟨S', rfl⟩ := exists_pushChain_eq hS
  -- the longitude and its disc
  let sec : unitInterval → ∀ x : M, TangentSpace (𝓡 3) x := fun s x =>
    if hx : x ∈ A then H s ⟨x, hx⟩ else (0 : E3)
  have hsec : ∀ s x (hx : x ∈ A), (sec s x : E3) = H s ⟨x, hx⟩ := fun s x hx => dif_pos hx
  have hrz : ∀ z : ℂ, ‖(r : ℂ) * discRetract z‖ ≤ r := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (norm_discRetract_le z)
  let K : ℝ × ℂ → E3 := fun p =>
    coordField (σ i) (sec (projIcc 0 1 zero_le_one p.1)) (0, (r : ℂ) * discRetract p.2)
  have hK : Continuous K := continuous_iff_continuousAt.2 fun p => by
    refine g.continuousAt_coordField i (q := fun p : ℝ × ℂ => (0, (r : ℂ) * discRetract p.2))
      (by fun_prop) (V := fun p => sec (projIcc 0 1 zero_le_one p.1) _) (Continuous.continuousAt ?_)
    refine (hc.comp (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk (Continuous.subtype_mk
      (f := fun p : ℝ × ℂ => σ i (0, (r : ℂ) * discRetract p.2)) ?_ fun p =>
        hdisc i _ (hrz p.2)))).congr fun p => ?_
    · exact (g.isTubeSystem_solid.isLocalDiffeomorph i).contMDiff.continuous.comp (by fun_prop)
    · exact congrArg (Bundle.TotalSpace.mk _) (hsec _ _ (hdisc i _ (hrz p.2))).symm
  have hKsec : ∀ s (z : ℂ), ‖z‖ ≤ 1 → K (s, z) =
      coordField (σ i) (sec (projIcc 0 1 zero_le_one s)) (0, (r : ℂ) * z) := fun s z hz => by
    simp only [K, discRetract_of_le hz]
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → σ i (0, (r : ℂ) * z) ∈ A := fun z hz =>
    hdisc i _ (by simpa [abs_of_pos hr] using mul_le_of_le_one_right hr.le hz)
  have hK0 : ∀ p, K p ≠ 0 := fun p hp => by
    have h2 : sec (projIcc 0 1 zero_le_one p.1) (σ i (0, (r : ℂ) * discRetract p.2)) = (0 : E3) := by
      have h3 := congrArg (fun v => differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
        (0, (r : ℂ) * discRetract p.2) (UnknotTube.splitEquiv v)) hp
      simp only [K, coordField, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h3
      exact (g.differential_solid_inverse i _ _).symm.trans h3
    exact hne _ _ ((hsec _ _ (hdisc i _ (hrz p.2))).symm.trans h2)
  have hlongU : ∀ a, g.longPoint i r a ∈ (g.spaceDomain A) := fun a => ⟨g.longPoint_notMem i hr a, by
    rw [← g.longPoint_eq i hr a]
    exact hin _ (Circle.norm_coe a).le⟩
  let jl : C(Circle, (g.spaceDomain A)) := ⟨fun a => ⟨g.longPoint i r a, hlongU a⟩,
    (g.longPoint i r).continuous.subtype_mk _⟩
  have hrimK : ∀ a : Circle, ∀ t, G (jl a, t) = rimFamily (g.longFrame i hr) ⟨K, hK⟩ (a, t) :=
    fun a t => by
    have e := g.pullVector_longPoint i hr (sec (projIcc 0 1 zero_le_one t)) a
    show G (jl a, t) = g.longFrame i hr (a, K (t, (a : ℂ)))
    rw [hKsec t _ (Circle.norm_coe a).le, ← e, hG]
    refine congrArg (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (g.longPoint i r a)).inverse ?_
    show _ = sec _ (ψ (toSphereThree (g.longPoint i r a)))
    exact (hsec _ _ (hlongU a).2).symm
  have hz := singularBoundary_circleCycle
  have hlong : cylinderClass (G.comp (jl.prodMap (ContinuousMap.id ℝ))) circleCycle =
      discClass (g.longFrame i hr) W' - discClass (g.longFrame i hr) W := by
    rw [discClass_sub (g.isFrame_longFrame i hr) (H := ⟨K, hK⟩) hK0 (fun z hz' => ?_)
      (fun z hz' => ?_)]
    · exact cylinderClass_congr_univ fun a t _ => hrimK a t
    · show K (0, z) = W z
      rw [hKsec 0 z hz', hW z hz', projIcc_left]
      exact congrArg (fun V : E3 => UnknotTube.splitEquiv.symm
        ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) _).inverse V))
        ((hsec _ _ (hin z hz')).trans (h0 _))
    · show K (1, z) = W' z
      rw [hKsec 1 z hz', hW' z hz', projIcc_right]
      exact congrArg (fun V : E3 => UnknotTube.splitEquiv.symm
        ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) _).inverse V))
        ((hsec _ _ (hin z hz')).trans (h1 _))
  -- the change on the chain
  have hbd : singularBoundary (g.spaceDomain A) 1 S' =
      pushChain jl 1 circleCycle + ∑ j, c j • pushChain (jm j) 1 circleCycle := by
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary, hSb, g.tubeBoundary_eq_pushChain, map_add, map_sum,
      ← pushChain_comp]
    simp only [map_zsmul, ← pushChain_comp]
    rfl
  have hpush : ∀ (s : ℝ) (f : E3 → E3), (∀ x : (g.spaceDomain A), G (x, s) = f x) →
      fieldPush f 2 (pushChain (subtypeInclusion (g.spaceDomain A)) 2 S') = pushChain (timeSlice G s) 2 S' := by
    intro s f hf
    have hcont : ContinuousOn f (g.spaceDomain A) := continuousOn_iff_continuous_domRestrict.2
      ((timeSlice G s).continuous.congr hf)
    rw [fieldPush_eq_pushChain hcont]
    exact congrArg (fun F => pushChain F 2 S') (ContinuousMap.ext fun x => (hf x).symm)
  have hΔ : degreeClass (fieldPush (pullVector (ψ ∘ toSphereThree) Y) 2
        (pushChain (subtypeInclusion (g.spaceDomain A)) 2 S')) -
      degreeClass (fieldPush (pullVector (ψ ∘ toSphereThree) X) 2
        (pushChain (subtypeInclusion (g.spaceDomain A)) 2 S')) = cylinderClass G (singularBoundary (g.spaceDomain A) 1 S') := by
    rw [hpush 1 _ hGY, hpush 0 _ hGX]
    exact degreeClass_sub_eq_cylinderClass hG0 S'
  rw [hbd, map_add, map_sum, cylinderClass_pushChain, hlong] at hΔ
  simp only [map_zsmul, cylinderClass_pushChain] at hΔ
  set Δ := degreeClass (fieldPush (pullVector (ψ ∘ toSphereThree) Y) 2
        (pushChain (subtypeInclusion (g.spaceDomain A)) 2 S')) -
      degreeClass (fieldPush (pullVector (ψ ∘ toSphereThree) X) 2
        (pushChain (subtypeInclusion (g.spaceDomain A)) 2 S'))
  have hn : HasDegree (Δ - g.rimArc i c hr ρ ρ') (δ' - δ + ∑ j, c j * d j) := by
    have hlong' : HasDegree (discClass (g.longFrame i hr) W' - discClass (g.longFrame i hr) W -
        arcClass (twisted (g.longFrame i hr)) ρ ρ' circleCycle) (δ' - δ) := by
      convert hδ'.sub hδ using 1
      rw [← arcClass_trans (isFrame_twisted (g.isFrame_longFrame i hr)) axis_ne_zero hρ hρ' hz]
      abel
    convert hlong'.add (HasDegree.sum Finset.univ fun j _ => (hd j).zsmul (c j)) using 1
    rw [hΔ, rimArc]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hcontX : ContinuousOn (pullVector (ψ ∘ toSphereThree) X) (g.spaceDomain A) :=
    continuousOn_iff_continuous_domRestrict.2 ((timeSlice G 0).continuous.congr hGX)
  have hcontY : ContinuousOn (pullVector (ψ ∘ toSphereThree) Y) (g.spaceDomain A) :=
    continuousOn_iff_continuous_domRestrict.2 ((timeSlice G 1).continuous.congr hGY)
  have hSU := pushChain_mem (subtypeInclusion (g.spaceDomain A)) (B := (g.spaceDomain A)) (fun x => x.2) S'
  unfold HasBalance at hk hk'
  rw [degreeClass_fieldPush_neg hcontX hSU] at hk
  rw [degreeClass_fieldPush_neg hcontY hSU] at hk'
  refine (hk'.sub hk).unique ?_
  convert hn.sub hn.negClass using 1
  · have earc : g.rimArc i c hr ρ' (-ρ') = g.rimArc i c hr ρ (-ρ) +
        g.rimArc i c hr (-ρ) (-ρ') - g.rimArc i c hr ρ ρ' := by
      rw [g.rimArc_trans i c hr hρ (neg_ne_zero.2 hρ) (neg_ne_zero.2 hρ'),
        ← g.rimArc_trans i c hr hρ hρ' (neg_ne_zero.2 hρ'), add_sub_cancel_left]
    simp only [Δ, map_sub, g.negClass_rimArc i c hr hρ hρ', earc]
    abel
  · ring

end Link.IsSurgeryGluing

end Canon
