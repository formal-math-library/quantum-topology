/-
Lemmas only: the groups of the levels of a rigid marked diagram do not depend on the system of
orientations, and transfer along a bijection of generators up to signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Multiplicative
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# The choice of the system of orientations

On a rigid marked diagram a class from a generator to itself that meets neither kind of points has
the zero domain, so it is that of a disc constant on the circle and two systems of orientations
agree over it.  Hence on the classes that meet neither kind of points two systems differ by signs
of the generators, and the groups of the levels are the same for both.  Likewise a bijection of
the generators of two diagrams that carries the signed counts up to signs of the generators gives
isomorphic groups of the levels.

## Main results

* `FarFloer.Signs.exists_signs_signedCount_eq`: two systems on a rigid diagram.
* `FarFloer.Signs.nonempty_lineGroup_addEquiv_of_entries`: counts that agree up to signs.
* `FarFloer.Signs.nonempty_lineGroup_addEquiv_system`: independence of the system.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section TwoOrientations

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- The class meets neither the basepoints nor the further points. -/
def IsFreeClass (D : PointedDiagram) (z : Finset D.Surface) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) : Prop :=
  (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n ↔ n = 0) ∧
    ∀ p ∈ z, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n ↔ n = 0

/-- A class is free exactly when its domain vanishes at both kinds of points. -/
theorem isFreeClass_iff (hR : IsRigid D z) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsFreeClass D z φ ↔ (∀ i, f (D.w i) = 0) ∧ ∀ p ∈ z, f p = 0 := by
  refine and_congr (forall_congr' fun i => ?_) (forall₂_congr fun p hp => ?_)
  · exact ⟨fun h => ((hf _ (D.w_notMem i) 0).1 ((h 0).2 rfl)).symm,
      fun h n => (hf _ (D.w_notMem i) n).trans (by rw [h])⟩
  · exact ⟨fun h => ((hf _ (hR.vanishes.mem_offCurves hp) 0).1 ((h 0).2 rfl)).symm,
      fun h n => (hf _ (hR.vanishes.mem_offCurves hp) n).trans (by rw [h])⟩

variable {A : AnalyticData D}

/-- The paths of the data are tamed. -/
theorem isTamedPath_of_isPath
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
    D.isCurveFamily_upper D.contMDiff_lower D.contMDiff_upper hVT hJ

variable (o o' : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
  (torus (range ∘ D.upper)))

/-- Two systems have a ratio over each class. -/
theorem exists_pointedSignRatio {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    ∃ ε : ℤˣ, HasSignRatio o o' φ ε := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  refine exists_hasSignRatio (hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper)
    (hasTransports_of_tamed hF fun _ hJ => isTamedPath_of_isPath hJ)
    (fun _ hJ => (isTamedPath_of_isPath hJ).1) (fun J₀ h₀ J₁ h₁ => ?_) o o' φ
  obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
  exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
    (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
    hK0 _ (by norm_num), hK1 _ (by norm_num)⟩

/-- A class has one ratio. -/
theorem pointedSignRatio_unique {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {ε ε' : ℤˣ} (h : HasSignRatio o o' φ ε)
    (h' : HasSignRatio o o' φ ε') : ε = ε' := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper) hF x.2 y.2 φ 0
  have hJ := A.toNearlySymmetricData.isPath_complexStructurePath
  obtain ⟨b, hb⟩ := (isTamedPath_of_isPath hJ).exists_framing hF hr
  exact (h _ r hJ hr).unique (h' _ r hJ hr) hJ hr hb

/-- The ratios multiply. -/
theorem pointedSignRatio_juxtapose {x y w : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (y : SymmetricProductSpace D.Surface D.d) w} {ε ε' : ℤˣ} (h : HasSignRatio o o' φ ε)
    (h' : HasSignRatio o o' φ' ε') :
    HasSignRatio (x := x) (y := w) o o' (juxtapose φ φ') (ε * ε') := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  exact hasSignRatio_juxtapose (hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper) hF
    A.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ _ => rfl)
    (exists_pointedSignRatio o o' _) h h'

/-- On a rigid diagram two systems agree over the free classes from a generator to itself. -/
theorem hasSignRatio_one_of_isFreeClass (hR : IsRigid D z) {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) x} (h : IsFreeClass D z φ) :
    HasSignRatio o o' φ 1 := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  rcases Nat.eq_zero_or_pos D.d with hd | hd
  · have : IsEmpty (Fin D.d) := by rw [hd]; infer_instance
    have : Subsingleton (SymmetricProductSpace D.Surface D.d) :=
      SymmetricProductSpace.mk_surjective.subsingleton
    have hself : FloerAnalysis.juxtapose φ φ = φ := by
      induction FloerAnalysis.juxtapose φ φ using Quot.ind with
      | mk a =>
        induction φ using Quot.ind with
        | mk b => exact congrArg (Quot.mk _) (Subsingleton.elim a b)
    obtain ⟨ε, hε⟩ := exists_pointedSignRatio o o' φ
    have hεε := pointedSignRatio_juxtapose o o' hε hε
    rw [hself] at hεε
    rwa [pointedSignRatio_unique o o' hε hεε, Int.units_mul_self] at hε
  have := NeZero.mk hd.ne'
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨hw, hz⟩ := (isFreeClass_iff hR hf).1 h
  have hzero : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 0 := fun p hp =>
    hR.eq_zero f (hf.isPeriodicDomain (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (by rintro _ ⟨i, rfl⟩; exact hw i)) hz p hp
  have := compactSpace_symmetricProduct D
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, hv, huv, hbd⟩ := DomainDetermines.exists_homotopicWith_boundary_const
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hu (n := 0) fun p hpa hpb => by
      have hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
        simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
          not_exists]
        exact ⟨hpa, hpb⟩
      simpa [hzero p hp] using hasWindingAt_of_isDomain hu hf (w := p) hpa hpb
  exact hasSignRatio_one_of_const F A.toNearlySymmetricData.isPath_complexStructurePath
    (fun _ _ _ => rfl) ⟨v, hv, (Quot.sound huv).symm, hbd⟩ (exists_pointedSignRatio o o' _)

/-- The juxtaposition of free classes is free. -/
theorem IsFreeClass.juxtapose (hR : IsRigid D z) {x y w : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (y : SymmetricProductSpace D.Surface D.d) w}
    (hφ : IsFreeClass D z φ) (hψ : IsFreeClass D z ψ) :
    IsFreeClass (x := x) (y := w) D z (FloerAnalysis.juxtapose φ ψ) := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨hfw, hfz⟩ := (isFreeClass_iff hR hf).1 hφ
  obtain ⟨hgw, hgz⟩ := (isFreeClass_iff hR hg).1 hψ
  exact (isFreeClass_iff hR (isDomain_juxtapose x.2 y.2 w.2 hf hg)).2
    ⟨fun i => by simp [hfw i, hgw i], fun p hp => by simp [hfz p hp, hgz p hp]⟩

/-- A free class has a free inverse. -/
theorem IsFreeClass.exists_inverse (hR : IsRigid D z) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (hφ : IsFreeClass D z φ) :
    ∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (y : SymmetricProductSpace D.Surface D.d) x, IsFreeClass D z ψ := by
  obtain ⟨ψ, -, -, hψ, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 y.2 φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨hfw, hfz⟩ := (isFreeClass_iff hR hf).1 hφ
  exact ⟨ψ, (isFreeClass_iff hR (hψ f hf)).2
    ⟨fun i => by simp [hfw i], fun p hp => by simp [hfz p hp]⟩⟩

/-- **Two systems** on a rigid diagram differ on the free classes by signs of the generators. -/
theorem exists_signs_hasSignRatio (hR : IsRigid D z) :
    ∃ s : D.Generator → ℤˣ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y),
      IsFreeClass D z φ → HasSignRatio o o' φ (s x * s y) := by
  classical
  let rel : D.Generator → D.Generator → Prop := fun x y =>
    x = y ∨ ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y, IsFreeClass D z φ
  let st : Setoid D.Generator := ⟨rel, fun _ => .inl rfl,
    fun h => h.imp Eq.symm fun ⟨_, hφ⟩ => hφ.exists_inverse hR, fun {u v w} h h' => by
      change u = v ∨ _ at h
      change v = w ∨ _ at h'
      rcases h with rfl | ⟨φ, hφ⟩
      · exact h'
      rcases h' with rfl | ⟨ψ, hψ⟩
      · exact .inr ⟨φ, hφ⟩
      · exact .inr ⟨_, hφ.juxtapose hR hψ⟩⟩
  let root : D.Generator → D.Generator := fun x => (Quotient.mk st x).out
  let s : D.Generator → ℤˣ := fun x =>
    if h : ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (root x : SymmetricProductSpace D.Surface D.d) x, IsFreeClass D z φ then
      (exists_pointedSignRatio o o' h.choose).choose else 1
  have hs : ∀ x (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (root x : SymmetricProductSpace D.Surface D.d) x), IsFreeClass D z φ →
      HasSignRatio o o' φ (s x) := fun x φ hφ => by
    have h : ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (root x : SymmetricProductSpace D.Surface D.d) x, IsFreeClass D z φ := ⟨φ, hφ⟩
    have h' := (exists_pointedSignRatio o o' h.choose).choose_spec
    obtain ⟨η, hη⟩ := hφ.exists_inverse hR
    obtain ⟨ε, hε⟩ := exists_pointedSignRatio o o' φ
    obtain ⟨e, he⟩ := exists_pointedSignRatio o o' η
    have h1 : ε * e = 1 := pointedSignRatio_unique o o' (pointedSignRatio_juxtapose o o' hε he)
      (hasSignRatio_one_of_isFreeClass o o' hR (hφ.juxtapose hR hη))
    have h2 : (exists_pointedSignRatio o o' h.choose).choose * e = 1 :=
      pointedSignRatio_unique o o' (pointedSignRatio_juxtapose o o' h' he)
        (hasSignRatio_one_of_isFreeClass o o' hR (h.choose_spec.juxtapose hR hη))
    rw [show s x = _ from dif_pos h, mul_right_cancel (h2.trans h1.symm)]
    exact hε
  refine ⟨s, fun x y φ hφ => ?_⟩
  have hxy : root x = root y :=
    congrArg Quotient.out (Quotient.sound (s := st) (Or.inr ⟨φ, hφ⟩))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (root x : SymmetricProductSpace D.Surface D.d) x, IsFreeClass D z ψ := by
    rcases (Quotient.mk_out (s := st) x : rel (root x) x) with h | h
    · obtain ⟨η, hη⟩ := hφ.exists_inverse hR
      rw [show root x = x from h]
      exact ⟨_, hφ.juxtapose hR hη⟩
    · exact h
  have hy : HasSignRatio (x := root x) (y := y) o o' (FloerAnalysis.juxtapose ψ φ) (s y) := by
    have := hψ.juxtapose hR hφ
    revert this
    generalize FloerAnalysis.juxtapose ψ φ = χ
    revert χ
    rw [hxy]
    exact fun χ => hs y χ
  obtain ⟨ε, hε⟩ := exists_pointedSignRatio o o' φ
  have hxe : s x * ε = s y :=
    pointedSignRatio_unique o o' (pointedSignRatio_juxtapose o o' (hs x ψ hψ) hε) hy
  rw [← hxe, ← mul_assoc, Int.units_mul_self, one_mul]
  exact hε

/-- **The signed counts of two systems** on a rigid diagram agree up to signs of the generators. -/
theorem exists_signs_signedCount_eq (hR : IsRigid D z) :
    ∃ s : D.Generator → ℤˣ, ∀ J x y, o'.signedCount J x y (IsBlockedClass D z x y) =
      (s x * s y : ℤˣ) * o.signedCount J x y (IsBlockedClass D z x y) := by
  obtain ⟨s, hs⟩ := exists_signs_hasSignRatio o o' hR
  refine ⟨s, fun J x y => ?_⟩
  simp only [CoherentOrientation.signedCount]
  rw [mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs with h
  · exact (finsum_congr fun O => finsum_congr fun _ =>
      diskSign_eq_mul_of_hasSignRatio (hs x y φ ⟨h.2.1, h.2.2⟩) J O).trans (mul_finsum_mem _ _).symm
  · rw [mul_zero]

end TwoOrientations

section Entries

variable {P Q : MarkedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper))}
  {o' : CoherentOrientation 𝒥' (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper))}
  {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d)}
  {L : P.1.Generator → ℤ} {L' : Q.1.Generator → ℤ}

/-- **Counts that agree up to signs.**  A bijection of the generators that adds one number to the
levels and carries the signed counts to themselves times signs of the generators gives isomorphic
groups of the levels. -/
theorem nonempty_lineGroup_addEquiv_of_entries (hL : P.1.IsLevel P.2 L)
    (hL' : Q.1.IsLevel Q.2 L') (e : P.1.Generator ≃ Q.1.Generator) (s : P.1.Generator → ℤˣ)
    {κ : ℤ} (hlev : ∀ x, L' (e x) = L x + κ)
    (hcount : ∀ x y, o'.signedCount J' (e x) (e y) (IsBlockedClass Q.1 Q.2 (e x) (e y)) =
      (s x * s y : ℤˣ) * o.signedCount J x y (IsBlockedClass P.1 P.2 x y)) (b : ℤ) :
    Nonempty (lineGroup P.1 P.2 o J L b ≃+ lineGroup Q.1 Q.2 o' J' L' (b + κ)) := by
  let g : (P.1.Generator →₀ ℤ) →ₗ[ℤ] (Q.1.Generator →₀ ℤ) :=
    linearCombination ℤ fun x => single (e x) (s x : ℤ)
  let g' : (Q.1.Generator →₀ ℤ) →ₗ[ℤ] (P.1.Generator →₀ ℤ) :=
    linearCombination ℤ fun x' => single (e.symm x') (s (e.symm x') : ℤ)
  have hg : ∀ x a, g (single x a) = single (e x) (a * s x) := fun x a => by
    simp [g, linearCombination_single, smul_single]
  have hg' : ∀ x a, g' (single x a) = single (e.symm x) (a * s (e.symm x)) := fun x a => by
    simp [g', linearCombination_single, smul_single]
  have hsq : ∀ x, (s x : ℤ) * s x = 1 := fun x => by rw [← Units.val_mul, Int.units_mul_self]; rfl
  have hgg' : ∀ v, g (g' v) = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x a => rw [hg', hg, e.apply_symm_apply, mul_assoc, hsq, mul_one]
  have hg'g : ∀ v, g' (g v) = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x a => rw [hg, hg', e.symm_apply_apply, mul_assoc, hsq, mul_one]
  have happ : ∀ v y, g v (e y) = v y * s y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, add_mul]
    | single x a =>
      rcases eq_or_ne x y with rfl | h
      · simp [hg]
      · simp [hg, h]
  have hcomm : g ∘ₗ blockedDifferential P.2 o J = blockedDifferential Q.2 o' J' ∘ₗ g := by
    refine lhom_ext fun x a => Finsupp.ext fun y' => ?_
    obtain ⟨y, rfl⟩ := e.surjective y'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, happ, hg,
      ← smul_single_one x a, ← smul_single_one (e x) (a * (s x : ℤ)), map_smul, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, blockedDifferential_single_apply,
      blockedDifferential_single_apply, hcount, smul_eq_mul, smul_eq_mul, Units.val_mul]
    linear_combination (-(a * o.signedCount J x y (IsBlockedClass P.1 P.2 x y) * s y)) * hsq x
  obtain ⟨h⟩ := nonempty_supportedHomology_addEquiv_of_bijective_homology
    (blockedDifferential_single_mem o J hL) (blockedDifferential_single_mem o' J' hL')
    (c := κ) (f := g) (fun x => by
      rw [hg]
      exact single_mem_supported ℤ _ (show L' (e x) = L x + κ from hlev x))
    hcomm (fun a _ ⟨u, hu⟩ => ⟨g' u, by
      have := LinearMap.congr_fun hcomm (g' u)
      simp only [LinearMap.comp_apply, hgg', hu] at this
      exact (hg'g _).symm.trans ((congrArg g' this).trans (hg'g a))⟩)
    (fun c hc => ⟨g' c, by
      have := LinearMap.congr_fun hcomm (g' c)
      simp only [LinearMap.comp_apply, hgg', hc] at this
      exact (hg'g _).symm.trans ((congrArg g' this).trans (map_zero g')),
      by rw [hgg', sub_self]; exact zero_mem _⟩) b
  exact nonempty_lineGroup_addEquiv_of_supported hL hL' ⟨h⟩

end Entries

/-- **The system does not matter** on a rigid diagram. -/
theorem nonempty_lineGroup_addEquiv_system {P : MarkedDiagram} (hR : IsRigid P.1 P.2)
    {A : AnalyticData P.1}
    (o o' : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
      (torus (range ∘ P.1.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d))
    {L : P.1.Generator → ℤ} (hL : P.1.IsLevel P.2 L) (b : ℤ) :
    Nonempty (lineGroup P.1 P.2 o J L b ≃+ lineGroup P.1 P.2 o' J L b) := by
  obtain ⟨s, hs⟩ := exists_signs_signedCount_eq o o' hR
  have h := nonempty_lineGroup_addEquiv_of_entries (P := P) (Q := P) hL hL (Equiv.refl _) s
    (κ := 0) (fun _ => (add_zero _).symm) (hs J) b
  rwa [add_zero] at h

end FarFloer.Signs

end
