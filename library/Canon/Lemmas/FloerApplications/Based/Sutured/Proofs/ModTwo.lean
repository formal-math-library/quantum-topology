/-
The complex over the field with two elements of a balanced diagram.
-/
import Canon.Lemmas.FloerApplications.Based.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FloerApplications.Based.HatSquaresToZero.Proofs
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.Sutured.GenericPaths
import Canon.Lemmas.Sutured.HomologyEndpoints

/-!
# The complex modulo two of a balanced diagram

For an admissible balanced diagram and a generic path the counted discs are finite in number and
the differential over the field with two elements has square zero; the homology depends neither
on the path nor on the data.  All of this comes from the capped diagram.

## Main results

* `FarFloer.Based.holdsForGenericPath_finite_counted`: finiteness and square zero.
* `FarFloer.Based.holdsForGenericPaths_equiv`: independence of the data and the path.
* `FarFloer.Based.exists_homologyModTwo_group`: the group of a diagram.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The differential over the field with two elements of a balanced diagram. -/
abbrev differentialModTwo (D : BalancedDiagram γ) [Nonempty D.Surface]
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path) :
    (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x : D.Generator => ∑ᶠ y : D.Generator, Finsupp.single y
    (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
      (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y))

/-- The counted discs from `x` to `y` modulo translation are finite in number. -/
abbrev HasFiniteCounts (D : BalancedDiagram γ) [Nonempty D.Surface]
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path)
    (x y : D.Generator) : Prop :=
  Finite (Σ φ : {φ // HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) φ 1 ∧ D.IsCounted x y φ},
    unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) φ.1)

variable {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

omit [Nonempty D.Surface] in
/-- Finitely many classes with finitely many discs each give finitely many discs on the capped
surface. -/
theorem finiteCounted_of_finite (h : 0 < D.size)
    {J' : ℝ → ∀ p : SymmetricProductSpace C.Closed D.size,
      TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p}
    {x y : D.Generator}
    (hclasses : {p : Σ y' : (cappedDiagram C h).Generator,
        WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 y'.1 |
      IsWFree (range ∘ C.lower) (range ∘ C.upper) ![C.base] p.2 ∧
        IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) p.2 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J' (torus (range ∘ C.lower))
          (torus (range ∘ C.upper)) (C.generatorEquiv x).1 p.1.1 p.2).Nonempty}.Finite)
    (hdiscs : ∀ φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1,
      IsWFree (range ∘ C.lower) (range ∘ C.upper) ![C.base] φ →
      IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J' (torus (range ∘ C.lower))
        (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ).Finite) :
    C.FiniteCounted J' x y := by
  set S := {φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1 | C.IsCountedHat φ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J' (torus (range ∘ C.lower))
          (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ).Nonempty}
  have hS : S.Finite := by
    refine (hclasses.preimage (f := fun φ : WhitneyClass (torus (range ∘ C.lower))
        (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 =>
      (⟨C.generatorEquiv y, φ⟩ : Σ y' : (cappedDiagram C h).Generator,
        WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 y'.1)) ?_).subset fun φ hφ => ⟨hφ.1.2.2, hφ.1.1, hφ.2⟩
    intro φ _ ψ _ he
    exact eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨e⟩ := Stab.nonempty_sigma_equiv (J := J')
    (C.IsCountedHat (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1))
  refine @Finite.of_equiv _ _ ?_ e.symm
  refine ((hS.biUnion fun φ hφ => hdiscs φ hφ.1.2.2 hφ.1.1).subset ?_).to_subtype
  rintro O ⟨φ, hφ, hO⟩
  exact mem_biUnion (show φ ∈ S from ⟨hφ, O, hO⟩) hO

variable (hK : IsCompact K)
  (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)

include hK hVK hout

/-- Where the capped counts are finite, so are the counts of the diagram. -/
theorem hasFiniteCounts_of_capped {J : T.Path} {x y : D.Generator}
    (hfin : C.FiniteCounted (C.pushPath J.1) x y) : HasFiniteCounts D T J x y := by
  obtain ⟨f⟩ := Stab.nonempty_sigma_equiv (J := J.1)
    (fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        D.IsCounted x y φ)
  obtain ⟨g⟩ := Stab.nonempty_sigma_equiv (J := C.pushPath J.1)
    (C.IsCountedHat (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1))
  exact @Finite.of_equiv _ _ hfin
    (f.trans ((C.bijOn_image_pushDisk hK hVK hout J x y).equiv.trans g.symm)).symm

/-- Where the capped counts are finite, the two differentials correspond. -/
theorem hatDifferential_domLCongr {J : T.Path} (h : 0 < D.size)
    (hfin : ∀ x y, C.FiniteCounted (C.pushPath J.1) x y) (v : D.Generator →₀ ZMod 2) :
    (cappedDiagram C h).hatDifferential (C.pushPath J.1)
        (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) C.generatorEquiv v) =
      Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) C.generatorEquiv
        (differentialModTwo D T J v) := by
  refine (LinearMap.congr_fun (HatDifferential.hatFloerDifferential_eq _ _ _ _ _) _).trans ?_
  exact ComplexTransport.linearCombination_domLCongr C.generatorEquiv
    (fun x y => C.diskCount_eq hK hVK hout J x y (hfin x y)) v

omit hK hVK hout [Nonempty D.Surface] in
/-- **The generic paths of two data on the capped diagram.**  They give finite counts, square
zero, and isomorphic hat homology. -/
theorem exists_generic_capped [Nonempty D.Surface] (h : 0 < D.size) (hD : D.IsAdmissible)
    (A A' : AnalyticData (cappedDiagram C h)) :
    ∃ Q Q' : (ℝ → ∀ p : SymmetricProductSpace C.Closed D.size,
        TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p) → Prop,
      A.HoldsForGenericPath Q ∧ A'.HoldsForGenericPath Q' ∧
      (∀ J, Q J ∨ Q' J → (∀ x y, C.FiniteCounted J x y) ∧
        (cappedDiagram C h).hatDifferential J ∘ₗ (cappedDiagram C h).hatDifferential J = 0) ∧
      ∀ J J', Q J → Q' J' → Nonempty
        (differentialHomology ((cappedDiagram C h).hatDifferential J) ≃ₗ[ZMod 2]
          differentialHomology ((cappedDiagram C h).hatDifferential J')) := by
  have hB := isAdmissible_cappedDiagram C h hD
  obtain ⟨⟨Q, Q', hQ, hQ', hQQ⟩, -⟩ := areEquivalentForGenericPaths_of_isPointedDiffeomorphism
    _ _ _ (cappedDiagram C h).isPointedDiffeomorphism_refl hB A A' ∅
      fun p hp => absurd hp (Finset.notMem_empty p)
  let F : (ℝ → ∀ p : SymmetricProductSpace C.Closed D.size,
      TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p) → Prop :=
    fun J => (∀ x y, C.FiniteCounted J x y) ∧
      (cappedDiagram C h).hatDifferential J ∘ₗ (cappedDiagram C h).hatDifferential J = 0
  have hmono : ∀ (B : AnalyticData (cappedDiagram C h)) {P P' : _ → Prop},
      B.HoldsForGenericPath P → (∀ J, P J → P' J) → B.HoldsForGenericPath P' :=
    fun _ _ _ ⟨G, hG, hd, hP⟩ hPP => ⟨G, hG, hd, fun J hJ => hPP _ (hP J hJ)⟩
  have hF : ∀ B : AnalyticData (cappedDiagram C h), B.HoldsForGenericPath F := fun B =>
    hmono B (hatDifferential_finite_comp_self_eq_zero_and_filtered _ hB B) fun J hJ =>
      ⟨fun x y => finiteCounted_of_finite C h (hJ.1 ⟨_, (C.generatorEquiv x).2⟩)
        (hJ.2.1 ⟨_, (C.generatorEquiv x).2⟩ ⟨_, (C.generatorEquiv y).2⟩), hJ.2.2.1⟩
  have hand : ∀ (B : AnalyticData (cappedDiagram C h)) {P : _ → Prop},
      B.HoldsForGenericPath P → B.HoldsForGenericPath fun J => F J ∧ P J := fun B {P} hP =>
    hmono B (B.holdsForGenericPath_forall (ι := Bool) (P := fun i => if i then P else F)
      fun i => by cases i <;> [exact hF B; exact hP]) fun J hJ => ⟨hJ false, hJ true⟩
  refine ⟨_, _, hand A hQ, hand A' hQ', fun J hJ => hJ.elim (·.1) (·.1), fun J J' hJ hJ' => ?_⟩
  obtain ⟨-, -, _, _, -, -, e⟩ := hQQ J J' hJ.2 hJ'.2
  exact e.nonempty_homologyEquiv

omit hK hVK hout C in
/-- **Independence of the data and the path, with finiteness and square zero.** -/
theorem holdsForGenericPaths_equiv (hD : D.IsAdmissible)
    (T T' : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ (P : T.Path → Prop) (P' : T'.Path → Prop),
      T.HoldsForGenericPath P ∧ T'.HoldsForGenericPath P' ∧
      (∀ J, P J → (∀ x y, HasFiniteCounts D T J x y) ∧
        differentialModTwo D T J ∘ₗ differentialModTwo D T J = 0) ∧
      ∀ J J', P J → P' J' →
        Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] D.homologyModTwo T' J') := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · refine ⟨fun _ => True, fun _ => True,
      SurfaceFloerData.holdsForGenericPath_of_forall fun _ => trivial,
      SurfaceFloerData.holdsForGenericPath_of_forall fun _ => trivial,
      fun J _ => ⟨fun x y => ?_, ?_⟩, fun J J' _ _ => ?_⟩
    · have : IsEmpty {φ // HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) φ 1 ∧ D.IsCounted x y φ} :=
        ⟨fun φ => D.not_isCounted_of_size_eq_zero hs x y φ.1 φ.2.2⟩
      infer_instance
    · have h0 : differentialModTwo D T J = 0 := by
        refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
          Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply]
        refine finsum_eq_zero_of_forall_eq_zero fun y => Finsupp.single_eq_zero.2 ?_
        exact finsum_eq_zero_of_forall_eq_zero fun φ =>
          if_neg fun hφ => D.not_isCounted_of_size_eq_zero hs x y φ hφ.2
      rw [h0, LinearMap.zero_comp]
    · obtain ⟨e⟩ := D.nonempty_homologyModTwo_equiv_of_size_eq_zero T hs J
      obtain ⟨e'⟩ := D.nonempty_homologyModTwo_equiv_of_size_eq_zero T' hs J'
      exact ⟨e.trans e'.symm⟩
  -- one capping serves both data
  obtain ⟨K₁, hK₁, hV₁, hout₁⟩ := D.exists_compact_inner T
  obtain ⟨K₂, hK₂, hV₂, -⟩ := D.exists_compact_inner T'
  have hK := hK₁.union hK₂
  have hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K₁ ∪ K₂) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hK'⟩ => hV₁ x ⟨a, ha, fun hm => hK' (Or.inl hm)⟩
  have hVK' : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K₁ ∪ K₂) → x ∈ T'.nearDiagonal :=
    fun x ⟨a, ha, hK'⟩ => hV₂ x ⟨a, ha, fun hm => hK' (Or.inr hm)⟩
  have hout : ∀ p ∉ K₁ ∪ K₂, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions := fun p hp => hout₁ p fun hm => hp (Or.inl hm)
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨A, -, -, hA⟩ := exists_cappedData C hK hVK hs
  obtain ⟨A', -, -, hA'⟩ := exists_cappedData C hK hVK' hs
  obtain ⟨Q, Q', hQ, hQ', hF, he⟩ := exists_generic_capped C hs hD A A'
  refine ⟨fun J => ∃ J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) ∧ Q J₁,
    fun J => ∃ J₁, EqOn J₁ (C.pushPath J.1) (Icc 0 1) ∧ Q' J₁,
    hA Q _ hQ fun J J₁ h₁ h₂ => ⟨J₁, h₁, h₂⟩, hA' Q' _ hQ' fun J J₁ h₁ h₂ => ⟨J₁, h₁, h₂⟩, ?_⟩
  have hfin : ∀ {L L' : ℝ → ∀ p : SymmetricProductSpace C.Closed D.size,
      TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) p},
      EqOn L L' (Icc 0 1) → Q L ∨ Q' L → ∀ x y, C.FiniteCounted L' x y := fun hLL hL x y => by
    have := (hF _ hL).1 x y
    simp only [BalancedDiagram.Capping.FiniteCounted, unparametrizedModuli_congr hLL] at this
    exact this
  refine ⟨fun J ⟨J₁, h₁, h₂⟩ => ⟨fun x y => hasFiniteCounts_of_capped C hK hVK hout
    (hfin h₁ (Or.inl h₂) x y), ?_⟩, ?_⟩
  · refine LinearMap.ext fun v => (Finsupp.domLCongr (R := ZMod 2) C.generatorEquiv).injective ?_
    have hd := hatDifferential_domLCongr C hK hVK hout hs (hfin h₁ (Or.inl h₂))
    rw [LinearMap.zero_apply, map_zero, LinearMap.comp_apply, ← hd, ← hd,
      ← hatDifferential_congr (cappedDiagram C hs) h₁]
    exact LinearMap.congr_fun (hF _ (Or.inl h₂)).2 _
  · rintro J J' ⟨J₁, h₁, h₂⟩ ⟨J₂, h₁', h₂'⟩
    have hout' : ∀ p ∉ K₁ ∪ K₂,
        p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper → p ∈ D.outerRegions := hout
    obtain ⟨e⟩ := C.nonempty_homologyModTwo_equiv hK hVK hout J (hfin h₁ (Or.inl h₂))
    obtain ⟨e'⟩ := C.nonempty_homologyModTwo_equiv hK hVK' hout' J' (hfin h₁' (Or.inr h₂'))
    obtain ⟨f⟩ := he J₁ J₂ h₂ h₂'
    rw [hatDifferential_congr (cappedDiagram C hs) h₁,
      hatDifferential_congr (cappedDiagram C hs) h₁'] at f
    exact ⟨(e.trans f).trans e'.symm⟩

omit hK hVK hout C in
/-- For a generic path the counts are finite and the differential modulo two has square zero. -/
theorem holdsForGenericPath_finite_counted (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    T.HoldsForGenericPath fun J => (∀ x y, HasFiniteCounts D T J x y) ∧
      differentialModTwo D T J ∘ₗ differentialModTwo D T J = 0 := by
  obtain ⟨P, -, hP, -, h, -⟩ := holdsForGenericPaths_equiv hD T T
  exact hP.mono h

omit hK hVK hout C in
/-- **The group of a diagram modulo two**: one for all data and generic paths. -/
theorem exists_homologyModTwo_group (hD : D.IsAdmissible) :
    ∃ G : ModuleCat.{0} (ZMod 2), ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper),
      T.HoldsForGenericPath fun J => Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] G) := by
  obtain ⟨T₀⟩ := D.nonempty_surfaceFloerData
  obtain ⟨P₀, P₀', hP₀, hP₀', -, h₀⟩ := holdsForGenericPaths_equiv hD T₀ T₀
  obtain ⟨J₀, hJ₀, -⟩ := hP₀.exists_and hP₀'
  refine ⟨D.homologyModTwo T₀ J₀, fun T => ?_⟩
  obtain ⟨P, P', hP, hP', -, h⟩ := holdsForGenericPaths_equiv hD T T₀
  obtain ⟨J', hJ', hJ''⟩ := hP'.exists_and hP₀'
  exact hP.mono fun J hJ =>
    let ⟨e⟩ := h J J' hJ hJ'
    let ⟨f⟩ := h₀ J₀ J' hJ₀ hJ''
    ⟨e.trans f.symm⟩

end FarFloer.Based
