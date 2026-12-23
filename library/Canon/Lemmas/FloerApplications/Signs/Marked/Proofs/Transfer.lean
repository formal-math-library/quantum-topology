/-
Lemmas only: the groups of the levels of marked diagrams under chain maps.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.Grid.TileSurface.SupportedHomology

/-!
# Transfer of the groups of the levels

The signed count of the rigid discs that meet neither kind of points is one endomorphism of the
free group on all generators of a marked diagram.  It keeps the levels, and its homology on a level
is the group of that level.  A chain map of two such complexes that adds one number to every level
and is bijective in homology is bijective level by level.  So such
chain maps give isomorphic groups of the levels of two marked diagrams.

## Main results

* `FarFloer.Signs.nonempty_supportedHomology_addEquiv_of_bijective_homology`: level by level.
* `FarFloer.Signs.nonempty_lineGroup_addEquiv`: the group of a level as supported homology.
* `FarFloer.Signs.nonempty_lineGroup_addEquiv_of_supported`: two diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section Algebra

variable {k α β : Type*} [CommRing k] {L : α → ℤ} {L' : β → ℤ} {c : ℤ}

/-- A map that adds `c` to the level of every basis element carries the part of level `b` to the
part of level `b + c`. -/
theorem supportedPart_of_shifted {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | L' y = L x + c}) (b : ℤ) (v : α →₀ k) :
    supportedPart {y | L' y = b + c} (f v) = f (supportedPart {x | L x = b} v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a =>
    rw [show single x a = a • single x (1 : k) by rw [smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul]
    refine congrArg (a • ·) ?_
    by_cases h : L x = b
    · rw [supportedPart_eq_self (h ▸ hf x),
        supportedPart_eq_self (single_mem_supported k _ (show x ∈ {x | L x = b} from h))]
    · rw [supportedPart_eq_zero (Set.disjoint_left.2 fun y hy hy' => h (by
          have h₁ : L' y = b + c := hy
          have h₂ : L' y = L x + c := hy'
          omega)) (hf x),
        supportedPart_eq_zero (t := {x}) (Set.disjoint_singleton_right.2 h)
          (single_mem_supported k _ rfl), map_zero]

/-- A map that adds `c` to the levels carries the vectors of level `b` to those of level
`b + c`. -/
theorem apply_mem_supported_of_shifted {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | L' y = L x + c}) {b : ℤ} {v : α →₀ k}
    (hv : v ∈ supported k k {x | L x = b}) : f v ∈ supported k k {y | L' y = b + c} := by
  rw [← supportedPart_eq_self hv, ← supportedPart_of_shifted hf b v]
  exact supportedPart_mem _ _

/-- **Level by level.**  A chain map that adds one number to the levels, between differentials that
keep them, and is bijective in homology, is bijective in the homology of every level. -/
theorem nonempty_supportedHomology_addEquiv_of_bijective_homology
    {d : (α →₀ k) →ₗ[k] (α →₀ k)} {d' : (β →₀ k) →ₗ[k] (β →₀ k)}
    {f : (α →₀ k) →ₗ[k] (β →₀ k)}
    (hd : ∀ x, d (single x 1) ∈ supported k k {y | L y = L x})
    (hd' : ∀ x, d' (single x 1) ∈ supported k k {y | L' y = L' x})
    (hf : ∀ x, f (single x 1) ∈ supported k k {y | L' y = L x + c})
    (hcomm : f ∘ₗ d = d' ∘ₗ f)
    (hinj : ∀ a, d a = 0 → f a ∈ LinearMap.range d' → a ∈ LinearMap.range d)
    (hsurj : ∀ b, d' b = 0 → ∃ a, d a = 0 ∧ b - f a ∈ LinearMap.range d') (b : ℤ) :
    Nonempty (supportedHomology d {x | L x = b} {x | L x = b} ≃+
      supportedHomology d' {y | L' y = b + c} {y | L' y = b + c}) := by
  have hd₀ : ∀ b v, supportedPart {y | L y = b} (d v) = d (supportedPart {x | L x = b} v) := by
    intro b v
    simpa using supportedPart_of_shifted (L' := L) (c := 0) (by simpa using hd) b v
  have hd₀' : ∀ b v,
      supportedPart {y | L' y = b} (d' v) = d' (supportedPart {x | L' x = b} v) := by
    intro b v
    simpa using supportedPart_of_shifted (L := L') (c := 0) (by simpa using hd') b v
  let g : ↥(LinearMap.ker d ⊓ supported k k {x | L x = b}) →+
      supportedHomology d' {y | L' y = b + c} {y | L' y = b + c} :=
    (Submodule.mkQ _).toAddMonoidHom.comp
      { toFun := fun z => ⟨f z, LinearMap.mem_ker.2
            ((LinearMap.congr_fun hcomm z).symm.trans
              ((congrArg f (LinearMap.mem_ker.1 z.2.1)).trans (map_zero f))),
                apply_mem_supported_of_shifted hf z.2.2⟩
        map_zero' := Subtype.ext (map_zero f)
        map_add' := fun _ _ => Subtype.ext (map_add f _ _) }
  have hker : g.ker = ((Submodule.map d (supported k k {x | L x = b})).comap
      (LinearMap.ker d ⊓ supported k k {x | L x = b}).subtype).toAddSubgroup := by
    ext z
    change g z = 0 ↔ (z : α →₀ k) ∈ Submodule.map d (supported k k {x | L x = b})
    rw [Submodule.mem_map]
    refine (supportedHomology_mk_eq_zero _).trans ⟨fun ⟨w, _, hw⟩ => ?_, fun ⟨u, hu, he⟩ => ?_⟩
    · obtain ⟨u, hu⟩ := hinj z (LinearMap.mem_ker.1 z.2.1) ⟨w, hw⟩
      exact ⟨_, supportedPart_mem _ u, by rw [← hd₀, hu, supportedPart_eq_self z.2.2]⟩
    · exact ⟨f u, apply_mem_supported_of_shifted hf hu,
        (LinearMap.congr_fun hcomm u).symm.trans (congrArg f he)⟩
  have hsur : Function.Surjective g := fun q => by
    obtain ⟨⟨w, hw, hws⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ha, u, hu⟩ := hsurj w (LinearMap.mem_ker.1 hw)
    refine ⟨⟨supportedPart {x | L x = b} a, LinearMap.mem_ker.2 ?_, supportedPart_mem _ a⟩, ?_⟩
    · rw [← hd₀, ha, map_zero]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [Submodule.mem_comap, Submodule.mem_map]
    refine ⟨-supportedPart {y | L' y = b + c} u, neg_mem (supportedPart_mem _ u), ?_⟩
    change d' (-_) = f _ - w
    rw [map_neg, ← hd₀', hu, map_sub, supportedPart_eq_self hws, supportedPart_of_shifted hf,
      neg_sub]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hsur)⟩

end Algebra

section Diagram

variable {D : PointedDiagram} {z : Finset D.Surface}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

variable (z) in
/-- The signed count, on all generators, of the rigid discs that meet neither kind of points. -/
def blockedDifferential : (D.Generator →₀ ℤ) →ₗ[ℤ] (D.Generator →₀ ℤ) :=
  linearCombination ℤ fun x => ∑ᶠ y, single y (o.signedCount J x y (IsBlockedClass D z x y))

/-- The entries of the signed count. -/
theorem blockedDifferential_single_apply (x y : D.Generator) :
    blockedDifferential z o J (single x 1) y = o.signedCount J x y (IsBlockedClass D z x y) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  simp [blockedDifferential, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, single_apply]

/-- A class that meets neither kind of points keeps the levels. -/
theorem signedCount_eq_zero_of_level_ne {L : D.Generator → ℤ} (hL : D.IsLevel z L)
    {x y : D.Generator} (h : L x ≠ L y) :
    o.signedCount J x y (IsBlockedClass D z x y) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h (sub_eq_zero.1 (by
    simpa using hL x y φ 0 0 (fun i => (hφ.2.1 i 0).2 rfl) fun p hp => (hφ.2.2 p hp 0).2 rfl))

/-- The signed count keeps the levels. -/
theorem blockedDifferential_single_mem {L : D.Generator → ℤ} (hL : D.IsLevel z L)
    (x : D.Generator) :
    blockedDifferential z o J (single x 1) ∈ supported ℤ ℤ {y | L y = L x} := by
  intro y hy
  rw [Finset.mem_coe, mem_support_iff, blockedDifferential_single_apply] at hy
  by_contra hne
  exact hy (signedCount_eq_zero_of_level_ne o J hL (Ne.symm hne))

/-- **The group of a level** is the homology of the signed count on all generators, supported on
that level. -/
theorem nonempty_lineGroup_addEquiv {L : D.Generator → ℤ} (hL : D.IsLevel z L) (b : ℤ) :
    Nonempty (supportedHomology (blockedDifferential z o J) {x | L x = b} {x | L x = b} ≃+
      lineGroup D z o J L b) := by
  classical
  have := D.finite_generator
  set s : Set D.Generator := {x | L x = b} with hs
  have := Fintype.ofFinite ↥s
  set δ := blockedDifferential z o J
  set δs := o.signedDifferential J (IsBlockedClass D z) s
  let ι : (↥s →₀ ℤ) →ₗ[ℤ] (D.Generator →₀ ℤ) := lmapDomain ℤ ℤ Subtype.val
  have hι : Function.Injective ι := mapDomain_injective Subtype.val_injective
  have hrange : ∀ v, v ∈ supported ℤ ℤ s ↔ ∃ u, ι u = v := fun v => by
    refine ⟨fun hv => ⟨v.subtypeDomain (· ∈ s), ?_⟩, ?_⟩
    · ext y
      by_cases hy : y ∈ s
      · exact mapDomain_apply Subtype.val_injective _ ⟨y, hy⟩
      · rw [(mem_supported' ℤ v).1 hv y hy]
        exact mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hy (hq ▸ q.2)
    · rintro ⟨u, rfl⟩
      rw [mem_supported']
      exact fun y hy => mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hy (hq ▸ q.2)
  have hentry : ∀ x : ↥s, ∀ y : ↥s,
      δs (single x 1) y = o.signedCount J x y (IsBlockedClass D z x y) := fun x y => by
    simp [δs, CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, single_apply]
  have hcomm : ∀ u, δ (ι u) = ι (δs u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x a =>
      rw [show single x a = a • single x (1 : ℤ) by rw [smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul]
      refine congrArg (a • ·) (Finsupp.ext fun y => ?_)
      rw [show ι (single x 1) = single x.1 1 from mapDomain_single,
        blockedDifferential_single_apply]
      by_cases hy : y ∈ s
      · exact ((mapDomain_apply Subtype.val_injective _ (⟨y, hy⟩ : ↥s)).trans
          (hentry x ⟨y, hy⟩)).symm
      · rw [show ι (δs (single x 1)) y = 0 from
          mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hy (hq ▸ q.2)]
        exact signedCount_eq_zero_of_level_ne o J hL
          ((show L x.1 = b from x.2).trans_ne fun h => hy (hs ▸ h.symm))
  let g : ↥(LinearMap.ker δs) →+ supportedHomology δ s s :=
    (Submodule.mkQ _).toAddMonoidHom.comp
      { toFun := fun u => ⟨ι u, LinearMap.mem_ker.2 (by
            rw [hcomm, LinearMap.mem_ker.1 u.2, map_zero]), (hrange _).2 ⟨u, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero ι)
        map_add' := fun _ _ => Subtype.ext (map_add ι _ _) }
  have hker : g.ker =
      ((LinearMap.range δs).submoduleOf (LinearMap.ker δs)).toAddSubgroup := by
    ext u
    change g u = 0 ↔ (u : ↥s →₀ ℤ) ∈ LinearMap.range δs
    refine (supportedHomology_mk_eq_zero _).trans ⟨fun ⟨w, hw, he⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
    · obtain ⟨v, rfl⟩ := (hrange w).1 hw
      exact ⟨v, hι ((hcomm v).symm.trans he)⟩
    · exact ⟨ι v, (hrange _).2 ⟨v, rfl⟩, (hcomm v).trans (congrArg ι hv)⟩
  have hsur : Function.Surjective g := fun q => by
    obtain ⟨⟨w, hw, hws⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u, rfl⟩ := (hrange w).1 hws
    exact ⟨⟨u, LinearMap.mem_ker.2 (hι (by
      rw [← hcomm, LinearMap.mem_ker.1 hw, map_zero]))⟩, rfl⟩
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g hsur)).symm⟩

end Diagram

/-- **The groups of the levels from supported homology.**  Isomorphisms of the supported homology
of the two signed counts, level by level, give isomorphic groups of the levels. -/
theorem nonempty_lineGroup_addEquiv_of_supported {P Q : MarkedDiagram}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d)}
    {L : P.1.Generator → ℤ} {L' : Q.1.Generator → ℤ} (hL : P.1.IsLevel P.2 L)
    (hL' : Q.1.IsLevel Q.2 L') {a b : ℤ}
    (h : Nonempty (supportedHomology (blockedDifferential P.2 o J) {x | L x = a} {x | L x = a} ≃+
      supportedHomology (blockedDifferential Q.2 o' J') {y | L' y = b} {y | L' y = b})) :
    Nonempty (lineGroup P.1 P.2 o J L a ≃+ lineGroup Q.1 Q.2 o' J' L' b) :=
  ⟨((nonempty_lineGroup_addEquiv o J hL a).some.symm.trans h.some).trans
    (nonempty_lineGroup_addEquiv o' J' hL' b).some⟩

end FarFloer.Signs

end
