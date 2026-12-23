/-
The quotient of one red strand by the triples that end black, and inflation from it.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.OuterResolutions
import Canon.FoamCategories.Webster.Proofs.OneRed.QuotientResolutions
import Canon.FoamCategories.Webster.Proofs.OneRed.Reverse
import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.Bridge

/-!
# Modules killed by the triples that end black

Read from the right, the quotient of one red strand kills the triples whose rightmost strand is
black, so the modules killed by these are inflated from it. When the quotient has finite
projective dimension and resolutions of a slope, these modules have resolutions of that slope.

## Main definitions

* `FloerLinks.Webster.OneRed.rightQuotientMap`: the quotient map read from the right.

## Main results

* `FloerLinks.Webster.OneRed.exists_forall_isResolvable_killed_left`
-/

noncomputable section

universe u v

open CategoryTheory Limits GradedModuleCatB

open scoped Classical

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ)

/-- The quotient map read from the right. -/
def rightQuotientMap : StendhalAlgebra P lam ν →ₐ[k] TensorProductAlgebra P lam ν :=
  (TensorProductAlgebra.ofStendhal P lam ν).comp (revFlip ν P lam)

variable {P lam ν}

/-- The map keeps degrees. -/
theorem rightQuotientMap_mem {n : ℤ} {a : StendhalAlgebra P lam ν}
    (ha : a ∈ StendhalAlgebra.degreePiece P lam ν n) :
    rightQuotientMap P lam ν a ∈ TensorProductAlgebra.degreePiece P lam ν n :=
  ⟨revFlip ν P lam a, revFlip_mem_degreePiece ha, rfl⟩

/-- The map is onto. -/
theorem rightQuotientMap_surjective : Function.Surjective (rightQuotientMap P lam ν) := fun z => by
  obtain ⟨r, rfl⟩ := RingQuot.mkAlgHom_surjective k (StendhalAlgebra.violatedRel P lam ν) z
  exact ⟨revFlip ν P lam r, congrArg (TensorProductAlgebra.ofStendhal P lam ν) (revFlip_revFlip r)⟩

/-- Restriction along the quotient map read from the right. -/
abbrev inflateRight (P : KLRParameters D k) (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ) :
    GradedModuleCatB (TensorProductAlgebra.degreePiece P lam ν) ⥤
      GradedModuleCatB (StendhalAlgebra.degreePiece P lam ν) :=
  restrict (rightQuotientMap P lam ν : StendhalAlgebra P lam ν →+*
    TensorProductAlgebra P lam ν).toNonUnitalRingHom fun _ _ ha => rightQuotientMap_mem ha

instance : (inflateRight P lam ν).Additive where
  map_add := hom_ext_apply fun _ => rfl

/-- Every element is in the carrier of the inflation. -/
theorem mem_restrictCarrier_inflateRight
    (M : GradedModuleCatB (TensorProductAlgebra.degreePiece P lam ν)) (x : M) :
    x ∈ restrictCarrier (rightQuotientMap P lam ν : StendhalAlgebra P lam ν →+*
      TensorProductAlgebra P lam ν).toNonUnitalRingHom M := by
  show rightQuotientMap P lam ν 1 • x = x
  rw [map_one, one_smul]

/-- Inflation is exact. -/
theorem preservesFinite_inflateRight :
    PreservesFiniteLimits (inflateRight P lam ν) ∧
      PreservesFiniteColimits (inflateRight P lam ν) :=
  preservesFinite_gradedModule _ fun f g hf hex hg => by
    refine ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)), fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨x, hx⟩ := (hex y.1).1 (congrArg Subtype.val hy)
      exact ⟨⟨x, mem_restrictCarrier_inflateRight _ x⟩, Subtype.ext hx⟩
    · obtain ⟨y, hy⟩ := hg z.1
      exact ⟨⟨y, mem_restrictCarrier_inflateRight _ y⟩, Subtype.ext hy⟩

/-- An automorphism that is an involution keeps projective dimensions. -/
theorem hasProjectiveDimensionLT_restrictScalars_involutive {R : Type u} [Ring R] (e : R ≃+* R)
    (he : ∀ r, e (e r) = r) {d : ℕ} (X : ModuleCat.{u} R) (h : HasProjectiveDimensionLT X (d + 1)) :
    HasProjectiveDimensionLT ((ModuleCat.restrictScalars e.toRingHom).obj X) (d + 1) := by
  let F := ModuleCat.restrictScalars.{u} e.toRingHom
  have hexact : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    ((Functor.exact_tfae F).out 1 3).1 fun S hS => by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
      exact hS
  have := hexact.1
  have := hexact.2
  refine QuiverHecke.hasProjectiveDimensionLT_of_map F
    (fun Q hQ => (F.asEquivalence.map_projective_iff Q).2 hQ) d _ ?_
  let f : (F.obj (F.obj X) : Type u) ≃ₗ[R] X :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => congrArg (fun s : R => s • (show X from x)) (he r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let i : F.obj (F.obj X) ≅ X := f.toModuleIso
  exact (Retract.ofIso i).hasProjectiveDimensionLT (d + 1)

/-- The quotient has the same projective dimension from the right as from the left. -/
theorem hasProjectiveDimensionLT_rightQuotient {d : ℕ}
    (h : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (TensorProductAlgebra.ofStendhal P lam ν : StendhalAlgebra P lam ν →+*
        TensorProductAlgebra P lam ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))) (d + 1)) :
    HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (rightQuotientMap P lam ν : StendhalAlgebra P lam ν →+* TensorProductAlgebra P lam ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))) (d + 1) :=
  hasProjectiveDimensionLT_restrictScalars_involutive
    (RingEquiv.ofRingHom (revFlip ν P lam : StendhalAlgebra P lam ν →+* StendhalAlgebra P lam ν)
      (revFlip ν P lam : StendhalAlgebra P lam ν →+* StendhalAlgebra P lam ν)
      (RingHom.ext revFlip_revFlip) (RingHom.ext revFlip_revFlip))
    revFlip_revFlip _ h

/-- A finitely generated projective module over the quotient has, inflated, at most the
projective dimension of the quotient. -/
theorem hasProjectiveDimensionLT_inflateRight {d : ℕ}
    (h : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (rightQuotientMap P lam ν : StendhalAlgebra P lam ν →+* TensorProductAlgebra P lam ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))) (d + 1))
    {Q : GradedModuleCatB (TensorProductAlgebra.degreePiece P lam ν)}
    (hQ : isFGProjective (TensorProductAlgebra.degreePiece P lam ν) Q) :
    HasProjectiveDimensionLT
      (ModuleCat.of (StendhalAlgebra P lam ν) ((inflateRight P lam ν).obj Q)) (d + 1) := by
  let f : StendhalAlgebra P lam ν →+* TensorProductAlgebra P lam ν := rightQuotientMap P lam ν
  let : Module (StendhalAlgebra P lam ν) (TensorProductAlgebra P lam ν) := Module.compHom _ f
  let : Module (StendhalAlgebra P lam ν) Q := Module.compHom _ f
  have := hQ.2
  obtain ⟨s, hs⟩ := Module.projective_def'.1
    (inferInstance : Module.Projective (TensorProductAlgebra P lam ν) Q)
  let ι : (inflateRight P lam ν).obj Q →ₗ[StendhalAlgebra P lam ν]
      (Q →₀ TensorProductAlgebra P lam ν) :=
    { toFun := fun x => s x.1
      map_add' := fun x y => map_add s _ _
      map_smul' := fun r x => map_smul s (f r) x.1 }
  let π : (Q →₀ TensorProductAlgebra P lam ν) →ₗ[StendhalAlgebra P lam ν]
      (inflateRight P lam ν).obj Q :=
    { toFun := fun x => ⟨Finsupp.linearCombination (TensorProductAlgebra P lam ν) id x,
        mem_restrictCarrier_inflateRight Q _⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext
        (map_smul (Finsupp.linearCombination (TensorProductAlgebra P lam ν) id) (f r) x) }
  exact hasProjectiveDimensionLT_of_retract ι π
    (fun x => Subtype.ext (LinearMap.congr_fun hs x.1)) (d + 1)
    (hasProjectiveDimensionLT_finsupp Q (d + 1) _ h)

/-- A module killed by the triples that end black is the inflation of one of the quotient. -/
theorem exists_iso_inflateRight (X : GradedModuleCatB (StendhalAlgebra.degreePiece P lam ν))
    (hX : ∀ w : Triple ν 1, w.1.getLast? ≠ some none → ∀ x : X,
      StendhalAlgebra.e P lam w • x = 0) :
    ∃ Y : GradedModuleCatB (TensorProductAlgebra.degreePiece P lam ν),
      Nonempty ((inflateRight P lam ν).obj Y ≅ X) ∧
        (isFiniteDimensional k (StendhalAlgebra.degreePiece P lam ν) X →
          isFiniteDimensional k (TensorProductAlgebra.degreePiece P lam ν) Y) ∧
        ∀ n, X.deg n = ⊥ → Y.deg n = ⊥ := by
  let Φ : StendhalAlgebra P lam ν →ₐ[k] Module.End k (Base X) :=
    (Algebra.lsmul k k (Base X)).comp (revFlip ν P lam)
  let Φ' : TensorProductAlgebra P lam ν →ₐ[k] Module.End k (Base X) :=
    RingQuot.liftAlgHom k ⟨Φ, fun a b hab => by
      obtain ⟨w, ⟨i, l, hw⟩, rfl, rfl⟩ := hab
      rw [map_zero]
      refine LinearMap.ext fun x => ?_
      show revFlip ν P lam (StendhalAlgebra.e P lam w) • (x : Base X) = 0
      rw [revFlip_e]
      exact hX (tripleRev w) (by
        show (tripleRev w).1.getLast? ≠ _
        rw [show (tripleRev w).1 = w.1.reverse from rfl, hw, List.getLast?_reverse]
        simp) x⟩
  have hΦ : ∀ t, Φ' (TensorProductAlgebra.ofStendhal P lam ν t) = Φ t := fun t =>
    RingQuot.liftAlgHom_mkAlgHom_apply k _ _ t
  let : Module (TensorProductAlgebra P lam ν) (Base X) :=
    Module.compHom _ (Φ' : TensorProductAlgebra P lam ν →+* Module.End k (Base X))
  let Y : GradedModuleCatB (TensorProductAlgebra.degreePiece P lam ν) :=
    { carrier := Base X
      deg := X.deg
      isInternal := X.isInternal
      smul_mem := fun {i j a x} ha hx => by
        obtain ⟨t, ht, rfl⟩ := ha
        show Φ' (TensorProductAlgebra.ofStendhal P lam ν t) x ∈ X.deg (i + j)
        rw [hΦ]
        exact X.smul_mem (revFlip_mem_degreePiece ht) hx }
  refine ⟨Y, ⟨isoOfLinearEquiv
    { toFun := fun x => (x.1 : Base X)
      invFun := fun x => ⟨x, mem_restrictCarrier_inflateRight Y x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        show Φ' (TensorProductAlgebra.ofStendhal P lam ν (revFlip ν P lam r)) x.1 =
          r • (x.1 : Base X)
        rw [hΦ]
        show revFlip ν P lam (revFlip ν P lam r) • (x.1 : Base X) = r • (x.1 : Base X)
        rw [revFlip_revFlip]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    fun n x => Iff.rfl⟩, fun hfd => ?_, fun n hn => hn⟩
  have : Module.Finite k (Base X) := hfd
  let g : Base X →ₗ[k] Base Y :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        show r • x = Φ' (algebraMap k _ r) x
        rw [AlgHom.commutes]
        rfl }
  exact Module.Finite.of_surjective g fun x => ⟨x, rfl⟩

/-- **Killed modules.** With resolutions of slope `s` over the quotient, of finite projective
dimension, the modules killed by the triples that end black have resolutions of that slope. -/
theorem exists_forall_isResolvable_killed_left [IsNoetherianRing (StendhalAlgebra P lam ν)]
    {b : ℤ} (hb0 : 0 ≤ b) (hb : ∀ i < -b, StendhalAlgebra.degreePiece P lam ν i = ⊥) {s : ℤ}
    (hs : 0 ≤ s) {d : ℕ}
    (hd : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (TensorProductAlgebra.ofStendhal P lam ν : StendhalAlgebra P lam ν →+*
        TensorProductAlgebra P lam ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))) (d + 1))
    (hA : HasQuotientResolutions P lam ν s) :
    ∃ c : ℤ, ∀ (m : ℤ) (X : GradedModuleCatB (StendhalAlgebra.degreePiece P lam ν)),
      isFiniteDimensional k (StendhalAlgebra.degreePiece P lam ν) X →
        (∀ a ∈ StendhalAlgebra.e P lam '' {w : Triple ν 1 | w.1.getLast? ≠ some none},
          ∀ x : X, a • x = 0) → (∀ j ≤ m, X.deg j = ⊥) →
            FloerLinks.IsResolvable (IsLowFinite (StendhalAlgebra.degreePiece P lam ν)) s
              (m - c) X := by
  obtain ⟨c₀, hc₀⟩ := hA
  refine ⟨c₀ + d * (s + b), fun m X hfd hkill hlow => ?_⟩
  obtain ⟨Y, ⟨e⟩, hYfd, hYlow⟩ := exists_iso_inflateRight X fun w hw x => hkill _ ⟨w, hw, rfl⟩ x
  have hY := hc₀ m Y (hYfd hfd) fun j hj => hYlow j (hlow j hj)
  have := (preservesFinite_inflateRight (P := P) (lam := lam) (ν := ν)).1
  have := (preservesFinite_inflateRight (P := P) (lam := lam) (ν := ν)).2
  have hbA : ∀ i < -b, TensorProductAlgebra.degreePiece P lam ν i = ⊥ := fun i hi =>
    (congrArg (Submodule.map _) (hb i hi)).trans (Submodule.map_bot _)
  have hdQ := hasProjectiveDimensionLT_rightQuotient hd
  rw [show m - (c₀ + d * (s + b)) = m - c₀ - d * (s + b) by ring]
  refine isResolvable_of_covers isLowFinite_biprod isLowFinite_of_isZero
    (fun n Z => ∃ Y', FloerLinks.IsResolvable
      (IsLowFinite (TensorProductAlgebra.degreePiece P lam ν)) s (n + d * (s + b)) Y' ∧
        Nonempty ((inflateRight P lam ν).obj Y' ≅ Z))
    ?_ ⟨Y, by rwa [sub_add_cancel], ⟨e⟩⟩
  rintro n Z ⟨Y', hY', ⟨e'⟩⟩
  obtain ⟨Q, π, hQ, hQlow, hπ, hK⟩ := hY'.exists_cover
  refine ⟨(inflateRight P lam ν).obj Q, (inflateRight P lam ν).map π ≫ e'.hom, ?_, inferInstance,
    kernel π, by rwa [show n + s + d * (s + b) = n + d * (s + b) + s by ring],
    ⟨(kernelCompMono _ _ ≪≫ (PreservesKernel.iso (inflateRight P lam ν) π).symm).symm⟩⟩
  have hQ' := isFGProjective_of_projective hbA hQlow
  have hfin : Module.Finite (StendhalAlgebra P lam ν) ((inflateRight P lam ν).obj Q) := by
    obtain ⟨g, hg⟩ := (hQlow.1).1
    let S : Finset ((inflateRight P lam ν).obj Q) :=
      g.image fun x => ⟨x, mem_restrictCarrier_inflateRight Q x⟩
    refine ⟨⟨S, top_unique fun x _ => ?_⟩⟩
    have key : ∀ y ∈ Submodule.span (TensorProductAlgebra P lam ν) (g : Set Q),
        (⟨y, mem_restrictCarrier_inflateRight Q y⟩ : (inflateRight P lam ν).obj Q) ∈
          Submodule.span (StendhalAlgebra P lam ν) (S : Set ((inflateRight P lam ν).obj Q)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy =>
        obtain ⟨t, rfl⟩ := rightQuotientMap_surjective a
        exact Submodule.smul_mem _ t hy
    exact key x.1 (hg ▸ Submodule.mem_top)
  have h := isResolvable_of_hasProjectiveDimensionLT hb0 hb hs d (m := n + d * (s + b))
    (X := (inflateRight P lam ν).obj Q)
    ⟨hfin, fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (by
      have hx' : x.1 ∈ Q.deg j := hx
      rw [hQlow.2 j hj, AddSubgroup.mem_bot] at hx'
      exact hx')⟩ (hasProjectiveDimensionLT_inflateRight hdQ hQ')
  rwa [add_sub_cancel_right] at h

end FloerLinks.Webster.OneRed

end
