import Canon.Lemmas.ComplementaryLemmas.RealK.FixedVectors

/-!
# Real K-theory of a space with the trivial involution

Every real vector bundle consists of the fixed vectors of its complexification. So `KR(X)` is the
group `KO(X)` of real vector bundles if the involution of `X` is trivial.

## Main definitions

* `ComplementaryLemmas.FixedVectors.complexify`: the complexification as a Real bundle.
* `ComplementaryLemmas.FixedVectors.equiv`: the isomorphism of `KR(X)` with `KO(X)`.
-/

open Bundle KTheory Topology

noncomputable section

namespace ComplementaryLemmas.FixedVectors

section Pairs

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Multiplication by `i` on the pairs `(a, b)`, which stand for `a + i b`. -/
def rotation : Module.End ℝ (V × V) := (-LinearMap.snd ℝ V V).prod (LinearMap.fst ℝ V V)

theorem rotation_mul_rotation : (rotation * rotation : Module.End ℝ (V × V)) = -1 := rfl

variable (V) in
/-- The complex vector space of the pairs `(a, b)`, which stand for `a + i b`. -/
abbrev pairModule : Module ℂ (V × V) :=
  Module.compHom _ (Complex.liftAux (rotation (V := V)) rotation_mul_rotation).toRingHom

/-- The complex linear extension of real coordinates. -/
def pairCoords {n : ℕ} (T : V →ₗ[ℝ] (Fin n → ℝ)) :
    letI := pairModule V
    V × V →ₗ[ℂ] (Fin n → ℂ) :=
  letI := pairModule V
  { toFun := fun w i => ⟨T w.1 i, T w.2 i⟩
    map_add' := fun v w => funext fun i => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
      rfl
    map_smul' := fun r w => funext fun i => by
      change (⟨T (r.re • w.1 + r.im • -w.2) i, T (r.re • w.2 + r.im • w.1) i⟩ : ℂ) = r * ⟨_, _⟩
      simp only [map_add, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      apply Complex.ext
      · simp [sub_eq_add_neg]
      · simp }

/-- The complex linear extension of a real frame. -/
def pairFrame {n : ℕ} (S : (Fin n → ℝ) →ₗ[ℝ] V) :
    letI := pairModule V
    (Fin n → ℂ) →ₗ[ℂ] V × V :=
  letI := pairModule V
  { toFun := fun w => (S fun i => (w i).re, S fun i => (w i).im)
    map_add' := fun v w => Prod.ext (map_add S _ _) (map_add S _ _)
    map_smul' := fun r w => by
      have h₁ : (fun i => (r * w i).re) = r.re • (fun i => (w i).re) + r.im • -fun i => (w i).im :=
        funext fun i => by simp [sub_eq_add_neg]
      have h₂ : (fun i => (r * w i).im) = r.re • (fun i => (w i).im) + r.im • fun i => (w i).re :=
        funext fun i => by simp
      change (S fun i => (r * w i).re, S fun i => (r * w i).im) =
        (r.re • S _ + r.im • -S _, r.re • S _ + r.im • S _)
      rw [h₁, h₂, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_neg] }

/-- The conjugation `a + i b ↦ a - i b`. -/
def pairConj :
    letI := pairModule V
    V × V →ₛₗ[starRingEnd ℂ] V × V :=
  letI := pairModule V
  { toFun := fun w => (w.1, -w.2)
    map_add' := fun v w => Prod.ext rfl (neg_add v.2 w.2)
    map_smul' := fun r w => by
      change (r.re • w.1 + r.im • -w.2, -(r.re • w.2 + r.im • w.1)) =
        (r.re • w.1 + -r.im • - -w.2, r.re • -w.2 + -r.im • w.1)
      refine Prod.ext ?_ ?_ <;> dsimp only <;> module }

end Pairs

variable {X : Type} [TopologicalSpace X]

/-- The complexification of a real vector bundle: the pairs `(a, b)`, which stand for `a + i b`. -/
def complexBundle {B : Type} [TopologicalSpace B] (η : RealVectorBundle B) :
    ComplexVectorBundle B :=
  letI (x : B) := pairModule (η.E x)
  letI : TopologicalSpace (TotalSpace ℂ fun x => η.E x × η.E x) := .induced
    (fun p => ((⟨p.proj, p.snd.1⟩ : TotalSpace ℝ η.E), (⟨p.proj, p.snd.2⟩ : TotalSpace ℝ η.E)))
    inferInstance
  have hi : IsInducing fun p : TotalSpace ℂ fun x => η.E x × η.E x =>
    ((⟨p.proj, p.snd.1⟩ : TotalSpace ℝ η.E), (⟨p.proj, p.snd.2⟩ : TotalSpace ℝ η.E)) := .induced _
  { E := fun x => η.E x × η.E x
    continuous_proj := η.continuous_proj.comp (continuous_fst.comp hi.continuous)
    locallyTrivial := fun x => by
      obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := η.locallyTrivial x
      let b := (Module.finBasis ℝ F).equivFun
      refine ⟨Fin (Module.finrank ℝ F) → ℂ, inferInstance, inferInstance, inferInstance, U,
        fun y => pairCoords (b.toLinearMap ∘ₗ φ y), fun y => pairFrame (ψ y ∘ₗ b.symm.toLinearMap),
        hU, hx, fun y hy v => ?_, fun y hy w => ?_, ?_, ?_⟩
      · have h (a : η.E y) : ψ y (b.symm (b (φ y a))) = a := by rw [b.symm_apply_apply, h₁ y hy]
        exact Prod.ext (h v.1) (h v.2)
      · have h (a : Fin _ → ℝ) : b (φ y (ψ y (b.symm a))) = a := by
          rw [h₂ y hy, b.apply_symm_apply]
        exact funext fun i => Complex.ext (congrFun (h fun i => (w i).re) i)
          (congrFun (h fun i => (w i).im) i)
      · have h : ContinuousOn (fun p : TotalSpace ℝ η.E => b (φ p.proj p.snd))
            (TotalSpace.proj ⁻¹' U) :=
          b.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
            (continuous_snd.comp_continuousOn c)
        refine (η.continuous_proj.comp (continuous_fst.comp hi.continuous)).continuousOn.prodMk
          (continuousOn_pi.2 fun i => Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
            (ContinuousOn.prodMk ?_ ?_))
        · exact (continuous_apply i).comp_continuousOn
            (h.comp (continuous_fst.comp hi.continuous).continuousOn fun _ hp => hp)
        · exact (continuous_apply i).comp_continuousOn
            (h.comp (continuous_snd.comp hi.continuous).continuousOn fun _ hp => hp)
      · have h {f : ℂ → ℝ} (hf : Continuous f) : ContinuousOn (fun q : B × (Fin _ → ℂ) =>
            (⟨q.1, ψ q.1 (b.symm fun i => f (q.2 i))⟩ : TotalSpace ℝ η.E)) (U ×ˢ Set.univ) :=
          c'.comp (continuous_fst.prodMk (b.symm.toLinearMap.continuous_of_finiteDimensional.comp
            (continuous_pi fun i => hf.comp ((continuous_apply i).comp
              continuous_snd)))).continuousOn fun _ hq => ⟨hq.1, trivial⟩
        refine hi.continuousOn_iff.2 (ContinuousOn.prodMk ?_ ?_)
        · exact h (f := Complex.re) Complex.continuous_re
        · exact h (f := Complex.im) Complex.continuous_im }

theorem complexBundle_isInducing {B : Type} [TopologicalSpace B] (η : RealVectorBundle B) :
    IsInducing fun p : TotalSpace ℂ (complexBundle η).E =>
      ((⟨p.proj, p.snd.1⟩ : TotalSpace ℝ η.E), (⟨p.proj, p.snd.2⟩ : TotalSpace ℝ η.E)) :=
  .induced _

/-- Multiples in the fibres of a real vector bundle are continuous. -/
theorem continuous_real_smul_fibre {B : Type} [TopologicalSpace B] (η : RealVectorBundle B)
    (r : ℝ) : Continuous fun p : TotalSpace ℝ η.E => (⟨p.proj, r • p.snd⟩ : TotalSpace ℝ η.E) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := η.locallyTrivial p.proj
  have hn := (hU.preimage η.continuous_proj).mem_nhds hx
  have h : ContinuousOn (fun p => (⟨p.proj, ψ p.proj (r • φ p.proj p.snd)⟩ : TotalSpace ℝ η.E))
      (TotalSpace.proj ⁻¹' U) :=
    c'.comp ((continuous_fst.prodMk (continuous_snd.const_smul r)).comp_continuousOn c)
      fun p hp => ⟨hp, trivial⟩
  refine (h.continuousAt hn).congr (Filter.mem_of_superset hn fun q hq => ?_)
  exact congrArg (TotalSpace.mk q.proj) (by rw [map_smul, h₁ q.proj hq])

/-- The conjugation from a fibre to the fibre over an equal point. -/
def conjTo {B : Type} [TopologicalSpace B] (η : RealVectorBundle B) {x y : B} (e : y = x) :
    (complexBundle η).E x →ₛₗ[starRingEnd ℂ] (complexBundle η).E y :=
  e ▸ pairConj (V := η.E x)

theorem conjTo_conjTo {B : Type} [TopologicalSpace B] (η : RealVectorBundle B) {x y : B}
    (e : y = x) (e' : x = y) (v : (complexBundle η).E x) : conjTo η e' (conjTo η e v) = v := by
  subst e
  exact Prod.ext rfl (neg_neg v.2)

/-- The complexification of a real vector bundle, with its conjugation. -/
def complexify (η : RealVectorBundle (RealSpace.trivial X).carrier) :
    RealBundle (RealSpace.trivial X) where
  bundle := complexBundle η
  conjMap e := conjTo η e
  conjMap_conjMap := conjTo_conjTo η
  continuous_conjMap := by
    have h := (complexBundle_isInducing η).continuous
    have hn := continuous_real_smul_fibre η (-1)
    simp only [neg_smul, one_smul] at hn
    exact (complexBundle_isInducing η).continuous_iff.2 ((continuous_fst.comp h).prodMk
      (hn.comp (continuous_snd.comp h)))

/-- The real vectors of the complexification. -/
def complexForm (η : RealVectorBundle (RealSpace.trivial X).carrier) :
    RealForm (complexify η) ℝ η.E where
  incl x :=
    { toFun := fun a => (a, 0)
      map_add' := fun a b => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r a => by
        refine Prod.ext ?_ ?_
        · change r • a = (r : ℂ).re • a + (r : ℂ).im • -(0 : η.E x)
          simp
        · change 0 = (r : ℂ).re • (0 : η.E x) + (r : ℂ).im • a
          simp }
  injective x := fun a b h => congrArg Prod.fst h
  mem_range_iff x v := ⟨fun ⟨a, ha⟩ => ha ▸ Prod.ext rfl neg_zero, fun h => by
    have h₂ : (2 : ℝ) • v.2 = 0 :=
      (two_smul ℝ v.2).trans (add_eq_zero_iff_eq_neg.2 (congrArg Prod.snd h).symm)
    exact ⟨v.1, Prod.ext rfl ((smul_eq_zero.1 h₂).resolve_left two_ne_zero).symm⟩⟩
  isInducing := by
    have h := complexBundle_isInducing η
    have h₀ := continuous_real_smul_fibre η 0
    simp only [zero_smul] at h₀
    exact .of_comp (h.continuous_iff.2 (continuous_id.prodMk h₀))
      (continuous_fst.comp h.continuous) .id

/-- The relations `[ζ] = [ξ] + [η]` for real vector bundles with `ζ` isomorphic to `ξ ⊕ η`. -/
def sumRelations (B : Type) [TopologicalSpace B] :
    AddSubgroup (FreeAbelianGroup (RealVectorBundle B)) :=
  AddSubgroup.closure {a | ∃ ζ ξ η : RealVectorBundle B,
    Nonempty (VectorBundleIso ℝ ℝ ζ.E (ℝ × ℝ) (ξ.E ×ᵇ η.E)) ∧ a = .of ζ - .of ξ - .of η}

/-- The group `KO(B)` of real vector bundles. -/
abbrev KO (B : Type) [TopologicalSpace B] : Type 1 :=
  FreeAbelianGroup (RealVectorBundle B) ⧸ sumRelations B

/-- The class of a real vector bundle. -/
def KO.of {B : Type} [TopologicalSpace B] (η : RealVectorBundle B) : KO B :=
  QuotientAddGroup.mk (.of η)

theorem KO.of_add {B : Type} [TopologicalSpace B] {ζ ξ η : RealVectorBundle B}
    (h : Nonempty (VectorBundleIso ℝ ℝ ζ.E (ℝ × ℝ) (ξ.E ×ᵇ η.E))) :
    KO.of ζ = KO.of ξ + KO.of η := by
  have hm : (FreeAbelianGroup.of ζ - .of ξ - .of η) ∈ sumRelations B :=
    AddSubgroup.subset_closure ⟨ζ, ξ, η, h, rfl⟩
  have hz := (QuotientAddGroup.eq_zero_iff _).2 hm
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub] at hz
  exact sub_eq_zero.1 hz

theorem isomorphic_refl (ξ : RealBundle (RealSpace.trivial X)) : ξ.Isomorphic ξ :=
  ⟨fun _ => .refl ℂ _, continuous_id, continuous_id, fun _ _ => rfl⟩

/-- The real vectors of a Real bundle have one class. -/
theorem KO.of_eq {ξ : RealBundle (RealSpace.trivial X)}
    {η η' : RealVectorBundle (RealSpace.trivial X).carrier} (R : RealForm ξ ℝ η.E)
    (R' : RealForm ξ ℝ η'.E) : KO.of η = KO.of η' :=
  have h := isomorphic_refl (ξ.whitneySum ξ)
  add_right_cancel ((KO.of_add ((fixedForm _).nonempty_iso (R.prod R) h)).symm.trans
    (KO.of_add ((fixedForm _).nonempty_iso (R'.prod R) h)))

variable (X) in
/-- The fixed vectors, on classes. -/
def fixedHom : KR (RealSpace.trivial X) →+ KO (RealSpace.trivial X).carrier :=
  KR.liftHom (fun ξ => KO.of (fixedBundle ξ)) fun ζ ξ η h =>
    KO.of_add ((fixedForm ζ).nonempty_iso ((fixedForm ξ).prod (fixedForm η)) h)

variable (X) in
/-- The complexification, on classes. -/
def complexHom : KO (RealSpace.trivial X).carrier →+ KR (RealSpace.trivial X) :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun η => KR.of (complexify η)) <| by
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨ζ, ξ, η, ⟨h⟩, rfl⟩
    simp [KR.of_add ((complexForm ζ).isomorphic ((complexForm ξ).prod (complexForm η)) h)]

theorem fixedHom_of (ξ : RealBundle (RealSpace.trivial X)) :
    fixedHom X (KR.of ξ) = KO.of (fixedBundle ξ) :=
  KR.liftHom_of _ _ ξ

theorem complexHom_of (η : RealVectorBundle (RealSpace.trivial X).carrier) :
    complexHom X (KO.of η) = KR.of (complexify η) :=
  FreeAbelianGroup.lift_apply_of _ η

variable (X) in
/-- Real K-theory of a space with the trivial involution is the K-theory of real vector bundles. -/
def equiv : KR (RealSpace.trivial X) ≃+ KO (RealSpace.trivial X).carrier :=
  AddMonoidHom.toAddEquiv (fixedHom X) (complexHom X)
    (QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun ξ => by
      show complexHom X (fixedHom X (KR.of ξ)) = KR.of ξ
      rw [fixedHom_of, complexHom_of]
      exact KR.of_congr ((complexForm _).isomorphic (fixedForm ξ)
        ⟨fun _ => .refl ℝ _, continuous_id, continuous_id⟩)))
    (QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun η => by
      show fixedHom X (complexHom X (KO.of η)) = KO.of η
      rw [complexHom_of, fixedHom_of]
      exact KO.of_eq (fixedForm _) (complexForm η)))

end ComplementaryLemmas.FixedVectors
