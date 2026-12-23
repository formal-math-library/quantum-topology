import Canon.AlgebraicGeometry.Stack.QuasiCoherent.Torsion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

universe u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry MonoidalCategory

namespace CategoryTheory.Pseudofunctor.TorsionSanity

/-- The point stack over `Y`, in which every fibre is the one-object discrete category. -/
abbrev pointStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  ((Functor.const (Over Y)ᵒᵖ).obj (Cat.of (Discrete PUnit.{u + 1}))).toPseudofunctor'

/-- The unique object of a fibre of the point stack. -/
def pointStackPt {Y : Scheme.{u}} (T : Over Y) : (pointStack Y).obj (.mk (op T)) :=
  Discrete.mk PUnit.unit

/-- In the point stack every Isom presheaf over `S` is represented by `S` itself. -/
noncomputable def pointStackRep (Y : Scheme.{u}) {S : Over Y}
    (a b : (pointStack Y).obj ⟨op S⟩) :
    ((pointStack Y).presheafHom a b).RepresentableBy (Over.mk (𝟙 S)) where
  homEquiv :=
    { toFun := fun _ => Discrete.eqToHom (Subsingleton.elim _ _)
      invFun := fun _ => Over.mkIdTerminal.from _
      left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
      right_inv := fun x => by rcases x with ⟨⟨⟩⟩; rfl }
  homEquiv_comp := fun _ _ => by rfl

/-- The identity chart `Y → Y` of the point stack is representable, surjective, flat and
quasi-compact. -/
theorem isRepresentableWith_pointStackPt (Y : Scheme.{u}) :
    (pointStack Y).IsRepresentableWith (@Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (pointStackPt (Over.mk (𝟙 Y))) := by
  intro T t
  refine ⟨Over.mk (𝟙 _), pointStackRep Y _ _, ?_⟩
  have : IsIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T) :=
    (BinaryFan.isLimit_iff_isIso_snd Over.mkIdTerminal _).1 ⟨limit.isLimit _⟩
  have : IsIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T).left :=
    (Over.forget Y).map_isIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T)
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp <;> rw [Category.id_comp] <;>
    first | exact MorphismProperty.of_isIso _ _ | infer_instance

/-- The identity chart of the point stack is flat. -/
theorem flat_pointStackPt (Y : Scheme.{u}) :
    (pointStack Y).IsRepresentableWith @Flat (pointStackPt (Over.mk (𝟙 Y))) :=
  fun T t => (isRepresentableWith_pointStackPt Y T t).imp fun _ ⟨r, hp⟩ => ⟨r, hp.1.2⟩

/-- The identity chart of the point stack is flat and quasi-compact. -/
theorem flatQC_pointStackPt (Y : Scheme.{u}) :
    (pointStack Y).IsRepresentableWith (@Flat ⊓ @QuasiCompact) (pointStackPt (Over.mk (𝟙 Y))) :=
  fun T t => (isRepresentableWith_pointStackPt Y T t).imp fun _ ⟨r, hp⟩ => ⟨r, hp.1.2, hp.2⟩

variable {Y : Scheme.{u}}

/-- The closed substack `M ⊆ M`, with ideal `0` on every chart. -/
def botClosed (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) : F.ClosedSubstack where
  ideal _ := ⊥
  ideal_pull _ _ := Ideal.map_bot.symm
  ideal_iso _ := rfl

/-- The empty closed substack, with ideal `O` on every chart. -/
def topClosed (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) : F.ClosedSubstack where
  ideal _ := ⊤
  ideal_pull _ _ := by rw [Ideal.map_top]
  ideal_iso _ := rfl

/-- The closed substack `V(a)`, with ideal `(a) ⊆ R` on every chart `Spec R`. -/
def intClosed (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) (a : ℤ) : F.ClosedSubstack where
  ideal {R _} _ := Ideal.span {(a : R)}
  ideal_pull φ _ := by rw [Ideal.map_span, Set.image_singleton, map_intCast]
  ideal_iso _ := rfl

/-- The structure sheaf `O_M` as a presheaf of modules on the affines over `M`. -/
noncomputable abbrev structureModule (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) :=
  PresheafOfModules.unit (F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat)

/-- On a chart over `Spec ℤ/4`, `4 = 0`. -/
theorem four_eq_zero {R : CommRingCat.{0}} (s : Spec R ⟶ Spec (CommRingCat.of (ZMod 4))) :
    (4 : R) = 0 := by
  rw [← map_ofNat (Spec.preimage s).hom 4]
  convert map_zero (Spec.preimage s).hom using 2
  decide

/-- Over a subsingleton ring every module is invertible. -/
theorem invertible_of_subsingleton {A M : Type*} [CommRing A] [Subsingleton A] [AddCommGroup M]
    [Module A M] : Module.Invertible A M :=
  have := Module.subsingleton A (TensorProduct A (Module.Dual A M) M)
  ⟨⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

variable {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}

/-- Test (`O_M(Spec R → M) = R`): in `O(R)` the `R`-action is multiplication in `R`, i.e. under
`Γ(Spec R, O) ≅ R` the element `r • 1` is `r`.
Catalogue: ht-not-notation-f-r-for-a-sheaf-evaluated-at-a-point-spec-r-m. -/
theorem valueAt_structureModule_smul_one {R : CommRingCat.{u}} {s : Spec R ⟶ Y}
    (t : F.obj (.mk (op (Over.mk s)))) (r : R) :
    (Scheme.ΓSpecIso R).hom.hom
      (r • (show valueAt (structureModule F) t from (1 : Γ(Spec R, ⊤)))) = r := by
  show (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r * 1) = r
  rw [mul_one]
  exact congrArg (fun g : R ⟶ R => g.hom r) (Scheme.ΓSpecIso R).inv_hom_id

/-- Degenerate case (the zero sheaf): the zero `O_M`-module has `F(R) = 0` at every point.
Catalogue: ht-not-notation-f-r-for-a-sheaf-evaluated-at-a-point-spec-r-m. -/
theorem subsingleton_valueAt_of_isZero
    (P : PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    (hP : IsZero P) {R : CommRingCat.{u}} {s : Spec R ⟶ Y} (t : F.obj (.mk (op (Over.mk s)))) :
    Subsingleton (valueAt P t) := by
  have h := ModuleCat.isZero_iff_subsingleton.1
    ((PresheafOfModules.evaluation _ (op (specPoint t))).map_isZero hP)
  exact h

/-- The scale `0 ⊆ O ⊆ O ⊆ ⋯`. -/
def trivialScale (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) : ℕ → F.ClosedSubstack
  | 0 => botClosed F
  | _ + 1 => topClosed F

/-- Degenerate case: on every stack `0 ⊆ O ⊆ O ⊆ ⋯` is a finite regular scale. `O/0 = O` is free
of rank 1, and past `J_1 = O` the quotient rings are zero, where every module is invertible.
Catalogue: ht-def-regular-scale. -/
theorem isFiniteRegularScale_trivialScale : IsFiniteRegularScale (trivialScale F) := by
  refine ⟨fun R s t => ⟨rfl, fun n => ?_⟩, 1, fun R s t => rfl⟩
  rcases n with _ | n
  · show (⊥ : Ideal R) ≤ ⊤ ∧ (_ → Module.Invertible (R ⧸ (⊥ : Ideal R))
      ((⊤ : Ideal R).map (Ideal.Quotient.mk ⊥)))
    refine ⟨bot_le, fun _ => ?_⟩
    rw [Ideal.map_top]
    exact Module.Invertible.congr Submodule.topEquiv.symm
  · show (⊤ : Ideal R) ≤ ⊤ ∧ (_ → Module.Invertible (R ⧸ (⊤ : Ideal R))
      ((⊤ : Ideal R).map (Ideal.Quotient.mk ⊤)))
    refine ⟨le_rfl, fun _ => ?_⟩
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := subsingleton_of_zero_eq_one (by
      rw [← map_one (Ideal.Quotient.mk (⊤ : Ideal R)), eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      trivial)
    exact invertible_of_subsingleton

/-- Non-instance: on `Spec ℤ` the constant scale `0 ⊆ 0 ⊆ ⋯` is not regular. `J_1/J_0 = 0` is
not locally free of rank 1 over `ℤ` (though it is flat).
Catalogue: ht-def-regular-scale. -/
theorem not_isRegularScale_bot :
    ¬ IsRegularScale fun _ => botClosed (pointStack (Spec (CommRingCat.of ℤ))) := by
  intro h
  have hI := ((h (R := CommRingCat.of ℤ) (s := 𝟙 _) (pointStackPt _)).2 0).2
    (flat_pointStackPt _)
  change Module.Invertible (CommRingCat.of ℤ ⧸ (⊥ : Ideal (CommRingCat.of ℤ)))
    ((⊥ : Ideal (CommRingCat.of ℤ)).map (Ideal.Quotient.mk ⊥)) at hI
  rw [Ideal.map_bot] at hI
  have h01 := FaithfulSMul.eq_of_smul_eq_smul (M := CommRingCat.of ℤ ⧸ (⊥ : Ideal _))
    (α := (⊥ : Ideal (CommRingCat.of ℤ ⧸ (⊥ : Ideal (CommRingCat.of ℤ)))))
    (m₁ := 0) (m₂ := 1) fun a => Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_smul, Ideal.mem_bot.1 a.2, smul_zero, smul_zero])
  rw [← map_zero (Ideal.Quotient.mk (⊥ : Ideal (CommRingCat.of ℤ))),
    ← map_one (Ideal.Quotient.mk (⊥ : Ideal (CommRingCat.of ℤ))), Ideal.Quotient.eq,
    Ideal.mem_bot] at h01
  simp at h01

/-- Non-instance: the constant scale `O ⊆ O ⊆ ⋯` is not a regular scale, since `J_0 ≠ 0`.
Catalogue: ht-def-regular-scale. -/
theorem not_isRegularScale_top :
    ¬ IsRegularScale fun _ => topClosed (pointStack (Spec (CommRingCat.of ℤ))) :=
  fun h => top_ne_bot (h (R := CommRingCat.of ℤ) (s := 𝟙 _) (pointStackPt _)).1

/-- Degenerate case: `M ⊆ M` (ideal `0`, generated by the empty sequence) is a regular embedding.
Catalogue: ht-def-regular-embedding. -/
theorem isRegularEmbedding_of_ideal_eq_bot (Z : F.ClosedSubstack)
    (hZ : ∀ ⦃R : CommRingCat.{u}⦄ ⦃s : Spec R ⟶ Y⦄ (t : F.obj (.mk (op (Over.mk s)))),
      Z.ideal t = ⊥) : Z.IsRegularEmbedding := by
  intro R s t _
  refine ⟨{1}, by simp, fun r _ => ⟨[], RingTheory.Sequence.IsWeaklyRegular.nil _ _, ?_⟩⟩
  rw [hZ t, Ideal.map_bot, Ideal.ofList_nil]

/-- Degenerate case: the empty substack `∅ ⊆ M` (ideal `O = (1)`) is a regular embedding; the
condition is asked only at points of `Z`, as in the Stacks Project's regular immersions.
Catalogue: ht-def-regular-embedding. -/
theorem isRegularEmbedding_of_ideal_eq_top (Z : F.ClosedSubstack)
    (hZ : ∀ ⦃R : CommRingCat.{u}⦄ ⦃s : Spec R ⟶ Y⦄ (t : F.obj (.mk (op (Over.mk s)))),
      Z.ideal t = ⊤) : Z.IsRegularEmbedding := by
  intro R s t _
  refine ⟨{1}, by simp, fun r _ => ⟨[1], (RingTheory.Sequence.isWeaklyRegular_singleton_iff
    (M := Localization.Away r) 1).2 fun a b h => by simpa using h, ?_⟩⟩
  rw [hZ t, Ideal.map_top, Ideal.ofList_singleton, Ideal.span_singleton_one]

/-- Non-instance: `V(2) ⊆ Spec ℤ/4` is not a regular embedding. Near the only point every
generator of `(2)` is a zero divisor (`2 · 2 = 0`), while `(2) ≠ 0` rules out the empty sequence.
Catalogue: ht-def-regular-embedding. -/
theorem not_isRegularEmbedding_two_zmod4 :
    ¬ (intClosed (pointStack (Spec (CommRingCat.of (ZMod 4)))) 2).IsRegularEmbedding := by
  intro h
  obtain ⟨g, hg, hr⟩ := h (R := CommRingCat.of (ZMod 4)) (s := 𝟙 _) (pointStackPt _)
    (flat_pointStackPt _)
  obtain ⟨r, hrg, hru⟩ : ∃ r ∈ g, IsUnit r := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have key : ∀ r : ZMod 4, (∀ u : ZMod 4, r * u ≠ 1) → ∃ c : ZMod 4, c * 2 = r := by decide
    have hle : Ideal.span (g : Set (CommRingCat.of (ZMod 4))) ≤
        Ideal.span {(2 : CommRingCat.of (ZMod 4))} := Ideal.span_le.2 fun r hr =>
      Ideal.mem_span_singleton'.2 (key r fun u hu =>
        hne r hr ⟨⟨r, u, hu, by rw [mul_comm]; exact hu⟩, rfl⟩)
    rw [hg, top_le_iff, Ideal.span_singleton_eq_top] at hle
    exact absurd (isUnit_iff_exists_inv.1 hle) (by decide)
  obtain ⟨rs, hreg, hrs⟩ := hr r hrg
  have h4 : (4 : Localization.Away r) = 0 := by
    rw [← map_ofNat (algebraMap (CommRingCat.of (ZMod 4)) (Localization.Away r)) 4]
    convert map_zero (algebraMap (CommRingCat.of (ZMod 4)) (Localization.Away r)) using 2
    decide
  have h2 : (2 : Localization.Away r) ≠ 0 := by
    intro h0
    have h0' :=
      (map_ofNat (algebraMap (CommRingCat.of (ZMod 4)) (Localization.Away r)) 2).trans h0
    obtain ⟨⟨m, hm⟩, hm2⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers r) (Localization.Away r) _).1 h0'
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm
    exact absurd ((hru.pow n).mul_right_eq_zero.1 hm2) (by decide)
  have hrs' : Ideal.ofList rs = Ideal.span {(2 : Localization.Away r)} := by
    rw [hrs]
    show Ideal.map (algebraMap _ _) (Ideal.span {((2 : ℤ) : CommRingCat.of (ZMod 4))}) = _
    rw [Ideal.map_span, Set.image_singleton, map_intCast, Int.cast_ofNat]
  cases rs with
  | nil =>
    rw [Ideal.ofList_nil] at hrs'
    exact h2 (Ideal.span_singleton_eq_bot.1 hrs'.symm)
  | cons a rs' =>
    have hreg1 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff (M := Localization.Away r)
      a rs').1 hreg).1
    have ha : a ∈ Ideal.span {(2 : Localization.Away r)} := by
      rw [← hrs']; exact Ideal.subset_span (by simp)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine h2 (hreg1 (show (c * 2) • (2 : Localization.Away r) = (c * 2) • 0 from ?_))
    rw [smul_eq_mul, smul_zero]
    linear_combination c * h4

/-- Degenerate case: every `O_M`-module is supported on `M` itself (ideal `J_0 = 0`), the open
complement being empty.
Catalogue: ht-def-sheaf-supported-on-a-closed-subscheme. -/
theorem isSupportedOn_of_ideal_eq_bot
    (P : PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    (Z : F.ClosedSubstack)
    (hZ : ∀ ⦃R : CommRingCat.{u}⦄ ⦃s : Spec R ⟶ Y⦄ (t : F.obj (.mk (op (Over.mk s)))),
      Z.ideal t = ⊥) : IsSupportedOn P Z := by
  intro R s t h
  rw [hZ t] at h
  have h1 : (1 : R) ∈ (⊥ : Ideal R) := h ▸ Submodule.mem_top
  have : Subsingleton R := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 h1).symm
  exact Module.subsingleton R _

/-- On `Spec ℤ/4`, `O` is supported on `V(2)`: the complement `D(2)` is empty, as `2` is
nilpotent.
Catalogue: ht-def-sheaf-supported-on-a-closed-subscheme. -/
theorem isSupportedOn_structureModule_zmod4 :
    IsSupportedOn (structureModule (pointStack (Spec (CommRingCat.of (ZMod 4)))))
      (intClosed _ 2) := by
  intro R s t h
  have h4 : (4 : R) = 0 := four_eq_zero s
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 h)
  push_cast at hc
  have h1 : (1 : R) = 0 := by linear_combination (-(c * 2 + 1)) * hc + c ^ 2 * h4
  have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
  exact Module.subsingleton R _

/-- Non-instance: on `Spec ℤ`, `O` is not supported on `V(2)`: at `Spec ℚ → Spec ℤ`, which lies in
the complement `D(2)`, the value `O(ℚ) = ℚ` is nonzero.
Catalogue: ht-def-sheaf-supported-on-a-closed-subscheme. -/
theorem not_isSupportedOn_structureModule_int :
    ¬ IsSupportedOn (structureModule (pointStack (Spec (CommRingCat.of ℤ)))) (intClosed _ 2) := by
  intro h
  have hs := h (R := CommRingCat.of ℚ) (s := Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)))
    (pointStackPt _)
    (Ideal.span_singleton_eq_top.2 (Ne.isUnit (show ((2 : ℤ) : ℚ) ≠ 0 by norm_num)))
  have h01 : (0 : Γ(Spec (CommRingCat.of ℚ), ⊤)) = 1 := @Subsingleton.elim _ hs _ _
  have := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom h01
  rw [map_zero, map_one] at this
  exact zero_ne_one this

/-- Test (powers, not the ideal itself): on `Spec ℤ/4`, `O` is `(2)`-torsion; `1` is killed by
`(2)^2 = (4) = 0` though not by `(2)`.
Catalogue: ht-def-torsion-sheaf-relative-to-an-ideal-in-a-scale. -/
theorem isTorsionAlong_structureModule_zmod4 :
    IsTorsionAlong (structureModule (pointStack (Spec (CommRingCat.of (ZMod 4)))))
      (intClosed _ 2) := by
  intro R s t _ x
  refine ⟨2, fun a ha => ?_⟩
  have h4 : (4 : R) = 0 := four_eq_zero s
  have ha0 : a = 0 := by
    change a ∈ Ideal.span {((2 : ℤ) : R)} ^ 2 at ha
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    push_cast
    linear_combination c * h4
  rw [ha0, zero_smul]

/-- Non-instance: on `Spec ℤ`, `O` is not `(2)`-torsion; at the identity chart `2^k · 1 ≠ 0`.
Catalogue: ht-def-torsion-sheaf-relative-to-an-ideal-in-a-scale. -/
theorem not_isTorsionAlong_structureModule_int :
    ¬ IsTorsionAlong (structureModule (pointStack (Spec (CommRingCat.of ℤ)))) (intClosed _ 2) := by
  intro h
  obtain ⟨k, hk⟩ := h (R := CommRingCat.of ℤ) (s := 𝟙 _) (pointStackPt _) (flatQC_pointStackPt _)
    (1 : Γ(Spec (CommRingCat.of ℤ), ⊤))
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv.hom (((2 : ℤ) : CommRingCat.of ℤ) ^ k) * 1
      = 0 := hk _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k)
  rw [mul_one] at h3
  have h4 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom h3
  rw [map_zero] at h4
  have h5 : (2 : ℤ) ^ k = 0 :=
    (congrArg (fun g : CommRingCat.of ℤ ⟶ CommRingCat.of ℤ => g.hom (((2 : ℤ) : CommRingCat.of ℤ)
      ^ k)) (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv_hom_id).symm.trans h4
  exact pow_ne_zero k two_ne_zero h5

/-- Degenerate case: every `O_M`-module is `J_0`-torsion for `J_0 = 0`.
Catalogue: ht-def-torsion-sheaf-relative-to-an-ideal-in-a-scale. -/
theorem isTorsionAlong_of_ideal_eq_bot
    (P : PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    (Z : F.ClosedSubstack)
    (hZ : ∀ ⦃R : CommRingCat.{u}⦄ ⦃s : Spec R ⟶ Y⦄ (t : F.obj (.mk (op (Over.mk s)))),
      Z.ideal t = ⊥) : IsTorsionAlong P Z := by
  intro R s t _ x
  refine ⟨1, fun a ha => ?_⟩
  rw [hZ t, pow_one, Ideal.mem_bot] at ha
  rw [ha, zero_smul]

/-- Characterisation (unit): `O ⊗^L F` is the resolving complex `P_•` itself, via the left unitors.
Catalogue: ht-def-derived-tensor-product. -/
theorem nonempty_derivedTensor_unit_iso
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K) : Nonempty (P.derivedTensor (𝟙_ _) ≅ P.complex) :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun n => λ_ (P.complex.X n))
    fun _ _ _ => (MonoidalCategory.leftUnitor_naturality _).symm⟩

/-- Characterisation: `O ⊗^L F → F` is a quasi-isomorphism at every flat `Spec R → M`.
Catalogue: ht-def-derived-tensor-product. -/
theorem quasiIso_derivedTensor_unit
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K) {R : CommRingCat.{u}} {s : Spec R ⟶ Y}
    (t : F.obj (.mk (op (Over.mk s)))) (ht : F.IsRepresentableWith @Flat t) :
    QuasiIso (((PresheafOfModules.evaluation _ (op (specPoint t))).mapHomologicalComplex _).map
      ((HomologicalComplex.Hom.isoOfComponents (C₁ := P.derivedTensor (𝟙_ _)) (C₂ := P.complex)
        (fun n => λ_ (P.complex.X n))
        fun _ _ _ => (MonoidalCategory.leftUnitor_naturality _).symm).hom ≫ P.π)) := by
  rw [Functor.map_comp]
  have := P.quasiIso t ht
  infer_instance

/-- Degenerate case: `0 ⊗^L F = 0`.
Catalogue: ht-def-derived-tensor-product. -/
theorem isZero_derivedTensor_of_isZero
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K)
    (E : PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat))
    (hE : IsZero E) : IsZero (P.derivedTensor E) := by
  refine (IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun n => IsZero.eq_of_src ?_ _ _)
  exact IsZero.of_iso ((tensorLeft (P.complex.X n)).map_isZero hE) (β_ E (P.complex.X n))

/-- Degenerate case: the derived completion along the empty substack (`I = O`) is zero, since
`O/I^n = 0`.
Catalogue: ht-def-derived-completion. -/
theorem isZero_derivedCompletion_top
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K) : IsZero (P.derivedCompletion ⊤) := by
  have hq : ∀ n, IsZero (cokernel (idealPow (⊤ : (structureModule F).Submodule) (n + 1)).ι) := by
    intro n
    have htop : ∀ X, (idealPow (⊤ : (structureModule F).Submodule) (n + 1)).obj X = ⊤ :=
      fun X => Ideal.top_pow ((F.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat).obj X)
        (n + 1)
    have : Epi (idealPow (⊤ : (structureModule F).Submodule) (n + 1)).ι :=
      PresheafOfModules.epi_of_surjective fun X x => ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩
    exact isZero_cokernel_of_epi _
  unfold LocallyFreeResolution.derivedCompletion
  refine (IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun j => IsZero.eq_of_tgt ?_ _ _)
  show IsZero (P.derivedTensor (cokernel (idealPow (⊤ : (structureModule F).Submodule)
    (j.unop + 1)).ι))
  refine (IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun n => IsZero.eq_of_src ?_ _ _)
  exact IsZero.of_iso ((tensorLeft (P.complex.X n)).map_isZero (hq j.unop)) (β_ _ _)

/-- Degenerate case: the derived completion of the zero sheaf (resolved by zero) is zero, along
any ideal.
Catalogue: ht-def-derived-completion. -/
theorem isZero_derivedCompletion_of_isZero
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K) (hP : ∀ n, IsZero (P.complex.X n))
    (I : (structureModule F).Submodule) : IsZero (P.derivedCompletion I) := by
  unfold LocallyFreeResolution.derivedCompletion
  refine (IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun j => IsZero.eq_of_tgt ?_ _ _)
  show IsZero (P.derivedTensor (cokernel (idealPow I (j.unop + 1)).ι))
  refine (IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun n => IsZero.eq_of_src ?_ _ _)
  exact (tensorLeft _).map_isZero (hP n)

open ChangeOfRings in
set_option backward.isDefEq.respectTransparency false in
/-- If `g : A → B` is `a ↦ φ a`, its adjoint `B ⊗_A A → B` is an isomorphism. -/
theorem isIso_homEquiv_symm_of_apply {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B))
    (hg : ∀ a : A, g a = φ a) :
    IsIso ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv φ).symm g) := by
  let : Module A B := Module.compHom B φ
  set g' := (ModuleCat.ExtendRestrictScalarsAdj.homEquiv φ).symm g
  have h1 : ∀ a : A, g' ((1 : B) ⊗ₜ[A,φ] a) = φ a := fun a => by
    rw [← hg a]
    exact one_smul B (g a)
  have h2 : ∀ a : A, (φ a) ⊗ₜ[A,φ] (1 : A) = (1 : B) ⊗ₜ[A,φ] a := fun a => by
    have e : (φ a : B) = a • (1 : B) := (mul_one (φ a)).symm
    rw [e, TensorProduct.smul_tmul]
    congr 1
    exact mul_one a
  let ψ : ModuleCat.of B B ⟶ (ModuleCat.extendScalars φ).obj (ModuleCat.of A A) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton B _ ((1 : B) ⊗ₜ[A,φ] (1 : A)))
  refine ⟨ψ, ?_, ?_⟩
  · apply ModuleCat.ExtendScalars.hom_ext
    intro a
    change ψ (g' ((1 : B) ⊗ₜ[A,φ] a)) = (1 : B) ⊗ₜ[A,φ] a
    rw [h1, ← h2 a]
    change ((φ a * 1 : B) ⊗ₜ[A,φ] (1 : A)) = _
    rw [mul_one]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change g' (b • ((1 : B) ⊗ₜ[A,φ] (1 : A))) = b
    rw [map_smul, h1, map_one]
    exact mul_one b

/-- The stack `Spec ℤ`, as the point stack over `Spec ℤ`. -/
noncomputable abbrev specIntStack :
    LocallyDiscrete (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  pointStack (Spec (CommRingCat.of ℤ))

/-- The structure sheaf `O` of `Spec ℤ` as a quasi-coherent sheaf. -/
noncomputable def structureQC : specIntStack.QuasiCoherentSheaf :=
  ⟨PresheafOfModules.unit _, fun _ => isIso_homEquiv_symm_of_apply _ _ (fun _ => rfl)⟩

/-- `O(R) ≅ R` as `R`-modules, at every chart `Spec R → Spec ℤ`. -/
noncomputable def valueAtStructureEquiv {R : CommRingCat.{0}}
    {s : Spec R ⟶ Spec (CommRingCat.of ℤ)} (t : specIntStack.obj (.mk (op (Over.mk s)))) :
    R ≃ₗ[R] valueAt structureQC.toPresheafOfModules t where
  toFun r := show Γ(Spec R, ⊤) from (Scheme.ΓSpecIso R).inv.hom r
  invFun x := (Scheme.ΓSpecIso R).hom.hom (show Γ(Spec R, ⊤) from x)
  map_add' := map_add _
  map_smul' r x := by
    exact map_mul (Scheme.ΓSpecIso R).inv.hom r x
  left_inv r := congrArg (fun g : R ⟶ R => g.hom r) (Scheme.ΓSpecIso R).inv_hom_id
  right_inv x := congrArg (fun g : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => g.hom x)
    (Scheme.ΓSpecIso R).hom_inv_id

/-- The complex `O[0]`, the structure sheaf of `Spec ℤ` concentrated in degree `0`. -/
noncomputable abbrev structureComplex :
    ChainComplex (PresheafOfModules.{0}
      (specIntStack.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat)) ℕ :=
  (ChainComplex.single₀ _).obj structureQC.toPresheafOfModules

/-- Degenerate inhabitant: the structure sheaf `O` of `Spec ℤ` (the point stack over `Spec ℤ`),
concentrated in degree `0`, resolved by itself: `P_• = O[0]`, `π = id` (a quasi-isomorphism on
every chart), every differential zero, `P_0 = O` free of rank one (a coproduct over one index,
`O(R) ≅ R`), and `P_{n+1} = 0` (the empty coproduct). The non-degenerate model is
`resolutionQuotTwo` below.
Catalogue: ht-def-derived-tensor-product. -/
noncomputable def resolutionStructureSheafSpecInt : LocallyFreeResolution structureComplex where
  complex := structureComplex
  π := 𝟙 _
  quasiIso _ _ _ _ := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  locallyFree
    | 0 => ⟨PUnit, fun _ => structureQC,
        fun _ _ _ t _ => ⟨.equiv (valueAtStructureEquiv t),
          .of_equiv (valueAtStructureEquiv t)⟩,
        ⟨HomologicalComplex.singleObjXSelf _ _ _ ≪≫
          (coproductUniqueIso fun _ : PUnit => structureQC.toPresheafOfModules).symm⟩⟩
    | n + 1 => ⟨PEmpty, PEmpty.elim, fun i => i.elim,
        ⟨IsZero.iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n))
          ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => i.elim))⟩⟩

/-- A chart `x : X → M` of the point stack that is representable and flat has a flat
structure map `X → Y` (the fibre product `X ×_M Y` is `X` itself). -/
theorem flat_of_isRepresentableWith_pointStack {Y : Scheme.{u}} {X : Over Y}
    (x : (pointStack Y).obj (.mk (op X))) (h : (pointStack Y).IsRepresentableWith @Flat x) :
    Flat X.hom := by
  obtain ⟨W, rep, hW⟩ := h (Over.mk (𝟙 Y)) (pointStackPt _)
  have hsub : ∀ Z, Subsingleton (Z ⟶ W) := fun Z => ⟨fun a b => rep.homEquiv.injective (by
    generalize rep.homEquiv a = p
    generalize rep.homEquiv b = q
    rcases p with ⟨⟨⟩⟩; rcases q with ⟨⟨⟩⟩; rfl)⟩
  let g : Over.mk (𝟙 _) ⟶ W := rep.homEquiv.symm (Discrete.eqToHom (Subsingleton.elim _ _))
  have hg : g.left ≫ W.hom = 𝟙 _ := by simp
  have : IsIso W.hom := ⟨g.left, ?_, hg⟩
  swap
  · have := congrArg CommaMorphism.left
      ((hsub W).elim (Over.homMk (W.hom ≫ g.left) (by simp [hg])) (𝟙 W))
    simpa using this
  have : IsIso W.hom.left := (Over.forget _).map_isIso W.hom
  have hfst : IsIso (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X) :=
    (BinaryFan.isLimit_iff_isIso_fst Over.mkIdTerminal _).1 ⟨limit.isLimit _⟩
  have : IsIso (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left := (Over.forget Y).map_isIso _
  have e : (prod.snd : X ⨯ Over.mk (𝟙 Y) ⟶ _).left =
      (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left ≫ X.hom := by
    have h1 := Over.w (prod.snd : X ⨯ Over.mk (𝟙 Y) ⟶ _)
    have h2 := Over.w (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X)
    exact (Category.comp_id _).symm.trans (h1.trans h2.symm)
  rw [e] at hW
  have : Flat (W.hom.left ≫ (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left ≫ X.hom) := hW
  have key : inv (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left ≫ inv W.hom.left ≫ W.hom.left ≫
      (prod.fst : X ⨯ Over.mk (𝟙 Y) ⟶ X).left ≫ X.hom = X.hom := by
    simp only [IsIso.inv_hom_id_assoc]
  rw [← key]
  infer_instance

/-- Helper (ℤ-flatness from `IsRepresentableWith`): at a flat chart `Spec R → Spec ℤ` of the point
stack, `R` is flat over `ℤ`, so `2` is a nonzerodivisor on `R`. -/
theorem two_mul_eq_zero_of_flat {R : CommRingCat.{0}} {s : Spec R ⟶ Spec (CommRingCat.of ℤ)}
    (t : (pointStack (Spec (CommRingCat.of ℤ))).obj (.mk (op (Over.mk s))))
    (ht : (pointStack _).IsRepresentableWith @Flat t) (r : R) (hr : 2 * r = 0) : r = 0 := by
  have hs : Flat s := flat_of_isRepresentableWith_pointStack t ht
  rw [← Spec.map_preimage s, Flat.SpecMap_iff] at hs
  have h2 : IsSMulRegular ℤ (2 : ℤ) := fun a b h => by
    simpa using (mul_left_cancel₀ two_ne_zero h : a = b)
  have := @IsSMulRegular.of_flat ℤ R _ _ (Spec.preimage s).hom.toAlgebra hs 2 h2
  apply this
  change (Spec.preimage s).hom 2 * r = (Spec.preimage s).hom 2 * 0
  rw [map_ofNat, hr, mul_zero]

/-- A map `f : K_• → L_•` of chain complexes in an abelian category is a
quasi-isomorphism when `L` is concentrated in degree `0`, `K` in degrees `0` and `1`, and
`0 → K_1 → K_0 → L_0 → 0` is exact. -/
theorem quasiIso_of_twoTerm {C : Type*} [Category C] [Abelian C] {K L : ChainComplex C ℕ}
    (f : K ⟶ L) (hL : ∀ n, IsZero (L.X (n + 1))) (hK : ∀ n, IsZero (K.X (n + 2)))
    (d : K.X 1 ⟶ K.X 0) (hd : K.d 1 0 = d) (p : K.X 0 ⟶ L.X 0) (hp : f.f 0 = p)
    (w : d ≫ p = 0) (hex : (ShortComplex.mk d p w).Exact) (hmono : Mono d) (hepi : Epi p) :
    QuasiIso f := by
  subst hd hp
  rw [quasiIso_iff]
  intro i
  rcases i with _ | _ | n
  · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (K.shape _ _ (by simp))
      ((hL 0).eq_of_src _ _) (L.shape _ _ (by simp))]
    exact ⟨hex, hepi⟩
  · have hL1 : L.ExactAt 1 := ShortComplex.exact_of_isZero_X₂ _ (hL 0)
    rw [quasiIsoAt_iff_exactAt' f 1 hL1, HomologicalComplex.exactAt_iff' K 2 1 0 (by simp)
      (by simp), ShortComplex.exact_iff_mono _ ((hK 0).eq_of_src _ _)]
    exact hmono
  · have hL1 : L.ExactAt (n + 2) := ShortComplex.exact_of_isZero_X₂ _ (hL (n + 1))
    rw [quasiIsoAt_iff_exactAt' f _ hL1]
    exact ShortComplex.exact_of_isZero_X₂ _ (hK n)

/-- `B ⊗_A A → B` is an isomorphism. -/
theorem isIso_homEquiv_symm_of_eq {A B : Type u} [CommRing A] [CommRing B] (h : A →+* B)
    (g : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars h).obj (ModuleCat.of B B))
    (hg : ∀ a, g a = h a) :
    IsIso ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv h).symm g) := by
  let e := TensorProduct.rid A ((ModuleCat.restrictScalars h).obj (ModuleCat.of B B))
  have key : ∀ z, ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv h).symm g) z = e z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul b a =>
      show @HMul.hMul B B B instHMul b (g a) = @HMul.hMul B B B instHMul (h a) b
      rw [hg]
      exact @mul_comm B _ b (h a)
    | add x y hx hy => erw [map_add, map_add, hx, hy]; rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun x y hxy => e.injective ?_, fun b => ?_⟩
  · rw [← key, ← key]
    exact hxy
  · obtain ⟨z, hz⟩ := e.surjective b
    exact ⟨z, (key z).trans hz⟩

/-- The structure sheaf `O` of any stack, as a quasi-coherent sheaf. -/
noncomputable def unitQC (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) :
    F.QuasiCoherentSheaf where
  toPresheafOfModules := PresheafOfModules.unit _
  isIso_baseChange _ := isIso_homEquiv_symm_of_eq _ _ (fun _ => rfl)

/-- Multiplication by `2` on the structure sheaf of `Spec ℤ`. -/
noncomputable def twoHom : structureModule specIntStack ⟶ structureModule specIntStack :=
  𝟙 _ + 𝟙 _

/-- `O/(2)` on `Spec ℤ`, the cokernel of `2 : O → O`. -/
noncomputable abbrev quotTwo := cokernel twoHom

open ZeroObject in
/-- The terms of the complex `O --2--> O`. -/
noncomputable def twoTermX : ℕ → PresheafOfModules.{0}
    (specIntStack.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat)
  | 0 => structureModule specIntStack
  | 1 => structureModule specIntStack
  | _ + 2 => 0

/-- The differentials of the complex `O --2--> O`. -/
noncomputable def twoTermD : ∀ n, twoTermX (n + 1) ⟶ twoTermX n
  | 0 => twoHom
  | _ + 1 => 0

/-- The complex `O --2--> O` in degrees `1, 0`. -/
noncomputable abbrev twoTermComplex : ChainComplex (PresheafOfModules.{0}
    (specIntStack.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat)) ℕ :=
  ChainComplex.of twoTermX twoTermD fun _ => zero_comp

/-- The differential of `O --2--> O` is `2`. -/
theorem twoTermComplex_d_one_zero : twoTermComplex.d 1 0 = twoHom :=
  ChainComplex.of_d twoTermX twoTermD 0

/-- The augmentation `[O --2--> O] → (O/(2))[0]`. -/
noncomputable def twoTermπ : twoTermComplex ⟶ (ChainComplex.single₀ _).obj quotTwo :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨cokernel.π twoHom, by
    rw [twoTermComplex_d_one_zero]; exact cokernel.condition _⟩

/-- `O(R) ≅ R` as `R`-modules, at every chart `Spec R → M`. -/
noncomputable def valueAtUnitEquiv {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    {R : CommRingCat.{u}} {s : Spec R ⟶ Y} (t : F.obj (.mk (op (Over.mk s)))) :
    R ≃ₗ[R] valueAt (unitQC F).toPresheafOfModules t where
  toFun r := show Γ(Spec R, ⊤) from (Scheme.ΓSpecIso R).inv.hom r
  invFun x := (Scheme.ΓSpecIso R).hom.hom (show Γ(Spec R, ⊤) from x)
  map_add' := map_add _
  map_smul' r x := map_mul (Scheme.ΓSpecIso R).inv.hom r x
  left_inv r := congrArg (fun g : R ⟶ R => g.hom r) (Scheme.ΓSpecIso R).inv_hom_id
  right_inv x := congrArg (fun g : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => g.hom x)
    (Scheme.ΓSpecIso R).hom_inv_id

/-- Evaluation of presheaves of modules on `Spec ℤ` at a chart. -/
noncomputable abbrev evalAt {R : CommRingCat.{0}} {s : Spec R ⟶ Spec (CommRingCat.of ℤ)}
    (t : specIntStack.obj (.mk (op (Over.mk s)))) :=
  PresheafOfModules.evaluation
    (specIntStack.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat) (op (specPoint t))

/-- At a flat chart `Spec R → Spec ℤ`, `2 : R → R` is injective. -/
theorem mono_evaluation_twoHom {R : CommRingCat.{0}} {s : Spec R ⟶ Spec (CommRingCat.of ℤ)}
    (t : specIntStack.obj (.mk (op (Over.mk s))))
    (ht : specIntStack.IsRepresentableWith @Flat t) :
    Mono ((PresheafOfModules.evaluation _ (op (specPoint t))).map twoHom) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  change ∀ x : Γ(Spec R, ⊤), x + x = 0 → x = 0
  intro x hx
  have h := congrArg (Scheme.ΓSpecIso R).hom.hom hx
  rw [map_add, map_zero, ← two_mul] at h
  have h0 := two_mul_eq_zero_of_flat t ht _ h
  have := congrArg (fun g : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => g.hom x)
    (Scheme.ΓSpecIso R).hom_inv_id
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, h0, map_zero,
    CommRingCat.hom_id, RingHom.id_apply] at this
  exact this.symm

/-- Model: on `Spec ℤ` (the point stack over `Spec ℤ`), the resolution `P_• = [O --2--> O]` of
`K = (O/(2))[0]`, with augmentation the quotient map `O → O/(2)` (not an identity) and
differential `2` (nonzero). At a flat chart `Spec R → Spec ℤ` it is a quasi-isomorphism because
`2` is a nonzerodivisor on the flat `ℤ`-algebra `R`; `P_0 = P_1 = O` are free of rank one.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 6.3.
Catalogue: ht-def-derived-tensor-product. -/
noncomputable def resolutionQuotTwo :
    LocallyFreeResolution ((ChainComplex.single₀ _).obj quotTwo) where
  complex := twoTermComplex
  π := twoTermπ
  quasiIso R s t ht := by
    refine quasiIso_of_twoTerm _ (fun n => (evalAt t).map_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n)))
      (fun n => (evalAt t).map_isZero (isZero_zero _)) ((evalAt t).map twoHom)
      (congrArg (evalAt t).map twoTermComplex_d_one_zero) ((evalAt t).map (cokernel.π twoHom))
      rfl
      (by erw [← (evalAt t).map_comp, cokernel.condition, (evalAt t).map_zero]; rfl) ?_
      (mono_evaluation_twoHom t ht) (Functor.map_epi (evalAt t) (cokernel.π twoHom))
    exact (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk twoHom (cokernel.π twoHom) (cokernel.condition _))
      (cokernelIsCokernel twoHom)).map (evalAt t)
  locallyFree
    | 0 => ⟨PUnit, fun _ => unitQC _,
        fun _ _ _ t _ => ⟨.equiv (valueAtUnitEquiv t), .of_equiv (valueAtUnitEquiv t)⟩,
        ⟨(coproductUniqueIso fun _ : PUnit => (unitQC specIntStack).toPresheafOfModules).symm⟩⟩
    | 1 => ⟨PUnit, fun _ => unitQC _,
        fun _ _ _ t _ => ⟨.equiv (valueAtUnitEquiv t), .of_equiv (valueAtUnitEquiv t)⟩,
        ⟨(coproductUniqueIso fun _ : PUnit => (unitQC specIntStack).toPresheafOfModules).symm⟩⟩
    | n + 2 => ⟨PEmpty, PEmpty.elim, fun i => i.elim,
        ⟨IsZero.iso (isZero_zero _)
          ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => i.elim))⟩⟩

/-- Test (derived, not underived): for the resolution `O --2--> O → O/(2)` on `Spec ℤ`, the
degree-`1` value of `O/(2) ⊗^L O/(2)` at the identity chart is `ℤ/2 ⊗ ℤ = ℤ/2 ≠ 0`. The underived
`E ⊗ K` is `0` in degree `1`, since `K_1 = 0`.
Catalogue: ht-def-derived-tensor-product. -/
theorem nontrivial_valueAt_derivedTensor_quotTwo_one :
    Nontrivial (valueAt ((resolutionQuotTwo.derivedTensor quotTwo).X 1)
      (pointStackPt (Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))))) := by
  let t := pointStackPt (Over.mk (𝟙 (Spec (CommRingCat.of ℤ))))
  let A := (specIntStack.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat).obj
    (op (specPoint t))
  let e : (evalAt t).obj (quotTwo ⊗ 𝟙_ _) ≅
      ModuleCat.of A (_ ⧸ LinearMap.range ((evalAt t).map twoHom).hom) :=
    (evalAt t).mapIso (ρ_ quotTwo) ≪≫ PreservesCokernel.iso (evalAt t) twoHom ≪≫
      ModuleCat.cokernelIsoRangeQuotient _
  have : Nontrivial (ModuleCat.of A (_ ⧸ LinearMap.range ((evalAt t).map twoHom).hom)) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun h => ?_
    obtain ⟨x, hx⟩ := (LinearMap.range_eq_top.1 h)
      (show (evalAt t).obj (structureModule specIntStack) from (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)))
    change x + x = (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)) at hx
    have key : ∀ y : Γ(Spec (CommRingCat.of ℤ), ⊤), y + y ≠ 1 := fun y hy => by
      have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom hy
      rw [map_add, map_one] at h2
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n + n = 1 := ⟨_, h2⟩
      omega
    exact key x hx
  exact e.toLinearEquiv.symm.injective.nontrivial

/-- On a chart of `Spec ℤ/4`, `4 = 0` in `O(U)`. -/
theorem four_eq_zero_affine
    (U : (pointStack (Spec (CommRingCat.of (ZMod 4)))).AffineOverᵒᵖ) :
    (4 : (pointStack (Spec (CommRingCat.of (ZMod 4)))).affineStructurePresheaf.obj U) = 0 := by
  have h : (4 : Γ(Spec (CommRingCat.of (ZMod 4)), ⊤)) = 0 := by
    rw [← map_ofNat (Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).inv.hom 4]
    convert map_zero (Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).inv.hom using 2
    decide
  exact (map_ofNat (Scheme.Γ.map U.unop.obj.base.hom.op).hom 4).symm.trans
    ((congrArg (Scheme.Γ.map U.unop.obj.base.hom.op).hom h).trans (map_zero _))

/-- The ideal `(2) ⊆ O` on the affines over `Spec ℤ/4`. -/
noncomputable def twoIdeal :
    (structureModule (pointStack (Spec (CommRingCat.of (ZMod 4))))).Submodule where
  obj U := Ideal.span {2}
  map {X Y} f := by
    let φ := (((pointStack (Spec (CommRingCat.of (ZMod 4)))).affineStructurePresheaf ⋙
      forget₂ CommRingCat RingCat).map f).hom
    let J : Ideal (((pointStack (Spec (CommRingCat.of (ZMod 4)))).affineStructurePresheaf ⋙
      forget₂ CommRingCat RingCat).obj X) := Ideal.span {2}
    have h : J.map φ = Ideal.span {2} := by
      rw [Ideal.map_span, Set.image_singleton, map_ofNat]
    intro x hx
    have hx' : φ x ∈ J.map φ := Ideal.mem_map_of_mem φ hx
    rw [h] at hx'
    exact hx'

/-- `O[0]` on any stack, resolved by itself (`π = id`; a fixed parameter below). -/
noncomputable def selfResolution (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}) :
    LocallyFreeResolution ((ChainComplex.single₀ _).obj (unitQC F).toPresheafOfModules) where
  complex := (ChainComplex.single₀ _).obj (unitQC F).toPresheafOfModules
  π := 𝟙 _
  quasiIso _ _ _ _ := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  locallyFree
    | 0 => ⟨PUnit, fun _ => unitQC F,
        fun _ _ _ t _ => ⟨.equiv (valueAtUnitEquiv t), .of_equiv (valueAtUnitEquiv t)⟩,
        ⟨HomologicalComplex.singleObjXSelf _ _ _ ≪≫
          (coproductUniqueIso fun _ : PUnit => (unitQC F).toPresheafOfModules).symm⟩⟩
    | n + 1 => ⟨PEmpty, PEmpty.elim, fun i => i.elim,
        ⟨IsZero.iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n))
          ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => i.elim))⟩⟩

/-- The map `O ⊗ P_• → lim_n (O/I^{n+1} ⊗ P_•)` induced by the quotient maps. -/
noncomputable def toDerivedCompletion {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K) (I : (structureModule F).Submodule) :
    P.derivedTensor (𝟙_ _) ⟶ P.derivedCompletion I :=
  limit.lift _ ⟨_, NatTrans.ofOpSequence (F := (Functor.const _).obj _)
    (fun n => (NatTrans.mapHomologicalComplex
      ((tensoringLeft _).map (cokernel.π (idealPow I (n + 1)).ι)) _).app P.complex)
    (fun n => by
      erw [Functor.ofOpSequence_map_homOfLE_succ]
      ext i : 1
      erw [Functor.const_obj_map, Category.id_comp, HomologicalComplex.comp_f]
      erw [← MonoidalCategory.comp_whiskerRight, cokernel.π_desc, Category.id_comp]
      rfl)⟩

/-- The `n`-th component of `toDerivedCompletion` is `O ⊗ P_• → O/I^{n+1} ⊗ P_•`. -/
theorem toDerivedCompletion_π {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}
    {K : ChainComplex (PresheafOfModules.{u} (F.affineStructurePresheaf ⋙ forget₂ _ RingCat)) ℕ}
    (P : LocallyFreeResolution K) (I : (structureModule F).Submodule) (n i : ℕ) :
    (toDerivedCompletion P I).f i ≫ (limit.π _ (op n) : P.derivedCompletion I ⟶ _).f i =
      cokernel.π (idealPow I (n + 1)).ι ▷ P.complex.X i := by
  erw [← HomologicalComplex.comp_f, toDerivedCompletion, limit.lift_π]
  rfl

/-- On `Spec ℤ/4`, `(2)² = (4) = 0`, so `O → O/(2)²` is an isomorphism. -/
theorem isIso_cokernel_π_idealPow_two : IsIso (cokernel.π (idealPow twoIdeal (1 + 1)).ι) := by
  apply cokernel.π_of_zero
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, hx⟩ := x
  revert x
  change ∀ x : ((pointStack (Spec (CommRingCat.of (ZMod 4)))).affineStructurePresheaf ⋙
      forget₂ CommRingCat RingCat).obj U, x ∈ (Ideal.span {2}) ^ (1 + 1) → x = 0
  intro x hx'
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have h4 := four_eq_zero_affine U
  rw [show (2 : ((pointStack (Spec (CommRingCat.of (ZMod 4)))).affineStructurePresheaf ⋙
      forget₂ CommRingCat RingCat).obj U) ^ (1 + 1) = 4 by norm_num]
  exact (congrArg (c * ·) h4).trans (mul_zero c)

/-- Test (limit, and the powers `I^n`): on `Spec ℤ/4`, along `I = (2)`, the degree-`0` value of
the derived completion of `O[0]` (resolved by itself) at the identity chart is
`lim_n ℤ/4 / (2)^{n+1} = ℤ/4`, which has an element not killed by `2`. The colimit over `ℕᵒᵖ` (the
`n = 0` term) and the tower of `O/I ⊗ P_•` both give `ℤ/2`, killed by `2`.
Catalogue: ht-def-derived-completion. -/
theorem exists_two_smul_ne_zero_derivedCompletion_zmod4 :
    ∃ x : valueAt ((LocallyFreeResolution.derivedCompletion
      (selfResolution (pointStack (Spec (CommRingCat.of (ZMod 4))))) twoIdeal).X 0)
      (pointStackPt (Over.mk (𝟙 (Spec (CommRingCat.of (ZMod 4)))))), 2 • x ≠ 0 := by
  let F4 := pointStack (Spec (CommRingCat.of (ZMod 4)))
  let P := selfResolution F4
  let t := pointStackPt (Over.mk (𝟙 (Spec (CommRingCat.of (ZMod 4)))))
  let G := PresheafOfModules.evaluation (F4.affineStructurePresheaf ⋙ forget₂ CommRingCat RingCat)
    (op (specPoint t))
  have inj : ∀ {A B} (φ : A ⟶ B) [IsIso φ], Function.Injective (G.map φ) := fun φ _ =>
    ((ConcreteCategory.isIso_iff_bijective (G.map φ)).1 inferInstance).1
  obtain ⟨one, hone⟩ : ∃ one : G.obj (unitQC F4).toPresheafOfModules, 2 • one ≠ 0 := by
    refine ⟨(1 : Γ(Spec (CommRingCat.of (ZMod 4)), ⊤)), fun h2 => ?_⟩
    have h2' : 2 • (1 : Γ(Spec (CommRingCat.of (ZMod 4)), ⊤)) = 0 := h2
    have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).hom.hom h2'
    rw [map_nsmul, map_one, map_zero] at h3
    exact absurd h3 (by decide)
  let o := G.map (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
    (unitQC F4).toPresheafOfModules).inv one
  have ho : 2 • o ≠ 0 := by
    intro h
    rw [← map_nsmul] at h
    exact hone (inj _ (h.trans (map_zero _).symm))
  have : IsIso (cokernel.π (idealPow twoIdeal (1 + 1)).ι) := isIso_cokernel_π_idealPow_two
  have hw : IsIso (cokernel.π (idealPow twoIdeal (1 + 1)).ι ▷ P.complex.X 0) := inferInstance
  refine ⟨G.map ((toDerivedCompletion P twoIdeal).f 0) (G.map (λ_ (P.complex.X 0)).inv o),
    fun h => ho ?_⟩
  have h' := congrArg (G.map ((limit.π _ (op 1) : P.derivedCompletion twoIdeal ⟶ _).f 0)) h
  erw [map_nsmul, map_zero, ← ConcreteCategory.comp_apply, ← G.map_comp, toDerivedCompletion_π,
    ← ConcreteCategory.comp_apply, ← G.map_comp, ← map_nsmul] at h'
  have hc : IsIso ((λ_ (P.complex.X 0)).inv ≫
      cokernel.π (idealPow twoIdeal (1 + 1)).ι ▷ P.complex.X 0) := IsIso.comp_isIso
  exact @inj _ _ _ hc _ _ (h'.trans (map_zero _).symm)

end CategoryTheory.Pseudofunctor.TorsionSanity
