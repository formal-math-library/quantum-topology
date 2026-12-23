import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Extension

/-!
# The product of sections of the outer determinants

For a sequence `E' → E → E''` whose Čech complexes over affine opens of the base are short exact,
and outer terms with resolutions near every point of the base, sections of `D(E')` and `D(E'')`
have a product in `D(E)`: the section whose value at an extension of resolutions is, up to the
sign of the extension, the product of the values at the outer resolutions.

## Main statements

* `AlgebraicGeometry.DetCohomology.IsProductSection`.
* `AlgebraicGeometry.DetCohomology.existsUnique_isProductSection`.
* `AlgebraicGeometry.DetCohomology.productPairing`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules}

/-- Restricting functions twice is restricting them once. -/
theorem resFun_resFun {V W W' : S.left.Opens} (h : W ≤ V) (h' : W' ≤ W) (r : Γ(S.left, V)) :
    resFun h' (resFun h r) = resFun (h'.trans h) r :=
  (ConcreteCategory.congr_hom
    (S.left.presheaf.map_comp (homOfLE h).op (homOfLE h').op) r).symm

variable {V W : S.left.affineOpens}

/-- Restricting a resolution to its own open changes nothing. -/
theorem Resolution.restrict_self (a : Resolution E V) : a.restrict le_rfl = a := by
  have e : ∀ r : Γ(S.left, V.1), resFun le_rfl r = r := fun r =>
    DFunLike.congr_fun (congrArg ConcreteCategory.hom (S.left.presheaf.map_id _)) r
  have e' : ∀ (U : X.Opens) (m : Γ(E, box f S U V.1)), resSec E (box_mono le_rfl le_rfl) m = m :=
    fun U m => DFunLike.congr_fun (congrArg ConcreteCategory.hom (E.presheaf.map_id _)) m
  refine Resolution.ext rfl rfl (heq_of_eq (Matrix.ext fun i j => e _))
    (heq_of_eq (funext fun i => funext fun U => e' _ _))
    (heq_of_eq (funext fun j => funext₂ fun U U' => e' _ _))

/-- The frame of a resolution is quasi-isomorphic on its open. -/
theorem Resolution.isQuasiIso_self (a : Resolution E V) : a.toFrame.IsQuasiIso := by
  have h := a.isQuasiIso V le_rfl
  rwa [show a.toFrame.restrict le_rfl = a.toFrame from
    congrArg Resolution.toFrame a.restrict_self] at h

/-- A resolution as a resolution of the Čech complex. -/
@[reducible] def Resolution.res (a : Resolution E V) : Res (cechDiff E V.1) :=
  a.isQuasiIso_self.res

/-- Transitions of resolutions restrict to transitions of the restrictions. -/
theorem resFun_transition (a b : Resolution E V) (h : W.1 ≤ V.1) :
    resFun h (transition a.res b.res) = transition (a.restrict h).res (b.restrict h).res := by
  cases subsingleton_or_nontrivial Γ(S.left, V.1)
  · have : Subsingleton Γ(S.left, W.1) := subsingleton_of_zero_eq_one (by
      rw [← map_zero (resFun h), ← map_one (resFun h), Subsingleton.elim (0 : Γ(S.left, V.1)) 1])
    exact Subsingleton.elim _ _
  · exact eq_transition_of_isTransition _ _
      ((isTransition_transition a.isQuasiIso_self b.isQuasiIso_self).restrict h)

/-- A section of the determinant line changes by transitions between resolutions. -/
theorem sections_apply {U : S.left.Opens} (ω : sections E U) (hV : V.1 ≤ U)
    (a b : Resolution E V) : ω.1 ⟨V, hV⟩ b = transition a.res b.res * ω.1 ⟨V, hV⟩ a :=
  eq_transition_mul _ _ fun δ hd => ω.2.2 V hV a b δ hd

variable {T : ShortComplex (Total f S).Modules}
  (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g))

/-- An extension of two resolutions as a resolution of the middle term. -/
def FrameExtension.resolution {a' : Resolution T.X₁ V} {a'' : Resolution T.X₃ V}
    (A : FrameExtension T a'.toFrame a''.toFrame) : Resolution T.X₂ V where
  toFrame := A.frame
  isQuasiIso W h := A.frame_restrict h ▸
    (A.restrict h).isQuasiIso (hT W) (a'.isQuasiIso W h) (a''.isQuasiIso W h)

/-- The restriction of an extension of resolutions is the extension of the restrictions. -/
theorem FrameExtension.resolution_restrict {a' : Resolution T.X₁ V} {a'' : Resolution T.X₃ V}
    (A : FrameExtension T a'.toFrame a''.toFrame) (h : W.1 ≤ V.1) :
    (A.resolution hT).restrict h =
      FrameExtension.resolution hT (a' := a'.restrict h) (a'' := a''.restrict h)
        (A.restrict h) := by
  simp only [FrameExtension.resolution, Resolution.restrict, Resolution.mk.injEq]
  exact (A.frame_restrict h).symm

variable {U : S.left.Opens} (ω' : sections T.X₁ U) (ω'' : sections T.X₃ U)

/-- `ω` is the product of `ω'` and `ω''`: at an extension of two resolutions its value is the
product of their values at these resolutions, with the sign of the extension. -/
def IsProductSection (ω : sections T.X₂ U) : Prop :=
  ∀ (V : S.left.affineOpens) (hV : V.1 ≤ U) (a' : Resolution T.X₁ V) (a'' : Resolution T.X₃ V)
    (A : FrameExtension T a'.toFrame a''.toFrame),
    ω.1 ⟨V, hV⟩ (A.resolution hT) =
      extensionSign a'.toFrame a''.toFrame * (ω'.1 ⟨V, hV⟩ a' * ω''.1 ⟨V, hV⟩ a'')

/-- The value that an extension of resolutions prescribes at a resolution of the middle term. -/
def productValue (hV : V.1 ≤ U) {a' : Resolution T.X₁ V} {a'' : Resolution T.X₃ V}
    (A : FrameExtension T a'.toFrame a''.toFrame) (a : Resolution T.X₂ V) : Γ(S.left, V.1) :=
  transition (A.resolution hT).res a.res *
    (extensionSign a'.toFrame a''.toFrame * (ω'.1 ⟨V, hV⟩ a' * ω''.1 ⟨V, hV⟩ a''))

/-- The prescribed value does not depend on the extension or the outer resolutions. -/
theorem productValue_eq (hV : V.1 ≤ U) {a' b' : Resolution T.X₁ V} {a'' b'' : Resolution T.X₃ V}
    (A : FrameExtension T a'.toFrame a''.toFrame) (B : FrameExtension T b'.toFrame b''.toFrame)
    (a : Resolution T.X₂ V) :
    productValue hT ω' ω'' hV A a = productValue hT ω' ω'' hV B a := by
  have h := A.transition_eq B (hT V) a'.isQuasiIso_self a''.isQuasiIso_self b'.isQuasiIso_self
    b''.isQuasiIso_self
  have hs := extensionSign_mul_self b'.toFrame b''.toFrame
  rw [productValue, productValue, sections_apply ω' hV a' b', sections_apply ω'' hV a'' b'',
    ← transition_mul (A.resolution hT).res (B.resolution hT).res a.res]
  set s := extensionSign a'.toFrame a''.toFrame
  set t := extensionSign b'.toFrame b''.toFrame
  change _ * _ * _ = _ * (t * (transition a'.res b'.res * _ * (transition a''.res b''.res * _)))
  replace h : s * t * transition (A.resolution hT).res (B.resolution hT).res =
    transition a'.res b'.res * transition a''.res b''.res := h
  linear_combination (-(transition (A.resolution hT).res (B.resolution hT).res *
      transition (B.resolution hT).res a.res * s * ω'.1 ⟨V, hV⟩ a' * ω''.1 ⟨V, hV⟩ a'')) * hs +
    (transition (B.resolution hT).res a.res * t * ω'.1 ⟨V, hV⟩ a' * ω''.1 ⟨V, hV⟩ a'') * h

/-- The prescribed values are compatible with restriction. -/
theorem resFun_productValue (hV : V.1 ≤ U) {a' : Resolution T.X₁ V} {a'' : Resolution T.X₃ V}
    (A : FrameExtension T a'.toFrame a''.toFrame) (a : Resolution T.X₂ V) (h : W.1 ≤ V.1) :
    resFun h (productValue hT ω' ω'' hV A a) =
      productValue hT ω' ω'' (h.trans hV) (a' := a'.restrict h) (a'' := a''.restrict h)
        (A.restrict h) (a.restrict h) := by
  rw [productValue, map_mul, map_mul, map_mul, resFun_transition, resFun_extensionSign,
    ω'.2.1 V W hV h, ω''.2.1 V W hV h]
  simp only [A.resolution_restrict hT h]
  rfl

variable (h' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₁ V))
  (h'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₃ V))

include hT h' h'' in
/-- The affine opens with extensions of resolutions cover every open. -/
theorem exists_frameExtension_nhds (O : S.left.Opens) {x : S.left} (hx : x ∈ O) :
    ∃ W : S.left.affineOpens, x ∈ W.1 ∧ W.1 ≤ O ∧
      ∃ (a' : Resolution T.X₁ W) (a'' : Resolution T.X₃ W),
        Nonempty (FrameExtension T a'.toFrame a''.toFrame) := by
  obtain ⟨V', hV', ⟨b'⟩⟩ := h' x
  obtain ⟨V'', hV'', ⟨b''⟩⟩ := h'' x
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show x ∈ O ⊓ (V'.1 ⊓ V''.1) from ⟨hx, hV', hV''⟩)
  let W₀ : S.left.affineOpens := ⟨W, hW⟩
  have hle' : W₀.1 ≤ V'.1 := hle.trans (inf_le_right.trans inf_le_left)
  have hle'' : W₀.1 ≤ V''.1 := hle.trans (inf_le_right.trans inf_le_right)
  exact ⟨W₀, hxW, hle.trans inf_le_left, b'.restrict hle', b''.restrict hle'',
    exists_frameExtension (hT W₀) (b'.restrict hle').isQuasiIso_self
      (b''.restrict hle'').isQuasiIso_self⟩

include h' h'' in
/-- The product of two sections exists and is unique. -/
theorem existsUnique_isProductSection : ∃! ω, IsProductSection hT ω' ω'' ω := by
  let O : TopCat.Sheaf CommRingCat.{u} S.left := ⟨S.left.presheaf, S.left.IsSheaf⟩
  let Idx (V : S.left.Opens) := {W : S.left.affineOpens // W.1 ≤ V ∧
    ∃ (a' : Resolution T.X₁ W) (a'' : Resolution T.X₃ W),
      Nonempty (FrameExtension T a'.toFrame a''.toFrame)}
  have cover : ∀ V : S.left.Opens, V ≤ ⨆ p : Idx V, p.1.1 := fun V x hx => by
    obtain ⟨W, hxW, hW, h⟩ := exists_frameExtension_nhds hT h' h'' V hx
    exact Opens.mem_iSup.2 ⟨⟨W, hW, h⟩, hxW⟩
  have local_eq : ∀ (V : S.left.Opens) (x y : Γ(S.left, V)),
      (∀ p : Idx V, resFun p.2.1 x = resFun p.2.1 y) → x = y := fun V x y h =>
    O.eq_of_locally_eq' (fun p : Idx V => p.1.1) V (fun p => homOfLE p.2.1) (cover V) x y h
  have glue : ∀ (V : {V : S.left.affineOpens // V.1 ≤ U}) (a : Resolution T.X₂ V.1),
      ∃ g : Γ(S.left, V.1.1), ∀ (W : S.left.affineOpens) (h : W.1 ≤ V.1.1)
        (a' : Resolution T.X₁ W) (a'' : Resolution T.X₃ W)
        (A : FrameExtension T a'.toFrame a''.toFrame),
        resFun h g = productValue hT ω' ω'' (h.trans V.2) A (a.restrict h) := by
    intro V a
    choose b' b'' hB using fun p : Idx V.1.1 => p.2.2
    choose B _ using fun p => exists_true_iff_nonempty.2 (hB p)
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun p : Idx V.1.1 => p.1.1) V.1.1
      (fun p => homOfLE p.2.1) (cover _)
      (fun p => productValue hT ω' ω'' (p.2.1.trans V.2) (B p) (a.restrict p.2.1)) (by
        intro p q
        refine local_eq _ _ _ fun W => ?_
        have hp : W.1.1 ≤ p.1.1 := W.2.1.trans inf_le_left
        have hq : W.1.1 ≤ q.1.1 := W.2.1.trans inf_le_right
        refine (resFun_resFun (inf_le_left : p.1.1 ⊓ q.1.1 ≤ p.1.1) W.2.1 _).trans ?_
        refine Eq.trans ?_ (resFun_resFun (inf_le_right : p.1.1 ⊓ q.1.1 ≤ q.1.1) W.2.1 _).symm
        rw [resFun_productValue hT ω' ω'' _ (B p) _ hp,
          resFun_productValue hT ω' ω'' _ (B q) _ hq, Resolution.restrict_restrict,
          Resolution.restrict_restrict]
        exact productValue_eq hT ω' ω'' _ _ _ _)
    refine ⟨g, fun W h a' a'' A => local_eq _ _ _ fun p => ?_⟩
    have hp := hg ⟨p.1, p.2.1.trans h, p.2.2⟩
    rw [resFun_resFun, resFun_productValue hT ω' ω'' _ A _ p.2.1, Resolution.restrict_restrict]
    exact hp.trans (productValue_eq hT ω' ω'' _ _ _ _)
  choose g hg using glue
  have hsec : IsSection T.X₂ g := by
    refine ⟨fun V W hV h a => local_eq _ _ _ fun p => ?_, fun V hV a b δ hd =>
      local_eq _ _ _ fun p => ?_⟩ <;>
    obtain ⟨a', a'', ⟨A⟩⟩ := p.2.2
    · rw [resFun_resFun, hg ⟨V, hV⟩ a p.1 (p.2.1.trans h) a' a'' A,
        hg ⟨W, h.trans hV⟩ (a.restrict h) p.1 p.2.1 a' a'' A, Resolution.restrict_restrict]
    · rw [map_mul, hg ⟨V, hV⟩ a p.1 p.2.1 a' a'' A, hg ⟨V, hV⟩ b p.1 p.2.1 a' a'' A,
        eq_transition_of_isTransition (a.restrict p.2.1).isQuasiIso_self
          (b.restrict p.2.1).isQuasiIso_self (hd.restrict p.2.1), productValue, productValue,
        ← transition_mul (A.resolution hT).res (a.restrict p.2.1).res (b.restrict p.2.1).res]
      ring
  refine ⟨⟨g, hsec⟩, fun V hV a' a'' A => ?_, fun η hη => Subtype.ext (funext₂ fun V a => ?_)⟩
  · have h := hg ⟨V, hV⟩ (A.resolution hT) V le_rfl a' a'' A
    rw [Resolution.restrict_self, productValue, transition_self, one_mul] at h
    refine Eq.trans ?_ h
    exact (DFunLike.congr_fun (congrArg ConcreteCategory.hom (S.left.presheaf.map_id _)) _).symm
  · refine local_eq _ _ _ fun p => ?_
    obtain ⟨a', a'', ⟨A⟩⟩ := p.2.2
    rw [η.2.1 V.1 p.1 V.2 p.2.1 a, hg V a p.1 p.2.1 a' a'' A,
      sections_apply η (p.2.1.trans V.2) (A.resolution hT) (a.restrict p.2.1), hη _ _ a' a'' A]
    rfl

section

variable {hT} {ω' ω''} {η' η : sections T.X₁ U} {η'' : sections T.X₃ U} {ω ζ : sections T.X₂ U}

/-- Products are additive in the first factor. -/
theorem IsProductSection.add_left (h₁ : IsProductSection hT η' ω'' ω)
    (h₂ : IsProductSection hT η ω'' ζ) : IsProductSection hT (η' + η) ω'' (ω + ζ) :=
  fun V hV a' a'' A => by
    show ω.1 _ _ + ζ.1 _ _ = _ * ((η'.1 _ _ + η.1 _ _) * _)
    rw [h₁ V hV a' a'' A, h₂ V hV a' a'' A]
    ring

/-- Products are additive in the second factor. -/
theorem IsProductSection.add_right (h₁ : IsProductSection hT ω' ω'' ω)
    (h₂ : IsProductSection hT ω' η'' ζ) : IsProductSection hT ω' (ω'' + η'') (ω + ζ) :=
  fun V hV a' a'' A => by
    show ω.1 _ _ + ζ.1 _ _ = _ * (_ * (ω''.1 _ _ + η''.1 _ _))
    rw [h₁ V hV a' a'' A, h₂ V hV a' a'' A]
    ring

/-- Functions come out of the first factor of a product. -/
theorem IsProductSection.smul_left (h : IsProductSection hT ω' ω'' ω) (r : Γ(S.left, U)) :
    IsProductSection hT (r • ω') ω'' (r • ω) :=
  fun V hV a' a'' A => by
    rw [smul_apply, smul_apply, h V hV a' a'' A]
    ring

/-- Functions come out of the second factor of a product. -/
theorem IsProductSection.smul_right (h : IsProductSection hT ω' ω'' ω) (r : Γ(S.left, U)) :
    IsProductSection hT ω' (r • ω'') (r • ω) :=
  fun V hV a' a'' A => by
    rw [smul_apply, smul_apply, h V hV a' a'' A]
    ring

/-- Products restrict to products. -/
theorem IsProductSection.restrict (h : IsProductSection hT ω' ω'' ω) {U' : S.left.Opens}
    (hU : U' ≤ U) : IsProductSection hT (restrictSections hU ω')
      (restrictSections hU ω'') (restrictSections hU ω) :=
  fun V hV a' a'' A => h V (hV.trans hU) a' a'' A

end

variable (U) in
/-- The product of sections of the determinants of the outer terms, as a bilinear map. -/
def productPairing : sections T.X₁ U →ₗ[Γ(S.left, U)]
    sections T.X₃ U →ₗ[Γ(S.left, U)] sections T.X₂ U :=
  LinearMap.mk₂ _ (fun ω' ω'' => (existsUnique_isProductSection hT ω' ω'' h' h'').choose)
    (fun ω' η' ω'' => ((existsUnique_isProductSection hT (ω' + η') ω'' h' h'').choose_spec.2 _
      ((existsUnique_isProductSection hT ω' ω'' h' h'').choose_spec.1.add_left
        (existsUnique_isProductSection hT η' ω'' h' h'').choose_spec.1)).symm)
    (fun r ω' ω'' => ((existsUnique_isProductSection hT (r • ω') ω'' h' h'').choose_spec.2 _
      ((existsUnique_isProductSection hT ω' ω'' h' h'').choose_spec.1.smul_left r)).symm)
    (fun ω' ω'' η'' => ((existsUnique_isProductSection hT ω' (ω'' + η'') h' h'').choose_spec.2 _
      ((existsUnique_isProductSection hT ω' ω'' h' h'').choose_spec.1.add_right
        (existsUnique_isProductSection hT ω' η'' h' h'').choose_spec.1)).symm)
    (fun r ω' ω'' => ((existsUnique_isProductSection hT ω' (r • ω'') h' h'').choose_spec.2 _
      ((existsUnique_isProductSection hT ω' ω'' h' h'').choose_spec.1.smul_right r)).symm)

/-- The pairing gives the product of two sections. -/
theorem isProductSection_productPairing :
    IsProductSection hT ω' ω'' (productPairing hT U h' h'' ω' ω'') :=
  (existsUnique_isProductSection hT ω' ω'' h' h'').choose_spec.1

/-- The pairing is the only product of two sections. -/
theorem IsProductSection.eq_productPairing {ω : sections T.X₂ U}
    (h : IsProductSection hT ω' ω'' ω) : ω = productPairing hT U h' h'' ω' ω'' :=
  (existsUnique_isProductSection hT ω' ω'' h' h'').choose_spec.2 _ h

/-- The pairing commutes with restriction. -/
theorem restrictSections_productPairing {U' : S.left.Opens} (hU : U' ≤ U) :
    restrictSections hU (productPairing hT U h' h'' ω' ω'') =
      productPairing hT U' h' h'' (restrictSections hU ω') (restrictSections hU ω'') :=
  ((isProductSection_productPairing hT ω' ω'' h' h'').restrict hU).eq_productPairing hT _ _ h' h''

end AlgebraicGeometry.DetCohomology
