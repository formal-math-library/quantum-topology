import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackSection

/-!
# Maps of determinant lines given by a rule on pairs of resolutions

A rule giving a unit for a resolution of `E` and one of `E'` over the same affine open, compatible
with restriction and with transitions, identifies `D(E')` with `D(E)` when resolutions exist near
every point: the value at `a` of the image of `ω` is the unit of `(a, b)` times `ω b`. Such
identifications are natural in isomorphisms and in change of base as soon as the rules are.

## Main statements

* `AlgebraicGeometry.DetCohomology.DetKernel`, `DetKernel.iso`.
* `AlgebraicGeometry.DetCohomology.DetKernel.hom_natural`.
* `AlgebraicGeometry.DetCohomology.DetKernel.IsTransferSection.pullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E E' E₂ E₂' : (Total f S).Modules}

/-- Mapping a resolution by an isomorphism and back changes nothing. -/
theorem Resolution.map_map_symm (e : E ≅ E') {V : S.left.affineOpens} (a : Resolution E V) :
    (a.map e).map e.symm = a := by
  refine Resolution.ext rfl rfl HEq.rfl (heq_of_eq (funext fun i => ?_))
    (heq_of_eq (funext fun j => ?_))
  · exact mapCochain₀_hom_inv e.symm (a.gen₀ i)
  · exact mapCochain₁_hom_inv e.symm (a.gen₁ j)

/-- A rule on pairs of resolutions that identifies the determinant lines of `E'` and `E`. -/
structure DetKernel (E E' : (Total f S).Modules) where
  /-- The value of the rule. -/
  val : ∀ {V : S.left.affineOpens}, Resolution E V → Resolution E' V → Γ(S.left, V.1)
  isUnit : ∀ {V : S.left.affineOpens} (a : Resolution E V) (b : Resolution E' V),
    IsUnit (val a b)
  transition_eq : ∀ {V : S.left.affineOpens} (a a₂ : Resolution E V) (b b₂ : Resolution E' V),
    transition a.res a₂.res * val a b = transition b.res b₂.res * val a₂ b₂
  resFun_val : ∀ {V W : S.left.affineOpens} (a : Resolution E V) (b : Resolution E' V)
    (h : W.1 ≤ V.1), resFun h (val a b) = val (a.restrict h) (b.restrict h)

namespace DetKernel

variable (K : DetKernel E E') {U : S.left.Opens}

/-- `η` is the image of `ω` under the identification given by the rule. -/
def IsTransferSection (ω : sections E' U) (η : sections E U) : Prop :=
  ∀ (V : S.left.affineOpens) (hV : V.1 ≤ U) (a : Resolution E V) (b : Resolution E' V),
    η.1 ⟨V, hV⟩ a = K.val a b * ω.1 ⟨V, hV⟩ b

/-- The value prescribed at one pair of resolutions determines that at every other. -/
theorem val_mul_apply (ω : sections E' U) {V : S.left.affineOpens} (hV : V.1 ≤ U)
    (a a₂ : Resolution E V) (b b₂ : Resolution E' V) :
    transition a.res a₂.res * (K.val a b * ω.1 ⟨V, hV⟩ b) = K.val a₂ b₂ * ω.1 ⟨V, hV⟩ b₂ := by
  rw [sections_apply ω hV b b₂, ← mul_assoc, K.transition_eq a a₂ b b₂]
  ring

/-- The inverse rule. -/
def symm : DetKernel E' E where
  val b a := ↑(K.isUnit a b).unit⁻¹
  isUnit b a := Units.isUnit _
  transition_eq b b₂ a a₂ := by
    refine (K.isUnit a b).mul_left_cancel ((K.isUnit a₂ b₂).mul_left_cancel ?_)
    have h₁ := (K.isUnit a b).mul_val_inv
    have h₂ := (K.isUnit a₂ b₂).mul_val_inv
    linear_combination (K.val a₂ b₂ * transition b.res b₂.res) * h₁ -
      (K.val a b * transition a.res a₂.res) * h₂ - K.transition_eq a a₂ b b₂
  resFun_val {V W} b a h := by
    refine (K.isUnit (a.restrict h) (b.restrict h)).mul_left_cancel ?_
    rw [IsUnit.mul_val_inv, ← K.resFun_val, ← map_mul, IsUnit.mul_val_inv, map_one]

theorem symm_val_mul {V : S.left.affineOpens} (a : Resolution E V) (b : Resolution E' V) :
    K.symm.val b a * K.val a b = 1 :=
  (K.isUnit a b).val_inv_mul

/-- If near every point a prescribed value holds at one pair of resolutions, it holds at all. -/
theorem isTransferSection_of_locally {ω : sections E' U} {η : sections E U}
    (h : ∀ (O : S.left.Opens), O ≤ U → ∀ x ∈ O, ∃ (W : S.left.affineOpens) (hW : W.1 ≤ U),
      x ∈ W.1 ∧ W.1 ≤ O ∧ ∃ (a : Resolution E W) (b : Resolution E' W),
        η.1 ⟨W, hW⟩ a = K.val a b * ω.1 ⟨W, hW⟩ b) :
    K.IsTransferSection ω η := by
  intro V hV a b
  choose W hWU hxW hWV a' b' hab using fun x : V.1 => h V.1 hV x.1 x.2
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨S.left.presheaf, S.left.IsSheaf⟩ (fun x => (W x).1) V.1
    (fun x => homOfLE (hWV x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) _ _
    fun x => ?_
  show resFun (hWV x) _ = resFun (hWV x) _
  rw [η.2.1 V (W x) hV (hWV x), map_mul, K.resFun_val, ω.2.1 V (W x) hV (hWV x),
    sections_apply η (hWU x) (a' x), hab x]
  exact K.val_mul_apply ω (hWU x) _ _ _ _

variable (hE' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E' V))

include hE' in
/-- The image of a section exists and is unique. -/
theorem existsUnique_isTransferSection (ω : sections E' U) :
    ∃! η, K.IsTransferSection ω η := by
  let O : TopCat.Sheaf CommRingCat.{u} S.left := ⟨S.left.presheaf, S.left.IsSheaf⟩
  let Idx (V : S.left.Opens) := {W : S.left.affineOpens // W.1 ≤ V ∧ Nonempty (Resolution E' W)}
  have cover : ∀ V : S.left.Opens, V ≤ ⨆ p : Idx V, p.1.1 := fun V x hx => by
    obtain ⟨V', hV', ⟨b⟩⟩ := hE' x
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (show x ∈ V ⊓ V'.1 from ⟨hx, hV'⟩)
    exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hle.trans inf_le_left,
      ⟨b.restrict (hle.trans inf_le_right)⟩⟩, hxW⟩
  have local_eq : ∀ (V : S.left.Opens) (x y : Γ(S.left, V)),
      (∀ p : Idx V, resFun p.2.1 x = resFun p.2.1 y) → x = y := fun V x y h =>
    O.eq_of_locally_eq' (fun p : Idx V => p.1.1) V (fun p => homOfLE p.2.1) (cover V) x y h
  have indep : ∀ {W : S.left.affineOpens} (hW : W.1 ≤ U) (a : Resolution E W)
      (b b₂ : Resolution E' W),
      K.val a b * ω.1 ⟨W, hW⟩ b = K.val a b₂ * ω.1 ⟨W, hW⟩ b₂ := fun hW a b b₂ => by
    rw [← K.val_mul_apply ω hW a a b b₂, transition_self, one_mul]
  have glue : ∀ (V : {V : S.left.affineOpens // V.1 ≤ U}) (a : Resolution E V.1),
      ∃ g : Γ(S.left, V.1.1), ∀ (W : S.left.affineOpens) (h : W.1 ≤ V.1.1)
        (b : Resolution E' W),
        resFun h g = K.val (a.restrict h) b * ω.1 ⟨W, h.trans V.2⟩ b := by
    intro V a
    let b := fun p : Idx V.1.1 => p.2.2.some
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun p : Idx V.1.1 => p.1.1) V.1.1
      (fun p => homOfLE p.2.1) (cover _)
      (fun p => K.val (a.restrict p.2.1) (b p) * ω.1 ⟨p.1, p.2.1.trans V.2⟩ (b p)) (by
        intro p q
        refine local_eq _ _ _ fun W => ?_
        have hp : W.1.1 ≤ p.1.1 := W.2.1.trans inf_le_left
        have hq : W.1.1 ≤ q.1.1 := W.2.1.trans inf_le_right
        refine (resFun_resFun (inf_le_left : p.1.1 ⊓ q.1.1 ≤ p.1.1) W.2.1 _).trans ?_
        refine Eq.trans ?_ (resFun_resFun (inf_le_right : p.1.1 ⊓ q.1.1 ≤ q.1.1) W.2.1 _).symm
        rw [map_mul, map_mul, K.resFun_val, K.resFun_val, ω.2.1 p.1 W.1 _ hp,
          ω.2.1 q.1 W.1 _ hq, Resolution.restrict_restrict, Resolution.restrict_restrict]
        exact indep _ _ _ _)
    refine ⟨g, fun W h c => local_eq _ _ _ fun p => ?_⟩
    have hp := hg ⟨p.1, p.2.1.trans h, p.2.2⟩
    rw [resFun_resFun, map_mul, K.resFun_val, ω.2.1 W p.1 _ p.2.1, Resolution.restrict_restrict]
    exact hp.trans (indep _ _ _ _)
  choose g hg using glue
  have hsec : IsSection E g := by
    refine ⟨fun V W hV h a => local_eq _ _ _ fun p => ?_, fun V hV a a₂ δ hd =>
      local_eq _ _ _ fun p => ?_⟩ <;>
    obtain ⟨b⟩ := p.2.2
    · rw [resFun_resFun, hg ⟨V, hV⟩ a p.1 (p.2.1.trans h) b,
        hg ⟨W, h.trans hV⟩ (a.restrict h) p.1 p.2.1 b, Resolution.restrict_restrict]
    · rw [map_mul, hg ⟨V, hV⟩ a p.1 p.2.1 b, hg ⟨V, hV⟩ a₂ p.1 p.2.1 b,
        eq_transition_of_isTransition (a.restrict p.2.1).isQuasiIso_self
          (a₂.restrict p.2.1).isQuasiIso_self (hd.restrict p.2.1)]
      exact (K.val_mul_apply ω _ _ _ b b).symm
  refine ⟨⟨g, hsec⟩, fun V hV a b => ?_, fun η hη => Subtype.ext (funext₂ fun V a => ?_)⟩
  · have h := hg ⟨V, hV⟩ a V le_rfl b
    rw [Resolution.restrict_self] at h
    refine Eq.trans ?_ h
    exact (DFunLike.congr_fun (congrArg ConcreteCategory.hom (S.left.presheaf.map_id _)) _).symm
  · refine local_eq _ _ _ fun p => ?_
    obtain ⟨b⟩ := p.2.2
    rw [η.2.1 V.1 p.1 V.2 p.2.1 a, hg V a p.1 p.2.1 b]
    exact hη _ _ _ _

variable (U) in
/-- The identification on sections, as a linear map. -/
def transfer : sections E' U →ₗ[Γ(S.left, U)] sections E U where
  toFun ω := (K.existsUnique_isTransferSection hE' ω).choose
  map_add' ω ω₂ :=
    (((K.existsUnique_isTransferSection hE' (ω + ω₂)).choose_spec.2 _ fun V hV a b => by
      show ((K.existsUnique_isTransferSection hE' ω).choose).1 ⟨V, hV⟩ a +
          ((K.existsUnique_isTransferSection hE' ω₂).choose).1 ⟨V, hV⟩ a =
        K.val a b * (ω.1 ⟨V, hV⟩ b + ω₂.1 ⟨V, hV⟩ b)
      rw [(K.existsUnique_isTransferSection hE' ω).choose_spec.1 V hV a b,
        (K.existsUnique_isTransferSection hE' ω₂).choose_spec.1 V hV a b, mul_add])).symm
  map_smul' r ω :=
    (((K.existsUnique_isTransferSection hE' (r • ω)).choose_spec.2 _ fun V hV a b => by
      rw [RingHom.id_apply, smul_apply, smul_apply,
        (K.existsUnique_isTransferSection hE' ω).choose_spec.1 V hV a b]
      ring)).symm

/-- The identification gives images of sections. -/
theorem isTransferSection_transfer (ω : sections E' U) :
    K.IsTransferSection ω (K.transfer U hE' ω) :=
  (K.existsUnique_isTransferSection hE' ω).choose_spec.1

/-- An image of a section is the image. -/
theorem IsTransferSection.eq_transfer {ω : sections E' U} {η : sections E U}
    (h : K.IsTransferSection ω η) : η = K.transfer U hE' ω :=
  (K.existsUnique_isTransferSection hE' ω).choose_spec.2 _ h

/-- The identification commutes with restriction. -/
theorem restrictSections_transfer {U' : S.left.Opens} (h : U' ≤ U) (ω : sections E' U) :
    restrictSections h (K.transfer U hE' ω) = K.transfer U' hE' (restrictSections h ω) :=
  IsTransferSection.eq_transfer K hE' fun V hV a b =>
    K.isTransferSection_transfer hE' ω V (hV.trans h) a b

/-- The map `D(E') → D(E)` given by the rule. -/
def hom : detCohomology f S E' ⟶ detCohomology f S E :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (presheafOfModules E').obj U) (Y := (presheafOfModules E).obj U)
      (K.transfer U.unop hE')
     naturality := fun i => ModuleCat.hom_ext <| LinearMap.ext fun ω =>
      (K.restrictSections_transfer hE' i.unop.le ω).symm }⟩

variable (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))

/-- The inverse rule gives the inverse on sections. -/
theorem transfer_symm_transfer (ω : sections E' U) :
    K.symm.transfer U hE (K.transfer U hE' ω) = ω := by
  refine (IsTransferSection.eq_transfer K.symm hE fun V hV b a => ?_).symm
  rw [K.isTransferSection_transfer hE' ω V hV a b, ← mul_assoc, K.symm_val_mul, one_mul]

/-- The image of the image under the inverse rule is the section itself. -/
theorem transfer_transfer_symm (η : sections E U) :
    K.transfer U hE' (K.symm.transfer U hE η) = η := by
  refine (IsTransferSection.eq_transfer K hE' fun V hV a b => ?_).symm
  rw [K.symm.isTransferSection_transfer hE η V hV b a, ← mul_assoc, mul_comm (K.val a b),
    K.symm_val_mul, one_mul]

/-- The isomorphism `D(E') ≅ D(E)` given by the rule. -/
def iso : detCohomology f S E' ≅ detCohomology f S E where
  hom := K.hom hE'
  inv := K.symm.hom hE
  hom_inv_id := Scheme.Modules.hom_ext _ _ fun U => by
    ext ω
    exact K.transfer_symm_transfer hE' hE (U := U) ω
  inv_hom_id := Scheme.Modules.hom_ext _ _ fun U => by
    ext η
    exact K.transfer_transfer_symm hE' hE (U := U) η

/-- The identifications are natural in isomorphisms as soon as the rules are. -/
theorem hom_natural (e : E ≅ E₂) (e' : E₂' ≅ E') (K₂ : DetKernel E₂ E₂')
    (hE₂' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E₂' V))
    (hK : ∀ {V : S.left.affineOpens} (a : Resolution E₂ V) (b : Resolution E₂' V),
      K₂.val a b = K.val (a.map e.symm) (b.map e')) :
    detCohomologyMap e' ≫ K.hom hE' ≫ detCohomologyMap e = K₂.hom hE₂' := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext ω
  refine IsTransferSection.eq_transfer K₂ hE₂' (U := U)
    (η := mapSections e U (K.transfer U hE' (mapSections e' U ω))) fun V hV a b => ?_
  show (K.transfer U hE' (mapSections e' U ω)).1 ⟨V, hV⟩ (a.map e.symm) = _
  rw [K.isTransferSection_transfer hE' _ V hV (a.map e.symm) (b.map e'), ← hK]
  show _ * (show sections E₂' U from ω).1 ⟨V, hV⟩ ((b.map e').map e'.symm) = _
  rw [Resolution.map_map_symm]

section Pullback

variable {K} {φ : S' ⟶ S} {F : (Total f S').Modules}
  (e : (Scheme.Modules.pullback (totalMap f φ)).obj E' ≅ F)
  {K' : DetKernel ((Scheme.Modules.pullback (totalMap f φ)).obj E) F}

/-- The identifications commute with change of base as soon as the rules do. -/
theorem IsTransferSection.pullback {ω : sections E' U} {η : sections E U}
    (h : K.IsTransferSection ω η)
    {ω₁ : sections ((Scheme.Modules.pullback (totalMap f φ)).obj E') (φ.left ⁻¹ᵁ U)}
    {η₁ : sections ((Scheme.Modules.pullback (totalMap f φ)).obj E) (φ.left ⁻¹ᵁ U)}
    (hω : IsPullbackSection φ ω ω₁) (hη : IsPullbackSection φ η η₁)
    (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))
    (hE' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E' V))
    (hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
    (hp' : ∀ (V : S.left.affineOpens) (b : Resolution E' V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (b.toFrame.pullback φ h).IsQuasiIso)
    (hK : ∀ {V : S.left.affineOpens} (a : Resolution E V) (b : Resolution E' V)
      (V' : S'.left.affineOpens) (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1),
      K'.val (a.pullback φ (hp V a) V' h) ((b.pullback φ (hp' V b) V' h).map e) =
        φ.left.appLE V.1 V'.1 h (K.val a b)) :
    K'.IsTransferSection (mapSections e _ ω₁) η₁ := by
  refine K'.isTransferSection_of_locally fun O hO x hx => ?_
  obtain ⟨W, V, hxW, hW, hV, hle, ⟨a⟩⟩ := exists_resolution_nhds_map φ hE O hx (U := U) (hO hx)
  obtain ⟨V₂, hV₂, ⟨b⟩⟩ := hE' (φ.left x)
  obtain ⟨V₃, hV₃, hxV₃, hle₃⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show φ.left x ∈ V.1 ⊓ V₂.1 from ⟨hle hxW, hV₂⟩)
  obtain ⟨W₃, hW₃, hxW₃, hle'⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
    (show x ∈ W.1 ⊓ φ.left ⁻¹ᵁ V₃ from ⟨hxW, hxV₃⟩)
  let V₀ : S.left.affineOpens := ⟨V₃, hV₃⟩
  let W₀ : S'.left.affineOpens := ⟨W₃, hW₃⟩
  have hVU : V₀.1 ≤ U := (hle₃.trans inf_le_left).trans hV
  have hWV : W₀.1 ≤ φ.left ⁻¹ᵁ V₀.1 := hle'.trans inf_le_right
  let a₀ : Resolution E V₀ := a.restrict (hle₃.trans inf_le_left)
  let b₀ : Resolution E' V₀ := b.restrict (hle₃.trans inf_le_right)
  refine ⟨W₀, (hle'.trans inf_le_left).trans (hW.trans hO), hxW₃,
    (hle'.trans inf_le_left).trans hW, a₀.pullback φ (hp V₀ a₀) W₀ hWV,
    (b₀.pullback φ (hp' V₀ b₀) W₀ hWV).map e, ?_⟩
  rw [hη.apply φ hVU hWV a₀ _ rfl, h V₀ hVU a₀ b₀, map_mul, hK a₀ b₀ W₀ hWV]
  refine congrArg (_ * ·) ?_
  show _ = ω₁.1 ⟨W₀, hWV.trans (φ.left.preimage_mono hVU)⟩
    (((b₀.pullback φ (hp' V₀ b₀) W₀ hWV).map e).map e.symm)
  rw [Resolution.map_map_symm]
  exact (hω.apply φ hVU hWV b₀ _ rfl).symm

end Pullback

end DetKernel

end AlgebraicGeometry.DetCohomology

end
