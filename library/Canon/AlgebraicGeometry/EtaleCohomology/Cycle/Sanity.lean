import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Opposite TopologicalSpace Order
open scoped TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.Scheme.CycleSanity

section LocallyConstantSheaf

variable {X : Scheme.{u}} (A : Type u) [AddCommGroup A]

/-- The presheaf `U ↦ LocallyConstant U A` on `X_ét`. -/
def lcPresheaf : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (LocallyConstant U.unop.left A)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A section of `lcPresheaf A` over `V`, as a locally constant function. -/
abbrev toLC {V : X.Etale} (t : (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat).obj (op V)) :
    LocallyConstant V.left A :=
  t

variable {A}

/-- `f.left ≫ U.hom = V.hom` for an arrow `f : V ⟶ U` of `X_ét`. -/
theorem etale_w {U V : X.Etale} (f : V ⟶ U) : f.left ≫ U.hom = V.hom :=
  Over.w ((Etale.forget X).map f)

/-- A covering sieve of `X_ét` has, through every point of `U`, a member whose image contains
it (through the geometric point `Spec κ(u)^alg → U`). -/
theorem exists_of_mem_smallEtaleTopology {U : X.Etale} {R : Sieve U}
    (hR : R ∈ X.smallEtaleTopology U) (u : U.left) :
    ∃ (V : X.Etale) (g : V ⟶ U) (v : V.left), R g ∧ g.left v = u := by
  let Ω := AlgebraicClosure (U.left.residueField u)
  let s₀ : Spec (.of Ω) ⟶ U.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField u) Ω)) ≫
      U.left.fromSpecResidueField u
  have hs (a : Spec (.of Ω)) : s₀ a = u := by
    simp only [s₀, Scheme.Hom.comp_apply]
    exact fromSpecResidueField_apply _ _
  let φ : (pointSmallEtale (s₀ ≫ U.hom)).fiber.obj U := Over.homMk s₀ rfl
  obtain ⟨V, g, hg, t, ht⟩ := (pointSmallEtale (s₀ ≫ U.hom)).jointly_surjective R hR φ
  let t' : Over.mk (s₀ ≫ U.hom) ⟶ (Etale.forget X).obj V := t
  refine ⟨V, g, t'.left (default : Spec (.of Ω)), hg, ?_⟩
  have := congrArg (fun m : Over.mk (s₀ ≫ U.hom) ⟶ (Etale.forget X).obj U =>
    m.left (default : Spec (.of Ω))) ht
  have h2 : (t' ≫ (Etale.forget X).map g).left (default : Spec (.of Ω)) =
      s₀ (default : Spec (.of Ω)) := this
  rw [Over.comp_left, Scheme.Hom.comp_apply] at h2
  exact h2.trans (hs _)

/-- Two arrows of `X_ét` into `U` with points over the same point: a compatible family takes
the same value at both. -/
theorem compatible_apply_eq {U : X.Etale} {R : Presieve U}
    {x : Presieve.FamilyOfElements (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat) R}
    (hx : x.Compatible)
    {Y₁ Y₂ : X.Etale} {f₁ : Y₁ ⟶ U} {f₂ : Y₂ ⟶ U} (h₁ : R f₁) (h₂ : R f₂) (y₁ : Y₁.left)
    (y₂ : Y₂.left) (h : f₁.left y₁ = f₂.left y₂) :
    toLC A (x f₁ h₁) y₁ = toLC A (x f₂ h₂) y₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ h
  let W : X.Etale := Etale.mk (pullback.fst f₁.left f₂.left ≫ Y₁.hom)
  let g₁ : W ⟶ Y₁ := (Etale.forget X).preimage (Over.homMk (pullback.fst f₁.left f₂.left) rfl)
  let g₂ : W ⟶ Y₂ := (Etale.forget X).preimage (Over.homMk (pullback.snd f₁.left f₂.left) (by
    change pullback.snd f₁.left f₂.left ≫ Y₂.hom = pullback.fst f₁.left f₂.left ≫ Y₁.hom
    rw [← etale_w f₁, ← etale_w f₂, pullback.condition_assoc]))
  have hg : g₁ ≫ f₁ = g₂ ≫ f₂ := (Etale.forget X).map_injective (Over.OverMorphism.ext (by
    simp only [Functor.map_comp, Functor.map_preimage, g₁, g₂, Over.comp_left]
    exact pullback.condition))
  have e₁ : g₁.left = pullback.fst f₁.left f₂.left := by
    change ((Etale.forget X).map g₁).left = _
    rw [Functor.map_preimage]
    rfl
  have e₂ : g₂.left = pullback.snd f₁.left f₂.left := by
    change ((Etale.forget X).map g₂).left = _
    rw [Functor.map_preimage]
    rfl
  have := congrArg (fun t : LocallyConstant W.left A => t z) (hx g₁ g₂ h₁ h₂ hg)
  change toLC A (x f₁ h₁) (g₁.left z) = toLC A (x f₂ h₂) (g₂.left z) at this
  rw [e₁, e₂] at this
  exact (congrArg (toLC A (x f₁ h₁)) hz₁).symm.trans (this.trans (congrArg _ hz₂))

theorem lcPresheaf_isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (lcPresheaf A) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  choose Y f y hf hy using exists_of_mem_smallEtaleTopology hR
  have key : ∀ {V : X.Etale} (g : V ⟶ U) (hg : R g) (v : V.left),
      toLC A (x g hg) v = toLC A (x (f (g.left v)) (hf _)) (y (g.left v)) :=
    fun g hg v => compatible_apply_eq hx hg (hf _) v _ (hy _).symm
  let s : U.left → A := fun u => toLC A (x (f u) (hf u)) (y u)
  have hs : IsLocallyConstant s := by
    intro T
    refine isOpen_iff_forall_mem_open.2 fun u hu => ?_
    refine ⟨(f u).left '' (toLC A (x (f u) (hf u)) ⁻¹' T), ?_,
      (f u).left.isOpenMap _ ((toLC A (x (f u) (hf u))).isLocallyConstant T),
      ⟨y u, hu, hy u⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    change s _ ∈ T
    rw [show s ((f u).left v) = _ from (key (f u) (hf u) v).symm]
    exact hv
  refine ⟨(⟨s, hs⟩ : LocallyConstant U.left A), fun V g hg => ?_, fun t ht => ?_⟩
  · refine LocallyConstant.ext fun v => ?_
    exact (key g hg v).symm
  · refine LocallyConstant.ext fun u => ?_
    have := congrArg (fun r : (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat).obj (op (Y u)) =>
      toLC A r (y u)) (ht (f u) (hf u))
    simp only at this
    change toLC A t u = s u
    rw [← hy u]
    exact this.trans (key (f u) (hf u) (y u))

variable (A)

/-- The sheaf `U ↦ LocallyConstant U A` on `X_ét` (the constant sheaf `A`). -/
def lcSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨lcPresheaf A, lcPresheaf_isSheaf⟩

variable {A} {B : Type u} [AddCommGroup B]

/-- The map `A_X → B_X` induced by `φ : A →+ B`. -/
def lcSheafMap (φ : A →+ B) : (lcSheaf A : Sheaf X.smallEtaleTopology _) ⟶ lcSheaf B :=
  ObjectProperty.homMk
    { app := fun _ => AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ)
      naturality := fun _ _ _ => rfl }

/-- Maps out of `lcSheaf A` are determined by their values on sections, pointwise. -/
theorem lcSheaf_hom_ext {f g : (lcSheaf A : Sheaf X.smallEtaleTopology _) ⟶ lcSheaf B}
    (h : ∀ (U : X.Etale) (s : LocallyConstant U.left A) (v : U.left),
      (show LocallyConstant U.left B from f.hom.app (op U) s) v =
        (show LocallyConstant U.left B from g.hom.app (op U) s) v) : f = g := by
  apply (sheafToPresheaf _ _).map_injective
  ext U s
  exact LocallyConstant.ext fun v => h U.unop s v

end LocallyConstantSheaf

section Exactness

variable {X : Scheme.{u}}

/-- A short complex of abelian sheaves on `X_ét` that is exact on sections is exact. -/
theorem exact_of_sections (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (h : ∀ (U : X.Etale) (y : S.X₂.obj.obj (op U)), S.g.hom.app (op U) y = 0 →
      ∃ x, S.f.hom.app (op U) x = y) : S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  apply (sheafToPresheaf _ _).epi_of_epi_map
  suffices ∀ U, Epi (((sheafToPresheaf _ _).map (kernel.lift S.g S.f S.zero)).app U) from
    NatTrans.epi_of_epi_app _
  intro U
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  have hι : Function.Injective ((kernel.ι S.g).hom.app U) := by
    rw [← AddCommGrpCat.mono_iff_injective]
    infer_instance
  obtain ⟨x, hx⟩ := h U.unop ((kernel.ι S.g).hom.app U y) (by
    have := congrArg (fun φ : kernel S.g ⟶ S.X₃ => φ.hom.app U y) (kernel.condition S.g)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at this
    exact this.trans (by simp))
  refine ⟨x, hι ?_⟩
  have := congrArg (fun φ => φ.hom.app U x) (kernel.lift_ι S.g S.f S.zero)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at this
  rw [ConcreteCategory.comp_apply] at this
  exact this.trans hx

/-- A map of abelian sheaves on `X_ét` surjective on sections is an epimorphism. -/
theorem epi_of_sections {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G)
    (h : ∀ U : X.Etale, Function.Surjective (f.hom.app (op U))) : Epi f := by
  apply (sheafToPresheaf _ _).epi_of_epi_map
  suffices ∀ U, Epi (((sheafToPresheaf _ _).map f).app U) from NatTrans.epi_of_epi_app _
  intro U
  rw [AddCommGrpCat.epi_iff_surjective]
  exact h U.unop

/-- `(k • 𝟙 F)` acts on sections as `k •`. -/
theorem zsmul_id_app (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (k : ℤ) (U : X.Etale)
    (x : F.obj.obj (op U)) : (k • 𝟙 F).hom.app (op U) x = k • x := by
  change ((sheafToPresheaf _ _).map (k • 𝟙 F)).app (op U) x = _
  rw [Functor.map_zsmul]
  simp

end Exactness

section Adic

variable {X : Scheme.{0}} (ℓ : ℕ)

/-- The reduction `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ`. -/
abbrev redHom (n : ℕ) : ZMod (ℓ ^ (n + 1)) →+* ZMod (ℓ ^ n) :=
  ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))

theorem zmod_pow_zsmul_eq_zero (n : ℕ) (a : ZMod (ℓ ^ n)) : ((ℓ : ℤ) ^ n) • a = 0 := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The system `(ℤ/ℓⁿ)ₙ` on `X_ét` as an `AdicSystem` of sheaves: `Mₙ = U ↦ LocallyConstant U
(ℤ/ℓⁿ)`, the transition maps the reductions. -/
def lcAdicSystem : AdicSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) ℓ where
  obj n := lcSheaf (ZMod (ℓ ^ n))
  transition n := lcSheafMap (redHom ℓ n).toAddMonoidHom
  torsion n := by
    apply (sheafToPresheaf _ _).map_injective
    ext U s
    rw [Functor.map_zero]
    change ((ℓ ^ n : ℤ) • 𝟙 (lcSheaf (ZMod (ℓ ^ n)))).hom.app U s = 0
    rw [zsmul_id_app]
    refine LocallyConstant.ext fun v => ?_
    change ((ℓ : ℤ) ^ n) • (show LocallyConstant U.unop.left (ZMod (ℓ ^ n)) from s) v = 0
    exact zmod_pow_zsmul_eq_zero ℓ n _
  transition_w n := by
    apply (sheafToPresheaf _ _).map_injective
    ext U s
    rw [Functor.map_zero, Functor.map_comp]
    change (lcSheafMap (redHom ℓ n).toAddMonoidHom).hom.app U
      (((ℓ ^ n : ℤ) • 𝟙 (lcSheaf (ZMod (ℓ ^ (n + 1))))).hom.app U s) = 0
    rw [zsmul_id_app]
    refine LocallyConstant.ext fun v => ?_
    change redHom ℓ n (((ℓ : ℤ) ^ n) •
      (show LocallyConstant U.unop.left (ZMod (ℓ ^ (n + 1))) from s) v) = 0
    rw [map_zsmul, ← zmod_pow_zsmul_eq_zero ℓ n (redHom ℓ n _)]
  exact n := by
    refine exact_of_sections _ fun U y hy => ?_
    have hker : ∀ a : ZMod (ℓ ^ (n + 1)), redHom ℓ n a = 0 →
        ∃ b : ZMod (ℓ ^ (n + 1)), ((ℓ : ℤ) ^ n) • b = a := by
      intro a ha
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      obtain ⟨q, rfl⟩ := ha
      exact ⟨q, by rw [zsmul_eq_mul]; push_cast; rfl⟩
    classical
    let q : ZMod (ℓ ^ (n + 1)) → ZMod (ℓ ^ (n + 1)) := fun a =>
      if h : ∃ b : ZMod (ℓ ^ (n + 1)), ((ℓ : ℤ) ^ n) • b = a then h.choose else 0
    let t : LocallyConstant U.left (ZMod (ℓ ^ (n + 1))) := y
    refine ⟨(t.map q : LocallyConstant U.left (ZMod (ℓ ^ (n + 1)))), ?_⟩
    change ((ℓ ^ n : ℤ) • 𝟙 (lcSheaf (ZMod (ℓ ^ (n + 1))))).hom.app (op U) _ = y
    erw [zsmul_id_app]
    refine LocallyConstant.ext fun v => ?_
    have hv : redHom ℓ n (t v) = 0 := by
      have := congrArg (fun r : LocallyConstant U.left (ZMod (ℓ ^ n)) => r v) hy
      exact this
    have h := hker (t v) hv
    change ((ℓ : ℤ) ^ n) • q (t v) = t v
    simp only [q, dif_pos h]
    exact h.choose_spec
  epi n := by
    refine epi_of_sections _ fun U t => ?_
    have hs : Function.Surjective (redHom ℓ n) := ZMod.ringHom_surjective _
    refine ⟨((show LocallyConstant U.left (ZMod (ℓ ^ n)) from t).map
      (Function.surjInv hs) : LocallyConstant U.left (ZMod (ℓ ^ (n + 1)))), ?_⟩
    refine LocallyConstant.ext fun v => ?_
    exact Function.surjInv_eq hs _

end Adic

section Constant

variable {X : Scheme.{u}} (A : Type u) [AddCommGroup A]

/-- The constant sections: `A → LocallyConstant U A`. -/
def constToLC : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of A) ⟶ lcPresheaf A where
  app _ := AddCommGrpCat.ofHom LocallyConstant.constAddMonoidHom
  naturality _ _ _ := rfl

omit [AddCommGroup A] in
/-- The sieve of arrows on which a locally constant function is constant covers. -/
theorem constSieve_mem {U : X.Etale} (t : LocallyConstant U.left A) :
    (⟨fun _ f => ∃ c : A, ∀ v, t (f.left v) = c,
      fun {_ _ _} ⟨c, hc⟩ g => ⟨c, fun w => hc (g.left w)⟩⟩ : Sieve U) ∈
      X.smallEtaleTopology U := by
  let W : U.left → U.left.Opens := fun u => ⟨t ⁻¹' {t u}, t.isLocallyConstant _⟩
  let Z : U.left → X.Etale := fun u => Etale.mk ((W u).ι ≫ U.hom)
  let g : ∀ u, Z u ⟶ U := fun u => (Etale.forget _).preimage (Over.homMk (W u).ι rfl)
  have hg : ∀ u, (g u).left = (W u).ι := fun u => by
    change ((Etale.forget _).map (g u)).left = _
    rw [Functor.map_preimage]
    rfl
  refine GrothendieckTopology.superset_covering _ ?_
    ((ofArrows_mem_smallEtaleTopology_iff g).2 ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨u⟩
    refine ⟨t u, fun v => ?_⟩
    have hv : (g u).left v = (W u).ι v := by rw [hg u]; rfl
    rw [hv]
    exact v.2
  · refine Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ⟨u, ?_⟩
    rw [hg u]
    exact ⟨⟨u, rfl⟩, rfl⟩

instance : Presheaf.IsLocallySurjective X.smallEtaleTopology (constToLC A) where
  imageSieve_mem {U} s := by
    refine GrothendieckTopology.superset_covering _ ?_ (constSieve_mem A (X := X) s)
    rintro V f ⟨c, hc⟩
    refine ⟨c, ?_⟩
    refine LocallyConstant.ext fun v => ?_
    exact (hc v).symm

instance : Presheaf.IsLocallyInjective X.smallEtaleTopology (constToLC A) where
  equalizerSieve_mem {U} x y h := by
    by_cases hU : Nonempty U.unop.left
    · obtain ⟨u⟩ := hU
      have : x = y := congrArg (fun r : LocallyConstant U.unop.left A => r u) h
      subst this
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact GrothendieckTopology.top_mem _ _
    · refine GrothendieckTopology.superset_covering _ ?_
        ((ofArrows_mem_smallEtaleTopology_iff (X := X) (W := U.unop)
          (fun e : Empty => e.elim : ∀ e : Empty, (fun e : Empty => e.elim) e ⟶ U.unop)).2
          (Set.eq_univ_of_forall fun u => (hU ⟨u⟩).elim))
      rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨e⟩
      exact e.elim

/-- `U ↦ LocallyConstant U A` is the constant sheaf `A`: the constant sections induce an
isomorphism after sheafification (they are locally injective and locally surjective). -/
def lcSheafIsoConstant :
    lcSheaf A ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A) :=
  have hW : X.smallEtaleTopology.W (constToLC A) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  have : IsIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constToLC A)) :=
    (GrothendieckTopology.W_iff _ _).1 hW
  sheafificationIso (lcSheaf A) ≪≫
    (asIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constToLC A))).symm

end Constant

section Constructible

variable {X : Scheme.{u}}

/-- Base change along `𝟙 Y` is the identity functor of `Y_et`. -/
def etaleBaseChangeIdIso (Y : Scheme.{u}) : Hom.etaleBaseChange (𝟙 Y) ≅ 𝟭 Y.Etale :=
  ((Etale.forgetFullyFaithful Y).whiskeringRight Y.Etale).preimageIso
    ((Iso.refl _ : Hom.etaleBaseChange (𝟙 Y) ⋙ Etale.forget Y ≅
        Etale.forget Y ⋙ CategoryTheory.Over.pullback (𝟙 Y)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget Y) Over.pullbackId ≪≫ Functor.rightUnitor _ ≪≫
        (Functor.leftUnitor _).symm)

/-- Every presheaf on `Y_et` has a left Kan extension along base change by `𝟙 Y`. -/
theorem hasLeftKanExtension_etaleBaseChange_id (Y : Scheme.{u})
    (P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (Hom.etaleBaseChange (𝟙 Y)).op.HasLeftKanExtension P := by
  have : (Hom.etaleBaseChange (𝟙 Y)).op.IsEquivalence :=
    Functor.isEquivalence_of_iso (NatIso.op (etaleBaseChangeIdIso Y))
  have := isLeftAdjoint_iff_hasTerminal_costructuredArrow.1
    (inferInstance : (Hom.etaleBaseChange (𝟙 Y)).op.IsLeftAdjoint)
  have : (Hom.etaleBaseChange (𝟙 Y)).op.HasPointwiseLeftKanExtension P := fun _ ↦ inferInstance
  infer_instance

attribute [local instance] hasLeftKanExtension_etaleBaseChange_id

/-- The inverse image presheaf along `𝟙 Y` is the identity. -/
def etaleInverseImagePresheafIdIso (Y : Scheme.{u}) :
    Hom.etaleInverseImagePresheaf AddCommGrpCat.{u} (𝟙 Y) ≅ 𝟭 _ :=
  ((Hom.etaleBaseChange (𝟙 Y)).op.lanAdjunction AddCommGrpCat.{u}).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).mapIso
        (NatIso.op (etaleBaseChangeIdIso Y))))

/-- The inverse image sheaf along `𝟙 Y` is the identity. -/
def etaleInverseImageIdIso (Y : Scheme.{u}) :
    Hom.etaleInverseImage AddCommGrpCat.{u} (𝟙 Y) ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (etaleInverseImagePresheafIdIso Y) _ ≪≫
    Functor.leftUnitor _) ≪≫ asIso (sheafificationAdjunction _ _).counit

/-- The stalk of the constant sheaf `M` at a geometric point is `M`. -/
def sheafFiberConstantSheafIso (x : X.GeometricPoint) (M : AddCommGrpCat.{u}) :
    ((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M) ≅ M :=
  let c : (CategoryOfElements.π (pointSmallEtale x.hom).fiber).op ⋙
      (Functor.const X.Etaleᵒᵖ).obj M ≅ (Functor.const _).obj M :=
    NatIso.ofComponents (fun _ ↦ Iso.refl M) (fun _ ↦ rfl)
  ((pointSmallEtale x.hom).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).app
    ((Functor.const _).obj M) ≪≫ HasColimit.isoOfNatIso c ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone _ M⟩

variable (A : Type u) [AddCommGroup A]

/-- Restricting `U ↦ LocallyConstant U A` along an étale `j : W → X` gives the same sheaf on
`W_ét`. -/
def etaleComposeLCIso {Y : Scheme.{u}} (j : Y ⟶ X) [Etale j] :
    j.etaleCompose.op ⋙ (lcSheaf A : Sheaf X.smallEtaleTopology _).obj ≅ (lcSheaf A).obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The sheaf `(ℤ/ℓⁿ)_X = U ↦ LocallyConstant U A` of a finite `A` is constructible: one stratum
`X` itself, on which it is constant. -/
theorem isStratifiedConstructibleEtale_lcSheaf [Finite A] :
    X.IsStratifiedConstructibleEtale (lcSheaf A) := by
  refine ⟨⟨Unit, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => inferInstance,
    fun _ P => hasLeftKanExtension_etaleBaseChange_id X P,
    fun s t h => (h (Subsingleton.elim s t)).elim,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩,
    fun _ => ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ⟨AddCommGrpCat.of A, ⟨?_⟩⟩⟩⟩,
    fun x => ?_⟩
  · exact Functor.isoWhiskerLeft W.hom.etaleCompose.op
        ((sheafToPresheaf _ _).mapIso ((etaleInverseImageIdIso X).app (lcSheaf A))) ≪≫
      etaleComposeLCIso A W.hom ≪≫ (sheafToPresheaf _ _).mapIso (lcSheafIsoConstant A)
  · exact Finite.of_equiv A (((pointSmallEtale x.hom).sheafFiber.mapIso
      (lcSheafIsoConstant A) ≪≫
        sheafFiberConstantSheafIso x _).addCommGroupIsoToAddEquiv.toEquiv.symm)

end Constructible

section ConstantSystem

variable {X : Scheme.{u}}

instance preservesFiniteLimits_constantSheaf :
    PreservesFiniteLimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) := by
  unfold constantSheaf; infer_instance

instance preservesFiniteColimits_constantSheaf :
    PreservesFiniteColimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) := by
  unfold constantSheaf; infer_instance

attribute [local instance] hasLeftKanExtension_etaleBaseChange_id

/-- The constant sheaf of a finite abelian group `A` is constructible: one stratum `X` itself. -/
theorem isStratifiedConstructibleEtale_constantSheaf (A : Type u) [AddCommGroup A] [Finite A] :
    X.IsStratifiedConstructibleEtale
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of A)) := by
  refine ⟨⟨Unit, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => inferInstance,
    fun _ P => hasLeftKanExtension_etaleBaseChange_id X P,
    fun s t h => (h (Subsingleton.elim s t)).elim,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩,
    fun _ => ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ⟨AddCommGrpCat.of A, ⟨?_⟩⟩⟩⟩,
    fun x => ?_⟩
  · exact Functor.isoWhiskerLeft W.hom.etaleCompose.op
        ((sheafToPresheaf _ _).mapIso ((etaleInverseImageIdIso X).app _) ≪≫
          (sheafToPresheaf _ _).mapIso (lcSheafIsoConstant A).symm) ≪≫
      etaleComposeLCIso A W.hom ≪≫ (sheafToPresheaf _ _).mapIso (lcSheafIsoConstant A)
  · exact Finite.of_equiv A
      (sheafFiberConstantSheafIso x (.of A)).addCommGroupIsoToAddEquiv.toEquiv.symm

variable (X) (ℓ : ℕ)

/-- The reduction `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` on `ULift`, as in the `constantEllAdicSystem`. -/
abbrev constRed (n : ℕ) :
    AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))) ⟶
      AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n))) :=
  AddCommGrpCat.ofHom <| (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
    (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
      AddEquiv.ulift.toAddMonoidHom

theorem constRed_apply (n : ℕ) (a : ZMod (ℓ ^ (n + 1))) :
    constRed ℓ n (ULift.up a) = ULift.up (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) _ a) := rfl

theorem constantEllAdicSystem_π (n : ℕ) :
    (X.constantEllAdicSystem ℓ).π n =
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constRed ℓ n) := rfl

theorem zsmul_constRed (n : ℕ) :
    ((ℓ ^ n : ℤ) • 𝟙 (AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))))) ≫ constRed ℓ n = 0 := by
  ext ⟨a⟩
  change ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) ((ℓ ^ n : ℤ) • a) = 0
  rw [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow,
    ZMod.natCast_self, zero_mul]

theorem exact_constRed (n : ℕ) :
    (ShortComplex.mk _ _ (zsmul_constRed ℓ n)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  rintro ⟨a⟩ ha
  have ha' : ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) a = 0 :=
    congrArg ULift.down ha
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha'
  obtain ⟨q, rfl⟩ := ha'
  refine ⟨ULift.up (q : ZMod (ℓ ^ (n + 1))), ULift.ext _ _ ?_⟩
  change ((ℓ ^ n : ℤ) • (q : ZMod (ℓ ^ (n + 1)))) = _
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- The constant system `(ℤ/ℓⁿ)ₙ` (constant sheaves, reductions) as an `ℓ`-adic sheaf. -/
def constantEllAdicSheaf [NeZero ℓ] : X.EllAdicSheaf ℓ where
  obj n := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (.of (ULift.{u} (ZMod (ℓ ^ n))))
  transition n := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constRed ℓ n)
  torsion n := by
    rw [← Nat.cast_pow, natCast_zsmul]
    exact (X.constantEllAdicSystem ℓ).nsmul_id n
  transition_w n := by
    have := congrArg (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (zsmul_constRed ℓ n)
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_zsmul,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at this
  exact n := by
    have e := (exact_constRed ℓ n).map (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
    have h : ∀ (f : _ ⟶ _) (_ : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
        ((ℓ ^ n : ℤ) • 𝟙 (AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))))) = f) w,
        (ShortComplex.mk f ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
          (constRed ℓ n)) w).Exact := by
      rintro _ rfl _
      exact e
    exact h _ (by rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]) _
  epi n := by
    have : Epi (constRed ℓ n) := by
      rw [AddCommGrpCat.epi_iff_surjective]
      rintro ⟨b⟩
      obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective
        (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))) b
      exact ⟨ULift.up a, rfl⟩
    infer_instance
  constructible n := by
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (NeZero.ne ℓ)⟩
    exact isStratifiedConstructibleEtale_constantSheaf _

theorem constantEllAdicSheaf_toEllAdicSystem [NeZero ℓ] :
    (constantEllAdicSheaf X ℓ).toEllAdicSystem = X.constantEllAdicSystem ℓ := rfl

end ConstantSystem

section Trivialised

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] {A : Type u} [AddCommGroup A]
  {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
  (Θ : π.etaleCompose.op ⋙ F.obj ≅ lcPresheaf A)

/-- `Y` as an étale `X`-scheme, `Y → X`. -/
abbrev coverObj : X.Etale := π.etaleCompose.obj (Etale.mk (𝟙 Y))

variable {π} in
/-- An étale `X`-scheme `V` with a map `β : V ⟶ Y` over `X`, as an étale `Y`-scheme. -/
abbrev overCover {V : X.Etale} (β : V ⟶ coverObj π) : Y.Etale :=
  @Etale.mk _ _ (β.left : V.left ⟶ Y) (inferInstanceAs (Etale β.left))

variable {π} in
/-- `V`, seen as an étale `Y`-scheme through `β` and pushed back to `X`, is `V`. -/
def overCoverIso {V : X.Etale} (β : V ⟶ coverObj π) : π.etaleCompose.obj (overCover β) ≅ V :=
  MorphismProperty.Over.isoMk (Iso.refl V.left) (by
    have := MorphismProperty.Over.w β
    change 𝟙 _ ≫ V.hom = β.left ≫ π
    rw [Category.id_comp, ← this]
    rfl)

variable {π} in
/-- A section of `F` over `V`, as a locally constant function on `V` through `β` and `Θ`. -/
def trivAt {V : X.Etale} (β : V ⟶ coverObj π) (s : F.obj.obj (op V)) : LocallyConstant V.left A :=
  Θ.hom.app (op (overCover β)) (F.obj.map (overCoverIso β).hom.op s)

theorem trivAt_injective {V : X.Etale} (β : V ⟶ coverObj π) :
    Function.Injective (trivAt Θ β) := by
  intro s s' h
  have h1 : Function.Injective (Θ.hom.app (op (overCover β))) :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h2 : Function.Injective (F.obj.map (overCoverIso β).hom.op) :=
    (ConcreteCategory.bijective_of_isIso _).1
  exact h2 (h1 h)

theorem trivAt_map {V V' : X.Etale} (g : V' ⟶ V) (β : V ⟶ coverObj π) (β' : V' ⟶ coverObj π)
    (hβ : g ≫ β = β') (s : F.obj.obj (op V)) (v : V'.left) :
    trivAt Θ β' (F.obj.map g.op s) v = trivAt Θ β s (g.left v) := by
  subst hβ
  let g' : overCover (g ≫ β) ⟶ overCover β := MorphismProperty.Over.homMk g.left rfl
  have hg : (overCoverIso (g ≫ β)).hom ≫ g = π.etaleCompose.map g' ≫ (overCoverIso β).hom :=
    MorphismProperty.Over.Hom.ext (by
      change 𝟙 _ ≫ g.left = g.left ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  simp only [trivAt]
  rw [← ConcreteCategory.comp_apply (F.obj.map g.op), ← F.obj.map_comp, ← op_comp, hg, op_comp,
    F.obj.map_comp, ConcreteCategory.comp_apply,
    show F.obj.map (π.etaleCompose.map g').op = (π.etaleCompose.op ⋙ F.obj).map g'.op from rfl,
    NatTrans.naturality_apply]
  rfl

/-- The section of `F` over `Y → X` that `Θ` sends to the constant `c`. -/
def constSection (c : A) : F.obj.obj (op (coverObj π)) :=
  Θ.inv.app (op (Etale.mk (𝟙 Y))) (LocallyConstant.const _ c)

theorem trivAt_constSection {V : X.Etale} (β : V ⟶ coverObj π) (c : A) (v : V.left) :
    trivAt Θ β (F.obj.map β.op (constSection π Θ c)) v = c := by
  let β' : overCover β ⟶ Etale.mk (𝟙 Y) :=
    MorphismProperty.Over.homMk β.left (Category.comp_id β.left)
  have hβ : (overCoverIso β).hom ≫ β = π.etaleCompose.map β' :=
    MorphismProperty.Over.Hom.ext (by
      change 𝟙 _ ≫ β.left = β.left
      rw [Category.id_comp])
  have k : Θ.hom.app (op (Etale.mk (𝟙 Y))) (Θ.inv.app _ (LocallyConstant.const _ c)) =
      LocallyConstant.const _ c := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
    rfl
  simp only [trivAt, constSection]
  rw [← ConcreteCategory.comp_apply (F.obj.map β.op), ← F.obj.map_comp, ← op_comp, hβ,
    show F.obj.map (π.etaleCompose.map β').op = (π.etaleCompose.op ⋙ F.obj).map β'.op from rfl,
    NatTrans.naturality_apply, k]
  rfl

variable [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, π.etaleBaseChange.op.HasLeftKanExtension P] in
/-- For étale `π`, an isomorphism `π^* F ≅ A_Y` restricts `F` to `Y` as `U ↦ LocallyConstant U A`
(`π^* F` is the sheafification of the restriction `F ∘ π_et`, already a sheaf). -/
def restrictIsoOfInverseImage
    (e : (π.etaleInverseImage AddCommGrpCat.{u}).obj F ≅
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (.of A)) :
    π.etaleCompose.op ⋙ F.obj ≅ lcPresheaf A :=
  let Fπ : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
    (π.etaleCompose.sheafPushforwardContinuous AddCommGrpCat.{u} Y.smallEtaleTopology
      X.smallEtaleTopology).obj F
  let i : (π.etaleInverseImagePresheaf AddCommGrpCat.{u}).obj F.obj ≅
      π.etaleCompose.op ⋙ F.obj :=
    ((π.etaleBaseChange.op.lanAdjunction AddCommGrpCat.{u}).leftAdjointUniq
      ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ π inferInstance
        trivial).op.whiskerLeft AddCommGrpCat.{u})).app F.obj
  (sheafToPresheaf _ _).mapIso (sheafificationIso Fπ ≪≫
    (presheafToSheaf _ _).mapIso i.symm ≪≫ e ≪≫ (lcSheafIsoConstant A).symm)

/-- The map `Y → X` as an arrow of `X_ét` into `X`. -/
def coverToTop : coverObj π ⟶ Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk π (by
    change π ≫ 𝟙 X = 𝟙 Y ≫ π
    rw [Category.comp_id, Category.id_comp])

/-- The sieve of `X_ét` generated by `Y → X`. -/
abbrev coverSieve : Sieve (Etale.mk (𝟙 X)) :=
  Sieve.ofArrows (fun _ : Unit => coverObj π) (fun _ => coverToTop π)

theorem coverSieve_mem [Surjective π] : coverSieve π ∈ X.smallEtaleTopology (Etale.mk (𝟙 X)) :=
  (ofArrows_mem_smallEtaleTopology_iff _).2 (Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.2 ⟨(), Surjective.surj (f := π) x⟩)

/-- A geometric point of `X` lifts to `Y` (as an element of the fibre of `Y → X`). -/
theorem exists_fiber_coverObj [Surjective π] (x : X.GeometricPoint) :
    Nonempty ((pointSmallEtale x.hom).fiber.obj (coverObj π)) := by
  let t₀ : (pointSmallEtale x.hom).fiber.obj (Etale.mk (𝟙 X)) :=
    CategoryTheory.Over.homMk x.hom (Category.comp_id _)
  obtain ⟨V, f, hf, v, -⟩ := (pointSmallEtale x.hom).jointly_surjective _ (coverSieve_mem π) t₀
  obtain ⟨_, h, _, ⟨⟩, -⟩ := hf
  exact ⟨(pointSmallEtale x.hom).fiber.map h v⟩

/-- On an étale `W` mapping to `Y` over `X`, `F` restricts to `U ↦ LocallyConstant U A`. -/
def restrictIso {W : X.Etale} (h : W ⟶ coverObj π) :
    W.hom.etaleCompose.op ⋙ F.obj ≅ lcPresheaf A :=
  NatIso.ofComponents
    (fun V =>
      let β : W.hom.etaleCompose.obj V.unop ⟶ coverObj π :=
        MorphismProperty.Over.homMk (V.unop.hom ≫ h.left) (by
          rw [Category.assoc, MorphismProperty.Over.w h]
          rfl)
      F.obj.mapIso (overCoverIso β).op ≪≫ Θ.app (op (overCover β)))
    (fun {V V'} k => by
      ext s
      refine LocallyConstant.ext fun v => ?_
      exact trivAt_map π Θ (W.hom.etaleCompose.map k.unop) _ _
        (MorphismProperty.Over.Hom.ext (by
          change k.unop.left ≫ V.unop.hom ≫ h.left = V'.unop.hom ≫ h.left
          rw [← Category.assoc, MorphismProperty.Over.w k.unop])) s v)

include Θ in
/-- The stalks of `F` at a geometric point `x` of `X` lifting to `Y` are finite: every germ is
the germ, at the lift, of one of the `|A|` sections that `Θ` sends to constants. -/
theorem finite_sheafFiber [Finite A] (x : X.GeometricPoint)
    (e : (pointSmallEtale x.hom).fiber.obj (coverObj π)) :
    Finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F) := by
  let Φ := pointSmallEtale x.hom
  change Finite ((Φ.presheafFiber (A := AddCommGrpCat.{u})).obj F.obj)
  refine Finite.of_surjective (fun c : A => Φ.toPresheafFiber (coverObj π) e F.obj
    (constSection π Θ c)) fun p => ?_
  obtain ⟨U, u, z, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) p
  obtain ⟨⟨T, τ⟩, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (C := Φ.fiber.Elements) ⟨U, u⟩ ⟨coverObj π, e⟩
  let t := trivAt Θ b (F.obj.map a.op z)
  obtain ⟨V, g, ⟨c, hc⟩, v, hv⟩ := Φ.jointly_surjective _ (constSieve_mem A t) τ
  have key : F.obj.map g.op (F.obj.map a.op z) = F.obj.map (g ≫ b).op (constSection π Θ c) :=
    trivAt_injective π Θ (g ≫ b) (LocallyConstant.ext fun w => by
      rw [trivAt_map π Θ g b (g ≫ b) rfl, trivAt_constSection]
      exact hc w)
  refine ⟨c, ?_⟩
  beta_reduce
  dsimp only at ha hb
  rw [← ha, ← Φ.toPresheafFiber_w_apply, ← hv, ← Φ.toPresheafFiber_w_apply, key,
    Φ.toPresheafFiber_w_apply, Functor.map_comp_apply, hv, hb]

end Trivialised

section Clopen

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] {A : Type u} [AddCommGroup A]
  {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}

/-- For étale `π`, `F ∘ π_et ≅ (U ↦ LocallyConstant U A)` gives `π^* F ≅ A_Y`. -/
def inverseImageIsoOfRestrict
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, π.etaleBaseChange.op.HasLeftKanExtension P]
    (Θ : π.etaleCompose.op ⋙ F.obj ≅ lcPresheaf A) :
    (π.etaleInverseImage AddCommGrpCat.{u}).obj F ≅
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (.of A) :=
  let Fπ : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
    (π.etaleCompose.sheafPushforwardContinuous AddCommGrpCat.{u} Y.smallEtaleTopology
      X.smallEtaleTopology).obj F
  let i : (π.etaleInverseImagePresheaf AddCommGrpCat.{u}).obj F.obj ≅
      π.etaleCompose.op ⋙ F.obj :=
    ((π.etaleBaseChange.op.lanAdjunction AddCommGrpCat.{u}).leftAdjointUniq
      ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ π inferInstance
        trivial).op.whiskerLeft AddCommGrpCat.{u})).app F.obj
  (presheafToSheaf _ _).mapIso i ≪≫ (sheafificationIso Fπ).symm ≪≫
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (X := Fπ) (Y := lcSheaf A) Θ ≪≫
      lcSheafIsoConstant A

end Clopen

section ClopenSheaf

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (C : Set X) (A : Type u) [AddCommGroup A]

/-- The locally constant functions on `U` vanishing over `X ∖ C`. -/
def offZero (U : X.Etale) : AddSubgroup (LocallyConstant U.left A) where
  carrier := {f | ∀ v, U.hom v ∉ C → f v = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg v hv := by
    change f v + g v = 0
    rw [hf v hv, hg v hv, add_zero]
  neg_mem' {f} hf v hv := by
    change -f v = 0
    rw [hf v hv, neg_zero]

/-- The presheaf `U ↦ {f : U → A locally constant, f = 0 over X ∖ C}` (`A` on `C`, `0` off
`C`; for clopen `C`, the extension by zero of `A_C`). -/
def clopenPresheaf : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (offZero C A U.unop)
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨LocallyConstant.comap f.unop.left.base.hom s.1, fun v hv => s.2 _ (by
        rwa [← Scheme.Hom.comp_apply, MorphismProperty.Over.w f.unop])⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem clopenPresheaf_isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (clopenPresheaf C A) := by
  have hlc := (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.isSheaf_comp_of_isSheaf _
    (lcPresheaf A) (CategoryTheory.forget AddCommGrpCat.{u}) (lcPresheaf_isSheaf (X := X)))
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  let x' : Presieve.FamilyOfElements (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat) R :=
    fun V g hg => (x g hg).1
  have hx' : x'.Compatible := fun _ _ _ g₁ g₂ _ _ h₁ h₂ w =>
    congrArg Subtype.val (hx g₁ g₂ h₁ h₂ w)
  obtain ⟨t, ht, huniq⟩ := hlc R hR x' hx'
  have hmem : ∀ u, U.hom u ∉ C → toLC A t u = 0 := by
    intro u hu
    obtain ⟨V, g, v, hg, rfl⟩ := exists_of_mem_smallEtaleTopology hR u
    have := congrArg (fun r : LocallyConstant V.left A => r v) (ht g hg)
    refine this.trans ((x g hg).2 v fun h => hu ?_)
    rw [← Scheme.Hom.comp_apply, MorphismProperty.Over.w g]
    exact h
  refine ⟨(⟨t, hmem⟩ : offZero C A U), fun V g hg => Subtype.ext (ht g hg), fun t' ht' =>
    Subtype.ext (huniq t'.1 fun V g hg => congrArg Subtype.val (ht' g hg))⟩

/-- The sheaf `A` on `C`, `0` off `C`. -/
def clopenSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨clopenPresheaf C A, clopenPresheaf_isSheaf C A⟩

/-- Over an open `O ⊆ C`, `clopenSheaf C A` is `U ↦ LocallyConstant U A`. -/
def clopenRestrictIsoIn (O : X.Opens) (hO : (O : Set X) ⊆ C) :
    O.ι.etaleCompose.op ⋙ (clopenSheaf C A).obj ≅ lcPresheaf A :=
  NatIso.ofComponents
    (fun V => AddEquiv.toAddCommGrpIso
      { toFun := fun s => s.1
        invFun := fun f => ⟨f, fun v hv => (hv (hO (by
          show (V.unop.hom ≫ O.ι) v ∈ (O : Set X)
          rw [← Scheme.Opens.range_ι O]
          exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩))).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl })
    (fun _ => rfl)

/-- Over an open `O` disjoint from `C`, `clopenSheaf C A` is `0`. -/
def clopenRestrictIsoOut (O : X.Opens) (hO : Disjoint (O : Set X) C) :
    O.ι.etaleCompose.op ⋙ (clopenSheaf C A).obj ≅ lcPresheaf PUnit.{u + 1} :=
  NatIso.ofComponents
    (fun V => AddEquiv.toAddCommGrpIso
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun s => Subtype.ext (LocallyConstant.ext fun v => (s.2 v (by
          refine Set.disjoint_left.1 hO ?_
          show (V.unop.hom ≫ O.ι) v ∈ (O : Set X)
          rw [← Scheme.Opens.range_ι O]
          exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩)).symm)
        right_inv := fun _ => LocallyConstant.ext fun _ => rfl
        map_add' := fun _ _ => (add_zero 0).symm })
    (fun _ => by ext; rfl)

def fiberOpensι (x : X.GeometricPoint) (O : X.Opens)
    (hx : x.hom (Classical.arbitrary (Spec (.of x.field))) ∈ O) :
    (pointSmallEtale x.hom).fiber.obj (coverObj O.ι) :=
  have H : Set.range x.hom ⊆ Set.range O.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim a (Classical.arbitrary _)]
    exact hx
  let l : Spec (.of x.field) ⟶ O := IsOpenImmersion.lift O.ι x.hom H
  CategoryTheory.Over.homMk l (by
    change l ≫ 𝟙 _ ≫ O.ι = x.hom
    rw [Category.id_comp]
    exact IsOpenImmersion.lift_fac O.ι x.hom H)

end ClopenSheaf

section TateTwist

variable (ℓ : ℕ) [NeZero ℓ] {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))

/-- `εₙ = exp(2πi/ℓⁿ) ∈ ℂ`. -/
def rootC (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((ℓ ^ n : ℕ) : ℂ))

theorem rootC_isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (rootC ℓ n) (ℓ ^ n) :=
  Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ (NeZero.ne ℓ))

/-- `εₙ₊₁^ℓ = εₙ`. -/
theorem rootC_succ_pow (n : ℕ) : rootC ℓ (n + 1) ^ ℓ = rootC ℓ n := by
  rw [rootC, rootC, ← Complex.exp_nat_mul]
  congr 1
  have : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  push_cast
  field_simp
  ring

/-- The structure map `ℂ → Γ(V, 𝒪)` of `V` étale over the `ℂ`-scheme `X`. -/
def structMap (V : X.Etale) : ℂ →+* Γ(V.left, ⊤) :=
  (V.hom ≫ p).appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom

/-- Evaluation `Γ(V, 𝒪) → κ(v)` at a point `v`. -/
def ev {V : X.Etale} (v : V.left) : Γ(V.left, ⊤) →+* V.left.residueField v :=
  (V.left.Γevaluation v).hom

/-- `εₙ` at the point `v`, in `κ(v)`. -/
def rootAt {V : X.Etale} (n : ℕ) (v : V.left) : V.left.residueField v :=
  ev v (structMap p V (rootC ℓ n))

theorem rootAt_isPrimitiveRoot {V : X.Etale} (n : ℕ) (v : V.left) :
    IsPrimitiveRoot (rootAt ℓ p n v) (ℓ ^ n) :=
  (rootC_isPrimitiveRoot ℓ n).map_of_injective ((ev v).comp (structMap p V)).injective

theorem rootAt_succ_pow {V : X.Etale} (n : ℕ) (v : V.left) :
    rootAt ℓ p (n + 1) v ^ ℓ = rootAt ℓ p n v := by
  rw [rootAt, rootAt, ← map_pow, ← map_pow, rootC_succ_pow]

theorem exists_pow_eq {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (v : V.left) : ∃ i < ℓ ^ n, rootAt ℓ p n v ^ i = ev v ζ :=
  (rootAt_isPrimitiveRoot ℓ p n v).eq_pow_of_pow_eq_one (by rw [← map_pow, hζ, map_one])

/-- The discrete logarithm `log_{εₙ} ζ(v) ∈ ℤ/ℓⁿ` of an `ℓⁿ`-th root of unity `ζ`. -/
def logFun {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)} (hζ : ζ ^ ℓ ^ n = 1)
    (v : V.left) : ZMod (ℓ ^ n) :=
  ((exists_pow_eq ℓ p n hζ v).choose : ℕ)

theorem logFun_spec {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (v : V.left) (i : ℕ) :
    (i : ZMod (ℓ ^ n)) = logFun ℓ p n hζ v ↔ rootAt ℓ p n v ^ i = ev v ζ := by
  have hj := (exists_pow_eq ℓ p n hζ v).choose_spec.2
  change _ = (((exists_pow_eq ℓ p n hζ v).choose : ℕ) : ZMod (ℓ ^ n)) ↔ _
  generalize (exists_pow_eq ℓ p n hζ v).choose = j at hj ⊢
  have h := rootAt_isPrimitiveRoot ℓ p n v
  have hfin : IsOfFinOrder (rootAt ℓ p n v) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero (NeZero.ne _), h.pow_eq_one⟩
  have := hfin.pow_eq_pow_iff_modEq (n := i) (m := j)
  rw [← h.eq_orderOf, hj] at this
  rw [ZMod.natCast_eq_natCast_iff]
  exact this.symm

theorem isClosed_logFun_fiber {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (c : ZMod (ℓ ^ n)) : IsClosed (logFun ℓ p n hζ ⁻¹' {c}) := by
  have : logFun ℓ p n hζ ⁻¹' {c} =
      (V.left.basicOpen (structMap p V (rootC ℓ n) ^ c.val - ζ) : Set V.left)ᶜ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, SetLike.mem_coe]
    rw [← evaluation_eq_zero_iff_notMem_basicOpen V.left (U := ⊤) v trivial]
    change _ ↔ ev v _ = 0
    rw [map_sub, map_pow, sub_eq_zero, ← rootAt, ← logFun_spec, ZMod.natCast_zmod_val, eq_comm]
  rw [this]
  exact (V.left.basicOpen _).isOpen.isClosed_compl

/-- `v ↦ log_{εₙ} ζ(v)` is locally constant: the section `ζ^{⊗1}` of `ℤ/ℓⁿ`. -/
def logLC {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)} (hζ : ζ ^ ℓ ^ n = 1) :
    LocallyConstant V.left (ZMod (ℓ ^ n)) where
  toFun := logFun ℓ p n hζ
  isLocallyConstant := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_
    have : logFun ℓ p n hζ ⁻¹' {c} =
        (⋃ c' ∈ ({c}ᶜ : Set (ZMod (ℓ ^ n))), logFun ℓ p n hζ ⁻¹' {c'})ᶜ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      exact ⟨fun h i hi h' => hi (h'.symm.trans h), fun h => by_contra fun hc => h _ hc rfl⟩
    rw [this]
    exact ((Set.toFinite _).isClosed_biUnion fun c' _ =>
      isClosed_logFun_fiber ℓ p n hζ c').isOpen_compl

theorem logFun_pow {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (a : ℕ) (hζ' : (ζ ^ a) ^ ℓ ^ n = 1) (v : V.left) :
    logFun ℓ p n hζ' v = a * logFun ℓ p n hζ v := by
  have hj := (logFun_spec ℓ p n hζ v _).1 (ZMod.natCast_zmod_val _)
  have := (logFun_spec ℓ p n hζ' v (a * (logFun ℓ p n hζ v).val)).2 (by
    rw [map_pow, ← hj, ← pow_mul, mul_comm])
  rw [← this, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem structMap_comp {U V : X.Etale} (f : V ⟶ U) (c : ℂ) :
    structMap p V c = f.left.appTop.hom (structMap p U c) := by
  change ((V.hom ≫ p).appTop).hom _ = (f.left.appTop).hom (((U.hom ≫ p).appTop).hom _)
  rw [← etale_w f, Category.assoc, Scheme.Hom.comp_appTop]
  rfl

theorem ev_map {U V : X.Etale} (f : V ⟶ U) (v : V.left) (t : Γ(U.left, ⊤)) :
    (f.left.residueFieldMap v).hom (ev (f.left v) t) = ev v (f.left.appTop.hom t) := by
  have := congrArg (fun φ => φ.hom t) (Γevaluation_naturality f.left v)
  simpa [ev] using this

theorem logFun_map {U V : X.Etale} (f : V ⟶ U) (n : ℕ) {ζ : Γ(U.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (hζ' : (f.left.appTop.hom ζ) ^ ℓ ^ n = 1) (v : V.left) :
    logFun ℓ p n hζ (f.left v) = logFun ℓ p n hζ' v := by
  have hj := (logFun_spec ℓ p n hζ (f.left v) _).1 (ZMod.natCast_zmod_val _)
  have := congrArg (f.left.residueFieldMap v).hom hj
  rw [map_pow, rootAt, ev_map, ev_map, ← structMap_comp] at this
  rw [← (logFun_spec ℓ p n hζ' v _).2 this, ZMod.natCast_zmod_val]

theorem logFun_isUnit {V : X.Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) (v : V.left) :
    IsUnit (logFun ℓ p n hζ v) := by
  have hz : IsPrimitiveRoot (ev v ζ) (ℓ ^ n) := by
    refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))
      (by rw [← map_pow, hζ, map_one]) fun k hk hk' hk1 => ?_
    have := ((hu k hk hk').map (ev v)).ne_zero
    rw [map_sub, map_pow, hk1, map_one, sub_self] at this
    exact this rfl
  have hj := (logFun_spec ℓ p n hζ v _).1 (ZMod.natCast_zmod_val _)
  rw [← hj] at hz
  have hc := ((rootAt_isPrimitiveRoot ℓ p n v).pow_iff_coprime
    (Nat.pos_of_ne_zero (NeZero.ne _)) _).1 hz
  rw [← ZMod.natCast_zmod_val (logFun ℓ p n hζ v)]
  exact (ZMod.unitOfCoprime _ hc).isUnit

/-- The Tate twist `((ℤ/ℓⁿ)(m))ₙ = (μ_{ℓⁿ}^{⊗m})ₙ` on `X_ét` for a `ℂ`-scheme `p : X → Spec ℂ`,
`m ≥ 0`, trivialised by `εₙ^{⊗m}`: `ζ^{⊗m}` is `v ↦ (log_{εₙ} ζ(v))^m`. -/
def tateTwistOfComplex (m : ℕ) : X.TateTwist ℓ m where
  obj n := lcSheaf (ZMod (ℓ ^ n))
  π n := lcSheafMap (redHom ℓ n).toAddMonoidHom
  nsmul_id n := by
    have h := (lcAdicSystem (X := X) ℓ).torsion n
    rw [← natCast_zsmul, Nat.cast_pow]
    exact h
  gen n _ _ hζ _ := logLC ℓ p n hζ ^ m
  gen_pow n U ζ hζ hu a ha hζ' hu' := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    refine LocallyConstant.ext fun v => ?_
    change (logFun ℓ p n hζ' v) ^ m = ((a : ZMod (ℓ ^ n)) ^ m).val • (logFun ℓ p n hζ v) ^ m
    rw [logFun_pow ℓ p n hζ a hζ' v, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id, mul_pow]
  map_gen n U V f ζ hζ hu hζ' hu' :=
    LocallyConstant.ext fun v => by
      change (logFun ℓ p n hζ (f.left v)) ^ m = (logFun ℓ p n hζ' v) ^ m
      rw [logFun_map ℓ p f n hζ hζ' v]
  π_gen n U ζ hζ hu hζ' hu' := by
    refine LocallyConstant.ext fun v => ?_
    change redHom ℓ n ((logFun ℓ p (n + 1) hζ v) ^ m) = (logFun ℓ p n hζ' v) ^ m
    rw [map_pow]
    congr 1
    have hj := (logFun_spec ℓ p (n + 1) hζ v _).1 (ZMod.natCast_zmod_val _)
    have := (logFun_spec ℓ p n hζ' v (logFun ℓ p (n + 1) hζ v).val).2 (by
      rw [map_pow, ← hj, ← rootAt_succ_pow, ← pow_mul, ← pow_mul, mul_comm])
    rw [← this]
    conv_lhs => rw [← ZMod.natCast_zmod_val (logFun ℓ p (n + 1) hζ v)]
    rw [map_natCast]
  dvd_of_nsmul_gen n U _ ζ hζ hu c h := by
    obtain ⟨v⟩ := ‹Nonempty U.left›
    have hv := congrArg (fun t : LocallyConstant U.left (ZMod (ℓ ^ n)) => t v) h
    change c • (logFun ℓ p n hζ v) ^ m = 0 at hv
    rw [nsmul_eq_mul, (logFun_isUnit ℓ p n hζ hu v).pow m |>.mul_left_eq_zero] at hv
    exact (ZMod.natCast_eq_zero_iff c _).1 hv
  generates n U s := by
    let t : LocallyConstant U.left (ZMod (ℓ ^ n)) := s
    refine ⟨_, constSieve_mem _ t, fun V f ⟨c, hc⟩ => ?_⟩
    have hε := rootC_isPrimitiveRoot ℓ n
    have hζ0 : structMap p V (rootC ℓ n) ^ ℓ ^ n = 1 := by
      rw [← map_pow, hε.pow_eq_one, map_one]
    refine ⟨structMap p V (rootC ℓ n), hζ0, fun k hk hk' => ?_, c.val, ?_⟩
    · rw [← map_pow, ← map_one (structMap p V), ← map_sub]
      exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hε.pow_ne_one_of_pos_of_lt hk.ne' hk'))).map _
    · refine LocallyConstant.ext fun v => ?_
      change t (f.left v) = c.val • (logFun ℓ p n hζ0 v) ^ m
      have h1 := (logFun_spec ℓ p n hζ0 v 1).2 (pow_one _)
      rw [hc v, ← h1, Nat.cast_one, one_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

end TateTwist

section Models

variable (ℓ : ℕ) [NeZero ℓ] (X : Scheme.{0})

/-- The `ℓ`-adic sheaf `ℤ_ℓ = (ℤ/ℓⁿ)ₙ` on `X_ét`, as `U ↦ LocallyConstant U (ℤ/ℓⁿ)` with the
reductions as transition maps. -/
def lcEllAdicSheaf : X.EllAdicSheaf ℓ where
  toAdicSystem := lcAdicSystem ℓ
  constructible n := by
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (NeZero.ne ℓ)⟩
    exact isStratifiedConstructibleEtale_lcSheaf (ZMod (ℓ ^ n))

/-- `ℚ_ℓ(1)` on a `ℂ`-scheme `p : X → Spec ℂ`: `ℚ_ℓ(1)` is trivialised by `εₙ = exp(2πi/ℓⁿ)`,
and `s ⊗ t` is the product of `s` with the locally constant function `t = log_{εₙ}`;
`s ↦ s ⊗ ζ^{⊗1}` is multiplication by the unit `log_{εₙ} ζ`. -/
def lcTwistOne {X : Scheme.{0}} (p : X ⟶ Spec (.of ℂ)) :
    (⟨lcEllAdicSheaf ℓ X⟩ : X.RatEllAdicSheaf ℓ).Twist 1 where
  sheaf := ⟨lcEllAdicSheaf ℓ X⟩
  twist := tateTwistOfComplex ℓ p 1
  pair n U := (AddMonoidHom.mul : LocallyConstant U.left (ZMod (ℓ ^ n)) →+ _ →+ _)
  map_pair n U V f s t := LocallyConstant.ext fun _ => rfl
  transition_pair n U s t := LocallyConstant.ext fun v => by
    change redHom ℓ n (_ * _) = redHom ℓ n _ * redHom ℓ n _
    exact map_mul _ _ _
  bijective_pair_gen n U ζ hζ hu := by
    let L : LocallyConstant U.left (ZMod (ℓ ^ n)) := logLC ℓ p n hζ ^ ((1 : ℕ))
    have hL : ∀ v, IsUnit (L v) := fun v => by
      change IsUnit ((logFun ℓ p n hζ v) ^ 1)
      rw [pow_one]
      exact logFun_isUnit ℓ p n hζ hu v
    change Function.Bijective fun s : LocallyConstant U.left (ZMod (ℓ ^ n)) => s * L
    refine ⟨fun s s' h => LocallyConstant.ext fun v => ?_, fun t => ?_⟩
    · have := congrArg (fun r : LocallyConstant U.left (ZMod (ℓ ^ n)) => r v) h
      exact (hL v).mul_left_inj.1 this
    · refine ⟨t * L.map (fun x => x⁻¹), LocallyConstant.ext fun v => ?_⟩
      change t v * (L v)⁻¹ * L v = t v
      rw [mul_assoc, ZMod.inv_mul_of_unit _ (hL v), mul_one]

end Models

section AffineLine

/-- The structure map `𝔸¹_ℂ = Spec ℂ[t] → Spec ℂ`. -/
abbrev affineLineToSpecComplex : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

/-- Model: the `2`-adic sheaf `ℤ₂ = (ℤ/2ⁿ)ₙ` (the constant system) on `𝔸¹_ℂ`. -/
def twoAdicSheafAffineLine : (Spec (.of (Polynomial ℂ))).EllAdicSheaf 2 :=
  constantEllAdicSheaf _ 2

/-- Model: the `ℚ₂`-sheaf `ℚ₂` on `𝔸¹_ℂ`, on `ℤ₂ = (U ↦ LocallyConstant U (ℤ/2ⁿ))ₙ`. -/
def ratTwoAdicSheafAffineLine : (Spec (.of (Polynomial ℂ))).RatEllAdicSheaf 2 :=
  ⟨lcEllAdicSheaf 2 _⟩

/-- Model: the twist `ℚ₂(1)` of `ℚ₂` on `𝔸¹_ℂ`, trivialised by `εₙ = exp(2πi/2ⁿ)`. -/
def ratTwoAdicTwistOneAffineLine : ratTwoAdicSheafAffineLine.Twist 1 :=
  lcTwistOne 2 affineLineToSpecComplex

end AffineLine

end AlgebraicGeometry.Scheme.CycleSanity

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {ℓ : ℕ}

private theorem subsingletonLimit [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[ℓ])
    (h : ∀ n, Subsingleton (D.obj n)) : Subsingleton (limit D : ModuleCat.{u} ℤ_[ℓ]) :=
  ⟨fun x y => Concrete.limit_ext D x y fun _ => Subsingleton.elim _ _⟩

private theorem subsingletonTensor [Fact ℓ.Prime] (M : Type u) [AddCommGroup M]
    [Module ℤ_[ℓ] M] [Subsingleton M] : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) :=
  subsingleton_of_forall_eq 0 fun t => t.induction_on rfl
    (fun a y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
    (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])

private theorem diagramMapApply [Fact ℓ.Prime] (S : X.EllAdicSystem ℓ) (i n : ℕ)
    (y : (S.cohomologyDiagram i).obj (op (n + 1))) :
    (S.cohomologyDiagram i).map (homOfLE (n.le_add_right 1)).op y =
      (X.etaleCohomology i).map (S.π n) y := by
  unfold EllAdicSystem.cohomologyDiagram
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

private theorem ordMemRationalEquivalenceOne (Y : Scheme.{u}) [IsIntegral Y]
    [IsLocallyNoetherian Y] (φ : Y.functionField) (hφ : φ ≠ 0) (c : AlgebraicCycle Y ℤ)
    (hc : ∀ x, c x = ord φ x) : c ∈ Y.rationalEquivalence 1 := by
  refine AddSubgroup.subset_closure ⟨Y, 𝟙 Y, inferInstance, inferInstance, inferInstance, φ, hφ,
    ?_, fun w ↦ hc w, fun x hx ↦ (hx x rfl).elim⟩
  show coheight (genericPoint Y) + 1 = ((1 : ℕ) : ℕ∞)
  rw [coheight_eq_zero.2 fun y _ ↦ genericPoint_specializes y, zero_add, Nat.cast_one]

/-- On an empty scheme every abelian étale sheaf is constructible (empty partition, no geometric
points). Catches the curve definition's nonempty open or a nonempty partition.
Catalogue: nt-def-adic-sheaf. -/
theorem isStratifiedConstructibleEtale_of_isEmpty [IsEmpty X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : X.IsStratifiedConstructibleEtale F := by
  refine ⟨⟨Empty, inferInstance, Empty.elim, fun t => t.elim, fun t => t.elim, fun t => t.elim,
    by intro s; exact s.elim, Set.eq_univ_of_forall fun x => isEmptyElim x,
    fun t => t.elim⟩, fun x => ?_⟩
  exact isEmptyElim (x.hom (Classical.arbitrary (Spec (.of x.field))))

/-- Degenerate case: on an empty scheme every `AdicSystem` of étale sheaves is an `ℓ`-adic sheaf.
Catches a constructibility condition that fails on `∅`.
Catalogue: nt-def-adic-sheaf. -/
theorem exists_ellAdicSheaf_of_isEmpty [IsEmpty X]
    (A : AdicSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℓ) :
    ∃ S : X.EllAdicSheaf ℓ, S.toAdicSystem = A :=
  ⟨{ A with constructible := fun _ => isStratifiedConstructibleEtale_of_isEmpty _ }, rfl⟩

/-- The constant system `(ℤ/ℓⁿ)ₙ` with the reductions (`constantEllAdicSystem`) underlies an `ℓ`-adic sheaf, the sheaf `ℤ_ℓ`, on every scheme. Catches
stalks required trivial and negated transition maps. Catalogue: nt-def-adic-sheaf. -/
theorem EllAdicSheaf.exists_toEllAdicSystem_eq_constant (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ S : X.EllAdicSheaf ℓ, S.toEllAdicSystem = X.constantEllAdicSystem ℓ :=
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  ⟨CycleSanity.constantEllAdicSheaf X ℓ, rfl⟩

/-- Non-instance: on a scheme with a geometric point the constant sheaf `ℤ` (the level of the
constant system at `ℓ = 0`) is not constructible, its stalk `ℤ` being infinite. Catches
constructibility without the finiteness clause. Catalogue: nt-def-adic-sheaf. -/
theorem not_isStratifiedConstructibleEtale_constantSheaf_int (x : X.GeometricPoint) :
    ¬ X.IsStratifiedConstructibleEtale
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} ℤ))) := by
  intro h
  have := h.2 x
  have e := (CycleSanity.sheafFiberConstantSheafIso x (.of (ULift.{u} ℤ))).addCommGroupIsoToAddEquiv
  have := Finite.of_equiv _ e.toEquiv
  exact not_finite (ULift.{u} ℤ)

/-- A sheaf `F` trivialised by an étale surjective cover `π : Y → X`, `π^* F ≅ A_Y` with
`A` finite, is constructible: one stratum `X`, on which `F` is constant on the étale covering
sieve generated by `π` (not on `X` itself), with the finite stalks `A`. Catches global constancy on
each stratum in place of étale-local constancy. Catalogue: nt-def-adic-sheaf. -/
theorem isStratifiedConstructibleEtale_of_etale_cover {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
    [Surjective π] [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, π.etaleBaseChange.op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (A : Type u) [AddCommGroup A] [Finite A]
    (e : (π.etaleInverseImage AddCommGrpCat.{u}).obj F ≅
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj (.of A)) :
    X.IsStratifiedConstructibleEtale F := by
  let Θ := CycleSanity.restrictIsoOfInverseImage π e
  refine ⟨⟨Unit, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => inferInstance,
    fun _ P => CycleSanity.hasLeftKanExtension_etaleBaseChange_id X P,
    fun s t h => (h (Subsingleton.elim s t)).elim,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩,
    fun _ => ⟨_, CycleSanity.coverSieve_mem π, fun W f hf => ?_⟩⟩,
    fun x => CycleSanity.finite_sheafFiber π Θ x (CycleSanity.exists_fiber_coverObj π x).some⟩
  obtain ⟨_, h, _, ⟨⟩, -⟩ := hf
  exact ⟨AddCommGrpCat.of A, ⟨Functor.isoWhiskerLeft W.hom.etaleCompose.op
      ((sheafToPresheaf _ _).mapIso ((CycleSanity.etaleInverseImageIdIso X).app F)) ≪≫
    CycleSanity.restrictIso π Θ h ≪≫
      (sheafToPresheaf _ _).mapIso (CycleSanity.lcSheafIsoConstant A)⟩⟩

/-- Two strata: for a clopen `C ⊆ X` and a finite `A`, the sheaf with value `A` on `C` and `0` off
`C` (the extension by zero of `A_C`) is constructible through the two open strata `C ↪ X` and
`X ∖ C ↪ X`, each with its own constant value; on `Spec (K × K)`, `C` one of the two points. The
strata are étale, so their inverse images exist (`hasLeftKanExtension_etaleBaseChange_op_of_etale`).
Catalogue: nt-def-adic-sheaf. -/
theorem isStratifiedConstructibleEtale_clopenSheaf {X : Scheme.{u}} {C : Set X} (hC : IsClopen C)
    (A : Type u) [AddCommGroup A] [Finite A] :
    X.IsStratifiedConstructibleEtale (CycleSanity.clopenSheaf C A) := by
  let O : Bool → X.Opens := fun b => bif b then ⟨C, hC.isOpen⟩ else ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hrange : ∀ b, Set.range (O b).ι.base = bif b then C else Cᶜ := fun b => by
    cases b <;> exact Scheme.Opens.range_ι _
  have hKan : ∀ b (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
      (O b).ι.etaleBaseChange.op.HasLeftKanExtension P :=
    fun b P => hasLeftKanExtension_etaleBaseChange_op_of_etale _ _ P
  refine ⟨⟨Bool, inferInstance, fun b => (O b).toScheme, fun b => (O b).ι, fun _ => inferInstance,
    hKan, fun s t hst => ?_, ?_, fun b => ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ?_⟩⟩,
    fun x => ?_⟩
  · dsimp only
    rw [hrange, hrange]
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hst rfl).elim
  · refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
    by_cases hp : p ∈ C
    · exact ⟨true, by rw [hrange]; exact hp⟩
    · exact ⟨false, by rw [hrange]; exact hp⟩
  · cases b
    · have := hKan false
      exact ⟨AddCommGrpCat.of PUnit, ⟨Functor.isoWhiskerLeft W.hom.etaleCompose.op
        ((sheafToPresheaf _ _).mapIso (CycleSanity.inverseImageIsoOfRestrict _
          (CycleSanity.clopenRestrictIsoOut C A (O false) disjoint_compl_left))) ≪≫
        etaleComposeConstantSheafIso W.hom _⟩⟩
    · have := hKan true
      exact ⟨AddCommGrpCat.of A, ⟨Functor.isoWhiskerLeft W.hom.etaleCompose.op
        ((sheafToPresheaf _ _).mapIso (CycleSanity.inverseImageIsoOfRestrict _
          (CycleSanity.clopenRestrictIsoIn C A (O true) subset_rfl))) ≪≫
        etaleComposeConstantSheafIso W.hom _⟩⟩
  · by_cases hx : x.hom (Classical.arbitrary (Spec (.of x.field))) ∈ C
    · exact CycleSanity.finite_sheafFiber _
        (CycleSanity.clopenRestrictIsoIn C A (O true) subset_rfl) x
        (CycleSanity.fiberOpensι x (O true) hx)
    · exact CycleSanity.finite_sheafFiber _
        (CycleSanity.clopenRestrictIsoOut C A (O false) disjoint_compl_left) x
        (CycleSanity.fiberOpensι x (O false) hx)

/-- A closed stratum: a closed immersion `i : Z → X` and an open immersion `j : U → X` with
disjoint ranges covering `X`, with `i^* F ≅ A_Z`, `j^* F ≅ B_U` and finite stalks, make `F`
constructible through the strata `Z` and `U`. The inverse images along `i` are hypotheses (true
mathematically, not yet proved upstream for `AddCommGrpCat.{u}`). Catches strata restricted to
open immersions. Catalogue: nt-def-adic-sheaf. -/
theorem isStratifiedConstructibleEtale_of_closed_open {X Z U : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (hdisj : Disjoint (Set.range i.base) (Set.range j.base))
    (hcov : Set.range i.base ∪ Set.range j.base = Set.univ)
    [hi : ∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, i.etaleBaseChange.op.HasLeftKanExtension P]
    [hj : ∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleBaseChange.op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (A B : AddCommGrpCat.{u})
    (eZ : (i.etaleInverseImage AddCommGrpCat.{u}).obj F ≅
      (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj A)
    (eU : (j.etaleInverseImage AddCommGrpCat.{u}).obj F ≅
      (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj B)
    (hfin : ∀ x : X.GeometricPoint,
      Finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)) :
    X.IsStratifiedConstructibleEtale F := by
  refine ⟨⟨Bool, inferInstance, fun b => cond b Z U,
    fun b => Bool.casesOn (motive := fun b => cond b Z U ⟶ X) b j i,
    fun b => by cases b <;> infer_instance,
    fun b P => by cases b; exacts [hj P, hi P], fun s t hst => ?_, ?_, fun b => ?_⟩, hfin⟩
  · cases s <;> cases t
    · exact (hst rfl).elim
    · exact hdisj.symm
    · exact hdisj
    · exact (hst rfl).elim
  · rw [← hcov]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Bool.exists_bool]
    exact or_comm
  · cases b
    · exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ⟨B, ⟨Functor.isoWhiskerLeft
        W.hom.etaleCompose.op ((sheafToPresheaf _ _).mapIso eU) ≪≫
        etaleComposeConstantSheafIso W.hom _⟩⟩⟩
    · exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ⟨A, ⟨Functor.isoWhiskerLeft
        W.hom.etaleCompose.op ((sheafToPresheaf _ _).mapIso eZ) ≪≫
        etaleComposeConstantSheafIso W.hom _⟩⟩⟩

/-- If every `Hʳ(X_et, fₙ₊₁)` vanishes, then `Hʳ(X, M) = 0`: an inverse limit, not a product.
Catches the product. Catalogue: nt-con-adic-cohomology. -/
theorem EllAdicSheaf.cohomology_subsingleton [Fact ℓ.Prime] (S : X.EllAdicSheaf ℓ) (i : ℕ)
    (h : ∀ n, (X.etaleCohomology i).map (S.transition n) = 0) :
    Subsingleton (S.cohomology i) := by
  have key : ∀ (n : ℕ) (x : S.cohomology i),
      limit.π (S.toEllAdicSystem.cohomologyDiagram i) (op n) x = 0 := by
    intro n x
    rw [← limit.w_apply (S.toEllAdicSystem.cohomologyDiagram i)
      (homOfLE (Nat.le_add_right n 1)).op x, diagramMapApply]
    change ((X.etaleCohomology i).map (S.transition n)) _ = 0
    rw [h n]
    rfl
  exact ⟨fun x y => Concrete.limit_ext _ x y fun n => (key n.unop x).trans (key n.unop y).symm⟩

/-- The projections `Hʳ(X, M) → Hʳ(X_et, Mₙ)` are compatible with the maps induced by the
`fₙ₊₁ : Mₙ₊₁ → Mₙ`. Catches other transition maps.
Catalogue: nt-con-adic-cohomology. -/
theorem EllAdicSheaf.cohomology_π_transition [Fact ℓ.Prime] (S : X.EllAdicSheaf ℓ) (i n : ℕ)
    (x : S.cohomology i) :
    (X.etaleCohomology i).map (S.transition n)
        (limit.π (S.toEllAdicSystem.cohomologyDiagram i) (op (n + 1)) x) =
      limit.π (S.toEllAdicSystem.cohomologyDiagram i) (op n) x := by
  rw [← limit.w_apply (S.toEllAdicSystem.cohomologyDiagram i)
    (homOfLE (Nat.le_add_right n 1)).op x, diagramMapApply]
  rfl

/-- `Hʳ_c(X, M) = 0` as soon as every `Hʳ_c(X_et, Mₙ)` (
`Hom.etaleCohomologyCompactSupport`) vanishes. Catches `Hʳ_c` replaced by `Hʳ` and a shifted
degree.
Catalogue: nt-con-adic-cohomology. -/
theorem EllAdicSheaf.compactSupportCohomology_subsingleton [Fact ℓ.Prime] {k : Type u} [Field k]
    {Y : Scheme.{u}} (S : X.EllAdicSheaf ℓ) (j : X ⟶ Y) (g : Y ⟶ Spec (.of k))
    [IsOpenImmersion j] [IsCompletion j g]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] (i : ℕ)
    (h : ∀ n, Subsingleton ((j.etaleCohomologyCompactSupport g (f := j ≫ g) rfl i).obj
      (S.obj n))) :
    Subsingleton (S.compactSupportCohomology j g i) :=
  subsingletonLimit _ fun n => h n.unop

/-- `Hʳ(X, ℱ) = 0` for a `ℚ_ℓ`-sheaf `ℱ` whose `ℤ_ℓ`-cohomology `Hʳ(X, M)` vanishes. Catches a
shifted degree and a cohomology not built from `Hʳ(X, M)`. Catalogue: nt-def-sheaf-2. -/
theorem RatEllAdicSheaf.cohomology_subsingleton [Fact ℓ.Prime] (M : X.RatEllAdicSheaf ℓ) (r : ℕ)
    [Subsingleton (M.toEllAdicSheaf.cohomology r)] : Subsingleton (M.cohomology r) :=
  subsingletonTensor _

/-- If `Hʳ(X, M) ≅ ℤ_ℓ` then `Hʳ(X, ℱ) ≅ ℚ_ℓ ≠ 0`: `ℚ_ℓ ⊗` is applied to the limit (applied to
the torsion levels it would give `0`). Catches a shifted degree.
Catalogue: nt-def-sheaf-2. -/
theorem RatEllAdicSheaf.nontrivial_cohomology [Fact ℓ.Prime] (M : X.RatEllAdicSheaf ℓ) (r : ℕ)
    (e : M.toEllAdicSheaf.cohomology r ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : Nontrivial (M.cohomology r) :=
  ((TensorProduct.congr (LinearEquiv.refl ℤ_[ℓ] ℚ_[ℓ]) e).trans
    (TensorProduct.rid ℤ_[ℓ] ℚ_[ℓ])).surjective.nontrivial

variable {F : X.RatEllAdicSheaf ℓ} {r : ℤ}

/-- `ℱ(r)ₙ(U) ≅ Fₙ(U)` (through `s ↦ s ⊗ ζ^{⊗r}`) wherever a primitive `ℓⁿ`th root of unity `ζ`
exists: the pairing of the twist at level `n` over `U` gives an additive isomorphism. Catches a
pairing that is only injective. This restates the field `bijective_pair_gen`.
Catalogue: nt-not-tate-twist-2. -/
theorem RatEllAdicSheaf.Twist.nonempty_addEquiv (τ : F.Twist r) (n : ℕ) (U : X.Etale)
    (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ ℓ ^ n = 1) (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) :
    Nonempty ((F.toEllAdicSheaf.obj n).obj.obj (op U) ≃+
      (τ.sheaf.toEllAdicSheaf.obj n).obj.obj (op U)) :=
  ⟨AddEquiv.ofBijective ((τ.pair n U).flip (τ.twist.gen n U ζ hζ hu))
    (τ.bijective_pair_gen n U ζ hζ hu)⟩

/-- `s ⊗ (ζᵃ)^{⊗r} = aʳ (s ⊗ ζ^{⊗r})` for `a` prime to `ℓ`: the twist is by `ℚ_ℓ(r)`, not by
`ℚ_ℓ(-r)` or by `ℚ_ℓ(r + 1)`. Catalogue: nt-not-tate-twist-2. -/
theorem RatEllAdicSheaf.Twist.pair_gen_pow (τ : F.Twist r) (n : ℕ) (U : X.Etale)
    (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ ℓ ^ n = 1) (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1))
    (a : ℕ) (ha : a.Coprime (ℓ ^ n)) (hζ' : (ζ ^ a) ^ ℓ ^ n = 1)
    (hu' : ∀ k, 0 < k → k < ℓ ^ n → IsUnit ((ζ ^ a) ^ k - 1))
    (s : (F.toEllAdicSheaf.obj n).obj.obj (op U)) :
    τ.pair n U s (τ.twist.gen n U (ζ ^ a) hζ' hu') =
      ((ZMod.unitOfCoprime a ha ^ r : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)).val •
        τ.pair n U s (τ.twist.gen n U ζ hζ hu) := by
  rw [τ.twist.gen_pow n U ζ hζ hu a ha hζ' hu', map_nsmul]

/-- `r = 0`: `s ⊗ (ζᵃ)^{⊗0} = s ⊗ ζ^{⊗0}`, so `ℱ(0)ₙ(U) ≅ Fₙ(U)` does not depend on the root `ζ`.
Catches a twist by `ℚ_ℓ(r + 1)`. Catalogue: nt-not-tate-twist-2. -/
theorem RatEllAdicSheaf.Twist.pair_gen_pow_zero (τ : F.Twist 0) (n : ℕ) (U : X.Etale)
    (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ ℓ ^ n = 1) (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1))
    (a : ℕ) (ha : a.Coprime (ℓ ^ n)) (hζ' : (ζ ^ a) ^ ℓ ^ n = 1)
    (hu' : ∀ k, 0 < k → k < ℓ ^ n → IsUnit ((ζ ^ a) ^ k - 1))
    (s : (F.toEllAdicSheaf.obj n).obj.obj (op U)) :
    τ.pair n U s (τ.twist.gen n U (ζ ^ a) hζ' hu') = τ.pair n U s (τ.twist.gen n U ζ hζ hu) := by
  rw [τ.twist.gen_pow n U ζ hζ hu a ha hζ' hu', zpow_zero, Units.val_one, map_nsmul]
  by_cases h : ℓ ^ n = 1
  · have hz : ∀ y : (τ.sheaf.toEllAdicSheaf.obj n).obj.obj (op U), y = 0 := fun y => by
      have := CycleSanity.zsmul_id_app _ ((ℓ : ℤ) ^ n) U y
      rw [τ.sheaf.toEllAdicSheaf.torsion n, ← Nat.cast_pow, h, Nat.cast_one, one_zsmul] at this
      exact this.symm
    exact (hz _).trans (hz _).symm
  · rw [ZMod.val_one'' h, one_smul]

/-- Degenerate: where `ℓ = 0` on a nonempty `X` (characteristic `ℓ`) no `ℚ_ℓ`-sheaf has a twist,
since the `TateTwist.generates` needs étale-local primitive `ℓ`th roots of unity `ζ`, and
there `(ζ - 1)^ℓ = ζ^ℓ - 1 = 0` with `ζ - 1` a unit. Catalogue: nt-not-tate-twist-2. -/
theorem RatEllAdicSheaf.isEmpty_twist_of_natCast_eq_zero [Fact ℓ.Prime] [Nonempty X]
    (hℓ : (ℓ : Γ(X, ⊤)) = 0) (F : X.RatEllAdicSheaf ℓ) (r : ℤ) : IsEmpty (F.Twist r) := by
  refine ⟨fun τ => ?_⟩
  have hp : ℓ.Prime := Fact.out
  obtain ⟨R, hR, hgen⟩ := τ.twist.generates 1 (Etale.mk (𝟙 X)) 0
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, f, v, hf, -⟩ := CycleSanity.exists_of_mem_smallEtaleTopology hR x
  obtain ⟨ζ, hζ, hu, -, -⟩ := hgen f hf
  have hℓV : (ℓ : Γ(V.left, ⊤)) = 0 := by
    have := congrArg V.hom.appTop.hom hℓ
    rwa [map_natCast, map_zero] at this
  have : Nontrivial Γ(V.left, ⊤) := RingHom.domain_nontrivial (V.left.Γevaluation v).hom
  have : CharP Γ(V.left, ⊤) ℓ := (CharP.charP_iff_prime_eq_zero hp).2 hℓV
  rw [pow_one] at hζ hu
  have h1 : (ζ - 1) ^ ℓ = 0 := by rw [sub_pow_char, hζ, one_pow, sub_self]
  have h2 := hu 1 one_pos hp.one_lt
  rw [pow_one] at h2
  exact (h2.pow ℓ).ne_zero h1

open scoped Classical in
/-- `[Z]` has coefficient `1` at the generic point of `Z`. Catches `[Z]` placed at another point
of `Z` or with coefficient `0`. Catalogue: nt-def-algebraic-cycle-prime-cycle. -/
theorem primeCycle_apply_genericPoint (Z : IrreducibleCloseds X) :
    X.primeCycle Z Z.isIrreducible.genericPoint = 1 := by
  simp [primeCycle, Function.locallyFinsuppWithin.single_apply]

open scoped Classical in
/-- Distinct prime cycles have distinct cycles: `[Z]` records `Z`, the closure of its generic
point. Catches `[Z]` placed at a point not determining `Z`.
Catalogue: nt-def-algebraic-cycle-prime-cycle. -/
theorem primeCycle_injective : Function.Injective (primeCycle X) := by
  intro Z W h
  have h1 := congrArg (fun c : AlgebraicCycle X ℤ => c Z.isIrreducible.genericPoint) h
  simp only [primeCycle, Function.locallyFinsuppWithin.single_apply, ↓reduceIte] at h1
  split_ifs at h1 with hZW
  · apply SetLike.coe_injective
    calc (Z : Set X) = closure {Z.isIrreducible.genericPoint} :=
          (Z.isIrreducible.closure_genericPoint Z.isClosed).symm
      _ = closure {W.isIrreducible.genericPoint} := by rw [hZW]
      _ = W := W.isIrreducible.closure_genericPoint W.isClosed
  · exact absurd h1 one_ne_zero

/-- `[Z]` is a cycle of codimension `r` exactly when the generic point of `Z` has coheight `r`.
Catches `[Z]` with coefficient `0`. Catalogue: nt-def-algebraic-cycle-prime-cycle. -/
theorem primeCycle_mem_cycles_iff (Z : IrreducibleCloseds X) (r : ℕ) :
    X.primeCycle Z ∈ X.cycles r ↔ coheight Z.isIrreducible.genericPoint = r := by
  classical
  refine ⟨fun h => h _ (by rw [primeCycle_apply_genericPoint]; exact one_ne_zero),
    fun h x hx => ?_⟩
  by_cases hxz : x = Z.isIrreducible.genericPoint
  · rw [hxz]; exact h
  · simp [primeCycle, Function.locallyFinsuppWithin.single_apply, hxz] at hx

/-- Dimension `0`: on `Spec K` the only prime cycle is the point, and its cycle lies in
codimension `0`. Catalogue: nt-def-algebraic-cycle-prime-cycle. -/
theorem primeCycle_spec_field (K : Type u) [Field K] (Z : IrreducibleCloseds (Spec (.of K))) :
    (Z : Set (Spec (.of K))) = Set.univ ∧
      (Spec (.of K)).primeCycle Z ∈ (Spec (.of K)).cycles 0 := by
  obtain ⟨z, hz⟩ := Z.isIrreducible.nonempty
  refine ⟨Set.eq_univ_of_forall fun y => Subsingleton.elim z y ▸ hz, ?_⟩
  rw [primeCycle_mem_cycles_iff, Nat.cast_zero]
  exact coheight_eq_zero.2 fun y _ => (Subsingleton.elim Z.isIrreducible.genericPoint y).ge

/-- A principal divisor `div φ` on an integral locally Noetherian scheme is rationally equivalent
to `0`. Catches equality in place of rational equivalence, or no relation at all.
Catalogue: nt-def-rational-equivalence-of-algebraic-cycles. -/
theorem rationallyEquivalent_ord [IsIntegral X] [IsLocallyNoetherian X] (φ : X.functionField)
    (hφ : φ ≠ 0) (c : AlgebraicCycle X ℤ) (hc : ∀ x, c x = ord φ x) :
    X.RationallyEquivalent c 0 := by
  rw [RationallyEquivalent, sub_zero]
  exact AddSubgroup.mem_iSup_of_mem 1 (ordMemRationalEquivalenceOne X φ hφ c hc)

/-- Dimension `0`: on `Spec K` no cycle is rationally trivial except `0` (no point of
coheight `1`). Catches a relation that identifies all cycles.
Catalogue: nt-def-rational-equivalence-of-algebraic-cycles. -/
theorem rationallyTrivialCycles_spec_field (K : Type u) [Field K] :
    (Spec (.of K)).rationallyTrivialCycles = ⊥ := by
  rw [rationallyTrivialCycles, iSup_eq_bot]
  intro r
  rw [rationalEquivalence, AddSubgroup.closure_eq_bot_iff]
  rintro c ⟨W, ι, hι, hW, hN, φ, -, -, hval, hoff⟩
  have : Subsingleton W := ⟨fun a b => ι.isClosedEmbedding.injective (Subsingleton.elim _ _)⟩
  refine Set.mem_singleton_iff.2 ?_
  ext x
  by_cases hx : ∃ w, ι w = x
  · obtain ⟨w, rfl⟩ := hx
    have hcoh : coheight w ≠ 1 := by
      rw [coheight_eq_zero.2 fun y _ => (Subsingleton.elim w y).ge]
      exact zero_ne_one
    simp [hval w, ord_eq_zero_of_coheight_neq_one hcoh]
  · simp [hoff x fun w hw => hx ⟨w, hw⟩]

/-- On `Spec K` rational equivalence is equality. Catches a relation that identifies all cycles. Catalogue: nt-def-rational-equivalence-of-algebraic-cycles. -/
theorem rationallyEquivalent_spec_field_iff (K : Type u) [Field K]
    (c c' : AlgebraicCycle (Spec (.of K)) ℤ) :
    (Spec (.of K)).RationallyEquivalent c c' ↔ c = c' := by
  rw [RationallyEquivalent, rationallyTrivialCycles_spec_field, AddSubgroup.mem_bot, sub_eq_zero]

end AlgebraicGeometry.Scheme

