import Canon.AlgebraicGeometry.Group.Fppf.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Modules.Sheaf

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace AlgebraicGeometry

open Scheme

variable {S : Scheme.{u}}

/-- An identity morphism of schemes is fppf. -/
theorem GroupScheme.fppf_id (X : Scheme.{u}) : Fppf (𝟙 X) :=
  @Fppf.mk _ _ _ inferInstance inferInstance inferInstance

/-- Characterisation: `G` is fppf iff `G ⟶ S` is flat and locally of finite presentation
(surjectivity is automatic, the unit is a section). Catalogue: nt-def-fppf-group-scheme. -/
theorem GroupScheme.isFppf_iff (G : Over S) [GrpObj G] :
    GroupScheme.IsFppf G ↔ Flat G.hom ∧ LocallyOfFinitePresentation G.hom := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h' : Fppf G.hom := h
    exact ⟨h'.toFlat, h'.toLocallyOfFinitePresentation⟩
  · have hη : η[G].left ≫ G.hom = 𝟙 S := Over.w η[G]
    exact @Fppf.mk _ _ _ h1
      ⟨fun s => ⟨η[G].left s, by rw [← Scheme.Hom.comp_apply, hη]; rfl⟩⟩ h2

/-- Degenerate: the trivial group scheme `S ⟶ S` is fppf over every `S` (also `S = ∅`).
Catalogue: nt-def-fppf-group-scheme. -/
theorem GroupScheme.isFppf_unit : GroupScheme.IsFppf (𝟙_ (Over S)) :=
  GroupScheme.fppf_id S

/-- `p = 0` on `Spec k` for a field `k` of characteristic `p`. -/
theorem GroupScheme.alphaP_charP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ((p : ℕ) : Γ(Spec (.of k), ⊤)) = 0 := by
  rw [← map_natCast (ΓSpecIso (.of k)).inv.hom p]
  exact (congrArg _ (CharP.cast_eq_zero k p)).trans (map_zero _)

/-- The `α_{p^m}`-structure of the constructed `α_{p^m}` (its points under addition). -/
noncomputable def GroupScheme.alphaStructureOf (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) : GroupScheme.AlphaStructure (GroupScheme.alpha S p m hp).X p m where
  charP := hp
  equiv _ := ((alphaRepresentableBy S p m hp).homEquiv.trans Multiplicative.toAdd).trans
    (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  map_mul {T} x y := congrArg (fun a => (Multiplicative.toAdd a).1)
    (((yonedaGrpObjIsoOfRepresentableBy _ (alphaFunctor S p m hp ⋙ forget₂ CommGrpCat GrpCat)
      (alphaRepresentableBy S p m hp)).hom.app (op T)).hom.map_mul x y)
  naturality φ x := congrArg (fun a => (Multiplicative.toAdd a).1)
    ((alphaRepresentableBy S p m hp).homEquiv_comp φ x)

/-- `α_p(T) = {a ∈ Γ(T, O_T) | a^p = 0}` under addition, naturally in `T`.
Catalogue: nt-def-the-group-scheme-p. -/
theorem GroupScheme.alphaP_alphaStructure (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : Nonempty (GroupScheme.AlphaStructure (GroupScheme.alphaP k p).X p 1) :=
  ⟨GroupScheme.alphaStructureOf (Spec (.of k)) p 1 (GroupScheme.alphaP_charP k p)⟩

/-- `#α_p = p`, i.e. `α_p` is finite flat of order `p` over `k`.
Catalogue: nt-def-the-group-scheme-p. -/
theorem GroupScheme.alphaP_isFiniteFlatOfOrder (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : GroupScheme.IsFiniteFlatOfOrder (GroupScheme.alphaP k p).X p := by
  have key : GroupScheme.IsFiniteFlatOfOrder (GroupScheme.alphaP k p).X (p ^ 1) := by
    have hm : (Polynomial.X ^ (p ^ 1) : Polynomial Γ(Spec (.of k), ⊤)).Monic :=
      Polynomial.monic_X_pow _
    have := hm.free_adjoinRoot
    have := hm.finite_adjoinRoot
    have : Module.FinitePresentation Γ(Spec (.of k), ⊤)
        (AdjoinRoot (Polynomial.X ^ (p ^ 1) : Polynomial Γ(Spec (.of k), ⊤))) :=
      Module.finitePresentation_of_projective _ _
    have hF : IsFinite (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1))) := by
      rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance
    have hFl : Flat (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1))) := by
      rw [Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.2 inferInstance
    have hP : LocallyOfFinitePresentation (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
      exact RingHom.finitePresentation_algebraMap.2 inferInstance
    refine ⟨inferInstance, ?_, ?_, ?_, pow_pos (Fact.out : p.Prime).pos 1, fun s => ?_⟩
    · change IsFinite (pullback.snd (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1)))
        (Spec (.of k)).toSpecΓ); infer_instance
    · change Flat (pullback.snd (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1)))
        (Spec (.of k)).toSpecΓ); infer_instance
    · change LocallyOfFinitePresentation
        (pullback.snd (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1))) (Spec (.of k)).toSpecΓ)
      infer_instance
    · change Scheme.Hom.finrank (pullback.snd (Spec.map (alphaCoordHom (Spec (.of k)) (p ^ 1)))
        (Spec (.of k)).toSpecΓ) s = _
      rw [Scheme.Hom.finrank_pullback_snd]
      have := PrimeSpectrum.nontrivial ((Spec (.of k)).toSpecΓ s)
      refine (Scheme.Hom.finrank_SpecMap_algebraMap Γ(Spec (.of k), ⊤)
        (AdjoinRoot (Polynomial.X ^ (p ^ 1) : Polynomial Γ(Spec (.of k), ⊤)))
        ((Spec (.of k)).toSpecΓ s)).trans ?_
      rw [Module.rankAtStalk_eq_finrank_of_free, (AdjoinRoot.powerBasis' hm).finrank,
        AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow]
      rfl
  simpa only [pow_one] using key

/-- `α_p(k)` is trivial (`k` is reduced), although `α_p` has order `p`.
Catalogue: nt-def-the-group-scheme-p. -/
theorem GroupScheme.subsingleton_alphaP_points (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : Subsingleton (𝟙_ (Over (Spec (.of k))) ⟶ (GroupScheme.alphaP k p).X) := by
  obtain ⟨c⟩ := GroupScheme.alphaP_alphaStructure k p
  have key (a : Γ(Spec (.of k), ⊤)) (ha : a ^ p ^ 1 = 0) : a = 0 := by
    have h : (ΓSpecIso (.of k)).hom.hom a = 0 :=
      (pow_eq_zero_iff (pow_ne_zero 1 (Fact.out : p.Prime).ne_zero)).1
        (by rw [← map_pow, ha, map_zero])
    simpa only [Iso.hom_inv_id_apply, map_zero] using congrArg (ΓSpecIso (.of k)).inv.hom h
  exact ⟨fun x y => (c.equiv _).injective
    (Subtype.ext ((key _ (c.equiv _ x).2).trans (key _ (c.equiv _ y).2).symm))⟩

/-- `α_p` is an fppf group scheme (finite flat).
Catalogue: nt-def-fppf-group-scheme. -/
theorem GroupScheme.isFppf_alphaP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    GroupScheme.IsFppf (GroupScheme.alphaP k p).X :=
  have h := GroupScheme.alphaP_isFiniteFlatOfOrder k p
  (GroupScheme.isFppf_iff _).2 ⟨h.flat, h.locallyOfFinitePresentation⟩

/-- The Frobenius of a group scheme over `𝔽_p` is `a ↦ a^p` on global functions.
Catalogue: nt-def-frobenius-endomorphism-4. -/
theorem GroupScheme.frobeniusFp_appTop (p : ℕ) [Fact p.Prime]
    (G : Grp (Over (Spec (.of (ULift.{u} (ZMod p)))))) (a : Γ(G.X.left, ⊤)) :
    (GroupScheme.frobeniusFp p G).left.appTop.hom a = a ^ p :=
  rfl

/-- Frobenius kills `α_p` over `𝔽_p`: every point of `α_p` has Frobenius image `0`.
Catalogue: nt-def-frobenius-endomorphism-4. -/
theorem GroupScheme.frobeniusFp_alpha_eq_zero (p : ℕ) [Fact p.Prime]
    (hp : ((p : ℕ) : Γ(Spec (.of (ULift.{u} (ZMod p))), ⊤)) = 0)
    {T : Over (Spec (.of (ULift.{u} (ZMod p))))}
    (x : T ⟶ (GroupScheme.alpha (Spec (.of (ULift.{u} (ZMod p)))) p 1 hp).X) :
    ((GroupScheme.alphaStructureOf _ p 1 hp).equiv T
      (x ≫ GroupScheme.frobeniusFp p ⟨(GroupScheme.alpha _ p 1 hp).X⟩)).1 = 0 := by
  have hx := ((GroupScheme.alphaStructureOf _ p 1 hp).equiv T x).2
  let P := pullback (Spec.map (alphaCoordHom (Spec (.of (ULift.{u} (ZMod p)))) (p ^ 1)))
    (Spec (.of (ULift.{u} (ZMod p)))).toSpecΓ
  let y : T.left ⟶ P := x.left
  let F : P ⟶ P := (GroupScheme.frobeniusFp p ⟨(GroupScheme.alpha _ p 1 hp).X⟩).left
  let q : P ⟶ _ := pullback.fst _ _
  have hF (a : Γ(P, ⊤)) : F.appTop.hom a = a ^ p := rfl
  change ((ΓSpecIso _).inv ≫ (y ≫ q).appTop).hom (AdjoinRoot.root _) ^ p ^ 1 = 0 at hx
  change ((ΓSpecIso _).inv ≫ ((y ≫ F) ≫ q).appTop).hom (AdjoinRoot.root _) = 0
  rw [Category.assoc, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  rw [Scheme.Hom.comp_appTop] at hx
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, pow_one] at hx ⊢
  rw [hF, map_pow]
  exact hx

/-- On `G = G₀ ×_{𝔽_p} S` the Frobenius endomorphism is `F_{G₀} × 1`.
Catalogue: nt-def-frobenius-endomorphism-4. -/
theorem GroupScheme.frobeniusEndomorphism_fst_snd (p : ℕ) [Fact p.Prime]
    (s : S ⟶ Spec (.of (ULift.{u} (ZMod p))))
    (G : Grp (Over (Spec (.of (ULift.{u} (ZMod p)))))) :
    (GroupScheme.frobeniusEndomorphism p s G).left ≫ pullback.fst G.X.hom s =
        pullback.fst G.X.hom s ≫ (GroupScheme.frobeniusFp p G).left ∧
      (GroupScheme.frobeniusEndomorphism p s G).left ≫ pullback.snd G.X.hom s =
        pullback.snd G.X.hom s :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- Universal property: `G_{S'}(T) = G(T)` for an `S'`-scheme `T` viewed over `S`.
Catalogue: nt-not-base-extension-notation-for-group-schemes. -/
theorem GroupScheme.baseChange_points {S' : Scheme.{u}} (f : S' ⟶ S) (G : Grp (Over S))
    (T : Over S') :
    Nonempty ((T ⟶ ((GroupScheme.baseChange f).obj G).X) ≃ ((Over.map f).obj T ⟶ G.X)) :=
  ⟨((Over.mapPullbackAdj f).homEquiv T G.X).symm⟩

/-- `G_S(S) = G(S)`: sections of `G_S` are all morphisms `S ⟶ G` (`Spec ℤ` is terminal).
Catalogue: nt-not-base-extension-notation-for-group-schemes. -/
theorem GroupScheme.baseChangeFromZ_sections (G : Grp (Over (Spec (.of (ULift.{u} ℤ))))) :
    Nonempty ((𝟙_ (Over S) ⟶ ((GroupScheme.baseChangeFromZ S).obj G).X) ≃ (S ⟶ G.X.left)) :=
  ⟨((Over.mapPullbackAdj _).homEquiv _ G.X).symm.trans
    { toFun φ := φ.left
      invFun g := Over.homMk g (specULiftZIsTerminal.hom_ext _ _)
      left_inv _φ := Over.OverMorphism.ext rfl
      right_inv _g := rfl }⟩

/-- `h_G(T)` carries the group law of `G`: `x · y = μ ∘ (x, y)`.
Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
theorem GroupScheme.sheaf_mul (G : Over S) [GrpObj G] (T : Over S)
    (x y : (GroupScheme.sheaf G).obj.obj (op T)) :
    x * y = (lift (x : T ⟶ G) (y : T ⟶ G) ≫ μ : T ⟶ G) :=
  rfl

/-- `h_{α_p}(T) ≅ {a ∈ Γ(T, O_T) | a^p = 0}` as groups.
Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
theorem GroupScheme.sheaf_alphaP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (T : Over (Spec (.of k))) :
    Nonempty ((GroupScheme.sheaf (GroupScheme.alphaP k p).X).obj.obj (op T) ≃*
      Multiplicative (alphaSubgroup Γ(T.left, ⊤) p 1
        (by rw [← map_natCast T.hom.appTop.hom, GroupScheme.alphaP_charP k p, map_zero]))) :=
  ⟨{ toEquiv := (alphaRepresentableBy _ p 1 (GroupScheme.alphaP_charP k p)).homEquiv
     map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _
        (alphaFunctor _ p 1 (GroupScheme.alphaP_charP k p) ⋙ forget₂ CommGrpCat GrpCat)
        (alphaRepresentableBy _ p 1 (GroupScheme.alphaP_charP k p))).hom.app (op T)).hom.map_mul }⟩

/-- Degenerate: `h_1(T)` is trivial for the trivial group scheme `1 = S` (one section over `T`).
Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
theorem GroupScheme.subsingleton_sheaf_unit (T : Over S) :
    Subsingleton ((GroupScheme.sheaf (𝟙_ (Over S))).obj.obj (op T)) :=
  ⟨fun x y => toUnit_unique (x : T ⟶ 𝟙_ (Over S)) y⟩

/-- `h_f : h_G(T) ⟶ h_H(T)` is composition with `f`: `x ↦ f ∘ x`.
Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
theorem GroupScheme.sheafFunctor_map_app {G H : Grp (Over S)} (f : G ⟶ H) (T : Over S)
    (x : (GroupScheme.sheaf G.X).obj.obj (op T)) :
    ((GroupScheme.sheafFunctor.map f).hom.app (op T)) x = (x : T ⟶ G.X) ≫ f.hom.hom :=
  rfl

/-- Characterisation: `G ↦ h_G` is fully faithful from group schemes over `S` to sheaves of
groups on the big fppf site of `S`. Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
theorem GroupScheme.sheafFunctor_fullyFaithful :
    Nonempty (GroupScheme.sheafFunctor (S := S)).FullyFaithful :=
  ⟨{ preimage φ := yonedaGrpFullyFaithful.preimage φ.hom
     map_preimage φ := Sheaf.hom_ext (yonedaGrpFullyFaithful.map_preimage φ.hom)
     preimage_map f := yonedaGrpFullyFaithful.preimage_map f }⟩

/-- The constant group scheme `(ℤ/2)_S`. -/
noncomputable abbrev GroupScheme.zTwo (S : Scheme.{u}) : CommGrp (Over S) :=
  GroupScheme.constant S (Multiplicative (ULift.{u} (ZMod 2)))

/-- The section of `(ℤ/2)_S` with constant value the generator. -/
noncomputable def GroupScheme.zTwoGen (S : Scheme.{u}) : 𝟙_ (Over S) ⟶ (GroupScheme.zTwo S).X :=
  (constantRepresentableBy S _).homEquiv.symm
    (LocallyConstant.const _ (Multiplicative.ofAdd (ULift.up 1)))

/-- Over `S ≠ ∅` the generator of `(ℤ/2)_S` stays nontrivial after any fppf cover. -/
theorem GroupScheme.zTwoGen_ne_one [Nonempty S] {T' : Over S} (g : T' ⟶ 𝟙_ (Over S))
    (hg : Fppf g.left) : g ≫ GroupScheme.zTwoGen S ≠ 1 := fun h => by
  obtain ⟨t, -⟩ := hg.toSurjective.surj (Classical.arbitrary S)
  have e := ((yonedaGrpObjIsoOfRepresentableBy _
    (constantFunctor S (Multiplicative (ULift.{u} (ZMod 2))) ⋙ forget₂ CommGrpCat GrpCat)
    (constantRepresentableBy S _)).hom.app (op T')).hom.map_one
  have hc := (constantRepresentableBy S (Multiplicative (ULift.{u} (ZMod 2)))).homEquiv_comp g
    (GroupScheme.zTwoGen S)
  have h1 := congrArg (fun φ : LocallyConstant T'.left (Multiplicative (ULift.{u} (ZMod 2))) =>
    φ t) (hc.symm.trans ((congrArg _ h).trans e))
  have hne : (Multiplicative.ofAdd (ULift.up (1 : ZMod 2)) :
      Multiplicative (ULift.{u} (ZMod 2))) ≠ 1 := by
    rw [Ne, ofAdd_eq_one, ULift.ext_iff]; decide
  refine hne (Eq.trans ?_ h1)
  have hz := Equiv.apply_symm_apply
    ((constantRepresentableBy S (Multiplicative (ULift.{u} (ZMod 2)))).homEquiv :
      (𝟙_ (Over S) ⟶ (GroupScheme.zTwo S).X) ≃ _)
    (LocallyConstant.const _ (Multiplicative.ofAdd (ULift.up (1 : ZMod 2))))
  exact (congrArg (fun φ : LocallyConstant S (Multiplicative (ULift.{u} (ZMod 2))) => φ (g.left t))
    hz).symm

/-- Non-instance: over `S ≠ ∅` the unit `1 → (ℤ/2)_S` is not fppf-surjective.
Catalogue: nt-def-fppf-surjective-homomorphism-of-group-schemes. -/
theorem GroupScheme.not_isFppfSurjective_one_zTwo [Nonempty S] :
    ¬ GroupScheme.IsFppfSurjective η[(GroupScheme.zTwo S).X] := fun h => by
  obtain ⟨T', g, b, hg, hb⟩ := h (𝟙_ (Over S)) (GroupScheme.zTwoGen S)
  exact GroupScheme.zTwoGen_ne_one g hg (hb.trans (by rw [toUnit_unique b (toUnit T')]; rfl))

/-- Characterisation: a homomorphism that is an fppf morphism is fppf-surjective (pull back
along it). Catalogue: nt-def-fppf-surjective-homomorphism-of-group-schemes. -/
theorem GroupScheme.isFppfSurjective_of_fppf {B C : Over S} (f : B ⟶ C) [Fppf f.left] :
    GroupScheme.IsFppfSurjective f := fun T c =>
  ⟨Over.mk (pullback.fst c.left f.left ≫ T.hom), Over.homMk (pullback.fst c.left f.left) rfl,
    Over.homMk (pullback.snd c.left f.left) (by
      simp only [Over.mk_hom]; rw [← Over.w f, ← Over.w c, ← pullback.condition_assoc]),
    (show Fppf (pullback.fst c.left f.left) from
      @Fppf.mk _ _ _ inferInstance inferInstance inferInstance),
    Over.OverMorphism.ext pullback.condition⟩

/-- `1 → A --id--> A` is exact at `A`. Catalogue: nt-def-exact-sequence-of-group-schemes. -/
theorem GroupScheme.exactAt_one_id (A : Over S) [GrpObj A] : GroupScheme.ExactAt η[A] (𝟙 A) :=
  ⟨by rw [Category.comp_id, Hom.one_def, toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _),
      Category.id_comp],
    fun T c => ⟨T, 𝟙 T, toUnit T, GroupScheme.fppf_id T.left, by
      refine pullback.hom_ext ?_ (toUnit_unique _ _)
      rw [Category.id_comp, Category.assoc, pullback.lift_fst]
      have h := pullback.condition (f := 𝟙 A) (g := η[A])
      rw [Category.comp_id] at h
      rw [h, ← Category.assoc, toUnit_unique (c ≫ pullback.snd _ _) (toUnit T)]⟩⟩

/-- Non-instance: over `S ≠ ∅`, `1 → (ℤ/2)_S → 1` is not exact at `(ℤ/2)_S` (a complex, not exact).
Catalogue: nt-def-exact-sequence-of-group-schemes. -/
theorem GroupScheme.not_exactAt_one_toUnit_zTwo [Nonempty S] :
    ¬ GroupScheme.ExactAt η[(GroupScheme.zTwo S).X] (toUnit (GroupScheme.zTwo S).X) := by
  intro hex
  obtain ⟨_, hs⟩ := hex
  obtain ⟨T', g, b, hg, hb⟩ := hs (𝟙_ (Over S))
    (pullback.lift (GroupScheme.zTwoGen S) (toUnit _) (toUnit_unique _ _))
  apply GroupScheme.zTwoGen_ne_one g hg
  have h := congrArg (· ≫ pullback.fst (toUnit (GroupScheme.zTwo S).X) η[𝟙_ (Over S)]) hb
  simp only [Category.assoc, pullback.lift_fst] at h
  rw [h, toUnit_unique b (toUnit T')]
  rfl

/-- `A --id--> A → 1`: `A` is an extension of the trivial group by `A` (`A/A = 1`).
Catalogue: nt-def-quotient-group-scheme-extension-of-group-schemes. -/
theorem GroupScheme.isExtension_id_toUnit (A : Over S) [GrpObj A] :
    GroupScheme.IsExtension (𝟙 A) (toUnit A) where
  comp_eq_one := toUnit_unique _ _
  isIso_lift := ⟨⟨pullback.fst _ _, pullback.lift_fst _ _ _,
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, Category.comp_id,
      Category.id_comp]) (toUnit_unique _ _)⟩⟩
  surjective T c := ⟨T, 𝟙 T, toUnit T ≫ η[A], GroupScheme.fppf_id T.left, toUnit_unique _ _⟩

/-- Non-instance: over `S ≠ ∅`, `1 → 1 → (ℤ/2)_S` is not an extension (the trivial kernel is
right, but the unit `1 → (ℤ/2)_S` is not fppf-surjective).
Catalogue: nt-def-quotient-group-scheme-extension-of-group-schemes. -/
theorem GroupScheme.not_isExtension_one_zTwo [Nonempty S] :
    ¬ GroupScheme.IsExtension (𝟙 (𝟙_ (Over S))) η[(GroupScheme.zTwo S).X] :=
  fun h => GroupScheme.not_isFppfSurjective_one_zTwo h.surjective

/-- Degenerate: `B` (fppf) with the identity is a cokernel of `1 → B`.
Catalogue: nt-def-cokernel-of-a-group-scheme-homomorphism. -/
theorem GroupScheme.isCokernel_one_id (B : Over S) [GrpObj B] (hB : GroupScheme.IsFppf B) :
    GroupScheme.IsCokernel η[B] (𝟙 B) :=
  ⟨hB, GroupScheme.exactAt_one_id B,
    fun T c => ⟨T, 𝟙 T, c, GroupScheme.fppf_id T.left,
      by simp only [Category.id_comp, Category.comp_id]⟩⟩

/-- Non-instance: over `S ≠ ∅`, `1 → (ℤ/2)_S` is not a cokernel of `1 → 1` (not surjective).
Catalogue: nt-def-cokernel-of-a-group-scheme-homomorphism. -/
theorem GroupScheme.not_isCokernel_one_zTwo [Nonempty S] :
    ¬ GroupScheme.IsCokernel (𝟙 (𝟙_ (Over S))) η[(GroupScheme.zTwo S).X] :=
  fun h => GroupScheme.not_isFppfSurjective_one_zTwo h.surjective

end AlgebraicGeometry

namespace Given_b791f0e9

namespace GivenExample

open CategoryTheory AlgebraicGeometry in
def target : Prop :=
  ∃ (i : (GroupScheme.mu (Spec (CommRingCat.of ℚ)) 2).X ⟶ (GroupScheme.mu (Spec (CommRingCat.of ℚ)) 0).X)
    (q : (GroupScheme.mu (Spec (CommRingCat.of ℚ)) 0).X ⟶ (GroupScheme.mu (Spec (CommRingCat.of ℚ)) 0).X)
    (_ : IsMonHom i) (_ : IsMonHom q),
    GroupScheme.IsExtension i q ∧ GroupScheme.IsCokernel i q

end GivenExample

namespace KummerProof

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj Obj

universe v₁ v₂ u₁ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]

lemma isPullback_map_unit (F : C ⥤ D) [F.Monoidal] [PreservesLimitsOfShape WalkingCospan F]
    {A B G : C} [MonObj G] (i : A ⟶ B) (q : B ⟶ G)
    (h : IsPullback i (toUnit A) q η[G]) :
    IsPullback (F.map i) (toUnit (F.obj A)) (F.map q) η[F.obj G] := by
  have h' := h.map F
  refine h'.of_iso (Iso.refl _) (Iso.refl _) (asIso (Functor.LaxMonoidal.ε F)).symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp
  · exact toUnit_unique _ _
  · simp
  · simp

lemma isIso_lift_of_isPullback {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {P X Y Z : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p₁ p₂ f g) (w : p₁ ≫ f = p₂ ≫ g) : IsIso (pullback.lift p₁ p₂ w) := by
  have : pullback.lift p₁ p₂ w = h.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
    · rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  rw [this]
  infer_instance

end General

section FppfGeneral

lemma fppf_of_isPullback {X Y X' Y' : Scheme.{u}} {f' : X' ⟶ X} {g' : X' ⟶ Y'} {g : X ⟶ Y}
    {f : Y' ⟶ Y} (h : IsPullback f' g' g f) (hg : Fppf g) : Fppf g' :=
  { toFlat := MorphismProperty.of_isPullback (P := @Flat) h hg.toFlat
    toSurjective := MorphismProperty.of_isPullback (P := @Surjective) h hg.toSurjective
    toLocallyOfFinitePresentation :=
      MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h
        hg.toLocallyOfFinitePresentation }

lemma fppf_id (X : Scheme.{u}) : Fppf (𝟙 X) :=
  { toFlat := @HasRingHomProperty.of_isOpenImmersion @Flat _ _ _ _ (𝟙 X)
      RingHom.Flat.containsIdentities (@IsOpenImmersion.of_isIso _ _ (𝟙 X) (IsIso.id X))
    toSurjective := ⟨fun x => ⟨x, rfl⟩⟩
    toLocallyOfFinitePresentation :=
      @HasRingHomProperty.of_isOpenImmersion @LocallyOfFinitePresentation _ _ _ _ (𝟙 X)
        RingHom.finitePresentation_holdsForLocalizationAway.containsIdentities
        (@IsOpenImmersion.of_isIso _ _ (𝟙 X) (IsIso.id X)) }

variable {S : Scheme.{u}}

lemma isFppfSurjective_of_fppf {B C : Over S} (q : B ⟶ C) (hq : Fppf q.left) :
    GroupScheme.IsFppfSurjective q := by
  intro T c
  refine ⟨pullback c q, pullback.fst c q, pullback.snd c q, ?_, pullback.condition⟩
  have h := (IsPullback.of_hasPullback c q).map (Over.forget S)
  exact fppf_of_isPullback h.flip hq

lemma isFppfSurjective_of_isIso {B C : Over S} (f : B ⟶ C) [IsIso f] :
    GroupScheme.IsFppfSurjective f := by
  intro T c
  refine ⟨T, 𝟙 T, c ≫ inv f, fppf_id _, ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

lemma pullback_map_left_isPullback {X S' : Scheme.{u}} (f : S' ⟶ X) {A B : Over X} (k : A ⟶ B) :
    IsPullback (pullback.fst A.hom f) ((Over.pullback f).map k).left k.left
      (pullback.fst B.hom f) := by
  have t : IsPullback (pullback.fst B.hom f) (pullback.snd B.hom f) B.hom f :=
    IsPullback.of_hasPullback _ _
  have s : IsPullback (pullback.fst A.hom f) (pullback.snd A.hom f) A.hom f :=
    IsPullback.of_hasPullback _ _
  have e1 : ((Over.pullback f).map k).left ≫ pullback.snd B.hom f = pullback.snd A.hom f :=
    pullback.lift_snd _ _ _
  have e2 : k.left ≫ B.hom = A.hom := Over.w k
  have s' : IsPullback (pullback.fst A.hom f)
      (((Over.pullback f).map k).left ≫ pullback.snd B.hom f) (k.left ≫ B.hom) f := by
    rw [e1, e2]; exact s
  refine IsPullback.of_bot s' ?_ t
  exact (pullback.lift_fst _ _ _).symm

lemma fppf_pullback_map {X S' : Scheme.{u}} (f : S' ⟶ X) {A B : Over X} (k : A ⟶ B)
    (hk : Fppf k.left) : Fppf ((Over.pullback f).map k).left :=
  fppf_of_isPullback (pullback_map_left_isPullback f k) hk

lemma fppf_pullback_obj {X S' : Scheme.{u}} (f : S' ⟶ X) (A : Over X)
    (hA : Fppf A.hom) : Fppf ((Over.pullback f).obj A).hom :=
  fppf_of_isPullback (IsPullback.of_hasPullback A.hom f) hA

end FppfGeneral

/-- doubling map ℤ → ℤ, multiplicative version -/
def dbl : Multiplicative (ZMod 0) →* Multiplicative (ZMod 0) :=
  AddMonoidHom.toMultiplicative ((2 : ℕ) • AddMonoidHom.id (ZMod 0))

/-- reduction map ℤ → ℤ/2 -/
def red : Multiplicative (ZMod 0) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

lemma dbl_apply (x : Multiplicative (ZMod 0)) : dbl x = x * x := by
  change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd x) = _
  rw [two_nsmul]
  rfl

lemma red_surjective : Function.Surjective red := by
  intro y
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd k, hk⟩

lemma red_dbl (x : Multiplicative (ZMod 0)) : red (dbl x) = 1 := by
  rw [dbl_apply, map_mul]
  have key : ∀ y : ZMod 2, y + y = 0 := by decide
  obtain ⟨y, hy⟩ : ∃ y : ZMod 2, red x = Multiplicative.ofAdd y := ⟨_, rfl⟩
  rw [hy, ← ofAdd_add, key]; rfl

/-- the generator -/
def gen : Multiplicative (ZMod 0) := Multiplicative.ofAdd (1 : ℤ)

lemma monoidHom_ext_gen {M : Type*} [Monoid M] {f g : Multiplicative (ZMod 0) →* M}
    (h : f gen = g gen) : f = g :=
  MonoidHom.ext_mint h

/-- the descent hom -/
def descHom {W : Type*} [Monoid W] (w : W) (hw : w ^ 2 = 1) : Multiplicative (ZMod 2) →* W where
  toFun x := w ^ (Multiplicative.toAdd x).val
  map_one' := by
    change w ^ (0 : ZMod 2).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    change w ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hw]

lemma descHom_red_gen {W : Type*} [Monoid W] (w : W) (hw : w ^ 2 = 1) :
    descHom w hw (red gen) = w := by
  change w ^ ((1 : ℤ) : ZMod 2).val = w
  have : (((1 : ℤ) : ZMod 2)).val = 1 := by decide
  rw [this, pow_one]

instance monoidFG_zmod0 : Monoid.FG (Multiplicative (ZMod 0)) := inferInstanceAs (Monoid.FG (Multiplicative ℤ))

section Ring
variable (R : Type u) [CommRing R]

/-- The group algebra `R[ℤ]`. -/
abbrev A0 := MonoidAlgebra R (Multiplicative (ZMod 0))
/-- The group algebra `R[ℤ/2]`. -/
abbrev A2 := MonoidAlgebra R (Multiplicative (ZMod 2))

/-- `T ↦ T^2` -/
noncomputable abbrev sqHom : A0 R →ₐc[R] A0 R := MonoidAlgebra.mapDomainBialgHom R dbl
/-- `R[ℤ] → R[ℤ/2]` -/
noncomputable abbrev piHom : A0 R →ₐc[R] A2 R := MonoidAlgebra.mapDomainBialgHom R red

variable {R} in
lemma sq_gen_of_comm {W : Type u} [CommRing W] (f : A0 R →+* W) (g : R →+* W)
    (h : f.comp (sqHom R : A0 R →+* A0 R) =
      g.comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)) :
    f (MonoidAlgebra.single gen 1) ^ 2 = 1 := by
  have h1 := congrArg (fun φ : A0 R →+* W => φ (MonoidAlgebra.single gen 1)) h
  simp only [RingHom.comp_apply] at h1
  have e1 : (sqHom R : A0 R →+* A0 R) (MonoidAlgebra.single gen 1) =
      MonoidAlgebra.single gen 1 ^ 2 := by
    change (sqHom R) (MonoidAlgebra.single gen 1) = _
    rw [MonoidAlgebra.mapDomainBialgHom_single, dbl_apply, MonoidAlgebra.single_pow, one_pow,
      pow_two]
  have e2 : (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R) (MonoidAlgebra.single gen 1) = 1 := by
    change Coalgebra.counit (MonoidAlgebra.single gen (1 : R)) = (1 : R)
    simp
  rw [e1, e2, map_pow, map_one] at h1
  exact h1

variable {R} in
lemma single_one_of_comm {W : Type u} [CommRing W] (f : A0 R →+* W) (g : R →+* W)
    (h : f.comp (sqHom R : A0 R →+* A0 R) =
      g.comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)) (r : R) :
    f (MonoidAlgebra.single 1 r) = g r := by
  have h1 := congrArg (fun φ : A0 R →+* W => φ (MonoidAlgebra.single 1 r)) h
  simp only [RingHom.comp_apply] at h1
  have e1 : (sqHom R : A0 R →+* A0 R) (MonoidAlgebra.single 1 r) = MonoidAlgebra.single 1 r := by
    change (sqHom R) (MonoidAlgebra.single 1 r) = _
    rw [MonoidAlgebra.mapDomainBialgHom_single, map_one]
  have e2 : (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R) (MonoidAlgebra.single 1 r) = r := by
    change Coalgebra.counit (MonoidAlgebra.single (1 : Multiplicative (ZMod 0)) (r : R)) = (r : R)
    simp
  rw [e1, e2] at h1
  exact h1

variable {R} in
/-- the descended ring hom -/
noncomputable def descRingHom {W : Type u} [CommRing W] (f : A0 R →+* W) (g : R →+* W)
    (h : f.comp (sqHom R : A0 R →+* A0 R) =
      g.comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)) :
    A2 R →+* W :=
  MonoidAlgebra.liftNCRingHom g (descHom (f (MonoidAlgebra.single gen 1)) (sq_gen_of_comm f g h))
    (fun _ _ => Commute.all _ _)

variable {R} in
lemma descRingHom_comp_pi {W : Type u} [CommRing W] (f : A0 R →+* W) (g : R →+* W)
    (h : f.comp (sqHom R : A0 R →+* A0 R) =
      g.comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)) :
    (descRingHom f g h).comp (piHom R : A0 R →+* A2 R) = f := by
  apply MonoidAlgebra.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    change descRingHom f g h ((piHom R) (MonoidAlgebra.single 1 r)) = f (MonoidAlgebra.single 1 r)
    rw [MonoidAlgebra.mapDomainBialgHom_single, map_one, single_one_of_comm f g h, descRingHom,
      MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
  · apply monoidHom_ext_gen
    change descRingHom f g h ((piHom R) (MonoidAlgebra.single gen 1)) =
      f (MonoidAlgebra.single gen 1)
    rw [MonoidAlgebra.mapDomainBialgHom_single, descRingHom,
      MonoidAlgebra.liftNCRingHom_single, map_one, one_mul, descHom_red_gen]

variable {R} in
lemma descRingHom_comp_algebraMap {W : Type u} [CommRing W] (f : A0 R →+* W) (g : R →+* W)
    (h : f.comp (sqHom R : A0 R →+* A0 R) =
      g.comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)) :
    (descRingHom f g h).comp (algebraMap R (A2 R)) = g := by
  refine RingHom.ext fun r => ?_
  change descRingHom f g h (MonoidAlgebra.single 1 r) = g r
  rw [descRingHom, MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]

variable {R} in
lemma ringHom_ext_A2 {W : Type u} [CommRing W] (m₁ m₂ : A2 R →+* W)
    (h1 : m₁.comp (piHom R : A0 R →+* A2 R) = m₂.comp (piHom R : A0 R →+* A2 R))
    (h2 : m₁.comp (algebraMap R (A2 R)) = m₂.comp (algebraMap R (A2 R))) : m₁ = m₂ := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    exact congrArg (fun φ : R →+* W => φ r) h2
  · intro x
    obtain ⟨y, rfl⟩ := red_surjective x
    have := congrArg (fun φ : A0 R →+* W => φ (MonoidAlgebra.single y 1)) h1
    simp only [RingHom.comp_apply] at this
    have e : (piHom R : A0 R →+* A2 R) (MonoidAlgebra.single y 1) =
        MonoidAlgebra.single (red y) 1 :=
      MonoidAlgebra.mapDomainBialgHom_single _ _ _
    rw [e] at this
    exact this

theorem isPushout_ring :
    IsPushout (CommRingCat.ofHom (sqHom R : A0 R →+* A0 R))
      (CommRingCat.ofHom (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R))
      (CommRingCat.ofHom (piHom R : A0 R →+* A2 R))
      (CommRingCat.ofHom (algebraMap R (A2 R))) := by
  have w : CommRingCat.ofHom (sqHom R : A0 R →+* A0 R) ≫
      CommRingCat.ofHom (piHom R : A0 R →+* A2 R) =
      CommRingCat.ofHom (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R) ≫
        CommRingCat.ofHom (algebraMap R (A2 R)) := by
    apply CommRingCat.hom_ext
    change (piHom R : A0 R →+* A2 R).comp (sqHom R : A0 R →+* A0 R) =
      (algebraMap R (A2 R)).comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)
    apply MonoidAlgebra.ringHom_ext
    · intro r
      change (piHom R) ((sqHom R) (MonoidAlgebra.single 1 r)) =
        algebraMap R (A2 R)
          (Coalgebra.counit (MonoidAlgebra.single (1 : Multiplicative (ZMod 0)) (r : R)))
      rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.mapDomainBialgHom_single, map_one,
        map_one]
      simp
    · intro m
      change (piHom R) ((sqHom R) (MonoidAlgebra.single m 1)) =
        algebraMap R (A2 R) (Coalgebra.counit (MonoidAlgebra.single m (1 : R)))
      rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.mapDomainBialgHom_single, red_dbl]
      simp
  have hcond : ∀ s : PushoutCocone (CommRingCat.ofHom (sqHom R : A0 R →+* A0 R))
      (CommRingCat.ofHom (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R)),
      s.inl.hom.comp (sqHom R : A0 R →+* A0 R) =
        s.inr.hom.comp (Bialgebra.counitAlgHom R (A0 R) : A0 R →+* R) := by
    intro s
    exact congrArg CommRingCat.Hom.hom s.condition
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (descRingHom s.inl.hom s.inr.hom (hcond s))) ?_ ?_ ?_⟩⟩
  · intro s
    ext1
    exact descRingHom_comp_pi s.inl.hom s.inr.hom (hcond s)
  · intro s
    ext1
    exact descRingHom_comp_algebraMap s.inl.hom s.inr.hom (hcond s)
  · intro s m h1 h2
    ext1
    apply ringHom_ext_A2
    · exact (congrArg CommRingCat.Hom.hom h1).trans
        (descRingHom_comp_pi s.inl.hom s.inr.hom (hcond s)).symm
    · exact (congrArg CommRingCat.Hom.hom h2).trans
        (descRingHom_comp_algebraMap s.inl.hom s.inr.hom (hcond s)).symm

/-- the element `T` -/
noncomputable def T : A0 R := MonoidAlgebra.single gen 1
/-- the element `T⁻¹` -/
noncomputable def Tinv : A0 R := MonoidAlgebra.single gen⁻¹ 1

lemma T_mul_Tinv : T R * Tinv R = 1 := by
  rw [T, Tinv, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def]

lemma sqHom_T : (sqHom R : A0 R →+* A0 R) (T R) = T R ^ 2 := by
  change (sqHom R) (MonoidAlgebra.single gen 1) = _
  rw [MonoidAlgebra.mapDomainBialgHom_single, dbl_apply, T, MonoidAlgebra.single_pow, one_pow,
    pow_two]

/-- the polynomial `X^2 - T` -/
noncomputable def pol : Polynomial (A0 R) := Polynomial.X ^ 2 - Polynomial.C (T R)

lemma pol_monic : (pol R).Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)

lemma pol_natDegree [Nontrivial R] : (pol R).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C

lemma root_sq : AdjoinRoot.root (pol R) ^ 2 = AdjoinRoot.of (pol R) (T R) := by
  have h := AdjoinRoot.eval₂_root (pol R)
  rw [pol, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    sub_eq_zero] at h
  exact h

/-- the root as a unit -/
noncomputable def rootUnit : (AdjoinRoot (pol R))ˣ where
  val := AdjoinRoot.root (pol R)
  inv := AdjoinRoot.root (pol R) * AdjoinRoot.of (pol R) (Tinv R)
  val_inv := by
    rw [← mul_assoc, ← pow_two, root_sq, ← map_mul, T_mul_Tinv, map_one]
  inv_val := by
    rw [mul_comm, ← mul_assoc, ← pow_two, root_sq, ← map_mul, T_mul_Tinv, map_one]

/-- the map `AdjoinRoot (X^2 - T) → R[ℤ]` -/
noncomputable def phi : AdjoinRoot (pol R) →+* A0 R :=
  AdjoinRoot.lift (sqHom R : A0 R →+* A0 R) (T R) (by
    rw [pol, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sqHom_T, sub_self])

/-- the inverse map -/
noncomputable def psi : A0 R →+* AdjoinRoot (pol R) :=
  MonoidAlgebra.liftNCRingHom ((AdjoinRoot.of (pol R)).comp (algebraMap R (A0 R)))
    ((Units.coeHom _).comp (zpowersHom _ (rootUnit R))) (fun _ _ => Commute.all _ _)

lemma psi_single_one (r : R) :
    psi R (MonoidAlgebra.single 1 r) = AdjoinRoot.of (pol R) (algebraMap R (A0 R) r) := by
  rw [psi, MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
  rfl

lemma psi_T : psi R (T R) = AdjoinRoot.root (pol R) := by
  rw [psi, T, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  change ((rootUnit R) ^ (1 : ℤ) : (AdjoinRoot (pol R))ˣ).val = _
  rw [zpow_one]
  rfl

lemma phi_comp_psi : (phi R).comp (psi R) = RingHom.id _ := by
  apply MonoidAlgebra.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    change phi R (psi R (MonoidAlgebra.single 1 r)) = MonoidAlgebra.single 1 r
    rw [psi_single_one, phi, AdjoinRoot.lift_of]
    change (sqHom R) (MonoidAlgebra.single 1 r) = _
    rw [MonoidAlgebra.mapDomainBialgHom_single, map_one]
  · apply monoidHom_ext_gen
    change phi R (psi R (T R)) = T R
    rw [psi_T, phi, AdjoinRoot.lift_root]

lemma psi_comp_sq : (psi R).comp (sqHom R : A0 R →+* A0 R) = AdjoinRoot.of (pol R) := by
  apply MonoidAlgebra.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    change psi R ((sqHom R) (MonoidAlgebra.single 1 r)) =
      AdjoinRoot.of (pol R) (MonoidAlgebra.single 1 r)
    rw [MonoidAlgebra.mapDomainBialgHom_single, map_one, psi_single_one]
    rfl
  · apply monoidHom_ext_gen
    change psi R ((sqHom R : A0 R →+* A0 R) (T R)) = AdjoinRoot.of (pol R) (T R)
    rw [sqHom_T, map_pow, psi_T, root_sq]

lemma psi_comp_phi : (psi R).comp (phi R) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, phi, AdjoinRoot.lift_comp_of, psi_comp_sq]
    rfl
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [phi, AdjoinRoot.lift_root, psi_T]

lemma phi_bijective : Function.Bijective (phi R) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨psi R, fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun f : AdjoinRoot (pol R) →+* AdjoinRoot (pol R) => f x) (psi_comp_phi R)
  · exact congrArg (fun f : A0 R →+* A0 R => f x) (phi_comp_psi R)

lemma faithfullyFlat_of [Nontrivial R] : (AdjoinRoot.of (pol R)).FaithfullyFlat := by
  rw [← AdjoinRoot.algebraMap_eq, RingHom.faithfullyFlat_algebraMap_iff]
  have hne : Nonempty (Fin (pol R).natDegree) := by
    rw [pol_natDegree]
    exact ⟨0⟩
  exact Module.FaithfullyFlat.of_linearEquiv _ _ (AdjoinRoot.powerBasisAux' (pol_monic R)).repr

theorem sq_faithfullyFlat [Nontrivial R] : (sqHom R : A0 R →+* A0 R).FaithfullyFlat := by
  have h : (sqHom R : A0 R →+* A0 R) = (phi R).comp (AdjoinRoot.of (pol R)) := by
    rw [phi, AdjoinRoot.lift_comp_of]
  rw [h]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ (faithfullyFlat_of R)
    (RingHom.FaithfullyFlat.of_bijective (phi_bijective R))

lemma finitePresentation_A0 [IsNoetherianRing R] : Algebra.FinitePresentation R (A0 R) :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

lemma sq_finitePresentation [IsNoetherianRing R] :
    (sqHom R : A0 R →+* A0 R).FinitePresentation := by
  have : Algebra.FinitePresentation R (A0 R) := finitePresentation_A0 R
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap R (A0 R))
  · have h : (sqHom R : A0 R →+* A0 R).comp (algebraMap R (A0 R)) = algebraMap R (A0 R) :=
      AlgHom.comp_algebraMap (sqHom R : A0 R →ₐ[R] A0 R)
    rw [h, RingHom.finitePresentation_algebraMap]
    infer_instance
  · rw [RingHom.finiteType_algebraMap]
    infer_instance

lemma algebraMap_faithfullyFlat : (algebraMap R (A0 R)).FaithfullyFlat := by
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.of_linearEquiv _ _ (MonoidAlgebra.coeffLinearEquiv R)

lemma algebraMap_finitePresentation [IsNoetherianRing R] :
    (algebraMap R (A0 R)).FinitePresentation := by
  rw [RingHom.finitePresentation_algebraMap]
  exact finitePresentation_A0 R

end Ring

section OverSpec

variable {R : CommRingCat.{u}}

/-- The morphism of group schemes attached to a morphism of Hopf algebras. -/
noncomputable def homOfBialgHom {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra R A]
    [HopfAlgebra R B] (f : A →ₐc[R] B) :
    (hopfSpec R).obj (op (CommHopfAlgCat.of R B)) ⟶ (hopfSpec R).obj (op (CommHopfAlgCat.of R A)) :=
  (hopfSpec R).map (CommHopfAlgCat.ofHom f).op

/-- The morphism of group schemes attached to a morphism of Hopf algebras, as a morphism in
`Over (Spec R)`. -/
noncomputable def homOfBialgHom' {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra R A]
    [HopfAlgebra R B] (f : A →ₐc[R] B) :
    (Spec (.of B)).asOver (Spec R) ⟶ (Spec (.of A)).asOver (Spec R) :=
  (homOfBialgHom f).hom.hom

instance isMonHom_homOfBialgHom' {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra R A]
    [HopfAlgebra R B] (f : A →ₐc[R] B) : IsMonHom (homOfBialgHom' f) :=
  inferInstanceAs (IsMonHom (homOfBialgHom f).hom.hom)

variable (R)

/-- `𝔾_m` over `Spec R` -/
noncomputable abbrev G0 : Over (Spec R) := (Spec (.of (A0 R))).asOver (Spec R)
/-- `μ₂` over `Spec R` -/
noncomputable abbrev G2 : Over (Spec R) := (Spec (.of (A2 R))).asOver (Spec R)

/-- squaring on `𝔾_m` -/
noncomputable def q₀ : G0 R ⟶ G0 R := homOfBialgHom' (sqHom R)
/-- the inclusion `μ₂ → 𝔾_m` -/
noncomputable def i₀ : G2 R ⟶ G0 R := homOfBialgHom' (piHom R)

instance isMonHom_q₀ : IsMonHom (q₀ R) := inferInstanceAs (IsMonHom (homOfBialgHom' (sqHom R)))
instance isMonHom_i₀ : IsMonHom (i₀ R) := inferInstanceAs (IsMonHom (homOfBialgHom' (piHom R)))

theorem isPullback_left :
    IsPullback (i₀ R).left (toUnit (G2 R)).left (q₀ R).left η[G0 R].left :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_ring R)

theorem isPullback₀ : IsPullback (i₀ R) (toUnit (G2 R)) (q₀ R) η[G0 R] := by
  have h := isPullback_left R
  exact IsPullback.of_map (Over.forget (Spec R)) (Over.OverMorphism.ext h.w) h

lemma fppf_q₀_left [Nontrivial R] [IsNoetherianRing R] : Fppf (q₀ R).left := by
  have h1 := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (sqHom R : A0 R →+* A0 R))).mpr (sq_faithfullyFlat R)
  exact
    { toFlat := h1.1
      toSurjective := h1.2
      toLocallyOfFinitePresentation :=
        (LocallyOfFinitePresentation.SpecMap_iff _).mpr (sq_finitePresentation R) }

lemma fppf_G0_hom [IsNoetherianRing R] : Fppf (G0 R).hom := by
  have h1 := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R (A0 R)))).mpr (algebraMap_faithfullyFlat R)
  exact
    { toFlat := h1.1
      toSurjective := h1.2
      toLocallyOfFinitePresentation :=
        (LocallyOfFinitePresentation.SpecMap_iff _).mpr (algebraMap_finitePresentation R) }

end OverSpec

section Main

variable (S : Scheme.{u})

/-- the inclusion `μ₂ → 𝔾_m` over `S` -/
noncomputable def iS : (GroupScheme.mu S 2).X ⟶ (GroupScheme.mu S 0).X :=
  (Over.pullback S.toSpecΓ).map (i₀ Γ(S, ⊤))

/-- squaring on `𝔾_m` over `S` -/
noncomputable def qS : (GroupScheme.mu S 0).X ⟶ (GroupScheme.mu S 0).X :=
  (Over.pullback S.toSpecΓ).map (q₀ Γ(S, ⊤))

instance isMonHom_iS : IsMonHom (iS S) :=
  (inferInstance : IsMonHom ((Over.pullback S.toSpecΓ).map (i₀ Γ(S, ⊤))))

instance isMonHom_qS : IsMonHom (qS S) :=
  (inferInstance : IsMonHom ((Over.pullback S.toSpecΓ).map (q₀ Γ(S, ⊤))))

lemma isPullback_S : IsPullback (iS S) (toUnit _) (qS S) η[(GroupScheme.mu S 0).X] :=
  isPullback_map_unit (Over.pullback S.toSpecΓ) (i₀ Γ(S, ⊤)) (q₀ Γ(S, ⊤)) (isPullback₀ Γ(S, ⊤))

lemma iS_qS : iS S ≫ qS S = 1 := (isPullback_S S).w

lemma isFppfSurjective_qS [Nontrivial Γ(S, ⊤)] [IsNoetherianRing Γ(S, ⊤)] :
    GroupScheme.IsFppfSurjective (qS S) :=
  isFppfSurjective_of_fppf _ (fppf_pullback_map _ _ (fppf_q₀_left Γ(S, ⊤)))

lemma isFppf_mu0 [IsNoetherianRing Γ(S, ⊤)] : GroupScheme.IsFppf (GroupScheme.mu S 0).X :=
  fppf_pullback_obj _ _ (fppf_G0_hom Γ(S, ⊤))

theorem isExtension [Nontrivial Γ(S, ⊤)] [IsNoetherianRing Γ(S, ⊤)] :
    GroupScheme.IsExtension (iS S) (qS S) where
  comp_eq_one := iS_qS S
  isIso_lift := isIso_lift_of_isPullback (isPullback_S S) _
  surjective := isFppfSurjective_qS S

theorem isCokernel [Nontrivial Γ(S, ⊤)] [IsNoetherianRing Γ(S, ⊤)] :
    GroupScheme.IsCokernel (iS S) (qS S) where
  isFppf := isFppf_mu0 S
  exactAt :=
    haveI := isIso_lift_of_isPullback (isPullback_S S) ((iS_qS S).trans Hom.one_def)
    ⟨iS_qS S, isFppfSurjective_of_isIso _⟩
  surjective := isFppfSurjective_qS S

theorem main [Nontrivial Γ(S, ⊤)] [IsNoetherianRing Γ(S, ⊤)] :
    ∃ (i : (GroupScheme.mu S 2).X ⟶ (GroupScheme.mu S 0).X)
      (q : (GroupScheme.mu S 0).X ⟶ (GroupScheme.mu S 0).X)
      (_ : IsMonHom i) (_ : IsMonHom q),
      GroupScheme.IsExtension i q ∧ GroupScheme.IsCokernel i q :=
  ⟨iS S, qS S, inferInstance, inferInstance, isExtension S, isCokernel S⟩

end Main

end KummerProof

namespace KummerProof

open AlgebraicGeometry

/-- global sections of `Spec ℚ` -/
noncomputable def gammaEquiv : Γ(Spec (CommRingCat.of ℚ), ⊤) ≃+* ℚ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv

instance nontrivial_gamma : Nontrivial Γ(Spec (CommRingCat.of ℚ), ⊤) := gammaEquiv.toEquiv.nontrivial

lemma isNoetherianRing_rat : IsNoetherianRing ℚ := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  rcases Ideal.eq_bot_or_top I with h | h
  · rw [h]; exact Submodule.fg_bot
  · rw [h]; exact ⟨{1}, by simp⟩

instance isNoetherianRing_gamma : IsNoetherianRing Γ(Spec (CommRingCat.of ℚ), ⊤) :=
  @isNoetherianRing_of_ringEquiv ℚ _ _ _ gammaEquiv.symm isNoetherianRing_rat

end KummerProof

theorem GivenExample.solution : GivenExample.target := KummerProof.main (AlgebraicGeometry.Spec (CommRingCat.of ℚ))

/-- The closed term that `GivenExample.solution` above gives for `IsExtension`, read off its proof term
and written out. -/
theorem example_IsExtension : type_of% (And.left (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))) :=
  And.left (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))

/-- The closed term that `GivenExample.solution` above gives for `IsCokernel`, extracted from its
proof term and written out explicitly. -/
theorem example_IsCokernel : type_of% (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))) :=
  And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))

end Given_b791f0e9

