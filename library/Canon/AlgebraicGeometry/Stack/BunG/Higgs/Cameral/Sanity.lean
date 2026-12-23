import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.SingleObj

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry

namespace CameralSanity

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {𝒱 : Over X} [ModObj 𝒢 𝒱]

/-- Every pair `(F, η)` is a point of `M_C` when `D₁ = D₂ = ∅` (degenerate). Fails if the generic
condition asks `η(x) ∈ D₂` instead of `η(x) ∉ D₂`, or density of the bad locus.
Catalogue: rt-def-stack-m-c. -/
theorem exists_stackMC_empty (a : Bun.WithEquivariantSection p 𝒢 𝒱) :
    ∃ b : StackMC p 𝒢 𝒱 ∅ ∅, b.obj = a :=
  ⟨⟨a, fun _ h => h, fun _ x hx => subset_closure
    ⟨(by
      obtain ⟨f, hf⟩ := a.toBun.torsor.surjective.surj x
      exact ⟨f, fun h => h, hf⟩), hx⟩⟩, rfl⟩

/-- No point of `M_C` has a point `f` of `F` with `η(f) ∈ D₁`, whatever `D₂` is: a pair whose
section meets `D₁` once is excluded. Fails if `D₁` is avoided only generically, or not at all.
Catalogue: rt-def-stack-m-c. -/
theorem stackMC_sec_notMem {D₁ D₂ : Set 𝒱.left} (b : StackMC p 𝒢 𝒱 D₁ D₂)
    (f : b.obj.toBun.torsor.tot.left) (hf : b.obj.sec.left f ∈ D₁) : False :=
  b.property.1 f hf

/-- With `D₂ = univ` a point of `M_C` over `T` has empty `X ×_S T` (exclusion). Fails if the
generic condition is dropped or read as ⸢somewhere⸣ on a single point of `F`.
Catalogue: rt-def-stack-m-c. -/
theorem isEmpty_of_stackMC_univ {D₁ : Set 𝒱.left} (b : StackMC p 𝒢 𝒱 D₁ Set.univ) :
    IsEmpty ((Over.pullback p).obj b.obj.toBun.base).left := by
  refine ⟨fun x => ?_⟩
  have h := b.property.2 (b.obj.toBun.baseProj x) (Set.mem_preimage.2 (Set.mem_singleton _))
  simp only [Set.mem_univ, not_true_eq_false, Set.ofPred_false, Set.image_empty,
    Set.empty_inter, closure_empty, Set.mem_empty_iff_false] at h

/-- A morphism of pairs carries `η` to `η'`: `η' ∘ φ = η`. Fails if the morphisms of the stack
of pairs are all morphisms of `Bun_𝒢`.
Catalogue: rt-def-stack-m-c. -/
theorem hom_tot_comp_sec {a b : Bun.WithEquivariantSection p 𝒢 𝒱} (φ : a ⟶ b) :
    Bun.Hom.tot (Subtype.val φ) ≫ b.sec = a.sec :=
  φ.2

/-- Every pair is a point of `Y_C` when every element is generic (`gen = univ`, degenerate).
Fails if `Y_C` asks `η(x) ∉ gen` generically (the generic locus inverted).
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
theorem exists_stackYC_univ (a : Bun.WithEquivariantSection p 𝒢 𝒱) :
    ∃ b : StackYC p 𝒢 𝒱 Set.univ, b.obj = a :=
  ⟨⟨a, fun _ x hx => subset_closure
    ⟨(by
      obtain ⟨f, hf⟩ := a.toBun.torsor.surjective.surj x
      exact ⟨f, fun h => h (Set.mem_univ _), hf⟩), hx⟩⟩, rfl⟩

/-- With no generic element (`gen = ∅`) a point of `Y_C` over `T` has empty `X ×_S T`
(exclusion). Fails if the genericity condition on `η` is dropped.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
theorem isEmpty_of_stackYC_empty (b : StackYC p 𝒢 𝒱 ∅) :
    IsEmpty ((Over.pullback p).obj b.obj.toBun.base).left := by
  refine ⟨fun x => ?_⟩
  have h := b.property (b.obj.toBun.baseProj x) (Set.mem_preimage.2 (Set.mem_singleton _))
  simp only [Set.compl_empty, Set.mem_univ, not_true_eq_false, Set.ofPred_false, Set.image_empty,
    Set.empty_inter, closure_empty, Set.mem_empty_iff_false] at h

section Gerbe

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {Z P : Sheaf J AddCommGrpCat.{w}}

/-- `BZ → Higgs_0` is injective: the band is a monomorphism. Fails if `band` is only required to
compose to zero with `d` (exactness at the left end dropped).
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem mono_band (E : GroupStackExtension J Z P) : Mono E.band := by
  have := mono_of_isLimit_fork E.isKernel
  rwa [KernelFork.ι_ofι] at this

/-- `pr : Higgs_0 → P` is surjective: the projection is an epimorphism. Fails if `pr` is only
required to kill `d` (exactness at the right end dropped).
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem epi_pr (E : GroupStackExtension J Z P) : Epi E.pr := by
  have := epi_of_isColimit_cofork E.isCokernel
  rwa [CokernelCofork.π_ofπ] at this

/-- With trivial band `Z = 0` the differential is a monomorphism: `H` has no automorphisms and is
its coarse space (degenerate). Fails if `Z` is not the full kernel of `d`.
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem mono_d_of_isZero (E : GroupStackExtension J Z P) (hZ : IsZero Z) : Mono E.d :=
  Preadditive.mono_of_cancel_zero _ fun g hg => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' E.isKernel g hg
    rw [← hl, hZ.eq_of_tgt l 0, zero_comp]

end Gerbe

section GerbeModel

/-- The linear order `Fin 2` satisfies the right Ore condition. -/
lemma rightOreCondition_finTwo : GrothendieckTopology.RightOreCondition (Fin 2) :=
  fun {_ Y Z} _ _ => ⟨min Y Z, homOfLE (min_le_left Y Z), homOfLE (min_le_right Y Z),
    Subsingleton.elim _ _⟩

/-- The atomic topology on `Fin 2` (every nonempty sieve covers). -/
abbrev atomicFinTwo : GrothendieckTopology (Fin 2) :=
  GrothendieckTopology.atomic rightOreCondition_finTwo

/-- The atomic topology on `Fin 2` is not the trivial topology: the sieve on `1` generated by
`0 ⟶ 1` covers, and it does not contain `𝟙 1`.
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem atomicFinTwo_ne_bot : atomicFinTwo ≠ ⊥ := by
  intro h
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hS : Sieve.generate (Presieve.singleton f) ∈ atomicFinTwo 1 :=
    ⟨0, f, ⟨_, 𝟙 _, f, Presieve.singleton_self f, Category.id_comp f⟩⟩
  rw [h, GrothendieckTopology.bot_covering] at hS
  have h1 : (Sieve.generate (Presieve.singleton f)) (𝟙 _) := by rw [hS]; trivial
  obtain ⟨Y, g, k, hk, -⟩ := h1
  cases hk
  exact absurd (leOfHom g) (by decide)

/-- A constant presheaf of abelian groups is a sheaf for the atomic topology on `Fin 2`
(any two arrows of a covering sieve have a common refinement in it). -/
theorem isSheaf_const_atomicFinTwo (A : AddCommGrpCat.{0}) :
    Presheaf.IsSheaf atomicFinTwo ((Functor.const (Fin 2)ᵒᵖ).obj A) := by
  intro E X S hS
  obtain ⟨Y, f, hf⟩ := hS
  intro x hx
  let t : E ⟶ A := x f hf
  refine ⟨t, fun Z g hg => ?_, fun t' ht => ?_⟩
  · have := hx (homOfLE (min_le_left Y Z)) (homOfLE (min_le_right Y Z)) hf hg
      (Subsingleton.elim _ _)
    simpa [t] using this
  · simpa using ht f hf

/-- Constant sheaves on `(Fin 2, atomic)`. -/
def constSheafFinTwo : AddCommGrpCat.{0} ⥤ Sheaf atomicFinTwo AddCommGrpCat.{0} :=
  ObjectProperty.lift _ (Functor.const _) isSheaf_const_atomicFinTwo

instance : constSheafFinTwo.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

instance : PreservesLimitsOfSize.{0, 0} constSheafFinTwo := by
  constructor; intro K _; constructor; intro F
  have : PreservesLimit F (constSheafFinTwo ⋙ sheafToPresheaf atomicFinTwo _) :=
    inferInstanceAs (PreservesLimit F (Functor.const _))
  exact preservesLimit_of_reflects_of_preserves constSheafFinTwo (sheafToPresheaf atomicFinTwo _)

instance : PreservesColimitsOfSize.{0, 0} constSheafFinTwo := by
  constructor; intro K _; constructor; intro F
  have : PreservesColimit F (constSheafFinTwo ⋙ sheafToPresheaf atomicFinTwo _) :=
    inferInstanceAs (PreservesColimit F (Functor.const _))
  exact preservesColimit_of_reflects_of_preserves constSheafFinTwo
    (sheafToPresheaf atomicFinTwo _)

/-- `ℤ/2 → ℤ/4`, `x ↦ 2x`. -/
def twoMulZModTwo : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

/-- Reduction `ℤ/4 → ℤ/2`. -/
def reduceZModFour : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- `ℤ/2 --·2--> ℤ/4 --·2--> ℤ/4`. -/
def bandComplex : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom twoMulZModTwo)
    (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 2)) (by ext x; revert x; decide)

/-- `ℤ/4 --·2--> ℤ/4 --mod 2--> ℤ/2`. -/
def coarseComplex : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 2))
    (AddCommGrpCat.ofHom reduceZModFour) (by ext x; revert x; decide)

instance : Mono bandComplex.f := (AddCommGrpCat.mono_iff_injective _).2
  (show Function.Injective (twoMulZModTwo : ZMod 2 → ZMod 4) by decide)

instance : Epi coarseComplex.g := (AddCommGrpCat.epi_iff_surjective _).2
  (show Function.Surjective (reduceZModFour : ZMod 4 → ZMod 2) by decide)

lemma bandComplex_exact : bandComplex.Exact := bandComplex.ab_exact_iff.2
  (show ∀ x : ZMod 4, 2 * x = 0 → ∃ y : ZMod 2, twoMulZModTwo y = x by decide)

lemma coarseComplex_exact : coarseComplex.Exact := coarseComplex.ab_exact_iff.2
  (show ∀ x : ZMod 4, reduceZModFour x = 0 → ∃ y : ZMod 4, 2 * y = x by decide)

/-- A model `0 → Bℤ/2 → H → ℤ/2 → 0` of `GroupStackExtension`, for the Deligne complex
`[ℤ/4 --·2--> ℤ/4]` of constant sheaves on `Fin 2` with the atomic topology (not `⊥`, by
`atomicFinTwo_ne_bot`). The band `ℤ/2 → ℤ/4` is `x ↦ 2x`, the kernel of `d = ·2`; the coarse
space `ℤ/2` is its cokernel, through reduction mod `2`. Here `d ≠ 0` (`gerbeZModFour_d_ne_zero`),
and neither `band` nor `pr` is an identity (their source and target differ), so the complex is
not literally `[Z --0--> P]`. Via Deligne's `ch`, however, the model is equivalent to the split
gerbe `Bℤ/2 × ℤ/2`: `Sh(Fin 2, atomic; Ab) ≃ Ab` by evaluation at `0`, and
`Ext²_Ab(ℤ/2, ℤ/2) = 0`. Constant presheaves are already sheaves here
(`isSheaf_const_atomicFinTwo`), so the model does not exercise sheafification.
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
def gerbeZModFour : GroupStackExtension atomicFinTwo (constSheafFinTwo.obj (.of (ZMod 2)))
    (constSheafFinTwo.obj (.of (ZMod 2))) where
  obj₁ := constSheafFinTwo.obj (.of (ZMod 4))
  obj₀ := constSheafFinTwo.obj (.of (ZMod 4))
  d := constSheafFinTwo.map (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft 2))
  band := constSheafFinTwo.map (AddCommGrpCat.ofHom twoMulZModTwo)
  pr := constSheafFinTwo.map (AddCommGrpCat.ofHom reduceZModFour)
  band_d := by
    rw [← Functor.map_comp]
    exact (congrArg constSheafFinTwo.map bandComplex.zero).trans (constSheafFinTwo.map_zero _ _)
  d_pr := by
    rw [← Functor.map_comp]
    exact (congrArg constSheafFinTwo.map coarseComplex.zero).trans
      (constSheafFinTwo.map_zero _ _)
  isKernel := KernelFork.mapIsLimit _ bandComplex_exact.fIsKernel constSheafFinTwo
  isCokernel := CokernelCofork.mapIsColimit _ coarseComplex_exact.gIsCokernel constSheafFinTwo

/-- The differential of `gerbeZModFour` is not zero: it is not literally the complex
`[Z --0--> P]`.
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem gerbeZModFour_d_ne_zero : gerbeZModFour.d ≠ 0 := by
  intro h
  have h₁ := congrArg
    (sheafToPresheaf atomicFinTwo _ ⋙ (evaluation _ _).obj (Opposite.op (0 : Fin 2))).map h
  rw [Functor.map_zero] at h₁
  have h₂ := congrArg (fun φ => φ.hom (1 : ZMod 4)) h₁
  exact absurd h₂ (by change ¬ ((2 : ZMod 4) * 1 = 0); decide)

end GerbeModel

section GerbeRegularModel

/-- The group `ℤ/2 = {1, σ}`, written multiplicatively. -/
abbrev CTwo := Multiplicative (ZMod 2)

/-- An arrow of the one-object category `Bℤ/2` as an element of `ℤ/2`. -/
abbrev toCTwo {X Y : SingleObj CTwo} (g : X ⟶ Y) : CTwo := g

/-- The generator `σ` of `ℤ/2`, an arrow of `Bℤ/2`. -/
def sigmaBZTwo : SingleObj.star CTwo ⟶ SingleObj.star CTwo :=
  (Multiplicative.ofAdd (1 : ZMod 2) : CTwo)

/-- `ℤ/2` has two elements. -/
lemma cTwo_cases (g : CTwo) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g; decide

/-- `σ` acts on `A` by `s`, and `1` by the identity. -/
def involAct {A : Type} [AddCommGroup A] (s : A →+ A) (g : CTwo) : A →+ A :=
  if g = 1 then AddMonoidHom.id A else s

/-- For an involution `s`, `involAct s` is an action. -/
lemma involAct_mul {A : Type} [AddCommGroup A] (s : A →+ A) (hs : ∀ a, s (s a) = a)
    (g h : CTwo) (x : A) : involAct s (g * h) x = involAct s g (involAct s h x) := by
  rcases cTwo_cases g with rfl | rfl <;> rcases cTwo_cases h with rfl | rfl <;>
    simp [involAct, hs, ← ofAdd_add, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- An equivariant map commutes with the actions. -/
lemma involAct_comm {A B : Type} [AddCommGroup A] [AddCommGroup B] {s : A →+ A} {t : B →+ B}
    (φ : A →+ B) (hφ : ∀ a, φ (s a) = t (φ a)) (g : CTwo) (x : A) :
    φ (involAct s g x) = involAct t g (φ x) := by
  rcases cTwo_cases g with rfl | rfl <;> simp [involAct, hφ]

/-- `σ` acts by `s`. -/
lemma involAct_sigmaBZTwo {A : Type} [AddCommGroup A] (s : A →+ A) :
    involAct s (toCTwo sigmaBZTwo) = s := by
  rw [involAct, if_neg]
  decide

/-- The `ℤ/2`-module `A` on which `σ` acts by the involution `s`, as a presheaf of abelian
groups on the one-object category `Bℤ/2`. -/
def involPresheaf (A : Type) [AddCommGroup A] (s : A →+ A) (hs : ∀ a, s (s a) = a) :
    (SingleObj CTwo)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj _ := .of A
  map g := AddCommGrpCat.ofHom (involAct s (toCTwo g.unop))
  map_id _ := by ext; simp [involAct]; rfl
  map_comp f g := by
    ext (x : A)
    change involAct s ((toCTwo f.unop) * (toCTwo g.unop)) x =
      involAct s (toCTwo g.unop) (involAct s (toCTwo f.unop) x)
    rw [mul_comm]
    exact involAct_mul s hs _ _ x

/-- An equivariant map of involution modules, as a morphism of presheaves on `Bℤ/2`. -/
def involHom {A B : Type} [AddCommGroup A] [AddCommGroup B] {s : A →+ A} {t : B →+ B}
    {hs : ∀ a, s (s a) = a} {ht : ∀ b, t (t b) = b} (φ : A →+ B) (hφ : ∀ a, φ (s a) = t (φ a)) :
    involPresheaf A s hs ⟶ involPresheaf B t ht where
  app _ := AddCommGrpCat.ofHom φ
  naturality _ _ g := by
    ext (x : A)
    exact involAct_comm φ hφ (toCTwo g.unop) x

/-- The trivial module `F₂`. -/
abbrev trivF2 := involPresheaf (ZMod 2) (AddMonoidHom.id _) fun _ => rfl

/-- The regular module `F₂[ℤ/2] = F₂ × F₂` (`a + bσ ↦ (a, b)`), `σ` swapping the
factors. -/
abbrev regF2 := involPresheaf (ZMod 2 × ZMod 2)
  ((AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)) fun _ => rfl

/-- `F₂ → F₂[ℤ/2]`, `1 ↦ 1 + σ`. -/
def normIncl : ZMod 2 →+ ZMod 2 × ZMod 2 := (AddMonoidHom.id _).prod (AddMonoidHom.id _)

/-- Multiplication by `1 + σ` on `F₂[ℤ/2]`. -/
def normMul : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
  normIncl.comp (AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _)

/-- The augmentation `F₂[ℤ/2] → F₂`. -/
def augF2 : ZMod 2 × ZMod 2 →+ ZMod 2 := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _

/-- Sheaves for `⊥` on `Bℤ/2` (the canonical topology there) are presheaves. -/
abbrev toSheafBZTwo :
    ((SingleObj CTwo)ᵒᵖ ⥤ AddCommGrpCat.{0}) ⥤
      Sheaf (⊥ : GrothendieckTopology (SingleObj CTwo)) AddCommGrpCat.{0} :=
  (sheafBotEquivalence AddCommGrpCat.{0}).inverse

/-- The band `F₂ → F₂[ℤ/2]`, `1 ↦ 1 + σ`. -/
def bandNat : trivF2 ⟶ regF2 := involHom normIncl fun _ => rfl

/-- The differential `1 + σ` of `F₂[ℤ/2]`. -/
def dNat : regF2 ⟶ regF2 := involHom normMul fun x => by
  simp [normMul, normIncl, add_comm]

/-- The augmentation `F₂[ℤ/2] → F₂`. -/
def augNat : regF2 ⟶ trivF2 := involHom augF2 fun x => by simp [augF2, add_comm]

lemma bandNat_dNat : bandNat ≫ dNat = 0 := by
  ext k (x : ZMod 2)
  change normMul (normIncl x) = 0
  revert x; decide

lemma dNat_augNat : dNat ≫ augNat = 0 := by
  ext k (x : ZMod 2 × ZMod 2)
  change augF2 (normMul x) = 0
  revert x; decide

/-- `F₂ --(1+σ)--> F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2]` on the underlying groups. -/
def normComplexAb : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom normIncl) (AddCommGrpCat.ofHom normMul)
    (AddCommGrpCat.ext fun x => by revert x; decide)

/-- `F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2] --aug--> F₂` on the underlying groups. -/
def augComplexAb : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom normMul) (AddCommGrpCat.ofHom augF2)
    (AddCommGrpCat.ext fun x => by revert x; decide)

instance : Mono normComplexAb.f := (AddCommGrpCat.mono_iff_injective _).2
  (show Function.Injective normIncl by decide)

instance : Epi augComplexAb.g := (AddCommGrpCat.epi_iff_surjective _).2
  (show Function.Surjective augF2 by decide)

lemma normComplexAb_exact : normComplexAb.Exact := normComplexAb.ab_exact_iff.2
  (show ∀ x, normMul x = 0 → ∃ y, normIncl y = x by decide)

lemma augComplexAb_exact : augComplexAb.Exact := augComplexAb.ab_exact_iff.2
  (show ∀ x, augF2 x = 0 → ∃ y, normMul y = x by decide)

/-- The band is a kernel of `1 + σ` in presheaves (checked at the object). -/
def bandNatIsKernel : IsLimit (KernelFork.ofι bandNat bandNat_dNat) :=
  evaluationJointlyReflectsLimits _ fun k =>
    (isLimitMapConeForkEquiv' ((evaluation _ _).obj k) bandNat_dNat).symm
      normComplexAb_exact.fIsKernel

/-- The augmentation is a cokernel of `1 + σ` in presheaves (checked at the object). -/
def augNatIsCokernel : IsColimit (CokernelCofork.ofπ augNat dNat_augNat) :=
  evaluationJointlyReflectsColimits _ fun k =>
    (isColimitMapCoconeCoforkEquiv' ((evaluation _ _).obj k) dNat_augNat).symm
      augComplexAb_exact.gIsCokernel

/-- A non-split model `0 → Bℤ/2 → H → ℤ/2 → 0` of `GroupStackExtension`, on the one-object site
`Bℤ/2` (topology `⊥`, which is the canonical topology there: sheaves are `ℤ[ℤ/2]`-modules, so the
site is not equivalent to a point). `H` is the Deligne complex `[F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2]]`; the
band `F₂ → F₂[ℤ/2]` is `1 ↦ 1 + σ`, the kernel of `d = 1 + σ`, and the coarse space `F₂` is its
cokernel, through the augmentation. The Yoneda class of `0 → F₂ → F₂[ℤ/2] → F₂[ℤ/2] → F₂ → 0` in
`Ext²(F₂, F₂)` is not zero (`gerbeRegularF2_not_split`), so via Deligne's `ch` this is not the
split gerbe `Bℤ/2 × ℤ/2`; its image in `H²(ℤ/2; F₂)` is the generator.
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
def gerbeRegularF2 : GroupStackExtension (⊥ : GrothendieckTopology (SingleObj CTwo))
    (toSheafBZTwo.obj trivF2) (toSheafBZTwo.obj trivF2) where
  obj₁ := toSheafBZTwo.obj regF2
  obj₀ := toSheafBZTwo.obj regF2
  d := toSheafBZTwo.map dNat
  band := toSheafBZTwo.map bandNat
  pr := toSheafBZTwo.map augNat
  band_d := by rw [← Functor.map_comp, bandNat_dNat, Functor.map_zero]
  d_pr := by rw [← Functor.map_comp, dNat_augNat, Functor.map_zero]
  isKernel := KernelFork.mapIsLimit _ bandNatIsKernel toSheafBZTwo
  isCokernel := CokernelCofork.mapIsColimit _ augNatIsCokernel toSheafBZTwo

/-- The algebra behind `gerbeRegularF2_not_split`. An extension `0 → F₂ → M → F₂[ℤ/2] → 0`
of `ℤ/2`-modules through which `F₂ --(1+σ)--> F₂[ℤ/2] --(1+σ)--> F₂[ℤ/2]` factors does not
exist: with `q e = 1`, `2e` and `j 1 - e - σe` lie in `F₂`, and then `j (1 + σ) = 4e = 0`. -/
lemma not_exists_normExtension {M : Type*} [AddCommGroup M] (sE : M →+ M)
    (hss : ∀ e, sE (sE e) = e) (jo : ZMod 2 × ZMod 2 →+ M) (qo : M →+ ZMod 2 × ZMod 2)
    (hjq : ∀ x, qo (jo x) = normMul x) (hjσ : ∀ x, jo (x.2, x.1) = sE (jo x))
    (hqσ : ∀ e, qo (sE e) = ((qo e).2, (qo e).1)) (hsurj : Function.Surjective qo)
    (hker : ∀ e, qo e = 0 → ∃ y, jo (normIncl y) = e)
    (hinj : Function.Injective fun y => jo (normIncl y)) : False := by
  have hbσ : ∀ y, sE (jo (normIncl y)) = jo (normIncl y) := fun y => (hjσ _).symm
  have h2 : ∀ y : ZMod 2, jo (normIncl y) + jo (normIncl y) = 0 := fun y => by
    rw [← map_add, ← map_add, show y + y = 0 by revert y; decide, map_zero, map_zero]
  obtain ⟨e, he⟩ := hsurj (1, 0)
  obtain ⟨y₀, hy₀⟩ := hker (e + e) (by rw [map_add, he]; decide)
  obtain ⟨y₁, hy₁⟩ := hker (jo (1, 0) - e - sE e) (by
    rw [map_sub, map_sub, hjq, hqσ, he]; decide)
  have hw : jo (1, 0) = jo (normIncl y₁) + e + sE e := by rw [hy₁]; abel
  have hs2 : sE e + sE e = jo (normIncl y₀) := by rw [← map_add, ← hy₀, hbσ]
  have hz : jo (normIncl 1) = 0 := by
    have h1 : jo (normIncl 1) = jo (1, 0) + sE (jo (1, 0)) := by
      rw [← hjσ, ← map_add]; rfl
    rw [h1, hw, map_add, map_add, hbσ, hss]
    calc jo (normIncl y₁) + e + sE e + (jo (normIncl y₁) + sE e + e)
        = (jo (normIncl y₁) + jo (normIncl y₁)) + (e + e) + (sE e + sE e) := by abel
      _ = 0 := by rw [h2, hs2, zero_add, ← hy₀, h2]
  exact absurd (hinj (hz.trans (by rw [map_zero, map_zero]) :
    jo (normIncl 1) = jo (normIncl 0))) (by decide)

/-- Sections at the object of `Bℤ/2`. -/
abbrev evBZTwo :
    Sheaf (⊥ : GrothendieckTopology (SingleObj CTwo)) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (Opposite.op (SingleObj.star CTwo))

/-- `σ² = 1`. -/
lemma sigmaBZTwo_op_comp :
    sigmaBZTwo.op ≫ sigmaBZTwo.op = 𝟙 (Opposite.op (SingleObj.star CTwo)) := by
  apply Quiver.Hom.unop_inj
  change (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) : CTwo) = 1
  decide

/-- A morphism of sheaves on `Bℤ/2` commutes with `σ` on sections. -/
lemma sheafBZTwo_naturality
    {X Y : Sheaf (⊥ : GrothendieckTopology (SingleObj CTwo)) AddCommGrpCat.{0}}
    (φ : X ⟶ Y) (x : evBZTwo.obj X) :
    (evBZTwo.map φ).hom ((X.obj.map sigmaBZTwo.op).hom x) = (Y.obj.map sigmaBZTwo.op).hom
      ((evBZTwo.map φ).hom x) :=
  congrArg (fun f => f.hom x) (((sheafToPresheaf _ _).map φ).naturality sigmaBZTwo.op)

/-- `σ` swaps the factors of `K₋₁ = F₂[ℤ/2]`. -/
lemma gerbeRegularF2_obj₁_sigma (x : ZMod 2 × ZMod 2) :
    (gerbeRegularF2.obj₁.obj.map sigmaBZTwo.op).hom x = (x.2, x.1) := by
  change involAct ((AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)) (toCTwo sigmaBZTwo) x = _
  rw [involAct_sigmaBZTwo]
  rfl

/-- `σ` swaps the factors of `K₀ = F₂[ℤ/2]`. -/
lemma gerbeRegularF2_obj₀_sigma (x : ZMod 2 × ZMod 2) :
    (gerbeRegularF2.obj₀.obj.map sigmaBZTwo.op).hom x = (x.2, x.1) := by
  change involAct ((AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)) (toCTwo sigmaBZTwo) x = _
  rw [involAct_sigmaBZTwo]
  rfl

/-- `gerbeRegularF2` is not split: its class in `Ext²(P, Z)` is not zero. The class of
`0 → Z → K₋₁ → K₀ → P → 0` vanishes exactly when `0 → Z → K₋₁ → im d → 0` extends along
`im d ⊆ K₀`, i.e. when there are `q : E ↠ K₀` with kernel `band ≫ j` and `j : K₋₁ → E` with
`j ≫ q = d`; via Deligne's `ch`, exactly when the gerbe is split. No such `E` exists here. Fails
for every split extension (for `[Z --0--> P]`, `E = Z ⊞ P`) and for `gerbeZModFour`
(`gerbeZModFour_split`).
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem gerbeRegularF2_not_split :
    ¬ ∃ (E : Sheaf (⊥ : GrothendieckTopology (SingleObj CTwo)) AddCommGrpCat.{0})
      (j : gerbeRegularF2.obj₁ ⟶ E) (q : E ⟶ gerbeRegularF2.obj₀)
      (w : (gerbeRegularF2.band ≫ j) ≫ q = 0),
      j ≫ q = gerbeRegularF2.d ∧ Epi q ∧ Nonempty (IsLimit (KernelFork.ofι _ w)) := by
  rintro ⟨E, j, q, w, hjq, hq, ⟨hK⟩⟩
  have hK' := KernelFork.mapIsLimit _ hK evBZTwo
  let S := ShortComplex.mk (evBZTwo.map (gerbeRegularF2.band ≫ j)) (evBZTwo.map q)
    (by rw [← evBZTwo.map_comp, w, evBZTwo.map_zero])
  have hS : S.Exact := S.exact_of_f_is_kernel hK'
  have hmono : Mono S.f := mono_of_isLimit_fork hK'
  have hepi : Epi (evBZTwo.map q) := by
    have : Epi ((sheafBotEquivalence AddCommGrpCat.{0}).functor.map q) := inferInstance
    exact (NatTrans.epi_iff_epi_app _).1 this _
  refine not_exists_normExtension (E.obj.map sigmaBZTwo.op).hom
    (fun e => ?_) (evBZTwo.map j).hom (evBZTwo.map q).hom (fun x => ?_) (fun x => ?_)
    (fun e => ?_) ((AddCommGrpCat.epi_iff_surjective _).1 hepi)
    (fun e he => ?_) ?_
  · exact congrArg (fun f => f.hom e) ((E.obj.map_comp sigmaBZTwo.op sigmaBZTwo.op).symm.trans
      ((congrArg E.obj.map sigmaBZTwo_op_comp).trans (E.obj.map_id _)))
  · exact congrArg
      (fun f : gerbeRegularF2.obj₁ ⟶ gerbeRegularF2.obj₀ => (evBZTwo.map f).hom x) hjq
  · rw [← gerbeRegularF2_obj₁_sigma]
    exact sheafBZTwo_naturality j x
  · exact (sheafBZTwo_naturality q e).trans (gerbeRegularF2_obj₀_sigma _)
  · obtain ⟨y, hy⟩ := (S.ab_exact_iff.1 hS) e he
    exact ⟨y, by rw [← hy]; rfl⟩
  · intro y₁ y₂ h
    exact (AddCommGrpCat.mono_iff_injective _).1 hmono h

/-- `ℤ/4 → ℤ/8`, `x ↦ 2x`. -/
def twoMulZModFourEight : ZMod 4 →+ ZMod 8 where
  toFun x := 2 * (x.val : ZMod 8)
  map_zero' := by decide
  map_add' := by decide

/-- Reduction `ℤ/8 → ℤ/4`. -/
def reduceZModEight : ZMod 8 →+ ZMod 4 :=
  (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)).toAddMonoidHom

/-- `ℤ/2 --·4--> ℤ/8 --mod 4--> ℤ/4`, the first map through `ℤ/4`. -/
def splitComplexEight : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom twoMulZModTwo ≫ AddCommGrpCat.ofHom twoMulZModFourEight)
    (AddCommGrpCat.ofHom reduceZModEight) (AddCommGrpCat.ext fun x => by revert x; decide)

instance : Mono splitComplexEight.f := (AddCommGrpCat.mono_iff_injective _).2
  (show Function.Injective fun x : ZMod 2 => twoMulZModFourEight (twoMulZModTwo x) by decide)

lemma splitComplexEight_exact : splitComplexEight.Exact := splitComplexEight.ab_exact_iff.2
  (show ∀ x : ZMod 8, reduceZModEight x = 0 →
    ∃ y : ZMod 2, twoMulZModFourEight (twoMulZModTwo y) = x by decide)

/-- `gerbeZModFour` is split: its class in `Ext²(ℤ/2, ℤ/2)` vanishes, through
`ℤ/4 --·2--> ℤ/8 --mod 4--> ℤ/4` (the criterion of `gerbeRegularF2_not_split`). So it is the
split gerbe `Bℤ/2 × ℤ/2` up to `ch`, and a degenerate model.
Catalogue: rt-con-short-exact-sequence-gerbe-higgs-0-c. -/
theorem gerbeZModFour_split :
    ∃ (E : Sheaf atomicFinTwo AddCommGrpCat.{0})
      (j : gerbeZModFour.obj₁ ⟶ E) (q : E ⟶ gerbeZModFour.obj₀)
      (w : (gerbeZModFour.band ≫ j) ≫ q = 0),
      j ≫ q = gerbeZModFour.d ∧ Epi q ∧ Nonempty (IsLimit (KernelFork.ofι _ w)) := by
  have := preservesEpimorphisms_of_preservesColimitsOfShape constSheafFinTwo
  refine ⟨constSheafFinTwo.obj (.of (ZMod 8)),
    constSheafFinTwo.map (AddCommGrpCat.ofHom twoMulZModFourEight),
    constSheafFinTwo.map (AddCommGrpCat.ofHom reduceZModEight), ?_, ?_, ?_,
    ⟨KernelFork.mapIsLimit _ splitComplexEight_exact.fIsKernel constSheafFinTwo⟩⟩
  · change (constSheafFinTwo.map splitComplexEight.f) ≫ constSheafFinTwo.map splitComplexEight.g = 0
    rw [← Functor.map_comp, splitComplexEight.zero, Functor.map_zero]
  · change constSheafFinTwo.map _ ≫ constSheafFinTwo.map _ = constSheafFinTwo.map _
    rw [← Functor.map_comp]
    congr 1
    ext x; revert x; decide
  · have : Epi (AddCommGrpCat.ofHom reduceZModEight) := (AddCommGrpCat.epi_iff_surjective _).2
      (show Function.Surjective reduceZModEight by decide)
    exact constSheafFinTwo.map_epi _

end GerbeRegularModel

end CameralSanity
