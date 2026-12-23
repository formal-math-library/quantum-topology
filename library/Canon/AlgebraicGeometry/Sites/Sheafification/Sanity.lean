import Canon.AlgebraicGeometry.Sites.Sheafification
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Sites.Plus

universe w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- For the trivial topology `⊥` two sections are locally equal exactly when they are equal.
Catalogue: nt-def-locally-equal-sections. -/
theorem locallyEq_bot_iff {F : Cᵒᵖ ⥤ Type w} {U : C} (x y : F.obj (op U)) :
    LocallyEq (⊥ : GrothendieckTopology C) (F := F) x y ↔ x = y := by
  constructor
  · rintro ⟨S, hS, h⟩
    rw [GrothendieckTopology.bot_covering] at hS
    subst hS
    simpa using h (𝟙 U) trivial
  · rintro rfl
    exact ⟨⊤, GrothendieckTopology.bot_covering.2 rfl, fun _ _ _ => rfl⟩

/-- For the topology `⊤` the empty sieve covers, so the sections `true` and `false` of the
constant presheaf `Bool` are locally equal although they are distinct.
Catalogue: nt-def-locally-equal-sections. -/
theorem locallyEq_top_true_false (U : C) :
    LocallyEq (⊤ : GrothendieckTopology C) (F := (Functor.const Cᵒᵖ).obj Bool) (U := U)
      true false :=
  ⟨⊥, GrothendieckTopology.top_covering, fun _ _ h => by simp at h⟩

/-- Local equality is Mathlib's condition that the equalizer sieve of the two sections covers.
Catalogue: nt-def-locally-equal-sections. -/
theorem locallyEq_iff_equalizerSieve_mem (J : GrothendieckTopology C) {F : Cᵒᵖ ⥤ Type w} {U : C}
    (x y : F.obj (op U)) :
    LocallyEq J (F := F) x y ↔ equalizerSieve (F := F) (X := op U) x y ∈ J U := by
  constructor
  · rintro ⟨S, hS, h⟩
    exact J.superset_covering (fun V f hf => h f hf) hS
  · intro h
    exact ⟨_, h, fun V f hf => hf⟩

/-- Locally equal sections of a sheaf of sets are equal.
Catalogue: nt-def-locally-equal-sections. -/
theorem eq_of_locallyEq_of_isSheaf {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf J F) {U : C} {x y : F.obj (op U)} (h : LocallyEq J (F := F) x y) :
    x = y := by
  obtain ⟨S, hS, hxy⟩ := h
  exact (hF.isSeparated S hS).ext fun _ f hf => hxy f hf

end CategoryTheory.Presheaf

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C]

/-- The constant presheaf with value `G`, a sheaf for the trivial topology. -/
abbrev constBot (G : GrpCat.{w}) : Sheaf (⊥ : GrothendieckTopology C) GrpCat.{w} :=
  ⟨(Functor.const Cᵒᵖ).obj G, Presheaf.isSheaf_bot _⟩

/-- The morphism of constant sheaves for the trivial topology induced by `f`. -/
abbrev constBotMap {G H : GrpCat.{w}} (f : G ⟶ H) : constBot (C := C) G ⟶ constBot H :=
  ⟨(Functor.const Cᵒᵖ).map f⟩

/-- For the trivial topology a locally surjective morphism is surjective on sections. -/
private theorem surjective_of_isLocallySurjective_bot {F G : Sheaf (⊥ : GrothendieckTopology C)
    GrpCat.{w}} (f : F ⟶ G) (hf : Sheaf.IsLocallySurjective f) (U : C) :
    Function.Surjective (f.hom.app (op U)) := by
  intro s
  have h := Presheaf.imageSieve_mem (⊥ : GrothendieckTopology C) f.hom (U := op U) s
  rw [GrothendieckTopology.bot_covering] at h
  have h1 : Presheaf.imageSieve f.hom s (𝟙 U) := by rw [h]; trivial
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, by simpa using ht⟩

/-- On the site `(C, ⊥)`, `1 → G → G × H → H → 1` (inclusion of the first factor, projection to
the second) is an exact sequence of sheaves of groups.
Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem grpShortExact_inl_snd (G H : Type w) [Group G] [Group H] :
    GrpShortExact (constBotMap (C := C) (GrpCat.ofHom (MonoidHom.inl G H)))
      (constBotMap (GrpCat.ofHom (MonoidHom.snd G H))) where
  injective _ _ _ h := congrArg (fun p : G × H => p.1) h
  range_eq_ker _ := by
    ext ⟨g, h⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    change (∃ a, MonoidHom.inl G H a = (g, h)) ↔ h = 1
    constructor
    · rintro ⟨a, ha⟩
      exact (congrArg (fun p : G × H => p.2) ha).symm
    · rintro rfl
      exact ⟨g, rfl⟩
  isLocallySurjective :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun _ x => ⟨(1, x), rfl⟩

/-- On the site `(C, ⊥)` with `C` non-empty and `H` non-trivial, `1 → 1 → 1 → H` is not exact:
sections are exact on the left, but `1 → H` is not locally surjective.
Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem not_grpShortExact_one_of_nontrivial (U : C) (H : Type w) [Group H] [Nontrivial H] :
    ¬ GrpShortExact (𝟙 (constBot (C := C) (GrpCat.of PUnit.{w + 1})))
      (constBotMap (GrpCat.ofHom (1 : PUnit.{w + 1} →* H))) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  obtain ⟨t, ht⟩ := surjective_of_isLocallySurjective_bot _ h.isLocallySurjective U x
  exact hx ht.symm

/-- On the site `(C, ⊥)` with `C` non-empty and `G` non-trivial, `1 → 1 → G → 1 → 1` is not
exact: the image of `1 → G` is not the kernel `G` of `G → 1`.
Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem not_grpShortExact_range_ne_ker (U : C) (G : Type w) [Group G] [Nontrivial G] :
    ¬ GrpShortExact (constBotMap (C := C) (GrpCat.ofHom (1 : PUnit.{w + 1} →* G)))
      (constBotMap (GrpCat.ofHom (1 : G →* PUnit.{w + 1}))) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hk : x ∈ (1 : G →* PUnit.{w + 1}).ker := MonoidHom.mem_ker.2 rfl
  have hr := h.range_eq_ker U
  change (1 : PUnit.{w + 1} →* G).range = (1 : G →* PUnit.{w + 1}).ker at hr
  rw [← hr] at hk
  obtain ⟨t, ht⟩ := MonoidHom.mem_range.1 hk
  exact hx ht.symm

/-- On the site `(C, ⊥)` with `C` non-empty and `G` non-trivial, `1 → G → 1 → 1 → 1` is not
exact: `G → 1` is not injective.
Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem not_grpShortExact_not_injective (U : C) (G : Type w) [Group G] [Nontrivial G] :
    ¬ GrpShortExact (constBotMap (C := C) (GrpCat.ofHom (1 : G →* PUnit.{w + 1})))
      (𝟙 (constBot (GrpCat.of PUnit.{w + 1}))) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (h.injective U rfl)

end CategoryTheory.Sheaf

namespace CategoryTheory

/-- Ab5 for abelian groups: the colimit over a filtered category `K` of a short exact
sequence of `K`-diagrams of abelian groups is short exact.
Catalogue: nt-def-grothendieck-s-condition-ab5. -/
theorem AB5.shortExact_colim_addCommGrpCat {K : Type u} [SmallCategory K] [IsFiltered K]
    {S : ShortComplex (K ⥤ AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (S.map (colim : (K ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u})).ShortExact := by
  have : HasExactColimitsOfShape K AddCommGrpCat.{u} := AB5OfSize.ofShape K
  exact hS.map_of_exact colim

end CategoryTheory

namespace CategoryTheory.Sheaf.KummerPrep

/-- The objects of the small étale site of `Spec ℝ`: `Spec ℝ` and `Spec ℂ`. -/
inductive EtR : Type
  | re
  | cx

namespace EtR

/-- Morphisms of `ℝ`-schemes between `Spec ℝ` and `Spec ℂ`; an endomorphism of `Spec ℂ` is
`false` (identity) or `true` (complex conjugation). -/
def etRHom : EtR → EtR → Type
  | re, re => Unit
  | cx, re => Unit
  | re, cx => Empty
  | cx, cx => Bool

/-- Identities. -/
def etRId : (X : EtR) → etRHom X X
  | re => ()
  | cx => false

/-- Composition (diagrammatic order); automorphisms of `Spec ℂ` compose by `xor`. -/
def etRComp : {X Y Z : EtR} → etRHom X Y → etRHom Y Z → etRHom X Z
  | re, re, re, _, _ => ()
  | re, re, cx, _, g => (g : Empty).elim
  | re, cx, _, f, _ => (f : Empty).elim
  | cx, re, re, _, _ => ()
  | cx, re, cx, _, g => (g : Empty).elim
  | cx, cx, re, _, _ => ()
  | cx, cx, cx, a, b => xor a b

theorem etRId_comp {X Y : EtR} (f : etRHom X Y) : etRComp (etRId X) f = f := by
  cases X <;> cases Y
  · rfl
  · exact (f : Empty).elim
  · rfl
  · cases (f : Bool) <;> rfl

theorem etRComp_id {X Y : EtR} (f : etRHom X Y) : etRComp f (etRId Y) = f := by
  cases X <;> cases Y
  · rfl
  · exact (f : Empty).elim
  · rfl
  · cases (f : Bool) <;> rfl

theorem etRComp_assoc {W X Y Z : EtR} (f : etRHom W X) (g : etRHom X Y) (h : etRHom Y Z) :
    etRComp (etRComp f g) h = etRComp f (etRComp g h) := by
  cases W <;> cases X <;> cases Y <;> cases Z
  all_goals try rfl
  all_goals try exact (f : Empty).elim
  all_goals try exact (g : Empty).elim
  all_goals try exact (h : Empty).elim
  exact Bool.xor_assoc _ _ _

instance instCategoryEtR : Category EtR where
  Hom := etRHom
  id := etRId
  comp := etRComp
  id_comp := etRId_comp
  comp_id := etRComp_id
  assoc := etRComp_assoc

/-- The structure morphism `Spec ℂ → Spec ℝ`. -/
def toRe : cx ⟶ re := ()

/-- Complex conjugation, as an automorphism of `Spec ℂ` over `Spec ℝ`. -/
def etRConj : cx ⟶ cx := true

/-- A morphism from `Spec ℂ` to every object. -/
def fromCx : (X : EtR) → (cx ⟶ X)
  | re => toRe
  | cx => 𝟙 cx

theorem endo_comp_self (b : cx ⟶ cx) : b ≫ b = 𝟙 cx := by
  cases (b : Bool) <;> rfl

/-- Any span completes to a commuting square (with `Spec ℂ` at the corner). -/
theorem rightOreCondition : GrothendieckTopology.RightOreCondition EtR := by
  intro X Y Z yx zx
  cases X
  · exact ⟨cx, fromCx Y, fromCx Z, rfl⟩
  · cases Y
    · exact (yx : Empty).elim
    cases Z
    · exact (zx : Empty).elim
    refine ⟨cx, zx, yx, ?_⟩
    change xor (zx : Bool) yx = xor (yx : Bool) zx
    exact Bool.xor_comm _ _

end EtR

open EtR

/-- The étale topology of `Spec ℝ` on `EtR`: a sieve covers iff it is non-empty. -/
def etaleTopology : GrothendieckTopology EtR :=
  GrothendieckTopology.atomic rightOreCondition

/-- Galois descent: a presheaf of sets on `EtR` is a sheaf as soon as restriction along
`Spec ℂ → Spec ℝ` is a bijection onto the conjugation-invariant sections. -/
theorem isSheaf_of_descent (P : EtRᵒᵖ ⥤ Type)
    (h : ∀ x : P.obj (op cx), P.map etRConj.op x = x → ∃! y, P.map toRe.op y = x) :
    Presieve.IsSheaf etaleTopology P := by
  rintro X S (⟨Y, f, hf⟩ : ∃ (Y : EtR) (f : Y ⟶ X), S f)
  by_cases h1 : S (𝟙 X)
  · rw [Sieve.id_mem_iff_eq_top.1 h1]
    exact Presieve.isSheafFor_top P
  cases X <;> cases Y
  · exact (h1 hf).elim
  · have hS : S = Sieve.generate (Presieve.singleton toRe) := by
      ext Z g
      cases Z
      · refine ⟨fun hg => (h1 hg).elim, ?_⟩
        rintro ⟨_, k, _, ⟨⟩, -⟩
        exact (k : Empty).elim
      · exact ⟨fun _ => ⟨cx, 𝟙 cx, toRe, ⟨⟩, rfl⟩, fun _ => hf⟩
    rw [hS, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_singleton]
    intro x hx
    apply h x
    simpa using hx etRConj (𝟙 cx) rfl
  · exact (f : Empty).elim
  · exact (h1 (by simpa [endo_comp_self] using S.downward_closed hf f)).elim

section Descent

variable {A B : Type} [Group A] [Group B] (i : A →* B) (σ : B →* B)

/-- Values of the descent presheaf. -/
def descObj (A B : Type) [Group A] [Group B] : EtR → GrpCat.{0}
  | re => GrpCat.of A
  | cx => GrpCat.of B

/-- Restriction maps of the descent presheaf. -/
def descMap : {X Y : EtR} → (X ⟶ Y) → (descObj A B Y ⟶ descObj A B X)
  | re, re, _ => 𝟙 _
  | cx, re, _ => GrpCat.ofHom i
  | re, cx, f => (f : Empty).elim
  | cx, cx, b => GrpCat.ofHom (_root_.cond b σ (MonoidHom.id B))

theorem descMap_comp (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i) :
    ∀ {X Y Z : EtR} (a : X ⟶ Y) (b : Y ⟶ Z),
      descMap i σ (a ≫ b) = descMap i σ b ≫ descMap i σ a := by
  intro X Y Z a b
  cases X <;> cases Y <;> cases Z
  all_goals try exact (a : Empty).elim
  all_goals try exact (b : Empty).elim
  · rfl
  · ext x
    rfl
  · ext x
    cases (a : Bool)
    · rfl
    · exact (DFunLike.congr_fun hi x).symm
  · ext x
    cases (a : Bool) <;> cases (b : Bool)
    · rfl
    · rfl
    · rfl
    · exact (DFunLike.congr_fun hσ x).symm

def descPresheaf (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i) : EtRᵒᵖ ⥤ GrpCat.{0} where
  obj X := descObj A B X.unop
  map f := descMap i σ f.unop
  map_id X := by
    cases X using Opposite.rec with | op X => cases X <;> rfl
  map_comp f g := descMap_comp i σ hσ hi g.unop f.unop

/-- Galois descent for the descent presheaf: it is a sheaf when `i` is injective onto the
`σ`-invariants. -/
theorem descPresheaf_isSheaf (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i)
    (hinj : Function.Injective i) (hfix : ∀ b, σ b = b → ∃ a, i a = b) :
    Presheaf.IsSheaf etaleTopology (descPresheaf i σ hσ hi) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := forget GrpCat.{0}),
    isSheaf_iff_isSheaf_of_type]
  apply isSheaf_of_descent
  intro x hx
  change σ x = x at hx
  obtain ⟨a, rfl⟩ := hfix x hx
  exact ⟨a, rfl, fun y hy => hinj hy⟩

variable {A' B' : Type} [Group A'] [Group B'] (i' : A' →* B') (σ' : B' →* B')
  (φA : A →* A') (φB : B →* B')

/-- Components of a morphism of descent presheaves. -/
def descHomApp : (X : EtR) → (descObj A B X ⟶ descObj A' B' X)
  | re => GrpCat.ofHom φA
  | cx => GrpCat.ofHom φB

/-- A morphism of descent presheaves, from maps on `Spec ℝ`- and `Spec ℂ`-sections compatible
with restriction and conjugation. -/
def descHom (hσ : σ.comp σ = MonoidHom.id B) (hi : σ.comp i = i)
    (hσ' : σ'.comp σ' = MonoidHom.id B') (hi' : σ'.comp i' = i')
    (h₁ : φB.comp i = i'.comp φA) (h₂ : φB.comp σ = σ'.comp φB) :
    descPresheaf i σ hσ hi ⟶ descPresheaf i' σ' hσ' hi' where
  app X := descHomApp φA φB X.unop
  naturality {X Y} f := by
    cases X using Opposite.rec with | op X =>
    cases Y using Opposite.rec with | op Y =>
    obtain ⟨f⟩ := f
    cases X <;> cases Y
    · rfl
    · ext x
      change φB (i x) = i' (φA x)
      exact DFunLike.congr_fun h₁ x
    · exact (f : Empty).elim
    · ext x
      cases (f : Bool)
      · rfl
      · change φB (σ x) = σ' (φB x)
        exact DFunLike.congr_fun h₂ x

end Descent

section Kummer

/-- `𝔾ₘ(Spec ℝ) → 𝔾ₘ(Spec ℂ)`: the inclusion `ℝˣ → ℂˣ`. -/
noncomputable def gmRes : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom

/-- The Galois action on `𝔾ₘ(Spec ℂ) = ℂˣ`: complex conjugation. -/
noncomputable def gmConj : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

theorem gmConj_gmConj : gmConj.comp gmConj = MonoidHom.id ℂˣ := by
  ext u
  simp [gmConj]

theorem gmConj_gmRes : gmConj.comp gmRes = gmRes := by
  ext u
  simp [gmConj, gmRes]

/-- `ℤˣ = {±1} → Kˣ`. -/
def intUnits (K : Type) [Field K] : ℤˣ →* Kˣ := Units.map (Int.castRingHom K).toMonoidHom

/-- In a field, the image of `{±1}` is the kernel of squaring on units. -/
theorem range_intUnits_eq_ker_sq (K : Type) [Field K] :
    (intUnits K).range = (powMonoidHom 2 : Kˣ →* Kˣ).ker := by
  ext u
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp
    · rw [MonoidHom.mem_ker, powMonoidHom_apply]
      exact Units.ext (by simp [intUnits])
  · intro hu
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hu
    have h : (u : K) * u = 1 := by
      rw [← sq, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact ⟨1, Units.ext (by simp [intUnits, h])⟩
    · exact ⟨-1, Units.ext (by simp [intUnits, h])⟩

theorem intUnits_injective (K : Type) [Field K] [CharZero K] :
    Function.Injective (intUnits K) :=
  Units.map_injective (f := (Int.castRingHom K).toMonoidHom) Int.cast_injective

/-- Every unit of `ℂ` is a square. -/
theorem exists_sq_eq (s : ℂˣ) : ∃ t : ℂˣ, t ^ 2 = s := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) two_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by simpa using hz.symm)
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

theorem gmRes_injective : Function.Injective gmRes :=
  Units.map_injective (f := Complex.ofRealHom.toMonoidHom) Complex.ofReal_injective

/-- A conjugation-invariant unit of `ℂ` is real. -/
theorem exists_gmRes_eq (b : ℂˣ) (hb : gmConj b = b) : ∃ a, gmRes a = b := by
  have h : (starRingEnd ℂ) (b : ℂ) = b := congrArg Units.val hb
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  exact ⟨Units.mk0 r hr0, Units.ext (by simp [gmRes, hr])⟩

/-- The sheaf `μ₂ = {±1}` on the étale site of `Spec ℝ` (trivial Galois action). -/
noncomputable def muTwo : Sheaf etaleTopology GrpCat.{0} :=
  ⟨descPresheaf (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) rfl rfl,
    descPresheaf_isSheaf _ _ _ _ Function.injective_id fun b _ => ⟨b, rfl⟩⟩

/-- The sheaf `𝔾ₘ` on the étale site of `Spec ℝ`: `ℝˣ` on `Spec ℝ`, `ℂˣ` on `Spec ℂ`. -/
noncomputable def gm : Sheaf etaleTopology GrpCat.{0} :=
  ⟨descPresheaf gmRes gmConj gmConj_gmConj gmConj_gmRes,
    descPresheaf_isSheaf _ _ _ _ gmRes_injective exists_gmRes_eq⟩

/-- The inclusion `μ₂ → 𝔾ₘ`. -/
noncomputable def kummerAlpha : muTwo ⟶ gm :=
  ⟨descHom _ _ _ _ (intUnits ℝ) (intUnits ℂ) rfl rfl gmConj_gmConj gmConj_gmRes
    (by ext; simp [intUnits, gmRes]) (by ext; simp [intUnits, gmConj])⟩

/-- The Kummer map `𝔾ₘ → 𝔾ₘ`, `u ↦ u²`. -/
noncomputable def kummerBeta : gm ⟶ gm :=
  ⟨descHom _ _ _ _ (powMonoidHom 2) (powMonoidHom 2) gmConj_gmConj gmConj_gmRes gmConj_gmConj
    gmConj_gmRes (by ext; simp [gmRes]) (by ext; simp [gmConj])⟩

end Kummer

end CategoryTheory.Sheaf.KummerPrep

namespace CategoryTheory.Sheaf

open KummerPrep KummerPrep.EtR

/-- **Example** (Kummer, `n = 2`). The Kummer sequence `1 → μ₂ → 𝔾ₘ --(·)²--> 𝔾ₘ → 1` on the
étale site of `Spec ℝ` is an exact sequence of sheaves of groups: on `Spec ℝ` it reads
`1 → {±1} → ℝˣ → ℝˣ`, on `Spec ℂ` it reads `1 → {±1} → ℂˣ → ℂˣ`, and squaring is locally
surjective because every section becomes a square after restriction to `Spec ℂ`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Stacks Project, Tag 03PL (the Kummer sequence, `n = 2`, `X = Spec ℝ`); Ducros, Étale
cohomology of schemes and analytic spaces, arXiv:1101.0683; Gille, Introduction to reductive group
schemes over rings, 14.3.1. Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem kum2_prepWitness : GrpShortExact kummerAlpha kummerBeta where
  injective U := by
    cases U
    · exact intUnits_injective ℝ
    · exact intUnits_injective ℂ
  range_eq_ker U := by
    cases U
    · exact range_intUnits_eq_ker_sq ℝ
    · exact range_intUnits_eq_ker_sq ℂ
  isLocallySurjective := by
    constructor
    intro U s
    refine ⟨cx, fromCx U, ?_⟩
    cases U
    · obtain ⟨t, ht⟩ := exists_sq_eq (gmRes s)
      exact ⟨t, ht⟩
    · obtain ⟨t, ht⟩ := exists_sq_eq s
      exact ⟨t, ht⟩

/-- The Kummer sequence `kum2_prepWitness` is exact although squaring `𝔾ₘ → 𝔾ₘ` is not
surjective on sections over `Spec ℝ` (`-1` is not a square): it is a genuine instance in which
local surjectivity is not sectionwise surjectivity.
Catalogue: nt-def-exact-sequence-of-sheaves-of-groups. -/
theorem grpShortExact_kummer_not_surjective_re :
    GrpShortExact kummerAlpha kummerBeta ∧
      ¬ Function.Surjective (kummerBeta.hom.app (op re)).hom := by
  refine ⟨kum2_prepWitness, fun h => ?_⟩
  have h' : ∀ y : ℝˣ, ∃ r : ℝˣ, r ^ 2 = y := h
  obtain ⟨r, hr⟩ := h' (-1)
  have h2 : (r : ℝ) ^ 2 = -1 := by
    simpa using congrArg Units.val hr
  nlinarith [sq_nonneg (r : ℝ)]

end CategoryTheory.Sheaf

universe w₂ v₂ u₂

namespace CategoryTheory

section Agreement

variable {C : Type u} [Category.{v} C]

/-- Godement's plus construction: `P⁺(U)` is the colimit, over the covering sieves of `U` ordered
by refinement (`(J.Cover U)ᵒᵖ`), of the multiequalizers of `∏_{f ∈ S} P(V) ⇉ ∏_{pairs} P(W)`,
i.e. of the kernels of the two restriction maps (Milne's `Ker(∏ P(U_i) ⇉ ∏ P(U_i ×_U U_j))`).
Catalogue: nt-con-plus-construction-godement-s-p. -/
theorem plusObj_agreement (J : GrothendieckTopology C) {D : Type u₂} [Category.{v₂} D]
    [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
    [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D] (P : Cᵒᵖ ⥤ D) (U : C) :
    (J.plusObj P).obj (op U) = colimit (J.diagram P U) ∧
      ∀ S : J.Cover U, (J.diagram P U).obj (op S) = multiequalizer (S.index P) :=
  ⟨rfl, fun _ => rfl⟩

/-- A subset `B` of a preordered set `A` is cofinal iff every `a ∈ A` lies below some `b ∈ B`.
Catalogue: nt-def-cofinal-subset. -/
theorem isCofinal_agreement {α : Type u} [Preorder α] (B : Set α) :
    IsCofinal B ↔ ∀ a, ∃ b ∈ B, a ≤ b :=
  Iff.rfl

/-- Ab5 for abelian groups: `AB5 AddCommGrpCat` holds, and the colimit over a filtered category
of an exact sequence of diagrams of abelian groups is exact.
Catalogue: nt-def-grothendieck-s-condition-ab5. -/
theorem ab5_agreement : AB5 AddCommGrpCat.{u} ∧
    ∀ (K : Type u) [SmallCategory K] [IsFiltered K] (S : ShortComplex (K ⥤ AddCommGrpCat.{u})),
      S.Exact → (S.map (colim : (K ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u})).Exact := by
  refine ⟨inferInstance, fun K _ _ S hS => ?_⟩
  have : HasExactColimitsOfShape K AddCommGrpCat.{u} := AB5OfSize.ofShape K
  exact hS.map colim

/-- A morphism `φ : F ⟶ G` of presheaves (in a concrete category) is locally surjective iff every
section `s ∈ G(U)` has a covering sieve of `U` on every member `f : V ⟶ U` of which `s|_V` lies
in the image of `φ(V)`.
Catalogue: nt-def-locally-surjective-morphism. -/
theorem isLocallySurjective_agreement (J : GrothendieckTopology C) {D : Type u₂}
    [Category.{v₂} D] {FD : D → D → Type*} {CD : D → Type w₂}
    [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{w₂} D FD]
    {F G : Cᵒᵖ ⥤ D} (φ : F ⟶ G) :
    Presheaf.IsLocallySurjective J φ ↔ ∀ (U : C) (s : ToType (G.obj (op U))),
      ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ t : ToType (F.obj (op V)), φ.app (op V) t = G.map f.op s := by
  constructor
  · intro h U s
    exact ⟨Presheaf.imageSieve φ s, Presheaf.imageSieve_mem J φ (U := op U) s,
      fun _ _ hf => hf⟩
  · intro h
    refine ⟨fun {U} s => ?_⟩
    obtain ⟨S, hS, hs⟩ := h U s
    exact J.superset_covering (fun _ f hf => hs f hf) hS

/-- A presheaf of sets is separated iff any two locally equal sections are equal.
Catalogue: nt-def-separated-presheaf. -/
theorem isSeparated_agreement (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSeparated J P ↔
      ∀ (U : C) (x y : P.obj (op U)), Presheaf.LocallyEq J (F := P) x y → x = y := by
  constructor
  · rintro hP U x y ⟨S, hS, h⟩
    exact (hP S hS).ext fun _ f hf => h f hf
  · intro H X S hS x t₁ t₂ h₁ h₂
    exact H X t₁ t₂ ⟨S, hS, fun _ f hf => (h₁ f hf).trans (h₂ f hf).symm⟩

/-- A morphism of presheaves is a natural transformation, and a morphism of sheaves is the same
as a morphism of the underlying presheaves: `sheafToPresheaf` is bijective on morphisms.
Catalogue: nt-not-morphism-of-sheaves. -/
theorem natTrans_sheaf_agreement (J : GrothendieckTopology C) {A : Type u₂} [Category.{v₂} A]
    (F G : Cᵒᵖ ⥤ A) :
    (F ⟶ G) = NatTrans F G ∧ ∀ P Q : Sheaf J A,
      Function.Bijective ((sheafToPresheaf J A).map :
        (P ⟶ Q) → ((sheafToPresheaf J A).obj P ⟶ (sheafToPresheaf J A).obj Q)) :=
  ⟨rfl, fun P Q => (fullyFaithfulSheafToPresheaf J A).map_bijective P Q⟩

end Agreement

end CategoryTheory
