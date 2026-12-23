import Canon.AlgebraicTopology.Spectrum.Symmetric.Postnikov
import Canon.AlgebraicTopology.Spectrum.Symmetric.Comparison
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

open CategoryTheory Limits Pretriangulated Simplicial

universe w v v' u u'

namespace CategoryTheory

section Postnikov

variable {C : Type u} [Category.{v} C] (π : ℤ → C ⥤ AddCommGrpCat.{w})

/-- `P_nX = X` when `X` is already `(n+1)`-coconnected (the identity is a Postnikov
section). -/
theorem isPostnikovSection_id (n : ℤ) {X : C} (hX : ∀ k, n < k → IsZero ((π k).obj X)) :
    IsPostnikovSection π n (𝟙 X) :=
  ⟨hX, fun _ _ => ⟨fun a b hab => by simpa only [Category.id_comp] using hab,
    fun g => ⟨g, by simp only [Category.id_comp]⟩⟩⟩

/-- Non-instance: if `π_{n+1} X ≠ 0`, the identity of `X` is not an `n`-th Postnikov section. -/
theorem not_isPostnikovSection_id (n : ℤ) {X : C} (hX : ¬ IsZero ((π (n + 1)).obj X)) :
    ¬ IsPostnikovSection π n (𝟙 X) :=
  fun h => hX (h.1 (n + 1) (by omega))

/-- Characterisation (universal property): a morphism from `X` to an `(n+1)`-coconnected `Y`
factors uniquely through an `n`-th Postnikov section. -/
theorem IsPostnikovSection.existsUnique_factor {n : ℤ} {X P : C} {p : X ⟶ P}
    (h : IsPostnikovSection π n p) {Y : C} (hY : ∀ k, n < k → IsZero ((π k).obj Y))
    (f : X ⟶ Y) : ∃! g : P ⟶ Y, p ≫ g = f :=
  (h.2 Y hY).existsUnique f

end Postnikov

/-- Homotopy groups of an abelian group viewed as concentrated in degree `0`. -/
def degreeZeroHomotopy (k : ℤ) : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  if k = 0 then 𝟭 _ else (Functor.const _).obj (AddCommGrpCat.of PUnit)

/-- Concrete model: for groups concentrated in degree `0`, `A → 0` is the `(-1)`-st Postnikov
section of every `A` (a Postnikov section need not be an isomorphism). -/
theorem isPostnikovSection_toPUnit (A : AddCommGrpCat.{0}) :
    IsPostnikovSection degreeZeroHomotopy (-1) (0 : A ⟶ AddCommGrpCat.of PUnit) := by
  have hP : ∀ k : ℤ, IsZero ((degreeZeroHomotopy k).obj (AddCommGrpCat.of PUnit)) := by
    intro k
    unfold degreeZeroHomotopy
    split_ifs
    · exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)
    · exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)
  refine ⟨fun k _ => hP k, fun Y hY => ?_⟩
  have hY0 : IsZero Y := by
    simpa only [degreeZeroHomotopy, ↓reduceIte, Functor.id_obj] using hY 0 (by norm_num)
  exact ⟨fun g₁ g₂ _ => hY0.eq_of_tgt g₁ g₂, fun f => ⟨0, hY0.eq_of_tgt _ _⟩⟩

namespace SimplicialCategory

section General

variable {𝒜 : Type u} [Category.{v} 𝒜] [SimplicialCategory 𝒜]
  [∀ X Y : 𝒜, SSet.KanComplex (sHom X Y)] (IsConnective : 𝒜 → Prop)

/-- If `A` is connective, the identity exhibits `A` as its own connective cover. -/
theorem isConnectiveCover_id {A : 𝒜} (hA : IsConnective A) :
    IsConnectiveCover IsConnective (𝟙 A) := by
  refine ⟨hA, fun A' _ => ⟨𝟙 _, ?_⟩⟩
  simp only [eHomWhiskerLeft_id, Category.comp_id]
  exact ⟨⟨SSet.RelativeMorphism.Homotopy.refl _⟩, ⟨SSet.RelativeMorphism.Homotopy.refl _⟩⟩

/-- Non-instance: a morphism out of a non-connective object is not a connective cover. -/
theorem not_isConnectiveCover_of_not_isConnective {A₀ A : 𝒜} (φ : A₀ ⟶ A)
    (h : ¬ IsConnective A₀) : ¬ IsConnectiveCover IsConnective φ :=
  fun hφ => h hφ.1

end General

section ThinModel

/-- A simplicial set with at most one simplex in each degree is a Kan complex. -/
theorem kanComplex_of_subsingleton (Z : SSet.{v}) [∀ n, Subsingleton (Z.obj n)] :
    SSet.KanComplex Z := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨SSet.yonedaEquiv.symm
    (Z.map (SimplexCategory.const ⦋n + 1⦌ ⦋n⦌ 0).op (SSet.yonedaEquiv (f j hj))), fun _ _ => ?_⟩
  exact SSet.yonedaEquiv.injective (Subsingleton.elim _ _)

variable {P : Type u} [Preorder P]

/-- Mapping spaces between simplicial objects in a preorder have at most one simplex in
each degree. -/
instance subsingleton_sHom_obj (X Y : SimplicialObject P) (c : SimplexCategoryᵒᵖ) :
    Subsingleton ((sHom X Y).obj c) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => Subsingleton.elim _ _⟩

/-- Simplicial objects in a preorder form a fibrant simplicial category (every mapping
space is a Kan complex, with at most one simplex in each degree). -/
instance kanComplex_sHom (X Y : SimplicialObject P) : SSet.KanComplex (sHom X Y) :=
  kanComplex_of_subsingleton _

/-- Any two maps into a mapping space between simplicial objects in a preorder agree. -/
theorem sHom_hom_ext {K : SSet.{u}} {X Y : SimplicialObject P} (f g : K ⟶ sHom X Y) : f = g :=
  SSet.hom_ext fun _ => by ext; exact Subsingleton.elim _ _

/-- The morphism `const 0 → const 1` of constant simplicial objects in `Fin 2`. -/
abbrev constZeroLeOne :
    (SimplicialObject.const (Fin 2)).obj 0 ⟶ (SimplicialObject.const (Fin 2)).obj 1 :=
  (SimplicialObject.const (Fin 2)).map (homOfLE (Fin.zero_le 1))

/-- Concrete model in a fibrant simplicial category (simplicial objects in `Fin 2`), with
⸢connective⸣ taken to mean that every level is `0`: `const 0 → const 1` is a connective cover.
It tests against connective `A'` only; against `A' = const 1` it would fail. -/
theorem isConnectiveCover_constZeroLeOne :
    IsConnectiveCover (fun K : SimplicialObject (Fin 2) => ∀ c, K.obj c = 0) constZeroLeOne := by
  refine ⟨fun _ => rfl, fun A' hA' => ?_⟩
  let τ : A' ⟶ (SimplicialObject.const (Fin 2)).obj 0 :=
    { app := fun c => eqToHom (hA' c)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  let ψ : sHom A' ((SimplicialObject.const (Fin 2)).obj 1) ⟶
      sHom A' ((SimplicialObject.const (Fin 2)).obj 0) :=
    { app := fun c => ↾fun _ => (sHom A' _).map (SimplexCategory.const c.unop ⦋0⦌ 0).op
        (homEquiv' A' _ τ)
      naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ }
  refine ⟨ψ, ⟨?_⟩, ⟨?_⟩⟩
  · rw [sHom_hom_ext (eHomWhiskerLeft SSet A' _ ≫ ψ) (𝟙 _)]
    exact SSet.RelativeMorphism.Homotopy.refl _
  · rw [sHom_hom_ext (ψ ≫ eHomWhiskerLeft SSet A' _) (𝟙 _)]
    exact SSet.RelativeMorphism.Homotopy.refl _

/-- Non-instance through the mapping-space clause alone: with every object connective (so the
source is connective), `const 0 → const 1` is not a connective cover, since the mapping space
`Map(const 1, const 1)` is a point and `Map(const 1, const 0)` is empty (`1 ≰ 0`). -/
theorem not_isConnectiveCover_constZeroLeOne :
    ¬ IsConnectiveCover (fun _ : SimplicialObject (Fin 2) => True) constZeroLeOne := by
  rintro ⟨-, h⟩
  obtain ⟨ψ, -, -⟩ := h ((SimplicialObject.const (Fin 2)).obj 1) trivial
  have f := (homEquiv' _ _).symm
    (ψ.app _ (homEquiv' _ _ (𝟙 ((SimplicialObject.const (Fin 2)).obj 1))))
  exact absurd (leOfHom (f.app (Opposite.op ⦋0⦌) : (1 : Fin 2) ⟶ 0)) (by decide)

end ThinModel

end SimplicialCategory

end CategoryTheory

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) {D : Type u'} [Category.{v'} D]
  (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

/-- Test in `SHC`: a spectrum whose true homotopy groups vanish above `n` is its own `n`-th
Postnikov section. -/
theorem isPostnikovSection_id (n : ℤ) {X : D}
    (hX : ∀ k, n < k → IsZero ((S.trueHomotopyLift L k).obj X)) :
    S.IsPostnikovSection L n (𝟙 X) :=
  CategoryTheory.isPostnikovSection_id _ n hX

/-- Characterisation: the coconnectivity condition of an `SHC` Postnikov section is membership in
`SHC^{≤n}` (`homotopyLE`, `Symmetric.Comparison`), for `P` and for the test objects `Y`. -/
theorem isPostnikovSection_iff_homotopyLE (n : ℤ) {X P : D} (p : X ⟶ P) :
    S.IsPostnikovSection L n p ↔ S.homotopyLE L n P ∧
      ∀ Y : D, S.homotopyLE L n Y → Function.Bijective fun g : P ⟶ Y => p ≫ g :=
  Iff.rfl

/-- At Mathlib's constructed localisation `S.stableEquivalence.Q` (Canon's
`StableHomotopyCategory`, homs in `max u v`): a spectrum in `SHC^{≤n}` is its own `n`-th
Postnikov section. -/
theorem isPostnikovSection_id_stableHomotopyCategory (n : ℤ) {X : S.StableHomotopyCategory}
    (hX : S.homotopyLE S.stableEquivalence.Q n X) :
    S.IsPostnikovSection S.stableEquivalence.Q n (𝟙 X) :=
  S.isPostnikovSection_id S.stableEquivalence.Q n hX

end SymmetricSpectrum.HomotopySetting

namespace AddCommGrpCat

/-- The first map of the mod-`m` coefficient sequence is multiplication by `m`: `1 ↦ m`. -/
theorem modBocksteinExtension_f_one (m : ℕ) :
    ConcreteCategory.hom (modBocksteinExtension m).f ((1 : ℤ) : ZMod m) = (m : ZMod (m ^ 2)) := by
  change ZMod.lift m ⟨zmultiplesHom _ (m : ZMod (m ^ 2)), _⟩ ((1 : ℤ) : ZMod m) = _
  rw [ZMod.lift_coe]
  simp only [zmultiplesHom_apply, one_zsmul]

/-- The second map of the mod-`m` coefficient sequence is reduction: `1 ↦ 1`. -/
theorem modBocksteinExtension_g_one (m : ℕ) :
    ConcreteCategory.hom (modBocksteinExtension m).g ((1 : ℤ) : ZMod (m ^ 2)) =
      ((1 : ℤ) : ZMod m) := by
  change ZMod.castHom (dvd_pow_self m two_ne_zero) (ZMod m) ((1 : ℤ) : ZMod (m ^ 2)) = _
  rw [map_intCast]

/-- A short complex of abelian groups is short exact iff `f` is injective, `g` is
surjective and `ker g ⊆ im f`. -/
theorem shortComplex_shortExact_iff (S : ShortComplex AddCommGrpCat.{0}) :
    S.ShortExact ↔ Function.Injective S.f ∧ Function.Surjective S.g ∧
      ∀ y : S.X₂, S.g y = 0 → ∃ x : S.X₁, S.f x = y := by
  constructor
  · intro h
    exact ⟨(AddCommGrpCat.mono_iff_injective _).1 h.mono_f,
      (AddCommGrpCat.epi_iff_surjective _).1 h.epi_g, (ShortComplex.ab_exact_iff S).1 h.exact⟩
  · rintro ⟨hi, hs, he⟩
    have := (AddCommGrpCat.mono_iff_injective _).2 hi
    have := (AddCommGrpCat.epi_iff_surjective _).2 hs
    exact { exact := (ShortComplex.ab_exact_iff S).2 he }

/-- The hypothesis of the definition: for `m ≠ 0` the coefficient sequence `0 → ℤ/m → ℤ/m² → ℤ/m → 0` is
short exact. -/
theorem modBocksteinExtension_shortExact (m : ℕ) (hm : m ≠ 0) :
    (modBocksteinExtension m).ShortExact := by
  have : NeZero m := ⟨hm⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hf : ∀ x : ZMod m, (modBocksteinExtension m).f x = ((x.val * m : ℕ) : ZMod (m ^ 2)) := by
    intro x
    conv_lhs => rw [← ZMod.intCast_zmod_cast x]
    change (ZMod.lift m ⟨zmultiplesHom (ZMod (m ^ 2)) (m : ZMod (m ^ 2)), _⟩)
      ((x.cast : ℤ) : ZMod m) = ((x.val * m : ℕ) : ZMod (m ^ 2))
    rw [ZMod.lift_coe]
    simp only [zmultiplesHom_apply, zsmul_eq_mul, ZMod.intCast_cast, ZMod.natCast_val,
      Nat.cast_mul]
  have hg : ∀ y : ZMod (m ^ 2), (modBocksteinExtension m).g y = (y.cast : ZMod m) :=
    fun _ => rfl
  rw [shortComplex_shortExact_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    change ZMod m at x
    rw [hf] at hx
    change ((x.val * m : ℕ) : ZMod (m ^ 2)) = 0 at hx
    rw [ZMod.natCast_eq_zero_iff, pow_two, Nat.mul_dvd_mul_iff_right hm0] at hx
    exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt hx (ZMod.val_lt x))
  · intro z
    change ZMod m at z
    refine ⟨((z.val : ZMod (m ^ 2)) : (modBocksteinExtension m).X₂), ?_⟩
    rw [hg]
    change (((z.val : ZMod (m ^ 2))).cast : ZMod m) = z
    rw [ZMod.cast_natCast (dvd_pow_self m two_ne_zero), ZMod.natCast_zmod_val]
  · intro y hy
    change ZMod (m ^ 2) at y
    rw [hg] at hy
    change (y.cast : ZMod m) = 0 at hy
    rw [← ZMod.natCast_zmod_val y, ZMod.cast_natCast (dvd_pow_self m two_ne_zero),
      ZMod.natCast_eq_zero_iff] at hy
    obtain ⟨t, ht⟩ := hy
    have hlt : m * t < m * m := by rw [← ht, ← pow_two]; exact ZMod.val_lt y
    have htm : t < m := Nat.lt_of_mul_lt_mul_left hlt
    refine ⟨((t : ZMod m) : (modBocksteinExtension m).X₁), ?_⟩
    rw [hf]
    change (((t : ZMod m).val * m : ℕ) : ZMod (m ^ 2)) = y
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt htm, ← ZMod.natCast_zmod_val y, ht, mul_comm]

/-- Degenerate case: for `m = 0` the sequence `ℤ --0--> ℤ --id--> ℤ` is not
short exact (its first map is not injective), so no mod-`0` Bockstein is asserted. -/
theorem modBocksteinExtension_zero_not_shortExact :
    ¬ (modBocksteinExtension 0).ShortExact := by
  rw [shortComplex_shortExact_iff]
  rintro ⟨hi, -, -⟩
  have h1 : (modBocksteinExtension 0).f (1 : ZMod 0) = (modBocksteinExtension 0).f 0 := by
    rw [map_zero, show (1 : ZMod 0) = ((1 : ℤ) : ZMod 0) from Int.cast_one.symm]
    change (ZMod.lift 0 ⟨zmultiplesHom (ZMod (0 ^ 2)) ((0 : ℕ) : ZMod (0 ^ 2)), _⟩)
      ((1 : ℤ) : ZMod 0) = 0
    exact (ZMod.lift_coe 0 _ 1).trans (by simp only [zmultiplesHom_apply, Nat.cast_zero,
      smul_zero])
  exact one_ne_zero (α := ℤ) (hi h1)

end AddCommGrpCat

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Characterisation: the k-invariant vanishes on `X`, `k_n ∘ p_{n-1} = 0`. -/
theorem IsKInvariant.comp_eq_zero {π : ℤ → C ⥤ AddCommGrpCat.{w}} {H : AddCommGrpCat.{w} ⥤ C}
    {n : ℤ} {X P P' : C} {e : (π n).obj ((H.obj ((π n).obj X))⟦n⟧) ≅ (π n).obj X}
    {p : X ⟶ P} {p' : X ⟶ P'} {k : P' ⟶ ((H.obj ((π n).obj X))⟦n⟧)⟦(1 : ℤ)⟧}
    (h : IsKInvariant π H n e p p' k) : p' ≫ k = 0 := by
  obtain ⟨-, -, i, j, rfl, -, hT⟩ := h
  have h0 : j ≫ k = 0 := comp_distTriang_mor_zero₂₃ _ hT
  rw [Category.assoc, h0, comp_zero]

/-- For rational spectra, a vanishing k-invariant splits the Postnikov stage,
`P_nX ≅ ΣⁿH(π_nX) ⊕ P_{n-1}X`. -/
theorem IsKInvariant.nonempty_iso_biprod_of_zero {π : ℤ → C ⥤ AddCommGrpCat.{w}}
    {H : AddCommGrpCat.{w} ⥤ C} {n : ℤ} {X P P' : C}
    {e : (π n).obj ((H.obj ((π n).obj X))⟦n⟧) ≅ (π n).obj X} {p : X ⟶ P} {p' : X ⟶ P'}
    (h : IsKInvariant π H n e p p' 0) :
    Nonempty (P ≅ (H.obj ((π n).obj X))⟦n⟧ ⊞ P') := by
  obtain ⟨-, -, i, j, -, -, hT⟩ := h
  obtain ⟨e', -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT rfl
  exact ⟨e'⟩

/-- Degenerate case: if `H(π_nX)` is a zero object, then `P_nX → P_{n-1}X` under `X` is an
isomorphism (the fibre `ΣⁿH(π_nX)` of `j` vanishes, and `j` is the unique map with `j ∘ p = p'`). -/
theorem IsKInvariant.isIso_of_isZero {π : ℤ → C ⥤ AddCommGrpCat.{w}} {H : AddCommGrpCat.{w} ⥤ C}
    {n : ℤ} {X P P' : C} {e : (π n).obj ((H.obj ((π n).obj X))⟦n⟧) ≅ (π n).obj X}
    {p : X ⟶ P} {p' : X ⟶ P'} {k : P' ⟶ ((H.obj ((π n).obj X))⟦n⟧)⟦(1 : ℤ)⟧}
    (h : IsKInvariant π H n e p p' k) (hH : IsZero (H.obj ((π n).obj X))) (j : P ⟶ P')
    (hj : p ≫ j = p') : IsIso j := by
  obtain ⟨hp, hp', i, j', hj', -, hT⟩ := h
  have hjj : j = j' :=
    (hp.2 P' fun l hl => hp'.1 l (by omega)).1 (hj.trans hj'.symm)
  subst hjj
  exact (Triangle.isZero₁_iff_isIso₂ _ hT).1 ((shiftFunctor C n).map_isZero hH)

/-- The Bockstein morphism kills the image of `HB`: `δ ∘ Hj = 0`. -/
theorem BocksteinMorphism.map_g_comp_δ {H : AddCommGrpCat.{w} ⥤ C}
    {s : ShortComplex AddCommGrpCat.{w}} (β : BocksteinMorphism H s) : H.map s.g ≫ β.δ = 0 :=
  comp_distTriang_mor_zero₂₃ _ β.distinguished

/-- The mod-`m` Bockstein of the fundamental class `ι ∈ H⁰(H(ℤ/m); ℤ/m)` is the Bockstein
morphism `δ` itself. -/
theorem modBockstein_fundamentalClass {H : AddCommGrpCat.{0} ⥤ C} {m : ℕ}
    (β : BocksteinMorphism H (AddCommGrpCat.modBocksteinExtension m)) :
    modBockstein β (n := 0) (n' := 1) (by norm_num) (ShiftedHom.mk₀ 0 rfl (𝟙 _)) = β.δ :=
  ShiftedHom.mk₀_id_comp 0 rfl β.δ

end CategoryTheory.Pretriangulated

