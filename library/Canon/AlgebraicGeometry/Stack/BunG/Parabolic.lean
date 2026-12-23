import Canon.AlgebraicGeometry.Stack.BunG
import Canon.AlgebraicGeometry.Stack.BunG.Stability
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower
import Mathlib.CategoryTheory.FiberedCategory.Fiber

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

/-- `𝒳(T)`: the isomorphism classes of the groupoid `π.Fiber T` of `T`-points of a stack
`π : 𝒳 ⥤ 𝒮` (objects over `T`, morphisms over `𝟙 T`); `𝒴(F_{q₁})` for `T = Spec F_{q₁}`.
See more: fgv-whittaker-patterns, §0.3, unnumbered.
Catalogue: rt-def-fq-points-stack. -/
abbrev FiberIsoClasses {𝒮 𝒳 : Type*} [Category 𝒮] [Category 𝒳] (π : 𝒳 ⥤ 𝒮) (T : 𝒮) :=
  Skeleton (π.Fiber T)

end CategoryTheory.Functor

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 B : Over X} [GrpObj 𝒢] [GrpObj B] (i : B ⟶ 𝒢)

/-- `y_T : T → X_T = X ×_S T`, the section `y` of `p` in the family over `T`, as a map over `X`.
See more: frenkel-langlands-loop-groups, §10.5.2, unnumbered, p. 372.
Catalogue: rt-def-parabolic-structure. -/
def Bun.fibreSection (y : S ⟶ X) (hy : y ≫ p = 𝟙 S) (T : Over S) :
    Over.mk (T.hom ≫ y) ⟶ (Over.pullback p).obj T :=
  Over.homMk (pullback.lift (𝟙 T.left) (T.hom ≫ y) (by
    rw [Category.assoc, hy]; exact (Category.id_comp _).trans (Category.comp_id _).symm))
    (pullback.lift_snd _ _ _)

/-- A parabolic structure at `y` on a family `(T, P)` of `𝒢`-bundles: a reduction of the fibre
`P_y` to `B` along `i : B → 𝒢`, a `B`-torsor `E` over `T` with a `B`-equivariant `E → P` over `y_T`.
See more: frenkel-langlands-loop-groups, §10.5.2, unnumbered, p. 372.
Catalogue: rt-def-parabolic-structure. -/
structure Bun.ParabolicStructure (y : S ⟶ X) (hy : y ≫ p = 𝟙 S) (a : Bun p 𝒢) where
  /-- The `B`-torsor `E` over `T` (over `X` through `y`). -/
  torsor : Scheme.Torsor B (Over.mk (a.base.hom ≫ y))
  /-- The reduction `E → P_y ⊂ P`. -/ map : torsor.tot ⟶ a.torsor.tot
  map_proj : map ≫ a.torsor.proj = torsor.proj ≫ Bun.fibreSection y hy a.base
  smul_map : ModObj.smul (M := B) (X := torsor.tot) ≫ map =
    (i ⊗ₘ map) ≫ ModObj.smul (M := 𝒢) (X := a.torsor.tot)

/-- `Bun_{G,(y_j)}`: families of `𝒢`-bundles with a parabolic structure at each `y_j`.
See more: frenkel-langlands-loop-groups, §10.5.2-10.5.3, unnumbered, pp. 372-373.
Catalogue: rt-con-moduli-stack-parabolic-g-bundles. -/
structure BunParabolic {ι : Type*} (y : ι → (S ⟶ X)) (hy : ∀ j, y j ≫ p = 𝟙 S) where
  /-- The `𝒢`-bundle. -/ bundle : Bun p 𝒢
  /-- The reduction at `y_j`. -/ parabolic (j : ι) : Bun.ParabolicStructure i (y j) (hy j) bundle

namespace BunParabolic

variable {i} {ι : Type*} {y : ι → (S ⟶ X)} {hy : ∀ j, y j ≫ p = 𝟙 S}

/-- A morphism of `Bun_{G,(y_j)}`: one of `Bun_𝒢` and `B`-equivariant maps of the reductions
commuting with the reduction maps.
See more: frenkel-langlands-loop-groups, §10.5.2-10.5.3, unnumbered, pp. 372-373.
Catalogue: rt-con-moduli-stack-parabolic-g-bundles. -/
@[ext]
structure Hom (a b : BunParabolic i y hy) where
  /-- On the bundles. -/ bundle : a.bundle ⟶ b.bundle
  /-- On the reductions. -/
  parabolic (j : ι) : (a.parabolic j).torsor.tot ⟶ (b.parabolic j).torsor.tot
  [isModHom (j : ι) : IsModHom B (parabolic j)]
  map_comm (j : ι) : (a.parabolic j).map ≫ bundle.tot = parabolic j ≫ (b.parabolic j).map
attribute [instance] Hom.isModHom

/-- `Bun_{G,(y_j)}` as a category (fibred in groupoids over `Sch/S` through `forget`).
See more: frenkel-langlands-loop-groups, §10.5.2-10.5.3, unnumbered, pp. 372-373.
Catalogue: rt-con-moduli-stack-parabolic-g-bundles. -/
instance : Category (BunParabolic i y hy) where
  Hom := Hom
  id a := ⟨𝟙 _, fun _ ↦ 𝟙 _, fun j ↦ show (a.parabolic j).map ≫ 𝟙 _ = 𝟙 _ ≫ _ by
    rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.bundle ≫ g.bundle, fun j ↦ f.parabolic j ≫ g.parabolic j, fun j ↦
    show _ ≫ f.bundle.tot ≫ g.bundle.tot = (f.parabolic j ≫ g.parabolic j) ≫ _ by
      rw [← Category.assoc, f.map_comm, Category.assoc, g.map_comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (funext fun _ ↦ Category.assoc _ _ _)

/-- The forgetful map `Bun_{G,(y_j)} → Bun_G`.
See more: frenkel-langlands-loop-groups, §10.5.2-10.5.3, unnumbered, pp. 372-373.
Catalogue: rt-con-moduli-stack-parabolic-g-bundles. -/
def forget : BunParabolic i y hy ⥤ Bun p 𝒢 where
  obj a := a.bundle
  map f := Hom.bundle f
  map_id _ := rfl
  map_comp _ _ := rfl

end BunParabolic

attribute [local instance] Over.grpObjMkPullbackSnd

variable {R : CommRingCat.{u}} {q : X ⟶ Spec R} {P L : Over X} [GrpObj P] [GrpObj L]

/-- The functional `d ∈ Hom(P, 𝔾_m)^*` is strictly dominant, for a parabolic subgroup `i : P ↪ 𝒢`
that belongs to the stability datum `D` of `𝒢`: `d(2ρ_P)` is positive, and it is larger than
`d(2ρ_Q)` for every parabolic `Q ⊋ P` of `D`. For `P = 𝒢` every `d` is strictly dominant.
The source asks that `d(α) > 0` for every simple root `α` of `𝒢` that is no root of the Levi
quotient of `P`. Up to roots of the latter, `2ρ_P - 2ρ_Q` is a sum of such `α`, and every one that
is a root of the Levi quotient of `Q` occurs in it; so the two conditions agree if `D` holds all
proper parabolic subgroups that contain `P`.
See more: beilinson-drinfeld-hitchin, p. 53, prose.
Catalogue: rt-def-harder-narasimhan-stratum. -/
def _root_.ComplementaryLemmas.IsStrictlyDominant (D : Bun.StabilityDatum q 𝒢) (i : P ⟶ 𝒢)
    (d : {χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ) :
    Prop :=
  (IsIso i ∨ ∃ (j : D.Idx) (e : P ≅ D.parabolic j), IsMonHom e.hom ∧ e.hom ≫ D.incl j = i) ∧
  ∀ (j : D.Idx) (e : P ≅ D.parabolic j) (_ : IsMonHom e.hom), e.hom ≫ D.incl j = i →
    0 < d ⟨e.hom ≫ D.twoRho j, inferInstance⟩ ∧
    ∀ (k : D.Idx) (h : P ⟶ D.parabolic k) (_ : IsMonHom h), h ≫ D.incl k = i → ¬ IsIso h →
      d ⟨h ≫ D.twoRho k, inferInstance⟩ < d ⟨e.hom ≫ D.twoRho j, inferInstance⟩

/-- The Shatz stratum `Shatz^d_P` for a parabolic `i : P ↪ 𝒢` with Levi quotient `π : P ↠ L` and a
strictly dominant `d ∈ Hom(P, 𝔾_m)^*`: families of `P`-bundles `F` at whose geometric points
`deg χ_*F = d(χ)` for every character `χ` and the `L`-bundle `π_*F` is semistable (relative to the
stability datum `DL` of `L`). It is empty if `d` is not strictly dominant.
See more: beilinson-drinfeld-hitchin, p. 53, prose.
Catalogue: rt-def-harder-narasimhan-stratum. -/
def Bun.shatzStratum (D : Bun.StabilityDatum q 𝒢) (i : P ⟶ 𝒢) (DL : Bun.StabilityDatum q L)
    (π : P ⟶ L) [IsMonHom π]
    (d : {χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ) :
    ObjectProperty (Bun q P) := fun a ↦
  ComplementaryLemmas.IsStrictlyDominant D i d ∧
  ∀ (b : Bun q P) (_ : b ⟶ a), b.base.left.IsGeometricPoint →
    (∀ χ : {χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ},
      letI := χ.2; ∀ l : Bun.Induction q χ.1,
      Nonempty ((⟨l.base, l.torsor⟩ : Bun q P) ≅ b) → DL.deg ⟨l.base, l.induced⟩ = d χ) ∧
    ∀ r : Bun.Induction q π,
      Nonempty ((⟨r.base, r.torsor⟩ : Bun q P) ≅ b) → DL.IsSemistable ⟨r.base, r.induced⟩

namespace Laumon

variable {T : Over S} {Ω : ℕ → X.Modules} {n : ℕ}

/-- `F_1 ⊂ F_{m+1}`, the composite of the inclusions of a flag.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-representable-morphism-q-m-n. -/
def Flag.inclFromOne (F : Flag p T n) : ∀ m : ℕ, F.step 1 ⟶ F.step (m + 1)
  | 0 => 𝟙 _
  | m + 1 => F.inclFromOne m ≫ F.incl (m + 1)

/-- `s_n : Ω^n ≅ J_n = F_1`, the bottom of an `Ω`-flag of rank `n + 1`
(`F_1 → F_1/F_0` is an isomorphism as `F_0 = 0`).
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-representable-morphism-q-m-n. -/
def OmegaFlag.bottom (F : OmegaFlag p T Ω (n + 1)) : family.const p T (Ω n) ⟶ F.step 1 :=
  haveI := cokernel.π_of_zero (F.bot.eq_of_src (F.incl 0) 0)
  (F.gr 0 n.succ_pos).hom ≫ inv (cokernel.π (F.incl 0))

/-- `ν̃ : Q̃ → M'_{n+1}`, `{L, s, J, (J_i), (s_i)} ↦ {L, s ∘ s_n}` with `s_n : Ω^n ≅ J_n ⊂ J`, into
pairs `{L, Ω^n ⊠ O_T → L}` (`Under`); on isomorphisms, the isomorphism of `L`.
See more: fgkv-geometric-whittaker, §3.2, prose.
See more: fgkv-geometric-whittaker, §3.5, unnumbered (p. 13).
Catalogue: rt-con-representable-morphism-q-m-n. -/
def LaumonQ.nuTilde : LaumonQ p T Ω (n + 1) ⥤ Under (family.const p T (Ω n)) where
  obj q := Under.mk (q.flag.bottom ≫ q.flag.inclFromOne n ≫ q.emb)
  map {q q'} φ := Under.homMk (FlaggedModification.Hom.sheaf φ).hom (by
    let ψ := OmegaFlag.Hom.flag (FlaggedModification.Hom.flag φ)
    have key (m : ℕ) : q.flag.inclFromOne m ≫ (Flag.Hom.iso ψ (m + 1)).hom =
        (Flag.Hom.iso ψ 1).hom ≫ q'.flag.inclFromOne m := by
      induction m with
      | zero => simp only [Flag.inclFromOne, Category.id_comp, Category.comp_id]
      | succ m ih => simp only [Flag.inclFromOne, Category.assoc, Flag.Hom.comm, reassoc_of% ih]
    have := cokernel.π_of_zero (q.flag.bot.eq_of_src (q.flag.incl 0) 0)
    have := cokernel.π_of_zero (q'.flag.bot.eq_of_src (q'.flag.incl 0) 0)
    have hinv : inv (cokernel.π (q.flag.incl 0)) ≫ (Flag.Hom.iso ψ 1).hom =
        Flag.grMap ψ 0 ≫ inv (cokernel.π (q'.flag.incl 0)) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      simp only [Flag.grMap, cokernel.π_desc]
    have hb : q.flag.bottom ≫ (Flag.Hom.iso ψ 1).hom = q'.flag.bottom := by
      simp only [OmegaFlag.bottom, Category.assoc, hinv]
      rw [← Category.assoc, OmegaFlag.Hom.gr_comm]
    simp only [Under.mk_hom, Category.assoc]
    rw [FlaggedModification.Hom.emb_comm φ, reassoc_of% key n, reassoc_of% hb])
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The graph of `r : Q̃ → Q` at `q = {L, s, J, (J_i), (s_i)}`: `r(q) = {L, (F_i), (s'_i)}` in
naive `Q`, `F_i ⊇ s(J_i)` through `J_i → F_i`, the subbundles `F_i` saturated (the subquotients
are line bundles), `s'_i` induced by `s_i` and `s`. Indices ascend: `J_i = q.flag.step (n - i)`.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-map-sets-r-q-q. -/
structure LaumonQ.Saturation (q : LaumonQ p T Ω n) where
  /-- `r(q)`. -/ target : NaiveQ p T Ω n
  /-- `F_n ≅ L`. -/ top : target.flag.step n ≅ q.sheaf
  /-- `J_i → F_i`, the restriction of `s`. -/ map (j : ℕ) : q.flag.step j ⟶ target.flag.step j
  map_comm (j : ℕ) : q.flag.incl j ≫ map (j + 1) = map j ≫ target.flag.incl j
  map_top : map n ≫ top.hom = q.emb
  sec_eq (j : ℕ) (h : j < n) : target.sec j =
    (q.flag.gr j h).hom ≫ cokernel.map _ _ (map j) (map (j + 1)) (map_comm j)

end Laumon

end AlgebraicGeometry
