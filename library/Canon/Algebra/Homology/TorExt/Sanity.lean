import Canon.Algebra.Homology.TorExt
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Data.ZMod.Basic
import Canon.Aliases.CategoryG

universe u

open CategoryTheory Limits MonoidalCategory

namespace TorExtSanity

/-- `- ⊗ N` on `ModuleCat R` preserves finite colimits. Since `ModuleCat R` is braided and closed,
`tensorRight N` is a left adjoint. -/
instance tensoringRight_preservesFiniteColimits {R : Type u} [CommRing R] (N : ModuleCat.{u} R) :
    PreservesFiniteColimits ((tensoringRight (ModuleCat.{u} R)).obj N) :=
  inferInstanceAs (PreservesFiniteColimits (tensorRight N))

/-- `ℤ` is a projective `ℤ`-module. -/
instance int_projective : Projective (ModuleCat.of ℤ ℤ) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)

/-- The terms of the free resolution `0 → ℤ --×n--> ℤ → ℤ/n → 0`: `ℤ` in degrees `0` and `1`,
zero above. -/
def zmodResX : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ ℤ
  | _ + 2 => ModuleCat.of ℤ PUnit

/-- The differentials: multiplication by `n` from degree `1` to degree `0`, zero above. -/
def zmodResD (n : ℕ) : ∀ k : ℕ, zmodResX (k + 1) ⟶ zmodResX k
  | 0 => ModuleCat.ofHom ((n : ℤ) • LinearMap.id)
  | _ + 1 => 0

/-- The chain complex `⋯ → 0 → ℤ --×n--> ℤ`. -/
def zmodResComplex (n : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of zmodResX (zmodResD n) fun k => by cases k <;> exact Limits.zero_comp

theorem zmodResComplex_free (n k : ℕ) : Module.Free ℤ ((zmodResComplex n).X k) :=
  match k with
  | 0 => Module.Free.self ℤ
  | 1 => Module.Free.self ℤ
  | _ + 2 => Module.Free.of_subsingleton ℤ PUnit

/-- The augmentation `ℤ → ℤ/n`, reduction mod `n`. -/
def zmodResAug (n : ℕ) : (zmodResComplex n).X 0 ⟶ ModuleCat.of ℤ (ZMod n) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap

theorem zmodRes_d_comp_aug (n : ℕ) : (zmodResComplex n).d 1 0 ≫ zmodResAug n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ) => ?_)
  change (((n : ℤ) * x : ℤ) : ZMod n) = 0
  push_cast
  rw [ZMod.natCast_self, zero_mul]

/-- The short complex `ℤ --×n--> ℤ → ℤ/n` (Davis–Kirk p. 28 at `n = 2`). -/
def zmodPresentation (n : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk ((zmodResComplex n).d 1 0) (zmodResAug n) (zmodRes_d_comp_aug n)

/-- `0 → ℤ --×n--> ℤ → ℤ/n → 0` is short exact for `n ≠ 0`. -/
theorem zmodPresentation_shortExact (n : ℕ) [NeZero n] : (zmodPresentation n).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ℤ) hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).1 hx
    exact ⟨y, hy.symm⟩
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun x : ℤ => (n : ℤ) * x)
    exact mul_right_injective₀ (Int.natCast_ne_zero.2 (NeZero.ne n))
  · rw [ModuleCat.epi_iff_surjective]
    intro (y : ZMod n)
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := n) y
    exact ⟨x, hx⟩

/-- The augmentation as a chain map to `ℤ/n` concentrated in degree `0`. -/
noncomputable def zmodResπ (n : ℕ) :
    zmodResComplex n ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ZMod n)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨zmodResAug n, zmodRes_d_comp_aug n⟩

/-- `ℤ --×n--> ℤ → ℤ/n → 0` is exact, `×n` is injective, and the terms above degree `1` vanish. -/
instance zmodResπ_quasiIso (n : ℕ) [NeZero n] : QuasiIso (zmodResπ n) := ⟨fun k => by
  have hS := zmodPresentation_shortExact n
  cases k with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · exact ⟨hS.exact, hS.epi_g⟩
    all_goals rfl
  | succ k =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k
          (by simp only [ChainComplex.prev, Nat.reduceEqDiff])
          (by simp only [ChainComplex.next_nat_succ]),
        ShortComplex.moduleCat_exact_iff]
      match k with
      | 0 =>
        intro (x : ℤ) hx
        have hx0 : x = 0 :=
          (ModuleCat.mono_iff_injective _).1 hS.mono_f (hx.trans (map_zero _).symm)
        exact ⟨0, by rw [map_zero]; exact hx0.symm⟩
      | k + 1 => exact fun x _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
    · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- Hatcher's free resolution `0 → ℤ --×n--> ℤ → ℤ/n → 0` of `ℤ/n` (Hatcher, Algebraic Topology,
§3.1, p. 193). -/
noncomputable def zmodResolution (n : ℕ) [NeZero n] :
    ModuleCat.FreeResolution (ModuleCat.of ℤ (ZMod n)) where
  complex := zmodResComplex n
  projective k := by
    have := zmodResComplex_free n k
    infer_instance
  π := zmodResπ n
  free := zmodResComplex_free n

/-- Evaluation at `1`: `Hom_ℤ(ℤ, G) ≃ G`. -/
def evalOne (G : ModuleCat.{0} ℤ) : (ModuleCat.of ℤ ℤ ⟶ G) ≃+ G where
  toFun φ := φ.hom 1
  invFun g := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ G g)
  left_inv φ := by
    ext
    exact LinearMap.toSpanSingleton_apply_one ℤ G _
  right_inv g := LinearMap.toSpanSingleton_apply_one ℤ G g
  map_add' _ _ := rfl

/-- The short complex `0 → ℤ → ℤ → 0` with `f = 𝟙` and `g = 0`: exact, but `g` is not onto. -/
def idZeroComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (𝟙 (ModuleCat.of ℤ ℤ)) (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) comp_zero

section TorHomology

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}

/-- Degree `n` of `P_M ⊗ N` is `P_n ⊗ N`: the second variable `N` enters every term. -/
theorem tensorComplex_X (P : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (P.tensorComplex N).X n = P.complex.X n ⊗ N :=
  rfl

/-- For every projective resolution `P` of `M`, `H_n(P_M ⊗ N)` is Mathlib's derived-functor
`Tor'_n(M, N)`. -/
theorem torHomology_iso_tor' (P : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    Nonempty (((Tor' (ModuleCat.{u} R) n).obj M).obj N ≅ P.torHomology N n) :=
  ⟨P.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} R)).obj N) n⟩

/-- Degree zero: `H_0(P_M ⊗ N) ≅ M ⊗ N`, by right exactness of `- ⊗ N`. -/
theorem torHomology_zero_iso (P : ProjectiveResolution M) (N : ModuleCat.{u} R) :
    Nonempty (P.torHomology N 0 ≅ M ⊗ N) :=
  ⟨(P.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} R)).obj N) 0).symm ≪≫
    (Functor.leftDerivedZeroIsoSelf ((tensoringRight (ModuleCat.{u} R)).obj N)).app M⟩

/-- Degenerate case: if `M` is projective, `H_{n+1}(P_M ⊗ N) = 0` for every resolution `P`. -/
theorem torHomology_succ_isZero_of_projective [Projective M] (P : ProjectiveResolution M)
    (N : ModuleCat.{u} R) (n : ℕ) : IsZero (P.torHomology N (n + 1)) :=
  (isZero_Tor'_succ_of_projective (ModuleCat.{u} R) M N n).of_iso
    (P.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} R)).obj N) (n + 1)).symm

end TorHomology

/-- Hatcher's example `Tor(ℤ, G) = 0` (`ℤ` is free), on Mathlib's `Tor'`: all higher `Tor'_n(ℤ, G)`
vanish. -/
theorem tor'_int_succ_isZero (G : ModuleCat.{0} ℤ) (n : ℕ) :
    IsZero (((Tor' (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj G) :=
  isZero_Tor'_succ_of_projective (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) G n

/-- Hatcher's `Tor₀(H, G) ≅ H ⊗ G`, on Mathlib's `Tor'`. -/
theorem tor'_zero_iso (H G : ModuleCat.{0} ℤ) :
    Nonempty (((Tor' (ModuleCat.{0} ℤ) 0).obj H).obj G ≅ H ⊗ G) :=
  ⟨(Functor.leftDerivedZeroIsoSelf ((tensoringRight (ModuleCat.{0} ℤ)).obj G)).app H⟩

/-- `Tor(ℤ, G) = Tor^ℤ_1(ℤ, G) = 0`. It fails for `Tor^ℤ_0(ℤ, G) = G`. -/
theorem intTor_int_isZero (G : ModuleCat.{0} ℤ) : IsZero (ModuleCat.intTor (ModuleCat.of ℤ ℤ) G) :=
  isZero_Tor'_succ_of_projective (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) G 0

/-- `Tor(H, G) ≅ H₁(F ⊗ G)` for every free resolution `F` of `H`: the abbreviation sits in degree
`1`. It fails in degree `2` (`Tor_2(ℤ/2, ℤ/2) = 0`, while `H₁(F ⊗ ℤ/2) = ℤ/2` for
`F = ℤ --×2--> ℤ`) and in degree `0`. -/
theorem intTor_iso_torHomology {H : ModuleCat.{0} ℤ} (F : ModuleCat.FreeResolution H)
    (G : ModuleCat.{0} ℤ) :
    Nonempty (ModuleCat.intTor H G ≅ F.toProjectiveResolution.torHomology G 1) :=
  ⟨F.toProjectiveResolution.isoLeftDerivedObj ((tensoringRight (ModuleCat.{0} ℤ)).obj G) 1⟩

/-- If `M` is projective then `Ext^{n+1}_R(M, N) = 0`. -/
theorem ext_succ_isZero_of_projective {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    [Projective M] (n : ℕ) :
    IsZero (((Ext R (ModuleCat.{u} R) (n + 1)).obj (Opposite.op M)).obj N) :=
  isZero_Ext_succ_of_projective M N n

/-- `Ext⁰_R(M, N) ≅ Hom_R(M, N)` for all `M`, `N`. It pins the
degree convention: it fails for a degree-shifted Ext, whose degree `0` is `0`. The proof computes
`H⁰(Hom(P_M, N))` as the kernel of `Hom(P₀, N) → Hom(P₁, N)`, which is `Hom(M, N)` because
`P₁ → P₀ → M → 0` is a cokernel. -/
theorem ext_zero_iso {R : Type u} [CommRing R] (M N : ModuleCat.{u} R) :
    Nonempty (((Ext R (ModuleCat.{u} R) 0).obj (Opposite.op M)).obj N ≅
      ModuleCat.of R (M ⟶ N)) := by
  let P := ProjectiveResolution.of M
  let K := P.complex.linearYonedaObj R N
  let S := K.sc' 0 0 1
  have hf : S.f = 0 :=
    K.shape _ _ (by simp only [ComplexShape.up_Rel, zero_add, one_ne_zero, not_false_eq_true])
  let π₀ : P.complex.X 0 ⟶ M := P.π.f 0
  have hπ : P.complex.d 1 0 ≫ π₀ = 0 := P.complex_d_comp_π_f_zero
  have : Epi π₀ := inferInstanceAs (Epi (P.π.f 0))
  let ι : ModuleCat.of R (M ⟶ N) ⟶ S.X₂ := ModuleCat.ofHom (Linear.leftComp R N π₀)
  have hι : ι ≫ S.g = 0 := by
    ext (φ : M ⟶ N)
    change P.complex.d 1 0 ≫ π₀ ≫ φ = 0
    rw [← Category.assoc, hπ, zero_comp]
  have desc_fac : ∀ (ψ : P.complex.X 0 ⟶ N) (hψ : P.complex.d 1 0 ≫ ψ = 0),
      π₀ ≫ P.isColimitCokernelCofork.desc (CokernelCofork.ofπ ψ hψ) = ψ := fun ψ hψ =>
    P.isColimitCokernelCofork.fac (CokernelCofork.ofπ ψ hψ) WalkingParallelPair.one
  have hc : IsLimit (KernelFork.ofι ι hι) := by
    refine KernelFork.IsLimit.ofι _ _ (fun {W} w hw =>
      let w' : W →ₗ[R] (P.complex.X 0 ⟶ N) := w.hom
      have hw' : ∀ x, P.complex.d 1 0 ≫ w' x = 0 := fun x => congr($hw x)
      ModuleCat.ofHom
      { toFun := fun x => P.isColimitCokernelCofork.desc (CokernelCofork.ofπ (w' x) (hw' x))
        map_add' := fun x y => (cancel_epi π₀).1 (by
          simp only [desc_fac]
          erw [Preadditive.comp_add, desc_fac, desc_fac]
          exact map_add w' x y)
        map_smul' := fun r x => (cancel_epi π₀).1 (by
          simp only [desc_fac, RingHom.id_apply]
          erw [Linear.comp_smul, desc_fac]
          exact map_smul w' r x) }) ?_ ?_
    · intro W w hw
      ext x
      exact desc_fac _ _
    · intro W w hw m hm
      refine ModuleCat.hom_ext (LinearMap.ext fun x => (cancel_epi π₀).1 ?_)
      refine Eq.trans ?_ (desc_fac (w.hom x) _).symm
      exact congr($hm x)
  exact ⟨P.isoExt 0 N ≪≫ K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
      (ComplexShape.next_eq' _ rfl) ≪≫
    (ShortComplex.LeftHomologyData.ofIsLimitKernelFork S hf _ hc).homologyIso⟩

/-- Degenerate case: if `F₁ = 0` (e.g. a free `H` resolved by itself) then `Ext(H, G) = 0`, since
`H¹(F; G)` is a subquotient of `F₁* = Hom(F₁, G)`. -/
theorem ext_isZero_of_isZero_one {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (F : ModuleCat.FreeResolution M) (G : ModuleCat.{u} R) (h : IsZero (F.complex.X 1)) :
    IsZero (F.extGroup G) := by
  have hs : Subsingleton (F.complex.X 1 ⟶ G) := ⟨fun a b => h.eq_of_src a b⟩
  refine ShortComplex.isZero_homology_of_isZero_X₂ (S := (F.dualComplex G).sc 2) ?_
  exact @AddCommGrpCat.isZero_of_subsingleton _ hs

/-- Agreement with Mathlib: for every free resolution `F` of `M`, Hatcher's `H¹(F; G)` is
`Ext¹_R(M, G)` (Mathlib's `Ext ℤ (ModuleCat R) 1`, an abelian group). At `F₁*` the augmented dual
complex and the dual of the deleted resolution have the same maps in and out, and
`ProjectiveResolution.isoExt` computes `Ext¹` from the latter. It fails for `H⁰(F; G) = 0` at
`(ℤ/2, ℤ)`, where `Ext¹ = ℤ/2`. -/
theorem ext_iso_Ext {R : Type u} [Ring R] {M : ModuleCat.{u} R} (F : ModuleCat.FreeResolution M)
    (G : ModuleCat.{u} R) :
    Nonempty (F.extGroup G ≅ (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj
      (((Ext ℤ (ModuleCat.{u} R) 1).obj (Opposite.op M)).obj G)) :=
  ⟨(F.dualComplex G).homologyIsoSc' 1 2 3 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (S₂ :=
        ((F.complex.linearYonedaObj ℤ G).sc' 0 1 2).map (forget₂ (ModuleCat ℤ) AddCommGrpCat))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by ext; rfl) (by ext; rfl)) ≪≫
    ((F.complex.linearYonedaObj ℤ G).sc' 0 1 2).mapHomologyIso
      (forget₂ (ModuleCat ℤ) AddCommGrpCat) ≪≫
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
      (((F.complex.linearYonedaObj ℤ G).homologyIsoSc' 0 1 2 (ComplexShape.prev_eq' _ rfl)
        (ComplexShape.next_eq' _ rfl)).symm ≪≫ (F.toProjectiveResolution.isoExt 1 G).symm)⟩

/-- `Ext(H, G) = H¹(F; G) ≅ Ext¹_ℤ(H, G)`: Hatcher's group is the abbreviation `intExt`, after
forgetting the `ℤ`-module structure. It fails for an `intExt` in degree `0` or `2`
(at `(ℤ/2, ℤ)`: `Ext⁰ = 0`, `Ext² = 0`, `H¹(F; ℤ) = ℤ/2`). -/
theorem ext_iso_intExt {H : ModuleCat.{0} ℤ} (F : ModuleCat.FreeResolution H)
    (G : ModuleCat.{0} ℤ) :
    Nonempty (F.extGroup G ≅ (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.intExt H G)) :=
  ext_iso_Ext F G

/-- Hatcher's `Ext(ℤ_n, G) ≅ G/nG`, computed on the resolution `0 → ℤ --×n--> ℤ → ℤ/n → 0`: the
dual complex at `F₁*` is `Hom(ℤ, G) --×n--> Hom(ℤ, G) → 0`. -/
theorem ext_zmodResolution (n : ℕ) [NeZero n] (G : ModuleCat.{0} ℤ) :
    Nonempty ((zmodResolution n).extGroup G ≅
      AddCommGrpCat.of (G ⧸ (nsmulAddMonoidHom n : G →+ G).range)) := by
  let S := ((zmodResolution n).dualComplex G).sc' 1 2 3
  have hz : IsZero ((zmodResolution n).complex.X 2) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton PUnit))
  have hs : Subsingleton ((zmodResolution n).complex.X 2 ⟶ G) := ⟨hz.eq_of_src⟩
  have hg : S.g = 0 := (@AddCommGrpCat.isZero_of_subsingleton S.X₃ hs).eq_of_tgt _ _
  let e : S.X₂ ≃+ G := evalOne G
  have hrange : AddSubgroup.map e.toAddMonoidHom S.f.hom.range =
      (nsmulAddMonoidHom n : G →+ G).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      let φ' : ModuleCat.of ℤ ℤ ⟶ G := φ
      refine ⟨φ'.hom 1, ?_⟩
      change n • φ'.hom 1 = φ'.hom ((n : ℤ) • LinearMap.id (1 : ℤ))
      rw [φ'.hom.map_smul, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    · rintro ⟨g, rfl⟩
      refine ⟨_, ⟨e.symm g, rfl⟩, ?_⟩
      change (LinearMap.toSpanSingleton ℤ G g) ((n : ℤ) • LinearMap.id (1 : ℤ)) = n • g
      rw [LinearMap.map_smul, LinearMap.id_apply, LinearMap.toSpanSingleton_apply_one,
        Nat.cast_smul_eq_nsmul]
  have : (S.f.hom.range).Normal := ⟨fun a ha b => by rwa [add_comm b a, add_neg_cancel_right]⟩
  exact ⟨((zmodResolution n).dualComplex G).homologyIsoSc' 1 2 3
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl) ≪≫
    (ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork S hg _
      (cokernelIsCokernel S.f)).homologyIso ≪≫ AddCommGrpCat.cokernelIsoQuotient S.f ≪≫
    (QuotientAddGroup.congr _ _ e hrange).toAddCommGrpIso⟩

/-- An instance of `ht-def-ext-group`: `Ext(ℤ_n, G) ≅ G/nG` for every free resolution `F` of `ℤ_n`
(`n ≠ 0`: `ZMod 0 = ℤ`, where `Ext(ℤ, G) = 0`). At `n = 2`, `G = ℤ` it is `Ext(ℤ/2, ℤ) ≅ ℤ/2`. -/
theorem ext_zmod (n : ℕ) [NeZero n] (F : ModuleCat.FreeResolution (ModuleCat.of ℤ (ZMod n)))
    (G : ModuleCat.{0} ℤ) :
    Nonempty (F.extGroup G ≅ AddCommGrpCat.of (G ⧸ (nsmulAddMonoidHom n : G →+ G).range)) := by
  obtain ⟨e₁⟩ := ext_iso_Ext F G
  obtain ⟨e₂⟩ := ext_iso_Ext (zmodResolution n) G
  obtain ⟨e₃⟩ := ext_zmodResolution n G
  exact ⟨e₁ ≪≫ e₂.symm ≪≫ e₃⟩

/-- `Ext(ℤ, G) = Ext¹_ℤ(ℤ, G) = 0`. It fails for `Ext⁰_ℤ(ℤ, G) = Hom(ℤ, G) = G`. -/
theorem intExt_int_isZero (G : ModuleCat.{0} ℤ) : IsZero (ModuleCat.intExt (ModuleCat.of ℤ ℤ) G) :=
  isZero_Ext_succ_of_projective (ModuleCat.of ℤ ℤ) G 0

/-- `Ext(ℤ_n, G) ≅ G/nG` on the abbreviation `intExt` (as abelian groups). -/
theorem intExt_zmod (n : ℕ) [NeZero n] (G : ModuleCat.{0} ℤ) :
    Nonempty ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj
        (ModuleCat.intExt (ModuleCat.of ℤ (ZMod n)) G) ≅
      AddCommGrpCat.of (G ⧸ (nsmulAddMonoidHom n : G →+ G).range)) := by
  obtain ⟨e₁⟩ := ext_iso_intExt (zmodResolution n) G
  obtain ⟨e₂⟩ := ext_zmodResolution n G
  exact ⟨e₁.symm ≪≫ e₂⟩

section DimensionShifting

variable {R : Type u} [Ring R]

/-- Agreement with Mathlib's `ShortComplex.ShortExact`: when the middle term is free, a free
presentation is exactly a short exact sequence. It fails for a definition asking only for
exactness at the middle term (`idZeroComplex` is exact there, with `g` not onto). -/
theorem isFreePresentation_iff_shortExact (S : ShortComplex (ModuleCat.{u} R))
    [Module.Free R S.X₂] : ModuleCat.IsFreePresentation S ↔ S.ShortExact :=
  ⟨And.left, fun h => ⟨h, inferInstance⟩⟩

/-- The source's presentation `0 → ℤ --×n--> ℤ → ℤ/n → 0` (`n ≠ 0`) is a free presentation. -/
theorem isFreePresentation_zmodPresentation (n : ℕ) [NeZero n] :
    ModuleCat.IsFreePresentation (zmodPresentation n) :=
  ⟨zmodPresentation_shortExact n, zmodResComplex_free n 0⟩

/-- Non-instance: `0 → ℤ --𝟙--> ℤ --0--> ℤ` is exact at the middle with free middle term, but it is
not a free presentation of `ℤ` (the map onto `ℤ` is zero). -/
theorem not_isFreePresentation_idZeroComplex :
    ¬ ModuleCat.IsFreePresentation idZeroComplex := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective _).1 h.1.epi_g
  obtain ⟨x, hx⟩ := hs (1 : ℤ)
  exact one_ne_zero (α := ℤ) hx.symm

/-- The surjection `R^(M) → M` sends the basis vector at `m` to `m`. -/
theorem dimensionShiftingSequence_g_single (M : ModuleCat.{u} R) (m : M) :
    M.dimensionShiftingSequence.g (Finsupp.single m 1) = m := by
  show Finsupp.linearCombination R (fun m : M => m) (Finsupp.single m 1) = m
  simp only [Finsupp.linearCombination_single, one_smul]

/-- The sequence `0 → K → R^(M) → M → 0` is short exact. -/
theorem dimensionShiftingSequence_shortExact (M : ModuleCat.{u} R) :
    M.dimensionShiftingSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact Submodule.range_subtype _
  · rw [ModuleCat.mono_iff_injective]
    exact Submodule.injective_subtype _
  · rw [ModuleCat.epi_iff_surjective]
    exact fun m => ⟨Finsupp.single m 1, dimensionShiftingSequence_g_single M m⟩

/-- The middle term `R^(M)` is a free `R`-module. -/
theorem dimensionShiftingSequence_free (M : ModuleCat.{u} R) :
    Module.Free R M.dimensionShiftingSequence.X₂ :=
  inferInstanceAs (Module.Free R (M →₀ R))

/-- The canonical sequence is a free presentation of `M`: `dimensionShiftingSequence` is an instance
of `IsFreePresentation`. -/
theorem dimensionShiftingSequence_isFreePresentation (M : ModuleCat.{u} R) :
    ModuleCat.IsFreePresentation M.dimensionShiftingSequence :=
  ⟨dimensionShiftingSequence_shortExact M, dimensionShiftingSequence_free M⟩

/-- The sequence is Mathlib's `ShortComplex.moduleCatMk` of the kernel inclusion and the
canonical surjection `Finsupp.linearCombination R id`. -/
theorem dimensionShiftingSequence_eq_moduleCatMk (M : ModuleCat.{u} R) :
    M.dimensionShiftingSequence =
      ShortComplex.moduleCatMk (X₁ := LinearMap.ker (Finsupp.linearCombination R (fun m : M => m)))
        (X₂ := M →₀ R) (X₃ := M)
        (LinearMap.ker (Finsupp.linearCombination R (fun m : M => m))).subtype
        (Finsupp.linearCombination R (fun m : M => m))
        (LinearMap.comp_ker_subtype (Finsupp.linearCombination R (fun m : M => m))) :=
  rfl

end DimensionShifting

end TorExtSanity

namespace AliasAgreement.CategoryG
universe w v
open CategoryTheory Limits MonoidalCategory Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-ext-functor. -/
theorem ext_agreement {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (P : ProjectiveResolution M) (n : ℕ) :
    Nonempty (((Ext R (ModuleCat.{u} R) n).obj (Opposite.op M)).obj N ≅
      (P.complex.linearYonedaObj R N).homology n) := by
  first
  | exact Aliases.CategoryG.ext_agreement
      (M := M)
      (N := N)
      (P := P)
      (n := n)
  | exact Aliases.CategoryG.ext_agreement
      (M := M)
      (N := N)
      (P := P)
      (n := n) ..
  | (apply Aliases.CategoryG.ext_agreement <;> assumption)

end AliasAgreement.CategoryG
