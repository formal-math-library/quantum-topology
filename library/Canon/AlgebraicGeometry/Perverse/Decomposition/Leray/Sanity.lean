import Canon.AlgebraicGeometry.Perverse.Decomposition.Leray
import Canon.RepresentationTheory.Soergel.HodgeTheory.LinearAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

section

universe w u

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated

section Helpers

variable {A : Type*} [Category* A] [Abelian A] {X : A}

/-- `Q / P` vanishes when `P = Q = ⊤`.
Catalogue: rt-def-perverse-cohomology-groups. -/
private lemma isZero_cokernel_ofLE_of_eq_top (P Q : Subobject X) (h : P ≤ Q) (hP : P = ⊤)
    (hQ : Q = ⊤) : IsZero (cokernel (Subobject.ofLE P Q h)) := by
  have : IsIso P.arrow := (Subobject.isIso_arrow_iff_eq_top P).2 hP
  have : IsIso Q.arrow := (Subobject.isIso_arrow_iff_eq_top Q).2 hQ
  have : IsIso (Subobject.ofLE P Q h ≫ Q.arrow) := by rw [Subobject.ofLE_arrow]; infer_instance
  have := IsIso.of_isIso_comp_right (Subobject.ofLE P Q h) Q.arrow
  exact isZero_cokernel_of_epi _

/-- `Q / P` vanishes when `Q = ⊥`.
Catalogue: rt-def-perverse-cohomology-groups. -/
private lemma isZero_cokernel_ofLE_of_eq_bot (P Q : Subobject X) (h : P ≤ Q) (hQ : Q = ⊥) :
    IsZero (cokernel (Subobject.ofLE P Q h)) := by
  subst hQ
  exact IsZero.of_epi (cokernel.π _) (IsZero.of_iso (isZero_zero A) Subobject.botCoeIsoZero)

/-- `Q / P ≅ X` when `P = ⊥` and `Q = ⊤`.
Catalogue: rt-def-perverse-cohomology-groups. -/
private lemma nonempty_cokernel_ofLE_iso (P Q : Subobject X) (h : P ≤ Q) (hP : P = ⊥)
    (hQ : Q = ⊤) : Nonempty (cokernel (Subobject.ofLE P Q h) ≅ X) := by
  subst hP
  have : IsIso Q.arrow := (Subobject.isIso_arrow_iff_eq_top Q).2 hQ
  have hz := IsZero.of_iso (isZero_zero A) (Subobject.botCoeIsoZero (B := X))
  exact ⟨cokernelIsoOfEq (hz.eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget ≪≫ asIso Q.arrow⟩

end Helpers

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.ShiftSequence ℤ]
  {DX : Type*} [Category* DX] (fStar : DX ⥤ C) (ICX : DX)

/-- If `f_*IC_X ∈ pD^{≤p}` (no summands `pH^{i'}`, `i' > p`), then `P_p IH(X)` is everything.
Catalogue: rt-con-perverse-leray-filtration-2. -/
theorem perverseLerayFiltrationIH_eq_top_of_isLE (p j : ℤ) [t.IsLE (fStar.obj ICX) p] :
    t.perverseLerayFiltrationIH H fStar ICX p j = ⊤ := by
  have : t.IsLE (fStar.obj ICX) (-(-p)) := by rw [neg_neg]; infer_instance
  rw [perverseLerayFiltrationIH, perverseFiltration, imageSubobject_mono]
  exact Subobject.mk_eq_top_of_isIso _

/-- If `f_*IC_X ∈ pD^{≥p+1}` (no summands `pH^{i'}`, `i' ≤ p`), then `P_p IH(X) = 0`.
Catalogue: rt-con-perverse-leray-filtration-2. -/
theorem perverseLerayFiltrationIH_eq_bot_of_isGE [H.PreservesZeroMorphisms] (p j : ℤ)
    [t.IsGE (fStar.obj ICX) (p + 1)] : t.perverseLerayFiltrationIH H fStar ICX p j = ⊥ := by
  have hz := t.isZero_truncLE_obj_of_isGE (-(-p)) (p + 1) (by omega) (fStar.obj ICX)
  have h0 : (H.shift j).map ((t.truncLEι (-(-p))).app (fStar.obj ICX)) = 0 := by
    rw [hz.eq_of_src ((t.truncLEι (-(-p))).app _) 0, Functor.map_zero]
  simp only [perverseLerayFiltrationIH, perverseFiltration, h0, imageSubobject_zero]

/-- Semismall case: for perverse `f_*IC_X` the filtration jumps exactly at `p = 0`:
`P_{-1} IH(X) = 0` and `P_0 IH(X) = IH(X)`.
Catalogue: rt-con-perverse-leray-filtration-2. -/
theorem perverseLerayFiltrationIH_of_heart [H.PreservesZeroMorphisms] [t.IsLE (fStar.obj ICX) 0]
    [t.IsGE (fStar.obj ICX) 0] (j : ℤ) :
    t.perverseLerayFiltrationIH H fStar ICX (-1) j = ⊥ ∧
      t.perverseLerayFiltrationIH H fStar ICX 0 j = ⊤ := by
  have := t.isGE_of_ge (fStar.obj ICX) (-1 + 1) 0 (by omega)
  exact ⟨t.perverseLerayFiltrationIH_eq_bot_of_isGE H fStar ICX (-1) j,
    t.perverseLerayFiltrationIH_eq_top_of_isLE H fStar ICX 0 j⟩

/-- Semismall case: for perverse `f_*IC_X`, the perverse cohomology groups vanish for `p ≠ 0`.
Catalogue: rt-def-perverse-cohomology-groups. -/
theorem isZero_perverseCohomologyGroup_of_heart [H.PreservesZeroMorphisms]
    [t.IsLE (fStar.obj ICX) 0] [t.IsGE (fStar.obj ICX) 0] (p j : ℤ) (hp : p ≠ 0) :
    IsZero (t.perverseCohomologyGroup H fStar ICX p j) := by
  rcases lt_or_gt_of_ne hp with hp | hp
  · have := t.isGE_of_ge (fStar.obj ICX) (p + 1) 0 (by omega)
    exact isZero_cokernel_ofLE_of_eq_bot _ _ _
      (t.perverseLerayFiltrationIH_eq_bot_of_isGE H fStar ICX p j)
  · have := t.isLE_of_le (fStar.obj ICX) 0 p (by omega)
    have := t.isLE_of_le (fStar.obj ICX) 0 (p - 1) (by omega)
    exact isZero_cokernel_ofLE_of_eq_top _ _ _
      (t.perverseLerayFiltrationIH_eq_top_of_isLE H fStar ICX (p - 1) j)
      (t.perverseLerayFiltrationIH_eq_top_of_isLE H fStar ICX p j)

/-- Semismall case: for perverse `f_*IC_X`, the perverse cohomology group in degree `0` is all
of `H^j(Y, f_*IC_X)`.
Catalogue: rt-def-perverse-cohomology-groups. -/
theorem nonempty_perverseCohomologyGroup_zero_iso_of_heart [H.PreservesZeroMorphisms]
    [t.IsLE (fStar.obj ICX) 0] [t.IsGE (fStar.obj ICX) 0] (j : ℤ) :
    Nonempty (t.perverseCohomologyGroup H fStar ICX 0 j ≅ (H.shift j).obj (fStar.obj ICX)) := by
  have := t.isGE_of_ge (fStar.obj ICX) (0 - 1 + 1) 0 (by omega)
  exact nonempty_cokernel_ofLE_iso _ _ _
    (t.perverseLerayFiltrationIH_eq_bot_of_isGE H fStar ICX (0 - 1) j)
    (t.perverseLerayFiltrationIH_eq_top_of_isLE H fStar ICX 0 j)

variable [IsTriangulated C] [H.IsHomological]

/-- The `E₂` term of the spectral sequence of `t` and `H` is `H^{p+q}(pτ≥q pτ<q+1 K)`.
Catalogue: rt-con-leray-spectral-sequence. -/
private lemma nonempty_E₂_iso (K : C) (p q : ℤ) :
    Nonempty (((t.perverseSpectralSequence H K).page 2).X (p, q) ≅
      (H.shift (p + q)).obj ((t.truncGE q).obj ((t.truncLT (q + 1)).obj K))) := by
  let X := t.perverseSpectralObject H K
  have h₀ : ((q : ℤ) : EInt) = Abelian.SpectralObject.coreE₂Cohomological.i₀ 2 (p, q) le_rfl := by
    dsimp [Abelian.SpectralObject.coreE₂Cohomological]; congr 1; omega
  have h₃ : (((q + 1 : ℤ)) : EInt) =
      Abelian.SpectralObject.coreE₂Cohomological.i₃ 2 (p, q) le_rfl := by
    dsimp [Abelian.SpectralObject.coreE₂Cohomological]; congr 1; omega
  let e₁ := X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological 2 le_rfl (p, q)
    (q : EInt) (q : EInt) ((q + 1 : ℤ) : EInt) ((q + 1 : ℤ) : EInt) h₀ rfl rfl h₃
    (p + q - 1) (p + q) (p + q + 1) rfl
  let f : (q : EInt) ⟶ ((q + 1 : ℤ) : EInt) := homOfLE (by simp)
  have e : X.E (homOfLE (le_refl (q : EInt))) f (homOfLE (le_refl ((q + 1 : ℤ) : EInt)))
      (p + q - 1) (p + q) (p + q + 1) = X.E (𝟙 _) f (𝟙 _) (p + q - 1) (p + q) (p + q + 1) := by
    rw [Subsingleton.elim (homOfLE (le_refl (q : EInt))) (𝟙 _),
      Subsingleton.elim (homOfLE (le_refl ((q + 1 : ℤ) : EInt))) (𝟙 _)]
  exact ⟨e₁ ≪≫ eqToIso e ≪≫ X.EIsoH f (p + q - 1) (p + q) (p + q + 1)⟩

/-- For `K` in the heart of `t`, `E_2^{p,q} = 0` unless `q = 0`.
Catalogue: rt-con-leray-spectral-sequence. -/
private lemma isZero_E₂_of_heart (K : C) [t.IsLE K 0] [t.IsGE K 0] (p q : ℤ) (hq : q ≠ 0) :
    IsZero (((t.perverseSpectralSequence H K).page 2).X (p, q)) := by
  obtain ⟨e⟩ := t.nonempty_E₂_iso H K p q
  refine IsZero.of_iso ((H.shift (p + q)).map_isZero ?_) e
  rcases lt_or_gt_of_ne hq with hq | hq
  · have hz := t.isZero_eTruncLT_obj_obj K 0 ((q + 1 : ℤ) : EInt) (by simp; omega)
    exact (t.truncGE q).map_isZero hz
  · exact t.isZero_eTruncGE_obj_obj ((t.eTruncLT.obj ((q + 1 : ℤ) : EInt)).obj K) 0 (q : EInt)
      (by simpa using hq)

end CategoryTheory.Triangulated.TStructure

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}} (R : Type u) [Ring R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- The `E₂` term of the Leray spectral sequence is
`Hom(R_Y, (τ≥q τ<q+1 Rf_*F)[p+q]) = H^p(Y, R^q f_* F)`.
Catalogue: rt-con-leray-spectral-sequence. -/
theorem nonempty_leraySpectralSequence_E₂_iso (f : X ⟶ Y)
    (F : DerivedCategory.Plus (X.Sheaf (ModuleCat.{u} R))) (p q : ℤ) :
    Nonempty (((leraySpectralSequence R f F).page 2).X (p, q) ≅
      ((preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor (Y.Sheaf (ModuleCat.{u} R))
        0).obj ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).obj
          (ModuleCat.of R R))))).shift (p + q)).obj
        (((DerivedCategory.TStructure.t (C := Y.Sheaf (ModuleCat.{u} R))).truncGE q).obj
          (((DerivedCategory.TStructure.t (C := Y.Sheaf (ModuleCat.{u} R))).truncLT (q + 1)).obj
            (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj F))))) :=
  Triangulated.TStructure.nonempty_E₂_iso _ _ _ p q

/-- If `Rf_*F` is a sheaf (in degree `0`, e.g. `f` finite), the Leray spectral sequence is
concentrated on the row `q = 0`.
Catalogue: rt-con-leray-spectral-sequence. -/
theorem isZero_leraySpectralSequence_E₂_of_sheaf (f : X ⟶ Y)
    (F : DerivedCategory.Plus (X.Sheaf (ModuleCat.{u} R)))
    [(DerivedCategory.TStructure.t (C := Y.Sheaf (ModuleCat.{u} R))).IsLE
      (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj F)) 0]
    [(DerivedCategory.TStructure.t (C := Y.Sheaf (ModuleCat.{u} R))).IsGE
      (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj F)) 0]
    (p q : ℤ) (hq : q ≠ 0) : IsZero (((leraySpectralSequence R f F).page 2).X (p, q)) :=
  Triangulated.TStructure.isZero_E₂_of_heart _ _ _ p q hq

end TopCat.Sheaf

namespace TopologicalSpace.ClosedFlag

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {A : Type*} [Category* A] [Abelian A]
  (F : ClosedFlag Y n) (R : (Closeds Y)ᵒᵖ ⥤ A)

/-- `F^p = 0` for `p ≥ 1` (there `Y_{p-1} = Y`).
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
theorem filtration_eq_bot_of_pos (p : ℤ) (hp : 1 ≤ p) : F.filtration R p = ⊥ := by
  have : IsIso (homOfLE (le_top : F.toFun (p - 1) ≤ ⊤)) :=
    isIso_homOfLE (F.eq_top_of_nonneg (p - 1) (by omega))
  rw [filtration, kernelSubobject, Subobject.mk_eq_bot_iff_zero]
  exact (cancel_mono (R.map (homOfLE (le_top : F.toFun (p - 1) ≤ ⊤)).op)).1 (by simp)

/-- `F^p` is everything for `p ≤ -n` (there `Y_{p-1} = ∅`), when `H(∅) = 0`.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
theorem filtration_eq_top_of_le (hR : IsZero (R.obj (op ⊥))) (p : ℤ) (hp : p ≤ -(n : ℤ)) :
    F.filtration R p = ⊤ := by
  have hz : IsZero (R.obj (op (F.toFun (p - 1)))) := by
    rw [F.eq_bot_of_lt (p - 1) (by omega)]; exact hR
  have h0 : R.map (homOfLE (le_top : F.toFun (p - 1) ≤ ⊤)).op = 0 := hz.eq_of_tgt _ _
  simp only [filtration, h0, kernelSubobject_zero]

/-- The flag filtration is decreasing: `F^{p+1} ⊆ F^p`.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
theorem filtration_succ_le (p : ℤ) : F.filtration R (p + 1) ≤ F.filtration R p := by
  have hle : F.toFun (p - 1) ≤ F.toFun (p + 1 - 1) := F.monotone' (by omega)
  have e : R.map (homOfLE (le_top : F.toFun (p - 1) ≤ ⊤)).op =
      R.map (homOfLE (le_top : F.toFun (p + 1 - 1) ≤ ⊤)).op ≫ R.map (homOfLE hle).op := by
    rw [← R.map_comp]; exact congrArg R.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have h := kernelSubobject_comp_le (R.map (homOfLE (le_top : F.toFun (p + 1 - 1) ≤ ⊤)).op)
    (R.map (homOfLE hle).op)
  rw [← e] at h
  exact h

end TopologicalSpace.ClosedFlag

/-- The closed subset `{0}` of `ℂ`.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
def originCloseds : Closeds ℂ := ⟨{0}, isClosed_singleton⟩

/-- The `1`-flag `ℂ ⊇ {0}` of the affine line `𝔸¹_ℂ`: `Y_p = ℂ` for `p ≥ 0`, `Y_{-1} = {0}` and
`Y_p = ∅` for `p < -1`.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
noncomputable def affineLineFlag : ClosedFlag ℂ 1 where
  toFun p := if 0 ≤ p then ⊤ else if p = -1 then originCloseds else ⊥
  monotone' p q hpq := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  eq_top_of_nonneg p hp := if_pos hp
  eq_bot_of_lt p hp := by
    rw [if_neg (by omega), if_neg (by omega)]

/-- `Y_{-1} = {0}` is a proper, nonempty member of the flag `ℂ ⊇ {0}`.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
theorem affineLineFlag_neg_one : (affineLineFlag.toFun (-1) : Set ℂ) = {0} := rfl

namespace BigradedLefschetzModule

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  {D : BigradedLefschetzModule k M} {n : ℕ} (h : D.HardLefschetz n)

/-- `P^{-j}_{-i} = 0` for `i < 0`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem generalizedPrimitive_of_neg (i j : ℤ) (hi : i < 0) : generalizedPrimitive h i j = ⊥ := by
  rw [generalizedPrimitive, if_neg (by omega)]

/-- For `η = L = 0` every class of `H^{n-i-j}_{-i}` is primitive (`i, j ≥ 0`).
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem generalizedPrimitive_eq_piece_of_zero (hη : D.eta = 0) (hL : D.lef = 0) (i j : ℤ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) : generalizedPrimitive h i j = D.piece (n - i - j) (-i) := by
  rw [generalizedPrimitive, if_pos ⟨hi, hj⟩, hη, hL]
  simp only [pow_succ, mul_zero, LinearMap.ker_zero, inf_top_eq]

/-- `η` maps `P^{-j}_{-i}` into `H^{n-i-j+2}_{-i+2}`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem map_eta_generalizedPrimitive_le (i j : ℤ) :
    (generalizedPrimitive h i j).map D.eta ≤ D.piece (n - i - j + 2) (-i + 2) := by
  rw [generalizedPrimitive]
  split_ifs
  · exact (Submodule.map_mono (inf_le_left.trans inf_le_left)).trans (D.map_eta_le _ _)
  · rw [Submodule.map_bot]; exact bot_le

/-- `P^{-j}_{-i}` for `i, j ≥ 0`, with its three conditions.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem mem_generalizedPrimitive (i j : ℕ) (x : M) : x ∈ generalizedPrimitive h i j ↔
    x ∈ D.piece (n - i - j) (-i) ∧ (D.eta ^ (i + 1)) x = 0 ∧ (D.lef ^ (j + 1)) x = 0 := by
  rw [generalizedPrimitive, if_pos ⟨i.cast_nonneg, j.cast_nonneg⟩]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Int.toNat_natCast, and_assoc]

/-- A class of bidegree `(a, b)` has that bidegree, however it is written. -/
theorem mem_piece_of_eq {a b a' b' : ℤ} {x : M} (hx : x ∈ D.piece a b) (ha : a = a') (hb : b = b') :
    x ∈ D.piece a' b' := by
  subst ha hb
  exact hx

/-- `η` has bidegree `(2, 2)`. -/
theorem eta_mem {a b : ℤ} {x : M} (hx : x ∈ D.piece a b) : D.eta x ∈ D.piece (a + 2) (b + 2) :=
  D.map_eta_le a b ⟨x, hx, rfl⟩

/-- `L` has bidegree `(2, 0)`. -/
theorem lef_mem {a b : ℤ} {x : M} (hx : x ∈ D.piece a b) : D.lef x ∈ D.piece (a + 2) b :=
  D.map_lef_le a b ⟨x, hx, rfl⟩

/-- `η^s` has bidegree `(2s, 2s)`. -/
theorem eta_pow_mem {a b : ℤ} {x : M} (hx : x ∈ D.piece a b) (s : ℕ) :
    (D.eta ^ s) x ∈ D.piece (a + 2 * s) (b + 2 * s) := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact mem_piece_of_eq (eta_mem ih) (by push_cast; ring) (by push_cast; ring)

/-- `L^s` has bidegree `(2s, 0)`. -/
theorem lef_pow_mem {a b : ℤ} {x : M} (hx : x ∈ D.piece a b) (s : ℕ) :
    (D.lef ^ s) x ∈ D.piece (a + 2 * s) b := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact mem_piece_of_eq (lef_mem ih) (by push_cast; ring) rfl

include h in
/-- `η^{i+2}` is injective on `H^a_{-i-2}`. -/
theorem eq_zero_of_eta_pow {i : ℕ} {a b : ℤ} (hb : b = -i - 2) {y : M} (hy : y ∈ D.piece a b)
    (h0 : (D.eta ^ (i + 2)) y = 0) : y = 0 :=
  (h.bijOn_eta (i + 2) a).injOn (mem_piece_of_eq hy rfl (by rw [hb]; push_cast; ring))
    (Submodule.zero_mem _) (h0.trans (map_zero _).symm)

include h in
/-- `L^{j+2}` is injective on `H^{n+b-j-2}_b`. -/
theorem eq_zero_of_lef_pow {j : ℕ} {a b : ℤ} (ha : a = n + b - j - 2) {z : M}
    (hz : z ∈ D.piece a b) (h0 : (D.lef ^ (j + 2)) z = 0) : z = 0 :=
  (h.bijOn_lef (j + 2) b).injOn (mem_piece_of_eq hz (by rw [ha]; push_cast; ring) rfl)
    (Submodule.zero_mem _) (h0.trans (map_zero _).symm)

include h in
/-- A class of `H^a_{-i}` is killed by `η^{i+1}` up to a multiple of `η`. -/
theorem exists_sub_eta {i : ℕ} {a b : ℤ} (hb : b = -i) {x : M} (hx : x ∈ D.piece a b) :
    ∃ y ∈ D.piece (a - 2) (b - 2), (D.eta ^ (i + 1)) (x - D.eta y) = 0 := by
  obtain ⟨y, hy, hxy⟩ := (h.bijOn_eta (i + 2) (a - 2)).surjOn
    (mem_piece_of_eq (eta_pow_mem hx (i + 1)) (by push_cast; ring) (by rw [hb]; push_cast; ring))
  refine ⟨y, mem_piece_of_eq hy rfl (by rw [hb]; push_cast; ring), ?_⟩
  rw [map_sub, ← Module.End.mul_apply, ← pow_succ, sub_eq_zero]
  exact hxy.symm

include h in
/-- A class of `H^{n+b-j}_b` is killed by `L^{j+1}` up to a multiple of `L`. -/
theorem exists_sub_lef {j : ℕ} {a b : ℤ} (ha : a = n + b - j) {x : M} (hx : x ∈ D.piece a b) :
    ∃ z ∈ D.piece (a - 2) b, (D.lef ^ (j + 1)) (x - D.lef z) = 0 := by
  obtain ⟨z, hz, hxz⟩ := (h.bijOn_lef (j + 2) b).surjOn
    (mem_piece_of_eq (lef_pow_mem hx (j + 1)) (by rw [ha]; push_cast; ring) rfl)
  refine ⟨z, mem_piece_of_eq hz (by rw [ha]; push_cast; ring) rfl, ?_⟩
  rw [map_sub, ← Module.End.mul_apply, ← pow_succ, sub_eq_zero]
  exact hxz.symm

/-- The first step of the `(η, L)`-decomposition: a class of `H^{n-i-j}_{-i}` is the sum of a
primitive one and of multiples of `η` and `L`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem exists_primitive_add (i j : ℕ) {x : M} (hx : x ∈ D.piece (n - i - j) (-i)) :
    ∃ p ∈ generalizedPrimitive h i j, ∃ y ∈ D.piece (n - i - j - 2) (-i - 2),
      ∃ z ∈ D.piece (n - i - j - 2) (-i), x = p + (D.eta y + D.lef z) := by
  obtain ⟨y, hy, hxy⟩ := exists_sub_eta h rfl hx
  have hx' : x - D.eta y ∈ D.piece (n - i - j) (-i) :=
    sub_mem hx (mem_piece_of_eq (eta_mem hy) (by ring) (by ring))
  obtain ⟨z, hz, hxz⟩ := exists_sub_lef h (j := j) (by ring) hx'
  refine ⟨x - D.eta y - D.lef z, (mem_generalizedPrimitive h i j _).2
    ⟨sub_mem hx' (mem_piece_of_eq (lef_mem hz) (by ring) rfl), ?_, hxz⟩, y, hy, z, hz, by abel⟩
  have hc : Commute (D.eta ^ (i + 1)) (D.lef ^ (j + 2)) := h.commute.pow_pow _ _
  have hz0 : (D.eta ^ (i + 1)) z = 0 := by
    refine eq_zero_of_lef_pow h (j := j) ?_ (eta_pow_mem hz (i + 1)) ?_
    · push_cast; ring
    · rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, pow_succ D.lef (j + 1),
        Module.End.mul_apply]
      rw [map_sub, sub_eq_zero] at hxz
      rw [← hxz, ← Module.End.mul_apply, (h.commute.pow_pow (i + 1) (j + 1)).eq,
        Module.End.mul_apply, hxy, map_zero]
  rw [map_sub, hxy, zero_sub, neg_eq_zero, ← Module.End.mul_apply,
    (h.commute.pow_left (i + 1)).eq, Module.End.mul_apply, hz0, map_zero]

/-- The sum in `exists_primitive_add` is direct: a primitive class that is a sum of multiples of `η`
and `L` is zero.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem eq_zero_of_primitive (i j : ℕ) {y z : M} (hy : y ∈ D.piece (n - i - j - 2) (-i - 2))
    (hz : z ∈ D.piece (n - i - j - 2) (-i))
    (hp : D.eta y + D.lef z ∈ generalizedPrimitive h i j) : D.eta y + D.lef z = 0 := by
  obtain ⟨-, hη, hL⟩ := (mem_generalizedPrimitive h i j _).1 hp
  obtain ⟨w, hw, hzw⟩ := exists_sub_eta h rfl hz
  have e : D.eta y + D.lef z = D.eta (y + D.lef w) + D.lef (z - D.eta w) := by
    have hc : D.eta (D.lef w) = D.lef (D.eta w) := LinearMap.congr_fun h.commute.eq w
    rw [map_add, map_sub, hc]
    abel
  rw [e] at hη hL ⊢
  have hy0 : y + D.lef w = 0 := by
    refine eq_zero_of_eta_pow h rfl
      (add_mem hy (mem_piece_of_eq (lef_mem hw) (by ring) rfl)) ?_
    rw [map_add, ← Module.End.mul_apply (D.eta ^ (i + 1)) D.lef, (h.commute.pow_left (i + 1)).eq,
      Module.End.mul_apply, hzw, map_zero, add_zero] at hη
    rw [pow_succ, Module.End.mul_apply]
    exact hη
  rw [hy0, map_zero, zero_add] at hL ⊢
  have hz0 : z - D.eta w = 0 := by
    refine eq_zero_of_lef_pow h (j := j) (a := n - i - j - 2) (b := -i) (by ring)
      (sub_mem hz (mem_piece_of_eq (eta_mem hw) (by ring) (by ring))) ?_
    rw [pow_succ, Module.End.mul_apply]
    exact hL
  rw [hz0, map_zero]

/-- The `(η, L)`-decomposition: if the pieces vanish in low degrees, the generalized primitive
subspaces generate everything under `η` and `L`. So they do not all vanish, unless `M = 0`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem iSup_map_generalizedPrimitive (a₀ : ℤ) (h₀ : ∀ a < a₀, ∀ b, D.piece a b = ⊥) :
    ⨆ (i : ℕ) (j : ℕ) (s : ℕ) (t : ℕ),
      (generalizedPrimitive h i j).map (D.eta ^ s * D.lef ^ t) = ⊤ := by
  set N : Submodule k M := ⨆ (i : ℕ) (j : ℕ) (s : ℕ) (t : ℕ),
    (generalizedPrimitive h i j).map (D.eta ^ s * D.lef ^ t) with hN
  have hle (i j s t : ℕ) : (generalizedPrimitive h i j).map (D.eta ^ s * D.lef ^ t) ≤ N :=
    le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le s (le_iSup_of_le t le_rfl)))
  have hmem {i j : ℕ} {p : M} (hp : p ∈ generalizedPrimitive h i j) : p ∈ N :=
    hle i j 0 0 ⟨p, hp, by simp⟩
  have hη : N ≤ N.comap D.eta := by
    rw [hN]
    refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun s ↦ iSup_le fun t ↦ ?_
    rintro _ ⟨p, hp, rfl⟩
    refine hle i j (s + 1) t ⟨p, hp, ?_⟩
    rw [pow_succ', mul_assoc, Module.End.mul_apply]
  have hL : N ≤ N.comap D.lef := by
    rw [hN]
    refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun s ↦ iSup_le fun t ↦ ?_
    rintro _ ⟨p, hp, rfl⟩
    refine hle i j s (t + 1) ⟨p, hp, ?_⟩
    rw [pow_succ', ← mul_assoc, (h.commute.pow_left s).eq, mul_assoc, Module.End.mul_apply]
  have hηs (s : ℕ) {x : M} (hx : x ∈ N) : (D.eta ^ s) x ∈ N := by
    induction s with
    | zero => simpa using hx
    | succ s ih => rw [pow_succ', Module.End.mul_apply]; exact hη ih
  have hLs (s : ℕ) {x : M} (hx : x ∈ N) : (D.lef ^ s) x ∈ N := by
    induction s with
    | zero => simpa using hx
    | succ s ih => rw [pow_succ', Module.End.mul_apply]; exact hL ih
  have low (m : ℕ) : ∀ i j : ℕ, n - i - j < a₀ + m → D.piece (n - i - j) (-i) ≤ N := by
    induction m with
    | zero => exact fun i j hij ↦ by rw [h₀ _ (by simpa using hij)]; exact bot_le
    | succ m ih =>
      intro i j hij x hx
      obtain ⟨p, hp, y, hy, z, hz, rfl⟩ := exists_primitive_add h i j hx
      push_cast at hij
      refine add_mem (hmem hp) (add_mem (hη ?_) (hL ?_))
      · exact ih (i + 2) j (by push_cast; omega)
          (mem_piece_of_eq hy (by push_cast; ring) (by push_cast; ring))
      · exact ih i (j + 2) (by push_cast; omega) (mem_piece_of_eq hz (by push_cast; ring) rfl)
  have low' (i j : ℕ) : D.piece (n - i - j) (-i) ≤ N :=
    low (n - i - j - a₀ + 1).toNat i j (by omega)
  have mid (i : ℕ) (a : ℤ) : D.piece a (-i) ≤ N := by
    intro x hx
    rcases le_total a (n - i) with ha | ha
    · exact low' i (n - i - a).toNat (mem_piece_of_eq hx (by omega) rfl)
    · obtain ⟨y, hy, rfl⟩ := (h.bijOn_lef (a - (n - i)).toNat (-i)).surjOn
        (mem_piece_of_eq hx (by omega) rfl)
      exact hLs _ (low' i (a - (n - i)).toNat (mem_piece_of_eq hy (by ring) rfl))
  rw [eq_top_iff, ← D.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun ⟨a, b⟩ x hx ↦ ?_
  rcases le_total b 0 with hb | hb
  · exact mid (-b).toNat a (mem_piece_of_eq hx rfl (by simp; omega))
  · obtain ⟨y, hy, rfl⟩ := (h.bijOn_eta b.toNat (a - 2 * b)).surjOn
      (mem_piece_of_eq hx (by simp; omega) (by simp; omega))
    exact hηs _ (mid _ _ hy)

/-- Non-instance: where `η = 0` and a piece `H^a_b` with `b ≠ 0` is not zero, the hard Lefschetz
theorems fail.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem not_hardLefschetz_of_eta_eq_zero (hη : D.eta = 0) {a b : ℤ} (hb : b ≠ 0)
    (hD : D.piece a b ≠ ⊥) : ¬ D.HardLefschetz n := by
  intro h
  refine hD ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_)
  rcases lt_or_gt_of_ne hb with hb | hb
  · refine (h.bijOn_eta b.natAbs a).injOn (mem_piece_of_eq hx rfl (by omega)) (zero_mem _) ?_
    rw [hη, zero_pow (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
  · obtain ⟨y, hy, rfl⟩ := (h.bijOn_eta b.natAbs (a - 2 * b)).surjOn
      (mem_piece_of_eq hx (by omega) (by omega))
    rw [hη, zero_pow (by omega), LinearMap.zero_apply]

end BigradedLefschetzModule

/-- The bigrading of `H^*(ℙ¹; ℚ) = ℚ[ε]/(ε²)` for `ℙ¹ → pt`: `H^0 = ℚ·1` in bidegree
`(0, -1)`, `H^2 = ℚ·ε` in bidegree `(2, 1)` (perverse degree `b = a - dim ℙ¹`), `0` elsewhere.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
noncomputable def projectiveLinePiece (a b : ℤ) : Submodule ℚ (DualNumber ℚ) :=
  if (a, b) = (0, -1) then LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ)
  else if (a, b) = (2, 1) then LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  else ⊥

/-- Off bidegree `(0, -1)` the pieces lie in `ℚ·ε`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
private lemma projectiveLinePiece_le (a b : ℤ) (h : (a, b) ≠ (0, -1)) :
    projectiveLinePiece a b ≤ LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap := by
  unfold projectiveLinePiece
  rw [if_neg h]
  split_ifs <;> first | exact le_rfl | exact bot_le

/-- Off bidegree `(2, 1)` the pieces lie in `ℚ·1`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
private lemma projectiveLinePiece_le' (a b : ℤ) (h : (a, b) ≠ (2, 1)) :
    projectiveLinePiece a b ≤ LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ) := by
  unfold projectiveLinePiece
  split_ifs <;> first | exact le_rfl | exact bot_le

/-- `ℚ·ε ∩ ℚ·1 = 0` in `ℚ[ε]/(ε²)`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
private lemma disjoint_ker_fst_ker_snd :
    Disjoint (LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap)
      (LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ)) := by
  rw [Submodule.disjoint_def]
  intro x h₁ h₂
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply,
    TrivSqZeroExt.sndHom_apply] at h₁ h₂
  exact TrivSqZeroExt.ext h₁ h₂

/-- `H^*(ℙ¹; ℚ) = H^0_{-1} ⊕ H^2_1`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
private lemma projectiveLinePiece_isInternal :
    DirectSum.IsInternal fun ab : ℤ × ℤ => projectiveLinePiece ab.1 ab.2 := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h₀ : (i.1, i.2) = (0, -1)
    · have hle : (⨆ (j : ℤ × ℤ) (_ : j ≠ i), projectiveLinePiece j.1 j.2) ≤
          LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap :=
        iSup₂_le fun j hj => projectiveLinePiece_le _ _ fun e => hj (e.trans h₀.symm)
      refine Disjoint.mono_right hle (Disjoint.symm ?_)
      refine disjoint_ker_fst_ker_snd.mono_right ?_
      exact projectiveLinePiece_le' _ _ (by rw [h₀]; decide)
    · by_cases h₂ : (i.1, i.2) = (2, 1)
      · refine Disjoint.mono_left (projectiveLinePiece_le _ _ h₀) ?_
        refine disjoint_ker_fst_ker_snd.mono_right (iSup₂_le fun j hj => ?_)
        exact projectiveLinePiece_le' _ _ fun e => hj (e.trans h₂.symm)
      · have : projectiveLinePiece i.1 i.2 = ⊥ := by
          unfold projectiveLinePiece; rw [if_neg h₀, if_neg h₂]
        rw [this]
        exact disjoint_bot_left
  · refine eq_top_iff.2 fun x _ => ?_
    have h₁ : TrivSqZeroExt.inl x.fst ∈ projectiveLinePiece 0 (-1) := by
      simp [projectiveLinePiece]
    have h₂ : TrivSqZeroExt.inr x.snd ∈ projectiveLinePiece 2 1 := by
      simp [projectiveLinePiece]
    have e : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd :=
      (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
    rw [e]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem ((0, -1) : ℤ × ℤ) h₁)
      (Submodule.mem_iSup_of_mem ((2, 1) : ℤ × ℤ) h₂)

/-- `H^*(ℙ¹; ℚ) = ℚ[ε]/(ε²)` for `f : ℙ¹ → pt` as a bigraded Lefschetz module: pieces
`H^0_{-1} = ℚ·1`, `H^2_1 = ℚ·ε`, `η = c₁(O(1)) = ε·` of bidegree `(2, 2)` (nonzero:
`η(1) = ε`), and `L = 0` (pulled back from the point).
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
noncomputable def projectiveLineLefschetz : BigradedLefschetzModule ℚ (DualNumber ℚ) where
  piece := projectiveLinePiece
  isInternal := projectiveLinePiece_isInternal
  eta := LinearMap.mulLeft ℚ DualNumber.eps
  lef := 0
  map_eta_le a b := by
    rintro _ ⟨x, hx, rfl⟩
    unfold projectiveLinePiece at hx ⊢
    split_ifs at hx with h₁ h₂
    · have : (a + 2, b + 2) = (2, 1) := by
        simp only [Prod.mk.injEq] at h₁ ⊢; omega
      rw [if_neg (by simp only [Prod.mk.injEq] at h₁ ⊢; omega), if_pos this]
      simp
    · have h₃ : (a + 2, b + 2) ≠ (0, -1) := by
        simp only [Prod.mk.injEq, ne_eq] at h₂ ⊢; omega
      have h₄ : (a + 2, b + 2) ≠ (2, 1) := by
        simp only [Prod.mk.injEq, ne_eq] at h₂ ⊢; omega
      rw [if_neg h₃, if_neg h₄, Submodule.mem_bot]
      have hx' : x.fst = 0 := by simpa using hx
      ext <;> simp [hx']
    · rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      simp [hx]
  map_lef_le a b := by
    rintro _ ⟨x, _, rfl⟩
    exact Submodule.zero_mem _

/-- On `H^*(ℙ¹)`, `η(1) = ε ≠ 0`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem projectiveLineLefschetz_eta_one : projectiveLineLefschetz.eta 1 = DualNumber.eps := by
  simp [projectiveLineLefschetz]

/-- A linear map is a bijection of `0` onto `0`. -/
private lemma bijOn_bot {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (f : Module.End k M) : Set.BijOn f (⊥ : Submodule k M) (⊥ : Submodule k M) := by
  simp only [Submodule.bot_coe, Set.bijOn_singleton, map_zero]

/-- The pieces of `H^*(ℙ¹)` other than `H^0_{-1}` and `H^2_1` vanish. -/
private lemma projectiveLinePiece_eq_bot {a b : ℤ} (h₀ : ¬ (a = 0 ∧ b = -1))
    (h₂ : ¬ (a = 2 ∧ b = 1)) : projectiveLinePiece a b = ⊥ := by
  unfold projectiveLinePiece
  rw [if_neg (by simpa only [Prod.mk.injEq] using h₀),
    if_neg (by simpa only [Prod.mk.injEq] using h₂)]

/-- Instance: the hard Lefschetz theorems hold for `H^*(ℙ¹)` and `ℙ¹ → pt`, with `n = 1`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem hardLefschetz_projectiveLine : projectiveLineLefschetz.HardLefschetz 1 where
  commute := Commute.zero_right _
  bijOn_eta i a := by
    change Set.BijOn ⇑(LinearMap.mulLeft ℚ (DualNumber.eps : DualNumber ℚ) ^ i)
      ↑(projectiveLinePiece a (-i)) ↑(projectiveLinePiece (a + 2 * i) i)
    match i with
    | 0 =>
      simp only [pow_zero, Nat.cast_zero, neg_zero, mul_zero, add_zero]
      exact Set.bijOn_id _
    | 1 =>
      by_cases ha : a = 0
      · subst ha
        have h₁ : projectiveLinePiece 0 (-(1 : ℕ)) = LinearMap.ker (TrivSqZeroExt.sndHom ℚ ℚ) :=
          if_pos rfl
        have h₂ : projectiveLinePiece (0 + 2 * (1 : ℕ)) (1 : ℕ) =
            LinearMap.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [h₁, h₂, pow_one]
        refine ⟨fun x hx ↦ by simp, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
        · have hx' : x.snd = 0 := hx
          have hy' : y.snd = 0 := hy
          have := congrArg TrivSqZeroExt.snd hxy
          exact TrivSqZeroExt.ext (by simpa using this) (hx'.trans hy'.symm)
        · have hx' : x.fst = 0 := hx
          exact ⟨TrivSqZeroExt.inl x.snd, by simp,
            TrivSqZeroExt.ext (by simpa using hx'.symm) (by simp)⟩
      · rw [projectiveLinePiece_eq_bot (by omega) (by omega),
          projectiveLinePiece_eq_bot (by omega) (by omega)]
        exact bijOn_bot _
    | i + 2 =>
      rw [projectiveLinePiece_eq_bot (by omega) (by omega),
        projectiveLinePiece_eq_bot (by omega) (by omega)]
      exact bijOn_bot _
  bijOn_lef j b := by
    change Set.BijOn ⇑((0 : Module.End ℚ (DualNumber ℚ)) ^ j)
      ↑(projectiveLinePiece ((1 : ℕ) + b - j) b) ↑(projectiveLinePiece ((1 : ℕ) + b + j) b)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [pow_zero, Nat.cast_zero, sub_zero, add_zero]
      exact Set.bijOn_id _
    · rw [projectiveLinePiece_eq_bot (by omega) (by omega),
        projectiveLinePiece_eq_bot (by omega) (by omega)]
      exact bijOn_bot _

/-- On `H^*(ℙ¹)`, `P^0_{-1} = H^0(ℙ¹) = ℚ·1`.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
theorem generalizedPrimitive_projectiveLine :
    BigradedLefschetzModule.generalizedPrimitive hardLefschetz_projectiveLine 1 0 =
      projectiveLinePiece 0 (-1) := by
  ext x
  refine (BigradedLefschetzModule.mem_generalizedPrimitive _ 1 0 x).trans
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, rfl⟩⟩
  change ((LinearMap.mulLeft ℚ DualNumber.eps) ^ 2) x = 0
  rw [LinearMap.pow_mulLeft, sq, DualNumber.eps_mul_eps, LinearMap.mulLeft_zero_eq_zero]
  rfl

/-- `H^*(ℙ¹; ℚ) = ℚ[h]/(h²)` with `h` in degree `2`, graded by degree.
Catalogue: rt-con-lefschetz-bilinear-form-s-h. -/
def projectiveLineCohomology : ℕ → Submodule ℚ (DualNumber ℚ) := fun d =>
  if d = 0 then Submodule.span ℚ {1} else if d = 2 then Submodule.span ℚ {DualNumber.eps} else ⊥

/-- `1 ∈ H^0(ℙ¹)`.
Catalogue: rt-con-lefschetz-bilinear-form-s-h. -/
theorem one_mem_projectiveLineCohomology : (1 : DualNumber ℚ) ∈ projectiveLineCohomology (1 - 1) :=
  Submodule.subset_span rfl

/-- `ℙ¹`, `i = 1`: `S^H(1, 1) = ∫ c₁(O(1)) = 1` on `H^0(ℙ¹)`.
Catalogue: rt-con-lefschetz-bilinear-form-s-h. -/
theorem lefschetz_projectiveLine :
    LinearMap.BilinForm.lefschetz projectiveLineCohomology (TrivSqZeroExt.sndHom ℚ ℚ)
      DualNumber.eps 1 1 ⟨1, one_mem_projectiveLineCohomology⟩
      ⟨1, one_mem_projectiveLineCohomology⟩ = 1 := by
  simp [LinearMap.BilinForm.lefschetz]

/-- A point, `n = i = 0`, `c₁ = 0`: `S^H(1, 1) = ∫_{pt} 1 = 1`.
Catalogue: rt-con-lefschetz-bilinear-form-s-h. -/
theorem lefschetz_point :
    LinearMap.BilinForm.lefschetz (fun _ => (⊤ : Submodule ℚ ℚ)) LinearMap.id 0 0 0
      ⟨1, Submodule.mem_top⟩ ⟨1, Submodule.mem_top⟩ = 1 := by
  simp [LinearMap.BilinForm.lefschetz]

/-- Agreement with the variant `rt-def-lefschetz-form-2`: for a commutative ring `A`, `S^H` is
Canon's `lefschetzForm` `(a, b) ↦ B(a, L^i b)` on `𝒢 (-i)`, for `B(a, b) = ∫ a b`, `L = h·`
and `𝒢 d = 𝒜 (n + d)`, whose piece `𝒢 (-i)` is `𝒜 (n - i)`.
Catalogue: rt-con-lefschetz-bilinear-form-s-h, rt-def-lefschetz-form-2. -/
theorem LinearMap.BilinForm.lefschetz_eq_lefschetzForm {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (𝒜 : ℕ → Submodule k A) (integral : A →ₗ[k] k) (h : A) (n i : ℕ) (a b : A)
    (ha : a ∈ 𝒜 (n - i)) (hb : b ∈ 𝒜 (n - i)) (ha' : a ∈ 𝒜 ((n : ℤ) + -(i : ℤ)).toNat)
    (hb' : b ∈ 𝒜 ((n : ℤ) + -(i : ℤ)).toNat) :
    LinearMap.BilinForm.lefschetz 𝒜 integral h n i ⟨a, ha⟩ ⟨b, hb⟩ =
      LinearMap.BilinForm.lefschetzForm ((LinearMap.mul k A).compr₂ integral)
        (fun d => 𝒜 ((n : ℤ) + d).toNat) (LinearMap.mulLeft k h) i ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  simp only [LinearMap.BilinForm.lefschetz, LinearMap.BilinForm.lefschetzForm,
    LinearMap.BilinForm.restrict, LinearMap.pow_mulLeft, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.domRestrict₁₂_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply', Submodule.subtype_apply]
  rw [mul_left_comm, mul_assoc]

end
