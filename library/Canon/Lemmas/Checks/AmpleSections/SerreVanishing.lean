/-
Serre's vanishing theorem for ample line bundles.
-/
import Canon.Lemmas.Checks.AmpleSections.VeryAmple
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CohomologyFinite
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.LineTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorAssociator
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistedRows

/-!
# Serre's vanishing theorem

Let `X` be proper over a Noetherian ring and `L` an ample line bundle on `X`. The cohomology of
`F ⊗ Lⁿ` vanishes in positive degrees for every coherent module `F` and all large `n`: a power `N`
of `L` has sections that are homogeneous coordinates, the sections of `F` over the intersections of
their charts form a system with the ratios of the coordinates, and those of `F ⊗ Nⁿ` are its twists.

## Main definitions and results

* `AlgebraicGeometry.ProjectiveChartData.sheafRatios`, `sheafTwist`: the system and its twists.
* `AlgebraicGeometry.Scheme.Modules.exists_forall_subsingleton_cohomologyModule`: the theorem.
-/

universe w w' u

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.ProjectiveChartData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {f : X ⟶ Spec A}
  (D : ProjectiveChartData (A := A) f) (F : X.Modules)

/-- The sections of a module over an intersection of charts are a module over the functions. -/
instance sectionsModule (S : Finset D.index) :
    Module Γ(X, S.inf D.chart) ((cechModuleSystem f D.chart F).obj S) :=
  (cechTermEquiv f D.chart F S).module _

variable {F} in
/-- The identification with the sections is linear over the functions. -/
theorem cechTermEquiv_smul' {S : Finset D.index} (r : Γ(X, S.inf D.chart))
    (x : (cechModuleSystem f D.chart F).obj S) :
    cechTermEquiv f D.chart F S (r • x) = r • cechTermEquiv f D.chart F S x :=
  (cechTermEquiv f D.chart F S).apply_symm_apply _

section Ratios

variable [DecidableEq D.index]

/-- The ratio of `k` to `j` on the intersection of a set of charts. -/
def interRatio (S : Finset D.index) (j k : D.index) : Γ(X, S.inf D.chart) :=
  if hj : j ∈ S then X.presheaf.map (homOfLE (Finset.inf_le hj)).op (D.ratio j k) else 0

/-- Ratios restrict to smaller intersections. -/
theorem map_interRatio {S T : Finset D.index} (h : S ⊆ T) {j : D.index} (hj : j ∈ S)
    (k : D.index) : X.presheaf.map (homOfLE (Finset.inf_mono h : T.inf D.chart ≤ S.inf D.chart)).op
      (D.interRatio S j k) = D.interRatio T j k := by
  rw [interRatio, interRatio, dif_pos hj, dif_pos (h hj), ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- In one chart, the intersection with the charts of a set is where the product of their ratios has
no zero. -/
theorem basicOpen_prod_interRatio {S : Finset D.index} {j : D.index} (hj : j ∈ S) :
    X.basicOpen (∏ l ∈ S, D.interRatio {j} j l) = S.inf D.chart := by
  have hS {x : X} : x ∈ S.inf D.chart ↔ ∀ l ∈ S, x ∈ D.chart l := by
    rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp [Finset.inf_set_eq_iInter]
  have hl (l : D.index) : X.basicOpen (D.interRatio {j} j l) = D.chart j ⊓ D.chart l := by
    rw [interRatio, dif_pos (Finset.mem_singleton_self j), Scheme.basicOpen_res, D.basicOpen_ratio,
      Finset.inf_singleton, ← inf_assoc, inf_idem]
  ext x
  refine ⟨fun hx => hS.2 fun l hlS => ?_, fun hx => ?_⟩
  · have h₁ := X.basicOpen_le _ hx
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ _ h₁, map_prod, IsUnit.prod_iff] at hx
    exact ((hl l).le ((Scheme.mem_basicOpen _ _ _ h₁).2 (hx l hlS))).2
  · have h₁ : x ∈ ({j} : Finset D.index).inf D.chart := by simpa using hS.1 hx j hj
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ _ h₁, map_prod, IsUnit.prod_iff]
    exact fun l hlS => (Scheme.mem_basicOpen _ _ _ h₁).1 ((hl l).ge ⟨hS.1 hx j hj, hS.1 hx l hlS⟩)

/-- The functions on a chart are generated over the base ring by the ratios. -/
theorem closure_interRatio (j : D.index) :
    Subring.closure (Set.range (baseToSections f (({j} : Finset D.index).inf D.chart)) ∪
      Set.range (D.interRatio {j} j)) = ⊤ := by
  have key (W : X.Opens) (hW : W = D.chart j) : Subring.closure (Set.range (baseToSections f W) ∪
      Set.range fun k => X.presheaf.map (homOfLE hW.le).op (D.ratio j k)) = ⊤ := by
    subst hW
    refine Eq.trans ?_ (D.closure_eq_top j)
    congr 2
    refine congrArg Set.range (funext fun k => ?_)
    exact ConcreteCategory.congr_hom (X.presheaf.map_id _) _
  refine Eq.trans ?_ (key _ Finset.inf_singleton)
  congr 2
  exact congrArg Set.range (funext fun k => dif_pos (Finset.mem_singleton_self j))

/-- Sections over the part of an affine open set where a function has no zero extend after
multiplication by a power of the function. -/
theorem exists_res_eq_pow_smul_of_eq [F.IsQuasicoherent] {U W : X.Opens} (hU : IsAffineOpen U)
    {g : Γ(X, U)} (hg : X.basicOpen g = W) (hW : W ≤ U) (s : Γ(F, W)) :
    ∃ (n : ℕ) (t : Γ(F, U)), F.res hW t = X.presheaf.map (homOfLE hW).op g ^ n • s := by
  subst hg
  exact (isLocalizingOn_of_isAffineOpen (M := F) hU).exists_lift g s

/-- Sections of an affine open set that vanish where a function has no zero are killed by a power of
the function. -/
theorem exists_pow_smul_eq_zero_of_eq [F.IsQuasicoherent] {U W : X.Opens} (hU : IsAffineOpen U)
    {g : Γ(X, U)} (hg : X.basicOpen g = W) (hW : W ≤ U) {t : Γ(F, U)} (ht : F.res hW t = 0) :
    ∃ n : ℕ, g ^ n • t = 0 := by
  subst hg
  exact (isLocalizingOn_of_isAffineOpen (M := F) hU).exists_torsion g t ht

variable [Fintype D.index] [F.IsQuasicoherent]

/-- The ratios of the system of sections of a coherent module. -/
def sheafRatios (hF : F.HasFiniteSections) :
    GradedCech.ChartRatios (cechModuleSystem f D.chart F) where
  ring S := Γ(X, S.inf D.chart)
  module S := D.sectionsModule F S
  smulCommClass S := ⟨fun r a x => by
    apply (cechTermEquiv f D.chart F S).injective
    rw [cechTermEquiv_smul', cechTermEquiv_smul, cechTermEquiv_smul, cechTermEquiv_smul',
      smul_smul, smul_smul, mul_comm]⟩
  ratio S j k := D.interRatio S j k
  ratio_self {S j} hj := by rw [interRatio, dif_pos hj, D.ratio_self, map_one]
  ratio_mul {S j l} k hj hl := by
    rw [interRatio, interRatio, interRatio, dif_pos hj, dif_pos hl, dif_pos hj]
    exact D.ratio_mul_res (Finset.inf_le hj) (Finset.inf_le hl) k
  res_smul {S T} h {j} hj k x := by
    apply (cechTermEquiv f D.chart F T).injective
    refine (cechTermEquiv_trans f D.chart F h _).trans ?_
    rw [cechTermEquiv_smul', cechTermEquiv_smul', res_smul, map_interRatio D h hj]
    exact congrArg (_ • ·) (cechTermEquiv_trans f D.chart F h _).symm
  exists_res_eq {S j} hj x := by
    have hU : IsAffineOpen (({j} : Finset D.index).inf D.chart) := by
      simpa using D.isAffineOpen_chart j
    obtain ⟨n, t, ht⟩ := exists_res_eq_pow_smul_of_eq F hU (D.basicOpen_prod_interRatio hj)
      (Finset.inf_mono (Finset.singleton_subset_iff.2 hj)) (cechTermEquiv f D.chart F S x)
    refine ⟨n, (cechTermEquiv f D.chart F {j}).symm t, ?_⟩
    apply (cechTermEquiv f D.chart F S).injective
    refine (cechTermEquiv_trans f D.chart F (Finset.singleton_subset_iff.2 hj) _).trans ?_
    rw [AddEquiv.apply_symm_apply, ht, cechTermEquiv_smul', map_prod]
    simp_rw [map_interRatio D (Finset.singleton_subset_iff.2 hj) (Finset.mem_singleton_self j)]
  exists_smul_eq_zero {S j} hj y hy := by
    have hU : IsAffineOpen (({j} : Finset D.index).inf D.chart) := by
      simpa using D.isAffineOpen_chart j
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_eq F hU (D.basicOpen_prod_interRatio hj)
      (Finset.inf_mono (Finset.singleton_subset_iff.2 hj)) (t := cechTermEquiv f D.chart F {j} y)
      ((cechTermEquiv_trans f D.chart F (Finset.singleton_subset_iff.2 hj) y).symm.trans
        ((congrArg _ hy).trans (map_zero _)))
    refine ⟨n, (cechTermEquiv f D.chart F {j}).injective ?_⟩
    rw [cechTermEquiv_smul', hn, map_zero]
  exists_generators j := by
    have hU : IsAffineOpen (({j} : Finset D.index).inf D.chart) := by
      simpa using D.isAffineOpen_chart j
    have := hF _ hU
    obtain ⟨s, y, hy⟩ := Module.Finite.exists_fin (R := Γ(X, ({j} : Finset D.index).inf D.chart))
      (M := Γ(F, ({j} : Finset D.index).inf D.chart))
    let e := cechTermEquiv f D.chart F {j}
    refine ⟨s, fun i => e.symm (y i), fun p hyp hmul => eq_top_iff.2 fun z _ => ?_⟩
    let P : AddSubgroup Γ(F, ({j} : Finset D.index).inf D.chart) :=
      p.toAddSubgroup.comap e.symm.toAddMonoidHom
    let K : Subring Γ(X, ({j} : Finset D.index).inf D.chart) :=
      { carrier := {r | ∀ w ∈ P, r • w ∈ P}
        mul_mem' := fun {a b} ha hb w hw => by
          rw [mul_smul]
          exact ha _ (hb w hw)
        one_mem' := fun w hw => by rwa [one_smul]
        add_mem' := fun {a b} ha hb w hw => by
          rw [add_smul]
          exact P.add_mem (ha w hw) (hb w hw)
        zero_mem' := fun w hw => by
          rw [zero_smul]
          exact P.zero_mem
        neg_mem' := fun {a} ha w hw => by
          rw [neg_smul]
          exact P.neg_mem (ha w hw) }
    have hK : K = ⊤ := top_le_iff.1 ((D.closure_interRatio j).ge.trans (Subring.closure_le.2 (by
      rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩) w (hw : e.symm w ∈ p)
      · show e.symm _ ∈ p
        rw [show e.symm (baseToSections f _ a • w) = a • e.symm w from e.injective (by
          rw [cechTermEquiv_smul, e.apply_symm_apply, e.apply_symm_apply])]
        exact p.smul_mem a hw
      · show e.symm _ ∈ p
        rw [show e.symm (D.interRatio {j} j k • w) = D.interRatio {j} j k • e.symm w from
          e.injective (by rw [cechTermEquiv_smul', e.apply_symm_apply, e.apply_symm_apply])]
        exact hmul k _ hw)))
    have key (w : Γ(F, ({j} : Finset D.index).inf D.chart)) : w ∈ P := by
      have hw : w ∈ Submodule.span Γ(X, ({j} : Finset D.index).inf D.chart) (Set.range y) :=
        hy ▸ Submodule.mem_top
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact hyp i
      | zero => exact P.zero_mem
      | add w w' _ _ h h' => exact P.add_mem h h'
      | smul r w _ h => exact (hK ▸ Subring.mem_top r : r ∈ K) _ h
    exact e.symm_apply_apply z ▸ key (e z)

end Ratios

variable {F} {N : X.Modules} {s : D.index → Γ(N, ⊤)}

/-- The product with the `n`-th power of the section `s j`, over an intersection of charts. -/
def tmulPowSection (n : ℕ) (S : Finset D.index) (j : D.index) :
    (cechModuleSystem f D.chart F).obj S →ₗ[A]
      (cechModuleSystem f D.chart (tensorObj F (tensorPower N n))).obj S where
  toFun x := (cechTermEquiv f D.chart _ S).symm
    (tmul (cechTermEquiv f D.chart F S x) (powSection (N.res le_top (s j)) n))
  map_add' x y := by rw [map_add, add_tmul_left, map_add]
  map_smul' a x := (cechTermEquiv f D.chart _ S).injective <| by
    rw [RingHom.id_apply, AddEquiv.apply_symm_apply, cechTermEquiv_smul, cechTermEquiv_smul,
      AddEquiv.apply_symm_apply, smul_tmul_left]

/-- The product with the `n`-th power, on sections. -/
theorem cechTermEquiv_tmulPowSection {n : ℕ} {S : Finset D.index} {j : D.index}
    (x : (cechModuleSystem f D.chart F).obj S) :
    cechTermEquiv f D.chart _ S (D.tmulPowSection (s := s) n S j x) =
      tmul (cechTermEquiv f D.chart F S x) (powSection (N.res le_top (s j)) n) :=
  (cechTermEquiv f D.chart _ S).apply_symm_apply _

variable [DecidableEq D.index] [Fintype D.index] [F.IsQuasicoherent] [X.IsSeparated]
  (hN : N.IsInvertible) (hs : ∀ j, IsGenerator N (N.res (le_top : D.chart j ≤ ⊤) (s j)))
  (hr : ∀ j l, N.res le_top (s l) = D.ratio j l • N.res (le_top : D.chart j ≤ ⊤) (s j))

/-- The system of sections of the product with the `n`-th power of a line bundle is a twist of
degree `n`, if the coordinates are sections of the line bundle. -/
def sheafTwist (hF : F.HasFiniteSections) (n : ℕ) : (D.sheafRatios F hF).Twist n
    (cechModuleSystem f D.chart (tensorObj F (tensorPower N n))) where
  equiv S j hj := .ofBijective (D.tmulPowSection (s := s) n S j) <| by
    have := (StatementNotions.isInvertible_tensorPower hN n).isQuasicoherent
    have h := ((hs j).res (Finset.inf_le hj)).powSection n
    rw [res_res] at h
    exact (cechTermEquiv f D.chart _ S).symm.bijective.comp
      ((h.bijective_tmul (isAffineOpen_finsetInf D.isAffineOpen_chart ⟨j, hj⟩)).comp
        (cechTermEquiv f D.chart F S).bijective)
  equiv_change {S j l} hj hl x := by
    apply (cechTermEquiv f D.chart _ S).injective
    have h : N.res (le_top : S.inf D.chart ≤ ⊤) (s l) =
        D.interRatio S j l • N.res le_top (s j) := by
      rw [interRatio, dif_pos hj, ← res_res le_top (Finset.inf_le hj), hr j l, res_smul, res_res]
    show cechTermEquiv f D.chart _ S (D.tmulPowSection n S l x) =
      cechTermEquiv f D.chart _ S (D.tmulPowSection n S j (D.interRatio S j l ^ n • x))
    rw [cechTermEquiv_tmulPowSection, cechTermEquiv_tmulPowSection, h, powSection_smul,
      tmul_smul_right, cechTermEquiv_smul', smul_tmul_left]
  res_equiv {S T} h {j} hj x := by
    apply (cechTermEquiv f D.chart _ T).injective
    refine (cechTermEquiv_trans f D.chart _ h _).trans ?_
    show (tensorObj F (tensorPower N n)).res _ (cechTermEquiv f D.chart _ S
      (D.tmulPowSection n S j x)) = cechTermEquiv f D.chart _ T (D.tmulPowSection n T j _)
    rw [cechTermEquiv_tmulPowSection, cechTermEquiv_tmulPowSection,
      Checks.AmpleSections.res_tmul_powSection, res_res]
    exact congrArg (tmul · _) (cechTermEquiv_trans f D.chart F h x).symm

omit [DecidableEq D.index] [Fintype D.index] in
include hN hs hr in
/-- The cohomology of the products with the large powers of a line bundle vanishes in positive
degrees, if the coordinates are sections of the line bundle. -/
theorem exists_forall_subsingleton_cohomologyModule [IsNoetherianRing A]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (hF : F.HasFiniteSections) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : ℤ, 0 < i →
      Subsingleton (cohomologyModule f (tensorObj F (tensorPower N n)) i) := by
  classical
  have := Fintype.ofFinite D.index
  let : LinearOrder D.index :=
    LinearOrder.lift' (Fintype.equivFin D.index) (Fintype.equivFin D.index).injective
  obtain ⟨n₀, h⟩ := (D.sheafRatios F hF).exists_forall_twist
  refine ⟨n₀, fun n hn i hi => ?_⟩
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  have := (StatementNotions.isInvertible_tensorPower hN n).isQuasicoherent
  have := isQuasicoherent_tensorObj F (tensorPower N n)
  exact ModuleCat.subsingleton_of_isZero (((h n _ (D.sheafTwist hN hs hr hF n)).2 hn q
    (Int.natCast_pos.1 hi)).of_iso ((cohomologyIsoOfIso f (derivedSectionsObjCechIso f
      (tensorObj F (tensorPower N n)) D.iSup_chart D.isAffineOpen_chart) q).symm ≪≫
        cechModuleComplexHomologyIso f _ q))

end AlgebraicGeometry.ProjectiveChartData

namespace AlgebraicGeometry.Scheme.Modules

open StatementNotions Filter

variable {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec A) [IsProper f]
  {L F : X.Modules} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- **Serre's vanishing theorem.** Let `X` be proper over a Noetherian ring, `L` an ample line
bundle and `F` a coherent module on `X`. Then `Hⁱ(X, F ⊗ Lⁿ) = 0` for all `i > 0` and all large
`n`. -/
theorem exists_forall_subsingleton_cohomologyModule (hL : IsAmple L) (hF : coherent F) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : ℤ, 0 < i →
      Subsingleton (cohomologyModule f (tensorObj F (tensorPower L n)) i) := by
  have : X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from f]
    infer_instance⟩
  obtain ⟨m, hm, D, s, hs⟩ :=
    Checks.AmpleSections.exists_projectiveChartData_tensorPower (A := A) f hL
  have hN := isInvertible_tensorPower hL.1 m
  have hgen (j : D.index) :
      IsGenerator (tensorPower L m) ((tensorPower L m).res (le_top : D.chart j ≤ ⊤) (s j)) := by
    rw [(hs j).1]
    exact isGenerator_res_nonvanishingLocus hN (s j)
  have hiso (r q : ℕ) : Nonempty (tensorObj (tensorObj F (tensorPower L r))
      (tensorPower (tensorPower L m) q) ≅ tensorObj F (tensorPower L (r + m * q))) := by
    obtain ⟨h₁, e₁⟩ := exists_mk_tensorPower_eq hL.1 r
    obtain ⟨h₂, e₂⟩ := exists_mk_tensorPower_eq hL.1 m
    obtain ⟨h₃, e₃⟩ := exists_mk_tensorPower_eq h₂ q
    obtain ⟨h₄, e₄⟩ := exists_mk_tensorPower_eq hL.1 (r + m * q)
    obtain ⟨φ⟩ := Scheme.LineClass.mk_eq_mk_iff.1
      (show Scheme.LineClass.mk _ (h₁.tensorObj h₃) = Scheme.LineClass.mk _ h₄ by
        rw [← Scheme.LineClass.mk_mul_mk h₁ h₃, e₁, e₃, e₂, e₄, pow_add, pow_mul])
    have := hF.1
    have := h₁.isQuasicoherent
    have := h₃.isQuasicoherent
    exact ⟨tensorAssoc _ _ _ ≪≫ tensorMapIso (Iso.refl F) φ⟩
  have key (r : Fin m) : ∀ᶠ q : ℕ in atTop, ∀ i : ℤ, 0 < i →
      Subsingleton (cohomologyModule f (tensorObj F (tensorPower L (r + m * q))) i) := by
    have h := coherent_tensorObj hF (isInvertible_tensorPower hL.1 r)
    have := h.1
    obtain ⟨n₀, hn₀⟩ :=
      D.exists_forall_subsingleton_cohomologyModule hN hgen (fun j => (hs j).2) h.2
    filter_upwards [eventually_ge_atTop n₀] with q hq i hi
    obtain ⟨e⟩ := hiso r q
    have : Subsingleton ((cohomologyFunctor f i).obj _) := hn₀ q hq i hi
    exact ((cohomologyFunctor f i).mapIso e).toLinearEquiv.symm.toEquiv.subsingleton
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 (eventually_all.2 key)
  refine ⟨q₀ * m, fun n hn => ?_⟩
  have h := hq₀ (n / m) ((Nat.le_div_iff_mul_le hm).2 hn) ⟨n % m, Nat.mod_lt n hm⟩
  rwa [Nat.mod_add_div] at h

end AlgebraicGeometry.Scheme.Modules
