import Canon.AlgebraicTopology.Spectrum.CW.Basic
import Canon.Lemmas.AlgebraicTopology.CellSphere
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory Limits OnePoint Topology unitInterval Opposite

universe u v w

noncomputable section

namespace CoordinateFree.Spectrum.CWModel

/-- The function ring `Y ↦ (Y → ℤ)`, contravariant in the space `Y`. -/
def functionRing : TopCat.{0}ᵒᵖ ⥤ RingCat.{0} where
  obj Y := RingCat.of (Y.unop → ℤ)
  map f := RingCat.ofHom (RingHom.pi fun y => Pi.evalRingHom (fun _ => ℤ) (f.unop y))
  map_id _ := rfl
  map_comp _ _ := rfl

section PointSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Two smash products `E ∧ X` of the same spectrum and based space are isomorphic. -/
theorem SmashWithSpace.nonempty_iso {E : Spectrum.{u, v} A} {X : Type w} [TopologicalSpace X]
    {x₀ : X} (S S' : SmashWithSpace E x₀) : Nonempty (S.spectrum ≅ S'.spectrum) := by
  have key : ∀ (T T' : SmashWithSpace E x₀) (f : T.spectrum ⟶ T'.spectrum)
      (g : T'.spectrum ⟶ T.spectrum), (∀ V, (f.hom.map V).comp (T.unit.map V) = T'.unit.map V) →
      (∀ V, (g.hom.map V).comp (T'.unit.map V) = T.unit.map V) → f ≫ g = 𝟙 _ :=
    fun T T' f g hf hg => (T.universal T.spectrum T.unit).unique
      (fun V => by
        rw [show (f ≫ g).hom.map V = (g.hom.map V).comp (f.hom.map V) from rfl,
          ContinuousMap.comp_assoc, hf V, hg V])
      (fun _ => rfl)
  obtain ⟨f, hf, -⟩ := S.universal S'.spectrum S'.unit
  obtain ⟨g, hg, -⟩ := S'.universal S.spectrum S.unit
  exact ⟨⟨f, g, key S S' f g hf hg, key S' S g f hg hf⟩⟩

/-- The `p`-skeleton `W^p` of the point `W = pt`: empty for `p < 0`, the point for `p ≥ 0`. -/
abbrev PointSkeleton (p : ℤ) : Type := {_u : Unit // 0 ≤ p}

/-- `(W^p)_+ = OnePoint W^p` (`W^p` is compact) is discrete. -/
instance discrete_pointSkeleton (p : ℤ) : DiscreteTopology (OnePoint (PointSkeleton p)) := by
  have : Finite (OnePoint (PointSkeleton p)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- `E ∧ (W^p)_+ = *` for `p < 0` (`W^p = ∅`, `(W^p)_+` a point). -/
def smashPointSkeletonNeg (E : Spectrum.{u, 0} A) {p : ℤ} (hp : p < 0) :
    SmashWithSpace E (∞ : OnePoint (PointSkeleton p)) where
  spectrum := unitSpectrum A
  unit :=
    { map := fun _ => ContinuousMap.const _ PUnit.unit
      map_base_left := fun _ _ => rfl
      map_base_right := fun _ _ => rfl
      map_structureMap := fun _ _ _ _ _ => rfl }
  universal Y g := by
    refine ⟨(isZero_unitSpectrum A).to_ Y, fun V => ContinuousMap.ext fun ⟨e, x⟩ => ?_,
      fun _ _ => (isZero_unitSpectrum A).eq_of_src _ _⟩
    induction x using OnePoint.rec with
    | infty =>
      exact (((isZero_unitSpectrum A).to_ Y).hom.map_base V).trans (g.map_base_right V e).symm
    | coe x => exact absurd x.2 (not_le.2 hp)

/-- `E ∧ (W^p)_+ = E ∧ S⁰ = E` for `p ≥ 0` (`W^p = pt`), the unit `(e, x) ↦ e` for `x ≠ ∞`. -/
def smashPointSkeletonNonneg (E : Spectrum.{u, 0} A) {p : ℤ} (hp : 0 ≤ p) :
    SmashWithSpace E (∞ : OnePoint (PointSkeleton p)) where
  spectrum := E
  unit :=
    { map := fun V => ⟨fun q => q.2.elim (E.obj.base V) fun _ => q.1,
        continuous_prod_of_discrete_right.2 fun a => by
          induction a using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ => exact continuous_id⟩
      map_base_left := fun _ x => by induction x using OnePoint.rec <;> rfl
      map_base_right := fun _ _ => rfl
      map_structureMap := fun V W h q x => by
        induction x using OnePoint.rec with
        | infty => exact (E.obj.structureMap_base V W h q.2).symm
        | coe _ => rfl }
  universal Y g := by
    let t : PointSkeleton p := ⟨(), hp⟩
    let F : Prespectrum.Hom E.obj Y.obj :=
      { map := fun V => (g.map V).comp ⟨fun e => (e, OnePoint.some t),
          continuous_id.prodMk continuous_const⟩
        map_base := fun V => g.map_base_left V _
        map_structureMap := fun V W h q => g.map_structureMap V W h q (OnePoint.some t) }
    refine ⟨ObjectProperty.homMk F, fun V => ContinuousMap.ext fun ⟨e, x⟩ => ?_,
      fun f hf => ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
        ContinuousMap.ext fun e => DFunLike.congr_fun (hf V) (e, OnePoint.some t)))⟩
    induction x using OnePoint.rec with
    | infty => exact (g.map_base_left V _).trans (g.map_base_right V e).symm
    | coe x => exact congrArg (fun x => g.map V (e, OnePoint.some x)) (Subsingleton.elim t x)

end PointSmash

/-- The stages `E_{p,q}`: `*` for `p < 0`, `F_q` for `p ≥ 0`. -/
def biStageObj : ℤ × ℤ → Spectrum.{0, 0} lineIndexing
  | (.ofNat _, q) => stageObj q
  | (.negSucc _, _) => zeroSp

/-- The inclusions `E_{p,q} → E_{p',q'}`. -/
def biStageMap : ∀ pq pq' : ℤ × ℤ, pq.1 ≤ pq'.1 → pq.2 ≤ pq'.2 →
    (biStageObj pq ⟶ biStageObj pq')
  | (.ofNat _, q), (.ofNat _, q'), _, h => stageMap q q' h
  | (.negSucc _, _), (.negSucc _, _), _, _ => 𝟙 _
  | (.negSucc _, _), (.ofNat _, q'), _, _ => isZero_zeroSp.to_ (stageObj q')
  | (.ofNat a, _), (.negSucc b, _), h, _ => absurd h (not_ofNat_le_negSucc a b)

/-- The functor `(p, q) ↦ E_{p,q}`. -/
def biStage : ℤ × ℤ ⥤ Spectrum.{0, 0} lineIndexing where
  obj := biStageObj
  map f := biStageMap _ _ (leOfHom f.1) (leOfHom f.2)
  map_id pq := by
    obtain ⟨p, q⟩ := pq
    cases p
    · exact stage.map_id q
    · rfl
  map_comp {pq pq' pq''} f g := by
    obtain ⟨p, q⟩ := pq
    obtain ⟨p', q'⟩ := pq'
    obtain ⟨p'', q''⟩ := pq''
    have h₁ := leOfHom f.1
    have h₂ := leOfHom g.1
    cases p <;> cases p' <;> cases p'' <;>
      first
      | exact absurd h₁ (not_ofNat_le_negSucc _ _)
      | exact absurd h₂ (not_ofNat_le_negSucc _ _)
      | exact isZero_zeroSp.eq_of_src _ _
      | exact stage.map_comp f.2 g.2

/-- The inclusions `E_{p,q} → E`. -/
def biInclApp : ∀ pq : ℤ × ℤ, biStage.obj pq ⟶ sphereCofiber
  | (.ofNat _, q) => inclApp q
  | (.negSucc _, _) => zeroToCofiber

/-- The cocone `E_{p,q} → E`. -/
def biIncl : biStage ⟶ (Functor.const (ℤ × ℤ)).obj sphereCofiber where
  app := biInclApp
  naturality {pq pq'} f := by
    obtain ⟨p, q⟩ := pq
    obtain ⟨p', q'⟩ := pq'
    have h₁ := leOfHom f.1
    cases p <;> cases p'
    · exact incl.naturality f.2
    · exact absurd h₁ (not_ofNat_le_negSucc _ _)
    · exact isZero_zeroSp.eq_of_src _ _
    · exact isZero_zeroSp.eq_of_src _ _

theorem isIso_biStage_map (p q p' q' : ℤ) (f : ((p, q) : ℤ × ℤ) ⟶ (p', q'))
    (hp : 0 ≤ p ∨ p' < 0) (hq : 0 ≤ q ∨ q' < 0) : IsIso (biStage.map f) := by
  have h₁ := leOfHom f.1
  cases p with
  | ofNat a =>
    cases p' with
    | ofNat _ => exact isIso_stageMap q q' (leOfHom f.2) hq
    | negSucc b => exact absurd h₁ (not_ofNat_le_negSucc a b)
  | negSucc b =>
    cases p' with
    | ofNat a =>
      have := Int.negSucc_lt_zero b
      have : (0 : ℤ) ≤ Int.ofNat a := Int.natCast_nonneg a
      omega
    | negSucc _ => exact inferInstanceAs (IsIso (𝟙 _))

/-- `E_{p-1,q} → E_{p,q}` for `p ≠ 0`: an isomorphism, a complex with no cells. -/
def biStepFstOfNe (p q : ℤ) (hp : p ≠ 0) : HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing))
    (biStage.map ((homOfLE (by omega : p - 1 ≤ p), 𝟙 q) : ((p - 1, q) : ℤ × ℤ) ⟶ (p, q))) :=
  have := isIso_biStage_map (p - 1) q p q
    ((homOfLE (sub_le_self p zero_le_one), 𝟙 q) : ((p - 1, q) : ℤ × ℤ) ⟶ (p, q)) (by omega)
    (le_or_gt 0 q)
  relativeCellComplexOfAttachCells (attachCellsOfIsIso _)

/-- The steps `E_{p-1,q} → E_{p,q}`: the cell attached at `(0, q)`, `q ≥ 0`, isomorphisms
elsewhere. -/
def biStepFst : ∀ p q : ℤ, HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing))
    (biStage.map ((homOfLE (by omega : p - 1 ≤ p), 𝟙 q) : ((p - 1, q) : ℤ × ℤ) ⟶ (p, q)))
  | .ofNat 0, .ofNat _ => relativeCellComplexOfAttachCells attachCell
  | .ofNat 0, .negSucc _ =>
    have : IsIso (isZero_zeroSp.to_ zeroSp) :=
      ⟨⟨isZero_zeroSp.to_ _, isZero_zeroSp.eq_of_src _ _, isZero_zeroSp.eq_of_src _ _⟩⟩
    relativeCellComplexOfAttachCells (attachCellsOfIsIso (isZero_zeroSp.to_ zeroSp))
  | .ofNat (k + 1), q => biStepFstOfNe _ q (Int.natCast_ne_zero.2 k.succ_ne_zero)
  | .negSucc k, q => biStepFstOfNe _ q (Int.negSucc_ne_zero k)

/-- The steps `E_{p,q-1} → E_{p,q}`: those of `F` for `p ≥ 0`, identities of `*` for `p < 0`. -/
def biStepSnd : ∀ p q : ℤ, HomotopicalAlgebra.RelativeCellComplex.{0}
    (fun _ : ℕ => basicCell (A := lineIndexing))
    (biStage.map ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) : ((p, q - 1) : ℤ × ℤ) ⟶ (p, q)))
  | .ofNat _, q => stepComplex q
  | .negSucc _, _ => relativeCellComplexOfAttachCells (attachCellsOfIsIso (𝟙 zeroSp))

/-- `E_{p-1,q-1} = E_{p-1,q} ∩ E_{p,q-1}`: at `(0, 0)` the kernel pair of the mono `* → F_0`,
elsewhere a square with two parallel isomorphisms. -/
theorem biStage_isPullback (p q : ℤ) : IsPullback
    (biStage.map ((𝟙 (p - 1), homOfLE (by omega : q - 1 ≤ q)) :
      ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p - 1, q)))
    (biStage.map ((homOfLE (by omega : p - 1 ≤ p), 𝟙 (q - 1)) :
      ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p, q - 1)))
    (biStage.map ((homOfLE (by omega : p - 1 ≤ p), 𝟙 q) : ((p - 1, q) : ℤ × ℤ) ⟶ (p, q)))
    (biStage.map ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) : ((p, q - 1) : ℤ × ℤ) ⟶ (p, q))) := by
  have w : CommSq
      (biStage.map ((𝟙 (p - 1), homOfLE (by omega : q - 1 ≤ q)) :
        ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p - 1, q)))
      (biStage.map ((homOfLE (by omega : p - 1 ≤ p), 𝟙 (q - 1)) :
        ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p, q - 1)))
      (biStage.map ((homOfLE (by omega : p - 1 ≤ p), 𝟙 q) : ((p - 1, q) : ℤ × ℤ) ⟶ (p, q)))
      (biStage.map ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) :
        ((p, q - 1) : ℤ × ℤ) ⟶ (p, q))) :=
    ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; rfl⟩
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      change IsPullback (𝟙 zeroSp) (isZero_zeroSp.to_ zeroSp) zeroToCofiber zeroToCofiber
      have : Mono zeroToCofiber := isZero_zeroSp.mono _
      rw [isZero_zeroSp.eq_of_src (isZero_zeroSp.to_ zeroSp) (𝟙 zeroSp)]
      exact IsKernelPair.id_of_mono zeroToCofiber
    · have := isIso_biStage_map _ _ _ _ ((𝟙 (p - 1), homOfLE (by omega : q - 1 ≤ q)) :
        ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p - 1, q)) (by omega) (by omega)
      have := isIso_biStage_map _ _ _ _ ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) :
        ((p, q - 1) : ℤ × ℤ) ⟶ (p, q)) (by omega) (by omega)
      exact IsPullback.of_horiz_isIso w
  · have := isIso_biStage_map _ _ _ _ ((homOfLE (by omega : p - 1 ≤ p), 𝟙 (q - 1)) :
      ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p, q - 1)) (by omega) (by omega)
    have := isIso_biStage_map _ _ _ _ ((homOfLE (by omega : p - 1 ≤ p), 𝟙 q) :
      ((p - 1, q) : ℤ × ℤ) ⟶ (p, q)) (by omega) (by omega)
    exact IsPullback.of_vert_isIso w

end CoordinateFree.Spectrum.CWModel

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {E : Spectrum.{u, v} A} {R : Type w} [CommRing R]

/-- Non-instance (dimension convention): the cell `S^q → CS^q` of a CW spectrum, of dimension
`q + 1`, does not lie in the `q`-skeleton `E^q`. Fails if the cell `S^q → CS^q` is given
dimension `q` (the cells of `E^n` those with `q ≤ n`).
Catalogue: ht-def-cw-spectrum. -/
theorem CWStructure.not_exists_comp_incl_eq_ι (X : CWStructure E) (γ : X.cells.Cells) :
    ¬ ∃ a, a ≫ X.incl.app γ.i.1 = γ.ι := fun h => by
  have := (X.mem_stage_iff γ γ.i.1).1 h
  omega

/-- Characterisation: the cell `S^q → CS^q` lies in the `(q + 1)`-skeleton, so a CW spectrum's
skeletal filtration exhausts its cells at the first possible stage. Fails if cells enter the
skeleta one stage late (`q + 2 ≤ n`) or not at all.
Catalogue: ht-def-cw-spectrum. -/
theorem CWStructure.exists_comp_incl_eq_ι (X : CWStructure E) (γ : X.cells.Cells) :
    ∃ a, a ≫ X.incl.app (γ.i.1 + 1) = γ.ι :=
  (X.mem_stage_iff γ _).2 le_rfl

/-- Degenerate case (no cells in stage `n`): if no cell `S^q → CS^q` of a CW spectrum has
dimension `q + 1 ≤ n`, the `n`-skeleton `E^n` is a zero spectrum `*` (the empty CW structure on
`*`). Fails if the skeleta may contain more than the cells they are generated by, or if cells of
dimension `q + 1 = n + 1` enter `E^n` (the cells of `E^n` those with `q ≤ n`).
Catalogue: ht-def-cw-spectrum. -/
theorem CWStructure.isZero_stage_of_forall_not_le (X : CWStructure E) (n : ℤ)
    (h : ∀ γ : X.cells.Cells, ¬ γ.i.1 + 1 ≤ n) : IsZero (X.stage.obj n) := by
  have e : 𝟙 (X.stage.obj n) = X.isZero_zero.from_ _ ≫ X.isZero_zero.to_ _ :=
    X.hom_ext n _ _ fun γ a ha => absurd ((X.mem_stage_iff γ n).1 ⟨a, ha⟩) (h γ)
  exact X.isZero_zero.of_iso ⟨X.isZero_zero.from_ _, X.isZero_zero.to_ _, e.symm,
    X.isZero_zero.eq_of_src _ _⟩

/-- Characterisation (the CW condition, LMS Definition I.5.2): the attaching map `S^q → E^{q+1}`
of the cell `S^q → CS^q` (its cone `b` lifted to the `(q + 1)`-skeleton), followed by the
projection `E^{q+1} → E^{q+1}/E^q`, is zero (factors through `*`), the point-set fact behind
the corresponding statement in LMS. Fails if cells may be attached to cells of the
same dimension (`attach_factors` dropped): a `(q + 1)`-cell attached across another
`(q + 1)`-cell, with `E^q = *`, has nonzero attaching map into `E^{q+1}/E^q = E^{q+1}`.
Catalogue: ht-def-cw-spectrum. -/
theorem CWStructure.basicCell_comp_comp_proj_eq (X : CWStructure E) (γ : X.cells.Cells)
    (b : _ ⟶ X.stage.obj (γ.i.1 + 1)) (hb : b ≫ X.incl.app (γ.i.1 + 1) = γ.ι) :
    basicCell γ.i ≫ b ≫ X.proj (γ.i.1 + 1) = X.isZero_zero.from_ _ ≫ X.isZero_zero.to_ _ := by
  obtain ⟨a, ha⟩ := X.attach_factors γ
  obtain ⟨Z, hZ, hp⟩ := X.isQuotient (γ.i.1 + 1)
  have := X.mono_incl (γ.i.1 + 1)
  have e : basicCell γ.i ≫ b = (a ≫ X.stage.map (homOfLE (by omega : γ.i.1 ≤ γ.i.1 + 1 - 1))) ≫
      X.stage.map (homOfLE (by omega : γ.i.1 + 1 - 1 ≤ γ.i.1 + 1)) := by
    refine (cancel_mono (X.incl.app (γ.i.1 + 1))).1 ?_
    have n₁ : X.stage.map (homOfLE (by omega : γ.i.1 + 1 - 1 ≤ γ.i.1 + 1)) ≫
        X.incl.app (γ.i.1 + 1) = X.incl.app (γ.i.1 + 1 - 1) :=
      (X.incl.naturality _).trans (Category.comp_id _)
    have n₂ : X.stage.map (homOfLE (by omega : γ.i.1 ≤ γ.i.1 + 1 - 1)) ≫
        X.incl.app (γ.i.1 + 1 - 1) = X.incl.app γ.i.1 :=
      (X.incl.naturality _).trans (Category.comp_id _)
    rw [Category.assoc, hb, Category.assoc, Category.assoc, n₁, n₂, ha]
  rw [← Category.assoc, e, Category.assoc, hp.w, ← Category.assoc]
  exact CWModel.comp_eq_comp_of_isZero hZ X.isZero_zero _ _ _ _

end CoordinateFree.Spectrum

namespace CoordinateFree.Spectrum.CWModel

/-- The sphere `CS⁻¹/S⁻¹` over `{ℝ}` with its one `0`-cell `S⁻¹ → CS⁻¹` as a CW spectrum. -/
def sphereCWStructure : CWStructure sphereCofiber :=
  { cw with mem_stage_iff := cw_mem_stage_iff, attach_factors := cw_attach_factors }

/-- Test (sphere, every `k`): the sphere with its one `0`-cell has `H_n(S; k) = 0` for `n ≠ 0`.
Fails if `H_n` is taken in a shifted degree (`H_n = H_{n+1}(C_*)`), or is the homology of the
stages `k_n(E^n)` (nonzero for `n > 0`).
Catalogue: ht-def-cellular-homology-of-a-cw-spectrum. -/
theorem isZero_cellularHomology_sphere {R : Type w} [CommRing R]
    (k : HomologyTheory.{0, 0, w} lineIndexing R) (n : ℤ) (hn : n ≠ 0) :
    IsZero (sphereCWStructure.cellularHomology k n) := by
  have := HomologyTheory.subsingleton_of_isZero k n (isZero_cw_quotient n hn)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton ((k.obj n).obj (cw.quotient n)))

/-- Test (sphere, every `k`): `H_0(S; k) ≅ k_0(S)`, the coefficient group (`ℤ` for `k = HZ_*`, so `H_0 S = ℤ`). Fails under a degree shift, or if `H_0` is the cokernel of `d`
out of degree `0` rather than homology at `0` (both give `0` or a wrong group here only under the
shift; the iso pins the degree).
Catalogue: ht-def-cellular-homology-of-a-cw-spectrum. -/
theorem cellularHomology_sphere_zero {R : Type w} [CommRing R]
    (k : HomologyTheory.{0, 0, w} lineIndexing R) :
    Nonempty (sphereCWStructure.cellularHomology k 0 ≅ (k.obj 0).obj sphereCofiber) := by
  let K := cw.cellularChains k
  have h1 := HomologyTheory.subsingleton_of_isZero k 1 (isZero_cw_quotient 1 (by decide))
  have hm := HomologyTheory.subsingleton_of_isZero k (-1) (isZero_cw_quotient (-1) (by decide))
  have d10 : K.d 1 0 = 0 :=
    (ModuleCat.isZero_of_subsingleton ((k.obj 1).obj (cw.quotient 1))).eq_of_src _ _
  have d0m : K.d 0 (-1) = 0 :=
    (ModuleCat.isZero_of_subsingleton ((k.obj (-1)).obj (cw.quotient (-1)))).eq_of_tgt _ _
  exact ⟨(K.isoHomologyπ 1 0 ((ChainComplex.prev ℤ 0).trans (zero_add 1)) d10).symm ≪≫
    K.iCyclesIso 0 (-1) ((ChainComplex.next ℤ 0).trans (zero_sub 1)) d0m⟩

end CoordinateFree.Spectrum.CWModel

namespace CoordinateFree.Spectrum.CWStructure.Bifiltration

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {E : Spectrum.{u, v} A} {X : CWStructure E}

/-- Characterisation (intersection with the whole): if `E_{p,q-1} = E_{p,q}` then
`E_{p-1,q-1} = E_{p-1,q}`. Fails if the intersection condition is dropped or weakened to a
commuting square.
Catalogue: ht-def-bifiltered-cw-spectrum. -/
theorem isIso_map_of_isIso (B : X.Bifiltration) (p q : ℤ)
    (h : IsIso (B.stage.map ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) :
      ((p, q - 1) : ℤ × ℤ) ⟶ (p, q)))) :
    IsIso (B.stage.map ((𝟙 (p - 1), homOfLE (by omega : q - 1 ≤ q)) :
      ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p - 1, q))) :=
  (B.isPullback p q).isIso_fst_of_isIso h

/-- Non-instance: no bifiltration has `E_{p,q} = E` exactly for `p + q ≥ 0` (the ⸢diagonal⸣
filtration): at `(p, q) = (1, 0)`, `E_{0,0} ∩ E_{1,-1} = E` while `E_{0,-1} ≠ E`. Fails if the
intersection condition is dropped.
Catalogue: ht-def-bifiltered-cw-spectrum. -/
theorem not_forall_isIso_incl_iff (B : X.Bifiltration) :
    ¬ ∀ p q : ℤ, IsIso (B.incl.app (p, q)) ↔ 0 ≤ p + q := by
  intro h
  let g : ((1, 0 - 1) : ℤ × ℤ) ⟶ (1, 0) := (𝟙 (1 : ℤ), homOfLE (by omega : (0 : ℤ) - 1 ≤ 0))
  have e : B.stage.map g ≫ B.incl.app (1, 0) = B.incl.app (1, 0 - 1) :=
    (B.incl.naturality g).trans (Category.comp_id _)
  have : IsIso (B.incl.app (1, 0 - 1)) := (h _ _).2 (by omega)
  have : IsIso (B.incl.app (1, 0)) := (h _ _).2 (by omega)
  have hg : IsIso (B.stage.map g) := by
    rw [show B.stage.map g = B.incl.app (1, 0 - 1) ≫ inv (B.incl.app (1, 0)) by
      rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
    infer_instance
  let f : ((1 - 1, 0 - 1) : ℤ × ℤ) ⟶ (1 - 1, 0) :=
    (𝟙 ((1 : ℤ) - 1), homOfLE (by omega : (0 : ℤ) - 1 ≤ 0))
  have hf : IsIso (B.stage.map f) := isIso_map_of_isIso B 1 0 hg
  have e' : B.stage.map f ≫ B.incl.app (1 - 1, 0) = B.incl.app (1 - 1, 0 - 1) :=
    (B.incl.naturality f).trans (Category.comp_id _)
  have : IsIso (B.incl.app (1 - 1, 0)) := (h _ _).2 (by omega)
  have : IsIso (B.incl.app (1 - 1, 0 - 1)) := by rw [← e']; infer_instance
  exact absurd ((h _ _).1 this) (by omega)

/-- Property: maps out of `E` which agree on every `E_{p,q}` are equal, since `E` is the union of the
`E_{p,q}`. Fails if the `E_{p,q}` may miss a cell of `E`.
Catalogue: ht-def-bifiltered-cw-spectrum. -/
theorem hom_ext_of_forall_incl_comp_eq (B : X.Bifiltration) {Z : Spectrum.{u, v} A}
    (φ₁ φ₂ : E ⟶ Z) (h : ∀ pq, B.incl.app pq ≫ φ₁ = B.incl.app pq ≫ φ₂) : φ₁ = φ₂ := by
  refine X.isColimit.hom_ext fun n => X.hom_ext n _ _ fun γ a ha => ?_
  obtain ⟨pq, b, hb⟩ := B.exists_stage γ
  have key : ∀ φ : E ⟶ Z, a ≫ X.incl.app n ≫ φ = b ≫ B.incl.app pq ≫ φ := fun φ => by
    rw [← Category.assoc, ha, ← hb, Category.assoc]
  exact (key φ₁).trans ((congrArg (b ≫ ·) (h pq)).trans (key φ₂).symm)

/-- Non-instance: a spectrum which is not `*` has no bifiltration by zero spectra `E_{p,q} = *`.
Fails if the `E_{p,q}` may miss a cell of `E`: then `E_{p,q} = *` bifilters every CW spectrum.
Catalogue: ht-def-bifiltered-cw-spectrum. -/
theorem isZero_of_forall_isZero_stage (B : X.Bifiltration) (h : ∀ pq, IsZero (B.stage.obj pq)) :
    IsZero E := by
  have e : 𝟙 E = X.isZero_zero.from_ E ≫ X.isZero_zero.to_ E :=
    B.hom_ext_of_forall_incl_comp_eq _ _ fun pq => (h pq).eq_of_src _ _
  exact X.isZero_zero.of_iso ⟨X.isZero_zero.from_ E, X.isZero_zero.to_ E, e.symm,
    X.isZero_zero.eq_of_src _ _⟩

/-- The bifiltration `E_{p,q} = E^p` of a CW spectrum by its skeleta, constant in `q`. -/
def ofSkeleta (X : CWStructure E) : X.Bifiltration where
  stage := CategoryTheory.Prod.fst ℤ ℤ ⋙ X.stage
  incl :=
    { app := fun pq => X.incl.app pq.1
      naturality := fun _ _ f => X.incl.naturality f.1 }
  mono_incl pq := X.mono_incl pq.1
  hom_ext pq _ φ₁ φ₂ h := X.hom_ext pq.1 φ₁ φ₂ h
  exists_stage γ :=
    have ⟨a, ha⟩ := (X.mem_stage_iff γ (γ.i.1 + 1)).2 le_rfl
    ⟨(γ.i.1 + 1, 0), a, ha⟩
  stepFst p _ := X.step p
  stepSnd p q := by
    haveI : IsIso ((CategoryTheory.Prod.fst ℤ ℤ ⋙ X.stage).map
        ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) :
        ((p, q - 1) : ℤ × ℤ) ⟶ (p, q))) := by
      show IsIso (X.stage.map (𝟙 p)); rw [X.stage.map_id]; infer_instance
    exact CWModel.relativeCellComplexOfAttachCells (CWModel.attachCellsOfIsIso _)
  isPullback p q := by
    have : IsIso ((CategoryTheory.Prod.fst ℤ ℤ ⋙ X.stage).map
        ((𝟙 (p - 1), homOfLE (by omega : q - 1 ≤ q)) :
        ((p - 1, q - 1) : ℤ × ℤ) ⟶ (p - 1, q))) := by
      show IsIso (X.stage.map (𝟙 (p - 1))); rw [X.stage.map_id]; infer_instance
    have : IsIso ((CategoryTheory.Prod.fst ℤ ℤ ⋙ X.stage).map
        ((𝟙 p, homOfLE (by omega : q - 1 ≤ q)) :
        ((p, q - 1) : ℤ × ℤ) ⟶ (p, q))) := by
      show IsIso (X.stage.map (𝟙 p)); rw [X.stage.map_id]; infer_instance
    exact IsPullback.of_horiz_isIso ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; rfl⟩

end CoordinateFree.Spectrum.CWStructure.Bifiltration

namespace CoordinateFree.Spectrum.CWModel

/-- The bifiltration `E_{p,q} = E^p` of the one-cell sphere over `{ℝ}`. -/
def sphereBifiltration : CWStructure.Bifiltration sphereCWStructure :=
  CWStructure.Bifiltration.ofSkeleta _

/-- LMS Prop. 1.9 for the point `W = pt` and `F = CS⁻¹/S⁻¹` over `{ℝ}` with its skeletal
filtration: the bifiltration `E_{p,q} = (W^p)_+ ∧ F_q` (`*` for `p < 0`, `F_q` for `p ≥ 0`) of
`W_+ ∧ F = S⁰ ∧ F = F`, the cell attached at `(0, 0)`. -/
def pointSmashBifiltration : CWStructure.Bifiltration sphereCWStructure where
  stage := biStage
  incl := biIncl
  mono_incl
    | (.ofNat _, q) => cw.mono_incl q
    | (.negSucc _, _) => isZero_zeroSp.mono _
  hom_ext
    | (.ofNat _, q), φ₁, φ₂, h => cw.hom_ext q φ₁ φ₂ h
    | (.negSucc _, _), _, _, _ => isZero_zeroSp.eq_of_src _ _
  exists_stage γ :=
    have ⟨a, ha⟩ := (sphereCWStructure.mem_stage_iff γ (γ.i.1 + 1)).2 le_rfl
    ⟨(0, γ.i.1 + 1), a, ha⟩
  stepFst := biStepFst
  stepSnd := biStepSnd
  isPullback := biStage_isPullback

/-- Test (LMS Prop. 1.9, degenerate instance `W = pt`, `F = CS⁻¹/S⁻¹` over `{ℝ}`): the
bifiltration `pointSmashBifiltration` of `W_+ ∧ F` has stages `E_{p,q} ≅ (W^p)_+ ∧ F_q` for every
smash product `(W^p)_+ ∧ F_q` (`W^p = ∅` for `p < 0`, `W^p = pt` for `p ≥ 0`). Fails if the
stages are indexed the other way (`E_{p,q} = (W^q)_+ ∧ F_p`), or if a bifiltration must satisfy
a condition that `* ⊆ F_0` and its kernel pair violate.
Catalogue: ht-def-bifiltered-cw-spectrum. -/
theorem pointSmashBifiltration_stage_iso (p q : ℤ)
    (S : SmashWithSpace (sphereCWStructure.stage.obj q) (∞ : OnePoint (PointSkeleton p))) :
    Nonempty (pointSmashBifiltration.stage.obj (p, q) ≅ S.spectrum) := by
  cases p with
  | ofNat a =>
    exact SmashWithSpace.nonempty_iso
      (smashPointSkeletonNonneg (sphereCWStructure.stage.obj q) (Int.natCast_nonneg a)) S
  | negSucc b =>
    exact SmashWithSpace.nonempty_iso
      (smashPointSkeletonNeg (sphereCWStructure.stage.obj q) (Int.negSucc_lt_zero b)) S

end CoordinateFree.Spectrum.CWModel

namespace Topology.CWComplex

open RelCWComplex

/-- Degenerate case (`p = 0`, `X^{-1} = ∅`): if `h(∅) = 0` then `h_0(X) = h(X)`. Fails if the
`p`-th term restricts to the `p`-skeleton `X^p` instead of `X^{p-1}`.
Catalogue: ht-def-skeletal-filtration-of-k-theory. -/
theorem skeletalIdealFiltration_zero (h : TopCat.{u}ᵒᵖ ⥤ RingCat.{v})
    (hempty : ∀ Y : TopCat.{u}, IsEmpty Y → Subsingleton (h.obj (op Y)))
    {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] :
    skeletalIdealFiltration h C 0 = ⊤ := by
  have he : IsEmpty (skeletonLT C (0 : ℕ) : Set X) :=
    ⟨fun x => by
      have hx := x.2
      simp only [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, Set.mem_empty_iff_false] at hx⟩
  have := hempty (TopCat.of (skeletonLT C (0 : ℕ) : Set X)) he
  exact eq_top_iff.2 fun x _ => RingHom.mem_ker.2 (Subsingleton.elim _ _)

/-- Characterisation: the filtration decreases, `h_{p+1}(X) ⊆ h_p(X)` (restriction to
`X^{p-1}` factors through `X^p`). Fails if `h_p` is the image rather than the kernel of the
restriction.
Catalogue: ht-def-skeletal-filtration-of-k-theory. -/
theorem skeletalIdealFiltration_succ_le (h : TopCat.{u}ᵒᵖ ⥤ RingCat.{v}) {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (p : ℕ) :
    skeletalIdealFiltration h C (p + 1) ≤ skeletalIdealFiltration h C p := by
  intro x hx
  have hle : (skeletonLT C p : Set X) ⊆ skeletonLT C ((p + 1 : ℕ) : ℕ∞) :=
    RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (Nat.le_succ p))
  have e : (h.map (TopCat.ofHom ⟨Set.inclusion (skeletonLT C p).subset_complex,
      continuous_inclusion _⟩).op).hom =
      (h.map (TopCat.ofHom ⟨Set.inclusion hle, continuous_inclusion hle⟩).op).hom.comp
      (h.map (TopCat.ofHom ⟨Set.inclusion (skeletonLT C ((p + 1 : ℕ) : ℕ∞)).subset_complex,
        continuous_inclusion _⟩).op).hom := by
    rw [← RingCat.hom_comp, ← Functor.map_comp, ← op_comp]; rfl
  refine RingHom.mem_ker.2 ((RingHom.congr_fun e x).trans ?_)
  rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]

/-- Test (a point): for `h = (Y ↦ (Y → ℤ))` and the one-point CW complex, `h_0 = h(pt) = ℤ`.
Fails if the `0`-th term restricts to the `0`-skeleton (which gives `0`).
Catalogue: ht-def-skeletal-filtration-of-k-theory. -/
theorem skeletalIdealFiltration_unit :
    skeletalIdealFiltration CoordinateFree.Spectrum.CWModel.functionRing
      (Set.univ : Set Unit) 0 = ⊤ :=
  skeletalIdealFiltration_zero _ (fun Y _ => inferInstanceAs (Subsingleton (Y → ℤ))) _

/-- Agreement with `RingHom.ker` on the one-point CW complex: `h_0(pt)` is the kernel of the
restriction to the empty skeleton `skeletonLT pt 0`. Fails if the skeleton is shifted.
Catalogue: ht-def-skeletal-filtration-of-k-theory. -/
theorem skeletalIdealFiltration_unit_eq_ker :
    skeletalIdealFiltration CoordinateFree.Spectrum.CWModel.functionRing (Set.univ : Set Unit) 0 =
      RingHom.ker (CoordinateFree.Spectrum.CWModel.functionRing.map (TopCat.ofHom
        ⟨Set.inclusion (skeletonLT (Set.univ : Set Unit) ((0 : ℕ) : ℕ∞)).subset_complex,
          continuous_inclusion _⟩).op).hom :=
  rfl

end Topology.CWComplex

/-- Agreement (the notation `⊗` is Mathlib's monoidal product): in the cartesian
monoidal category of types, `X ⊗ Y` is `X × Y`, as the smash product `X ∧ Y` is the monoidal
product of spectra.
Catalogue: ht-not-notation-x-y-for-the-smash-product-of-spectra. -/
theorem CoordinateFree.Spectrum.tensorObj_types_eq_prod (X Y : Type u) :
    MonoidalCategoryStruct.tensorObj X Y = (X × Y) :=
  rfl
