import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# K-projective resolutions of complexes of modules

Every cochain complex `K` of modules receives a quasi-isomorphism from a K-projective complex.
The resolution is the union of a sequence of approximations of `K`. One step from `q : P ⟶ K` to
the next forms the cone on a complex of projective modules with zero differential, which has one
generator for each cycle `z` of `P` and each `k` with `d k = q z`.
-/

universe u v

open CategoryTheory Limits CochainComplex.HomComplex

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {S₁ S₂ : ShortComplex (ModuleCat.{v} R)} (φ : S₁ ⟶ S₂)

/-- A map of short complexes of modules is a quasi-isomorphism if every cycle of the target
differs by a boundary from the image of a cycle, and every cycle whose image is a boundary is
itself a boundary. -/
theorem quasiIso_of_elementwise
    (hs : ∀ y, S₂.g y = 0 → ∃ x, S₁.g x = 0 ∧ ∃ w, φ.τ₂ x - y = S₂.f w)
    (hi : ∀ x, S₁.g x = 0 → ∀ w, φ.τ₂ x = S₂.f w → ∃ v, S₁.f v = x) : QuasiIso φ := by
  have hc₂ (x : S₁.X₂) (hx : S₁.g x = 0) : S₂.g (φ.τ₂ x) = 0 := by
    rw [← ConcreteCategory.comp_apply, φ.comm₂₃, ConcreteCategory.comp_apply, hx, map_zero]
  let k : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
    (φ.τ₂.hom.comp (LinearMap.ker S₁.g.hom).subtype).codRestrict _ (fun x ↦ hc₂ x.1 x.2)
  have hk : LinearMap.range S₁.moduleCatToCycles ≤
      (LinearMap.range S₂.moduleCatToCycles).comap k := by
    rintro _ ⟨x, rfl⟩
    refine ⟨φ.τ₁ x, Subtype.ext ?_⟩
    change S₂.f (φ.τ₁ x) = φ.τ₂ (S₁.f x)
    rw [← ConcreteCategory.comp_apply, φ.comm₁₂, ConcreteCategory.comp_apply]
  let γ : LeftHomologyMapData φ S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom k
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ k hk)
      commi := by ext x; rfl
      commf' := by
        ext x
        apply Subtype.ext
        change φ.τ₂ (S₁.f x) = S₂.f (φ.τ₁ x)
        rw [← ConcreteCategory.comp_apply, ← φ.comm₁₂, ConcreteCategory.comp_apply]
      commπ := by ext x; rfl }
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    obtain ⟨v, hv⟩ := hi x.1 x.2 w (congr_arg Subtype.val hw).symm
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, Subtype.ext hv⟩
  · intro a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨x, hx, w, hw⟩ := hs y.1 y.2
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩,
      (Submodule.Quotient.eq _).2 ⟨w, Subtype.ext hw.symm⟩⟩

end CategoryTheory.ShortComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cocycle from a complex of projective objects with zero differential to an acyclic complex
is a coboundary. -/
theorem exists_δ_eq_of_projective (F L : CochainComplex C ℤ) (hF : ∀ i j, F.d i j = 0)
    [∀ n, Projective (F.X n)] (hL : L.Acyclic) (m n k : ℤ) (hm : m + 1 = n) (hn : n + 1 = k)
    (z : Cochain F L n) (hz : δ n k z = 0) :
    ∃ y : Cochain F L m, δ m n y = z := by
  have h (p q : ℤ) (hpq : p + m = q) : ∃ y : F.X p ⟶ L.X q,
      y ≫ L.d q (q + 1) = z.v p (q + 1) (by lia) := by
    have hex := hL (q + 1)
    rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 1 + 1) (by simp) (by simp)] at hex
    have hz' := Cochain.congr_v hz p (q + 1 + 1) (by lia)
    rw [δ_v n k hn z p (q + 1 + 1) (by lia) (q + 1) (p + 1) (by lia) rfl] at hz'
    simp only [hF, zero_comp, smul_zero, add_zero, Cochain.zero_v] at hz'
    exact ⟨_, hex.liftFromProjective_comp (P := F.X p) (z.v p (q + 1) (by lia)) hz'⟩
  choose y hy using h
  refine ⟨Cochain.mk y, ?_⟩
  ext p q hpq
  obtain ⟨q', rfl⟩ : ∃ q' : ℤ, q = q' + 1 := ⟨q - 1, by simp⟩
  rw [δ_v m n hm _ p (q' + 1) hpq q' (p + 1) (by lia) rfl]
  simp [hF, hy]

namespace KProjectiveResolution

section

variable [EnoughProjectives C] {P K : CochainComplex C ℤ} (q : P ⟶ K)

/-- A projective cover of the pairs of a cycle `z` of `P` in degree `n` and an element `k` of
degree `n - 1` with `d k = q z`, placed in degree `n` with zero differential. -/
noncomputable abbrev generators : CochainComplex C ℤ where
  X n := Projective.over (pullback (P.iCycles n ≫ q.f n) (K.d (n - 1) n))
  d _ _ := 0

/-- A generator is sent to its cycle. -/
noncomputable def attach : generators q ⟶ P where
  f n := Projective.π _ ≫ pullback.fst (P.iCycles n ≫ q.f n) (K.d (n - 1) n) ≫ P.iCycles n
  comm' i j _ := by simp [generators]

/-- A generator is sent to its element of `K`. -/
noncomputable def bound : Cochain (generators q) K (-1) :=
  Cochain.mk fun p p' h ↦
    Projective.π _ ≫ pullback.snd (P.iCycles p ≫ q.f p) (K.d (p - 1) p) ≫
      (K.XIsoOfEq (show p - 1 = p' by lia)).hom

/-- The second components of the generators bound the images of the first components. -/
theorem δ_bound : δ (-1) 0 (bound q) = Cochain.ofHom (attach q ≫ q) := by
  ext p
  rw [δ_v (-1) 0 (by lia) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl]
  simp [bound, attach, generators, pullback.condition, HomologicalComplex.XIsoOfEq]

/-- The next approximation of `K`. -/
noncomputable abbrev nextObj : CochainComplex C ℤ := mappingCone (attach q)

/-- The map of the next approximation to `K`. -/
noncomputable abbrev nextMap : nextObj q ⟶ K := mappingCone.desc (attach q) (bound q) q (δ_bound q)

/-- The inclusion in the next approximation. -/
noncomputable abbrev incl : P ⟶ nextObj q := mappingCone.inr (attach q)

/-- The next approximation restricts to the given one. -/
@[reassoc (attr := simp)]
theorem incl_nextMap : incl q ≫ nextMap q = q := mappingCone.inr_desc ..

/-- A null homotopy on one approximation of a map to an acyclic complex extends to the next
one. -/
theorem exists_extension {L : CochainComplex C ℤ} (hL : L.Acyclic) (f : nextObj q ⟶ L)
    (h : Cochain P L (-1)) (hh : δ (-1) 0 h = Cochain.ofHom (incl q ≫ f)) :
    ∃ h' : Cochain (nextObj q) L (-1), δ (-1) 0 h' = Cochain.ofHom f ∧
      (Cochain.ofHom (incl q)).comp h' (zero_add _) = h := by
  let ψ := attach q
  let z : Cochain (generators q) L (-1) :=
    (mappingCone.inl ψ).comp (Cochain.ofHom f) (add_zero _) -
      (Cochain.ofHom ψ).comp h (zero_add _)
  have hz : δ (-1) 0 z = 0 := by
    rw [incl, Cochain.ofHom_comp] at hh
    simp only [z, δ_sub, δ_ofHom_comp, hh, sub_eq_zero]
    rw [δ_comp_ofHom, mappingCone.δ_inl, Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain]
  have : ∀ n, Projective ((generators q).X n) := fun n ↦ Projective.projective_over _
  obtain ⟨y, hy⟩ := exists_δ_eq_of_projective (generators q) L (fun _ _ ↦ rfl) hL (-2) (-1) 0
    (by lia) (by lia) z hz
  refine ⟨mappingCone.descCochain ψ y h (by lia), ?_, mappingCone.inr_descCochain ..⟩
  change δ (-1) 0 (mappingCone.descCochain ψ y h (by lia) : Cochain (mappingCone ψ) L (-1)) =
    Cochain.ofHom (f : mappingCone ψ ⟶ L)
  rw [mappingCone.δ_descCochain _ _ _ _ 0 (by lia), hh, hy]
  rw [mappingCone.ext_cochain_from_iff ψ (-1) 0 (by lia)]
  constructor
  · simp [z, ψ]
  · simp [ψ, incl]

end

end KProjectiveResolution

end CochainComplex

namespace ModuleCat.KProjectiveResolution

variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

open CochainComplex

/-- One step adds to each cycle `z` and each `k` with `d k = q z` an element `x` with `d x = z`
and image `k`. -/
theorem exists_bounding {P : CochainComplex (ModuleCat.{u} R) ℤ} (q : P ⟶ K) (n : ℤ)
    (z : P.X n) (hz : P.d n (n + 1) z = 0) (k : K.X (n - 1)) (hk : K.d (n - 1) n k = q.f n z) :
    ∃ x : (CochainComplex.KProjectiveResolution.nextObj q).X (n - 1),
      (CochainComplex.KProjectiveResolution.nextObj q).d (n - 1) n x =
        (CochainComplex.KProjectiveResolution.incl q).f n z ∧
      (CochainComplex.KProjectiveResolution.nextMap q).f (n - 1) x = k := by
  let one : ModuleCat.{u} R := ModuleCat.of R R
  let tz : one ⟶ P.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z)
  let tk : one ⟶ K.X (n - 1) := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ k)
  have hone : Projective one := ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{1} R)
  let w : one ⟶ pullback (P.iCycles n ≫ q.f n) (K.d (n - 1) n) :=
    pullback.lift (P.liftCycles tz (n + 1) (by simp) (by ext; simp [tz, hz])) tk
      (by rw [HomologicalComplex.liftCycles_i_assoc]; ext; simp [tz, tk, hk])
  have : EnoughProjectives (ModuleCat.{u} R) := inferInstance
  obtain ⟨c, hc⟩ : ∃ c : one ⟶ Projective.over (pullback (P.iCycles n ≫ q.f n) (K.d (n - 1) n)),
      c ≫ Projective.π _ = w :=
    @Projective.factors _ _ _ hone _ _ w (Projective.π _) (Projective.π_epi _)
  let ψ := CochainComplex.KProjectiveResolution.attach q
  refine ⟨(c ≫ (mappingCone.inl ψ).v n (n - 1) (by lia)) (1 : R), ?_, ?_⟩
  · have h : (c ≫ (mappingCone.inl ψ).v n (n - 1) (by lia)) ≫ (mappingCone ψ).d (n - 1) n =
        tz ≫ (mappingCone.inr ψ).f n := by
      rw [Category.assoc, mappingCone.inl_v_d ψ n (n - 1) (n + 1) (by lia) (by lia)]
      simp [ψ, CochainComplex.KProjectiveResolution.attach,
        CochainComplex.KProjectiveResolution.generators]
      erw [sub_zero, reassoc_of% hc, pullback.lift_fst_assoc]
      rw [HomologicalComplex.liftCycles_i_assoc]
    refine (ConcreteCategory.congr_hom h (1 : R)).trans ?_
    change ((mappingCone.inr ψ).f n) (LinearMap.toSpanSingleton R _ z 1) = _
    rw [LinearMap.toSpanSingleton_apply_one]
  · have h : (c ≫ (mappingCone.inl ψ).v n (n - 1) (by lia)) ≫
        (CochainComplex.KProjectiveResolution.nextMap q).f (n - 1) = tk := by
      simp [ψ, CochainComplex.KProjectiveResolution.bound, reassoc_of% hc, w]
      erw [pullback.lift_snd]
    refine (ConcreteCategory.congr_hom h (1 : R)).trans ?_
    exact LinearMap.toSpanSingleton_apply_one _ _ _

/-- The approximations of `K`, starting from the zero complex. -/
noncomputable def stage : ℕ → Over K
  | 0 => Over.mk (0 : HomologicalComplex.zero (V := ModuleCat.{u} R) (c := ComplexShape.up ℤ) ⟶ K)
  | i + 1 => Over.mk (CochainComplex.KProjectiveResolution.nextMap (stage i).hom)

/-- The inclusion of one approximation in the next. -/
noncomputable def stageIncl (i : ℕ) : (stage K i).left ⟶ (stage K (i + 1)).left :=
  CochainComplex.KProjectiveResolution.incl (stage K i).hom

/-- The sequence of the approximations of `K`. -/
noncomputable def diagram : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  Functor.ofSequence (stageIncl K)

/-- The maps of the approximations to `K`. -/
noncomputable def diagramToConst : diagram K ⟶ (Functor.const ℕ).obj K :=
  NatTrans.ofSequence (fun i ↦ (stage K i).hom) (fun i ↦ by
    simp only [diagram, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact CochainComplex.KProjectiveResolution.incl_nextMap _)

/-- The union of the approximations of `K`. -/
noncomputable def resolution : CochainComplex (ModuleCat.{u} R) ℤ := colimit (diagram K)

/-- The map of the union of the approximations to `K`. -/
noncomputable def π : resolution K ⟶ K :=
  colimit.desc (diagram K) (Cocone.mk K (diagramToConst K))

/-- The inclusion of an approximation in the union. -/
noncomputable def stageι (i : ℕ) : (stage K i).left ⟶ resolution K := colimit.ι (diagram K) i

/-- The inclusion of an approximation is compatible with the map to `K`. -/
@[reassoc (attr := simp)]
theorem stageι_π (i : ℕ) : stageι K i ≫ π K = (stage K i).hom :=
  colimit.ι_desc (Cocone.mk K (diagramToConst K)) i

/-- The inclusions of the approximations are compatible. -/
@[reassoc (attr := simp)]
theorem stageIncl_stageι (i : ℕ) : stageIncl K i ≫ stageι K (i + 1) = stageι K i := by
  have h := colimit.w (diagram K) (homOfLE (Nat.le_add_right i 1))
  rwa [show (diagram K).map (homOfLE (Nat.le_add_right i 1)) = stageIncl K i from
    Functor.ofSequence_map_homOfLE_succ ..] at h

/-- The colimit is computed degree by degree. -/
noncomputable def isColimitEval (n : ℤ) :
    IsColimit ((HomologicalComplex.eval _ _ n).mapCocone (colimit.cocone (diagram K))) :=
  isColimitOfPreserves _ (colimit.isColimit (diagram K))

/-- The union of the approximations is quasi-isomorphic to `K`. -/
theorem quasiIso_π : QuasiIso (π K) := by
  refine ⟨fun n ↦ ?_⟩
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  refine ShortComplex.quasiIso_of_elementwise _ (fun y hy ↦ ?_) (fun x hx w hw ↦ ?_)
  · obtain ⟨n', rfl⟩ : ∃ n' : ℤ, n = n' - 1 := ⟨n + 1, by simp⟩
    have hy₀ : K.d (n' - 1) (n' - 1 + 1) y = 0 := hy
    have hy' : K.d (n' - 1) n' y = (stage K 0).hom.f n' 0 := by
      rw [map_zero]
      have e : ∀ m, n' - 1 + 1 = m → K.d (n' - 1) m y = 0 := by
        rintro m rfl
        exact hy₀
      exact e n' (by lia)
    obtain ⟨x, hx, hx'⟩ := exists_bounding K (stage K 0).hom n' 0 (map_zero _) y hy'
    refine ⟨(stageι K 1).f _ x, ?_, 0, ?_⟩
    · change (resolution K).d (n' - 1) (n' - 1 + 1) _ = 0
      rw [show n' - 1 + 1 = n' by lia]
      refine (ConcreteCategory.congr_hom ((stageι K 1).comm (n' - 1) n') x).trans ?_
      change (stageι K 1).f n' ((stage K 1).left.d _ _ x) = 0
      rw [show (stage K 1).left.d (n' - 1) n' x = 0 from hx.trans (map_zero _), map_zero]
    · rw [map_zero, sub_eq_zero]
      exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (stageι_π K 1) _) x).trans hx'
  · have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
      preservesSmallestFilteredColimits_of_preservesFilteredColimits _
    obtain ⟨i, x₀, rfl⟩ := Concrete.isColimit_exists_rep _ (isColimitEval K n) x
    have hd : (stageι K i).f (n + 1) ((stage K i).left.d n (n + 1) x₀) = 0 :=
      (ConcreteCategory.congr_hom ((stageι K i).comm n (n + 1)) x₀).symm.trans hx
    obtain ⟨j, f, g, hfg⟩ := (Concrete.isColimit_rep_eq_iff_exists _ (isColimitEval K (n + 1))
      ((stage K i).left.d n (n + 1) x₀) (0 : (stage K i).left.X (n + 1))).1
        (hd.trans (map_zero _).symm)
    let x₁ : (stage K j).left.X n := ((diagram K).map f).f n x₀
    have hx₁ : (stage K j).left.d n (n + 1) x₁ = 0 := by
      refine (ConcreteCategory.congr_hom (((diagram K).map f).comm n (n + 1)) x₀).trans ?_
      exact hfg.trans (map_zero _)
    have hι : (stageι K j).f n x₁ = (stageι K i).f n x₀ :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (colimit.w (diagram K) f) n) x₀
    have hw' : K.d (n - 1) n w = (stage K j).hom.f n x₁ := by
      refine Eq.trans ?_
        (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (stageι_π K j) n) x₁)
      change _ = (π K).f n ((stageι K j).f n x₁)
      rw [hι]
      exact hw.symm
    obtain ⟨v, hv, -⟩ := exists_bounding K (stage K j).hom n x₁ hx₁ w hw'
    refine ⟨(stageι K (j + 1)).f (n - 1) v, ?_⟩
    refine (ConcreteCategory.congr_hom ((stageι K (j + 1)).comm (n - 1) n) v).trans ?_
    refine (congrArg ((stageι K (j + 1)).f n) hv).trans ?_
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (stageIncl_stageι K j) n) x₁).trans hι

/-- Compatible null homotopies on all approximations. -/
theorem exists_compatible_homotopies {L : CochainComplex (ModuleCat.{u} R) ℤ} (hL : L.Acyclic)
    (f : resolution K ⟶ L) :
    ∃ h : ∀ i, Cochain (stage K i).left L (-1),
      (∀ i, δ (-1) 0 (h i) = Cochain.ofHom (stageι K i ≫ f)) ∧
      ∀ i, (Cochain.ofHom (stageIncl K i)).comp (h (i + 1)) (zero_add _) = h i := by
  have step (i : ℕ) (h : Cochain (stage K i).left L (-1))
      (hh : δ (-1) 0 h = Cochain.ofHom (stageι K i ≫ f)) :=
    CochainComplex.KProjectiveResolution.exists_extension (stage K i).hom hL
      (stageι K (i + 1) ≫ f) h (by rw [hh, ← stageIncl_stageι_assoc]; rfl)
  choose next hnext hcomp using step
  let h : ∀ i, { h : Cochain (stage K i).left L (-1) //
      δ (-1) 0 h = Cochain.ofHom (stageι K i ≫ f) } := fun i ↦
    Nat.rec ⟨0, by
      have : stageι K 0 = 0 :=
        (HomologicalComplex.isZero_zero (V := ModuleCat.{u} R)).eq_of_src _ _
      simp [this]⟩ (fun j ih ↦ ⟨next j ih.1 ih.2, hnext j ih.1 ih.2⟩) i
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2, fun i ↦ hcomp i (h i).1 (h i).2⟩

/-- The union of the approximations is K-projective. -/
theorem isKProjective_resolution : (resolution K).IsKProjective := by
  refine ⟨fun {L} f hL ↦ ?_⟩
  obtain ⟨h, hh, hcomp⟩ := exists_compatible_homotopies K hL f
  let α (p q : ℤ) (hpq : p + -1 = q) :
      diagram K ⋙ HomologicalComplex.eval _ _ p ⟶ (Functor.const ℕ).obj (L.X q) :=
    NatTrans.ofSequence (fun i ↦ (h i).v p q hpq) (fun i ↦ by
      have e := Cochain.congr_v (hcomp i) p q hpq
      simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at e
      dsimp [diagram]
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact e.trans (Category.comp_id _).symm)
  let s : Cochain (resolution K) L (-1) :=
    Cochain.mk fun p q hpq ↦ (isColimitEval K p).desc (Cocone.mk _ (α p q hpq))
  have hs (i : ℕ) (p q : ℤ) (hpq : p + -1 = q) :
      (stageι K i).f p ≫ s.v p q hpq = (h i).v p q hpq :=
    (isColimitEval K p).fac (Cocone.mk _ (α p q hpq)) i
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨s, ?_⟩⟩
  simp only [Cochain.ofHom_zero, add_zero]
  refine Cochain.ext _ _ fun p p' hpp' ↦ ?_
  obtain rfl : p = p' := by omega
  refine (isColimitEval K p).hom_ext fun i ↦ ?_
  change (stageι K i).f p ≫ _ = (stageι K i).f p ≫ _
  have e := Cochain.congr_v (hh i) p p (add_zero p)
  rw [δ_v (-1) 0 (by omega) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl] at e ⊢
  simp only [Cochain.ofHom_v, HomologicalComplex.comp_f] at e ⊢
  simp only [Int.negOnePow_zero, one_smul] at e ⊢
  rw [Preadditive.comp_add, ← Category.assoc, hs i p (p - 1) (by omega),
    ← Category.assoc, (stageι K i).comm, Category.assoc, hs i (p + 1) p (by omega)]
  exact e.symm

end ModuleCat.KProjectiveResolution

namespace CochainComplex

/-- Every cochain complex of modules has a K-projective resolution. -/
theorem exists_isKProjective_quasiIso {R : Type u} [Ring R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (p : P ⟶ K), P.IsKProjective ∧ QuasiIso p :=
  ⟨_, _, ModuleCat.KProjectiveResolution.isKProjective_resolution K,
    ModuleCat.KProjectiveResolution.quasiIso_π K⟩

end CochainComplex
