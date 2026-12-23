import Canon.Lemmas.DerivedGeometry.PointSheaf
import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-!
# Tests of the Zariski topology on affine schemes

* Covers are the families of basic opens covering the prime spectrum: the basic opens of two coprime
  elements cover, a basic open alone only if its element is a unit, and the empty family only
  the empty scheme.
* The covers are those of the big Zariski site of schemes.
* The points of a scheme form a sheaf, and as a sheaf a quasi-compact quasi-separated scheme is the
  coequaliser of two maps of affine schemes.
-/

namespace DerivedGeometry.ZariskiTopologySanity

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- The basic open `D(r) → Spec R`. -/
noncomputable abbrev basicOpenMap (R : CommAlgCat.{v} k) (r : R) :
    R ⟶ CommAlgCat.of k (Localization.Away r) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away r))

/-- A sieve covers exactly when it contains the members of a cover of the prime spectrum by basic
opens. -/
theorem mem_iff_iSup_basicOpen {R : (CommAlgCat.{v} k)ᵒᵖ} {S : Sieve R} :
    S ∈ zariskiTopology k R ↔ ∃ s : Set R.unop,
      (⨆ r ∈ s, PrimeSpectrum.basicOpen r) = ⊤ ∧
        ∀ r ∈ s, S.arrows (basicOpenMap R.unop r).op := by
  constructor
  · intro h
    refine ⟨{r | ∀ (T : CommAlgCat.{v} k) (f : R.unop ⟶ T), IsUnit (f.hom r) → S.arrows f.op},
      ?_, fun r hr => hr _ _ (IsLocalization.Away.algebraMap_isUnit r)⟩
    rw [iSup_subtype', PrimeSpectrum.iSup_basicOpen_eq_top_iff, Subtype.range_coe]
    exact h
  · rintro ⟨s, hs, hS⟩
    rw [iSup_subtype', PrimeSpectrum.iSup_basicOpen_eq_top_iff, Subtype.range_coe] at hs
    refine eq_top_iff.mpr (hs.ge.trans (Ideal.span_mono fun r hr T f hf => ?_))
    let g : CommAlgCat.of k (Localization.Away r) ⟶ T :=
      CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom r hf)
    have hfac : basicOpenMap R.unop r ≫ g = f := by
      ext x
      exact IsLocalization.Away.lift_eq r hf x
    rw [← hfac, op_comp]
    exact S.downward_closed (hS r hr) _

/-- The empty sieve covers `R` exactly when `Spec R` is empty. -/
theorem bot_mem_iff (R : CommAlgCat.{v} k) :
    (⊥ : Sieve (op R)) ∈ zariskiTopology k (op R) ↔ Subsingleton R := by
  rw [mem_iff_iSup_basicOpen]
  constructor
  · rintro ⟨s, hs, hS⟩
    obtain rfl : s = ∅ := Set.eq_empty_of_forall_notMem fun r hr => hS r hr
    simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot] at hs
    by_contra hR
    rw [not_subsingleton_iff_nontrivial] at hR
    exact absurd (hs ▸ trivial : Classical.arbitrary (PrimeSpectrum R) ∈
      (⊥ : TopologicalSpace.Opens (PrimeSpectrum R))) id
  · intro h
    refine ⟨∅, ?_, fun r hr => hr.elim⟩
    ext p
    exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim

/-- The basic opens of two coprime elements cover. -/
theorem mem_of_isCoprime {R : CommAlgCat.{v} k} {r s : R} (h : IsCoprime r s) {S : Sieve (op R)}
    (hr : S.arrows (basicOpenMap R r).op) (hs : S.arrows (basicOpenMap R s).op) :
    S ∈ zariskiTopology k (op R) := by
  refine mem_iff_iSup_basicOpen.2 ⟨{r, s}, ?_, ?_⟩
  · rw [iSup_subtype', PrimeSpectrum.iSup_basicOpen_eq_top_iff, Subtype.range_coe,
      Ideal.span_insert]
    exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff r s).2 h)
  · rintro _ (rfl | rfl)
    exacts [hr, hs]

/-- A basic open alone covers only when its element is a unit. -/
theorem generate_singleton_mem_iff (R : CommAlgCat.{v} k) (r : R) :
    Sieve.generate (Presieve.singleton (basicOpenMap R r).op) ∈ zariskiTopology k (op R) ↔
      IsUnit r := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨m, hm, hrm⟩ := Ideal.exists_le_maximal _
      (mt Ideal.span_singleton_eq_top.mp hr : Ideal.span {r} ≠ ⊤)
    rw [Ideal.span_le, Set.singleton_subset_iff] at hrm
    refine hm.ne_top (eq_top_iff.mpr (h.ge.trans (Ideal.span_le.mpr fun x hx => ?_)))
    by_contra hxm
    have hu := hx (CommAlgCat.of k (Localization.Away x))
      (basicOpenMap R x) (IsLocalization.Away.algebraMap_isUnit x)
    obtain ⟨_, g, _, ⟨⟩, hg⟩ := hu
    have hru : IsUnit (algebraMap R (Localization.Away x) r) := by
      have := congrArg Quiver.Hom.unop hg
      change basicOpenMap R r ≫ g.unop = basicOpenMap R x at this
      have h2 := congrArg (fun f => f.hom r) this
      change g.unop.hom (algebraMap R _ r) = algebraMap R _ r at h2
      exact h2 ▸ (IsLocalization.Away.algebraMap_isUnit r).map g.unop.hom
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff x).mp hru
    exact hxm (hm.isPrime.mem_of_pow_mem n (Ideal.mem_of_dvd m hn hrm))
  · intro hr
    exact mem_iff_iSup_basicOpen.mpr ⟨{r}, by
      rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff']
      exact Ideal.span_singleton_eq_top.mpr hr, fun x hx => by
      obtain rfl : x = r := hx
      exact Sieve.le_generate _ _ _ (Presieve.singleton.mk)⟩

/-- Covers of affine schemes are covers in the big Zariski site of all schemes. -/
theorem functorPushforward_mem {R : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve R}
    (hS : S ∈ zariskiTopology k R) :
    S.functorPushforward ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).op ⋙ Scheme.Spec) ∈
      Scheme.zariskiTopology (Spec (CommRingCat.of R.unop)) := by
  obtain ⟨s, hs, hsS⟩ := mem_iff_iSup_basicOpen.mp hS
  rw [iSup_subtype', PrimeSpectrum.iSup_basicOpen_eq_top_iff, Subtype.range_coe] at hs
  let 𝒰 := Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of R.unop)
    (fun r : s => (r : R.unop)) (by rwa [Subtype.range_coe])
  refine GrothendieckTopology.superset_covering _ ?_ 𝒰.openCover.mem_grothendieckTopology
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟨r, hr⟩⟩
  exact ⟨_, (basicOpenMap R.unop r).op, 𝟙 _, hsS r hr, by simp; rfl⟩

/-- The covers are those of the big Zariski site of schemes. -/
theorem mem_iff_functorPushforward_mem {R : (CommAlgCat.{u} k)ᵒᵖ} {S : Sieve R} :
    S ∈ zariskiTopology k R ↔
      S.functorPushforward ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).op ⋙ Scheme.Spec) ∈
        Scheme.zariskiTopology (Spec (CommRingCat.of R.unop)) := by
  refine ⟨functorPushforward_mem, fun h => ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := Scheme.mem_grothendieckTopology_iff.1 h
  refine not_not.1 fun hne => ?_
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
  let y : Spec (CommRingCat.of R.unop) := (⟨Q, hQ.isPrime⟩ : PrimeSpectrum R.unop)
  let i := 𝒰.idx y
  have hi : y ∈ Set.range (𝒰.f i) := 𝒰.covers y
  have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hi
      (𝒰.f i).isOpenEmbedding.isOpen_range
  refine hr (hle (Ideal.subset_span fun T f hf => ?_))
  obtain ⟨Z, g, h, hg, hfac⟩ := h𝒰 _ _ (.mk i)
  have hrange : Set.range (Spec.map (CommRingCat.ofHom f.hom.toRingHom)) ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨P, rfl⟩
    exact hsub fun hP => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hP hf)
  let φ : CommRingCat.of Z.unop ⟶ CommRingCat.of T :=
    Spec.preimage (IsOpenImmersion.lift (𝒰.f i) _ hrange ≫ h)
  have hφ : CommRingCat.ofHom g.unop.hom.toRingHom ≫ φ = CommRingCat.ofHom f.hom.toRingHom := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc]
    exact (congrArg (IsOpenImmersion.lift (𝒰.f i) _ hrange ≫ ·) hfac.symm).trans
      (IsOpenImmersion.lift_fac _ _ _)
  have hφ' (x : R.unop) : φ.hom (g.unop.hom x) = f.hom x :=
    congrArg (fun ψ : CommRingCat.of R.unop ⟶ CommRingCat.of T => ψ.hom x) hφ
  let φ' : Z.unop ⟶ T := CommAlgCat.ofHom { φ.hom with
    commutes' := fun c => (congrArg φ.hom (g.unop.hom.commutes c)).symm.trans
      ((hφ' (algebraMap k R.unop c)).trans (f.hom.commutes c)) }
  have : g.unop ≫ φ' = f := CommAlgCat.hom_ext (AlgHom.ext hφ')
  rw [← this]
  exact S.downward_closed hg φ'.op

/-- The points of a scheme over `k` form a sheaf. -/
theorem isSheaf_schemePoints (X : Over (Spec (CommRingCat.of k))) :
    Presheaf.IsSheaf (zariskiTopology k) (unopUnop _ ⋙
      (Scheme.schemePoints (CommRingCat.of k)).obj X ⋙ uliftFunctor.{u + 1, u}) :=
  FurtherTheory.QuasiSmooth.isSheaf_schemePoints X

/-- As a sheaf, a quasi-compact quasi-separated scheme over `k` is the coequaliser of two maps of
affine schemes. -/
theorem exists_affine_coequalizer (X : Over (Spec (CommRingCat.of k))) [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] :
    ∃ (A B : CommAlgCat.{u} k) (p q : A ⟶ B) (π : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X),
      (algSpec (CommRingCat.of k)).map p.op ≫ π = (algSpec (CommRingCat.of k)).map q.op ≫ π ∧
      ∀ F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1), Presheaf.IsSheaf (zariskiTopology k) F →
        ∀ s : F.obj (op (op A)), F.map p.op.op s = F.map q.op.op s →
          ∃! φ : unopUnop _ ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X ⋙
              uliftFunctor.{u + 1, u} ⟶ F, φ.app (op (op A)) (ULift.up π) = s := by
  obtain ⟨A, B, p, q, π, h, ⟨hπ⟩⟩ := exists_isColimit_pointSheaf X
  refine ⟨A, B, p, q, π, h, fun F hF s hs => ?_⟩
  let G := algSpec (CommRingCat.of k)
  let e := algSpec.fullyFaithful (R := CommRingCat.of k)
  have he {T : (CommAlgCat.{u} k)ᵒᵖ} {a : T ⟶ op A} {x : G.obj T ⟶ G.obj (op A)}
      (hx : x = G.map a) : F.map (e.preimage x).op s = F.map a.op s := by
    rw [hx, e.preimage_map]
  let ψ : (pointSheaf k).obj (G.obj (op A)) ⟶ ⟨F, hF⟩ :=
    ⟨{ app := fun T => ↾fun x => F.map (e.preimage (ULift.down x)).op s
       naturality := fun T T' f => by
        ext ⟨x⟩
        obtain ⟨a, rfl⟩ := e.map_surjective x
        refine (he (G.map_comp f.unop a).symm).trans ((F.map_comp_apply a.op f s).trans ?_)
        exact congrArg (F.map f) (he rfl).symm }⟩
  have hs' : (pointSheaf k).map (G.map p.op) ≫ ψ = (pointSheaf k).map (G.map q.op) ≫ ψ := by
    ext T ⟨x⟩
    obtain ⟨b, rfl⟩ := e.map_surjective x
    refine (he (G.map_comp b p.op).symm).trans (Eq.trans ?_ (he (G.map_comp b q.op).symm).symm)
    exact (F.map_comp_apply p.op.op b.op s).trans ((congrArg (F.map b.op) hs).trans
      (F.map_comp_apply q.op.op b.op s).symm)
  have key (φ : (pointSheaf k).obj X ⟶ ⟨F, hF⟩) :
      (pointSheaf k).map π ≫ φ = ψ ↔ φ.hom.app (op (op A)) (ULift.up π) = s := by
    let y : ((pointSheaf k).obj X).obj.obj (op (op A)) := ⟨π⟩
    constructor
    · intro h'
      let i : ((pointSheaf k).obj (G.obj (op A))).obj.obj (op (op A)) := ⟨𝟙 _⟩
      have h₁ : φ.hom.app _ (((pointSheaf k).map π).hom.app _ i) = F.map (e.preimage (𝟙 _)).op s :=
        congrArg (fun α : (pointSheaf k).obj (G.obj (op A)) ⟶ ⟨F, hF⟩ => α.hom.app _ i) h'
      rw [he (G.map_id _).symm, op_id, F.map_id] at h₁
      exact (congrArg (φ.hom.app _) (ULift.ext y _ (Category.id_comp π).symm)).trans h₁
    · rintro rfl
      ext T ⟨x⟩
      obtain ⟨a, rfl⟩ := e.map_surjective x
      exact (NatTrans.naturality_apply φ.hom a.op y).trans (he rfl).symm
  obtain ⟨φ, hφ, hu⟩ := Cofork.IsColimit.existsUnique
    (isColimitMapCoconeCoforkEquiv (pointSheaf k) h hπ) ψ hs'
  exact ⟨φ.hom, (key φ).1 hφ, fun φ' h' => congrArg (·.hom) (hu ⟨φ'⟩ ((key ⟨φ'⟩).2 h'))⟩

end DerivedGeometry.ZariskiTopologySanity
