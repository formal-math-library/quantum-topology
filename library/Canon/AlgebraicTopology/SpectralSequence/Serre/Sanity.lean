import Canon.AlgebraicTopology.SpectralSequence.Serre
import Canon.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

open CategoryTheory Limits Set Topology AlgebraicTopology

open scoped DirectSum

noncomputable section

universe u

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- An empty space is totally disconnected. -/
lemma totallyDisconnected_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    TotallyDisconnectedSpace X :=
  ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩

/-- `∐` over an empty index is zero. -/
lemma isZero_sigma_of_isEmpty (X : Type u) [IsEmpty X] :
    IsZero (∐ fun _ : X => M) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun x => isEmptyElim x)

/-- The singular homology of an empty space vanishes. -/
lemma isZero_singularHomology_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj X) := by
  have := totallyDisconnected_of_isEmpty X
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (isZero_sigma_of_isEmpty M X).of_iso
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace _ M X)
  · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n M X (by omega)

/-- The `ℤ`-graded singular chains of an empty space vanish in every degree. -/
lemma isZero_singularChainsInt_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (n : ℤ) :
    IsZero (((TopCat.singularChainsInt M).obj X).X n) := by
  have := totallyDisconnected_of_isEmpty X
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine IsZero.of_iso ?_ (HomologicalComplex.extendXIso _ _ rfl)
    exact (isZero_sigma_of_isEmpty M X).of_iso ((HomologicalComplex.eval _ _ i).mapIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace _ M X))
  · exact HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
      have : ((i : ℕ) : ℤ) = n := h
      omega

/-- The one-point space as a CW complex with a single 0-cell. -/
instance : CWSpace PUnit.{u + 1} where
  toT2Space := inferInstance
  toCWComplex := CWComplex.ofDiscreteTopology

/-- Over the one-point base (a single 0-cell) `F_pE = f⁻¹(B^p) = E` for every `p ≥ 0`:
`B^0` is already the whole point. -/
theorem skeletalPreimage_punit {E : Type u} [TopologicalSpace E] (f : C(E, PUnit.{u + 1}))
    (p : ℤ) (hp : 0 ≤ p) (e : E) : e ∈ CWSpace.skeletalPreimage f p := by
  have hx : f e ∈ (univ : Set PUnit.{u + 1}) := mem_univ _
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set PUnit.{u + 1}))] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨m, j, hj⟩ := hx
  cases m with
  | zero =>
    refine RelCWComplex.skeletonLT_mono (C := (univ : Set PUnit.{u + 1})) ?_
      (CWComplex.mem_skeleton_iff.2 ⟨0, le_rfl, j, hj⟩)
    norm_cast; omega
  | succ m => exact PEmpty.elim j

namespace Topology.CWSpace

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWSpace B]

/-- `F_{-1}C_*(E) = 0`: `B^{-1} = ∅`, so `F_{-1}E = f⁻¹(∅)` is empty. -/
theorem serreFiltration_piece_neg_one (f : C(E, B)) (n : ℤ) :
    (serreFiltration M f).piece (-1) n = ⊥ := by
  have : IsEmpty (skeletalPreimage f (-1)) := ⟨fun x => by
    simpa [skeletalPreimage, CWComplex.skeletonLT_zero_eq_empty] using x.2⟩
  have hZ := isZero_singularChainsInt_of_isEmpty M (TopCat.of (skeletalPreimage f (-1))) n
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [hZ.eq_of_src (((TopCat.singularChainsInt M).map _).f n) 0]
  rfl

/-- If `F_pE = E` (for instance `B^p = B`), then `F_pC_*(E) = C_*(E)`. -/
theorem serreFiltration_piece_eq_top (f : C(E, B)) (p n : ℤ)
    (hp : ∀ e, e ∈ skeletalPreimage f p) : (serreFiltration M f).piece p n = ⊤ := by
  refine eq_top_iff.2 fun y _ => ⟨(((TopCat.singularChainsInt M).map
    (TopCat.ofHom ⟨fun e => ⟨e, hp e⟩, continuous_id.subtype_mk _⟩)).f n).hom y, ?_⟩
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
  change (((TopCat.singularChainsInt M).map (𝟙 (TopCat.of E))).f n).hom y = y
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- `E¹_{p,q} = H_{p+q}(F_pE, F_{p-1}E) = 0` for `p = -1`: the `E`-term of the Serre exact couple
has no component in filtration `-1`. -/
theorem serreExactCouple_E_neg_one (f : C(E, B)) (x : (serreExactCouple M f).E) (n : ℤ) :
    (show ⨁ z : ℤ × ℤ, ((serreFiltration M f).gr z.1).homology z.2 from x) (-1, n) = 0 := by
  have hX : Subsingleton (((serreFiltration M f).gr (-1)).X n) := by
    have : Subsingleton ((serreFiltration M f).piece (-1) n) := by
      rw [serreFiltration_piece_neg_one]; infer_instance
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    rw [Subsingleton.elim a b]
  have hH := ShortComplex.isZero_homology_of_isZero_X₂ (((serreFiltration M f).gr (-1)).sc n)
    ((ModuleCat.isZero_iff_subsingleton).2 hX)
  exact @Subsingleton.elim _ ((ModuleCat.isZero_iff_subsingleton).1 hH) _ _

/-- `F_pH_n(E) = 0` for `p < 0`, as `F_pE = ∅`. -/
theorem skeletalHomologyPiece_eq_bot (f : C(E, B)) (p : ℤ) (hp : p < 0) (n : ℕ) :
    skeletalHomologyPiece M f p n = ⊥ := by
  have : IsEmpty (skeletalPreimage f p) := ⟨fun x => by
    have h := x.2
    simp only [skeletalPreimage, show (p + 1).toNat = 0 by omega, Nat.cast_zero,
      CWComplex.skeletonLT_zero_eq_empty, preimage_empty] at h
    exact h⟩
  have hZ := isZero_singularHomology_of_isEmpty M (TopCat.of (skeletalPreimage f p)) n
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [hZ.eq_of_src (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map _) 0]
  rfl

/-- If `F_pE = E`, then `F_pH_n(E) = H_n(E)`. -/
theorem skeletalHomologyPiece_eq_top (f : C(E, B)) (p : ℤ) (n : ℕ)
    (hp : ∀ e, e ∈ skeletalPreimage f p) : skeletalHomologyPiece M f p n = ⊤ := by
  refine eq_top_iff.2 fun y _ => ⟨(((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
    (TopCat.ofHom ⟨fun e => ⟨e, hp e⟩, continuous_id.subtype_mk _⟩)).hom y, ?_⟩
  rw [← ModuleCat.comp_apply, ← Functor.map_comp]
  change (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map (𝟙 (TopCat.of E))).hom y = y
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Agreement (row 3 reuse): `skeletalHomologyPiece` is the `R`-linear refinement of the existing
`Topology.CWSpace.skeletalFiltration` for `G_m = H_m(−; M)` (as abelian groups): an element of
`H_n(E; M)` lies in `F_pH_n(E)` iff it lies in `(skeletalFiltration G f).piece p n`. -/
theorem skeletalHomologyPiece_agree (f : C(E, B)) (p : ℤ) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).obj (TopCat.of E)) :
    x ∈ skeletalHomologyPiece M f p n ↔
      (show ((singularHomologyFunctor (ModuleCat.{u} R) (n : ℤ).toNat).obj M ⋙
          forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj (TopCat.of E) from x) ∈
        (skeletalFiltration (fun m : ℤ =>
          (singularHomologyFunctor (ModuleCat.{u} R) m.toNat).obj M ⋙
            forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) f).piece p n :=
  Iff.rfl

/-- In degree `0` the edge map `H_0(E) → E^∞_{0,0}` is injective: `F_{-1}H_0(E) = 0`. -/
theorem edgeToEInfty_zero_injective (f : C(E, B)) : Function.Injective (edgeToEInfty M f 0) := by
  rw [← LinearMap.ker_eq_bot, edgeToEInfty, Submodule.ker_mkQ]
  exact skeletalHomologyPiece_eq_bot M f _ (by norm_num) 0

/-- The edge map `H_n(E) → E^∞_{n,0}` is surjective. -/
theorem edgeToEInfty_surjective (f : C(E, B)) (n : ℕ) :
    Function.Surjective (edgeToEInfty M f n) :=
  Submodule.mkQ_surjective _

/-- The kernel of the edge map `H_n(E) → E^∞_{n,0}` is `F_{n-1,1} = F_{n-1}H_n(E)`. -/
theorem ker_edgeToEInfty (f : C(E, B)) (n : ℕ) :
    LinearMap.ker (edgeToEInfty M f n) = skeletalHomologyPiece M f ((n : ℤ) - 1) n :=
  Submodule.ker_mkQ _

/-- Over the one-point base, `E^∞_{n,0} = H_n(pt; H_0F) = 0` for `n ≥ 1`: the edge map vanishes. -/
theorem edgeToEInfty_punit_eq_zero {E : Type u} [TopologicalSpace E] (f : C(E, PUnit.{u + 1}))
    (n : ℕ) (hn : 1 ≤ n) : edgeToEInfty M f n = 0 := by
  have h := skeletalHomologyPiece_eq_top M f ((n : ℤ) - 1) n
    (skeletalPreimage_punit f _ (by omega))
  refine LinearMap.ext fun x => ?_
  rw [edgeToEInfty, Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, h]
  trivial

/-- For `f = id_B` (the fibre is a point, `E = B`) the base edge homomorphism is the
identification `H_n(B) → E^∞_{n,0} = H_n(B)/F_{n-1}H_n(B)` itself. -/
theorem baseEdge_id (n : ℕ) :
    baseEdge M (ContinuousMap.id B) n = (skeletalHomologyPiece M (ContinuousMap.id B) _ n).mkQ := by
  refine LinearMap.ext fun x => ?_
  rw [baseEdge, LinearMap.comp_apply, edgeToEInfty, Submodule.mkQ_apply, Submodule.mapQ_apply]
  change Submodule.Quotient.mk ((((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
    (𝟙 (TopCat.of B))).hom x) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Over the one-point base the base edge homomorphism vanishes in degrees `n ≥ 1`
(`E^∞_{n,0}(id_{pt}) = H_n(pt) = 0`). -/
theorem baseEdge_punit_eq_zero {E : Type u} [TopologicalSpace E] (f : C(E, PUnit.{u + 1}))
    (n : ℕ) (hn : 1 ≤ n) : baseEdge M f n = 0 := by
  have h := skeletalHomologyPiece_eq_top M (ContinuousMap.id PUnit.{u + 1}) ((n : ℤ) - 1) n
    (skeletalPreimage_punit _ _ (by omega))
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (baseEdge M f n x)
  rw [← hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h]
  trivial

/-- For `f` constant at a `0`-cell `b` and `n ≥ 1` the base edge homomorphism vanishes: `f_*`
factors through `H_n(B^{n-1})`, as `b ∈ B^0 ⊆ B^{n-1}`. The target `H_n(B)/F_{n-1}H_n(B)` is not
zero in general. -/
theorem baseEdge_const_eq_zero (f : C(E, B)) (b : B)
    (hb : b ∈ skeletalPreimage (ContinuousMap.id B) 0) (hf : ∀ e, f e = b) (n : ℕ)
    (hn : 1 ≤ n) : baseEdge M f n = 0 := by
  have hs : skeletalPreimage (ContinuousMap.id B) 0 ⊆
      skeletalPreimage (ContinuousMap.id B) ((n : ℤ) - 1) :=
    preimage_mono (RelCWComplex.skeletonLT_mono (by norm_cast; omega))
  have hfe : ∀ e, f e ∈ skeletalPreimage (ContinuousMap.id B) ((n : ℤ) - 1) := fun e => by
    rw [hf e]; exact hs hb
  let g : TopCat.of E ⟶ TopCat.of (skeletalPreimage (ContinuousMap.id B) ((n : ℤ) - 1)) :=
    TopCat.ofHom ⟨fun e => ⟨f e, hfe e⟩, f.continuous.subtype_mk hfe⟩
  refine LinearMap.ext fun x => ?_
  rw [baseEdge, LinearMap.comp_apply, edgeToEInfty, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨(((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map g).hom x, ?_⟩
  rw [← ModuleCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The fibre edge homomorphism lands in `F_{0,n} = im(H_n(F_0E) → H_n(E)) ≅ E^∞_{0,n}`. -/
theorem fibreEdge_range_le (f : C(E, B)) (b : B) (hb : f ⁻¹' {b} ⊆ skeletalPreimage f 0)
    (n : ℕ) : LinearMap.range (fibreEdge M f b hb n).hom ≤ skeletalHomologyPiece M f 0 n := by
  rintro _ ⟨y, rfl⟩
  exact ⟨_, rfl⟩

/-- Over a base whose only fibre is `F = E` (`f` constant at `b`), the fibre edge homomorphism is an
isomorphism `H_n(F) ≅ H_n(E)`. -/
theorem fibreEdge_isIso_of_const (f : C(E, B)) (b : B) (hb : f ⁻¹' {b} ⊆ skeletalPreimage f 0)
    (hF : ∀ e, f e = b) (n : ℕ) : IsIso (fibreEdge M f b hb n) := by
  let g : TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have : IsIso g := ⟨⟨TopCat.ofHom ⟨fun e => ⟨e, hF e⟩, continuous_id.subtype_mk _⟩, rfl, rfl⟩⟩
  have h : fibreEdge M f b hb n = ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map g := by
    rw [fibreEdge, ← Functor.map_comp]
    rfl
  rw [h]
  infer_instance

/-- If the fibre inclusion `F ↪ E` has a retraction `r`, the fibre edge homomorphism is a (split)
mono `H_n(F) ↪ H_n(E)` (false for the zero map whenever `H_n(F) ≠ 0`). -/
theorem fibreEdge_mono_of_retraction (f : C(E, B)) (b : B)
    (hb : f ⁻¹' {b} ⊆ skeletalPreimage f 0) (n : ℕ) (r : C(E, f ⁻¹' {b}))
    (hr : ∀ x : f ⁻¹' {b}, r x = x) : Mono (fibreEdge M f b hb n) := by
  let g : TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have h : fibreEdge M f b hb n = ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map g := by
    rw [fibreEdge, ← Functor.map_comp]
    rfl
  have hgr : g ≫ TopCat.ofHom r = 𝟙 _ := by
    ext x
    exact congrArg Subtype.val (hr x)
  rw [h]
  exact SplitMono.mono ⟨((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
    (TopCat.ofHom r), by rw [← Functor.map_comp, hgr, CategoryTheory.Functor.map_id]⟩

end Topology.CWSpace

namespace ContinuousMap

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (f : C(E, B)) (b : B)

/-- `∂ ∘ j_* = 0` and `i_* ∘ ∂ = 0` in the long exact sequence of the pair `(X, A)`. -/
lemma relSingularBoundary_exact (X : TopCat.{u}) (A : Set X) (k : ℕ) :
    HomologicalComplex.homologyMap (cokernel.π (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of A ⟶ X))) (k + 1) ≫ TopCat.relSingularBoundary M X A k = 0 ∧
    TopCat.relSingularBoundary M X A k ≫
      HomologicalComplex.homologyMap (((singularChainComplexFunctor
        (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of A ⟶ X)) k = 0 := by
  have : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have hS : (ShortComplex.mk _ _ (cokernel.condition (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of A ⟶ X)))).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  exact ⟨hS.comp_δ (k + 1) k rfl, hS.δ_comp (k + 1) k rfl⟩

/-- Exactness at `H_k(A)`, `im ∂ = ker(i_* : H_k(A) → H_k(X))`. -/
lemma range_relSingularBoundary (X : TopCat.{u}) (A : Set X) (k : ℕ) :
    LinearMap.range (TopCat.relSingularBoundary M X A k).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (((singularChainComplexFunctor
        (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of A ⟶ X)) k).hom := by
  have : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have hS : (ShortComplex.mk _ _ (cokernel.condition (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of A ⟶ X)))).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  exact (hS.homology_exact₁ (k + 1) k rfl).moduleCat_range_eq_ker

/-- Agreement (both sources): May–Ponto's `τ` relates `f_*y` to `∂y`, and Davis–Kirk's `τ` sends
`f_*y` to the class of `∂y`, for every `y ∈ H_{k+1}(E, F)`. -/
theorem transgression_agree (k : ℕ) (y) :
    ((HomologicalComplex.homologyMap (f.relSingularChainsMap M b) (k + 1)).hom y,
      (TopCat.relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).hom y) ∈
        f.transgressionRel M b k ∧
    f.transgression M b k ⟨_, LinearMap.mem_range_self _ y⟩ =
      Submodule.Quotient.mk ((TopCat.relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).hom y) := by
  refine ⟨⟨_, ⟨y, rfl⟩, rfl⟩, ?_⟩
  rw [transgression, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- May–Ponto: `σ^*` is defined on `ker i_*`, i.e. every value of `τ` is killed by
`i_* : H_k(F) → H_k(E)`. -/
theorem transgressionRel_snd_mem_ker (k : ℕ) (xz) (h : xz ∈ f.transgressionRel M b k) :
    (HomologicalComplex.homologyMap (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E)) k).hom xz.2 = 0 := by
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := h
  change (TopCat.relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k ≫
    HomologicalComplex.homologyMap _ k).hom y = 0
  rw [(relSingularBoundary_exact M (TopCat.of E) (f ⁻¹' {b}) k).2]
  rfl

/-- May–Ponto: `σ^*` is defined exactly on `ker i_*`, i.e. `dom σ^* = ker(i_* : H_k(F) → H_k(E))`
(exactness at `H_k(F)`; false for the zero connecting map). -/
theorem ker_inclusion_eq_dom_suspensionRel (k : ℕ) :
    LinearMap.ker (HomologicalComplex.homologyMap (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E)) k).hom =
      (f.suspensionRel M b k).map (LinearMap.fst R _ _) := by
  refine (range_relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).symm.trans ?_
  rw [suspensionRel, ← LinearMap.range_comp, LinearMap.fst_prod]

/-- Degenerate case: for `f = id_B` the fibre `{b}` is a retract of `E = B`, so `i_*` is injective
and every value of the transgression relation `τ` is `0`. -/
theorem transgressionRel_id_snd_eq_zero (k : ℕ) (xz)
    (h : xz ∈ (ContinuousMap.id B).transgressionRel M b k) : xz.2 = 0 := by
  have h0 := transgressionRel_snd_mem_ker M (ContinuousMap.id B) b k xz h
  let r : TopCat.of B ⟶ TopCat.of (ContinuousMap.id B ⁻¹' {b}) :=
    TopCat.ofHom ⟨fun _ => ⟨b, Set.mem_singleton b⟩, continuous_const⟩
  have hr : (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (ContinuousMap.id B ⁻¹' {b}) ⟶ TopCat.of B) ≫ r = 𝟙 _ := by
    ext x
    exact x.2.symm
  have := congrArg (HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map r) k).hom h0
  rwa [map_zero, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    ← Functor.map_comp, hr, CategoryTheory.Functor.map_id,
    HomologicalComplex.homologyMap_id] at this

/-- Agreement of the two transgressions as relations: for `x ∈ im f_*`, Davis–Kirk's `τ x` is the
class of `z` exactly when May–Ponto's `τ` relates `x` to `z`. -/
theorem transgression_eq_mk_iff (k : ℕ) (x) (z) :
    f.transgression M b k x = Submodule.Quotient.mk z ↔
      ((x : ((TopCat.relSingularChains M (TopCat.of B) {b}).homology (k + 1) : Type u)), z) ∈
        f.transgressionRel M b k := by
  obtain ⟨_, y, rfl⟩ := x
  rw [(transgression_agree M f b k y).2, Submodule.Quotient.eq]
  constructor
  · rintro ⟨w, hw, hwz⟩
    refine ⟨_, ⟨y - w, rfl⟩, ?_⟩
    replace hw := LinearMap.mem_ker.1 hw
    simp only [LinearEquiv.coe_coe, LinearEquiv.prodComm_apply, LinearMap.prod_apply,
      Function.prod_apply, Prod.swap_prod_mk, map_sub, hw, hwz, Prod.mk_sub_mk, sub_zero,
      sub_sub_cancel]
  · rintro ⟨_, ⟨y', rfl⟩, hxz⟩
    simp only [LinearEquiv.coe_coe, LinearEquiv.prodComm_apply, LinearMap.prod_apply,
      Function.prod_apply, Prod.swap_prod_mk, Prod.mk.injEq] at hxz
    refine ⟨y - y', LinearMap.mem_ker.2 ?_, ?_⟩
    · rw [map_sub, hxz.1, sub_self]
    · rw [map_sub, hxz.2]

/-- Every `z ∈ ker i_*` is, modulo `∂(ker f_*)`, a value of Davis–Kirk's `τ` (exactness at
`H_k(F)`; false for the zero connecting map). -/
theorem exists_transgression_eq_mk (k : ℕ) (z)
    (hz : (HomologicalComplex.homologyMap (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E)) k).hom z = 0) :
    ∃ x, f.transgression M b k x = Submodule.Quotient.mk z := by
  obtain ⟨y, rfl⟩ := (range_relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).ge hz
  exact ⟨_, (transgression_agree M f b k y).2⟩

/-- Degenerate case: for `f = id_B` (fibre `{b}` a retract) Davis–Kirk's transgression is zero. -/
theorem transgression_id_eq_zero (k : ℕ) : (ContinuousMap.id B).transgression M b k = 0 := by
  ext ⟨_, y, rfl⟩
  have h := transgressionRel_id_snd_eq_zero M b k _ (transgression_agree M _ b k y).1
  dsimp only at h
  rw [(transgression_agree M _ b k y).2, LinearMap.zero_apply, h, Submodule.Quotient.mk_zero]

/-- Davis–Kirk: the transgression vanishes on `f_*(j_* H_{k+1}(E))` (as `∂ j_* = 0`). -/
theorem transgression_map_j (k : ℕ) (z)
    (y : ((TopCat.relSingularChains M (TopCat.of E) (f ⁻¹' {b})).homology (k + 1) : Type u))
    (hy : (HomologicalComplex.homologyMap (cokernel.π (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E))) (k + 1)).hom z = y) :
    f.transgression M b k ⟨_, LinearMap.mem_range_self _ y⟩ = 0 := by
  rw [transgression, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.mapQ_apply,
    Submodule.Quotient.mk_eq_zero, ← hy]
  change (HomologicalComplex.homologyMap (cokernel.π (((singularChainComplexFunctor
      (ModuleCat.{u} R)).obj M).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (f ⁻¹' {b}) ⟶ TopCat.of E))) (k + 1) ≫
    TopCat.relSingularBoundary M (TopCat.of E) (f ⁻¹' {b}) k).hom z ∈ _
  rw [(relSingularBoundary_exact M (TopCat.of E) (f ⁻¹' {b}) k).1, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  exact zero_mem _

end ContinuousMap

namespace TopCat

/-- The one-point space is homologically of finite type: `H_0 = ℤ`, `H_i = 0` for `i > 0`. -/
theorem isHomologicallyOfFiniteType_punit : IsHomologicallyOfFiniteType (TopCat.of PUnit.{1}) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : PathConnectedSpace (TopCat.of PUnit.{1}) :=
      ⟨⟨PUnit.unit⟩, fun x y => ⟨by rw [Subsingleton.elim x y]⟩⟩
    have : Module.Finite ℤ (ULift.{0} ℤ) := Module.Finite.equiv ULift.moduleEquiv.symm
    exact Module.Finite.equiv (asIso (TopCat.singularHomology₀ε (TopCat.of PUnit.{1})
      (ModuleCat.of ℤ (ULift.{0} ℤ)))).symm.toLinearEquiv
  · have := (ModuleCat.isZero_iff_subsingleton).1
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) i
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of PUnit.{1}) (by omega))
    infer_instance

/-- Degenerate: the empty space is homologically of finite type (every `H_i` vanishes). -/
theorem isHomologicallyOfFiniteType_empty : IsHomologicallyOfFiniteType (TopCat.of PEmpty.{1}) := by
  intro i
  have := (ModuleCat.isZero_iff_subsingleton).1
    (isZero_singularHomology_of_isEmpty (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of PEmpty.{1}) i)
  infer_instance

/-- Non-instance: the discrete space `ℕ` is not homologically of finite type, since
`H_0(ℕ) ≅ ⨁_ℕ ℤ` is not finitely generated. -/
theorem not_isHomologicallyOfFiniteType_nat : ¬ IsHomologicallyOfFiniteType (TopCat.of ℕ) := by
  intro h
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  have := h 0
  let S : ModuleCat.{0} ℤ := ∐ fun _ : ℕ => A
  have : Module.Finite ℤ S := Module.Finite.equiv
    (singularHomologyFunctorZeroOfTotallyDisconnectedSpace _ A (TopCat.of ℕ)).toLinearEquiv
  let v : ℕ → S := fun m => (Sigma.ι (fun _ : ℕ => A) m).hom ⟨1⟩
  have hv : LinearIndependent ℤ v := by
    refine linearIndependent_iff'.2 fun s g hg i hi => ?_
    have := congrArg (Sigma.desc fun m : ℕ => if m = i then 𝟙 A else 0).hom hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at this
    · rw [LinearMap.map_smul, ← ModuleCat.comp_apply, Sigma.ι_desc, if_pos rfl] at this
      have h1 := congrArg ULift.down this
      exact (mul_one (g i)).symm.trans h1
    · intro j _ hj
      rw [LinearMap.map_smul, ← ModuleCat.comp_apply, Sigma.ι_desc, if_neg hj]
      simp
    · intro hi'; exact absurd hi hi'
  have := hv.finite_of_isNoetherian
  exact not_finite ℕ

end TopCat

