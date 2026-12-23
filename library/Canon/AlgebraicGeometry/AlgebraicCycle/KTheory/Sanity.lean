import Canon.AlgebraicGeometry.AlgebraicCycle.KTheory
import Canon.CategoryTheory.Abelian.GrothendieckClass
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

universe u

open CategoryTheory Limits TopologicalSpace Order Polynomial Opposite

noncomputable section

namespace AlgebraicGeometry.KTheorySanity

/-- Dimension is additive on short exact sequences of `ℚ`-modules whose middle term is
finite-dimensional. -/
theorem finrank_shortExact (S : ShortComplex (ModuleCat.{0} ℚ)) (hS : S.ShortExact)
    [Module.Finite ℚ S.X₂] :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  have h := LinearMap.finrank_range_add_finrank_ker S.g.hom
  rw [LinearMap.range_eq_top.2 hS.moduleCat_surjective_g, finrank_top,
    ← hS.exact.moduleCat_range_eq_ker, LinearMap.finrank_range_of_inj hS.moduleCat_injective_f] at h
  omega

/-- If the counit of `L ⊣ G` is an isomorphism and `F (L (G g))` is an epimorphism, so is `F g`. -/
theorem epi_map_of_isIso_counit {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    {L : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adj : L ⊣ G) [IsIso adj.counit] (F : C₂ ⥤ C₃) {B D : C₂}
    (g : B ⟶ D) (hg : Epi (F.map (L.map (G.map g)))) : Epi (F.map g) := by
  have e : L.map (G.map g) = (adj.counit.app B ≫ g) ≫ inv (adj.counit.app D) := by
    rw [IsIso.eq_comp_inv]
    exact adj.counit.naturality g
  rw [e, F.map_comp, F.map_comp] at hg
  have h2 : Epi (F.map (adj.counit.app B) ≫ F.map g) :=
    (epi_comp_iff_of_isIso _ (F.map (inv (adj.counit.app D)))).1 hg
  exact epi_of_epi (F.map (adj.counit.app B)) _

section Epi

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- An epimorphism of sheaves of modules is an epimorphism of the underlying abelian sheaves. -/
theorem toSheaf_epi {B D : SheafOfModules.{u} R} (g : B ⟶ D) [Epi g] :
    Epi ((SheafOfModules.toSheaf R).map g) := by
  let adj := PresheafOfModules.sheafificationAdjunction (J := J) (𝟙 R.obj)
  let L := PresheafOfModules.sheafification (J := J) (𝟙 R.obj)
  let G := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let φ := G.map g
  have hL : Epi (L.map φ) := by
    have e : L.map φ = (adj.counit.app B ≫ g) ≫ inv (adj.counit.app D) := by
      rw [IsIso.eq_comp_inv]
      exact adj.counit.naturality g
    rw [e]
    infer_instance
  have h1 : IsZero (L.obj (cokernel φ)) :=
    (CokernelCofork.IsColimit.isZero_of_epi (cokernelIsCokernel (L.map φ))).of_iso
      (PreservesCokernel.iso L φ)
  let K := PresheafOfModules.toPresheaf R.obj ⋙ presheafToSheaf J AddCommGrpCat.{u}
  have h2 : IsZero (K.obj (cokernel φ)) := (SheafOfModules.toSheaf R).map_isZero h1
  have hK : Epi (K.map φ) :=
    Preadditive.epi_of_isZero_cokernel _ (h2.of_iso (PreservesCokernel.iso K φ).symm)
  exact epi_map_of_isIso_counit adj (SheafOfModules.toSheaf R) g hK

/-- An epimorphism of sheaves of modules is surjective on sections over an object `Y` all of whose
covering sieves contain `𝟙 Y`. -/
theorem surjective_of_epi {B D : SheafOfModules.{u} R} (g : B ⟶ D) [Epi g] (Y : C)
    (hY : ∀ S ∈ J Y, S (𝟙 Y)) : Function.Surjective (g.val.app (Opposite.op Y)) := by
  have := toSheaf_epi g
  have hs := (Sheaf.isLocallySurjective_iff_epi' (φ := (SheafOfModules.toSheaf R).map g)).2 this
  intro s
  obtain ⟨t, ht⟩ := hY _ (Presheaf.imageSieve_mem J ((SheafOfModules.toSheaf R).map g).hom
    (U := Opposite.op Y) s)
  refine ⟨t, ?_⟩
  exact ht.trans (by erw [CategoryTheory.Functor.map_id]; rfl)

end Epi

/-- The scheme `Spec ℚ`, a single point. -/
abbrev Xq : Scheme.{0} := Spec (.of ℚ)

theorem eq_top_of_mem {U : Xq.Opens} {x : Xq} (hx : x ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun y _ ↦ Subsingleton.elim x y ▸ hx

/-- Every covering sieve of `⊤` on `Spec ℚ` contains `𝟙 ⊤`. -/
theorem id_mem_of_covering (U : Xq.Opens) (hU : U = ⊤) (S : Sieve U)
    (hS : S ∈ Opens.grothendieckTopology Xq U) : S (𝟙 U) := by
  subst hU
  obtain ⟨V, f, hf, hV⟩ := hS default trivial
  obtain rfl := eq_top_of_mem hV
  rwa [Subsingleton.elim f (𝟙 _)] at hf

theorem surjective_app_top {B D : Xq.Modules} (g : B ⟶ D) [hg : Epi g] :
    Function.Surjective (g.app ⊤) :=
  have : Epi (C := SheafOfModules Xq.ringCatSheaf) g := hg
  surjective_of_epi (R := Xq.ringCatSheaf) g ⊤ (id_mem_of_covering ⊤ rfl)

/-- `Γ(Spec ℚ, ⊤) ≅ ℚ` is a field. -/
theorem isField_Γ : IsField Γ(Xq, ⊤) :=
  (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField ℚ)

/-- Sections over `⊤` of a morphism of `𝒪`-modules, as a linear map. -/
def linTop {M N : Xq.Modules} (φ : M ⟶ N) : Γ(M, ⊤) →ₗ[Γ(Xq, ⊤)] Γ(N, ⊤) where
  toFun := φ.app ⊤
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ

theorem finrank_eq_add {K V₁ V₂ V₃ : Type*} [CommRing K] (hK : IsField K) [AddCommGroup V₁]
    [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [Module.Finite K V₂]
    (f : V₁ →ₗ[K] V₂) (g : V₂ →ₗ[K] V₃) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) :
    Module.finrank K V₂ = Module.finrank K V₁ + Module.finrank K V₃ := by
  let _ := hK.toField
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hg, finrank_top, ← hfg, LinearMap.finrank_range_of_inj hf] at h
  omega

/-- Evaluation at `⊤`. -/
abbrev evTop : Xq.Modules ⥤ ModuleCat (Xq.ringCatSheaf.obj.obj (Opposite.op ⊤)) :=
  SheafOfModules.evaluation _ (Opposite.op ⊤)

instance : evTop.Additive := ⟨rfl⟩

instance : PreservesFiniteLimits evTop :=
  inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.evaluation Xq.ringCatSheaf (Opposite.op (⊤ : Xq.Opens))))

/-- A short exact sequence of `𝒪`-modules on `Spec ℚ` is short exact on sections over `⊤`. -/
theorem shortExact_app_top {S : ShortComplex Xq.Modules} (hS : S.ShortExact) :
    Function.Injective (linTop S.f) ∧ Function.Surjective (linTop S.g) ∧
      LinearMap.range (linTop S.f) = LinearMap.ker (linTop S.g) := by
  have hk := KernelFork.mapIsLimit _ hS.fIsKernel evTop
  have hex : (S.map evTop).Exact := ShortComplex.exact_of_f_is_kernel _ hk
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have : Mono S.f := hS.mono_f
  have hm : Mono (evTop.map S.f) := evTop.map_mono S.f
  have : Epi S.g := hS.epi_g
  refine ⟨(ModuleCat.mono_iff_injective (evTop.map S.f)).1 hm, surjective_app_top S.g, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change (S.f ≫ S.g).app ⊤ x = 0
    rw [S.zero]
    rfl
  · intro hy
    exact hex y hy

/-- The top object of the site over `⊤`. -/
abbrev topOver : Over (⊤ : Xq.Opens) := Over.mk (𝟙 ⊤)

/-- Evaluation at the top object of the site over `⊤`. -/
abbrev evOver : SheafOfModules (Xq.ringCatSheaf.over ⊤) ⥤
    ModuleCat ((Xq.ringCatSheaf.over ⊤).obj.obj (Opposite.op topOver)) :=
  SheafOfModules.evaluation _ (Opposite.op topOver)

instance : evOver.Additive :=
  inferInstanceAs (SheafOfModules.forget _ ⋙
    PresheafOfModules.evaluation _ (Opposite.op topOver)).Additive

/-- Sections over `⊤` of a coherent `𝒪`-module on `Spec ℚ` are finite-dimensional. -/
theorem finite_of_generatingSections {M : Xq.Modules} (U : Xq.Opens) (hU : U = ⊤)
    (G : (M.over U).GeneratingSections) (hG : Finite G.I) :
    Module.Finite Γ(Xq, ⊤) Γ(M, ⊤) := by
  subst hU
  have hT : ∀ S ∈ (Opens.grothendieckTopology Xq).over ⊤ topOver, S (𝟙 topOver) := by
    intro S hS
    exact (Sieve.overEquiv_iff _ _).1 (id_mem_of_covering ⊤ rfl _ hS)
  have hs := surjective_of_epi G.π topOver hT
  classical
  have : Fintype G.I := Fintype.ofFinite _
  have : HasFiniteBiproducts (SheafOfModules (Xq.ringCatSheaf.over ⊤)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  let e := (evOver.mapIso (biproduct.isoCoproduct
      (fun _ : G.I ↦ SheafOfModules.unit (Xq.ringCatSheaf.over ⊤))).symm ≪≫
    evOver.mapBiproduct _) ≪≫ ModuleCat.biproductIsoPi _
  have : ∀ j : G.I, Module.Finite ((Xq.ringCatSheaf.over ⊤).obj.obj (Opposite.op topOver))
      ((evOver.obj ∘ fun _ ↦ SheafOfModules.unit (Xq.ringCatSheaf.over ⊤)) j) :=
    fun _ ↦ Module.Finite.self ((Xq.ringCatSheaf.over ⊤).obj.obj (Opposite.op topOver))
  have : Module.Finite ((Xq.ringCatSheaf.over ⊤).obj.obj (Opposite.op topOver))
      ((SheafOfModules.free (R := Xq.ringCatSheaf.over ⊤) G.I).val.obj (Opposite.op topOver)) :=
    haveI hpi : Module.Finite ((Xq.ringCatSheaf.over ⊤).obj.obj (Opposite.op topOver))
        (∀ j : G.I, (evOver.obj ∘ fun _ ↦ SheafOfModules.unit (Xq.ringCatSheaf.over ⊤)) j) :=
      Module.Finite.pi
    Module.Finite.equiv e.toLinearEquiv.symm
  exact Module.Finite.of_surjective (G.π.val.app (Opposite.op topOver)).hom hs

/-- Sections over `⊤` of a module with finite local generator data are finite-dimensional. -/
theorem finite_of_localGeneratorsData {M : Xq.Modules}
    (q : SheafOfModules.LocalGeneratorsData.{0} M)
    (hq : ∀ i, Finite (q.generators i).I) : Module.Finite Γ(Xq, ⊤) Γ(M, ⊤) := by
  obtain ⟨i, hi⟩ : ∃ i, q.X i = ⊤ := by
    obtain ⟨i, ⟨f⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1
      (id_mem_of_covering ⊤ rfl _ (q.coversTop ⊤))
    exact ⟨i, top_unique f.le⟩
  exact finite_of_generatingSections _ hi (q.generators i) (hq i)

/-- The global section `1` of the unit sheaf of modules. -/
abbrev oneSection {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} : (SheafOfModules.unit R).sections :=
  (SheafOfModules.unit R).unitHomEquiv (𝟙 _)

/-- A free generator of a locally free sheaf is sent to `1` by some linear form. -/
theorem exists_hom_unit {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {N : SheafOfModules.{u} R}
    (σ : N.GeneratingSections) [IsIso σ.π] (k : σ.I) :
    ∃ φ : N ⟶ SheafOfModules.unit R, ∀ Y, φ.val.app Y ((σ.s k).val Y) = (1 : R.obj.obj Y) := by
  refine ⟨inv σ.π ≫ (SheafOfModules.unit R).freeHomEquiv.symm (fun _ ↦ oneSection),
    fun Y ↦ ?_⟩
  have h : σ.s k = SheafOfModules.sectionsMap σ.π (SheafOfModules.freeSection k) :=
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection σ.s k).symm
  change (SheafOfModules.sectionsMap (N := SheafOfModules.unit R) _ (σ.s k)).val Y = _
  rw [h, ← SheafOfModules.sectionsMap_comp, IsIso.hom_inv_id_assoc,
    SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection]
  rfl

theorem isZero_free_of_isEmpty {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u) [IsEmpty I] :
    IsZero (SheafOfModules.free (R := R) I) := by
  rw [IsZero.iff_id_eq_zero]
  exact (SheafOfModules.free I).freeHomEquiv.injective (funext fun i ↦ isEmptyElim i)

theorem eq_zero_of_isZero {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {N : SheafOfModules.{u} R} (h : IsZero N) (Y : Cᵒᵖ)
    (x : N.val.obj Y) : x = 0 :=
  congrArg (fun f : N ⟶ N ↦ f.val.app Y x) (h.eq_of_src (𝟙 N) 0)

theorem exists_mem_cover {T : Scheme.{u}} {ι : Type*} {X : ι → T.Opens}
    (h : (Opens.grothendieckTopology T).CoversTop X) (t : T) : ∃ i, t ∈ X i := by
  obtain ⟨V, f, hf, hV⟩ := h ⊤ t trivial
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1 hf
  exact ⟨i, g.le hV⟩

theorem injective_of_mono {T : Scheme.{u}} {L M : T.Modules} (j : L ⟶ M) [Mono j]
    (V : T.Opens) : Function.Injective (j.val.app (op V)) := by
  have : Mono ((Scheme.Modules.toPresheaf T).map j) := inferInstance
  have : Mono (((Scheme.Modules.toPresheaf T).map j).app (op V)) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

theorem inv_hom_app {T : Scheme.{u}} {M N : T.Modules} (e : M ≅ N) (V : T.Opens)
    (x : M.val.obj (op V)) : e.inv.val.app (op V) (e.hom.val.app (op V) x) = x := by
  have h : (e.hom ≫ e.inv).val = 𝟙 _ := congrArg SheafOfModules.Hom.val e.hom_inv_id
  exact congrArg (fun g ↦ (PresheafOfModules.Hom.app g (op V)) x) h

/-- A line subbundle of `𝒪_T` whose cokernel is locally free: near any point the cokernel has no
free generator (a generator `c` would give `m • γ = c`, `φ c = 1`, hence `a = 0` for the image
`a` of a local generator of `L`, against injectivity). -/
theorem isEmpty_generators {T : Scheme.{u}} {L M : T.Modules} (j : L ⟶ M) [Mono j]
    (e : M ≅ SheafOfModules.unit T.ringCatSheaf)
    (qL : SheafOfModules.LocalGeneratorsData.{u} L) [qL.IsLocallyFreeData]
    (hL : ∀ i, Nonempty (qL.generators i).I)
    (qC : SheafOfModules.LocalGeneratorsData.{u} (cokernel j)) [qC.IsLocallyFreeData]
    (b : qC.I) (t : T) (htb : t ∈ qC.X b) : IsEmpty (qC.generators b).I := by
  refine ⟨fun kC ↦ ?_⟩
  obtain ⟨a, hta⟩ := exists_mem_cover qL.coversTop t
  obtain ⟨kL⟩ := hL a
  have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := qL) a
  have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := qC) b
  obtain ⟨ψ, hψ⟩ := exists_hom_unit (qL.generators a) kL
  obtain ⟨φ, hφ⟩ := exists_hom_unit (qC.generators b) kC
  let R := T.ringCatSheaf
  let Ua := qL.X a
  let Ub := qC.X b
  let p := cokernel.π j
  let p' := e.inv ≫ p
  let γ : ∀ V : T.Opens, (cokernel j).val.obj (op V) := fun V ↦
    p'.val.app (op V) (1 : R.obj.obj (op V))
  have hlin : ∀ V (x : R.obj.obj (op V)), p'.val.app (op V) x = x • γ V := by
    intro V x
    have := (p'.val.app (op V)).hom.map_smul x (1 : R.obj.obj (op V))
    exact (congrArg (p'.val.app (op V)) (mul_one x).symm).trans this
  have hγ : ∀ {V V' : T.Opens} (i : V' ⟶ V), (cokernel j).val.map i.op (γ V) = γ V' := by
    intro V V' i
    exact (PresheafOfModules.naturality_apply p'.val i.op _).symm.trans
      (congrArg (p'.val.app (op V')) (PresheafOfModules.unit_map_one (R := R.obj) i.op))
  have := (Sheaf.isLocallySurjective_iff_epi' (φ := (SheafOfModules.toSheaf R).map p)).2
    (have : Epi (C := SheafOfModules R) p := (inferInstance : Epi (cokernel.π j))
     toSheaf_epi p)
  let c : (cokernel j).val.obj (op Ub) := ((qC.generators b).s kC).val (op (Over.mk (𝟙 Ub)))
  obtain ⟨W, f, ⟨m, hm⟩, htW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology T)
    ((SheafOfModules.toSheaf R).map p).hom (U := op Ub) c t htb
  have hm' : p.val.app (op W) m = (cokernel j).val.map f.op c := hm
  let m' : R.obj.obj (op W) := e.hom.val.app (op W) m
  have hmm : p.val.app (op W) m = m' • γ W := by
    rw [← hlin]
    exact congrArg (p.val.app (op W)) (inv_hom_app e W m).symm
  have hcW : ((qC.generators b).s kC).val (op (Over.mk f)) = (cokernel j).val.map f.op c :=
    (((qC.generators b).s kC).property (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 Ub)).op).symm
  let s : R.obj.obj (op W) := φ.val.app (op (Over.mk f)) (γ W)
  have hms : m' * s = 1 := by
    have h2 := (φ.val.app (op (Over.mk f))).hom.map_smul m' (γ W)
    exact h2.symm.trans ((congrArg (φ.val.app (op (Over.mk f)))
      (hmm.symm.trans (hm'.trans hcW.symm))).trans (hφ (op (Over.mk f))))
  let ℓ : L.val.obj (op Ua) := ((qL.generators a).s kL).val (op (Over.mk (𝟙 Ua)))
  let α : R.obj.obj (op Ua) := e.hom.val.app (op Ua) (j.val.app (op Ua) ℓ)
  have hα : α • γ Ua = 0 := by
    rw [← hlin]
    refine (congrArg (p.val.app (op Ua)) (inv_hom_app e Ua _)).trans ?_
    exact congrArg (fun g ↦ (PresheafOfModules.Hom.app (SheafOfModules.Hom.val g) (op Ua)) ℓ)
      (cokernel.condition j)
  let W' := W ⊓ Ua
  let i₁ : W' ⟶ W := homOfLE inf_le_left
  let i₂ : W' ⟶ Ua := homOfLE inf_le_right
  let α' : R.obj.obj (op W') := R.obj.map i₂.op α
  have h1 : α' • γ W' = 0 := by
    have := congrArg ((cokernel j).val.map i₂.op) hα
    rw [PresheafOfModules.map_smul, hγ, map_zero] at this
    exact this
  let s' : R.obj.obj (op W') := φ.val.app (op (Over.mk (i₁ ≫ f))) (γ W')
  have h2 : α' * s' = 0 := by
    have := (φ.val.app (op (Over.mk (i₁ ≫ f)))).hom.map_smul α' (γ W')
    exact this.symm.trans ((congrArg _ h1).trans (map_zero _))
  have h3 : R.obj.map i₁.op s = s' := by
    have := PresheafOfModules.naturality_apply φ.val
      (Over.homMk i₁ : Over.mk (i₁ ≫ f) ⟶ Over.mk f).op (γ W)
    exact this.symm.trans (congrArg (φ.val.app _) (hγ i₁))
  have h4 : R.obj.map i₁.op m' * s' = 1 := by
    rw [← h3, ← map_mul, hms, map_one]
  have hα' : α' = 0 := by
    have e4 : (R.obj.map i₁.op m' : Γ(T, W')) * s' = 1 := h4
    have e2 : (α' : Γ(T, W')) * s' = 0 := h2
    calc (α' : Γ(T, W')) = α' * (R.obj.map i₁.op m' * s') := by rw [e4, mul_one]
      _ = R.obj.map i₁.op m' * (α' * s') := @mul_left_comm Γ(T, W') _ α' _ _
      _ = 0 := by rw [e2, mul_zero]
  let ℓ' : L.val.obj (op W') := L.val.map i₂.op ℓ
  have h6 : e.hom.val.app (op W') (j.val.app (op W') ℓ') = 0 := by
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
    exact hα'
  have h5 : j.val.app (op W') ℓ' = 0 := by
    have := congrArg (e.inv.val.app (op W')) h6
    exact (inv_hom_app e W' _).symm.trans (this.trans (map_zero _))
  have h7 : ℓ' = 0 := injective_of_mono j W' (h5.trans (map_zero _).symm)
  have hℓ : ((qL.generators a).s kL).val (op (Over.mk i₂)) = ℓ' :=
    (((qL.generators a).s kL).property (Over.homMk i₂ : Over.mk i₂ ⟶ Over.mk (𝟙 Ua)).op).symm
  have h8 : (1 : R.obj.obj (op W')) = 0 :=
    (hψ (op (Over.mk i₂))).symm.trans ((congrArg (ψ.val.app _) (hℓ.trans h7)).trans (map_zero _))
  have : Nonempty W' := ⟨⟨t, htW, hta⟩⟩
  exact one_ne_zero (α := Γ(T, W')) h8

/-- The cokernel of a line subbundle `j : L ⟶ 𝒪_T` with locally free cokernel vanishes. -/
theorem isZero_cokernel {T : Scheme.{u}} {L M : T.Modules} (j : L ⟶ M) [Mono j]
    (e : M ≅ SheafOfModules.unit T.ringCatSheaf)
    (qL : SheafOfModules.LocalGeneratorsData.{u} L) [qL.IsLocallyFreeData]
    (hL : ∀ i, Nonempty (qL.generators i).I)
    (qC : SheafOfModules.LocalGeneratorsData.{u} (cokernel j)) [qC.IsLocallyFreeData] :
    IsZero (cokernel j) := by
  have hz : ∀ t : T, ∃ b, t ∈ qC.X b ∧ IsZero ((cokernel j).over (qC.X b)) := by
    intro t
    obtain ⟨b, hb⟩ := exists_mem_cover qC.coversTop t
    have := isEmpty_generators j e qL hL qC b t hb
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := qC) b
    exact ⟨b, hb, (isZero_free_of_isEmpty _).of_iso (asIso (qC.generators b).π).symm⟩
  choose b hb hzb using hz
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨(cokernel j).presheaf, (cokernel j).isSheaf⟩
    (fun t : V ↦ V ⊓ qC.X (b t)) V (fun _ ↦ homOfLE inf_le_left)
    (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hy, hb y⟩) _ _ fun t ↦ ?_
  exact (eq_zero_of_isZero (hzb t)
    (op (Over.mk (homOfLE inf_le_right : V ⊓ qC.X (b t) ⟶ qC.X (b t)))) _).trans
    (eq_zero_of_isZero (hzb t) _ _).symm

section Transport

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Local generators transported along an isomorphism `N ≅ N'`. -/
def localGeneratorsDataOfIso {N N' : SheafOfModules.{u} R} (e : N ≅ N')
    (q : SheafOfModules.LocalGeneratorsData.{u} N) :
    SheafOfModules.LocalGeneratorsData.{u} N' where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  generators i :=
    have : Epi (SheafOfModules.Hom.over e.hom (q.X i)) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Functor.map_isIso _ _)
    (q.generators i).ofEpi (SheafOfModules.Hom.over e.hom (q.X i))

instance isLocallyFreeData_localGeneratorsDataOfIso {N N' : SheafOfModules.{u} R} (e : N ≅ N')
    (q : SheafOfModules.LocalGeneratorsData.{u} N)
    [q.IsLocallyFreeData] : (localGeneratorsDataOfIso e q).IsLocallyFreeData where
  isIso i := by
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q) i
    have : IsIso (SheafOfModules.Hom.over e.hom (q.X i)) := Functor.map_isIso _ _
    have : Epi (SheafOfModules.Hom.over e.hom (q.X i)) := IsIso.epi_of_iso _
    have h := SheafOfModules.GeneratingSections.ofEpi_π (q.generators i)
      (SheafOfModules.Hom.over e.hom (q.X i))
    change IsIso ((q.generators i).ofEpi (SheafOfModules.Hom.over e.hom (q.X i))).π
    rw [h]
    exact IsIso.comp_isIso' ‹_› ‹_›

end Transport

instance finalOpensMap {T S : Scheme.{u}} (g : T ⟶ S) : (Opens.map g.base).Final where
  out V := isConnected_of_isTerminal _
    (x := StructuredArrow.mk (Y := (⊤ : S.Opens)) (homOfLE (le_top : V ≤ ⊤)))
    (IsTerminal.ofUniqueHom (fun _ ↦ StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _)))

/-- `g^*𝒪 ≅ 𝒪`. -/
def pullbackUnitIso {T S : Scheme.{u}} (g : T ⟶ S) :
    (Scheme.Modules.pullback g).obj (SheafOfModules.unit S.ringCatSheaf) ≅
      SheafOfModules.unit T.ringCatSheaf :=
  have : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward g).IsRightAdjoint
  @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _)

/-- `𝒪` is locally free of rank one. -/
theorem exists_lineData {T : Scheme.{u}} :
    ∃ q : SheafOfModules.LocalGeneratorsData.{u} (SheafOfModules.unit T.ringCatSheaf),
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ PUnit.{u + 1}) := by
  let e : SheafOfModules.free (R := T.ringCatSheaf) PUnit.{u + 1} ≅
      SheafOfModules.unit T.ringCatSheaf :=
    coproductUniqueIso fun _ : PUnit.{u + 1} ↦ SheafOfModules.unit T.ringCatSheaf
  exact ⟨localGeneratorsDataOfIso (R := T.ringCatSheaf) e
    (SheafOfModules.free.generatingSections (R := T.ringCatSheaf)
      PUnit.{u + 1}).localGeneratorsData,
    inferInstance, fun _ ↦ ⟨Equiv.refl _⟩⟩

/-- The structure sheaf `𝒪` of `Spec ℚ` as an `𝒪`-module. -/
abbrev unitQ : Xq.Modules := SheafOfModules.unit Xq.ringCatSheaf

/-- The free sheaf `𝒪^(ℕ)` on `Spec ℚ`. -/
abbrev freeNat : Xq.Modules := SheafOfModules.free (R := Xq.ringCatSheaf) ℕ

/-- `Γ(𝒪^(ℕ), ⊤)` is infinite-dimensional on `Spec ℚ`: the free generators are linearly independent
(the `n`-th coordinate form sends the `m`-th generator to `δ_{mn}`). -/
theorem not_finite_free_nat : ¬ Module.Finite Γ(Xq, ⊤) Γ(freeNat, ⊤) := by
  intro hfin
  have : Nontrivial Γ(Xq, ⊤) := ⟨isField_Γ.exists_pair_ne⟩
  let e : ℕ → Γ(freeNat, ⊤) := fun m ↦ (SheafOfModules.freeSection m).val (op ⊤)
  let zeroSection : (SheafOfModules.unit Xq.ringCatSheaf).sections :=
    (SheafOfModules.unit Xq.ringCatSheaf).unitHomEquiv 0
  let φ (n : ℕ) : freeNat ⟶ SheafOfModules.unit Xq.ringCatSheaf :=
    (SheafOfModules.unit Xq.ringCatSheaf).freeHomEquiv.symm
      (fun m ↦ if m = n then oneSection else zeroSection)
  let ev : Γ(unitQ, ⊤) →ₗ[Γ(Xq, ⊤)] Γ(Xq, ⊤) :=
    LinearMap.id
  have hφ (n m : ℕ) : ev (linTop (φ n) (e m)) = if m = n then 1 else 0 := by
    have h := congrArg (fun s ↦ s.val (op ⊤))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
        (fun m ↦ if m = n then oneSection else zeroSection) m)
    refine (congrArg ev h).trans ?_
    by_cases hmn : m = n
    · simp only [hmn, if_true]
      rfl
    · simp only [hmn, if_false]
      rfl
  have hli : LinearIndependent Γ(Xq, ⊤) e := by
    refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
    have h := congrArg (fun y ↦ ev (linTop (φ i) y)) hg
    simp only [map_sum, map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', if_pos hi, map_zero] at h
    exact h
  exact (_root_.not_finite_iff_infinite.2 inferInstance) hli.finite

/-- The trivial bundle `𝔸ⁿ_X ⟶ X`, trivialised over `X` itself. -/
def trivialVectorBundle (X : Scheme.{u}) (n : ℕ) : X.GeometricVectorBundle n where
  Y := 𝔸(ULift (Fin n); X)
  π := 𝔸(ULift (Fin n); X) ↘ X
  ι := PUnit
  U _ := ⊤
  mem_U _ := ⟨PUnit.unit, trivial⟩
  triv _ := (isPullback_morphismRestrict (𝔸(ULift (Fin n); X) ↘ X) ⊤).flip.isoIsPullback _ _
    (AffineSpace.isPullback_map (n := ULift (Fin n)) (⊤ : X.Opens).ι)
  triv_over _ := IsPullback.isoIsPullback_hom_snd _ _ _ _
  linear _ _ l := by
    refine ⟨Pi.single l 1, ?_⟩
    rw [Finset.sum_eq_single l (fun m _ hm ↦ by rw [Pi.single_eq_of_ne hm, map_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ l) h), Pi.single_eq_same, map_one, one_mul]

/-- The trivial rank-2 bundle `𝔸²_ℤ ⟶ Spec ℤ`. -/
def vectorBundleSpecInt : (Spec (.of ℤ)).GeometricVectorBundle 2 :=
  trivialVectorBundle _ 2

/-- The trivial bundle `X × 𝔸ⁿ ⟶ X` is a vector bundle (here `𝔸²_ℤ ⟶ Spec ℤ`); catches a
definition whose atlas conditions the trivial chart cannot meet.
Catalogue: nt-def-vector-bundle-2. -/
theorem nonempty_geometricVectorBundle_specInt :
    Nonempty ((Spec (.of ℤ)).GeometricVectorBundle 2) :=
  ⟨vectorBundleSpecInt⟩

/-- The total space of a vector bundle over a nonempty scheme is nonempty (the charts cover);
catches an atlas that need not cover `X` (an empty atlas, any `Y`).
Catalogue: nt-def-vector-bundle-2. -/
theorem GeometricVectorBundle.nonempty_Y {X : Scheme.{u}} {n : ℕ} (V : X.GeometricVectorBundle n)
    [Nonempty X] : Nonempty V.Y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, hi⟩ := V.mem_U x
  obtain ⟨p, -⟩ := (𝔸(ULift (Fin n); V.U i) ↘ V.U i).surjective ⟨x, hi⟩
  exact ⟨((V.triv i).inv p).1⟩

/-- Degenerate case: a vector bundle of rank `0` is an isomorphism `Y ≅ X` (`𝔸⁰_{Uᵢ} ≅ Uᵢ` on each
chart); catches charts not over `Uᵢ`, or an atlas that need not cover `X`.
Catalogue: nt-def-vector-bundle-2. -/
theorem GeometricVectorBundle.isIso_π_of_rank_zero {X : Scheme.{u}}
    (V : X.GeometricVectorBundle 0) : IsIso V.π := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top V.U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 (V.mem_U x)) fun i ↦ ?_
  rw [MorphismProperty.isomorphisms.iff, ← V.triv_over i]
  infer_instance

/-- Additivity `[B] = [A] + [C]` for a short exact sequence `0 → A → B → C → 0` in `P`; catches a
sign error in the relations. Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem shortExactClass_shortExact {C : Type*} [Category C] [HasZeroMorphisms C]
    (P : ObjectProperty C) (S : ShortComplex C) (hS : S.ShortExact) (h₁ : P S.X₁) (h₂ : P S.X₂)
    (h₃ : P S.X₃) :
    P.shortExactClass S.X₂ = P.shortExactClass S.X₁ + P.shortExactClass S.X₃ := by
  have : FreeAbelianGroup.of S.X₂ - .of S.X₁ - .of S.X₃ ∈ P.shortExactRelations :=
    AddSubgroup.subset_closure (Or.inl ⟨S, hS, h₁, h₂, h₃, rfl⟩)
  rw [ObjectProperty.shortExactClass, ObjectProperty.shortExactClass,
    ObjectProperty.shortExactClass, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem,
    ← sub_sub]
  exact this

/-- Degenerate case: the class of an object outside `P` is `0`; catches a definition that keeps
generators for objects outside `P`. Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem shortExactClass_of_not {C : Type*} [Category C] [HasZeroMorphisms C]
    (P : ObjectProperty C) (M : C) (hM : ¬ P M) : P.shortExactClass M = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨M, hM, rfl⟩))

/-- Agreement with the Grothendieck group of an abelian category
(`Abelian.GrothendieckClassGroup`): for an abelian `C` and `P = ⊤` the relations are those of the
Grothendieck group of `C`; catches a relation set with extra or missing generators.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem shortExactRelations_top (C : Type*) [Category C] [Abelian C] :
    (⊤ : ObjectProperty C).shortExactRelations = Abelian.grothendieckClassRelations C := by
  refine congrArg AddSubgroup.closure (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro (⟨S, hS, -, -, -, rfl⟩ | ⟨M, hM, -⟩)
    · exact ⟨S, hS, rfl⟩
    · exact (hM trivial).elim
  · rintro ⟨S, hS, rfl⟩
    exact Or.inl ⟨S, hS, trivial, trivial, trivial, rfl⟩

/-- Agreement: `(⊤ : ObjectProperty C).ShortExactKGroup ≃+ Abelian.GrothendieckClassGroup C` for
abelian `C`, matching `[M]` with the class `Abelian.grothendieckClass M`.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem shortExactKGroup_top_agreement (C : Type*) [Category C] [Abelian C] :
    ∃ e : (⊤ : ObjectProperty C).ShortExactKGroup ≃+ Abelian.GrothendieckClassGroup C,
      ∀ M : C, e ((⊤ : ObjectProperty C).shortExactClass M) = Abelian.grothendieckClass M :=
  ⟨QuotientAddGroup.quotientAddEquivOfEq (shortExactRelations_top C), fun _ ↦ rfl⟩

/-- Finite-dimensional `ℚ`-vector spaces. -/
abbrev finiteDimensional : ObjectProperty (ModuleCat.{0} ℚ) :=
  fun M ↦ Module.Finite ℚ M

/-- The rank `K(vect_ℚ) → ℤ`, well defined by additivity of dimension. -/
def rankK : finiteDimensional.ShortExactKGroup →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun M : ModuleCat.{0} ℚ ↦
    (Module.finrank ℚ M : ℤ)) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro r (⟨S, hS, h₁, h₂, h₃, rfl⟩ | ⟨M, hM, rfl⟩)
    · have : Module.Finite ℚ S.X₂ := h₂
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, finrank_shortExact S hS]
      push_cast
      ring
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of,
        Module.finrank_of_not_finite hM, Nat.cast_zero]

/-- `[ℚ²]` has rank `2` in `K(vect_ℚ)`; catches a sign error in the relations (then no
rank homomorphism exists). Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem rankK_shortExactClass :
    rankK (finiteDimensional.shortExactClass (ModuleCat.of ℚ (Fin 2 → ℚ))) = 2 := by
  change (FreeAbelianGroup.lift fun M : ModuleCat.{0} ℚ ↦ (Module.finrank ℚ M : ℤ))
    (FreeAbelianGroup.of (ModuleCat.of ℚ (Fin 2 → ℚ))) = 2
  rw [FreeAbelianGroup.lift_apply_of]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_ofNat]

/-- `[ℚ²]` is not a relation of `K(vect_ℚ)`; catches relations that kill every generator
(the condition `M ∉ P` dropped). Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem of_fin_two_notMem_shortExactRelations :
    FreeAbelianGroup.of (ModuleCat.of ℚ (Fin 2 → ℚ)) ∉ finiteDimensional.shortExactRelations := by
  intro h
  have h2 := rankK_shortExactClass
  rw [ObjectProperty.shortExactClass, (QuotientAddGroup.eq_zero_iff _).2 h, map_zero] at h2
  exact absurd h2 (by norm_num)

/-- `K(vect_ℚ)` is not the zero group; catches a quotient by too many relations.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem nontrivial_shortExactKGroup : Nontrivial finiteDimensional.ShortExactKGroup :=
  ⟨⟨finiteDimensional.shortExactClass (ModuleCat.of ℚ (Fin 2 → ℚ)), 0, fun h ↦ by
    have h2 := rankK_shortExactClass
    rw [h, map_zero] at h2
    exact absurd h2 (by norm_num)⟩⟩

/-- The free sheaf `𝒪²` on `Spec ℤ` is locally free of finite rank; catches a rank
condition that admits only line bundles. Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem isLocallyFreeOfFiniteRank_free_fin_two :
    (Spec (.of ℤ)).isLocallyFreeOfFiniteRank (SheafOfModules.free (Fin 2)) :=
  ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData, inferInstance,
    fun _ ↦ inferInstanceAs (Finite (Fin 2))⟩

section ProjectiveBundle

variable {X : Scheme.{u}} {E : X.Modules}

/-- `h : T ⟶ P(E)` classifies the line subbundle `j : L ⟶ g^*E`: `h` lies over `g` and
`h^*𝒪(-1) ≅ L` compatibly with `j` (the condition of `ProjectiveBundle.universal`). -/
def Classifies (B : X.ProjectiveBundle E) {T : Scheme.{u}} (h : T ⟶ B.P)
    (g : T ⟶ X) {L : T.Modules} (j : L ⟶ (Scheme.Modules.pullback g).obj E) : Prop :=
  ∃ (hh : h ≫ B.π = g) (e : (Scheme.Modules.pullback h).obj B.taut ≅ L),
    e.hom ≫ j = (Scheme.Modules.pullback h).map B.ι ≫
      (Scheme.Modules.pullbackComp h B.π).hom.app E ≫ (Scheme.Modules.pullbackCongr hh).hom.app E

/-- `𝟙` classifies the tautological subbundle `𝒪(-1) ⊆ π^*E`. -/
theorem classifies_id (B : X.ProjectiveBundle E) :
    Classifies B (𝟙 B.P) B.π B.ι := by
  refine ⟨Category.id_comp B.π, (Scheme.Modules.pullbackId B.P).app B.taut, ?_⟩
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality B.π) E
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, eqToHom_app] at h
  have nat := (Scheme.Modules.pullbackId B.P).hom.naturality B.ι
  rw [Functor.id_map] at nat
  rw [Iso.app_hom, ← nat]
  congr 1
  rw [← Iso.app_inv, Iso.inv_comp_eq] at h
  refine (Category.comp_id _).symm.trans (h.trans ?_)
  simp only [Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]

/-- Classification along equal maps `g = g'`. -/
theorem classifies_congr (B : X.ProjectiveBundle E) {T : Scheme.{u}}
    {h : T ⟶ B.P} {g g' : T ⟶ X} {L : T.Modules} {j : L ⟶ (Scheme.Modules.pullback g).obj E}
    (hc : Classifies B h g j) (hg : g = g') :
    Classifies B h g' (j ≫ (Scheme.Modules.pullbackCongr hg).hom.app E) := by
  subst hg
  obtain ⟨hh, e, he⟩ := hc
  exact ⟨hh, e, by simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id, he, eqToIso.hom, eqToHom_app]⟩

/-- Classification is invariant under an isomorphism `L ≅ L'`. -/
theorem classifies_iso (B : X.ProjectiveBundle E) {T : Scheme.{u}}
    {h : T ⟶ B.P} {g : T ⟶ X} {L L' : T.Modules} {j : L ⟶ (Scheme.Modules.pullback g).obj E}
    (hc : Classifies B h g j) (u : L ≅ L') : Classifies B h g (u.inv ≫ j) := by
  obtain ⟨hh, e, he⟩ := hc
  exact ⟨hh, e ≪≫ u, by simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, he]⟩

/-- If `h` classifies `j`, then `k ≫ h` classifies `k^*j`. -/
theorem classifies_comp (B : X.ProjectiveBundle E) {T S : Scheme.{u}}
    {h : T ⟶ B.P} {g : T ⟶ X} {L : T.Modules} {j : L ⟶ (Scheme.Modules.pullback g).obj E}
    (hc : Classifies B h g j) (k : S ⟶ T) :
    Classifies B (k ≫ h) (k ≫ g)
      ((Scheme.Modules.pullback k).map j ≫ (Scheme.Modules.pullbackComp k g).hom.app E) := by
  obtain ⟨rfl, e, he⟩ := hc
  refine ⟨Category.assoc _ _ _, (Scheme.Modules.pullbackComp k h).symm.app B.taut ≪≫
    (Scheme.Modules.pullback k).mapIso e, ?_⟩
  have hA := NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_associativity k h B.π) E
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at hA
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp_assoc, he]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Functor.map_comp, Category.assoc]
  have nat := (Scheme.Modules.pullbackComp k h).inv.naturality B.ι
  simp only [Functor.comp_map] at nat
  rw [← reassoc_of% nat]
  congr 1
  simp only [eqToIso.hom, eqToHom_app]
  rw [← cancel_epi ((Scheme.Modules.pullbackComp k (h ≫ B.π)).inv.app E ≫
    (Scheme.Modules.pullback k).map ((Scheme.Modules.pullbackComp h B.π).inv.app E) ≫
      (Scheme.Modules.pullbackComp k h).hom.app ((Scheme.Modules.pullback B.π).obj E))]
  simp only [Category.assoc, reassoc_of% hA, eqToHom_trans, eqToHom_refl,
    Iso.hom_inv_id_app_assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]

/-- `P(E)` is unique up to isomorphism over `X`; catches a universal property asking for
existence only. Catalogue: nt-def-projective-bundle. -/
theorem nonempty_iso (B B' : X.ProjectiveBundle E) : ∃ e : B.P ≅ B'.P, e.hom ≫ B'.π = B.π := by
  have key (B B' : X.ProjectiveBundle E) (f : B.P ⟶ B'.P) (f' : B'.P ⟶ B.P)
      (hf : Classifies B' f B.π B.ι) (hf' : Classifies B f' B'.π B'.ι) : f ≫ f' = 𝟙 B.P := by
    have h1 := classifies_congr B (classifies_comp B hf' f) hf.1
    obtain ⟨hh, e, he⟩ := hf
    rw [Category.assoc, ← he] at h1
    have h2 := classifies_iso B h1 e
    rw [Iso.inv_hom_id_assoc] at h2
    exact (B.universal B.π B.ι B.isLineSubbundle).unique h2 (classifies_id B)
  obtain ⟨f, hf, -⟩ := B'.universal B.π B.ι B.isLineSubbundle
  obtain ⟨f', hf', -⟩ := B.universal B'.π B'.ι B'.isLineSubbundle
  exact ⟨⟨f, f', key B B' f f' hf hf', key B' B f' f hf' hf⟩, hf.1⟩

/-- Degenerate case: `P(0) = ∅` (a zero `E` has no line subbundles); catches a tautological sheaf
allowed to be zero. Catalogue: nt-def-projective-bundle. -/
theorem isEmpty_of_isZero (B : X.ProjectiveBundle E) (hE : IsZero E) : IsEmpty B.P := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨hm, ⟨qL, hqL, hL⟩, -⟩ := B.isLineSubbundle
  have hz : IsZero B.taut := ((Scheme.Modules.pullback B.π).map_isZero hE).of_mono B.ι
  obtain ⟨a, ha⟩ := exists_mem_cover qL.coversTop p
  have := hqL.isIso a
  obtain ⟨ψ, hψ⟩ := exists_hom_unit (qL.generators a) ((hL a).some.symm PUnit.unit)
  have h1 := hψ (Opposite.op (Over.mk (𝟙 (qL.X a))))
  rw [eq_zero_of_isZero hz _ (((qL.generators a).s _).val _)] at h1
  have : Nonempty (qL.X a) := ⟨⟨p, ha⟩⟩
  exact one_ne_zero (α := Γ(B.P, qL.X a)) (h1.symm.trans (map_zero _))

end ProjectiveBundle

/-- An isomorphism from `𝒪_T` is a line subbundle; catches a rank condition that rejects `𝒪_T`
or a cokernel condition that rejects the zero cokernel. Catalogue: nt-def-projective-bundle. -/
theorem isLineSubbundle_of_iso {T : Scheme.{u}} {M : T.Modules}
    (e : (SheafOfModules.unit T.ringCatSheaf : T.Modules) ≅ M) :
    Scheme.IsLineSubbundle e.hom := by
  have : Epi e.hom := @IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)
  have hz : IsZero (cokernel e.hom) := isZero_cokernel_of_epi e.hom
  refine ⟨@IsIso.mono_of_iso _ _ _ _ e.hom (Iso.isIso_hom e), exists_lineData, ?_⟩
  refine ⟨localGeneratorsDataOfIso (R := T.ringCatSheaf)
    ((isZero_free_of_isEmpty (R := T.ringCatSheaf) PEmpty.{u + 1}).iso hz)
    (SheafOfModules.free.generatingSections (R := T.ringCatSheaf)
      PEmpty.{u + 1}).localGeneratorsData,
    ?_, fun _ ↦ inferInstanceAs (Finite PEmpty)⟩
  apply isLocallyFreeData_localGeneratorsDataOfIso

/-- A line subbundle of a sheaf isomorphic to `𝒪_T` is an isomorphism (the cokernel, locally free,
vanishes); catches a line-subbundle condition without the local freeness of the cokernel.
Catalogue: nt-def-projective-bundle. -/
theorem isIso_of_isLineSubbundle {T : Scheme.{u}} {L M : T.Modules} (j : L ⟶ M)
    (e : M ≅ SheafOfModules.unit T.ringCatSheaf) (hj : Scheme.IsLineSubbundle j) : IsIso j := by
  obtain ⟨hm, ⟨qL, hqL, hL⟩, ⟨qC, hqC, -⟩⟩ := hj
  have : IsZero (cokernel j) :=
    @isZero_cokernel _ _ _ j hm e qL hqL (fun i ↦ ⟨(hL i).some.symm PUnit.unit⟩) qC hqC
  have : Epi j := Preadditive.epi_of_isZero_cokernel j this
  exact isIso_of_mono_of_epi j

/-- `𝟙 : 𝒪 ⟶ 𝒪` on `Spec ℚ` is a line subbundle; catches a definition deciding it false.
Catalogue: nt-def-projective-bundle. -/
theorem isLineSubbundle_id_unit :
    Scheme.IsLineSubbundle (𝟙 unitQ) :=
  isLineSubbundle_of_iso (Iso.refl _)

/-- Non-instance: the zero map `𝒪 ⟶ 𝒪` on `Spec ℚ` is not a line subbundle (it is no
monomorphism); catches a definition dropping `Mono`. Catalogue: nt-def-projective-bundle. -/
theorem not_isLineSubbundle_zero_unit : ¬ Scheme.IsLineSubbundle (0 : unitQ ⟶ unitQ) := by
  intro h
  have := isIso_of_isLineSubbundle _ (Iso.refl _) h
  have hz : IsZero unitQ := by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : unitQ ⟶ unitQ), Limits.zero_comp]
  have : Nontrivial Γ(Xq, ⊤) := ⟨isField_Γ.exists_pair_ne⟩
  exact one_ne_zero (α := Γ(Xq, ⊤))
    (eq_zero_of_isZero hz (op ⊤) ((oneSection (R := Xq.ringCatSheaf)).val (op ⊤)))

/-- Every `𝒪`-module on a scheme with no points is zero. -/
theorem isZero_modules_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (M : Y.Modules) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  obtain rfl : U = ⊥ := by
    ext x
    exact isEmptyElim x
  have : Subsingleton Γ(M, ⊥) := Module.subsingleton Γ(Y, ⊥) _
  ext x
  exact Subsingleton.elim _ _

/-- The local generators indexed by the empty cover of a scheme with no points. -/
def emptyLocalGeneratorsData {Y : Scheme.{u}} [IsEmpty Y] (M : Y.Modules) :
    SheafOfModules.LocalGeneratorsData.{u} M where
  I := PEmpty.{u + 1}
  X := PEmpty.elim
  coversTop _ := fun x _ ↦ isEmptyElim x
  generators i := i.elim

instance {Y : Scheme.{u}} [IsEmpty Y] (M : Y.Modules) :
    (emptyLocalGeneratorsData M).IsLocallyFreeData where
  isIso i := PEmpty.elim i

/-- On a scheme with no points every morphism of `𝒪`-modules is a line subbundle. -/
theorem isLineSubbundle_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] {L M : Y.Modules} (j : L ⟶ M) :
    Scheme.IsLineSubbundle j :=
  ⟨(isZero_modules_of_isEmpty L).mono j,
    ⟨emptyLocalGeneratorsData L, inferInstance, fun i ↦ PEmpty.elim i⟩,
    ⟨emptyLocalGeneratorsData _, inferInstance, fun i ↦ PEmpty.elim i⟩⟩

instance : IsEmpty (Spec (.of PUnit.{u + 1})) :=
  inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{u + 1}))

/-- Degenerate projective bundle (the empty base): `P(𝒪) = ∅` over the empty scheme `Spec 0`,
`𝒪(-1) = 𝒪`, `ι` the
zero map (every module on `∅` is zero). -/
def projectiveBundleEmpty :
    (Spec (.of PUnit.{u + 1})).ProjectiveBundle (SheafOfModules.unit _) where
  P := Spec (.of PUnit.{u + 1})
  π := 𝟙 _
  taut := SheafOfModules.unit _
  ι := (isZero_modules_of_isEmpty _).to_ _
  isLineSubbundle := isLineSubbundle_of_isEmpty _
  universal g L j _ := by
    have : IsEmpty _ := ⟨fun t ↦ isEmptyElim (g.base t)⟩
    refine ⟨g, ⟨Category.comp_id g,
      (isZero_modules_of_isEmpty _).iso (isZero_modules_of_isEmpty _),
      (isZero_modules_of_isEmpty _).eq_of_src _ _⟩, fun h ⟨hh, _⟩ ↦ ?_⟩
    rw [← hh, Category.comp_id]

/-- The tautological inclusion `𝒪(-1) = 𝒪 ⟶ (𝟙)^*𝒪` of `ℙ⁰ = P(𝒪)` over `Spec ℚ`. -/
abbrev tautP0 : SheafOfModules.unit Xq.ringCatSheaf ⟶
    (Scheme.Modules.pullback (𝟙 Xq)).obj (SheafOfModules.unit Xq.ringCatSheaf) :=
  (Scheme.Modules.pullbackId Xq).inv.app _

/-- Degenerate projective bundle: `P(𝒪) = ℙ⁰_{Spec ℚ} = Spec ℚ`, the lines in the free sheaf of
rank one over the point `Spec ℚ`, with `𝒪(-1) = 𝒪`: every line subbundle of `g^*𝒪` is all of
`g^*𝒪`, classified by `g` itself. The case `m = 0` (a point base) of `P(k^{m+1}) = ℙ^m_k`.
Catalogue: nt-def-projective-bundle. -/
def projectiveSpaceZero : Xq.ProjectiveBundle (SheafOfModules.unit Xq.ringCatSheaf) where
  P := Xq
  π := 𝟙 Xq
  taut := SheafOfModules.unit Xq.ringCatSheaf
  ι := tautP0
  isLineSubbundle := isLineSubbundle_of_iso ((Scheme.Modules.pullbackId Xq).app _).symm
  universal {T} g {L} j hj := by
    have := isIso_of_isLineSubbundle j (pullbackUnitIso g) hj
    let O := SheafOfModules.unit Xq.ringCatSheaf
    let ρ := (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.pullbackId Xq).app O).symm ≪≫
      (Scheme.Modules.pullbackComp g (𝟙 Xq)).app O ≪≫
      (Scheme.Modules.pullbackCongr (Category.comp_id g)).app O
    refine ⟨g, ⟨Category.comp_id g, ρ ≪≫ (asIso j).symm, ?_⟩, fun h ⟨hh, _⟩ ↦ ?_⟩
    · simp only [Functor.mapIso_symm, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_inv, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ρ]
      rfl
    · simpa only [Category.comp_id] using hh

/-- The power basis `{1}` of `A` over itself with generator `x` (a line bundle: `H(P(L)) = H(X)`,
`ξ = x`). -/
def lineBundlePowerBasis {A : Type*} [CommRing A] (x : A) : PowerBasis A A where
  gen := x
  dim := 1
  basis := Module.Basis.singleton (Fin 1) A
  basis_eq_pow i := by
    rw [Fin.fin_one_eq_zero i, Module.Basis.singleton_apply, Fin.val_zero, pow_zero]

/-- For a line bundle the minimal relation is `ξ - x = 0`. -/
theorem minpolyGen_lineBundlePowerBasis {A : Type*} [CommRing A] (x : A) :
    (lineBundlePowerBasis x).minpolyGen = X - C x := by
  change X ^ 1 - ∑ i : Fin 1, C ((Module.Basis.singleton (Fin 1) A).repr (x ^ 1) i) * X ^ (i : ℕ) =
    X - C x
  rw [Fin.sum_univ_one]
  erw [Module.Basis.singleton_repr]
  simp only [pow_one, Fin.isValue, Fin.val_eq_zero, pow_zero, mul_one]

/-- For a line bundle `ch_t = 1 - ξ t` (here `ξ = 5`); catches `ch_t` taken as the minimal
polynomial itself rather than its reverse. Catalogue: nt-def-chern-classes (algebraic step). -/
theorem reverseMinpolyGen_lineBundle :
    (lineBundlePowerBasis (5 : ℤ)).reverseMinpolyGen = 1 - C 5 * X := by
  rw [PowerBasis.reverseMinpolyGen, minpolyGen_lineBundlePowerBasis, reverse, natDegree_X_sub_C,
    reflect_sub, ← pow_one (X : ℤ[X]), reflect_monomial, reflect_C, revAt_le le_rfl]
  simp only [tsub_self, pow_zero, eq_intCast, Int.cast_ofNat, pow_one]

/-- Normalisation `ch_0 = 1`; catches `ch_t` taken as the minimal polynomial (then `ch_0` is the
constant term) or an index shift. Catalogue: nt-def-chern-classes (algebraic step). -/
theorem reverseMinpolyGenCoeff_zero {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (pb : PowerBasis A B) :
    pb.reverseMinpolyGenCoeff 0 = 1 := by
  rw [PowerBasis.reverseMinpolyGenCoeff, PowerBasis.reverseMinpolyGen, coeff_zero_reverse,
    pb.minpolyGen_monic.leadingCoeff]

/-- For a line bundle, `ξ + ch_1 = 0`, so `ch_1 = -ξ` (here `ξ = 5`); catches the wrong
sign of `ch_1`. Catalogue: nt-def-chern-classes (algebraic step). -/
theorem reverseMinpolyGenCoeff_one_lineBundle :
    (lineBundlePowerBasis (5 : ℤ)).reverseMinpolyGenCoeff 1 = -5 := by
  rw [PowerBasis.reverseMinpolyGenCoeff, PowerBasis.reverseMinpolyGen,
    minpolyGen_lineBundlePowerBasis,
    coeff_reverse, natDegree_X_sub_C]
  simp only [eq_intCast, Int.cast_ofNat, Std.le_refl, revAt_le, tsub_self, coeff_sub, coeff_X_zero,
    coeff_ofNat_zero, zero_sub, Int.reduceNeg]

/-- The total Chern class of a line bundle is `1 - ξ` (here `1 - 5 = -4`); catches `ch_t`
evaluated at the wrong point. Catalogue: nt-def-chern-classes (algebraic step). -/
theorem reverseMinpolyGenEvalOne_lineBundle :
    (lineBundlePowerBasis (5 : ℤ)).reverseMinpolyGenEvalOne = -4 := by
  rw [PowerBasis.reverseMinpolyGenEvalOne, reverseMinpolyGen_lineBundle]
  simp only [eq_intCast, Int.cast_ofNat, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X, mul_one,
    Int.reduceSub, Int.reduceNeg]

/-- The free sheaf `𝒪²` on `Spec ℤ` is coherent; catches ⸢coherent⸣ read as generated
by a single section. Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem isCoherent_free_fin_two : (Spec (.of ℤ)).isCoherent (SheafOfModules.free (Fin 2)) :=
  ⟨inferInstance, (SheafOfModules.free.generatingSections _).localGeneratorsData,
    fun _ ↦ inferInstanceAs (Finite (Fin 2))⟩

/-- Every `𝒪_X`-module has support of codimension `≥ 0`; catches a strict inequality.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem hasSupportCodimGE_zero {X : Scheme.{u}} (M : X.Modules) : M.HasSupportCodimGE 0 := by
  refine ⟨Set.univ, isClosed_univ, fun _ _ ↦ by simp only [CharP.cast_eq_zero, zero_le],
    fun V hV ↦ ?_⟩
  have : V = ⊥ := by
    ext x
    exact ⟨fun hx ↦ (Set.disjoint_left.1 hV hx (Set.mem_univ x)).elim,
      fun h ↦ by simp only [Opens.coe_bot, Set.mem_empty_iff_false] at h⟩
  rw [this]
  exact Module.subsingleton Γ(X, ⊥) _

/-- Non-instance: `𝒪` of `Spec ℚ` (one point, of codimension `0`) does not have support of
codimension `≥ 1`; catches a support condition that forgets the vanishing off `T`.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem not_hasSupportCodimGE_one_unit :
    ¬ Scheme.Modules.HasSupportCodimGE (SheafOfModules.unit (Spec (.of ℚ)).ringCatSheaf) 1 := by
  rintro ⟨T, -, hT, hV⟩
  have hT0 : T = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
    have h := hT y hy
    rw [Order.coheight_eq_zero.2 fun z _ ↦ (Subsingleton.elim z y).le] at h
    simp only [Nat.cast_one, nonpos_iff_eq_zero, one_ne_zero] at h
  have : Nonempty (⊤ : (Spec (.of ℚ)).Opens) := ⟨⟨default, trivial⟩⟩
  exact not_subsingleton Γ(Spec (.of ℚ), ⊤) (hV ⊤ (by rw [hT0]; exact Set.disjoint_empty _))

/-- Degenerate case: `K^0(X) = K(X)`; catches a strict inequality or a filtration not starting at
`0`. Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem codimFiltration_zero (X : Scheme.{u}) : X.codimFiltration 0 = ⊤ := by
  refine eq_top_iff.2 fun c _ ↦ ?_
  induction c using QuotientAddGroup.induction_on with | H a => ?_
  refine FreeAbelianGroup.induction_on a (by rw [QuotientAddGroup.mk_zero]; exact zero_mem _)
    (fun M ↦ AddSubgroup.subset_closure ⟨M, hasSupportCodimGE_zero M, rfl⟩)
    (fun M h ↦ by rw [QuotientAddGroup.mk_neg]; exact neg_mem h)
    (fun _ _ ha hb ↦ by rw [QuotientAddGroup.mk_add]; exact add_mem ha hb)

/-- The filtration is decreasing: `K^{r+1}(X) ⊆ K^r(X)`; catches an increasing filtration.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem codimFiltration_succ_le (X : Scheme.{u}) (r : ℕ) :
    X.codimFiltration (r + 1) ≤ X.codimFiltration r :=
  AddSubgroup.closure_mono fun _ ⟨M, ⟨T, hT, hcod, hV⟩, hc⟩ ↦
    ⟨M, ⟨T, hT, fun y hy ↦ (Nat.cast_le.2 r.le_succ).trans (hcod y hy), hV⟩, hc⟩

/-- `GK^r(X) = 0` when the filtration does not drop at `r`; catches a graded piece `K^r/K^{r+k}`
with `k ≠ 1`. Catalogue: nt-con-associated-graded-group-of-k-x-with-its-tor-product. -/
theorem subsingleton_gradedKPiece (X : Scheme.{u}) (r : ℕ)
    (h : X.codimFiltration r ≤ X.codimFiltration (r + 1)) : Subsingleton (X.gradedKPiece r) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  induction b using QuotientAddGroup.induction_on with | H b => ?_
  exact QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 (h (a - b).2))

/-- Agreement with Mathlib's classes: `isCoherent M ↔ IsQuasicoherent M ∧ IsFiniteType M`; catches
a finiteness condition other than Mathlib's finite type.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem isCoherent_iff {X : Scheme.{u}} (M : X.Modules) :
    X.isCoherent M ↔ SheafOfModules.IsQuasicoherent M ∧ SheafOfModules.IsFiniteType.{u} M := by
  constructor
  · rintro ⟨hq, q, hf⟩
    have : q.IsFiniteType := by
      constructor
      intro i
      constructor
      exact hf i
    exact ⟨hq, SheafOfModules.IsFiniteType.mk.{u, u, u} ⟨q, this⟩⟩
  · rintro ⟨hq, hf⟩
    obtain ⟨q, hq'⟩ := hf.exists_localGeneratorsData
    exact ⟨hq, q, fun i ↦ (hq'.isFiniteType i).finite⟩

/-- The unit `𝒪` of `Spec ℚ` is coherent. -/
theorem isCoherent_unit : Xq.isCoherent (SheafOfModules.unit Xq.ringCatSheaf) := by
  have : IsIso (C := SheafOfModules Xq.ringCatSheaf) (coproductUniqueIso
      (fun _ : PUnit.{1} ↦ SheafOfModules.unit Xq.ringCatSheaf)).hom := Iso.isIso_hom _
  have : Epi (C := SheafOfModules Xq.ringCatSheaf) (coproductUniqueIso
      (fun _ : PUnit.{1} ↦ SheafOfModules.unit Xq.ringCatSheaf)).hom := IsIso.epi_of_iso _
  refine ⟨(SheafOfModules.isQuasicoherent _).prop_of_iso
    (coproductUniqueIso (fun _ : PUnit.{1} ↦ SheafOfModules.unit Xq.ringCatSheaf))
    (inferInstanceAs (SheafOfModules.free PUnit).IsQuasicoherent), ?_⟩
  exact ⟨(@SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _
    (SheafOfModules.free.generatingSections PUnit) (coproductUniqueIso
    (fun _ : PUnit.{1} ↦ SheafOfModules.unit Xq.ringCatSheaf)).hom this).localGeneratorsData,
    fun _ ↦ inferInstanceAs (Finite PUnit)⟩

/-- `𝒪` is locally free of finite rank (rank one). -/
theorem isLocallyFreeOfFiniteRank_unit {T : Scheme.{u}} :
    T.isLocallyFreeOfFiniteRank (SheafOfModules.unit T.ringCatSheaf) := by
  obtain ⟨q, hq, h⟩ := exists_lineData (T := T)
  exact ⟨q, hq, fun i ↦ Finite.of_equiv _ (h i).some.symm⟩

/-- Coherence is invariant under isomorphism. -/
theorem isCoherent_of_iso {M N : Xq.Modules} (e : M ≅ N) (h : Xq.isCoherent M) :
    Xq.isCoherent N :=
  ⟨(SheafOfModules.isQuasicoherent _).prop_of_iso e h.1,
    localGeneratorsDataOfIso e h.2.choose, h.2.choose_spec⟩

/-- Non-instance: the free sheaf `𝒪^(ℕ)` on `Spec ℚ` is not coherent (its sections over `⊤` are
infinite-dimensional); catches ⸢coherent⸣ read without the finiteness of the generators.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem not_isCoherent_free_nat : ¬ Xq.isCoherent freeNat :=
  fun ⟨_, q, hq⟩ ↦ not_finite_free_nat (finite_of_localGeneratorsData q hq)

/-- Non-instance: the free sheaf `𝒪^(ℕ)` on `Spec ℚ` is not locally free of finite rank; catches a
rank condition that drops the finiteness of the rank.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem not_isLocallyFreeOfFiniteRank_free_nat :
    ¬ Xq.isLocallyFreeOfFiniteRank freeNat :=
  fun ⟨q, _, hq⟩ ↦ not_finite_free_nat (finite_of_localGeneratorsData q hq)

open Classical in
/-- The rank `[M] ↦ dim Γ(M, ⊤)` on the Grothendieck group of a class `P` of `𝒪`-modules on
`Spec ℚ` with finite-dimensional sections over `⊤` (`0` off `P`). -/
def rankOf (P : ObjectProperty Xq.Modules)
    (hP : ∀ M, P M → Module.Finite Γ(Xq, ⊤) Γ(M, ⊤)) : P.ShortExactKGroup →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun M ↦
    if P M then (Module.finrank Γ(Xq, ⊤) Γ(M, ⊤) : ℤ) else 0) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro r (⟨S, hS, h₁, h₂, h₃, rfl⟩ | ⟨M, hM, rfl⟩)
    · have := hP _ h₂
      obtain ⟨hi, hs, hr⟩ := shortExact_app_top hS
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, if_pos h₁, if_pos h₂,
        if_pos h₃, finrank_eq_add isField_Γ _ _ hi hs hr]
      push_cast
      ring
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of, if_neg hM]

theorem rankOf_shortExactClass (P : ObjectProperty Xq.Modules)
    (hP : ∀ M, P M → Module.Finite Γ(Xq, ⊤) Γ(M, ⊤)) {M : Xq.Modules} (hM : P M) :
    rankOf P hP (P.shortExactClass M) = Module.finrank Γ(Xq, ⊤) Γ(M, ⊤) := by
  change FreeAbelianGroup.lift _ (FreeAbelianGroup.of M) = _
  rw [FreeAbelianGroup.lift_apply_of, if_pos hM]

/-- `Γ(𝒪, ⊤) = ℚ` is one-dimensional over `Γ(Spec ℚ, ⊤)`. -/
theorem finrank_unit :
    Module.finrank Γ(Xq, ⊤) Γ(unitQ, ⊤) = 1 := by
  let _ := isField_Γ.toField
  exact Module.finrank_self Γ(Xq, ⊤)

/-- The rank on `K(Spec ℚ)` of locally free sheaves. -/
abbrev rankLF : Xq.KGroup →+ ℤ :=
  rankOf Xq.isLocallyFreeOfFiniteRank fun _ ⟨q, _, hq⟩ ↦ finite_of_localGeneratorsData q hq

/-- The rank on the coherent `K(Spec ℚ)`. -/
abbrev rankCoh : Xq.CoherentSheafKGroup →+ ℤ :=
  rankOf Xq.isCoherent fun _ ⟨_, q, hq⟩ ↦ finite_of_localGeneratorsData q hq

/-- `[𝒪]` has rank `1` in `K(Spec ℚ)`, so `[𝒪] ≠ 0`; catches a quotient by too many
relations. Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem rankLF_unit :
    rankLF (Xq.isLocallyFreeOfFiniteRank.shortExactClass (SheafOfModules.unit _)) = 1 := by
  rw [rankOf_shortExactClass _ _ isLocallyFreeOfFiniteRank_unit, finrank_unit, Nat.cast_one]

/-- `[𝒪] ≠ 0` in `K(Spec ℚ)`; catches a quotient by too many relations.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
theorem kGroup_unit_ne_zero :
    (Xq.isLocallyFreeOfFiniteRank.shortExactClass (SheafOfModules.unit _) : Xq.KGroup) ≠ 0 :=
  fun h ↦ by
    have h1 := rankLF_unit
    rw [h, map_zero] at h1
    exact absurd h1 (by norm_num)

/-- `[𝒪] ≠ 0` in the coherent `K(Spec ℚ)` (it has rank `1`); catches a quotient by too
many relations. Catalogue: nt-con-codimension-filtration-on-k-theory. -/
theorem coherentSheafKGroup_unit_ne_zero :
    (Xq.isCoherent.shortExactClass (SheafOfModules.unit _) : Xq.CoherentSheafKGroup) ≠ 0 :=
  fun h ↦ by
    have h1 := rankOf_shortExactClass Xq.isCoherent
      (fun _ ⟨_, q, hq⟩ ↦ finite_of_localGeneratorsData q hq) isCoherent_unit
    rw [h, map_zero, finrank_unit] at h1
    exact absurd h1 (by norm_num)

theorem subsingleton_of_hasSupportCodimGE {M : Xq.Modules} {r : ℕ} (hr : r ≠ 0)
    (hM : M.HasSupportCodimGE r) (V : Xq.Opens) : Subsingleton Γ(M, V) := by
  obtain ⟨T, -, hT, hV⟩ := hM
  refine hV V (Set.disjoint_right.2 fun y hy _ ↦ hr ?_)
  have h := hT y hy
  rw [Order.coheight_eq_zero.2 fun z _ ↦ (Subsingleton.elim z y).le] at h
  exact_mod_cast nonpos_iff_eq_zero.1 h

theorem isZero_of_subsingleton {M : Xq.Modules} (h : ∀ V : Xq.Opens, Subsingleton Γ(M, V)) :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  have := h U
  ext x
  exact Subsingleton.elim _ _

theorem shortExactClass_eq_zero {M : Xq.Modules} (hM : IsZero M) :
    Xq.isCoherent.shortExactClass M = 0 := by
  by_cases hP : Xq.isCoherent M
  · have hS :
        (ShortComplex.mk (0 : M ⟶ M) (0 : M ⟶ M) (by simp only [Limits.comp_zero])).ShortExact :=
      { exact := ShortComplex.exact_of_isZero_X₂ _ hM, mono_f := hM.mono _, epi_g := hM.epi _ }
    have := KTheorySanity.shortExactClass_shortExact _ _ hS hP hP hP
    simpa only [left_eq_add] using this
  · exact KTheorySanity.shortExactClass_of_not _ _ hP

/-- `K^r(Spec ℚ) = 0` for `r ≥ 1`: the only point has codimension `0`. -/
theorem codimFiltration_eq_bot {r : ℕ} (hr : r ≠ 0) : Xq.codimFiltration r = ⊥ := by
  refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
  rintro c ⟨M, hM, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot]
  exact shortExactClass_eq_zero (isZero_of_subsingleton (subsingleton_of_hasSupportCodimGE hr hM))

/-- Degenerate case: `GK^r(Spec ℚ) = 0` for `r ≥ 1` (the only point has codimension `0`); catches
a support condition measuring dimension instead of codimension.
Catalogue: nt-con-associated-graded-group-of-k-x-with-its-tor-product. -/
theorem subsingleton_gradedKPiece_specRat {r : ℕ} (hr : r ≠ 0) :
    Subsingleton (Xq.gradedKPiece r) := by
  have : Subsingleton (Xq.codimFiltration r) := by
    rw [codimFiltration_eq_bot hr]
    infer_instance
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  induction b using QuotientAddGroup.induction_on with | H b => ?_
  rw [Subsingleton.elim a b]

/-- The rank `GK⁰(Spec ℚ) → ℤ`. -/
def rank0 : Xq.gradedKPiece 0 →+ ℤ :=
  QuotientAddGroup.lift _ (rankCoh.comp (Xq.codimFiltration 0).subtype) <| by
    intro x hx
    rw [AddSubgroup.mem_addSubgroupOf, codimFiltration_eq_bot (r := 0 + 1) (by omega),
      AddSubgroup.mem_bot] at hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, hx, map_zero]

/-- The class of `𝒪` in `GK⁰(Spec ℚ)`. -/
def oneK : Xq.gradedKPiece 0 :=
  QuotientAddGroup.mk ⟨Xq.isCoherent.shortExactClass (SheafOfModules.unit Xq.ringCatSheaf), by
    rw [codimFiltration_zero]
    trivial⟩

/-- `[𝒪]` has rank `1` in `GK⁰(Spec ℚ)`, so `[𝒪] ≠ 0` there; catches a graded piece
`K^0/K^0`. Catalogue: nt-con-associated-graded-group-of-k-x-with-its-tor-product. -/
theorem rank0_oneK : rank0 oneK = 1 := by
  change rankCoh (Xq.isCoherent.shortExactClass (SheafOfModules.unit _)) = 1
  rw [rankOf_shortExactClass _ _ isCoherent_unit, finrank_unit, Nat.cast_one]

/-- `[𝒪] ≠ 0` in `GK^•(Spec ℚ)` (in degree `0`); catches a graded group that kills
degree `0`. Catalogue: nt-con-associated-graded-group-of-k-x-with-its-tor-product. -/
theorem of_oneK_ne_zero : DirectSum.of Xq.gradedKPiece 0 oneK ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun y : Xq.GradedKGroup ↦ rank0 (y 0)) h
  simp only [DirectSum.of_eq_same, DirectSum.zero_apply, map_zero, rank0_oneK] at h1
  exact one_ne_zero h1

/-- Agreement with `Scheme.Modules.pushforward`: `𝒪_{closure x}` is the push-forward of the
structure sheaf of the reduced closed subscheme on `closure {x}`.
Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
theorem pointStructureSheaf_eq {X : Scheme.{u}} (x : X) :
    X.pointStructureSheaf x = (Scheme.Modules.pushforward (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {x}, isClosed_closure⟩).subschemeι).obj (SheafOfModules.unit _) :=
  rfl

/-- `τ` of a prime cycle `[closure x]` is `[𝒪_{closure x}]`; catches a sign or multiplicity error.
Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
theorem cycleToK_of_single (X : Scheme.{u}) [CompactSpace X] (c : AlgebraicCycle X ℤ) (x : X)
    (hx : c x = 1) (h0 : ∀ y, y ≠ x → c y = 0) :
    X.cycleToK c = X.isCoherent.shortExactClass (X.pointStructureSheaf x) := by
  rw [Scheme.cycleToK, AddMonoidHom.mk'_apply,
    finsum_eq_single _ x (fun y hy ↦ by rw [h0 y hy, zero_smul]), hx, one_smul]

/-- The degree-`r` map is the class of `τ c` modulo `K^{r+1}(X)`; catches a sign error.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem cycleToGradedKPiece_eq_mk (X : Scheme.{u}) [CompactSpace X] (r : ℕ) (c : X.cycles r) :
    ∃ h : X.cycleToK c ∈ X.codimFiltration r,
      X.cycleToGradedKPiece r c = QuotientAddGroup.mk ⟨X.cycleToK c, h⟩ :=
  ⟨_, rfl⟩

/-- The graded map sends `c ∈ C^r(X)` to the class of `τ c` in degree `r`; catches a sign error.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem cycleToGradedK_of (X : Scheme.{u}) [CompactSpace X] (r : ℕ) (c : X.cycles r) :
    X.cycleToGradedK (DirectSum.of (fun n ↦ X.cycles n) r c) =
      DirectSum.of X.gradedKPiece r (X.cycleToGradedKPiece r c) := by
  rw [Scheme.cycleToGradedK, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]

/-- `closure {x} = Spec ℚ`. -/
theorem closure_singleton_eq_top (x : Xq) :
    (⟨closure {x}, isClosed_closure⟩ : Closeds Xq) = ⊤ :=
  Closeds.ext (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ subset_closure rfl)

/-- The reduced closed subscheme on `closure {x}`. -/
abbrev pointIdeal (x : Xq) : Xq.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

/-- On `Spec ℚ` the closed subscheme `closure {x}` is all of `Spec ℚ`. -/
instance isIso_subschemeι (x : Xq) : IsIso (pointIdeal x).subschemeι :=
  (Scheme.isIso_subschemeι_iff_eq_bot _).2 (by
    rw [pointIdeal, closure_singleton_eq_top, Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.nilradical_eq_bot])

instance isIso_unitToPushforwardObjUnit (x : Xq) : IsIso (C := Xq.Modules)
    (SheafOfModules.unitToPushforwardObjUnit (pointIdeal x).subschemeι.toRingCatSheafHom) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦ ?_
  have hb : Function.Bijective ((pointIdeal x).subschemeι.app U) :=
    ConcreteCategory.bijective_of_isIso _
  exact (ConcreteCategory.isIso_iff_bijective _).2 hb

/-- `𝒪 ≅ 𝒪_{closure x}` on `Spec ℚ`. -/
def pointStructureSheafIso (x : Xq) : unitQ ≅ Xq.pointStructureSheaf x :=
  @asIso Xq.Modules _ _ _
    (SheafOfModules.unitToPushforwardObjUnit (pointIdeal x).subschemeι.toRingCatSheafHom)
    (isIso_unitToPushforwardObjUnit x)

/-- `𝒪_{closure x}` of the point of `Spec ℚ` is coherent; catches a point sheaf that is not
the structure sheaf of a closed subscheme (a skyscraper of infinite rank, say).
Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
theorem isCoherent_pointStructureSheaf (x : Xq) : Xq.isCoherent (Xq.pointStructureSheaf x) :=
  isCoherent_of_iso (pointStructureSheafIso x) isCoherent_unit

/-- Agreement with `Scheme.Modules.pushforward`: on `Spec ℚ`, `𝒪_{closure x}` is the push-forward of
`𝒪` along the identity (`closure {x}` is everything); catches a push-forward from the wrong
subscheme. Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
theorem nonempty_pointStructureSheaf_iso_pushforward (x : Xq) :
    Nonempty (Xq.pointStructureSheaf x ≅
      (Scheme.Modules.pushforward (𝟙 Xq)).obj (SheafOfModules.unit Xq.ringCatSheaf)) :=
  ⟨(pointStructureSheafIso x).symm ≪≫ (Scheme.Modules.pushforwardId Xq).symm.app _⟩

/-- `Γ(𝒪_{closure x}, ⊤)` is one-dimensional on `Spec ℚ`. -/
theorem finrank_pointStructureSheaf (x : Xq) :
    Module.finrank Γ(Xq, ⊤) Γ(Xq.pointStructureSheaf x, ⊤) = 1 := by
  let e := pointStructureSheafIso x
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (linTop e.inv) (linTop e.hom)
    (LinearMap.ext fun y ↦ inv_hom_app e ⊤ y)
    (LinearMap.ext fun y ↦ inv_hom_app e.symm ⊤ y))).trans finrank_unit

/-- The prime cycle `[Spec ℚ]`, multiplicity `1` at the only point. -/
def pointCycle : AlgebraicCycle Xq ℤ where
  toFun _ := 1
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' _ _ := ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩

/-- `τ [Spec ℚ] = [𝒪]` has rank `1`; catches a sign or multiplicity error in `τ`, or a
point sheaf of the wrong rank.
Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
theorem rankCoh_cycleToK_pointCycle : rankCoh (Xq.cycleToK pointCycle) = 1 := by
  rw [cycleToK_of_single Xq pointCycle default rfl fun y hy ↦ (hy (Subsingleton.elim _ _)).elim,
    rankOf_shortExactClass _ _ (isCoherent_pointStructureSheaf _), finrank_pointStructureSheaf,
    Nat.cast_one]

/-- `[Spec ℚ]` as a cycle of codimension `0`. -/
def pointCycle0 : Xq.cycles 0 :=
  ⟨pointCycle, fun x _ ↦ by
    rw [Nat.cast_zero]
    exact Order.coheight_eq_zero.2 fun z _ ↦ (Subsingleton.elim z x).le⟩

/-- The degree-`0` class of `τ [Spec ℚ]` has rank `1` in `GK⁰(Spec ℚ)`; catches a sign
error in `C^0 → GK^0`.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem rank0_cycleToGradedKPiece : rank0 (Xq.cycleToGradedKPiece 0 pointCycle0) = 1 :=
  rankCoh_cycleToK_pointCycle

/-- Degenerate case: on `Spec ℚ` the degree-`r` map vanishes for `r ≥ 1` (its target `GK^r` is
`0`). Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem cycleToGradedKPiece_specRat_eq_zero {r : ℕ} (hr : r ≠ 0) :
    Xq.cycleToGradedKPiece r = 0 := by
  have := subsingleton_gradedKPiece_specRat hr
  ext c
  exact Subsingleton.elim _ _

/-- The graded map sends `[Spec ℚ] ∈ C^0` to a class of rank `1` in degree `0`; catches a
sign error in `C^• → GK^•`.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem rank0_cycleToGradedK :
    rank0 (Xq.cycleToGradedK (DirectSum.of (fun n ↦ Xq.cycles n) 0 pointCycle0) 0) = 1 := by
  rw [cycleToGradedK_of, DirectSum.of_eq_same]
  exact rank0_cycleToGradedKPiece

/-- Rational equivalence is trivial in codimension `0` on every scheme, and every degree-`r` map
vanishes on `Spec ℚ` for `r ≥ 1`: the hypothesis of `chowToGradedK` holds on `Spec ℚ`. -/
theorem hratSpecRat : ∀ r, (Xq.rationalEquivalence r).addSubgroupOf (Xq.cycles r) ≤
    (Xq.cycleToGradedKPiece r).ker := by
  intro r c hc
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : Xq.rationalEquivalence 0 = ⊥ := by
      refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
      intro c hc
      obtain ⟨W, ι, _, _, _, f, _, hcod, _⟩ := hc
      exact (one_ne_zero (add_eq_zero.1 (hcod.trans Nat.cast_zero)).2).elim
    rw [AddSubgroup.mem_addSubgroupOf, h0, AddSubgroup.mem_bot] at hc
    rw [AddMonoidHom.mem_ker, show c = 0 from Subtype.ext hc, map_zero]
  · rw [cycleToGradedKPiece_specRat_eq_zero hr.ne']
    exact AddMonoidHom.mem_ker.2 rfl

/-- `CH^0(Spec ℚ) → GK⁰(Spec ℚ)` sends the class of `[Spec ℚ]` to a class of rank `1`;
catches a sign error in the descent to `CH^•`.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem rank0_chowToGradedK :
    rank0 (Xq.chowToGradedK hratSpecRat
      (DirectSum.of Xq.ChowGroup 0 (QuotientAddGroup.mk pointCycle0)) 0) = 1 := by
  rw [Scheme.chowToGradedK, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    QuotientAddGroup.lift_mk, DirectSum.of_eq_same]
  exact rank0_cycleToGradedKPiece

/-- Degenerate case: on `Spec ℚ` every class in `CH^r` with `r ≥ 1` maps to `0`.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
theorem chowToGradedK_specRat_of_ne_zero {r : ℕ} (hr : r ≠ 0) (y : Xq.ChowGroup r) :
    Xq.chowToGradedK hratSpecRat (DirectSum.of Xq.ChowGroup r y) = 0 := by
  rw [Scheme.chowToGradedK, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
  have := subsingleton_gradedKPiece_specRat hr
  rw [Subsingleton.elim (QuotientAddGroup.lift _ _ _ y) 0, map_zero]

end AlgebraicGeometry.KTheorySanity
