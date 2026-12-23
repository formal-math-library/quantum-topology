import Canon.Lemmas.ComplementaryLemmas.SConstructible.Connected
import Canon.Lemmas.Topology.Sheaves.LocalSystem.GermFamily
import Canon.Lemmas.Topology.Sheaves.LocalSystem.Transport
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Covering.Quotient

/-!
# Extensions of constant sheaves

A surjective map of sheaves of vector spaces whose kernel is constant is a covering of étalé
spaces. So on a simply connected and locally path-connected space sections lift along it, and an
extension of constant sheaves is constant.

## Main results

* `ComplementaryLemmas.ConstantSheaf.isCoveringMap_etaleMap`
* `ComplementaryLemmas.ConstantSheaf.surjective_app_top`
* `ComplementaryLemmas.ConstantSheaf.constant_of_shortExact`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Presheaf TopCat.Sheaf

noncomputable section

namespace ComplementaryLemmas.ConstantSheaf

variable {K : Type u} [Field K] {X : TopCat.{u}}

/-- The map of étalé spaces of a map of sheaves. -/
def etaleMap {F G : X.Sheaf (ModuleCat.{u} K)} (g : F ⟶ G) (e : EtaleSpace F.presheaf) :
    EtaleSpace G.presheaf :=
  ⟨e.base, (stalkFunctor (ModuleCat.{u} K) e.base).map g.hom e.germ⟩

/-- The map of étalé spaces of a map of sheaves is continuous. -/
theorem continuous_etaleMap {F G : X.Sheaf (ModuleCat.{u} K)} (g : F ⟶ G) :
    Continuous (etaleMap g) := by
  refine EtaleSpace.continuous_mk (γ := EtaleSpace.base) (EtaleSpace.continuous_base _) fun e ↦ ?_
  obtain ⟨U, hU, s, hs⟩ := F.presheaf.exists_germ_eq e.germ
  refine ⟨U, g.hom.app (op U) s, hU, ?_⟩
  filter_upwards [e.eventually_nhds hU s hs] with e' he' hb
  obtain ⟨h, he'⟩ := he'
  rw [he']
  exact stalkFunctor_map_germ_apply U e'.base h g.hom s

/-- The map of étalé spaces of a map of sheaves is open. -/
theorem isOpenMap_etaleMap {F G : X.Sheaf (ModuleCat.{u} K)} (g : F ⟶ G) :
    IsOpenMap (etaleMap g) := by
  refine IsOpenMap.of_nhds_le fun e N hN ↦ ?_
  obtain ⟨U, hU, s, hs⟩ := F.presheaf.exists_germ_eq e.germ
  -- near `e` the étalé space consists of the germs of `s`
  have hc : Continuous fun y : U ↦ (⟨y, F.presheaf.germ U y y.2 s⟩ : EtaleSpace F.presheaf) :=
    EtaleSpace.continuous_mk continuous_subtype_val fun y ↦ ⟨U, s, y.2, .of_forall fun _ _ ↦ rfl⟩
  have he : (⟨e.base, F.presheaf.germ U e.base hU s⟩ : EtaleSpace F.presheaf) = e := by rw [hs]
  have hN' := hc.continuousAt (x := ⟨e.base, hU⟩) |>.preimage_mem_nhds (by rw [he]; exact hN)
  rw [nhds_subtype, Filter.mem_comap] at hN'
  obtain ⟨V, hV, hVN⟩ := hN'
  have hg : (etaleMap g e).germ = G.presheaf.germ U e.base hU (g.hom.app (op U) s) := by
    rw [← stalkFunctor_map_germ_apply U e.base hU g.hom s, hs]
    rfl
  filter_upwards [(etaleMap g e).eventually_nhds hU (g.hom.app (op U) s) hg.symm,
    (EtaleSpace.continuous_base G.presheaf).continuousAt.preimage_mem_nhds hV] with e' he' hV'
  obtain ⟨h, he'⟩ := he'
  have hmem : etaleMap g ⟨e'.base, F.presheaf.germ U e'.base h s⟩ ∈ N :=
    hVN (a := ⟨e'.base, h⟩) hV'
  have e₁ : etaleMap g ⟨e'.base, F.presheaf.germ U e'.base h s⟩ = e' := by
    obtain ⟨y, b⟩ := e'
    exact congrArg (EtaleSpace.mk y)
      ((stalkFunctor_map_germ_apply U y h g.hom s).trans he'.symm)
  exact e₁ ▸ hmem

variable {S : ShortComplex (X.Sheaf (ModuleCat.{u} K))}

/-- The stalks of a short exact sequence of sheaves. -/
theorem shortExact_stalk (hS : S.ShortExact) (x : X) :
    (S.map (TopCat.Sheaf.forget (ModuleCat.{u} K) X ⋙ stalkFunctor (ModuleCat.{u} K) x)).ShortExact :=
  hS.map_of_exact _

/-- The germ at `x` of the global section of the middle term that is given by an element of the
frame of the kernel. -/
def shift (f : S.X₁ ⟶ S.X₂) (φ : Frame S.X₁ ⊤) (x : X) :
    φ.fiber →ₗ[K] S.X₂.presheaf.stalk x :=
  (φ.sec ≫ f.hom.app (op ⊤) ≫ S.X₂.presheaf.germ ⊤ x (Opens.mem_top x)).hom

/-- The vector space of a frame of the kernel acts on the étalé space by translations. -/
@[reducible] def translations (f : S.X₁ ⟶ S.X₂) (φ : Frame S.X₁ ⊤) :
    AddAction φ.fiber (EtaleSpace S.X₂.presheaf) where
  vadd a e := ⟨e.base, shift f φ e.base a + e.germ⟩
  zero_vadd e := congrArg (EtaleSpace.mk e.base) (by rw [map_zero, zero_add])
  add_vadd a a' e := congrArg (EtaleSpace.mk e.base) (by rw [map_add, add_assoc]; rfl)

/-- The germs of the frame of the kernel are the kernel on stalks. -/
theorem shift_eq (φ : Frame S.X₁ ⊤) (x : X) (a : φ.fiber) :
    shift S.f φ x a = (S.map (TopCat.Sheaf.forget (ModuleCat.{u} K) X ⋙
      stalkFunctor (ModuleCat.{u} K) x)).f (φ.equiv x (Opens.mem_top x) a) :=
  (stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x) S.f.hom (φ.sec a)).symm

/-- The frame of the kernel is embedded in the stalks of the middle term. -/
theorem injective_shift (hS : S.ShortExact) (φ : Frame S.X₁ ⊤) (x : X) :
    Function.Injective (shift S.f φ x) := fun a b h ↦
  (φ.equiv x (Opens.mem_top x)).injective ((shortExact_stalk hS x).moduleCat_injective_f
    ((shift_eq φ x a).symm.trans (h.trans (shift_eq φ x b))))

/-- Two germs of the middle term with the same image differ by an element of the frame. -/
theorem exists_shift_add_eq (hS : S.ShortExact) (φ : Frame S.X₁ ⊤) {x : X}
    {b b' : S.X₂.presheaf.stalk x}
    (h : (stalkFunctor (ModuleCat.{u} K) x).map S.g.hom b =
      (stalkFunctor (ModuleCat.{u} K) x).map S.g.hom b') : ∃ a, shift S.f φ x a + b' = b := by
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 (shortExact_stalk hS x).exact (b - b')
    ((map_sub _ b b').trans (sub_eq_zero.2 h))
  refine ⟨(φ.equiv x (Opens.mem_top x)).symm c, ?_⟩
  rw [shift_eq]
  have hc' := (congrArg (S.map (TopCat.Sheaf.forget (ModuleCat.{u} K) X ⋙
    stalkFunctor (ModuleCat.{u} K) x)).f
      ((φ.equiv x (Opens.mem_top x)).apply_symm_apply c)).trans hc
  exact (congrArg (· + b') hc').trans (sub_add_cancel b b')

/-- The elements of the frame of the kernel vanish in the quotient. -/
theorem map_shift_add (φ : Frame S.X₁ ⊤) {x : X} (a : φ.fiber) (b : S.X₂.presheaf.stalk x) :
    (stalkFunctor (ModuleCat.{u} K) x).map S.g.hom (shift S.f φ x a + b) =
      (stalkFunctor (ModuleCat.{u} K) x).map S.g.hom b := by
  have h : (stalkFunctor (ModuleCat.{u} K) x).map S.g.hom (shift S.f φ x a) = 0 :=
    (congrArg (S.map (TopCat.Sheaf.forget (ModuleCat.{u} K) X ⋙
      stalkFunctor (ModuleCat.{u} K) x)).g (shift_eq φ x a)).trans
        (ShortComplex.moduleCat_zero_apply _ _)
  exact (map_add _ _ _).trans ((congrArg (· + _) h).trans (zero_add _))

/-- **A surjective map of sheaves with a constant kernel is a covering of étalé spaces.** -/
theorem isCoveringMap_etaleMap (hS : S.ShortExact) (φ : Frame S.X₁ ⊤) :
    IsCoveringMap (etaleMap S.g) := by
  let := translations S.f φ
  have hex (x : X) := shortExact_stalk hS x
  have : IsAddQuotientCoveringMap (etaleMap S.g) φ.fiber := {
    toIsQuotientMap := (isOpenMap_etaleMap S.g).isQuotientMap (continuous_etaleMap S.g) (by
      rintro ⟨x, c⟩
      obtain ⟨b, hb⟩ := (hex x).moduleCat_surjective_g c
      exact ⟨⟨x, b⟩, congrArg (EtaleSpace.mk x) hb⟩)
    continuous_const_vadd := fun a ↦ by
      refine EtaleSpace.continuous_mk (γ := EtaleSpace.base) (EtaleSpace.continuous_base _)
        fun e ↦ ?_
      obtain ⟨U, hU, s, hs⟩ := S.X₂.presheaf.exists_germ_eq e.germ
      refine ⟨U, S.X₂.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (S.f.hom.app (op ⊤) (φ.sec a)) + s, hU, ?_⟩
      filter_upwards [e.eventually_nhds hU s hs] with e' he' hb
      obtain ⟨h, he'⟩ := he'
      rw [he', map_add, S.X₂.presheaf.germ_res_apply]
      rfl
    apply_eq_iff_mem_orbit := by
      rintro ⟨x, b⟩ ⟨y, b'⟩
      constructor
      · intro h
        obtain rfl : x = y := congrArg EtaleSpace.base h
        obtain ⟨a, ha⟩ := exists_shift_add_eq hS φ (EtaleSpace.germ_eq h)
        exact ⟨a, congrArg (EtaleSpace.mk x) ha⟩
      · rintro ⟨a, ha⟩
        obtain rfl : y = x := congrArg EtaleSpace.base ha
        obtain rfl := EtaleSpace.germ_eq ha
        exact congrArg (EtaleSpace.mk y) (map_shift_add φ a b')
    disjoint := fun e ↦ by
      obtain ⟨U, hU, s, hs⟩ := S.X₂.presheaf.exists_germ_eq e.germ
      refine ⟨_, e.eventually_nhds hU s hs, ?_⟩
      rintro a ⟨_, ⟨⟨y, b⟩, ⟨h, hb⟩, rfl⟩, ⟨h', hb'⟩⟩
      refine injective_shift hS φ y ((add_eq_right (b := b)).1 ?_ |>.trans (map_zero _).symm)
      exact hb'.trans hb.symm }
  exact this.isCoveringMap

/-- **On a simply connected and locally path-connected space global sections lift along a
surjective map of sheaves with a constant kernel.** -/
theorem surjective_app_top [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hS : S.ShortExact) (φ : Frame S.X₁ ⊤) : Function.Surjective (S.g.hom.app (op ⊤)) := by
  intro c
  let v : C(X, EtaleSpace S.X₃.presheaf) :=
    ⟨fun x ↦ ⟨x, S.X₃.presheaf.germ ⊤ x (Opens.mem_top x) c⟩, EtaleSpace.continuous_mk
      continuous_id fun x ↦ ⟨⊤, c, Opens.mem_top x, .of_forall fun _ _ ↦ rfl⟩⟩
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨b₀, hb₀⟩ := (shortExact_stalk hS x₀).moduleCat_surjective_g
    (S.X₃.presheaf.germ ⊤ x₀ (Opens.mem_top x₀) c)
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ := (isCoveringMap_etaleMap hS φ).existsUnique_continuousMap_lifts v x₀
    ⟨x₀, b₀⟩ (congrArg (EtaleSpace.mk x₀) hb₀)
  obtain ⟨g, hg⟩ := EtaleSpace.exists_eq_mk (γ := id) (Γ := Γ)
    fun x ↦ congrArg EtaleSpace.base (congrFun hΓ x)
  have hc : Continuous fun x ↦ (⟨id x, g x⟩ : EtaleSpace S.X₂.presheaf) := hg ▸ Γ.continuous
  obtain ⟨s, hs, -⟩ := S.X₂.existsUnique_section_of_germs (U := ⊤) (fun y _ ↦ g y) fun y _ ↦ by
    obtain ⟨U, s, hU, hs⟩ := EtaleSpace.exists_section hc y
    obtain ⟨N, hN, hNo, hy⟩ := mem_nhds_iff.1 (Filter.inter_mem hs (U.isOpen.mem_nhds hU))
    refine ⟨⟨N, hNo⟩, le_top, S.X₂.presheaf.map (homOfLE fun z hz ↦ (hN hz).2).op s, hy,
      fun z hz ↦ ?_⟩
    rw [S.X₂.presheaf.germ_res_apply]
    exact ((hN hz).1 (hN hz).2).symm
  refine ⟨s, TopCat.Presheaf.section_ext S.X₃ _ _ _ fun x hx ↦ ?_⟩
  have e := congrFun hΓ x
  rw [Function.comp_apply, hg] at e
  exact ((stalkFunctor_map_germ_apply ⊤ x hx S.g.hom s).symm.trans
    (congrArg _ (hs x hx))).trans (EtaleSpace.germ_eq e)

/-- A constant sheaf has a frame over the whole space. -/
theorem nonempty_frame {F : X.Sheaf (ModuleCat.{u} K)} (h : constant K X F) :
    Nonempty (Frame F ⊤) := by
  obtain ⟨V, ⟨e⟩⟩ := (constant_iff F).1 h
  exact ⟨(unitFrame V).ofIso ((TopCat.Sheaf.forget (ModuleCat.{u} K) X).mapIso e.symm)⟩

/-- **On a simply connected and locally path-connected space an extension of constant sheaves is
constant.** -/
theorem constant_of_shortExact [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hS : S.ShortExact) (h₁ : constant K X S.X₁) (h₃ : constant K X S.X₃) :
    constant K X S.X₂ := by
  obtain ⟨φ⟩ := nonempty_frame h₁
  obtain ⟨ψ⟩ := nonempty_frame h₃
  obtain ⟨r, hr⟩ := (S.g.hom.app (op ⊤)).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_app_top hS φ))
  let σ : ψ.fiber →ₗ[K] S.X₂.presheaf.obj (op ⊤) := r ∘ₗ ψ.sec.hom
  refine isConstant_of_frame_top ⟨ModuleCat.of K (φ.fiber × ψ.fiber),
    ModuleCat.ofHom (((S.f.hom.app (op ⊤)).hom ∘ₗ φ.sec.hom).coprod σ), fun x hx ↦ ?_⟩
  have hσ (c : ψ.fiber) : (stalkFunctor (ModuleCat.{u} K) x).map S.g.hom
      (S.X₂.presheaf.germ ⊤ x hx (σ c)) = ψ.equiv x hx c :=
    (stalkFunctor_map_germ_apply ⊤ x hx S.g.hom (σ c)).trans
      (congrArg (S.X₃.presheaf.germ ⊤ x hx) (LinearMap.congr_fun hr (ψ.sec c)))
  have hp (a : φ.fiber) (c : ψ.fiber) : S.X₂.presheaf.germ ⊤ x hx
      (S.f.hom.app (op ⊤) (φ.sec a) + σ c) =
        shift S.f φ x a + S.X₂.presheaf.germ ⊤ x hx (σ c) := map_add _ _ _
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun b ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun ac h ↦ ?_
    obtain ⟨a, c⟩ := ac
    replace h := (hp a c).symm.trans h
    have hc : c = 0 := (ψ.equiv x hx).map_eq_zero_iff.1 ((hσ c).symm.trans
      ((map_shift_add φ a _).symm.trans ((congrArg _ h).trans (map_zero _))))
    subst hc
    rw [map_zero, map_zero, add_zero] at h
    rw [injective_shift hS φ x (h.trans (map_zero _).symm)]
    rfl
  · obtain ⟨a, ha⟩ := exists_shift_add_eq hS φ (b := b)
      (b' := S.X₂.presheaf.germ ⊤ x hx
        (σ ((ψ.equiv x hx).symm ((stalkFunctor (ModuleCat.{u} K) x).map S.g.hom b))))
      (by rw [hσ]; exact ((ψ.equiv x hx).apply_symm_apply _).symm)
    exact ⟨(a, _), (hp a _).trans ha⟩

end ComplementaryLemmas.ConstantSheaf
