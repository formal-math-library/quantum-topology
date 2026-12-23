import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# The first cohomology of the circle with finite coefficients

If the first right derived functor of a left exact functor `G` vanishes on `F`, then `G` keeps
every short exact sequence that starts with `F` exact. For the sheaf `𝒞` of continuous functions to
the circle `ℝ/ℤ` the sequence `0 → ℤ/N → 𝒞 → 𝒞 → 0` is exact, but the identity of the circle is not
divisible by `N ≥ 2`. So the first direct image of `ℤ/N` along the map from the circle to a point is
not zero.
-/

noncomputable section

universe w

open CategoryTheory Limits Opposite TopologicalSpace

namespace ComplementaryLemmas

/-- If `H¹(RG(F)) = 0`, then `G` preserves the exactness of `0 → F → E → Q → 0`. -/
theorem epi_map_of_isZero_homology_one {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (G : C ⥤ D) [G.Additive]
    [EnoughInjectives C] [PreservesFiniteLimits G] (S : ShortComplex C) (hS : S.ShortExact)
    (h : IsZero ((DerivedCategory.Plus.homologyFunctor D 1).obj
      (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)))) :
    Epi (G.map S.g) := by
  obtain ⟨L, hL, hI, ⟨e₁⟩, ⟨e₂⟩⟩ := G.exists_rightDerivedFunctorPlus_obj_iso
    ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁) 0
  let M := (G.mapHomologicalComplex (.up ℤ)).obj L
  have hG : M.ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact h.of_iso (((DerivedCategory.homologyFunctor D 1).mapIso e₂ ≪≫
      (DerivedCategory.homologyFunctorFactors D 1).app M).symm)
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)] at hG
  have h₁ : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1)).eq_of_src _ _
  let e : L.cycles 0 ≅ S.X₁ := L.isoHomologyπ (-1) 0 (by simp) h₁ ≪≫
    ((DerivedCategory.homologyFunctorFactors C 0).app L).symm ≪≫
      (DerivedCategory.homologyFunctor C 0).mapIso e₁ ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app S.X₁
  have := hS.mono_f
  have := hS.epi_g
  -- `t : E ⟶ L⁰` extends the inclusion of `F`.
  let t : S.X₂ ⟶ L.X 0 := Injective.factorThru (e.inv ≫ L.iCycles 0) S.f
  have ht : S.f ≫ t = e.inv ≫ L.iCycles 0 := Injective.comp_factorThru _ _
  have ht' : S.f ≫ t ≫ L.d 0 1 = 0 := by rw [reassoc_of% ht, L.iCycles_d, comp_zero]
  let q : S.X₃ ⟶ L.X 1 := hS.exact.desc (t ≫ L.d 0 1) ht'
  have hq : S.g ≫ q = t ≫ L.d 0 1 := hS.exact.g_desc _ _
  have hq' : q ≫ L.d 1 2 = 0 := by
    rw [← cancel_epi S.g, reassoc_of% hq, L.d_comp_d, comp_zero, comp_zero]
  -- `E` is the fibre product of `Q` and `L⁰`.
  let φ : S.X₂ ⟶ pullback q (L.d 0 1) := pullback.lift S.g t hq
  have h₂ : φ ≫ pullback.fst _ _ = S.g := pullback.lift_fst _ _ _
  have h₃ : φ ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
  have hk : ∀ {A : C} (c : A ⟶ L.X 0), c ≫ L.d 0 1 = 0 → ∃ b : A ⟶ S.X₁, b ≫ S.f ≫ t = c :=
    fun c hc => ⟨L.liftCycles c 1 (by simp) hc ≫ e.hom, by rw [ht]; simp⟩
  have hφ : IsIso φ := by
    have : Mono φ := by
      refine Preadditive.mono_of_cancel_zero _ fun {A} a ha => ?_
      have h1 : a ≫ S.g = 0 := by
        rw [← h₂, reassoc_of% ha, zero_comp]
      have h2 : a ≫ t = 0 := by
        rw [← h₃, reassoc_of% ha, zero_comp]
      rw [← hS.exact.lift_f a h1, Category.assoc, ht, ← Category.assoc] at h2
      rw [← hS.exact.lift_f a h1, (cancel_mono e.inv).1 (((cancel_mono (L.iCycles 0)).1
        (h2.trans zero_comp.symm)).trans zero_comp.symm), zero_comp]
    have : Epi φ := by
      rw [epi_iff_surjective_up_to_refinements]
      intro A y
      obtain ⟨A', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi S.g (y ≫ pullback.fst _ _)
      obtain ⟨b, hb⟩ := hk (π ≫ y ≫ pullback.snd _ _ - x ≫ t) (by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc,
          ← pullback.condition, ← hq, ← reassoc_of% hx, sub_self])
      refine ⟨A', π, hπ, x + b ≫ S.f, pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, Category.assoc, h₂, hx, Preadditive.add_comp, Category.assoc, S.zero,
          comp_zero, add_zero]
      · rw [Category.assoc, Category.assoc, h₃, Preadditive.add_comp, Category.assoc, hb,
          add_sub_cancel]
    exact isIso_of_mono_of_epi φ
  have hp := (IsPullback.of_iso_pullback ⟨hq⟩ (asIso φ) h₂ h₃).map G
  rw [epi_iff_surjective_up_to_refinements]
  intro A a
  obtain ⟨A', π, hπ, x, hx⟩ := hG.exact_up_to_refinements (a ≫ G.map q)
    (show (a ≫ G.map q) ≫ G.map (L.d 1 2) = 0 by
      rw [Category.assoc, ← G.map_comp, hq', G.map_zero, comp_zero])
  exact ⟨A', π, hπ, hp.lift (π ≫ a) x ((Category.assoc _ _ _).trans hx),
    (hp.lift_fst _ _ _).symm⟩

/-- The points of `ℝ/ℤ` that `N` kills are the multiples of `1/N`. -/
theorem mem_range_toAddCircle {N : ℕ} [NeZero N] {x : UnitAddCircle} (hx : N • x = 0) :
    x ∈ Set.range (ZMod.toAddCircle : ZMod N → UnitAddCircle) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := N • r)).1 hx
  refine ⟨k, ?_⟩
  rw [ZMod.toAddCircle_intCast]
  congr 1
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp
  simpa [mul_comm] using hk

/-- The circle has no continuous map `f` to itself with `N f = id`, for `N ≥ 2`. -/
theorem not_exists_nsmul_eq_id {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ f : C(UnitAddCircle, UnitAddCircle), ∀ x, N • f x = x := by
  rintro ⟨f, hf⟩
  have : NeZero N := ⟨by omega⟩
  let c : UnitAddCircle := ZMod.toAddCircle (1 : ZMod N)
  have hc : N • c = 0 := by rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  let g : C(UnitAddCircle, UnitAddCircle) := ⟨fun x => f (x + c) - f x, by fun_prop⟩
  have hg : ∀ x, N • g x = c := fun x => by simp [g, smul_sub, hf]
  have hg' : ∀ x, g x = g 0 := fun x => by
    have hfin : (Set.range g).Finite := by
      refine ((Set.finite_range (ZMod.toAddCircle : ZMod N → UnitAddCircle)).image
        (fun y => y + g 0)).subset ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨g y - g 0, mem_range_toAddCircle (by rw [smul_sub, hg, hg, sub_self]),
        sub_add_cancel _ _⟩
    by_contra hx
    exact IsPreconnected.infinite_of_nontrivial (isPreconnected_range g.continuous)
      ⟨g x, ⟨x, rfl⟩, g 0, ⟨0, rfl⟩, hx⟩ hfin
  have h : ∀ k : ℕ, f (k • c) = f 0 + k • g 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, ← add_assoc, ← ih, ← hg' (k • c)]; simp [g]
  have h1 := h N
  rw [hc, hg, left_eq_add, ZMod.toAddCircle_eq_zero] at h1
  have := (ZMod.one_eq_zero_iff (n := N)).1 h1
  omega

/-- The presheaf `𝒞` of continuous functions to the circle. -/
def circlePresheaf (X : TopCat.{0}) : X.Presheaf AddCommGrpCat.{0} where
  obj U := .of C(U.unop, UnitAddCircle)
  map i := AddCommGrpCat.ofHom
    { toFun f := f.comp ⟨Set.inclusion (leOfHom i.unop), continuous_inclusion _⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

theorem isSheaf_circlePresheaf (X : TopCat.{0}) : (circlePresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)]
  exact TopCat.Presheaf.isSheaf_of_iso (F := (TopCat.sheafToTop (TopCat.of UnitAddCircle)).1)
    (NatIso.ofComponents (fun _ => { hom := ↾fun f => f.hom, inv := ↾fun f => TopCat.ofHom f })
      fun _ => rfl) (TopCat.sheafToTop (TopCat.of UnitAddCircle)).2

/-- The sheaf `𝒞` of continuous functions to the circle. -/
def circleSheaf (X : TopCat.{0}) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  ⟨circlePresheaf X, isSheaf_circlePresheaf X⟩

theorem nsmul_id_hom_app {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (N : ℕ) (U : (Opens X)ᵒᵖ)
    (s : F.obj.obj U) : (N • 𝟙 F : F ⟶ F).hom.app U s = N • s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    rfl

/-- Locally, a continuous function to the circle is divisible by `N`. -/
theorem epi_nsmul_circleSheaf (X : TopCat.{0}) {N : ℕ} (hN : N ≠ 0) :
    Epi (N • 𝟙 (circleSheaf X)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have : TopCat.Presheaf.IsLocallySurjective (N • 𝟙 (circleSheaf X)).hom := by
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U t x hx
    change C(U, UnitAddCircle) at t
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (t ⟨x, hx⟩ + ((1 / 2 : ℝ) : UnitAddCircle))
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r
    let V : Opens X := ⟨Subtype.val '' {y : U | t y ≠ r},
      U.2.isOpenMap_subtype_val _ (isOpen_compl_singleton.preimage t.continuous)⟩
    have hVU : V ≤ U := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hV : ∀ y : V, t ⟨y, hVU y.2⟩ ∈ e.target := by
      rintro ⟨_, y, hy, rfl⟩
      exact hy
    have hc : Continuous fun y : V => e.symm (t ⟨y, hVU y.2⟩) :=
      e.continuousOn_invFun.comp_continuous (t.continuous.comp (by fun_prop)) hV
    let s : C(V, UnitAddCircle) := ⟨fun y => ((e.symm (t ⟨y, hVU y.2⟩) / N : ℝ) : UnitAddCircle),
      Continuous.comp (g := ((↑) : ℝ → UnitAddCircle)) (AddCircle.continuous_mk' _)
        (hc.div_const _)⟩
    refine ⟨V, hVU, ⟨s, ?_⟩, ?_⟩
    · refine (nsmul_id_hom_app (circleSheaf X) N (op V) s).trans (ContinuousMap.ext fun y => ?_)
      change N • ((e.symm (t ⟨y, hVU y.2⟩) / N : ℝ) : UnitAddCircle) = t ⟨y, hVU y.2⟩
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN']
      exact e.right_inv (hV y)
    · refine ⟨⟨x, hx⟩, fun h => ?_, rfl⟩
      rw [h, left_eq_add] at hr
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hr
      have h1 : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by
        push_cast
        linarith [zsmul_eq_mul (1 : ℝ) k]
      have := Int.cast_injective h1
      omega
  have : Sheaf.IsLocallySurjective (N • 𝟙 (circleSheaf X)) := this
  exact Sheaf.epi_of_isLocallySurjective _

variable (X : TopCat.{0}) (N : ℕ) [NeZero N]

/-- The multiples of `1/N` as constant functions to the circle. -/
def torsionPresheafHom : (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} (ZMod N))) ⟶
    (circleSheaf X).obj where
  app U := AddCommGrpCat.ofHom
    { toFun a := (ContinuousMap.const _ (ZMod.toAddCircle a.down) : C(U.unop, UnitAddCircle))
      map_zero' := by ext; simp
      map_add' a b := by ext; simp }

theorem isLocallyInjective_torsionPresheafHom :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (torsionPresheafHom X N) where
  equalizerSieve_mem {U} a b h x hx := by
    have h1 := congrArg (fun f : C(U.unop, UnitAddCircle) => f ⟨x, hx⟩) h
    have h2 : a = b := ULift.ext _ _ (ZMod.toAddCircle_injective N h1)
    subst h2
    exact ⟨U.unop, 𝟙 _, rfl, hx⟩

/-- The map of the constant sheaf `ℤ/N` to `𝒞` that sends `1` to `1/N`. -/
def torsionHom : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (.of (ULift.{0} (ZMod N))) ⟶ circleSheaf X :=
  (presheafToSheaf _ _).map (torsionPresheafHom X N) ≫
    (sheafificationAdjunction _ _).counit.app (circleSheaf X)

theorem toSheafify_torsionHom :
    toSheafify (Opens.grothendieckTopology X) _ ≫ (torsionHom X N).hom =
      torsionPresheafHom X N := by
  let a := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  have h := (a.homEquiv _ (circleSheaf X)).apply_symm_apply (torsionPresheafHom X N)
  rw [a.homEquiv_counit, a.homEquiv_unit] at h
  exact h

instance : Mono (torsionHom X N) := by
  have := (Presheaf.isLocallyInjective_presheafToSheaf_map_iff (J := Opens.grothendieckTopology X)
    (torsionPresheafHom X N)).2 (isLocallyInjective_torsionPresheafHom X N)
  have : Mono ((presheafToSheaf (Opens.grothendieckTopology X) _).map
    (torsionPresheafHom X N)) := Sheaf.mono_of_isLocallyInjective _
  exact @mono_comp _ _ _ _ _ _ this _ _

theorem torsionHom_comp : torsionHom X N ≫ (N • 𝟙 (circleSheaf X)) = 0 := by
  have h : ∀ {P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}} (φ : P ⟶ (circleSheaf X).obj), N • φ = 0 →
      N • ((presheafToSheaf (Opens.grothendieckTopology X) _).map φ ≫
        (sheafificationAdjunction _ _).counit.app (circleSheaf X)) = 0 := fun φ hφ => by
    rw [← Preadditive.nsmul_comp, ← Functor.map_nsmul, hφ, Functor.map_zero, zero_comp]
  rw [Preadditive.comp_nsmul, Category.comp_id]
  refine h (torsionPresheafHom X N) (NatTrans.ext (funext fun U => ?_))
  rw [NatTrans.app_nsmul]
  refine ConcreteCategory.hom_ext _ _ fun a => ContinuousMap.ext fun x => ?_
  change N • ZMod.toAddCircle a.down = 0
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- The sequence `0 → ℤ/N → 𝒞 → 𝒞 → 0`, with multiplication by `N` on `𝒞`, is exact. -/
theorem shortExact_torsionHom : (ShortComplex.mk _ _ (torsionHom_comp X N)).ShortExact where
  exact := by
    let q := N • 𝟙 (circleSheaf X)
    let l : _ ⟶ kernel q := kernel.lift q (torsionHom X N) (torsionHom_comp X N)
    have hl : l ≫ kernel.ι q = torsionHom X N := kernel.lift_ι _ _ _
    have hi : ∀ U, Function.Injective ((kernel.ι q).hom.app U) := fun U => by
      have : Mono ((sheafToPresheaf _ _).map (kernel.ι q)) := inferInstance
      have := (NatTrans.mono_iff_mono_app ((sheafToPresheaf _ _).map (kernel.ι q))).1 this U
      exact (AddCommGrpCat.mono_iff_injective _).1 this
    have : TopCat.Presheaf.IsLocallySurjective l.hom := by
      rw [TopCat.Presheaf.isLocallySurjective_iff]
      intro U s x hx
      let f : C(U, UnitAddCircle) := (kernel.ι q).hom.app (op U) s
      have hf : ∀ y, N • f y = 0 := fun y => by
        have h1 : (kernel.ι q ≫ q).hom.app (op U) s = (0 : C(U, UnitAddCircle)) := by
          rw [kernel.condition]
          rfl
        have h2 : (kernel.ι q ≫ q).hom.app (op U) s = N • f := nsmul_id_hom_app _ _ _ _
        exact congrArg (fun g : C(U, UnitAddCircle) => g y) (h2.symm.trans h1)
      obtain ⟨a, ha⟩ := mem_range_toAddCircle (hf ⟨x, hx⟩)
      let T : Set UnitAddCircle := Set.range (ZMod.toAddCircle : ZMod N → _) \ {f ⟨x, hx⟩}
      have hT : IsClosed T := ((Set.finite_range _).subset Set.sdiff_subset).isClosed
      have hV : ∀ y, f y = f ⟨x, hx⟩ ↔ y ∉ f ⁻¹' T := fun y => by
        have := mem_range_toAddCircle (hf y)
        simp only [Set.mem_preimage, T, Set.mem_sdiff, this, true_and, Set.mem_singleton_iff,
          not_not]
      let V : Opens X := ⟨Subtype.val '' (f ⁻¹' T)ᶜ,
        U.2.isOpenMap_subtype_val _ (hT.preimage f.continuous).isOpen_compl⟩
      have hVU : V ≤ U := by
        rintro _ ⟨y, -, rfl⟩
        exact y.2
      refine ⟨V, hVU, ⟨(toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} (ZMod N))))).app (op V)
          (ULift.up a), hi _ ?_⟩, ⟨x, hx⟩, (hV _).1 rfl, rfl⟩
      have h1 := congrArg (fun φ : (Functor.const (Opens X)ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} (ZMod N))) ⟶ (circleSheaf X).obj =>
          φ.app (op V) (ULift.up a)) (toSheafify_torsionHom X N)
      rw [← hl] at h1
      refine h1.trans (ContinuousMap.ext fun y => ?_)
      have h2 := ConcreteCategory.congr_hom ((kernel.ι q).hom.naturality (homOfLE hVU).op) s
      refine Eq.trans ?_ (congrArg (fun g : C(V, UnitAddCircle) => g y) h2).symm
      obtain ⟨_, y, hy, rfl⟩ := y
      exact ha.trans ((hV y).2 hy).symm
    have : Sheaf.IsLocallySurjective l := this
    exact (ShortComplex.exact_iff_epi_kernel_lift _).2 (Sheaf.epi_of_isLocallySurjective l)
  mono_f := inferInstance
  epi_g := epi_nsmul_circleSheaf X (NeZero.ne N)

/-- The first direct image of `ℤ/N` along the map from the circle to a point is not zero, for
`N ≥ 2`. -/
theorem not_isZero_homology_one_circle {N : ℕ} (hN : 2 ≤ N) {S Y : TopCat.{0}} [Unique Y]
    (e : S ≃ₜ UnitAddCircle) (f : S ⟶ Y)
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})]
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})]
    [((Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{0} (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology S)).Additive] :
    ¬ IsZero ((DerivedCategory.Plus.homologyFunctor _ 1).obj
      (((Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{0} (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology S)).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ((constantSheaf _ AddCommGrpCat.{0}).obj
            (.of (ULift.{0} (ZMod N))))))) := by
  intro h
  have : NeZero N := ⟨by omega⟩
  let G := (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology S)
  have h1 : Epi (G.map (N • 𝟙 (circleSheaf S))) :=
    epi_map_of_isZero_homology_one G _ (shortExact_torsionHom S N) h
  have h2 := (TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y)
    (G.map (N • 𝟙 (circleSheaf S)))).2 h1
  obtain ⟨V, _, ⟨s, hs⟩, hV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 h2 ⊤
    (⟨fun x => e x, by fun_prop⟩ : C((Opens.map f).obj ⊤, UnitAddCircle)) default trivial
  let s' : C((Opens.map f).obj V, UnitAddCircle) := s
  have hx : ∀ x : S, x ∈ (Opens.map f).obj V := fun x => by
    change f x ∈ V
    rwa [Subsingleton.elim (f x) default]
  refine not_exists_nsmul_eq_id hN ⟨s'.comp ⟨fun x => ⟨e.symm x, hx _⟩, by fun_prop⟩, fun x => ?_⟩
  have h3 := (nsmul_id_hom_app (circleSheaf S) N (op ((Opens.map f).obj V)) s).symm.trans hs
  exact (congrArg (fun g : C((Opens.map f).obj V, UnitAddCircle) => g ⟨e.symm x, hx _⟩) h3).trans
    (e.apply_symm_apply x)

end ComplementaryLemmas
