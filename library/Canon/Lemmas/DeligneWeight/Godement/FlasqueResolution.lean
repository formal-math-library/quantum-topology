/-
The cohomology of a sheaf of abelian groups by a flasque resolution.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Topology.Sheaves.Flasque

/-!
# Sheaf cohomology by flasque resolutions

The cohomology `CategoryTheory.Sheaf.H F n` of a sheaf `F` of abelian groups on a topological space
is that of the global sections of each resolution of `F` by flasque sheaves.

## Main results

* `ComparisonTheorems.DeligneWeight.exists_ker_addMonoidHom_ext`: the groups `Ext A F n` by a resolution
  of `F` without higher extensions.
* `ComparisonTheorems.DeligneWeight.isFlasque_of_injective`: injective sheaves are flasque.
* `ComparisonTheorems.DeligneWeight.subsingleton_H_of_isFlasque`: flasque sheaves have no higher
  cohomology.
* `ComparisonTheorems.DeligneWeight.nonempty_ker_addEquiv_H`,
  `ComparisonTheorems.DeligneWeight.exists_ker_addMonoidHom_H`: the cohomology of a sheaf by a flasque
  resolution, in the degree `0` and in the degrees above.
-/

open CategoryTheory TopologicalSpace Opposite Limits Abelian

universe w v u

namespace ComparisonTheorems.DeligneWeight

section Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A : C}

/-- **Extensions by an acyclic resolution.**  Let `K` be a resolution of `F` such that there are no
extensions of positive degree of `A` by its terms.  Then the extensions of `A` by `F` of the degree
`n + 1` are the maps from `A` to `K (n + 1)` that go to zero, up to those that come from `K n`. -/
theorem exists_ker_addMonoidHom_ext (n : ℕ) {F : C} {K : ℕ → C}
    (hK : ∀ q m, Subsingleton (Ext A (K q) (m + 1))) (ε : F ⟶ K 0) [Mono ε]
    (d : ∀ q, K q ⟶ K (q + 1)) (w0 : ε ≫ d 0 = 0) (w : ∀ q, d q ≫ d (q + 1) = 0)
    (h0 : (ShortComplex.mk _ _ w0).Exact) (h : ∀ q, (ShortComplex.mk _ _ (w q)).Exact) :
    ∃ φ : (Preadditive.rightComp A (d (n + 1))).ker →+ Ext A F (n + 1),
      Function.Surjective φ ∧ ∀ z, φ z = 0 ↔ ∃ y, y ≫ d n = z.1 := by
  let S := ShortComplex.mk ε (cokernel.π ε) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  -- `K 1 → K 2 → …` is a resolution of the cokernel of `ε`
  let ε' : cokernel ε ⟶ K 1 := cokernel.desc ε (d 0) w0
  have hε' : Mono ε' := (ShortComplex.exact_iff_mono_cokernel_desc _).1 h0
  have hπ : cokernel.π ε ≫ ε' = d 0 := cokernel.π_desc _ _ _
  have w0' : ε' ≫ d 1 = 0 := by
    rw [← cancel_epi (cokernel.π ε), ← Category.assoc, hπ, w 0, comp_zero]
  have h0' : (ShortComplex.mk _ _ w0').Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₁ := ShortComplex.mk _ _ (w 0))
      (S₂ := ShortComplex.mk _ _ w0')
      { τ₁ := cokernel.π ε, τ₂ := 𝟙 _, τ₃ := 𝟙 _
        comm₁₂ := by simpa using hπ }).1 (h 0)
  have hx (m : ℕ) (x : Ext A F (m + 1)) : ∃ y : Ext A (cokernel ε) m,
      y.comp hS.extClass rfl = x :=
    Ext.covariant_sequence_exact₁ _ hS x ((hK 0 m).elim _ _) rfl
  cases n with
  | zero =>
    have hl (z : (Preadditive.rightComp A (d 1)).ker) : ∃ s, s ≫ ε' = z.1 :=
      ⟨h0'.lift z.1 z.2, h0'.lift_f _ _⟩
    choose l hl using hl
    refine ⟨AddMonoidHom.mk' (fun z => (Ext.mk₀ (l z)).comp hS.extClass rfl) fun z z' => ?_,
      fun x => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · rw [← Ext.add_comp, ← Ext.mk₀_add]
      congr 2
      rw [← cancel_mono ε', Preadditive.add_comp, hl, hl, hl]
      rfl
    · obtain ⟨y, rfl⟩ := hx 0 x
      obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      let z : (Preadditive.rightComp A (d 1)).ker :=
        ⟨s ≫ ε', (Category.assoc _ _ _).trans ((congrArg _ w0').trans comp_zero)⟩
      exact ⟨z, congrArg (fun s => (Ext.mk₀ s).comp hS.extClass rfl) ((cancel_mono ε').1 (hl z))⟩
    · obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS _ rfl hz
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [Ext.mk₀_comp_mk₀] at hy
      refine ⟨y, ?_⟩
      rw [← hl, ← (Ext.mk₀_bijective _ _).1 hy, Category.assoc]
      exact congrArg _ hπ.symm
    · rintro ⟨y, hy⟩
      have : l z = y ≫ S.g := (cancel_mono ε').1 <| (hl z).trans <| hy.symm.trans <| by
        rw [Category.assoc]
        exact congrArg _ hπ.symm
      change (Ext.mk₀ (l z)).comp hS.extClass rfl = 0
      rw [this, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
  | succ n =>
    obtain ⟨φ, hφ, hφ'⟩ := exists_ker_addMonoidHom_ext n (fun q => hK (q + 1)) ε'
      (fun q => d (q + 1)) w0' (fun q => w (q + 1)) h0' fun q => h (q + 1)
    refine ⟨(hS.extClass.postcomp A rfl).comp φ, fun x => ?_, fun z =>
      Iff.trans ⟨fun hz => ?_, fun hz => ?_⟩ (hφ' z)⟩
    · obtain ⟨y, rfl⟩ := hx (n + 1) x
      obtain ⟨z, rfl⟩ := hφ y
      exact ⟨z, rfl⟩
    · obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS _ rfl hz
      rw [← hy, (hK 0 n).elim y 0, Ext.zero_comp]
    · exact (congrArg (hS.extClass.postcomp A rfl) hz).trans (map_zero _)

end Ext

variable {X : TopCat.{u}}

/-- The sheaves of abelian groups on a space. -/
abbrev GroupSheaf (X : TopCat.{u}) : Type (u + 1) :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- A monomorphism of sheaves is injective on sections. -/
theorem injective_app_of_mono {F G : GroupSheaf X} (f : F ⟶ G) [Mono f] (U : (Opens X)ᵒᵖ) :
    Function.Injective (f.hom.app U) := by
  have : Mono ((sheafToPresheaf _ _).map f) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this U)

/-- A complex of sheaves is exact if the sections that go to zero come locally from sections. -/
theorem exact_of_exists_map_eq {S : ShortComplex (GroupSheaf X)}
    (h : ∀ (U : Opens X) (s : S.X₂.obj.obj (op U)), S.g.hom.app (op U) s = 0 → ∀ x ∈ U,
      ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧
        ∃ r, S.f.hom.app (op V) r = S.X₂.obj.map (homOfLE hV).op s) : S.Exact := by
  refine (ShortComplex.exact_iff_epi_kernel_lift _).2 <|
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).1 <|
      (TopCat.Presheaf.isLocallySurjective_iff _).2 fun U t x hx => ?_
  have hg : (kernel.ι S.g ≫ S.g).hom.app (op U) t = 0 := by
    rw [kernel.condition]
    rfl
  obtain ⟨V, hV, hxV, r, hr⟩ := h U ((kernel.ι S.g).hom.app (op U) t) hg x hx
  refine ⟨V, hV, ⟨r, injective_app_of_mono (kernel.ι S.g) (op V) ?_⟩, hxV⟩
  have hl : (kernel.lift S.g S.f S.zero ≫ kernel.ι S.g).hom.app (op V) r =
      S.f.hom.app (op V) r := by
    rw [kernel.lift_ι]
  exact hl.trans (hr.trans
    (ConcreteCategory.congr_hom ((kernel.ι S.g).hom.naturality (homOfLE hV).op) t).symm)

/-- **Injective sheaves are flasque.** -/
theorem isFlasque_of_injective (F : GroupSheaf X) [Injective F] :
    TopCat.Presheaf.IsFlasque F.obj where
  epi {U V} i := by
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun s => ?_
    -- the sections over `W` are the maps from the sheaf that `W` generates
    let P : Opens X ⥤ GroupSheaf X :=
      yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf _ _
    let e (W : Opens X) : (P.obj W ⟶ F) ≃ F.obj.obj (op W) :=
      ((sheafificationAdjunction _ AddCommGrpCat.{u}).homEquiv _ F).trans
        (((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv _ _).trans yonedaEquiv)
    have he (f : P.obj U.unop ⟶ F) : e V.unop (P.map i.unop ≫ f) = F.obj.map i (e U.unop f) := by
      have h1 := Adjunction.homEquiv_naturality_left (sheafificationAdjunction _ AddCommGrpCat.{u})
        (((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).map (yoneda.map i.unop)) f
      have h2 := Adjunction.homEquiv_naturality_left (AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ)
        (yoneda.map i.unop) ((sheafificationAdjunction _ AddCommGrpCat.{u}).homEquiv _ F f)
      exact (congrArg yonedaEquiv ((congrArg _ h1).trans h2)).trans
        (yonedaEquiv_naturality _ i.unop).symm
    have : Mono (P.map i.unop) := by
      have (W : (Opens X)ᵒᵖ) : Mono ((((Functor.whiskeringRight _ _ _).obj
          AddCommGrpCat.free).map (yoneda.map i.unop)).app W) :=
        inferInstanceAs (Mono (AddCommGrpCat.free.map ((yoneda.map i.unop).app W)))
      have : Mono (((Functor.whiskeringRight _ _ _).obj
          AddCommGrpCat.free).map (yoneda.map i.unop)) := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((presheafToSheaf _ _).map _))
    refine ⟨e U.unop (Injective.factorThru ((e V.unop).symm s) (P.map i.unop)), ?_⟩
    rw [← he, Injective.comp_factorThru, Equiv.apply_symm_apply]

variable [HasExt.{w} (GroupSheaf X)]

/-- **Flasque sheaves have no cohomology** above the degree `0`. -/
theorem subsingleton_H_of_isFlasque (n : ℕ) (F : GroupSheaf X)
    (hF : TopCat.Presheaf.IsFlasque F.obj) : Subsingleton (Sheaf.H F (n + 1)) := by
  obtain ⟨P⟩ := EnoughInjectives.presentation F
  let S := ShortComplex.mk P.f (cokernel.π P.f) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hI : TopCat.Presheaf.IsFlasque S.X₂.obj := isFlasque_of_injective P.J
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
  cases n with
  | zero =>
    have hT : IsTerminal (⊤ : Opens X) := isTerminalTop
    obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).1
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := ⊤) hS) (Sheaf.H.equiv₀ S.X₃ hT y)
    have hy : y = Sheaf.H.map S.g 0 ((Sheaf.H.equiv₀ S.X₂ hT).symm t) :=
      ((AddEquiv.eq_symm_apply _).2 ht.symm).trans (Sheaf.H.equiv₀_symm_naturality hT S.g t).symm
    rw [hy, Sheaf.H.map_apply, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n =>
    have := subsingleton_H_of_isFlasque n S.X₃
      (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS)
    rw [Subsingleton.elim y 0, Ext.zero_comp]

variable {F : GroupSheaf X} {K : ℕ → GroupSheaf X}

/-- The cohomology of a sheaf in the degree `0` consists of the global sections of the first term of
a resolution that go to zero. -/
theorem nonempty_ker_addEquiv_H (ε : F ⟶ K 0) [Mono ε] (d : K 0 ⟶ K 1) (w : ε ≫ d = 0)
    (h : (ShortComplex.mk _ _ w).Exact) :
    Nonempty ((d.hom.app (op ⊤)).hom.ker ≃+ Sheaf.H F 0) := by
  let f : F.obj.obj (op ⊤) →+ (d.hom.app (op ⊤)).hom.ker :=
    (ε.hom.app (op ⊤)).hom.codRestrict _ fun s =>
      congrArg (fun φ : F ⟶ K 1 => φ.hom.app (op ⊤) s) w
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => injective_app_of_mono ε _ (congrArg Subtype.val hst), fun z => ?_⟩
    obtain ⟨s, hs⟩ := TopCat.Sheaf.sections_exact_of_left_exact (U := ⊤) h ‹_› z.1 z.2
    exact ⟨s, Subtype.ext hs⟩
  exact ⟨(AddEquiv.ofBijective f hf).symm.trans (Sheaf.H.equiv₀ F isTerminalTop).symm⟩

/-- **The cohomology of a sheaf by a flasque resolution** `K`, in the degree `n + 1`: the global
sections of `K (n + 1)` that go to zero, up to those that come from `K n`. -/
theorem exists_ker_addMonoidHom_H (n : ℕ) (hK : ∀ q, TopCat.Presheaf.IsFlasque (K q).obj)
    (ε : F ⟶ K 0) [Mono ε] (d : ∀ q, K q ⟶ K (q + 1)) (w0 : ε ≫ d 0 = 0)
    (w : ∀ q, d q ≫ d (q + 1) = 0) (h0 : (ShortComplex.mk _ _ w0).Exact)
    (h : ∀ q, (ShortComplex.mk _ _ (w q)).Exact) :
    ∃ φ : ((d (n + 1)).hom.app (op ⊤)).hom.ker →+ Sheaf.H F (n + 1), Function.Surjective φ ∧
      ∀ z, φ z = 0 ↔ ∃ y, (d n).hom.app (op ⊤) y = z.1 := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_ker_addMonoidHom_ext n
    (fun q m => subsingleton_H_of_isFlasque m (K q) (hK q)) ε d w0 w h0 h
  let A : GroupSheaf X := (constantSheaf _ AddCommGrpCat.{u}).obj (.of (ULift ℤ))
  let e (G : GroupSheaf X) : (A ⟶ G) ≃+ G.obj.obj (op ⊤) :=
    Ext.addEquiv₀.symm.trans (Sheaf.H.equiv₀ G isTerminalTop)
  have he {G G' : GroupSheaf X} (f : A ⟶ G) (g : G ⟶ G') :
      e G' (f ≫ g) = g.hom.app (op ⊤) (e G f) :=
    (congrArg (Sheaf.H.equiv₀ G' isTerminalTop) (Ext.mk₀_comp_mk₀ f g).symm).trans
      (Sheaf.H.equiv₀_naturality isTerminalTop g (Ext.mk₀ f)).symm
  have he' {G G' : GroupSheaf X} (s) (g : G ⟶ G') :
      (e G).symm s ≫ g = (e G').symm (g.hom.app (op ⊤) s) := by
    rw [AddEquiv.eq_symm_apply, he, AddEquiv.apply_symm_apply]
  let f : ((d (n + 1)).hom.app (op ⊤)).hom.ker →+ (Preadditive.rightComp A (d (n + 1))).ker :=
    ((e (K (n + 1))).symm.toAddMonoidHom.comp (AddSubgroup.subtype _)).codRestrict _ fun z =>
      (he' z.1 (d (n + 1))).trans ((congrArg _ z.2).trans (map_zero _))
  refine ⟨φ.comp f, fun x => ?_, fun z => (hφ' (f z)).trans ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hφ x
    exact ⟨⟨e _ z.1, (he z.1 (d (n + 1))).symm.trans ((congrArg _ z.2).trans (map_zero _))⟩,
      congrArg φ (Subtype.ext ((e (K (n + 1))).symm_apply_apply z.1))⟩
  · rintro ⟨y, hy⟩
    exact ⟨e _ y, (he y (d n)).symm.trans ((AddEquiv.eq_symm_apply _).1 hy)⟩
  · rintro ⟨y, hy⟩
    exact ⟨(e _).symm y, (he' y (d n)).trans (congrArg _ hy)⟩

end ComparisonTheorems.DeligneWeight
