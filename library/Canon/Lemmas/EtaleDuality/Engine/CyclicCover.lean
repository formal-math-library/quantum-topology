import Canon.Lemmas.ComplementaryLemmas.EtalePush.AffineLift
import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.EtaleDuality.Engine.KernelExtension
import Canon.Lemmas.EtaleDuality.Noetherian.VanishingLocus

/-!
# The extension of a cyclic cover

Let `V' ⟶ V` be an étale cover with cyclic Galois group of order `n`, and `κ` a ring of
characteristic `n`. Every étale sheaf `F` of `κ`-modules on `V` has an extension by itself that
becomes trivial on `V'`: its sections are the pairs of a section `x` of `F` on the cover and a
section `c` of `F` with `g x = x + c`, where `g` is the generator of the Galois group.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

section Local

variable {κ : Type u} [CommRing κ] {V : Scheme.{u}} {F G H : EtaleSheaf κ V}

/-- Sections over the members of a disjoint cover come from a section. -/
theorem exists_map_eq_of_disjoint (F : EtaleSheaf κ V) {ι : Type*} {W : V.Etale} {Z : ι → V.Etale}
    (w : ∀ i, Z i ⟶ W) [∀ i, Mono (w i).left] (hw : ⋃ i, Set.range (w i).left = .univ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (w i).left) (Set.range (w j).left))
    (t : ∀ i, F.obj.obj (op (Z i))) : ∃ s, ∀ i, F.obj.map (w i).op s = t i := by
  obtain ⟨s, hs, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2
      (isSheafFor_forget F ((ofArrows_mem_smallEtaleTopology_iff w).2 hw))) t fun i j Y a b h ↦ by
    obtain rfl | hij := eq_or_ne i j
    · rw [show a = b from MorphismProperty.Over.Hom.ext
        ((cancel_mono (w i).left).1 (congrArg (·.left) h))]
    · exact eq_of_isEmpty F Y ⟨fun y ↦ Set.disjoint_left.1 (hdisj i j hij) ⟨a.left y, rfl⟩
        ⟨b.left y, (congrArg (fun k ↦ k.left y) h).symm⟩⟩ _ _
  exact ⟨s, hs⟩

/-- Sections are equal if they are equal on a cover. -/
theorem eq_of_forall_map_eq {ι : Type*} {W : V.Etale} {Z : ι → V.Etale} (w : ∀ i, Z i ⟶ W)
    (hw : ⋃ i, Set.range (w i).left = .univ) {a b : F.obj.obj (op W)}
    (h : ∀ i, F.obj.map (w i).op a = F.obj.map (w i).op b) : a = b := by
  refine ((Presieve.isSheafFor_iff_generate _).2 (isSheafFor_forget F
    ((ofArrows_mem_smallEtaleTopology_iff w).2 hw))).isSeparatedFor.ext ?_
  rintro _ _ ⟨i⟩
  exact h i

/-- A sequence of étale sheaves is exact if it is exact locally. -/
theorem exact_of_locally (f : F ⟶ G) (g : G ⟶ H) (hfg : f ≫ g = 0)
    (h : ∀ (U : V.Etale) (x : G.obj.obj (op U)), g.hom.app _ x = 0 → ∀ u : U.left,
      ∃ (Z : V.Etale) (q : Z ⟶ U), u ∈ Set.range q.left ∧
        ∃ y, f.hom.app (op Z) y = G.obj.map q.op x) : (ShortComplex.mk f g hfg).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  refine (Sheaf.isLocallySurjective_iff_epi' _ _).1 ⟨fun {U} y ↦ ?_⟩
  let k : kernel g ⟶ G := kernel.ι g
  have hk (Z : V.Etaleᵒᵖ) : Function.Injective (k.hom.app Z) :=
    (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
      (inferInstanceAs (Mono ((sheafToPresheaf _ _).map k))) Z)
  refine (mem_smallEtaleTopology_iff _).2 fun u ↦ ?_
  obtain ⟨Z, q, hq, z, hz⟩ := h U (k.hom.app _ y)
    (congrArg (fun a ↦ a.hom.app (op U) y) (kernel.condition g)) u
  refine ⟨Z, q, ⟨z, hk _ ?_⟩, hq⟩
  refine (congrArg (fun a ↦ a.hom.app (op Z) z) (kernel.lift_ι g f hfg)).trans (hz.trans ?_)
  exact (NatTrans.naturality_apply k.hom q.op y).symm

/-- A morphism of étale sheaves is zero on the cokernel of another one if its sections come locally
from sections. -/
theorem comp_cokernel_π_eq_zero (f : F ⟶ H) (g : G ⟶ H)
    (h : ∀ (U : V.Etale) (x : F.obj.obj (op U)) (u : U.left), ∃ (Z : V.Etale) (q : Z ⟶ U),
      u ∈ Set.range q.left ∧ ∃ y, g.hom.app (op Z) y = f.hom.app (op Z) (F.obj.map q.op x)) :
    f ≫ cokernel.π g = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  refine eq_zero_of_forall_mem fun u ↦ ?_
  obtain ⟨Z, q, hq, y, hy⟩ := h _ x u
  refine ⟨Z, q, ?_, hq⟩
  refine (NatTrans.naturality_apply (f ≫ cokernel.π g).hom q.op x).symm.trans ?_
  refine (congrArg ((cokernel.π g).hom.app (op Z)) hy.symm).trans ?_
  exact congrArg (fun a ↦ a.hom.app (op Z) y) (cokernel.condition g)

end Local

/-- A cyclic étale cover of order `n`, given by its base changes. -/
structure CyclicCover (V : Scheme.{u}) (n : ℕ) where
  /-- The base change of the cover to an étale scheme. -/
  functor : V.Etale ⥤ V.Etale
  isContinuous : functor.IsContinuous V.smallEtaleTopology V.smallEtaleTopology
  /-- The projection from the cover. -/
  proj : functor ⟶ 𝟭 _
  /-- The generator of the Galois group. -/
  shift : functor ⟶ functor
  shift_proj : shift ≫ proj = proj
  exists_splitting (U : V.Etale) (x : U.left) : ∃ (Z : V.Etale) (f : Z ⟶ U)
    (σ : ZMod n → (Z ⟶ functor.obj Z)), x ∈ Set.range f.left ∧
      (∀ i, σ i ≫ proj.app Z = 𝟙 Z) ∧ (∀ i, σ i ≫ shift.app Z = σ (i + 1)) ∧
        ⋃ i, Set.range (σ i).left = Set.univ ∧
          ∀ i j, i ≠ j → Disjoint (Set.range (σ i).left) (Set.range (σ j).left)

namespace CyclicCover

variable {V : Scheme.{u}} {n : ℕ} (T : CyclicCover V n) (κ : Type u) [CommRing κ]

instance : T.functor.IsContinuous V.smallEtaleTopology V.smallEtaleTopology :=
  T.isContinuous

/-- The sheaves of sections on the cover. -/
abbrev sections : EtaleSheaf κ V ⥤ EtaleSheaf κ V :=
  T.functor.sheafPushforwardContinuous (ModuleCat.{u} κ) V.smallEtaleTopology V.smallEtaleTopology

instance : (T.sections κ).Additive where

/-- The inclusion of the sections into the sections on the cover. -/
def incl : 𝟭 (EtaleSheaf κ V) ⟶ T.sections κ :=
  Functor.sheafPushforwardContinuousNatTrans T.proj (ModuleCat.{u} κ) _ _

/-- The action of the generator of the Galois group on the sections on the cover. -/
def gen : T.sections κ ⟶ T.sections κ :=
  Functor.sheafPushforwardContinuousNatTrans T.shift (ModuleCat.{u} κ) _ _

/-- The difference of the generator and the identity on the sections on the cover. -/
def diff : T.sections κ ⟶ T.sections κ :=
  T.gen κ - 𝟙 _

variable {κ} {F : EtaleSheaf κ V} {U Z : V.Etale}

/-- The inclusion of the sections is their inverse image under the projection. -/
theorem incl_app_apply (x : F.obj.obj (op U)) :
    ((T.incl κ).app F).hom.app (op U) x = F.obj.map (T.proj.app U).op x :=
  rfl

/-- The difference of a section on the cover. -/
theorem diff_app_apply (x : F.obj.obj (op (T.functor.obj U))) :
    ((T.diff κ).app F).hom.app (op U) x = F.obj.map (T.shift.app U).op x - x :=
  rfl

variable (F)

/-- The difference is zero on the sections that come from the base. -/
theorem incl_comp_diff : (T.incl κ).app F ≫ (T.diff κ).app F = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  refine (T.diff_app_apply (U := U.unop) (F.obj.map (T.proj.app U.unop).op x)).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp, ← NatTrans.comp_app, shift_proj, sub_self]
  rfl

instance : Mono ((T.incl κ).app F) := by
  refine (sheafToPresheaf _ _).mono_of_mono_map ((NatTrans.mono_iff_mono_app _).2 fun U ↦
    (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_))
  replace hx : F.obj.map (T.proj.app U.unop).op x = 0 := hx
  refine eq_zero_of_forall_mem fun u ↦ ?_
  obtain ⟨Z, q, σ, hq, h₁, -⟩ := T.exists_splitting _ u
  refine ⟨Z, q, ?_, hq⟩
  have h : q = (σ 0 ≫ T.functor.map q) ≫ T.proj.app U.unop := by
    rw [Category.assoc, T.proj.naturality, reassoc_of% h₁ 0, Functor.id_map]
  rw [h]
  exact (Functor.map_comp_apply F.obj _ _ x).trans ((congrArg _ hx).trans (map_zero _))

variable {F} in
/-- The restriction of a section that comes from the base to a part of the cover. -/
theorem map_map_proj {σ : Z ⟶ T.functor.obj Z} (h : σ ≫ T.proj.app Z = 𝟙 Z)
    (x : F.obj.obj (op Z)) : F.obj.map σ.op (F.obj.map (T.proj.app Z).op x) = x :=
  (Functor.map_comp_apply F.obj _ _ x).symm.trans ((congrArg (fun f ↦ F.obj.map f.op x) h).trans
    (congrArg (· x) (congrArg ModuleCat.Hom.hom (F.obj.map_id (op Z)))))

/-- The sections on the cover that are invariant under the generator come from the base. -/
theorem exact_incl_diff : (ShortComplex.mk _ _ (T.incl_comp_diff F)).Exact := by
  refine exact_of_locally _ _ _ fun U (x : F.obj.obj (op (T.functor.obj U))) hx u ↦ ?_
  obtain ⟨Z, q, σ, hq, h₁, h₂, h₃, -⟩ := T.exists_splitting U u
  refine ⟨Z, q, hq, F.obj.map (σ 0 ≫ T.functor.map q).op x, ?_⟩
  replace hx : F.obj.map (T.shift.app U).op x = x := sub_eq_zero.1 hx
  have h (i : ZMod n) : F.obj.map (σ i ≫ T.functor.map q).op x =
      F.obj.map (σ 0 ≫ T.functor.map q).op x := by
    have h (i : ZMod n) : F.obj.map (σ (i + 1) ≫ T.functor.map q).op x =
        F.obj.map (σ i ≫ T.functor.map q).op x := by
      rw [← h₂, Category.assoc, ← T.shift.naturality, ← Category.assoc, op_comp,
        Functor.map_comp_apply, hx]
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
    simpa using Function.Periodic.int_mul_eq
      (f := fun i ↦ F.obj.map (σ i ≫ T.functor.map q).op x) (c := 1) h m
  exact eq_of_forall_map_eq σ h₃ fun i ↦ (T.map_map_proj (h₁ i) _).trans
    ((h i).symm.trans (Functor.map_comp_apply _ _ _ _))

/-- Locally all sections are differences of sections on the cover. -/
theorem incl_comp_cokernel_π_diff [CharP κ n] :
    (T.incl κ).app F ≫ cokernel.π ((T.diff κ).app F) = 0 := by
  refine comp_cokernel_π_eq_zero _ _ fun U (x : F.obj.obj (op U)) u ↦ ?_
  obtain ⟨Z, q, σ, hq, h₁, h₂, h₃, h₄⟩ := T.exists_splitting U u
  have (i : ZMod n) : Mono (σ i).left := by
    have : (σ i).left ≫ (T.proj.app Z).left = 𝟙 _ := congrArg (·.left) (h₁ i)
    exact (SplitMono.mk _ this).mono
  obtain ⟨y, hy⟩ := exists_map_eq_of_disjoint F σ h₃ h₄
    fun i ↦ ZMod.castHom dvd_rfl κ i • F.obj.map q.op x
  refine ⟨Z, q, hq, y, eq_of_forall_map_eq σ h₃ fun i ↦ ?_⟩
  refine (map_sub (F.obj.map (σ i).op).hom (F.obj.map (T.shift.app Z).op y) y).trans
    (Eq.trans ?_ (T.map_map_proj (h₁ i) _).symm)
  have h : F.obj.map (σ i).op (F.obj.map (T.shift.app Z).op y) = F.obj.map (σ (i + 1)).op y := by
    rw [← Functor.map_comp_apply, ← op_comp, h₂]
  refine (congrArg₂ (· - ·) (h.trans (hy _)) (hy i)).trans ?_
  rw [map_add, map_one, add_smul, one_smul, add_sub_cancel_left]
  rfl

variable (κ) [CharP κ n]

/-- The extension of all étale sheaves of `κ`-modules that belongs to a cyclic cover. -/
def extension : SelfExtension (EtaleSheaf κ V) :=
  .ofKernel (D := T.diff κ) (i := (T.incl κ).app) (fun f ↦ (T.incl κ).naturality f)
    T.incl_comp_diff T.exact_incl_diff fun F ↦ T.incl_comp_cokernel_π_diff F

variable {κ}

open EtaleComplex in
/-- The direct image is compatible with the actions of the extensions of a cyclic cover and of its
base change. -/
theorem map_actionPlus_app {Y : Scheme.{u}} (f : Y ⟶ V) (T' : CyclicCover Y n)
    (τ : f.etaleBaseChange ⋙ T'.functor ⟶ T.functor ⋙ f.etaleBaseChange)
    (h₁ : ∀ U, τ.app U ≫ f.etaleBaseChange.map (T.proj.app U) = T'.proj.app _)
    (h₂ : ∀ U, τ.app U ≫ f.etaleBaseChange.map (T.shift.app U) = T'.shift.app _ ≫ τ.app U)
    (K : EtaleComplex κ Y) :
    ShiftedHom.map ((T'.extension κ).actionPlus.app K : ShiftedHom K K (1 : ℤ)) (push κ f) =
      (T.extension κ).actionPlus.app ((push κ f).obj K) := by
  let θ : EtaleSheaf.push κ f ⋙ T.sections κ ⟶ T'.sections κ ⋙ EtaleSheaf.push κ f :=
    { app G := ⟨Functor.whiskerRight (NatTrans.op τ) G.obj⟩
      naturality G H φ := Sheaf.hom_ext (NatTrans.ext (funext fun U ↦
        (φ.hom.naturality (τ.app U.unop).op).symm)) }
  have h₃ (G : EtaleSheaf κ Y) : (T.incl κ).app ((EtaleSheaf.push κ f).obj G) ≫ θ.app G =
      (EtaleSheaf.push κ f).map ((T'.incl κ).app G) :=
    Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ (G.obj.map_comp _ _).symm.trans
      (congrArg (fun f ↦ G.obj.map f.op) (h₁ U.unop))))
  have h₄ (G : EtaleSheaf κ Y) : (T.diff κ).app ((EtaleSheaf.push κ f).obj G) ≫ θ.app G =
      θ.app G ≫ (EtaleSheaf.push κ f).map ((T'.diff κ).app G) :=
    Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ by
      have h : G.obj.map (f.etaleBaseChange.map (T.shift.app U.unop)).op ≫
          G.obj.map (τ.app U.unop).op = G.obj.map (τ.app U.unop).op ≫
            G.obj.map (T'.shift.app (f.etaleBaseChange.obj U.unop)).op := by
        rw [← G.obj.map_comp, ← op_comp, h₂, op_comp, G.obj.map_comp]
      refine (Preadditive.sub_comp _ _ _).trans (Eq.trans ?_
        (Preadditive.comp_sub _ _ _).symm)
      exact congrArg₂ (· - ·) h ((Category.id_comp _).trans (Category.comp_id _).symm)))
  obtain ⟨θ', h₅, h₆⟩ := SelfExtension.exists_ofKernel_map (D := T.diff κ) (i := (T.incl κ).app)
    (fun f ↦ (T.incl κ).naturality f) T.incl_comp_diff T.exact_incl_diff
    (fun F ↦ T.incl_comp_cokernel_π_diff F) (D' := T'.diff κ) (j := (T'.incl κ).app)
    (fun f ↦ (T'.incl κ).naturality f) T'.incl_comp_diff T'.exact_incl_diff
    (fun F ↦ T'.incl_comp_cokernel_π_diff F) θ h₃ h₄
  exact (T.extension κ).map_actionPlus_app (T'.extension κ) _ θ' h₅ h₆ K

end CyclicCover

end EtaleDuality
