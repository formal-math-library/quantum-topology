/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.SystemFinite
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImage
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.OpenCover
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections
import Canon.Lemmas.FurtherProofs.LineExtension.OpenParts

/-!
# The direct image of a line bundle on a stack with finitely many charts

## Main results

* `AlgebraicGeometry.StackModule.existsUnique_pullSection`: compatible sections of a line bundle on
  an open cover of a part of the base glue.
* `AlgebraicGeometry.StackModule.exists_isDirectImage`: a line bundle on a stack with finitely many
  charts has a quasi-coherent direct image.
-/

noncomputable section

universe u w

open CategoryTheory Functor Limits TopologicalSpace

namespace AlgebraicGeometry

/-- The inverse image of a function along a composite. -/
theorem Scheme.Hom.appLE_app {S T X : Scheme.{u}} {f : S ⟶ T} {q : T ⟶ X} {q' : S ⟶ X}
    (h : f ≫ q = q') {V : X.Opens} (hV : q' ⁻¹ᵁ V ≤ f ⁻¹ᵁ q ⁻¹ᵁ V) (r : Γ(X, V)) :
    f.appLE _ _ hV (q.app V r) = q'.app V r := by
  subst h
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE]

namespace Scheme.Modules

variable {S T : Scheme.{u}} (f : S ⟶ T) {N : T.Modules} {F : S.Modules}

/-- A map from an inverse image is given by its values on inverse images of sections. -/
theorem exists_hom_of_pullbackSection (t : ∀ V : T.Opens, Γ(N, V) →+ Γ(F, f ⁻¹ᵁ V))
    (hres : ∀ {V W : T.Opens} (h : W ≤ V) (x : Γ(N, V)),
      t W (N.res h x) = F.res (f.preimage_mono h) (t V x))
    (hsmul : ∀ (V : T.Opens) (r : Γ(T, V)) (x : Γ(N, V)), t V (r • x) = f.app V r • t V x) :
    ∃ φ : (pullback f).obj N ⟶ F, ∀ (V : T.Opens) (x : Γ(N, V)),
      φ.app (f ⁻¹ᵁ V) (pullbackSectionHom f N le_rfl x) = t V x := by
  let ψ : N ⟶ (pushforward f).obj F := homOfSections t hres hsmul
  refine ⟨((pullbackPushforwardAdjunction f).homEquiv _ _).symm ψ, fun V x => ?_⟩
  have h := congr(($(((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply ψ)).app V x)
  rw [Adjunction.homEquiv_unit] at h
  exact (congrArg _ (res_self _)).trans h

end Scheme.Modules

namespace StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{u} Y] {π : Y ⥤ Over B} [π.IsFiberedInGroupoids]
  {M : Cocone π} {L : StackModule π} (hL : L.IsLineBundle)

include hL

/-- **Compatible sections on an open cover of a part of the base glue.** -/
theorem existsUnique_pullSection {y : Y} {U : (π.obj y).left.Opens} {I : Type u} {x : I → Y}
    (m : ∀ i, x i ⟶ y) [∀ i, IsOpenImmersion (π.map (m i)).left]
    (hU : ∀ i, ⊤ ≤ (π.map (m i)).left ⁻¹ᵁ U)
    (hm : ∀ q ∈ U, ∃ i, q ∈ Set.range (π.map (m i)).left) (t : ∀ i, Γ(L.obj (x i), ⊤))
    (ht : ∀ {i j : I} {z : Y} (f : z ⟶ x i) (g : z ⟶ x j), f ≫ m i = g ≫ m j →
      StatementNotions.restrictSection L f (t i) = StatementNotions.restrictSection L g (t j)) :
    ∃! t₀ : Γ(L.obj y, U), ∀ i, L.pullSection (m i) (hU i) t₀ = t i := by
  obtain ⟨z, k, hk, rfl⟩ := LineExtension.exists_opensRange_eq y U
  choose l hl using fun i => exists_lift_of_range_subset k (m i) (by
    rintro _ ⟨q, rfl⟩
    exact hU i (Set.mem_univ q))
  have hV : ⊤ ≤ (π.map k).left ⁻¹ᵁ (π.map k).left.opensRange := fun q _ => ⟨q, rfl⟩
  have (i : I) : IsOpenImmersion (π.map (l i)).left := by
    have : IsOpenImmersion ((π.map (l i)).left ≫ (π.map k).left) := by
      rw [← Over.comp_left, ← π.map_comp, hl]
      infer_instance
    exact .of_comp _ (π.map k).left
  have key (i : I) (t₀ : Γ(L.obj y, (π.map k).left.opensRange)) :
      StatementNotions.restrictSection L (l i) (L.pullSection k hV t₀) =
        L.pullSection (m i) (hU i) t₀ :=
    (pullSection_comp hV hL (hl i).symm le_top (hU i) t₀).symm
  obtain ⟨t₁, ht₁, ht₁'⟩ := existsUnique_of_openCover hL l (fun q => by
    obtain ⟨i, r, hr⟩ := hm _ (hV (Set.mem_univ q))
    refine ⟨i, r, (π.map k).left.isOpenEmbedding.injective (Eq.trans ?_ hr)⟩
    rw [← hl i, π.map_comp]
    rfl) t fun f g _ h => ht f g (by rw [← hl, ← hl, reassoc_of% h])
  obtain ⟨t₀, rfl⟩ := (bijective_pullSection k hV).2 t₁
  exact ⟨t₀, fun i => (key i t₀).symm.trans (ht₁ i), fun t' h' =>
    (bijective_pullSection k hV).1 (ht₁' _ fun i => (key i t').trans (h' i))⟩

omit [π.IsFiberedInGroupoids] hL in
variable (L M) in
/-- The inverse image of sections along a map of families, as a map of modules on the scheme. -/
def pushMap {a b : Y} (f : a ⟶ b) : (pushforward (toPoint M b)).obj (L.obj b) ⟶
    (pushforward (toPoint M a)).obj (L.obj a) :=
  homOfSections (fun V => L.pullSection f (preimage_toPoint_le V f))
    (fun {V V'} h s => by
      have h' := (toPoint M b).preimage_mono h
      have h'' := (toPoint M a).preimage_mono h
      exact (pullSection_res (preimage_toPoint_le V' f) h' s).trans
        (res_pullSection (preimage_toPoint_le V f) h'' s).symm)
    fun V r s => by
      refine (pullSection_smul (preimage_toPoint_le V f) ((toPoint M b).app V r) s).trans ?_
      congr 1
      exact Scheme.Hom.appLE_app (map_toPoint f) _ r

omit [π.IsFiberedInGroupoids] hL in
/-- Sections over finitely many charts that agree on further objects are those of a quasi-coherent
module. -/
theorem exists_module_of_charts {I : Type u} [Finite I] {x : I → Y} {p : I → I → Y}
    (φ : ∀ i j, p i j ⟶ x i) (ψ : ∀ i j, p i j ⟶ x j)
    (hx : ∀ i, QuasiCompact (toPoint M (x i)) ∧ QuasiSeparated (toPoint M (x i)))
    (hp : ∀ i j, QuasiCompact (toPoint M (p i j)) ∧ QuasiSeparated (toPoint M (p i j))) :
    ∃ (N : M.pt.left.Modules) (_ : N.IsQuasicoherent)
      (e : ∀ i V, Γ(N, V) →+ Γ(L.obj (x i), toPoint M (x i) ⁻¹ᵁ V)),
      (∀ i {V W} (h : W ≤ V) s, e i W (N.res h s) =
        (L.obj (x i)).res ((toPoint M (x i)).preimage_mono h) (e i V s)) ∧
      (∀ i V (r : Γ(M.pt.left, V)) s, e i V (r • s) = (toPoint M (x i)).app V r • e i V s) ∧
      (∀ i j V s, L.pullSection (φ i j) (preimage_toPoint_le V _) (e i V s) =
        L.pullSection (ψ i j) (preimage_toPoint_le V _) (e j V s)) ∧
      ∀ (V : M.pt.left.Opens) (t : ∀ i, Γ(L.obj (x i), toPoint M (x i) ⁻¹ᵁ V)),
        (∀ i j, L.pullSection (φ i j) (preimage_toPoint_le V _) (t i) =
          L.pullSection (ψ i j) (preimage_toPoint_le V _) (t j)) → ∃! s, ∀ i, e i V s = t i := by
  let P (i : I) : M.pt.left.Modules := (pushforward (toPoint M (x i))).obj (L.obj (x i))
  let R (r : I × I) : M.pt.left.Modules :=
    (pushforward (toPoint M (p r.1 r.2))).obj (L.obj (p r.1 r.2))
  have (i : I) : (P i).IsQuasicoherent :=
    have := (hx i).1
    have := (hx i).2
    isQuasicoherent_pushforward_obj _
  have (r : I × I) : (R r).IsQuasicoherent :=
    have := (hp r.1 r.2).1
    have := (hp r.1 r.2).2
    isQuasicoherent_pushforward_obj _
  have := isQuasicoherent_pi P
  have := isQuasicoherent_pi R
  let d₁ : ∏ᶜ P ⟶ ∏ᶜ R := Pi.lift fun r => Pi.π P r.1 ≫ pushMap M L (φ r.1 r.2)
  let d₂ : ∏ᶜ P ⟶ ∏ᶜ R := Pi.lift fun r => Pi.π P r.2 ≫ pushMap M L (ψ r.1 r.2)
  let e (i : I) : kernel (d₁ - d₂) ⟶ P i := kernel.ι (d₁ - d₂) ≫ Pi.π P i
  refine ⟨kernel (d₁ - d₂), isQuasicoherent_kernel _, fun i V => ((e i).app V).hom,
    fun i V W h s => (res_app (e i) h s).symm, fun i V r s => Hom.app_smul (e i) r s,
    fun i j V s => ?_, fun V t ht => ?_⟩
  · have h : kernel.ι (d₁ - d₂) ≫ d₁ = kernel.ι (d₁ - d₂) ≫ d₂ := by
      rw [← sub_eq_zero, ← Preadditive.comp_sub, kernel.condition]
    have h₁ : d₁ ≫ Pi.π R (i, j) = Pi.π P i ≫ pushMap M L (φ i j) := Pi.lift_π _ _
    have h₂ : d₂ ≫ Pi.π R (i, j) = Pi.π P j ≫ pushMap M L (ψ i j) := Pi.lift_π _ _
    have h₃ : e i ≫ pushMap M L (φ i j) = e j ≫ pushMap M L (ψ i j) := by
      rw [Category.assoc, Category.assoc, ← h₁, ← h₂, ← Category.assoc, h, Category.assoc]
    exact congr(($h₃).app V s)
  · obtain ⟨y, hy⟩ := exists_pi_app_eq P V t
    have h₀ : (d₁ - d₂).app V y = 0 := by
      refine sub_eq_zero.2 (pi_ext R V fun r => ?_)
      have h₁ : d₁ ≫ Pi.π R r = Pi.π P r.1 ≫ pushMap M L (φ r.1 r.2) := Pi.lift_π _ _
      have h₂ : d₂ ≫ Pi.π R r = Pi.π P r.2 ≫ pushMap M L (ψ r.1 r.2) := Pi.lift_π _ _
      refine congr(($h₁).app V y).trans (Eq.trans ?_ congr(($h₂).app V y).symm)
      refine (congrArg ((pushMap M L (φ r.1 r.2)).app V) (hy r.1)).trans (Eq.trans ?_
        (congrArg ((pushMap M L (ψ r.1 r.2)).app V) (hy r.2)).symm)
      exact ht r.1 r.2
    obtain ⟨s, hs⟩ := exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (kernel.condition (d₁ - d₂))) (kernelIsKernel _)) V y h₀
    refine ⟨s, fun i => (congrArg ((Pi.π P i).app V) hs).trans (hy i), fun s' h' =>
      app_injective_of_mono (kernel.ι (d₁ - d₂)) V (pi_ext P V fun i => (h' i).trans ?_)⟩
    exact (hy i).symm.trans (congrArg ((Pi.π P i).app V) hs).symm

section Charts

variable {I : Type u} {x : I → Y} {V : M.pt.left.Opens}
  (hx : ∀ (y : Y) (q : (π.obj y).left), ∃ (z : Y) (g : z ⟶ y) (i : I) (_ : z ⟶ x i),
    IsOpenImmersion (π.map g).left ∧ q ∈ Set.range (π.map g).left)

include hx

/-- Sections over the charts that agree on the families over two charts come from one section for
each family. -/
theorem existsUnique_of_charts {e : ∀ i, Γ(L.obj (x i), toPoint M (x i) ⁻¹ᵁ V)}
    (he : ∀ {z : Y} {i j : I} (f : z ⟶ x i) (g : z ⟶ x j),
      L.pullSection f (preimage_toPoint_le V f) (e i) =
        L.pullSection g (preimage_toPoint_le V g) (e j)) (y : Y) :
    ∃! t : Γ(L.obj y, toPoint M y ⁻¹ᵁ V), ∀ (z : Y) (i : I) (g : z ⟶ y) (f : z ⟶ x i),
      L.pullSection g (preimage_toPoint_le V g) t =
        L.pullSection f (preimage_toPoint_le V f) (e i) := by
  have hle {a b : Y} (f : a ⟶ b) {W : (π.obj a).left.Opens} (h : W ≤ toPoint M a ⁻¹ᵁ V) :
      W ≤ (π.map f).left ⁻¹ᵁ toPoint M b ⁻¹ᵁ V := h.trans (preimage_toPoint_le V f)
  have he' {z : Y} {i j : I} (f : z ⟶ x i) (g : z ⟶ x j) {W : (π.obj z).left.Opens}
      (h : W ≤ toPoint M z ⁻¹ᵁ V) :
      L.pullSection f (hle f h) (e i) = L.pullSection g (hle g h) (e j) := by
    rw [← res_pullSection (preimage_toPoint_le V f) h, he f g, res_pullSection]
  have hloc (q : {q // q ∈ toPoint M y ⁻¹ᵁ V}) : ∃ (z : Y) (m : z ⟶ y) (i : I) (_ : z ⟶ x i),
      IsOpenImmersion (π.map m).left ∧ q.1 ∈ Set.range (π.map m).left ∧
        ⊤ ≤ toPoint M z ⁻¹ᵁ V := by
    obtain ⟨z, g, i, f, hg, r, hr⟩ := hx y q.1
    have hrV : r ∈ toPoint M z ⁻¹ᵁ V := by
      have := q.2
      rw [← hr] at this
      rw [← map_toPoint g]
      exact this
    obtain ⟨w, k, -, hk, hrk, hkV⟩ := exists_isAffine_mem (p := π) z hrV
    refine ⟨w, k ≫ g, i, k ≫ f, ?_, ?_, fun t _ => ?_⟩
    · rw [π.map_comp, Over.comp_left]
      infer_instance
    · obtain ⟨t, ht⟩ := hrk
      exact ⟨t, by rw [π.map_comp, ← hr, ← ht]; rfl⟩
    · rw [← map_toPoint k]
      exact hkV ⟨t, rfl⟩
  choose z m i f hm hq hV using hloc
  obtain ⟨t, ht, ht'⟩ := existsUnique_pullSection hL m (fun q => hle (m q) (hV q))
    (fun q hqV => ⟨⟨q, hqV⟩, hq ⟨q, hqV⟩⟩)
    (fun q => L.pullSection (f q) (hle (f q) (hV q)) (e (i q))) fun {q q' w} f' g' _ => by
      have hw : ⊤ ≤ toPoint M w ⁻¹ᵁ V := fun r _ => by
        rw [← map_toPoint f']
        exact hV q trivial
      exact (pullSection_comp (hle (f q) (hV q)) hL rfl le_top (hle _ hw) _).symm.trans
        ((he' (f' ≫ f q) (g' ≫ f q') hw).trans
          (pullSection_comp (hle (f q') (hV q')) hL rfl le_top (hle _ hw) _))
  refine ⟨t, fun w j g f' => pullSection_eq_of_openCover fun r hr => ?_, fun t' h => ht' _ fun q =>
    ?_⟩
  · let q : {q // q ∈ toPoint M y ⁻¹ᵁ V} := ⟨(π.map g).left r, preimage_toPoint_le V g hr⟩
    obtain ⟨a, k, -, hk, hrk, hkV⟩ := exists_isAffine_mem (p := π) w (s := r)
      (U := toPoint M w ⁻¹ᵁ V ⊓ (π.map g).left ⁻¹ᵁ (π.map (m q)).left.opensRange) ⟨hr, hq q⟩
    obtain ⟨l, hl⟩ := exists_lift_of_range_subset (p := π) (m q) (k ≫ g) (by
      rintro _ ⟨b, rfl⟩
      rw [π.map_comp]
      exact (hkV ⟨b, rfl⟩).2)
    have hkV' : ⊤ ≤ (π.map k).left ⁻¹ᵁ toPoint M w ⁻¹ᵁ V := fun b _ => (hkV ⟨b, rfl⟩).1
    have ha : ⊤ ≤ toPoint M a ⁻¹ᵁ V := by
      rw [← map_toPoint k]
      exact hkV'
    refine ⟨a, k, hkV', hk, hrk, ?_⟩
    rw [← pullSection_comp _ hL rfl hkV' (hle (k ≫ g) ha), pullSection_congr _ hl.symm
      (hle (l ≫ m q) ha), pullSection_comp (hle (m q) (hV q)) hL rfl le_top, ht,
      ← pullSection_comp _ hL rfl le_top (hle (l ≫ f q) ha), he' (l ≫ f q) (k ≫ f') ha,
      pullSection_comp _ hL rfl hkV']
  · have h' := congrArg ((L.obj (z q)).res (hV q)) (h _ _ (m q) (f q))
    rwa [res_pullSection, res_pullSection] at h'

/-- **The direct image of a line bundle** on a stack with finitely many charts exists. -/
theorem exists_isDirectImage [Finite I] {p : I → I → Y} (φ : ∀ i j, p i j ⟶ x i)
    (ψ : ∀ i j, p i j ⟶ x j)
    (hφψ : ∀ {z : Y} {i j : I} (f : z ⟶ x i) (g : z ⟶ x j), ∃ u, u ≫ φ i j = f ∧ u ≫ ψ i j = g)
    (hxM : ∀ i, QuasiCompact (toPoint M (x i)) ∧ QuasiSeparated (toPoint M (x i)))
    (hpM : ∀ i j, QuasiCompact (toPoint M (p i j)) ∧ QuasiSeparated (toPoint M (p i j))) :
    ∃ (N : M.pt.left.Modules) (_ : N.IsQuasicoherent) (c : ofQuasicoherent M.ι.app M.w N ⟶ L),
      IsDirectImage c := by
  obtain ⟨N, hN, e, hres, hsmul, he, hNe⟩ := exists_module_of_charts (L := L) φ ψ hxM hpM
  have hs {V : M.pt.left.Opens} (s : Γ(N, V)) {z : Y} {i j : I} (f : z ⟶ x i) (g : z ⟶ x j) :
      L.pullSection f (preimage_toPoint_le V f) (e i V s) =
        L.pullSection g (preimage_toPoint_le V g) (e j V s) := by
    obtain ⟨u, rfl, rfl⟩ := hφψ f g
    rw [pullSection_comp (preimage_toPoint_le V (φ i j)) hL rfl (preimage_toPoint_le V u), he,
      ← pullSection_comp _ hL rfl]
  choose t ht ht' using fun (V : M.pt.left.Opens) (s : Γ(N, V)) y =>
    existsUnique_of_charts hL hx (e := fun i => e i V s) (hs s) y
  choose c hc using fun y => exists_hom_of_pullbackSection (toPoint M y) (F := L.obj y)
    (fun V => AddMonoidHom.mk' (fun s => t V s y) fun s s' =>
      (ht' V (s + s') y _ fun z i g f => by
        rw [_root_.map_add, ht, ht, ← _root_.map_add, ← _root_.map_add]).symm)
    (fun {V W} h s => (ht' W (N.res h s) y _ fun z i g f => by
      rw [AddMonoidHom.mk'_apply, pullSection_res, hres, pullSection_res, ← res_pullSection
        (preimage_toPoint_le V g) ((toPoint M z).preimage_mono h), ht, res_pullSection]).symm)
    (fun V r s => (ht' V (r • s) y _ fun z i g f => by
      rw [AddMonoidHom.mk'_apply, pullSection_smul, hsmul, pullSection_smul, ht,
        Scheme.Hom.appLE_app (map_toPoint g), Scheme.Hom.appLE_app (map_toPoint f)]).symm)
  refine ⟨N, hN, ⟨c, fun {a b} f => pullback_pullback_hom_ext _ _ fun V s => ?_⟩, fun V σ hσ => ?_⟩
  · have hab : L.pullSection f (preimage_toPoint_le V f) (t V s b) = t V s a :=
      ht' V s a _ fun z i g f' => by
        rw [← pullSection_comp (preimage_toPoint_le V f) hL rfl (preimage_toPoint_le V g)
          (preimage_toPoint_le V (g ≫ f)), ht]
    have hle : (π.map f).left ⁻¹ᵁ toPoint M b ⁻¹ᵁ V ≤ toPoint M a ⁻¹ᵁ V := by
      rw [← map_toPoint f]
      rfl
    have h₁ : L.pullSection f le_rfl (t V s b) = (L.obj a).res hle (t V s a) := by
      rw [← hab, res_pullSection]
    have h₂ : pullbackSec (π.map f).left _ _ (pullbackSec (toPoint M b) N V s) =
        pullbackSectionHom (π.map f).left _ le_rfl (pullbackSectionHom (toPoint M b) N le_rfl s) :=
      (congrArg _ (res_self _).symm).trans (res_self _).symm
    refine Eq.trans (Eq.trans ?_ h₁) ?_
    · refine congrArg ((L.map f).app _) ((congrArg _ h₂).trans ?_)
      exact (pullbackSection_naturality (c b) le_rfl _).trans (congrArg _ (hc b V s))
    · refine Eq.trans ?_ (congrArg ((c a).app _) ((congrArg _ h₂).trans
        (restrictLE_ofQuasicoherent M.w N le_rfl le_rfl hle s))).symm
      exact (congrArg _ (hc a V s).symm).trans ((res_app (c a) hle _).trans
        (congrArg _ (res_pullbackSection N le_rfl hle s)))
  · obtain ⟨s, hs₁, hs₂⟩ := hNe V (fun i => σ (x i)) fun i j => (hσ (φ i j)).trans (hσ (ψ i j)).symm
    refine ⟨s, fun y => (hc y V s).trans (ht' V s y (σ y) fun z i g f => ?_).symm, fun s' h' =>
      hs₂ s' fun i => ?_⟩
    · rw [hσ g, hs₁, hσ f]
    · exact (ht' V s' (x i) _ fun z j g f => hs s' g f).trans
        ((hc (x i) V s').symm.trans (h' (x i)))

end Charts

end StackModule

end AlgebraicGeometry
