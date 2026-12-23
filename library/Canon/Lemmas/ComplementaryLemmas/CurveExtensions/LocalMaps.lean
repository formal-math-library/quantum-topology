import Canon.ClassicalLanglands.Curve.Evaluation
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleOperations
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.InvertibleFactor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback

/-!
# Sections of an extension of a line bundle

Let `M` and `N` be line bundles on a scheme and `0 → M ⊗ N → E → M → 0` an extension. Over an affine
open it has a section, a map `M → E` over the open that lifts the identity. Two sections over an
open differ by the product with a section of `N`. Sections over two opens of a cover that agree on
the overlap split the extension.

## Main definitions

* `ComplementaryLemmas.CurveExtensions.tmulMap`: the product with a section of `N`.

## Main results

* `ComplementaryLemmas.CurveExtensions.exists_section`
* `ComplementaryLemmas.CurveExtensions.exists_sub_eq_tmul`
* `ComplementaryLemmas.CurveExtensions.exists_splitting_of_sections`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas.CurveExtensions

variable {X : Scheme.{u}} {M N E F : X.Modules}

/-- Sections of a sheaf of modules that agree near every point are equal. -/
theorem eq_of_locally_eq {U : X.Opens} {x y : Γ(N, U)}
    (h : ∀ z ∈ U, ∃ (V : X.Opens) (hV : V ≤ U), z ∈ V ∧ sectionRes N hV x = sectionRes N hV y) :
    x = y := by
  choose V hV hz e using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩ (fun z : U ↦ V z.1 z.2) U
    (fun z ↦ homOfLE (hV z.1 z.2)) (fun z hz' ↦ Opens.mem_iSup.2 ⟨⟨z, hz'⟩, hz z hz'⟩) x y
    fun z ↦ e z.1 z.2

/-- The product of sections is additive in the second factor. -/
theorem tmul_sub_right {U : X.Opens} (m : Γ(M, U)) (n n' : Γ(N, U)) :
    tmul m (n - n') = tmul m n - tmul m n' :=
  eq_sub_of_add_eq (by rw [← tmul_add_right, sub_add_cancel])

/-- A section is determined by its products with the sections of a line bundle. -/
theorem eq_of_forall_tmul (hM : M.IsInvertible) {U : X.Opens} {n n' : Γ(N, U)}
    (h : ∀ (V : X.Opens) (hV : V ≤ U) (t : Γ(M, V)),
      tmul t (sectionRes N hV n) = tmul t (sectionRes N hV n')) : n = n' := by
  refine eq_of_locally_eq fun z hz ↦ ?_
  obtain ⟨V, hzV, e, he⟩ := hM.exists_isGenerator z
  exact ⟨V ⊓ U, inf_le_right, ⟨hzV, hz⟩,
    (he.res (inf_le_left : V ⊓ U ≤ V)).tmul_injective (h _ inf_le_right _)⟩

/-- A map from a line bundle `M` to a module that contains `M ⊗ N`, with values in `M ⊗ N`, is the
product with a section of `N`. -/
theorem exists_tmul_eq (hM : M.IsInvertible) (hN : N.IsInvertible) (ι : tensorObj M N ⟶ F) [Mono ι]
    {U : X.Opens} (δ : localHoms M F U)
    (hδ : ∀ (V : X.Opens) (hV : V ≤ U) (t : Γ(M, V)), ∃ z, ι.app V z = δ.1 ⟨V, hV⟩ t) :
    ∃ n : Γ(N, U), ∀ (V : X.Opens) (hV : V ≤ U) (t : Γ(M, V)),
      δ.1 ⟨V, hV⟩ t = ι.app V (tmul t (sectionRes N hV n)) := by
  have hloc (z : U) : ∃ (V : X.Opens) (hV : V ≤ U) (_ : z.1 ∈ V) (n : Γ(N, V)),
      ∀ (W : X.Opens) (hW : W ≤ V) (t : Γ(M, W)),
        δ.1 ⟨W, hW.trans hV⟩ t = ι.app W (tmul t (sectionRes N hW n)) := by
    obtain ⟨V, hzV, e, he⟩ := hM.exists_isGenerator z.1
    obtain ⟨V', hzV', f, hf⟩ := hN.exists_isGenerator z.1
    let W := V ⊓ V' ⊓ U
    have hWV : W ≤ V := inf_le_left.trans inf_le_left
    have hWV' : W ≤ V' := inf_le_left.trans inf_le_right
    obtain ⟨y, hy⟩ := hδ W inf_le_right (sectionRes M hWV e)
    obtain ⟨a, ha⟩ := ((he.res hWV).tmul (hf.res hWV') W le_rfl).2 y
    have ha' : tmul (sectionRes M hWV e) (a • sectionRes N hWV' f) = y := by
      rw [tmul_smul_right, ← ha]
      exact congrArg (a • ·) (res_self _).symm
    refine ⟨W, inf_le_right, ⟨⟨hzV, hzV'⟩, z.2⟩, a • sectionRes N hWV' f, fun W' hW' t ↦ ?_⟩
    obtain ⟨b, rfl⟩ := (he W' (hW'.trans hWV)).2 t
    change δ.1 ⟨W', _⟩ (b • sectionRes M _ e) = ι.app W' (tmul (b • sectionRes M _ e) _)
    rw [LinearMap.map_smul, smul_tmul_left, Hom.app_smul, ← sectionRes_sectionRes M hWV hW',
      ← res_tmul, ha', app_sectionRes, hy]
    exact congrArg (b • ·) (δ.2 W W' inf_le_right hW' _).symm
  choose V hV hz n hn using hloc
  let G : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  let n' : ∀ z : U, G.obj.obj (op (V z)) := n
  have hcov : U ≤ ⨆ z, V z := fun z h ↦ Opens.mem_iSup.2 ⟨⟨z, h⟩, hz ⟨z, h⟩⟩
  obtain ⟨m, hm, -⟩ := G.existsUnique_gluing' V U (fun z ↦ homOfLE (hV z)) hcov n' fun y z ↦ by
    refine eq_of_forall_tmul hM fun W hW t ↦ app_injective_of_mono ι W ?_
    change ι.app W (tmul t (sectionRes N hW (sectionRes N inf_le_left (n y)))) =
      ι.app W (tmul t (sectionRes N hW (sectionRes N inf_le_right (n z))))
    rw [sectionRes_sectionRes, sectionRes_sectionRes, ← hn y, ← hn z]
  refine ⟨m, fun W hW t ↦ eq_of_locally_eq fun z hzW ↦ ?_⟩
  let z' : U := ⟨z, hW hzW⟩
  refine ⟨W ⊓ V z', inf_le_left, ⟨hzW, hz z'⟩, ?_⟩
  have hm' : sectionRes N (hV z') m = n z' := hm z'
  rw [δ.2 W _ hW inf_le_left, hn z' _ inf_le_right, ← app_sectionRes, res_tmul, ← hm',
    sectionRes_sectionRes, sectionRes_sectionRes]

/-- A map over an open followed by a map of modules. -/
def composeMap {U : X.Opens} (s : localHoms M E U) (f : E ⟶ F) : localHoms M F U :=
  ⟨fun V ↦
    { toFun t := f.app V.1 (s.1 V t)
      map_add' t t' := by rw [map_add, map_add]
      map_smul' r t := by rw [LinearMap.map_smul, Hom.app_smul, RingHom.id_apply] },
    fun V W hV h t ↦ by
      change sectionRes F h (f.app V (s.1 ⟨V, hV⟩ t)) = f.app W (s.1 ⟨W, _⟩ (sectionRes M h t))
      rw [← app_sectionRes, s.2 V W hV h t]⟩

/-- The restriction of a map of modules to an open. -/
def restrictMap (f : M ⟶ E) (U : X.Opens) : localHoms M E U :=
  ⟨fun V ↦
    { toFun := f.app V.1
      map_add' := map_add _
      map_smul' := Hom.app_smul f },
    fun _ _ _ h t ↦ (app_sectionRes f h t).symm⟩

/-- A map over an affine open from a quasi-coherent module is determined by its values at the
sections there. -/
theorem localHoms_ext [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    {φ ψ : localHoms M E U} (h : ∀ t, φ.1 ⟨U, le_rfl⟩ t = ψ.1 ⟨U, le_rfl⟩ t) : φ = ψ := by
  refine Subtype.ext (funext fun V ↦ LinearMap.ext fun t ↦ eq_of_locally_eq fun z hz ↦ ?_)
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hz V.1.2
  have hWV' : W ≤ V.1 := hWV
  refine ⟨W, hWV', hzW, ?_⟩
  rw [φ.2 V.1 W V.2 hWV', ψ.2 V.1 W V.2 hWV']
  refine LinearMap.congr_fun ((isBaseChangeMap_res M hU hW (hWV'.trans V.2)).hom_ext
    (w₁ := φ.1 ⟨W, hWV'.trans V.2⟩) (w₂ := ψ.1 ⟨W, hWV'.trans V.2⟩) fun x ↦ ?_) _
  exact (φ.2 U W le_rfl _ x).symm.trans ((congrArg _ (h x)).trans (ψ.2 U W le_rfl _ x))

/-- Over an affine open a linear map on the sections of a vector bundle comes from a map over the
open. -/
theorem exists_localHoms_eq (hM : M.IsVectorBundle) {U : X.Opens} (hU : IsAffineOpen U)
    (σ : Γ(M, U) →ₗ[Γ(X, U)] Γ(E, U)) : ∃ s : localHoms M E U, ∀ t, s.1 ⟨U, le_rfl⟩ t = σ t := by
  have := hM.projective hU
  have := hM.moduleFinite hU
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Γ(X, U) Γ(M, U)
  choose φ hφ using fun i ↦ (hM.bijective_functionalsEval hU).2 (LinearMap.proj i ∘ₗ g)
  refine ⟨∑ i, functionalSMul (φ i) (σ (f (Pi.single i 1))), fun t ↦ ?_⟩
  have e (i : Fin n) : (functionalSMul (φ i) (σ (f (Pi.single i 1)))).1 ⟨U, le_rfl⟩ t =
      σ (f (Pi.single i (g t i))) := by
    have hi : (φ i).1 ⟨U, le_rfl⟩ t = g t i := LinearMap.congr_fun (hφ i) t
    rw [functionalSMul_apply, hi, show sectionRes E le_rfl _ = _ from res_self _,
      ← LinearMap.map_smul, ← LinearMap.map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply, LinearMap.sum_apply, Finset.sum_congr rfl
    fun i _ ↦ e i, ← map_sum, ← map_sum, Finset.univ_sum_single]
  exact congrArg σ (LinearMap.congr_fun hfg t)

section Extension

variable {ι : tensorObj M N ⟶ E} {π : E ⟶ M} {w : ι ≫ π = 0}

/-- A map onto a vector bundle that is surjective over an affine open has a section there. -/
theorem exists_section (hM : M.IsVectorBundle) {U : X.Opens} (hU : IsAffineOpen U)
    (hπ : Function.Surjective (π.app U)) :
    ∃ s : localHoms M E U, ∀ V t, π.app V.1 (s.1 V t) = t := by
  have := hM.projective hU
  have := hM.isQuasicoherent
  let p : Γ(E, U) →ₗ[Γ(X, U)] Γ(M, U) :=
    { toFun := π.app U
      map_add' := map_add _
      map_smul' := Hom.app_smul π }
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p .id hπ
  obtain ⟨s, hs⟩ := exists_localHoms_eq (E := E) hM hU σ
  have h : composeMap s π = restrictMap (𝟙 M) U := localHoms_ext hU fun t ↦
    (congrArg (π.app U) (hs t)).trans (LinearMap.congr_fun hσ t)
  exact ⟨s, fun V t ↦ LinearMap.congr_fun (congrFun (congrArg Subtype.val h) V) t⟩

/-- Two sections of an extension of `M` by `M ⊗ N` differ by the product with a section of `N`. -/
theorem exists_sub_eq_tmul (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hS : (ShortComplex.mk ι π w).ShortExact) {U : X.Opens} {s s' : localHoms M E U}
    (h : ∀ V t, π.app V.1 (s.1 V t) = π.app V.1 (s'.1 V t)) :
    ∃ n : Γ(N, U), ∀ (V : X.Opens) (hV : V ≤ U) (t : Γ(M, V)),
      s.1 ⟨V, hV⟩ t - s'.1 ⟨V, hV⟩ t = ι.app V (tmul t (sectionRes N hV n)) := by
  have : Mono ι := hS.mono_f
  refine exists_tmul_eq hM hN ι (s - s') fun V hV t ↦ ?_
  exact exists_app_eq_of_exact hS.exact V _ (by
    change π.app V (s.1 ⟨V, hV⟩ t - s'.1 ⟨V, hV⟩ t) = 0
    rw [map_sub, h ⟨V, hV⟩, sub_self])

/-- Sections of an extension of `M` by `M ⊗ N` over two opens differ on the overlap by the product
with a section of `N`. -/
theorem exists_sub_eq_tmul_inf (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hS : (ShortComplex.mk ι π w).ShortExact) {U V : X.Opens} {s : localHoms M E U}
    {s' : localHoms M E V} (hs : ∀ W t, π.app W.1 (s.1 W t) = t)
    (hs' : ∀ W t, π.app W.1 (s'.1 W t) = t) :
    ∃ n : Γ(N, U ⊓ V), ∀ (W : X.Opens) (hW : W ≤ U ⊓ V) (t : Γ(M, W)),
      s.1 ⟨W, hW.trans inf_le_left⟩ t - s'.1 ⟨W, hW.trans inf_le_right⟩ t =
        ι.app W (tmul t (sectionRes N hW n)) :=
  exists_sub_eq_tmul hM hN hS (s := restrictLocalHoms inf_le_left s)
    (s' := restrictLocalHoms inf_le_right s') fun W t ↦ (hs ⟨W.1, _⟩ t).trans (hs' ⟨W.1, _⟩ t).symm

/-- The product with a section of `N`, as a map to an extension of `M` by `M ⊗ N`. -/
def tmulMap (ι : tensorObj M N ⟶ E) {U : X.Opens} (n : Γ(N, U)) : localHoms M E U :=
  ⟨fun V ↦
    { toFun t := ι.app V.1 (tmul t (sectionRes N V.2 n))
      map_add' t t' := by rw [add_tmul_left, map_add]
      map_smul' r t := by rw [smul_tmul_left, Hom.app_smul, RingHom.id_apply] },
    fun V W hV h t ↦ by
      change sectionRes E h (ι.app V _) = ι.app W (tmul (sectionRes M h t) (sectionRes N _ n))
      rw [← app_sectionRes, res_tmul, sectionRes_sectionRes]⟩

/-- A section moved by the product with a section of `N` is a section. -/
theorem app_sub_tmulMap (w : ι ≫ π = 0) {U : X.Opens} {s : localHoms M E U}
    (hs : ∀ V t, π.app V.1 (s.1 V t) = t) (n : Γ(N, U)) (V : {V : X.Opens // V ≤ U})
    (t : Γ(M, V.1)) : π.app V.1 ((s - tmulMap ι n).1 V t) = t := by
  change π.app V.1 (s.1 V t - ι.app V.1 (tmul t (sectionRes N V.2 n))) = t
  rw [map_sub, hs]
  exact (congrArg (t - ·) (congrArg (fun f : tensorObj M N ⟶ M ↦ f.app V.1 _) w)).trans (sub_zero t)

/-- The difference of two maps moved by the products with sections of `N`. -/
theorem sub_tmulMap_sub {U V : X.Opens} {s : localHoms M E U} {s' : localHoms M E V}
    {n d : Γ(N, U ⊓ V)} {p : Γ(N, U)} {p' : Γ(N, V)}
    (hn : ∀ (W : X.Opens) (hW : W ≤ U ⊓ V) (t : Γ(M, W)),
      s.1 ⟨W, hW.trans inf_le_left⟩ t - s'.1 ⟨W, hW.trans inf_le_right⟩ t =
        ι.app W (tmul t (sectionRes N hW n)))
    (h : n = sectionRes N inf_le_left p - sectionRes N inf_le_right p' + d) (W : X.Opens)
    (hW : W ≤ U ⊓ V) (t : Γ(M, W)) :
    (s - tmulMap ι p).1 ⟨W, hW.trans inf_le_left⟩ t -
        (s' - tmulMap ι p').1 ⟨W, hW.trans inf_le_right⟩ t =
      ι.app W (tmul t (sectionRes N hW d)) := by
  have e := hn W hW t
  rw [h, map_add, map_sub, sectionRes_sectionRes, sectionRes_sectionRes, tmul_add_right,
    tmul_sub_right, map_add, map_sub] at e
  exact (sub_sub_sub_comm _ _ _ _).trans ((congrArg (· - _) e).trans (add_sub_cancel_left _ _))

/-- Sections over two opens of a cover that agree on the overlap split the extension. -/
theorem exists_splitting_of_sections {U V : X.Opens} (hUV : U ⊔ V = ⊤) {s : localHoms M E U}
    {s' : localHoms M E V} (hs : ∀ W t, π.app W.1 (s.1 W t) = t)
    (hs' : ∀ W t, π.app W.1 (s'.1 W t) = t)
    (h : ∀ (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (t : Γ(M, W)),
      s.1 ⟨W, hU⟩ t = s'.1 ⟨W, hV⟩ t) : ∃ σ : M ⟶ E, σ ≫ π = 𝟙 M := by
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := exists_app_eq_glue (M := localHom M E) U V s s'
    (Subtype.ext (funext fun W ↦ LinearMap.ext fun t ↦ h W.1 (W.2.trans inf_le_left)
      (W.2.trans inf_le_right) t))
  let z : localHoms M E (U ⊔ V) := y
  have hz : ∀ (W : X.Opens) (hU : W ≤ U) (t : Γ(M, W)), z.1 ⟨W, hU.trans le_sup_left⟩ t =
      s.1 ⟨W, hU⟩ t := fun W hU t ↦
    LinearMap.congr_fun (congrFun (congrArg (fun a : localHoms M E U ↦ a.1) hy) ⟨W, hU⟩) t
  have hz' : ∀ (W : X.Opens) (hV : W ≤ V) (t : Γ(M, W)), z.1 ⟨W, hV.trans le_sup_right⟩ t =
      s'.1 ⟨W, hV⟩ t := fun W hV t ↦
    LinearMap.congr_fun (congrFun (congrArg (fun a : localHoms M E V ↦ a.1) hy') ⟨W, hV⟩) t
  have htop (W : X.Opens) : W ≤ U ⊔ V := hUV.ge.trans' le_top
  let σ : M ⟶ E := homOfSections (fun W ↦ (z.1 ⟨W, htop W⟩).toAddMonoidHom)
    (fun h t ↦ (z.2 _ _ (htop _) h t).symm) fun W r t ↦ (z.1 ⟨W, htop W⟩).map_smul r t
  refine ⟨σ, hom_ext _ _ fun W ↦ ?_⟩
  ext t
  change π.app W (z.1 ⟨W, htop W⟩ t) = t
  refine eq_of_locally_eq fun x hx ↦ ?_
  rcases htop W hx with hxU | hxV
  · refine ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, ?_⟩
    rw [← app_sectionRes, z.2 W _ (htop W) inf_le_left, hz _ inf_le_right]
    exact hs ⟨W ⊓ U, inf_le_right⟩ _
  · refine ⟨W ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
    rw [← app_sectionRes, z.2 W _ (htop W) inf_le_left, hz' _ inf_le_right]
    exact hs' ⟨W ⊓ V, inf_le_right⟩ _

end Extension

end ComplementaryLemmas.CurveExtensions

end
