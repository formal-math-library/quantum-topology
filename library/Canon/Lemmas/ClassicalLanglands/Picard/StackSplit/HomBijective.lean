import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiRigid

/-!
# Morphisms of line bundles are their restrictions along a section

Let `p : Z ⟶ T` have a section `σ` and let the functions of every open `V` of `T` give all
functions over `p ⁻¹ V`. If two invertible modules on `Z` are isomorphic over the preimages of
the members of an open cover of `T`, restriction along `σ` is a bijection on the morphisms
between them: over such a member both sides are the functions of the member.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_pullback_map`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}}

/-- A generator of a module is a frame with one member. -/
lemma isFrame_of_bijective_smul {M : X.Modules} {W : X.Opens} {e : Γ(M, W)}
    (he : ∀ (V : X.Opens) (h : V ≤ W), Function.Bijective fun a : Γ(X, V) ↦ a • M.res h e) :
    IsFrame M fun _ : Fin 1 ↦ e := fun V h ↦ by
  convert (he V h).comp (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
  funext a
  exact Fin.sum_univ_one _

/-- The only member of such a frame is a generator. -/
lemma bijective_smul_of_isFrame {M : X.Modules} {W : X.Opens} {e : Γ(M, W)}
    (he : IsFrame M fun _ : Fin 1 ↦ e) (V : X.Opens) (h : V ≤ W) :
    Function.Bijective fun a : Γ(X, V) ↦ a • M.res h e := by
  convert (he V h).comp (Equiv.funUnique (Fin 1) Γ(X, V)).symm.bijective using 1
  funext a
  exact (Fin.sum_univ_one (fun i ↦ (fun _ ↦ a) i • M.res h e)).symm

/-- The inverse image of a generator of a line bundle is a generator. -/
theorem bijective_smul_pullback (g : Y ⟶ X) {M : X.Modules} (hM : M.IsInvertible) {W : X.Opens}
    {e : Γ(M, W)}
    (he : ∀ (V : X.Opens) (h : V ≤ W), Function.Bijective fun a : Γ(X, V) ↦ a • M.res h e)
    (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ W) :
    Function.Bijective fun a : Γ(Y, V) ↦ a • ((pullback g).obj M).res h
      (((pullbackPushforwardAdjunction g).unit.app M).app W e) := by
  have := hM.isVectorBundle.isQuasicoherent
  convert bijective_smul_of_isFrame ((isFrame_of_bijective_smul he).pullback g) V h using 1
  funext a
  exact congrArg (a • ·) (res_res (M := (pullback g).obj M) _ _ _).symm

section Section

variable {Z T : Scheme.{u}} {p : Z ⟶ T} {σ : T ⟶ Z} {L L' : Z.Modules} {Zi : Scheme.{u}}
  {m : Zi ⟶ Z} [IsOpenImmersion m]

/-- Over an open of the base over which `L` and `L'` are isomorphic, every map on the restrictions
along `σ` comes from one. -/
theorem exists_lift_of_iso (hσ : σ ≫ p = 𝟙 T) (hL : L.IsInvertible) (hL' : L'.IsInvertible)
    (φ : L.restrict m ≅ L'.restrict m) {V : T.Opens} (hV : p ⁻¹ᵁ V ≤ m.opensRange)
    (r : L ⟶ (pushforward σ).obj ((pullback σ).obj L')) :
    ∃ t : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → (Γ(L, W) →ₗ[Γ(Z, W)] Γ(L', W)),
      (∀ {W W'} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) (x : Γ(L, W)),
        L'.res h (t W hW x) = t W' (h.trans hW) (L.res h x)) ∧
      ∀ W hW x, ((pullbackPushforwardAdjunction σ).unit.app L').app W (t W hW x) = r.app W x := by
  let η := (pullbackPushforwardAdjunction σ).unit.app L'
  let K : T.Modules := (pullback σ).obj L'
  have hσV : ∀ {W : Z.Opens}, W ≤ p ⁻¹ᵁ V → σ ⁻¹ᵁ W ≤ V := fun hW q hq ↦ by
    have : p (σ q) = q := congrArg (fun φ : T ⟶ T ↦ φ q) hσ
    exact this ▸ hW hq
  choose F e hqF hFV he using fun q : V ↦ show ∃ (W : Z.Opens) (e : Γ(L, W)),
      σ q.1 ∈ W ∧ W ≤ p ⁻¹ᵁ V ∧ ∀ (W' : Z.Opens) (hW : W' ≤ W),
        Function.Bijective fun a : Γ(Z, W') ↦ a • L.res hW e from by
    obtain ⟨W, e, hq, -, he⟩ := exists_frame (hL.restrict (𝟙 Z)) (x := σ q.1) ⟨σ q.1, rfl⟩
    have hqV : σ q.1 ∈ p ⁻¹ᵁ V := by
      have : p (σ q.1) = q.1 := congrArg (fun φ : T ⟶ T ↦ φ q.1) hσ
      change p (σ q.1) ∈ V
      rw [this]
      exact q.2
    exact ⟨W ⊓ p ⁻¹ᵁ V, L.res inf_le_left e, ⟨hq, hqV⟩, inf_le_right,
      fun W' h ↦ by simpa only [res_res] using he W' (h.trans inf_le_left)⟩
  let s : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → (Γ(L, W) →ₗ[Γ(Z, W)] Γ(L', W)) := fun W hW ↦
    appOn φ.hom W (hW.trans hV)
  have hs : ∀ W hW, Function.Bijective (s W hW) := fun W hW ↦
    Function.bijective_iff_has_inverse.2 ⟨appOn φ.inv W (hW.trans hV),
      fun x ↦ by rw [← appOn_comp, φ.hom_inv_id, appOn_id],
      fun y ↦ by rw [← appOn_comp, φ.inv_hom_id, appOn_id]⟩
  have hgen : ∀ q W' (h : W' ≤ F q),
      Function.Bijective fun a : Γ(Z, W') ↦ a • L'.res h (s (F q) (hFV q) (e q)) := fun q W' h ↦ by
    convert (hs W' (h.trans (hFV q))).comp (he q W' h) using 1
    funext a
    rw [Function.comp_apply, LinearMap.map_smul, res_appOn]
  have hgen' := fun q ↦ bijective_smul_pullback σ hL' (hgen q)
  let E (W : Z.Opens) (y : Γ(L', W)) : Γ(K, σ ⁻¹ᵁ W) := η.app W y
  let R (W : Z.Opens) (x : Γ(L, W)) : Γ(K, σ ⁻¹ᵁ W) := r.app W x
  have hEs : ∀ W (a : Γ(Z, W)) y, E W (a • y) = σ.app W a • E W y := fun W a y ↦ η.app_smul a y
  have hRs : ∀ W (a : Γ(Z, W)) x, R W (a • x) = σ.app W a • R W x := fun W a x ↦ r.app_smul a x
  have hEr : ∀ {W W'} (h : W' ≤ W) y,
      K.res (σ.preimage_mono h) (E W y) = E W' (L'.res h y) := fun h y ↦ res_app η h y
  have hRr : ∀ {W W'} (h : W' ≤ W) x,
      K.res (σ.preimage_mono h) (R W x) = R W' (L.res h x) := fun h x ↦ res_app r h x
  choose v hv using fun q ↦ (hgen' q (σ ⁻¹ᵁ F q) le_rfl).2 (R (F q) (e q))
  replace hv : ∀ q, R (F q) (e q) = v q • E (F q) (s (F q) (hFV q) (e q)) := fun q ↦
    (hv q).symm.trans (congrArg (v q • ·) (res_self (M := K) _))
  have hloc : ∀ q W (h : W ≤ F q) (x : Γ(L, W)),
      R W x = T.presheaf.map (homOfLE (σ.preimage_mono h)).op (v q) •
        E W (s W (h.trans (hFV q)) x) := fun q W h x ↦ by
    obtain ⟨a, rfl⟩ := (he q W h).2 x
    rw [hRs, LinearMap.map_smul, hEs, ← hRr h, hv q, ← res_appOn, ← hEr h, res_smul, smul_smul,
      smul_smul, mul_comm]
  obtain ⟨w, hw, -⟩ := T.sheaf.existsUnique_gluing' (fun q ↦ σ ⁻¹ᵁ F q) V
    (fun q ↦ homOfLE (hσV (hFV q))) (fun q hq ↦ Opens.mem_iSup.2 ⟨⟨q, hq⟩, hqF ⟨q, hq⟩⟩) v
    fun q l ↦ by
      let W := F q ⊓ F l
      let x : Γ(L, W) := L.res inf_le_left (e q)
      refine (hgen' q (σ ⁻¹ᵁ W) (σ.preimage_mono inf_le_left)).1 ?_
      have h1 := (hloc q W inf_le_left x).symm.trans (hloc l W inf_le_right x)
      have h2 : E W (s W ((inf_le_left : W ≤ F q).trans (hFV q)) x) =
          K.res (σ.preimage_mono inf_le_left) (E (F q) (s (F q) (hFV q) (e q))) :=
        (congrArg (E W) (res_appOn φ.hom _ inf_le_left (e q)).symm).trans
          (hEr inf_le_left _).symm
      rw [h2] at h1
      exact h1
  refine ⟨fun W hW ↦ Z.presheaf.map (homOfLE hW).op (p.app V w) • s W hW,
    fun {W W'} hW h x ↦ ?_, fun W hW x ↦ ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, res_smul, res_appOn,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  · rw [LinearMap.smul_apply]
    change E W (_ • _) = R W x
    rw [hEs, app_map_app hσ w W hW (hσV hW)]
    refine eq_of_forall_res_eq (M := K) (fun q ↦ σ ⁻¹ᵁ W ⊓ σ ⁻¹ᵁ F q) (fun q ↦ inf_le_left)
      (fun z hz ↦ Opens.mem_iSup.2 ⟨⟨z, hσV hW hz⟩, hz, hqF ⟨z, hσV hW hz⟩⟩) fun q ↦ ?_
    have h1 := hloc q (W ⊓ F q) inf_le_right (L.res inf_le_left x)
    rw [← hRr inf_le_left, ← res_appOn φ.hom (hW.trans hV) inf_le_left x, ← hEr inf_le_left] at h1
    rw [res_smul]
    refine Eq.trans ?_ h1.symm
    refine congrArg₂ (· • ·) ?_ rfl
    rw [← hw q]
    exact (ConcreteCategory.congr_hom (T.presheaf.map_comp (homOfLE (hσV hW)).op
        (homOfLE inf_le_left).op) w).symm.trans
      (ConcreteCategory.congr_hom (T.presheaf.map_comp (homOfLE (hσV (hFV q))).op
        (homOfLE (σ.preimage_mono (inf_le_right : W ⊓ F q ≤ F q))).op) w)

/-- Over such an open two maps inducing the same one along `σ` are equal. -/
theorem lift_unique (hσ : σ ≫ p = 𝟙 T) (hp : ∀ V : T.Opens, Function.Surjective (p.app V))
    (hL' : L'.IsInvertible)
    (φ : L.restrict m ≅ L'.restrict m) {V : T.Opens} (hV : p ⁻¹ᵁ V ≤ m.opensRange)
    (t t' : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → (Γ(L, W) →ₗ[Γ(Z, W)] Γ(L', W)))
    (ht : ∀ {W W'} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) (x : Γ(L, W)),
      L'.res h (t W hW x) = t W' (h.trans hW) (L.res h x))
    (ht' : ∀ {W W'} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) (x : Γ(L, W)),
      L'.res h (t' W hW x) = t' W' (h.trans hW) (L.res h x))
    (he : ∀ W hW x, ((pullbackPushforwardAdjunction σ).unit.app L').app W (t W hW x) =
      ((pullbackPushforwardAdjunction σ).unit.app L').app W (t' W hW x))
    (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) (x : Γ(L, W)) : t W hW x = t' W hW x := by
  let η := (pullbackPushforwardAdjunction σ).unit.app L'
  let K : T.Modules := (pullback σ).obj L'
  have hfr : ∀ z ∈ p ⁻¹ᵁ V, ∃ (W : Z.Opens) (e : Γ(L', W)), z ∈ W ∧ W ≤ p ⁻¹ᵁ V ∧
      ∀ (W' : Z.Opens) (hW : W' ≤ W), Function.Bijective fun a : Γ(Z, W') ↦ a • L'.res hW e :=
    fun z hz ↦ by
      obtain ⟨W, e, hzW, -, he⟩ := exists_frame (hL'.restrict (𝟙 Z)) (x := z) ⟨z, rfl⟩
      exact ⟨W ⊓ p ⁻¹ᵁ V, L'.res inf_le_left e, ⟨hzW, hz⟩, inf_le_right,
        fun W' h ↦ by simpa only [res_res] using he W' (h.trans inf_le_left)⟩
  obtain ⟨A, hA⟩ := exists_scalar hfr
    (fun W hW ↦ (t W hW - t' W hW).comp (appOn φ.inv W (hW.trans hV)))
    fun {W W'} hW h y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply]
      rw [← res_appOn φ.inv (hW.trans hV) h y, ← ht hW h, ← ht' hW h]
      exact map_sub (L'.presheaf.map (homOfLE h).op).hom _ _
  obtain ⟨v, rfl⟩ := hp V A
  have hv : v = 0 := by
    refine TopCat.Presheaf.IsSheaf.section_ext T.sheaf.2 fun q hq ↦ ?_
    have hqV : σ q ∈ p ⁻¹ᵁ V := by
      have : p (σ q) = q := congrArg (fun φ : T ⟶ T ↦ φ q) hσ
      change p (σ q) ∈ V
      rw [this]
      exact hq
    obtain ⟨W₀, e, hqW, hW₀, hgen⟩ := hfr (σ q) hqV
    have hle : σ ⁻¹ᵁ W₀ ≤ V := fun z hz ↦ by
      have : p (σ z) = z := congrArg (fun φ : T ⟶ T ↦ φ z) hσ
      exact this ▸ hW₀ hz
    refine ⟨σ ⁻¹ᵁ W₀, hle, hqW, ?_⟩
    refine (bijective_smul_pullback σ hL' hgen (σ ⁻¹ᵁ W₀) le_rfl).1 ?_
    let E (y : Γ(L', W₀)) : Γ(K, σ ⁻¹ᵁ W₀) := η.app W₀ y
    have h1 := congrArg E (hA W₀ hW₀ e)
    have h2 : E (((t W₀ hW₀ - t' W₀ hW₀).comp (appOn φ.inv W₀ (hW₀.trans hV))) e) = 0 := by
      refine ((map_sub (η.app W₀).hom _ _).trans ?_)
      exact sub_eq_zero.2 (he W₀ hW₀ _)
    have h3 : ∀ a : Γ(Z, W₀), E (a • e) = σ.app W₀ a • E e := fun a ↦ η.app_smul a e
    rw [h2, h3, app_map_app hσ v W₀ hW₀ hle] at h1
    refine (((congrArg (_ • ·) (res_self (M := K) (E e))).trans h1.symm).trans ?_)
    exact ((congrArg (· • _) (map_zero (T.presheaf.map (homOfLE hle).op).hom)).trans
      (zero_smul _ _)).symm
  have h := hA W hW (appOn φ.hom W (hW.trans hV) x)
  rw [hv, map_zero, map_zero, zero_smul, LinearMap.comp_apply, ← appOn_comp, φ.hom_inv_id,
    appOn_id, LinearMap.sub_apply] at h
  exact sub_eq_zero.1 h

/-- Restriction along the section is a bijection on morphisms of line bundles isomorphic locally
on the base. -/
theorem bijective_pullback_map (hσ : σ ≫ p = 𝟙 T)
    (hp : ∀ V : T.Opens, Function.Surjective (p.app V)) (hL : L.IsInvertible)
    (hL' : L'.IsInvertible)
    (hloc : ∀ q : T, ∃ (Zi : Scheme.{u}) (m : Zi ⟶ Z) (_ : IsOpenImmersion m) (V : T.Opens),
      q ∈ V ∧ m.opensRange = p ⁻¹ᵁ V ∧ Nonempty (L.restrict m ≅ L'.restrict m)) :
    Function.Bijective fun φ : L ⟶ L' ↦ (pullback σ).map φ := by
  choose Zi m hm V hqV hrange hiso using hloc
  have φ := fun q ↦ (hiso q).some
  let η := (pullbackPushforwardAdjunction σ).unit.app L'
  have hmcov : ⨆ q, (m q).opensRange = ⊤ := eq_top_iff.2 fun z _ ↦
    Opens.mem_iSup.2 ⟨p z, (hrange _).ge (hqV (p z))⟩
  suffices h : Function.Bijective fun ψ : L ⟶ L' ↦ ψ ≫ η by
    refine (Function.Bijective.of_comp_iff' ((pullbackPushforwardAdjunction σ).homEquiv L
      ((pullback σ).obj L')).bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun ψ ↦ ?_)).mpr h
    exact (Adjunction.homEquiv_unit _ _ _ _).trans
      ((pullbackPushforwardAdjunction σ).unit.naturality ψ).symm
  let lin : ∀ (ψ : L ⟶ L') (W : Z.Opens), Γ(L, W) →ₗ[Γ(Z, W)] Γ(L', W) := fun ψ W ↦
    { toFun := ψ.app W, map_add' := map_add _, map_smul' := fun a x ↦ ψ.app_smul a x }
  refine ⟨fun ψ ψ' h ↦ hom_ext_of_forall_restrict m hmcov fun q ↦ hom_ext_appOn fun W hW x ↦ ?_,
    fun r ↦ ?_⟩
  · rw [appOn_map, appOn_map]
    exact lift_unique hσ hp hL' (φ q) (hrange q).ge (fun W _ ↦ lin ψ W) (fun W _ ↦ lin ψ' W)
      (fun _ h x ↦ res_app ψ h x) (fun _ h x ↦ res_app ψ' h x)
      (fun W _ x ↦ congr(($h).app W x)) W (hW.trans (hrange q).le) x
  · choose t ht hte using fun q ↦ exists_lift_of_iso hσ hL hL' (φ q) (hrange q).ge r
    choose ψ hψ using fun q ↦ exists_hom_appOn (f := m q)
      (fun W hW ↦ t q W (hW.trans (hrange q).le)) fun hW h x ↦ ht q _ h x
    obtain ⟨Ψ, hΨ, -⟩ := existsUnique_hom_of_forall_restrict m hmcov ψ fun q l W hq hl x ↦ by
      rw [hψ, hψ]
      exact lift_unique hσ hp hL' (φ q) (V := V q ⊓ V l)
        ((p.preimage_mono inf_le_left).trans (hrange q).ge)
        (fun W hW ↦ t q W (hW.trans (p.preimage_mono inf_le_left)))
        (fun W hW ↦ t l W (hW.trans (p.preimage_mono inf_le_right)))
        (fun _ h x ↦ ht q _ h x) (fun _ h x ↦ ht l _ h x)
        (fun W _ x ↦ (hte q W _ x).trans (hte l W _ x).symm) W
        (le_inf (hq.trans (hrange q).le) (hl.trans (hrange l).le)) x
    refine ⟨Ψ, Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.ext fun x ↦ ?_⟩
    refine eq_of_forall_res_eq (M := (pushforward σ).obj ((pullback σ).obj L'))
      (fun q ↦ W ⊓ (m q).opensRange) (fun q ↦ inf_le_left) (le_iSup_inf_opensRange hmcov W)
      fun q ↦ ?_
    rw [res_app, res_app]
    change η.app _ (Ψ.app _ _) = _
    rw [← appOn_map (f := m q) Ψ _ inf_le_right, hΨ, hψ]
    exact hte q _ _ _

end Section

end AlgebraicGeometry.Scheme.Modules
