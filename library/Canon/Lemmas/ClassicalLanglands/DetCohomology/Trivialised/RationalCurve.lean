import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve

/-!
# The determinant of cohomology of the structure sheaf of a rational curve

Over the point, let `X` have only constant global functions and be covered by two affine opens
whose coordinates are inverse on the overlap and the first of which generates the functions on
its open. Then `O` is resolved by one generator in degree zero, so its Euler characteristic is
one.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_unitResolution`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable (k) in
/-- The point `Spec k` as a base. -/
abbrev specBase : Over (Spec (.of k)) := Over.mk (𝟙 _)

/-- The structure sheaf of `X × Spec k`. -/
abbrev totalUnit : (Total f (specBase k)).Modules :=
  SheafOfModules.unit (Total f (specBase k)).ringCatSheaf

/-- Functions on `U ⊆ X` are the functions on `U × Spec k`. -/
abbrev toBox (U : X.Opens) : Γ(X, U) →+* Γ(Total f (specBase k), box f (specBase k) U ⊤) :=
  ((pullback.fst f (specBase k).hom).appLE U (box f (specBase k) U ⊤) fun _ h => h.1).hom

theorem bijective_toBox (U : X.Opens) : Function.Bijective (toBox f U) := by
  have : IsIso (pullback.fst f (specBase k).hom) :=
    inferInstanceAs (IsIso (pullback.fst f (𝟙 _)))
  have h : box f (specBase k) U ⊤ = pullback.fst f (specBase k).hom ⁻¹ᵁ U :=
    le_antisymm (fun x hx => hx.1) fun x hx => ⟨hx, trivial⟩
  have : IsIso ((pullback.fst f (specBase k).hom).appLE U (box f (specBase k) U ⊤)
      fun _ h => h.1) := by
    rw [Scheme.Hom.appLE]
    have : IsIso (homOfLE (show box f (specBase k) U ⊤ ≤
        pullback.fst f (specBase k).hom ⁻¹ᵁ U from fun _ h => h.1)).op := by
      rw [show homOfLE _ = eqToHom h from rfl]
      infer_instance
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem resBox_toBox {U U' : X.Opens} (h : U' ≤ U) (a : Γ(X, U)) :
    resBox (E := totalUnit f) (V := (⊤ : (specBase k).left.Opens)) h (toBox f U a) =
      toBox f U' (X.presheaf.map (homOfLE h).op a) :=
  (ConcreteCategory.congr_hom ((Scheme.Hom.appLE_map _ _
    (homOfLE (box_mono h le_rfl)).op).trans
      (Scheme.Hom.map_appLE _ _ (homOfLE h).op).symm) a)

/-- If the first coordinate generates its chart, the functions on the overlap are sums of
functions from the two charts. -/
theorem exists_add_eq {U₀ U₁ : X.Opens} (hU₀ : IsAffineOpen U₀) {t : Γ(X, U₀)} {s : Γ(X, U₁)}
    (hmul : X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op t *
      X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op s = 1)
    (hbasic : X.basicOpen t = U₀ ⊓ U₁)
    (hgen : Subring.closure (Set.range (constants f U₀) ∪ {t}) = ⊤) (z : Γ(X, U₀ ⊓ U₁)) :
    ∃ a b, z = X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op a +
      X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op b := by
  let ρ₀ : Γ(X, U₀) →+* Γ(X, U₀ ⊓ U₁) := (X.presheaf.map (homOfLE inf_le_left).op).hom
  let ρ₁ : Γ(X, U₁) →+* Γ(X, U₀ ⊓ U₁) := (X.presheaf.map (homOfLE inf_le_right).op).hom
  let := ρ₀.toAlgebra
  have : IsLocalization.Away t Γ(X, U₀ ⊓ U₁) :=
    hU₀.isLocalization_of_eq_basicOpen t (homOfLE inf_le_left) hbasic.symm
  have hts : ρ₀ t * ρ₁ s = 1 := hmul
  have hp : ∀ (q : Polynomial k) (n : ℕ),
      ∃ a b, ρ₀ (Polynomial.eval₂ (constants f U₀) t q) * ρ₁ s ^ n = ρ₀ a + ρ₁ b := by
    intro q n
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, b, hab⟩ := hp
      obtain ⟨a', b', hab'⟩ := hq
      refine ⟨a + a', b + b', ?_⟩
      rw [Polynomial.eval₂_add, map_add, add_mul, hab, hab', map_add, map_add]
      abel
    | monomial i c =>
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      rcases le_total n i with h | h
      · refine ⟨constants f U₀ c * t ^ (i - n), 0, ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [map_zero, add_zero, map_mul, map_pow, Nat.add_sub_cancel_left, pow_add, mul_assoc,
          mul_comm (ρ₀ t ^ n), mul_assoc (ρ₀ t ^ m), ← mul_pow, hts, one_pow, mul_one]
      · refine ⟨0, constants f U₁ c * s ^ (n - i), ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        have hc : ρ₀ (constants f U₀ c) = ρ₁ (constants f U₁ c) :=
          (map_constants f inf_le_left c).trans (map_constants f inf_le_right c).symm
        rw [map_zero, zero_add, map_mul, map_pow, Nat.add_sub_cancel_left, pow_add, mul_assoc,
          ← mul_assoc (ρ₀ t ^ i), ← mul_pow, hts, one_pow, one_mul, hc]
  obtain ⟨⟨a, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers t) z
  have ha : a ∈ (Polynomial.eval₂RingHom (constants f U₀) t).range := by
    have h : a ∈ Subring.closure (Set.range (constants f U₀) ∪ {t}) := hgen ▸ Subring.mem_top a
    refine (Subring.closure_le.2 ?_) h
    rintro _ (⟨c, rfl⟩ | rfl)
    exacts [⟨Polynomial.C c, Polynomial.eval₂_C _ _⟩, ⟨Polynomial.X, Polynomial.eval₂_X _ _⟩]
  obtain ⟨q, rfl⟩ := ha
  obtain ⟨a', b', hab⟩ := hp q n
  refine ⟨a', b', Eq.trans ?_ hab⟩
  show z = _
  rw [← show z * ρ₀ (t ^ n) = ρ₀ (Polynomial.eval₂ (constants f U₀) t q) from hz, map_pow,
    mul_assoc, ← mul_pow, hts, one_pow, mul_one]

/-- The frame `O → 0` generated by the section one. -/
abbrev oneFrame (W : (specBase k).left.Opens) : Frame (totalUnit f) W :=
  ⟨1, 0, 0, fun _ U => (1 : Γ(Total f (specBase k), box f (specBase k) U.1 W)), Fin.elim0⟩

/-- The sections one are compatible with the differentials. -/
theorem differential_oneFrame (W : (specBase k).left.Opens) (i : Fin 1) :
    differential ((oneFrame f W).gen₀ i) = 0 := by
  funext U U'
  exact sub_eq_zero.2 ((map_one ((Total f (specBase k)).presheaf.map (homOfLE _).op).hom).trans
    (map_one ((Total f (specBase k)).presheaf.map (homOfLE _).op).hom).symm)

/-- For two charts with inverse coordinates, one of which generates, and only constant global
functions, the structure sheaf is quasi-isomorphic to `O → 0` over the point. -/
theorem isQuasiIso_oneFrame_top [IsSeparated f] (hf : Function.Bijective f.appTop)
    (U₀ U₁ : X.affineOpens) [Nonempty U₀.1] (hcov : U₀.1 ⊔ U₁.1 = ⊤) {t : Γ(X, U₀.1)}
    {s : Γ(X, U₁.1)}
    (hmul : X.presheaf.map (homOfLE (inf_le_left : U₀.1 ⊓ U₁.1 ≤ U₀.1)).op t *
      X.presheaf.map (homOfLE (inf_le_right : U₀.1 ⊓ U₁.1 ≤ U₁.1)).op s = 1)
    (hbasic : X.basicOpen t = U₀.1 ⊓ U₁.1)
    (hgen : Subring.closure (Set.range (constants f U₀.1) ∪ {t}) = ⊤) :
    (oneFrame f ⊤).IsQuasiIso := by
  have hcomb : ∀ (x : Fin 1 → Γ((specBase k).left, ⊤)) (U : X.affineOpens),
      combination₀ (oneFrame f ⊤).gen₀ x U = (pullback.snd f (specBase k).hom).appLE ⊤
          (box f (specBase k) U.1 ⊤) (box_le_preimage U.1 ⊤) (x 0) := fun x U =>
    (Fin.sum_univ_one _).trans (mul_one ((pullback.snd f (specBase k).hom).appLE ⊤
      (box f (specBase k) U.1 ⊤) (box_le_preimage U.1 ⊤) (x 0) :
        Γ(Total f (specBase k), box f (specBase k) U.1 ⊤)))
  have hsnd : ∀ (U : X.Opens) (r : Γ((specBase k).left, ⊤)),
      (pullback.snd f (specBase k).hom).appLE ⊤ (box f (specBase k) U ⊤) (box_le_preimage U ⊤) r =
        toBox f U (f.appLE ⊤ U le_top r) := by
    intro U r
    have h : pullback.snd f (specBase k).hom = pullback.fst f (specBase k).hom ≫ f :=
      ((pullback.condition (f := f) (g := (specBase k).hom)).trans (Category.comp_id _)).symm
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE
      (pullback.fst f (specBase k).hom) f ⊤ U (box f (specBase k) U ⊤) le_top
      fun _ hx => hx.1) r).symm
    have hh : ∀ (g g' : Total f (specBase k) ⟶ Spec (.of k)), g = g' → ∀ e e',
        g.appLE ⊤ (box f (specBase k) U ⊤) e = g'.appLE ⊤ (box f (specBase k) U ⊤) e' := by
      rintro _ _ rfl _ _
      rfl
    exact ConcreteCategory.congr_hom (hh _ _ h _ _) r
  have : (totalUnit f).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_unit _
  have hquis := isQuis_toPair (f := f) (E := totalUnit f) (V := (⊤ : (specBase k).left.Opens))
    (isAffineOpen_top (Spec (.of k))) U₀ U₁ hcov
  refine ⟨fun j => j.elim0, fun i => (differential_oneFrame f ⊤ i).trans (funext₂ fun U U' =>
      Finset.sum_empty.symm), fun x _ hx => ?_, fun c hc => ?_,
    fun y _ _ => ⟨0, funext fun j => j.elim0⟩, fun σ hσ => ?_⟩
  · have h := ((hcomb x U₀).symm.trans (congrFun hx U₀))
    rw [hsnd] at h
    have h' := (bijective_toBox f U₀.1).1 (h.trans (map_zero _).symm)
    have : Nontrivial Γ(X, U₀.1) := inferInstance
    have hk : IsField Γ(Spec (.of k), ⊤) :=
      MulEquiv.isField (Field.toIsField k) (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
    let := hk.toField
    exact funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact (RingHom.injective (f.appLE ⊤ U₀.1 le_top).hom) (h'.trans (map_zero _).symm)
  · have hd : ∀ A B, differential c A B = 0 := fun A B => congrFun (congrFun hc A) B
    have hAB : ∀ (A B : X.affineOpens) {W : X.Opens} (hA : W ≤ A.1) (hB : W ≤ B.1),
        resBox hA (c A) = resBox hB (c B) := fun A B W hA hB => by
      have := resBox_differential c A B (le_inf hA hB)
      rw [hd, map_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    obtain ⟨g, hg₀, hg₁⟩ := exists_glue hcov (U := ⊤) (E := totalUnit f)
      (V := (⊤ : (specBase k).left.Opens))
      (resBox (inf_le_right : ⊤ ⊓ U₀.1 ≤ U₀.1) (c U₀))
      (resBox (inf_le_right : ⊤ ⊓ U₁.1 ≤ U₁.1) (c U₁)) (by
        rw [resBox_resBox, resBox_resBox]
        exact hAB _ _ _ _)
    obtain ⟨a, ha⟩ := (bijective_toBox f ⊤).2 g
    obtain ⟨r, hr⟩ := hf.2 a
    refine ⟨fun _ => r, funext fun j => j.elim0, funext fun U => (hcomb _ U).trans ?_⟩
    rw [hsnd]
    have e : toBox f U.1 (f.appLE ⊤ U.1 le_top r) = resBox (le_top : U.1 ≤ ⊤) g := by
      rw [← ha, resBox_toBox, ← hr]
      rfl
    refine e.trans (eq_of_resBox_eq hcov ?_ ?_)
    · have := congrArg (resBox (inf_le_inf_right _ le_top : U.1 ⊓ U₀.1 ≤ ⊤ ⊓ U₀.1)) hg₀
      rw [resBox_resBox] at this ⊢
      rw [this, resBox_resBox]
      exact hAB _ _ _ _
    · have := congrArg (resBox (inf_le_inf_right _ le_top : U.1 ⊓ U₁.1 ≤ ⊤ ⊓ U₁.1)) hg₁
      rw [resBox_resBox] at this ⊢
      rw [this, resBox_resBox]
      exact hAB _ _ _ _
  · obtain ⟨z, hz⟩ := (bijective_toBox f (U₀.1 ⊓ U₁.1)).2 (σ U₀ U₁)
    obtain ⟨a, b, hab⟩ := exists_add_eq f U₀.2 hmul hbasic hgen z
    obtain ⟨c, hc⟩ := hquis.inj₁ ⟨σ, hσ⟩ (toBox f U₀.1 (-a), toBox f U₁.1 b) (by
      show σ U₀ U₁ = resBox (E := totalUnit f) (V := (⊤ : (specBase k).left.Opens)) inf_le_right (toBox f U₁.1 b) -
        resBox (E := totalUnit f) (V := (⊤ : (specBase k).left.Opens)) inf_le_left (toBox f U₀.1 (-a))
      rw [resBox_toBox, resBox_toBox, ← hz, hab, map_neg, map_neg, map_add, add_comm]
      exact (sub_neg_eq_add (α := Γ(Total f (specBase k), box f (specBase k) (U₀.1 ⊓ U₁.1) ⊤)) _ _).symm)
    refine ⟨0, c, funext₂ fun A B => ?_⟩
    rw [← show differential c = σ from congrArg Subtype.val hc]
    exact ((congrArg (· + differential c A B) (Finset.sum_empty (f := fun j : Fin 0 => _))).trans
      (zero_add _)).symm

/-- For two charts with inverse coordinates, one of which generates, and only constant global
functions, the structure sheaf over the point has a resolution with Euler characteristic one. -/
theorem exists_unitResolution [IsSeparated f] (hf : Function.Bijective f.appTop)
    (U₀ U₁ : X.affineOpens) [Nonempty U₀.1] (hcov : U₀.1 ⊔ U₁.1 = ⊤) {t : Γ(X, U₀.1)}
    {s : Γ(X, U₁.1)}
    (hmul : X.presheaf.map (homOfLE (inf_le_left : U₀.1 ⊓ U₁.1 ≤ U₀.1)).op t *
      X.presheaf.map (homOfLE (inf_le_right : U₀.1 ⊓ U₁.1 ≤ U₁.1)).op s = 1)
    (hbasic : X.basicOpen t = U₀.1 ⊓ U₁.1)
    (hgen : Subring.closure (Set.range (constants f U₀.1) ∪ {t}) = ⊤) :
    ∃ a : Resolution (totalUnit f) (⟨⊤, isAffineOpen_top (Spec (.of k))⟩ : (specBase k).left.affineOpens),
      a.rank₀ = 1 ∧ a.rank₁ = 0 := by
  refine ⟨⟨oneFrame f ⊤, fun W h => ?_⟩, rfl, rfl⟩
  have hres : (oneFrame f ⊤).restrict h = oneFrame f W.1 :=
    Frame.ext rfl rfl (heq_of_eq (funext fun j => j.elim0))
      (heq_of_eq (funext₂ fun i U =>
        map_one ((Total f (specBase k)).presheaf.map (homOfLE _).op).hom))
      (heq_of_eq (funext fun j => j.elim0))
  rw [hres]
  rcases PointCurve.point_opens (k := k) W.1 with hW | hW
  · have hsub : ∀ U : X.Opens, Subsingleton Γ(totalUnit f, box f (specBase k) U W.1) := fun U => by
      rw [hW, show box f (specBase k) U ⊥ = ⊥ from bot_unique fun x hx => hx.2.elim]
      exact inferInstanceAs (Subsingleton Γ(Total f (specBase k), ⊥))
    have : Subsingleton Γ((specBase k).left, W.1) := by
      rw [hW]
      infer_instance
    exact ⟨fun j => j.elim0, fun i => funext₂ fun U U' => (hsub _).elim _ _,
      fun x _ _ => Subsingleton.elim _ _,
      fun c _ => ⟨0, Subsingleton.elim _ _, funext fun U => (hsub _).elim _ _⟩,
      fun y _ _ => ⟨0, funext fun j => j.elim0⟩,
      fun σ _ => ⟨0, 0, funext₂ fun U U' => (hsub _).elim _ _⟩⟩
  · rw [hW]
    exact isQuasiIso_oneFrame_top f hf U₀ U₁ hcov hmul hbasic hgen

end AlgebraicGeometry.DetCohomology
