import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega.Presheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# A generator of the functions vanishing on a section

Let `δ` be a section of `p : N ⟶ Y` such that over each affine open of `Y` the functions on `N`
vanishing on `δ` are the differentials of `Y`.  Where the differentials have a basis of one
element, the corresponding function generates the functions vanishing on `δ` freely over every
smaller open.

## Main results

* `AlgebraicGeometry.Scheme.exists_kernel_generator`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge (constants differentials combination differential)

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {Y N : Scheme.{u}} (f : Y ⟶ Spec (.of K)) (p q : N ⟶ Y)
  (δ : Y ⟶ N)

/-- The description of the functions vanishing on `δ` over an affine open by the differentials. -/
def KernelIsDifferentials : Prop :=
  ∀ (W : Y.Opens) (_ : IsAffineOpen W) (h₁ : p ⁻¹ᵁ W ≤ q ⁻¹ᵁ W) (h₀ : W ≤ δ ⁻¹ᵁ p ⁻¹ᵁ W),
    letI := (constants f W).toAlgebra
    ∃ θ : Ω[Γ(Y, W)⁄K] →+ Γ(N, p ⁻¹ᵁ W), Function.Injective θ ∧
      (∀ ω, δ.appLE _ W h₀ (θ ω) = 0) ∧
      (∀ x, δ.appLE _ W h₀ x = 0 → ∃ ω, θ ω = x) ∧
      (∀ x y, δ.appLE _ W h₀ x = 0 → δ.appLE _ W h₀ y = 0 → x * y = 0) ∧
      (∀ (b : Γ(Y, W)) (ω : Ω[Γ(Y, W)⁄K]), θ (b • ω) = p.appLE W _ le_rfl b * θ ω) ∧
      ∀ b : Γ(Y, W), θ (KaehlerDifferential.D K Γ(Y, W) b) =
        q.appLE W _ h₁ b - p.appLE W _ le_rfl b

variable {f p q δ}

/-- Restriction on the neighbourhood of a function from the base. -/
theorem map_appLE_preimage {U V : Y.Opens} (h : V ≤ U) {g : N ⟶ Y} (e : p ⁻¹ᵁ U ≤ g ⁻¹ᵁ U)
    (e' : p ⁻¹ᵁ V ≤ g ⁻¹ᵁ V) (b : Γ(Y, U)) :
    N.presheaf.map (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => h hx)).op
        (g.appLE U _ e b) =
      g.appLE V _ e' (Y.presheaf.map (homOfLE h).op b) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

/-- An expression of a differential restricts. -/
theorem differential_map_eq_smul {U V W : Y.Opens} (hV : V ≤ U) (hW : W ≤ V)
    (ω : (differentials f).obj (op U)) {c a : Γ(Y, V)}
    (h : differential f c =
      a • ((differentials f).map (homOfLE hV).op ω : (differentials f).obj (op V))) :
    differential f (Y.presheaf.map (homOfLE hW).op c) = Y.presheaf.map (homOfLE hW).op a •
      ((differentials f).map (homOfLE (hW.trans hV)).op ω : (differentials f).obj (op W)) := by
  have h' : ((differentials f).map (homOfLE hW).op (differential f c) :
      (differentials f).obj (op W)) = (differentials f).map (homOfLE hW).op
        (a • ((differentials f).map (homOfLE hV).op ω : (differentials f).obj (op V))) := by
    rw [h]
  refine (ClassicalLanglands.CurveBridge.map_differential f hW c).symm.trans (h'.trans ?_)
  refine ((differentials f).map_smul (homOfLE hW).op a _).trans (congrArg (_ • ·) ?_)
  exact (ConcreteCategory.congr_hom ((differentials f).presheaf.map_comp
    (homOfLE hV).op (homOfLE hW).op) ω).symm

/-- Restriction commutes with pulling back along `δ`. -/
theorem map_appLE_section (hδ : δ ≫ p = 𝟙 Y) {U V : Y.Opens} (h : V ≤ U)
    (x : Γ(N, p ⁻¹ᵁ U)) :
    Y.presheaf.map (homOfLE h).op
        (δ.appLE _ U (by rw [← Scheme.Hom.comp_preimage, hδ]; exact le_rfl) x) =
      δ.appLE _ V (by rw [← Scheme.Hom.comp_preimage, hδ]; exact le_rfl)
        (N.presheaf.map (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => h hx)).op x) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

/-- Near each point the function of a basis element restricts to a generator. -/
theorem exists_generator_nhds (hK : KernelIsDifferentials f p q δ) (hδ : δ ≫ p = 𝟙 Y)
    (hpq : ∀ W : Y.Opens, p ⁻¹ᵁ W ≤ q ⁻¹ᵁ W) {U : Y.Opens} (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Module.Basis Unit Γ(Y, U) Ω[Γ(Y, U)⁄K])
    (θ : letI := (constants f U).toAlgebra; Ω[Γ(Y, U)⁄K] →+ Γ(N, p ⁻¹ᵁ U))
    (hθsmul : letI := (constants f U).toAlgebra; ∀ (a : Γ(Y, U)) (ω : Ω[Γ(Y, U)⁄K]),
      θ (a • ω) = p.appLE U _ le_rfl a * θ ω)
    (hθD : letI := (constants f U).toAlgebra; ∀ a : Γ(Y, U),
      θ (KaehlerDifferential.D K Γ(Y, U) a) = q.appLE U _ (hpq U) a - p.appLE U _ le_rfl a)
    {V : Y.Opens} (hV : V ≤ U) {x : Y} (hx : x ∈ V) :
    ∃ (W : Y.Opens) (hW : W ≤ V), x ∈ W ∧
      Function.Injective (fun a => p.appLE W _ le_rfl a * N.presheaf.map
        (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ hx => hV (hW hx))).op (θ (b ()))) ∧
      (∀ c a : Γ(Y, W), differential f c = a •
          ((differentials f).map (homOfLE (hW.trans hV)).op (b ()) : (differentials f).obj (op W)) →
        q.appLE W _ (hpq W) c - p.appLE W _ le_rfl c = p.appLE W _ le_rfl a * N.presheaf.map
          (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ hx => hV (hW hx))).op (θ (b ()))) ∧
      ∀ (h₀ : W ≤ δ ⁻¹ᵁ p ⁻¹ᵁ W) (y : Γ(N, p ⁻¹ᵁ W)), δ.appLE _ W h₀ y = 0 →
        ∃ a, p.appLE W _ le_rfl a * N.presheaf.map
          (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ hx => hV (hW hx))).op (θ (b ())) = y := by
  let _ := (constants f U).toAlgebra
  have hsec : ∀ W : Y.Opens, W ≤ δ ⁻¹ᵁ p ⁻¹ᵁ W := fun W => by
    rw [← Scheme.Hom.comp_preimage, hδ]
    exact le_rfl
  obtain ⟨W, hW, hxW, hWa, hbij⟩ :=
    ClassicalLanglands.CurveBridge.exists_affine_nhds_bijective_combination f hU b hV hx
  let _ := (constants f W).toAlgebra
  obtain ⟨θ', hinj, hθ0', hsurj, -, hθsmul', hθD'⟩ := hK W hWa (hpq W) (hsec W)
  have hcomb : ∀ ω : (differentials f).obj (op U),
      θ' ((differentials f).map (homOfLE (hW.trans hV)).op ω) =
        N.presheaf.map (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ hx => hV (hW hx))).op
          (θ ω) := by
    intro ω
    induction ω using ClassicalLanglands.CurveBridge.differentials_induction with
    | hd c =>
      refine (congrArg θ' (ClassicalLanglands.CurveBridge.map_differential f _ c)).trans
        ((hθD' _).trans (Eq.trans ?_ (congrArg _ (hθD c)).symm))
      rw [map_sub, map_appLE_preimage _ (hpq U) (hpq W), map_appLE_preimage _ le_rfl le_rfl]
    | h0 =>
      exact (congrArg θ' (map_zero ((differentials f).map (homOfLE _).op).hom)).trans
        ((map_zero θ').trans ((congrArg _ (map_zero θ)).trans (map_zero _)).symm)
    | hadd ω ω' hω hω' =>
      exact (congrArg θ' (map_add ((differentials f).map (homOfLE _).op).hom ω ω')).trans
        ((map_add θ' _ _).trans ((congrArg₂ (· + ·) hω hω').trans
          ((map_add _ _ _).symm.trans (congrArg _ (map_add θ ω ω').symm))))
    | hsmul c ω hω =>
      refine (congrArg θ' ((differentials f).map_smul (homOfLE _).op c ω)).trans
        ((hθsmul' _ _).trans (Eq.trans ?_ (congrArg _ (hθsmul c ω)).symm))
      rw [map_mul, hω, map_appLE_preimage _ le_rfl le_rfl]
      rfl
  have hfun : ∀ a : Γ(Y, W), p.appLE W _ le_rfl a *
      N.presheaf.map (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from
      fun _ hx => hV (hW hx))).op (θ (b ())) =
      θ' (combination (differentials f) (fun i => (b i : (differentials f).obj (op U)))
        (hW.trans hV) fun _ => a) := fun a => by
    refine Eq.symm ((congrArg θ' (Fintype.sum_unique _)).trans ?_)
    exact (hθsmul' _ _).trans (congrArg (_ * ·) (hcomb (b ())))
  refine ⟨W, hW, hxW, fun a a' h => congrFun (hbij.1 (hinj ((hfun a).symm.trans (h.trans
    (hfun a'))))) (), fun c a hc => (hθD' c).symm.trans ((congrArg θ' hc).trans
      ((hθsmul' a _).trans (congrArg (_ * ·) (hcomb (b ()))))), fun _ y hy => ?_⟩
  obtain ⟨ω, rfl⟩ := hsurj y hy
  obtain ⟨c, rfl⟩ := hbij.2 ω
  exact ⟨c (), hfun (c ())⟩

/-- **A basis of the differentials gives a generator of the functions vanishing on `δ`.** -/
theorem exists_kernel_generator (hK : KernelIsDifferentials f p q δ) (hδ : δ ≫ p = 𝟙 Y)
    (hpq : ∀ W : Y.Opens, p ⁻¹ᵁ W ≤ q ⁻¹ᵁ W) {U : Y.Opens} (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Module.Basis Unit Γ(Y, U) Ω[Γ(Y, U)⁄K]) :
    letI := (constants f U).toAlgebra
    ∃ g : Γ(N, p ⁻¹ᵁ U), g * g = 0 ∧
      (∀ (V : Y.Opens) (hV : V ≤ U) (c a : Γ(Y, V)), differential f c =
          a • ((differentials f).map (homOfLE hV).op (b ()) : (differentials f).obj (op V)) →
        q.appLE V _ (hpq V) c - p.appLE V _ le_rfl c = p.appLE V _ le_rfl a * N.presheaf.map
          (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => hV hx)).op g) ∧
      ∀ (V : Y.Opens) (hV : V ≤ U) (h₀ : V ≤ δ ⁻¹ᵁ p ⁻¹ᵁ V),
        Function.Injective (fun a => p.appLE V _ le_rfl a *
          N.presheaf.map (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => hV hx)).op g) ∧
        ∀ x, δ.appLE _ V h₀ x = 0 ↔ ∃ a, p.appLE V _ le_rfl a *
          N.presheaf.map (homOfLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U from fun _ hx => hV hx)).op g = x := by
  let _ := (constants f U).toAlgebra
  have hsec : ∀ W : Y.Opens, W ≤ δ ⁻¹ᵁ p ⁻¹ᵁ W := fun W => by
    rw [← Scheme.Hom.comp_preimage, hδ]
    exact le_rfl
  obtain ⟨θ, -, hθ0, -, hθsq, hθsmul, hθD⟩ := hK U hU (hpq U) (hsec U)
  let res : ∀ {W : Y.Opens}, W ≤ U → Γ(N, p ⁻¹ᵁ W) := fun {W} h =>
    N.presheaf.map (homOfLE (show p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U from fun _ hx => h hx)).op (θ (b ()))
  choose W hW hxW hinj hdiff hsurj using fun (V : Y.Opens) (hV : V ≤ U) (x : Y) (hx : x ∈ V) =>
    exists_generator_nhds hK hδ hpq hU b θ hθsmul hθD hV hx
  let OY : TopCat.Sheaf CommRingCat.{u} Y := ⟨Y.presheaf, Y.IsSheaf⟩
  let ON : TopCat.Sheaf CommRingCat.{u} N := ⟨N.presheaf, N.IsSheaf⟩
  have hres : ∀ {A B : Y.Opens} (hA : A ≤ U) (hB : B ≤ A) (a : Γ(Y, A)),
      N.presheaf.map (homOfLE (show p ⁻¹ᵁ B ≤ p ⁻¹ᵁ A from fun _ hx => hB hx)).op
          (p.appLE A _ le_rfl a * res hA) =
        p.appLE B _ le_rfl (Y.presheaf.map (homOfLE hB).op a) * res (hB.trans hA) :=
    fun {A B} hA hB a => by
    rw [map_mul, map_appLE_preimage _ le_rfl le_rfl]
    exact congrArg (_ * ·) (ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm _)
  have inj : ∀ (A : Y.Opens) (hA : A ≤ U), Function.Injective
      (fun a => p.appLE A _ le_rfl a * res hA) := fun A hA a a' h => by
    refine OY.eq_of_locally_eq' (fun x : A => W A hA x.1 x.2) A
      (fun x => homOfLE (hW A hA x.1 x.2))
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW A hA x hx⟩) a a' fun x => hinj A hA x.1 x.2 ?_
    exact (hres hA _ a).symm.trans ((congrArg _ h).trans (hres hA _ a'))
  refine ⟨θ (b ()), hθsq _ _ (hθ0 _) (hθ0 _), fun V hV c a hc => ?_,
    fun V₀ hV₀ h₀ => ⟨inj V₀ hV₀, fun y => ⟨fun hy => ?_, ?_⟩⟩⟩
  · refine ON.eq_of_locally_eq' (fun x : V => p ⁻¹ᵁ W V hV x.1 x.2) _
      (fun x => homOfLE fun _ hz => hW V hV x.1 x.2 hz)
      (fun z hz => Opens.mem_iSup.2 ⟨⟨p z, hz⟩, hxW V hV (p z) hz⟩) _ _ fun x => ?_
    refine Eq.trans ?_ (hres hV (hW V hV x.1 x.2) a).symm
    refine (map_sub (N.presheaf.map _).hom _ _).trans ((congrArg₂ (· - ·)
      (map_appLE_preimage (hW V hV x.1 x.2) (hpq V) (hpq _) c)
      (map_appLE_preimage (hW V hV x.1 x.2) le_rfl le_rfl c)).trans
        (hdiff V hV x.1 x.2 _ _ (differential_map_eq_smul hV (hW V hV x.1 x.2) (b ()) hc)))
  · let hW' : ∀ x : V₀, W V₀ hV₀ x.1 x.2 ≤ V₀ := fun x => hW V₀ hV₀ x.1 x.2
    choose a ha using fun x : V₀ => hsurj V₀ hV₀ x.1 x.2 (hsec _)
      (N.presheaf.map (homOfLE (show p ⁻¹ᵁ W V₀ hV₀ x.1 x.2 ≤ p ⁻¹ᵁ V₀ from
        fun _ hz => hW' x hz)).op y)
      ((map_appLE_section hδ (hW' x) y).symm.trans ((congrArg _ hy).trans (map_zero _)))
    obtain ⟨c, hc, -⟩ := OY.existsUnique_gluing' (fun x : V₀ => W V₀ hV₀ x.1 x.2) V₀
      (fun x => homOfLE (hW' x))
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW V₀ hV₀ x hx⟩) a fun i j => by
        refine inj _ (inf_le_left.trans ((hW' i).trans hV₀)) ?_
        refine (hres ((hW' i).trans hV₀) inf_le_left (a i)).symm.trans (Eq.trans ?_
          (hres ((hW' j).trans hV₀) inf_le_right (a j)))
        rw [ha, ha, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
          ← Functor.map_comp, ← Functor.map_comp]
        rfl
    refine ⟨c, ON.eq_of_locally_eq' (fun x : V₀ => p ⁻¹ᵁ W V₀ hV₀ x.1 x.2) _
      (fun x => homOfLE fun _ hz => hW' x hz)
      (fun z hz => Opens.mem_iSup.2 ⟨⟨p z, hz⟩, hxW V₀ hV₀ (p z) hz⟩) _ _ fun x => ?_⟩
    refine (hres hV₀ (hW' x) c).trans (Eq.trans ?_ (ha x))
    exact congrArg (fun t => p.appLE _ _ le_rfl t * _) (hc x)
  · rintro ⟨a, rfl⟩
    rw [map_mul, ← map_appLE_section hδ hV₀ (θ (b ())), hθ0, map_zero, mul_zero]

end AlgebraicGeometry.Scheme

end
