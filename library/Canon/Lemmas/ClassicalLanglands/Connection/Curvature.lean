import Canon.Lemmas.ClassicalLanglands.Connection.InversionField
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine

/-!
# Curvature of anti-symmetric line bundles

Let `σ` be an endomorphism of a scheme which reverses two commuting derivations of the structure
sheaf and fixes the global functions, these being constant for both derivations. If `M ⊗ σ^* M`
is trivial then any derivatives of `M` along the two derivations commute, two being invertible:
their curvature is a global function equal to its opposite.

On `A × T` the inversion of a commutative group scheme `A` reverses the lifts of the invariant
vector fields, so derivatives along them of such a bundle commute.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsDerivativeAlong.comm_of_tensor_trivial`: the lemma.
* `ClassicalLanglands.IsLiftedField.derivative_comm`: its form on `A × T`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge (IsFrame)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M : X.Modules}
  {D D' : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)} {a b : ∀ W : X.Opens, Γ(M, W) →+ Γ(M, W)}
  {σ : X ⟶ X}

/-- Near every point a trivialisation of `M ⊗ σ^* M` pairs two generators to an invertible
function. -/
theorem exists_generator_pair (hM : M.IsInvertible)
    (φ : tensorObj M ((pullback σ).obj M) ≅ SheafOfModules.unit X.ringCatSheaf) (x : X) :
    ∃ (U U' : X.Opens) (h : U ≤ σ ⁻¹ᵁ U') (e : Γ(M, U)) (e' : Γ(M, U')), x ∈ U ∧
      IsGenerator M e ∧ IsGenerator M e' ∧
        ∃ w : Γ(X, U), (show Γ(X, U) from
          φ.hom.app U (tmul e (pullbackSectionHom σ M h e'))) * w = 1 := by
  obtain ⟨U₁, hx₁, e₁, he₁⟩ := hM.exists_isGenerator x
  obtain ⟨U', hxU', e', he'⟩ := hM.exists_isGenerator (σ x)
  let U := U₁ ⊓ σ ⁻¹ᵁ U'
  have h : U ≤ σ ⁻¹ᵁ U' := inf_le_right
  have he := he₁.res (inf_le_left : U ≤ U₁)
  refine ⟨U, U', h, _, e', ⟨hx₁, hxU'⟩, he, he', ?_⟩
  have hpull : IsGenerator ((pullback σ).obj M) (pullbackSectionHom σ M h e') := by
    rw [← res_pullbackSection M le_rfl h]
    have := hM.isQuasicoherent
    exact (isGenerator_iff_isFrame.2 ((isGenerator_iff_isFrame.1 he').pullback σ)).res h
  have ht : IsGenerator (tensorObj M ((pullback σ).obj M))
      (tmul (M.res (inf_le_left : U ≤ U₁) e₁) (pullbackSectionHom σ M h e')) :=
    isGenerator_iff_isFrame.2 (IsFrame.congr_unique
      (ClassicalLanglands.CurveBridge.IsFrame.reindex
        ((isGenerator_iff_isFrame.1 he).tmul (isGenerator_iff_isFrame.1 hpull))
        (Equiv.prodUnique (Fin 1) (Fin 1)).symm))
  obtain ⟨w, hw⟩ := (ht U le_rfl).2 (φ.inv.app U (1 : Γ(X, U)))
  refine ⟨w, ?_⟩
  have e := congrArg (φ.hom.app U) hw
  simp only [res_self, Hom.app_smul] at e
  rw [mul_comm]
  exact e.trans congr(($(φ.inv_hom_id)).app U (1 : Γ(X, U)))

/-- If `σ` reverses two commuting derivations and fixes the global functions, on which both
vanish, and `M ⊗ σ^* M` is trivial, then derivatives of `M` along them commute when two is
invertible. -/
theorem IsDerivativeAlong.comm_of_tensor_trivial (hD : IsSheafDerivation D)
    (hD' : IsSheafDerivation D') (hcomm : ∀ W r, D W (D' W r) = D' W (D W r))
    (hσD : ∀ {U V : X.Opens} (h : V ≤ σ ⁻¹ᵁ U) (r : Γ(X, U)),
      D V (σ.appLE U V h r) = -σ.appLE U V h (D U r))
    (hσD' : ∀ {U V : X.Opens} (h : V ≤ σ ⁻¹ᵁ U) (r : Γ(X, U)),
      D' V (σ.appLE U V h r) = -σ.appLE U V h (D' U r))
    (hD₀ : ∀ f, D ⊤ f = 0) (hD'₀ : ∀ f, D' ⊤ f = 0) (hσ : ∀ f, σ.appTop f = f)
    (h2 : IsUnit (2 : Γ(X, ⊤))) (hM : M.IsInvertible)
    (φ : tensorObj M ((pullback σ).obj M) ≅ SheafOfModules.unit X.ringCatSheaf)
    (ha : IsDerivativeAlong D M a) (hb : IsDerivativeAlong D' M b)
    (W : X.Opens) (s : Γ(M, W)) : a W (b W s) = b W (a W s) := by
  choose U U' hU e e' hxU he he' w hw using exists_generator_pair hM φ
  let θ : ∀ (W U' : X.Opens), W ≤ σ ⁻¹ᵁ U' → Γ(M, W) → Γ(M, U') → Γ(X, W) := fun W U' h m m' =>
    (show Γ(X, W) from φ.hom.app W (tmul m (pullbackSectionHom σ M h m')))
  have hθsmul : ∀ W U' h (r : Γ(X, W)) (r' : Γ(X, U')) m m',
      θ W U' h (r • m) (r' • m') = r * σ.appLE U' W h r' * θ W U' h m m' := by
    intro W U' h r r' m m'
    simp only [θ, pullbackSection_smul, smul_tmul_left, tmul_smul_right, smul_smul, Hom.app_smul]
    rw [mul_comm r]
    rfl
  have hθres : ∀ {W W' U' U'' : X.Opens} (hW : W' ≤ W) (h : W ≤ σ ⁻¹ᵁ U') (hU : U'' ≤ U')
      (h' : W' ≤ σ ⁻¹ᵁ U'') (m : Γ(M, W)) (m' : Γ(M, U')),
      θ W' U'' h' (M.res hW m) (M.res hU m') =
        X.presheaf.map (homOfLE hW).op (θ W U' h m m') := by
    intro W W' U' U'' hW h hU h' m m'
    simp only [θ]
    rw [pullbackSection_res, ← res_pullbackSection M h hW, ← res_tmul hW]
    exact ConcreteCategory.congr_hom (φ.hom.mapPresheaf.naturality (homOfLE hW).op) _
  have hσres : ∀ {U U' V V' : X.Opens} (h : V ≤ σ ⁻¹ᵁ U) (hV : V' ≤ V) (hU : U' ≤ U)
      (h' : V' ≤ σ ⁻¹ᵁ U') (r : Γ(X, U)),
      X.presheaf.map (homOfLE hV).op (σ.appLE U V h r) =
        σ.appLE U' V' h' (X.presheaf.map (homOfLE hU).op r) := fun h hV hU h' r =>
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) r).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h' (homOfLE hU).op) r).symm
  have value : ∀ (D : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)) (a : ∀ W, Γ(M, W) →+ Γ(M, W)),
      IsSheafDerivation D → IsDerivativeAlong D M a →
      (∀ {U V : X.Opens} (h : V ≤ σ ⁻¹ᵁ U) (r : Γ(X, U)),
        D V (σ.appLE U V h r) = -σ.appLE U V h (D U r)) →
      ∃ (α : ∀ x, Γ(X, U' x)) (a' : ∀ W, Γ(M, W) →+ Γ(M, W)), IsDerivativeAlong D M a' ∧
        (∀ x, a (U' x) (e' x) = α x • e' x) ∧
        ∀ x, a' (U x) (e x) = (w x * D (U x) (θ (U x) (U' x) (hU x) (e x) (e' x)) +
          σ.appLE (U' x) (U x) (hU x) (α x)) • e x := by
    intro D a hD ha hσD
    choose α hα using fun x => (he' x (U' x) le_rfl).2 (a (U' x) (e' x))
    simp only [res_self] at hα
    let u := fun x => θ (U x) (U' x) (hU x) (e x) (e' x)
    let c := fun x => w x * D (U x) (u x) + σ.appLE (U' x) (U x) (hU x) (α x)
    have hc : ∀ (i j : X) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (r : Γ(X, W)),
        M.res hj (e j) = r • M.res hi (e i) → X.presheaf.map (homOfLE hj).op (c j) * r =
          D W r + r * X.presheaf.map (homOfLE hi).op (c i) := by
      intro i j W hi hj r hr
      let W' := U' i ⊓ U' j
      have hW' : W ≤ σ ⁻¹ᵁ W' := fun y hy => ⟨hU i (hi hy), hU j (hj hy)⟩
      obtain ⟨r', hr'⟩ := (he' i W' inf_le_left).2 (M.res inf_le_right (e' j))
      dsimp only at hr'
      have hu : X.presheaf.map (homOfLE hj).op (u j) = r * σ.appLE W' W hW' r' *
          X.presheaf.map (homOfLE hi).op (u i) := by
        rw [← hθres hj (hU j) inf_le_right hW', ← hr', hr, hθsmul,
          hθres hi (hU i) inf_le_left hW']
      have hwu : ∀ x (hx : W ≤ U x), X.presheaf.map (homOfLE hx).op (u x) *
          X.presheaf.map (homOfLE hx).op (w x) = 1 := fun x hx => by
        rw [← map_mul, hw x, map_one]
      have hα' : X.presheaf.map (homOfLE (inf_le_right : W' ≤ U' j)).op (α j) * r' =
          D W' r' + r' * X.presheaf.map (homOfLE (inf_le_left : W' ≤ U' i)).op (α i) := by
        refine (he' i W' inf_le_left).1 ?_
        have h₁ := congrArg (M.res (inf_le_right : W' ≤ U' j)) (hα j)
        rw [res_smul, ha.res, ← hr', ha.smul, ← ha.res, ← hα i, res_smul, smul_smul, smul_smul,
          ← _root_.add_smul] at h₁
        exact h₁
      have hαW := congrArg (σ.appLE W' W hW') hα'
      rw [map_mul, map_add, map_mul] at hαW
      have h₁ := hσD hW' r'
      have hui := hwu i hi
      have huj := hwu j hj
      simp only [c, map_add, map_mul, hD.res]
      rw [hσres (hU j) hj inf_le_right hW', hσres (hU i) hi inf_le_left hW']
      rw [hu] at huj
      rw [hu, hD.leibniz, hD.leibniz, h₁]
      set σj := σ.appLE W' W hW' (X.presheaf.map (homOfLE inf_le_right).op (α j))
      set σi := σ.appLE W' W hW' (X.presheaf.map (homOfLE inf_le_left).op (α i))
      set σr := σ.appLE W' W hW' r'
      set σd := σ.appLE W' W hW' (D W' r')
      set ui := X.presheaf.map (homOfLE hi).op (u i)
      set wi := X.presheaf.map (homOfLE hi).op (w i)
      set wj := X.presheaf.map (homOfLE hj).op (w j)
      set dui := D W ui
      linear_combination (dui * r * wi + D W r - σj * r + σi * r) * huj +
        (-dui * r * r * σr * wj) * hui + (r * r * wj * ui) * hαW
    obtain ⟨a', ha', he₁⟩ := exists_isDerivativeAlong hD U (fun x => ⟨x, hxU x⟩) e he c hc
    exact ⟨α, a', ha', fun x => (hα x).symm, he₁⟩
  obtain ⟨α, a₁, ha₁, hα, hae⟩ := value D a hD ha hσD
  obtain ⟨β, b₁, hb₁, hβ, hbe⟩ := value D' b hD' hb hσD'
  obtain ⟨C, hC⟩ := ha.exists_comm_eq hM hb hcomm
  obtain ⟨γ, hγ⟩ := ha.exists_sub_eq hM ha₁
  obtain ⟨δ, hδ⟩ := hb.exists_sub_eq hM hb₁
  -- the curvature on a generator
  have curv : ∀ (V : X.Opens) (g : Γ(M, V)), IsGenerator M g → ∀ (p q : Γ(X, V)),
      a V g = p • g → b V g = q • g →
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op C = D V q - D' V p := by
    intro V g hg p q hp hq
    refine (hg V le_rfl).1 ?_
    simp only [res_self]
    rw [← hC, hq, ha.smul, hp, hb.smul, hq, smul_smul, smul_smul, sub_smul, mul_comm p q]
    abel
  suffices h : C = 0 by
    have := hC W s
    rwa [h, map_zero, zero_smul, sub_eq_zero] at this
  refine h2.mul_right_eq_zero.1 ?_
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf U ⊤ (fun _ => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) _ _ fun x => ?_
  change X.presheaf.map (homOfLE le_top).op (2 * C) = X.presheaf.map (homOfLE le_top).op 0
  rw [map_zero]
  have h₁ := curv (U x) (e x) (he x)
    ((w x * D (U x) (θ (U x) (U' x) (hU x) (e x) (e' x)) + σ.appLE (U' x) (U x) (hU x) (α x)) +
      X.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op γ)
    ((w x * D' (U x) (θ (U x) (U' x) (hU x) (e x) (e' x)) + σ.appLE (U' x) (U x) (hU x) (β x)) +
      X.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op δ)
    (by rw [_root_.add_smul, ← hγ, ← hae]; abel) (by rw [_root_.add_smul, ← hδ, ← hbe]; abel)
  have h₂ := congrArg (σ.appLE (U' x) (U x) (hU x))
    (curv (U' x) (e' x) (he' x) (α x) (β x) (hα x) (hβ x))
  rw [← hσres (show (⊤ : X.Opens) ≤ σ ⁻¹ᵁ ⊤ from le_rfl) (le_top : U x ≤ ⊤) le_top (hU x),
    show σ.appLE ⊤ ⊤ le_rfl = σ.appTop from Scheme.Hom.appLE_eq_app _, hσ, map_sub] at h₂
  set u := θ (U x) (U' x) (hU x) (e x) (e' x)
  have hwu : u * w x = 1 := hw x
  have hone : D (U x) 1 = 0 ∧ D' (U x) 1 = 0 :=
    ⟨by simpa using hD.leibniz (U x) 1 1, by simpa using hD'.leibniz (U x) 1 1⟩
  have hw₁ : u * D (U x) (w x) + w x * D (U x) u = 0 := by
    rw [← hD.leibniz, hwu, hone.1]
  have hw₂ : u * D' (U x) (w x) + w x * D' (U x) u = 0 := by
    rw [← hD'.leibniz, hwu, hone.2]
  simp only [map_add, hD.leibniz, hD'.leibniz, hσD, hσD', ← hD.res, ← hD'.res, hD₀, hD'₀,
    map_zero, hcomm] at h₁
  rw [map_mul, map_ofNat]
  linear_combination h₁ + h₂ + (D' (U x) u * w x) * hw₁ - (D (U x) u * w x) * hw₂ -
    (D (U x) (w x) * D' (U x) u - D' (U x) (w x) * D (U x) u) * hwu

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

open AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GrpObj DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Let `N` be invertible on `A × T` with `N ⊗ (inv × 1)^* N` trivial, all global functions
coming from `T`, and two invertible. Derivatives of `N` along lifts of invariant vector fields
of the commutative group `A` commute. -/
theorem IsLiftedField.derivative_comm [IsCommMonObj A] (h2 : IsUnit (2 : k))
    (hfun : Function.Surjective (CartesianMonoidalCategory.snd A T).left.appTop)
    {v v' : TangentVector k A} {P P' : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (r : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ r = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v r)
    (hP' : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (r : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P'.1.1 ⟨U, le_top⟩ r = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v' r)
    {Q Q' : vectorFields (A ⊗ T) ⊤} (hQ : IsLiftedField P Q) (hQ' : IsLiftedField P' Q')
    {N : (A ⊗ T).left.Modules} (hN : N.IsInvertible)
    (hinv : Nonempty (Scheme.Modules.tensorObj N
      ((Scheme.Modules.pullback (ι[A] ▷ T).left).obj N) ≅
        SheafOfModules.unit (A ⊗ T).left.ringCatSheaf))
    {a b : ∀ W : (A ⊗ T).left.Opens, Γ(N, W) →+ Γ(N, W)}
    (ha : Scheme.Modules.IsDerivativeAlong (globalDerivation Q) N a)
    (hb : Scheme.Modules.IsDerivativeAlong (globalDerivation Q') N b)
    (W : (A ⊗ T).left.Opens) (s : Γ(N, W)) : a W (b W s) = b W (a W s) := by
  obtain ⟨φ⟩ := hinv
  have hfun : ∀ f : Γ((A ⊗ T).left, ⊤), ∃ g : Γ(T.left, ⊤),
      pullSection (CartesianMonoidalCategory.snd A T) le_top g = f := fun f => by
    obtain ⟨g, hg⟩ := hfun f
    exact ⟨g, by rw [← hg]; simp only [pullSection, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl⟩
  have rev : ∀ {v : TangentVector k A} {P : vectorFields A ⊤} {Q : vectorFields (A ⊗ T) ⊤}
      (_ : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (r : Γ(A.left, U)),
        haveI := isOpenImmersion_affineChart hU
        P.1.1 ⟨U, le_top⟩ r = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v r)
      (_ : IsLiftedField P Q) {U V : (A ⊗ T).left.Opens} (h : V ≤ (ι[A] ▷ T).left ⁻¹ᵁ U)
      (r : Γ((A ⊗ T).left, U)),
      globalDerivation Q V ((ι[A] ▷ T).left.appLE U V h r) =
        -(ι[A] ▷ T).left.appLE U V h (globalDerivation Q U r) := by
    intro v P Q hP hQ U V h r
    change globalDerivation Q V ((A ⊗ T).left.presheaf.map (homOfLE h).op _) =
      -(A ⊗ T).left.presheaf.map (homOfLE h).op _
    rw [← (isSheafDerivation_globalDerivation Q).res, ← map_neg]
    exact congrArg _ (hQ.app_inv hP U r)
  refine ha.comm_of_tensor_trivial (isSheafDerivation_globalDerivation Q)
    (isSheafDerivation_globalDerivation Q') (hQ.comm hQ' (lie_eq_zero_of_invariant v v' hP hP'))
    (rev hP hQ) (rev hP' hQ') (fun f => ?_) (fun f => ?_) (fun f => ?_) ?_ hN φ hb W s
  · obtain ⟨g, rfl⟩ := hfun f
    exact hQ.snd le_top g
  · obtain ⟨g, rfl⟩ := hfun f
    exact hQ'.snd le_top g
  · obtain ⟨g, rfl⟩ := hfun f
    simp only [pullSection, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
      ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, ← Over.comp_left,
      whiskerRight_snd]
    rfl
  · have h := h2.map (algebraMap k Γ((A ⊗ T).left, ⊤))
    rwa [map_ofNat] at h

end ClassicalLanglands

end
