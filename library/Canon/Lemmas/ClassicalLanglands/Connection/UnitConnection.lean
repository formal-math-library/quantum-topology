import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField
import Canon.Lemmas.ClassicalLanglands.Connection.TensorConnection

/-!
# The connection `d` on the functions on a product

A vector field on an open `U` of `A` has exactly one lift to the functions on the opens of `A × T`
over `U` that kills the functions of `T`. The lifts form a connection on the structure sheaf of
`A × T`, and every connection along `A` obeys the Leibniz rule for it on all functions.

## Main results

* `ClassicalLanglands.IsLiftedAlong.unique`, `ClassicalLanglands.exists_isLiftedAlong`: the lift.
* `ClassicalLanglands.IsLiftedAlong.act_smul`: the Leibniz rule of a connection on all functions.
* `ClassicalLanglands.exists_connectionAlong_unit`: the connection killing `1`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry TrivSqZeroExt Limits

open scoped DualNumber

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))}

/-- Connections with the same action are equal. -/
theorem ConnectionAlong.eq_of_act
    {X S Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules}
    {C C' : ConnectionAlong p q N} (h : @C.act = @C'.act) : C = C' := by
  cases C
  cases C'
  cases h
  rfl

/-- A family of derivations of the functions over `U` in `A × T` lifts a vector field on `U` if it
acts by it on the functions of `A` and kills those of `T`. -/
structure IsLiftedAlong {U : A.left.Opens} (P : vectorFields A U)
    (D : ∀ W : (A ⊗ T).left.Opens, W ≤ (fst A T).left ⁻¹ᵁ U →
      Γ((A ⊗ T).left, W) →+ Γ((A ⊗ T).left, W)) : Prop where
  /-- It commutes with restriction. -/
  res : ∀ {W W' : (A ⊗ T).left.Opens} (hW : W ≤ (fst A T).left ⁻¹ᵁ U) (i : W' ≤ W)
    (r : Γ((A ⊗ T).left, W)), (A ⊗ T).left.presheaf.map (homOfLE i).op (D W hW r) =
      D W' (i.trans hW) ((A ⊗ T).left.presheaf.map (homOfLE i).op r)
  /-- It obeys the Leibniz rule. -/
  leibniz : ∀ (W : (A ⊗ T).left.Opens) (hW : W ≤ (fst A T).left ⁻¹ᵁ U)
    (r r' : Γ((A ⊗ T).left, W)), D W hW (r * r') = r * D W hW r' + r' * D W hW r
  /-- It acts by the vector field on the functions of `A`. -/
  apply_fst : ∀ {U' : A.left.Opens} (hU : U' ≤ U) {W : (A ⊗ T).left.Opens}
    (h : W ≤ (fst A T).left ⁻¹ᵁ U') (a : Γ(A.left, U')),
    D W (h.trans ((fst A T).left.preimage_mono hU)) (pullSection (fst A T) h a) =
      pullSection (fst A T) h (P.1.1 ⟨U', hU⟩ a)
  /-- It kills the functions of `T`. -/
  apply_snd : ∀ {R : T.left.Opens} {W : (A ⊗ T).left.Opens} (hW : W ≤ (fst A T).left ⁻¹ᵁ U)
    (h : W ≤ (snd A T).left ⁻¹ᵁ R) (r : Γ(T.left, R)), D W hW (pullSection (snd A T) h r) = 0

namespace IsLiftedAlong

variable {U : A.left.Opens} {P : vectorFields A U}
  {D D' : ∀ W : (A ⊗ T).left.Opens, W ≤ (fst A T).left ⁻¹ᵁ U →
    Γ((A ⊗ T).left, W) →+ Γ((A ⊗ T).left, W)} (hD : IsLiftedAlong P D)

include hD in
/-- The lift on a function pulled back from any open of `A`. -/
theorem apply_pullSection {U' : A.left.Opens} {W : (A ⊗ T).left.Opens}
    (hW : W ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U)
    (h : W ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U') (a : Γ(A.left, U')) :
    D W hW (pullSection (CartesianMonoidalCategory.fst A T) h a) =
      pullSection (CartesianMonoidalCategory.fst A T) (U := U ⊓ U') (fun _ hz => ⟨hW hz, h hz⟩)
        (vectorFieldApply (restrictVectorField (inf_le_left : U ⊓ U' ≤ U) P)
          (restrictSections A (inf_le_right : U ⊓ U' ≤ U') a)) := by
  refine (congrArg (D W hW) ?_).trans (hD.apply_fst inf_le_left (fun _ hz => ⟨hW hz, h hz⟩) _)
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE _ _ (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op) a).symm

include hD in
/-- A lift kills `1`. -/
theorem map_one (W : (A ⊗ T).left.Opens)
    (hW : W ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U) : D W hW 1 = 0 := by
  simpa using hD.leibniz W hW 1 1

include hD in
/-- A vector field has only one lift. -/
theorem unique (hD' : IsLiftedAlong P D') : D = D' := by
  have h := isBalancedFamily_of_pullSection (M₁ := structureModule (A ⊗ T).left)
    (M₂ := structureModule (A ⊗ T).left) (N := structureModule (A ⊗ T).left)
    (F := fun W hW => AddMonoidHom.mul.comp (D W hW - D' W hW))
    (fun {W W'} hW i (f g : Γ((A ⊗ T).left, W)) => by
      change (A ⊗ T).left.presheaf.map (homOfLE i).op ((D W hW f - D' W hW f) * g) =
        (D W' _ _ - D' W' _ _) * _
      rw [map_mul, map_sub, hD.res, hD'.res]
      rfl)
    (fun {U' W} hW h a (f g : Γ((A ⊗ T).left, W)) => by
      change (D W hW (_ * f) - D' W hW (_ * f)) * g = (D W hW f - D' W hW f) * (_ * g)
      rw [hD.leibniz, hD'.leibniz, hD.apply_pullSection, hD'.apply_pullSection]
      ring)
    fun {U' W} hW h a (f g : Γ((A ⊗ T).left, W)) => by
      change (D W hW (_ * f) - D' W hW (_ * f)) * g = (D W hW f - D' W hW f) * (_ * g)
      rw [hD.leibniz, hD'.leibniz, hD.apply_snd, hD'.apply_snd]
      ring
  funext W hW
  refine AddMonoidHom.ext fun r => ?_
  have e := h.balanced hW r (1 : Γ((A ⊗ T).left, W)) (1 : Γ((A ⊗ T).left, W))
  change (D W hW (r * 1) - D' W hW (r * 1)) * 1 = (D W hW 1 - D' W hW 1) * (r * 1) at e
  rw [mul_one, mul_one, hD.map_one, hD'.map_one, sub_zero, zero_mul] at e
  exact sub_eq_zero.1 e

include hD in
/-- A lift restricts to a lift. -/
theorem restrict {U' : A.left.Opens} (hU : U' ≤ U) :
    IsLiftedAlong (restrictVectorField hU P)
      fun W hW => D W (hW.trans ((CartesianMonoidalCategory.fst A T).left.preimage_mono hU)) where
  res _ i r := hD.res _ i r
  leibniz W _ r r' := hD.leibniz W _ r r'
  apply_fst hU' _ h a := hD.apply_fst (hU'.trans hU) h a
  apply_snd _ h r := hD.apply_snd _ h r

include hD in
/-- Lifts add. -/
theorem add {Q : vectorFields A U} (hD' : IsLiftedAlong Q D') :
    IsLiftedAlong (P + Q) fun W hW => D W hW + D' W hW where
  res hW i r := by simp only [AddMonoidHom.add_apply, map_add, hD.res, hD'.res]
  leibniz W hW r r' := by
    simp only [AddMonoidHom.add_apply, hD.leibniz, hD'.leibniz]
    ring
  apply_fst hU _ h a := by
    simp only [AddMonoidHom.add_apply, hD.apply_fst hU h, hD'.apply_fst hU h]
    exact (_root_.map_add _ _ _).symm
  apply_snd hW h r := by simp only [AddMonoidHom.add_apply, hD.apply_snd, hD'.apply_snd, add_zero]

include hD in
/-- Lifts multiply by the functions of `A`. -/
theorem smul (b : Γ(A.left, U)) :
    IsLiftedAlong (b • P) fun W hW =>
      (AddMonoidHom.mulLeft (pullSection (CartesianMonoidalCategory.fst A T) hW b)).comp
        (D W hW) where
  res hW i r := by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, map_mul, hD.res]
    congr 1
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) b
  leibniz W hW r r' := by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, hD.leibniz]
    ring
  apply_fst {U'} hU W h a := by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, hD.apply_fst hU h]
    rw [← show pullSection (CartesianMonoidalCategory.fst A T) h (restrictSections A hU b) =
        pullSection (CartesianMonoidalCategory.fst A T)
          (h.trans ((CartesianMonoidalCategory.fst A T).left.preimage_mono hU)) b from
      ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ (homOfLE hU).op) b, ← map_mul]
    rfl
  apply_snd hW h r := by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, hD.apply_snd, mul_zero]

include hD in
/-- The bracket of two lifts lifts the bracket. -/
theorem bracket {Q : vectorFields A U} (hD' : IsLiftedAlong Q D') :
    IsLiftedAlong ⁅P, Q⁆
      fun W hW => (D W hW).comp (D' W hW) - (D' W hW).comp (D W hW) where
  res hW i r := by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, map_sub, hD.res, hD'.res]
  leibniz W hW r r' := by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hD.leibniz, hD'.leibniz, map_add]
    ring
  apply_fst hU _ h a := by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hD.apply_fst hU h,
      hD'.apply_fst hU h]
    exact (_root_.map_sub _ _ _).symm
  apply_snd hW h r := by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hD.apply_snd, hD'.apply_snd,
      map_zero, sub_zero]

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
include hD in
/-- A connection obeys the Leibniz rule of the lift on all functions. -/
theorem act_smul {M : (A ⊗ T).left.Modules}
    (C : ConnectionAlong (CartesianMonoidalCategory.fst A T) (CartesianMonoidalCategory.snd A T) M)
    {W : (A ⊗ T).left.Opens} (hW : W ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U)
    (r : Γ((A ⊗ T).left, W)) (s : Γ(M, W)) :
    C.act hW P (r • s) = D W hW r • s + r • C.act hW P s := by
  -- `f ⊗ t ↦ D f t + f ∇ t` is balanced
  let F : ∀ W : (A ⊗ T).left.Opens, W ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U →
      Γ(structureModule (A ⊗ T).left, W) →+ Γ(M, W) →+ Γ(M, W) := fun W hW =>
    (smulAddHom Γ((A ⊗ T).left, W) Γ(M, W)).comp (D W hW) +
      (AddMonoidHom.compHom' (C.act hW P)).comp (smulAddHom Γ((A ⊗ T).left, W) Γ(M, W))
  have hF : ∀ W hW (f : Γ((A ⊗ T).left, W)) t,
      F W hW f t = D W hW f • t + f • C.act hW P t := fun _ _ _ _ => rfl
  have h : IsBalancedFamily F := isBalancedFamily_of_pullSection
    (fun {W W'} hW i f t => by
      rw [hF W hW, hF W', res_add, res_smul, res_smul, hD.res]
      exact congrArg (fun x => _ + _ • x) (C.act_map hW i P t))
    (fun {U' W} hW h a (f : Γ((A ⊗ T).left, W)) t => by
      change F W hW (_ * f : Γ((A ⊗ T).left, W)) t = F W hW f _
      rw [hF, hF, connectionAlong_act_pullFst]
      simp only [hD.leibniz, hD.apply_pullSection hW h, add_smul, smul_add, smul_smul, mul_comm f,
        mul_comm (D W hW f)]
      abel)
    fun {U' W} hW h a (f : Γ((A ⊗ T).left, W)) t => by
      change F W hW (_ * f : Γ((A ⊗ T).left, W)) t = F W hW f _
      simp only [hF, C.act_const hW h, hD.leibniz, hD.apply_snd hW h, zero_mul,
        add_zero, smul_smul, mul_comm f, mul_comm (D W hW f)]
  have e := h.balanced hW r (1 : Γ((A ⊗ T).left, W)) s
  change F W hW (r * 1 : Γ((A ⊗ T).left, W)) s = F W hW (1 : Γ((A ⊗ T).left, W)) (r • s) at e
  rw [mul_one, hF, hF, hD.map_one, zero_smul, zero_add, one_smul] at e
  exact e.symm

end IsLiftedAlong

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A vector field on an affine open lifts. -/
theorem exists_isLiftedAlong_of_isAffineOpen {U : A.left.Opens} (hU : IsAffineOpen U)
    (P : vectorFields A U) :
    ∃ D : ∀ W : (A ⊗ T).left.Opens, W ≤ (fst A T).left ⁻¹ᵁ U →
      Γ((A ⊗ T).left, W) →+ Γ((A ⊗ T).left, W), IsLiftedAlong P D := by
  let X := A ⊗ T
  let pt : ∀ {Y : Over (Spec (CommRingCat.of k))} (V : Y.left.Opens) (_ : IsAffineOpen V),
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(Y.left, V))) ⟶ Y := fun _ hV =>
    affineChart hV
  have hpt : ∀ {Y : Over (Spec (CommRingCat.of k))} (V : Y.left.Opens) (hV : IsAffineOpen V),
      IsOpenImmersion (pt V hV).left := fun V hV => isOpenImmersion_affineChart hV
  have hinj : ∀ {Y : Over (Spec (CommRingCat.of k))} (V : Y.left.Opens) (hV : IsAffineOpen V)
      {S : Type u} [CommRing S] [Algebra k S] {a b : Γ(Y.left, V) →ₐ[k] S},
      specMap a ≫ pt V hV = specMap b ≫ pt V hV → a = b := fun V hV S _ _ a b h => by
    have := hpt V hV
    exact specMap_injective (Over.OverMorphism.ext
      ((cancel_mono (pt V hV).left).1 (congrArg CommaMorphism.left h)))
  have hres : ∀ {Y : Over (Spec (CommRingCat.of k))} {V V' : Y.left.Opens} (hV : IsAffineOpen V)
      (hV' : IsAffineOpen V') (h : V' ≤ V),
      specMap (restrictSections Y h) ≫ pt V hV = pt V' hV' := fun hV hV' h =>
    specMap_restrictSections_affineChart hV hV' h
  let δ : ∀ (U₁ : A.left.Opens), U₁ ≤ U → Derivation k Γ(A.left, U₁) Γ(A.left, U₁) := fun U₁ h₁ =>
    Derivation.mk' (P.1.1 ⟨U₁, h₁⟩) fun a b => vectorFields_leibniz P ⟨U₁, h₁⟩ a b
  -- `Φ`: a function `a` of `U₁` goes to `a + ε P a` on `V`
  let Φ : ∀ (U₁ : A.left.Opens) (_ : U₁ ≤ U) (V : X.left.Opens)
      (_ : V ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U₁),
      Γ(A.left, U₁) →ₐ[k] Γ(X.left, V)[ε] := fun U₁ h₁ V h =>
    (dualNumberMap (pullSectionAlgHom (CartesianMonoidalCategory.fst A T) h)).comp
      (derivationLift (A := Γ(A.left, U₁)) (δ U₁ h₁))
  have hΦ : ∀ U₁ h₁ V h a, Φ U₁ h₁ V h a = inl (pullSection _ h a) +
      inr (pullSection _ h (P.1.1 ⟨U₁, h₁⟩ a)) := fun U₁ h₁ V h a => by
    change inl (pullSection _ h (derivationLift (A := Γ(A.left, U₁)) (δ U₁ h₁) a).fst) +
      inr (pullSection _ h (derivationLift (A := Γ(A.left, U₁)) (δ U₁ h₁) a).snd) = _
    simp [derivationLift, δ]
  let f : ∀ (V : X.left.Opens) (_ : IsAffineOpen V)
      (_ : V ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U),
      sqZeroSpec k Γ(X.left, V) Γ(X.left, V) ⟶ X := fun V hV h =>
    CartesianMonoidalCategory.lift (specMap (Φ U le_rfl V h) ≫ pt U hU)
      (specMap (inlAlgHom k Γ(X.left, V) Γ(X.left, V)) ≫ pt V hV ≫
        CartesianMonoidalCategory.snd A T)
  have hf : ∀ V hV h, sqZeroIncl k Γ(X.left, V) Γ(X.left, V) ≫ f V hV h =
      chartPoint Γ(X.left, V) Γ(X.left, V) (pt V hV) := fun V hV h => by
    have e : chartPoint Γ(X.left, V) Γ(X.left, V) (pt V hV) = pt V hV :=
      (congrArg (· ≫ pt V hV) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)
    rw [e]
    simp only [f]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, ← specMap_comp,
        affineChart_comp_eq _ hU hV h]
      refine congrArg (fun g => specMap g ≫ pt U hU) (AlgHom.ext fun a => ?_)
      simp [hΦ, pullSectionAlgHom]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ← specMap_comp]
      exact (congrArg (fun g => g ≫ pt V hV ≫ CartesianMonoidalCategory.snd A T)
        ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)
  have hlift : ∀ V hV h, ∃ ψ : Γ(X.left, V) →ₐ[k] Γ(X.left, V)[ε],
      (∀ b, (ψ b).fst = b) ∧ specMap ψ ≫ pt V hV = f V hV h := fun V hV h => by
    have := hpt V hV
    exact exists_sqZeroLift_eq (pt V hV) (f V hV h) (hf V hV h)
  choose ψ hψ₀ hψ using hlift
  obtain ⟨Q, hQ⟩ := exists_vectorField_of_affine (X := X)
      ((CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U)
      (fun V hV h => derivationOfLift (A := Γ(X.left, V)) (ψ V hV h) (hψ₀ V hV h))
      fun V V' hV hV' h i r => by
    let ρ := restrictSections X i
    have e₁ : (dualNumberMap ρ).comp (ψ V hV h) = (ψ V' hV' (i.trans h)).comp ρ := by
      refine hinj V hV ?_
      rw [specMap_comp, specMap_comp, Category.assoc, Category.assoc, hψ, hres hV hV' i, hψ]
      simp only [f, comp_lift, ← Category.assoc, ← specMap_comp]
      congr 1
      · refine congrArg (fun g => specMap g ≫ pt U hU) (AlgHom.ext fun a => ?_)
        have e : ∀ x, restrictSections X i (pullSection (CartesianMonoidalCategory.fst A T) h x) =
            pullSection (CartesianMonoidalCategory.fst A T) (i.trans h) x := fun x =>
          ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) x
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hΦ, dualNumberMap, ρ] <;> exact e _
      · rw [← hres hV hV' i, ← Category.assoc, ← specMap_comp]
        congr 3
        exact AlgHom.ext fun a => TrivSqZeroExt.ext (by simp [dualNumberMap, ρ])
          (by simp [dualNumberMap])
    simpa [derivationOfLift, dualNumberMap, ρ] using
      congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e₁ r)
  have hQψ : ∀ V hV h r, Q.1.1 ⟨V, h⟩ r = (ψ V hV h r).snd := fun V hV h r => hQ V hV h r
  have hloc : ∀ {V : X.left.Opens} {r r' : Γ(X.left, V)},
      (∀ z ∈ V, ∃ (V₁ : X.left.Opens) (h₁ : V₁ ≤ V), IsAffineOpen V₁ ∧ z ∈ V₁ ∧
        restrictSections X h₁ r = restrictSections X h₁ r') → r = r' := fun {V r r'} h => by
    choose V₁ h₁ _ hz₁ he using h
    exact TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun z : V => V₁ z.1 z.2) V
      (fun z => homOfLE (h₁ z.1 z.2)) (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hz₁ z hz⟩) _ _
      fun z => he z.1 z.2
  refine ⟨fun W hW => (Q.1.1 ⟨W, hW⟩).toAddMonoidHom,
    ⟨fun {W W'} hW i r => Q.1.2.1 ⟨W, hW⟩ ⟨W', i.trans hW⟩ i r,
      fun W hW r r' => vectorFields_leibniz Q ⟨W, hW⟩ r r',
      fun {U'} hU' {W} h a => hloc fun z hz => ?_, fun {R W} hW h r => hloc fun z hz => ?_⟩⟩
  · obtain ⟨U₁, hU₁, hzU₁, hU₁U⟩ := exists_isAffineOpen_mem_and_subset (U := U')
      (x := (CartesianMonoidalCategory.fst A T).left z) (h hz)
    obtain ⟨V₁, hV₁, hzV₁, hV₁W⟩ := exists_isAffineOpen_mem_and_subset
      (U := W ⊓ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U₁) (x := z) ⟨hz, hzU₁⟩
    have h₁ : V₁ ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U₁ := hV₁W.trans inf_le_right
    have hV₁U : V₁ ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U :=
      h₁.trans ((CartesianMonoidalCategory.fst A T).left.preimage_mono (hU₁U.trans hU'))
    refine ⟨V₁, hV₁W.trans inf_le_left, hV₁, hzV₁, ?_⟩
    have hmap : ∀ a, restrictSections X (hV₁W.trans inf_le_left)
        (pullSection (CartesianMonoidalCategory.fst A T) h a) =
          pullSection (CartesianMonoidalCategory.fst A T) h₁ (restrictSections A hU₁U a) :=
      fun a => (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) a).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h₁ (homOfLE hU₁U).op) a).symm
    refine (Q.1.2.1 ⟨W, _⟩ ⟨V₁, hV₁U⟩ (hV₁W.trans inf_le_left) _).trans ?_
    rw [hmap, hmap, P.1.2.1 ⟨U', hU'⟩ ⟨U₁, hU₁U.trans hU'⟩ hU₁U a, hQψ V₁ hV₁]
    have key : (ψ V₁ hV₁ hV₁U).comp (pullSectionAlgHom (CartesianMonoidalCategory.fst A T) h₁) =
        Φ U₁ (hU₁U.trans hU') V₁ h₁ := by
      refine hinj U₁ hU₁ ?_
      rw [specMap_comp, Category.assoc,
        show specMap (pullSectionAlgHom (CartesianMonoidalCategory.fst A T) h₁) ≫ pt U₁ hU₁ =
          pt V₁ hV₁ ≫ CartesianMonoidalCategory.fst A T from
          (affineChart_comp_eq _ hU₁ hV₁ h₁).symm, ← Category.assoc, hψ]
      simp only [f, lift_fst]
      rw [← hres hU hU₁ (hU₁U.trans hU'), ← Category.assoc, ← specMap_comp]
      refine congrArg (fun g => specMap g ≫ pt U hU) (AlgHom.ext fun b => ?_)
      simp only [AlgHom.comp_apply, hΦ]
      rw [← P.1.2.1 ⟨U, le_rfl⟩ ⟨U₁, hU₁U.trans hU'⟩ (hU₁U.trans hU') b]
      exact congrArg₂ (fun x y => inl x + inr y)
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ _) b).symm
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ _) _).symm
    refine (congrArg TrivSqZeroExt.snd
      (DFunLike.congr_fun key (restrictSections A hU₁U a))).trans ?_
    simp [hΦ]
    rfl
  · obtain ⟨R₁, hR₁, hzR₁, hR₁R⟩ := exists_isAffineOpen_mem_and_subset (U := R)
      (x := (CartesianMonoidalCategory.snd A T).left z) (h hz)
    obtain ⟨V₁, hV₁, hzV₁, hV₁W⟩ := exists_isAffineOpen_mem_and_subset
      (U := W ⊓ (CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ R₁) (x := z) ⟨hz, hzR₁⟩
    have h₁ : V₁ ≤ (CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ R₁ := hV₁W.trans inf_le_right
    refine ⟨V₁, hV₁W.trans inf_le_left, hV₁, hzV₁, ?_⟩
    refine (Q.1.2.1 ⟨W, hW⟩ ⟨V₁, (hV₁W.trans inf_le_left).trans hW⟩ _ _).trans ?_
    rw [_root_.map_zero, show restrictSections X (hV₁W.trans inf_le_left)
        (pullSection (CartesianMonoidalCategory.snd A T) h r) =
      pullSection (CartesianMonoidalCategory.snd A T) h₁ (restrictSections T hR₁R r) from
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) r).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h₁ (homOfLE hR₁R).op) r).symm,
      hQψ V₁ hV₁]
    let π := pullSectionAlgHom (CartesianMonoidalCategory.snd A T) h₁
    have key : (ψ V₁ hV₁ ((hV₁W.trans inf_le_left).trans hW)).comp π =
        (inlAlgHom k Γ(X.left, V₁) Γ(X.left, V₁)).comp π := by
      refine hinj R₁ hR₁ ?_
      rw [specMap_comp, specMap_comp, Category.assoc, Category.assoc,
        show specMap π ≫ pt R₁ hR₁ = pt V₁ hV₁ ≫ CartesianMonoidalCategory.snd A T from
          (affineChart_comp_eq _ hR₁ hV₁ h₁).symm, ← Category.assoc, hψ]
      simp only [f, lift_snd]
    exact (congrArg TrivSqZeroExt.snd
      (DFunLike.congr_fun key (restrictSections T hR₁R r))).trans (snd_inl _ _)

/-- A vector field on any open lifts. -/
theorem exists_isLiftedAlong {U : A.left.Opens} (P : vectorFields A U) :
    ∃ D : ∀ W : (A ⊗ T).left.Opens, W ≤ (fst A T).left ⁻¹ᵁ U →
      Γ((A ⊗ T).left, W) →+ Γ((A ⊗ T).left, W), IsLiftedAlong P D := by
  let X := A ⊗ T
  let ι := {U₁ : A.left.Opens // IsAffineOpen U₁ ∧ U₁ ≤ U}
  choose d hd using fun i : ι =>
    exists_isLiftedAlong_of_isAffineOpen (T := T) i.2.1 (restrictVectorField i.2.2 P)
  let π := (CartesianMonoidalCategory.fst A T).left
  have hij : ∀ (i j : ι) (V : X.left.Opens) (hi : V ≤ π ⁻¹ᵁ i.1) (hj : V ≤ π ⁻¹ᵁ j.1)
      (r : Γ(X.left, V)), d i V hi r = d j V hj r := fun i j V hi hj r =>
    DFunLike.congr_fun (congrFun (congrFun
      (((hd i).restrict (inf_le_left : i.1 ⊓ j.1 ≤ i.1)).unique
        ((hd j).restrict (inf_le_right : i.1 ⊓ j.1 ≤ j.1))) V)
      fun z hz => ⟨hi hz, hj hz⟩) r
  have hcov : ∀ W : X.left.Opens, W ≤ π ⁻¹ᵁ U → W ≤ ⨆ i : ι, W ⊓ π ⁻¹ᵁ i.1 := fun W hW z hz => by
    obtain ⟨U₁, hU₁, hzU₁, hU₁U⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := π z) (hW hz)
    exact Opens.mem_iSup.2 ⟨⟨U₁, hU₁, hU₁U⟩, hz, hzU₁⟩
  have hsep : ∀ {W : X.left.Opens}, W ≤ π ⁻¹ᵁ U → ∀ {r r' : Γ(X.left, W)},
      (∀ i : ι, restrictSections X (inf_le_left : W ⊓ π ⁻¹ᵁ i.1 ≤ W) r =
        restrictSections X inf_le_left r') → r = r' := fun {W} hW {r r'} h =>
    TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun i : ι => W ⊓ π ⁻¹ᵁ i.1) W
      (fun _ => homOfLE inf_le_left) (hcov W hW) r r' h
  have hex : ∀ (W : X.left.Opens), W ≤ π ⁻¹ᵁ U → ∀ r : Γ(X.left, W), ∃ t : Γ(X.left, W),
      ∀ i : ι, restrictSections X (inf_le_left : W ⊓ π ⁻¹ᵁ i.1 ≤ W) t =
        d i _ inf_le_right (restrictSections X inf_le_left r) := fun W hW r => by
    refine (X.left.sheaf.existsUnique_gluing' (fun i : ι => W ⊓ π ⁻¹ᵁ i.1) W
      (fun _ => homOfLE inf_le_left) (hcov W hW) _ fun i j => ?_).exists
    change X.left.presheaf.map _ (d i _ _ _) = X.left.presheaf.map _ (d j _ _ _)
    refine ((hd i).res _ _ _).trans (Eq.trans ?_ ((hd j).res _ _ _).symm)
    refine (hij i j _ _ _ _).trans (congrArg (d j _ _) ?_)
    exact (restrictSections_restrictSections X _ _ r).trans
      (restrictSections_restrictSections X _ _ r).symm
  choose g hg using hex
  have hgi : ∀ {W : X.left.Opens} (hW : W ≤ π ⁻¹ᵁ U) (i : ι) (hi : W ≤ π ⁻¹ᵁ i.1)
      (r : Γ(X.left, W)), g W hW r = d i W hi r := fun {W} hW i hi r => hsep hW fun j => by
    refine (hg W hW r j).trans (Eq.trans ?_ ((hd i).res hi _ r).symm)
    exact (hij j i _ _ _ _)
  have hgres : ∀ {W W' : X.left.Opens} (hW : W ≤ π ⁻¹ᵁ U) (h : W' ≤ W) (r : Γ(X.left, W)),
      restrictSections X h (g W hW r) = g W' (h.trans hW) (restrictSections X h r) :=
    fun {W W'} hW h r => hsep (h.trans hW) fun i => by
      rw [hg W' _ _ i]
      simp only [restrictSections_restrictSections]
      rw [← restrictSections_restrictSections X (inf_le_left : W ⊓ π ⁻¹ᵁ i.1 ≤ W)
        (inf_le_inf_right _ h : W' ⊓ π ⁻¹ᵁ i.1 ≤ W ⊓ π ⁻¹ᵁ i.1), hg W hW r i]
      refine ((hd i).res _ _ _).trans (congrArg (d i _ _) ?_)
      exact restrictSections_restrictSections X _ _ r
  refine ⟨fun W hW => AddMonoidHom.mk' (g W hW) fun r r' => hsep hW fun i => ?_,
    ⟨fun hW h r => hgres hW h r, fun W hW r r' => hsep hW fun i => ?_,
      fun {U'} hU {W} h a => hsep (h.trans (π.preimage_mono hU)) fun i => ?_,
      fun {R W} hW h r => hsep hW fun i => ?_⟩⟩
  · simp only [hg W hW, map_add]
  · change restrictSections X _ (g W hW (r * r')) =
      restrictSections X _ (r * g W hW r' + r' * g W hW r)
    simp only [hg W hW, map_mul, map_add]
    exact (hd i).leibniz _ _ _ _
  · change restrictSections X _ (g W _ (pullSection _ h a)) = _
    have h' : W ⊓ π ⁻¹ᵁ i.1 ≤ π ⁻¹ᵁ (i.1 ⊓ U') := fun z hz => ⟨hz.2, h hz.1⟩
    have e : ∀ a, restrictSections X (inf_le_left : W ⊓ π ⁻¹ᵁ i.1 ≤ W)
        (pullSection (CartesianMonoidalCategory.fst A T) h a) =
        pullSection (CartesianMonoidalCategory.fst A T) h'
          (restrictSections A (inf_le_right : i.1 ⊓ U' ≤ U') a) :=
      fun a => (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) a).trans
        (ConcreteCategory.congr_hom
          (Scheme.Hom.map_appLE _ h' (homOfLE (inf_le_right : i.1 ⊓ U' ≤ U')).op) a).symm
    rw [hgres, e, e, P.1.2.1 ⟨U', hU⟩ ⟨i.1 ⊓ U', inf_le_right.trans hU⟩ inf_le_right a,
      hgi _ i inf_le_right]
    exact (hd i).apply_fst inf_le_left h' _
  · change restrictSections X _ (g W hW (pullSection _ h r)) = restrictSections X _ 0
    rw [_root_.map_zero, hgres, hgi _ i inf_le_right]
    exact (congrArg (d i _ _) (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) r)).trans
      ((hd i).apply_snd _ (inf_le_left.trans h) r)

variable (A T) in
/-- The structure sheaf has the connection `d`, killing `1`, with the Leibniz rule on all
functions for every connection along `A`. -/
theorem exists_connectionAlong_unit :
    ∃ C : ConnectionAlong (fst A T) (snd A T) (structureModule (A ⊗ T).left),
      (∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
        (P : vectorFields A U), C.act h P (1 : Γ((A ⊗ T).left, V)) = 0) ∧
      ∀ {M : (A ⊗ T).left.Modules} (C' : ConnectionAlong (fst A T) (snd A T) M) (U : A.left.Opens)
        (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U) (P : vectorFields A U)
        (r : Γ((A ⊗ T).left, V)) (s : Γ(M, V)),
        C'.act h P (r • s) = (show Γ((A ⊗ T).left, V) from C.act h P r) • s + r • C'.act h P s := by
  choose D hD using fun (U : A.left.Opens) (P : vectorFields A U) =>
    exists_isLiftedAlong (T := T) P
  have huniq : ∀ {U : A.left.Opens} {P : vectorFields A U} {D'}, IsLiftedAlong P D' →
      ∀ W hW r, D U P W hW r = D' W hW r := fun {U P D'} h W hW r =>
    DFunLike.congr_fun (congrFun (congrFun ((hD U P).unique h) W) hW) r
  refine ⟨{
    isPullback := IsPullback.of_hasPullback _ _
    act := fun {U V} h => AddMonoidHom.mk'
      (fun P => (D U P V h : Γ(structureModule (A ⊗ T).left, V) →+ _))
      fun P Q => AddMonoidHom.ext fun r => huniq ((hD U P).add (hD U Q)) V h r
    act_map := fun {U V V'} h i P s => (hD U P).res h i s
    act_restrict := fun {U U' V} hU h P s => huniq ((hD U P).restrict hU) V h s
    act_smul := fun {U V} h a P s => huniq ((hD U P).smul a) V h s
    act_leibniz := fun {U V} h a P (s : Γ((A ⊗ T).left, V)) => by
      change D U P V h (_ * s) = _ * s + _ * D U P V h s
      rw [(hD U P).leibniz, show D U P V h (pullSection _ h a) = pullSection _ h _ from
        (hD U P).apply_fst le_rfl h a, add_comm, mul_comm s]
      rfl
    act_const := fun {U V R} h hR r P (s : Γ((A ⊗ T).left, V)) => by
      change D U P V h (_ * s) = _ * D U P V h s
      rw [(hD U P).leibniz, (hD U P).apply_snd h hR, mul_zero, add_zero]
    act_lie := fun {U V} h P Q s => huniq ((hD U P).bracket (hD U Q)) V h s },
    fun U V h P => (hD U P).map_one V h, fun C' U V h P r s => (hD U P).act_smul C' h r s⟩

end ClassicalLanglands

end
