import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferComposition
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced

/-!
# Composition of transfer bimodules on stalks

For maps `f : X ⟶ Y` and `g : Y ⟶ Z` of smooth varieties the composition map
`D_{X→Y} ⊗_{f⁻¹D_Y} f⁻¹D_{Y→Z} ⟶ D_{X→Z}` is bijective on stalks: with coordinates near `g (f x)`
both sides are spanned over `O_{X,x}` by the monomials in the coordinate derivations, freely so on
the right.

## Main results

* `ClassicalLanglands.bijective_rightStalkMap_transferComposition`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry MvPolynomial

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Pullback

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition map on stalks, seen on the balanced tensor product of the stalks. -/
def transferCompositionStalk (x : X.left) :
    (transferBimodule f).StalkTensorObj x
      (DerivedTensor.stalkObj (transferBimodule g).carrier (f.left x)) →+
      TransferStalk (f ≫ g) x :=
  (RelativeBimodule.rightStalkMap (T := (transferBimodule f).comp (transferBimodule g))
      (T' := transferBimoduleComp f g) (transferComposition f g) x).comp
    ((transferBimodule f).stalkTensorEquiv x (transferBimodule g).carrier).symm.toAddMonoidHom

theorem transferCompositionStalk_tmul {x : X.left} {U : X.left.Opens} (hx : x ∈ U)
    {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (φ : (functionSetting f).operators U)
    (ψ : (functionSetting g).operators V) :
    transferCompositionStalk f g x ((transferBimodule f).stalkTmul
        ((transferBimodule f).rightGerm U x hx φ)
        (DerivedTensor.moduleGerm (transferBimodule g).carrier V (f.left x) (h hx) ψ)) =
      transferGerm (f ≫ g) hx (composeOperators (f := f) (g := g) h φ ψ) := by
  refine (congrArg (RelativeBimodule.rightStalkMap
    (T := (transferBimodule f).comp (transferBimodule g)) (T' := transferBimoduleComp f g)
      (transferComposition f g) x)
    (((transferBimodule f).stalkTensorEquiv x (transferBimodule g).carrier).symm_apply_eq.2
      ((transferBimodule f).stalkTensorEquiv_germ (transferBimodule g).carrier U hx ⟨V, h⟩ φ
        ψ).symm)).trans ?_
  refine (RelativeBimodule.rightStalkMap_germ
    (T := (transferBimodule f).comp (transferBimodule g)) (T' := transferBimoduleComp f g)
    (transferComposition f g) hx _).trans ?_
  exact congrArg (transferGerm (f ≫ g) hx) (transferCompositionApp_tmul f g ⟨V, h⟩ φ ψ)

end Pullback

section Stalk

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  (f : X ⟶ Y) (g : Y ⟶ Z) {x : X.left} {W : Z.left.Opens} (hW : IsAffineOpen W) {n : ℕ}
  (c : CoordinateSystem k Γ(Z.left, W) (Fin n)) (hx : g.left (f.left x) ∈ W)

/-- Composites of the monomials are the monomials. -/
theorem composeOperators_transferMonomial {U : X.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ (g.left ⁻¹ᵁ W)) (m : Fin n →₀ ℕ) :
    composeOperators (f := f) (g := g) h (pullbackOperator f U)
        (transferMonomial g hW c _ le_rfl m) =
      transferMonomial (f ≫ g) hW c U h m := by
  refine (transferPrecompose_composeOperators (f := f) (g := g) h le_rfl h _ _ _).symm.trans ?_
  exact congrArg (transferPrecompose (f ≫ g) h _) (composeOperators_pullbackOperator h)

/-- The monomials with coefficients, in the tensor product of the stalks. -/
def compositionSpan (x : X.left) (hx : g.left (f.left x) ∈ W) :
    MvPolynomial (Fin n) (X.left.presheaf.stalk x) →+
      (transferBimodule f).StalkTensorObj x
        (DerivedTensor.stalkObj (transferBimodule g).carrier (f.left x)) :=
  (Finsupp.liftAddHom fun m => AddMonoidHom.mk'
    (fun b => (transferBimodule f).stalkTmul
      (N := DerivedTensor.stalkObj (transferBimodule g).carrier (f.left x))
      (transferStalkGenerator f x b) (transferGerm g (x := f.left x) (W := g.left ⁻¹ᵁ W) hx
        (transferMonomial g hW c _ le_rfl m)))
    fun b b' => by rw [map_add, map_add]; rfl).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem compositionSpan_monomial (m : Fin n →₀ ℕ) (b : X.left.presheaf.stalk x) :
    compositionSpan f g hW c x hx (monomial m b) = (transferBimodule f).stalkTmul
      (N := DerivedTensor.stalkObj (transferBimodule g).carrier (f.left x))
      (transferStalkGenerator f x b) (transferGerm g (x := f.left x) (W := g.left ⁻¹ᵁ W) hx
        (transferMonomial g hW c _ le_rfl m)) :=
  Finsupp.liftAddHom_apply_single _ m b

omit [CharZero k] in
/-- A generator of the stalk as a germ. -/
theorem transferStalkGenerator_germ {U : X.left.Opens} (hxU : x ∈ U) (s : Γ(X.left, U)) :
    transferStalkGenerator f x (X.left.presheaf.germ U x hxU s) =
      transferGerm f hxU (transferLeftAction f U (mulOn X U s) (pullbackOperator f U)) := by
  refine Eq.trans ?_ (transferGerm_smul f hxU _ _).symm
  show stalkCoeff X x _ • transferStalkAct f x 1 = _
  rw [stalkCoeff_germ, ← map_one (operatorGerm Y (f.left x) (Opens.mem_top (f.left x))),
    transferStalkAct_germ]
  refine congrArg (_ • ·) ?_
  refine (congrArg (transferGerm f (W := f.left ⁻¹ᵁ ⊤) _)
    (transferPrecompose_one f (le_refl (f.left ⁻¹ᵁ ⊤)) (pullbackOperator f _))).trans ?_
  exact (transferGerm_restrict f (fun _ _ => trivial : U ≤ f.left ⁻¹ᵁ ⊤) hxU _).symm

/-- The composite of a spanning element is the section in coordinates. -/
theorem transferCompositionStalk_compositionSpan
    (q : MvPolynomial (Fin n) (X.left.presheaf.stalk x)) :
    transferCompositionStalk f g x (compositionSpan f g hW c x hx q) =
      transferStalkSection (f ≫ g) hW c hx q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    obtain ⟨U₁, hx₁, s₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
    let U : X.left.Opens := U₁ ⊓ f.left ⁻¹ᵁ (g.left ⁻¹ᵁ W)
    let s := restrictSections X (inf_le_left : U ≤ U₁) s₁
    have hxU : x ∈ U := ⟨hx₁, hx⟩
    have hU : U ≤ f.left ⁻¹ᵁ (g.left ⁻¹ᵁ W) := inf_le_right
    rw [show X.left.presheaf.germ U₁ x hx₁ s₁ = X.left.presheaf.germ U x hxU s from
      (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_left) x hxU s₁).symm,
      compositionSpan_monomial, transferStalkGenerator_germ f hxU s]
    refine (transferCompositionStalk_tmul f g hxU hU _ _).trans ?_
    rw [show composeOperators (f := f) (g := g) hU
        (transferLeftAction f U (mulOn X U s) (pullbackOperator f U))
        (transferMonomial g hW c _ le_rfl m) =
      transferSection (f ≫ g) hW c U hU (monomial m s) from
      (transferPostcompose_composeOperators hU _ _ _).symm.trans
        ((congrArg (transferLeftAction (f ≫ g) U (mulOn X U s))
          (composeOperators_transferMonomial f g hW c hU m)).trans
            (transferSection_monomial (f ≫ g) hW c hU m s).symm)]
    exact (germ_transferSection (f ≫ g) hW c hU hxU (monomial m s)).trans
      (congrArg (transferStalkSection (f ≫ g) hW c hx) (map_monomial _ m s))
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

include hW c hx in
/-- The monomials span the tensor product of the stalks. -/
theorem compositionSpan_surjective {V : Y.left.Opens} (hV : IsAffineOpen V) {p : ℕ}
    (c' : CoordinateSystem k Γ(Y.left, V) (Fin p)) (hy : f.left x ∈ V) :
    Function.Surjective (compositionSpan f g hW c x hx) := by
  let := stalkPullbackModule f x
  have hT := isInducedRight_transferStalk f hV c' hy
  let R := (compositionSpan f g hW c x hx).range
  let N := DerivedTensor.stalkObj (transferBimodule g).carrier (f.left x)
  have hgen : ∀ (b : X.left.presheaf.stalk x) (q : MvPolynomial (Fin n) _),
      (transferBimodule f).stalkTmul (N := N) (transferStalkGenerator f x b)
        (transferStalkSection g hW c hx q) ∈ R := fun b q => by
    induction q using MvPolynomial.induction_on' with
    | monomial m a =>
      refine ⟨monomial m (a • b), (compositionSpan_monomial f g hW c hx m _).trans ?_⟩
      rw [transferStalkSection_monomial, hT.map_smul]
      exact (transferBimodule f).stalkTmul_smul _ _ _
    | add q q' h h' =>
      rw [map_add]
      refine (map_add ((transferBimodule f).stalkTmul (N := N) (transferStalkGenerator f x b))
        (transferStalkSection g hW c hx q : N) (transferStalkSection g hW c hx q' : N)).symm ▸ ?_
      exact add_mem h h'
  have key : ∀ (s : N) (t : (transferBimodule f).RightStalk x),
      t ∈ AddSubgroup.comap (((transferBimodule f).stalkTmul (x := x) (N := N)).flip s) R :=
    fun s t => by
      induction t using hT.induction_on with
      | zero => exact zero_mem _
      | add t t' ht ht' => exact add_mem ht ht'
      | mono b α =>
        let P := (stalkFrame Y hV c' hy).opMonomial α
        obtain ⟨q, hq⟩ := (transferStalkSection_bijective g hW c hx).2 (P • s)
        show (transferBimodule f).stalkTmul (N := N)
          (MulOpposite.op P • transferStalkGenerator f x b) s ∈ R
        rw [RelativeBimodule.stalkTmul_smul]
        exact (congrArg ((transferBimodule f).stalkTmul (N := N) (transferStalkGenerator f x b))
          hq) ▸ hgen b q
  intro z
  refine (QuotientAddGroup.eq_zero_iff z).1 (DFunLike.congr_fun
    ((transferBimodule f).stalkTensor_ext (φ := QuotientAddGroup.mk' R) (ψ := 0) fun t s => ?_) z)
  exact (QuotientAddGroup.eq_zero_iff _).2 (key s t)

variable [Smooth Y.hom] [Smooth Z.hom]

/-- **Composition of transfer bimodules is bijective on stalks.** -/
theorem bijective_rightStalkMap_transferComposition (x : X.left) :
    Function.Bijective (RelativeBimodule.rightStalkMap
      (T := (transferBimodule f).comp (transferBimodule g)) (T' := transferBimoduleComp f g)
        (transferComposition f g) x) := by
  obtain ⟨W, hx, hW, n, ⟨c⟩⟩ :=
    exists_isAffineOpen_coordinateSystem (X := Z) (g.left (f.left x))
  obtain ⟨V, hy, hV, p, ⟨c'⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  let E := ((transferBimodule f).stalkTensorEquiv x (transferBimodule g).carrier).symm
  have hb : Function.Bijective (transferCompositionStalk f g x) := by
    have hc := transferStalkSection_bijective (f ≫ g) hW c hx
    have e := funext (transferCompositionStalk_compositionSpan f g hW c hx)
    rw [← e] at hc
    have hs := compositionSpan_surjective f g hW c hx hV c' hy
    refine ⟨fun a b hab => ?_, fun t => ?_⟩
    · obtain ⟨p, rfl⟩ := hs a
      obtain ⟨q, rfl⟩ := hs b
      rw [hc.1 hab]
    · obtain ⟨q, hq⟩ := hc.2 t
      exact ⟨_, hq⟩
  exact (Function.Bijective.of_comp_iff _ E.bijective).1 hb

end Stalk

end ClassicalLanglands
