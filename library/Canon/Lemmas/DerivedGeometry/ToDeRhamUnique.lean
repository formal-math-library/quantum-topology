import Canon.Lemmas.DerivedGeometry.DeRhamLine.ReductionClass
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteClasses

/-!
# The map from a prestack to its de Rham prestack is unique

Two natural maps `A → (π₀ A)_red` induce the same maps on `π₀`: at `K[X]` over a field `K` they
differ by an automorphism that commutes with all endomorphisms, which is the identity, and a
reduced algebra is separated by its maps to such algebras.  So the images of a point of a prestack
under two natural maps to the de Rham prestack are joined by an edge over the identity.

## Main results

* `DerivedGeometry.animatedAlgebras.reductionClass_unique`
* `DerivedGeometry.Prestack.IsToDeRham.exists_edge`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  Polynomial

noncomputable section

namespace DerivedGeometry

/-- A surjective endomorphism of `K[X]` that commutes with all endomorphisms is the identity. -/
theorem algHom_eq_id_of_forall_comm {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    (σ : K[X] →ₐ[k] K[X]) (hσ : Function.Surjective σ)
    (h : ∀ u : K[X] →ₐ[k] K[X], σ.comp u = u.comp σ) : σ = AlgHom.id k K[X] := by
  have hC : ∀ c : K, σ (C c) = C ((σ X).eval c) := fun c => by
    have := DFunLike.congr_fun (h ((aeval (C c) : K[X] →ₐ[K] K[X]).restrictScalars k)) (X : K[X])
    change σ (aeval (C c) X) = aeval (C c) (σ X) at this
    rwa [aeval_X, C_eq_algebraMap, aeval_algebraMap_apply, ← C_eq_algebraMap,
      coe_aeval_eq_eval] at this
  let τ : K →+* K := (evalRingHom 0).comp ((σ : K[X] →+* K[X]).comp C)
  have hτ : ∀ c, τ c = (σ X).eval c := fun c => by simp [τ, hC]
  have hσ' : ∀ p : K[X], σ p = (p.map τ).comp (σ X) := fun p => by
    have hc : C.comp τ = (σ : K[X] →+* K[X]).comp C := RingHom.ext fun c => by simp [hτ, hC]
    rw [comp, eval₂_map, hc]
    conv_lhs => rw [← eval₂_C_X (p := p)]
    exact hom_eval₂ p C (σ : K[X] →+* K[X]) X
  have hX : σ X = X := by
    obtain ⟨p, hp⟩ := hσ X
    have hd := congrArg natDegree ((hσ' p).symm.trans hp)
    rw [natDegree_comp, natDegree_X] at hd
    have h₁ := eq_X_add_C_of_natDegree_le_one (Nat.eq_one_of_mul_eq_one_left hd).le
    have e₀ : (σ X).eval 0 = 0 := by rw [← hτ, map_zero]
    have e₁ : (σ X).eval 1 = 1 := by rw [← hτ, map_one]
    rw [h₁] at e₀ e₁
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, mul_one] at e₀ e₁
    rw [h₁, e₀]
    rw [e₀, add_zero] at e₁
    rw [e₁, C_1, one_mul, C_0, add_zero]
  have hid : τ = RingHom.id K := RingHom.ext fun c => by rw [hτ, hX, eval_X]; rfl
  exact AlgHom.ext fun p => by rw [hσ' p, hid, map_id, hX, comp_X]; rfl

/-- A reduced algebra is separated by its maps to polynomials over fields. -/
theorem eq_of_forall_algHom_polynomial {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
    [IsReduced S] {x y : S}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (j : S →ₐ[k] K[X]), j x = j y) : x = y := by
  refine sub_eq_zero.1 (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 fun J _ => ?_))
  let K := FractionRing (S ⧸ J)
  have hj := h K ((((Algebra.ofId K K[X]).restrictScalars k).comp
    (IsScalarTower.toAlgHom k (S ⧸ J) K)).comp (Ideal.Quotient.mkₐ k J))
  exact Ideal.Quotient.eq.1 (IsFractionRing.injective (S ⧸ J) K (C_injective hj))

/-- A quotient by the nilradical is reduced. -/
theorem isReduced_of_ker_eq_nilradical {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) (h : RingHom.ker f = nilradical R) : IsReduced S :=
  have : IsReduced (R ⧸ RingHom.ker f) := by
    rw [h]
    exact (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  isReduced_of_injective _ (RingHom.quotientKerEquivOfSurjective hf).symm.injective

/-- Maps with the same square onto an isomorphism agree after the map that gives the square. -/
theorem comp_eq_of_square_isIso {C : Type*} [Category* C] {P S P' S' R : C} {q q' : P ⟶ S} (hq : Epi q)
    {p : P ⟶ P'} {r : P' ⟶ S'} (hr : IsIso r) {Q : S ⟶ S'} {j : S ⟶ R} (i : P' ≅ R)
    (h : p ≫ i.hom = q ≫ j) (h₁ : p ≫ r = q ≫ Q) (h₂ : p ≫ r = q' ≫ Q) : q ≫ j = q' ≫ j := by
  have hQ : Q = j ≫ i.inv ≫ r := by
    rw [← cancel_epi q, ← h₁, ← reassoc_of% h, i.hom_inv_id_assoc]
  rw [h₁, hQ] at h₂
  simpa only [← Category.assoc, cancel_mono] using h₂

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

variable {θ θ' : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}

/-- `π₀` of the discrete algebra of polynomials over a field is reduced. -/
theorem isReduced_piZero_polynomial (K : Type u) [Field K] [Algebra k K] :
    IsReduced (nerveEquiv ((piZero k).app _ (discreteVertex (CommAlgCat.of k K[X]))) :
      CommAlgCat.{u} k) :=
  isReduced_of_injective (discreteRingIso (CommAlgCat.of k K[X])).hom.hom
    (ConcreteCategory.bijective_of_isIso (discreteRingIso (CommAlgCat.of k K[X])).hom).1

/-- At the polynomials over a field two natural maps to the reduced components agree. -/
theorem reductionClass_eq_polynomial (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') (K : Type u) [Field K] [Algebra k K] :
    reductionClass hθ (discreteVertex (CommAlgCat.of k K[X])) =
      reductionClass hθ' (discreteVertex (CommAlgCat.of k K[X])) := by
  let b := discreteVertex (CommAlgCat.of k K[X])
  let P : CommAlgCat.{u} k := nerveEquiv ((piZero k).app _ b)
  let i : P ≅ CommAlgCat.of k K[X] := discreteRingIso _
  have := isReduced_piZero_polynomial (k := k) K
  have := isIso_reductionClass hθ b
  have := isIso_reductionClass hθ' b
  let σ := reductionClass hθ b ≫ inv (reductionClass hθ' b)
  have hσ : i.inv ≫ σ ≫ i.hom = 𝟙 _ := by
    refine CommAlgCat.hom_ext (algHom_eq_id_of_forall_comm (i.inv ≫ σ ≫ i.hom).hom
      (ConcreteCategory.bijective_of_isIso (i.inv ≫ σ ≫ i.hom)).2 fun v => ?_)
    let f : Edge b b := discreteEdge (CommAlgCat.ofHom v)
    let p : P ⟶ P := nerve.homEquiv (f.map (piZero k))
    have hp : p ≫ i.hom = i.hom ≫ CommAlgCat.ofHom v := edgeMap_discreteEdge (CommAlgCat.ofHom v)
    have hpσ : p ≫ σ = σ ≫ p := by
      rw [← cancel_mono (reductionClass hθ' b)]
      simp only [σ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [reductionClass_naturality hθ' f, IsIso.inv_hom_id_assoc]
      exact reductionClass_naturality hθ f
    have hv : i.inv ≫ p = CommAlgCat.ofHom v ≫ i.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have key : CommAlgCat.ofHom v ≫ i.inv ≫ σ ≫ i.hom =
        (i.inv ≫ σ ≫ i.hom) ≫ CommAlgCat.ofHom v := by
      rw [← reassoc_of% hv, reassoc_of% hpσ, hp]
      simp only [Category.assoc]
    exact congrArg CommAlgCat.Hom.hom key
  have hσ' : σ = 𝟙 _ := by
    rw [Iso.inv_comp_eq, Category.comp_id] at hσ
    exact (cancel_mono i.hom).1 (hσ.trans (Category.id_comp _).symm)
  exact (IsIso.comp_inv_eq _).1 hσ' |>.trans (Category.id_comp _)

/-- An edge to a discrete algebra realises each map out of `π₀`. -/
theorem exists_iso_forall_exists_edge (R : CommAlgCat.{u} k) :
    ∃ i : (nerveEquiv ((piZero k).app _ (discreteVertex R)) : CommAlgCat.{u} k) ≅ R,
      ∀ (A : (animatedAlgebras k) _⦋0⦌) (φ : nerveEquiv ((piZero k).app _ A) ⟶ R),
        ∃ e : Edge A (discreteVertex R), nerve.homEquiv (e.map (piZero k)) ≫ i.hom = φ :=
  ⟨discreteRingIso R, fun A φ => exists_edge_discreteVertex A φ⟩

/-- Two natural maps to the reduced components agree after a map to polynomials over a field. -/
theorem reductionClass_comp_eq (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') (A : (animatedAlgebras k) _⦋0⦌) {K : Type u} [Field K]
    [Algebra k K] (hq : Epi (reductionClass hθ A))
    (j : (nerveEquiv ((piZero k).app _ ((reducedPoints k).app _ A)) : CommAlgCat.{u} k) ⟶
      CommAlgCat.of k K[X]) :
    reductionClass hθ A ≫ j = reductionClass hθ' A ≫ j := by
  obtain ⟨i, hi⟩ := exists_iso_forall_exists_edge (CommAlgCat.of k K[X])
  obtain ⟨e, he⟩ := hi A (reductionClass hθ A ≫ j)
  have := isReduced_piZero_polynomial (k := k) K
  have hr := isIso_reductionClass hθ (discreteVertex (CommAlgCat.of k K[X]))
  have h₁ := reductionClass_naturality hθ e
  have h₂ := reductionClass_naturality hθ' e
  rw [← reductionClass_eq_polynomial hθ hθ' K] at h₂
  exact comp_eq_of_square_isIso hq hr i he h₁ h₂

/-- **Two natural maps to the reduced components agree on `π₀`.** -/
theorem reductionClass_unique (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') (A : (animatedAlgebras k) _⦋0⦌) :
    reductionClass hθ A = reductionClass hθ' A := by
  obtain ⟨hs, hk⟩ := surjective_and_ker_eq_nilradical_homEquiv
    (e := (MapEdge.component θ hθ.1 hθ.2.1 A).map (piZero k)) (hθ.2.2 A)
  have := isReduced_of_ker_eq_nilradical hs hk
  have hq : Epi (nerve.homEquiv ((MapEdge.component θ hθ.1 hθ.2.1 A).map (piZero k))) :=
    ConcreteCategory.epi_of_surjective _ hs
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => eq_of_forall_algHom_polynomial (k := k)
    fun K _ _ j => ?_)
  exact congr(($(reductionClass_comp_eq hθ hθ' A hq (CommAlgCat.ofHom j))).hom a)

/-- Edges to a discrete algebra with the same map on `π₀` are homotopic. -/
theorem nonempty_compStruct_of_piZero_eq {A B : (animatedAlgebras k) _⦋0⦌} {R : CommAlgCat.{u} k}
    (hB : B = discreteVertex R) {e e' : Edge A B}
    (h : nerve.homEquiv (e.map (piZero k)) = nerve.homEquiv (e'.map (piZero k))) :
    Nonempty (Edge.CompStruct e (Edge.id B) e') := by
  subst hB
  have := animatedAlgebras.quasicategory k
  refine (TwoCells.nonempty_compStruct_iff e (Edge.id _) e').2 ?_
  refine (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans ?_
  exact (Category.comp_id _).trans (edgeClass_eq_of_edgeMap_piZero_eq e e' h)

end animatedAlgebras

/-- **Two natural maps to the de Rham prestack agree on points**, up to an edge over the
identity. -/
theorem Prestack.IsToDeRham.exists_edge {Y : Prestack k} {η η' : Y ⟶ deRham Y}
    (hη : IsToDeRham η) (hη' : IsToDeRham η') (x : Y.points _⦋0⦌) :
    ∃ e : Edge ((Hom.points η).app _ x) ((Hom.points η').app _ x),
      (deRham Y).proj.app _ e.edge = (animatedAlgebras k).σ 0 (Y.proj.app _ x) := by
  obtain ⟨θ, hθ, H, hH, h₀, h₁⟩ := hη
  obtain ⟨θ', hθ', H', hH', h₀', h₁'⟩ := hη'
  have hc : ∀ {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
      {H : Y.points ⊗ Δ[1] ⟶ Y.points}, H ≫ Y.proj = Y.proj ▷ Δ[1] ≫ θ →
      Y.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
        SSet.yonedaEquiv (lift (SSet.const (Y.proj.app _ x)) (𝟙 Δ[1]) ≫ θ) := fun {θ H} hH => by
    refine (InfinityCat.component_comp H Y.proj x).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [hH, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  let A := Y.proj.app _ x
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct (MapEdge.component θ hθ.1 hθ.2.1 A) (Edge.id _)
      (MapEdge.component θ' hθ'.1 hθ'.2.1 A)) :=
    animatedAlgebras.nonempty_compStruct_of_piZero_eq
      (R := nerveEquiv ((animatedAlgebras.reducedPiZero k).app _ A))
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (nerveEquiv.symm_apply_apply _).symm)
      (animatedAlgebras.reductionClass_unique hθ hθ' A)
  let f := MapEdge.component H h₀ h₁ x
  let g := MapEdge.component H' h₀' h₁' x
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := Y.property.exists_triangle f.edge g.edge t.simplex
    (f.src_eq.trans g.src_eq.symm) (t.d₂.trans (hc hH).symm) (t.d₁.trans (hc hH').symm)
  have hv : Y.proj.app _ (Y.points.δ 0 τ) =
      (animatedAlgebras.reducedPoints k).app _ ((animatedAlgebras k).σ 0 A) := by
    refine (δ_naturality_apply Y.proj 0 τ).trans ((congrArg _ hτ).trans (t.d₀.trans ?_))
    exact (σ_naturality_apply (animatedAlgebras.reducedPoints k) 0 A).symm
  have hA : ∀ η : Y ⟶ deRham Y, (deRham Y).proj.app _ ((Hom.points η).app _ x) = A := fun η =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj η) _) x
  refine ⟨Edge.mk ⟨(Y.points.δ 0 τ, (animatedAlgebras k).σ 0 A), hv⟩
    (Subtype.ext (Prod.ext ?_ ((δ_comp_σ_succ_apply (i := 0) A).trans (hA η).symm)))
    (Subtype.ext (Prod.ext ?_ ((δ_comp_σ_self_apply (i := 0) A).trans (hA η').symm))), rfl⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (Y.points.δ 0) hτ₂).trans f.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (Y.points.δ 0) hτ₁).trans g.tgt_eq)

end DerivedGeometry

end
