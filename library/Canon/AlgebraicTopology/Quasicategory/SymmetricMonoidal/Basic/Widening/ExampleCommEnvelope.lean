import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Models.NatGammaTensor

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace CommEnvelopeExample

/-- The vertex of the arrow simplicial set `Fun(Δ¹, X)` given by an edge `e` of `X`. -/
def arrowOf {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- The edge named by the arrow `arrowOf e` is `e`. -/
theorem edgeOfArrowVertex_arrowOf {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (arrowOf e) = e := by
  rw [edgeOfArrowVertex, arrowOf, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- Evaluating the arrow `arrowOf e` at the vertex `i` of `Δ¹` gives the vertex `i` of `e`. -/
theorem arrowOf_evalArrow {X : SSet.{u}} (e : X _⦋1⦌) (i : Fin 2) :
    yonedaEquiv.symm (arrowOf e) ≫ evalArrow X i =
      const (stdSimplex.obj₀Equiv.symm i) ≫ yonedaEquiv.symm e := by
  rw [arrowOf, Equiv.symm_apply_apply, evalArrow, comp_lift_assoc,
    comp_const, Category.comp_id, ← Category.id_comp (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e)),
    ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_fst_assoc]

/-- A vertex with the property `R` lies in the largest simplicial subset whose vertices all
have the property `R`. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa only [op_id, Functor.map_id_apply] using hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- The object `(⟨m⟩, α)` of `Env(Comm)⊗`, for an active map `α : ⟨m⟩ → ⟨n⟩` of `Fin∗`. -/
def envObj {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n) (hα : FinPointed.IsActive α) :
    (symmetricMonoidalEnvelope (𝟙 finPointedNerve.{u})) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm (finStarVertex m))
    (yonedaEquiv.symm ⟨arrowOf (finStarEdge α), mem_largestWith_zero (by
      show IsActiveOver _ (edgeOfArrowVertex (arrowOf (finStarEdge α)))
      rw [edgeOfArrowVertex_arrowOf]
      exact hα)⟩) (by
    rw [Category.comp_id, ← Category.assoc]
    change _ = SSet.yonedaEquiv.symm (arrowOf (finStarEdge α)) ≫ evalArrow _ 0
    rw [arrowOf_evalArrow]
    rfl))

/-- The first coordinate `X ∈ Comm⊗` of an object `(X, α)` of `Env(Comm)⊗`. -/
def source : symmetricMonoidalEnvelope (𝟙 finPointedNerve.{u}) ⟶ finPointedNerve.{u} :=
  pullback.fst _ _

/-- The first coordinate of `(⟨m⟩, α)` is `⟨m⟩`. -/
theorem envObj_fst {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n)
    (hα : FinPointed.IsActive α) :
    source.app _ (envObj.{u} α hα) = finStarVertex m := by
  rw [source, envObj]
  erw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The object `(⟨m⟩, α)` lies over the target `⟨n⟩` of `α`. -/
theorem envObj_proj {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n)
    (hα : FinPointed.IsActive α) :
    (symmetricMonoidalEnvelope.proj (𝟙 finPointedNerve.{u})).app _ (envObj α hα) =
      finStarVertex n := by
  rw [symmetricMonoidalEnvelope.proj, envObj]
  erw [← yonedaEquiv_comp, pullback.lift_snd_assoc]
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (arrowOf (finStarEdge α)) ≫ evalArrow _ 1) = _
  rw [arrowOf_evalArrow]
  rfl

/-- The fold `⟨k⟩ → ⟨1⟩` is active. -/
theorem fold_isActive (k : ℕ) : FinPointed.IsActive (FinPointed.fold k) := by
  intro i hi
  cases i with
  | none => rfl
  | some i => exact absurd hi (by simp [FinPointed.fold, FinPointed.ofPartial])

/-- The object `(⟨k⟩, ⟨k⟩ → ⟨1⟩)` of the fibre `Env(Comm)` over `⟨1⟩`: the finite set `⟨k⟩`. -/
def finSet (k : ℕ) : (symmetricMonoidalEnvelope (𝟙 finPointedNerve.{u})) _⦋0⦌ :=
  envObj (FinPointed.fold k) (fold_isActive k)

/-- Each `(⟨k⟩, fold)` lies over `⟨1⟩`. -/
theorem finSet_proj (k : ℕ) :
    (symmetricMonoidalEnvelope.proj (𝟙 finPointedNerve.{u})).app _ (finSet k) =
      finStarVertex 1 :=
  envObj_proj _ _

/-- The vertex `⟨k⟩` of `N(Fin∗)` determines `k`. -/
theorem finStarVertex_injective : Function.Injective (finStarVertex.{u} ·) := fun a b h => by
  have := congrArg (fun x : finPointedNerve.{u} _⦋0⦌ => (x.down.obj 0 : ℕ)) h
  exact this

/-- Non-degeneracy: the fibre of `Env(Comm)⊗` over `⟨1⟩` is infinite; the objects
`(⟨k⟩, fold)` for different `k` are different. -/
theorem finSet_injective : Function.Injective (finSet.{u} ·) := fun a b h => by
  have := congrArg (fun x => source.app _ x) h
  simp only [finSet, envObj_fst] at this
  exact finStarVertex_injective this

/-- Evaluating the constant arrow `id_x` at either end of `Δ¹` gives back `x`. -/
theorem constArrow_evalArrow' (X : SSet.{u}) (i : Fin 2) :
    constArrow X ≫ evalArrow X i = 𝟙 X := by
  rw [evalArrow, comp_lift_assoc, show lift (constArrow X ≫ const (stdSimplex.obj₀Equiv.symm i))
    (constArrow X ≫ 𝟙 _) = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (Δ[1] ◁ constArrow X) by simp [constArrow], Category.assoc, constArrow,
    whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- The object `(⟨2⟩, ⟨2⟩ → ⟨1⟩)` is not `X ↦ (X, id)` of any object `X` of `Comm⊗`: the
envelope has objects that the ∞-operad does not. -/
theorem finSet_two_not_incl (x : finPointedNerve.{u} _⦋0⦌) :
    (symmetricMonoidalEnvelope.incl (𝟙 finPointedNerve.{u})).app _ x ≠ finSet 2 := by
  intro h
  have h₁ := congrArg (fun y => source.app _ y) h
  have h₂ := congrArg (fun y => (symmetricMonoidalEnvelope.proj _).app _ y) h
  simp only [finSet, envObj_fst, envObj_proj] at h₁ h₂
  rw [← NatTrans.comp_app_apply, source, symmetricMonoidalEnvelope.incl] at h₁
  erw [pullback.lift_fst] at h₁
  rw [← NatTrans.comp_app_apply, symmetricMonoidalEnvelope.incl,
    symmetricMonoidalEnvelope.proj] at h₂
  erw [pullback.lift_snd_assoc] at h₂
  change ((𝟙 _ ≫ constArrow _) ≫ evalArrow _ 1).app _ x = _ at h₂
  rw [Category.assoc, constArrow_evalArrow', Category.comp_id] at h₂
  have := finStarVertex_injective (h₁.symm.trans h₂)
  omega

end CommEnvelopeExample

namespace NatNotStableExample

/-- A map `ψ : Δ¹ ⟶ K` into a constant simplicial set `K` is constant: it takes the same value
at both ends of `Δ¹`. -/
theorem const_ends {S : Type} (ψ : (Δ[1] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0) ≫ ψ =
      const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫ ψ := by
  have key (m : SimplexCategoryᵒᵖ) (y : (Δ[1] : SSet.{0}).obj m) :
      ψ.app m y = ψ.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) := by
    have hy : y = (Δ[1] : SSet.{0}).map (stdSimplex.objEquiv y).op
        (stdSimplex.objEquiv.symm (𝟙 _)) := by
      rw [stdSimplex.map_apply, Quiver.Hom.unop_op, Equiv.apply_symm_apply, Category.comp_id,
        Equiv.symm_apply_apply]
    rw [hy]
    exact (NatTrans.naturality_apply ψ _ _).trans rfl
  ext n x
  exact (key n ((const _).app n x)).trans (key n ((const _).app n x)).symm

/-- Near miss: `(ℕ, +)⊗ ⟶ N(Fin∗)` is not stably symmetric monoidal; its underlying
∞-category, the discrete category on `ℕ`, has no zero object. -/
theorem not_isStablySymmetricMonoidal_natProj :
    ¬ IsStablySymmetricMonoidal NatGammaTensor.natProj := by
  rintro ⟨-, hst, -⟩
  obtain ⟨z, hz, -⟩ := hst.exists_zero
  obtain ⟨w, hw⟩ : ∃ w, w = NatGammaTensor.inc.app (op ⦋0⦌)
      ((show ℕ from NatGammaTensor.under.app _ z) + 1) := ⟨_, rfl⟩
  have hlift := hz w _
    (MorphismProperty.monomorphisms.infer_property (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι)
  set Fe := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app (underlyingCategory NatGammaTensor.natProj))
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app (underlyingCategory NatGammaTensor.natProj)) with hFe
  set Ge := lift (const (X := Δ[0]) z) (const w) with hGe
  have : HasLiftingProperty (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit (pullback Fe Ge)) :=
    hlift
  have sq : CommSq (Subcomplex.isInitialBot.to (pullback Fe Ge))
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit (pullback Fe Ge)) (toUnit _) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hc : pullback.fst Fe Ge ≫ Fe = pullback.snd Fe Ge ≫ Ge := pullback.condition
  set G : Δ[0] ⟶ (ihom Δ[1]).obj (underlyingCategory NatGammaTensor.natProj) :=
    sq.lift ≫ pullback.fst Fe Ge with hG
  have h0 : G ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app (underlyingCategory NatGammaTensor.natProj) ≫
      NatGammaTensor.under = const (NatGammaTensor.under.app _ z) := by
    have := (sq.lift ≫= hc) =≫ (fst _ _ ≫ NatGammaTensor.under)
    simp only [hFe, hGe, Category.assoc, lift_fst_assoc] at this
    erw [lift_fst_assoc, const_comp] at this
    exact this
  have h1 : G ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app (underlyingCategory NatGammaTensor.natProj) ≫
      NatGammaTensor.under = const (NatGammaTensor.under.app _ w) := by
    have := (sq.lift ≫= hc) =≫ (snd _ _ ≫ NatGammaTensor.under)
    simp only [hFe, hGe, Category.assoc, lift_snd_assoc] at this
    erw [lift_snd_assoc, const_comp] at this
    exact this
  have hterm (f : (Δ[0] : SSet.{0}) ⟶ Δ[0]) : f = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have e (i : Fin 2) : const (stdSimplex.obj₀Equiv.symm i) ≫
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry G =
      G ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app (underlyingCategory NatGammaTensor.natProj) := by
    rw [comp_lift_assoc, hterm (const _ ≫ _), Category.comp_id, uncurry_eq,
      lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const, Category.comp_id]
  have e' (i : Fin 2) := e i =≫ NatGammaTensor.under
  simp only [Category.assoc] at e'
  have hends := const_ends (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry G ≫
    NatGammaTensor.under)
  rw [e' 0, e' 1, h0, h1] at hends
  have := congrArg (fun f => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hends
  change NatGammaTensor.under.app _ z = NatGammaTensor.under.app _ w at this
  rw [hw, NatGammaTensor.under_inc] at this
  exact Nat.succ_ne_self _ this.symm

end NatNotStableExample
