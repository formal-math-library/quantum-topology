/-
Products of Hamiltonian algebras of two groups, and other sources and targets.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Moment
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Naturality

/-!
# Hamiltonian algebras of two groups and homomorphisms

The source or the target of a Hamiltonian algebra may be replaced along a homomorphism, and two
Hamiltonian algebras have a product, whose source and target are products of groups.

## Main definitions

* `HamiltonianAlgebra.ofCommuting`: two commuting actions as a Hamiltonian algebra.
* `HamiltonianAlgebra.pullSource`, `HamiltonianAlgebra.pullTarget`: another source or target, acting
  through a homomorphism.
* `HamiltonianAlgebra.external`: the product.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv FurtherTheorems.MooreTachikawa

namespace FurtherTheorems.MooreTachikawa.CommutingActions

variable {G H K G' H' : ComplexAlgebraicGroup} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {a : HamiltonianAction P G}
  {b : HamiltonianAction P H} {a' : HamiltonianAction Q G'} {b' : HamiltonianAction Q H'}

/-- Commuting groups commute through a homomorphism to the first. -/
theorem pullSource (h : CommutingActions a b) (φ : G.functions →ₐc[ℂ] K.functions) :
    CommutingActions (pullAction φ a) b :=
  ⟨fun k g x ↦ by rw [pullAction_act, h.act], fun k η ↦ by rw [pullAction_act, h.act_comoment],
    fun g _ ↦ h.comoment_act g _⟩

/-- Commuting groups commute through a homomorphism to the second. -/
theorem pullTarget (h : CommutingActions a b) (φ : H.functions →ₐc[ℂ] K.functions) :
    CommutingActions a (pullAction φ b) :=
  ⟨fun g k x ↦ by rw [pullAction_act, h.act], fun g _ ↦ h.act_comoment g _,
    fun k ξ ↦ by rw [pullAction_act, h.comoment_act]⟩

/-- Products of commuting groups commute. -/
theorem external (h : CommutingActions a b) (h' : CommutingActions a' b') :
    CommutingActions (externalAction a a') (externalAction b b') := by
  refine ⟨fun p q x ↦ ?_, fun p η ↦ ?_, fun q ξ ↦ ?_⟩
  · rw [externalAction_act, externalAction_act]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [Algebra.TensorProduct.map_tmul, h.act, h'.act]
  · rw [externalAction_act, externalAction_comoment]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, h.act_comoment, h'.act_comoment]
  · rw [externalAction_act, externalAction_comoment]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, h.comoment_act, h'.comoment_act]

end FurtherTheorems.MooreTachikawa.CommutingActions

namespace HamiltonianAlgebra

open HamiltonianWitness (trivialGroup)
open FurtherTheorems.MooreTachikawa.Correspondence (prodPoints prodLie middlePoints middleLie)

variable {G H K G' H' K' : ComplexAlgebraicGroup}

/-- Two commuting Hamiltonian actions, as a Hamiltonian algebra of a source and a target. -/
abbrev ofCommuting {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {a : HamiltonianAction P G} {b : HamiltonianAction P H} (h : CommutingActions a b) :
    Between G H where
  carrier := A
  poisson := P
  action
    | .inl _ => a
    | .inr _ => b
  act_comm
    | .inl _, .inl _, h => absurd rfl h
    | .inl _, .inr _, _ => h.act
    | .inr _, .inl _, _ => fun y x z ↦ (h.act x y z).symm
    | .inr _, .inr _, h => absurd rfl h
  act_comoment
    | .inl _, .inl _, h => absurd rfl h
    | .inl _, .inr _, _ => h.act_comoment
    | .inr _, .inl _, _ => h.comoment_act
    | .inr _, .inr _, h => absurd rfl h

/-- The Hamiltonian algebra `X` from `G` to `H` as one from `K` to `H`, along a homomorphism
`K → G`. -/
abbrev pullSource (φ : G.functions →ₐc[ℂ] K.functions) (X : Between G H) : Between K H :=
  ofCommuting (X.commutingActions.pullSource φ)

/-- The Hamiltonian algebra `X` from `G` to `H` as one from `G` to `K`, along a homomorphism
`K → H`. -/
abbrev pullTarget (φ : H.functions →ₐc[ℂ] K.functions) (X : Between G H) : Between G K :=
  ofCommuting (X.commutingActions.pullTarget φ)

/-- The product of two Hamiltonian algebras, between the products of the sources and of the
targets. -/
abbrev external (X : Between G H) (Y : Between G' H') : Between (prodGroup G G') (prodGroup H H') :=
  ofCommuting (X.commutingActions.external Y.commutingActions)

section IsMorphism

variable {reduced : Prop} {X : Between G H} {Y : Between G' H'}

theorem IsMorphism.pullSource (hX : X.IsMorphism reduced) {φ : G.functions →ₐc[ℂ] K.functions} :
    (X.pullSource φ).IsMorphism reduced :=
  ⟨hX.1, hX.2⟩

theorem IsMorphism.pullTarget (hX : X.IsMorphism reduced) {φ : H.functions →ₐc[ℂ] K.functions} :
    (X.pullTarget φ).IsMorphism reduced :=
  ⟨hX.1, hX.2⟩

theorem IsMorphism.external (hX : X.IsMorphism reduced) (hY : Y.IsMorphism reduced) :
    (X.external Y).IsMorphism reduced :=
  have := hX.finiteType
  have := hY.finiteType
  ⟨.trans (S := X.carrier) inferInstance inferInstance, fun h ↦
    have := hX.isReduced h
    have := hY.isReduced h
    GarsideBaxter.MooreTachikawa.isReduced_tensorProduct⟩

end IsMorphism

/-- The moment algebra with another source. -/
theorem pullSource_toMoment (φ : G.functions →ₐc[ℂ] K.functions) (X : Between G H) :
    X.toMoment.IsRelabelling (X.pullSource φ).toMoment
      (Prod.map (fun k ↦ toConv (pullPoint φ k.ofConv)) id) (Prod.map (PointDerivation.map φ) id) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s _ ↦
    (DFunLike.congr_fun (pullAction_act φ X.source s.1.ofConv) _).symm, fun _ _ ↦ rfl,
      fun _ ↦ rfl⟩

/-- The moment algebra with another target. -/
theorem pullTarget_toMoment (φ : H.functions →ₐc[ℂ] K.functions) (X : Between G H) :
    X.toMoment.IsRelabelling (X.pullTarget φ).toMoment
      (Prod.map id fun k ↦ toConv (pullPoint φ k.ofConv)) (Prod.map id (PointDerivation.map φ)) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s a ↦ congrArg (X.source.act s.1.ofConv)
    (DFunLike.congr_fun (pullAction_act φ X.target s.2.ofConv) a).symm, fun _ _ ↦ rfl,
      fun _ ↦ rfl⟩

/-- The target may be read through two homomorphisms at once. -/
theorem isomorphic_pullTarget_comp (X : Between G H) (φ : H.functions →ₐc[ℂ] K.functions)
    (ψ : K.functions →ₐc[ℂ] K'.functions) :
    ((X.pullTarget φ).pullTarget ψ).Isomorphic (X.pullTarget (ψ.comp φ)) :=
  isomorphic_iff_toMoment.2 (((pullTarget_toMoment φ X).trans (pullTarget_toMoment ψ _)).isomorphic
    (pullTarget_toMoment (ψ.comp φ) X) (fun _ ↦ rfl) fun _ ↦ rfl)

/-- The target may be read through the identity. -/
theorem isomorphic_pullTarget_id (X : Between G H) :
    (X.pullTarget (BialgHom.id ℂ H.functions)).Isomorphic X :=
  isomorphic_iff_toMoment.2 ((pullTarget_toMoment (BialgHom.id ℂ H.functions) X).isomorphic
    X.toMoment.isomorphic_refl (fun _ ↦ rfl) fun _ ↦ rfl)

/-- The moment algebra of a product. -/
theorem external_toMoment (X : Between G H) (Y : Between G' H') :
    (X.toMoment.tensor Y.toMoment).IsRelabelling (X.external Y).toMoment prodPoints prodLie := by
  refine ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s a ↦ ?_, fun c a ↦ ?_, fun r ↦ ?_⟩
  · have h₁ := externalAction_act X.source Y.source s.1.ofConv
    have h₂ := externalAction_act X.target Y.target s.2.ofConv
    refine Eq.trans ?_ (congrArg₂ (fun f g : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ]
      X.carrier ⊗[ℂ] Y.carrier ↦ f (g a)) h₁ h₂).symm
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  · exact (DFunLike.congr_fun Algebra.TensorProduct.map_id a)
  · have h₁ := externalAction_comoment X.source Y.source r.1
    have h₂ := externalAction_comoment X.target Y.target r.2
    exact ((congrArg₂ (· + ·) (add_tmul _ _ _) (tmul_add _ _ _)).trans
      (add_add_add_comm _ _ _ _)).trans (congrArg₂ (· + ·) h₁ h₂).symm

/-- Products of isomorphic Hamiltonian algebras are isomorphic. -/
theorem Isomorphic.external {X Y : Between G H} {X' Y' : Between G' H'} (h : X.Isomorphic Y)
    (h' : X'.Isomorphic Y') : (X.external X').Isomorphic (Y.external Y') :=
  isomorphic_iff_toMoment.2 ((external_toMoment X X').isomorphic
    (((isomorphic_iff_toMoment.1 h).tensor (isomorphic_iff_toMoment.1 h')).trans
      (external_toMoment Y Y')) (fun _ ↦ rfl) fun _ ↦ rfl)

/-- The target of a product may be read through a product of homomorphisms. -/
theorem external_pullTarget (X : Between G H) (X' : Between G' H')
    (φ : H.functions →ₐc[ℂ] K.functions) (ψ : H'.functions →ₐc[ℂ] K'.functions) :
    ((X.pullTarget φ).external (X'.pullTarget ψ)).Isomorphic
      ((X.external X').pullTarget (prodMap φ ψ)) :=
  isomorphic_iff_toMoment.2 (MomentAlgebra.isomorphic_prodMap
    (((pullTarget_toMoment φ X).tensor (pullTarget_toMoment ψ X')).trans (external_toMoment _ _))
    ((external_toMoment X X').trans (pullTarget_toMoment _ _)))

/-- Rebracketing a product of Hamiltonian algebras. -/
theorem external_assoc (X : Between G G') (Y : Between H H') (Z : Between K K') :
    (((X.external Y).external Z).pullTarget (prodAssoc G' H' K').toBialgHom).Isomorphic
      ((X.external (Y.external Z)).pullSource (prodAssoc G H K).symm.toBialgHom) :=
  isomorphic_iff_toMoment.2 (MomentAlgebra.isomorphic_prodAssoc
    ((((external_toMoment X Y).tensor Z.toMoment.isomorphic_refl).trans
      (external_toMoment _ Z)).trans (pullTarget_toMoment _ _))
    (((X.toMoment.isomorphic_refl.tensor (external_toMoment Y Z)).trans
      (external_toMoment X _)).trans (pullSource_toMoment _ _)))

/-- Exchanging the factors of a product of Hamiltonian algebras. -/
theorem external_comm (X : Between G G') (Y : Between H H') :
    ((X.external Y).pullTarget (prodComm G' H').toBialgHom).Isomorphic
      ((Y.external X).pullSource (prodComm G H).symm.toBialgHom) :=
  isomorphic_iff_toMoment.2 (MomentAlgebra.isomorphic_prodComm
    ((external_toMoment X Y).trans (pullTarget_toMoment _ _))
    ((external_toMoment Y X).trans (pullSource_toMoment _ _)))

/-- The product of a point and a Hamiltonian algebra. -/
theorem trivial_external {T : Between trivialGroup trivialGroup} (e : T.carrier ≃ₐ[ℂ] ℂ)
    (X : Between G H) : ((T.external X).pullTarget (trivialProd H).toBialgHom).Isomorphic
      (X.pullSource (trivialProd G).symm.toBialgHom) :=
  isomorphic_iff_toMoment.2 (MomentAlgebra.isomorphic_trivialProd e
    ((external_toMoment T X).trans (pullTarget_toMoment _ _)) (pullSource_toMoment _ X))

/-- The product of a Hamiltonian algebra and a point. -/
theorem external_trivial {T : Between trivialGroup trivialGroup} (e : T.carrier ≃ₐ[ℂ] ℂ)
    (X : Between G H) : ((X.external T).pullTarget (prodTrivial H).toBialgHom).Isomorphic
      (X.pullSource (prodTrivial G).symm.toBialgHom) :=
  isomorphic_iff_toMoment.2 (MomentAlgebra.isomorphic_prodTrivial e
    ((external_toMoment X T).trans (pullTarget_toMoment _ _)) (pullSource_toMoment _ X))

/-- Composites of Hamiltonian algebras with their groups read in other ways, surjectively for the
middle one. -/
theorem IsCompositeThrough.relabel {reduced : Prop} (hH : IsReductive ℂ H.functions)
    (hH' : IsReductive ℂ H'.functions) {X : Between G H} {Y : Between H K} {Z : Between G K}
    {X' : Between G' H'} {Y' : Between H' K'} {Z' : Between G' K'}
    {f : WithConv G'.Point → WithConv G.Point} {g : WithConv H'.Point → WithConv H.Point}
    {h : WithConv K'.Point → WithConv K.Point} {f' : G'.LieAlg → G.LieAlg}
    {g' : H'.LieAlg → H.LieAlg} {h' : K'.LieAlg → K.LieAlg}
    (hX : X.toMoment.IsRelabelling X'.toMoment (Prod.map f g) (Prod.map f' g'))
    (hY : Y.toMoment.IsRelabelling Y'.toMoment (Prod.map g h) (Prod.map g' h'))
    (hZ : Z.toMoment.IsRelabelling Z'.toMoment (Prod.map f h) (Prod.map f' h'))
    (hf : f 1 = 1) (hg : Function.Surjective g) (hg₁ : g 1 = 1) (hh : h 1 = 1) (hf' : f' 0 = 0)
    (hg' : Function.Surjective g') (hg₀ : g' 0 = 0) (hh' : h' 0 = 0)
    (hXYZ : IsCompositeThrough reduced X Y Z) : IsCompositeThrough reduced X' Y' Z' := by
  rw [isCompositeThrough_iff hH] at hXYZ
  rw [isCompositeThrough_iff hH']
  refine ((hX.tensor hY).isQuotient_iff reduced).1 ?_
  convert hXYZ.relabel hZ using 1
  · rw [middlePoints, middlePoints, ← hg.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun s ↦ by simp [hf, hh])
  · rw [middleLie, middleLie, ← hg'.range_comp, ← Set.range_comp]
    exact congrArg _ (congrArg _ (congrArg Set.range (funext fun s ↦ by simp [hf', hh'])))
  · exact funext fun s ↦ by simp [hg₁]
  · exact funext fun s ↦ by simp [hg₀]

/-- The target of a composite may be read through a homomorphism. -/
theorem IsCompositeThrough.pullTarget {reduced : Prop} (hH : IsReductive ℂ H.functions)
    {X : Between G H} {Y : Between H K} {Z : Between G K} (h : IsCompositeThrough reduced X Y Z)
    (φ : K.functions →ₐc[ℂ] K'.functions) :
    IsCompositeThrough reduced X (Y.pullTarget φ) (Z.pullTarget φ) :=
  h.relabel (f := id) (g := id) (h := fun k ↦ toConv (pullPoint φ k.ofConv)) (f' := id) (g' := id)
    (h' := PointDerivation.map φ) hH hH X.toMoment.isomorphic_refl (pullTarget_toMoment φ Y)
    (pullTarget_toMoment φ Z) rfl Function.surjective_id rfl (congrArg toConv (pullPoint_one φ)) rfl
    Function.surjective_id rfl (map_zero _)

/-- An isomorphism of the middle groups may be moved from one factor to the other. -/
theorem IsCompositeThrough.of_pullSource {reduced : Prop} (hH : IsReductive ℂ H.functions)
    (hH' : IsReductive ℂ H'.functions) (e : H.functions ≃ₐc[ℂ] H'.functions) {X : Between G H}
    {Y : Between H' K} {Z : Between G K}
    (h : IsCompositeThrough reduced X (Y.pullSource e.symm.toBialgHom) Z) :
    IsCompositeThrough reduced (X.pullTarget e.toBialgHom) Y Z :=
  h.relabel (f := id) (g := fun k ↦ toConv (pullPoint e.toBialgHom k.ofConv)) (h := id) (f' := id)
    (g' := PointDerivation.map e.toBialgHom) (h' := id) hH hH' (pullTarget_toMoment e.toBialgHom X)
    ((pullSource_toMoment e.symm.toBialgHom Y).symm
      (fun s ↦ Prod.ext (congrArg toConv (AlgHom.ext fun f ↦
        congrArg s.1.ofConv (e.apply_symm_apply f))) rfl)
      fun r ↦ Prod.ext (PointDerivation.ext fun f ↦
        congrArg (PointDerivation.toForm ℂ _ r.1) (e.apply_symm_apply f)) rfl)
    Z.toMoment.isomorphic_refl rfl
    (fun k ↦ ⟨toConv (pullPoint e.symm.toBialgHom k.ofConv),
      congrArg toConv (pullPoint_symm_pullPoint e k.ofConv)⟩)
    (congrArg toConv (pullPoint_one _)) rfl rfl (surjective_map e) (map_zero _) rfl

/-- A Hamiltonian algebra isomorphic to a composite is one. -/
theorem IsCompositeThrough.of_isomorphic {reduced : Prop} (hH : IsReductive ℂ H.functions)
    {X : Between G H} {Y : Between H K} {Z Z' : Between G K} (h : IsCompositeThrough reduced X Y Z)
    (hZ : Z.Isomorphic Z') : IsCompositeThrough reduced X Y Z' :=
  (isCompositeThrough_iff hH).2
    (((isCompositeThrough_iff hH).1 h).relabel (isomorphic_iff_toMoment.1 hZ))

end HamiltonianAlgebra
