/-
The translation between two points of a torsor.
-/
import Canon.CharacterStack.Basic

/-!
# Translations in a torsor

Two points of a torsor over the same point of the base differ by a unique point of the group.

## Main results

* `Stack.act_act`, `Stack.act_one`: the group of points acts on the points of a torsor;
* `Stack.existsUnique_act`: two points over the same point of the base differ by a unique point
  of the group;
* `Stack.map_rep_act`: an equivariant map to the space of homomorphisms at a translated point.
-/

open AffineGroup
open scoped TensorProduct

universe u v

noncomputable section

namespace FactorizationHomology.Bridge.Stack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {P : Torsor k H R}
  {C : Type u} [CommRing C] [Algebra k C]

/-- Composing the action with a map of algebras translates the image of the point. -/
theorem comp_act {D : Type u} [CommRing D] [Algebra k D] (f : C →ₐ[k] D)
    (p : P.carrier →ₐ[k] C) (g : Points k H C) :
    f.comp (P.act p g) = P.act (f.comp p) (Points.map f g) := by
  rw [Torsor.act, Torsor.act, ← AlgHom.comp_assoc]
  congr 1
  apply Algebra.TensorProduct.ext <;> ext x <;> simp

/-- The coaction is the action of the universal point of the group on the universal point of the
torsor. -/
theorem act_includeLeft :
    P.act Algebra.TensorProduct.includeLeft
      (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] P.carrier ⊗[k] H)) = P.coact := by
  have e : Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] P.carrier ⊗[k] H)).hom
      (fun _ _ => Commute.all _ _) = AlgHom.id k (P.carrier ⊗[k] H) := by
    apply Algebra.TensorProduct.ext <;> ext x <;> simp
  rw [Torsor.act, e, AlgHom.id_comp]

/-- A translated point lies over the same point of the base. -/
theorem act_comp_str (p : P.carrier →ₐ[k] C) (g : Points k H C) :
    (P.act p g).comp P.str = p.comp P.str := by
  refine AlgHom.ext fun r => ?_
  simp [Torsor.act, P.coact_str]

/-- The neutral point acts trivially. -/
theorem act_one (p : P.carrier →ₐ[k] C) : P.act p 1 = p := by
  refine AlgHom.ext fun b => ?_
  have h := congrArg (TensorProduct.rid k P.carrier) (P.counit b)
  rw [TensorProduct.rid_tmul, one_smul] at h
  have key : ∀ x : P.carrier ⊗[k] H,
      Algebra.TensorProduct.lift p (1 : Points k H C).hom (fun _ _ => Commute.all _ _) x =
        p (TensorProduct.rid k P.carrier
          ((Coalgebra.counit (R := k) (A := H)).lTensor P.carrier x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h => simp [Algebra.smul_def, mul_comm]
  rw [Torsor.act, AlgHom.comp_apply, key, h]

/-- The action is associative. -/
theorem act_act (p : P.carrier →ₐ[k] C) (g g' : Points k H C) :
    P.act (P.act p g) g' = P.act p (g * g') := by
  refine AlgHom.ext fun b => ?_
  let L := Algebra.TensorProduct.lift p g.hom (fun _ _ => Commute.all _ _)
  let L₃ := Algebra.TensorProduct.lift L g'.hom (fun _ _ => Commute.all _ _)
  have h₁ : ∀ x : P.carrier ⊗[k] H,
      Algebra.TensorProduct.lift (L.comp P.coact) g'.hom (fun _ _ => Commute.all _ _) x =
        L₃ (P.coact.toLinearMap.rTensor H x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h => simp [L₃]
  have h₂ : ∀ x : P.carrier ⊗[k] H,
      Algebra.TensorProduct.lift p (g * g').hom (fun _ _ => Commute.all _ _) x =
        L₃ ((TensorProduct.assoc k P.carrier H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor P.carrier x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h =>
      have : ∀ t : H ⊗[k] H, L₃ ((TensorProduct.assoc k P.carrier H H).symm (a ⊗ₜ[k] t)) =
          p a * Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.hom g'.hom t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add]
        | tmul c d => simp [L₃, L, mul_assoc]
      rw [LinearMap.lTensor_tmul, this, Algebra.TensorProduct.lift_tmul, Points.mul_hom]
      rfl
  change Algebra.TensorProduct.lift (L.comp P.coact) g'.hom (fun _ _ => Commute.all _ _) (P.coact b) =
    Algebra.TensorProduct.lift p (g * g').hom (fun _ _ => Commute.all _ _) (P.coact b)
  rw [h₁, h₂, ← P.coassoc, LinearEquiv.symm_apply_apply]

/-- The action followed by a map of torsors. -/
theorem act_comp_isHom {S : Type u} [CommRing S] [Algebra k S] {Q : Torsor k H S}
    {f : R →ₐ[k] S} {φ : P.carrier →ₐ[k] Q.carrier} (hφ : Torsor.IsHom f P Q φ)
    (p : Q.carrier →ₐ[k] C) (g : Points k H C) :
    (Q.act p g).comp φ = P.act (p.comp φ) g := by
  refine AlgHom.ext fun b => ?_
  have key : ∀ x : P.carrier ⊗[k] H,
      Algebra.TensorProduct.lift p g.hom (fun _ _ => Commute.all _ _)
          (Algebra.TensorProduct.map φ (AlgHom.id k H) x) =
        Algebra.TensorProduct.lift (p.comp φ) g.hom (fun _ _ => Commute.all _ _) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h => simp
  simp [Torsor.act, hφ.2 b, key]

/-- Two points of a torsor over the same point of the base differ by a unique point of the
group. -/
theorem existsUnique_act (p q : P.carrier →ₐ[k] C) (h : q.comp P.str = p.comp P.str) :
    ∃! g : Points k H C, P.act p g = q := by
  let m := Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
  let c := canonicalMap P.coact
  have hI : ∀ x ∈ RingHom.ker c, m x = 0 := by
    intro x hx
    rw [P.ker_canonicalMap] at hx
    refine (Ideal.span_le (I := RingHom.ker m)).2 ?_ hx
    rintro _ ⟨r, rfl⟩
    have := AlgHom.congr_fun h r
    simp only [AlgHom.comp_apply] at this
    simp [m, this]
  let G : P.carrier ⊗[k] H →ₐ[k] C :=
    (Ideal.Quotient.liftₐ _ m hI).comp
      (Ideal.quotientKerAlgEquivOfSurjective P.canonicalMap_surjective).symm.toAlgHom
  have hG : G.comp c = m := AlgHom.ext fun x => by
    have e : (Ideal.quotientKerAlgEquivOfSurjective P.canonicalMap_surjective).symm (c x) =
        Ideal.Quotient.mk (RingHom.ker c) x :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    change Ideal.Quotient.liftₐ _ m hI
      ((Ideal.quotientKerAlgEquivOfSurjective P.canonicalMap_surjective).symm (c x)) = m x
    rw [e]
    rfl
  have hl : c.comp Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun b => by simp [c, canonicalMap]
  have hr : c.comp Algebra.TensorProduct.includeRight = P.coact :=
    AlgHom.ext fun b => by simp [c, canonicalMap]
  have hsplit : Algebra.TensorProduct.lift p
      (Points.of (G.comp Algebra.TensorProduct.includeRight)).hom
      (fun _ _ => Commute.all _ _) = G := by
    apply Algebra.TensorProduct.ext
    · rw [Algebra.TensorProduct.lift_comp_includeLeft]
      refine AlgHom.ext fun b => ?_
      have e := AlgHom.congr_fun hG (b ⊗ₜ[k] 1)
      have e' : c (b ⊗ₜ[k] (1 : P.carrier)) = b ⊗ₜ[k] (1 : H) := AlgHom.congr_fun hl b
      simp only [AlgHom.comp_apply, e'] at e
      simpa [m] using e.symm
    · exact AlgHom.ext fun x => by simp
  refine ⟨Points.of (G.comp Algebra.TensorProduct.includeRight), ?_, fun g hg => ?_⟩
  · show (Algebra.TensorProduct.lift p
      (Points.of (G.comp Algebra.TensorProduct.includeRight)).hom
      (fun _ _ => Commute.all _ _)).comp P.coact = q
    rw [hsplit, ← hr, ← AlgHom.comp_assoc, hG]
    exact Algebra.TensorProduct.lift_comp_includeRight p q fun _ _ => Commute.all _ _
  · have e : Algebra.TensorProduct.lift p g.hom (fun _ _ => Commute.all _ _) = G := by
      refine AlgHom.ext fun y => ?_
      obtain ⟨x, rfl⟩ := P.canonicalMap_surjective y
      refine Eq.trans ?_ (AlgHom.congr_fun hG x).symm
      refine AlgHom.congr_fun (φ₁ := (Algebra.TensorProduct.lift p g.hom
        (fun _ _ => Commute.all _ _)).comp c) (φ₂ := m) ?_ x
      apply Algebra.TensorProduct.ext
      · rw [AlgHom.comp_assoc, hl, Algebra.TensorProduct.lift_comp_includeLeft,
          Algebra.TensorProduct.lift_comp_includeLeft]
      · refine AlgHom.ext fun b => ?_
        have e := AlgHom.congr_fun hg b
        simpa [c, m, canonicalMap, Torsor.act] using e
    refine Points.ext fun x => ?_
    simpa using AlgHom.congr_fun e ((1 : P.carrier) ⊗ₜ[k] x)

/-- The point of the group that translates one point of a torsor to another one over the same
point of the base. -/
def translation (p q : P.carrier →ₐ[k] C) (h : q.comp P.str = p.comp P.str) : Points k H C :=
  (existsUnique_act p q h).choose

/-- The translation carries the first point to the second one. -/
theorem act_translation (p q : P.carrier →ₐ[k] C) (h : q.comp P.str = p.comp P.str) :
    P.act p (translation p q h) = q :=
  (existsUnique_act p q h).choose_spec.1

/-- The translation is the only point that carries the first point to the second one. -/
theorem eq_of_act_eq {p : P.carrier →ₐ[k] C} {g g' : Points k H C} (h : P.act p g = P.act p g') :
    g = g' :=
  (existsUnique_act p (P.act p g') (act_comp_str p g')).unique h rfl

/-- The image of a homomorphism under a translated point is conjugated. -/
theorem map_rep_act {Γ : Type v} [Group Γ] {ρ : Γ →* Points k H P.carrier}
    (hρ : CharacterStack.IsConjEquivariant P ρ) (p : P.carrier →ₐ[k] C) (g : Points k H C)
    (γ : Γ) : Points.map (P.act p g) (ρ γ) = g⁻¹ * Points.map p (ρ γ) * g := by
  rw [Torsor.act, Points.map_comp, hρ γ, map_mul, map_mul, map_inv, ← Points.map_comp,
    Algebra.TensorProduct.lift_comp_includeLeft]
  have e : Points.map (Algebra.TensorProduct.lift p g.hom (fun _ _ => Commute.all _ _))
      (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] P.carrier ⊗[k] H)) = g :=
    Points.ext fun x => by simp
  rw [e]

end FactorizationHomology.Bridge.Stack
