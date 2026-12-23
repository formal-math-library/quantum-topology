import Canon.Topology.Homotopy.HomotopyGroup.Whitehead

universe u

open CategoryTheory unitInterval Topology PointedTopCat
open scoped Topology.Homotopy

namespace HT.Witnesses.Topology.Homotopy.HomotopyGroup.Whitehead

section Map

variable {N Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}

/-- The generalized loop `φ ∘ f` of a based map `φ`. -/
def genLoopMap (φ : C(Y, Z)) (hφ : φ y = z) (f : Ω^ N Y y) : Ω^ N Z z :=
  ⟨φ.comp f.1, fun t ht => show φ (f t) = z by rw [GenLoop.boundary f t ht, hφ]⟩

theorem genLoopMap_homotopic (φ : C(Y, Z)) (hφ : φ y = z) {f g : Ω^ N Y y}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (genLoopMap φ hφ f) (genLoopMap φ hφ g) :=
  h.map fun F => F.compContinuousMap φ

/-- The homomorphism `φ_* : π_N(Y, y) → π_N(Z, z)` induced by a based map `φ`. -/
noncomputable def homotopyGroupMap [DecidableEq N] [Nonempty N] (φ : C(Y, Z)) (hφ : φ y = z) :
    HomotopyGroup N Y y →* HomotopyGroup N Z z where
  toFun := Quotient.map (genLoopMap φ hφ) fun _ _ => genLoopMap_homotopic φ hφ
  map_one' := by
    show Quotient.mk _ _ = Quotient.mk _ _
    exact congrArg _ (GenLoop.ext _ _ fun _ => hφ)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have i : N := Classical.arbitrary N
    have h1 := @HomotopyGroup.mul_spec N Y _ y _ _ i p q
    have h2 := @HomotopyGroup.mul_spec N Z _ z _ _ i (genLoopMap φ hφ p) (genLoopMap φ hφ q)
    refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    change φ (GenLoop.transAt i q p t) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl

theorem homotopyGroupMap_mk [DecidableEq N] [Nonempty N] (φ : C(Y, Z)) (hφ : φ y = z)
    (f : Ω^ N Y y) : homotopyGroupMap φ hφ (⟦f⟧ : HomotopyGroup N Y y) = ⟦genLoopMap φ hφ f⟧ :=
  rfl

end Map

section Suspension

variable (X : PointedTopCat.{u}) {m : ℕ}

theorem continuous_init (m : ℕ) : Continuous fun t : I^(Fin (m + 2)) => Fin.init t :=
  continuous_pi fun i => continuous_apply i.castSucc

/-- The suspension `Σf(t) = [f(t₀, …, t_m), t_{m+1}]` of `f : (I^{m+1}, ∂) → (X, x₀)`. -/
def suspLoop (f : Ω^ (Fin (m + 1)) X.right X.pt) :
    Ω^ (Fin (m + 2)) (suspension.obj X).right (suspension.obj X).pt :=
  ⟨⟨fun t => Quot.mk _ (f (Fin.init t), t (Fin.last _)),
    continuous_quot_mk.comp (((map_continuous f.1).comp (continuous_init m)).prodMk
      (continuous_apply _))⟩,
    fun t ⟨i, hi⟩ => Quot.sound ⟨by
      induction i using Fin.lastCases with
      | last => exact .inr hi
      | cast j => exact .inl (GenLoop.boundary f _ ⟨j, hi⟩), .inl rfl⟩⟩

theorem suspLoop_apply (f : Ω^ (Fin (m + 1)) X.right X.pt) (t : I^(Fin (m + 2))) :
    suspLoop X f t = Quot.mk _ (f (Fin.init t), t (Fin.last _)) :=
  rfl

/-- The suspension of a homotopy rel `∂`. -/
def suspHomotopy {f g : Ω^ (Fin (m + 1)) X.right X.pt}
    (F : f.1.HomotopyRel g.1 (Cube.boundary _)) :
    (suspLoop X f).1.HomotopyRel (suspLoop X g).1 (Cube.boundary _) where
  toFun p := Quot.mk _ (F (p.1, Fin.init p.2), p.2 (Fin.last _))
  continuous_toFun := continuous_quot_mk.comp (((map_continuous F).comp
    (continuous_fst.prodMk ((continuous_init m).comp continuous_snd))).prodMk
      ((continuous_apply _).comp continuous_snd))
  map_zero_left t := by simp [suspLoop_apply]; rfl
  map_one_left t := by simp [suspLoop_apply]; rfl
  prop' s t := fun ⟨i, hi⟩ => by
    change Quot.mk _ _ = Quot.mk _ _
    induction i using Fin.lastCases with
    | last => exact Quot.sound ⟨.inr hi, .inr hi⟩
    | cast j => rw [F.eq_fst s ⟨j, hi⟩]; rfl

/-- The suspension homomorphism `E : π_{m+1}(X) → π_{m+2}(ΣX)`, `E[f] = [Σf]`. -/
noncomputable def suspHom (m : ℕ) : HomotopyGroup (Fin (m + 1)) X.right X.pt →*
    HomotopyGroup (Fin (m + 2)) (suspension.obj X).right (suspension.obj X).pt where
  toFun := Quotient.map (suspLoop X) fun _ _ h => h.map (suspHomotopy X)
  map_one' := by
    show Quotient.mk _ _ = Quotient.mk _ _
    exact congrArg _ (GenLoop.ext _ _ fun _ => Quot.sound ⟨.inl rfl, .inl rfl⟩)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have h1 := @HomotopyGroup.mul_spec _ X.right _ X.pt _ _ 0 p q
    have h2 := @HomotopyGroup.mul_spec _ (suspension.obj X).right _ (suspension.obj X).pt _ _
      (Fin.castSucc 0) (suspLoop X p) (suspLoop X q)
    refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    change Quot.mk _ (GenLoop.transAt 0 q p (Fin.init t), t (Fin.last _)) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy, suspLoop_apply, Fin.init_update_castSucc]
    rw [Function.update_of_ne (Fin.castSucc_ne_last 0).symm,
      Function.update_of_ne (Fin.castSucc_ne_last 0).symm]
    simp only [show Fin.init t 0 = t (Fin.castSucc 0) from rfl]
    split_ifs with h
    exacts [(if_pos h).symm, (if_neg h).symm]

theorem suspHom_mk (m : ℕ) (f : Ω^ (Fin (m + 1)) X.right X.pt) :
    suspHom X m ⟦f⟧ = ⟦suspLoop X f⟧ :=
  rfl

end Suspension

section SphereZero

/-- The `0`-sphere `S⁰ = {false, true}`, discrete, based at `false`. -/
def sphereZero : PointedTopCat.{0} := PointedTopCat.of Bool false

instance : DiscreteTopology sphereZero.right := ⟨rfl⟩

/-- Every generalized loop in the discrete space `S⁰` is constant, so `π_{m+1}(S⁰)` is trivial. -/
instance subsingleton_homotopyGroup_sphereZero (m : ℕ) :
    Subsingleton (HomotopyGroup (Fin (m + 1)) sphereZero.right sphereZero.pt) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g => congrArg _ (GenLoop.ext f g fun t => by
    have hc : ∀ h : Ω^ (Fin (m + 1)) sphereZero.right sphereZero.pt, h t = h (fun _ => 0) :=
      fun h => PreconnectedSpace.constant (Y := sphereZero.right) inferInstance (map_continuous h.1)
    rw [hc f, hc g, GenLoop.boundary f _ ⟨0, .inl rfl⟩, GenLoop.boundary g _ ⟨0, .inl rfl⟩])⟩

/-- `ι : ΣS⁰ → ΣS⁰ ∧ S⁰`, `y ↦ y ∧ true`. -/
def smashIncl : C((suspension.obj sphereZero).right,
    (smashProduct (suspension.obj sphereZero) sphereZero).right) :=
  ⟨fun y => SmashProduct.mk _ _ y true, continuous_quot_mk.comp (by fun_prop)⟩

theorem smashIncl_pt : smashIncl (suspension.obj sphereZero).pt =
    (smashProduct (suspension.obj sphereZero) sphereZero).pt :=
  Quot.sound ⟨.inl rfl, .inl rfl⟩

/-- The retraction `ΣS⁰ ∧ S⁰ → ΣS⁰`, `y ∧ true ↦ y`, `y ∧ false ↦ ∗`. -/
def smashRetr : C((smashProduct (suspension.obj sphereZero) sphereZero).right,
    (suspension.obj sphereZero).right) :=
  ⟨Quot.lift (fun p : (suspension.obj sphereZero).right × sphereZero.right =>
      if (show Bool from p.2) = true then p.1 else (suspension.obj sphereZero).pt)
    (fun p q hpq => by
      have key : ∀ r : (suspension.obj sphereZero).right × sphereZero.right,
          (r.1 = (suspension.obj sphereZero).pt ∨ r.2 = sphereZero.pt) →
          (if (show Bool from r.2) = true then r.1 else (suspension.obj sphereZero).pt) =
            (suspension.obj sphereZero).pt := by
        rintro ⟨r1, (_ | _)⟩ (h | h) <;> first | rfl | exact h | exact absurd h Bool.noConfusion
      exact (key p hpq.1).trans (key q hpq.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun b => by
      cases b
      exacts [continuous_const, continuous_id])⟩

theorem smashRetr_pt : smashRetr (smashProduct (suspension.obj sphereZero) sphereZero).pt =
    (suspension.obj sphereZero).pt :=
  if_neg (t := (suspension.obj sphereZero).pt) Bool.false_ne_true

theorem smashIncl_injective (m : ℕ) : Function.Injective
    (homotopyGroupMap (N := Fin (m + 2)) smashIncl smashIncl_pt) := by
  refine Function.LeftInverse.injective (g := homotopyGroupMap smashRetr smashRetr_pt) ?_
  intro a
  induction a using Quotient.inductionOn with | h f => ?_
  exact congrArg _ (GenLoop.ext _ _ fun t =>
    show (if (true : Bool) = true then f t else (suspension.obj sphereZero).pt) = f t
      from if_pos rfl)

/-- The EHP maps of `S⁰` for `n = 1`: `E` the suspension homomorphism `π_{m+1}(S⁰) → π_{m+2}(S¹)`,
`H = ι_*` for `ι : ΣS⁰ ≅ ΣS⁰ ∧ S⁰`, `P = 0` (into the trivial `π_{m+1}(S⁰)`); exact at
`π₂(ΣS⁰)`, the one spot of the range `k ≤ 3n - 2 = 1`, since `π₁(S⁰) = 0` and `ι_*` is injective.
`S⁰` is not `0`-connected, so this is outside the hypotheses of the EHP theorem. -/
noncomputable def sphereZeroEHP : EHPSequence sphereZero 1 where
  E := suspHom sphereZero
  H _ := homotopyGroupMap smashIncl smashIncl_pt
  P _ := 1
  E_mk m f g hg := congrArg _ (GenLoop.ext _ _ fun t => (hg t).symm)
  range_E m hm := by
    obtain rfl : m = 0 := by omega
    rw [(MonoidHom.ker_eq_bot_iff _).2 (smashIncl_injective 0)]
    ext a
    refine ⟨?_, fun h => (Subgroup.mem_bot.1 h) ▸ Subgroup.one_mem _⟩
    rintro ⟨b, rfl⟩
    rw [Subsingleton.elim b 1, map_one]
    exact Subgroup.one_mem _
  range_H m hm := absurd hm (by omega)
  range_P m hm := absurd hm (by omega)

end SphereZero

end HT.Witnesses.Topology.Homotopy.HomotopyGroup.Whitehead
