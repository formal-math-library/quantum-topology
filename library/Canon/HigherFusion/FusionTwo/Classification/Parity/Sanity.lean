import Canon.HigherFusion.FusionTwo.Classification.Parity

/-!
# Tests for the parity automorphism

* The parity is `-1` on the odd line and `1` on the even one, so it is not the identity unless
  the characteristic is two.
* Monoidal involutions are the monoidal natural transformations of the identity functor, in the
  sense of Mathlib, with square the identity.
* The identities form a monoidal involution; multiplication by `-1` is an involution that is not
  monoidal.
* On `ℤ/3`-graded vector spaces the sign `-1` on both non-trivial degrees fixes the unit and is
  no monoidal involution: compatibility with tensor products does not follow from that at the
  unit.
* The identities and the parity are the only monoidal involutions of super vector spaces, so
  these form a group of order two.
-/

namespace HigherFusion.ParitySanity

open CategoryTheory MonoidalCategory TensorCat

universe u

variable (k : Type u) [Field k]

/-- The super line of degree `g`. -/
abbrev line (g : Multiplicative (ZMod 2)) : (SuperVec k).1 :=
  VecG.single k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) g

theorem parity_app_mat (X : (SuperVec k).1) (x y : X.ι) :
    VecG.mat ((parity k).toIdInvolution.app X) x y =
      if x = y then (if (X.deg x).toAdd = 1 then -1 else 1) else 0 := by
  have h : ∀ a : ZMod 2, (VecG.zsign k a : k) = if a = 1 then -1 else 1 := by
    intro a
    rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
    · simp [VecG.zsign_zero]
    · simp [VecG.zsign_one]
  change (if x = y then paritySign k (X.deg x) else 0) = _
  simp only [paritySign, h]

theorem id_mat_self (X : (SuperVec k).1) (x : X.ι) : VecG.mat (𝟙 X) x x = 1 :=
  if_pos rfl

theorem parity_odd : (parity k).toIdInvolution.app (line k (Multiplicative.ofAdd 1)) =
    -𝟙 (line k (Multiplicative.ofAdd 1)) := by
  apply VecG.hom_ext
  intro i j
  obtain rfl : i = j := Subsingleton.elim (α := PUnit) _ _
  rw [parity_app_mat]
  refine Eq.trans ?_ (congrArg Neg.neg (id_mat_self k (line k (Multiplicative.ofAdd 1)) i)).symm
  exact (if_pos rfl).trans (if_pos rfl)

theorem parity_even : (parity k).toIdInvolution.app (line k 1) = 𝟙 (line k 1) := by
  apply VecG.hom_ext
  intro i j
  obtain rfl : i = j := Subsingleton.elim (α := PUnit) _ _
  rw [parity_app_mat]
  exact ((if_pos rfl).trans (if_neg (show ¬((0 : ZMod 2) = 1) by decide))).trans
    (id_mat_self k (line k 1) i).symm

theorem parity_ne_id (h2 : (2 : k) ≠ 0) :
    (parity k).toIdInvolution.app (line k (Multiplicative.ofAdd 1)) ≠
      𝟙 (line k (Multiplicative.ofAdd 1)) := by
  intro h
  rw [parity_odd] at h
  have hm := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) h
  have h1 := id_mat_self k (line k (Multiplicative.ofAdd 1)) PUnit.unit
  change -(VecG.mat (𝟙 (line k (Multiplicative.ofAdd 1))) PUnit.unit PUnit.unit) =
    VecG.mat (𝟙 (line k (Multiplicative.ofAdd 1))) PUnit.unit PUnit.unit at hm
  rw [h1] at hm
  exact h2 (by linear_combination (-1 : k) * hm)

/-- **Monoidal involutions are monoidal natural transformations**, in the sense of
`CategoryTheory.NatTrans.IsMonoidal`, of the identity functor with square the identity. -/
theorem exists_natIso_hom_eq_iff {E : Type*} [Category E] [MonoidalCategory E] (τ : 𝟭 E ⟶ 𝟭 E) :
    (∃ θ : MonoidalInvolution E, θ.natIso.hom = τ) ↔ NatTrans.IsMonoidal τ ∧ τ ≫ τ = 𝟙 _ := by
  refine ⟨?_, fun ⟨h, hs⟩ => ⟨⟨⟨fun X => τ.app X, fun f => τ.naturality f, fun X =>
    congrArg (fun σ : 𝟭 E ⟶ 𝟭 E => σ.app X) hs⟩, fun X Y => ?_, ?_⟩, rfl⟩⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨inferInstance, NatTrans.ext (funext fun X => θ.toIdInvolution.square X)⟩
  · simpa using h.tensor X Y
  · simpa using h.unit

/-- The identities, a monoidal involution of any monoidal category. -/
def idInvolution (E : Type*) [Category E] [MonoidalCategory E] : MonoidalInvolution E where
  toIdInvolution :=
    { app := fun X => 𝟙 X, naturality := fun _ => by simp, square := fun _ => by simp }
  tensor X Y := (MonoidalCategory.id_tensorHom_id X Y).symm
  unit := rfl

/-- Multiplication by `-1`, an involution of the identity functor. -/
def negInvolution : IdInvolution (SuperVec k).1 where
  app X := -𝟙 X
  naturality _ := by simp
  square _ := by simp

theorem negInvolution_not_monoidal (h2 : (2 : k) ≠ 0) (θ : MonoidalInvolution (SuperVec k).1) :
    θ.toIdInvolution ≠ negInvolution k := by
  intro h
  have hu := θ.unit
  rw [h] at hu
  have hm := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) hu
  change -(VecG.mat (𝟙 (𝟙_ (SuperVec k).1)) PUnit.unit PUnit.unit) =
    VecG.mat (𝟙 (𝟙_ (SuperVec k).1)) PUnit.unit PUnit.unit at hm
  rw [id_mat_self k (𝟙_ (SuperVec k).1) PUnit.unit] at hm
  exact h2 (by linear_combination (-1 : k) * hm)

/-- The matrix model of super vector spaces. -/
abbrev Model : Type 1 :=
  VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))

/-- The inclusion of a basis line. -/
def lineIncl (X : Model k) (x : X.ι) :
    VecG.single k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))
      (X.deg x) ⟶ X :=
  VecG.ofMat (Matrix.of fun _ y => if x = y then 1 else 0) (by
    intro _ y h
    have : x ≠ y := fun e => h (congrArg X.deg e)
    simp [this])

/-- A natural endomorphism of the identity is a scalar on each degree. -/
theorem natural_app_mat (a : ∀ X : Model k, X ⟶ X)
    (ha : ∀ {X Y : Model k} (f : X ⟶ Y), f ≫ a Y = a X ≫ f) (X : Model k) (x y : X.ι) :
    VecG.mat (a X) x y = if x = y then VecG.mat (a (VecG.single k
      (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (X.deg x)))
        PUnit.unit PUnit.unit else 0 := by
  have h := congrArg (fun f => VecG.mat f PUnit.unit y) (ha (lineIncl k X x))
  have h' := (VecG.mat_comp_apply _ _ _ _).symm.trans (h.trans (VecG.mat_comp_apply _ _ _ _))
  have hl : ∀ j, VecG.mat (lineIncl k X x) PUnit.unit j = if x = j then 1 else 0 := fun _ => rfl
  simp only [hl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
  refine h'.trans ((Finset.sum_eq_single PUnit.unit 
    (fun b _ hb => absurd (Subsingleton.elim _ _) hb)
    (fun hb => absurd (Finset.mem_univ _) hb)).trans ?_)
  rw [mul_ite, mul_one, mul_zero]

/-- The monoidal involutions of super vector spaces are the identity and the parity. -/
theorem eq_id_or_parity (θ : MonoidalInvolution (SuperVec k).1) :
    (∀ X, θ.toIdInvolution.app X = 𝟙 X) ∨
      ∀ X, θ.toIdInvolution.app X = (parity k).toIdInvolution.app X := by
  let c (g : Multiplicative (ZMod 2)) : k :=
    VecG.mat (θ.toIdInvolution.app (line k g)) PUnit.unit PUnit.unit
  have h1 : c 1 = 1 :=
    (congrArg (fun f : 𝟙_ (SuperVec k).1 ⟶ 𝟙_ (SuperVec k).1 =>
      VecG.mat f PUnit.unit PUnit.unit) θ.unit).trans
        (id_mat_self k (𝟙_ (SuperVec k).1) PUnit.unit)
  have hd : ∀ d : Multiplicative (ZMod 2), d = 1 ∨ d = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  have hsq : c (Multiplicative.ofAdd 1) * c (Multiplicative.ofAdd 1) = 1 := by
    have h := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit)
      (θ.toIdInvolution.square (line k (Multiplicative.ofAdd 1)))
    refine Eq.trans ?_ (h.trans (id_mat_self k (line k (Multiplicative.ofAdd 1)) PUnit.unit))
    exact ((VecG.mat_comp_apply _ _ _ _).trans (Finset.sum_eq_single PUnit.unit
      (fun b _ hb => absurd (Subsingleton.elim (α := PUnit) _ _) hb)
      (fun hb => absurd (Finset.mem_univ _) hb))).symm
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · refine Or.inl fun X => VecG.hom_ext fun x y => ?_
    refine (natural_app_mat k θ.toIdInvolution.app θ.toIdInvolution.naturality X x y).trans ?_
    split
    next e =>
      subst e
      rcases hd (X.deg x) with e | e <;> rw [e]
      · exact h1.trans (id_mat_self k X x).symm
      · exact h.trans (id_mat_self k X x).symm
    next e => exact (if_neg e).symm
  · refine Or.inr fun X => VecG.hom_ext fun x y => ?_
    refine (natural_app_mat k θ.toIdInvolution.app θ.toIdInvolution.naturality X x y).trans
      (Eq.trans ?_ (parity_app_mat k X x y).symm)
    split
    next e =>
      rcases hd (X.deg x) with e | e <;> rw [e]
      · exact h1.trans (if_neg (show ¬((0 : ZMod 2) = 1) by decide)).symm
      · exact h.trans (if_pos rfl).symm
    next e => rfl

/-- Signs constant on each degree of graded vector spaces, as an involution of the identity. -/
def degreeSigns {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ) (c : G → k)
    (hc : ∀ g, c g * c g = 1) : IdInvolution (VecG k ω) where
  app X := VecG.mono (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X) fun i => c (X.deg i)
  naturality {X Y} f := by
    apply VecG.hom_ext
    intro i j
    rw [VecG.mat_comp_mono, VecG.mat_mono_comp]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    by_cases h : X.deg i = Y.deg j
    · rw [h]; ring
    · simp [VecG.mat_eq_zero f h]
  square X := by
    rw [VecG.mono_comp_mono, VecG.id_eq_mono]
    exact VecG.mono_congr (fun _ => rfl) fun i => hc _

/-- An involution that is the identity at the unit but not monoidal: `-1` on both non-trivial
degrees of `ℤ/3`-graded vector spaces. -/
theorem exists_unit_fixed_not_monoidal (h2 : (2 : k) ≠ 0) :
    ∃ θ : IdInvolution (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) kˣ)),
      θ.app (𝟙_ _) = 𝟙 _ ∧
        ∀ φ : MonoidalInvolution
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) kˣ)),
          φ.toIdInvolution ≠ θ := by
  refine ⟨degreeSigns k _ (fun g => if g = 1 then 1 else -1) fun g => by split <;> ring, ?_,
    fun φ h => ?_⟩
  · dsimp only [degreeSigns]
    rw [VecG.id_eq_mono]
    exact VecG.mono_congr (fun _ => rfl) fun _ => if_pos rfl
  · let L := VecG.single k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) kˣ)
      (Multiplicative.ofAdd 1)
    have ht := φ.tensor L L
    rw [h] at ht
    dsimp only [degreeSigns] at ht
    rw [show (VecG.mono (Equiv.refl L.ι) (VecG.Obj.DegPreserving.refl L)
        (fun i => if L.deg i = 1 then (1 : k) else -1) ⊗ₘ
      VecG.mono (Equiv.refl L.ι) (VecG.Obj.DegPreserving.refl L)
        (fun i => if L.deg i = 1 then (1 : k) else -1)) = _ from
      VecG.tensorHom_mono_mono _ _ _ _ _ _] at ht
    have hm := congrArg (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) ht
    change (if (PUnit.unit.{1}, PUnit.unit.{1}) = (PUnit.unit, PUnit.unit) then
        (if Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 = 1 then (1 : k) else -1)
      else 0) = if (PUnit.unit.{1}, PUnit.unit.{1}) = (PUnit.unit, PUnit.unit) then
        (if Multiplicative.ofAdd (1 : ZMod 3) = 1 then (1 : k) else -1) *
          (if Multiplicative.ofAdd (1 : ZMod 3) = 1 then (1 : k) else -1) else 0 at hm
    rw [if_pos rfl, if_pos rfl,
      if_neg (show Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 ≠ 1 by decide),
      if_neg (show Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 by decide)] at hm
    refine h2 ?_
    linear_combination (-1 : k) * hm

end HigherFusion.ParitySanity
