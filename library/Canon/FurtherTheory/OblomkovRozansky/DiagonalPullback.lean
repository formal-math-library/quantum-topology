import Canon.FurtherTheory.OblomkovRozansky.DiagonalMorphism
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Restriction

/-!
# Pullback along closure maps

A closure map goes from a space with an action of `B^(ℓ+1)`, for the Borel subgroup `B`, to one
with an action of `B^(ℓ+2)`.  It is equivariant for the homomorphism that repeats the first copy of
`B` as the last one, for `ℓ = 0` the diagonal `B → B²`.  Factorizations pull back along it.

## Main definitions

* `FurtherTheory.DiagonalMorphism.pullbackObj`: the closure of a `B²`-equivariant factorization.
* `FurtherTheory.DiagonalMorphism.pullbackHomotopy`: the functor `cl^*` on the homotopy categories,
  for any number of copies.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.DiagonalMorphism

variable {n : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n 1} {S : BorelSpace G R₀ n 2}
  (φ : DiagonalMorphism S' S) {F : S.Point → ℂ} {F' : S'.Point → ℂ}
  (hF : ∀ z, F (φ.toFun z) = F' z)

/-- The pulled back total operator on a constant. -/
theorem totalOp_const (X : MixedFactorization S F) (v : X.carrier) :
    S'.totalOp (X.rep.comp φ.groupHom) X.sign (φ.pullField X.diff) (Forms.single ∅ fun _ => v) =
      mergeForms φ.toFun (X.total (Forms.single ∅ fun _ => v)) +
        φ.groupPart X.rep (Forms.single ∅ fun _ => v) := by
  rw [← φ.totalOp_mergeForms X.rational X.diff (const_mem_cochains v), mergeForms_single_empty]

include hF in
theorem totalOp_totalOp_const (X : MixedFactorization S F) (v : X.carrier) :
    S'.totalOp (X.rep.comp φ.groupHom) X.sign (φ.pullField X.diff)
        (S'.totalOp (X.rep.comp φ.groupHom) X.sign (φ.pullField X.diff)
          (Forms.single ∅ fun _ => v)) =
      S'.potentialMul F' (Forms.single ∅ fun _ => v) := by
  have hv := const_mem_cochains (S := S) v
  have hT := X.total_mem_cochains hv
  have hG : φ.groupPart X.rep (Forms.single ∅ fun _ => v) ∈ S'.cochains X.carrier := by
    rw [φ.groupPart_const X.rational]
    exact ceOn_mem_cochains (φ.isRationalRep_groupRep X.rational) (const_mem_cochains v)
  have e : S.potentialMul F (Forms.single ∅ fun _ => v) =
      Forms.single (∅ : Finset (Root n 2)) fun z => F z • v := by
    funext T z
    by_cases h : T = ∅ <;> simp [potentialMul, Forms.single, h]
  rw [φ.totalOp_const, totalOp_add (φ.isRationalRep_comp X.rational) (φ.mergeForms_mem hT) hG,
    φ.totalOp_mergeForms X.rational X.diff hT,
    φ.totalOp_groupPart X.sign_sign X.homogeneous X.rational, add_neg_cancel_right,
    show S.totalOp X.rep X.sign X.diff (X.total (Forms.single ∅ fun _ => v)) = _ from
      X.total_total _ hv, e, mergeForms_single_empty]
  funext T z
  by_cases h : T = ∅ <;> simp [potentialMul, Forms.single, h, hF]

/-- The pullback of a factorization along a closure map: the same representation, on which the group
of the source acts through the diagonal, and the differential at the image point.  The corrections,
forms in two copies of the unipotent radical, are restricted to its diagonal.  It is a factorization
of the pulled back function.

See more: oblomkov-rozansky-knot-homology-sheaves p.98
See more: oblomkov-rozansky-knot-homology-sheaves p.18; the pullback along `j_e`
Convention: the closure `cl^*(𝒞)` of a `B²`-equivariant factorization, as `𝒞` (p.98) and `C̄` (p.18) are; the group is restricted to the diagonal `B`; the case `ℓ = 2`, that of `j_e` (p.18), in which a braid is closed up as a single factorization of `𝒳_2`; any spaces with these actions. -/
def pullbackObj (X : MixedFactorization S F) : MixedFactorization S' F' where
  carrier := X.carrier
  rep := X.rep.comp φ.groupHom
  rational := φ.isRationalRep_comp X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep h w := X.sign_rep _ w
  diff := φ.pullField X.diff
  homogeneous := φ.isHomogeneous_pullField X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hrep, hsign, hd⟩ := X.filtered
    refine ⟨N, Φ, h0, hN, ha, fun k h w hw => hrep k _ w hw, hsign, fun T hT z k w hw => ?_⟩
    rw [pullField_apply]
    refine Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _ (hd _ (fun h => hT ?_) _ k w hw)
    have := card_splitRoots (Finset.mem_powerset.1 hA)
    rw [h, Finset.card_empty] at this
    exact Finset.card_eq_zero.1 this.symm
  total_total := EquivariantFactorization.total_total_of_const (φ.isRationalRep_comp X.rational)
    X.sign_sign (φ.isHomogeneous_pullField X.homogeneous).regular
    (φ.isHomogeneous_pullField X.homogeneous).parity (φ.totalOp_totalOp_const hF X)

variable {X Y Z : MixedFactorization S F}

theorem act_const (f : S.Field X.carrier Y.carrier) (v : X.carrier) :
    S'.act X.sign Y.sign (φ.pullField f) (Forms.single ∅ fun _ => v) =
      mergeForms φ.toFun (S.act X.sign Y.sign f (Forms.single ∅ fun _ => v)) := by
  rw [← φ.act_mergeForms, mergeForms_single_empty]

/-- A field of degree `p` supercommutes with the total operators, pulled back, as it does before. -/
theorem act_totalOp_const {p : ℤ} {f : S.Field X.carrier Y.carrier}
    (hf : S.IsHomogeneous X.rep X.sign Y.rep Y.sign p f) (v : X.carrier) :
    S'.act X.sign Y.sign (φ.pullField f)
        (S'.totalOp (X.rep.comp φ.groupHom) X.sign (φ.pullField X.diff)
          (Forms.single ∅ fun _ => v)) -
      (-1 : ℂ) ^ p • S'.totalOp (Y.rep.comp φ.groupHom) Y.sign (φ.pullField Y.diff)
        (S'.act X.sign Y.sign (φ.pullField f) (Forms.single ∅ fun _ => v)) =
      mergeForms φ.toFun (S.act X.sign Y.sign f (X.total (Forms.single ∅ fun _ => v)) -
        (-1 : ℂ) ^ p • Y.total (S.act X.sign Y.sign f (Forms.single ∅ fun _ => v))) := by
  have hv := const_mem_cochains (S := S) v
  have hfv := act_mem_cochains (σ := X.sign) (σ' := Y.sign) hf.regular hv
  rw [φ.totalOp_const, act_add, φ.act_mergeForms, φ.act_groupPart X.sign_sign hf X.rational hv,
    φ.act_const, φ.totalOp_mergeForms Y.rational Y.diff hfv, smul_add, add_sub_add_right_eq_sub,
    map_sub, _root_.map_smul]

/-- The pullback of a map. -/
def pullbackMap (f : X ⟶ Y) : φ.pullbackObj hF X ⟶ φ.pullbackObj hF Y where
  field := φ.pullField f.field
  homogeneous := φ.isHomogeneous_pullField f.homogeneous
  comm := EquivariantFactorization.comm_of_const (φ.isRationalRep_comp X.rational)
    (φ.isRationalRep_comp Y.rational) X.sign_sign Y.sign_sign
    (φ.isHomogeneous_pullField f.homogeneous).regular
    (φ.isHomogeneous_pullField f.homogeneous).parity
    (φ.isHomogeneous_pullField X.homogeneous).parity
    (φ.isHomogeneous_pullField Y.homogeneous).parity fun (v : X.carrier) => by
      have e := φ.act_totalOp_const f.homogeneous v
      rw [zpow_zero, one_smul, one_smul, f.comm _ (const_mem_cochains v), sub_self, map_zero] at e
      exact sub_eq_zero.1 e

/-- Pullback, as a functor. -/
def pullback : MixedFactorization S F ⥤ MixedFactorization S' F' where
  obj := φ.pullbackObj hF
  map := φ.pullbackMap hF
  map_id _ := EquivariantFactorization.Hom.ext (mergeForms_single_empty _ _)
  map_comp f g := EquivariantFactorization.Hom.ext (mergeForms_mul _ _ _ g.field f.field)

/-- A homotopy pulls back to a homotopy. -/
theorem act_sub_pullback {f g : X ⟶ Y} {k : S.Field X.carrier Y.carrier}
    (hk : S.IsHomogeneous X.rep X.sign Y.rep Y.sign (-1) k)
    (e : ∀ m ∈ S.cochains X.carrier, S.act X.sign Y.sign (f.field - g.field) m =
      Y.total (S.act X.sign Y.sign k m) + S.act X.sign Y.sign k (X.total m))
    {m : Finset (Root n 1) → S'.Point → X.carrier} (hm : m ∈ S'.cochains X.carrier) :
    S'.act X.sign Y.sign (φ.pullField f.field - φ.pullField g.field) m =
      S'.totalOp (Y.rep.comp φ.groupHom) Y.sign (φ.pullField Y.diff)
          (S'.act X.sign Y.sign (φ.pullField k) m) +
        S'.act X.sign Y.sign (φ.pullField k)
          (S'.totalOp (X.rep.comp φ.groupHom) X.sign (φ.pullField X.diff) m) := by
  have hsub : φ.pullField f.field - φ.pullField g.field = φ.pullField (f.field - g.field) :=
    (map_sub _ _ _).symm
  have hh := φ.isHomogeneous_pullField hk
  have hfg := φ.isHomogeneous_pullField (f.homogeneous.add g.homogeneous.neg)
  rw [← sub_eq_add_neg] at hfg
  rw [hsub]
  refine EquivariantFactorization.homotopy_of_const (φ.isRationalRep_comp X.rational)
    (φ.isRationalRep_comp Y.rational) X.sign_sign Y.sign_sign hfg.parity hh.regular hh.parity
    (φ.isHomogeneous_pullField X.homogeneous).parity
    (φ.isHomogeneous_pullField Y.homogeneous).parity (fun v => ?_) m hm
  have h := φ.act_totalOp_const hk v
  rw [zpow_neg_one, inv_neg_one, neg_smul, neg_smul, one_smul, one_smul, sub_neg_eq_add,
    sub_neg_eq_add, add_comm (S.act _ _ _ _), ← e _ (const_mem_cochains v)] at h
  rw [φ.act_const, ← h, add_comm]

/-- Homotopic maps have homotopic pullbacks. -/
theorem homotopic_pullback {f g : X ⟶ Y} (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (φ.pullbackMap hF f) (φ.pullbackMap hF g) := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨φ.pullField k, φ.isHomogeneous_pullField hk, fun m hm => φ.act_sub_pullback hk e hm⟩

end FurtherTheory.DiagonalMorphism

namespace FurtherTheory

/-- The map of copies that gives the homomorphism `id × Δ_{1,ℓ+2} : B^(ℓ+1) → B^(ℓ+2)`, which
repeats the first copy as the last one. -/
def closingCopies (ℓ : ℕ) : Fin (ℓ + 2) → Fin (ℓ + 1) :=
  Fin.snoc id 0

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n (ℓ + 2)}

/-- The pullback `cl^*` along a closure map `φ`, on the homotopy categories, for any number of
copies.  On the target of `φ` the group `B^(ℓ+1)` acts through the homomorphism `id × Δ_{1,ℓ+2}` to
`B^(ℓ+2)`, and every factorization that is equivariant for this action pulls back.  One that is
equivariant for `B^(ℓ+2)` becomes such by `EquivariantHomotopyCategory.restrictGroup`.

See more: oblomkov-rozansky-knot-homology-sheaves p.98
See more: oblomkov-rozansky-knot-homology-sheaves p.18; the pullback along `j_e`
Convention: the `ℓ` of p.98 is `ℓ + 2`; any spaces with these actions, and any functions that `φ` carries to each other, as `W` to `0`. -/
def DiagonalMorphism.pullbackHomotopy (φ : Morphism S' (S.restrictGroup (closingCopies ℓ)))
    {F : S.Point → ℂ} {F' : S'.Point → ℂ} (hF : ∀ z, F (φ.toFun z) = F' z) :
    LargeHomotopyCategory (S.restrictGroup (closingCopies ℓ)) F (split := false) ⥤
      LargeHomotopyCategory S' F' (split := false) :=
  φ.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq hF

end FurtherTheory
