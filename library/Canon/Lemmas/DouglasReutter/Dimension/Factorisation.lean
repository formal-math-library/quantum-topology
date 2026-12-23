/-
Factorisations of 1-morphisms out of a tensor product through simple objects.
-/
import Canon.Lemmas.DouglasReutter.Dimension.FactorisationTrace
import Canon.Lemmas.DouglasReutter.Dimension.FactorisationWeight
import Canon.Lemmas.DouglasReutter.Moves.Contraction

/-!
# Factorisations through simple objects

In a prefusion 2-category with a pivotal structure in characteristic zero every 1-morphism
`f : A □ D ⟶ E` is resolved by its factorisations `(h □ D) ≫ g` through simple objects `C`, with
`h : A ⟶ C` and `g : C □ D ⟶ E` simple: their weights are `dim g * dim h / d(C)`.  This is the
bent form of Lemma B.7 of Douglas and Reutter.  It rests on the bent form of Lemma B.6: the loops
of the simple 1-morphisms out of `A`, weighted by `dim h / d(C)`, sum to the identity of `𝟙 A`.

## Main results

* `DouglasReutter.Moves.sum_smul_rightTrace_id_dual`: the loops sum to the identity.
* `DouglasReutter.Moves.sum_smul_homBasis_comp_homDual`: the factorisations sum to the identity.
* `DouglasReutter.Moves.sum_contraction_comp`,
  `DouglasReutter.Moves.sum_contraction_backTrace`: the same under a linear form and as traces.
-/

universe w' w v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B]

/-- An endomorphism of the identity of an object that is equivalent to a direct sum is the
identity as soon as it whiskers to identities on the 1-morphisms to the summands. -/
theorem eq_id_of_isDirectSum {A S : B} {n : ℕ} {Y : Fin n → B} (hS : IsDirectSum Y S)
    (hAS : Equivalent B A S) (ω : 𝟙 A ⟶ 𝟙 A)
    (hω : ∀ i (q : A ⟶ Y i), (λ_ q).inv ≫ ω ▷ q ≫ (λ_ q).hom = 𝟙 q) : ω = 𝟙 (𝟙 A) := by
  obtain ⟨inc, pr, -, -, c, ⟨hc⟩, ⟨e⟩⟩ := hS
  obtain ⟨a, b, ⟨η⟩, -⟩ := hAS
  let Q := fun {Z : B} (u : A ⟶ Z) => (λ_ u).inv ≫ ω ▷ u ≫ (λ_ u).hom
  have nat : ∀ {Z : B} {u v : A ⟶ Z} (α : u ⟶ v), Q u ≫ α = α ≫ Q v := fun {Z u v} α => by
    calc
      _ = 𝟙 u ⊗≫ (ω ▷ u ≫ 𝟙 A ◁ α) ⊗≫ 𝟙 v := by simp only [Q]; bicategory
      _ = 𝟙 u ⊗≫ (𝟙 A ◁ α ≫ ω ▷ v) ⊗≫ 𝟙 v := by rw [whisker_exchange]
      _ = _ := by simp only [Q]; bicategory
  have comp : ∀ {Z W : B} (u : A ⟶ Z) (v : Z ⟶ W), Q (u ≫ v) = Q u ▷ v := fun u v => by
    simp only [Q]
    bicategory
  have iso : ∀ {Z : B} {u v : A ⟶ Z} (ε : u ≅ v), Q u = 𝟙 u → Q v = 𝟙 v := fun ε hu => by
    rw [← cancel_epi ε.hom, ← nat ε.hom, hu]
    simp
  have hterm : ∀ i, Q (a ≫ pr i ≫ inc i) = 𝟙 _ := fun i => by
    refine iso (α_ a (pr i) (inc i)) ?_
    rw [comp, show Q (a ≫ pr i) = 𝟙 _ from hω i _, id_whiskerRight]
  have hpt : Q (a ≫ c.pt) = 𝟙 _ := by
    have htot : ∑ i, a ◁ (c.π i ≫ c.ι i) = 𝟙 (a ≫ c.pt) :=
      (map_sum (AddMonoidHom.mk' (fun x : c.pt ⟶ c.pt => a ◁ x)
        (fun x y => IsLocallyAdditive.whiskerLeft_add a x y)) _ _).symm.trans
        ((congrArg (a ◁ ·) (IsBilimit.total hc)).trans (whiskerLeft_id _ _))
    rw [← Category.comp_id (Q (a ≫ c.pt)), ← htot, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [whiskerLeft_comp, ← Category.assoc, nat, hterm, Category.comp_id]
  have ha : Q a = 𝟙 a := iso (whiskerLeftIso a e ≪≫ ρ_ a) hpt
  have hA : Q (𝟙 A) = 𝟙 _ := iso η.symm (by rw [comp, ha, id_whiskerRight])
  calc ω = Q (𝟙 A) := by simp only [Q]; bicategory
    _ = _ := hA

end CategoryTheory.Bicategory

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] [CharZero k] (h : M.IsPrefusion k)
  {P : M.PlanarPivotal} (S : Pivotal P) {A : B} (O : ObjectFamily B)
  (R : ∀ i, HomFamily A (O.obj i))

/-- **The loops of the simple 1-morphisms out of an object**, weighted by `dim h / d(C)`, sum to
the identity: the bent form of Lemma B.6. -/
theorem sum_smul_rightTrace_id_dual :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ •
        ∑ j, h.dim S ((R i).hom j) • P.rightTrace (𝟙 (P.dual ((R i).hom j))) = 𝟙 (𝟙 A) := by
  have := h.locallyLinear
  have := h.isPresemisimple.isLocallySemisimple
  have := h.isPresemisimple.1.locallyPointed
  obtain ⟨n, Y, A', hY, hS, hAS⟩ := h.isPresemisimple.2.2.1 A
  refine eq_id_of_isDirectSum hS hAS _ fun m q => ?_
  have hYm := (hY m).isSimple
  have hfam : ∀ i, Nonempty (HomFamily (O.obj i) (Y m)) := fun i =>
    nonempty_homFamily h _ _
  let G := fun i => (hfam i).some
  rw [← sub_eq_zero]
  refine h.eq_zero_of_tracePairing_left S q q _ fun φ => ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  let W : (𝟙 A ⟶ 𝟙 A) →ₗ[k] (q ⟶ q) :=
    { toFun := fun x => (λ_ q).inv ≫ x ▷ q ≫ (λ_ q).hom
      map_add' := fun x y => by
        simp [LocallyLinear.add_whiskerRight (k := k)]
      map_smul' := fun r x => by
        simp [LocallyLinear.smul_whiskerRight] }
  let T := (h.tracePairing S q q).flip φ
  have hW : ∀ i j, T (W (P.rightTrace (𝟙 (P.dual ((R i).hom j))))) = ∑ l, h.dim S ((G i).hom l) *
      LinearMap.trace k _ (Linear.leftComp k ((R i).hom j ≫ (G i).hom l) φ) := fun i j => by
    change h.tracePairing S q q ((λ_ q).inv ≫ _ ▷ q ≫ (λ_ q).hom) φ = _
    rw [← sum_dim_smul_homBasis_comp_homDual h S ((R i).hom j) q (G i), map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply,
      ← contraction_backTrace_comp h S φ]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => rfl)
  change T (W _) = T (𝟙 q)
  simp only [map_sum, map_smul, smul_eq_mul, hW]
  change _ = h.endUnitEquiv (S.backTrace (φ ≫ 𝟙 q))
  rw [Category.comp_id]
  have hg : ∀ i l, h.objDim S (Y m) * ∑ j, h.dim S ((R i).hom j) *
      LinearMap.trace k _ (Linear.leftComp k ((R i).hom j ≫ (G i).hom l) φ) =
      h.dim S (P.dual ((G i).hom l)) * h.endUnitEquiv (S.backTrace φ) := fun i l => by
    simp only [trace_leftComp_comp' h (P := P) ((G i).hom l) φ]
    rw [sum_dim_mul_trace_leftComp h S (R i), objDim_mul_backTrace_whiskerRight h S hYm]
  refine mul_left_cancel₀ (h.objDim_ne_zero S hYm) ?_
  conv_rhs => rw [← sum_dim_mul_dim_dual h S O hYm G, Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    _ = (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ * h.dim S ((G i).hom l) * (h.objDim S (Y m) *
          ∑ j, h.dim S ((R i).hom j) *
            LinearMap.trace k _ (Linear.leftComp k ((R i).hom j ≫ (G i).hom l) φ)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hg]; ring

variable {D E : B} (G : ∀ i, HomFamily (M.tensorObj (O.obj i) D) E)
  (f : M.tensorObj A D ⟶ E)

/-- **The factorisations sum to the identity**: the bent form of Lemma B.7. -/
theorem sum_smul_homBasis_comp_homDual :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ •
      ∑ j, h.dim S ((R i).hom j) • ∑ l, h.dim S ((G i).hom l) •
        ∑ m, homBasis h f ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) m ≫
          homDual h S f ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l) m = 𝟙 f := by
  have := h.locallyLinear
  let W : (𝟙 A ⟶ 𝟙 A) →ₗ[k] (f ⟶ f) :=
    { toFun := fun x => (λ_ f).inv ≫ (eqToHom (M.tensorRight_id D A).symm ≫
        (M.tensorRight D).map x ≫ eqToHom (M.tensorRight_id D A)) ▷ f ≫ (λ_ f).hom
      map_add' := fun x y => by
        simp [h.tensorRight_map_add, LocallyLinear.add_whiskerRight (k := k)]
      map_smul' := fun r x => by
        simp [h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight] }
  have hW : ∀ {X : B} (p : A ⟶ X), W (P.rightTrace (𝟙 (P.dual p))) =
      (λ_ f).inv ≫ P.rightTrace (𝟙 (P.dual ((M.tensorRight D).obj p))) ▷ f ≫ (λ_ f).hom :=
    fun p => by
      rw [P.rightTrace_id_congr (P.dual_tensorRight D p),
        show 𝟙 ((M.tensorRight D).obj (P.dual p)) = (M.tensorRight D).map (𝟙 (P.dual p)) from
          ((M.tensorRight D).map_id _).symm, P.rightTrace_tensorRight]
      rfl
  simp only [fun i j => sum_dim_smul_homBasis_comp_homDual h S
    ((M.tensorRight D).obj ((R i).hom j)) f (G i), ← hW, ← map_smul, ← map_sum,
    sum_smul_rightTrace_id_dual h S O R]
  simp [W]

/-- A linear form on the factorisations, contracted and weighted, is its value at the identity. -/
theorem sum_contraction_comp (F : (f ⟶ f) →ₗ[k] k) :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ *
      ∑ j, h.dim S ((R i).hom j) * ∑ l, h.dim S ((G i).hom l) *
        contraction h S f ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l)
          (fun a b => F (a ≫ b)) = F (𝟙 f) := by
  conv_rhs => rw [← sum_smul_homBasis_comp_homDual h S O R G f]
  simp only [map_sum, map_smul, smul_eq_mul, contraction]

/-- The weighted traces over the factorisations give the trace. -/
theorem sum_contraction_backTrace (φ : f ⟶ f) :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ *
      ∑ j, h.dim S ((R i).hom j) * ∑ l, h.dim S ((G i).hom l) *
        contraction h S f ((M.tensorRight D).obj ((R i).hom j) ≫ (G i).hom l)
          (fun a b => h.endUnitEquiv (S.backTrace (φ ≫ a ≫ b))) =
      h.endUnitEquiv (S.backTrace φ) :=
  (sum_contraction_comp h S O R G f ((h.tracePairing S f f).flip φ)).trans (by
    change h.endUnitEquiv (S.backTrace (φ ≫ 𝟙 f)) = _
    rw [Category.comp_id])

end DouglasReutter.Moves
