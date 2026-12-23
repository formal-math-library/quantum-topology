/-
The symmetry of the Alexander polynomial of a closed 3-manifold.
-/
import Canon.Bridge.Proofs.Lescop.BurauCofactor
import Canon.Bridge.Proofs.Lescop.KernelPresentation
import Canon.Bridge.Proofs.Lescop.SurgeryGroupOrder
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Lescop.CycleRowsClosed
import Canon.Lemmas.Lescop.CycleRowsLine
import Canon.Lemmas.Manifold3.FreeFirstHomology

/-!
# The Alexander polynomial of a closed 3-manifold is symmetric

Squier's form makes the principal minor of a coloured Burau matrix symmetric when the colours come
back, and so the Alexander polynomial of a closed oriented 3-manifold with first Betti number at
least two, read on a closed braid that presents it, is unchanged up to units when all elements of
the group are inverted.

## Main results

* `Lescop.associated_adjugate_neg`: the symmetry of the cofactor of the Artin relators.
* `Lescop.associated_mapDomain_neg_of_two_le_finrank`: the symmetry of the Alexander polynomial.
-/

noncomputable section

open AddMonoidAlgebra Canon Canon.BraidWord
open scoped Manifold Matrix

namespace Lescop

variable {A : Type*} [AddCommGroup A] {m : ℕ}

/-- The last cofactor of the Burau matrix less one is the minor up to sign. -/
theorem associated_adjugate_sub_one_burauMinor {R : Type*} [CommRing R] (w : BraidWord (m + 1))
    (T : Fin (m + 1) → Rˣ) :
    Associated ((burauMatrix w T - 1).adjugate (Fin.last m) (Fin.last m)) (burauMinor w T) := by
  rw [← det_castSucc_eq_adjugate, burauMinor, ← neg_sub (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R),
    show (-(1 - burauMatrix w T)).submatrix Fin.castSucc Fin.castSucc =
      -((1 - burauMatrix w T).submatrix Fin.castSucc Fin.castSucc) from rfl, Matrix.det_neg]
  exact associated_unit_mul_left _ _ ((isUnit_one.neg).pow _)

/-- **The symmetry of the cofactor.**  When colours other than zero come back, the last cofactor
of the free differentials of the Artin relators is unchanged up to a unit by changing the sign of
all colours. -/
theorem associated_adjugate_neg [IsDomain (AddMonoidAlgebra ℤ A)] (w : BraidWord (m + 1))
    {z : Fin (m + 1) → A} (hz : labelThrough w z = z) (hne : ∀ p, z p ≠ 0) :
    Associated
      ((Alexander.multiMatrix (_root_.Braid.artinRelator w)
        (FreeGroup.lift fun q => Multiplicative.ofAdd (-z q))).adjugate (Fin.last m) (Fin.last m))
      ((Alexander.multiMatrix (_root_.Braid.artinRelator w)
        (FreeGroup.lift fun q => Multiplicative.ofAdd (z q))).adjugate
          (Fin.last m) (Fin.last m)) := by
  have key : ∀ y : Fin (m + 1) → A, labelThrough w y = y →
      Associated (burauMinor w fun p => Burau.monomialUnit (Multiplicative.ofAdd (y p)))
        ((Alexander.multiMatrix (_root_.Braid.artinRelator w)
          (FreeGroup.lift fun q => Multiplicative.ofAdd (-y q))).adjugate
            (Fin.last m) (Fin.last m)) := fun y hy => by
    obtain ⟨κ, h⟩ := exists_adjugate_sub_one_eq w hy
    refine (associated_adjugate_sub_one_burauMinor w _).symm.trans ?_
    rw [h, zsmul_eq_mul]
    exact (associated_unit_mul_left _ _ ((((isUnit_one.neg).pow _).map
      (Int.castRingHom (AddMonoidAlgebra ℤ A))))).trans
        (associated_unit_mul_left _ _ (Burau.isUnit_single_one κ))
  have hneg : labelThrough w (fun p => -z p) = fun p => -z p := by
    rw [labelThrough_eq_comp_toPerm] at hz ⊢
    exact funext fun p => congrArg Neg.neg (congrFun hz p)
  set T := fun p => Burau.monomialUnit (Multiplicative.ofAdd (z p)) with hT
  have hT' : labelThrough w T = T := by
    rw [labelThrough_eq_comp_toPerm] at hz ⊢
    exact funext fun p => congrArg (fun a => Burau.monomialUnit (Multiplicative.ofAdd a))
      (congrFun hz p)
  have hinv : (fun p => (T p)⁻¹) =
      fun p => Burau.monomialUnit (Multiplicative.ofAdd (-z p)) := funext fun p => Units.ext <| by
    simp [hT, Burau.monomialUnit_inv_val, Burau.monomialUnit_val]
  have hT1 : ∀ p, (T p : AddMonoidAlgebra ℤ A) ≠ 1 := fun p e => hne p <| by
    rw [hT, Burau.monomialUnit_val, AddMonoidAlgebra.one_def] at e
    simpa using single_left_injective one_ne_zero e
  have h := burauMinor_inv hT' hT1
  rw [hinv] at h
  have h' := key (fun p => -z p) hneg
  simp only [neg_neg] at h'
  refine (key z hz).symm.trans (Associated.trans ?_ h')
  refine ((associated_mul_unit_left _ _ (Units.isUnit (crossingProduct w T))).symm.trans ?_).symm
  rw [h]
  refine associated_unit_mul_left _ _ (((isUnit_one.neg).pow _).mul ?_)
  exact ⟨∏ s ∈ Finset.univ.erase (Fin.last m), T s, Units.coe_prod _ _⟩

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] (x₀ : M.carrier)
  {D : AddMonoidAlgebra ℤ (Manifold3.FreeFirstHomology M.carrier x₀)}

/-- **The Alexander polynomial of a closed oriented 3-manifold with first Betti number at least two
is symmetric**: inverting all elements of the group changes it by a unit only. -/
theorem associated_mapDomain_neg_of_two_le_finrank
    (hD : Manifold3.IsAlexanderPolynomial x₀ D)
    (hb : 2 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) :
    Associated
      (mapDomain (AddEquiv.neg (Manifold3.FreeFirstHomology M.carrier x₀)) D) D := by
  classical
  obtain ⟨k, L, hL, hE⟩ :=
    exists_isSurgery_linkingMatrix_mulVec_one_eq_zero M x₀ (le_of_lt hb)
  obtain ⟨N, w, L₀, v, hv, g, f, π, ψ, hiso, hlab, hw, hlast, hπ, hker, hψ, hrk⟩ :=
    exists_surgeryGroup hL x₀ hE
  have hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i' := fun i i' h => by
    rw [← hw.label_slot i, hw.label_eq_of_sameCycle h, hw.label_slot i']
  have hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p :=
    fun p => ⟨g p, hw.sameCycle_slot p⟩
  have : Group.FG (FundamentalGroup M.carrier x₀) := Group.fg_of_surjective hπ
  obtain ⟨_, _⟩ := Manifold3.free_finite_freeFirstHomology (X := M.carrier) (x₀ := x₀)
  let H := Manifold3.FreeFirstHomology M.carrier x₀
  let e := (Module.finBasis ℤ H).equivFun.symm.toAddEquiv
  have : IsDomain (AddMonoidAlgebra ℤ H) :=
    (AddMonoidAlgebra.mapDomainRingEquiv ℤ e).symm.toMulEquiv.isDomain _
  set χ := (Manifold3.deckClass M.carrier x₀).comp π with hχ
  have hχr : ∀ p, χ (Braid.artinRelator w p) = 1 := fun p => by
    rw [hχ, MonoidHom.comp_apply, show π (Braid.artinRelator w p) = 1 from
      MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure ⟨Sum.inl p, rfl⟩), map_one]
  let z : Fin (N + 1) → H := fun p => (χ (FreeGroup.of p)).toAdd
  have hzσ : ∀ p, z (Braid.strandPerm w p) = z p := fun p =>
    congrArg Multiplicative.toAdd (apply_strandPerm hχr p)
  have hz : labelThrough w z = z := by
    rw [labelThrough_eq_comp_toPerm]
    funext p
    have h := hzσ (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) p)
    rw [← Braid.track_perm_eq_strandPerm] at h
    simpa [track] using h.symm
  have hne : ∀ p, z p ≠ 0 := fun p h0 => by
    have h := hψ p
    rw [show (Manifold3.deckClass M.carrier x₀ (π (FreeGroup.of p))).toAdd = 0 from h0,
      map_zero] at h
    omega
  have hlift : χ = FreeGroup.lift fun q => Multiplicative.ofAdd (z q) :=
    FreeGroup.ext_hom _ _ fun q => by rw [FreeGroup.lift_apply_of]; rfl
  set ν := mapDomainRingHom ℤ (negAddMonoidHom (α := H))
  have hνs : ∀ a : H, ν (single a 1) = single (-a) 1 := fun a => by
    simp [ν]
  -- the cofactor is symmetric
  set a := (Alexander.multiMatrix (Braid.artinRelator w) χ).adjugate (Fin.last N) (Fin.last N)
    with ha
  have hνa : Associated (ν a) a := by
    have h1 : ν a = (Alexander.multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun q => Multiplicative.ofAdd (-z q))).adjugate
          (Fin.last N) (Fin.last N) := by
      rw [show (FreeGroup.lift fun q => Multiplicative.ofAdd (-z q)) =
          (AddMonoidHom.toMultiplicative (negAddMonoidHom (α := H))).comp χ from
        FreeGroup.ext_hom _ _ fun q => by rw [FreeGroup.lift_apply_of]; rfl,
        ← Alexander.map_multiMatrix_mapDomain]
      exact congrFun (congrFun (ν.map_adjugate _) _) _
    rw [h1, ha, hlift]
    exact associated_adjugate_neg w hz hne
  have h := associated_order_mul_eq_adjugate_of_two_le_finrank hb hf hall hπ hker
    Manifold3.deckClass_surjective hD
  -- the factors are symmetric and not zero
  have hfac : ∀ c : H, Associated (ν (1 - single c 1)) (1 - single c 1) := fun c => by
    rw [map_sub, map_one, hνs]
    refine ⟨-(Burau.monomialUnit (Multiplicative.ofAdd c)), ?_⟩
    rw [Units.val_neg, Burau.monomialUnit_val, toAdd_ofAdd, sub_mul, one_mul, mul_neg,
      single_mul_single, neg_add_cancel, one_mul, ← one_def]
    abel
  have hfac' : ∀ c : H, Associated (ν (single c 1 - 1)) (single c 1 - 1) := fun c => by
    rw [← neg_sub (1 : AddMonoidAlgebra ℤ H), map_neg]
    exact (hfac c).neg_left.neg_right
  have h0 : ∀ p, (1 - single (z p) 1 : AddMonoidAlgebra ℤ H) ≠ 0 := fun p e => hne p <| by
    rw [sub_eq_zero, AddMonoidAlgebra.one_def] at e
    exact (single_left_injective one_ne_zero e).symm
  have h' := h.map ν
  rw [map_mul, map_mul, map_prod] at h'
  have hC : Associated (∏ i, ν (1 - single (z (f i)) 1)) (∏ i, (1 - single (z (f i)) 1)) :=
    Associated.prod _ _ _ fun i _ => hfac _
  have hmain := ((((hC.mul_right (ν D)).mul_mul (hfac' (z (Fin.last N)))).symm.trans h').trans
    hνa).trans h.symm
  refine Associated.of_mul_left (Associated.of_mul_right hmain (Associated.refl _) ?_)
    (Associated.refl _) (Finset.prod_ne_zero_iff.2 fun i _ => h0 _)
  intro e
  exact h0 (Fin.last N) (by rw [← neg_sub, e, neg_zero])

end Lescop
