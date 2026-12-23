/-
The based complex of the circle times a convex disc with round holes.
-/
import Canon.Lemmas.CWComplex.PieceGluing
import Canon.Lemmas.CWComplex.TorusPiece
import Canon.Lemmas.Convex.PlanarRing
import Canon.Lemmas.Kirby.CableSpace.Monodromy
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The circle times a disc with holes as a piece of a gluing

Let `q : F → A` be a covering with commutative group `G`, where `A` is the product of the circle
with a compact convex set of the plane less `a` round holes on the real axis, and let `z` be the
monodromy of the circle.  A based free complex over `ℤ[G]` computes the chains of `F`, and after
a homomorphism `φ` to a field with `φ z ≠ 1` its torsion is up to sign `(φ z - 1) ^ (a - 1)`: for
no hole `A` is a solid torus, for one hole the product of the torus with an interval, and a
vertical strip cuts off one hole from the others.

## Main results

* `Topology.RelCWComplex.exists_holedDiscPiece`.
-/

open CategoryTheory Set Metric Topology

universe u

namespace Topology.RelCWComplex

variable {A : Type u} [TopologicalSpace A] {X : Set ℂ}

/-- Over a part of the disc the product restricts to a product. -/
theorem exists_homeomorph_preimage_prod (e : A ≃ₜ UnitAddCircle × ↥X) {Y : Set ℂ} (hY : Y ⊆ X) :
    ∃ e' : ↥{x | ((e x).2 : ℂ) ∈ Y} ≃ₜ UnitAddCircle × ↥Y,
      ∀ x, (e' x).1 = (e x.1).1 ∧ ((e' x).2 : ℂ) = (e x.1).2 :=
  ⟨{ toFun := fun x => ((e x.1).1, ⟨(e x.1).2, x.2⟩)
     invFun := fun p => ⟨e.symm (p.1, ⟨p.2, hY p.2.2⟩), by simp⟩
     left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
     right_inv := fun p => by simp
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop }, fun x => ⟨rfl, rfl⟩⟩

variable {F G : Type u} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {q : F → A}

/-- **The piece of a disc with holes.**  The circle times a compact convex set less `a` discs on
the real axis: the monodromy `z` of every circle, a based free complex computing the chains, and
its torsion `± (φ z - 1) ^ (a - 1)`. -/
theorem exists_holedDiscPiece (hq : IsQuotientCoveringMap q G) {a : ℕ} {K : Set ℂ}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hne : K.Nonempty) {c : Fin a → ℝ} {r : ℝ}
    (hr : 0 < r) (hin : ∀ j, closedBall (c j : ℂ) r ⊆ interior K)
    (hsep : ∀ i j, i < j → c i + 2 * r < c j)
    (e : A ≃ₜ UnitAddCircle × ↥(K \ ⋃ j, ball (c j : ℂ) r)) :
    ∃ z : G, (∀ h, ∃ Λ : C(ℝ, F), (∀ x : ℝ, e (q (Λ x)) = ((x : UnitAddCircle), h)) ∧
        ∀ x, Λ (x + 1) = z • Λ x) ∧
      ∃ (N : ℕ → ℕ) (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (P.X n))
        (g : P ⟶ equivariantSingularComplex ℤ F G),
        ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g ∧
        (∀ i, a + 1 < i → N i = 0) ∧
        ∀ {K' : Type u} [Field K'] (φ : MonoidAlgebra ℤ G →+* K'),
          φ (MonoidAlgebra.of ℤ G z) ≠ 1 →
          ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ P)
              (fun n => ExtendScalars.basis φ (b n)) =
            ((ε : ℤ) : K') * (φ (MonoidAlgebra.of ℤ G z) - 1) ^ ((a : ℤ) - 1) := by
  induction a using Nat.strong_induction_on generalizing A F K with
  | _ a ih =>
    match a with
    | 0 =>
      have : ContractibleSpace ↥K := hK.contractibleSpace hne
      have : LocallyPathConnectedSpace ↥K := hK.locallyPathConnectedSpace
      let D := ULift.{u} ↥K
      have : ContractibleSpace D := Homeomorph.ulift.contractibleSpace
      have : LocallyPathConnectedSpace D :=
        Homeomorph.ulift.isOpenEmbedding.locallyPathConnectedSpace
      have hX : K \ ⋃ j, ball (c j : ℂ) r = K := by simp
      obtain ⟨t, L, hL, ht, P, b, g, hgi, hgs, hτ⟩ := exists_circlePiece hq
        (e.trans ((Homeomorph.refl UnitAddCircle).prodCongr
          ((Homeomorph.setCongr hX).trans Homeomorph.ulift.symm)))
      refine ⟨t, fun h => ?_, _, P, b, g, hgi, hgs, fun i hi => Nat.choose_eq_zero_of_lt hi,
        fun {K'} _ φ hφ => ⟨1, ?_⟩⟩
      · let d : D := ⟨⟨h, (Set.ext_iff.1 hX _).1 h.2⟩⟩
        refine ⟨⟨fun x => L (x, d), by fun_prop⟩, fun x => ?_, fun x => ?_⟩
        · have := hL x d
          simp only [Homeomorph.trans_apply, Prod.ext_iff] at this
          exact Prod.ext this.1 (Subtype.ext (congrArg (fun w : D => (w.down : ℂ)) this.2))
        · simpa [add_comm] using ht x d
      · rw [hτ φ]
        simp
    | 1 =>
      have hX : K \ ⋃ j, ball (c j : ℂ) r = K \ ball (c 0 : ℂ) r :=
        congrArg (K \ ·) (iSup_unique (f := fun j => ball (c j : ℂ) r))
      obtain ⟨η⟩ := hK.exists_homeomorph_diff_ball hKc hr (hin 0)
      have : ContractibleSpace ↥unitInterval :=
        (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      have : LocallyPathConnectedSpace ↥unitInterval :=
        (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
      let D := ULift.{u} ↥unitInterval
      have : ContractibleSpace D := Homeomorph.ulift.contractibleSpace
      have : LocallyPathConnectedSpace D :=
        Homeomorph.ulift.isOpenEmbedding.locallyPathConnectedSpace
      let ψ : ↥(K \ ⋃ j, ball (c j : ℂ) r) ≃ₜ UnitAddCircle × D :=
        ((Homeomorph.setCongr hX).trans η).trans
          ((Homeomorph.refl UnitAddCircle).prodCongr Homeomorph.ulift.symm)
      let f := ((Homeomorph.refl UnitAddCircle).prodCongr ψ).trans
        (Homeomorph.prodAssoc UnitAddCircle UnitAddCircle D).symm
      obtain ⟨s, t, L, hL, hs, -, P, b, g, hgi, hgs, hτ⟩ := exists_torusPiece hq (e.trans f)
      refine ⟨s, fun h => ?_, _, P, b, g, hgi, hgs, fun i hi => Nat.choose_eq_zero_of_lt hi,
        fun {K'} _ φ hφ => ⟨-1, ?_⟩⟩
      · let p := η (Homeomorph.setCongr hX h)
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.1
        refine ⟨⟨fun x => L ((x, y), ⟨p.2⟩), by fun_prop⟩, fun x => ?_, fun x => ?_⟩
        · refine f.injective ((hL x y ⟨p.2⟩).trans ?_)
          exact Prod.ext (Prod.ext rfl hy) rfl
        · simpa [add_comm] using hs x y ⟨p.2⟩
      · rw [hτ φ (Or.inl hφ)]
        simp
    | a + 2 =>
      set P₀ := c (Fin.last a).castSucc with hP₀
      set L₀ := c (Fin.last (a + 1)) with hL₀
      have hPL : P₀ + 2 * r < L₀ := hsep _ _ (Fin.castSucc_lt_last _)
      let m := (P₀ + L₀) / 2
      let η := (L₀ - P₀ - 2 * r) / 4
      have hη : 0 < η := by simp only [η]; linarith
      let K₁ : Set ℂ := K ∩ {z | z.re ≤ m + η}
      let K₂ : Set ℂ := K ∩ {z | m - η ≤ z.re}
      have hK₁ : Convex ℝ K₁ := hK.inter (convex_halfSpace_re_le _)
      have hK₂ : Convex ℝ K₂ := hK.inter (convex_halfSpace_re_ge _)
      have hK₁c : IsCompact K₁ :=
        hKc.inter_right (isClosed_le Complex.continuous_re continuous_const)
      have hK₂c : IsCompact K₂ :=
        hKc.inter_right (isClosed_le continuous_const Complex.continuous_re)
      have hle : ∀ j : Fin (a + 1), c j.castSucc ≤ P₀ := fun j => by
        rcases (Fin.le_last j).eq_or_lt with rfl | h
        · exact le_rfl
        · linarith [hsep _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
      have hre : ∀ {w : ℂ} {x : ℝ}, w ∈ closedBall (x : ℂ) r → x - r ≤ w.re ∧ w.re ≤ x + r :=
        fun {w x} hw => by
          have h := (Complex.abs_re_le_norm (w - x)).trans
            (by simpa [dist_eq_norm] using mem_closedBall.1 hw)
          rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h
          constructor <;> linarith
      have hin₁ : ∀ j : Fin (a + 1), closedBall (c j.castSucc : ℂ) r ⊆ interior K₁ :=
        fun j w hw => by
          rw [interior_inter]
          refine ⟨hin _ hw, interior_maximal (fun v hv => le_of_lt hv)
            (isOpen_lt Complex.continuous_re continuous_const) ?_⟩
          show w.re < m + η
          simp only [m, η]
          linarith [(hre hw).2, hle j]
      have hin₂ : ∀ j : Fin 1, closedBall (L₀ : ℂ) r ⊆ interior K₂ := fun _ w hw => by
        rw [interior_inter]
        refine ⟨hin _ hw, interior_maximal (fun v hv => le_of_lt hv)
          (isOpen_lt continuous_const Complex.continuous_re) ?_⟩
        show m - η < w.re
        simp only [m, η]
        linarith [(hre hw).1]
      -- the three parts of the disc with holes
      let Z := K \ ⋃ j, ball (c j : ℂ) r
      let Y₁ := K₁ \ ⋃ j : Fin (a + 1), ball (c j.castSucc : ℂ) r
      let Y₂ := K₂ \ ⋃ _j : Fin 1, ball (L₀ : ℂ) r
      let Y₀ := K ∩ {z : ℂ | z.re ∈ Icc (m - η) (m + η)}
      have hY₁ : ∀ w, w ∈ Y₁ ↔ w ∈ Z ∧ w.re ≤ m + η := fun w => by
        refine ⟨fun h => ⟨⟨h.1.1, fun hw => ?_⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, fun hw => ?_⟩⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
          rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
          · exact h.2 (mem_iUnion.2 ⟨i, hj⟩)
          · have := (hre (ball_subset_closedBall hj)).1
            have := h.1.2
            simp only [mem_ofPred_eq, m, η] at *
            linarith
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
          exact h.1.2 (mem_iUnion.2 ⟨_, hj⟩)
      have hY₂ : ∀ w, w ∈ Y₂ ↔ w ∈ Z ∧ m - η ≤ w.re := fun w => by
        refine ⟨fun h => ⟨⟨h.1.1, fun hw => ?_⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, fun hw => ?_⟩⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
          rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
          · have := (hre (ball_subset_closedBall hj)).2
            have := h.1.2
            have := hle i
            simp only [mem_ofPred_eq, m, η] at *
            linarith
          · exact h.2 (mem_iUnion.2 ⟨0, hj⟩)
        · obtain ⟨_, hj⟩ := mem_iUnion.1 hw
          exact h.1.2 (mem_iUnion.2 ⟨_, hj⟩)
      have hY₀ : ∀ w, w ∈ Y₀ → w ∈ Z := fun w h => ⟨h.1, fun hw => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hw
        have := hre (ball_subset_closedBall hj)
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · have := hle i
          have := h.2.1
          simp only [m, η] at *
          linarith
        · have := h.2.2
          simp only [m, η] at *
          linarith⟩
      have hcent : ∀ j, (c j : ℂ) ∈ K := fun j =>
        interior_subset (hin j (mem_closedBall_self hr.le))
      have hmid : (m : ℂ) ∈ Y₀ := by
        refine ⟨?_, by simp [hη.le]⟩
        have := hK (hcent (Fin.last a).castSucc) (hcent (Fin.last (a + 1)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        convert this using 1
        simp [m, hP₀, hL₀, Complex.real_smul]
        ring
      -- the parts of the base and their products
      let S : Set A := {x | ((e x).2 : ℂ) ∈ Y₁}
      let T : Set A := {x | ((e x).2 : ℂ) ∈ Y₂}
      have hST₀ : S ∩ T = {x | ((e x).2 : ℂ) ∈ Y₀} := by
        ext x
        simp only [S, T, mem_inter_iff, mem_ofPred_eq, hY₁, hY₂]
        exact ⟨fun h => ⟨h.1.1.1, h.2.2, h.1.2⟩,
          fun h => ⟨⟨(e x).2.2, h.2.2⟩, (e x).2.2, h.2.1⟩⟩
      have hST : interior S ∪ interior T = univ := by
        refine eq_univ_of_forall fun x => ?_
        have hcont : Continuous fun x : A => ((e x).2 : ℂ).re := by fun_prop
        rcases lt_or_ge ((e x).2 : ℂ).re (m + η) with h | h
        · exact Or.inl (interior_maximal (t := {x | ((e x).2 : ℂ).re < m + η})
            (fun y hy => (hY₁ _).2 ⟨(e y).2.2, le_of_lt hy⟩) (isOpen_lt hcont continuous_const) h)
        · exact Or.inr (interior_maximal (t := {x | m - η < ((e x).2 : ℂ).re})
            (fun y hy => (hY₂ _).2 ⟨(e y).2.2, le_of_lt hy⟩) (isOpen_lt continuous_const hcont)
            (show m - η < _ by linarith))
      obtain ⟨e₁, he₁⟩ := exists_homeomorph_preimage_prod e (Y := Y₁) fun w hw => ((hY₁ w).1 hw).1
      obtain ⟨e₂, he₂⟩ := exists_homeomorph_preimage_prod e (Y := Y₂) fun w hw => ((hY₂ w).1 hw).1
      obtain ⟨e₀, he₀⟩ := exists_homeomorph_preimage_prod e (Y := Y₀) hY₀
      let _ := hq.mulActionPreimage (S ∩ T)
      let _ := hq.mulActionPreimage S
      let _ := hq.mulActionPreimage T
      have := hq.continuousConstSMul_preimage (S ∩ T)
      have := hq.continuousConstSMul_preimage S
      have := hq.continuousConstSMul_preimage T
      obtain ⟨z, hz, N₁, Q, b₁, g₁, hi₁, hs₁, hm₁, hτ₁⟩ := ih (a + 1) (by omega)
        (hq.restrictPreimage S) hK₁ hK₁c ⟨_, interior_subset (hin₁ 0 (mem_closedBall_self hr.le))⟩
        hin₁ (fun i j h => hsep _ _ (Fin.castSucc_lt_castSucc_iff.2 h)) e₁
      obtain ⟨z₂, hz₂, N₂, Q', b₂, g₂, hi₂, hs₂, hm₂, hτ₂⟩ := ih 1 (by omega)
        (hq.restrictPreimage T) hK₂ hK₂c ⟨_, interior_subset (hin₂ 0 (mem_closedBall_self hr.le))⟩
        (c := fun _ => L₀) hin₂ (fun i j h => absurd h (by simp [Subsingleton.elim i j])) e₂
      have hY₀c : Convex ℝ Y₀ :=
        hK.inter ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _))
      have : ContractibleSpace ↥Y₀ := hY₀c.contractibleSpace ⟨_, hmid⟩
      have : LocallyPathConnectedSpace ↥Y₀ := hY₀c.locallyPathConnectedSpace
      let D := ULift.{u} ↥Y₀
      have : ContractibleSpace D := Homeomorph.ulift.contractibleSpace
      have : LocallyPathConnectedSpace D :=
        Homeomorph.ulift.isOpenEmbedding.locallyPathConnectedSpace
      obtain ⟨z₀, L, hL, hLs, P, b₀, g₀, hi₀, hs₀, hτ₀⟩ :=
        exists_circlePiece (hq.restrictPreimage (S ∩ T))
          (((Homeomorph.setCongr hST₀).trans e₀).trans
            ((Homeomorph.refl UnitAddCircle).prodCongr Homeomorph.ulift.symm))
      -- one monodromy for the three parts
      have huniq : ∀ {Λ Λ' : C(ℝ, F)} {t t' : G}, (∀ x, q (Λ x) = q (Λ' x)) →
          (∀ x, Λ (x + 1) = t • Λ x) → (∀ x, Λ' (x + 1) = t' • Λ' x) → t = t' := by
        intro Λ Λ' t t' h ht ht'
        refine hq.monodromy_eq_of_homotopy ⟨fun p => q (Λ p.2),
          hq.isCoveringMap.continuous.comp (by fun_prop)⟩ (fun _ x => ?_) (fun _ => rfl) ht
          (fun x => (h x).symm) ht'
        simp only [ContinuousMap.coe_mk, ht, hq.map_smul]
      let h₀ : ↥Z := ⟨m, hY₀ _ hmid⟩
      let Λ₀ : C(ℝ, F) := ⟨fun x => (L (x, ⟨⟨m, hmid⟩⟩)).1, by fun_prop⟩
      have hΛ₀ : ∀ x, e (q (Λ₀ x)) = ((x : UnitAddCircle), h₀) := fun x => by
        have h := hL x ⟨⟨m, hmid⟩⟩
        simp only [Homeomorph.trans_apply, Prod.ext_iff] at h
        exact Prod.ext ((he₀ _).1.symm.trans h.1)
          (Subtype.ext ((he₀ _).2.symm.trans (congrArg (fun w : D => (w.down : ℂ)) h.2)))
      have hΛ₀s : ∀ x, Λ₀ (x + 1) = z₀ • Λ₀ x := fun x => by
        show (L (x + 1, _)).1 = z₀ • (L (x, _)).1
        rw [add_comm]
        exact congrArg Subtype.val (hLs x _)
      have lift : ∀ {Y : Set ℂ} {U : Set A} (e' : ↥U ≃ₜ UnitAddCircle × ↥Y),
          (∀ x, (e' x).1 = (e x.1).1 ∧ ((e' x).2 : ℂ) = (e x.1).2) →
          ∀ {w : ↥Y} {Λ : C(ℝ, ↥(q ⁻¹' U))},
            (∀ x : ℝ, e' (U.restrictPreimage q (Λ x)) = ((x : UnitAddCircle), w)) →
            ∀ h : ↥Z, (h : ℂ) = w →
              ∀ x : ℝ, e (q (Λ x).1) = ((x : UnitAddCircle), h) := by
        intro Y U e' he' w Λ hΛ h hw x
        have h1 := hΛ x
        rw [Prod.ext_iff, (he' _).1] at h1
        exact Prod.ext h1.1 (Subtype.ext
          ((he' _).2.symm.trans ((congrArg Subtype.val h1.2).trans hw.symm)))
      have hz₁ : ∀ h : ↥Z, (h : ℂ) ∈ Y₁ → ∃ Λ : C(ℝ, F),
          (∀ x : ℝ, e (q (Λ x)) = ((x : UnitAddCircle), h)) ∧ ∀ x, Λ (x + 1) = z • Λ x := by
        intro h hh
        obtain ⟨Λ, hΛ, hΛs⟩ := hz ⟨h, hh⟩
        exact ⟨⟨fun x => (Λ x).1, by fun_prop⟩, lift e₁ he₁ hΛ h rfl,
          fun x => congrArg Subtype.val (hΛs x)⟩
      have hz₂' : ∀ h : ↥Z, (h : ℂ) ∈ Y₂ → ∃ Λ : C(ℝ, F),
          (∀ x : ℝ, e (q (Λ x)) = ((x : UnitAddCircle), h)) ∧ ∀ x, Λ (x + 1) = z₂ • Λ x := by
        intro h hh
        obtain ⟨Λ, hΛ, hΛs⟩ := hz₂ ⟨h, hh⟩
        exact ⟨⟨fun x => (Λ x).1, by fun_prop⟩, lift e₂ he₂ hΛ h rfl,
          fun x => congrArg Subtype.val (hΛs x)⟩
      obtain ⟨Λ, hΛ, hΛs⟩ := hz₁ h₀ ((hY₁ _).2 ⟨h₀.2, hmid.2.2⟩)
      have e10 : z = z₀ := huniq (fun x => e.injective ((hΛ x).trans (hΛ₀ x).symm)) hΛs hΛ₀s
      obtain ⟨Λ', hΛ', hΛ's⟩ := hz₂' h₀ ((hY₂ _).2 ⟨h₀.2, hmid.2.1⟩)
      have e20 : z₂ = z₀ := huniq (fun x => e.injective ((hΛ' x).trans (hΛ₀ x).symm)) hΛ's hΛ₀s
      obtain ⟨N, U, b, g, hgi, hgs, hm, hτ⟩ := hq.exists_model_of_union hST hi₀ hs₀ hi₁ hs₁
        hi₂ hs₂ b₀ b₁ b₂ (a + 2) (fun i hi => Nat.choose_eq_zero_of_lt (by omega))
        (fun i hi => hm₁ i (by omega)) (fun i hi => hm₂ i (by omega))
      refine ⟨z, fun h => ?_, N, U, b, g, hgi, hgs, fun i hi => hm i hi, fun {K'} _ φ hφ => ?_⟩
      · rcases le_total (h : ℂ).re m with hh | hh
        · exact hz₁ h ((hY₁ _).2 ⟨h.2, by linarith⟩)
        · rw [e10, ← e20]
          exact hz₂' h ((hY₂ _).2 ⟨h.2, by linarith⟩)
      · have hP := hτ₀ φ
        rw [← e10] at hP
        have hw : φ (MonoidAlgebra.of ℤ G z) - 1 ≠ 0 := sub_ne_zero.2 hφ
        obtain ⟨ε, hε⟩ := hτ φ (by rw [hP]; exact inv_ne_zero hw)
        obtain ⟨ε₁, hε₁⟩ := hτ₁ φ hφ
        obtain ⟨ε₂, hε₂⟩ := hτ₂ φ (by rwa [e20, ← e10])
        refine ⟨ε * ε₁ * ε₂, hε.trans ?_⟩
        rw [hε₁, hε₂, hP, inv_inv, e20, ← e10,
          show ((a + 2 : ℕ) : ℤ) - 1 = (((a + 1 : ℕ) : ℤ) - 1) + 1 by push_cast; ring,
          zpow_add_one₀ hw]
        push_cast
        simp only [zpow_zero]
        ring

end Topology.RelCWComplex
