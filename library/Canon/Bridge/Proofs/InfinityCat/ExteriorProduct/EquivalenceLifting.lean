import Canon.Bridge.Proofs.InfinityCat.Rectification.HomotopyComposite
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.SatakeTheory.QuasicategoryFacts.Proofs.Equivalences
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# Isofibrations which are equivalences

An isofibration of quasicategories which is an equivalence is a trivial fibration.  For an
isofibration `r : X ⟶ B` and a map `L : X ⟶ Y` such that `(r, L)` is an equivalence the invertible
paths in `Y` out of values of `L` form a trivial fibration over `B ⊗ Y`, and so a map into a
pullback along `r` is an equivalence as soon as its two components after `(1, L)` form one.

## Main results

* `SSet.exists_relativeQuotient`: the quotient of two homotopies with the same start, relative to
  a simplicial subset on which the first is constant.
* `InfinityCat.IsIsofibration.exists_lift_homotopy`
* `InfinityCat.IsIsofibration.rlp_monomorphisms_of_isCategoricalEquivalence`
* `InfinityCat.IsIsofibration.isCategoricalEquivalence_lift_of_isPullback`
* `InfinityCat.IsIsofibration.isCategoricalEquivalence_of_isPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SSet

open InfinityCat

variable {X B : SSet.{u}}

/-- Two invertible homotopies with the same start, the first constant on a simplicial subset,
have a quotient which agrees with the second there. -/
theorem exists_relativeQuotient [Quasicategory X] (A : B.Subcomplex) {f g h : B ⟶ X}
    (F : Homotopy f g) (L : Homotopy f h) (hF : A.ι ▷ _ ≫ F.h = fst _ _ ≫ A.ι ≫ f)
    (hF' : F.IsInvertible) (hL' : L.IsInvertible) :
    ∃ K : Homotopy g h, K.IsInvertible ∧ A.ι ▷ _ ≫ K.h = A.ι ▷ _ ≫ L.h := by
  let W : SSet.{u} := B ⊗ Δ[2]
  let P : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 2}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let Q : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 1}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let R : W.Subcomplex := A.preimage (fst _ _)
  let s₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
  let s₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 1)
  have hzero : ∀ (k : B ⊗ Δ[1] ⟶ X) {d} (z : W.obj d)
      (s : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (e : s.app d z.2 = stdSimplex.const 1 0 d),
      k.app d (z.1, s.app d z.2) = (ι₀ ≫ k).app d z.1 := fun k d z s e => by
    rw [e]; rfl
  obtain ⟨G, hGP, hGQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (P.ι ≫ B ◁ s₁ ≫ F.h)
    (Q.ι ≫ B ◁ s₀ ≫ L.h) (fun d z hP hQ => by
      have hv : ∀ l, stdSimplex.asOrderHom z.2 l = 0 := fun l => by
        have h₂ := hP l
        have h₁ := hQ l
        generalize stdSimplex.asOrderHom z.2 l = w at h₁ h₂
        fin_cases w <;> simp_all
      have e₁ : s₁.app d z.2 = stdSimplex.const 1 0 d :=
        stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove (1 : Fin 2)) (hv l)
      have e₀ : s₀.app d z.2 = stdSimplex.const 1 0 d :=
        stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove (0 : Fin 2)) (hv l)
      show F.h.app d (z.1, s₁.app d z.2) = L.h.app d (z.1, s₀.app d z.2)
      rw [hzero _ z _ e₁, hzero _ z _ e₀, F.h₀, L.h₀])
  have hΛ : ∀ d (z : W.obj d), z.2 ∈ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj d →
      z ∈ (P ⊔ Q).obj d := fun d z hz => by
    obtain ⟨c, hc, hc'⟩ := exists_missing_of_mem_horn hz
    fin_cases c
    · exact absurd rfl hc
    · exact Or.inr hc'
    · exact Or.inl hc'
  obtain ⟨k, hkPQ, hkR⟩ := exists_glue (P ⊔ Q) R
    (A.unionProd (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex)) (by
      rintro d z (⟨-, hz⟩ | ⟨hz, -⟩)
      · exact Or.inl (hΛ d z hz)
      · exact Or.inr hz)
    G (R.ι ≫ B ◁ s₀ ≫ L.h) (fun d z hPQ hR => by
      rcases hPQ with hP | hQ
      · refine (hGP d z _ hP).trans ?_
        show F.h.app d (z.1, s₁.app d z.2) = L.h.app d (z.1, s₀.app d z.2)
        have e₀ : s₀.app d z.2 = stdSimplex.const 1 0 d := stdSimplex.ext _ _ fun l => by
          have h₂ := hP l
          show Fin.predAbove (0 : Fin 2) (stdSimplex.asOrderHom z.2 l) = 0
          generalize stdSimplex.asOrderHom z.2 l = w at h₂
          fin_cases w
          · rfl
          · rfl
          · exact absurd rfl h₂
        rw [hzero _ z _ e₀, L.h₀]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d)
          ((⟨z.1, hR⟩, s₁.app d z.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)
      · exact (hGQ d z _ hQ).trans rfl)
  have key : ∀ {u v : B ⟶ X} (H : Homotopy u v), H.IsInvertible → ∀ b (t : (Δ[1] : SSet.{u}) _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' (H.h.app _ (B.σ 0 b, t))) := fun H hH b t =>
    isEquivalenceEdge_cylinder (h := H.h) (isEquivalenceEdge_of_edge_eq (e := H.track b)
      (congrArg (H.h.app _) (Prod.ext (Edge.id_edge b) rfl)) (hH b)) t
  have hk : IsVerticallyInvertible k := fun b e hbe => by
    rcases hbe with hb | hb
    · rcases hΛ _ _ hb.2 with hP | hQ
      · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
          ((hkPQ _ _ _ (Or.inl hP)).trans (hGP _ _ _ hP)).symm (key F hF' b (s₁.app _ e))
      · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
          ((hkPQ _ _ _ (Or.inr hQ)).trans (hGQ _ _ _ hQ)).symm (key L hL' b (s₀.app _ e))
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hkR _ _ _ hb.1).symm
        (key L hL' b (s₀.app _ e))
  obtain ⟨H, hH, hHe⟩ := exists_extension_horn hasEquivalenceHornFillers A (0 : Fin 3) k hk
  let d₀ : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.map (SimplexCategory.δ 0)
  have hval : ∀ d (z : W.obj d) (hz), H.app d z = k.app d ⟨z, hz⟩ := fun d z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨z, hz⟩
  refine ⟨Homotopy.ofCylinder (B ◁ d₀ ≫ H) ?_ ?_, fun b => ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hP : ((x, d₀.app d (stdSimplex.const 1 0 d)) : W.obj d) ∈ P.obj d :=
      fun _ => show Fin.succAbove (0 : Fin 3) (0 : Fin 2) ≠ 2 by decide
    refine ((hval d _ (Or.inl ⟨trivial, mem_horn_of_missing _ 2 (by decide) hP⟩)).trans
      ((hkPQ d _ _ (Or.inl hP)).trans (hGP d _ _ hP))).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app F.h₁ d) x)
    exact congrArg (F.h.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hQ : ((x, d₀.app d (stdSimplex.const 1 1 d)) : W.obj d) ∈ Q.obj d :=
      fun _ => show Fin.succAbove (0 : Fin 3) (1 : Fin 2) ≠ 1 by decide
    refine ((hval d _ (Or.inl ⟨trivial, mem_horn_of_missing _ 1 (by decide) hQ⟩)).trans
      ((hkPQ d _ _ (Or.inr hQ)).trans (hGQ d _ _ hQ))).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app L.h₁ d) x)
    exact congrArg (L.h.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (congrArg (fun t => H.app _ (t, d₀.app _ (stdSimplex.objMk₁ 1))) (Edge.id_edge b).symm)
      (hHe b (d₀.app _ (stdSimplex.objMk₁ 1)))
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine ((hval d (z.1.1, d₀.app d z.2) (Or.inr ⟨z.1.2, trivial⟩)).trans
      (hkR d _ _ z.1.2)).trans ?_
    refine congrArg (L.h.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
    show Fin.predAbove (0 : Fin 2) (Fin.succAbove (0 : Fin 3) (stdSimplex.asOrderHom z.2 l)) =
      stdSimplex.asOrderHom z.2 l
    generalize stdSimplex.asOrderHom z.2 l = w
    fin_cases w <;> rfl

end SSet

namespace InfinityCat

open SSet
open MorphismProperty

variable {M T B : SSet.{u}} {r : M ⟶ B}

/-- An isofibration lifts invertible homotopies out of a simplex which are constant on its
boundary. -/
theorem IsIsofibration.exists_lift_homotopy (hr : IsIsofibration r) {n : ℕ} (x : Δ[n] ⟶ M)
    {b : Δ[n] ⟶ B} (K : Homotopy (x ≫ r) b) (hK : K.IsInvertible)
    (hKA : ∂Δ[n].ι ▷ Δ[1] ≫ K.h = fst _ _ ≫ ∂Δ[n].ι ≫ x ≫ r) :
    ∃ (x' : Δ[n] ⟶ M) (θ : Homotopy x x'), θ.IsInvertible ∧ x' ≫ r = b ∧
      θ.h ≫ r = K.h ∧ ∂Δ[n].ι ▷ Δ[1] ≫ θ.h = fst _ _ ≫ ∂Δ[n].ι ≫ x := by
  obtain ⟨hX, hB, hi, hlift⟩ := hr
  obtain _ | n := n
  · -- an edge
    let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hid : SSet.const v = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hpt : ∀ g : (Δ[0] : SSet.{u}) ⟶ M, SSet.const (g.app _ v) = g := fun g => by
      rw [← const_comp, hid, Category.id_comp]
    obtain ⟨y, e, he, hre⟩ := hlift (x.app _ v) _ (K.track v) (hK v)
    let t : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ M := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
    have h₀ : ι₀ ≫ t = x := by
      rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, e.src_eq, hpt]
    have hK' : K.h = snd _ _ ≫ SSet.yonedaEquiv.symm (K.track v).edge := by
      have h : lift (SSet.const v) (𝟙 _) ≫ K.h = SSet.yonedaEquiv.symm (K.track v).edge :=
        SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          refine congrArg (K.h.app _) (Prod.ext ?_ stdSimplex.objMk₁_one.symm)
          exact stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
      rw [← h, comp_lift_assoc, Category.comp_id, comp_const]
      rw [show lift (SSet.const v) (snd (Δ[0] : SSet.{u}) Δ[1]) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        Category.id_comp]
    let θ : Homotopy x (ι₁ ≫ t) := Homotopy.ofCylinder t h₀ rfl
    have hθr : θ.h ≫ r = K.h := by
      show t ≫ r = _
      rw [hK', Category.assoc, SSet.yonedaEquiv_symm_comp, hre]
      rfl
    refine ⟨ι₁ ≫ t, θ, fun w => ?_, ?_, hθr, ?_⟩
    · refine isEquivalenceEdge_of_edge_eq ?_ he
      show e.edge = (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.objMk₁ 1)
      rw [stdSimplex.objMk₁_one, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    · rw [Category.assoc]
      exact (congrArg (ι₁ ≫ ·) hθr).trans K.h₁
    · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
      exact absurd z.1.2 (by simp [boundary_zero])
  -- a simplex with a boundary
  have := hX
  have := hB
  obtain ⟨l, hlA, hl₀, hlr⟩ := exists_lift_homotopy_zero (p := r) ∂Δ[n + 1]
    (fun y => by rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]; exact Set.mem_univ y)
    (snd _ _ ≫ ∂Δ[n + 1].ι ≫ x) x ((β_ _ _).hom ≫ K.h)
    (by rw [lift_snd_assoc, Category.id_comp])
    (by
      rw [BraidedCategory.braiding_naturality_right_assoc, hKA]
      simp)
    (K.h₀.symm.trans (by
      rw [← Category.assoc]
      exact congrArg (· ≫ K.h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))))
    (fun m c _ _ => by
      refine (congrArg (IsCoCartesianEdge r) ?_).mp (isCoCartesianEdge_σ hi
        ((∂Δ[n + 1].ι ≫ x).app _ ⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op c,
          by rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]; exact Set.mem_univ _⟩))
      rw [lift_snd_assoc]
      rw [SSet.yonedaEquiv_comp]
      exact (σ_naturality_apply _ _ _).symm.trans
        (congrArg _ (SSet.yonedaEquiv_const_one _).symm))
  have h₀ : ι₀ ≫ (β_ _ _).hom ≫ l = x := by
    rw [← hl₀, ← Category.assoc]
    exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  let θ : Homotopy x (ι₁ ≫ (β_ _ _).hom ≫ l) := Homotopy.ofCylinder ((β_ _ _).hom ≫ l) h₀ rfl
  have hθr : θ.h ≫ r = K.h := by
    show ((β_ _ _).hom ≫ l) ≫ r = K.h
    rw [Category.assoc, hlr, SymmetricCategory.symmetry_assoc]
  have hθA : ∂Δ[n + 1].ι ▷ Δ[1] ≫ θ.h = fst _ _ ≫ ∂Δ[n + 1].ι ≫ x := by
    show ∂Δ[n + 1].ι ▷ Δ[1] ≫ (β_ _ _).hom ≫ l = _
    rw [BraidedCategory.braiding_naturality_left_assoc, hlA, ← Category.assoc]
    congr 1
  refine ⟨_, θ, fun w => ?_,
    (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hθr).trans K.h₁), hθr, hθA⟩
  have hw : w ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 (n + 1) n.succ_pos]; exact Set.mem_univ _
  refine SSet.isEquivalenceEdge_of_edge_eq ?_
    (Homotopy.isInvertible_constant (∂Δ[n + 1].ι ≫ x) ⟨w, hw⟩)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hθA (op ⦋1⦌))
    (((Edge.id (⟨w, hw⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)).edge, stdSimplex.objMk₁ 1) :
      ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌))).symm

variable [Quasicategory M] [Quasicategory T] [Quasicategory B]

/-- An isofibration which is a categorical equivalence is a trivial fibration. -/
theorem IsIsofibration.rlp_monomorphisms_of_isCategoricalEquivalence (hr : IsIsofibration r)
    (he : IsCategoricalEquivalence_o r) : (monomorphisms SSet.{u}).rlp r := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨z, K, hK, hz, hKA⟩ := he.hasHomotopyLifts ∂Δ[n].ι a b
    (Homotopy.ofCylinder (Homotopy.constant (a ≫ r)).h (Homotopy.constant (a ≫ r)).h₀
      ((Homotopy.constant (a ≫ r)).h₁.trans sq.w))
    (fun w => SSet.isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (a ≫ r)).track w) rfl
      (Homotopy.isInvertible_constant (a ≫ r) w))
  obtain ⟨z', θ, -, hz'r, -, hθA⟩ := hr.exists_lift_homotopy z K hK (by
    refine hKA.trans ?_
    show fst _ _ ≫ a ≫ r = _
    rw [← hz, Category.assoc])
  refine ⟨⟨⟨z', ?_, hz'r⟩⟩⟩
  rw [← θ.h₁, ← ι₁_comp_assoc, hθA, ι₁_fst_assoc, hz]

/-- For an isofibration `r` and a map `L` which together form an equivalence, the invertible paths
out of the values of `L` are a trivial fibration over the target of `r` and their ends. -/
theorem IsIsofibration.rlp_lift_pathEnd (hr : IsIsofibration r) (L : M ⟶ T)
    (hu : IsCategoricalEquivalence_o (lift r L)) :
    (monomorphisms SSet.{u}).rlp
      (lift (SSet.pathStart L ≫ r) (SSet.pathEnd L) : SSet.pathSpace_o L ⟶ B ⊗ T) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨H, hH, hHw⟩ := SSet.exists_homotopy_pathSpace a
  have hsq₁ : a ≫ SSet.pathStart L ≫ r = ∂Δ[n].ι ≫ b ≫ fst B T := by
    rw [← reassoc_of% sq.w, lift_fst]
  have hsq₂ : a ≫ SSet.pathEnd L = ∂Δ[n].ι ≫ b ≫ snd B T := by
    rw [← reassoc_of% sq.w, lift_snd]
  let H' : Homotopy ((a ≫ SSet.pathStart L) ≫ lift r L) (∂Δ[n].ι ≫ b) :=
    Homotopy.ofCylinder (lift (fst _ _ ≫ a ≫ SSet.pathStart L ≫ r) H.h)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [hsq₁]) (by simp [hsq₂]))
  obtain ⟨z, K, hK, hz, hKA⟩ := hu.hasHomotopyLifts ∂Δ[n].ι _ b H' fun w =>
    SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' (H'.track w).edge) rfl
      (SatakeTheory.QuasicategoryFacts.isEquivalenceEdge_prod
        (SSet.isEquivalenceEdge_of_edge_eq
          (e := (Homotopy.constant (a ≫ SSet.pathStart L ≫ r)).track w) rfl
          (Homotopy.isInvertible_constant (a ≫ SSet.pathStart L ≫ r) w))
        (SSet.isEquivalenceEdge_of_edge_eq (e := H.track w) rfl (hH w)))
  let K₁ : Homotopy (z ≫ r) (b ≫ fst B T) :=
    Homotopy.ofCylinder (K.h ≫ fst _ _) (by rw [reassoc_of% K.h₀, lift_fst])
      (by rw [reassoc_of% K.h₁])
  let K₂ : Homotopy (z ≫ L) (b ≫ snd B T) :=
    Homotopy.ofCylinder (K.h ≫ snd _ _) (by rw [reassoc_of% K.h₀, lift_snd])
      (by rw [reassoc_of% K.h₁])
  obtain ⟨z', θ, hθ, hz'r, -, hθA⟩ := hr.exists_lift_homotopy z K₁
    (fun w => SSet.isEquivalenceEdge_of_edge_eq (e := (K.track w).map (fst B T)) rfl
      ((hK w).map fun I => I.map _))
    (by
      show _ ≫ K.h ≫ fst B T = _
      rw [reassoc_of% hKA]
      exact (lift_fst _ _).trans (by rw [reassoc_of% hz]))
  obtain ⟨R, hR, hRA⟩ := SSet.exists_relativeQuotient ∂Δ[n] (θ.postcomp L) K₂
    (by
      show _ ≫ θ.h ≫ L = _
      rw [reassoc_of% hθA])
    (hθ.postcomp L)
    (fun w => SSet.isEquivalenceEdge_of_edge_eq (e := (K.track w).map (snd B T)) rfl
      ((hK w).map fun I => I.map _))
  have hRA' : ∂Δ[n].ι ▷ Δ[1] ≫ R.h = H.h := by
    rw [hRA]
    show _ ≫ K.h ≫ snd B T = _
    rw [reassoc_of% hKA]
    exact lift_snd _ _
  obtain ⟨l, hl, hlb, hlp⟩ := SSet.exists_hom_pathSpace z' R hR
  refine ⟨⟨⟨l, ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · have hz' : ∂Δ[n].ι ≫ z' = a ≫ SSet.pathStart L := by
      rw [← θ.h₁, ← ι₁_comp_assoc, hθA, ι₁_fst_assoc, hz]
    ext m w
    refine SSet.PathSimplex.ext ?_ ?_
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((congrArg (_ ≫ ·) hl).trans hz') m) w
    · refine (hlp m w.1).trans (Eq.trans ?_ (hHw m w))
      rw [← hRA', ← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp]
      rfl
  · rw [Category.assoc, lift_fst, reassoc_of% hl, hz'r]
  · rw [Category.assoc, lift_snd, hlb]

/-- In a pullback along an isofibration `r` which together with `L` forms an equivalence, the
first projection together with the second followed by `L` form an equivalence. -/
theorem IsIsofibration.isCategoricalEquivalence_lift_of_isPullback (hr : IsIsofibration r)
    {L : M ⟶ T} (hu : IsCategoricalEquivalence_o (lift r L)) {Z P : SSet.{u}} [Quasicategory Z]
    [Quasicategory P] {r₁ : Z ⟶ B} {p₁ : P ⟶ Z} {p₂ : P ⟶ M}
    (sq : IsPullback p₁ p₂ r₁ r) : IsCategoricalEquivalence_o (lift p₁ (p₂ ≫ L)) := by
  let s := SSet.pathStart L
  let t := SSet.pathEnd L
  let sq' := IsPullback.of_hasPullback r₁ (s ≫ r)
  let start : pullback r₁ (s ≫ r) ⟶ P := sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ s)
    (by rw [pullback.condition, Category.assoc])
  let const : P ⟶ pullback r₁ (s ≫ r) := pullback.lift p₁ (p₂ ≫ SSet.constPath L) (by
    rw [sq.w, Category.assoc]; rfl)
  let e : pullback r₁ (s ≫ r) ⟶ Z ⊗ T := lift (pullback.fst _ _) (pullback.snd _ _ ≫ t)
  have hstart : (monomorphisms SSet.{u}).rlp start := by
    intro A A' i hi
    refine ⟨fun {a b} sqA => ?_⟩
    have := SSet.rlp_pathStart L i hi
    have sqA' : CommSq (a ≫ pullback.snd _ _) i s (b ≫ p₂) := ⟨by
      rw [← Category.assoc i, ← sqA.w, Category.assoc, Category.assoc, sq.lift_snd]⟩
    refine ⟨⟨⟨pullback.lift (b ≫ p₁) sqA'.lift ?_, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, sq.w, ← Category.assoc sqA'.lift, sqA'.fac_right, Category.assoc]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← sqA.w, Category.assoc,
          sq.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, sqA'.fac_left]
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, sq.lift_snd, pullback.lift_snd_assoc, sqA'.fac_right]
  have he : (monomorphisms SSet.{u}).rlp e := by
    intro A A' i hi
    refine ⟨fun {a b} sqA => ?_⟩
    have := hr.rlp_lift_pathEnd L hu i hi
    have sqA' : CommSq (a ≫ pullback.snd _ _) i (lift (s ≫ r) t)
        (lift (b ≫ fst Z T ≫ r₁) (b ≫ snd Z T)) := ⟨by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, ← pullback.condition]
        rw [← reassoc_of% sqA.w, lift_fst_assoc]
      · simp only [Category.assoc, lift_snd]
        rw [← reassoc_of% sqA.w, lift_snd]⟩
    have h₁ := congrArg (· ≫ fst _ _) sqA'.fac_right
    have h₂ := congrArg (· ≫ snd _ _) sqA'.fac_right
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    refine ⟨⟨⟨pullback.lift (b ≫ fst Z T) sqA'.lift ?_, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, h₁]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← reassoc_of% sqA.w, lift_fst]
      · rw [Category.assoc, pullback.lift_snd, sqA'.fac_left]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, pullback.lift_fst]
      · rw [Category.assoc, lift_snd, pullback.lift_snd_assoc, h₂]
  have : Quasicategory (pullback r₁ (s ≫ r)) := SSet.quasicategory_of_rlp hstart
  have hcs : const ≫ start = 𝟙 P := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, sq.lift_snd, pullback.lift_snd_assoc, Category.assoc, Category.id_comp]
      exact Category.comp_id _
  have hce : const ≫ e = lift p₁ (p₂ ≫ L) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [e, Category.assoc, lift_fst]
      exact pullback.lift_fst _ _ _
    · simp only [e, Category.assoc, lift_snd]
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [Category.assoc, SSet.constPath_pathEnd]
  have : IsIso (𝟙 P) := inferInstance
  have hc : IsCategoricalEquivalence_o const :=
    (SSet.isCategoricalEquivalence_of_rlp hstart).of_comp
      (hcs.symm ▸ SSet.isCategoricalEquivalence_of_isIso (𝟙 P))
  exact hce ▸ hc.comp (SSet.isCategoricalEquivalence_of_rlp he)

/-- A map into the pullback along an isofibration `r` is an equivalence if its components, the
second followed by a map `L` which together with `r` forms an equivalence, form one. -/
theorem IsIsofibration.isCategoricalEquivalence_of_isPullback (hr : IsIsofibration r) {L : M ⟶ T}
    (hu : IsCategoricalEquivalence_o (lift r L)) {Z P R : SSet.{u}} [Quasicategory Z]
    [Quasicategory P] [Quasicategory R] {r₁ : Z ⟶ B} {p₁ : P ⟶ Z} {p₂ : P ⟶ M}
    (sq : IsPullback p₁ p₂ r₁ r) {φ : R ⟶ P}
    (hφ : IsCategoricalEquivalence_o (lift (φ ≫ p₁) (φ ≫ p₂ ≫ L))) :
    IsCategoricalEquivalence_o φ := by
  have h := hr.isCategoricalEquivalence_lift_of_isPullback hu sq
  exact h.of_comp (f := φ) (by rwa [comp_lift])

end InfinityCat
