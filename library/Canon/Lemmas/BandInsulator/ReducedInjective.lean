import Canon.Lemmas.BandInsulator.ReducedKaroubi
import Canon.Lemmas.KTheory.GradedInjective

/-!
# Phases modulo odd involutions embed in twisted K-theory

The class of the Bloch transform in twisted K-theory determines a phase modulo odd involutions, and
the classes that occur are those of the graded twisted bundles on the torus.

## Main results

* `RefinedNotions.exists_injective_toKaroubiK`: the embedding and its range.
-/

noncomputable section

open AltlandZirnbauer KTheory

namespace RefinedNotions

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The class in Karoubi's group of a direct sum of graded bundles. -/
private theorem ofGraded_sumGraded_aux {τ : EquivariantTwist}
    (P Q : GradedTwistedBundle τ (.trivial τ)) :
    KaroubiK.ofGraded (Supplements.sumGraded P Q) =
      KaroubiK.ofGraded P + KaroubiK.ofGraded Q :=
  KaroubiK.mk_of_isDirectSum ⟨fun _ => LinearEquiv.refl ℂ _,
    ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The class in Karoubi's group of a bundle with an odd involution is zero. -/
private theorem ofGraded_eq_zero_aux {τ : EquivariantTwist}
    (P : GradedTwistedBundle τ (.trivial τ)) (h : P.HasOddInvolution) :
    KaroubiK.ofGraded P = 0 := by
  have key : ∀ h₁ h₂, ModuleClasses.toKaroubiK τ =
      ModuleClasses.liftHom (KaroubiK.ofGraded (τ := τ)) h₁ h₂ → KaroubiK.ofGraded P = 0 :=
    fun _ h₂ _ => h₂ P h
  exact key _ _ rfl

/-- The exchange of two summands with a sign, whose square is minus one. -/
private def negSwapAux (V : Type*) [AddCommGroup V] [Module ℂ V] : (V × V) ≃ₗ[ℂ] (V × V) where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  map_add' v w := Prod.ext (neg_add v.2 w.2) rfl
  map_smul' c v := Prod.ext (smul_neg c v.2).symm rfl
  left_inv v := Prod.ext rfl (neg_neg v.2)
  right_inv v := Prod.ext (neg_neg v.1) rfl

/-- The gradation is continuous on the total space. -/
private theorem continuous_grading_aux {τ : EquivariantTwist}
    (P : GradedTwistedBundle τ (.trivial τ)) :
    Continuous fun p : Bundle.TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, P.grading.toFun p.proj p.snd⟩ : Bundle.TotalSpace ℂ P.bundle.E) := by
  generalize P.grading = g
  cases g
  assumption

/-- The change of sign is continuous on the total space. -/
private theorem continuous_neg_aux {τ : EquivariantTwist}
    (P : GradedTwistedBundle τ (.trivial τ)) :
    Continuous fun p : Bundle.TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, -p.snd⟩ : Bundle.TotalSpace ℂ P.bundle.E) := by
  have hi : ∀ x (v : P.bundle.E x), P.grading.toFun x (P.grading.toFun x v) = v := by
    generalize P.grading = g
    cases g
    assumption
  have h : Continuous fun p : Bundle.TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, -P.grading.toFun p.proj p.snd⟩ : Bundle.TotalSpace ℂ P.bundle.E) :=
    continuous_grading_aux (Supplements.opposite P)
  refine (h.comp (continuous_grading_aux P)).congr fun p => ?_
  have e := congrArg (fun v : P.bundle.E p.proj =>
    (⟨p.proj, -v⟩ : Bundle.TotalSpace ℂ P.bundle.E)) (hi p.proj p.snd)
  exact e

/-- The action commutes with the change of sign. -/
private theorem op_neg_aux {τ : EquivariantTwist} (P : GradedTwistedBundle τ (.trivial τ))
    (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.bundle.E x) :
    P.op e h (-v) = -P.op e h v := by
  first
    | exact map_neg _ v
    | (subst h; exact map_neg _ v)
    | exact map_neg (P.op e h) v

/-- The exchange of the summands, with a sign, gives an odd involution of the sum of a graded
bundle and the one with the opposite gradation. -/
private theorem hasOddAutomorphism_sum_opposite_aux {τ : EquivariantTwist}
    (P : GradedTwistedBundle τ (.trivial τ)) :
    (Supplements.sumGraded P (Supplements.opposite P)).HasOddInvolution := by
  have hd : Continuous fun p : Bundle.TotalSpace ℂ
      (Supplements.sumGraded P (Supplements.opposite P)).bundle.E =>
      ((⟨p.proj, Prod.fst (α := P.bundle.E p.proj) (β := P.bundle.E p.proj) p.snd⟩ :
        Bundle.TotalSpace ℂ P.bundle.E),
      (⟨p.proj, Prod.snd (α := P.bundle.E p.proj) (β := P.bundle.E p.proj) p.snd⟩ :
        Bundle.TotalSpace ℂ P.bundle.E)) := continuous_induced_dom
  have h₁ := ((continuous_neg_aux P).comp hd.snd).prodMk hd.fst
  have h₂ := hd.snd.prodMk ((continuous_neg_aux P).comp hd.fst)
  have hε : ∀ x (b : P.bundle.E x),
      -(-(P.grading.toFun x b)) = -(P.grading.toFun x (-b)) := fun x b => by rw [map_neg]
  exact GradedTwistedBundle.hasOddInvolution_iff_commute.2
    ⟨fun x => negSwapAux (P.bundle.E x),
      continuous_induced_rng.2 h₁,
      continuous_induced_rng.2 h₂,
      fun _ _ => rfl,
      fun x v => Prod.ext
        (hε x (Prod.snd (α := P.bundle.E x) (β := P.bundle.E x) v))
        (neg_neg (P.grading.toFun x
          (Prod.fst (α := P.bundle.E x) (β := P.bundle.E x) v))).symm,
      fun e x y h v => Prod.ext
        (op_neg_aux P e h (Prod.snd (α := P.bundle.E x) (β := P.bundle.E x) v)) rfl⟩

/-- The classes of graded bundles form a subgroup of Karoubi's group. -/
private def gradedRangeAux (τ : EquivariantTwist) : AddSubgroup (KaroubiK τ) where
  carrier := Set.range (KaroubiK.ofGraded (τ := τ))
  add_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨Supplements.sumGraded P Q, ofGraded_sumGraded_aux P Q⟩
  zero_mem' := ⟨_, ofGraded_eq_zero_aux _
    (hasOddAutomorphism_sum_opposite_aux (BandFrame.zeroGraded τ))⟩
  neg_mem' := by
    rintro _ ⟨P, rfl⟩
    exact ⟨Supplements.opposite P, eq_neg_of_add_eq_zero_right
      ((ofGraded_sumGraded_aux P (Supplements.opposite P)).symm.trans
        (ofGraded_eq_zero_aux _ (hasOddAutomorphism_sum_opposite_aux P)))⟩

/-- **Phases modulo odd involutions embed in twisted K-theory** by the class of the Bloch transform.
The range is the set of the classes of graded twisted bundles, and if no symmetry reverses the sign of the
Hamiltonian, it is the whole group. -/
theorem exists_injective_toKaroubiK : ∃ κ : PhasesModOdd σ →+ KaroubiK σ.twist,
    (∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
      P.IsBlochTransform T → κ (.mk P) = KaroubiK.ofGraded T) ∧
    Function.Injective κ ∧
    Set.range κ = Set.range (KaroubiK.ofGraded (τ := σ.twist)) ∧
    ((∀ g, σ.hamiltonian g = 1) → Function.Bijective κ) := by
  have := Fintype.ofFinite (σ.twist.sym ⧸ σ.twist.kernel)
  obtain ⟨Φ, hΦ⟩ := PhasesModOdd.exists_addEquiv_moduleClasses (σ := σ)
  obtain ⟨κ, hκ, hb⟩ := PhasesModOdd.exists_toKaroubiK (σ := σ)
  have e : κ = (ModuleClasses.toKaroubiK σ.twist).comp Φ.toAddMonoidHom :=
    PhasesModOdd.hom_ext fun P => (hκ P _ P.isBlochTransform_bandGraded).trans
      (((congrArg _ (hΦ P _ P.isBlochTransform_bandGraded)).trans
        (ModuleClasses.toKaroubiK_mk _)).symm)
  have hm : ∀ a, κ a ∈ gradedRangeAux σ.twist := fun a => by
    have h0 : (QuotientAddGroup.mk' (gradedRangeAux σ.twist)).comp κ = 0 :=
      PhasesModOdd.hom_ext fun P =>
        (QuotientAddGroup.eq_zero_iff (N := gradedRangeAux σ.twist) (κ (.mk P))).2
          ⟨_, (hκ P _ P.isBlochTransform_bandGraded).symm⟩
    exact (QuotientAddGroup.eq_zero_iff (κ a)).1 (DFunLike.congr_fun h0 a)
  have hr : Set.range κ = Set.range (KaroubiK.ofGraded (τ := σ.twist)) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact hm a
    · rintro _ ⟨T, rfl⟩
      have h := DFunLike.congr_fun e (Φ.symm (ModuleClasses.mk T))
      exact ⟨Φ.symm (ModuleClasses.mk T), h.trans
        ((congrArg (ModuleClasses.toKaroubiK σ.twist)
          (Φ.apply_symm_apply (ModuleClasses.mk T))).trans (ModuleClasses.toKaroubiK_mk T))⟩
  refine ⟨κ, hκ, ?_, ?_, hb⟩
  · rw [e]
    exact (injective_toKaroubiK σ.twist).comp Φ.injective
  first
  | exact hr
  | rw [e]
    ext k
    constructor
    · rintro ⟨a, rfl⟩
      have hs : κ a ∈ gradedRangeAux σ.twist :=
        hm a
      obtain ⟨T, hT⟩ := hs
      exact ⟨T, hT.trans (DFunLike.congr_fun e a)⟩
    · rintro ⟨T, rfl⟩
      exact ⟨Φ.symm (.mk T), (congrArg _ (Φ.apply_symm_apply _)).trans
        (GradedClasses.toKaroubiK_mk T)⟩

end RefinedNotions

end
