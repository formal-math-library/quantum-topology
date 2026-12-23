/-
Tests for the Johnson filtration of homology cylinders.
-/
import Canon.HomologyCylinder.Johnson
import Canon.HomologyCylinder.Surface.Sanity
import Canon.Lemmas.HomologyCylinder.ClassesMonoid
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.SurfaceTop

/-!
# Tests for the maps of fundamental groups and the Johnson filtration of cylinders

The two maps push loops forward along the two embeddings and are bijective on nilpotent
quotients.  `H[1]` is everything, `H[2]` is read on the first homology, and the terms decrease,
depend on the class alone and not on the base point, are closed under products and restrict to
the Johnson filtration of the mapping class group.
-/

noncomputable section

namespace HomologyCylinder.JohnsonTests

open CategoryTheory AlgebraicTopology TopManifold Set

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- A homeomorphism is bijective on fundamental groups at any name of the image point. -/
theorem bijective_mapOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {x : X} {y : Y} (hy : h x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq (h : C(X, Y)) hy) := by
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl]
  exact FundamentalGroup.map_homeomorph_bijective h x

/-- The top map pushes a loop forward along the top embedding. -/
theorem piPlus_mk (M : HomologyCylinder S) (γ : Path S.basepoint S.basepoint) :
    M.piPlus (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map M.plus.continuous)) :=
  rfl

/-- The bottom map pushes a loop forward along the bottom embedding, at the same base point. -/
theorem piMinus_mk (M : HomologyCylinder S) (γ : Path S.basepoint S.basepoint) :
    M.piMinus (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map M.minus.continuous).cast
        (M.eq_on_boundary S.basepoint S.basepoint_mem)
        (M.eq_on_boundary S.basepoint S.basepoint_mem))) := by
  rw [piMinus, FundamentalGroup.mapOfEq_apply]
  rfl

/-- Both maps are bijective on the nilpotent quotients. -/
theorem bijective_quotientMaps (M : HomologyCylinder S) (k : ℕ) :
    Function.Bijective (QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ k)) ∧
      Function.Bijective (QuotientGroup.map _ _ M.piMinus
          (Group.lowerCentralSeries_le_comap _ k)) := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  exact M.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two k

/-- In a mapping cylinder the top map is the bottom map after `φ_*`. -/
theorem piPlus_mappingCylinder {φ : S.homeoGroup} {M : HomologyCylinder S}
    (h : IsMappingCylinder φ M) : M.piPlus = M.piMinus.comp (S.piMap
        (QuotientGroup.mk φ)).1.toMonoidHom :=
  piPlus_eq_piMinus_comp_piMap h

/-- Membership in `H[n]`: the two images of every loop agree modulo `Γ_n`, where `Γ_1` is the
whole group. -/
theorem inJohnsonTerm_iff (M : HomologyCylinder S) (n : ℕ) :
    M.InJohnsonTerm n ↔ ∀ x, (M.piMinus x)⁻¹ * M.piPlus x ∈
      (⊤ : Subgroup (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries
        (n - 1) := by
  constructor
  · intro h x
    exact QuotientGroup.eq.1 (DFunLike.congr_fun h (QuotientGroup.mk x)).symm
  · exact fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
      (QuotientGroup.eq.2 (h x)).symm)

/-- `H[1]` is everything, and so is the term of index `0`; the terms decrease. -/
theorem inJohnsonTerm_one_and_antitone (M : HomologyCylinder S) :
    M.InJohnsonTerm 1 ∧ M.InJohnsonTerm 0 ∧
      ∀ j n : ℕ, j ≤ n → M.InJohnsonTerm n → M.InJohnsonTerm j :=
  ⟨(inJohnsonTerm_iff M 1).2 fun _ => Subgroup.mem_top _,
    (inJohnsonTerm_iff M 0).2 fun _ => Subgroup.mem_top _, fun j n hjn h =>
      (inJohnsonTerm_iff M j).2 fun x => Subgroup.lowerCentralSeries_antitone _
        (Nat.sub_le_sub_right hjn 1) ((inJohnsonTerm_iff M n).1 h x)⟩

/-- `H[2]` consists of the cylinders whose two embeddings act alike on the first homology. -/
theorem inJohnsonTerm_two_iff (M : HomologyCylinder S) :
    M.InJohnsonTerm 2 ↔ ∀ x,
      ((singularHomologyB ℤ 1).map (TopCat.ofHom M.plus)).hom (S.homologyClass x) =
        ((singularHomologyB ℤ 1).map (TopCat.ofHom M.minus)).hom (S.homologyClass x) := by
  have := M.pathConnectedSpace_carrier
  have nat : ∀ (f : C(S.carrier, M.carrier)) (y : M.carrier) (hy : f S.basepoint = y) x,
      ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom (S.homologyClass x) =
        Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) y
          (Additive.ofMul (FundamentalGroup.mapOfEq f hy x)) := by
    rintro f - rfl x
    rw [FundamentalGroup.mapOfEq_rfl]
    exact Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) f S.basepoint (Additive.ofMul x)
  rw [inJohnsonTerm_iff]
  refine forall_congr' fun x => ?_
  rw [nat M.plus _ rfl x,
    nat M.minus _ (M.eq_on_boundary S.basepoint S.basepoint_mem).symm x,
    FundamentalGroup.mapOfEq_rfl]
  refine Iff.trans ?_ (Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (M.plus S.basepoint) _ _).symm
  rw [eq_comm (a := Abelianization.of _)]
  refine Iff.trans ?_ QuotientGroup.eq.symm
  rw [Subgroup.top_lowerCentralSeries_one]
  rfl

/-- A mapping cylinder lies in `H[k + 1]` exactly when the mapping class lies in the `k`-th term
of Johnson's filtration. -/
theorem inJohnsonTerm_mappingCylinder_iff {φ : S.homeoGroup} {M : HomologyCylinder S}
    (h : IsMappingCylinder φ M) (k : ℕ) : M.InJohnsonTerm (k + 1) ↔ S.InJohnsonTerm k φ := by
  constructor
  · intro hM
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
      (bijective_quotientMaps M k).2.1 ?_)
    exact (congrArg QuotientGroup.mk (DFunLike.congr_fun (piPlus_mappingCylinder h) x)).symm.trans
      (DFunLike.congr_fun hM (QuotientGroup.mk x))
  · intro hS
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)
    refine (congrArg QuotientGroup.mk (DFunLike.congr_fun (piPlus_mappingCylinder h) x)).trans ?_
    exact congrArg (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ k))
      (DFunLike.congr_fun hS (QuotientGroup.mk x))

/-- The trivial cylinder is in every term. -/
theorem inJohnsonTerm_trivial {M : HomologyCylinder S} (h : IsMappingCylinder 1 M) (n : ℕ) :
    M.InJohnsonTerm n :=
  (inJohnsonTerm_one_and_antitone M).2.2 n (n + 1) (Nat.le_succ n)
    ((inJohnsonTerm_mappingCylinder_iff h n).2
      ((Surface.OneBoundary.Sanity.inJohnsonTerm_one_and_antitone S).1 n))

/-- Some cylinder is outside `H[2]`. -/
theorem exists_not_inJohnsonTerm_two :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S), ¬M.InJohnsonTerm 2 := by
  obtain ⟨S, φ, hn, -⟩ := Surface.OneBoundary.Sanity.exists_twist_nontrivial
  obtain ⟨M, hM⟩ := exists_isMappingCylinder φ
  exact ⟨S, M, fun h => hn ((inJohnsonTerm_mappingCylinder_iff hM 1).1 h)⟩

/-- `H[1]` contains a cylinder whose two maps differ in the abelianisation. -/
theorem exists_inJohnsonTerm_one_nontrivial :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S) (x : _), M.InJohnsonTerm 1 ∧
      (M.piMinus x)⁻¹ * M.piPlus x ∉
        (⊤ : Subgroup (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries 1 := by
  obtain ⟨S, M, h⟩ := exists_not_inJohnsonTerm_two
  obtain ⟨x, hx⟩ := not_forall.1 fun H => h ((inJohnsonTerm_iff M 2).2 H)
  exact ⟨S, M, x, (inJohnsonTerm_one_and_antitone M).1, hx⟩

/-- Some cylinder is in `H[3]` and not in `H[4]`. -/
theorem exists_inJohnsonTerm_three_not_four :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S),
      M.InJohnsonTerm 3 ∧ ¬M.InJohnsonTerm 4 := by
  obtain ⟨S, φ, -, h2, h3, -⟩ := Surface.OneBoundary.Sanity.exists_inJohnsonTerm_ne_one
  obtain ⟨M, hM⟩ := exists_isMappingCylinder φ
  exact ⟨S, M, (inJohnsonTerm_mappingCylinder_iff hM 2).2 h2,
    fun h => h3 ((inJohnsonTerm_mappingCylinder_iff hM 3).1 h)⟩

/-- The filtration does not depend on the base point on the circle. -/
theorem inJohnsonTerm_basepoint (M : HomologyCylinder S) {q : S.carrier}
    (hq : q ∈ manifoldBoundary 2 S.carrier)
    (M' : HomologyCylinder ({ S with basepoint := q, basepoint_mem := hq } :
      Surface.OneBoundary g))
    (h : M.carrier ≃ₜ M'.carrier) (hp : ∀ x, h (M.plus x) = M'.plus x)
    (hm : ∀ x, h (M.minus x) = M'.minus x) (n : ℕ) :
    M'.InJohnsonTerm n ↔ M.InJohnsonTerm n := by
  obtain ⟨γ, hx, -, -, hrange, -⟩ := S.exists_boundaryBasis
  obtain ⟨z, rfl⟩ : q ∈ range γ := hrange ▸ hq
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let p : Path S.basepoint (γ z) := ((PathConnectedSpace.somePath 1 z).map γ.continuous).cast
    hx.symm rfl
  have hp' : ∀ t, p t ∈ S.boundary := fun t => by
    rw [← hrange]
    exact Set.mem_range_self _
  let j : C(M.carrier, M'.carrier) := h
  let P : Path (M'.plus S.basepoint) (M'.plus (γ z)) := p.map M'.plus.continuous
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath P
  have hb : M'.minus S.basepoint = M'.plus S.basepoint :=
    (M'.eq_on_boundary _ S.basepoint_mem).symm
  have e1 : ∀ x, M'.piPlus (e x) = E (FundamentalGroup.mapOfEq j (hp _) (M.piPlus x)) := fun x => by
    have h1 := mapOfEq_comp_piPlus M j M'.plus hp (hp S.basepoint) rfl
    rw [show M'.piPlus (e x) = FundamentalGroup.mapOfEq M'.plus rfl (e x) by
      rw [FundamentalGroup.mapOfEq_rfl]; rfl]
    rw [Surface.OneBoundary.Sanity.mapOfEq_fundamentalGroupMulEquivOfPath M'.plus p rfl rfl P
      (fun _ => rfl) x, ← DFunLike.congr_fun h1 x]
    rfl
  have e2 : ∀ x, M'.piMinus (e x) = E (FundamentalGroup.mapOfEq j (hp _) (M.piMinus x)) :=
      fun x => by
    have h1 := mapOfEq_comp_piMinus M j M'.minus hm (hp S.basepoint) hb
    refine (Surface.OneBoundary.Sanity.mapOfEq_fundamentalGroupMulEquivOfPath M'.minus p hb
      (M'.eq_on_boundary _ hq).symm P (fun t => (M'.eq_on_boundary _ (hp' t)).symm) x).trans ?_
    rw [← DFunLike.congr_fun h1 x]
    rfl
  have hj : Function.Bijective (FundamentalGroup.mapOfEq j (hp S.basepoint)) :=
    bijective_mapOfEq h (hp S.basepoint)
  let F := (MulEquiv.ofBijective _ hj).trans E
  have hlow : ((⊤ : Subgroup (FundamentalGroup M.carrier
      (M.plus S.basepoint))).lowerCentralSeries (n - 1)).map F.toMonoidHom =
      (⊤ : Subgroup (FundamentalGroup M'.carrier (M'.plus (γ z)))).lowerCentralSeries (n - 1) := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ F.surjective]
  refine (inJohnsonTerm_iff M' n).trans (Iff.trans ?_ (inJohnsonTerm_iff M n).symm)
  refine e.toEquiv.forall_congr_right.symm.trans (forall_congr' fun x => ?_)
  change (M'.piMinus (e x))⁻¹ * M'.piPlus (e x) ∈ _ ↔ _
  rw [e1, e2, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← hlow]
  exact Subgroup.mem_map_iff_mem F.injective

/-- The two maps differ for some cylinder. -/
theorem exists_piPlus_ne_piMinus :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S), M.piPlus ≠ M.piMinus := by
  obtain ⟨S, M, h⟩ := exists_not_inJohnsonTerm_two
  exact ⟨S, M, fun e => h (congrArg (fun f => (QuotientGroup.map _ _ f
      (Group.lowerCentralSeries_le_comap _ 1))) e)⟩

/-- Membership depends on the class only and is preserved by products. -/
theorem inJohnsonTerm_equivalent_and_product (k : ℕ) :
    (∀ M N : HomologyCylinder S, Equivalent M N → M.InJohnsonTerm k → N.InJohnsonTerm k) ∧
      ∀ M N P : HomologyCylinder S, IsProduct M N P → M.InJohnsonTerm k → N.InJohnsonTerm k →
        P.InJohnsonTerm k := by
  rcases k with _ | k
  · exact ⟨fun _ N _ _ => (inJohnsonTerm_one_and_antitone N).2.1,
      fun _ _ P _ _ _ => (inJohnsonTerm_one_and_antitone P).2.1⟩
  obtain ⟨inst, c, hmul, hone, hc⟩ := exists_monoid_classes S
  let := inst
  obtain ⟨ρ, C, -, -, hC, -⟩ := exists_johnsonFiltration bijective_quotientMaps c exists_isProduct
    hmul exists_isMappingCylinder hone hc
  refine ⟨fun M N e hM => (hC N k).1.1 ?_, fun M N P h hM hN => (hC P k).1.1 ?_⟩
  · exact (Quotient.sound e : (⟦M⟧ : Classes S) = ⟦N⟧) ▸ (hC M k).1.2 hM
  · exact hmul N M P h ▸ mul_mem ((hC N k).1.2 hN) ((hC M k).1.2 hM)

end HomologyCylinder.JohnsonTests

end
