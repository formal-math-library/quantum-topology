/-
A chart adapted to a Heegaard splitting of a simply connected manifold gives a marking.
-/
import Canon.Lemmas.Casson.MarkingTransport
import Canon.Lemmas.Casson.SameChartMarkings
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.HeegaardVanKampen
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.TypeHandle
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# A marking from an adapted chart

Let `(H₁, H₂)` be a Heegaard splitting of positive genus `g` of a simply connected 3-manifold and
`ψ` an adapted chart whose unit disc misses the base point.  The surface less the open disc is
homeomorphic to the disc with `2 g` crossed bands, whose boundary circle is a product of
commutators of free generators of the fundamental group.  Filling the disc shows that these
generators give standard generators of the group of the surface.  By the theorem of Seifert and
van Kampen no nonzero functional kills the map of their first homology to that of the two
handlebodies, so after one generator of a handlebody is replaced by its inverse, if necessary,
they form a marking.

## Main results

* `Casson.exists_freeGroupBasis_puncturedSurface`: the basis of the group of the punctured
  surface and the standard generators it gives.
* `Casson.exists_isMarking_of_forall_eq_one`: the marking.
* `Casson.exists_isMarking_of_isDiscChart`: the case of a simply connected manifold.
-/

noncomputable section

open Set Topology Metric Matrix
open Casson.IsCassonOrientation
open scoped Manifold ContDiff unitInterval

namespace Casson

/-! ### Groups -/

/-- The first and second members of the pairs, as two copies of the index set. -/
def pairSides (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv x := by cases x <;> simp
  right_inv p := by
    obtain ⟨i, e⟩ := p
    fin_cases e <;> simp

variable {g : ℕ} {F G : Type*} [Group F] [Group G]

/-- Free generators in which the surface relator is a given element give two free bases of pairs
whose products of commutators are that element and its inverse. -/
theorem exists_freeGroupBasis_commutatorWord (e : F ≃* FreeGroup (Fin g ⊕ Fin g)) :
    (∃ c : FreeGroupBasis (Fin (2 * g)) F,
        commutatorWord c = e.symm (Surface.surfaceRelator g)) ∧
      ∃ c : FreeGroupBasis (Fin (2 * g)) F,
        commutatorWord c = (e.symm (Surface.surfaceRelator g))⁻¹ := by
  constructor
  · refine ⟨(FreeGroupBasis.ofRepr e).reindex ((pairSides g).trans (pairPlace g)), ?_⟩
    rw [commutatorWord_eq]
    unfold SU2Rep.commutatorProd Surface.surfaceRelator
    rw [List.take_of_length_le (by simp), map_list_prod, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [evenTerms_eq, oddTerms_eq, FreeGroupBasis.reindex_apply, Function.comp_apply,
      map_mul, map_inv, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    rfl
  · let sw : Fin g ⊕ Fin g ≃ Fin g ⊕ Fin g :=
      (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)
    refine ⟨(FreeGroupBasis.ofRepr e).reindex (sw.trans ((pairSides g).trans (pairPlace g))), ?_⟩
    rw [commutatorWord_eq]
    unfold SU2Rep.commutatorProd Surface.surfaceRelator
    rw [List.take_of_length_le (by simp), map_list_prod, List.map_ofFn, List.prod_inv_reverse,
      List.map_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply, List.length_ofFn,
      evenTerms_eq, oddTerms_eq, FreeGroupBasis.reindex_apply, map_mul, map_inv,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply, _root_.mul_inv_rev]
    have hr : ((⟨i, by simpa using h₁⟩ : Fin g).rev : Fin g) =
        ⟨g - 1 - i, by simp at h₁; omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
    simp [sw, pairSides, hr, mul_assoc]
    rfl

/-- A homomorphism with the universal property of the quotient by the normal closure of one
element is onto, and this normal closure is its kernel. -/
theorem surjective_and_ker_eq (j : F →* G) (γ : F) (hγ : j γ = 1)
    (huniv : ∀ f : F →* F ⧸ Subgroup.normalClosure {γ}, f γ = 1 →
      ∃ Ψ : G →* F ⧸ Subgroup.normalClosure {γ}, Ψ.comp j = f)
    (hext : ∀ Ψ₁ Ψ₂ : G →* G, Ψ₁.comp j = Ψ₂.comp j → Ψ₁ = Ψ₂) :
    Function.Surjective j ∧ j.ker = Subgroup.normalClosure {γ} := by
  have hle : Subgroup.normalClosure {γ} ≤ j.ker :=
    Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hγ)
  obtain ⟨Ψ, hΨ⟩ := huniv (QuotientGroup.mk' _)
    ((QuotientGroup.eq_one_iff γ).2 (Subgroup.subset_normalClosure rfl))
  have hid : (QuotientGroup.lift _ j hle).comp Ψ = MonoidHom.id G := by
    refine hext _ _ ?_
    rw [MonoidHom.comp_assoc, hΨ, MonoidHom.id_comp]
    ext a
    rfl
  refine ⟨fun y => ?_, le_antisymm (fun a ha => ?_) hle⟩
  · obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (Ψ y)
    refine ⟨a, ?_⟩
    calc j a = QuotientGroup.lift _ j hle (QuotientGroup.mk' _ a) := rfl
      _ = QuotientGroup.lift _ j hle (Ψ y) := by rw [ha]
      _ = y := DFunLike.congr_fun hid y
  · refine (QuotientGroup.eq_one_iff a).1 ?_
    calc ((a : F ⧸ Subgroup.normalClosure {γ})) = Ψ (j a) := (DFunLike.congr_fun hΨ a).symm
      _ = 1 := by rw [MonoidHom.mem_ker.1 ha, map_one]

/-- Conjugate elements have the same normal closure. -/
theorem normalClosure_singleton_eq_of_isConj {a b : F} (h : IsConj a b) :
    Subgroup.normalClosure ({a} : Set F) = Subgroup.normalClosure {b} := by
  have key : ∀ a k : F, Subgroup.normalClosure ({k * a * k⁻¹} : Set F) ≤
      Subgroup.normalClosure {a} := fun a k =>
    Subgroup.normalClosure_le_normal (singleton_subset_iff.2
      (Subgroup.normalClosure_normal.conj_mem a
        (Subgroup.subset_normalClosure (mem_singleton a)) k))
  obtain ⟨k, rfl⟩ := isConj_iff.1 h
  refine le_antisymm ?_ (key a k)
  have := key (k * a * k⁻¹) k⁻¹
  simpa [mul_assoc] using this

/-- A basis of pairs whose product of commutators generates the kernel of a surjection gives
standard generators. -/
theorem isStandardGenerators_of_ker_eq (c : FreeGroupBasis (Fin (2 * g)) F) (j : F →* G)
    (hj : Function.Surjective j) (hker : j.ker = Subgroup.normalClosure {commutatorWord c}) :
    SU2Rep.IsStandardGenerators (fun i => j (evenTerms c i)) fun i => j (oddTerms c i) := by
  let e := (c.reindex ((pairSides g).trans (pairPlace g)).symm).repr
  have he : ∀ x, e.symm (FreeGroup.of x) = c (pairPlace g (pairSides g x)) := fun x =>
    (e.symm_apply_eq).2 ((c.reindex ((pairSides g).trans (pairPlace g)).symm).repr_apply_coe x).symm
  have hlift : FreeGroup.lift (Sum.elim (fun i => j (evenTerms c i)) fun i => j (oddTerms c i)) =
      j.comp e.symm.toMonoidHom := by
    ext x
    cases x <;> simp [he, evenTerms_eq, oddTerms_eq, pairSides]
  refine ⟨?_, ?_⟩
  · rw [hlift]
    exact hj.comp e.symm.surjective
  · rw [hlift, ← MonoidHom.comap_ker, hker]
    refine (Subgroup.comap_normalClosure _ e.symm).symm.trans ?_
    refine congrArg _ ?_
    ext w
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, commutatorWord_eq,
      ← e.symm.apply_eq_iff_eq (y := SU2Rep.commutatorProd _ _ g)]
    rw [show e.symm (SU2Rep.commutatorProd _ _ g) = e.symm.toMonoidHom (SU2Rep.commutatorProd _ _ g)
      from rfl, SU2Rep.map_commutatorProd]
    simp [he, pairSides, ← funext (evenTerms_eq c), ← funext (oddTerms_eq c)]

/-- The exponent sums are the coordinates of the homomorphism to `ℤ` given by the values on the
basis. -/
theorem toAdd_lift_eq_sum (x : FreeGroupBasis (Fin g) F) (φ : Fin g → ℤ) (γ : F) :
    Multiplicative.toAdd (x.lift (fun i => Multiplicative.ofAdd (φ i)) γ) =
      ∑ i, φ i * exponentSum x γ i := by
  have key : x.lift (fun i => Multiplicative.ofAdd (φ i)) =
      ((AddMonoidHom.toMultiplicative
        (∑ i, (AddMonoidHom.mulLeft (φ i)).comp (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) i))).comp
          ((FreeGroup.lift fun j : Fin g => Multiplicative.ofAdd (Pi.single j (1 : ℤ))).comp
            x.repr.toMonoidHom)) := by
    refine x.ext_hom _ _ fun i => ?_
    apply Multiplicative.toAdd.injective
    simp [AddMonoidHom.finsetSum_apply, Pi.single_apply]
  rw [key]
  simp [exponentSum, AddMonoidHom.finsetSum_apply, mul_comm]

/-- Inverting one member of a free basis changes the sign of its exponent sum and keeps the
others. -/
theorem exists_freeGroupBasis_flip (x : FreeGroupBasis (Fin g) F) (k : Fin g) :
    ∃ x' : FreeGroupBasis (Fin g) F, ∀ γ i,
      exponentSum x' γ i = (if i = k then -1 else 1) * exponentSum x γ i := by
  classical
  let f : FreeGroup (Fin g) →* FreeGroup (Fin g) :=
    FreeGroup.lift fun i => if i = k then (FreeGroup.of i)⁻¹ else FreeGroup.of i
  have hf : f.comp f = MonoidHom.id _ := by
    ext i
    by_cases h : i = k <;> simp [f, h]
  refine ⟨FreeGroupBasis.ofRepr (x.repr.trans (MonoidHom.toMulEquiv f f hf hf)), fun γ i => ?_⟩
  let L : FreeGroup (Fin g) →* Multiplicative (Fin g → ℤ) :=
    FreeGroup.lift fun j : Fin g => Multiplicative.ofAdd (Pi.single j (1 : ℤ))
  have key : ((Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) i).toMultiplicative.comp L).comp f =
      (((AddMonoidHom.mulLeft (if i = k then (-1 : ℤ) else 1)).comp
        (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) i)).toMultiplicative).comp L := by
    ext j
    by_cases hj : j = k <;> by_cases hi : i = k <;> simp [f, L, hj, hi, Pi.single_apply]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun key (x.repr γ))

/-- A homology matrix whose rows are independent can be made positive. -/
theorem exists_isPositiveBasis {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂] (hg : 0 < g)
    (c : FreeGroupBasis (Fin (2 * g)) F) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) (j₁ : F →* G₁) (j₂ : F →* G₂)
    (h : ∀ (f₁ : G₁ →* Multiplicative ℤ) (f₂ : G₂ →* Multiplicative ℤ),
      f₁.comp j₁ = f₂.comp j₂ → f₁ = 1 ∧ f₂ = 1) :
    ∃ x₁' : FreeGroupBasis (Fin g) G₁, IsPositiveBasis c x₁' x₂ j₁ j₂ := by
  have hdet : (homologyMatrix c x₁ x₂ j₁ j₂).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    let φ₁ : Fin g → ℤ := fun i => v ⟨i, by omega⟩
    let φ₂ : Fin g → ℤ := fun i => -v ⟨g + i, by omega⟩
    have e : (x₁.lift fun i => Multiplicative.ofAdd (φ₁ i)).comp j₁ =
        (x₂.lift fun i => Multiplicative.ofAdd (φ₂ i)).comp j₂ := by
      refine c.ext_hom _ _ fun s => Multiplicative.toAdd.injective ?_
      simp only [MonoidHom.comp_apply, toAdd_lift_eq_sum]
      have hs := congrFun hv s
      simp only [vecMul, dotProduct, Pi.zero_apply] at hs
      rw [← (finCongr (two_mul g).symm).sum_comp, Fin.sum_univ_add] at hs
      simp [homologyMatrix, Fin.castAdd, Fin.castLE, Fin.natAdd] at hs
      simp [φ₁, φ₂]
      linarith
    obtain ⟨e₁, e₂⟩ := h _ _ e
    refine hv0 (funext fun q => ?_)
    by_cases hq : (q : ℕ) < g
    · have := congrArg Multiplicative.toAdd (DFunLike.congr_fun e₁ (x₁ ⟨q, hq⟩))
      simpa [φ₁] using this
    · have := congrArg Multiplicative.toAdd (DFunLike.congr_fun e₂ (x₂ ⟨q - g, by omega⟩))
      simpa [φ₂, show g + ((q : ℕ) - g) = q by omega] using this
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · obtain ⟨x₁', hx⟩ := exists_freeGroupBasis_flip x₁ ⟨0, hg⟩
    refine ⟨x₁', ?_⟩
    have hrow : homologyMatrix c x₁' x₂ j₁ j₂ = (homologyMatrix c x₁ x₂ j₁ j₂).updateRow
        ⟨0, by omega⟩ ((-1 : ℤ) • (homologyMatrix c x₁ x₂ j₁ j₂) ⟨0, by omega⟩) := by
      ext q s
      rw [Matrix.updateRow_apply]
      by_cases hq : (q : ℕ) < g
      · by_cases hq0 : (q : ℕ) = 0
        · rw [show q = ⟨0, by omega⟩ from Fin.ext hq0]
          simp [homologyMatrix, hx, hg]
        · simp [homologyMatrix, hx, hq, Fin.ext_iff, hq0]
      · simp [homologyMatrix, hq, Fin.ext_iff, show (q : ℕ) ≠ 0 by omega]
    unfold IsPositiveBasis
    rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    linarith
  · exact ⟨x₁, hpos⟩

/-! ### The punctured surface -/

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {x₀ : M}

omit [T2Space M] in
/-- The disc of an adapted chart on the surface, reflected, so that its circle is the boundary
loop. -/
theorem exists_surfaceDisc (hψ : IsDiscChart o H₁ H₂ ψ) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → ↥(H₁ ∩ H₂), IsOpenEmbedding D ∧
      (∀ z : Circle, (D (Surface.circlePlane z) : M) = boundaryLoop ψ z) ∧
        ∀ x : ↥(H₁ ∩ H₂), x ∈ (D '' ball 0 1)ᶜ ↔ (x : M) ∈ puncturedSurface H₁ H₂ ψ := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.trans Complex.conjLIE.toHomeomorph
  have hL : ∀ v, L v = ⟨v 0, -v 1⟩ := fun v => by
    simp [L, Complex.orthonormalBasisOneI, Complex.ext_iff]
  refine ⟨fun v => planeMap hψ (L v), (isOpenEmbedding_planeMap hψ).comp L.isOpenEmbedding,
    fun z => by simp [hL, coe_planeMap, boundaryLoop, Surface.circlePlane], fun x => ?_⟩
  rw [puncturedSurface, mem_compl_iff, mem_sdiff, and_iff_right x.2, not_iff_not]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨!₂[(L v).re, (L v).im, 0], ⟨by simp, ?_⟩, (coe_planeMap hψ _).symm⟩
    rw [norm_planePoint, hL, Complex.norm_eq_sqrt_sq_add_sq, neg_sq]
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hv
    simpa using hv
  · rintro ⟨v, ⟨hv2, hv⟩, hvx⟩
    refine ⟨!₂[v 0, -v 1], ?_, Subtype.ext ?_⟩
    · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hv2] at hv
      simpa using hv
    · rw [← hvx, coe_planeMap]
      congr 1
      ext i
      fin_cases i <;> simp [hL, hv2]

omit [T2Space M] in
/-- The boundary loop of the disc of an adapted chart, as a loop on the punctured surface. -/
theorem exists_loop_eq_boundaryLoop (hψ : IsDiscChart o H₁ H₂ ψ) :
    ∃ ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)), ∀ z : Circle, (ℓ z : M) = boundaryLoop ψ z := by
  obtain ⟨D, hD, hDc, hmem⟩ := exists_surfaceDisc hψ
  have hℓm : ∀ z : Circle, boundaryLoop ψ z ∈ puncturedSurface H₁ H₂ ψ := fun z => by
    rw [← hDc]
    refine (hmem _).1 ?_
    rintro ⟨v, hv, hve⟩
    rw [hD.injective hve, mem_ball_zero_iff, Surface.norm_circlePlane] at hv
    exact lt_irrefl _ hv
  exact ⟨⟨fun z => ⟨boundaryLoop ψ z, hℓm z⟩,
    ((continuous_subtype_val.comp (hD.continuous.comp Surface.continuous_circlePlane)).congr
      hDc).subtype_mk _⟩, fun z => rfl⟩

/-- The punctured surface of an adapted chart of a splitting of positive genus has a free basis
whose product of commutators is the boundary circle and whose images are standard generators of
the group of the surface. -/
theorem exists_freeGroupBasis_puncturedSurface (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hg : 0 < g) (hψ : IsDiscChart o H₁ H₂ ψ) (hP : x₀ ∈ puncturedSurface H₁ H₂ ψ) :
    ∃ (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩)),
      (∀ z : Circle, (ℓ z : M) = boundaryLoop ψ z) ∧
      FundamentalGroup.RepresentsLoop (commutatorWord c) ℓ ∧
      Function.Surjective (FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩) ∧
      SU2Rep.IsStandardGenerators
        (fun i => FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ (evenTerms c i))
        (fun i => FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ (oddTerms c i)) := by
  obtain ⟨D, hD, hDc, hmem⟩ := exists_surfaceDisc hψ
  obtain ⟨ℓ, hℓ⟩ := exists_loop_eq_boundaryLoop hψ
  -- the model
  have hM := Surface.BandModel.isMarked_carrier hg
  obtain ⟨γ, hγc, hγi, hγr, hγl⟩ := hM.isClosedChain.exists_circle
  have hγu : ∀ z, γ z ∈ ⋃ a ∈ Surface.BandModel.chain g, range a := fun z => hγr ▸ mem_range_self z
  have hγA : ∀ z, γ z ∈ Surface.BandModel.carrier g := fun z => by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hγu z)
    exact hM.subset a ha hza
  let γ' : C(Circle, ↥(Surface.BandModel.carrier g)) :=
    ⟨fun z => ⟨γ z, hγA z⟩, hγc.subtype_mk _⟩
  obtain ⟨e, he⟩ := Surface.BandModel.exists_mulEquiv_circleLoop hg γ' fun i hi s => by
    show γ _ = _
    rw [← hγl i hi s, mul_div_assoc]
  have hD' : Pairwise fun i j : Fin (1 + 0) =>
      Disjoint (D '' closedBall 0 1) (D '' closedBall 0 1) :=
    fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  obtain ⟨Hh, ε, hHh⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles
    (k := 1) (m := 0) hM.isOfType (γ := fun _ => γ') (fun _ => γ'.continuous)
    (fun _ z z' h => hγi (congrArg Subtype.val h))
    (fun _ z => hM.not_isPlanarAt _ (hγu z))
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hs.nonempty_homeomorph_inter_standard
    (E := fun _ => D) (fun _ => hD) hD'
  have hU : (⋃ _j : Fin (1 + 0), D '' ball 0 1) = D '' ball 0 1 :=
    haveI : Nonempty (Fin (1 + 0)) := ⟨0⟩
    iUnion_const _
  let eP : ↥(⋃ _j : Fin (1 + 0), D '' ball 0 1)ᶜ ≃ₜ ↥(puncturedSurface H₁ H₂ ψ) :=
    { toFun := fun x => ⟨x.1.1, (hmem x.1).1 fun h => x.2 (hU.symm.subset h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => (hmem ⟨x.1, x.2.1⟩).2 x.2 (hU.subset h)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let Θ : ↥(Surface.BandModel.carrier g) ≃ₜ ↥(puncturedSurface H₁ H₂ ψ) := Hh.trans eP
  let Θ' : C(↥(Surface.BandModel.carrier g), ↥(puncturedSurface H₁ H₂ ψ)) := (Θ : C(_, _))
  have hΘγ : ∀ z, Θ' (γ' z) = ℓ (z ^ ((ε 0 : ℤˣ) : ℤ)) := fun z => Subtype.ext
    (((congrArg Subtype.val (hHh 0 z)).trans (hDc _)).trans (hℓ _).symm)
  -- base points
  have : PathConnectedSpace ↥(Surface.BandModel.carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.BandModel.isPathConnected_carrier g)
  have : PathConnectedSpace ↥(puncturedSurface H₁ H₂ ψ) :=
    Θ.surjective.pathConnectedSpace Θ.continuous
  let p₀ : Path (⟨x₀, hP⟩ : ↥(puncturedSurface H₁ H₂ ψ)) (Θ' (γ' 1)) :=
    PathConnectedSpace.somePath _ _
  let Te := FundamentalGroup.fundamentalGroupMulEquivOfPath p₀
  let Θe : FundamentalGroup ↥(Surface.BandModel.carrier g) (γ' 1) ≃*
      FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) (Θ' (γ' 1)) :=
    MulEquiv.ofBijective (FundamentalGroup.map Θ' (γ' 1))
      (FundamentalGroup.map_homeomorph_bijective Θ (γ' 1))
  let e' : FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩ ≃*
      FreeGroup (Fin g ⊕ Fin g) := (Te.trans Θe.symm).trans e
  have hW : FundamentalGroup.RepresentsLoop (e'.symm (Surface.surfaceRelator g)) (Θ'.comp γ') := by
    rw [← FundamentalGroup.representsLoop_mulEquivOfPath_iff p₀]
    have h1 : Te (e'.symm (Surface.surfaceRelator g)) =
        FundamentalGroup.map Θ' (γ' 1) (FundamentalGroup.circleClass γ') := by
      rw [← he]
      simp only [e', MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_symm,
        MulEquiv.apply_symm_apply]
      rfl
    show FundamentalGroup.RepresentsLoop (Te _) _
    rw [h1]
    exact (FundamentalGroup.representsLoop_circleClass γ').map Θ'
  obtain ⟨⟨c, hc⟩, c', hc'⟩ := exists_freeGroupBasis_commutatorWord e'
  obtain ⟨c, hcℓ⟩ : ∃ c : FreeGroupBasis (Fin (2 * g))
      (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩),
      FundamentalGroup.RepresentsLoop (commutatorWord c) ℓ := by
    rcases Int.units_eq_one_or (ε 0) with h1 | h1
    · refine ⟨c, ?_⟩
      have : Θ'.comp γ' = ℓ := ContinuousMap.ext fun z => (hΘγ z).trans (by simp [h1])
      rw [hc, ← this]
      exact hW
    · refine ⟨c', ?_⟩
      rw [hc']
      exact hW.inv fun z => ((hΘγ z⁻¹).trans (by simp [h1])).symm
  -- filling the disc
  let b₁ : ↥(puncturedSurface H₁ H₂ ψ) := ℓ 1
  have hι : IsEmbedding (toSurfaceMap H₁ H₂ ψ) :=
    IsEmbedding.inclusion fun _ hy => hy.1
  have hrange : range (toSurfaceMap H₁ H₂ ψ) = (D '' ball 0 1)ᶜ := by
    ext x
    rw [hmem]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨hkill, hfill⟩ := Surface.existsUnique_monoidHom_of_compl_disc D hD
    (toSurfaceMap H₁ H₂ ψ) hι hrange ℓ (fun z => Subtype.ext ((hℓ z).trans (hDc z).symm))
    (FundamentalGroup.circleLoop ℓ) fun _ => rfl
  let p : Path (⟨x₀, hP⟩ : ↥(puncturedSurface H₁ H₂ ψ)) b₁ := PathConnectedSpace.somePath _ _
  let T := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let j := FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩
  let TS := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (p.map (toSurfaceMap H₁ H₂ ψ).continuous)
  have hnat : ∀ α, FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) b₁ (T α) = TS (j α) := fun α =>
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ p α
  let γ₀ := T.symm (FundamentalGroup.circleClass ℓ)
  have hγ₀ : FundamentalGroup.RepresentsLoop γ₀ ℓ := ⟨p, T.apply_symm_apply _⟩
  have hj0 : j γ₀ = 1 := TS.injective (by
    rw [← hnat, map_one, show T γ₀ = FundamentalGroup.circleClass ℓ from T.apply_symm_apply _]
    exact hkill)
  obtain ⟨hsurj, hker⟩ := surjective_and_ker_eq j γ₀ hj0 (fun f hf => by
    obtain ⟨Ψ, hΨ, -⟩ := hfill (f.comp T.symm.toMonoidHom) hf
    refine ⟨Ψ.comp TS.toMonoidHom, MonoidHom.ext fun α => ?_⟩
    show Ψ (TS (j α)) = f α
    rw [← hnat]
    exact (DFunLike.congr_fun hΨ (T α)).trans (congrArg f (T.symm_apply_apply α)))
    (fun Ψ₁ Ψ₂ h => by
      have key := (hfill ((Ψ₂.comp TS.symm.toMonoidHom).comp
        (FundamentalGroup.map (toSurfaceMap H₁ H₂ ψ) b₁)) (by
          rw [MonoidHom.comp_apply, hkill, map_one])).unique (y₁ := Ψ₁.comp TS.symm.toMonoidHom)
        (MonoidHom.ext fun β => by
          obtain ⟨α, rfl⟩ := T.surjective β
          show Ψ₁ (TS.symm _) = Ψ₂ (TS.symm _)
          rw [hnat, TS.symm_apply_apply]
          exact DFunLike.congr_fun h α) rfl
      refine MonoidHom.ext fun α => ?_
      simpa using DFunLike.congr_fun key (TS α))
  refine ⟨ℓ, c, hℓ, hcℓ, hsurj, isStandardGenerators_of_ker_eq c j hsurj ?_⟩
  rw [hker]
  exact normalClosure_singleton_eq_of_isConj (hγ₀.isConj hcℓ)

/-- **A marking from an adapted chart.**  Let a Heegaard splitting of positive genus be such that
homomorphisms of the groups of the two pieces to the integers are trivial if they agree on the
surface.  Every adapted chart whose unit disc misses the base point has a marking, whose basis gives
standard generators of the group of the surface. -/
theorem exists_isMarking_of_forall_eq_one
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hg : 0 < g) (hψ : IsDiscChart o H₁ H₂ ψ)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (hP : x₀ ∈ puncturedSurface H₁ H₂ ψ)
    (hone : ∀ (f₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* Multiplicative ℤ)
      (f₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* Multiplicative ℤ),
      f₁.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C(↥(H₁ ∩ H₂), ↥H₁)) ⟨x₀, hx₀⟩) =
      f₂.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(H₁ ∩ H₂), ↥H₂)) ⟨x₀, hx₀⟩) → f₁ = 1 ∧ f₂ = 1) :
    ∃ (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hP ℓ c x₁ x₂ ∧
        SU2Rep.IsStandardGenerators
          (fun i => FundamentalGroup.map
            (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
              C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (evenTerms c i))
          (fun i => FundamentalGroup.map
            (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
              C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (oddTerms c i)) := by
  obtain ⟨ℓ, c, hℓ, hcℓ, hsurj, hgen⟩ :=
    exists_freeGroupBasis_puncturedSurface hs hg hψ hP
  -- free bases of the groups of the pieces
  have basis : ∀ {H : Set M} (_e : ↥H ≃ₜ ↥(Manifold3.handlebody g)) (x : ↥H),
      Nonempty (FreeGroupBasis (Fin g) (FundamentalGroup ↥H x)) := by
    intro H e x
    obtain ⟨φ, -, -⟩ := Manifold3.exists_isHandleCrossing g
    have : PathConnectedSpace ↥(Manifold3.handlebody g) :=
      isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
    exact ⟨FreeGroupBasis.ofRepr ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) x)
      (FundamentalGroup.map_homeomorph_bijective e x)).trans
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath (e x) _)).trans φ))⟩
  obtain ⟨e₁, -⟩ := hs.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := hs.exists_homeomorph_snd
  obtain ⟨x₁⟩ := basis e₁ ⟨x₀, hx₀.1⟩
  obtain ⟨x₂⟩ := basis e₂ ⟨x₀, hx₀.2⟩
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  obtain ⟨x₁', hpos⟩ := exists_isPositiveBasis hg c x₁ x₂
    (FundamentalGroup.map
      (⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ :
        C(↥(puncturedSurface H₁ H₂ ψ), ↥H₁)) ⟨x₀, hP⟩)
    (FundamentalGroup.map
      (⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ :
        C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂)) ⟨x₀, hP⟩) fun f₁ f₂ hf => by
      refine hone f₁ f₂ (MonoidHom.ext fun α => ?_)
      obtain ⟨β, rfl⟩ := hsurj α
      refine ((congrArg f₁ ?_).trans (DFunLike.congr_fun hf β)).trans (congrArg f₂ ?_)
      · exact (FundamentalGroup.map_comp_apply i₁ (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ β).symm
      · exact FundamentalGroup.map_comp_apply i₂ (toSurfaceMap H₁ H₂ ψ) ⟨x₀, hP⟩ β
  exact ⟨ℓ, c, x₁', x₂, ⟨hψ, hℓ, (fromPath_symm_polygonLoop (c := ⇑c)).symm ▸ hcℓ, hpos⟩, hgen⟩

/-- **A marking from an adapted chart.**  For a Heegaard splitting of positive genus of a simply
connected manifold, every adapted chart whose unit disc misses the base point has a marking,
whose basis gives standard generators of the group of the surface. -/
theorem exists_isMarking_of_isDiscChart [SimplyConnectedSpace M]
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hg : 0 < g) (hψ : IsDiscChart o H₁ H₂ ψ)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (hP : x₀ ∈ puncturedSurface H₁ H₂ ψ) :
    ∃ (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hP ℓ c x₁ x₂ ∧
        SU2Rep.IsStandardGenerators
          (fun i => FundamentalGroup.map
            (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
              C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (evenTerms c i))
          (fun i => FundamentalGroup.map
            (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
              C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (oddTerms c i)) :=
  exists_isMarking_of_forall_eq_one hs hg hψ hx₀ hP (hs.eq_one_of_simplyConnected hx₀)

end Casson
