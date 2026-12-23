/-
Tests for the isomorphism between a fusion of two vacuum sectors and a vacuum sector.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.VacuumFusionChoices
import Canon.Lemmas.Supplements.ConformalNets.LeftMoves
import Canon.Lemmas.FurtherNotions.ConformalNets.LineFusions
import Canon.Lemmas.FurtherNotions.ConformalNets.ScalarFusion
import Canon.Lemmas.FurtherNotions.ConformalNets.Transposition
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedExpansion
import Canon.Lemmas.FurtherNotions.ConformalNets.VacuumMultiples
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.FusedStandardForm
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.PositiveIsometry
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.SquareRoot
import Canon.FieldTheoryResults.ConformalNets.Functors.Sanity
import Canon.FieldTheoryResults.ConformalNets.VacuumFusion
import Canon.Lemmas.AdditionalLemmas.ConformalNets.VacuumFusionSign

/-!
# Tests for the fusion of two vacuum sectors

* For every choice of operations there is exactly one isomorphism. Its components form a natural
  isomorphism of functors, it is associative and it respects the modular conjugations. No other
  multiple of a component is positive.
* It is the canonical unitary between two standard forms of the fused defect, the fusion of those of
  the two defects and the chosen one, and there is a formula for it on products of positive vectors.
* At an identity defect it is the unit isomorphism of Connes fusion. It does not depend on the
  choice of standard spaces and cones, and these decide no more than signs.
* Over the trivial net it is the isomorphism of `L²M ⊗ L²N` with `L²(M ⊗ N)`: products of positive
  vectors are positive.
* A map from `ℂ` is completely positive if it sends `1` into the cone, the maps `x J x J` of a
  standard space are, and the transposition of matrices is not.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.VacuumFusionTests

open CategoryTheory ConformalNet VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open ConformalNet.ZeroDefect FurtherNotions.ConformalNets LineFusions
open scoped InnerProductSpace ComplexConjugate ComplexOrder TensorProduct

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section ConeMaps

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra L}

/-- A completely positive map carries cone into cone. -/
theorem mem_cone_of_isConeMap {L' : Type} [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
    [CompleteSpace L'] {N : VonNeumannAlgebra L'} {S : StandardForm N} {T : StandardForm M}
    {f : S.space →L[ℂ] T.space} (hf : IsConeMap S T f) {v : S.space} (hv : v ∈ S.cone) :
    f v ∈ T.cone := by
  rw [T.cone_eq]
  intro w hw
  have h := hf (fun _ : Unit => 1) (fun _ : Unit => 1) v hv w hw
  simp only [Finset.univ_unique, Finset.sum_singleton, map_one, one_apply_eq_self,
    S.J_of_mem_cone v hv, T.J_of_mem_cone w hw] at h
  rw [← inner_conj_symm]
  exact star_nonneg_iff.2 h

/-- **A map from `ℂ` is completely positive if it sends `1` into the cone.** -/
theorem isConeMap_line_iff (T : StandardForm M) (f : standard.space →L[ℂ] T.space) :
    IsConeMap standard T f ↔ f (show standard.space from (1 : ℂ)) ∈ T.cone :=
  ⟨fun h => mem_cone_of_isConeMap h (show (0 : ℂ) ≤ 1 from zero_le_one),
    fun h _ _ y z _ hv _ hw => sum_nonneg_of_mem_cone T h y z hv hw⟩

/-- **The maps `x J x J` of a standard space are completely positive**, among them the identity. -/
theorem isConeMap_conj (S : StandardForm M) (x : M.toStarSubalgebra) {f : S.space →L[ℂ] S.space}
    (hf : ∀ v, f v = S.rep x (S.J (S.rep x (S.J v)))) : IsConeMap S S f := by
  intro P _ y z v hv w hw
  let b : P → M.toStarSubalgebra := fun p => star (x * y p) * z p
  have hc : ∀ a u, S.J (S.rep a (S.J u)) = (S.right (star a)).unop u := fun a u => by
    rw [S.right_apply, star_star]
  have hcomm : ∀ a a' u, S.rep a (S.J (S.rep a' (S.J u))) = S.J (S.rep a' (S.J (S.rep a u))) :=
    fun a a' u => by rw [hc, hc, S.rep_right_comm]
  have ha : ∀ (a : M.toStarSubalgebra) u u', ⟪u, S.rep a u'⟫_ℂ = ⟪S.rep (star a) u, u'⟫_ℂ :=
    fun a u u' => by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have key : ∀ p q, ⟪S.rep (z p) (S.J (S.rep (z q) w)), f (S.rep (y p) (S.J (S.rep (y q) v)))⟫_ℂ =
      ⟪v, S.J (S.rep (b p) (S.J (S.rep (b q) w)))⟫_ℂ := fun p q => by
    have hf' : f (S.rep (y p) (S.J (S.rep (y q) v))) =
        S.rep (x * y p) (S.J (S.rep (x * y q) v)) := by
      rw [hf, ← hcomm, S.J_J, S.rep_mul_apply, S.rep_mul_apply]
    have hb : S.rep (b q) w = S.rep (star (x * y q)) (S.rep (z q) w) := S.rep_mul_apply _ _ _
    rw [hf', hb, ← hcomm, ha, ha, star_star, ← S.rep_mul_apply,
      ← TomitaTakesaki.inner_map_map_antiunitary S.J, S.J_J]
  have hv' := hv
  rw [S.cone_eq] at hv'
  refine (hv' _ (S.mul_right_mem_cone (∑ p, b p) w hw)).trans_eq ?_
  rw [S.rep_right_comm, ← hc]
  simp only [key, map_sum, sum_apply, inner_sum]
  exact Finset.sum_comm

/-- **The transposition of two by two matrices is not completely positive**, although it keeps the
cone of positive matrices. -/
theorem not_isConeMap_transposition :
    (∀ v ∈ (EllTwo.standard Bool).cone,
        Transposition.transposition v ∈ (EllTwo.standard Bool).cone) ∧
      ¬IsConeMap (EllTwo.standard Bool) (EllTwo.standard Bool) Transposition.transposition :=
  ⟨fun _ => Transposition.transposition_mem_cone, fun h => by
    obtain ⟨y, z, v, hv, hn⟩ := Transposition.exists_sum_not_nonneg
    exact hn (h y z v hv v hv)⟩

/-- A map from a standard form of scalars is completely positive if it sends a unit vector of the
cone into the cone. -/
theorem isConeMap_of_isScalar {L' : Type} [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
    [CompleteSpace L'] {N : VonNeumannAlgebra L'} (hN : IsScalar N) {S : StandardForm N}
    {T : StandardForm M} {e : S.space} (he : e ∈ S.cone) (hn : ‖e‖ = 1)
    {f : S.space →L[ℂ] T.space} (hf : f e ∈ T.cone) : IsConeMap S T f := by
  intro P _ y z v hv w hw
  choose a ha using fun p => hN (y p)
  let f' : standard.space →L[ℂ] T.space := f ∘L ContinuousLinearMap.toSpanSingleton ℂ e
  have hf' : f' (show standard.space from (1 : ℂ)) = f e := congrArg f (one_smul ℂ e)
  have hr : (0 : ℂ) ≤ ⟪e, v⟫_ℂ := by
    have he' := he
    rw [S.cone_eq] at he'
    exact he' v hv
  refine ((isConeMap_line_iff T f').2 (hf'.symm ▸ hf) (fun p => a p • 1) z ⟪e, v⟫_ℂ hr w
    hw).trans_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  refine congrArg (fun u => ⟪T.rep (z p) (T.J (T.rep (z q) w)), f u⟫_ℂ) ?_
  have h₁ : S.rep (y p) (S.J (S.rep (y q) v)) = (a p * conj (a q)) • v := by
    simp [ha p, ha q, map_smulₛₗ, S.J_of_mem_cone v hv, smul_smul, mul_comm]
  have h₂ : conj ⟪e, v⟫_ℂ = ⟪e, v⟫_ℂ := Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 hr).2.symm
  have h₃ : (a p * conj (a q * ⟪e, v⟫_ℂ)) • e = (a p * conj (a q)) • v := by
    conv_rhs => rw [hN.eq_inner_smul S hn v]
    rw [map_mul, h₂, smul_smul, mul_assoc]
  have h₄ (c u : ℂ) : (show ℂ from standard.rep (c • 1) (show standard.space from u)) = c * u :=
    congrArg (· * u) (mul_one c)
  exact (congrArg (· • e) ((h₄ _ _).trans (congrArg (fun u => a p * conj u) (h₄ _ _)))).trans
    (h₃.trans h₁.symm)

end ConeMaps

section Isomorphism

open Operations

variable {O : Operations} {A B C : FiniteNet}

/-- Functors to a strict fibre product with the same components are equal. -/
theorem functor_ext {X X₁ X₂ Y : Type*} [Category X] [Category X₁] [Category X₂] [Category Y]
    {F : X₁ ⥤ Y} {G : X₂ ⥤ Y} {P Q : X ⥤ StrictPullback F G}
    (h₁ : P ⋙ StrictPullback.π₁ F G = Q ⋙ StrictPullback.π₁ F G)
    (h₂ : P ⋙ StrictPullback.π₂ F G = Q ⋙ StrictPullback.π₂ F G) : P = Q :=
  CategoryTheory.Functor.ext
    (fun x => StrictPullback.ext (Functor.congr_obj h₁ x) (Functor.congr_obj h₂ x))
    fun _ _ f => by
      have e₁ := Functor.congr_hom h₁ f
      have e₂ := Functor.congr_hom h₂ f
      ext
      · simp only [StrictPullback.comp_fst, StrictPullback.eqToHom_fst]
        exact e₁
      · simp only [StrictPullback.comp_snd, StrictPullback.eqToHom_snd]
        exact e₂

/-- **The components form a natural isomorphism**, from the right whiskers of vacuum sectors to the
vacuum sectors of the composite defects. -/
theorem exists_natIso (Ω : VacuumFusion O) :
    ∃ c : vacuumPairs O ⋙ O.whiskerRightFunctor ≅ O.compFunctor ⋙ O.vacuumFunctor,
      ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
        c.hom.app ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩ = Ω.hom D E := by
  obtain ⟨V, K, W, P, c, ⟨hV, hK, hW⟩, ⟨h₁, h₂⟩, hc⟩ := Ω.natural
  obtain rfl := (FunctorsTests.existsUnique_isVacuumFunctor O).unique hV O.isVacuumFunctor
  obtain rfl := (FunctorsTests.existsUnique_isDefectFusionFunctor O).unique hK
    O.isDefectFusionFunctor_compFunctor
  obtain rfl := (FunctorsTests.existsUnique_isRightWhiskerFunctor O).unique hW
    O.isRightWhiskerFunctor_whiskerRightFunctor
  obtain rfl : P = vacuumPairs O := functor_ext h₁ h₂
  exact ⟨c, fun D E => eq_of_heq (hc D E)⟩

/-- The vector `ξ ⊠ η` of the vacuum sector of the composite defect. -/
def fuse (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.vacuum E).sector.space) : (O.vacuum (O.comp D E)).sector.space :=
  (Ω.hom D E).toCLM ((O.rightFusion (O.vacuum D) E).iso
    ((O.rightFusion (O.vacuum D) E).product.tmul ξ η))

/-- **There is exactly one `1 ⊠ 1` isomorphism**, for every choice of operations, and there are
such choices. -/
theorem existsUnique : Nonempty Operations ∧ ∀ O : Operations, Nonempty (Unique (VacuumFusion O)) :=
  ⟨nonempty_choices.map Choices.op, fun O =>
    ⟨⟨⟨(nonempty_vacuumFusion O).some⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

/-- **Positive unitaries between the sectors of all pairs of defects are the isomorphism**: they are
natural, and there are no others. -/
theorem exists_hom_eq_iff (f : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
    (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩) :
    (∃ Ω : VacuumFusion O, ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      Ω.hom D E = f D E) ↔ ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
        IsPositiveUnitary O D E (f D E) :=
  ⟨fun ⟨Ω, h⟩ _ _ _ D E => h D E ▸ Ω.isPositiveUnitary D E, fun h =>
    (nonempty_vacuumFusion O).elim fun Ω =>
      ⟨Ω, fun D E => ((Ω.isPositiveUnitary_iff D E _).1 (h D E)).symm⟩⟩

/-- **A positive unitary is the isomorphism of Conformal nets III, Theorem 6.2**: the canonical
unitary between two standard forms of the algebra of the fused defect, that on the fusion of `L²(D)`
and `L²(E)` and that of `D ⊛ E`. So are the components. -/
theorem isPositiveUnitary_iff_isStandardIsomorphism (Ω : VacuumFusion O) (D : Defect A B)
    (E : Defect B C) (f) : (IsPositiveUnitary O D E f ↔ IsStandardIsomorphism O D E f) ∧
      (IsStandardIsomorphism O D E f ↔ f = Ω.hom D E) :=
  ⟨isPositiveUnitary_iff, Ω.isStandardIsomorphism_iff⟩

/-- **A formula for the isomorphism**: the positive unitaries carry square roots to square roots,
the product `ξ ⊠ η` of positive vectors to the square root of its functional on the algebra of the
upper half circle, and only the component does. -/
theorem isPositiveUnitary_iff_carriesSquareRoots (Ω : VacuumFusion O) (D : Defect A B)
    (E : Defect B C) (f) : (IsPositiveUnitary O D E f ↔ CarriesSquareRoots O D E f) ∧
      (CarriesSquareRoots O D E f ↔ f = Ω.hom D E) :=
  ⟨ConformalNets.isPositiveUnitary_iff_carriesSquareRoots, Ω.carriesSquareRoots_iff⟩

/-- **The inverse**: a morphism from the vacuum sector of the fused defect to the fusion is the
inverse of the component exactly if it is a positive isometry over the identities. That it is onto
need not be asked. -/
theorem isPositiveIsometry_iff (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C) (g) :
    IsPositiveIsometry O D E g ↔ Ω.hom D E ≫ g = 𝟙 _ :=
  Ω.isPositiveIsometry_iff

/-- **No other multiple of a component is positive.** -/
theorem isPositiveUnitary_smul (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (h : ∃ v : (O.vacuum (O.comp D E)).sector.space, v ≠ 0) (z : ℂ) :
    IsPositiveUnitary O D E (TrivialOperations.smulHom z (Ω.hom D E)) ↔ z = 1 := by
  have := Ω.isIso_hom D E
  rw [Ω.isPositiveUnitary_iff]
  exact ⟨eq_one_of_smulHom_eq (asIso (Ω.hom D E)) h, fun hz => hz ▸ smulHom_one _⟩

/-- A morphism of sectors over the identities of its two defects commutes with their actions. -/
theorem comp_boundary {D E : Defect A B} {X Y : DefectSector D E}
    {T : (⟨A, B, D, E, X⟩ : SectorObj) ⟶ ⟨A, B, D, E, Y⟩}
    (hu : SectorObj.upperFunctor.map T = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map T = 𝟙 (⟨A, B, E⟩ : DefectObj)) :
    (∀ I h x, T.toCLM ∘L X.sector.upper I h x = Y.sector.upper I h x ∘L T.toCLM) ∧
      ∀ I h x, T.toCLM ∘L X.sector.lower I h x = Y.sector.lower I h x ∘L T.toCLM :=
  ⟨fun I h x => (T.comm_upper I h x).trans <| congrArg (fun y => Y.sector.upper I h y ∘L T.toCLM)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :),
    fun I h x => (T.comm_lower I h x).trans <| congrArg (fun y => Y.sector.lower I h y ∘L T.toCLM)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :)⟩

/-- **Positivity only normalises the isomorphism**: every morphism of sectors from the fusion of two
vacuum sectors to the vacuum sector, over the identities of the fused defect, is the isomorphism
followed by the action of a central element. -/
theorem exists_center (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    {f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}
    (hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) :
    ∃ c : ((O.comp D E).net.alg BiInterval.standard).alg.toStarSubalgebra, (∀ x, Commute c x) ∧
      ∀ v, f.toCLM v =
        (O.vacuum (O.comp D E)).sector.toBimodule.left c ((Ω.hom D E).toCLM v) := by
  obtain ⟨W, hW⟩ := Ω.exists_unitary D E
  have h := comp_boundary hu hl
  have h' := comp_boundary (Ω.hom_boundary D E).1 (Ω.hom_boundary D E).2
  obtain ⟨huL, huR⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  let S := O.standard (O.comp D E)
  let u := O.vacuumIso (O.comp D E)
  let V := (O.vacuum (O.comp D E)).sector.space
  let T : V →L[ℂ] V := f.toCLM ∘L (W.symm.toContinuousLinearEquiv : V →L[ℂ] _)
  let z : S.space →L[ℂ] S.space := (u.symm.toContinuousLinearEquiv : V →L[ℂ] S.space) ∘L T ∘L
    (u.toContinuousLinearEquiv : S.space →L[ℂ] V)
  have hT : ∀ v, T ((Ω.hom D E).toCLM v) = f.toCLM v := fun v => by
    rw [hW]
    exact congrArg f.toCLM (W.symm_apply_apply v)
  have comm : ∀ {a : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space →L[ℂ]
      (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space} {b : V →L[ℂ] V},
      (Ω.hom D E).toCLM ∘L a = b ∘L (Ω.hom D E).toCLM → f.toCLM ∘L a = b ∘L f.toCLM →
        ∀ v, T (b v) = b (T v) := fun {a b} h₁ h₂ v => by
    obtain ⟨w, rfl⟩ := W.surjective v
    rw [← hW, hT]
    exact (congrArg T (DFunLike.congr_fun h₁ w).symm).trans ((hT _).trans (DFunLike.congr_fun h₂ w))
  have hzl : ∀ x v, z (S.rep x v) = S.rep x (z v) := fun x v => u.injective <| by
    refine (u.apply_symm_apply _).trans ((congrArg T (huL x v)).trans
      ((comm (h'.1 _ _ _) (h.1 _ _ _) _).trans ?_))
    exact (congrArg _ (u.apply_symm_apply _).symm).trans (huL x _).symm
  have hzr : ∀ y v, z ((S.right y).unop v) = (S.right y).unop (z v) := fun y v => u.injective <| by
    refine (u.apply_symm_apply _).trans ((congrArg T (huR y v)).trans
      ((comm (h'.2 _ _ _) (h.2 _ _ _) _).trans ?_))
    exact (congrArg _ (u.apply_symm_apply _).symm).trans (huR y _).symm
  obtain ⟨c, hc⟩ := S.mem_range_rep z fun g hg => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
    exact ContinuousLinearMap.ext fun v => (hzr y v).symm
  have hz : ∀ v, S.rep c v = z v := fun v => DFunLike.congr_fun hc v
  refine ⟨c, fun x => S.rep_injective <| ContinuousLinearMap.ext fun v => ?_, fun v => ?_⟩
  · rw [S.rep_mul_apply, S.rep_mul_apply, hz, hz, hzl]
  · obtain ⟨w, hw⟩ := u.surjective ((Ω.hom D E).toCLM v)
    rw [← hw]
    exact (hT v).symm.trans ((congrArg T hw.symm).trans
      ((u.apply_symm_apply _).symm.trans ((congrArg u (hz w).symm).trans (huL c w))))

/-- **The isomorphism is associative**: the associator of three defects carries `(ξ ⊠ η) ⊠ ζ` to
`ξ ⊠ (η ⊠ ζ)`. -/
theorem associative (Ω : VacuumFusion O) {N : FiniteNet} (D : Defect A B) (E : Defect B C)
    (F : Defect C N) (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.middle C).boundedVectors (O.vacuum E).sector.firstBimodule)
    (θ : (O.middle C).boundedVectors (O.vacuum (O.comp D E)).sector.firstBimodule)
    (ζ : (O.vacuum F).sector.space) (hθ : ∀ v, θ.1 v = fuse Ω D E ξ (η.1 v)) :
    (O.vacuumFunctor.map (O.compAssociator D E F).hom).toCLM (fuse Ω (O.comp D E) F θ ζ) =
      fuse Ω D (O.comp E F) ξ (fuse Ω E F η ζ) := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  obtain ⟨Ω', hΩ⟩ := exists_vacuumFusion K
  obtain rfl := Subsingleton.elim Ω Ω'
  have key {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)
      (ξ : (K.op.middle B).boundedVectors (K.op.vacuum D).sector.firstBimodule)
      (η : (K.op.vacuum E).sector.space) : fuse Ω D E ξ η =
        (K.presentation D E).iso ((K.presentation D E).product.tmul ξ η) := by
    rw [fuse, hΩ]
    exact (exists_fusionComparison (K.op.rightFusion (K.op.vacuum D) E)
      (K.presentation D E)).choose_spec.2.2.id_tmul ξ ξ (fun _ => rfl) η
  rw [key, key, key]
  exact K.isAssociativeTriple D E F ξ η θ ζ fun v => (hθ v).trans (key _ _ _ _)

/-- **The isomorphism respects the modular conjugations**: that of `ξ ⊠ η` is `J ξ ⊠ J η`, over the
conjugation that the quarter turn puts on the middle space. -/
theorem exists_conj (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    {R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space}
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.standard E).space) : ∃ ξ' : (O.middle B).boundedVectors _,
      (∀ v, ξ'.1 (R.symm ((O.standard (Defect.identity B)).J (R v))) =
          O.vacuumIso D ((O.standard D).J ((O.vacuumIso D).symm (ξ.1 v)))) ∧
        (O.vacuumIso (O.comp D E)).symm (fuse Ω D E ξ' (O.vacuumIso E ((O.standard E).J η))) =
          (O.standard (O.comp D E)).J
            ((O.vacuumIso (O.comp D E)).symm (fuse Ω D E ξ (O.vacuumIso E η))) := by
  obtain ⟨c, hc, hp, e⟩ := (Ω.isPositiveUnitary D E).exists_presentation hR
  obtain ⟨c', hc', hp', hd, hJ⟩ := exists_turnedPresentation D E hR
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
  have key : ∀ ξ η, fuse Ω D E ξ η =
      c' ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η) := fun ξ η =>
    (e _).trans (hp.unique (O.isBimoduleUnitary_vacuumIso (O.comp D E)) hp' hd ξ η)
  obtain ⟨ξ', h₁, h₂⟩ := hJ ξ (O.vacuumIso E η)
  rw [LinearIsometryEquiv.symm_apply_apply] at h₂
  refine ⟨ξ', h₁, (LinearIsometryEquiv.symm_apply_eq _).2 ?_⟩
  rw [key, key]
  exact h₂

/-- **At an identity defect the isomorphism is the unit isomorphism of Connes fusion**: the quarter
turn `R` and a canonical unitary `G` read the space `L²` over which sectors are fused as the vacuum
sector of the net, and `G R ⊠ η` is `η` once the gap between the two defect points is closed, by the
canonical unitary `W` over a collapse `σ`. -/
theorem exists_unit : Nonempty Operations ∧ ∀ O : Operations, ∃ Ω : VacuumFusion O,
    ∀ {A B : FiniteNet} (D : Defect A B), ∃ (c : ℝ → ℝ) (hc : IsGapCollapse c) (σ : _) (τ : _)
      (W : (O.standard (O.comp (Defect.identity A) D)).space ≃ₗᵢ[ℂ] (O.standard D).space)
      (G : (O.standard (Defect.identity A)).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space)
      (R : (O.middle A).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space)
      (ξ : (O.middle A).boundedVectors (O.vacuum (Defect.identity A)).sector.firstBimodule),
      (IsCollapseHom (O.fusion (Defect.identity A) D) hc σ ∧
        IsCanonicalUnitary (O.standard (O.comp (Defect.identity A) D)) (O.standard D) σ W) ∧
      (IsQuarterRotation (O.middle A) (O.standard (Defect.identity A)) R ∧
        Function.Bijective τ.toStarAlgHom ∧ IsCanonicalUnitary (O.standard (Defect.identity A))
          (O.standard (Defect.identity A)) τ G) ∧
      (∀ v, ξ.1 v = O.vacuumIso (Defect.identity A) (G (R v))) ∧
        ∀ η, W ((O.vacuumIso (O.comp (Defect.identity A) D)).symm
          ((Ω.hom (Defect.identity A) D).toCLM
            ((O.rightFusion (O.vacuum (Defect.identity A)) D).iso
              ((O.rightFusion (O.vacuum (Defect.identity A)) D).product.tmul ξ
                (O.vacuumIso D η))))) = η := by
  refine ⟨nonempty_choices.map Choices.op, fun O => ?_⟩
  obtain ⟨C, rfl, -⟩ := exists_choices O
  obtain ⟨Ω⟩ := nonempty_vacuumFusion C.op
  refine ⟨Ω, fun {A B} D => ?_⟩
  obtain ⟨R, τ, G, hR, hτ, hG, hU⟩ := C.leftGapUnit_turn A
  obtain ⟨σ, hσ⟩ := exists_isCollapseHom A.isConformal D.isDefect (exists_isVacuum D)
    (C.op.fusion (Defect.identity A) D) C.leftConversion.isGapCollapse_collapse
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.standard (C.op.comp (Defect.identity A) D))
    (C.op.standard D) σ hσ.1
  obtain ⟨Q, hQ⟩ := exists_isFirstUnit
    (X := (C.op.vacuum (Defect.identity A)).sector.firstBimodule)
    (Y := (C.op.vacuum D).sector.secondBimodule) (C.isGapUnit A).1
    (C.presentation (Defect.identity A) D).product (C.presentation (Defect.identity A) D).iso
  refine ⟨_, C.leftConversion.isGapCollapse_collapse, σ, τ, W, G, R,
    unitVector (C.leftGapUnit A) (C.isGapUnit A).1, ⟨hσ, hW⟩, ⟨hR, hτ, hG⟩, fun v => ?_,
    fun η => ?_⟩
  · rw [← hU]
    exact ((C.op.vacuumIso _).apply_symm_apply _).symm
  · obtain ⟨z, rfl⟩ := W.surjective η
    refine congrArg W ((LinearIsometryEquiv.symm_apply_eq _).2 ?_)
    exact (Supplements.ConformalNets.hom_tmul C Ω (Defect.identity A) D _ _).trans
      ((hQ.apply (C.isGapUnit A).1 _).symm.trans (Supplements.quasi_vacuum
        C.leftConversion.isGapCollapse_collapse C.leftConversion.collapse_id (C.isGapUnit A)
        (C.isPositive (Defect.identity A) D).2 hσ hW hQ z))

/-- **The isomorphism does not depend on the choice of standard spaces, cones and fusions.** For two
choices of operations let canonical unitaries carry `ξ` to `ξ'` and `η` to `e η`. Then that of the
composite defect, over the comparison `κ` of its two versions, carries `ξ ⊠ η` to `ξ' ⊠ e η`. -/
theorem fuse_choices {O' : Operations} (Ω : VacuumFusion O) (Ω' : VacuumFusion O') (D : Defect A B)
    (E : Defect B C) {κ} (hκ : IsComparison O O' D E κ) {m d e t}
    (hm : IsCanonicalUnitary (O.middle B) (O'.middle B) (NormalStarAlgHom.id _) m)
    (hd : IsCanonicalUnitary (O.standard D) (O'.standard D) (NormalStarAlgHom.id _) d)
    (he : IsCanonicalUnitary (O.standard E) (O'.standard E) (NormalStarAlgHom.id _) e)
    (ht : IsCanonicalUnitary (O.standard (O.comp D E)) (O'.standard (O'.comp D E))
      (κ.hom BiInterval.standard) t)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (ξ' : (O'.middle B).boundedVectors (O'.vacuum D).sector.firstBimodule)
    (hξ : ∀ v, ξ'.1 (m v) = O'.vacuumIso D (d ((O.vacuumIso D).symm (ξ.1 v))))
    (η : (O.standard E).space) :
    (O'.vacuumIso (O'.comp D E)).symm (fuse Ω' D E ξ' (O'.vacuumIso E (e η))) =
      t ((O.vacuumIso (O.comp D E)).symm (fuse Ω D E ξ (O.vacuumIso E η))) :=
  AdditionalLemmas.ConformalNets.hom_choices Ω Ω' D E hκ hm hd he ht ξ ξ' hξ η

/-- **The cones decide no more than a sign**: if the algebra of the composite defect is a factor, a
unitary isomorphism of sectors `f` that respects the modular conjugations, the reflections of the
vacuum circles, is a component or its negative. -/
theorem eq_or_eq_neg (Ω : VacuumFusion O) {D : Defect A B} {E : Defect B C}
    {R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space}
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    {f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}
    (hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW : ∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D E)).sector.space, ∀ v, f.toCLM v = W v)
    (hf : AdditionalLemmas.ConformalNets.RespectsConjugations O D E R f)
    (hF : ((O.comp D E).net.alg BiInterval.standard).alg.IsFactor) :
    f = Ω.hom D E ∨ ∀ v, f.toCLM v = -(Ω.hom D E).toCLM v :=
  hf.eq_or_eq_neg Ω hR hu hl hW hF

/-- **Over the trivial net the isomorphism is that of `L²M ⊗ L²N` with `L²(M ⊗ N)`**: it carries
products of positive vectors to positive vectors. The middle space is a line, read at the unit
vector `e` that the quarter turn makes positive. -/
theorem mem_cone_tensor (Ω : VacuumFusion O)
    {R : (O.middle FiniteNet.trivial).space ≃ₗᵢ[ℂ] (O.standard Line.defect).space}
    (hR : IsQuarterRotation (O.middle FiniteNet.trivial) (O.standard Line.defect) R)
    {e : (O.middle FiniteNet.trivial).space} (he : R e ∈ (O.standard Line.defect).cone)
    (hn : ‖e‖ = 1)
    (D : Defect A FiniteNet.trivial) (E : Defect FiniteNet.trivial C) {v w}
    (hv : v ∈ (O.standard D).cone) (hw : w ∈ (O.standard E).cone) :
    (O.vacuumIso (O.comp D E)).symm ((Ω.hom D E).toCLM ((O.rightFusion (O.vacuum D) E).iso
      (TrivialOperations.isScalar_middle.tensorIsometry (O.rightFusion (O.vacuum D) E).product
        e hn (O.vacuumIso D v ⊗ₜ O.vacuumIso E w)))) ∈ (O.standard (O.comp D E)).cone := by
  refine (Ω.isPositiveUnitary D E).2.2 R (TrivialOperations.isScalar_middle.vector
    (O.middle FiniteNet.trivial) (O.vacuum D).sector.firstBimodule e (O.vacuumIso D v))
    (O.vacuumIso E w) hR (isConeMap_of_isScalar TrivialOperations.isScalar_defect he ?_ ?_)
    (by rwa [LinearIsometryEquiv.symm_apply_apply])
  · rw [LinearIsometryEquiv.norm_map, hn]
  · refine (congrArg (· ∈ (O.standard D).cone) ?_).mpr hv
    refine (congrArg (fun x => (O.vacuumIso D).symm ((TrivialOperations.isScalar_middle.vector
      (O.middle FiniteNet.trivial) (O.vacuum D).sector.firstBimodule e (O.vacuumIso D v)).1 x))
        (R.symm_apply_apply e)).trans ?_
    exact (congrArg _ (TrivialOperations.isScalar_middle.vector_apply_self hn _)).trans
      ((O.vacuumIso D).symm_apply_apply v)

end Isomorphism

end FieldTheoryResults.ConformalNets.VacuumFusionTests

end
