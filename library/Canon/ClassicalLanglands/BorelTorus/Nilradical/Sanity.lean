import Canon.ClassicalLanglands.BorelTorus.Nilradical
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.UnipotentRadical
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.Parabolic.IsAttractor
import Canon.Lemmas.SatakeTheory.Parabolic.UnipotentRadical

/-!
# Tests for the Lie algebra of the unipotent radical

Points of the torus `T` act on `n = Lie N` by conjugation. For a connected reductive group `n` is
the sum of the root lines of the positive roots, `Lie G` is the sum of a trivial representation of
`T`, of `n` and of its dual, and this dual is `n` for the opposite Borel subgroup. For `GL₂` the
space `n` is the line of the strictly upper triangular matrices, with character `(1, -1)`.

For the parabolic subgroup of a dominant cocharacter `n` is the sum of the root lines of the roots
on which the cocharacter is positive, and for the whole group it is zero.
-/

noncomputable section

open TensorProduct Coalgebra WithConv CategoryTheory

namespace HopfAlgebra.RadicalComoduleSanity

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [Algebra.FiniteType k H]

/-- The action of `T` on `n` is that on `Lie G`. -/
theorem rTensor_subtype_radicalComodule (w : P.radicalLie) :
    P.radicalLie.subtype.rTensor (AddMonoidAlgebra k X) (P.radicalComodule.coact w) =
      ((adjointComodule k H).restrict P.torus.toCoalgHom).coact (w : PointDerivation k H) := by
  unfold BorelTorus.radicalComodule
  exact FDComod.rTensor_subtype_sub_coact ((adjointComodule k H).restrict P.torus.toCoalgHom)
    P.radicalLie P.radicalLie_coact_mem w

/-- A point of the torus acts on `n` by conjugation. -/
theorem radicalComodule_point (s : Multiplicative X →* k) (w : P.radicalLie) :
    (TensorProduct.rid k P.radicalLie
      ((AddMonoidAlgebra.lift k k X s).toLinearMap.lTensor P.radicalLie
        (P.radicalComodule.coact w)) : PointDerivation k H) =
      PointDerivation.adjoint (P.torusPoint s) (w : PointDerivation k H) := by
  let g := (AddMonoidAlgebra.lift k k X s).toLinearMap
  have h : ∀ z : P.radicalLie ⊗[k] AddMonoidAlgebra k X,
      (TensorProduct.rid k P.radicalLie (g.lTensor P.radicalLie z) : PointDerivation k H) =
        TensorProduct.rid k (PointDerivation k H) (g.lTensor _
          (P.radicalLie.subtype.rTensor _ z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
    | tmul x a => simp
  refine (h _).trans ?_
  rw [rTensor_subtype_radicalComodule P w]
  have e : ∀ z : PointDerivation k H ⊗[k] H,
      g.lTensor _ (P.torus.toCoalgHom.toLinearMap.lTensor _ z) =
        (P.torusPoint s).toLinearMap.lTensor _ z := fun z =>
    (LinearMap.lTensor_comp_apply _ g P.torus.toCoalgHom.toLinearMap z).symm
  exact (congrArg (TensorProduct.rid k (PointDerivation k H)) (e _)).trans
    (convAction_adjointComodule_point (P.torusPoint s) (w : PointDerivation k H))

/-- A vector of `n` on which `T` acts through a character in `Lie G` is one in `n`. -/
theorem radicalComodule_coact_of_weight {w : P.radicalLie} {α : X}
    (h : ((adjointComodule k H).restrict P.torus.toCoalgHom).coact (w : PointDerivation k H) =
      (w : PointDerivation k H) ⊗ₜ[k] AddMonoidAlgebra.single α 1) :
    P.radicalComodule.coact w = w ⊗ₜ[k] AddMonoidAlgebra.single α 1 :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := AddMonoidAlgebra k X) _
    P.radicalLie.injective_subtype ((rTensor_subtype_radicalComodule P w).trans h)

section Reductive

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- For a connected reductive group `n` is the sum of the root lines of the positive roots: it has
a basis with one vector for each positive root, on which `T` acts through this root. -/
theorem exists_basis_radicalComodule :
    ∃ b : Module.Basis P.positiveRoots k P.radicalLie, ∀ α : P.positiveRoots,
      P.radicalComodule.coact (b α) = b α ⊗ₜ[k] AddMonoidAlgebra.single (α : X) 1 := by
  obtain ⟨ι, _, R, F, b, hb, hr⟩ := P.exists_rootDecomposition hH
  have := Fintype.ofFinite ι
  have hn : P.radicalLie = Submodule.span k (F.rootVec '' {i | b.IsPos i}) := by
    ext ξ
    rw [P.mem_radicalLie, hr, ← F.mem_rootSpan_iff_forall_radicalIdeal, RootDecomposition.rootSpan]
  have hpos : ∀ α : P.positiveRoots, ∃ i, b.IsPos i ∧ R.root i = α := fun α => by
    obtain ⟨i, hi, h⟩ := (F.positiveRoots_eq hb).le α.2
    exact ⟨i, hi, h⟩
  choose i hi hα using hpos
  let v : P.positiveRoots → P.radicalLie := fun α =>
    ⟨F.rootVec (i α), hn ▸ Submodule.subset_span ⟨i α, hi α, rfl⟩⟩
  have hv : LinearIndependent k v := .of_comp P.radicalLie.subtype
    (F.linearIndependent_rootVec.comp i fun α β h => Subtype.ext (by rw [← hα, ← hα, h]))
  have hspan : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro ⟨ξ, hξ⟩ -
    have : F.rootVec '' {i | b.IsPos i} ⊆ P.radicalLie.subtype '' Set.range v := by
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨_, ⟨⟨R.root j, (F.positiveRoots_eq hb).ge ⟨j, hj, rfl⟩⟩, rfl⟩, ?_⟩
      exact congrArg F.rootVec (R.root.injective (hα _))
    obtain ⟨y, hy, h⟩ := (Submodule.map_span P.radicalLie.subtype (Set.range v)).ge
      (Submodule.span_mono this (hn ▸ hξ))
    exact (Subtype.ext h : y = ⟨ξ, hξ⟩) ▸ hy
  refine ⟨.mk hv hspan, fun α => radicalComodule_coact_of_weight P ?_⟩
  rw [Module.Basis.mk_apply, ← hα]
  exact FDComod.mem_weightSpace.1 ((mem_weightSpace_adjointComodule_iff (φ := P.torus)).2
    fun l => F.lie_torus l (i α))

include hH in
/-- For a connected reductive group `Lie G` is, under `T`, the sum of a trivial representation, of
`n` and of the dual of `n`. -/
theorem exists_adjointComodule_iso :
    ∃ t : FDComod k (AddMonoidAlgebra k X), (∀ x : t, t.coact x = x ⊗ₜ[k] 1) ∧
      Nonempty ((adjointComodule k H).restrict P.torus.toCoalgHom ≅
        FDComod.prod t (FDComod.prod P.radicalComodule (FDComod.dual P.radicalComodule))) :=
  P.exists_adjointComodule_iso hH
    (FDComod.ofHom (M := P.radicalComodule)
      (N := (adjointComodule k H).restrict P.torus.toCoalgHom) P.radicalLie.subtype
      (LinearMap.ext fun w => (rTensor_subtype_radicalComodule P w).symm))
    Subtype.val_injective fun ξ =>
      ⟨fun ⟨w, hw⟩ => hw ▸ P.mem_radicalLie.1 w.2, fun h => ⟨⟨ξ, P.mem_radicalLie.2 h⟩, rfl⟩⟩

include hH in
/-- For a connected reductive group the dual of `n` is `n` for the opposite Borel subgroup, whose
positive roots are the negative ones. -/
theorem nonempty_dual_iso (P' : BorelTorus k H X)
    (h : P'.positiveRoots = -P.positiveRoots) :
    Nonempty (FDComod.dual P.radicalComodule ≅ P'.radicalComodule) := by
  obtain ⟨b, hb⟩ := exists_basis_radicalComodule P hH
  obtain ⟨b', hb'⟩ := exists_basis_radicalComodule P' hH
  have := P.finite_positiveRoots.fintype
  let σ := Fintype.equivFin P.positiveRoots
  let c := b.reindex σ
  have hc : ∀ i, P.radicalComodule.coact (c i) =
      c i ⊗ₜ[k] AddMonoidAlgebra.single ((σ.symm i : P.positiveRoots) : X) 1 := fun i => by
    rw [show c i = b (σ.symm i) from b.reindex_apply σ i]
    exact hb _
  refine FDComod.nonempty_iso_of_weightBasis (M := FDComod.dual P.radicalComodule)
    (b := c.dualBasis) (w := fun i => -((σ.symm i : P.positiveRoots) : X)) (fun i => ?_) b' hb'
    (σ.symm.trans ⟨fun α => ⟨-α, h.ge (by simp)⟩, fun α => ⟨-α, by simpa [h] using α.2⟩,
      fun α => by simp, fun α => by simp⟩) fun i => rfl
  exact (congrFun c.coe_dualBasis i).symm ▸
    FDComod.coact_dualBasis_of_weightBasis (M := P.radicalComodule) c hc i

end Reductive

section Parabolic

variable {Q N : Ideal H} {M : Under (CommHopfAlgCat.of k H)} (hQ : P.IsParabolicRadical Q N)
  (hM : Q ≤ RingHom.ker (M.hom.hom : H →ₐ[k] M.right))

/-- A point of a group `M` over a parabolic subgroup acts on `n` by conjugation. -/
theorem radicalComodule_parabolic_point (s : M.right →ₐ[k] k) (w : P.radicalLie N) :
    (TensorProduct.rid k (P.radicalLie N) (s.toLinearMap.lTensor (P.radicalLie N)
      ((P.radicalComodule Q N M hQ hM).coact w)) : PointDerivation k H) =
      PointDerivation.adjoint (s.comp (M.hom.hom : H →ₐ[k] M.right)) (w : PointDerivation k H) := by
  let g := s.toLinearMap
  have h : ∀ z : P.radicalLie N ⊗[k] M.right,
      (TensorProduct.rid k (P.radicalLie N) (g.lTensor (P.radicalLie N) z) : PointDerivation k H) =
        TensorProduct.rid k (PointDerivation k H) (g.lTensor _
          ((P.radicalLie N).subtype.rTensor _ z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
    | tmul x a => simp
  refine (h _).trans ?_
  have h' : (P.radicalLie N).subtype.rTensor M.right ((P.radicalComodule Q N M hQ hM).coact w) =
      ((adjointComodule k H).restrict M.hom.hom.toCoalgHom).coact (w : PointDerivation k H) :=
    FDComod.rTensor_subtype_sub_coact ((adjointComodule k H).restrict M.hom.hom.toCoalgHom)
      (P.radicalLie N) (hQ.coact_mem hM) w
  rw [h']
  have e : ∀ z : PointDerivation k H ⊗[k] H,
      g.lTensor _ (M.hom.hom.toCoalgHom.toLinearMap.lTensor _ z) =
        (s.comp (M.hom.hom : H →ₐ[k] M.right)).toLinearMap.lTensor _ z := fun z =>
    (LinearMap.lTensor_comp_apply _ g M.hom.hom.toCoalgHom.toLinearMap z).symm
  exact (congrArg (TensorProduct.rid k (PointDerivation k H)) (e _)).trans
    (convAction_adjointComodule_point (s.comp (M.hom.hom : H →ₐ[k] M.right))
      (w : PointDerivation k H))

/-- The space `n` depends on the parabolic subgroup alone. -/
theorem finrank_radicalComodule_eq {N' : Ideal H} (hQ' : P.IsParabolicRadical Q N') :
    Module.finrank k (P.radicalComodule Q N M hQ hM) =
      Module.finrank k (P.radicalComodule Q N' M hQ' hM) := by
  obtain rfl := hQ.2.2.unique hQ'.2.2
  rfl

end Parabolic

section Whole

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

open HopfPoint

include hH in
omit [Algebra.FiniteType k H] in
/-- A connected reductive group is a parabolic subgroup of itself, with trivial radical. -/
theorem isParabolic_bot : P.IsParabolicRadical ⊥ (RingHom.ker (Bialgebra.counitAlgHom k H)) := by
  have := hH.1
  have e := PrimeSpectrum.homeomorphOfRingEquiv (RingEquiv.quotientBot H).symm
  refine ⟨bot_le, ⟨isHopfIdeal_bot k, smooth_quotient_bot k H,
    e.surjective.connectedSpace e.continuous⟩,
    ⟨⟨bot_le, ⟨isHopfIdeal_ker_counit k H, smooth_quotient_ker_counit k H,
      connectedSpace_quotient_ker_counit k H⟩, fun R _ _ g h _ hh => ?_, fun h hh => ?_⟩,
      fun I hI => ?_⟩⟩
  · rw [(forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
    exact (forall_mem_ker_counit_iff 1).2 rfl
  · obtain rfl : h = Bialgebra.counitAlgHom k H := AlgHom.ext fun a => by
      simpa [sub_eq_zero] using hh (a - algebraMap k H (Bialgebra.counitAlgHom k H a)) (by simp)
    exact fun b => ⟨1, sub_eq_zero.2 (DFunLike.congr_fun translate_counit b)⟩
  · have := hI.2.1.1
    have := hI.2.1.2.1
    exact hH.ker_counit_le I hI.2.1.2.2 (fun R _ _ g h => hI.2.2.1 R g h fun a ha => by
      rw [Ideal.mem_bot.1 ha, map_zero]) hI.2.2.2

include hH in
/-- For the whole group `n` is zero. -/
theorem subsingleton_radicalComodule_bot {M : Under (CommHopfAlgCat.of k H)}
    (hM : ⊥ ≤ RingHom.ker (M.hom.hom : H →ₐ[k] M.right)) :
    Subsingleton (P.radicalComodule ⊥ _ M (isParabolic_bot P hH) hM) := by
  suffices h : ∀ w : P.radicalLie (RingHom.ker (Bialgebra.counitAlgHom k H)), w = 0 from
    ⟨fun v w => (h v).trans (h w).symm⟩
  rintro ⟨ξ, hξ⟩
  refine Subtype.ext (PointDerivation.ext fun a => ?_)
  have h := P.mem_radicalLie.1 hξ (a - algebraMap k H (Bialgebra.counitAlgHom k H a)) (by simp)
  rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, PointDerivation.toForm_one, smul_zero,
    sub_zero] at h
  exact h

end Whole

section Attractor

open PositiveGradedBialgebra SatakeTheory.Parabolic

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {l : X →+ ℤ}

include hH in
/-- In a connected reductive group the points with a limit under a dominant cocharacter are a
parabolic subgroup, and those with limit `1` are its unipotent radical. -/
theorem isParabolic_attractorIdeal (hl : P.IsDominant l) :
    P.IsParabolicRadical (attractorIdeal (innerAction P.torus) l)
      (unipotentIdeal (innerAction P.torus) l) := by
  refine ⟨(attractorIdeal_le_borel_iff hH P l).2 hl, ?_, isLeast_unipotentIdeal hH P l⟩
  rw [attractorIdeal_eq_generatedIdeal]
  exact isSmoothConnected_generatedIdeal _

include hH in
/-- The closed subgroups of a connected reductive group that have a radical in this sense are the
parabolic subgroups that contain `B`. -/
theorem exists_isParabolicRadical_iff {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : Function.Surjective π) :
    (∃ N, P.IsParabolicRadical (RingHom.ker (π : H →ₐ[k] H')) N) ↔
      IsParabolic π ∧ RingHom.ker (π : H →ₐ[k] H') ≤ P.borel := by
  refine ⟨fun ⟨N, h⟩ => ⟨⟨hπ, P.borel, P.isBorel, h.1⟩, h.1⟩, fun ⟨h, hle⟩ => ?_⟩
  obtain ⟨-, P', l, h'⟩ := (isParabolic_iff hH P).1 h
  rw [h'] at hle ⊢
  refine ⟨unipotentIdeal (innerAction P'.torus) l, hle, ?_, isLeast_unipotentIdeal hH P' l⟩
  rw [attractorIdeal_eq_generatedIdeal]
  exact isSmoothConnected_generatedIdeal _

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The Lie algebra `n` of this radical is spanned by root vectors. -/
theorem radicalLie_unipotentIdeal_eq_rootSpan {ι : Type*} [Finite ι]
    {R : RootDatum ι X (Module.Dual ℤ X)} (F : RootDecomposition P.torus R) :
    P.radicalLie (unipotentIdeal (innerAction P.torus) l) = F.rootSpan {i | 0 < l (R.root i)} := by
  rw [← toSubmodule_idealLie_unipotent F]
  exact Submodule.ext fun ξ => P.mem_radicalLie

include hH in
/-- The Lie algebra `n` of this radical is the sum of the root lines of the roots on which the
cocharacter is positive. -/
theorem radicalLie_unipotentIdeal : P.radicalLie (unipotentIdeal (innerAction P.torus) l) =
    ⨆ α ∈ {α ∈ P.roots | 0 < l α}, P.weightSpace α := by
  obtain ⟨ι, _, R, F, -⟩ := P.exists_rootDecomposition hH
  rw [radicalLie_unipotentIdeal_eq_rootSpan P F]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun α hα ξ hξ => ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨F.range_root.le ⟨i, rfl⟩, hi⟩
      (P.mem_weightSpace_iff_forall_lie.2 fun m => F.lie_torus m i))
  · by_cases h0 : ξ = 0
    · exact h0 ▸ zero_mem _
    obtain ⟨h, -⟩ | ⟨i, rfl, hi⟩ := F.eigen_cases h0 (P.mem_weightSpace_iff_forall_lie.1 hξ)
    · exact absurd h hα.1.1
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (F.rootVec_mem_rootSpan hα.2) hi

include hH in
/-- So its dimension is the number of these roots, over every group `M`, such as the centraliser of
the cocharacter, a Levi subgroup. -/
theorem finrank_radicalComodule_attractorIdeal (hl : P.IsDominant l)
    {M : Under (CommHopfAlgCat.of k H)}
    (hM : attractorIdeal (innerAction P.torus) l ≤ RingHom.ker (M.hom.hom : H →ₐ[k] M.right)) :
    Module.finrank k (P.radicalComodule _ _ M (isParabolic_attractorIdeal P hH hl) hM) =
      {α ∈ P.roots | 0 < l α}.ncard := by
  obtain ⟨ι, _, R, F, -⟩ := P.exists_rootDecomposition hH
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite {i | 0 < l (R.root i)}
  have h := finrank_span_eq_card (F.linearIndependent_rootVec.comp
    (Subtype.val : {i | 0 < l (R.root i)} → ι) Subtype.val_injective)
  have hr : {α ∈ P.roots | 0 < l α} = R.root '' {i | 0 < l (R.root i)} := by
    rw [← F.range_root]
    ext α
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  rw [hr, Set.ncard_image_of_injective _ R.root.injective, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, ← h]
  exact congrArg (fun W : Submodule k (PointDerivation k H) => Module.finrank k W)
    ((radicalLie_unipotentIdeal_eq_rootSpan P F).trans
      (congrArg (Submodule.span k) (Set.image_eq_range _ _)))

end Attractor

end HopfAlgebra.RadicalComoduleSanity

namespace HopfAlgebra.RadicalComoduleSanity.GLTwoTest

open GLTwoBorelTorus HopfPoint

variable {k : Type} [Field k] [IsAlgClosed k]

/-- `n` for `GL₂` consists of the strictly upper triangular tangent vectors. -/
theorem mem_radicalLie_glTwo {ξ : PointDerivation k (G k)} :
    ξ ∈ (glTwo k).radicalLie ↔ entry 1 0 ξ = 0 ∧ entry 0 0 ξ = 0 ∧ entry 1 1 ξ = 0 := by
  rw [BorelTorus.mem_radicalLie]
  have hone : PointDerivation.toForm k (G k) ξ ((1 : k) ⊗ₜ[k] (1 : GLTwo k)) = 0 :=
    PointDerivation.toForm_one ξ
  constructor
  · intro h
    refine ⟨h _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))), ?_, ?_⟩
    · have := h _ (Ideal.mem_map_of_mem _
        (Ideal.subset_span (show GLTwo.x 0 0 - 1 ∈ _ by simp)))
      simpa [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, hone, entry]
        using this
    · have := h _ (Ideal.mem_map_of_mem _
        (Ideal.subset_span (show GLTwo.x 1 1 - 1 ∈ _ by simp)))
      simpa [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub, hone, entry]
        using this
  · rintro ⟨h1, h2, h3⟩ a ha
    rw [show (glTwo k).radical = upperUnipotent k from rfl, upperUnipotent, Ideal.map_span] at ha
    have hgen : ∀ b ∈ ((Algebra.TensorProduct.includeRight : GLTwo k →ₐ[k] G k) ''
        {(GLTwo.x 1 0 : GLTwo k), GLTwo.x 0 0 - 1, GLTwo.x 1 1 - 1}),
        counit (R := k) b = 0 ∧ PointDerivation.toForm k (G k) ξ b = 0 := by
      rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
      · exact ⟨by simp [GLTwo.counit_x], h1⟩
      · refine ⟨by simp [GLTwo.counit_x, TensorProduct.tmul_sub], ?_⟩
        simpa [TensorProduct.tmul_sub, hone, entry] using h2
      · refine ⟨by simp [GLTwo.counit_x, TensorProduct.tmul_sub], ?_⟩
        simpa [TensorProduct.tmul_sub, hone, entry] using h3
    refine (Submodule.span_induction (p := fun b _ => counit (R := k) b = 0 ∧
      PointDerivation.toForm k (G k) ξ b = 0) (fun b hb => hgen b hb) ⟨by simp, by simp⟩
      (fun x y _ _ hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩)
      (fun c x _ hx => ⟨by simp [Bialgebra.counit_mul, hx.1], ?_⟩) ha).2
    simp [PointDerivation.toForm_mul, hx.1, hx.2]

/-- The upper tangent vector of `GL₂` lies in `n`. -/
theorem unitTangent_mem_radicalLie : unitTangent (k := k) 0 1 ∈ (glTwo k).radicalLie :=
  mem_radicalLie_glTwo.mpr (by simp [entry_unitTangent])

/-- `n` is a line for `GL₂`, unlike `Lie B`. -/
theorem radicalLie_glTwo_eq_span :
    (glTwo k).radicalLie = Submodule.span k {unitTangent 0 1} := by
  refine le_antisymm (fun ξ hξ => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr unitTangent_mem_radicalLie)
  obtain ⟨h1, h2, h3⟩ := mem_radicalLie_glTwo.mp hξ
  refine Submodule.mem_span_singleton.mpr ⟨entry 0 1 ξ, ext_entry fun i j => ?_⟩
  have hsmul : ∀ (c : k) (η : PointDerivation k (G k)),
      entry i j (c • η) = c * entry i j η := fun c η => by simp [entry]
  rw [hsmul, entry_unitTangent]
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

/-- The torus acts on `n` of `GL₂` through the positive root `(1, -1)`, not trivially and not
through its negative. -/
theorem radicalComodule_glTwo_weight (s : Multiplicative (ℤ × ℤ) →* k) :
    (TensorProduct.rid k (glTwo k).radicalLie
      ((AddMonoidAlgebra.lift k k (ℤ × ℤ) s).toLinearMap.lTensor (glTwo k).radicalLie
        ((glTwo k).radicalComodule.coact ⟨_, unitTangent_mem_radicalLie⟩)) :
          PointDerivation k (G k)) =
      s (Multiplicative.ofAdd (1, -1)) • unitTangent 0 1 := by
  refine (radicalComodule_point (glTwo k) s ⟨_, unitTangent_mem_radicalLie⟩).trans ?_
  refine ext_entry fun i j => ?_
  show entry i j (PointDerivation.adjoint ((glTwo k).torusPoint s) (unitTangent 0 1)) = _
  rw [entry_adjoint, show entry i j (s (Multiplicative.ofAdd ((1, -1) : ℤ × ℤ)) • unitTangent 0 1) =
    s (Multiplicative.ofAdd ((1, -1) : ℤ × ℤ)) * entry i j (unitTangent (k := k) 0 1) by
      simp [entry], entry_unitTangent]
  fin_cases i <;> fin_cases j <;> simp [e]

/-- For `GL₂` the space `n` is a line, whereas `Lie B` has dimension three. -/
theorem finrank_radicalComodule_glTwo (k : Type) [Field k] [IsAlgClosed k] :
    Module.finrank k (glTwo k).radicalComodule = 1 := by
  show Module.finrank k (glTwo k).radicalLie = 1
  rw [radicalLie_glTwo_eq_span]
  exact finrank_span_singleton (unitTangent_ne_zero 0 1)

/-- The torus acts on `n` of `GL₂` through the positive root `(1, -1)` and not, for instance,
through its negative. -/
theorem coact_radicalComodule_glTwo (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (w : (glTwo k).radicalComodule) :
    (glTwo k).radicalComodule.coact w =
      w ⊗ₜ[k] AddMonoidAlgebra.single ((1, -1) : ℤ × ℤ) 1 := by
  obtain ⟨ξ, hξ⟩ := w
  obtain ⟨h1, h2, h3⟩ := mem_radicalLie_glTwo.mp hξ
  refine radicalComodule_coact_of_weight (glTwo k) (w := ⟨ξ, hξ⟩)
    (FDComod.mem_weightSpace.1 (mem_weightSpace_adjointComodule_iff.2
      ((glTwo k).mem_weightSpace_iff_forall_lie.1 (mem_weightSpace_iff.2 fun i j h => ?_))))
  fin_cases i <;> fin_cases j <;> simp_all [e]

/-- The torus of a group can act non-trivially on `n`. -/
theorem exists_radicalComodule_nontrivial :
    ∃ (P : BorelTorus (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[AlgebraicClosure ℚ]
        GLTwo (AlgebraicClosure ℚ)) (ℤ × ℤ)) (w : P.radicalLie),
      P.radicalComodule.coact w ≠
        w ⊗ₜ[AlgebraicClosure ℚ] (1 : AddMonoidAlgebra (AlgebraicClosure ℚ) (ℤ × ℤ)) := by
  let K := AlgebraicClosure ℚ
  let c : AddMonoidAlgebra K (ℤ × ℤ) →ₗ[K] K :=
    Finsupp.lapply (1, -1) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  let w : (glTwo K).radicalLie := ⟨_, unitTangent_mem_radicalLie⟩
  have e : ∀ a, TensorProduct.rid K _ (c.lTensor (glTwo K).radicalLie (w ⊗ₜ[K] a)) = c a • w :=
    fun a => by simp
  refine ⟨glTwo K, w, fun h => unitTangent_ne_zero (k := K) 0 1 (congrArg Subtype.val
    (show w = 0 from ?_))⟩
  have h' := (e _).symm.trans ((congrArg (fun z => TensorProduct.rid K _
    (c.lTensor (glTwo K).radicalLie z)) ((coact_radicalComodule_glTwo K w).symm.trans h)).trans
      (e 1))
  simpa [c, AddMonoidAlgebra.one_def] using h'

end HopfAlgebra.RadicalComoduleSanity.GLTwoTest

end
