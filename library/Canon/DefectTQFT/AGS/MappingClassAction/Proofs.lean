/-
The mapping class group and the truncated moduli algebra: the proof.
-/
import Canon.AGS.Representation.Proofs
import Canon.Lemmas.FurtherTheory.AGS.InducedComparison
import Canon.Lemmas.FurtherTheory.AGS.Lift
import Canon.Lemmas.FurtherTheory.AGS.LoopDirection
import Canon.Lemmas.FurtherTheory.QuantumRepresentationOperators
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.CurveTwists
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.LiftExists
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.LiftUnique
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.Realisation
import Canon.DefectTQFT.AGS.MappingClassAction.Statements
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.Handlebody.TwistOperators
import Canon.Lemmas.DefectTQFT.AGS.ActionAssembly
import Canon.Lemmas.FurtherTheory.FatGraph.Existence
import Canon.Lemmas.DefectTQFT.AGS.LiftMul
import Canon.Lemmas.DefectTQFT.AGS.StabilizerGenerators
import Canon.Lemmas.FurtherTheory.AGS.ModuliAction
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Supplements.AGS.ModuliProjection
import Canon.Lemmas.FurtherProofs.PrintedClaims.Proofs.AlekseevSchomerus.LevelModules
import Canon.Lemmas.DefectTQFT.AGS.ProjectiveConjugation
import Canon.Lemmas.FurtherTheory.AGS.ClosedLift

/-!
# The mapping class group acts on the truncated moduli algebra

The proof of the theorem of Alekseev and Schomerus on the action of the mapping class group of a
closed surface on the truncated moduli algebra.  Every diffeomorphism lifts to the group of the
twists about the handle loops, whose action is implemented by twist elements; on the moduli
algebra these become the operators that a Reshetikhin–Turaev theory gives to the same twists.

## Main results

* `DefectTQFT.AGS.exists_isLift_mem_twistGroup`: lifts in the group of the handle twists.
* `DefectTQFT.AGS.acts_of_isModular`: the action for one modular category.
* `DefectTQFT.AGS.mappingClassGroup_acts_on_moduliAlgebra_proved`: the theorem.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open scoped Manifold ContDiff
open FactorizationHomology QuantumGroup

namespace DefectTQFT.AGS

/-- **Every diffeomorphism has a lift in the group of the handle twists.** -/
theorem exists_isLift_mem_twistGroup {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) (f : Surface.diffeoGroup o (∅ : Set S)) :
    ∃ ρ ∈ twistGroup g, IsLiftAlong g e.toMap (f : S ≃ₜ S) ρ := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have := hS.connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine ⟨1, one_mem _, rfl, PathConnectedSpace.somePath _ _, fun a => ?_⟩
    have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
    obtain rfl : a = 1 := Subsingleton.elim _ _
    simp only [_root_.map_one]
  · obtain ⟨ρ, hρ⟩ := exists_isLift hg hS e f
    exact ⟨ρ, twistGroup_eq g ρ hρ.1, hρ⟩

/-- The part of the theorem about one modular category. -/
theorem acts_of_isModular {Q : Type 1} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q] [TensorCat.IsFusion ℂ Q]
    [HasFiniteBiproducts Q] [Finite (TensorCat.SimpleClass Q)] {θQ : 𝟭 Q ≅ 𝟭 Q}
    (hθ : TensorCat.IsModular ℂ θQ) (F : BraidedCategory.CoendAlgebra Q) :
    ∃ _ : ∀ X : Q, (tensorLeft X).IsLeftAdjoint,
      ∀ g : ℕ,
        let V := ReshetikhinTuraev.stateSpace ℂ Q g
        let EndV := Module.End ℂ V
        let AutV := V ≃ₗ[ℂ] V
        let Proj := (𝟙_ Q ⟶ (_root_.AGS.graphAlgebra F g).X) →ₗ[ℂ] EndV
        (∃ π : Proj, IsModuliProjection ℂ θQ F g Fin.elim0 π) ∧
        ∀ π : Proj, IsModuliProjection ℂ θQ F g Fin.elim0 π →
        ∀ (S : DGGPR.DecoratedSurface Q) (hS : S.marks = ∅),
          let X := S.surface.carrier
          let o := S.surface.orientation
          Surface.IsOfType X g 0 0 →
          let Γ := Surface.Mod o (∅ : Set X)
          let P := standardPattern g
          let W := FreeGroup (Fin (2 * g))
          Nonempty (FatGraph P o) ∧
          ∀ e : FatGraph P o,
            (∀ f : Surface.diffeoGroup o (∅ : Set X), (∃ ρ : MulAut W, IsLift g 0 e f ρ) ∧
              ∀ ρ : MulAut W, IsLift g 0 e f ρ →
                ∃ φ : GluingPattern.algebra P F ≅ GluingPattern.algebra P F, ∀ φ',
                  FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F ρ.toMonoidHom φ' ↔
                    φ' = φ.hom) ∧
            ∃ (α : Γ →* (EndV ≃ₐ[ℂ] EndV)) (r : Γ →* LinearEquiv.ProjGenLinGroup ℂ V),
              (∀ α' : Γ →* (EndV ≃ₐ[ℂ] EndV), α' = α ↔
                ∀ (f : Surface.diffeoGroup o (∅ : Set X)) (ρ : MulAut W) φ, IsLift g 0 e f ρ →
                  FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F ρ.toMonoidHom φ →
                    ∀ x, α' (QuotientGroup.mk f) (π x) = π (x ≫ φ.hom)) ∧
              (∀ m (h : AutV), r m = QuotientGroup.mk h ↔ ∀ x, α m x = h.conj x) ∧
              (∀ h h' : AutV, h.conj = h'.conj →
                ∃ a : ℂ, a ≠ 0 ∧ h'.toLinearMap = a • h.toLinearMap) ∧
              (∀ (c : Set X) (t : Γ), Surface.IsDehnTwist o ∅ c t →
                (∃ w : W, IsSimpleLoopWord P w ∧ IsCurveWord e c w) ∧
                ∀ w : W, IsSimpleLoopWord P w → IsCurveWord e c w →
                  (w = 1 → r t = 1) ∧ (w ≠ 1 → ∃ x, (x = w ∨ x = w⁻¹) ∧
                    ∃ κ : 𝟭 Q ≅ 𝟭 Q, κ ≪≫ κ = θQ.symm ∧ ∃ M N, ∃ h : AutV,
                      FurtherTheory.AGS.IsPathMonodromy κ P F x M ∧
                      (∀ Y : Q, _root_.AGS.quantumTrace θQ N Y =
                        _root_.AGS.quantumCharacter κ M Y) ∧
                      LinearEquiv.toLinearMap h = π (dehnTwistElement ℂ θQ N) ∧
                        r t = QuotientGroup.mk h)) ∧
              ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θQ →
                Nonempty (RTTheory ℂ θQ D) ∧
                ∀ Z : RTTheory ℂ θQ D,
                  ∃ L : V ≃ₗ[ℂ] Z.obj S, ∀ m (h : AutV),
                    r m = QuotientGroup.mk h →
                    quantumRepresentation Z.isGraphTQFT.1 S hS m =
                      QuotientGroup.mk (L.symm ≪≫ₗ h ≪≫ₗ L) := by
  let _ : RigidCategory Q := rigidCategoryOfRightRigidCategory
  obtain ⟨hadj, hAGS⟩ := _root_.AGS.moduliAlgebra_iso_end_stateSpace_of_isModular hθ F
  have := hadj
  have := Fintype.ofFinite (TensorCat.SimpleClass Q)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Q)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := Q)
  obtain ⟨κ₀, hκ₀⟩ := _root_.AGS.exists_sqrt_natIso ℂ θQ.symm
  refine ⟨hadj, fun g => ?_⟩
  obtain ⟨M₀, -, -, -, -, ⟨-, M₁, hM₁, ⟨-, -, π₀, hsurj, hmulπ, hone, hker⟩, -⟩, -⟩ :=
    hAGS κ₀ hκ₀ g
  refine ⟨⟨π₀, Supplements.AGS.isModuliProjection hθ hκ₀ hM₁ ⟨hsurj, hmulπ, hone, hker⟩⟩,
    fun π hπM S hS hg => ?_⟩
  obtain ⟨-, κ, M, hκ, hM, hπ⟩ := isModuliProjection_iff.1 hπM
  refine ⟨FurtherTheory.FatGraph.exists_fatGraphEmbedding hg _, fun e => ?_⟩
  obtain ⟨D₀, hD₀⟩ := IsAlgClosed.exists_pow_nat_eq (TensorCat.premodularDim ℂ θQ) two_pos
  obtain ⟨Z₀, -⟩ := RT.exists_rtTheory hθ hD₀
  have hmul := fun {f f' ρ ρ'} =>
    IsLiftAlong.diffeoGroup_mul (o := S.surface.orientation) (e := e.toMap)
    (f := f) (f' := f') (ρ := ρ) (ρ' := ρ')
  have hreal : 1 ≤ g → ∀ ρ ∈ twistGroup g, ∃ f : Surface.diffeoGroup S.surface.orientation
      (∅ : Set S.surface.carrier), IsLiftAlong g e.toMap (f : S.surface.carrier ≃ₜ _) ρ :=
    fun hg' ρ hρ => exists_diffeoGroup_isLift hg' hg e (twistGroup_boundaryWord hρ)
  have huniq := fun (hg' : 1 ≤ g) f f' ρ h h' =>
    mk_eq_of_isLift hg' hg e (f := f) (f' := f') (ρ := ρ) h h'
  have hstab := twistGroup_eq g
  have hzero : g = 0 → Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ Q g) = 1 := by
    rintro rfl
    exact (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ Q)))
      (TensorCat.IsFusion.unit_end (k := ℂ) (C := Q))).finrank_eq.symm.trans
        (Module.finrank_self ℂ)
  have hπs : Function.Surjective π := hπ.1
  -- an action from each theory
  have hact : ∀ (D : ℂ), D ^ 2 = TensorCat.premodularDim ℂ θQ → ∀ Z : RTTheory ℂ θQ D,
      ∃ r' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
          LinearEquiv.ProjGenLinGroup ℂ (Z.obj S),
        IsQuantumRepresentation Z.map S hS r' ∧
        ∃ L : ReshetikhinTuraev.stateSpace ℂ Q g ≃ₗ[ℂ] Z.obj S,
          IsCompatibleAction θQ F S.surface.orientation e.toMap π
            ((projectiveConj ℂ _).comp ((projectiveCongr L).symm.toMonoidHom.comp r')) := by
    intro D hD Z
    obtain ⟨W, φ, hφ, L, r', hr', hgen⟩ := exists_rtTwistOperators hθ F hD Z S hS hg e
    obtain ⟨act, ψ, hψ⟩ := exists_loopCoordinates hφ hθ hκ hM hπ
    obtain ⟨L', hL'⟩ := exists_isCompatibleAction hθ hφ hmul hreal huniq hgen hψ hstab hzero
    exact ⟨r', hr', L', hL'⟩
  obtain ⟨W, φ, hφ, -⟩ := exists_rtTwistOperators hθ F hD₀ Z₀ S hS hg e
  obtain ⟨act, ψ, hψ⟩ := exists_loopCoordinates hφ hθ hκ hM hπ
  obtain ⟨r₀, -, L₀, hr⟩ := hact D₀ hD₀ Z₀
  set r := (projectiveCongr L₀).symm.toMonoidHom.comp r₀ with hrdef
  have hall : ∀ ρ ∈ twistGroup g, ∃ Φ,
      IsInducedEndomorphism θQ (standardPattern g) F ρ.toMonoidHom Φ := fun ρ hρ => by
    obtain ⟨K, hK⟩ := exists_implements hφ hθ hρ
    exact hψ.exists_induced hφ hK
  have hlift := isLift_zero_iff hg e
  have hinduced : ∀ f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
      ∃ ρ Φ, IsLiftAlong g e.toMap (f : S.surface.carrier ≃ₜ _) ρ ∧
        IsInducedEndomorphism θQ (standardPattern g) F ρ.toMonoidHom Φ := fun f => by
    obtain ⟨ρ, hρ, hf⟩ := exists_isLift_mem_twistGroup hg e f
    obtain ⟨Φ, hΦ⟩ := hall ρ hρ
    exact ⟨ρ, Φ, hf, hΦ⟩
  have huni : ∀ α', IsCompatibleAction θQ F S.surface.orientation e.toMap π α' →
      α' = (projectiveConj ℂ _).comp r := fun α' h' => MonoidHom.ext fun m => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective m
    obtain ⟨ρ, Φ, hf, hΦ⟩ := hinduced f
    refine AlgEquiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hπs y
    rw [h' f ρ Φ hf hΦ x, hr f ρ Φ hf hΦ x]
  have hend := fun (ρ : MulAut (FreeGroup (Fin (2 * g)))) (hρ : ρ (boundaryWord g) = boundaryWord g)
      (Φ : _root_.AGS.graphAlgebra F g ⟶ _root_.AGS.graphAlgebra F g) =>
    (FurtherTheory.AGS.isMonodromyEndomorphism_iff θQ ρ hρ Φ).trans
      ⟨fun h => h.2.2, fun h => ⟨hθ.1.2, ⟨κ₀, hκ₀⟩, h⟩⟩
  have hΨ := fun ρ => isMonodromyEndomorphism_loopAction (F := F) (g := g) (m := 0) hθ ρ
  refine ⟨fun f => ⟨let ⟨ρ, _, hf, _⟩ := hinduced f; ⟨ρ, (hlift _ _).2 hf⟩, fun ρ hf =>
      ⟨loopAction hθ F g 0 ⟨ρ, hf.2.2.1⟩, fun φ' => ⟨fun h => h.unique (hΨ ⟨ρ, hf.2.2.1⟩),
        fun h => h ▸ hΨ ⟨ρ, hf.2.2.1⟩⟩⟩⟩,
    (projectiveConj ℂ _).comp r, r, fun α' => ⟨?_, fun h => huni α' fun f ρ Φ hf hΦ x =>
      h f ρ Φ ((hlift _ _).2 hf) ((hend ρ hf.1 Φ).2 hΦ) x⟩, fun m h => ?_,
    fun h h' => exists_smul_of_conj_eq, fun c t ht => ?_, fun D hD => ?_⟩
  · rintro rfl f ρ φ hf hφ x
    exact hr f ρ φ ((hlift _ _).1 hf) ((hend ρ ((hlift _ _).1 hf).1 φ).1 hφ) x
  · obtain ⟨h₀, hh⟩ := QuotientGroup.mk_surjective (r m)
    simp only [MonoidHom.comp_apply, ← hh, projectiveConj_mk]
    rw [mk_eq_mk_iff_conj, LinearEquiv.ext_iff]
  · obtain ⟨hw, hrep⟩ := isCurveWord_dehnTwist hg e ht
    refine ⟨hw, fun w hs hw => ⟨?_, fun hw1 => ?_⟩⟩
    · -- a circle with the trivial word: its twist lifts to the identity
      rintro rfl
      obtain ⟨σ, hσ, τ, w₁, hstd, hww, f, rfl, hf⟩ := hrep 1 hs hw
      have hw₁ : w₁ = 1 := σ.map_eq_one_iff.1 (by rcases hww with h | h <;> simpa using h.symm)
      have hτ : τ = 1 := by
        rcases hstd with ⟨i, -, rfl, -⟩ | ⟨m, hm, hb, rfl⟩
        · exact absurd hw₁ (FreeGroup.of_ne_one _)
        · refine inv_eq_one.2 (MulEquiv.ext fun y => DFunLike.congr_fun (FreeGroup.ext_hom
            (twistSeparating hm).toMonoidHom (MonoidHom.id _) fun i => ?_) y)
          rcases exists_indexA_or_indexB i with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact (twistSeparating_apply hm j).1.trans (by simp [← hb, hw₁])
          · exact (twistSeparating_apply hm j).2.trans (by simp [← hb, hw₁])
      rw [hτ, mul_one, mul_inv_cancel] at hf
      have hid : IsInducedEndomorphism θQ (standardPattern g) F
          (1 : MulAut (FreeGroup (Fin (2 * g)))).toMonoidHom (𝟙 _) := by
        obtain ⟨-, N, hN, -⟩ := hall 1 (one_mem _)
        exact ⟨N, hN, fun v V => Category.comp_id _⟩
      refine projectiveConj_injective (AlgEquiv.ext fun y => ?_)
      obtain ⟨x, rfl⟩ := hπs y
      rw [map_one, AlgEquiv.one_apply]
      exact (hr f 1 (𝟙 _) hf hid x).trans (congrArg π (Category.comp_id x))
    -- the circle is the direction of the loop in which the weight of the ends is `1`
    obtain ⟨x, hx, he, hs', hw'⟩ : ∃ x, (x = w ∨ x = w⁻¹) ∧
        endWeight (standardPattern g) x = 1 ∧ IsSimpleLoopWord (standardPattern g) x ∧
          IsCurveWord e c x := by
      rcases FurtherTheory.AGS.endWeight_eq_one_or_neg_one (standardPattern g) hw1 with he | he
      · exact ⟨w, .inl rfl, he, hs, hw⟩
      · exact ⟨w⁻¹, .inr rfl, by rw [FurtherTheory.AGS.endWeight_inv, he]; rfl,
          FurtherTheory.AGS.isSimpleLoopWord_inv hs, FurtherTheory.AGS.isCurveWordAlong_inv hw⟩
    obtain ⟨σ, hσ, τ, w₁, hstd, hww, f, rfl, hf⟩ := hrep x hs' hw'
    obtain ⟨N, h, hN, hh⟩ := exists_twistElement_class hθ hφ hπs hψ hr hσ hstd hww hf
    obtain ⟨Mx, hMx, htr⟩ :=
      FurtherTheory.AGS.exists_isPathMonodromy_characters hκ₀ hθ.1.2 he hN
    exact ⟨x, hx, κ₀, hκ₀, Mx, N, h, hMx, htr, hh⟩
  · obtain ⟨Z, -⟩ := RT.exists_rtTheory hθ hD
    refine ⟨⟨Z⟩, fun Z => ?_⟩
    obtain ⟨r', hr', L, hL⟩ := hact D hD Z
    obtain rfl :=
      FurtherTheory.QuantumRepresentationOperators.eq_quantumRepresentation Z.isGraphTQFT.1 hS hr'
    refine ⟨L, fun m h hm => ?_⟩
    have e' := projectiveConj_injective (DFunLike.congr_fun (huni _ hL) m)
    rw [hm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq,
      projectiveCongr_mk] at e'
    exact e'

/-- The simple tilting modules of nonzero quantum dimension are the indecomposable ones with a
highest weight of the level. -/
theorem simple_dim_ne_zero_iff {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [Fact C.IsFiniteType]
    [Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ)]
    [(Tilting.isTilting C (s ^ C.index)).IsMonoidal]
    (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) :
    Simple X.obj ∧ PivotalCategoryB.dim X ≠ 0 ↔
      ∃ x : C.levelWeights k, Tilting.IsIndecomposableTilting C (s ^ C.index) x X.obj := by
  rw [Hopf.FDRep.simple_iff, and_assoc, Subtype.exists]
  simp only [exists_prop]
  exact FurtherProofs.AlekseevSchomerus.irreducible_dim_ne_zero_iff C hC k s hs X

/-- **The mapping class group acts on the truncated moduli algebra by inner automorphisms
implementing the Reshetikhin–Turaev representation.**

Route: the action of the diffeomorphisms on the loop algebra (Proposition 27 of the source, in its
Section 9.1): `DefectTQFT.AGS.exists_isLift_mem_twistGroup` gives each a lift in the group generated
by the twists about the loops of the handles and over the gaps between neighbours, which is the
whole stabiliser of the word around the cilium (`DefectTQFT.twistGroup_eq`), and two lifts of one
automorphism give one class (`DefectTQFT.AGS.mk_eq_of_isLift`).  The moduli algebra is simple and
is `End(V_g)`: `AGS.moduliAlgebra_iso_end_stateSpace_of_isModular`.  Departure: the implementers
are built from the twist elements of a handle family (`DefectTQFT.exists_implementer_class`,
`DefectTQFT.exists_isCompatibleAction`), not obtained from simplicity alone.  The elements of
the Dehn twists: `DefectTQFT.AGS.isCurveWord_dehnTwist` brings each twist to a standard one and
`DefectTQFT.exists_twistElement_class` gives its element.  The comparison with Reshetikhin and
Turaev, which the source cites: the theory exists by `DefectTQFT.RT.exists_rtTheory`, and
`DefectTQFT.exists_rtTwistOperators` computes its operators of those generating twists by turns of
the handlebody and of its complement on fillings and closings.  The category of the level is
modular by `AGS.exists_modular_levelCategory`, its simple objects are described in
`FurtherProofs.AlekseevSchomerus.irreducible_dim_ne_zero_iff`. -/
theorem mappingClassGroup_acts_on_moduliAlgebra_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    let Tilt := Tilting.isTilting C (s ^ C.index)
    let T : Type 1 := Tilt.FullSubcategory
    ∃ (_ : Fact (∀ M, Tilt M → Tilt Mᘁ)) (_ : Tilt.IsMonoidal) (_ : BraidedCategory T)
      (θ : 𝟭 T ≅ 𝟭 T),
      (∀ (X Y : T) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : T) (v : X.obj.V), (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      (∀ X : T, Simple X.obj ∧ PivotalCategoryB.dim X ≠ 0 ↔
        ∃ x : C.levelWeights k, Tilting.IsIndecomposableTilting C (s ^ C.index) x X.obj) ∧
      let N := TensorIdeal.negligible ℂ T
      let θQ := TensorIdeal.Quotient.natIsoId N θ
      let Q : Type 1 := TensorCat.Semisimplification ℂ T
      ∃ (_ : TensorCat.IsFusion ℂ Q) (_ : HasFiniteBiproducts Q)
        (_ : Finite (TensorCat.SimpleClass Q)),
      TensorCat.IsModular ℂ θQ ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass Q,
        ∀ x : C.levelWeights k, ∃ X : T,
          Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) X.obj ∧
            Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj X)) ∧
      Nonempty (BraidedCategory.CoendAlgebra Q) ∧
      ∀ F : BraidedCategory.CoendAlgebra Q,
        ∃ _ : ∀ X : Q, (tensorLeft X).IsLeftAdjoint,
          ∀ g : ℕ,
            let V := ReshetikhinTuraev.stateSpace ℂ Q g
            let EndV := Module.End ℂ V
            let AutV := V ≃ₗ[ℂ] V
            let Proj := (𝟙_ Q ⟶ (_root_.AGS.graphAlgebra F g).X) →ₗ[ℂ] EndV
            (∃ π : Proj, IsModuliProjection ℂ θQ F g Fin.elim0 π) ∧
            ∀ π : Proj, IsModuliProjection ℂ θQ F g Fin.elim0 π →
            ∀ (S : DGGPR.DecoratedSurface Q) (hS : S.marks = ∅),
              let X := S.surface.carrier
              let o := S.surface.orientation
              Surface.IsOfType X g 0 0 →
              let Γ := Surface.Mod o (∅ : Set X)
              let P := standardPattern g
              let W := FreeGroup (Fin (2 * g))
              Nonempty (FatGraph P o) ∧
              ∀ e : FatGraph P o,
                (∀ f : Surface.diffeoGroup o (∅ : Set X), (∃ ρ : MulAut W, IsLift g 0 e f ρ) ∧
                  ∀ ρ : MulAut W, IsLift g 0 e f ρ →
                    ∃ φ : GluingPattern.algebra P F ≅ GluingPattern.algebra P F, ∀ φ',
                      FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F ρ.toMonoidHom φ' ↔
                        φ' = φ.hom) ∧
                ∃ (α : Γ →* (EndV ≃ₐ[ℂ] EndV)) (r : Γ →* LinearEquiv.ProjGenLinGroup ℂ V),
                  (∀ α' : Γ →* (EndV ≃ₐ[ℂ] EndV), α' = α ↔
                    ∀ (f : Surface.diffeoGroup o (∅ : Set X)) (ρ : MulAut W) φ, IsLift g 0 e f ρ →
                      FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F ρ.toMonoidHom φ →
                        ∀ x, α' (QuotientGroup.mk f) (π x) = π (x ≫ φ.hom)) ∧
                  (∀ m (h : AutV), r m = QuotientGroup.mk h ↔ ∀ x, α m x = h.conj x) ∧
                  (∀ h h' : AutV, h.conj = h'.conj →
                    ∃ a : ℂ, a ≠ 0 ∧ h'.toLinearMap = a • h.toLinearMap) ∧
                  (∀ (c : Set X) (t : Γ), Surface.IsDehnTwist o ∅ c t →
                    (∃ w : W, IsSimpleLoopWord P w ∧ IsCurveWord e c w) ∧
                    ∀ w : W, IsSimpleLoopWord P w → IsCurveWord e c w →
                      (w = 1 → r t = 1) ∧ (w ≠ 1 → ∃ x, (x = w ∨ x = w⁻¹) ∧
                        ∃ κ : 𝟭 Q ≅ 𝟭 Q, κ ≪≫ κ = θQ.symm ∧ ∃ M N, ∃ h : AutV,
                          FurtherTheory.AGS.IsPathMonodromy κ P F x M ∧
                          (∀ Y : Q, _root_.AGS.quantumTrace θQ N Y =
                            _root_.AGS.quantumCharacter κ M Y) ∧
                          LinearEquiv.toLinearMap h = π (dehnTwistElement ℂ θQ N) ∧
                            r t = QuotientGroup.mk h)) ∧
                  ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θQ →
                    Nonempty (RTTheory ℂ θQ D) ∧
                    ∀ Z : RTTheory ℂ θQ D,
                      ∃ L : V ≃ₗ[ℂ] Z.obj S, ∀ m (h : AutV),
                        r m = QuotientGroup.mk h →
                        quantumRepresentation Z.isGraphTQFT.1 S hS m =
                          QuotientGroup.mk (L.symm ≪≫ₗ h ≪≫ₗ L) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  exact (_root_.AGS.exists_modular_levelCategory C hC k hk s hs w₀ hw).imp fun hD h =>
    h.imp fun hM h => h.imp fun br h => h.imp fun θ h =>
      ⟨h.1, h.2.1, simple_dim_ne_zero_iff C hC k s hs, h.2.2.imp fun hfus h =>
        h.imp fun hbip h => h.imp fun hfin h => ⟨h.1, h.2,
          _root_.AGS.nonempty_coendAlgebra_of_isFusion ℂ, acts_of_isModular h.1⟩⟩

end DefectTQFT.AGS
