import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.AlgebraicTopology.TQFT.Local.MadsenTillmann
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Finite.Perm

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

universe u

namespace NonSymmetricSanity

section Algebra

variable (C : Type*) [Category C] [MonoidalCategory C]

/-- `T(X)` is free: a map `X → N` into a monoid extends uniquely along the unit `X → T(X)` to a
monoid map `T(X) → N`. -/
theorem tensorAlgebra_existsUnique_lift [(Mon.forget C).IsRightAdjoint] (X : C) (N : Mon C)
    (f : X ⟶ N.X) : ∃! g : (Mon.tensorAlgebra C).obj X ⟶ N,
      (Adjunction.ofIsRightAdjoint (Mon.forget C)).unit.app X ≫ g.hom = f := by
  let adj := Adjunction.ofIsRightAdjoint (Mon.forget C)
  refine ⟨(adj.homEquiv X N).symm f, ?_, fun g hg => (adj.homEquiv X N).injective ?_⟩
  · have h := (adj.homEquiv X N).apply_symm_apply f
    rw [adj.homEquiv_unit] at h
    exact h
  · exact (adj.homEquiv_unit X N g).trans (hg.trans ((adj.homEquiv X N).apply_symm_apply f).symm)

/-- The tensor algebra on an initial object is the initial monoid (`T(0) = 𝟙`). -/
theorem tensorAlgebra_isInitial [(Mon.forget C).IsRightAdjoint] (X : C) (hX : IsInitial X) :
    Nonempty (IsInitial ((Mon.tensorAlgebra C).obj X)) := by
  have := (Adjunction.ofIsRightAdjoint (Mon.forget C)).leftAdjoint_preservesColimits
  exact ⟨IsInitial.isInitialObj (Mon.forget C).leftAdjoint X hX⟩

variable [BraidedCategory C]

/-- `Sym(X)` is free commutative: a map `X → N` into a commutative monoid extends uniquely along
the unit to a map of commutative monoids `Sym(X) → N`. -/
theorem symmetricAlgebra_existsUnique_lift [(CommMon.forget C).IsRightAdjoint] (X : C)
    (N : CommMon C) (f : X ⟶ N.X) : ∃! g : (CommMon.symmetricAlgebra C).obj X ⟶ N,
      (Adjunction.ofIsRightAdjoint (CommMon.forget C)).unit.app X ≫ g.hom.hom = f := by
  let adj := Adjunction.ofIsRightAdjoint (CommMon.forget C)
  refine ⟨(adj.homEquiv X N).symm f, ?_, fun g hg => (adj.homEquiv X N).injective ?_⟩
  · have h := (adj.homEquiv X N).apply_symm_apply f
    rw [adj.homEquiv_unit] at h
    exact h
  · exact (adj.homEquiv_unit X N g).trans (hg.trans ((adj.homEquiv X N).apply_symm_apply f).symm)

/-- The symmetric algebra on an initial object is the initial commutative monoid. -/
theorem symmetricAlgebra_isInitial [(CommMon.forget C).IsRightAdjoint] (X : C)
    (hX : IsInitial X) : Nonempty (IsInitial ((CommMon.symmetricAlgebra C).obj X)) := by
  have := (Adjunction.ofIsRightAdjoint (CommMon.forget C)).leftAdjoint_preservesColimits
  exact ⟨IsInitial.isInitialObj (CommMon.forget C).leftAdjoint X hX⟩

end Algebra

/-- In sets, level `n` of `GX` is `Σₙ × Xₙ`: it has `n! · |Xₙ|` elements. -/
theorem freeOfSequence_card (X : ℕ → Type) (n : ℕ) :
    Nat.card (((SymmetricSequence.freeOfSequence Type).obj X).obj ⟨n⟩) =
      n.factorial * Nat.card (X n) := by
  let e₁ : ((SymmetricSequence.freeOfSequence Type).obj X).obj ⟨n⟩ ≃
      Σ m : ℕ, Σ _ : (Fin m ≃ Fin n), X m :=
    (sigmaObjIso _ _ ≪≫ Types.coproductIso _).toEquiv.trans
      (Equiv.sigmaCongrRight fun m => (Types.coproductIso fun _ : Fin m ≃ Fin n => X m).toEquiv)
  let e₂ : (Σ m : ℕ, Σ _ : (Fin m ≃ Fin n), X m) ≃ Equiv.Perm (Fin n) × X n :=
    { toFun := fun ⟨m, σ, x⟩ => by
        obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩
        exact (σ, x)
      invFun := fun p => ⟨n, p.1, p.2⟩
      left_inv := fun ⟨m, σ, x⟩ => by
        obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_prod, Nat.card_perm, Nat.card_fin]

/-- The free functor `G` is left adjoint to the forgetful functor `U` from symmetric sequences
to sequences. -/
theorem freeOfSequence_adjunction (M : Type*) [Category M] [HasCoproducts.{0} M] :
    Nonempty (SymmetricSequence.freeOfSequence M ⊣ SymmetricSequence.forget M) :=
  let adj := fun n : ℕ => evaluationAdjunctionRight M (⟨n⟩ : PermutationCategory)
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun g n => (adj n).homEquiv _ _
            (Limits.Sigma.ι (fun n => (SymmetricSequence.free M n).obj (X n)) n ≫ g)
          invFun := fun f => Limits.Sigma.desc fun n => ((adj n).homEquiv _ _).symm (f n)
          left_inv := fun g => Limits.Sigma.hom_ext _ _ fun n => by simp
          right_inv := fun f => funext fun n => by
            dsimp only
            rw [Limits.Sigma.ι_desc]
            exact ((adj n).homEquiv _ _).apply_symm_apply (f n) }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => Limits.Sigma.hom_ext _ _ fun n => by
        change Limits.Sigma.ι (fun n => (SymmetricSequence.free M n).obj (X' n)) n ≫
            Limits.Sigma.desc (fun n => ((adj n).homEquiv _ Y).symm (f n ≫ g n)) =
          Limits.Sigma.ι (fun n => (SymmetricSequence.free M n).obj (X' n)) n ≫
            Limits.Sigma.map (fun n => (SymmetricSequence.free M n).map (f n)) ≫
              Limits.Sigma.desc (fun n => ((adj n).homEquiv _ Y).symm (g n))
        rw [Limits.Sigma.ι_desc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc]
        exact (adj n).homEquiv_naturality_left_symm (f n) (g n)
      homEquiv_naturality_right := fun {X Y Y'} f g => funext fun n => by
        change (adj n).homEquiv _ Y' (Limits.Sigma.ι
            (fun n => (SymmetricSequence.free M n).obj (X n)) n ≫ f ≫ g) =
          (adj n).homEquiv _ Y (Limits.Sigma.ι
            (fun n => (SymmetricSequence.free M n).obj (X n)) n ≫ f) ≫ g.app ⟨n⟩
        exact (congrArg ((adj n).homEquiv _ Y') (Category.assoc _ _ _).symm).trans
          ((adj n).homEquiv_naturality_right _ _) }⟩

/-- `V ⊣ U`: maps `VX → Y` of symmetric spectra are maps `X → UY` of spectra. -/
theorem symmetrization_homEquiv [SSet.SymmetricSpectrum.underlying.{u}.IsRightAdjoint]
    (X : SSet.Spectrum.{u}) (Y : SSet.SymmetricSpectrum.{u}) :
    Nonempty ((SSet.Spectrum.symmetrization.obj X ⟶ Y) ≃
      (X ⟶ SSet.SymmetricSpectrum.underlying.obj Y)) :=
  ⟨(Adjunction.ofIsRightAdjoint _).homEquiv X Y⟩

/-- `V` sends the one-point spectrum `∗ = U∗` to an initial symmetric spectrum. -/
theorem symmetrization_trivial_isInitial [SSet.SymmetricSpectrum.underlying.{u}.IsRightAdjoint] :
    Nonempty (IsInitial (SSet.Spectrum.symmetrization.obj
      (SSet.SymmetricSpectrum.underlying.obj SSet.SymmetricSpectrum.trivial.{u}))) := by
  have := Adjunction.leftAdjoint_preservesColimits
    (Adjunction.ofIsRightAdjoint SSet.SymmetricSpectrum.underlying.{u})
  refine ⟨IsInitial.isInitialObj SSet.SymmetricSpectrum.underlying.leftAdjoint _ ?_⟩
  exact IsInitial.ofUniqueHom
    (fun Y => ⟨fun n => Y.base n, fun _ => Category.id_comp _, fun n => (Y.σ_base n).symm⟩)
    (fun Y m => SSet.Spectrum.Hom.ext (funext fun n =>
      (Category.id_comp _).symm.trans (SSet.Spectrum.Hom.base m n)))

/-- The one-point spectrum is strictly bounded below: `∗ ∧ S¹ ≅ ∗` at every level. -/
theorem isStrictlyBoundedBelow_trivial :
    (SSet.SymmetricSpectrum.underlying.obj
      SSet.SymmetricSpectrum.trivial.{u}).IsStrictlyBoundedBelow := by
  unfold SSet.Spectrum.IsStrictlyBoundedBelow
  refine ⟨0, fun m _ => ?_⟩
  show IsPushout (SSet.circleCollapse (𝟙_ SSet.{u}) (𝟙 _)) (toUnit _) (toUnit _) (𝟙 _)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (inl := toUnit _) (inr := 𝟙 _)
    (toUnit_unique _ _) (fun s => s.inr) (fun s => ?_) (fun s => Category.id_comp _)
    (fun s m _ h => (Category.id_comp m).symm.trans h))
  have h := coprod.inr ≫= s.condition
  simp only [SSet.circleCollapse] at h
  erw [coprod.inr_desc_assoc] at h
  simp only [id_whiskerRight, Category.id_comp] at h
  rw [h, ← Category.assoc, comp_toUnit]

/-- `Fe_n K` is strictly bounded below (from level `n`), every `K`, every `n`. -/
theorem shiftedFree_isStrictlyBoundedBelow (n : ℕ) (K : Under (𝟙_ SSet.{u})) :
    ((SSet.Spectrum.shiftedFree n).obj K).IsStrictlyBoundedBelow := by
  induction n with
  | zero =>
    unfold SSet.Spectrum.IsStrictlyBoundedBelow
    exact ⟨0, fun m _ => IsPushout.of_hasPushout _ _⟩
  | succ n ih =>
    unfold SSet.Spectrum.IsStrictlyBoundedBelow at ih ⊢
    obtain ⟨N, h⟩ := ih
    refine ⟨N + 1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact h m (by omega)

/-- The levels of `Fe_n K` below `n` are the point `∗`. -/
theorem shiftedFree_isTerminal_of_lt (n : ℕ) (K : Under (𝟙_ SSet.{u})) :
    ∀ m < n, Nonempty (IsTerminal (((SSet.Spectrum.shiftedFree n).obj K).X m)) := by
  induction n with
  | zero => exact fun m hm => absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro m hm
    cases m with
    | zero => exact ⟨isTerminalTensorUnit (C := SSet.{u})⟩
    | succ m => exact ih m (by omega)

/-- Level `n` of `Fe_n K` is `S⁰ ∧ K = K` itself; with `n = 0`, `Fe₀K = Σ^∞K` starts at `K`. -/
theorem shiftedFree_obj_X_self (n : ℕ) (K : Under (𝟙_ SSet.{u})) :
    ((SSet.Spectrum.shiftedFree n).obj K).X n = K.right := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Every symmetric spectrum is injective-cofibrant: `∗ → X` is a level cofibration. -/
theorem injectiveCofibrations_fromTrivial (X : SSet.SymmetricSpectrum.{u}) :
    SSet.SymmetricSpectrum.injectiveCofibrations (SSet.SymmetricSpectrum.fromTrivial X) :=
  fun _ => ⟨fun g h _ => toUnit_unique g h⟩

/-- For stably contractible `A`, `∗ → A` lifts against every injective stable fibration. -/
theorem fromTrivial_llp_of_isStablyContractible (A : SSet.SymmetricSpectrum.{u})
    (hA : A.IsStablyContractible) :
    SSet.SymmetricSpectrum.injectiveStableFibrations.llp (SSet.SymmetricSpectrum.fromTrivial A) :=
  MorphismProperty.le_llp_rlp _ _ ⟨injectiveCofibrations_fromTrivial A, hA⟩

/-- Agreement: the injective cofibrations are the levelwise monomorphisms (the cofibrations of
`Sp` in `TQFT.Local.MadsenTillmann`, which now uses this module's class). -/
theorem injectiveCofibrations_eq_levelwiseMonomorphisms :
    SSet.SymmetricSpectrum.injectiveCofibrations.{u} =
      fun _ _ f => ∀ n, Mono (SSet.SymmetricSpectrum.Hom.app f n) :=
  rfl

/-- Agreement: the injective stable fibrations are the right lifting class of the levelwise
monic `TQFT.Local.MadsenTillmann.stableEquivalences` (the fibrations of `Sp` there; the injective
ones, not HSS's projective stable fibrations). -/
theorem injectiveStableFibrations_eq_stableFibrations :
    SSet.SymmetricSpectrum.injectiveStableFibrations.{u} =
      (SSet.SymmetricSpectrum.injectiveCofibrations.{u} ⊓
        SSet.SymmetricSpectrum.stableEquivalences.{u}).rlp :=
  rfl

section Agreement

open SSet

variable (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L)

/-- The `k`-simplex `(a, b)` of `A ⊗ B`. -/
abbrev tensorMk {A B : SSet.{u}} {k : SimplexCategoryᵒᵖ} (a : A.obj k) (b : B.obj k) :
    (A ⊗ B).obj k := (a, b)

/-- A collapsed pair `(x, v)` is the basepoint of `smashCube L ℓ n`. -/
theorem smashCube_mk_of_mem_bad {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (p : L.obj k × (Fin n → Δ[1].obj k)) (hp : p ∈ smashCubeBad L ℓ n k) :
    (Quotient.mk _ p : (smashCube L ℓ n).obj k) = (smashCubeBase L ℓ n).app k PUnit.unit :=
  Quotient.sound (Or.inr ⟨hp, Or.inl rfl⟩)

/-- `smashCubeSnoc` kills `L ∧ Sⁿ ⊗ ∂Δ[1] ∪ ∗ ⊗ Δ[1]` (the pushout square commutes). -/
theorem circleCollapse_smashCubeSnoc (n : ℕ) :
    circleCollapse (smashCube L ℓ n) (smashCubeBase L ℓ n) ≫ smashCubeSnoc L ℓ n =
      toUnit _ ≫ smashCubeBase L ℓ (n + 1) := by
  apply coprod.hom_ext
  · erw [coprod.inl_desc_assoc]
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ => ?_)
    induction x using Quotient.ind with | _ p => ?_
    refine smashCube_mk_of_mem_bad L ℓ _ (Or.inr ⟨Fin.last n, ?_⟩)
    change Fin.snoc (α := fun _ => _) p.2 b.1 (Fin.last n) ∈ _
    rw [Fin.snoc_last]
    exact b.2
  · erw [coprod.inr_desc_assoc]
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, t⟩ => ?_)
    exact smashCube_mk_of_mem_bad L ℓ _ (Or.inl rfl)

/-- The value of the pushout-induced map on a representative `(x, v)`. -/
theorem smashCube_desc_wd {n : ℕ} (s : PushoutCocone
      (circleCollapse (smashCube L ℓ n) (smashCubeBase L ℓ n)) (toUnit _))
    {k : SimplexCategoryᵒᵖ} (p : L.obj k × (Fin (n + 1) → Δ[1].obj k))
    (hp : p ∈ smashCubeBad L ℓ (n + 1) k) :
    s.inl.app k (tensorMk (Quotient.mk _ (p.1, Fin.init p.2)) (p.2 (Fin.last n))) =
      s.inr.app k PUnit.unit := by
  have h₁ := coprod.inl ≫= s.condition
  have h₂ := coprod.inr ≫= s.condition
  erw [coprod.inl_desc_assoc] at h₁
  erw [coprod.inr_desc_assoc] at h₂
  have base : s.inl.app k (tensorMk ((smashCubeBase L ℓ n).app k PUnit.unit)
      (p.2 (Fin.last n))) = s.inr.app k PUnit.unit :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ k)
      (tensorMk (A := 𝟙_ SSet.{u}) (B := Δ[1]) (k := k) PUnit.unit (p.2 (Fin.last n)))
  rcases hp with hx | ⟨i, hi⟩
  · rw [smashCube_mk_of_mem_bad L ℓ (p.1, Fin.init p.2) (Or.inl hx)]
    exact base
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [smashCube_mk_of_mem_bad L ℓ (p.1, Fin.init p.2) (Or.inr ⟨i, hi⟩)]
      exact base
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k)
        (tensorMk (A := smashCube L ℓ n) (B := (∂Δ[1] : SSet.{u})) (k := k)
          (Quotient.mk _ (p.1, Fin.init p.2))
          ⟨p.2 (Fin.last n), hi⟩)

/-- `smashCubeSnoc : (L ∧ Sⁿ) ⊗ Δ[1] → L ∧ Sⁿ⁺¹` is the pushout collapsing
`circleCollapse` to the point, i.e. `(L ∧ Sⁿ) ∧ S¹ ≅ L ∧ Sⁿ⁺¹` in this module's sense. -/
theorem smashCube_isPushout (n : ℕ) :
    IsPushout (circleCollapse (smashCube L ℓ n) (smashCubeBase L ℓ n)) (toUnit _)
      (smashCubeSnoc L ℓ n) (smashCubeBase L ℓ (n + 1)) := by
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _
    (circleCollapse_smashCubeSnoc L ℓ n)) (PushoutCocone.IsColimit.mk _
    (fun s => ⟨fun k => TypeCat.ofHom fun q => Quotient.liftOn q
      (fun p => s.inl.app k (tensorMk (Quotient.mk _ (p.1, Fin.init p.2)) (p.2 (Fin.last n)))) (by
        rintro p q (rfl | ⟨hp, hq⟩)
        · rfl
        · rw [smashCube_desc_wd L ℓ s p hp, smashCube_desc_wd L ℓ s q hq]), fun k k' θ => ?_⟩)
    (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_))
  · refine ConcreteCategory.hom_ext _ _ fun q => ?_
    induction q using Quotient.ind with | _ p => ?_
    exact NatTrans.naturality_apply s.inl θ
      (tensorMk (A := smashCube L ℓ n) (B := Δ[1]) (k := k) (Quotient.mk _ (p.1, Fin.init p.2))
        (p.2 (Fin.last n)))
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    induction x using Quotient.ind with | _ p => ?_
    change s.inl.app k (tensorMk (Quotient.mk _ (p.1, Fin.init (Fin.snoc (α := fun _ => _) p.2 t)))
      (Fin.snoc (α := fun _ => _) p.2 t (Fin.last n))) = _
    rw [Fin.init_snoc, Fin.snoc_last]
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟩ => ?_)
    exact smashCube_desc_wd L ℓ s _ (Or.inl rfl)
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => ?_)
    induction q using Quotient.ind with | _ p => ?_
    have hp : (Quotient.mk _ p : (smashCube L ℓ (n + 1)).obj k) = (smashCubeSnoc L ℓ n).app k
        (tensorMk (Quotient.mk _ (p.1, Fin.init p.2)) (p.2 (Fin.last n))) := by
      change _ = Quotient.mk _ (p.1, Fin.snoc (α := fun _ => _) (Fin.init p.2) (p.2 (Fin.last n)))
      rw [Fin.snoc_init_self]
    change m.app k (Quotient.mk _ p) =
      s.inl.app k (tensorMk (Quotient.mk _ (p.1, Fin.init p.2)) (p.2 (Fin.last n)))
    rw [hp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k) _

/-- In `L ∧ S⁰` the (empty) circle coordinates do not matter. -/
theorem smashCube_zero_mk_eq {k : SimplexCategoryᵒᵖ} (x : L.obj k) (v w : Fin 0 → Δ[1].obj k) :
    (Quotient.mk _ (x, v) : (smashCube L ℓ 0).obj k) = Quotient.mk _ (x, w) := by
  rw [Subsingleton.elim v w]

/-- `L ≅ L ∧ S⁰ = smashCube L ℓ 0` as pointed simplicial sets, `x ↦ [x, ()]`. -/
noncomputable def smashCubeZeroIso : Under.mk ℓ ≅ Under.mk (smashCubeBase L ℓ 0) :=
  Under.isoMk
    { hom :=
        { app k := TypeCat.ofHom fun x => Quotient.mk _ (x, fun i => i.elim0)
          naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x =>
            smashCube_zero_mk_eq L ℓ _ _ _ }
      inv :=
        { app k := TypeCat.ofHom (Quotient.lift (fun p => p.1) (by
            rintro p q (rfl | ⟨hp | ⟨i, -⟩, hq | ⟨j, -⟩⟩)
            · rfl
            · exact hp.trans hq.symm
            all_goals exact Fin.elim0 ‹Fin 0›))
          naturality k k' θ := ConcreteCategory.hom_ext _ _ fun q => by
            induction q using Quotient.ind
            rfl }
      hom_inv_id := rfl
      inv_hom_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
        induction q using Quotient.ind with | _ p => ?_
        exact smashCube_zero_mk_eq L ℓ _ _ _) }
    (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟩ =>
      smashCube_zero_mk_eq L ℓ _ _ _))

/-- The based isomorphism `Sʲ ∧ K ≅ K ∧ (Δ[1]/∂Δ[1])^∧j` between this module's iterated
pushout and `SSet.smashCube`, by induction on `j` through `smashCube_isPushout`. -/
noncomputable def smashSphereIso (K : Under (𝟙_ SSet.{u})) (j : ℕ) :
    (smashSphere j).obj K ≅ Under.mk (smashCubeBase K.right K.hom j) :=
  match j with
  | 0 => smashCubeZeroIso K.right K.hom
  | j + 1 => smashCircle.mapIso (smashSphereIso K j) ≪≫
      Under.isoMk (smashCube_isPushout K.right K.hom j).isoPushout.symm
        (IsPushout.inr_isoPushout_inv _)

/-- `Σ^∞K ≅ U(Σ^∞K)` in `Sp^N`, levelwise `smashSphereIso`. -/
noncomputable def suspensionSpectrumIso (K : Under (𝟙_ SSet.{u})) :
    Spectrum.suspensionSpectrum.obj K ≅
      SymmetricSpectrum.underlying.obj (SymmetricSpectrum.suspensionSpectrum K.right K.hom) where
  hom :=
    { app := fun j => (smashSphereIso K j).hom.right
      base := fun j => Under.w (smashSphereIso K j).hom
      σ := fun j => by
        change pushout.inl _ _ ≫ (smashCircle.map (smashSphereIso K j).hom).right ≫
          (smashCube_isPushout K.right K.hom j).isoPushout.inv = _
        erw [pushout.inl_desc_assoc]
        exact (Category.assoc _ _ _).trans (congrArg (fun g => _ ≫ g)
          (IsPushout.inl_isoPushout_inv (smashCube_isPushout K.right K.hom j))) }
  inv :=
    { app := fun j => (smashSphereIso K j).inv.right
      base := fun j => Under.w (smashSphereIso K j).inv
      σ := fun j => by
        change smashCubeSnoc K.right K.hom j ≫
          (smashCube_isPushout K.right K.hom j).isoPushout.hom ≫
            (smashCircle.map (smashSphereIso K j).inv).right = _
        erw [IsPushout.inl_isoPushout_hom_assoc, pushout.inl_desc]
        rfl }
  hom_inv_id := Spectrum.Hom.ext (funext fun j =>
    congrArg Under.Hom.right (smashSphereIso K j).hom_inv_id)
  inv_hom_id := Spectrum.Hom.ext (funext fun j =>
    congrArg Under.Hom.right (smashSphereIso K j).inv_hom_id)

/-- Agreement: `Sʲ ∧ K` (iterated pushouts) is based-isomorphic to `SSet.smashCube`'s
`K ∧ (Δ[1]/∂Δ[1])^∧j`, for every `j`. -/
theorem smashSphere_iso_smashCube (K : Under (𝟙_ SSet.{u})) (j : ℕ) :
    Nonempty ((smashSphere j).obj K ≅ Under.mk (smashCubeBase K.right K.hom j)) :=
  ⟨smashSphereIso K j⟩

/-- Agreement: `K ∧ S¹` here is based-isomorphic to `smashCube K 1`, the body of
`PointedSSet.smashCircle` (`CohomologyOperation.Basic`). -/
theorem smashCircle_iso_smashCube (K : Under (𝟙_ SSet.{u})) :
    Nonempty (smashCircle.obj K ≅ Under.mk (smashCubeBase K.right K.hom 1)) :=
  ⟨smashSphereIso K 1⟩

/-- `Fe₀ = Σ^∞`, against Canon's symmetric `Σ^∞`: `Fe₀K ≅ U(Σ^∞K)` in `Sp^N`, with `Σ^∞K`
the symmetric suspension spectrum of `SuspensionSpectrum` (levels `K ∧ (Δ[1]/∂Δ[1])^∧j`). -/
theorem shiftedFree_zero_iso_underlying_suspensionSpectrum (K : Under (𝟙_ SSet.{u})) :
    Nonempty ((Spectrum.shiftedFree 0).obj K ≅
      SymmetricSpectrum.underlying.obj (SymmetricSpectrum.suspensionSpectrum K.right K.hom)) :=
  ⟨suspensionSpectrumIso K⟩

end Agreement

end NonSymmetricSanity
