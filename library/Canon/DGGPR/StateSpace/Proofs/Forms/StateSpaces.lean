import Canon.DGGPR.StateSpace.Proofs.Forms.Bichrome
import Canon.Lemmas.DGGPR.Bichrome.Vectors

/-!
# The state spaces as quotients of blue fillings

When the classes of blue fillings span the state spaces, these are the quotients of the combinations
of blue fillings by the common kernels of the forms of bichrome cofillings.

## Main definitions

* `DGGPR.blueClass`: the class of a blue filling.
* `DGGPR.exists_blueEquiv`
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Set DGGPR.Spanning DGGPR.Universal DGGPR.StateSpace Canon
  FieldTheoryResults.DGGPR Canon.SpinTQFT

universe v

noncomputable section

namespace DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {L : CobordismLaws C}
  {Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

variable (i) in
/-- An admissible cobordism as a bichrome one. -/
abbrev blueCobordism {S T : DecoratedSurface C} (M : DecoratedCobordism S T)
    (hM : M.IsAdmissible) : {M : BichromeCobordism i S T // M.IsAdmissible} :=
  ⟨.ofBlue i M, BichromeCobordism.isAdmissible_ofBlue_iff.2 hM⟩

variable (i) in
/-- The class of a blue filling. -/
def blueClass {S : Cob L} (x : 𝟙_ (Cob L) ⟶ S) :
    AdmissibleClass i DecoratedSurface.empty S.surface :=
  Quotient.liftOn x (fun N => Quot.mk _ (blueCobordism i N.1 N.2)) fun _ _ h => Quot.sound h.blue

theorem isPairing_iff (hZ : IsBichromeExtension θ hF Λ t D dm Z) {S : DecoratedSurface C}
    {M' : BichromeCobordism i S DecoratedSurface.empty} (hM' : M'.IsAdmissible)
    {l : AdmissibleClass i DecoratedSurface.empty S → k} :
    IsPairing k θ hF Λ t D (D / dm) M' l ↔
      ∀ (N : {N : BichromeCobordism i DecoratedSurface.empty S // N.IsAdmissible})
        (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
        N.1.toDecorated.IsGluing M'.toDecorated X.toDecorated → l (Quot.mk _ N) = Z X :=
  forall₃_congr fun N X h =>
    have hX z := hZ.closed X (N.2.of_isGluing hM' h) z
    ⟨fun h => h.elim (hX _).1 fun h => (h.1 _ ((hX _).2 rfl)).elim, fun h => .inl ((hX _).2 h)⟩

/-- **Every bichrome cofilling has a pairing.** -/
theorem exists_isPairing (hZ : IsBichromeExtension θ hF Λ t D dm Z) {S : DecoratedSurface C}
    {M' : BichromeCobordism i S DecoratedSurface.empty} (hM' : M'.IsAdmissible) :
    ∃ l, IsPairing k θ hF Λ t D (D / dm) M' l :=
  ⟨Quot.lift (fun N => Z (N.1.exists_isGluing M').choose) fun N N' h => hZ.congr _ _
      ((N.1.exists_isGluing M').choose_spec.isDiffeomorphic_congr h
        (M'.toDecorated.isDiffeomorphic_refl) (N'.1.exists_isGluing M').choose_spec),
    (isPairing_iff hZ hM').2 fun N _ h =>
      hZ.congr _ _ ((N.1.exists_isGluing M').choose_spec.isDiffeomorphic h)⟩

/-- A combination of blue fillings is in the common kernel of the forms when it is one of the
relations of the state space. -/
theorem mem_ofForms_bichromeForms_iff (hZ : IsBichromeExtension θ hF Λ t D dm Z) {S : Cob L}
    {v : (𝟙_ (Cob L) ⟶ S) →₀ k} :
    v ∈ (FillingKernel.ofForms (bichromeForms Z) comp_mem_bichromeForms).carrier S ↔
      Finsupp.lmapDomain k k (blueClass i) v ∈
        ⨅ l : {l : AdmissibleClass i DecoratedSurface.empty S.surface → k //
          ∃ M' : BichromeCobordism i S.surface DecoratedSurface.empty,
            M'.IsAdmissible ∧ IsPairing k θ hF Λ t D (D / dm) M' l},
        LinearMap.ker (Finsupp.linearCombination k l.1) := by
  rw [FillingKernel.mem_ofForms, Submodule.mem_iInf]
  have e : ∀ l : AdmissibleClass i DecoratedSurface.empty S.surface → k,
      Finsupp.linearCombination k l (Finsupp.lmapDomain k k (blueClass i) v) =
        Finsupp.linearCombination k (fun x => l (blueClass i x)) v := fun l => by
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  constructor
  · rintro h ⟨l, M', hM', hl⟩
    exact (e l).trans (h _ ⟨M', hM', fun N hN X hX =>
      (isPairing_iff hZ hM').1 hl (blueCobordism i N hN) X hX⟩)
  · rintro h l ⟨M', hM', hl⟩
    obtain ⟨l', hl'⟩ := exists_isPairing hZ hM'
    have hll : l = fun x => l' (blueClass i x) := funext fun x => by
      obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk x
      obtain ⟨X, hX⟩ := (BichromeCobordism.ofBlue i N).exists_isGluing M'
      exact (hl N hN X hX).trans ((isPairing_iff hZ hM').1 hl' (blueCobordism i N hN) X hX).symm
    rw [hll, ← e]
    exact h ⟨l', M', hM', hl'⟩

/-- **Vectors of fillings are proportional** when the values of their composites with the cofillings
are. -/
theorem vector_eq_smul (hZ : IsBichromeExtension θ hF Λ t D dm Z) {S : DecoratedSurface C}
    {N N' : BichromeCobordism i DecoratedSurface.empty S} (hN : N.IsAdmissible)
    (hN' : N'.IsAdmissible) {c : k}
    (h : ∀ (M' : BichromeCobordism i S DecoratedSurface.empty)
      (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      M'.IsAdmissible → N.toDecorated.IsGluing M'.toDecorated X.toDecorated →
        N'.toDecorated.IsGluing M'.toDecorated X'.toDecorated → Z X = c * Z X') :
    vector k θ hF Λ t D (D / dm) N hN = c • vector k θ hF Λ t D (D / dm) N' hN' := by
  let a : AdmissibleClass i DecoratedSurface.empty S := Quot.mk _ ⟨N, hN⟩
  let a' : AdmissibleClass i DecoratedSurface.empty S := Quot.mk _ ⟨N', hN'⟩
  refine (Submodule.Quotient.eq (x := Finsupp.single a (1 : k))
    (y := c • Finsupp.single a' 1) _).2 ?_
  rw [Submodule.mem_iInf]
  rintro ⟨l, M', hM', hl⟩
  obtain ⟨X, hX⟩ := N.exists_isGluing M'
  obtain ⟨X', hX'⟩ := N'.exists_isGluing M'
  rw [LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, smul_eq_mul]
  exact sub_eq_zero.2 (((isPairing_iff hZ hM').1 hl ⟨N, hN⟩ X hX).trans
    ((h M' X X' hM' hX hX').trans
      (congrArg (c * ·) ((isPairing_iff hZ hM').1 hl ⟨N', hN'⟩ X' hX').symm)))

/-- **The map of a closed cobordism** is the multiplication with its value. -/
theorem map_eq_smul (hZ : IsBichromeExtension θ hF Λ t D dm Z)
    {M : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hM : M.IsAdmissible) :
    StateSpace.map k θ hF Λ t D (D / dm) M hM = Z M • LinearMap.id :=
  StateSpace.hom_ext fun N hN => by
    obtain ⟨X, hX⟩ := N.exists_isGluing M
    refine (map_vector hM hN (hN.of_isGluing hM hX) (BichromeCobordism.hom_comp hX)).trans
      (vector_eq_smul hZ _ _ fun M' Y Y' _ hY hY' => ?_)
    rw [hZ.mul _ _ _ hY, hZ.mul _ _ _ hX, hZ.mul _ _ _ hY']
    ring

/-- **The state space** as the quotient of the combinations of blue fillings by the common kernel of
the forms. -/
theorem exists_blueEquiv (hZ : IsBichromeExtension θ hF Λ t D dm Z) {S : Cob L}
    (h : ∀ N : BichromeCobordism i DecoratedSurface.empty S.surface, N.IsAdmissible →
      ∃ (c : k) (N₀ : DecoratedCobordism DecoratedSurface.empty S.surface), N₀.IsAdmissible ∧
        ∀ (M' : BichromeCobordism i S.surface DecoratedSurface.empty)
          (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
          M'.IsAdmissible → N.toDecorated.IsGluing M'.toDecorated X.toDecorated →
            N₀.blue.IsGluing M'.toDecorated X'.toDecorated → Z X = c * Z X') :
    ∃ e : (FillingKernel.ofForms (bichromeForms Z) comp_mem_bichromeForms).Space S ≃ₗ[k]
        StateSpace k θ hF Λ t D (D / dm) S.surface,
      ∀ x, e (FillingKernel.classOf _ x) =
        Submodule.Quotient.mk (Finsupp.single (blueClass i x) 1) := by
  let f : (FillingKernel.ofForms (bichromeForms Z) comp_mem_bichromeForms).Space S →ₗ[k]
      StateSpace k θ hF Λ t D (D / dm) S.surface :=
    Submodule.mapQ _ _ (Finsupp.lmapDomain k k (blueClass i)) fun _ =>
      (mem_ofForms_bichromeForms_iff hZ).1
  have hf : ∀ x, f (FillingKernel.classOf _ x) =
      Submodule.Quotient.mk (Finsupp.single (blueClass i x) 1) := fun x =>
    congrArg Submodule.Quotient.mk Finsupp.mapDomain_single
  have h0 : f.range.mkQ = 0 := StateSpace.hom_ext fun N hN => by
    obtain ⟨c, N₀, hN₀, h⟩ := h N hN
    rw [vector_eq_smul hZ hN (BichromeCobordism.isAdmissible_ofBlue_iff.2 hN₀) h, map_smul]
    exact smul_eq_zero_of_right c ((Submodule.Quotient.mk_eq_zero _).2
      ⟨_, hf (Cob.homMk (S := 𝟙_ (Cob L)) N₀ hN₀)⟩)
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, LinearMap.range_eq_top.1
    (by rw [← Submodule.ker_mkQ f.range, h0, LinearMap.ker_zero])⟩, hf⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2
    ((mem_ofForms_bichromeForms_iff hZ).2 ((Submodule.Quotient.mk_eq_zero _).1 hx))

end DGGPR

end
