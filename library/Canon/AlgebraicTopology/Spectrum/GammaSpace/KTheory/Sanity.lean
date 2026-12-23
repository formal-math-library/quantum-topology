import Canon.AlgebraicTopology.Spectrum.GammaSpace.KTheory

open CategoryTheory Module GammaSpace FinBasedSet

noncomputable section

namespace GammaSpace.KTheorySanity

/-- The standard basis of `ℂ^∞` is orthonormal. -/
theorem unitVector_orthonormal : Orthonormal ℂ unitVector :=
  orthonormal_iff_ite.2 fun i j => by
    rw [Submodule.coe_inner]
    show inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 i 1)
      (lp.single (E := fun _ : ℕ => ℂ) 2 j 1) = _
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]; split_ifs <;> simp

/-- The point of `F_U(1₊)` carrying the single subspace `K`. -/
def oneTuple {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (K : Submodule ℂ U)
    (hK : FiniteDimensional ℂ K) : SubspaceTuple U (plus 1) where
  space o := o.elim ⊥ fun _ => K
  space_basepoint := rfl
  pairwise_isOrtho a b hab := by
    rcases a with _ | a <;> rcases b with _ | b
    · exact absurd rfl hab
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_right
    · exact absurd (congrArg some (Subsingleton.elim a b)) hab
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := K) (iSup_le fun o => by
    rcases o with _ | _
    · exact bot_le
    · exact le_rfl)

/-- `span(e₀, e₁) ≤ ℂ^∞`. -/
def span01 : Submodule ℂ complexInfinity :=
  Submodule.span ℂ (Set.range fun i : Fin 2 => unitVector i)

theorem finiteDimensional_span01 : FiniteDimensional ℂ span01 :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem finrank_span01 : finrank ℂ span01 = 2 :=
  (finrank_span_eq_card (b := fun i : Fin 2 => unitVector i)
    (unitVector_orthonormal.comp _ Fin.val_injective).linearIndependent).trans (Fintype.card_fin 2)

/-- The dimension of a label is continuous (so constant along paths): away from the basepoint it
is the coefficient at `a` of `dim V ∈ ℤ[A]/ℤ[∗]`, and `dim` is continuous into a discrete space. -/
theorem continuous_finrank_space {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A : FinBasedSet) (a : A.obj.X) :
    Continuous fun V : SubspaceTuple U A => finrank ℂ (V.space a) := by
  classical
  by_cases ha : a = A.obj.point
  · subst ha
    exact (continuous_const (y := 0)).congr fun V => by rw [V.space_basepoint, finrank_bot]
  have : Finite A.obj.X := A.property
  let c : ReducedFreeAbelianGroup A.obj.point →+ ℤ :=
    QuotientAddGroup.lift _ (Finsupp.applyAddHom a) (AddSubgroup.zmultiples_le.2 (by
      rw [AddMonoidHom.mem_ker, Finsupp.applyAddHom_apply, Finsupp.single_apply,
        if_neg (Ne.symm ha)]))
  refine ((continuous_of_discreteTopology
    (α := TopCat.discrete.obj (ReducedFreeAbelianGroup A.obj.point))
    (f := fun x => (c x).toNat)).comp ((dimension U).hom.app A).hom.continuous).congr fun V => ?_
  show (c (QuotientAddGroup.mk (Finsupp.equivFunOnFinite.symm fun b =>
    (finrank ℂ (V.space b) : ℤ)))).toNat = _
  rw [QuotientAddGroup.lift_mk, Finsupp.applyAddHom_apply, Finsupp.coe_equivFunOnFinite_symm,
    Int.toNat_natCast]

theorem joined_finrank_eq {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {A : FinBasedSet} {V V' : SubspaceTuple U A} (h : Joined V V') (a : A.obj.X) :
    finrank ℂ (V.space a) = finrank ℂ (V'.space a) := by
  obtain ⟨γ⟩ := h
  have hc := continuous_finrank_space (U := U) A a
  generalize hg : (fun V : SubspaceTuple U A => finrank ℂ (V.space a)) = g at hc
  suffices g V = g V' by rw [← hg] at this; exact this
  simpa using PreconnectedSpace.constant inferInstance (hc.comp γ.continuous) (x := 0) (y := 1)

/-- Label by label, the first projection `p₁ : 2₊ → 1₊` is dominated by the fold `∇`. -/
theorem finrank_proj_le_fold (w : SubspaceTuple complexInfinity (plus 2)) :
    finrank ℂ ((w.map fun o => o.bind fun i : Fin 2 => if i = 0 then some (0 : Fin 1) else none :
      SubspaceTuple complexInfinity (plus 1)).space (some 0)) ≤
      finrank ℂ ((w.map (Option.map fun _ : Fin 2 => (0 : Fin 1)) :
        SubspaceTuple complexInfinity (plus 1)).space (some 0)) := by
  classical
  have : FiniteDimensional ℂ ((w.map (Option.map fun _ : Fin 2 => (0 : Fin 1)) :
      SubspaceTuple complexInfinity (plus 1)).space (some 0)) := by
    have := (w.map (Option.map fun _ : Fin 2 => (0 : Fin 1)) :
      SubspaceTuple complexInfinity (plus 1)).finiteDimensional_iSup
    exact Submodule.finiteDimensional_of_le (le_iSup _ (some 0))
  refine Submodule.finrank_mono ?_
  dsimp only [OrthogonalConfiguration.map]
  rw [@if_neg _ (Classical.propDecidable _) (Option.some_ne_none _),
    @if_neg _ (Classical.propDecidable _) (Option.some_ne_none _)]
  refine iSup_le fun a => le_iSup_of_le (f := fun a : {a // Option.map (fun _ : Fin 2 =>
    (0 : Fin 1)) a = some 0} => w.space a.1) ⟨a.1, ?_⟩ le_rfl
  obtain ⟨_ | _, h⟩ := a
  · exact absurd h (Option.some_ne_none _).symm
  · rfl

/-- `F` is not very special: `π₀ F(1₊) ≅ ℕ` (by dimension), and the class of a line has no
inverse. -/
theorem kTheory_not_isVerySpecial : ¬ kTheory.IsVerySpecial := by
  rintro ⟨-, h⟩
  obtain ⟨z, hx, h0⟩ := h (oneTuple (Submodule.span ℂ {unitVector 0})
    (FiniteDimensional.span_singleton ℂ (unitVector 0)))
  have hb : OrthogonalConfiguration.space (kTheory.obj.map (ObjectProperty.homMk
      ⟨fun _ => none, rfl⟩ : plus 0 ⟶ plus 1) kTheory.property.some.default) (some 0) = ⊥ := by
    classical
    show @ite _ _ (Classical.propDecidable _) _ _ = _
    rw [@if_neg _ (Classical.propDecidable _) (Option.some_ne_none _)]
    exact le_bot_iff.1 (iSup_le fun a => (Option.some_ne_none _ a.2.symm).elim)
  have e0 := (joined_finrank_eq (U := complexInfinity) (A := plus 1) h0 (some 0)).trans
    ((congrArg (fun K : Submodule ℂ complexInfinity => finrank ℂ K) hb).trans (finrank_bot ℂ _))
  have h2 : finrank ℂ ↥(Submodule.span ℂ {unitVector 0}) = 0 :=
    (joined_finrank_eq (U := complexInfinity) (A := plus 1) hx (some 0)).symm.trans
      (Nat.le_zero.1 ((finrank_proj_le_fold z).trans e0.le))
  exact unitVector_orthonormal.ne_zero 0
    (Submodule.span_singleton_eq_bot.1 (Submodule.finrank_eq_zero.1 h2))

/-- Degenerate case: for the one-point Γ-space `Γ⁰` the group condition holds trivially, so it is
very special exactly when it is special. -/
theorem representable_zero_isVerySpecial_iff :
    (representable.{0} 0).IsVerySpecial ↔ (representable.{0} 0).IsSpecial := by
  have hs : ∀ A : FinBasedSet, Subsingleton ((representable.{0} 0).obj.obj A) := fun A =>
    ⟨fun (f g : ULift.{0} (plus 0 ⟶ A)) => ULift.ext _ _ (InducedCategory.hom_ext
      (Pointed.Hom.ext (funext fun x => by
        cases x with
        | none => exact f.down.hom.map_point.trans g.down.hom.map_point.symm
        | some i => exact i.elim0)))⟩
  refine ⟨And.left, fun h => ⟨h, fun x => ⟨(representable.{0} 0).obj.map
    (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ : plus 1 ⟶ plus 2) x, ?_, ?_⟩⟩⟩
  all_goals
    have := hs (plus 1)
    convert Joined.refl _ using 1

/-- For `f = id : ℤ → ℤ` the only morphism `0 → 1` is `b = 1` (`a + f(b) = a'`). -/
theorem picard_id_hom (g : (⟨0⟩ : PicardCategory (AddMonoidHom.id ℤ)) ⟶ ⟨1⟩) : g.1 = 1 := by
  have := g.2; simpa using this

/-- Degenerate case `f = 0`: no morphism joins distinct objects (but `Aut(a) = B = ℤ`, so `P_f` is
not discrete); there is none `0 → 1`. -/
theorem picard_zero_isEmpty : IsEmpty ((⟨0⟩ : PicardCategory (0 : ℤ →+ ℤ)) ⟶ ⟨1⟩) :=
  ⟨fun g => by have := g.2; simp at this⟩

/-- `⊕` adds objects: `1 ⊕ 2 = 3` in `P_{id_ℤ}`. -/
theorem picard_tensor_obj :
    (PicardCategory.tensor (AddMonoidHom.id ℤ)).obj (⟨1⟩, ⟨2⟩) = ⟨3⟩ := by
  show (⟨1 + 2⟩ : PicardCategory (AddMonoidHom.id ℤ)) = ⟨3⟩
  norm_num

/-- `⊕` is strictly associative on objects: `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)` as objects. -/
theorem picard_tensor_assoc_obj {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    (a b c : PicardCategory f) :
    (PicardCategory.tensor f).obj ((PicardCategory.tensor f).obj (a, b), c) =
      (PicardCategory.tensor f).obj (a, (PicardCategory.tensor f).obj (b, c)) :=
  congrArg PicardCategory.mk (add_assoc a.as b.as c.as)

/-- `⊕` is strictly associative on morphisms: `(g ⊕ h) ⊕ k` and `g ⊕ (h ⊕ k)` are the same
element of `B`. -/
theorem picard_tensor_assoc_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    {a a' b b' c c' : PicardCategory f} (g : a ⟶ a') (h : b ⟶ b') (k : c ⟶ c') :
    ((PicardCategory.tensor f).map (X := ((PicardCategory.tensor f).obj (a, b), c))
      (Y := ((PicardCategory.tensor f).obj (a', b'), c'))
      ((PicardCategory.tensor f).map (X := (a, b)) (Y := (a', b')) (g, h), k)).1 =
    ((PicardCategory.tensor f).map (X := (a, (PicardCategory.tensor f).obj (b, c)))
      (Y := (a', (PicardCategory.tensor f).obj (b', c')))
      (g, (PicardCategory.tensor f).map (X := (b, c)) (Y := (b', c')) (h, k))).1 :=
  add_assoc g.1 h.1 k.1

/-- `⟨0⟩` is a strict two-sided unit for `⊕` on objects. -/
theorem picard_tensor_unit_obj {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    (a : PicardCategory f) :
    (PicardCategory.tensor f).obj (⟨0⟩, a) = a ∧ (PicardCategory.tensor f).obj (a, ⟨0⟩) = a := by
  obtain ⟨a⟩ := a
  exact ⟨congrArg PicardCategory.mk (zero_add a), congrArg PicardCategory.mk (add_zero a)⟩

/-- `𝟙 ⟨0⟩ ⊕ g = g = g ⊕ 𝟙 ⟨0⟩` as elements of `B`: the unit is strict on morphisms too. -/
theorem picard_tensor_unit_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    {a a' : PicardCategory f} (g : a ⟶ a') :
    ((PicardCategory.tensor f).map (X := (⟨0⟩, a)) (Y := (⟨0⟩, a')) (𝟙 _, g)).1 = g.1 ∧
      ((PicardCategory.tensor f).map (X := (a, ⟨0⟩)) (Y := (a', ⟨0⟩)) (g, 𝟙 _)).1 = g.1 :=
  ⟨zero_add g.1, add_zero g.1⟩

/-- The identity symmetry `a ⊕ b = b ⊕ a` is natural: `g ⊕ h` and `h ⊕ g` are the same element of
`B`. -/
theorem picard_tensor_symm {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    {a a' b b' : PicardCategory f} (g : a ⟶ a') (h : b ⟶ b') :
    (PicardCategory.tensor f).obj (a, b) = (PicardCategory.tensor f).obj (b, a) ∧
      ((PicardCategory.tensor f).map (X := (a, b)) (Y := (a', b')) (g, h)).1 =
        ((PicardCategory.tensor f).map (X := (b, a)) (Y := (b', a')) (h, g)).1 :=
  ⟨congrArg PicardCategory.mk (add_comm a.as b.as), add_comm g.1 h.1⟩

/-- Every object `a` has the strict inverse `⟨-a⟩`: `a ⊕ ⟨-a⟩ = ⟨0⟩`, so the isomorphism classes
of objects form a group under `⊕`. -/
theorem picard_tensor_neg {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    (a : PicardCategory f) : (PicardCategory.tensor f).obj (a, ⟨-a.as⟩) = ⟨0⟩ :=
  congrArg PicardCategory.mk (add_neg_cancel a.as)

/-- At `f = 2· : ℤ → ℤ`, `1 ⊕ ⟨-1⟩ = ⟨0⟩` although `P_f` has no morphism `1 → 0`: the inverse is
strict on objects, not only up to isomorphism.
`zmultiplesHom ℤ 2` is pointwise `timesTwo` below (not proved here). -/
theorem picard_two_tensor_neg :
    (PicardCategory.tensor (zmultiplesHom ℤ 2)).obj (⟨1⟩, ⟨-1⟩) = ⟨0⟩ ∧
      IsEmpty ((⟨1⟩ : PicardCategory (zmultiplesHom ℤ 2)) ⟶ ⟨0⟩) := by
  refine ⟨congrArg PicardCategory.mk (add_neg_cancel (1 : ℤ)), ⟨fun g => ?_⟩⟩
  have h : (1 : ℤ) + g.1 • 2 = 0 := g.2
  rw [smul_eq_mul] at h
  omega

/-- The fold map `∇ : 2₊ → 1₊` acts by `(V₁, V₂) ↦ V₁ ⊕ V₂`. -/
theorem kTheory_map_fold (V : SubspaceTuple complexInfinity (plus 2)) :
    OrthogonalConfiguration.space (kTheory.obj.map (ObjectProperty.homMk
      ⟨Option.map fun _ => 0, rfl⟩ : plus 2 ⟶ plus 1) V) (some 0) =
      V.space (some 0) ⊔ V.space (some 1) := by
  classical
  show @ite _ _ (Classical.propDecidable _) _ _ = _
  rw [@if_neg _ (Classical.propDecidable _) (Option.some_ne_none _)]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    obtain ⟨_ | i, h⟩ := a
    · exact absurd h (Option.some_ne_none _).symm
    · fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  · exact sup_le (le_iSup_of_le (f := fun a : {a // Option.map (fun _ : Fin 2 => (0 : Fin 1)) a =
        some 0} => V.space a.1) ⟨some 0, rfl⟩ le_rfl)
      (le_iSup_of_le (f := fun a : {a // Option.map (fun _ : Fin 2 => (0 : Fin 1)) a =
        some 0} => V.space a.1) ⟨some 1, rfl⟩ le_rfl)

/-- `F(1₊)` contains a 2-dimensional label (the ambient space is `ℂ^∞`, not a line). -/
theorem kTheory_exists_finrank_two :
    ∃ V : kTheory.obj.obj (plus 1), finrank ℂ (OrthogonalConfiguration.space V (some 0)) = 2 :=
  ⟨oneTuple span01 finiteDimensional_span01, finrank_span01⟩

/-- The label projections `V ↦ (proj Vₐ)ₐ` are continuous on `F_U(A)`: the library's colimit
topology is at least as fine as the topology of the product of projection Grassmannians. -/
theorem orthogonalSubspaces_continuous_projection {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (A : FinBasedSet) :
    Continuous fun V : (orthogonalSubspaces U).obj.obj A =>
      fun a => OrthogonalConfiguration.projection (V : SubspaceTuple U A) a :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_induced_dom

/-- On the tuples inside a fixed finite-dimensional `W ≤ U`, the topology of `F_U(A)` is the
subspace topology of the product of Grassmannians of `W` (each topologised by its orthogonal
projections in the operator norm). -/
theorem orthogonalSubspaces_isInducing_projection_of_le {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (A : FinBasedSet) (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    Topology.IsInducing fun E : {E : (orthogonalSubspaces U).obj.obj A //
        ∀ a, OrthogonalConfiguration.space (E : SubspaceTuple U A) a ≤ W} =>
      fun a => OrthogonalConfiguration.projection (E.1 : SubspaceTuple U A) a := by
  have h1 : Continuous fun E : {E : (orthogonalSubspaces U).obj.obj A //
      ∀ a, OrthogonalConfiguration.space (E : SubspaceTuple U A) a ≤ W} =>
        fun a => OrthogonalConfiguration.projection (E.1 : SubspaceTuple U A) a :=
    (orthogonalSubspaces_continuous_projection (U := U) A).comp continuous_subtype_val
  have h2 : @Continuous {E : SubspaceTuple U A // ∀ a, E.space a ≤ W} (SubspaceTuple U A)
      (TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance) _ Subtype.val :=
    continuous_iSup_rng (i := ⟨W, inferInstance⟩) continuous_coinduced_rng
  exact ⟨le_antisymm (continuous_iff_le_induced.1 h1) (continuous_iff_le_induced.1 h2)⟩

/-- `F_U(1₊)` falls into clopen pieces by dimension: each `{V | dim V = n}` is clopen. -/
theorem orthogonalSubspaces_isClopen_finrank_eq {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (n : ℕ) :
    IsClopen {V : (orthogonalSubspaces U).obj.obj (plus 1) |
      finrank ℂ (OrthogonalConfiguration.space (V : SubspaceTuple U (plus 1)) (some 0)) = n} :=
  (isClopen_discrete {n}).preimage (continuous_finrank_space (U := U) (plus 1) (some 0))

/-- `F_U(1₊)` is homeomorphic to the disjoint union over `n` of its pieces of dimension `n`,
each with the subspace topology of `F_U(1₊)`. -/
theorem orthogonalSubspaces_nonempty_homeomorph_sigma_finrank {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] :
    Nonempty ((orthogonalSubspaces U).obj.obj (plus 1) ≃ₜ
      Σ n : ℕ, {V : (orthogonalSubspaces U).obj.obj (plus 1) //
        finrank ℂ (OrthogonalConfiguration.space (V : SubspaceTuple U (plus 1)) (some 0)) = n}) :=
  ⟨(Equiv.toHomeomorphOfContinuousOpen (Equiv.sigmaFiberEquiv fun V :
      (orthogonalSubspaces U).obj.obj (plus 1) =>
        finrank ℂ (OrthogonalConfiguration.space (V : SubspaceTuple U (plus 1)) (some 0)))
    (continuous_sigma fun _ => continuous_subtype_val)
    (isOpenMap_sigma.2 fun n =>
      (orthogonalSubspaces_isClopen_finrank_eq (U := U) n).isOpen.isOpenMap_subtype_val)).symm⟩

/-- Dimension `10` occurs in `F(1₊)` for the source's `F = kTheory` (one value; not all
dimensions): `span(e₀, …, e₉)` has dimension `10`. -/
theorem kTheory_exists_finrank_ten :
    ∃ V : kTheory.obj.obj (plus 1), finrank ℂ (OrthogonalConfiguration.space V (some 0)) = 10 :=
  ⟨oneTuple (Submodule.span ℂ (Set.range fun i : Fin 10 => unitVector i))
      (FiniteDimensional.span_of_finite ℂ (Set.finite_range _)),
    (finrank_span_eq_card (b := fun i : Fin 10 => unitVector i)
      (unitVector_orthonormal.comp _ Fin.val_injective).linearIndependent).trans
        (Fintype.card_fin 10)⟩

/-- Edge of the dimension pieces: the piece of dimension `0` in `F_U(1₊)` is the basepoint alone. -/
theorem orthogonalSubspaces_finrank_eq_zero_iff {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (V : (orthogonalSubspaces U).obj.obj (plus 1)) :
    finrank ℂ (OrthogonalConfiguration.space (V : SubspaceTuple U (plus 1)) (some 0)) = 0 ↔
      (V : SubspaceTuple U (plus 1)) = OrthogonalConfiguration.empty := by
  have := (V : SubspaceTuple U (plus 1)).finiteDimensional_iSup
  have : FiniteDimensional ℂ (OrthogonalConfiguration.space (V : SubspaceTuple U (plus 1))
      (some 0)) := Submodule.finiteDimensional_of_le (le_iSup _ (some 0))
  refine ⟨fun h => OrthogonalConfiguration.ext (funext fun o => ?_), fun h => ?_⟩
  · rcases o with _ | i
    · exact (V : SubspaceTuple U (plus 1)).space_basepoint
    · rw [Subsingleton.elim i 0]
      exact Submodule.finrank_eq_zero.1 h
  · rw [h]
    exact finrank_bot ℂ U

/-- `sh(eᵢ) = eᵢ₊₁`. -/
theorem complexInfinityShift_unitVector (i : ℕ) :
    complexInfinityShift (unitVector i) = unitVector (i + 1) := by
  have hli : LinearIndependent ℂ fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ) :=
    (orthonormal_iff_ite.2 fun i j => by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      split_ifs <;> simp).linearIndependent
  have h := (Basis.span hli).constr_basis ℂ (fun i => unitVector (i + 1)) i
  rw [Basis.span_apply] at h
  exact h

/-- `ψ(V)` always has the line `W₀ = ℂe₀` in its first slot, so it never meets the basepoint. -/
theorem kTheoryShift_space_ne_bot (V : SubspaceTuple complexInfinity (plus 1)) :
    OrthogonalConfiguration.space (kTheoryShift V) (some 0) ≠ ⊥ := fun h =>
  unitVector_orthonormal.ne_zero 0 (Submodule.span_singleton_eq_bot.1 h)

/-- Degenerate case: `ψ` of the basepoint tuple is `(ℂe₀, 0)`. -/
theorem kTheoryShift_empty :
    OrthogonalConfiguration.space (kTheoryShift (OrthogonalConfiguration.empty :
        SubspaceTuple complexInfinity (plus 1))) (some 0) = Submodule.span ℂ {unitVector 0} ∧
      OrthogonalConfiguration.space (kTheoryShift (OrthogonalConfiguration.empty :
        SubspaceTuple complexInfinity (plus 1))) (some 1) = ⊥ :=
  ⟨rfl, (if_neg (t := Submodule.span ℂ {unitVector 0}) (show (1 : Fin 2) ≠ 0 by decide)).trans
    (Submodule.map_bot _)⟩

/-- The second slot of `ψ(ℂe₀)` is `sh(ℂe₀) = ℂe₁`. -/
theorem kTheoryShift_line_snd :
    OrthogonalConfiguration.space (kTheoryShift (oneTuple (Submodule.span ℂ {unitVector 0})
      (FiniteDimensional.span_singleton ℂ _))) (some 1) = Submodule.span ℂ {unitVector 1} := by
  refine (if_neg (t := Submodule.span ℂ {unitVector 0})
    (e := (Submodule.span ℂ {unitVector 0}).map complexInfinityShift.toLinearMap)
    (show (1 : Fin 2) ≠ 0 by decide)).trans ?_
  rw [Submodule.map_span, Set.image_singleton]
  exact congrArg (fun v => Submodule.span ℂ {v}) (complexInfinityShift_unitVector 0)

/-- `dim(span(e₀, e₁)) = 2·[1]` in `ℤ[1₊]/ℤ[∗]`. -/
theorem kTheoryDim_span01 :
    (kTheoryDim.hom.app (plus 1) (oneTuple span01 finiteDimensional_span01) :
      ReducedFreeAbelianGroup (none : Option (Fin 1))) =
      QuotientAddGroup.mk (Finsupp.single (some 0) 2) := by
  show QuotientAddGroup.mk (Finsupp.equivFunOnFinite.symm fun a =>
    ((finrank ℂ ↥((oneTuple span01 finiteDimensional_span01).space a) : ℕ) : ℤ)) = _
  refine congrArg QuotientAddGroup.mk (Finsupp.ext fun a => ?_)
  rcases a with _ | i
  · simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact (congrArg (Nat.cast : ℕ → ℤ) (finrank_bot ℂ complexInfinity)).trans
      (Finsupp.single_eq_of_ne (by simp)).symm
  · fin_cases i
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact (congrArg (Nat.cast : ℕ → ℤ) finrank_span01).trans (Finsupp.single_eq_same).symm

/-- Degenerate case: the basepoint (zero subspace) has dimension `0`. -/
theorem kTheoryDim_bot :
    (kTheoryDim.hom.app (plus 1) (oneTuple (⊥ : Submodule ℂ complexInfinity) inferInstance) :
      ReducedFreeAbelianGroup (none : Option (Fin 1))) =
      QuotientAddGroup.mk (0 : Option (Fin 1) →₀ ℤ) := by
  show QuotientAddGroup.mk (Finsupp.equivFunOnFinite.symm fun a =>
    ((finrank ℂ ↥((oneTuple (⊥ : Submodule ℂ complexInfinity) inferInstance).space a) : ℕ) : ℤ)) =
    QuotientAddGroup.mk (0 : Option (Fin 1) →₀ ℤ)
  refine congrArg QuotientAddGroup.mk (Finsupp.ext fun a => ?_)
  simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply]
  rcases a with _ | _ <;> exact congrArg (Nat.cast : ℕ → ℤ) (finrank_bot ℂ complexInfinity)

end GammaSpace.KTheorySanity

namespace GammaSpace.KTheorySanity

open CategoryTheory

/-- Multiplication by `2` on `ℤ`: the homomorphism `f : B → A` (with `A = B = ℤ`) of the Picard
category `P_f`; it is neither zero nor bijective, its cokernel is `ℤ/2`. -/
def timesTwo : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

/-- The object `1` of the Picard category `P_f` of `f = (2 ·) : ℤ →+ ℤ`, an object in the
non-unit component of `π₀ P_f ≅ coker f = ℤ/2`.
See more: Schwede, Symmetric spectra, Exercise E.I.51, opening definition (printed p. 208, pdf
p. 209), which defines the category `P_f` of a homomorphism `f`.
The source gives no example of its own at this exercise; `f` is chosen here, not taken from the
source. `f` is injective, so every automorphism group is trivial here; for `ker f ≠ 0` see
`picardModFourOne`. -/
def picardTimesTwoOne : PicardCategory timesTwo := ⟨1⟩

/-- The object `1` of `P_{2·}` is not isomorphic to the unit `0`: `0 + 2b = 1` has no solution
in `ℤ`, so `P_{2·}` has at least two components. -/
theorem picardTimesTwo_isEmpty_hom :
    IsEmpty ((⟨0⟩ : PicardCategory timesTwo) ⟶ picardTimesTwoOne) :=
  ⟨fun g => by
    obtain ⟨b, hb⟩ := g
    change (0 : ℤ) + 2 * b = 1 at hb
    omega⟩

/-- Part of the first assertion of Schwede, Symmetric spectra, Exercise E.I.51 (printed p. 208,
pdf p. 209), checked at this object. Strict associativity, the unit on morphisms, the identity
symmetry and inverses of all objects are not checked here, see `picardCategory_strict`; the unit
equation on objects holds in every `P_f`. Shown: `0 ⊕ 1 = 1` on objects (true for every `f`),
and `1` is invertible under `⊕` up to isomorphism, `1 ⊕ 1 ≅ 0` (by the morphism `b = -1`),
although `1` itself is not isomorphic to `0`. -/
theorem picardTimesTwoOne_invertible :
    (PicardCategory.tensor timesTwo).obj (⟨0⟩, picardTimesTwoOne) = picardTimesTwoOne ∧
      Nonempty ((PicardCategory.tensor timesTwo).obj (picardTimesTwoOne, picardTimesTwoOne) ≅
        ⟨0⟩) ∧
      IsEmpty ((⟨0⟩ : PicardCategory timesTwo) ⟶ picardTimesTwoOne) :=
  ⟨congrArg PicardCategory.mk (zero_add 1),
    ⟨Groupoid.isoEquivHom _ _ |>.symm ⟨-1, by
      change (1 : ℤ) + 1 + 2 * -1 = 0
      omega⟩⟩,
    picardTimesTwo_isEmpty_hom⟩

/-- The degenerate term on record (`f = 0`, compare `picard_zero_isEmpty`): the object `1` of
`P_0` for `0 : ℤ →+ ℤ`, where distinct objects are never isomorphic. -/
def picardZeroOne : PicardCategory (0 : ℤ →+ ℤ) := ⟨1⟩

/-- Separation: in `P_{2·}` there is a morphism `0 ⟶ 2` but none `0 ⟶ 1`; in the degenerate
`P_0` there is no morphism `0 ⟶ 2`, and in the degenerate `P_{id}` there is one `0 ⟶ 1`. -/
theorem picardTimesTwo_separation :
    Nonempty ((⟨0⟩ : PicardCategory timesTwo) ⟶ ⟨2⟩) ∧
      IsEmpty ((⟨0⟩ : PicardCategory timesTwo) ⟶ picardTimesTwoOne) ∧
      IsEmpty ((⟨0⟩ : PicardCategory (0 : ℤ →+ ℤ)) ⟶ ⟨2⟩) ∧
      Nonempty ((⟨0⟩ : PicardCategory (AddMonoidHom.id ℤ)) ⟶ ⟨1⟩) :=
  ⟨⟨⟨1, by change (0 : ℤ) + 2 * 1 = 2; norm_num⟩⟩, picardTimesTwo_isEmpty_hom,
    ⟨fun g => by
      obtain ⟨b, hb⟩ := g
      change (0 : ℤ) + 0 = 2 at hb
      omega⟩,
    ⟨⟨1, by change (0 : ℤ) + 1 = 1; norm_num⟩⟩⟩

/-- Multiplication by `2` on `ℤ/4`: a homomorphism `f` with kernel and cokernel both `ℤ/2`. -/
def timesTwoModFour : ZMod 4 →+ ZMod 4 := AddMonoidHom.mulLeft 2

/-- The object `1` of the Picard category `P_f` of `f = (2 ·) : ℤ/4 →+ ℤ/4`, for which
`coker f` and `ker f` are both `ℤ/2` (the group isomorphisms are not proved here;
`picardModFourOne_spec` shows exactly two components and exactly the two automorphisms `b = 0`
and `b = 2` of `1`). The source gives no example at this exercise; `f` is chosen here.
See more: Schwede, Symmetric spectra, Exercise E.I.51, opening definition (printed p. 208, pdf
p. 209), which defines the category `P_f`. -/
def picardModFourOne : PicardCategory timesTwoModFour := ⟨1⟩

/-- At `1 ∈ P_{2·}` over `ℤ/4` the hom clause `a + f(b) = a'` is in earnest in both directions;
`f` is not onto, not zero and not injective: `1` is not isomorphic to the unit `0`
(`2b = 1` has no solution mod `4`), `1 ⊕ 1 = 2 ≠ 0` yet `1 ⊕ 1 ≅ 0` (by `b = 1`; this fails for
every `f = 0`), and `1` has the automorphism `b = 2`, which is not the identity and squares to
the identity. Moreover `b = 0` and `b = 2` are the only automorphisms of `1`, and every object is
isomorphic to `0` or to `1`, so `P_f` has exactly two components. -/
theorem picardModFourOne_spec :
    IsEmpty ((⟨0⟩ : PicardCategory timesTwoModFour) ⟶ picardModFourOne) ∧
      Nonempty ((PicardCategory.tensor timesTwoModFour).obj
        (picardModFourOne, picardModFourOne) ≅ ⟨0⟩) ∧
      (PicardCategory.tensor timesTwoModFour).obj (picardModFourOne, picardModFourOne) ≠ ⟨0⟩ ∧
      (∃ g : picardModFourOne ⟶ picardModFourOne,
        g ≠ 𝟙 picardModFourOne ∧ g ≫ g = 𝟙 picardModFourOne) ∧
      (∀ g : picardModFourOne ⟶ picardModFourOne, g.1 = 0 ∨ g.1 = 2) ∧
      ∀ a : PicardCategory timesTwoModFour,
        Nonempty (a ⟶ ⟨0⟩) ∨ Nonempty (a ⟶ picardModFourOne) :=
  ⟨⟨fun g => by
      obtain ⟨b, hb⟩ := g
      change (0 : ZMod 4) + 2 * b = 1 at hb
      revert b hb
      decide⟩,
    ⟨Groupoid.isoEquivHom _ _ |>.symm ⟨1, by
      change (1 : ZMod 4) + 1 + 2 * 1 = 0
      decide⟩⟩,
    (fun h => absurd (congrArg PicardCategory.as h) (by change ¬((1 : ZMod 4) + 1 = 0); decide)),
    ⟨⟨2, by change (1 : ZMod 4) + 2 * 2 = 1; decide⟩, fun h => by
      have h2 := congrArg Subtype.val h
      change (2 : ZMod 4) = 0 at h2
      exact absurd h2 (by decide),
      Subtype.ext (by change (2 : ZMod 4) + 2 = 0; decide)⟩,
    fun ⟨b, hb⟩ => by
      change (1 : ZMod 4) + 2 * b = 1 at hb
      change b = 0 ∨ b = 2
      revert b hb
      decide,
    fun ⟨a⟩ => by
      have key : ∀ a : ZMod 4, (∃ b : ZMod 4, a + 2 * b = 0) ∨ ∃ b : ZMod 4, a + 2 * b = 1 := by
        decide
      rcases key a with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨⟨b, hb⟩⟩
      · exact Or.inr ⟨⟨b, hb⟩⟩⟩

/-- For every homomorphism `f`, the sum `⊕` on `P_f` is strictly associative, has `0` as a strict
two-sided unit, equals its swap, and gives every object `a` the strict inverse `-a`: on objects
as equalities, on morphisms as equalities of the underlying elements of `B` (for a general `f`
the hom types of equal objects need not be definitionally equal).
The same statements stand singly above as `picard_tensor_assoc_obj`, `picard_tensor_assoc_hom`,
`picard_tensor_unit_obj`, `picard_tensor_unit_hom`, `picard_tensor_symm`, `picard_tensor_neg`
(pairs there, `Prod.mkHom` here). -/
theorem picardCategory_strict {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A) :
    (∀ a b c : PicardCategory f,
      (PicardCategory.tensor f).obj ((PicardCategory.tensor f).obj (a, b), c) =
        (PicardCategory.tensor f).obj (a, (PicardCategory.tensor f).obj (b, c))) ∧
    (∀ {a a' b b' c c' : PicardCategory f} (g : a ⟶ a') (h : b ⟶ b') (k : c ⟶ c'),
      ((PicardCategory.tensor f).map
          (Prod.mkHom ((PicardCategory.tensor f).map (Prod.mkHom g h)) k)).1 =
        ((PicardCategory.tensor f).map
          (Prod.mkHom g ((PicardCategory.tensor f).map (Prod.mkHom h k)))).1) ∧
    (∀ a : PicardCategory f,
      (PicardCategory.tensor f).obj (⟨0⟩, a) = a ∧ (PicardCategory.tensor f).obj (a, ⟨0⟩) = a) ∧
    (∀ {a a' : PicardCategory f} (g : a ⟶ a'),
      ((PicardCategory.tensor f).map (Prod.mkHom (𝟙 (⟨0⟩ : PicardCategory f)) g)).1 = g.1 ∧
        ((PicardCategory.tensor f).map (Prod.mkHom g (𝟙 (⟨0⟩ : PicardCategory f)))).1 = g.1) ∧
    (∀ a b : PicardCategory f,
      (PicardCategory.tensor f).obj (a, b) = (PicardCategory.tensor f).obj (b, a)) ∧
    (∀ {a a' b b' : PicardCategory f} (g : a ⟶ a') (h : b ⟶ b'),
      ((PicardCategory.tensor f).map (Prod.mkHom g h)).1 =
        ((PicardCategory.tensor f).map (Prod.mkHom h g)).1) ∧
    ∀ a : PicardCategory f, (PicardCategory.tensor f).obj (a, ⟨-a.as⟩) = ⟨0⟩ :=
  ⟨fun a b c => congrArg PicardCategory.mk (add_assoc a.as b.as c.as),
    fun g h k => add_assoc g.1 h.1 k.1,
    fun a => ⟨congrArg PicardCategory.mk (zero_add a.as),
      congrArg PicardCategory.mk (add_zero a.as)⟩,
    fun g => ⟨zero_add g.1, add_zero g.1⟩,
    fun a b => congrArg PicardCategory.mk (add_comm a.as b.as),
    fun g h => add_comm g.1 h.1,
    fun a => congrArg PicardCategory.mk (add_neg_cancel a.as)⟩

end GammaSpace.KTheorySanity

