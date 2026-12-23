import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology

open CategoryTheory Limits FinInjOmega

noncomputable section

namespace InjectionMonoid.Sanity

/-- `∅` is initial in `I`: an `I`-functor has exactly one structure map `F(∅) → F(n)`. -/
theorem iFunctor_map_from_empty (F : IFunctor) (n : FinitePart)
    (φ ψ : inclusions.obj 0 ⟶ n) : F.map φ = F.map ψ :=
  congrArg F.map
    (InducedCategory.Hom.ext (Function.Embedding.ext fun i ↦ (show Fin 0 from i).elim0))

/-- Morphisms of `I` are injective: there is no morphism `m → n` in `I` when `n < m`. -/
theorem finitePart_hom_isEmpty (m n : ℕ) (h : n < m) :
    IsEmpty (inclusions.obj m ⟶ inclusions.obj n) :=
  ⟨fun φ ↦ by
    have := Fintype.card_le_of_embedding (show Fin m ↪ Fin n from φ.hom)
    simp only [Fintype.card_fin] at this
    omega⟩

section Action

variable {C : Type*} [Category C] [HasColimitsOfShape ℕ C] (F : FinitePart ⥤ C)

/-- On the stage `F(n)`, `f ∈ M` acts through `F(f|_n) : F(n) → F(k)` for any `k ≥ f({1..n})`. -/
theorem colimitAction_ι (f : InjectionMonoid) (n k : ℕ) (h : ∀ i < n, f.1 i < k) :
    colimit.ι (inclusions ⋙ F) n ≫ (colimitAction F).ρ f =
      F.map (f.restrict h) ≫ colimit.ι (inclusions ⋙ F) k := by
  have key (k k' : ℕ) (h : ∀ i < n, f.1 i < k) (h' : ∀ i < n, f.1 i < k') (hk : k ≤ k') :
      F.map (f.restrict h) ≫ colimit.ι (inclusions ⋙ F) k =
        F.map (f.restrict h') ≫ colimit.ι (inclusions ⋙ F) k' := by
    rw [← colimit.w (inclusions ⋙ F) (homOfLE hk), Functor.comp_map, ← Category.assoc,
      ← F.map_comp]
    rfl
  have hb : ∀ i < n, f.1 i < (Finset.range n).sup (f.1 · + 1) :=
    fun _ hi ↦ Finset.le_sup (f := (f.1 · + 1)) (Finset.mem_range.2 hi)
  show colimit.ι (inclusions ⋙ F) n ≫ colimit.desc (inclusions ⋙ F) _ = _
  rw [colimit.ι_desc]
  exact (key _ (max _ k) hb (fun i hi ↦ lt_of_lt_of_le (hb i hi) (le_max_left _ _))
    (le_max_left _ _)).trans (key k _ h _ (le_max_right _ _)).symm

/-- Tameness: an `f` fixing `{1, …, n}` pointwise fixes the image of `F(n)` in the colimit. -/
theorem colimitAction_tame (f : InjectionMonoid) (n : ℕ) (hf : ∀ i < n, f.1 i = i) :
    colimit.ι (inclusions ⋙ F) n ≫ (colimitAction F).ρ f = colimit.ι (inclusions ⋙ F) n := by
  rw [colimitAction_ι F f n n (fun i hi ↦ (hf i hi).symm ▸ hi)]
  have : f.restrict (n := n) (k := n) (fun i hi ↦ (hf i hi).symm ▸ hi) = 𝟙 _ :=
    InducedCategory.Hom.ext (Function.Embedding.ext fun i ↦
      Fin.ext (hf (show Fin n from i).1 (show Fin n from i).2))
  rw [this, F.map_id, Category.id_comp]

end Action

/-- The natural ring map `ℤM → ℤ[[M]]`. -/
abbrev toCompleted : MonoidAlgebra ℤ InjectionMonoid →+* CompletedMonoidRing :=
  UniformSpace.Completion.coeRingHom (α := FilteredMonoidRing)

/-- The standard tuple `{1, …, m} ↪ ω`. -/
abbrev stdTuple (m : ℕ) : Fin m ↪ ℕ := Fin.valEmbedding

/-- `I_m` kills the standard tuple in `P_m = ℤ I_m` (so `ℤM/I_m → P_m`). -/
theorem filtrationIdeal_apply_stdTuple {m : ℕ} {x : MonoidAlgebra ℤ InjectionMonoid}
    (hx : x ∈ filtrationIdeal m) :
    (tupleRep m).asAlgebraHom x (MonoidAlgebra.single (stdTuple m) 1) = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦
    (tupleRep m).asAlgebraHom x (MonoidAlgebra.single (stdTuple m) 1) = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨f, g, hfg, rfl⟩
    rw [map_sub, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of,
      LinearMap.sub_apply, sub_eq_zero]
    simp only [tupleRep, Representation.ofMulAction_single]
    congr 1
    exact Function.Embedding.ext fun i ↦ hfg i i.2
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y _ _ hx hy
    rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  · intro r x _ hx
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

/-- Equal images in `ℤ[[M]]` differ by an element of every `I_m`. -/
theorem sub_mem_of_coe_eq {a b : MonoidAlgebra ℤ InjectionMonoid}
    (h : toCompleted a = toCompleted b) (m : ℕ) : b - a ∈ filtrationIdeal m := by
  have h0 : ((filtrationIdeal m : Set (MonoidAlgebra ℤ InjectionMonoid)) : Set FilteredMonoidRing)
      ∈ nhds (0 : FilteredMonoidRing) :=
    filtrationBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_of_mem ⟨m, rfl⟩
  have hU : {p : FilteredMonoidRing × FilteredMonoidRing |
      p.2 - p.1 ∈ (filtrationIdeal m : Set (MonoidAlgebra ℤ InjectionMonoid))} ∈
        uniformity FilteredMonoidRing := by
    rw [uniformity_eq_comap_nhds_zero FilteredMonoidRing]
    exact Filter.preimage_mem_comap h0
  rw [← (UniformSpace.Completion.isUniformInducing_coe FilteredMonoidRing).comap_uniformity] at hU
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hU
  refine @hts ((a, b) : FilteredMonoidRing × FilteredMonoidRing) ?_
  show (toCompleted a, toCompleted b) ∈ t
  rw [← h]
  exact refl_mem_uniformity ht

/-- The natural map `M → ℤM → ℤ[[M]]` is injective: the filtration `I_n` separates `M`. -/
theorem coe_of_injective {f g : InjectionMonoid}
    (h : toCompleted (MonoidAlgebra.of ℤ InjectionMonoid f) =
      toCompleted (MonoidAlgebra.of ℤ InjectionMonoid g)) : f = g := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, f.1 i ≠ g.1 i := by
    by_contra h'
    simp only [not_exists, not_not] at h'
    exact hne (Subtype.ext (funext h'))
  have := filtrationIdeal_apply_stdTuple (sub_mem_of_coe_eq h (i + 1))
  rw [map_sub, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of,
    LinearMap.sub_apply, sub_eq_zero] at this
  simp only [tupleRep, Representation.ofMulAction_single] at this
  have e := congrArg (fun t : Fin (i + 1) ↪ ℕ ↦ t ⟨i, Nat.lt_succ_self i⟩)
    ((MonoidAlgebra.single_left_inj one_ne_zero).1 this)
  exact hi e.symm

/-- The transpositions `(k, k+1) ∈ M` converge to `1` in `ℤ[[M]]` (they fix `{1, …, k}`). -/
theorem tendsto_swap :
    Filter.Tendsto (fun k : ℕ ↦ toCompleted (MonoidAlgebra.of ℤ InjectionMonoid
      (ofPerm (Equiv.swap k (k + 1))))) Filter.atTop (nhds 1) := by
  rw [← map_one toCompleted]
  refine ((UniformSpace.Completion.continuous_coe FilteredMonoidRing).tendsto
    (1 : FilteredMonoidRing)).comp (f := fun k : ℕ ↦ (show FilteredMonoidRing from
      MonoidAlgebra.of ℤ InjectionMonoid (ofPerm (Equiv.swap k (k + 1))))) ?_
  refine (filtrationBasis.toAddGroupFilterBasis.nhds_hasBasis
    (1 : FilteredMonoidRing)).tendsto_right_iff.2 ?_
  rintro _ ⟨n, rfl⟩
  refine Filter.eventually_atTop.2 ⟨n, fun k hk ↦ ⟨MonoidAlgebra.of ℤ InjectionMonoid
    (ofPerm (Equiv.swap k (k + 1))) - MonoidAlgebra.of ℤ InjectionMonoid 1,
    Ideal.subset_span ⟨_, 1, fun i hi ↦ ?_, rfl⟩, ?_⟩⟩
  · exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · show (1 : MonoidAlgebra ℤ InjectionMonoid) + (_ - _) = _
    rw [(MonoidAlgebra.of ℤ InjectionMonoid).map_one]
    abel

/-- In a discrete `ℤ[[M]]`-module, the annihilator of each element is open in `ℤ[[M]]`. -/
theorem isOpen_annihilator {W : Type*} [AddCommGroup W] [Module CompletedMonoidRing W]
    (h : IsDiscreteModule W) (w : W) : IsOpen {x : CompletedMonoidRing | x • w = 0} := by
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  have : ContinuousSMul CompletedMonoidRing W := h
  exact (isOpen_discrete ({0} : Set W)).preimage (continuous_id.smul continuous_const)

/-- `ℤ[[M]]` acting on itself is not discrete (`ℤ[[M]]` is not a discrete ring). -/
theorem not_isDiscreteModule_self : ¬ IsDiscreteModule CompletedMonoidRing := by
  intro h
  have ho : IsOpen ({0} : Set CompletedMonoidRing) := by
    simpa only [smul_eq_mul, mul_one, Set.ofPred_eq_eq_singleton] using isOpen_annihilator h 1
  have ho' := ho.preimage (UniformSpace.Completion.continuous_coe FilteredMonoidRing)
  obtain ⟨_, ⟨n, rfl⟩, hV⟩ := filtrationBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff.1
    (ho'.mem_nhds (show toCompleted 0 = 0 from map_zero toCompleted))
  have hmem : MonoidAlgebra.of ℤ InjectionMonoid (ofPerm (Equiv.swap n (n + 1))) -
      MonoidAlgebra.of ℤ InjectionMonoid 1 ∈ filtrationIdeal n :=
    Ideal.subset_span ⟨_, 1, fun i hi ↦ Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), rfl⟩
  have h0 : toCompleted (MonoidAlgebra.of ℤ InjectionMonoid (ofPerm (Equiv.swap n (n + 1))) -
      MonoidAlgebra.of ℤ InjectionMonoid 1) = 0 := hV hmem
  rw [map_sub, sub_eq_zero] at h0
  have e := coe_of_injective h0
  have e' : (Equiv.swap n (n + 1)) n = n := congrArg (fun f : InjectionMonoid ↦ f.1 n) e
  rw [Equiv.swap_apply_left] at e'
  omega

/-- If almost all `W_i` have trivial action, the tame product is the whole product. -/
theorem mem_tameProduct_of_almost_trivial {ι : Type*} (X : ι → Rep ℤ InjectionMonoid)
    (hX : ∀ i, IsTame (X i).ρ) (J : Finset ι)
    (hJ : ∀ i ∉ J, ∀ g, (X i).ρ g = 1) (x : ∀ i, X i) : x ∈ tameProduct X := by
  intro g
  choose n hn using fun i ↦ hX i ((X i).ρ g (x i))
  refine ⟨J.sup n, ?_⟩
  intro f hf
  funext i
  show (X i).ρ f ((X i).ρ g (x i)) = (X i).ρ g (x i)
  by_cases hi : i ∈ J
  · refine hn i f fun a ha ↦ of_not_not fun hne ↦ ?_
    have h1 : fixLength f ≤ (a : ℕ∞) := iInf₂_le a hne
    have h2 : J.sup n ≤ a := by exact_mod_cast hf.trans h1
    have h3 : n i ≤ J.sup n := Finset.le_sup hi
    omega
  · rw [hJ i hi f]
    rfl

/-- The tuple `1 ↦ i` in `I_1`. -/
abbrev tupleAt (i : ℕ) : Fin 1 ↪ ℕ := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Non-instance: in `∏_{i ∈ ℕ} P_1`, the family `([1 ↦ i])_i` has unbounded filtration, so it is
not in the tame product (which is therefore not the honest product). -/
theorem not_mem_tameProduct :
    (fun i : ℕ ↦ MonoidAlgebra.single (tupleAt i) (1 : ℤ)) ∉
      tameProduct (fun _ : ℕ ↦ Rep.of (tupleRep 1)) := by
  intro h
  obtain ⟨n, hn⟩ := h 1
  have hfix : (n : ℕ∞) ≤ fixLength (ofPerm (Equiv.swap n (n + 1))) := by
    refine le_iInf₂ fun a ha ↦ ?_
    by_contra hlt
    have : a < n := by exact_mod_cast not_le.1 hlt
    exact ha (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
  have := congrFun (hn _ hfix) n
  rw [map_one] at this
  change tupleRep 1 (ofPerm (Equiv.swap n (n + 1))) (MonoidAlgebra.single (tupleAt n) 1) =
    MonoidAlgebra.single (tupleAt n) 1 at this
  rw [tupleRep, Representation.ofMulAction_single, MonoidAlgebra.single_left_inj one_ne_zero]
    at this
  have e : (Equiv.swap n (n + 1)) n = n := congrArg (fun t : Fin 1 ↪ ℕ ↦ t 0) this
  rw [Equiv.swap_apply_left] at e
  omega

/-- The structure map `sh^k P_1 → sh^{k+1} P_1` is `d·`: it sends the tuple `[1 ↦ i]` to
`[1 ↦ i + 1]`. -/
theorem shiftOperatorMap_tupleAt (k i : ℕ) :
    (shiftOperatorMap (Rep.of (tupleRep 1)) k).hom (MonoidAlgebra.single (tupleAt i) 1) =
      MonoidAlgebra.single (tupleAt (i + 1)) 1 := by
  change tupleRep 1 shiftOperator (MonoidAlgebra.single (tupleAt i) 1) = _
  rw [tupleRep, Representation.ofMulAction_single]
  rfl

/-- `sh^∞ ℤ ≠ 0` for the trivial `M`-module `ℤ` (there `d` acts as the identity). -/
theorem shiftColimit_trivial_not_isZero :
    ¬ IsZero (shiftColimit (Rep.trivial ℤ InjectionMonoid ℤ)) := by
  intro hz
  let c : Cocone (Functor.ofSequence (shiftOperatorMap (Rep.trivial ℤ InjectionMonoid ℤ))) :=
    { pt := Rep.trivial ℤ InjectionMonoid ℤ
      ι := NatTrans.ofSequence (fun _ ↦ Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) fun k ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact Rep.hom_ext rfl }
  have hW : IsZero (Rep.trivial ℤ InjectionMonoid ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    have e : c.ι.app 0 = 0 := (colimit.ι_desc c 0).symm.trans (by
      rw [hz.eq_of_tgt (colimit.ι _ 0) 0]
      exact zero_comp)
    exact (Rep.hom_ext rfl : 𝟙 _ = c.ι.app 0).trans e
  exact one_ne_zero (@Subsingleton.elim ℤ ((Rep.isZero_iff ℤ InjectionMonoid _).1 hW) 1 0)

/-- `H_0(M, W) ≅ ℤ ⊗_{ℤM} W = W_M`, the coinvariants. -/
theorem homology_zero_iso_coinvariants :
    Nonempty (homology 0 ≅ Rep.coinvariantsFunctor ℤ InjectionMonoid) :=
  ⟨Functor.leftDerivedZeroIsoSelf _⟩

/-- `H_{p+1}(M, P) = 0` for a free (projective) `ℤM`-module `P`. -/
theorem homology_succ_free (p : ℕ) :
    IsZero ((homology (p + 1)).obj (Rep.free ℤ InjectionMonoid PUnit.{1})) :=
  Functor.isZero_leftDerived_obj_projective_succ _ _ _

end InjectionMonoid.Sanity
