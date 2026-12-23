import Canon.Lemmas.KTheory.RealBundleClasses

/-!
# Real bundles over two exchanged copies of a space

Let the involution of `X × {±1}` exchange the two copies of a space `X`. A Real bundle over it is
given by its restriction to one copy, an arbitrary complex vector bundle over `X`. So the group
`KR(X × {±1})` is `K(X)`.

## Main definitions

* `ComplementaryLemmas.DoubleBundle.double`: the Real bundle with a given restriction.
* `ComplementaryLemmas.DoubleBundle.equiv`: the isomorphism of `KR(X × {±1})` with `K(X)`.

## Main results

* `ComplementaryLemmas.DoubleBundle.isomorphic_of_restrict`: an isomorphism of restrictions extends.
-/

open Algebra Bundle KTheory Topology

noncomputable section

namespace ComplementaryLemmas.DoubleBundle

variable {X : Type} [TopologicalSpace X]

/-- Two points, exchanged by the involution. -/
def signs : RealSpace where
  carrier := Bool
  conj := ⟨not, continuous_of_discreteTopology⟩
  conj_conj := Bool.not_not

variable (X) in
/-- Two copies of `X`, exchanged by the involution. -/
abbrev copies : RealSpace := (RealSpace.trivial X).prod signs

variable (X) in
/-- The inclusion of the first copy. -/
def incl : C(X, (copies X).carrier) :=
  ⟨fun x => (x, true), (continuous_id.prodMk continuous_const : Continuous fun x : X => (x, true))⟩

/-- The identity of `ℂ` on the first copy, complex conjugation on the second. -/
def scalars (s : Bool) : ℂ →+* ℂ := bif s then RingHom.id ℂ else starRingEnd ℂ

theorem scalars_scalars (s : Bool) (c : ℂ) : scalars s (scalars s c) = c := by
  cases s
  · exact Complex.conj_conj c
  · rfl

theorem scalars_not (s : Bool) (c : ℂ) : scalars (!s) c = scalars s (starRingEnd ℂ c) := by
  cases s
  · exact (Complex.conj_conj c).symm
  · rfl

/-- A complex vector space on the first copy, its conjugate on the second. -/
def Copy (_ : Bool) (V : Type) : Type := V

instance (s : Bool) (V : Type) [AddCommGroup V] : AddCommGroup (Copy s V) :=
  inferInstanceAs (AddCommGroup V)

instance (s : Bool) (V : Type) [AddCommGroup V] [Module ℂ V] : Module ℂ (Copy s V) :=
  Module.compHom V (scalars s)

/-- Coordinates on the two copies. -/
def coords {k : ℕ} (s : Bool) (w : Fin k → ℂ) : Fin k → ℂ := fun i => scalars s (w i)

theorem coords_coords {k : ℕ} (s : Bool) (w : Fin k → ℂ) : coords s (coords s w) = w :=
  funext fun i => scalars_scalars s (w i)

theorem coords_add {k : ℕ} (s : Bool) (v w : Fin k → ℂ) :
    coords s (v + w) = coords s v + coords s w :=
  funext fun i => map_add (scalars s) (v i) (w i)

theorem coords_smul {k : ℕ} (s : Bool) (c : ℂ) (w : Fin k → ℂ) :
    coords s (c • w) = scalars s c • coords s w :=
  funext fun i => map_mul (scalars s) c (w i)

theorem continuous_coords {k : ℕ} :
    Continuous fun p : Bool × (Fin k → ℂ) => coords p.1 p.2 := by
  refine continuous_prod_of_discrete_left.2 fun s => continuous_pi fun i => ?_
  cases s
  · exact Complex.continuous_conj.comp (continuous_apply i)
  · exact continuous_apply i

/-- The bundle `α` on the first copy of `X`, its conjugate on the second. -/
def sheetBundle (α : ComplexVectorBundle X) : ComplexVectorBundle (X × Bool) :=
  letI : TopologicalSpace (TotalSpace ℂ fun p : X × Bool => Copy p.2 (α.E p.1)) :=
    TopologicalSpace.induced (fun p => (p.proj, (⟨p.proj.1, p.snd⟩ : TotalSpace ℂ α.E)))
      inferInstance
  have hc : IsInducing fun p : TotalSpace ℂ (fun p : X × Bool => Copy p.2 (α.E p.1)) =>
      (p.proj, (⟨p.proj.1, p.snd⟩ : TotalSpace ℂ α.E)) := IsInducing.induced _
  { E := fun p => Copy p.2 (α.E p.1)
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := α.locallyTrivial x.1
      let b := (Module.finBasis ℂ F).equivFun
      refine ⟨Fin (Module.finrank ℂ F) → ℂ, inferInstance, inferInstance, inferInstance,
        Prod.fst ⁻¹' U,
        fun y =>
          { toFun := fun v => coords y.2 (b (φ y.1 v))
            map_add' := fun v w => by
              show coords y.2 (b (φ y.1 ((show α.E y.1 from v) + (show α.E y.1 from w)))) = _
              rw [map_add, map_add, coords_add]
            map_smul' := fun r v => by
              show coords y.2 (b (φ y.1 (scalars y.2 r • (show α.E y.1 from v)))) = _
              rw [map_smul, map_smul, coords_smul, scalars_scalars]
              rfl },
        fun y =>
          { toFun := fun w => (show α.E y.1 from ψ y.1 (b.symm (coords y.2 w)))
            map_add' := fun v w => by
              show ψ y.1 (b.symm (coords y.2 (v + w))) = _
              rw [coords_add, map_add, map_add]
              rfl
            map_smul' := fun r v => by
              show ψ y.1 (b.symm (coords y.2 (r • v))) = _
              rw [coords_smul, map_smul, map_smul]
              rfl },
        hU.preimage continuous_fst, hx, fun y hy v => ?_, fun y hy w => ?_, ?_, ?_⟩
      · show ψ y.1 (b.symm (coords y.2 (coords y.2 (b (φ y.1 v))))) = v
        rw [coords_coords, LinearEquiv.symm_apply_apply]
        exact h₁ y.1 hy v
      · show coords y.2 (b (φ y.1 (ψ y.1 (b.symm (coords y.2 w))))) = w
        rw [h₂ y.1 hy, LinearEquiv.apply_symm_apply, coords_coords]
      · refine (continuous_fst.comp hc.continuous).continuousOn.prodMk ?_
        have h : ContinuousOn (fun p : TotalSpace ℂ fun p : X × Bool => Copy p.2 (α.E p.1) =>
            b (φ p.proj.1 p.snd)) (TotalSpace.proj ⁻¹' (Prod.fst ⁻¹' U)) :=
          b.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
            (continuous_snd.comp_continuousOn
              (c.comp (continuous_snd.comp hc.continuous).continuousOn fun p hp => hp))
        exact continuous_coords.comp_continuousOn
          ((continuous_snd.comp (continuous_fst.comp hc.continuous)).continuousOn.prodMk h)
      · refine hc.continuousOn_iff.2 (continuous_fst.continuousOn.prodMk ?_)
        exact c'.comp ((continuous_fst.comp continuous_fst).prodMk
          (b.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_coords.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).continuousOn
          fun q hq => ⟨hq.1, Set.mem_univ _⟩ }

theorem sheetBundle_isInducing (α : ComplexVectorBundle X) :
    IsInducing fun p : TotalSpace ℂ (sheetBundle α).E =>
      (p.proj, (⟨p.proj.1, p.snd⟩ : TotalSpace ℂ α.E)) :=
  IsInducing.induced _

/-- The identity from a fibre on one copy to the fibre on the other. -/
def exchange (α : ComplexVectorBundle X) (x : X × Bool) :
    (sheetBundle α).E x →ₛₗ[starRingEnd ℂ] (sheetBundle α).E (x.1, !x.2) where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' c v := by
    show (scalars x.2 c • (show α.E x.1 from v) : α.E x.1) =
      (scalars (!x.2) (starRingEnd ℂ c) • (show α.E x.1 from v) : α.E x.1)
    rw [scalars_not, Complex.conj_conj]

/-- The map from a fibre to the fibre over the exchanged point. -/
def exchangeTo (α : ComplexVectorBundle X) {x y : X × Bool} (e : y = (x.1, !x.2)) :
    (sheetBundle α).E x →ₛₗ[starRingEnd ℂ] (sheetBundle α).E y :=
  e ▸ exchange α x

theorem exchangeTo_exchangeTo (α : ComplexVectorBundle X) {x y : X × Bool} (e : y = (x.1, !x.2))
    (e' : x = (y.1, !y.2)) (v : (sheetBundle α).E x) :
    exchangeTo α e' (exchangeTo α e v) = v := by
  subst e
  obtain ⟨x, s⟩ := x
  cases s <;> rfl

theorem continuous_exchangeTo (α : ComplexVectorBundle X) :
    Continuous fun p : TotalSpace ℂ (sheetBundle α).E =>
      (⟨(p.proj.1, !p.proj.2), exchangeTo α rfl p.snd⟩ : TotalSpace ℂ (sheetBundle α).E) :=
  have h := (sheetBundle_isInducing α).continuous
  have hb : Continuous fun x : X × Bool => (x.1, !x.2) := (copies X).conj.continuous
  (sheetBundle_isInducing α).continuous_iff.2
    ((hb.comp (continuous_fst.comp h)).prodMk (continuous_snd.comp h))

/-- The Real bundle over two exchanged copies of `X` with restriction `α` to the first. -/
def double (α : ComplexVectorBundle X) : RealBundle (copies X) where
  bundle := sheetBundle α
  conjMap e := exchangeTo α e
  conjMap_conjMap := exchangeTo_exchangeTo α
  continuous_conjMap := continuous_exchangeTo α

/-- The restriction of a Real bundle over two exchanged copies of `X` to the first. -/
def restrict (ξ : RealBundle (copies X)) : ComplexVectorBundle X :=
  ComplexVectorBundle.pullback (incl X) ξ.bundle

/-- The inclusion of the total space of the restriction. -/
def inclTotal (ξ : RealBundle (copies X)) (p : TotalSpace ℂ (restrict ξ).E) :
    TotalSpace ℂ ξ.bundle.E :=
  ⟨incl X p.proj, p.snd⟩

/-- The total space of the restriction is an open part of the total space. -/
theorem isOpenEmbedding_inclTotal (ξ : RealBundle (copies X)) :
    IsOpenEmbedding (inclTotal ξ) := by
  have hi := RealBundle.pullback_isInducing (incl X) ξ.bundle
  have hp : Continuous fun q : TotalSpace ℂ ξ.bundle.E => (show X × Bool from q.proj) :=
    ξ.bundle.continuous_proj
  refine ⟨⟨IsInducing.of_comp (continuous_snd.comp hi.continuous)
    ((continuous_fst.comp hp).prodMk continuous_id) hi, ?_⟩, ?_⟩
  · rintro ⟨x, v⟩ ⟨y, w⟩ h
    cases h
    rfl
  · have hr : Set.range (inclTotal ξ) =
        (fun q => (show X × Bool from q.proj).2) ⁻¹' {true} := by
      refine Set.eq_of_subset_of_subset ?_ ?_
      · rintro _ ⟨p, rfl⟩
        rfl
      · rintro ⟨⟨x, s⟩, v⟩ h
        cases h
        exact ⟨⟨x, v⟩, rfl⟩
    rw [hr]
    exact (isOpen_discrete _).preimage (continuous_snd.comp hp)

theorem mk_conjMap (ξ : RealBundle (copies X)) {x y : (copies X).carrier}
    (h : y = (copies X).conj x) (v : ξ.bundle.E x) :
    (⟨(copies X).conj x, ξ.conjMap rfl v⟩ : TotalSpace ℂ ξ.bundle.E) = ⟨y, ξ.conjMap h v⟩ := by
  subst h
  rfl

/-- The involution of the total space of a Real bundle. -/
def total (ξ : RealBundle (copies X)) : TotalSpace ℂ ξ.bundle.E ≃ₜ TotalSpace ℂ ξ.bundle.E :=
  have h : Function.Involutive fun p : TotalSpace ℂ ξ.bundle.E =>
      (⟨(copies X).conj p.proj, ξ.conjMap rfl p.snd⟩ : TotalSpace ℂ ξ.bundle.E) := fun p =>
    (mk_conjMap ξ ((copies X).conj_conj p.proj).symm _).trans
      (congrArg (TotalSpace.mk p.proj) (ξ.conjMap_conjMap _ _ p.snd))
  { toEquiv := h.toPerm
    continuous_toFun := ξ.continuous_conjMap
    continuous_invFun := ξ.continuous_conjMap }

/-- Continuity on the total space is continuity over both copies. -/
theorem continuous_of_sheets {Z : Type} [TopologicalSpace Z] {ξ : RealBundle (copies X)}
    {H : TotalSpace ℂ ξ.bundle.E → Z} (h : Continuous (H ∘ inclTotal ξ))
    (h' : Continuous (H ∘ (total ξ ∘ inclTotal ξ))) : Continuous H := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hi := isOpenEmbedding_inclTotal ξ
  have ho := (total ξ).isOpenEmbedding.comp hi
  obtain ⟨⟨x, s⟩, v⟩ := p
  cases s
  · have hp : (total ξ ∘ inclTotal ξ) ⟨x, ξ.conjMap rfl v⟩ = ⟨(x, false), v⟩ :=
      congrArg (TotalSpace.mk (x, false)) (ξ.conjMap_conjMap _ _ v)
    exact hp ▸ ho.continuousAt_iff.1 h'.continuousAt
  · exact (hi.continuousAt_iff (x := ⟨x, v⟩)).1 h.continuousAt

/-- The restriction of the Real bundle made from `α` is `α`. -/
theorem restrict_double (α : ComplexVectorBundle X) :
    Vect.mk (restrict (double α)) = Vect.mk α := by
  have hi := RealBundle.pullback_isInducing (incl X) (double α).bundle
  have hs := sheetBundle_isInducing α
  refine Quotient.sound ⟨fun x =>
    { toFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl },
    continuous_snd.comp (hs.continuous.comp (continuous_snd.comp hi.continuous)),
    hi.continuous_iff.2 (α.continuous_proj.prodMk
      (hs.continuous_iff.2 (((incl X).continuous.comp α.continuous_proj).prodMk continuous_id)))⟩

/-- A linear isomorphism of fibres carried to the fibres over the exchanged point. -/
def transport {ξ η : RealBundle (copies X)} {x y : (copies X).carrier}
    (e : y = (copies X).conj x) (e' : x = (copies X).conj y)
    (k : ξ.bundle.E x ≃ₗ[ℂ] η.bundle.E x) : ξ.bundle.E y ≃ₗ[ℂ] η.bundle.E y where
  toFun v := η.conjMap e (k (ξ.conjMap e' v))
  map_add' v w := by rw [map_add, map_add, map_add]
  map_smul' c v := by
    rw [LinearMap.map_smulₛₗ, map_smul, LinearMap.map_smulₛₗ, Complex.conj_conj]
    rfl
  invFun v := ξ.conjMap e (k.symm (η.conjMap e' v))
  left_inv v := by
    beta_reduce
    rw [η.conjMap_conjMap, k.symm_apply_apply, ξ.conjMap_conjMap]
  right_inv v := by
    beta_reduce
    rw [ξ.conjMap_conjMap, k.apply_symm_apply, η.conjMap_conjMap]

/-- An isomorphism of restrictions, extended to both copies. -/
def extend {ξ η : RealBundle (copies X)} (k : ∀ x, (restrict ξ).E x ≃ₗ[ℂ] (restrict η).E x) :
    ∀ x : (copies X).carrier, ξ.bundle.E x ≃ₗ[ℂ] η.bundle.E x
  | (x, true) => k x
  | (_, false) => transport rfl rfl (k _)

theorem continuous_extend {ξ η : RealBundle (copies X)}
    {k : ∀ x, (restrict ξ).E x ≃ₗ[ℂ] (restrict η).E x}
    (hk : Continuous fun p : TotalSpace ℂ (restrict ξ).E =>
      (⟨p.proj, k p.proj p.snd⟩ : TotalSpace ℂ (restrict η).E)) :
    Continuous fun p : TotalSpace ℂ ξ.bundle.E =>
      (⟨p.proj, extend k p.proj p.snd⟩ : TotalSpace ℂ η.bundle.E) := by
  have h := (isOpenEmbedding_inclTotal η).continuous.comp hk
  refine continuous_of_sheets h (((total η).continuous.comp h).congr fun p => ?_)
  refine congrArg (TotalSpace.mk (p.proj, false)) (congrArg (η.conjMap _) (congrArg (k _) ?_))
  exact (ξ.conjMap_conjMap _ _ _).symm

/-- An isomorphism of restrictions extends to an isomorphism of Real bundles. -/
theorem isomorphic_of_restrict {ξ η : RealBundle (copies X)}
    (h : Vect.mk (restrict ξ) = Vect.mk (restrict η)) : ξ.Isomorphic η := by
  obtain ⟨k, k₁, k₂⟩ := Quotient.exact h
  refine ⟨extend k, continuous_extend k₁,
    (continuous_extend (k := fun x => (k x).symm) k₂).congr ?_, ?_⟩
  · rintro ⟨⟨x, s⟩, v⟩
    cases s <;> rfl
  · rintro ⟨x, s⟩ _ rfl v
    cases s
    · exact (η.conjMap_conjMap _ _ _).symm
    · exact congrArg (η.conjMap _) (congrArg (k x) (ξ.conjMap_conjMap _ _ v))

/-- The restriction of a sum. -/
theorem restrict_whitneySum (ξ η : RealBundle (copies X)) :
    Vect.mk (restrict (ξ.whitneySum η)) = Vect.mk (restrict ξ) + Vect.mk (restrict η) :=
  map_add (Vect.pullback (incl X)) (Vect.mk ξ.bundle) (Vect.mk η.bundle)

theorem restrict_congr {ξ η : RealBundle (copies X)} (h : ξ.Isomorphic η) :
    Vect.mk (restrict ξ) = Vect.mk (restrict η) :=
  have h' : Vect.mk ξ.bundle = Vect.mk η.bundle := by
    obtain ⟨k, k₁, k₂, -⟩ := h
    exact Quotient.sound ⟨k, k₁, k₂⟩
  congrArg (Vect.pullback (incl X)) h'

variable (X) in
/-- Restriction to the first copy, on classes. -/
def restrictHom : KR (copies X) →+ ComplexKTheory X :=
  KR.liftHom (fun ξ => GrothendieckAddGroup.of (Vect.mk (restrict ξ))) fun _ ξ η h => by
    rw [restrict_congr h, restrict_whitneySum, map_add]

variable (X) in
/-- The extension of a complex bundle to both copies, on classes. -/
def doubleHom : ComplexKTheory X →+ KR (copies X) :=
  GrothendieckAddGroup.lift <| AddMonoidHom.mk'
    (Quotient.lift (fun α => KR.of (double α)) fun α β h => KR.of_congr (isomorphic_of_restrict
      ((restrict_double α).trans ((Quotient.sound h).trans (restrict_double β).symm))))
    fun a b => Quotient.inductionOn₂ a b fun α β => KR.of_add (isomorphic_of_restrict <|
      (restrict_double (α.whitneySum β)).trans <| by
        rw [restrict_whitneySum, restrict_double, restrict_double]
        rfl)

theorem restrictHom_of (ξ : RealBundle (copies X)) :
    restrictHom X (KR.of ξ) = GrothendieckAddGroup.of (Vect.mk (restrict ξ)) :=
  KR.liftHom_of _ _ ξ

theorem doubleHom_of (α : ComplexVectorBundle X) :
    doubleHom X (GrothendieckAddGroup.of (Vect.mk α)) = KR.of (double α) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply _) (Vect.mk α)

variable (X) in
/-- Real K-theory of two exchanged copies of `X` is complex K-theory of `X`. -/
def equiv : KR (copies X) ≃+ ComplexKTheory X :=
  AddMonoidHom.toAddEquiv (restrictHom X) (doubleHom X)
    (QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun ξ => by
      show doubleHom X (restrictHom X (KR.of ξ)) = KR.of ξ
      rw [restrictHom_of, doubleHom_of]
      exact KR.of_congr (isomorphic_of_restrict (restrict_double (restrict ξ)))))
    (GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext (Quotient.ind fun α => by
      show restrictHom X (doubleHom X (GrothendieckAddGroup.of (Vect.mk α))) =
        GrothendieckAddGroup.of (Vect.mk α)
      rw [doubleHom_of, restrictHom_of, restrict_double])))

end ComplementaryLemmas.DoubleBundle
