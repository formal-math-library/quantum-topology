import Canon.AlgebraicGeometry.Prestack.FormalCompletion

universe u

open CategoryTheory Opposite TypeCat

namespace AlgebraicGeometry

namespace AffineScheme

/-- The affine line `𝔸¹` as a prestack, `S ↦ Γ(S, O_S)`. -/
noncomputable abbrev affineLine : AffineScheme.{u}ᵒᵖ ⥤ Type u where
  obj S := AffineScheme.Γ.obj S
  map g := ↾fun a => AffineScheme.Γ.map g a
  map_id S := by
    ext a
    simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply, hom_ofHom,
      Fun.toFun_apply, Fun.coe_mk, id_apply]
  map_comp g g' := by
    ext a
    simp only [Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      hom_ofHom, Fun.toFun_apply, Fun.coe_mk, comp_apply]

/-- The origin `0 : pt → 𝔸¹`. -/
noncomputable def origin :
    (Functor.const AffineScheme.{u}ᵒᵖ).obj PUnit.{u + 1} ⟶ affineLine.{u} where
  app S := ↾fun _ => (0 : AffineScheme.Γ.obj S)
  naturality S S' g := by
    ext
    exact (map_zero (AffineScheme.Γ.map g).hom).symm

/-- The formal completion of `Y` along `𝟙 Y` is all of `Y`. -/
theorem formalCompletion_id (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : formalCompletion (𝟙 Y) = ⊤ := by
  ext S y
  refine iff_of_true ?_ (by simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ])
  show ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S.unop), _ → _
  intro T g _
  exact ⟨Y.map g.op y, by simp only [NatTrans.id_app, op_unop, id_apply]⟩

/-- Degenerate: the formal completion along the empty prestack is empty, at every `S`
(the empty scheme is a reduced affine scheme over `S`). -/
theorem formalCompletion_of_isEmpty {Y' Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    [∀ S, IsEmpty (Y'.obj S)] (f : Y' ⟶ Y) : formalCompletion f = ⊥ := by
  ext S y
  refine iff_of_false ?_ (by
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, not_false_eq_true])
  intro hy
  have hred : IsReduced (AlgebraicGeometry.Spec (CommRingCat.of PUnit.{u + 1})) := inferInstance
  obtain ⟨y', -⟩ := hy (AffineScheme.ofHom (specPUnitIsInitial.to S.unop.obj)) hred
  exact isEmptyElim y'

/-- Characterisation: the formal completion of `𝔸¹` along the origin contains every nilpotent
section `a ∈ Γ(S, O_S)` (not only `0`). -/
theorem mem_formalCompletion_origin_of_isNilpotent {S : AffineScheme.{u}}
    (a : affineLine.obj (op S)) (ha : IsNilpotent a) :
    a ∈ (formalCompletion origin).obj (op S) := by
  show ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S), _ → _
  intro T g hT
  have : _root_.IsReduced Γ(T.obj, ⊤) := inferInstance
  have : _root_.IsReduced (AffineScheme.Γ.obj (op T)) := this
  have h0 : AffineScheme.Γ.map g.op a = 0 :=
    IsReduced.eq_zero _ (ha.map (AffineScheme.Γ.map g.op).hom)
  exact ⟨PUnit.unit, h0.symm⟩

/-- Non-instance: at a reduced `S`, the only point of the formal completion of `𝔸¹` along the
origin is `0`. -/
theorem eq_zero_of_mem_formalCompletion_origin {S : AffineScheme.{u}} [IsReduced S.obj]
    (a : affineLine.obj (op S)) (ha : a ∈ (formalCompletion origin).obj (op S)) :
    a = 0 := by
  have ha' : ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S), IsReduced T.obj →
      affineLine.map g.op a ∈ Set.range (origin.app (op T)) := ha
  obtain ⟨_, h⟩ := ha' (𝟙 S) inferInstance
  have h' : affineLine.map (𝟙 S).op a = a := by
    simp only [op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply,
      ofHom_apply]
  calc a = affineLine.map (𝟙 S).op a := h'.symm
    _ = origin.app (op S) PUnit.unit := h.symm
    _ = 0 := rfl

end AffineScheme

namespace FormalAffineScheme

/-- Test (of rt-def-formal-affine-scheme): with no elements (`m = 0`) every `iₙ : Yₙ → Spec R` is
an isomorphism, so the formal affine scheme is `Spec R`. -/
theorem isIso_exhaustion_hom_of_fin_zero {R : Type u} [CommRing R] (f : Fin 0 → R) (n : ℕ) :
    IsIso ((exhaustion f).obj n).hom := by
  have hI : exhaustionIdeal f n = ⊥ := by
    simp only [exhaustionIdeal, Set.range_eq_empty, Submodule.span_empty]
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (exhaustionIdeal f n))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk _)).mpr (by rw [Ideal.mk_ker, hI]),
      Ideal.Quotient.mk_surjective⟩
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (exhaustionIdeal f n)))))

/-- Degenerate: for `m > 0`, `Y₀ = Spec (R ⧸ (f₁⁰, …, fₘ⁰)) = Spec 0` is empty. -/
theorem isEmpty_exhaustion_zero {R : Type u} [CommRing R] {m : ℕ} (f : Fin (m + 1) → R) :
    IsEmpty ((exhaustion f).obj 0).left := by
  have hI : exhaustionIdeal f 0 = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0, pow_zero _⟩)
  have : Subsingleton (R ⧸ exhaustionIdeal f 0) := Ideal.Quotient.subsingleton_iff.mpr hI
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (R ⧸ exhaustionIdeal f 0)))

/-- The ideal of `Y₂` uses the squares: for `R = ℤ`, `f = (2)`, `2 ∉ (4)`. -/
theorem two_notMem_exhaustionIdeal_two :
    (2 : ℤ) ∉ exhaustionIdeal (fun _ : Fin 1 => (2 : ℤ)) 2 := by
  intro h
  have hle : exhaustionIdeal (fun _ : Fin 1 => (2 : ℤ)) 2 ≤ Ideal.span {4} := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    show (2 : ℤ) ^ 2 ∈ Ideal.span {4}
    exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
  have := Ideal.mem_span_singleton.mp (hle h)
  omega

/-- Degenerate: with no elements (`m = 0`), `Y₁ = Spec R` and its complement `U` is empty. -/
theorem openComplement_of_fin_zero {R : Type u} [CommRing R] (f : Fin 0 → R) :
    openComplement f = ⊥ :=
  iSup_of_empty _

/-- Characterisation: `U` is the complement of `V(f₁, …, fₘ) = Y₁`: a prime `x` lies in `U` iff
the ideal `(f₁, …, fₘ)` of `Y₁` is not contained in `x`. -/
theorem mem_openComplement_iff {R : Type u} [CommRing R] {m : ℕ} (f : Fin m → R)
    (x : PrimeSpectrum R) :
    x ∈ (openComplement f : TopologicalSpace.Opens (PrimeSpectrum R)) ↔
      ¬ exhaustionIdeal f 1 ≤ x.asIdeal := by
  have key : ∀ y : PrimeSpectrum R,
      y ∈ (⨆ i, PrimeSpectrum.basicOpen (f i) : TopologicalSpace.Opens (PrimeSpectrum R)) ↔
        ¬ exhaustionIdeal f 1 ≤ y.asIdeal := by
    intro y
    rw [TopologicalSpace.Opens.mem_iSup, exhaustionIdeal, Ideal.span_le, Set.range_subset_iff]
    simp only [PrimeSpectrum.mem_basicOpen, pow_one, SetLike.mem_coe, not_forall]
  exact key x

end FormalAffineScheme

end AlgebraicGeometry
