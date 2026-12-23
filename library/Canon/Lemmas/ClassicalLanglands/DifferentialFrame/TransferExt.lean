import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleHom
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.TransferHom

/-!
# Extensions of a holonomic module by a transfer module

For a holonomic module `M` over the source of a map in coordinates and the transfer module `T` of
the map, the extensions of `M` by `T` are holonomic over the operators of the target, which act on
`T` from the right, and vanish above the dimension of the source: they are the direct image of the
dual of `M`.

## Main results

* `DifferentialFrame.exists_hasCharDimLE_ext_transfer`: the extensions are holonomic.
* `DifferentialFrame.exists_ext_transfer_span`: finite generation.
* `DifferentialFrame.ext_eq_zero_of_hasCharDimLE`: vanishing above the dimension.
* `DifferentialFrame.exists_hom_transfer_span`: the same in the derived category.
-/

noncomputable section

open CategoryTheory Limits Abelian

universe w u

namespace FilteredAlgebra.SymbolRing

variable {D S : Type u} [Ring D] [CommRing S] [IsNoetherianRing S] (F : SymbolRing D S)
  (t : Stage D) {n : ℕ}

theorem cutSub_le_sub {i : ℕ} (hi : i ≤ n) : F.cutSub t n i ≤ (F.stage t i).sub := by
  rcases hi.lt_or_eq with h | rfl
  · rw [F.cutSub_of_lt t h]
    exact bot_le
  · exact (F.cutSub_self t).le

/-- The module of the cut resolution onto the module presented by the stage. -/
def cutProjection {i : ℕ} (hi : i ≤ n) :
    F.CutModule t n i →ₗ[D] (Fin (F.stage t i).rank → D) ⧸ (F.stage t i).sub :=
  (F.cutSub t n i).mapQ (F.stage t i).sub LinearMap.id (F.cutSub_le_sub t hi)

theorem surjective_cutProjection {i : ℕ} (hi : i ≤ n) :
    Function.Surjective (F.cutProjection t hi) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

theorem cutProjection_cutDifferential {i : ℕ} (hi : i ≤ n) (x : F.CutModule t n (i + 1)) :
    F.cutProjection t hi (F.cutDifferential t n i x) = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2
    ((F.isSymbolBasis_differential t i).range_vecMulLinear.le ⟨y, rfl⟩)

/-- A map killing the differential factors through the module presented by the stage. -/
theorem exists_comp_cutProjection {L : Type u} [AddCommGroup L] [Module D L] {i : ℕ} (hi : i ≤ n)
    (c : F.CutModule t n i →ₗ[D] L) (hc : c ∘ₗ F.cutDifferential t n i = 0) :
    ∃ g, g ∘ₗ F.cutProjection t hi = c := by
  refine ⟨(F.stage t i).sub.liftQ (c ∘ₗ (F.cutSub t n i).mkQ) fun y hy => ?_,
    Submodule.linearMap_qext _ (LinearMap.ext fun y => rfl)⟩
  obtain ⟨z, rfl⟩ := (F.isSymbolBasis_differential t i).range_vecMulLinear.ge hy
  exact LinearMap.congr_fun hc (Submodule.Quotient.mk z)

variable [HasExt.{w} (ModuleCat.{u} D)] (L : ModuleCat.{u} D)

/-- Every extension is the iterated class followed by an extension of a stage of lower degree. -/
theorem exists_stageClass_comp_eq {i : ℕ} :
    ∀ (m : ℕ) {q : ℕ} (hq : m + q = i) (x : Ext.{w} (F.stageModule t 0) L i),
      ∃ y : Ext.{w} (F.stageModule t m) L q, (F.stageClass t m).comp y hq = x
  | 0, q, hq, x => by
    obtain rfl : q = i := by omega
    exact ⟨x, Ext.mk₀_id_comp x⟩
  | m + 1, q, hq, x => by
    obtain ⟨y, rfl⟩ := exists_stageClass_comp_eq m (q := q + 1) (by omega) x
    have : Projective (F.stageSequence t m).X₂ := (IsProjective.iff_projective _).1 inferInstance
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ (F.shortExact_stageSequence t m) _ y
      (Ext.eq_zero_of_projective _) (add_comm 1 q)
    exact ⟨z, Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega)⟩

/-- A map that extends to the free module before gives the zero extension. -/
theorem stageClass_comp_mk₀_stageInclusion (m : ℕ)
    (ψ : ModuleCat.of D (Fin (F.stage t m).rank → D) ⟶ L) :
    (F.stageClass t (m + 1)).comp (Ext.mk₀ (F.stageInclusion t m ≫ ψ)) (add_zero _) =
      (0 : Ext.{w} (F.stageModule t 0) L (m + 1)) := by
  rw [stageClass, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ (F.stageInclusion t m)),
    (F.shortExact_stageSequence t m).extClass_comp, Ext.comp_zero, Ext.zero_comp]

end FilteredAlgebra.SymbolRing

namespace DifferentialFrame

open FilteredAlgebra

section Vanishing

variable {R D : Type u} [CommRing R] [Ring D] [IsNoetherianRing R] {d : ℕ}
  (Φ : DifferentialFrame R D d) {k : Type u} [Field k] [Algebra k R] [Algebra.FiniteType k R]
  (hΦ : Φ.IsCoordinate k)
  (hreg : ∀ (P : Ideal (MvPolynomial (Fin d) R)) [P.IsPrime],
    IsRegularLocalRing (Localization.AtPrime P))
  (hdim : ∀ (P : Ideal (MvPolynomial (Fin d) R)) [P.IsPrime],
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin d) R ⧸ P) = (d + d : ℕ))
  {M : ModuleCat.{u} D} (hM : Φ.HasCharDimLE M d) [HasExt.{w} (ModuleCat.{u} D)]

include hΦ hreg hdim hM

/-- The extensions of a holonomic module vanish above the dimension of the base. -/
theorem ext_eq_zero_of_hasCharDimLE [CharZero k] {i : ℕ} (hi : d < i) (L : ModuleCat.{u} D)
    (z : Ext.{w} M L i) : z = 0 := by
  obtain ⟨t, f, hproj, -⟩ := Φ.exists_dual_resolution hdim hΦ hreg hM
  let F := Φ.symbolRing
  let f₀ : F.stageModule t 0 ≅ M := f.toModuleIso
  obtain ⟨q, rfl⟩ : ∃ q, i = d + (q + 1) := ⟨i - d - 1, by omega⟩
  obtain ⟨w, hw⟩ := F.exists_stageClass_comp_eq t _ d (q := q + 1) rfl
    ((Ext.mk₀ f₀.hom).comp z (zero_add _))
  have := hproj d
  have : Projective (F.stageModule t d) := (IsProjective.iff_projective _).1
    (Module.Projective.of_equiv (Submodule.quotEquivOfEq _ _ (F.cutSub_self t)))
  rw [w.eq_zero_of_projective, Ext.comp_zero] at hw
  have := congrArg (fun w => (Ext.mk₀ f₀.inv).comp w (zero_add _)) hw
  simpa using this.symm

end Vanishing

variable {R D R₀ E T : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring E] {d n : ℕ}
  (Φ : DifferentialFrame R D d) (Ψ : DifferentialFrame R₀ E n) [AddCommGroup T] [Module D T]
  [Module E T] [SMulCommClass E D T] [SMulCommClass D E T] [Module R T] [SMulCommClass R E T]
  [Module.Flat R T] [IsNoetherianRing R]

variable (D T) in
/-- The action of an operator of the target on the transfer module, as a map of modules. -/
def transferAction (s : E) : ModuleCat.of D T ⟶ ModuleCat.of D T :=
  ModuleCat.ofHom (DistribSMul.toLinearMap D T s)

variable {k : Type u} [Field k] [CharZero k] [Algebra k R₀] [Algebra k E] [Algebra k R]
  [Algebra k D] [Algebra.FiniteType k R₀] [Algebra.FiniteType k R]
  {φ : R₀ →+* R} {e : T} (h : IsTransferModule Φ Ψ T φ e)
  (hφ : ∀ c, φ (algebraMap k R₀ c) = algebraMap k R c)
  (hk : ∀ c, Ψ.coeff (algebraMap k R₀ c) = algebraMap k E c) (y : Fin n → R₀)
  (hy : ∀ i j, Ψ.der i (y j) = if i = j then 1 else 0)
  (hk' : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c) (x : Fin d → R)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
  (hΦ : Φ.IsCoordinate k)
  (hreg : ∀ (P : Ideal (MvPolynomial (Fin d) R)) [P.IsPrime],
    IsRegularLocalRing (Localization.AtPrime P))
  (hdim : ∀ (P : Ideal (MvPolynomial (Fin d) R)) [P.IsPrime],
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin d) R ⧸ P) = (d + d : ℕ))
  {M : ModuleCat.{u} D} (hM : Φ.HasCharDimLE M d) [HasExt.{w} (ModuleCat.{u} D)]

include h hφ hk hy hk' hx hΦ hreg hdim hM

/-- **The extensions of a holonomic module by a transfer module are holonomic** over the operators
of the target. -/
theorem exists_hasCharDimLE_ext_transfer (i : ℕ) :
    ∃ (N : ModuleCat.{u} E) (_ : Ψ.HasCharDimLE N n) (π : N ≃+ Ext.{w} M (ModuleCat.of D T) i),
      ∀ (s : E) (v : N),
        π (s • v) = (π v).comp (Ext.mk₀ (transferAction D T s)) (add_zero i) := by
  obtain ⟨t, ⟨f⟩, hproj, hinj, hex, htop⟩ :
      ∃ (t : SymbolRing.Stage D) (_ : Nonempty (((Fin t.rank → D) ⧸ t.sub) ≃ₗ[D] M)),
        (∀ i, Module.Projective D (Φ.symbolRing.CutModule t d i)) ∧ _ ∧ _ ∧ _ :=
    let ⟨t, e, h₁, h₂, h₃, h₄⟩ := Φ.exists_dual_resolution hdim hΦ hreg hM
    ⟨t, ⟨e⟩, h₁, h₂, h₃, h₄⟩
  let F := Φ.symbolRing
  let f₀ : F.stageModule t 0 ≅ M := f.toModuleIso
  obtain ⟨N, hN, q, hq⟩ := Φ.exists_hasCharDimLE_cut t Ψ h hφ hk y hy hk' x hx hproj hinj hex htop i
  let : Module E (Ext.{w} M (ModuleCat.of D T) i) :=
    { smul s z := z.comp (Ext.mk₀ (transferAction D T s)) (add_zero i)
      one_smul z := by
        have h1 : transferAction D T (1 : E) = 𝟙 _ :=
          ModuleCat.hom_ext (LinearMap.ext (one_smul E))
        exact (congrArg (fun f => z.comp (Ext.mk₀ f) (add_zero i)) h1).trans z.comp_mk₀_id
      mul_smul a b z := by
        have h1 : transferAction D T (a * b) = transferAction D T b ≫ transferAction D T a :=
          ModuleCat.hom_ext (LinearMap.ext (mul_smul a b))
        show z.comp (Ext.mk₀ _) _ = (z.comp (Ext.mk₀ _) _).comp (Ext.mk₀ _) _
        rw [h1, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
      smul_zero _ := Ext.zero_comp _ _ _ _ _
      smul_add _ _ _ := Ext.add_comp _ _ _ _
      add_smul a b z := by
        have h1 : transferAction D T (a + b) = transferAction D T a + transferAction D T b :=
          ModuleCat.hom_ext (LinearMap.ext (add_smul a b))
        show z.comp (Ext.mk₀ _) _ = z.comp (Ext.mk₀ _) _ + z.comp (Ext.mk₀ _) _
        rw [h1, Ext.mk₀_add, Ext.comp_add]
      zero_smul z := by
        have h1 : transferAction D T (0 : E) = 0 := ModuleCat.hom_ext (LinearMap.ext (zero_smul E))
        show z.comp (Ext.mk₀ _) _ = 0
        rw [h1, Ext.mk₀_zero, Ext.comp_zero] }
  let θ : (((Fin (F.stage t i).rank → D) ⧸ (F.stage t i).sub) →ₗ[D] T) →ₗ[E]
      Ext.{w} M (ModuleCat.of D T) i :=
    { toFun g := (Ext.mk₀ f₀.inv).comp
        ((F.stageClass t i).comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero i)) (zero_add i)
      map_add' g g' := by
        rw [ModuleCat.ofHom_add, Ext.mk₀_add, Ext.comp_add, Ext.comp_add]
      map_smul' s g := by
        show _ = ((Ext.mk₀ _).comp _ _).comp (Ext.mk₀ (transferAction D T s)) _
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
        rfl }
  have hθ : Function.Surjective θ := fun z => by
    obtain ⟨w, hw⟩ := F.exists_stageClass_comp_eq t _ i (q := 0) (add_zero i)
      ((Ext.mk₀ f₀.hom).comp z (zero_add i))
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 w
    refine ⟨g.hom, (congrArg (fun w => (Ext.mk₀ f₀.inv).comp w (zero_add i)) hw).trans ?_⟩
    simp
  refine ⟨ModuleCat.of E (_ ⧸ LinearMap.ker θ), ?_, (θ.quotKerEquivOfSurjective hθ).toAddEquiv,
    fun s v => map_smul (θ.quotKerEquivOfSurjective hθ) s v⟩
  rcases lt_or_ge d i with hi | hi
  · refine hN.of_surjective 0 fun v => ⟨0, ?_⟩
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ((Submodule.Quotient.mk_eq_zero _).2
      (Φ.ext_eq_zero_of_hasCharDimLE hΦ hreg hdim hM hi _ (θ g))).symm
  let c := (LinearMap.lcomp E T (F.cutProjection t hi)).codRestrict
    (LinearMap.ker (LinearMap.lcomp E T (F.cutDifferential t d i))) fun g =>
      LinearMap.ext fun v =>
        (congrArg g (F.cutProjection_cutDifferential t hi v)).trans (map_zero g)
  have hc : LinearMap.ker (q ∘ₗ c) ≤ LinearMap.ker θ := fun g hg => by
    have h0 (v) : (c g).1 v = g (F.cutProjection t hi v) := rfl
    rcases hq (c g) hg with h1 | ⟨l, rfl, ψ, h1⟩
    · suffices h2 : g = 0 from h2 ▸ map_zero θ
      refine LinearMap.ext fun p => ?_
      obtain ⟨v, rfl⟩ := F.surjective_cutProjection t hi p
      exact (h0 v).symm.trans (LinearMap.congr_fun h1 v)
    · have h2 : ModuleCat.ofHom g =
          F.stageInclusion t l ≫ ModuleCat.ofHom (ψ ∘ₗ (F.cutSub t d l).mkQ) := by
        refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
        obtain ⟨v, rfl⟩ := F.surjective_cutProjection t hi p
        refine ((h0 v).symm.trans (LinearMap.congr_fun h1 v)).trans ?_
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        rfl
      refine (congrArg (fun f => (Ext.mk₀ f₀.inv).comp
        ((F.stageClass t (l + 1)).comp (Ext.mk₀ f) (add_zero _)) (zero_add _)) h2).trans ?_
      rw [F.stageClass_comp_mk₀_stageInclusion, Ext.comp_zero]
  have := Algebra.FiniteType.isNoetherianRing k R₀
  exact (hN.of_injective (LinearMap.range (q ∘ₗ c)).subtype Subtype.val_injective).of_surjective
    (Submodule.factor hc ∘ₗ (q ∘ₗ c).quotKerEquivRange.symm.toLinearMap)
    ((Submodule.factor_surjective hc).comp (LinearEquiv.surjective _))

/-- **The extensions of a holonomic module by a transfer module are finitely generated**, and
vanish above the dimension of the source. -/
theorem exists_ext_transfer_span (i : ℕ) :
    ∃ (m : ℕ) (g : Fin m → Ext.{w} M (ModuleCat.of D T) i),
      ∀ z, ∃ r : Fin m → E,
        z = ∑ j, (g j).comp (Ext.mk₀ (transferAction D T (r j))) (add_zero i) := by
  obtain ⟨N, hN, π, hπ⟩ :=
    Φ.exists_hasCharDimLE_ext_transfer Ψ h hφ hk y hy hk' x hx hΦ hreg hdim hM i
  have := hN.1
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' E N
  classical
  refine ⟨m, fun j => π (p (Pi.single j 1)), fun z => ?_⟩
  obtain ⟨r, hr⟩ := hp (π.symm z)
  refine ⟨r, ?_⟩
  rw [← π.apply_symm_apply z, ← hr, p.pi_apply_eq_sum_univ r, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hπ]
  exact congrArg (fun f => (π (p f)).comp (Ext.mk₀ _) (add_zero i))
    (funext fun l => by simp [Pi.single_apply, eq_comm])

/-- **Maps from a holonomic module into the translates of a transfer module**, in the derived
category: finitely generated, and zero outside the degrees up to the dimension of the source. -/
theorem exists_hom_transfer_span [HasDerivedCategory.{u} (ModuleCat.{u} D)] (j : ℤ) :
    ∃ (m : ℕ) (g : Fin m → ((DerivedCategory.singleFunctor _ 0).obj M ⟶
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of D T))⟦j⟧)),
      (j < 0 ∨ (d : ℤ) < j → m = 0) ∧
      ∀ z, ∃ r : Fin m → E, z = ∑ l, g l ≫
        ((DerivedCategory.singleFunctor _ 0).map (transferAction D T (r l)))⟦j⟧' := by
  by_cases hj : j < 0 ∨ (d : ℤ) < j
  · refine ⟨0, Fin.elim0, fun _ => rfl, fun z => ⟨Fin.elim0, ?_⟩⟩
    rw [Fin.sum_univ_zero]
    rcases hj with hj | hj
    · exact DerivedCategory.single_hom_shift_eq_zero hj z
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      have hz := Φ.ext_eq_zero_of_hasCharDimLE hΦ hreg hdim hM
        (show d < i by omega) _ (Ext.homEquiv.symm z)
      have := congrArg Ext.hom hz
      rwa [Ext.hom, Equiv.apply_symm_apply, Ext.zero_hom] at this
  · push Not at hj
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj.1
    obtain ⟨m, g, hg⟩ := Φ.exists_ext_transfer_span Ψ h hφ hk y hy hk' x hx hΦ hreg hdim hM i
    refine ⟨m, fun l => (g l).hom, fun h' => absurd h' (by omega), fun z => ?_⟩
    obtain ⟨r, hr⟩ := hg (Ext.homEquiv.symm z)
    refine ⟨r, ?_⟩
    have := congrArg Ext.hom hr
    rw [Ext.hom, Equiv.apply_symm_apply] at this
    refine this.trans ?_
    refine (map_sum Ext.homAddEquiv _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    show Ext.hom ((g l).comp (Ext.mk₀ (transferAction D T (r l))) (add_zero i)) = _
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]

end DifferentialFrame

end
