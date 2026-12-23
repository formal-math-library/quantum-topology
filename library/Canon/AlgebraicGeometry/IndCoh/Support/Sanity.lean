import Canon.AlgebraicGeometry.IndCoh.Support
import Canon.AlgebraicTopology.Quasicategory.KanExtension.Sanity
import Canon.InfinityCat.AlgebraObjects.Sanity
import Canon.Lemmas.FurtherTheory.InfinityCat.JoinAlgebraMorphisms
import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalKanExtension
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.NerveRightKanExtension

section

universe w v u u' w' u₀ v₁ u₁ v₂ u₂

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory.EvenCentralAction

section General

variable {A : Type w} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]

/-- `∅ = V(1) ⊆ Spec A` is conical Zariski-closed. -/
def emptyConical : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y} :=
  ⟨∅, {1}, fun a ha => ⟨0, by rw [Set.mem_singleton_iff.1 ha]; exact SetLike.GradedOne.one_mem⟩,
    PrimeSpectrum.zeroLocus_singleton_one.symm⟩

variable {𝒜} {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ]
  (φ : EvenCentralAction 𝒜 E)

/-- Degenerate case: `supp_A(t) ⊂ ∅` iff `t = 0`, since the unit `1` vanishes nowhere and acts
invertibly on every object.
Catalogue: rt-def-containment-support-closed-subset. -/
theorem supportContainedIn_empty_iff (t : E) :
    φ.SupportContainedIn t (emptyConical 𝒜) ↔ IsZero t := by
  refine ⟨fun h => ?_, fun h i a _ t' _ g => h.eq_of_src _ _⟩
  have hiso : IsIso ((φ.act 0 ⟨1, SetLike.GradedOne.one_mem⟩).app t) := by
    rw [φ.act_one]
    infer_instance
  exact (IsZero.iff_id_eq_zero t).2
    (h 0 ⟨1, SetLike.GradedOne.one_mem⟩ (Set.empty_subset _) t hiso (𝟙 t))

/-- Characterisation: `supp_A(t) ⊂ Y` is monotone in `Y`.
Catalogue: rt-def-containment-support-closed-subset. -/
theorem SupportContainedIn.mono {t : E}
    {Y Y' : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y}}
    (hY : Y.1 ⊆ Y'.1) (h : φ.SupportContainedIn t Y) : φ.SupportContainedIn t Y' :=
  fun i a ha => h i a (hY.trans ha)

variable {V : SSet.{u'}} {μ : V.MonoidalData} (C : SSet.DGCat.{w'} V μ)
  (e : ((SSet.truncation 2).obj C.carrier).HomotopyCategory ≌ E)

/-- Agreement: a vertex `c` lies in `C_Y` iff its image in `T = Ho(C)` has `supp_A ⊂ Y`.
Catalogue: rt-def-dg-subcategory-c-y. -/
theorem mem_dgSupportSubcategory_iff (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y})
    (c : C.carrier _⦋0⦌) :
    c ∈ (φ.dgSupportSubcategory C e Y).obj (op ⦋0⦌) ↔ φ.SupportContainedIn
      (e.functor.obj (SSet.Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj _) c)) Y := by
  have hc : C.carrier.map (𝟙 ⦋0⦌).op c = c := ConcreteCategory.congr_hom (C.carrier.map_id _) c
  constructor
  · intro h
    have h' := (show ∀ f : ⦋0⦌ ⟶ ⦋0⦌, _ from h) (𝟙 _)
    rw [hc] at h'
    exact h'
  · intro h f
    rw [Subsingleton.elim f (𝟙 _), hc]
    exact h

/-- Degenerate case: `C_∅` consists of the zero objects: a vertex lies in `C_∅` iff its image in
`T` is zero.
Catalogue: rt-def-dg-subcategory-c-y. -/
theorem mem_dgSupportSubcategory_empty_iff (c : C.carrier _⦋0⦌) :
    c ∈ (φ.dgSupportSubcategory C e (emptyConical 𝒜)).obj (op ⦋0⦌) ↔
      IsZero (e.functor.obj (SSet.Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj _) c)) :=
  (φ.mem_dgSupportSubcategory_iff C e _ c).trans (φ.supportContainedIn_empty_iff _)

/-- Characterisation: `C_{Spec Ā} = C`. A homogeneous `a` vanishing on all of `Spec A` is
nilpotent, so if it acted invertibly on `t` then so would some power `a ^ (n + 1) = 0`, and `t`
would be zero.
Catalogue: rt-def-dg-subcategory-c-y. -/
theorem dgSupportSubcategory_univ (h : PrimeSpectrum.IsConicalClosed 𝒜 Set.univ) :
    φ.dgSupportSubcategory C e ⟨Set.univ, h⟩ = ⊤ := by
  have key : ∀ t : E, φ.SupportContainedIn t ⟨Set.univ, h⟩ := by
    intro F i a ha t hiso f
    have htr : ∀ (k k' : ℕ) (hk : k = k') (x : 𝒜 k) (x' : 𝒜 k'), (x : A) = x' → ∀ X : E,
        IsIso ((φ.act k x).app X) → IsIso ((φ.act k' x').app X) := by
      rintro k _ rfl x x' hx X hX
      obtain rfl : x = x' := Subtype.ext hx
      exact hX
    have hsh : ∀ X : E, IsIso ((φ.act i a).app X) → ∀ m : ℤ, IsIso ((φ.act i a).app (X⟦m⟧)) :=
      fun X hX m => by
        rw [φ.act_shift]
        infer_instance
    have hmem : ∀ N : ℕ, (a : A) ^ N ∈ 𝒜 (N * i) := fun N => by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded N a.2
    have hpow : ∀ N : ℕ, ∀ X : E, IsIso ((φ.act i a).app X) →
        IsIso ((φ.act ((N + 1) * i) ⟨_, hmem (N + 1)⟩).app X) := by
      intro N
      induction N with
      | zero => exact fun X hX => htr i _ (by omega) a _ (by simp only [zero_add, pow_one]) X hX
      | succ N ih =>
        intro X hX
        refine htr (i + (N + 1) * i) _ (by ring)
          ⟨(a : A) * ((⟨_, hmem (N + 1)⟩ : 𝒜 ((N + 1) * i)) : A),
            SetLike.GradedMul.mul_mem a.2 (hmem (N + 1))⟩ _ (by simp only [pow_succ']) X ?_
        rw [φ.act_mul]
        have := ih _ (hsh X hX (2 * (i : ℤ)))
        infer_instance
    obtain ⟨n, hn⟩ : IsNilpotent (a : A) := (nilpotent_iff_mem_prime).2 fun J hJ =>
      (PrimeSpectrum.mem_zeroLocus _ _).1 (ha (Set.mem_univ ⟨J, hJ⟩)) (Set.mem_singleton _)
    have h0 : (⟨_, hmem (n + 1)⟩ : 𝒜 ((n + 1) * i)) = 0 :=
      Subtype.ext (by simp only [pow_succ, hn, zero_mul, ZeroMemClass.coe_zero])
    have hz := hpow n t hiso
    rw [h0, map_zero, NatTrans.app_zero] at hz
    exact (IsZero.of_mono_zero t (t⟦2 * (((n + 1) * i : ℕ) : ℤ)⟧)).eq_of_tgt f 0
  exact le_antisymm le_top fun n σ _ f => key _

end General

section Hochschild

open AlgebraicGeometry

variable {k W : Type u₀} [CommRing k] [AddCommGroup W] [Module k W]
  {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ]
  {V : SSet.{u'}} {μ : V.MonoidalData} (C : SSet.DGCat.{w'} V μ)
  (e : ((SSet.truncation 2).obj C.carrier).HomotopyCategory ≌ E)
  (ψ : EvenCentralAction (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup) E)

/-- Characterisation: `supp(F) ⊆ V^*` is a conical Zariski-closed subset.
Catalogue: rt-con-support-f-indcoh-support-subcategories-indcoh-y. -/
theorem pointSupport_isConicalClosed (c : C.carrier _⦋0⦌) :
    PrimeSpectrum.IsConicalClosed
      (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup)
      (ψ.pointSupport C e c) := by
  refine ⟨{a | SetLike.IsHomogeneousElem
      (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup) a ∧
      ψ.pointSupport C e c ⊆ PrimeSpectrum.zeroLocus {a}}, fun a ha => ha.1, ?_⟩
  ext p
  constructor
  · intro hp
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    have := ha.2 hp
    rwa [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at this
  · intro hp
    rw [PrimeSpectrum.mem_zeroLocus] at hp
    simp only [pointSupport, coarseSupport, Set.mem_iInter]
    rintro Y ⟨s, hs, rfl⟩ hF
    have hsub : ψ.pointSupport C e c ⊆ PrimeSpectrum.zeroLocus s := by
      intro q hq
      simp only [pointSupport, coarseSupport, Set.mem_iInter] at hq
      exact hq _ ⟨s, hs, rfl⟩ hF
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    exact hp ⟨hs a ha, hsub.trans (PrimeSpectrum.zeroLocus_anti_mono
      (Set.singleton_subset_iff.2 ha))⟩

/-- Characterisation: an object of `IndCoh(G_{pt/V})_Y` has support contained in `Y`.
Catalogue: rt-con-support-f-indcoh-support-subcategories-indcoh-y. -/
theorem pointSupport_subset (Y : {Y // PrimeSpectrum.IsConicalClosed
      (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup) Y})
    (c : C.carrier _⦋0⦌) (hc : c ∈ (ψ.pointSupportSubcategory C e Y).obj (op ⦋0⦌)) :
    ψ.pointSupport C e c ⊆ Y.1 := by
  have h := (ψ.mem_dgSupportSubcategory_iff C e Y c).1 hc
  intro p hp
  simp only [pointSupport, coarseSupport, Set.mem_iInter] at hp
  exact hp Y.1 Y.2 h

/-- Degenerate case: `IndCoh(G_{pt/V})_∅ = 0`. A vertex lies in it iff its image in `T` is zero.
Catalogue: rt-con-support-f-indcoh-support-subcategories-indcoh-y. -/
theorem mem_pointSupportSubcategory_empty_iff (c : C.carrier _⦋0⦌) :
    c ∈ (ψ.pointSupportSubcategory C e (emptyConical _)).obj (op ⦋0⦌) ↔
      IsZero (e.functor.obj (SSet.Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj _) c)) :=
  ψ.mem_dgSupportSubcategory_empty_iff C e c

variable {R : Type u₀} [CommRing R] [Algebra k R] {E' : Type u₁} [Category.{v₁} E']
  [Preadditive E'] [HasShift E' ℤ]
  (χ : EvenCentralAction (fun i => (HochschildActingAlgebra.grading k W R i).toAddSubgroup) E')

omit [HasShift E ℤ] in
/-- Degenerate case: for a faithful additive atlas pullback `π`, `HC(X/V)^op-mod_∅ = 0`.
Catalogue: rt-con-support-subcategory-hc-op-mod-y. -/
theorem atlasSupportSubcategory_empty_iff (π : E ⥤ E') [π.Additive] [π.Faithful] (F : E) :
    χ.atlasSupportSubcategory π (emptyConical _) F ↔ IsZero F := by
  refine (χ.supportContainedIn_empty_iff (π.obj F)).trans ⟨fun h => ?_, fun h => π.map_isZero h⟩
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact π.map_injective (by rw [π.map_id, h, π.map_zero])

omit [Preadditive E] [HasShift E ℤ] in
/-- Characterisation: `HC(X/V)^op-mod_Y` is monotone in `Y`.
Catalogue: rt-con-support-subcategory-hc-op-mod-y. -/
theorem atlasSupportSubcategory_mono (π : E ⥤ E') {Y Y' : {Y // PrimeSpectrum.IsConicalClosed
      (fun i => (HochschildActingAlgebra.grading k W R i).toAddSubgroup) Y}}
    (hY : Y.1 ⊆ Y'.1) {F : E} (h : χ.atlasSupportSubcategory π Y F) :
    χ.atlasSupportSubcategory π Y' F :=
  SupportContainedIn.mono χ hY h

end Hochschild

end CategoryTheory.EvenCentralAction

namespace CategoryTheory.Triangulated.TStructure

variable {Q : Type u₁} [Category.{v₁} Q] [Preadditive Q] [HasZeroObject Q] [HasShift Q ℤ]
  [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q] [MonoidalCategory Q]
  {Z : Type u₂} [Category.{v₂} Z] [Preadditive Z] [HasZeroObject Z] [HasShift Z ℤ]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [Pretriangulated Z]
  (tG : TStructure Q) (tZ : TStructure Z) (p₂ : Z ⥤ Q)

/-- Test, for the trivial groupoid `G = Z` (unit `O_Z` the monoidal unit, `p₂^*` left
t-exact): `unit_*(O_Z) ∈ QCoh(G)^bdd.Tor`.
Catalogue: rt-def-subcategory-qcoh-bdd-tor-bounded-tor-amplitude-objects. -/
theorem unit_mem_boundedTorAmplitude (hp : ∀ F'' : Z, tZ.ge 0 F'' → tG.ge 0 (p₂.obj F'')) :
    tG.boundedTorAmplitude tZ p₂ (𝟙_ Q) :=
  ⟨0, fun F'' hF'' => (tG.ge (-0)).prop_of_iso (λ_ (p₂.obj F'')).symm
    (by simpa only [neg_zero] using hp F'' hF'')⟩

/-- Characterisation: Tor amplitude need not be `0`. If `p₂^*` has amplitude `1`, sending
`QCoh(Z)^{≥ 0}` into `QCoh(G)^{≥ -1}` (as for `G_{pt/V}`, where `O_G` sits in degrees `≤ 0`),
the unit still has bounded Tor amplitude, so the subcategory is larger than the flat objects.
Catalogue: rt-def-subcategory-qcoh-bdd-tor-bounded-tor-amplitude-objects. -/
theorem unit_mem_boundedTorAmplitude_of_ge_neg_one
    (hp : ∀ F'' : Z, tZ.ge 0 F'' → tG.ge (-1) (p₂.obj F'')) :
    tG.boundedTorAmplitude tZ p₂ (𝟙_ Q) :=
  ⟨1, fun F'' hF'' => (tG.ge (-1)).prop_of_iso (λ_ (p₂.obj F'')).symm (hp F'' hF'')⟩

/-- Test, for a general groupoid `G ⇉ Z` in hypothesis form: given `unit_* : QCoh(Z) ⥤ QCoh(G)`
left t-exact and the projection formula `unit_*(O_Z) ⊗ p₂^*(F'') ≅ unit_*(F'')` (from
`p₂ ∘ unit = id`), `unit_*(O_Z) ∈ QCoh(G)^bdd.Tor`.
Catalogue: rt-def-subcategory-qcoh-bdd-tor-bounded-tor-amplitude-objects. -/
theorem unitStar_mem_boundedTorAmplitude (unitStar : Z ⥤ Q) (OZ : Z)
    (hex : ∀ F'' : Z, tZ.ge 0 F'' → tG.ge 0 (unitStar.obj F''))
    (proj : ∀ F'' : Z, unitStar.obj OZ ⊗ p₂.obj F'' ≅ unitStar.obj F'') :
    tG.boundedTorAmplitude tZ p₂ (unitStar.obj OZ) :=
  ⟨0, fun F'' hF'' => (tG.ge (-0)).prop_of_iso (proj F'').symm
    (by simpa only [neg_zero] using hex F'' hF'')⟩

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

open SSet InfinityCat CartesianMonoidalCategory

/-- A functor is its own right Kan extension along the identity. -/
theorem isRightKanExtension_id {D E : SSet.{u}} [Quasicategory D] [Quasicategory E] (Ψ : D ⟶ E) :
    SSet.IsRightKanExtension (𝟙 D) Ψ Ψ (snd _ _ ≫ Ψ) := by
  have h := FoundationalLemmas.Spectrification.isRightKanExtension_of_isFinalOver (𝟙 D) Ψ
    (fun n σ τ h _ ↦ ?_)
  · rwa [Category.id_comp] at h
  · have e : (MonoidalClosed.pre (𝟙 D)).app E = 𝟙 _ := by
      rw [MonoidalClosed.pre_id]
      rfl
    rw [e, Category.comp_id] at h
    exact ⟨τ, h.symm, by rw [e, Category.comp_id]⟩

/-- An invertible arrow, as a functor on `Δ[1]`, is a right Kan extension of its value at
the vertex `1`. -/
theorem isRightKanExtension_vertex {E : SSet.{u}} [Quasicategory E] (Ψ : Δ[1] ⟶ E)
    (h : Nonempty (Edge.mk' (SSet.yonedaEquiv Ψ)).InvStruct) :
    SSet.IsRightKanExtension (stdSimplex.δ 0) (stdSimplex.δ 0 ≫ Ψ) Ψ
      (snd _ _ ≫ stdSimplex.δ 0 ≫ Ψ) := by
  have := ChainColimit.quasicategory_stdSimplex.{u} 0
  have := ChainColimit.quasicategory_stdSimplex.{u} 1
  refine FoundationalLemmas.Spectrification.isRightKanExtension_of_isFinalOver _ Ψ
    fun n σ τ hστ hσ ↦ ?_
  have key : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (∂Δ[n + 1] : SSet.{u}) ≫
      MonoidalClosed.uncurry σ = Δ[0] ◁ ∂Δ[n + 1].ι ≫ MonoidalClosed.uncurry τ := by
    rw [← MonoidalClosed.uncurry_natural_left, ← hστ, MonoidalClosed.uncurry_pre_app]
  have hΨ : lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n (Fin.last (n + 1)))) ≫
      MonoidalClosed.uncurry σ = Ψ := by
    rw [← homOfVertex_app, hσ, homOfVertex_diagramVertex_eq]
  have hG : ι₁ ≫ lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry σ = ∂Δ[n + 1].ι ≫
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ MonoidalClosed.uncurry τ := by
    have := congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·) key
    simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.id_comp] at this
    rw [← Category.assoc, comp_lift, ι₁_fst, ι₁_snd, ← Category.assoc ∂Δ[n + 1].ι, comp_lift,
      Category.comp_id]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 2
    · congr 2
  obtain ⟨H, hH, hH₁⟩ := exists_cylinder_extension (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (fun x ↦ by simp [boundary_obj_eq_univ]) (lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry σ)
    (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ MonoidalClosed.uncurry τ) hG fun m b _ hb ↦ by
      obtain ⟨i, hi⟩ := not_not.1 hb (Fin.last _)
      have hb' : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, by
            simp [boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) =
              boundaryVertex n (Fin.last (n + 1)) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i))))
      rw [hb', ← Category.assoc, comp_lift, lift_snd, lift_fst, hΨ]
      exact h
  refine ⟨MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ H), ?_, ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_uncurry σ]
    congr 1
    have e : Δ[1] ◁ ∂Δ[n + 1].ι ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ ∂Δ[n + 1].ι ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, e, Category.assoc, hH, ← Category.assoc, comp_lift, lift_snd, lift_fst,
      lift_fst_snd, Category.id_comp]
  · rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_uncurry τ]
    congr 1
    have e : stdSimplex.δ (0 : Fin 2) ▷ Δ[n + 1] ≫ lift (snd _ _) (fst _ _) =
        snd _ _ ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, lift_snd, whiskerRight_fst, Category.assoc, ι₁_snd, comp_const,
          stdSimplex.δ_zero_eq_const, comp_const]
    rw [← Category.assoc, e, Category.assoc, hH₁, ← Category.assoc, comp_lift, Category.comp_id,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (fst _ _), lift_fst_snd, Category.id_comp]

variable {𝒮 𝒳 : SSet.{u}} (𝒟 : SymmetricMonoidalInfinityCategory.{u})

/-- Example: for schemes themselves, `IndCoh^!_{PreStk}` is `IndCoh^!_{Sch}`.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestk-aft. -/
theorem exists_shriekPrestackExtension_id [Quasicategory 𝒮] (F : 𝒮 ⟶ commutativeAlgebras 𝒟.proj) :
    ∃ P : ShriekPrestackExtension (𝟙 𝒮) 𝒟 F, P.toCommMon = F := by
  have := AlgebraObjectsSanity.quasicategory_commutativeAlgebras_proj 𝒟
  have : InnerFibration 𝒟.proj := 𝒟.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying 𝒟.proj : SSet.{u}) := quasicategory_fibre 𝒟.proj _
  exact ⟨⟨F, snd _ _ ≫ F, isRightKanExtension_id F, by
    rw [Category.assoc]
    exact isRightKanExtension_id _⟩, rfl⟩

/-- Example: a prestack `Y` with a scheme `S → Y` through which all others pass, in the model where
these are the only objects. Then `IndCoh^!(Y)` may be any commutative algebra with an equivalence
to `IndCoh^!(S)`.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestk-aft. -/
theorem exists_shriekPrestackExtension_vertex (Ψ : Δ[1] ⟶ commutativeAlgebras 𝒟.proj)
    (h : Nonempty (Edge.mk' (SSet.yonedaEquiv Ψ)).InvStruct) :
    ∃ P : ShriekPrestackExtension (stdSimplex.δ 0) 𝒟 (stdSimplex.δ 0 ≫ Ψ), P.toCommMon = Ψ := by
  have := AlgebraObjectsSanity.quasicategory_commutativeAlgebras_proj 𝒟
  have : InnerFibration 𝒟.proj := 𝒟.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying 𝒟.proj : SSet.{u}) := quasicategory_fibre 𝒟.proj _
  refine ⟨⟨Ψ, snd _ _ ≫ stdSimplex.δ 0 ≫ Ψ, isRightKanExtension_vertex Ψ h, ?_⟩, rfl⟩
  simp only [Category.assoc]
  exact isRightKanExtension_vertex (Ψ ≫ commutativeAlgebraForget 𝒟.proj)
    (h.map fun I ↦ (I.map (commutativeAlgebraForget 𝒟.proj)).ofEq (by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]))

variable {𝒟} {ι : 𝒮 ⟶ 𝒳} {F : 𝒮 ⟶ commutativeAlgebras 𝒟.proj}

/-- Uniqueness: two extensions of the same functor are joined by a natural transformation of
functors to commutative algebras and, exchanging the two, by one in the other direction.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestk-aft. -/
theorem ShriekPrestackExtension.exists_natTrans (P P' : ShriekPrestackExtension ι 𝒟 F) :
    ∃ H : Δ[1] ⊗ 𝒳 ⟶ commutativeAlgebras 𝒟.proj,
      stdSimplex.δ 1 ▷ 𝒳 ≫ H = snd _ _ ≫ P.toCommMon ∧
        stdSimplex.δ 0 ▷ 𝒳 ≫ H = snd _ _ ≫ P'.toCommMon :=
  SSet.IsRightKanExtension.exists_natTrans ι F P.isRightKanExtension P'.isRightKanExtension

/-- Non-example: over the empty prestack there are no schemes, so its value is a terminal object.
In a partial order with finite joins, the join as tensor product and no greatest element there is
none, and no extension.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestk-aft. -/
theorem isEmpty_shriekPrestackExtension_join (L : Type u) [SemilatticeSup L] [OrderBot L]
    [NoMaxOrder L] (ι : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0])
    (F : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ commutativeAlgebras (JoinFam.proj L)) :
    IsEmpty (ShriekPrestackExtension ι
      ⟨nerve (JoinFam L), JoinFam.proj L, JoinFam.isSymmetricMonoidal_proj L⟩ F) := by
  refine ⟨fun P ↦ ?_⟩
  have : Quasicategory (underlying (JoinFam.proj L) : SSet.{u}) := quasicategory_fibre _ _
  have h := (SSet.isRightKanExtension_empty_iff _ _ _ _).1 P.isRightKanExtension_forget
  set v := SSet.yonedaEquiv (P.toCommMon ≫ commutativeAlgebraForget (JoinFam.proj L))
  have key (y : L) : Nonempty (Edge (X := underlying (JoinFam.proj L))
      ⟨ComposableArrows.mk₀ (JoinFam.point y), JoinFam.mk₀_point_mem_fibre y⟩ v) := by
    obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (h _)
    exact nonempty_edge_of_homSpace _ _ _ k
  obtain ⟨e⟩ := key ⊥
  obtain ⟨a, b, hab, he⟩ := JoinFam.exists_pointHom_of_mem_fibre_one e.edge.1 e.edge.2
  obtain ⟨y, hy⟩ := exists_gt b
  obtain ⟨e'⟩ := key y
  refine hy.not_ge (FurtherTheory.JoinAlgebraMorphisms.le_of_edge e' rfl ?_)
  exact (congrArg Subtype.val e.tgt_eq).symm.trans
    ((congrArg ((nerve (JoinFam L)).δ 0) he).trans (JoinFam.δ_zero_mk₁ _))

end CategoryTheory.Functor

namespace AlgebraicGeometry.QuasiSmooth.CohomologicalOperators

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] (d : CohomologicalOperators f E)
  {M : Type u₁} [Category.{v₁} M] (e : M ≌ E)

/-- Agreement: `e⁻¹(F)` lies in `(HC(X/V)-mod ⊗_{QCoh(X)} IndCoh(U))_Y` iff `F` lies in
`IndCoh_Y(G_{X/V} ×_X U)`.
Catalogue: rt-con-support-subcategory-mod-qcoh-indcoh-y. -/
theorem tensorSupportSubcategory_inverse_iff (N : {N // IsConicalClosed f N}) (F : E) :
    d.tensorSupportSubcategory e N (e.inverse.obj F) ↔ d.indCohWithSupport N F := by
  constructor
  · intro h P hP h₁ h₂ h₃
    exact P.prop_of_iso (e.counitIso.app F) (h P hP h₁ h₂ h₃)
  · intro h P hP h₁ h₂ h₃
    exact P.prop_of_iso (e.counitIso.app F).symm (h P hP h₁ h₂ h₃)

/-- Characterisation: `(HC(X/V)-mod ⊗_{QCoh(X)} IndCoh(U))_Y` is monotone in `Y`.
Catalogue: rt-con-support-subcategory-mod-qcoh-indcoh-y. -/
theorem tensorSupportSubcategory_mono {N N' : {N // IsConicalClosed f N}} (hN : N.1 ⊆ N'.1)
    {X : M} (h : d.tensorSupportSubcategory e N X) : d.tensorSupportSubcategory e N' X :=
  fun P hP h₁ h₂ h₃ => h P hP h₁ h₂ fun M' hM' => h₃ M' (Set.Subset.trans hM' hN)

/-- Degenerate case: an object whose image in `IndCoh(G_{X/V} ×_X U)` is zero lies in
`(HC(X/V)-mod ⊗_{QCoh(X)} IndCoh(U))_Y` for every `Y`.
Catalogue: rt-con-support-subcategory-mod-qcoh-indcoh-y. -/
theorem tensorSupportSubcategory_of_isZero (N : {N // IsConicalClosed f N}) {X : M}
    (hX : IsZero (e.functor.obj X)) : d.tensorSupportSubcategory e N X :=
  fun P _ _ _ _ => P.prop_of_isZero hX

end AlgebraicGeometry.QuasiSmooth.CohomologicalOperators

end
